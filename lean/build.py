"""Build local Lean modules with bounded parallelism and prebuilt dependencies."""
import argparse
import concurrent.futures as futures
import fcntl
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("-j", type=int, default=1, help="maximum number of Lean processes")
parser.add_argument("--out", type=Path, default=Path(".lake/build/lib/lean"))
parser.add_argument("--logs", type=Path, default=Path(".lake/build/logs"))
parser.add_argument("--audit", action="store_true", help="check every local declaration after building")
parser.add_argument("targets", nargs="*", help="local module names, or all modules by default")
args = parser.parse_args()
if args.j < 1:
    parser.error("-j must be positive")
if "SLURM_CPUS_PER_TASK" in os.environ:
    args.j = min(args.j, int(os.environ["SLURM_CPUS_PER_TASK"]))
if hasattr(os, "sched_getaffinity"):
    args.j = min(args.j, len(os.sched_getaffinity(0)))
args.out.mkdir(exist_ok=True, parents=True)
args.logs.mkdir(exist_ok=True, parents=True)
paths = [args.out] + sorted(Path(".lake/packages").glob("*/.lake/build/lib/lean"))
os.environ["LEAN_PATH"] = os.pathsep.join(str(p.absolute()) for p in paths)
os.environ["LEAN_NUM_THREADS"] = "1"
sources = {}
for folder, dirs, files in os.walk("."):
    dirs[:] = [d for d in dirs if not d.startswith(".")]
    for name in files:
        p = Path(folder) / name
        if p.suffix == ".lean" and p != Path("Audit.lean"):
            sources[".".join(p.with_suffix("").parts)] = p
deps = {}
inputs = {}
for m, p in sources.items():
    text = p.read_text(encoding="utf-8")
    imports = re.findall(r"^(?:(?:public|meta|private) )*import (?:all )?([\w.]+)", text, re.M)
    deps[m] = set(imports) & sources.keys()
    inputs[m] = [p] + [p.parent / name for name in re.findall(r'include_str "([^"]+)"', text)]
outputs = {m: args.out / p.with_suffix(".olean") for m, p in sources.items()}
pending = set()
depth = {}


def visit(m, d):
    if depth.get(m, -1) >= d:
        return
    depth[m] = d
    pending.add(m)
    for n in deps[m]:
        visit(n, d + 1)


for target in args.targets or sources:
    visit(target, 0)
if args.audit and pending != sources.keys():
    sys.exit("The audit requires all local modules.")

# Test all three order regimes before scheduling the other long reductions.
# These are scheduling constraints; the module dependencies remain unchanged.
pilots = {f"ExactCertificates.TaylorPanel{i}" for i in (0, 8, 75)} & pending
requires = {}
for m in pending:
    requires[m] = deps[m]
    if m not in pilots and re.fullmatch(r"ExactCertificates\.TaylorPanel\d+", m):
        requires[m] = deps[m] | pilots


def build(m):
    out = outputs[m]
    out.parent.mkdir(parents=True, exist_ok=True)
    with out.with_suffix(".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        return build_locked(m, out)


def build_locked(m, out):
    # A signal during serialization can leave only some of Lean's output
    # files. The next build must check that module again.
    marker = out.with_suffix(".incomplete")
    if not marker.exists() and out.exists() and out.stat().st_mtime_ns >= max(
            [p.stat().st_mtime_ns for p in inputs[m]] + [outputs[d].stat().st_mtime_ns for d in deps[m]]):
        return 0
    cmd = ["lean", "-j1", "-DautoImplicit=false", "-o", str(out), str(sources[m])]
    marker.touch()
    start = time.monotonic()
    log = args.logs / (m + ".log")
    with log.open("w") as f:
        status = subprocess.call(cmd, stdout=f, stderr=subprocess.STDOUT)
    if status == 0 and "uses `sorry`" in log.read_text(errors="replace"):
        status = 1
    if status:
        out.unlink(missing_ok=True)
    else:
        marker.unlink()
    print(f"{m} {status} {time.monotonic()-start:.2f}s", flush=True)
    return status


def priority(m):
    return (m not in pilots, -depth[m], m)


start = time.monotonic()
print(f"Building {len(pending)} modules with up to {args.j} workers", flush=True)
subprocess.run(["lean", "--version"], check=True)
done = set()
failed = set()
running = {}
with futures.ThreadPoolExecutor(max_workers=args.j) as pool:
    while pending or running:
        ready = sorted([m for m in pending if requires[m] <= done], key=priority)
        for m in ready[:args.j - len(running)]:
            pending.remove(m)
            running[pool.submit(build, m)] = m
        if not running:
            break
        for f in futures.wait(running, return_when=futures.FIRST_COMPLETED).done:
            (failed if f.result() else done).add(running.pop(f))

print(f"{len(done)} succeeded, {len(failed)} failed, {len(pending)} blocked in {time.monotonic()-start:.2f}s")
usage = resource.getrusage(resource.RUSAGE_CHILDREN)
print(f"Compiler CPU time: {(usage.ru_utime+usage.ru_stime)/3600:.4f} hours "
      f"(largest process {usage.ru_maxrss} KiB peak RSS)")
if failed or pending:
    print("Failed:", *sorted(failed))
    sys.exit(1)

if args.audit:
    report = Path("audit-output.txt")
    with report.open("w") as f:
        status = subprocess.call(["lean", "-j1", "-DautoImplicit=false", "Audit.lean"],
                                 stdout=f, stderr=subprocess.STDOUT)
    lines = report.read_text().splitlines()
    checked = {line[7:] for line in lines if line.startswith("MODULE ")}
    if status:
        print(*lines[-24:], sep="\n")
        sys.exit(status)
    if checked != sources.keys():
        sys.exit("Module coverage mismatch: " + repr(sorted(checked ^ sources.keys())))
    print(*[line for line in lines if line.startswith(("Audited ", "Transitive axioms "))], sep="\n")
    print(f"Build and audit: {time.monotonic()-start:.2f}s")
