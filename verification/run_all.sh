#!/usr/bin/env bash
# Read the supplied certificate. Never regenerate it during verification.
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python_exe=${DIP_PYTHON:-python3}
"$python_exe" -I -B -c 'import sys,flint; print("Python",sys.version.split()[0],"python-flint",flint.__version__); assert __debug__'
for module in verify_lattices physical verify_cone; do
    "$python_exe" -I -B "$module.py"
done
printf 'PASS all checks\n'
