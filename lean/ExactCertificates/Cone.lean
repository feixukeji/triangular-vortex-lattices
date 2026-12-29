module

public import ExactCertificates.Denominator
meta import Lean

/-!
# Exact decimal inputs of the one-component cone

This module loads both tables from the supplied JSON. The elaborator
constructs lists of signed integers at a common scale of 10^26. Dimension
and coefficient checks are then proofs by kernel computation. Bounds on
the free Laguerre row propagate to every nonnegative real parameter.
-/

namespace TriangularVortexLattices.ExactCertificates

open Lean Elab Term in
local elab "coneRows% " key:str src:term : term => do
  let .lit (.strVal text) ← elabTerm src (some (mkConst ``String))
    | throwError "expected a JSON string literal"
  let parsed : Except String (List (List ℤ)) := do
    let obj ← Json.parse text
    let rows ← (← obj.getObjVal? key.getString).getArr?
    rows.toList.mapM fun row => do
      let values ← row.getArr?
      values.toList.mapM fun entry => do
        let dec ← (← Json.parse (← entry.getStr?)).getNum?
        if 26 < dec.exponent then throw "unexpected decimal precision"
        return dec.mantissa * 10 ^ (26 - dec.exponent)
  match parsed with
  | .ok rows => return toExpr rows
  | .error err => throwError "cannot read certificate table {err}"

@[expose] public section
noncomputable section

def plusTable : List (List ℤ) :=
  coneRows% "+" (include_str "../../verification/certificates/cone.json")

def minusTable : List (List ℤ) :=
  coneRows% "-" (include_str "../../verification/certificates/cone.json")

theorem plusTable_shape : plusTable.length = 4 ∧
    ∀ r ∈ plusTable, r.length = degreeBound .plus + 1 := by
  rw [degreeBound_values.1]
  decide +kernel

theorem minusTable_shape : minusTable.length = 3 ∧
    ∀ r ∈ minusTable, r.length = degreeBound .minus + 1 := by
  rw [degreeBound_values.2.1]
  decide +kernel

/-- The optional fourth row, padded with zeros as in the verifier. -/
def laguerreNumerator (table : List (List ℤ)) (i : ℕ) : ℤ :=
  ((table[3]?.getD [])[i]?).getD 0

theorem plusRow_check : ∀ i : Fin 83,
    (7 * 10 ^ 21 : ℤ) ≤ laguerreNumerator plusTable i.val ∧
    laguerreNumerator plusTable i.val ≤ (14 * 10 ^ 21 : ℤ) := by decide +kernel

theorem minusRow_zero (i : ℕ) : laguerreNumerator minusTable i = 0 := by
  have h : minusTable[3]? = none := by decide +kernel
  simp [laguerreNumerator, h]

/-- Reconstituted weight multiplying the order-ten Laguerre term. -/
def laguerreAt (k : Profile) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (degreeBound k + 1), basisWeight k z i *
    ((laguerreNumerator (if k = .plus then plusTable else minusTable) i : ℝ) / 10 ^ 26)

theorem laguerreAt_minus (z : ℝ) : laguerreAt .minus z = 0 := by
  simp [laguerreAt, minusRow_zero]

theorem laguerreAt_plus {z : ℝ} (hz : 0 ≤ z) :
    (7 / 100000 : ℝ) ≤ laguerreAt .plus z ∧ laguerreAt .plus z ≤ 14 / 100000 := by
  have bounds (i : ℕ) (hi : i ≤ degreeBound .plus) :
      (7 / 100000 : ℝ) ≤ (laguerreNumerator plusTable i : ℝ) / 10 ^ 26 ∧
      (laguerreNumerator plusTable i : ℝ) / 10 ^ 26 ≤ 14 / 100000 := by
    rw [degreeBound_values.1] at hi
    have hlo : (7 * 10 ^ 21 : ℝ) ≤ laguerreNumerator plusTable i := by
      exact_mod_cast (plusRow_check ⟨i, by omega⟩).1
    have hhi : (laguerreNumerator plusTable i : ℝ) ≤ 14 * 10 ^ 21 := by
      exact_mod_cast (plusRow_check ⟨i, by omega⟩).2
    constructor <;> linarith
  unfold laguerreAt
  constructor
  · exact basisWeight_lower .plus hz _ (fun i hi => (bounds i hi).1)
  · calc
      _ ≤ ∑ i ∈ Finset.range (degreeBound .plus + 1),
          basisWeight .plus z i * (14 / 100000) := by
        apply Finset.sum_le_sum
        intro i hi
        have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        exact mul_le_mul_of_nonneg_left (bounds i h).2 (basisWeight_nonneg .plus hz h)
      _ = 14 / 100000 := by rw [← Finset.sum_mul, basisWeight_sum .plus hz, one_mul]

theorem laguerreAt_check (k : Profile) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ laguerreAt k z ∧ laguerreAt k z < 1 := by
  cases k with
  | plus =>
    obtain ⟨hl, hu⟩ := laguerreAt_plus hz
    constructor <;> linarith
  | minus | upper | lower => simp [laguerreAt, minusRow_zero]

end

end
end TriangularVortexLattices.ExactCertificates
