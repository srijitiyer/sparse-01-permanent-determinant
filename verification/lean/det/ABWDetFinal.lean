import ABWDetStepP4
import ABWDetStepT1

/-!
# The determinant theorem and the Bruhn–Rautenbach conjecture, with no hypotheses

`theoremDet_of_res₆` (`ABWDetStepP4`) proves the determinant theorem from the T1 residual
`C1T1ResD`, which `c1T1ResD` (`ABWDetStepT1`) proves. Hence:

* `theoremDet : TheoremDet`: for every 0-1 matrix `A` of order `n` with `e` ones,
  `|det A| ≤ 2^(n - e/3) · 24^((e - 2n)/7)` (integer form `ABWBound`; real form
  `theoremDet_real`). No condition on 4-cycles.
* `brConjecture : BRConjecture`: the Bruhn–Rautenbach conjecture (Araújo–Balogh–Wang,
  Conjecture 1), `(det A)^7 ≤ 24^n` when `e ≤ 3n` (real form `brConjecture_real`:
  `det A ≤ 24^(n/7)`).
* `brConjecture_abs`: the same for `|det A|`, so the bound also holds for negative determinants:
  `|det A|^7 ≤ 24^n` when `e ≤ 3n`.
-/

open Matrix

namespace ABW

/-- **The determinant theorem** (the determinant form of Theorem A), with no hypotheses: for every
0-1 matrix `A` of order `n` with `e` ones, `|det A|^21 · 2^(7e) · 24^(3(2n - e)) ≤
2^(21n) · 24^(3(e - 2n))` (truncated subtraction), i.e. `|det A| ≤ 2^(n - e/3) · 24^((e - 2n)/7)`. -/
theorem theoremDet : TheoremDet :=
  theoremDet_of_res₆ fun _ _ _ _ => c1T1ResD

/-- **The determinant theorem, real-exponent form.** -/
theorem theoremDet_real (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (h01 : IsZeroOneZ A) :
    |(A.det : ℝ)| ≤
      (2 : ℝ) ^ ((n : ℝ) - numOnesZ A / 3) * (24 : ℝ) ^ (((numOnesZ A : ℝ) - 2 * n) / 7) :=
  theoremDet_iff_real.mp theoremDet n A h01

/-- **The Bruhn–Rautenbach conjecture** (Araújo–Balogh–Wang, Conjecture 1): a 0-1 matrix of order
`n` with at most `3n` ones has `(det A)^7 ≤ 24^n`. -/
theorem brConjecture : BRConjecture :=
  brConjecture_of_res₆ fun _ _ _ _ => c1T1ResD

/-- **The Bruhn–Rautenbach conjecture, real form**: `det A ≤ 24^(n/7)` when `e ≤ 3n`. -/
theorem brConjecture_real (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (h01 : IsZeroOneZ A)
    (he : numOnesZ A ≤ 3 * n) : (A.det : ℝ) ≤ (24 : ℝ) ^ ((n : ℝ) / 7) :=
  brConjecture_iff_real.mp brConjecture n A h01 he

/-- **The Bruhn–Rautenbach bound for `|det A|`**: `|det A|^7 ≤ 24^n` when `e ≤ 3n`. The signed
form `brConjecture` is therefore not vacuous for negative determinants. -/
theorem brConjecture_abs : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), IsZeroOneZ A →
    numOnesZ A ≤ 3 * n → |A.det| ^ 7 ≤ 24 ^ n := by
  intro n A h01 he
  have h := natAbs_det_pow_seven_le he (theoremDet n A h01)
  have h' : ((A.det.natAbs ^ 7 : ℕ) : ℤ) ≤ ((24 ^ n : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at h'
  exact h'

end ABW
