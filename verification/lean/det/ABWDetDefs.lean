import ABWStepT1
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The determinant theorem: definitions and statement (Milestone 1)

**Theorem (determinant form of Theorem A).** For every 0-1 matrix `A` of order `n` with `e` ones,
`|det A| ≤ 2^(n - e/3) · 24^((e - 2n)/7)`.

**Corollary (Bruhn–Rautenbach; Araújo–Balogh–Wang, Conjecture 1).** `det A ≤ 24^(n/7)` when
`e ≤ 3n`.

Matrices are integer matrices `A : Matrix (Fin n) (Fin n) ℤ` with entries in `{0, 1}`
(`IsZeroOneZ`), and `det` is Mathlib's `Matrix.det`. The bound is stated in the integer form of
the permanent library, `ABWBound` (the 21st power, denominators cleared, truncated subtraction),
applied to `|det A| = A.det.natAbs`. `theoremDet_iff_real` proves the statement equivalent to the
real-exponent form, and `brConjecture_iff_real` does the same for the corollary.

This file proves:
* `natAbs_det_le_permanent`: `|det M| ≤ perm |M|` for every square integer matrix, by the triangle
  inequality on the Leibniz expansion (`Matrix.det_apply` against `Matrix.permanent`);
* `brConjecture_of_theoremDet`: the corollary from the theorem;
* `theoremDet_of_isC4Free`: the theorem for every 0-1 matrix whose support has no 4-cycle, from
  `ABW.theoremA` (the permanent theorem) and `natAbs_det_le_permanent`.

The theorem for supports with 4-cycles is the target of the later milestones (`PLAN.md`).
-/

open Matrix Finset

namespace ABW

/-! ### `|det| ≤ perm` -/

section DetPerm

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **`|det M| ≤ perm |M|`** for every square integer matrix `M`, where `|M|` is the entrywise
absolute value: the triangle inequality on the Leibniz expansion. -/
theorem natAbs_det_le_permanent (M : Matrix m m ℤ) :
    M.det.natAbs ≤ (M.map Int.natAbs).permanent := by
  have key : |M.det| ≤ ∑ σ : Equiv.Perm m, ∏ i, |M (σ i) i| := by
    rw [Matrix.det_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun σ _ => ?_))
    rw [Units.smul_def, smul_eq_mul, abs_mul, Finset.abs_prod,
      Int.isUnit_iff_abs_eq.mp (Equiv.Perm.sign σ).isUnit, one_mul]
  have h : ((M.det.natAbs : ℕ) : ℤ) ≤ (((M.map Int.natAbs).permanent : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs, Matrix.permanent, Nat.cast_sum]
    refine key.trans (le_of_eq (Finset.sum_congr rfl fun σ _ => ?_))
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [Matrix.map_apply, Int.natCast_natAbs]
  exact_mod_cast h

/-- `|det| ≤ perm` for a matrix over `ℕ`, viewed as an integer matrix. -/
theorem natAbs_det_cast_le_permanent (B : Matrix m m ℕ) :
    (B.map (Nat.cast : ℕ → ℤ)).det.natAbs ≤ B.permanent := by
  have e : (B.map (Nat.cast : ℕ → ℤ)).map Int.natAbs = B := by
    ext i j; simp [Matrix.map_apply]
  simpa [e] using natAbs_det_le_permanent (B.map (Nat.cast : ℕ → ℤ))

end DetPerm

/-! ### Integer 0-1 matrices -/

section Defs

variable {n : ℕ}

/-- `A` is an integer 0-1 matrix. -/
def IsZeroOneZ (A : Matrix (Fin n) (Fin n) ℤ) : Prop := ∀ i j, A i j = 0 ∨ A i j = 1

instance (A : Matrix (Fin n) (Fin n) ℤ) : Decidable (IsZeroOneZ A) := by
  unfold IsZeroOneZ; infer_instance

/-- The support of an integer matrix, as a matrix over `ℕ` (entrywise absolute value). For a 0-1
matrix it is the same 0-1 matrix (`supportMat_cast`); its bipartite graph is the support graph. -/
def supportMat (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℕ :=
  A.map Int.natAbs

/-- The number of ones `e` of an integer 0-1 matrix: the number of ones of its support. In general
it is the sum of the absolute values of the entries; `numOnesZ_eq_sum` and `numOnesZ_eq_card` give
the 0-1 descriptions. -/
def numOnesZ (A : Matrix (Fin n) (Fin n) ℤ) : ℕ := numOnes (supportMat A)

theorem supportMat_apply (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    supportMat A i j = (A i j).natAbs := rfl

/-- The support of a 0-1 matrix is a 0-1 matrix. -/
theorem isZeroOne_supportMat {A : Matrix (Fin n) (Fin n) ℤ} (h : IsZeroOneZ A) :
    IsZeroOne (supportMat A) := fun i j => by
  rcases h i j with e | e <;> simp [supportMat_apply, e]

/-- A 0-1 matrix is its support, cast back to the integers. -/
theorem supportMat_cast {A : Matrix (Fin n) (Fin n) ℤ} (h : IsZeroOneZ A) :
    (supportMat A).map (Nat.cast : ℕ → ℤ) = A := by
  ext i j
  rcases h i j with e | e <;> simp [supportMat_apply, e]

/-- `e` is the sum of the entries. -/
theorem numOnesZ_eq_sum {A : Matrix (Fin n) (Fin n) ℤ} (h : IsZeroOneZ A) :
    (numOnesZ A : ℤ) = ∑ i, ∑ j, A i j := by
  unfold numOnesZ numOnes
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases h i j with e | e <;> simp [supportMat_apply, e]

/-- `e` is the number of entries equal to `1`. -/
theorem numOnesZ_eq_card {A : Matrix (Fin n) (Fin n) ℤ} (h : IsZeroOneZ A) :
    numOnesZ A = (univ.filter fun p : Fin n × Fin n => A p.1 p.2 = 1).card := by
  unfold numOnesZ numOnes
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases h i j with e | e <;> simp [supportMat_apply, e]

/-- `|det A| ≤ perm A` for a 0-1 matrix `A` (the permanent of its support). -/
theorem natAbs_det_le_permanent_supportMat (A : Matrix (Fin n) (Fin n) ℤ) :
    A.det.natAbs ≤ (supportMat A).permanent :=
  natAbs_det_le_permanent A

end Defs

/-! ### The statements -/

/-- **The determinant theorem**, integer form. For every 0-1 matrix `A` of order `n` with `e`
ones, `|det A|^21 · 2^(7e) · 24^(3(2n - e)) ≤ 2^(21n) · 24^(3(e - 2n))` (truncated subtraction),
i.e. `|det A| ≤ 2^(n - e/3) · 24^((e - 2n)/7)` (`theoremDet_iff_real`). No condition on 4-cycles. -/
def TheoremDet : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), IsZeroOneZ A → ABWBound n (numOnesZ A) A.det.natAbs

/-- **The Bruhn–Rautenbach conjecture** (Araújo–Balogh–Wang, Conjecture 1), integer form: a 0-1
matrix of order `n` with at most `3n` ones has `det A ≤ 24^(n/7)`, stated as `(det A)^7 ≤ 24^n`
(equivalent, as `t ↦ t^7` is increasing: `brConjecture_iff_real`). -/
def BRConjecture : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), IsZeroOneZ A → numOnesZ A ≤ 3 * n →
    A.det ^ 7 ≤ 24 ^ n

/-- The integer form of the determinant theorem is the real-exponent form. -/
theorem theoremDet_iff_real :
    TheoremDet ↔ ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), IsZeroOneZ A →
      |(A.det : ℝ)| ≤
        (2 : ℝ) ^ ((n : ℝ) - numOnesZ A / 3) * (24 : ℝ) ^ (((numOnesZ A : ℝ) - 2 * n) / 7) := by
  refine forall_congr' fun n => forall_congr' fun A => imp_congr_right fun _ => ?_
  rw [abwBound_iff_real, Nat.cast_natAbs, Int.cast_abs]

/-- For an integer `d`, `d^7 ≤ 24^n` is `d ≤ 24^(n/7)`. -/
theorem pow_seven_le_iff_real (d : ℤ) (n : ℕ) :
    d ^ 7 ≤ 24 ^ n ↔ (d : ℝ) ≤ (24 : ℝ) ^ ((n : ℝ) / 7) := by
  have hodd : Odd 7 := by decide
  have h7 : ((24 : ℝ) ^ ((n : ℝ) / 7)) ^ 7 = (24 : ℝ) ^ n := by
    rw [← Real.rpow_natCast ((24 : ℝ) ^ _) 7, ← Real.rpow_mul (by norm_num),
      show (n : ℝ) / 7 * ((7 : ℕ) : ℝ) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [← hodd.pow_le_pow (R := ℝ), h7, ← Int.cast_le (R := ℝ)]
  push_cast
  rfl

/-- The integer form of the conjecture is the real form `det A ≤ 24^(n/7)`. -/
theorem brConjecture_iff_real :
    BRConjecture ↔ ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), IsZeroOneZ A → numOnesZ A ≤ 3 * n →
      (A.det : ℝ) ≤ (24 : ℝ) ^ ((n : ℝ) / 7) :=
  forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
    imp_congr_right fun _ => pow_seven_le_iff_real _ _

/-- `ABWBound` is monotone in the permanent (or determinant) argument. -/
theorem abwBound_mono {n e p p' : ℕ} (hp : p ≤ p') (h : ABWBound n e p') : ABWBound n e p := by
  unfold ABWBound at *
  calc p ^ 21 * 2 ^ (7 * e) * 24 ^ (3 * (2 * n - e))
      ≤ p' ^ 21 * 2 ^ (7 * e) * 24 ^ (3 * (2 * n - e)) := by gcongr
    _ ≤ _ := h

/-- The determinant bound gives `|det A|^7 ≤ 24^n` when `e ≤ 3n`. -/
theorem natAbs_det_pow_seven_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (he : numOnesZ A ≤ 3 * n) (h : ABWBound n (numOnesZ A) A.det.natAbs) :
    A.det.natAbs ^ 7 ≤ 24 ^ n :=
  pow_seven_le_of_abwBound he h

/-- `det A ≤ |det A|`, so the bound on `|det A|^7` bounds `(det A)^7`. -/
theorem det_pow_seven_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (h : A.det.natAbs ^ 7 ≤ 24 ^ n) :
    A.det ^ 7 ≤ 24 ^ n := by
  have h' : ((A.det.natAbs ^ 7 : ℕ) : ℤ) ≤ ((24 ^ n : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at h'
  calc A.det ^ 7 ≤ |A.det ^ 7| := le_abs_self _
    _ = |A.det| ^ 7 := abs_pow _ _
    _ ≤ 24 ^ n := h'

/-- **The determinant theorem implies the Bruhn–Rautenbach conjecture.** -/
theorem brConjecture_of_theoremDet (hD : TheoremDet) : BRConjecture :=
  fun n A h01 he => det_pow_seven_le (natAbs_det_pow_seven_le he (hD n A h01))

/-! ### Supports without 4-cycles -/

/-- **The determinant theorem for supports without 4-cycles**, from the permanent theorem
`ABW.theoremA` and `|det A| ≤ perm A`. -/
theorem theoremDet_of_isC4Free (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (h01 : IsZeroOneZ A)
    (hC4 : IsC4Free (supportMat A)) : ABWBound n (numOnesZ A) A.det.natAbs :=
  abwBound_mono (natAbs_det_le_permanent_supportMat A)
    (theoremA n (supportMat A) (isZeroOne_supportMat h01) hC4)

/-- The Bruhn–Rautenbach bound for supports without 4-cycles: `(det A)^7 ≤ 24^n` when `e ≤ 3n`. -/
theorem brConjecture_of_isC4Free (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (h01 : IsZeroOneZ A)
    (hC4 : IsC4Free (supportMat A)) (he : numOnesZ A ≤ 3 * n) : A.det ^ 7 ≤ 24 ^ n :=
  det_pow_seven_le (natAbs_det_pow_seven_le he (theoremDet_of_isC4Free n A h01 hC4))

end ABW
