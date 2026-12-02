import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# ABW permanent theorem: definitions and statement (Milestone 1)

A C4-free bipartite graph with classes of size `n` is encoded by its biadjacency matrix, a square
0-1 matrix `A : Matrix (Fin n) (Fin n) ℕ` with no 2×2 all-ones submatrix; its perfect matchings
are counted by `A.permanent`.

**Theorem A.** For every C4-free 0-1 matrix `A` of order `n` with `e` ones,
`perm A ≤ 2^(n - e/3) · 24^((e - 2n)/7)`.

We state it in integer form (`ABWBound`, `TheoremA`): raising to the 21st power,
`(perm A)^21 · 2^(7e) · 24^(3(2n-e)) ≤ 2^(21n) · 24^(3(e-2n))` with truncated subtraction
(exactly one of `2n - e`, `e - 2n` is nonzero), and prove that this is equivalent to the
real-exponent form (`abwBound_iff_real`). Theorem A is **not** proved here.

We also define the potential of the proof: `μ = 24^(1/14)`, `θ = 22/25`, `θ₀ = 108^(-1/42)`,
`c* = μ²/(3θ⁴)`, the deficiencies `D₊`, `D₋`, `Ψ = μ^(2n) θ^D₊ θ₀^(-D₋)`, `h = perm/Ψ`, and the
exceptional test `h > c*` as an exact integer inequality (`ExcTest`), with proofs that it is
equivalent to the rational form (`excTest_iff_excTestQ`) and to `c* < h` (`cStar_lt_hRatio_iff`).
Finally, the right side of Theorem A is `μ^(2n) θ₀^(6n-2e)` (`bound_eq_μ_θ₀`), so `h(A) ≤ 1`
implies Theorem A's bound for `A` (`abwBound_of_hRatio_le_one`).
-/

open Matrix Finset

namespace ABW

variable {n : ℕ}

/-! ### Square 0-1 matrices, ones, C4-freeness -/

/-- `A` is a 0-1 matrix. -/
def IsZeroOne (A : Matrix (Fin n) (Fin n) ℕ) : Prop := ∀ i j, A i j ≤ 1

instance (A : Matrix (Fin n) (Fin n) ℕ) : Decidable (IsZeroOne A) := by
  unfold IsZeroOne; infer_instance

/-- The number of ones `e` (for a 0-1 matrix: the number of edges of the bipartite graph). -/
def numOnes (A : Matrix (Fin n) (Fin n) ℕ) : ℕ := ∑ i, ∑ j, A i j

/-- C4-freeness: no two distinct rows have nonzero entries in two common distinct columns,
i.e. `A` has no 2×2 submatrix with all entries nonzero (no 4-cycle in the bipartite graph). -/
def IsC4Free (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ →
    A i₁ j₁ = 0 ∨ A i₁ j₂ = 0 ∨ A i₂ j₁ = 0 ∨ A i₂ j₂ = 0

instance (A : Matrix (Fin n) (Fin n) ℕ) : Decidable (IsC4Free A) := by
  unfold IsC4Free; infer_instance

/-- C4-freeness says exactly that two distinct rows share at most one column. -/
theorem isC4Free_iff (A : Matrix (Fin n) (Fin n) ℕ) :
    IsC4Free A ↔ ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ →
      (Finset.univ.filter fun j => A i₁ j ≠ 0 ∧ A i₂ j ≠ 0).card ≤ 1 := by
  simp only [IsC4Free, Finset.card_le_one, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h i₁ i₂ hi j₁ hj₁ j₂ hj₂
    by_contra hne
    rcases h i₁ i₂ hi j₁ j₂ hne with h' | h' | h' | h'
    · exact hj₁.1 h'
    · exact hj₂.1 h'
    · exact hj₁.2 h'
    · exact hj₂.2 h'
  · intro h i₁ i₂ hi j₁ j₂ hj
    by_contra hc
    simp only [not_or] at hc
    exact hj (h i₁ i₂ hi j₁ ⟨hc.1, hc.2.2.1⟩ j₂ ⟨hc.2.1, hc.2.2.2⟩)

/-! ### Degrees and deficiencies -/

/-- Degree of the row vertex `i`. -/
def rowDeg (A : Matrix (Fin n) (Fin n) ℕ) (i : Fin n) : ℕ := ∑ j, A i j

/-- Degree of the column vertex `j`. -/
def colDeg (A : Matrix (Fin n) (Fin n) ℕ) (j : Fin n) : ℕ := ∑ i, A i j

/-- `D₊ = Σ_{deg v ≤ 3} (3 - deg v)` over all `2n` vertices (truncated subtraction). -/
def defPlus (A : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  ∑ i, (3 - rowDeg A i) + ∑ j, (3 - colDeg A j)

/-- `D₋ = Σ_{deg v ≥ 4} (deg v - 3)` over all `2n` vertices (truncated subtraction). -/
def defMinus (A : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  ∑ i, (rowDeg A i - 3) + ∑ j, (colDeg A j - 3)

/-- The total deficiency `D = Σ_v (3 - deg v) = D₊ - D₋` equals `6n - 2e`. -/
theorem defPlus_sub_defMinus (A : Matrix (Fin n) (Fin n) ℕ) :
    (defPlus A : ℤ) - defMinus A = 6 * n - 2 * numOnes A := by
  have key : ∀ d : ℕ, ((3 - d : ℕ) : ℤ) - ((d - 3 : ℕ) : ℤ) = 3 - (d : ℤ) := fun d => by omega
  have hr : ∑ i, rowDeg A i = numOnes A := rfl
  have hc : ∑ j, colDeg A j = numOnes A := Finset.sum_comm
  calc (defPlus A : ℤ) - defMinus A
      = ∑ i, (((3 - rowDeg A i : ℕ) : ℤ) - ((rowDeg A i - 3 : ℕ) : ℤ)) +
          ∑ j, (((3 - colDeg A j : ℕ) : ℤ) - ((colDeg A j - 3 : ℕ) : ℤ)) := by
        simp only [defPlus, defMinus, Nat.cast_add, Nat.cast_sum, Finset.sum_sub_distrib]
        ring
    _ = ∑ i, (3 - (rowDeg A i : ℤ)) + ∑ j, (3 - (colDeg A j : ℤ)) := by simp only [key]
    _ = 6 * n - 2 * numOnes A := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_sum, hr, hc, nsmul_eq_mul]
        ring

/-! ### Theorem A in integer form -/

/-- The inequality of Theorem A for order `n`, `e` ones and permanent `p`, in integer form:
`p ≤ 2^(n - e/3) · 24^((e - 2n)/7)` raised to the 21st power, the factor `24^(3(2n - e))` moved
to the left when `e < 2n` (truncated subtraction makes one of the two `24`-powers equal to 1). -/
def ABWBound (n e p : ℕ) : Prop :=
  p ^ 21 * 2 ^ (7 * e) * 24 ^ (3 * (2 * n - e)) ≤ 2 ^ (21 * n) * 24 ^ (3 * (e - 2 * n))

instance (n e p : ℕ) : Decidable (ABWBound n e p) := by unfold ABWBound; infer_instance

/-- **Theorem A** (the strong form of the Araújo–Balogh–Wang conjecture), integer statement.
This is the target of the formalization; it is *not* proved in this file. -/
def TheoremA : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ), IsZeroOne A → IsC4Free A →
    ABWBound n (numOnes A) A.permanent

/-- The integer form of Theorem A's inequality is equivalent to the real-exponent form
`p ≤ 2^(n - e/3) · 24^((e - 2n)/7)`. -/
theorem abwBound_iff_real (n e p : ℕ) :
    ABWBound n e p ↔
      (p : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - e / 3) * (24 : ℝ) ^ (((e : ℝ) - 2 * n) / 7) := by
  set X : ℝ := (2 : ℝ) ^ ((n : ℝ) - e / 3) * (24 : ℝ) ^ (((e : ℝ) - 2 * n) / 7) with hX
  have hXpos : 0 < X := by positivity
  have hab : ((e - 2 * n : ℕ) : ℝ) = (e : ℝ) - 2 * n + ((2 * n - e : ℕ) : ℝ) := by
    rcases le_total e (2 * n) with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
  have h2 : ((2 : ℝ) ^ ((n : ℝ) - e / 3)) ^ 21 * (2 : ℝ) ^ (7 * e) = (2 : ℝ) ^ (21 * n) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 21, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast 2 (7 * e), ← Real.rpow_add (by norm_num),
      ← Real.rpow_natCast 2 (21 * n)]
    congr 1; push_cast; ring
  have h24 : ((24 : ℝ) ^ (((e : ℝ) - 2 * n) / 7)) ^ 21 * (24 : ℝ) ^ (3 * (2 * n - e)) =
      (24 : ℝ) ^ (3 * (e - 2 * n)) := by
    rw [← Real.rpow_natCast ((24 : ℝ) ^ _) 21, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast 24 (3 * (2 * n - e)), ← Real.rpow_add (by norm_num),
      ← Real.rpow_natCast 24 (3 * (e - 2 * n))]
    congr 1; push_cast; rw [hab]; ring
  have hX21 : X ^ 21 * ((2 : ℝ) ^ (7 * e) * (24 : ℝ) ^ (3 * (2 * n - e))) =
      (2 : ℝ) ^ (21 * n) * (24 : ℝ) ^ (3 * (e - 2 * n)) := by
    rw [hX, mul_pow, ← h2, ← h24]; ring
  have hK : (0 : ℝ) < (2 : ℝ) ^ (7 * e) * (24 : ℝ) ^ (3 * (2 * n - e)) := by positivity
  rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg p) hXpos.le (by norm_num : (21 : ℕ) ≠ 0),
    ← mul_le_mul_right hK, hX21, ABWBound, ← Nat.cast_le (α := ℝ)]
  push_cast
  rw [mul_assoc]

/-- **Corollary** (Conjecture 2 of Araújo–Balogh–Wang): a C4-free 0-1 matrix of order `n` with at
most `3n` ones has permanent at most `24^(n/7)`, i.e. `(perm A)^7 ≤ 24^n`. -/
def ABWConjecture2 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ), IsZeroOne A → IsC4Free A → numOnes A ≤ 3 * n →
    A.permanent ^ 7 ≤ 24 ^ n

/-- The bound of Theorem A implies `p^7 ≤ 24^n` when `e ≤ 3n`. -/
theorem pow_seven_le_of_abwBound {n e p : ℕ} (he : e ≤ 3 * n) (h : ABWBound n e p) :
    p ^ 7 ≤ 24 ^ n := by
  have key : 2 ^ (21 * n) * 24 ^ (3 * (e - 2 * n)) ≤
      24 ^ (3 * n) * (2 ^ (7 * e) * 24 ^ (3 * (2 * n - e))) := by
    obtain ⟨s, hs⟩ : ∃ s, 3 * n = e + s := ⟨3 * n - e, by omega⟩
    have h1 : 21 * n = 7 * e + 7 * s := by omega
    have h2 : 3 * (e - 2 * n) + 3 * s = 3 * n + 3 * (2 * n - e) := by omega
    calc 2 ^ (21 * n) * 24 ^ (3 * (e - 2 * n))
        = 2 ^ (7 * e) * (2 ^ 7) ^ s * 24 ^ (3 * (e - 2 * n)) := by rw [h1, pow_add, ← pow_mul]
      _ ≤ 2 ^ (7 * e) * (24 ^ 3) ^ s * 24 ^ (3 * (e - 2 * n)) := by
          gcongr 2 ^ (7 * e) * ?_ * 24 ^ (3 * (e - 2 * n))
          exact Nat.pow_le_pow_left (by norm_num) s
      _ = 2 ^ (7 * e) * 24 ^ (3 * (e - 2 * n) + 3 * s) := by rw [← pow_mul, pow_add]; ring
      _ = 24 ^ (3 * n) * (2 ^ (7 * e) * 24 ^ (3 * (2 * n - e))) := by rw [h2, pow_add]; ring
  have h21 : p ^ 21 ≤ 24 ^ (3 * n) := by
    have hK : 0 < 2 ^ (7 * e) * 24 ^ (3 * (2 * n - e)) := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hK
    calc p ^ 21 * (2 ^ (7 * e) * 24 ^ (3 * (2 * n - e)))
        = p ^ 21 * 2 ^ (7 * e) * 24 ^ (3 * (2 * n - e)) := by ring
      _ ≤ 2 ^ (21 * n) * 24 ^ (3 * (e - 2 * n)) := h
      _ ≤ 24 ^ (3 * n) * (2 ^ (7 * e) * 24 ^ (3 * (2 * n - e))) := key
  rw [← Nat.pow_le_pow_iff_left (by norm_num : (3 : ℕ) ≠ 0), ← pow_mul, ← pow_mul,
    mul_comm n 3]
  exact h21

/-- Theorem A implies the ABW conjecture. -/
theorem abwConjecture2_of_theoremA (hA : TheoremA) : ABWConjecture2 :=
  fun n A h01 hc4 he => pow_seven_le_of_abwBound he (hA n A h01 hc4)

/-! ### The constants of the potential -/

/-- `μ = 24^(1/14)`. -/
noncomputable def μ : ℝ := (24 : ℝ) ^ ((1 : ℝ) / 14)

/-- `θ = 22/25`. -/
noncomputable def θ : ℝ := 22 / 25

/-- `θ₀ = 108^(-1/42)`. -/
noncomputable def θ₀ : ℝ := (108 : ℝ) ^ ((-1 : ℝ) / 42)

/-- The class bound `c* = μ² / (3θ⁴)` of the class 𝒞₁. -/
noncomputable def cStar : ℝ := μ ^ 2 / (3 * θ ^ 4)

theorem μ_pos : 0 < μ := by unfold μ; positivity

theorem θ_pos : 0 < θ := by unfold θ; norm_num

theorem θ₀_pos : 0 < θ₀ := by unfold θ₀; positivity

theorem μ_pow_fourteen : μ ^ 14 = 24 := by
  rw [μ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

/-- `μ^42 = 24^3`. -/
theorem μ_pow_42 : μ ^ 42 = 24 ^ 3 := by
  rw [show 42 = 14 * 3 by norm_num, pow_mul, μ_pow_fourteen]

/-- `θ₀^42 = 1/108`. -/
theorem θ₀_pow_42 : θ₀ ^ 42 = 1 / 108 := by
  rw [θ₀, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num [Real.rpow_neg_one]

/-- `θ₀^(-42) = 108`. -/
theorem θ₀_zpow_neg_42 : θ₀ ^ (-42 : ℤ) = 108 := by
  rw [zpow_neg, show (42 : ℤ) = ((42 : ℕ) : ℤ) by norm_num, zpow_natCast, θ₀_pow_42]; norm_num

/-- `θ₀ = (2 μ⁻⁶)^(1/6)`, i.e. `(μ θ₀)^6 = 2` (from `24³ = 2⁷ · 108`). -/
theorem μ_mul_θ₀_pow_six : (μ * θ₀) ^ 6 = 2 := by
  have h0 : 0 ≤ μ * θ₀ := (mul_pos μ_pos θ₀_pos).le
  rw [← pow_left_inj₀ (by positivity) (by norm_num) (by norm_num : (7 : ℕ) ≠ 0), ← pow_mul,
    show 6 * 7 = 42 by norm_num, mul_pow, μ_pow_42, θ₀_pow_42]
  norm_num

/-- `μ² = 6 θ₀¹²` (from `24 · 108² = 6⁷`); equivalently `μ⁻² θ₀¹² = 1/6`. -/
theorem μ_sq_eq : μ ^ 2 = 6 * θ₀ ^ 12 := by
  have h0 := θ₀_pos
  rw [← pow_left_inj₀ (by positivity) (by positivity) (by norm_num : (7 : ℕ) ≠ 0), ← pow_mul,
    show 2 * 7 = 14 by norm_num, μ_pow_fourteen, mul_pow, ← pow_mul,
    show 12 * 7 = 42 * 2 by norm_num, pow_mul, θ₀_pow_42]
  norm_num

/-- `θ < θ₀`, i.e. `108 · 22^42 < 25^42`. -/
theorem θ_lt_θ₀ : θ < θ₀ := by
  rw [← pow_lt_pow_iff_left₀ θ_pos.le θ₀_pos.le (by norm_num : (42 : ℕ) ≠ 0), θ₀_pow_42, θ]
  norm_num

/-- `c* < 1`, i.e. `24³ · 25^84 < 3^21 · 22^84`. -/
theorem cStar_lt_one : cStar < 1 := by
  have hθ := θ_pos
  rw [cStar, div_lt_one (by positivity),
    ← pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (21 : ℕ) ≠ 0),
    ← pow_mul, show 2 * 21 = 42 by norm_num, μ_pow_42, θ]
  norm_num

theorem cStar_pos : 0 < cStar := by
  have := μ_pos; have := θ_pos; unfold cStar; positivity

/-- The integer facts behind the constants. -/
theorem constants_integer_facts :
    (24 : ℕ) ^ 3 = 2 ^ 7 * 108 ∧ 24 * 108 ^ 2 = 6 ^ 7 ∧ 108 * 22 ^ 42 < 25 ^ 42 ∧
      24 ^ 3 * 25 ^ 84 < 3 ^ 21 * 22 ^ 84 := by
  norm_num

/-! ### The potential and the exceptional test -/

/-- The potential `Ψ(H) = μ^|V| ∏_v ψ(deg v) = μ^(2n) θ^D₊ θ₀^(-D₋)`, where `ψ(d) = θ^(3-d)` for
`d ≤ 3` and `ψ(d) = θ₀^(3-d)` for `d ≥ 4`. -/
noncomputable def Ψ (A : Matrix (Fin n) (Fin n) ℕ) : ℝ :=
  μ ^ (2 * n) * θ ^ defPlus A / θ₀ ^ defMinus A

/-- The potential ratio `h(H) = pm(H)/Ψ(H)`. -/
noncomputable def hRatio (A : Matrix (Fin n) (Fin n) ℕ) : ℝ := A.permanent / Ψ A

/-- The exceptional test `h > c*` for a graph with classes of size `n`, permanent `p` and
deficiencies `D₊ = Dp`, `D₋ = Dm`, as an exact integer inequality: the 42nd power of
`μ^(2n+2) θ^D₊ < 3 θ⁴ θ₀^D₋ p`, cleared of denominators. -/
def ExcTest (n p Dp Dm : ℕ) : Prop :=
  24 ^ (6 * n + 6) * 108 ^ Dm * 22 ^ (42 * Dp) * 25 ^ 168 < (3 * p) ^ 42 * 25 ^ (42 * Dp) * 22 ^ 168

instance (n p Dp Dm : ℕ) : Decidable (ExcTest n p Dp Dm) := by unfold ExcTest; infer_instance

/-- The exceptional test in rational form:
`24^(6n+6) · 108^D₋ · (22/25)^(42(D₊ - 4)) < (3p)^42`. -/
def ExcTestQ (n p Dp Dm : ℕ) : Prop :=
  (24 : ℚ) ^ (6 * n + 6) * 108 ^ Dm * (22 / 25 : ℚ) ^ (42 * ((Dp : ℤ) - 4)) < ((3 * p : ℕ) : ℚ) ^ 42

theorem excTest_iff_excTestQ (n p Dp Dm : ℕ) : ExcTest n p Dp Dm ↔ ExcTestQ n p Dp Dm := by
  have hz : (22 / 25 : ℚ) ^ (42 * ((Dp : ℤ) - 4)) =
      (22 : ℚ) ^ (42 * Dp) * 25 ^ 168 / (25 ^ (42 * Dp) * 22 ^ 168) := by
    rw [show 42 * ((Dp : ℤ) - 4) = ((42 * Dp : ℕ) : ℤ) - ((168 : ℕ) : ℤ) by push_cast; ring,
      zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, div_pow, div_pow]
    field_simp
  have hK : (0 : ℚ) < 25 ^ (42 * Dp) * 22 ^ 168 := by positivity
  have hLK : (24 : ℚ) ^ (6 * n + 6) * 108 ^ Dm * (22 / 25 : ℚ) ^ (42 * ((Dp : ℤ) - 4)) *
      (25 ^ (42 * Dp) * 22 ^ 168) = 24 ^ (6 * n + 6) * 108 ^ Dm * 22 ^ (42 * Dp) * 25 ^ 168 := by
    rw [hz]; field_simp; ring
  unfold ExcTestQ
  rw [← mul_lt_mul_right hK, hLK]
  unfold ExcTest
  rw [← Nat.cast_lt (α := ℚ)]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]

/-- The integer exceptional test is exactly `c* < p / (μ^(2n) θ^D₊ θ₀^(-D₋))`. -/
theorem cStar_lt_iff_excTest (n p Dp Dm : ℕ) :
    cStar < (p : ℝ) / (μ ^ (2 * n) * θ ^ Dp / θ₀ ^ Dm) ↔ ExcTest n p Dp Dm := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have hΨ : 0 < μ ^ (2 * n) * θ ^ Dp / θ₀ ^ Dm := by positivity
  have step1 : cStar < (p : ℝ) / (μ ^ (2 * n) * θ ^ Dp / θ₀ ^ Dm) ↔
      μ ^ (2 * n + 2) * θ ^ Dp < 3 * θ ^ 4 * θ₀ ^ Dm * p := by
    rw [lt_div_iff₀ hΨ, cStar, div_mul_div_comm, div_lt_iff₀ (by positivity), pow_add]
    constructor <;> intro h <;> linarith
  rw [step1, ← pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (42 : ℕ) ≠ 0)]
  have l : (μ ^ (2 * n + 2) * θ ^ Dp) ^ 42 = (24 : ℝ) ^ (6 * n + 6) * (22 / 25) ^ (42 * Dp) := by
    rw [show (μ ^ (2 * n + 2) * θ ^ Dp) ^ 42 = (μ ^ 42) ^ (2 * n + 2) * θ ^ (42 * Dp) by ring,
      μ_pow_42, θ, ← pow_mul]
    ring
  have r : (3 * θ ^ 4 * θ₀ ^ Dm * p) ^ 42 =
      3 ^ 42 * (22 / 25 : ℝ) ^ 168 * (1 / 108) ^ Dm * (p : ℝ) ^ 42 := by
    rw [show (3 * θ ^ 4 * θ₀ ^ Dm * p) ^ 42 = 3 ^ 42 * θ ^ 168 * (θ₀ ^ 42) ^ Dm * (p : ℝ) ^ 42 by
      ring, θ₀_pow_42, θ]
  rw [l, r]
  have hK : (0 : ℝ) < 25 ^ (42 * Dp) * 25 ^ 168 * 108 ^ Dm := by positivity
  rw [← mul_lt_mul_right hK]
  have e1 : (24 : ℝ) ^ (6 * n + 6) * (22 / 25) ^ (42 * Dp) * (25 ^ (42 * Dp) * 25 ^ 168 * 108 ^ Dm) =
      24 ^ (6 * n + 6) * 108 ^ Dm * 22 ^ (42 * Dp) * 25 ^ 168 := by
    rw [div_pow]; field_simp; ring
  have e2 : 3 ^ 42 * (22 / 25 : ℝ) ^ 168 * (1 / 108) ^ Dm * (p : ℝ) ^ 42 *
      (25 ^ (42 * Dp) * 25 ^ 168 * 108 ^ Dm) = (3 * p) ^ 42 * 25 ^ (42 * Dp) * 22 ^ 168 := by
    rw [div_pow, one_div_pow]; field_simp; ring
  rw [e1, e2]
  unfold ExcTest
  rw [← Nat.cast_lt (α := ℝ)]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- For a matrix `A`, the exceptional test is exactly `c* < h(A)`. -/
theorem cStar_lt_hRatio_iff (A : Matrix (Fin n) (Fin n) ℕ) :
    cStar < hRatio A ↔ ExcTest n A.permanent (defPlus A) (defMinus A) :=
  cStar_lt_iff_excTest n _ _ _

/-- `hE = 1.1031`, the bound for the potential ratio on the exceptional set used by the
certificate scripts (the largest value is `h(C₆) = 1.10309994`). -/
noncomputable def hE : ℝ := 1.1031

/-- The upper test `h ≤ a/b` for a graph with classes of size `n`, permanent `p` and deficiencies
`D₊ = Dp`, `D₋ = Dm`, as an exact integer inequality (42nd powers of `b p θ₀^D₋ ≤ a μ^(2n) θ^D₊`). -/
def HUpper (n p Dp Dm a b : ℕ) : Prop :=
  (b * p) ^ 42 * 25 ^ (42 * Dp) ≤ a ^ 42 * 24 ^ (6 * n) * 108 ^ Dm * 22 ^ (42 * Dp)

instance (n p Dp Dm a b : ℕ) : Decidable (HUpper n p Dp Dm a b) := by
  unfold HUpper; infer_instance

theorem le_div_iff_hUpper (n p Dp Dm a b : ℕ) (hb : 0 < b) :
    (p : ℝ) / (μ ^ (2 * n) * θ ^ Dp / θ₀ ^ Dm) ≤ a / b ↔ HUpper n p Dp Dm a b := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have e : (p : ℝ) / (μ ^ (2 * n) * θ ^ Dp / θ₀ ^ Dm) = p * θ₀ ^ Dm / (μ ^ (2 * n) * θ ^ Dp) := by
    field_simp
  rw [e, div_le_div_iff₀ (by positivity) hb',
    ← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (42 : ℕ) ≠ 0)]
  have l : (p * θ₀ ^ Dm * b) ^ 42 = ((b * p : ℕ) : ℝ) ^ 42 * (1 / 108) ^ Dm := by
    rw [show (p * θ₀ ^ Dm * b) ^ 42 = ((b : ℝ) * p) ^ 42 * (θ₀ ^ 42) ^ Dm by ring, θ₀_pow_42]
    push_cast; ring
  have r : ((a : ℝ) * (μ ^ (2 * n) * θ ^ Dp)) ^ 42 =
      (a : ℝ) ^ 42 * 24 ^ (6 * n) * (22 / 25) ^ (42 * Dp) := by
    rw [show ((a : ℝ) * (μ ^ (2 * n) * θ ^ Dp)) ^ 42 = (a : ℝ) ^ 42 * (μ ^ 42) ^ (2 * n) *
      θ ^ (42 * Dp) by ring, μ_pow_42, θ, ← pow_mul]
    ring
  rw [l, r]
  have hK : (0 : ℝ) < 108 ^ Dm * 25 ^ (42 * Dp) := by positivity
  rw [← mul_le_mul_right hK]
  have e1 : ((b * p : ℕ) : ℝ) ^ 42 * (1 / 108) ^ Dm * (108 ^ Dm * 25 ^ (42 * Dp)) =
      ((b * p : ℕ) : ℝ) ^ 42 * 25 ^ (42 * Dp) := by
    rw [one_div_pow]; field_simp; ring
  have e2 : (a : ℝ) ^ 42 * 24 ^ (6 * n) * (22 / 25) ^ (42 * Dp) * (108 ^ Dm * 25 ^ (42 * Dp)) =
      (a : ℝ) ^ 42 * 24 ^ (6 * n) * 108 ^ Dm * 22 ^ (42 * Dp) := by
    rw [div_pow]; field_simp; ring
  rw [e1, e2]
  unfold HUpper
  rw [← Nat.cast_le (α := ℝ)]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- For a matrix `A`, `h(A) ≤ a/b` is exactly the integer test `HUpper`. -/
theorem hRatio_le_iff_hUpper (A : Matrix (Fin n) (Fin n) ℕ) (a b : ℕ) (hb : 0 < b) :
    hRatio A ≤ a / b ↔ HUpper n A.permanent (defPlus A) (defMinus A) a b :=
  le_div_iff_hUpper n _ _ _ a b hb

/-! ### From the potential to Theorem A -/

/-- `θ₀ = 24^(-1/14) · 2^(1/6)` (from `108 = 24³/2⁷`). -/
theorem θ₀_eq_rpow : θ₀ = (24 : ℝ) ^ ((-1 : ℝ) / 14) * (2 : ℝ) ^ ((1 : ℝ) / 6) := by
  have h1 : (0 : ℝ) ≤ (24 : ℝ) ^ ((-1 : ℝ) / 14) * (2 : ℝ) ^ ((1 : ℝ) / 6) := by positivity
  rw [← pow_left_inj₀ θ₀_pos.le h1 (by norm_num : (42 : ℕ) ≠ 0), θ₀_pow_42, mul_pow,
    ← Real.rpow_natCast ((24 : ℝ) ^ _) 42, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((2 : ℝ) ^ _) 42, ← Real.rpow_mul (by norm_num),
    show (-1 : ℝ) / 14 * ((42 : ℕ) : ℝ) = ((-3 : ℤ) : ℝ) by push_cast; norm_num,
    show (1 : ℝ) / 6 * ((42 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by push_cast; norm_num,
    Real.rpow_intCast, Real.rpow_natCast]
  norm_num

/-- The right side of Theorem A equals `μ^(2n) θ₀^D` with `D = 6n - 2e`. -/
theorem bound_eq_μ_θ₀ (n e : ℕ) :
    μ ^ (2 * n) * θ₀ ^ ((6 * n : ℤ) - 2 * e) =
      (2 : ℝ) ^ ((n : ℝ) - e / 3) * (24 : ℝ) ^ (((e : ℝ) - 2 * n) / 7) := by
  rw [θ₀_eq_rpow, mul_zpow, ← Real.rpow_intCast ((24 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_intCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num), μ,
    ← Real.rpow_natCast ((24 : ℝ) ^ _), ← Real.rpow_mul (by norm_num), ← mul_assoc,
    ← Real.rpow_add (by norm_num), mul_comm]
  congr 2 <;> push_cast <;> ring

/-- `Ψ(A) ≤ μ^(2n) θ₀^(D₊ - D₋)` since `θ ≤ θ₀`; the right side is Theorem A's bound. -/
theorem Ψ_le_bound (A : Matrix (Fin n) (Fin n) ℕ) :
    Ψ A ≤ (2 : ℝ) ^ ((n : ℝ) - numOnes A / 3) * (24 : ℝ) ^ (((numOnes A : ℝ) - 2 * n) / 7) := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  rw [← bound_eq_μ_θ₀, ← defPlus_sub_defMinus, zpow_sub₀ hθ₀.ne', zpow_natCast, zpow_natCast, Ψ,
    mul_div_assoc]
  gcongr
  exact θ_lt_θ₀.le

/-- If `h(A) ≤ 1` (in particular if `h(A) ≤ c*`), then `A` satisfies Theorem A's bound. -/
theorem abwBound_of_hRatio_le_one (A : Matrix (Fin n) (Fin n) ℕ) (h : hRatio A ≤ 1) :
    ABWBound n (numOnes A) A.permanent := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have hΨ : 0 < Ψ A := by unfold Ψ; positivity
  rw [abwBound_iff_real]
  rw [hRatio, div_le_one hΨ] at h
  exact h.trans (Ψ_le_bound A)

end ABW
