import ABWDetC4Free
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Milestone 6: the spectral lemma for regular 0-1 matrices (degrees 4 and 3)

**Lemma, `d = 4`** (`Spectral.det_sq_le_of_fourRegular`). Let `N` be a 0-1 matrix of order `n`
whose rows and columns all sum to 4. Then `(det N)² ≤ (288/77)^n`, i.e. `|det N| ≤ 1.93398^n`.

**Lemma, `d = 3`** (`Spectral.det_pow_fourteen_le_of_cubic`, exact). If all line sums are 3, then
`(det N)^14 ≤ 576^n`, i.e. `|det N| ≤ 24^{n/7}`. Equality holds for the Fano plane.

**Consequence in the induction** (`IHBoundD_one_of_fourRegular`, `IHBoundD_one_of_cubic`,
`IHBoundD_one_of_reg`). Every graph with all degrees 4, or all degrees 3, satisfies
`|det H| ≤ Ψ(H)`:
* for degree 4, `Ψ = (μ/θ₀)^{2n}` and `288/77 ≤ (μ/θ₀)⁴ ≈ 3.8727` (`Spectral.rate_le`);
* for degree 3, `Ψ = μ^{2n} = 24^{2n/14}` (`μ^14 = 24`).

This needs no induction hypothesis, no connectivity and no `C₄` assumption. So the determinant step
never has to treat regular graphs of degree 3 or 4:
* `connStepD_of_c4_not_former_not_fourReg` excludes the 4-regular graphs;
* `connStepD_of_c4_not_former_not_reg` excludes both degrees;
* `theoremDet_of_c4Step_not_reg` and `brConjecture_of_c4Step_not_reg` give the final statements.

In the permanent library these were the cases Q0 (`step_cubic`) and the depth-3 certificate
(`step_four_regular`), and both used `C₄`-freeness.

**Proof.** Let `B = N Nᵀ` over `ℝ`, with eigenvalues `λ_i` (`Matrix.IsHermitian.eigenvalues`) and
eigenvector matrix `U` (`eigenvectorUnitary`). For any degree `d`
(`Spectral.exists_eigenvalues_of_regular`):
* `det B = (det N)² = ∏ λ_i` (`det_eq_prod_eigenvalues`), and `λ_i ≥ 0` (`B` is positive
  semidefinite).
* `λ_i ≤ d²`: `λ_i = Σ_{j,k} B_jk U_ji U_ki` (`star_mul_self_mul_eq_diagonal`), and the Schur test
  `quad_le_of_sums` (`2uv ≤ u² + v²`, `B ≥ 0`, all row and column sums of `B` equal `d²`).
* `Σ λ_i = tr B = dn` and `Σ λ_i² = tr B² = Σ_{j,k} c_jk² ≥ (2d² − d)n` (`trace_eq_sum_eigenvalues`,
  `trace_mul_self_eq_sum`, from the spectral theorem). Here `c_jk = |N(j) ∩ N(k)|` is the co-degree
  (`coDeg`). It has `c_jj = d`, row sums `d²` and `c² ≥ c` (`sum_coDeg_sq`).

Then a quadratic upper bound for `log` on `(0, d²]` turns the two moments into a bound on `Σ log λ_i`.

**`d = 4`** (`le_three_mul_exp_g`, `prod_le_of_moments`).
* The bound is `x ≤ 3 e^{g(x)}` on `[0, 16]`, with `g(x) = (x−3)/3 − (x−3)²/96`, i.e.
  `log x ≤ log 3 + (x−3)/3 − (x−3)²/96`. It is tangent at 3, and the derivative of the difference
  is `(x−3)(16−x)/(48x)`.
* The Lean proof needs no calculus:
  - on `[0, 3]`, `e^g = (e^{g/2})² ≥ (1 + g/2)²`;
  - on `[3, 16]`, `e^g ≥ 1 + g + g²/2`;

  and both end in polynomial inequalities.
* `Σ g(λ_i) ≤ 19n/96`, and `e^{19/96} ≤ 96/77`, so `∏ λ_i ≤ (288/77)^n`.
* The informal proof's optimal coefficient `(log 16 − log 3 − 13/3)/169` gives the rate `1.8473`;
  `−1/96` gives `1.9340`, still below the potential rate `(μ/θ₀)² ≈ 1.96790`.

**`d = 3`** (`log_le_q₃`, `prod_pow_seven_le_of_moments_three`).
* The bound is `log x ≤ q₃(x) = log 2 + (x−2)/2 + c₃(x−2)²` on `(0, 9]`, with
  `c₃ = (log(9/2) − 7/2)/49 ≈ −0.040733`. The quadratic is tangent to `log` at 2 and meets it at 9.
* The bound is tight (Fano), so the Lean proof is calculus. `f = q₃ − log` has derivative
  `(x−2)(1 + 4c₃x)/(2x)` (`hasDerivAt_q₃_sub_log`). It is antitone on `(0, 2]`, monotone on
  `[2, x*]` and antitone on `[x*, 9]`, where `x* = −1/(4c₃) ≈ 6.14`. Also `f(2) = f(9) = 0`.
* `Σ q₃(λ_i) ≤ n(log 2 + 1/2 + 7c₃) = (n/7) log 576`, so `(∏ λ_i)^7 ≤ 576^n`.

**Integer forms.**
* `det_sq_le_of_fourRegularZ`: `77^n (det A)² ≤ 288^n`; `abs_det_le_of_fourRegularZ`:
  `|det A| ≤ 1.9679^n`.
* `det_pow_seven_le_of_cubicZ`: `det A^7 ≤ 24^n`, the Bruhn–Rautenbach bound for 3-regular matrices.
-/

open Matrix Finset Set

set_option linter.unusedSectionVars false

namespace ABW

namespace Spectral

/-! ### `d = 4`: the scalar inequality -/

/-- The exponent `g(x) = (x − 3)/3 − (x − 3)²/96` of the pointwise bound `x ≤ 3 e^{g(x)}`. -/
noncomputable def g (x : ℝ) : ℝ := (x - 3) / 3 - (x - 3) ^ 2 / 96

theorem g_eq (x : ℝ) : g x = 19 / 48 * x - 1 / 96 * x ^ 2 - 35 / 32 := by unfold g; ring

/-- **The pointwise bound** `x ≤ 3 e^{g(x)}` on `[0, 16]`, i.e.
`log x ≤ log 3 + (x − 3)/3 − (x − 3)²/96` for `0 < x ≤ 16`. -/
theorem le_three_mul_exp_g {x : ℝ} (h0 : 0 ≤ x) (h16 : x ≤ 16) : x ≤ 3 * Real.exp (g x) := by
  rcases le_total x 3 with h3 | h3
  · -- `x ≤ 3`: `e^g = (e^{g/2})² ≥ (1 + g/2)²`, and `1 + g/2 ≥ 0`
    have hs : 0 ≤ 3 - x := by linarith
    have hy : 0 ≤ 1 + g x / 2 := by unfold g; nlinarith [mul_nonneg hs h0]
    have h1 : (1 + g x / 2) ^ 2 ≤ Real.exp (g x) := by
      have he : Real.exp (g x / 2) ^ 2 = Real.exp (g x) := by
        rw [sq, ← Real.exp_add, add_halves]
      rw [← he]
      exact pow_le_pow_left₀ hy (by linarith [Real.add_one_le_exp (g x / 2)]) 2
    -- `3(1 + g/2)² − x = 5s²/96 + s³/192 + s⁴/12288` with `s = 3 − x`
    have h2 : x ≤ 3 * (1 + g x / 2) ^ 2 := by
      unfold g; nlinarith [sq_nonneg (3 - x), pow_nonneg hs 3, pow_nonneg hs 4]
    linarith
  · -- `3 ≤ x ≤ 16`: `g ≥ 0` and `e^g ≥ 1 + g + g²/2`
    have hh : 0 ≤ x - 3 := by linarith
    have hg : 0 ≤ g x := by unfold g; nlinarith [mul_nonneg hh (by linarith : (0:ℝ) ≤ 35 - x)]
    have h1 := Real.quadratic_le_exp_of_nonneg hg
    -- `3(1 + g + g²/2) − x = h²((16 − x)(54 − x) + 169)/6144` with `h = x − 3`
    have h2 : x ≤ 3 * (1 + g x + g x ^ 2 / 2) := by
      unfold g
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (x - 3)) (by linarith : (0:ℝ) ≤ 16 - x))
        (by linarith : (0:ℝ) ≤ 54 - x), sq_nonneg (x - 3)]
    linarith

/-- `e^{19/96} ≤ 96/77`, from `1 − x ≤ e^{−x}`. -/
theorem exp_19_96_le : Real.exp (19 / 96) ≤ 96 / 77 := by
  have h1 : Real.exp (19 / 96) * Real.exp (-(19 / 96)) = 1 := by
    rw [← Real.exp_add]; norm_num
  have h2 := Real.add_one_le_exp (-(19 / 96 : ℝ))
  have h3 := Real.exp_pos (19 / 96 : ℝ)
  nlinarith

/-- **The eigenvalue inequality, `d = 4`.** Reals `0 ≤ λ_i ≤ 16` (`i` in a type with `n`
elements) with `Σ λ_i = 4n` and `Σ λ_i² ≥ 28n` have `∏ λ_i ≤ (288/77)^n`. -/
theorem prod_le_of_moments {m : Type*} [Fintype m] (l : m → ℝ) (h0 : ∀ i, 0 ≤ l i)
    (h16 : ∀ i, l i ≤ 16) (h1 : ∑ i, l i = 4 * Fintype.card m)
    (h2 : 28 * (Fintype.card m : ℝ) ≤ ∑ i, l i ^ 2) :
    ∏ i, l i ≤ (288 / 77) ^ Fintype.card m := by
  set n := Fintype.card m
  have hsum : ∑ i, g (l i) ≤ n * (19 / 96) := by
    have : ∑ i, g (l i) = 19 / 48 * ∑ i, l i - 1 / 96 * ∑ i, l i ^ 2 - 35 / 32 * n := by
      simp only [g_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      ring
    rw [this, h1]; nlinarith
  calc ∏ i, l i ≤ ∏ i, (3 * Real.exp (g (l i))) :=
        Finset.prod_le_prod (fun i _ => h0 i) (fun i _ => le_three_mul_exp_g (h0 i) (h16 i))
    _ = 3 ^ n * Real.exp (∑ i, g (l i)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Real.exp_sum]
    _ ≤ 3 ^ n * Real.exp (n * (19 / 96)) := by gcongr
    _ = 3 ^ n * Real.exp (19 / 96) ^ n := by rw [Real.exp_nat_mul]
    _ ≤ 3 ^ n * (96 / 77) ^ n := by gcongr; exact exp_19_96_le
    _ = (288 / 77) ^ n := by rw [← mul_pow]; norm_num

/-! ### `d = 3`: the scalar inequality (exact) -/

/-- The curvature `c₃ = (log(9/2) − 7/2)/49 ≈ −0.040733` of the quadratic `q₃`. -/
noncomputable def c₃ : ℝ := (Real.log (9 / 2) - 7 / 2) / 49

/-- `q₃(x) = log 2 + (x − 2)/2 + c₃ (x − 2)²`: tangent to `log` at 2, equal to it at 9. -/
noncomputable def q₃ (x : ℝ) : ℝ := Real.log 2 + (x - 2) / 2 + c₃ * (x - 2) ^ 2

theorem q₃_eq (x : ℝ) : q₃ x = (Real.log 2 - 1 + 4 * c₃) + (1 / 2 - 4 * c₃) * x + c₃ * x ^ 2 := by
  unfold q₃; ring

theorem log_nine_halves_pos : 0 < Real.log (9 / 2) := Real.log_pos (by norm_num)

theorem log_nine_halves_lt_two : Real.log (9 / 2) < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2)
  linarith

theorem c₃_neg : c₃ < 0 := by unfold c₃; have := log_nine_halves_lt_two; linarith
theorem c₃_gt : -1 / 8 < c₃ := by unfold c₃; have := log_nine_halves_pos; linarith
theorem c₃_lt : c₃ < -1 / 36 := by unfold c₃; have := log_nine_halves_lt_two; linarith

/-- The derivative of `f = q₃ − log`: `1/2 + 2c₃(x − 2) − 1/x = (x − 2)(1 + 4c₃x)/(2x)`. -/
theorem hasDerivAt_q₃_sub_log {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => q₃ y - Real.log y) ((x - 2) * (1 + 4 * c₃ * x) / (2 * x)) x := by
  have h1 : HasDerivAt (fun y => q₃ y) (1 / 2 + c₃ * (2 * (x - 2))) x := by
    unfold q₃
    have ha := ((hasDerivAt_id x).sub_const 2)
    have hb := (ha.div_const 2).const_add (Real.log 2)
    have hc := (ha.pow 2).const_mul c₃
    convert hb.add hc using 1
    · simp
  have h2 := (h1.sub (Real.hasDerivAt_log hx.ne'))
  convert h2 using 1
  field_simp
  ring

theorem q₃_sub_log_two : q₃ 2 - Real.log 2 = 0 := by unfold q₃; ring

theorem q₃_sub_log_nine : q₃ 9 - Real.log 9 = 0 := by
  unfold q₃ c₃
  rw [Real.log_div (by norm_num) (by norm_num)]
  ring

/-- **`log x ≤ q₃(x)` on `(0, 9]`**: `f = q₃ − log` is antitone on `(0, 2]`, monotone on
`[2, x*]` and antitone on `[x*, 9]` (`x* = −1/(4c₃)`), with `f(2) = f(9) = 0`. -/
theorem log_le_q₃ {x : ℝ} (h0 : 0 < x) (h9 : x ≤ 9) : Real.log x ≤ q₃ x := by
  set f : ℝ → ℝ := fun y => q₃ y - Real.log y with hf
  set xs : ℝ := -1 / (4 * c₃) with hxs
  have hc := c₃_neg
  have hc8 := c₃_gt
  have hc36 := c₃_lt
  have hxs2 : 2 < xs := by
    rw [hxs, lt_div_iff_of_neg (by linarith)]; linarith
  have hxs9 : xs < 9 := by
    rw [hxs, div_lt_iff_of_neg (by linarith)]; linarith
  -- `1 + 4 c₃ y` is positive below `xs` and negative above
  have hpos : ∀ y, y < xs → 0 < 1 + 4 * c₃ * y := fun y hy => by
    rw [hxs, lt_div_iff_of_neg (by linarith)] at hy; linarith
  have hneg : ∀ y, xs < y → 1 + 4 * c₃ * y < 0 := fun y hy => by
    rw [hxs, div_lt_iff_of_neg (by linarith)] at hy; linarith
  have hderiv : ∀ y, 0 < y → HasDerivAt f ((y - 2) * (1 + 4 * c₃ * y) / (2 * y)) y :=
    fun y hy => hasDerivAt_q₃_sub_log hy
  have hcont : ∀ D : Set ℝ, D ⊆ Ioi 0 → ContinuousOn f D := fun D hD y hy =>
    (hderiv y (hD hy)).continuousAt.continuousWithinAt
  suffices 0 ≤ f x by simp only [hf] at this; linarith
  rcases le_total x 2 with hx2 | hx2
  · -- `(0, 2]`: antitone, so `f x ≥ f 2 = 0`
    have hA : AntitoneOn f (Ioc 0 2) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 2)
        (hcont _ fun y hy => hy.1)
      · intro y hy; rw [interior_Ioc] at hy; exact (hderiv y hy.1).hasDerivWithinAt
      · intro y hy
        rw [interior_Ioc] at hy
        apply div_nonpos_of_nonpos_of_nonneg _ (by linarith [hy.1])
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hy.2])
          (hpos y (by linarith [hy.2])).le
    have := hA ⟨h0, hx2⟩ ⟨by norm_num, le_rfl⟩ hx2
    rw [show f 2 = 0 from q₃_sub_log_two] at this
    exact this
  rcases le_total x xs with hxx | hxx
  · -- `[2, xs]`: monotone, so `f x ≥ f 2 = 0`
    have hM : MonotoneOn f (Icc 2 xs) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 2 xs)
        (hcont _ fun y hy => by simp only [Set.mem_Ioi]; linarith [hy.1])
      · intro y hy; rw [interior_Icc] at hy
        exact (hderiv y (by linarith [hy.1])).hasDerivWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        apply div_nonneg _ (by linarith [hy.1])
        exact mul_nonneg (by linarith [hy.1]) (hpos y hy.2).le
    have := hM ⟨le_rfl, hxs2.le⟩ ⟨hx2, hxx⟩ hx2
    rw [show f 2 = 0 from q₃_sub_log_two] at this
    exact this
  · -- `[xs, 9]`: antitone, so `f x ≥ f 9 = 0`
    have hA : AntitoneOn f (Icc xs 9) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc xs 9)
        (hcont _ fun y hy => by simp only [Set.mem_Ioi]; linarith [hy.1])
      · intro y hy; rw [interior_Icc] at hy
        exact (hderiv y (by linarith [hy.1])).hasDerivWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        apply div_nonpos_of_nonpos_of_nonneg _ (by linarith [hy.1])
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hy.1]) (hneg y hy.1).le
    have := hA ⟨hxx, h9⟩ ⟨hxs9.le, le_rfl⟩ h9
    rw [show f 9 = 0 from q₃_sub_log_nine] at this
    exact this

/-- **The eigenvalue inequality, `d = 3`.** Reals `0 ≤ λ_i ≤ 9` with `Σ λ_i = 3n` and
`Σ λ_i² ≥ 15n` have `(∏ λ_i)^7 ≤ 576^n`. -/
theorem prod_pow_seven_le_of_moments_three {m : Type*} [Fintype m] (l : m → ℝ)
    (h0 : ∀ i, 0 ≤ l i) (h9 : ∀ i, l i ≤ 9) (h1 : ∑ i, l i = 3 * Fintype.card m)
    (h2 : 15 * (Fintype.card m : ℝ) ≤ ∑ i, l i ^ 2) :
    (∏ i, l i) ^ 7 ≤ 576 ^ Fintype.card m := by
  set n := Fintype.card m
  have hle : ∀ i, l i ≤ Real.exp (q₃ (l i)) := fun i => by
    rcases (h0 i).eq_or_lt with h | h
    · rw [← h]; exact (Real.exp_pos _).le
    · calc l i = Real.exp (Real.log (l i)) := (Real.exp_log h).symm
        _ ≤ Real.exp (q₃ (l i)) := Real.exp_le_exp.mpr (log_le_q₃ h (h9 i))
  have hsum : ∑ i, q₃ (l i) ≤ n * (Real.log 2 + 1 / 2 + 7 * c₃) := by
    simp only [q₃_eq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [h1]
    nlinarith [c₃_neg]
  have hprod : ∏ i, l i ≤ Real.exp (∑ i, q₃ (l i)) := by
    rw [Real.exp_sum]; exact Finset.prod_le_prod (fun i _ => h0 i) (fun i _ => hle i)
  have h7 : 7 * (Real.log 2 + 1 / 2 + 7 * c₃) = Real.log 576 := by
    unfold c₃
    rw [show (576 : ℝ) = 2 ^ 7 * (9 / 2) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast; ring
  calc (∏ i, l i) ^ 7 ≤ Real.exp (∑ i, q₃ (l i)) ^ 7 :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => h0 i) hprod 7
    _ = Real.exp (7 * ∑ i, q₃ (l i)) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ Real.exp (7 * (n * (Real.log 2 + 1 / 2 + 7 * c₃))) := by gcongr
    _ = 576 ^ n := by
        rw [show 7 * (n * (Real.log 2 + 1 / 2 + 7 * c₃)) = n * Real.log 576 by rw [← h7]; ring,
          Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-! ### Spectral facts for a real symmetric matrix -/

variable {m : Type*} [Fintype m] [DecidableEq m]

section Spec

variable {B : Matrix m m ℝ} (hB : B.IsHermitian)

theorem star_eigenvectorUnitary_mul_self :
    star (hB.eigenvectorUnitary : Matrix m m ℝ) * (hB.eigenvectorUnitary : Matrix m m ℝ) = 1 :=
  (Matrix.mem_unitaryGroup_iff').mp hB.eigenvectorUnitary.2

/-- Conjugating by the eigenvector matrix keeps the trace. -/
theorem trace_conj_eigenvectorUnitary (X : Matrix m m ℝ) :
    ((hB.eigenvectorUnitary : Matrix m m ℝ) * X *
      star (hB.eigenvectorUnitary : Matrix m m ℝ)).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, star_eigenvectorUnitary_mul_self, one_mul]

/-- `tr B = Σ λ_i`. -/
theorem trace_eq_sum_eigenvalues : B.trace = ∑ i, hB.eigenvalues i := by
  conv_lhs => rw [hB.spectral_theorem]
  rw [trace_conj_eigenvectorUnitary, Matrix.trace_diagonal]
  simp [RCLike.ofReal_real_eq_id]

/-- `tr B² = Σ λ_i²`. -/
theorem trace_mul_self_eq_sum : (B * B).trace = ∑ i, hB.eigenvalues i ^ 2 := by
  have hU := star_eigenvectorUnitary_mul_self hB
  have h : B * B = (hB.eigenvectorUnitary : Matrix m m ℝ) *
      (diagonal (RCLike.ofReal ∘ hB.eigenvalues) * diagonal (RCLike.ofReal ∘ hB.eigenvalues)) *
      star (hB.eigenvectorUnitary : Matrix m m ℝ) := by
    conv_lhs => rw [hB.spectral_theorem]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star _) (hB.eigenvectorUnitary : Matrix m m ℝ), hU, Matrix.one_mul]
  rw [h, trace_conj_eigenvectorUnitary, diagonal_mul_diagonal, trace_diagonal]
  simp [RCLike.ofReal_real_eq_id, sq]

/-- `λ_i = uᵀ B u` for the `i`-th column `u` of the eigenvector matrix. -/
theorem eigenvalues_eq_sum (i : m) :
    hB.eigenvalues i = ∑ j, ∑ k, B j k * ((hB.eigenvectorUnitary : Matrix m m ℝ) j i *
      (hB.eigenvectorUnitary : Matrix m m ℝ) k i) := by
  have h := congrFun (congrFun hB.star_mul_self_mul_eq_diagonal i) i
  rw [diagonal_apply_eq] at h
  simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id] at h
  rw [← h]
  simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The columns of the eigenvector matrix are unit vectors. -/
theorem sum_sq_eigenvectorUnitary (i : m) :
    ∑ j, ((hB.eigenvectorUnitary : Matrix m m ℝ) j i) ^ 2 = 1 := by
  have h := congrFun (congrFun (star_eigenvectorUnitary_mul_self hB) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply_eq] at h
  rw [← h]; simp [sq]

end Spec

/-- **The Schur test**: a nonnegative matrix with all row and column sums `s` has
`uᵀ B u ≤ s |u|²`. -/
theorem quad_le_of_sums {B : Matrix m m ℝ} {s : ℝ} (hB0 : ∀ j k, 0 ≤ B j k)
    (hrow : ∀ j, ∑ k, B j k = s) (hcol : ∀ k, ∑ j, B j k = s) (u : m → ℝ) :
    ∑ j, ∑ k, B j k * (u j * u k) ≤ s * ∑ j, u j ^ 2 := by
  have h1 : ∀ j k, B j k * (u j * u k) ≤ (B j k * u j ^ 2 + B j k * u k ^ 2) / 2 := fun j k => by
    nlinarith [mul_nonneg (hB0 j k) (sq_nonneg (u j - u k))]
  have h2 : ∑ j, ∑ k, B j k * u j ^ 2 = s * ∑ j, u j ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hrow]
  have h3 : ∑ j, ∑ k, B j k * u k ^ 2 = s * ∑ j, u j ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, hcol]
  calc ∑ j, ∑ k, B j k * (u j * u k) ≤ ∑ j, ∑ k, (B j k * u j ^ 2 + B j k * u k ^ 2) / 2 :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => h1 j k
    _ = (∑ j, ∑ k, B j k * u j ^ 2 + ∑ j, ∑ k, B j k * u k ^ 2) / 2 := by
        simp only [← Finset.sum_div, Finset.sum_add_distrib]
    _ = s * ∑ j, u j ^ 2 := by rw [h2, h3]; ring

/-! ### Co-degrees of a `d`-regular 0-1 matrix -/

/-- The co-degree `c i j = Σ_k N i k N j k`: the entries of `N Nᵀ`. -/
def coDeg (N : Matrix m m ℕ) (i j : m) : ℕ := ∑ k, N i k * N j k

theorem coDeg_comm (N : Matrix m m ℕ) (i j : m) : coDeg N i j = coDeg N j i := by
  unfold coDeg; exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem coDeg_self (N : Matrix m m ℕ) {d : ℕ} (h01 : ∀ i j, N i j ≤ 1)
    (hrow : ∀ i, ∑ j, N i j = d) (i : m) : coDeg N i i = d := by
  unfold coDeg
  rw [← hrow i]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (h01 i k) with h | h <;> rw [h]

/-- The row sums of `N Nᵀ` are `d²`. -/
theorem sum_coDeg (N : Matrix m m ℕ) {d : ℕ} (hrow : ∀ i, ∑ j, N i j = d)
    (hcol : ∀ j, ∑ i, N i j = d) (i : m) : ∑ j, coDeg N i j = d * d := by
  unfold coDeg
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hcol, ← Finset.sum_mul, hrow]

/-- `Σ_j c_ij² ≥ 2d² − d`: `c_ii² = d² = c_ii + (d² − d)` and `c² ≥ c` for the other entries. -/
theorem sum_coDeg_sq (N : Matrix m m ℕ) {d : ℕ} (h01 : ∀ i j, N i j ≤ 1)
    (hrow : ∀ i, ∑ j, N i j = d) (hcol : ∀ j, ∑ i, N i j = d) (i : m) :
    d * d + (d * d - d) ≤ ∑ j, coDeg N i j ^ 2 := by
  have h : ∀ j, coDeg N i j + (if i = j then d * d - d else 0) ≤ coDeg N i j ^ 2 := fun j => by
    split_ifs with hij
    · subst hij; rw [coDeg_self N h01 hrow, Nat.add_sub_cancel' (Nat.le_mul_self d), sq]
    · rw [add_zero]; exact Nat.le_self_pow (by norm_num) _
  calc d * d + (d * d - d) = ∑ j, (coDeg N i j + if i = j then d * d - d else 0) := by
        rw [Finset.sum_add_distrib, sum_coDeg N hrow hcol, Finset.sum_ite_eq]; simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => h j

theorem mul_conjTranspose_apply (N : Matrix m m ℕ) (i j : m) :
    (N.map (Nat.cast : ℕ → ℝ) * (N.map (Nat.cast : ℕ → ℝ))ᴴ) i j = coDeg N i j := by
  simp [Matrix.mul_apply, coDeg, Matrix.conjTranspose_apply]

/-! ### The eigenvalues of `N Nᵀ` -/

/-- **The spectral data of a `d`-regular 0-1 matrix `N`**: the eigenvalues `λ_i` of `N Nᵀ` have
`(det N)² = ∏ λ_i`, `0 ≤ λ_i ≤ d²`, `Σ λ_i = dn` and `Σ λ_i² ≥ (2d² − d)n`. -/
theorem exists_eigenvalues_of_regular (N : Matrix m m ℕ) {d : ℕ} (h01 : ∀ i j, N i j ≤ 1)
    (hrow : ∀ i, ∑ j, N i j = d) (hcol : ∀ j, ∑ i, N i j = d) :
    ∃ l : m → ℝ, (N.map (Nat.cast : ℕ → ℝ)).det ^ 2 = ∏ i, l i ∧ (∀ i, 0 ≤ l i) ∧
      (∀ i, l i ≤ (d : ℝ) * d) ∧ ∑ i, l i = d * Fintype.card m ∧
      (2 * (d : ℝ) * d - d) * Fintype.card m ≤ ∑ i, l i ^ 2 := by
  set A := N.map (Nat.cast : ℕ → ℝ) with hA
  have hB : (A * Aᴴ).IsHermitian := isHermitian_mul_conjTranspose_self A
  have hBij : ∀ i j, (A * Aᴴ) i j = coDeg N i j := mul_conjTranspose_apply N
  refine ⟨hB.eigenvalues, ?_, ?_, ?_, ?_, ?_⟩
  · -- `(det N)² = det (N Nᵀ) = ∏ λ_i`
    have h := hB.det_eq_prod_eigenvalues
    rw [Matrix.det_mul, Matrix.det_conjTranspose, star_trivial] at h
    rw [sq, h]
    simp [RCLike.ofReal_real_eq_id]
  · -- `λ_i ≥ 0`
    intro i; exact eigenvalues_self_mul_conjTranspose_nonneg A i
  · -- `λ_i ≤ d²`, by the Schur test
    intro i
    rw [eigenvalues_eq_sum hB i]
    have hq := quad_le_of_sums (B := A * Aᴴ) (s := (d : ℝ) * d)
      (fun j k => by rw [hBij]; exact Nat.cast_nonneg _)
      (fun j => by simp_rw [hBij]; exact_mod_cast sum_coDeg N hrow hcol j)
      (fun k => by simp_rw [hBij, coDeg_comm N _ k]; exact_mod_cast sum_coDeg N hrow hcol k)
      (fun j => (hB.eigenvectorUnitary : Matrix m m ℝ) j i)
    rw [sum_sq_eigenvectorUnitary hB i, mul_one] at hq
    exact hq
  · -- `Σ λ_i = tr B = dn`
    rw [← trace_eq_sum_eigenvalues hB, Matrix.trace]
    simp only [Matrix.diag_apply, hBij, coDeg_self N h01 hrow]
    simp [Finset.card_univ]; ring
  · -- `Σ λ_i² = tr B² ≥ (2d² − d)n`
    rw [← trace_mul_self_eq_sum hB, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, hBij]
    have : ∀ i, 2 * (d : ℝ) * d - d ≤ ∑ j, (coDeg N i j : ℝ) * (coDeg N j i : ℝ) := fun i => by
      have h := sum_coDeg_sq N h01 hrow hcol i
      simp only [coDeg_comm N _ i, ← sq]
      have h' : ((d * d + (d * d - d) : ℕ) : ℝ) ≤ ((∑ j, coDeg N i j ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast [Nat.cast_sub (Nat.le_mul_self d)] at h'
      linarith
    calc (2 * (d : ℝ) * d - d) * (Fintype.card m : ℝ) = ∑ _i : m, (2 * (d : ℝ) * d - d) := by
          simp [Finset.card_univ]; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => this i

/-! ### The lemmas -/

/-- **The spectral lemma for 4-regular 0-1 matrices**: `(det N)² ≤ (288/77)^n`. -/
theorem det_sq_le_of_fourRegular (N : Matrix m m ℕ) (h01 : ∀ i j, N i j ≤ 1)
    (hrow : ∀ i, ∑ j, N i j = 4) (hcol : ∀ j, ∑ i, N i j = 4) :
    (N.map (Nat.cast : ℕ → ℝ)).det ^ 2 ≤ (288 / 77) ^ Fintype.card m := by
  obtain ⟨l, hdet, h0, h16, h1, h2⟩ := exists_eigenvalues_of_regular N h01 hrow hcol
  rw [hdet]
  norm_num at h16 h1 h2
  exact prod_le_of_moments l h0 h16 h1 h2

/-- **The spectral lemma for 3-regular 0-1 matrices** (exact): `(det N)^14 ≤ 576^n`, i.e.
`|det N| ≤ 24^{n/7}`. -/
theorem det_pow_fourteen_le_of_cubic (N : Matrix m m ℕ) (h01 : ∀ i j, N i j ≤ 1)
    (hrow : ∀ i, ∑ j, N i j = 3) (hcol : ∀ j, ∑ i, N i j = 3) :
    (N.map (Nat.cast : ℕ → ℝ)).det ^ 14 ≤ 576 ^ Fintype.card m := by
  obtain ⟨l, hdet, h0, h9, h1, h2⟩ := exists_eigenvalues_of_regular N h01 hrow hcol
  rw [show (14 : ℕ) = 2 * 7 by norm_num, pow_mul, hdet]
  norm_num at h9 h1 h2
  exact prod_pow_seven_le_of_moments_three l h0 h9 h1 h2

/-! ### The rates against the potential -/

/-- The squared rate `288/77 ≈ 3.7403` is below `(μ/θ₀)⁴ = μ⁴θ₀⁻⁴ ≈ 3.8727`. -/
theorem rate_le : (288 / 77 : ℝ) ≤ (μ ^ 2 * θ₀⁻¹ ^ 2) ^ 2 := by
  have hθp := θ₀_pos
  have h1 : θ₀ ^ 4 ≤ 0.8945098943 ^ 4 := pow_le_pow_left₀ hθp.le θ₀_le 4
  have h2 : (1.2548346928 : ℝ) ^ 4 ≤ μ ^ 4 := pow_le_pow_left₀ (by norm_num) μ_ge 4
  have e : (μ ^ 2 * θ₀⁻¹ ^ 2) ^ 2 = μ ^ 4 / θ₀ ^ 4 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, inv_pow, div_eq_mul_inv]
  rw [e, le_div_iff₀ (by positivity)]
  norm_num at h1 h2 ⊢
  linarith

/-- From `x² ≤ (288/77)^n` to the potential `(μ/θ₀)^{2n}` of a 4-regular graph with `n + n`
vertices. -/
theorem abs_le_of_sq_le {x : ℝ} {n : ℕ} (h : x ^ 2 ≤ (288 / 77) ^ n) :
    |x| ≤ μ ^ (n + n) * θ₀⁻¹ ^ (n + n) := by
  have hK : 0 ≤ μ ^ 2 * θ₀⁻¹ ^ 2 := by have := μ_pos; have := θ₀_pos; positivity
  have e : μ ^ (n + n) * θ₀⁻¹ ^ (n + n) = (μ ^ 2 * θ₀⁻¹ ^ 2) ^ n := by
    rw [mul_pow, ← pow_mul, ← pow_mul, two_mul]
  rw [e]
  refine (pow_le_pow_iff_left₀ (abs_nonneg x) (pow_nonneg hK n) two_ne_zero).mp ?_
  rw [sq_abs, ← pow_mul, mul_comm n 2, pow_mul]
  exact h.trans (pow_le_pow_left₀ (by norm_num) rate_le n)

/-- From `x^14 ≤ 576^n` to the potential `μ^{2n}` of a cubic graph with `n + n` vertices
(`μ^14 = 24`). -/
theorem abs_le_of_pow_fourteen_le {x : ℝ} {n : ℕ} (h : x ^ 14 ≤ 576 ^ n) :
    |x| ≤ μ ^ (n + n) := by
  refine (pow_le_pow_iff_left₀ (abs_nonneg x) (pow_nonneg μ_pos.le _)
    (by norm_num : (14 : ℕ) ≠ 0)).mp ?_
  rw [Even.pow_abs (by decide), ← pow_mul, mul_comm, pow_mul, μ_pow_fourteen, ← two_mul, pow_mul]
  norm_num
  exact h

end Spectral

open Spectral

/-! ### Integer 0-1 matrices -/

section IntForm

variable {n : ℕ}

/-- The support of an integer 0-1 matrix with all line sums `d` has all line sums `d`. -/
theorem supportMat_sums {A : Matrix (Fin n) (Fin n) ℤ} (h01 : IsZeroOneZ A) {d : ℕ}
    (hrow : ∀ i, ∑ j, A i j = d) (hcol : ∀ j, ∑ i, A i j = d) :
    (∀ i, ∑ j, supportMat A i j = d) ∧ ∀ j, ∑ i, supportMat A i j = d := by
  have hN : (supportMat A).map (Nat.cast : ℕ → ℤ) = A := supportMat_cast h01
  constructor
  · intro i
    have h := hrow i
    rw [← hN] at h
    simp only [Matrix.map_apply] at h
    exact_mod_cast h
  · intro j
    have h := hcol j
    rw [← hN] at h
    simp only [Matrix.map_apply] at h
    exact_mod_cast h

theorem det_cast_supportMat {A : Matrix (Fin n) (Fin n) ℤ} (h01 : IsZeroOneZ A) :
    (A.det : ℝ) = ((supportMat A).map (Nat.cast : ℕ → ℝ)).det := by
  conv_lhs => rw [← supportMat_cast h01]
  rw [Int.cast_det]
  congr 1

/-- **The spectral lemma, integer form, `d = 4`.** An `n × n` integer 0-1 matrix with every row
and column sum equal to 4 has `77^n (det A)² ≤ 288^n`, i.e. `|det A| ≤ (288/77)^{n/2} < 1.9340^n`. -/
theorem det_sq_le_of_fourRegularZ (A : Matrix (Fin n) (Fin n) ℤ) (h01 : IsZeroOneZ A)
    (hrow : ∀ i, ∑ j, A i j = 4) (hcol : ∀ j, ∑ i, A i j = 4) : 77 ^ n * A.det ^ 2 ≤ 288 ^ n := by
  obtain ⟨hNrow, hNcol⟩ := supportMat_sums h01 (d := 4) (by exact_mod_cast hrow)
    (by exact_mod_cast hcol)
  have hsq := det_sq_le_of_fourRegular (supportMat A) (isZeroOne_supportMat h01) hNrow hNcol
  rw [Fintype.card_fin, ← det_cast_supportMat h01, div_pow, le_div_iff₀ (by positivity)] at hsq
  have : (77 : ℝ) ^ n * (A.det : ℝ) ^ 2 ≤ 288 ^ n := by linarith
  exact_mod_cast this

/-- **`|det A| ≤ 1.9679^n`** for an integer 0-1 matrix with all row and column sums 4 (in fact
`|det A| ≤ (288/77)^{n/2} < 1.9340^n`). -/
theorem abs_det_le_of_fourRegularZ (A : Matrix (Fin n) (Fin n) ℤ) (h01 : IsZeroOneZ A)
    (hrow : ∀ i, ∑ j, A i j = 4) (hcol : ∀ j, ∑ i, A i j = 4) :
    |(A.det : ℝ)| ≤ 1.9679 ^ n := by
  have h : (77 : ℝ) ^ n * (A.det : ℝ) ^ 2 ≤ 288 ^ n := by
    exact_mod_cast det_sq_le_of_fourRegularZ A h01 hrow hcol
  have h' : (A.det : ℝ) ^ 2 ≤ (1.9679 ^ 2) ^ n :=
    calc (A.det : ℝ) ^ 2 ≤ 288 ^ n / 77 ^ n := by rw [le_div_iff₀ (by positivity)]; linarith
      _ = (288 / 77) ^ n := by rw [div_pow]
      _ ≤ (1.9679 ^ 2) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  refine (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [sq_abs, ← pow_mul, mul_comm n 2, pow_mul]
  exact h'

/-- **The spectral lemma, integer form, `d = 3`**: `(det A)^14 ≤ 576^n`. -/
theorem det_pow_fourteen_le_of_cubicZ (A : Matrix (Fin n) (Fin n) ℤ) (h01 : IsZeroOneZ A)
    (hrow : ∀ i, ∑ j, A i j = 3) (hcol : ∀ j, ∑ i, A i j = 3) : A.det ^ 14 ≤ 576 ^ n := by
  obtain ⟨hNrow, hNcol⟩ := supportMat_sums h01 (d := 3) (by exact_mod_cast hrow)
    (by exact_mod_cast hcol)
  have h := det_pow_fourteen_le_of_cubic (supportMat A) (isZeroOne_supportMat h01) hNrow hNcol
  rw [Fintype.card_fin, ← det_cast_supportMat h01] at h
  exact_mod_cast h

/-- **The Bruhn–Rautenbach bound for 3-regular matrices**: `det A^7 ≤ 24^n` (equality for the
incidence matrix of the Fano plane). -/
theorem det_pow_seven_le_of_cubicZ (A : Matrix (Fin n) (Fin n) ℤ) (h01 : IsZeroOneZ A)
    (hrow : ∀ i, ∑ j, A i j = 3) (hcol : ∀ j, ∑ i, A i j = 3) : A.det ^ 7 ≤ 24 ^ n := by
  have h := det_pow_fourteen_le_of_cubicZ A h01 hrow hcol
  have h2 : (A.det ^ 7) ^ 2 ≤ (24 ^ n) ^ 2 :=
    calc (A.det ^ 7) ^ 2 = A.det ^ 14 := by ring
      _ ≤ 576 ^ n := h
      _ = (24 ^ n) ^ 2 := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
  exact (abs_le_of_sq_le_sq' h2 (by positivity)).2

end IntForm

/-! ### The graph forms, for the induction -/

section Graph

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- `Ψ` of a graph with all degrees `d`: `μ^|V| ψ(d)^|V|`. -/
theorem Psi_of_regular {d : ℕ} (hR : ∀ i ∈ R, rdeg A C i = d) (hC : ∀ j ∈ C, cdeg A R j = d) :
    Psi A R C = μ ^ (R.card + C.card) * ψ d ^ (R.card + C.card) := by
  have h1 : ∏ i ∈ R, ψ (rdeg A C i) = ψ d ^ R.card := by
    rw [← Finset.prod_const]; exact Finset.prod_congr rfl fun i hi => by rw [hR i hi]
  have h2 : ∏ j ∈ C, ψ (cdeg A R j) = ψ d ^ C.card := by
    rw [← Finset.prod_const]; exact Finset.prod_congr rfl fun j hj => by rw [hC j hj]
  unfold Psi
  rw [h1, h2, pow_add (ψ d)]

/-- **A balanced `d`-regular graph as a matrix**: a 0-1 matrix `N` over `R` with all line sums `d`
and `|det H| = |det N|`. -/
theorem exists_mat_of_regular (h01 : ZeroOneOn A R C) {d : ℕ} (hR : ∀ i ∈ R, rdeg A C i = d)
    (hC : ∀ j ∈ C, cdeg A R j = d) (hc : R.card = C.card) :
    ∃ N : Matrix R R ℕ, (∀ a b, N a b ≤ 1) ∧ (∀ a, ∑ b, N a b = d) ∧ (∀ b, ∑ a, N a b = d) ∧
      ((detAbsSub A R C : ℕ) : ℝ) = |(N.map (Nat.cast : ℕ → ℝ)).det| := by
  let e : R ≃ C := Fintype.equivOfCardEq (by simpa using hc)
  let N : Matrix R R ℕ := fun a b => A a (e b)
  refine ⟨N, fun a b => h01 a a.2 (e b) (e b).2, fun a => ?_, fun b => ?_, ?_⟩
  · rw [← hR a a.2, rdeg, ← sum_zeroOne_eq_card A a C fun j hj => h01 a a.2 j hj]
    exact (Equiv.sum_comp e (fun j : C => A a j)).trans (Finset.sum_coe_sort C (fun j => A a j))
  · rw [← hC (e b) (e b).2, cdeg,
      ← sum_zeroOne_eq_card (fun j i => A i j) (e b : κ) R fun i hi => h01 i hi (e b) (e b).2]
    exact Finset.sum_coe_sort R (fun i => A i (e b))
  · have hdet : detAbsSub A R C = (N.map (Nat.cast : ℕ → ℤ)).det.natAbs := by
      unfold detAbsSub
      rw [detAbsZ_eq_of_equiv _ (Equiv.refl R) e]
      rfl
    have hcast : ((N.map (Nat.cast : ℕ → ℤ)).det : ℝ) = (N.map (Nat.cast : ℕ → ℝ)).det := by
      rw [Int.cast_det]
      congr 1
    rw [hdet, Nat.cast_natAbs, Int.cast_abs, hcast]

/-- **The spectral lemma in the induction, `d = 4`.** A graph whose rows and columns all have
degree 4 satisfies `|det H| ≤ Ψ(H)`: no induction hypothesis, no connectivity, no `C₄`
assumption. -/
theorem IHBoundD_one_of_fourRegular (h01 : ZeroOneOn A R C) (hR4 : ∀ i ∈ R, rdeg A C i = 4)
    (hC4 : ∀ j ∈ C, cdeg A R j = 4) : IHBoundD A R C 1 := by
  unfold IHBoundD
  rw [one_mul]
  by_cases hc : R.card = C.card
  · obtain ⟨N, hN01, hNrow, hNcol, hdet⟩ := exists_mat_of_regular h01 hR4 hC4 hc
    have hsq := det_sq_le_of_fourRegular N hN01 hNrow hNcol
    rw [Fintype.card_coe] at hsq
    rw [hdet, Psi_of_regular hR4 hC4, ψ_four, ← hc]
    exact abs_le_of_sq_le hsq
  · rw [detAbsSub, detAbsZ_of_card_ne _ hc, Nat.cast_zero]
    exact (Psi_pos A R C).le

/-- **The spectral lemma in the induction, `d = 3`.** A graph whose rows and columns all have
degree 3 satisfies `|det H| ≤ Ψ(H) = μ^{|V|}`. -/
theorem IHBoundD_one_of_cubic (h01 : ZeroOneOn A R C) (hR3 : ∀ i ∈ R, rdeg A C i = 3)
    (hC3 : ∀ j ∈ C, cdeg A R j = 3) : IHBoundD A R C 1 := by
  unfold IHBoundD
  rw [one_mul]
  by_cases hc : R.card = C.card
  · obtain ⟨N, hN01, hNrow, hNcol, hdet⟩ := exists_mat_of_regular h01 hR3 hC3 hc
    have h14 := det_pow_fourteen_le_of_cubic N hN01 hNrow hNcol
    rw [Fintype.card_coe] at h14
    rw [hdet, Psi_of_regular hR3 hC3, ψ_three, one_pow, mul_one, ← hc]
    exact abs_le_of_pow_fourteen_le h14
  · rw [detAbsSub, detAbsZ_of_card_ne _ hc, Nat.cast_zero]
    exact (Psi_pos A R C).le

/-- A graph with all degrees `d ≥ 3` has no vertex of degree `≤ 2`, so its class bound is 1. -/
theorem classBound_of_regular {d : ℕ} (hd : 3 ≤ d) (hR : ∀ i ∈ R, rdeg A C i = d)
    (hC : ∀ j ∈ C, cdeg A R j = d) : classBound A R C = 1 := by
  have hlow : ¬ HasLow A R C := by
    rintro (⟨i, hi, h⟩ | ⟨j, hj, h⟩)
    · rw [hR i hi] at h; omega
    · rw [hC j hj] at h; omega
  unfold classBound; rw [if_neg hlow]

/-- **The 4-regular case of the determinant step**: the class bound, outright. -/
theorem IHBoundD_classBound_of_fourRegular (h01 : ZeroOneOn A R C)
    (hR4 : ∀ i ∈ R, rdeg A C i = 4) (hC4 : ∀ j ∈ C, cdeg A R j = 4) :
    IHBoundD A R C (classBound A R C) := by
  rw [classBound_of_regular (by norm_num) hR4 hC4]; exact IHBoundD_one_of_fourRegular h01 hR4 hC4

/-- **The cubic case of the determinant step**: the class bound, outright. -/
theorem IHBoundD_classBound_of_cubic (h01 : ZeroOneOn A R C)
    (hR3 : ∀ i ∈ R, rdeg A C i = 3) (hC3 : ∀ j ∈ C, cdeg A R j = 3) :
    IHBoundD A R C (classBound A R C) := by
  rw [classBound_of_regular le_rfl hR3 hC3]; exact IHBoundD_one_of_cubic h01 hR3 hC3

/-- **The regular 𝒞₂ cases** in the form of the permanent's `C2RegStep` (cubic or 4-regular, as
`vdeg` on `vset`): `|det H| ≤ Ψ(H)`, with no other hypothesis. -/
theorem IHBoundD_one_of_reg (h01 : ZeroOneOn A R C)
    (hreg : (∀ v ∈ vset R C, vdeg A R C v = 3) ∨ (∀ v ∈ vset R C, vdeg A R C v = 4)) :
    IHBoundD A R C 1 := by
  rcases hreg with h | h
  · exact IHBoundD_one_of_cubic h01 (fun i hi => h (.inl i) (inl_mem_disjSum.mpr hi))
      (fun j hj => h (.inr j) (inr_mem_disjSum.mpr hj))
  · exact IHBoundD_one_of_fourRegular h01 (fun i hi => h (.inl i) (inl_mem_disjSum.mpr hi))
      (fun j hj => h (.inr j) (inr_mem_disjSum.mpr hj))

/-- The same with the class bound. -/
theorem IHBoundD_classBound_of_reg (h01 : ZeroOneOn A R C)
    (hreg : (∀ v ∈ vset R C, vdeg A R C v = 3) ∨ (∀ v ∈ vset R C, vdeg A R C v = 4)) :
    IHBoundD A R C (classBound A R C) := by
  rcases hreg with h | h
  · exact IHBoundD_classBound_of_cubic h01 (fun i hi => h (.inl i) (inl_mem_disjSum.mpr hi))
      (fun j hj => h (.inr j) (inr_mem_disjSum.mpr hj))
  · exact IHBoundD_classBound_of_fourRegular h01 (fun i hi => h (.inl i) (inl_mem_disjSum.mpr hi))
      (fun j hj => h (.inr j) (inr_mem_disjSum.mpr hj))

end Graph

/-! ### The step without regular graphs of degree 3 or 4 -/

section Step

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

/-- **The determinant step without 4-regular graphs.** `ConnStepD` holds if the step holds for
connected graphs with a 4-cycle that are neither member parts of `E_det` nor former members, and are
not 4-regular. -/
theorem connStepD_of_c4_not_former_not_fourReg
    (h : ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → ¬ C4FreeOn A R C →
      IsConn A R C → ¬ IsMemberPartD A R C → ¬ IsFormerMemberPart A R C →
        ¬ (∀ v ∈ vset R C, vdeg A R C v = 4) → IHBelowD ι κ (gsize A R C) →
          IHBoundD A R C (classBound A R C)) : ConnStepD ι κ :=
  connStepD_of_c4_not_former fun A R C h01 hC4 hconn hnm hf IH => by
    by_cases h4 : ∀ v ∈ vset R C, vdeg A R C v = 4
    · exact IHBoundD_classBound_of_reg h01 (Or.inr h4)
    · exact h A R C h01 hC4 hconn hnm hf h4 IH

/-- **The determinant step without regular graphs of degree 3 or 4.** `ConnStepD` holds if the step
holds for connected graphs with a 4-cycle that are neither member parts of `E_det` nor former
members, and are neither cubic nor 4-regular. -/
theorem connStepD_of_c4_not_former_not_reg
    (h : ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → ¬ C4FreeOn A R C →
      IsConn A R C → ¬ IsMemberPartD A R C → ¬ IsFormerMemberPart A R C →
        ¬ (∀ v ∈ vset R C, vdeg A R C v = 3) → ¬ (∀ v ∈ vset R C, vdeg A R C v = 4) →
          IHBelowD ι κ (gsize A R C) → IHBoundD A R C (classBound A R C)) : ConnStepD ι κ :=
  connStepD_of_c4_not_former fun A R C h01 hC4 hconn hnm hf IH => by
    by_cases h3 : ∀ v ∈ vset R C, vdeg A R C v = 3
    · exact IHBoundD_classBound_of_reg h01 (Or.inl h3)
    by_cases h4 : ∀ v ∈ vset R C, vdeg A R C v = 4
    · exact IHBoundD_classBound_of_reg h01 (Or.inr h4)
    exact h A R C h01 hC4 hconn hnm hf h3 h4 IH

end Step

/-- **The determinant theorem from the step for graphs with a 4-cycle that are neither cubic nor
4-regular.** -/
theorem theoremDet_of_c4Step_not_reg
    (h : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ] (A : ι → κ → ℕ) (R : Finset ι)
      (C : Finset κ), ZeroOneOn A R C → ¬ C4FreeOn A R C → IsConn A R C →
        ¬ IsMemberPartD A R C → ¬ IsFormerMemberPart A R C →
          ¬ (∀ v ∈ vset R C, vdeg A R C v = 3) → ¬ (∀ v ∈ vset R C, vdeg A R C v = 4) →
            IHBelowD ι κ (gsize A R C) → IHBoundD A R C (classBound A R C)) : TheoremDet :=
  theoremDet_of_connStepD fun ι κ _ _ => connStepD_of_c4_not_former_not_reg (h ι κ)

/-- **The Bruhn–Rautenbach conjecture from the step for graphs with a 4-cycle that are neither
cubic nor 4-regular.** -/
theorem brConjecture_of_c4Step_not_reg
    (h : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ] (A : ι → κ → ℕ) (R : Finset ι)
      (C : Finset κ), ZeroOneOn A R C → ¬ C4FreeOn A R C → IsConn A R C →
        ¬ IsMemberPartD A R C → ¬ IsFormerMemberPart A R C →
          ¬ (∀ v ∈ vset R C, vdeg A R C v = 3) → ¬ (∀ v ∈ vset R C, vdeg A R C v = 4) →
            IHBelowD ι κ (gsize A R C) → IHBoundD A R C (classBound A R C)) : BRConjecture :=
  brConjecture_of_theoremDet (theoremDet_of_c4Step_not_reg h)

end ABW
