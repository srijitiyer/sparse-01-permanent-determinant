import ABWDetThick

/-!
# Milestone 8, sixth part: margins, frames and counting for the thread step

The pieces of the 2-connected thread step (`C1ThrStepD`) that are not P4\*, T1, T2 or P6.

**New margin rules** (`runs/lean_support/margins_needed.py`; values relative to `c*`):

* `Det.thread_odd_rule_exc₁`: odd threads `L = 2m+1 ≥ 3`, one child bounded by `hE` and the other
  by its class bound: `≤ 0.94197` (ends `(3,3)`, `L = 3`).
* `Det.thread_odd_rule_exc₂`: odd threads `L ≥ 3`, both children bounded by `hE`, an end of degree
  `≥ 4`: `≤ 0.95416`.
* `Det.thread_even_rule_thick_low`: even threads, ends not adjacent, `B₁ ≤ c*`,
  `B₂ ≤ hE^k` with `2k + 2 ≤ N` and `N ≥ 6` (`N = |N₀| + |N_q|`): `≤ 0.95300`.
* `Det.thread_even_rule_thick_high`: the same with `B₁ ≤ cb`, `2k + 3 ≤ N`, `N ≥ 7`: `≤ 0.98723`.

The last two close the `L = 2` thread whose child `X₂ = H - P - p₀ - q` has a thick component
(a `C₆` or `θ(3,3,3)` with `≥ 4` attachment edges, `ThickPart`): the component takes `≥ 4` of
the `N` attachment edges and every other component `≥ 2`, so `2k + 2 ≤ N`; with exactly four, an
unattached vertex of degree 2 of the component stays in `X₁ = H - P`, so `B₁ = c*`. They also
close `X₂` a connected member with an end of degree `≥ 5` (`k = 1`), where the path frames
(`|S0|, |S1| ≤ 3`) do not apply.

**Frames for `|det|`** (from `ABWDetClosure*`): `OddThreadIn.frame₁D` (`L = 1`; `L = 3` with
`deg p₀ ≤ 4`), `EvenThreadIn.frame₁_twoD`, `frame₁_fourD`, `frame₂_twoD` (`deg p₀, deg q ≤ 4`).

**Counting** (`sum_filter_comps_fst/snd`, `EvenThreadIn.sum_attach₂`): the attachment edges of
`X₂` are partitioned among its components.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

/-! ### Numeric rows -/

section Numeric

/-- `K q (θ₀²θ hE + θ₀²θ c*) ≤ c*` with `K q = μ⁻⁴θ⁻³` (value `0.94197 c*`). -/
theorem ex3_33 : μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 2 * θ * hE + θ₀ ^ 2 * θ * cStar) ≤
    cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 2 * θ * hE + θ₀ ^ 2 * θ * cStar) =
      hE * θ₀ ^ 2 / (μ ^ 4 * θ ^ 2) + θ₀ ^ 2 / (3 * μ ^ 2 * θ ^ 6) := by
    rw [cStar]; field_simp; ring
  rw [e, cStar]
  calc hE * θ₀ ^ 2 / (μ ^ 4 * θ ^ 2) + θ₀ ^ 2 / (3 * μ ^ 2 * θ ^ 6)
      ≤ hE * (0.8945098943 : ℝ) ^ 2 / ((1.2548346928 : ℝ) ^ 4 * θ ^ 2) +
        (0.8945098943 : ℝ) ^ 2 / (3 * (1.2548346928 : ℝ) ^ 2 * θ ^ 6) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge | norm_num [hE]
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ, hE]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- Value `0.86734 c*`. -/
theorem ex3_34 : μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 2 * θ₀ * hE + θ₀ ^ 4 * θ * cStar) ≤
    cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 2 * θ₀ * hE + θ₀ ^ 4 * θ * cStar) =
      hE * θ₀ ^ 3 / (μ ^ 4 * θ ^ 3) + θ₀ ^ 4 / (3 * μ ^ 2 * θ ^ 6) := by
    rw [cStar]; field_simp; ring
  rw [e, cStar]
  calc hE * θ₀ ^ 3 / (μ ^ 4 * θ ^ 3) + θ₀ ^ 4 / (3 * μ ^ 2 * θ ^ 6)
      ≤ hE * (0.8945098943 : ℝ) ^ 3 / ((1.2548346928 : ℝ) ^ 4 * θ ^ 3) +
        (0.8945098943 : ℝ) ^ 4 / (3 * (1.2548346928 : ℝ) ^ 2 * θ ^ 6) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge | norm_num [hE]
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ, hE]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- Value `0.90426 c*`. -/
theorem ex3_43 : μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 4 * θ * hE + θ₀ ^ 2 * θ₀ * 1) ≤
    cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 4 * θ * hE + θ₀ ^ 2 * θ₀ * 1) =
      hE * θ₀ ^ 4 / (μ ^ 4 * θ ^ 2) + θ₀ ^ 3 / (μ ^ 4 * θ ^ 3) := by
    field_simp; ring
  rw [e, cStar]
  calc hE * θ₀ ^ 4 / (μ ^ 4 * θ ^ 2) + θ₀ ^ 3 / (μ ^ 4 * θ ^ 3)
      ≤ hE * (0.8945098943 : ℝ) ^ 4 / ((1.2548346928 : ℝ) ^ 4 * θ ^ 2) +
        (0.8945098943 : ℝ) ^ 3 / ((1.2548346928 : ℝ) ^ 4 * θ ^ 3) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge | norm_num [hE]
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ, hE]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- Value `0.81446 c*`. -/
theorem ex3_44 : μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 4 * θ₀ * hE + θ₀ ^ 4 * θ₀ * 1) ≤
    cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 4 * θ₀ * hE + θ₀ ^ 4 * θ₀ * 1) =
      hE * θ₀ ^ 5 / (μ ^ 4 * θ ^ 3) + θ₀ ^ 5 / (μ ^ 4 * θ ^ 3) := by
    field_simp; ring
  rw [e, cStar]
  calc hE * θ₀ ^ 5 / (μ ^ 4 * θ ^ 3) + θ₀ ^ 5 / (μ ^ 4 * θ ^ 3)
      ≤ hE * (0.8945098943 : ℝ) ^ 5 / ((1.2548346928 : ℝ) ^ 4 * θ ^ 3) +
        (0.8945098943 : ℝ) ^ 5 / ((1.2548346928 : ℝ) ^ 4 * θ ^ 3) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge | norm_num [hE]
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ, hE]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- Both children at `hE`, ends `(3, ≥ 4)`: value `0.95416 c*`. -/
theorem ex3_34b : μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 2 * θ₀ * hE + θ₀ ^ 4 * θ * hE) ≤
    cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 2 * θ₀ * hE + θ₀ ^ 4 * θ * hE) =
      hE * θ₀ ^ 3 / (μ ^ 4 * θ ^ 3) + hE * θ₀ ^ 4 / (μ ^ 4 * θ ^ 2) := by
    field_simp; ring
  rw [e, cStar]
  calc hE * θ₀ ^ 3 / (μ ^ 4 * θ ^ 3) + hE * θ₀ ^ 4 / (μ ^ 4 * θ ^ 2)
      ≤ hE * (0.8945098943 : ℝ) ^ 3 / ((1.2548346928 : ℝ) ^ 4 * θ ^ 3) +
        hE * (0.8945098943 : ℝ) ^ 4 / ((1.2548346928 : ℝ) ^ 4 * θ ^ 2) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge | norm_num [hE]
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ, hE]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- Both children at `hE`, ends `(≥ 4, ≥ 4)`: value `0.85439 c*`. -/
theorem ex3_44b : μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 4 * θ₀ * hE + θ₀ ^ 4 * θ₀ * hE) ≤
    cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 4 * θ₀ * hE + θ₀ ^ 4 * θ₀ * hE) =
      hE * θ₀ ^ 5 / (μ ^ 4 * θ ^ 3) + hE * θ₀ ^ 5 / (μ ^ 4 * θ ^ 3) := by
    field_simp; ring
  rw [e, cStar]
  calc hE * θ₀ ^ 5 / (μ ^ 4 * θ ^ 3) + hE * θ₀ ^ 5 / (μ ^ 4 * θ ^ 3)
      ≤ hE * (0.8945098943 : ℝ) ^ 5 / ((1.2548346928 : ℝ) ^ 4 * θ ^ 3) +
        hE * (0.8945098943 : ℝ) ^ 5 / ((1.2548346928 : ℝ) ^ 4 * θ ^ 3) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge | norm_num [hE]
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ, hE]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- `q (θ₀² c* + μ⁻²θ₀⁸ hE²) ≤ c*` (value `0.95300 c*`). -/
theorem ex_thick_low :
    (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 2 * cStar) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 8 * hE ^ 2) ≤
      cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 2 * cStar) +
      μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 8 * hE ^ 2) =
      θ₀ ^ 2 / (3 * θ ^ 6) + hE ^ 2 * θ₀ ^ 8 / (μ ^ 4 * θ ^ 2) := by
    rw [cStar]; field_simp; ring
  rw [e, cStar]
  calc θ₀ ^ 2 / (3 * θ ^ 6) + hE ^ 2 * θ₀ ^ 8 / (μ ^ 4 * θ ^ 2)
      ≤ (0.8945098943 : ℝ) ^ 2 / (3 * θ ^ 6) +
        hE ^ 2 * (0.8945098943 : ℝ) ^ 8 / ((1.2548346928 : ℝ) ^ 4 * θ ^ 2) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ, hE]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- `q (θ₀² + μ⁻²θ₀¹⁰ hE²) ≤ c*` (value `0.98723 c*`). -/
theorem ex_thick_high :
    (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 2 * 1) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 10 * hE ^ 2) ≤
      cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 2 * 1) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 10 * hE ^ 2) =
      θ₀ ^ 2 / (μ ^ 2 * θ ^ 2) + hE ^ 2 * θ₀ ^ 10 / (μ ^ 4 * θ ^ 2) := by
    field_simp; ring
  rw [e, cStar]
  calc θ₀ ^ 2 / (μ ^ 2 * θ ^ 2) + hE ^ 2 * θ₀ ^ 10 / (μ ^ 4 * θ ^ 2)
      ≤ (0.8945098943 : ℝ) ^ 2 / ((1.2548346928 : ℝ) ^ 2 * θ ^ 2) +
        hE ^ 2 * (0.8945098943 : ℝ) ^ 10 / ((1.2548346928 : ℝ) ^ 4 * θ ^ 2) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ, hE]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- `θ₀⁴ hE ≤ 1`. -/
theorem θ₀_four_hE_le_one : θ₀ ^ 4 * hE ≤ 1 := by
  have h := θ₀_sq_hE_le_one; have h0 := θ₀_pos; have h1 := θ₀_le_one
  calc θ₀ ^ 4 * hE = θ₀ ^ 2 * (θ₀ ^ 2 * hE) := by ring
    _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ h0.le h1) h
        (mul_nonneg (by positivity) (by norm_num [hE])) (by norm_num)
    _ = 1 := by norm_num

/-- `θ₀^e hE^k ≤ θ₀⁸ hE²` when `4k ≤ e` and `e ≥ 8`. -/
theorem pow_hE_le_eight {e k : ℕ} (hk : 4 * k ≤ e) (he : 8 ≤ e) :
    θ₀ ^ e * hE ^ k ≤ θ₀ ^ 8 * hE ^ 2 := by
  have hθ₀ := θ₀_pos; have hθ₀1 := θ₀_le_one
  have hE1 : (1 : ℝ) ≤ hE := Cut.one_le_hE
  have hx := θ₀_four_hE_le_one
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · exact mul_le_mul (pow_le_pow_of_le_one hθ₀.le hθ₀1 he) (pow_le_pow_right₀ hE1 (by omega))
      (by positivity) (by positivity)
  · calc θ₀ ^ e * hE ^ k ≤ θ₀ ^ (4 * k) * hE ^ k :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ₀.le hθ₀1 hk) (by positivity)
      _ = (θ₀ ^ 4 * hE) ^ k := by rw [mul_pow, pow_mul]
      _ ≤ (θ₀ ^ 4 * hE) ^ 2 := pow_le_pow_of_le_one (by positivity) hx (by omega)
      _ = θ₀ ^ 8 * hE ^ 2 := by ring

/-- `θ₀^e hE^k ≤ θ₀¹⁰ hE²` when `4k + 2 ≤ e` and `e ≥ 10`. -/
theorem pow_hE_le_ten {e k : ℕ} (hk : 4 * k + 2 ≤ e) (he : 10 ≤ e) :
    θ₀ ^ e * hE ^ k ≤ θ₀ ^ 10 * hE ^ 2 := by
  have hθ₀ := θ₀_pos; have hθ₀1 := θ₀_le_one
  have hE1 : (1 : ℝ) ≤ hE := Cut.one_le_hE
  have hx := θ₀_four_hE_le_one
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · exact mul_le_mul (pow_le_pow_of_le_one hθ₀.le hθ₀1 he) (pow_le_pow_right₀ hE1 (by omega))
      (by positivity) (by positivity)
  · calc θ₀ ^ e * hE ^ k ≤ θ₀ ^ (4 * k + 2) * hE ^ k :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ₀.le hθ₀1 hk) (by positivity)
      _ = θ₀ ^ 2 * (θ₀ ^ 4 * hE) ^ k := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ θ₀ ^ 2 * (θ₀ ^ 4 * hE) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hx (by omega))
            (by positivity)
      _ = θ₀ ^ 10 * hE ^ 2 := by ring

/-- The term of an odd-thread child, through `gE`. -/
theorem odd_term_le (m x y : ℕ) (hx : 3 ≤ x) {α : Type*} (s : Finset α) (f : α → ℕ)
    (hs : s.card = x - 1) :
    μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m + 1) / ψ x * r y * ∏ i ∈ s, r (f i) ≤
      μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m * (gE x * r y) := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hψ := ψ_pos x
  have hry := r_pos y
  have hP : ∏ i ∈ s, r (f i) ≤ θ₀ ^ (x - 1) := by rw [← hs]; exact prod_r_le_finset s f
  have hg := le_gE hx
  have hK : 0 ≤ μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m := by positivity
  have hrψ : 0 ≤ r y / ψ x := div_nonneg hry.le hψ.le
  calc μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m + 1) / ψ x * r y * ∏ i ∈ s, r (f i)
      = (μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m) * (r y / ψ x) * ∏ i ∈ s, r (f i) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]; ring
    _ ≤ (μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m) * (r y / ψ x) * θ₀ ^ (x - 1) :=
        mul_le_mul_of_nonneg_left hP (mul_nonneg hK hrψ)
    _ = (μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m) * (θ₀ ^ (x - 1) / ψ x) * r y := by ring
    _ ≤ (μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m) * gE x * r y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hK) hry.le
    _ = _ := by ring

theorem gE_nonneg (x : ℕ) : 0 ≤ gE x := by
  unfold gE; have := θ₀_pos; split_ifs <;> positivity

/-- The two-type values of `gE`, `r`, `cb [·]` for an end of degree `≥ 3`. -/
theorem end_vals {x : ℕ} (hx : 3 ≤ x) :
    (x ≤ 3 ∧ gE x = θ₀ ^ 2 ∧ r x = θ ∧ cb [x] = cStar) ∨
      (3 < x ∧ gE x = θ₀ ^ 4 ∧ r x = θ₀ ∧ cb [x] = 1) := by
  rcases Nat.lt_or_ge 3 x with h | h
  · exact Or.inr ⟨h, gE_of_gt h, r_of_gt h, cb_of_gt _ (by simp; omega)⟩
  · obtain rfl : x = 3 := by omega
    exact Or.inl ⟨le_rfl, gE_three, r_of_le le_rfl, by simp [cb]⟩

/-- **The odd margin with one child at `hE`**, in `gE` form: `K q (gE a r b hE + gE b r a cb[a])
≤ c*` for all end degrees `a, b ≥ 3` (worst `(3,3)`: `0.94197 c*`). -/
theorem odd_one_exc_le {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (gE a * r b * hE + gE b * r a * cb [a]) ≤ cStar := by
  rcases end_vals ha with ⟨-, ga, ra, ca⟩ | ⟨-, ga, ra, ca⟩ <;>
    rcases end_vals hb with ⟨-, gb, rb, cb'⟩ | ⟨-, gb, rb, cb'⟩ <;>
    rw [ga, ra, ca, gb, rb]
  · exact ex3_33
  · exact ex3_34
  · exact ex3_43
  · exact ex3_44

/-- **The odd margin with both children at `hE`**, an end of degree `≥ 4` (worst `0.95416 c*`). -/
theorem odd_two_exc_le {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (h4 : 4 ≤ a ∨ 4 ≤ b) :
    μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (gE a * r b * hE + gE b * r a * hE) ≤ cStar := by
  rcases end_vals ha with ⟨ha3, ga, ra, -⟩ | ⟨-, ga, ra, -⟩ <;>
    rcases end_vals hb with ⟨hb3, gb, rb, -⟩ | ⟨-, gb, rb, -⟩ <;>
    rw [ga, ra, gb, rb]
  · omega
  · exact ex3_34b
  · have := ex3_34b
    calc _ = μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 2 * θ₀ * hE + θ₀ ^ 4 * θ * hE) := by ring
      _ ≤ cStar := this
  · exact ex3_44b

end Numeric

namespace Det

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ} {m : ℕ}

/-! ### Margin rules -/

/-- **P7, odd threads `L = 2m+1 ≥ 3`, one child bounded by `hE`** and the other by its class
bound (`≤ 0.94197 c*`, ends `(3,3)`, `L = 3`). -/
theorem thread_odd_rule_exc₁ (h : OddThreadIn A R C rs cs m) (hm : 1 ≤ m)
    (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ cdeg A R (cs (m + 1))) {B₁ B₂ : ℝ}
    (hIH₁ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₁)
    (hIH₂ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs) B₂)
    (hB : (B₁ ≤ hE ∧ B₂ ≤ cb (cdeg A R (cs 0) ::
        degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0))
          (rdeg A C))) ∨
      (B₁ ≤ cb (cdeg A R (cs (m + 1)) ::
        degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C)) ∧
        B₂ ≤ hE)) :
    IHBoundD A R C cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  have hE0 : (0 : ℝ) ≤ hE := by norm_num [hE]
  set a := cdeg A R (cs 0) with ha'
  set b := cdeg A R (cs (m + 1)) with hb'
  set s₀ := (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0) with hs₀
  set sq := (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0) with hsq
  have c₀ : s₀.card = a - 1 := h.card_N₀
  have cq : sq.card = b - 1 := h.card_Nq
  set K := μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m with hK
  have hK0 : 0 ≤ K := by positivity
  have hKq : K ≤ μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) :=
    mul_le_mul_of_nonneg_left (by simpa using q_pow_le (l := m) (l₀ := 1) hm) (by positivity)
  have hρ₁0 : 0 ≤ μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m + 1) / ψ a * r b * ∏ i ∈ s₀, r (rdeg A C i) :=
    mul_nonneg (mul_nonneg (div_nonneg (by positivity) (ψ_pos _).le) (r_pos _).le)
      (prod_r_nonneg' _ _)
  have hρ₂0 : 0 ≤ μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m + 1) / ψ b * r a * ∏ i ∈ sq, r (rdeg A C i) :=
    mul_nonneg (mul_nonneg (div_nonneg (by positivity) (ψ_pos _).le) (r_pos _).le)
      (prod_r_nonneg' _ _)
  have t₁ := odd_term_le m a b ha s₀ (rdeg A C) c₀
  have t₂ := odd_term_le m b a hb sq (rdeg A C) cq
  have t₁c := threadOdd_term_le m a b ha (degList s₀ (rdeg A C)) (by rw [length_degList, c₀])
  have t₂c := threadOdd_term_le m b a hb (degList sq (rdeg A C)) (by rw [length_degList, cq])
  rw [prod_degList] at t₁c t₂c
  have hga := gE_nonneg a; have hgb := gE_nonneg b
  have hra := r_pos a; have hrb := r_pos b
  have hca := cb_pos [a]; have hcb := cb_pos [b]
  refine thread_odd_rule A rs cs m R C h hIH₁ hIH₂ ?_
  rw [h.Psi_child₁, h.Psi_child₂]
  rcases hB with ⟨hB₁, hB₂⟩ | ⟨hB₁, hB₂⟩
  · refine two_child_bound (Psi_pos A R C) hρ₁0 hρ₂0 hB₁ hB₂ ?_
    calc _ ≤ K * (gE a * r b) * hE + K * (gE b * r a * cb [a]) :=
          add_le_add (mul_le_mul_of_nonneg_right t₁ hE0) t₂c
      _ = K * (gE a * r b * hE + gE b * r a * cb [a]) := by ring
      _ ≤ μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (gE a * r b * hE + gE b * r a * cb [a]) :=
          mul_le_mul_of_nonneg_right hKq (by positivity)
      _ ≤ cStar := odd_one_exc_le ha hb
  · refine two_child_bound (Psi_pos A R C) hρ₁0 hρ₂0 hB₁ hB₂ ?_
    calc _ ≤ K * (gE a * r b * cb [b]) + K * (gE b * r a) * hE :=
          add_le_add t₁c (mul_le_mul_of_nonneg_right t₂ hE0)
      _ = K * (gE b * r a * hE + gE a * r b * cb [b]) := by ring
      _ ≤ μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (gE b * r a * hE + gE a * r b * cb [b]) :=
          mul_le_mul_of_nonneg_right hKq (by positivity)
      _ ≤ cStar := odd_one_exc_le hb ha

/-- **P7, odd threads `L = 2m+1 ≥ 3`, both children bounded by `hE`**, an end of degree `≥ 4`
(`≤ 0.95416 c*`). -/
theorem thread_odd_rule_exc₂ (h : OddThreadIn A R C rs cs m) (hm : 1 ≤ m)
    (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ cdeg A R (cs (m + 1)))
    (h4 : 4 ≤ cdeg A R (cs 0) ∨ 4 ≤ cdeg A R (cs (m + 1))) {B₁ B₂ : ℝ}
    (hIH₁ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₁)
    (hIH₂ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs) B₂)
    (hB₁ : B₁ ≤ hE) (hB₂ : B₂ ≤ hE) :
    IHBoundD A R C cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  have hE0 : (0 : ℝ) ≤ hE := by norm_num [hE]
  set a := cdeg A R (cs 0) with ha'
  set b := cdeg A R (cs (m + 1)) with hb'
  set s₀ := (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0) with hs₀
  set sq := (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0) with hsq
  have c₀ : s₀.card = a - 1 := h.card_N₀
  have cq : sq.card = b - 1 := h.card_Nq
  set K := μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m with hK
  have hKq : K ≤ μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) :=
    mul_le_mul_of_nonneg_left (by simpa using q_pow_le (l := m) (l₀ := 1) hm) (by positivity)
  have hρ₁0 : 0 ≤ μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m + 1) / ψ a * r b * ∏ i ∈ s₀, r (rdeg A C i) :=
    mul_nonneg (mul_nonneg (div_nonneg (by positivity) (ψ_pos _).le) (r_pos _).le)
      (prod_r_nonneg' _ _)
  have hρ₂0 : 0 ≤ μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m + 1) / ψ b * r a * ∏ i ∈ sq, r (rdeg A C i) :=
    mul_nonneg (mul_nonneg (div_nonneg (by positivity) (ψ_pos _).le) (r_pos _).le)
      (prod_r_nonneg' _ _)
  have t₁ := odd_term_le m a b ha s₀ (rdeg A C) c₀
  have t₂ := odd_term_le m b a hb sq (rdeg A C) cq
  have hga := gE_nonneg a; have hgb := gE_nonneg b
  have hra := r_pos a; have hrb := r_pos b
  refine thread_odd_rule A rs cs m R C h hIH₁ hIH₂ ?_
  rw [h.Psi_child₁, h.Psi_child₂]
  refine two_child_bound (Psi_pos A R C) hρ₁0 hρ₂0 hB₁ hB₂ ?_
  calc _ ≤ K * (gE a * r b) * hE + K * (gE b * r a) * hE :=
        add_le_add (mul_le_mul_of_nonneg_right t₁ hE0) (mul_le_mul_of_nonneg_right t₂ hE0)
    _ = K * (gE a * r b * hE + gE b * r a * hE) := by ring
    _ ≤ μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (gE a * r b * hE + gE b * r a * hE) :=
        mul_le_mul_of_nonneg_right hKq (by positivity)
    _ ≤ cStar := odd_two_exc_le ha hb h4

/-- The second-child factor of an even thread, ends not adjacent: `ρ₂ hE^k ≤ μ⁻² q θ₀^{2N-4}
hE^k` with `N = |N₀| + |N_q|`. -/
theorem even_term₂_le (h : EvenThreadIn A R C rs cs m) (hadj : A (rs m) (cs 0) = 0) (hm : 1 ≤ m)
    (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m)) (k : ℕ) :
    μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m) / (ψ (cdeg A R (cs 0)) * ψ (rdeg A C (rs m))) *
        ((∏ i ∈ (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0),
            r (rdeg A C i)) *
          ∏ j ∈ (C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0),
            r (cdeg A R j)) * hE ^ k ≤
      μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) *
        (θ₀ ^ (2 * (((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)).card +
          ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)).card) - 4) *
          hE ^ k) := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  set a := cdeg A R (cs 0) with ha'
  set b := rdeg A C (rs m) with hb'
  set s₀ := (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0) with hs₀
  set sq := (C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0) with hsq
  have c₀ : s₀.card = a - 1 := h.card_N₀ hadj
  have cq : sq.card = b - 1 := h.card_Nq hadj
  have hψ : (ψ a * ψ b)⁻¹ = θ₀ ^ ((a - 3) + (b - 3)) := by
    rw [mul_inv, Cut.ψ_inv_of_ge ha, Cut.ψ_inv_of_ge hb, pow_add]
  have hP : (∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j) ≤ θ₀ ^ (s₀.card + sq.card) := by
    rw [pow_add]
    exact mul_le_mul (prod_r_le_finset _ _) (prod_r_le_finset _ _) (prod_r_nonneg' _ _)
      (by positivity)
  have hexp : (a - 3) + (b - 3) + (s₀.card + sq.card) = 2 * (s₀.card + sq.card) - 4 := by omega
  have hq : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m ≤ μ⁻¹ ^ 2 * θ⁻¹ ^ 2 := by
    simpa using q_pow_le (l := m) (l₀ := 1) hm
  have hEk : 0 ≤ hE ^ k := pow_nonneg (by norm_num [hE]) k
  calc μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m) / (ψ a * ψ b) *
        ((∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j)) * hE ^ k
      = μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m * θ₀ ^ ((a - 3) + (b - 3)) *
          ((∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j)) * hE ^ k := by
        rw [div_eq_mul_inv, hψ, mul_pow, ← pow_mul, ← pow_mul]; ring
    _ ≤ μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m * θ₀ ^ ((a - 3) + (b - 3)) *
          θ₀ ^ (s₀.card + sq.card) * hE ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by positivity)) hEk
    _ = μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m * (θ₀ ^ (2 * (s₀.card + sq.card) - 4) * hE ^ k) := by
        rw [← hexp, pow_add]; ring
    _ ≤ μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ (2 * (s₀.card + sq.card) - 4) * hE ^ k) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by positivity))
          (mul_nonneg (by positivity) hEk)

/-- **P7, even threads, ends not adjacent, a thick second child, `B₁ ≤ c*`**: `B₂ ≤ hE^k` with
`2k + 2 ≤ N`, `N ≥ 6` (`N = |N₀| + |N_q|`): `≤ 0.95300 c*`. -/
theorem thread_even_rule_thick_low (h : EvenThreadIn A R C rs cs m) (hadj : A (rs m) (cs 0) = 0)
    (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m)) {B₁ B₂ : ℝ} {k : ℕ}
    (hIH₁ : IHBoundD A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁)
    (hB₁ : B₁ ≤ cStar)
    (hIH₂ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂)
    (hB₂ : B₂ ≤ hE ^ k)
    (hk : 2 * k + 2 ≤ ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)).card +
      ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)).card)
    (h6 : 6 ≤ ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)).card +
      ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)).card) :
    IHBoundD A R C cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  have hm := h.one_le
  set N := ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)).card +
      ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)).card with hN
  have hq : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m ≤ μ⁻¹ ^ 2 * θ⁻¹ ^ 2 := by
    simpa using q_pow_le (l := m) (l₀ := 1) hm
  have hrr : r (cdeg A R (cs 0)) * r (rdeg A C (rs m)) ≤ θ₀ ^ 2 := by
    rw [sq]; exact mul_le_mul (r_le_θ₀ _) (r_le_θ₀ _) (r_pos _).le hθ₀.le
  have t₂ := even_term₂_le h hadj hm ha hb k
  rw [← hN] at t₂
  have hpow := pow_hE_le_eight (e := 2 * N - 4) (k := k) (by omega) (by omega)
  refine thread_even_rule A rs cs m R C h hIH₁ hIH₂ ?_
  rw [h.Psi_child₁, h.Psi_child₂]
  refine two_child_bound (Psi_pos A R C) ?_ ?_ hB₁ hB₂ ?_
  · exact mul_nonneg (by positivity) (mul_nonneg (r_pos _).le (r_pos _).le)
  · exact mul_nonneg (div_nonneg (by positivity) (mul_pos (ψ_pos _) (ψ_pos _)).le)
      (mul_nonneg (prod_r_nonneg' _ _) (prod_r_nonneg' _ _))
  · calc _ ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 2 * cStar) +
          μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 8 * hE ^ 2) := by
          refine add_le_add ?_ (t₂.trans ?_)
          · calc μ⁻¹ ^ (2 * m) * θ⁻¹ ^ (2 * m) *
                  (r (cdeg A R (cs 0)) * r (rdeg A C (rs m))) * cStar
                = (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m *
                    (r (cdeg A R (cs 0)) * r (rdeg A C (rs m)) * cStar) := by
                  rw [mul_pow, ← pow_mul, ← pow_mul]; ring
              _ ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 2 * cStar) :=
                  mul_le_mul hq (mul_le_mul_of_nonneg_right hrr hcs.le)
                    (mul_nonneg (mul_nonneg (r_pos _).le (r_pos _).le) hcs.le) (by positivity)
          · exact mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ cStar := ex_thick_low

/-- **P7, even threads, ends not adjacent, a thick second child, `B₁ ≤ cb`**: `B₂ ≤ hE^k` with
`2k + 3 ≤ N`, `N ≥ 7`: `≤ 0.98723 c*`. -/
theorem thread_even_rule_thick_high (h : EvenThreadIn A R C rs cs m) (hadj : A (rs m) (cs 0) = 0)
    (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m)) {B₁ B₂ : ℝ} {k : ℕ}
    (hIH₁ : IHBoundD A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁)
    (hB₁ : B₁ ≤ cb [cdeg A R (cs 0), rdeg A C (rs m)])
    (hIH₂ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂)
    (hB₂ : B₂ ≤ hE ^ k)
    (hk : 2 * k + 3 ≤ ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)).card +
      ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)).card)
    (h7 : 7 ≤ ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)).card +
      ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)).card) :
    IHBoundD A R C cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  have hm := h.one_le
  set N := ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)).card +
      ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)).card with hN
  have hq : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m ≤ μ⁻¹ ^ 2 * θ⁻¹ ^ 2 := by
    simpa using q_pow_le (l := m) (l₀ := 1) hm
  have hrr : r (cdeg A R (cs 0)) * r (rdeg A C (rs m)) ≤ θ₀ ^ 2 := by
    rw [sq]; exact mul_le_mul (r_le_θ₀ _) (r_le_θ₀ _) (r_pos _).le hθ₀.le
  have hcb1 := cb_le_one' [cdeg A R (cs 0), rdeg A C (rs m)]
  have hcb0 := cb_pos [cdeg A R (cs 0), rdeg A C (rs m)]
  have t₂ := even_term₂_le h hadj hm ha hb k
  rw [← hN] at t₂
  have hpow := pow_hE_le_ten (e := 2 * N - 4) (k := k) (by omega) (by omega)
  refine thread_even_rule A rs cs m R C h hIH₁ hIH₂ ?_
  rw [h.Psi_child₁, h.Psi_child₂]
  refine two_child_bound (Psi_pos A R C) ?_ ?_ hB₁ hB₂ ?_
  · exact mul_nonneg (by positivity) (mul_nonneg (r_pos _).le (r_pos _).le)
  · exact mul_nonneg (div_nonneg (by positivity) (mul_pos (ψ_pos _) (ψ_pos _)).le)
      (mul_nonneg (prod_r_nonneg' _ _) (prod_r_nonneg' _ _))
  · calc _ ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 2 * 1) +
          μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 10 * hE ^ 2) := by
          refine add_le_add ?_ (t₂.trans ?_)
          · calc μ⁻¹ ^ (2 * m) * θ⁻¹ ^ (2 * m) *
                  (r (cdeg A R (cs 0)) * r (rdeg A C (rs m))) * cb [cdeg A R (cs 0), rdeg A C (rs m)]
                = (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m * (r (cdeg A R (cs 0)) * r (rdeg A C (rs m)) *
                    cb [cdeg A R (cs 0), rdeg A C (rs m)]) := by
                  rw [mul_pow, ← pow_mul, ← pow_mul]; ring
              _ ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * (θ₀ ^ 2 * 1) :=
                  mul_le_mul hq (mul_le_mul hrr hcb1 hcb0.le (by positivity))
                    (mul_nonneg (mul_nonneg (r_pos _).le (r_pos _).le) hcb0.le) (by positivity)
          · exact mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ cStar := ex_thick_high

end Det

/-! ### Helpers: the induction hypothesis, no containment, counting -/

section Helpers

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- The induction hypothesis for a child missing the row `x ∈ R`. -/
theorem IHBelowD.child' (IH : IHBelowD ι κ (gsize A R C)) (h01 : ZeroOneOn A R C)
    {R' : Finset ι} {C' : Finset κ} (hR : R' ⊆ R) (hC : C' ⊆ C) {x : ι} (hx : x ∈ R)
    (hx' : x ∉ R') : IHBoundD A R' C' (bPrimeD A R' C') :=
  IH.child h01 hR hC (Or.inl fun e => hx' (e ▸ hx))

/-- **No containment replaces `C₄`-freeness at a row of degree 2**: if `N(i₁) = {w, x}` and `i₂`
is adjacent to `w`, then `i₂ ≁ x` (else `N(i₁) ⊆ N(i₂)`). The argument order is that of
`C4FreeOn.zero_of_common`. -/
theorem NoContain.zero_of_two (h01 : ZeroOneOn A R C) (hnc : NoContain A R C) {i₁ i₂ : ι}
    (h₁ : i₁ ∈ R) (h₂ : i₂ ∈ R) (hne : i₁ ≠ i₂) {w x : κ} (hw : w ∈ C) (hx : x ∈ C)
    (hxw : x ≠ w) (hw₁ : A i₁ w ≠ 0) (hw₂ : A i₂ w ≠ 0) (hx₁ : A i₁ x ≠ 0)
    (hd : rdeg A C i₁ ≤ 2) : A i₂ x = 0 := by
  by_contra hx₂
  have := hnc.three_le_rdeg_of_c4 h01 h₁ h₂ hne hw hx (Ne.symm hxw) hw₁ hx₁ hw₂ hx₂
  omega

/-- **The ends of an `L = 2` thread are not adjacent** (no containment: `N(x₁) ⊆ N(q)`). -/
theorem EvenThreadIn.not_adj_two (h01 : ZeroOneOn A R C) (hnc : NoContain A R C) {rs : ℕ → ι}
    {cs : ℕ → κ} (h : EvenThreadIn A R C rs cs 1) : A (rs 1) (cs 0) = 0 :=
  NoContain.zero_of_two h01 hnc (h.mem_r 0 (by omega)) (h.mem_r 1 le_rfl)
    (fun e => by have := h.inj_r 0 (by omega) 1 le_rfl e; omega) (h.mem_c 1 le_rfl)
    (h.mem_c 0 (by omega)) (fun e => by have := h.inj_c 0 (by omega) 1 le_rfl e; omega)
    (by rw [h.e2 0 (by omega)]; norm_num) (by rw [h.e1 1 le_rfl]; norm_num)
    (by rw [h.e1 0 (by omega)]; norm_num) (h.rdeg_r (by omega)).le

/-- The attachment counts of the components add up (rows). -/
theorem sum_filter_comps_fst {XR : Finset ι} {XC : Finset κ} (P : ι → Prop) [DecidablePred P] :
    ∑ Y ∈ comps A XR XC, (Y.1.filter P).card = (XR.filter P).card := by
  rw [← card_biUnion (fun Y hY Y' hY' hne => disjoint_filter_filter (comps_disjoint hY hY' hne).1)]
  congr 1
  ext i
  simp only [mem_biUnion, mem_filter]
  constructor
  · rintro ⟨Y, hY, hi, hP⟩; exact ⟨(comps_subset hY).1 hi, hP⟩
  · rintro ⟨hi, hP⟩
    rw [← comps_biUnion_fst (A := A) (R := XR) (C := XC)] at hi
    obtain ⟨Y, hY, hiY⟩ := mem_biUnion.mp hi
    exact ⟨Y, hY, hiY, hP⟩

/-- The attachment counts of the components add up (columns). -/
theorem sum_filter_comps_snd {XR : Finset ι} {XC : Finset κ} (P : κ → Prop) [DecidablePred P] :
    ∑ Y ∈ comps A XR XC, (Y.2.filter P).card = (XC.filter P).card := by
  rw [← card_biUnion (fun Y hY Y' hY' hne =>
    disjoint_filter_filter (comps_disjoint hY hY' hne).2.1)]
  congr 1
  ext j
  simp only [mem_biUnion, mem_filter]
  constructor
  · rintro ⟨Y, hY, hj, hP⟩; exact ⟨(comps_subset hY).2 hj, hP⟩
  · rintro ⟨hj, hP⟩
    rw [← comps_biUnion_snd (A := A) (R := XR) (C := XC)] at hj
    obtain ⟨Y, hY, hjY⟩ := mem_biUnion.mp hj
    exact ⟨Y, hY, hjY, hP⟩

/-- A sum of terms `≥ 2` with one distinguished term. -/
theorem le_sum_of_mem {γ : Type*} [DecidableEq γ] {s : Finset γ} (f : γ → ℕ) {z : γ} (hz : z ∈ s)
    (h2 : ∀ y ∈ s, 2 ≤ f y) : f z + 2 * (s.card - 1) ≤ ∑ y ∈ s, f y := by
  have h := card_nsmul_le_sum (s.erase z) f 2 (fun y hy => h2 y (mem_of_mem_erase hy))
  rw [card_erase_of_mem hz, smul_eq_mul] at h
  rw [← add_sum_erase s f hz]
  exact Nat.add_le_add_left (by rw [mul_comm]; exact h) _

/-- **The attachment edges of `X₂ = H - P - p₀ - q` are shared out among its components**, each
taking at least two (one at each end, in a 2-connected graph): a component with `n` of them leaves
`N ≥ n + 2(k - 1)`. -/
theorem EvenThreadIn.attach_count {rs : ℕ → ι} {cs : ℕ → κ} {m : ℕ}
    (h : EvenThreadIn A R C rs cs m) (hncv : ¬ HasCutVertex A R C) {Z : Finset ι × Finset κ}
    (hZ : Z ∈ comps A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs)) :
    (Z.1.filter fun i => A i (cs 0) ≠ 0).card + (Z.2.filter fun j => A (rs m) j ≠ 0).card +
        2 * ((comps A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs)).card - 1) ≤
      ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)).card +
        ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)).card := by
  have e₀ := sum_filter_comps_fst (A := A) (XR := R \ (Ico 0 (m + 1)).image rs)
    (XC := C \ (Ico 0 (m + 1)).image cs) (fun i => A i (cs 0) ≠ 0)
  have e₁ := sum_filter_comps_snd (A := A) (XR := R \ (Ico 0 (m + 1)).image rs)
    (XC := C \ (Ico 0 (m + 1)).image cs) (fun j => A (rs m) j ≠ 0)
  rw [← e₀, ← e₁, ← sum_add_distrib]
  refine le_sum_of_mem (fun Y : Finset ι × Finset κ => (Y.1.filter fun i => A i (cs 0) ≠ 0).card +
    (Y.2.filter fun j => A (rs m) j ≠ 0).card) hZ fun Y hY => ?_
  obtain ⟨⟨u, hu, huA⟩, ⟨w, hw, hwA⟩⟩ := h.comp₂_attach hncv hY
  have h1 : 1 ≤ (Y.1.filter fun i => A i (cs 0) ≠ 0).card :=
    card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, huA⟩⟩
  have h2 : 1 ≤ (Y.2.filter fun j => A (rs m) j ≠ 0).card :=
    card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, hwA⟩⟩
  show 2 ≤ (Y.1.filter fun i => A i (cs 0) ≠ 0).card + (Y.2.filter fun j => A (rs m) j ≠ 0).card
  omega

/-- A disconnected nonempty graph has at least two components. -/
theorem two_le_card_comps {XR : Finset ι} {XC : Finset κ} {Y : Finset ι × Finset κ}
    (hY : Y ∈ comps A XR XC) (hc : ¬ IsConn A XR XC) : 2 ≤ (comps A XR XC).card := by
  by_contra hlt
  apply hc
  obtain ⟨v, hv, -⟩ := mem_comps.mp hY
  exact isConn_of_card_comps_le_one ⟨v, hv⟩ (by omega)

/-- `rdeg` cannot grow in a smaller column set. -/
theorem rdeg_mono {C' : Finset κ} (hC : C' ⊆ C) (i : ι) : rdeg A C' i ≤ rdeg A C i :=
  card_le_card (filter_subset_filter _ hC)

/-- `cdeg` cannot grow in a smaller row set. -/
theorem cdeg_mono {R' : Finset ι} (hR : R' ⊆ R) (j : κ) : cdeg A R' j ≤ cdeg A R j :=
  card_le_card (filter_subset_filter _ hR)

end Helpers

/-! ### Frames for `|det|` -/

section Frames

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ} {m : ℕ}

/-- **The frames for a member child `H - P - p₀` of an odd thread, `L ≤ 3`, for `|det|`**:
`L = 1` the rc frames (`thread1_closure_realD`); `L = 3` the path frames
(`path_closure_realD`), which need `deg p₀ ≤ 4`. -/
theorem OddThreadIn.frame₁D (h01 : ZeroOneOn A R C) (hnc : NoContain A R C)
    (h : OddThreadIn A R C rs cs m) (hm1 : m ≤ 1) (ha : 3 ≤ cdeg A R (cs 0))
    (ha4 : m = 1 → cdeg A R (cs 0) ≤ 4)
    (hmem : IsMemberPartD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs)) :
    IHBoundD A R C cStar ∨ IsMemberPartD A R C := by
  have hc01 : cs 0 ≠ cs 1 := fun e => by have := h.inj_c 0 (by omega) 1 (by omega) e; omega
  rcases Nat.lt_or_ge m 1 with hm | hm
  · obtain rfl : m = 0 := by omega
    rw [sdiff_image_Ico_succ, sdiff_image_Ico_succ] at hmem
    refine thread1_closure_realD h01 hnc (h.mem_r 0 le_rfl) (h.mem_c 0 (by omega))
      (h.mem_c 1 le_rfl) hc01.symm (by rw [h.e1 0 le_rfl]; norm_num)
      (by rw [h.e2 0 le_rfl]; norm_num) (fun j hj h1 h2 => ?_) hmem
    by_contra hA
    rcases h.row 0 le_rfl j hj hA with e | e
    · exact h1 e
    · exact h2 e
  · obtain rfl : m = 1 := by omega
    have e1 : R \ (Ico 0 2).image rs = (R.erase (rs 1)).erase (rs 0) := by
      rw [show (2 : ℕ) = 0 + 2 from rfl, sdiff_image_Ico_two, erase_right_comm]
    have e2 : C \ (Ico 0 2).image cs = (C.erase (cs 1)).erase (cs 0) := by
      rw [show (2 : ℕ) = 0 + 2 from rfl, sdiff_image_Ico_two, erase_right_comm]
    have hmem' := hmem
    rw [show (1 + 1 : ℕ) = 2 from rfl, e1, e2] at hmem'
    have hr01 : rs 0 ≠ rs 1 := fun e => by have := h.inj_r 0 (by omega) 1 le_rfl e; omega
    have hc12 : cs 1 ≠ cs 2 := fun e => by have := h.inj_c 1 (by omega) 2 le_rfl e; omega
    have hc02 : cs 0 ≠ cs 2 := fun e => by have := h.inj_c 0 (by omega) 2 le_rfl e; omega
    have c₀ := h.card_N₀
    rw [show (1 + 1 : ℕ) = 2 from rfl, e1] at c₀
    have hS1 : ((C.erase (cs 1)).erase (cs 0)).filter (fun j => A (rs 1) j ≠ 0) = {cs 2} := by
      ext j
      simp only [mem_filter, mem_erase, mem_singleton]
      constructor
      · rintro ⟨⟨hj0, hj1, hjC⟩, hA⟩
        rcases h.row 1 le_rfl j hjC hA with e | e
        · exact absurd e hj1
        · exact e
      · rintro rfl
        exact ⟨⟨hc02.symm, hc12.symm, h.mem_c 2 le_rfl⟩, by rw [h.e2 1 le_rfl]; norm_num⟩
    have ha4' := ha4 rfl
    refine path_closure_realD h01 hnc (h.mem_r 0 (by omega)) (h.mem_r 1 le_rfl) hr01
      (h.mem_c 0 (by omega)) (h.mem_c 1 (by omega)) hc01 (by rw [h.e1 0 (by omega)]; norm_num)
      (by rw [h.e2 0 (by omega)]; norm_num) (by rw [h.e1 1 le_rfl]; norm_num) ?_ ?_ ?_
      (by rw [c₀]; omega) (by rw [c₀]; omega) (by rw [hS1, card_singleton])
      (by rw [hS1, card_singleton]; norm_num) hmem'
    · by_contra hA
      rcases h.row 1 le_rfl (cs 0) (h.mem_c 0 (by omega)) hA with e | e
      · exact hc01 e
      · exact hc02 e
    · intro j hj h1 h2
      by_contra hA
      rcases h.row 0 (by omega) j hj hA with e | e
      · exact h1 e
      · exact h2 e
    · intro i hi h1 h2
      by_contra hA
      rcases h.col 1 le_rfl le_rfl i hi hA with e | e
      · exact h1 e
      · exact h2 e

/-- **The frames for a member child `H - P - q` of an odd thread, `L ≤ 3`, for `|det|`**
(reversed thread). -/
theorem OddThreadIn.frame₂D (h01 : ZeroOneOn A R C) (hnc : NoContain A R C)
    (h : OddThreadIn A R C rs cs m) (hm1 : m ≤ 1) (hb : 3 ≤ cdeg A R (cs (m + 1)))
    (hb4 : m = 1 → cdeg A R (cs (m + 1)) ≤ 4)
    (hmem : IsMemberPartD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs)) :
    IHBoundD A R C cStar ∨ IsMemberPartD A R C :=
  h.rev.frame₁D h01 hnc hm1 (by simpa using hb) (fun hm => by simpa using hb4 hm)
    (by rwa [image_rev_rs, image_rev_cs₁])

/-- **`L = 2`, the child `H - P` a member, for `|det|`** (`thread1_closure_realD`). -/
theorem EvenThreadIn.frame₁_twoD (h01 : ZeroOneOn A R C) (hnc : NoContain A R C)
    (h : EvenThreadIn A R C rs cs 1)
    (hmem : IsMemberPartD A (R \ (Ico 0 1).image rs) (C \ (Ico 1 2).image cs)) :
    IHBoundD A R C cStar ∨ IsMemberPartD A R C := by
  have hc01 : cs 0 ≠ cs 1 := fun e => by have := h.inj_c 0 (by omega) 1 le_rfl e; omega
  rw [sdiff_image_Ico_succ, show (2 : ℕ) = 1 + 1 from rfl, sdiff_image_Ico_succ] at hmem
  refine thread1_closure_realD h01 hnc (h.mem_r 0 (by omega)) (h.mem_c 1 le_rfl)
    (h.mem_c 0 (by omega)) hc01 (by rw [h.e2 0 (by omega)]; norm_num)
    (by rw [h.e1 0 (by omega)]; norm_num) (fun j hj h1 h2 => ?_) hmem
  by_contra hA
  rcases h.row 0 (by omega) j hj hA with e | e
  · exact h2 e
  · exact h1 e

/-- **`L = 4`, the child `H - P` a member, for `|det|`** (`path_closure_realD`; adjacent ends or
not). -/
theorem EvenThreadIn.frame₁_fourD (h01 : ZeroOneOn A R C) (hnc : NoContain A R C)
    (h : EvenThreadIn A R C rs cs 2)
    (hmem : IsMemberPartD A (R \ (Ico 0 2).image rs) (C \ (Ico 1 3).image cs)) :
    IHBoundD A R C cStar ∨ IsMemberPartD A R C := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, sdiff_image_Ico_two, show (3 : ℕ) = 1 + 2 from rfl,
    sdiff_image_Ico_two] at hmem
  have hr01 : rs 0 ≠ rs 1 := fun e => by have := h.inj_r 0 (by omega) 1 (by omega) e; omega
  have hr02 : rs 0 ≠ rs 2 := fun e => by have := h.inj_r 0 (by omega) 2 le_rfl e; omega
  have hr12 : rs 1 ≠ rs 2 := fun e => by have := h.inj_r 1 (by omega) 2 le_rfl e; omega
  have hc12 : cs 1 ≠ cs 2 := fun e => by have := h.inj_c 1 (by omega) 2 le_rfl e; omega
  have hc01 : cs 0 ≠ cs 1 := fun e => by have := h.inj_c 0 (by omega) 1 (by omega) e; omega
  have hc02 : cs 0 ≠ cs 2 := fun e => by have := h.inj_c 0 (by omega) 2 le_rfl e; omega
  have hS0 : ((R.erase (rs 0)).erase (rs 1)).filter (fun i => A i (cs 2) ≠ 0) = {rs 2} := by
    ext i
    simp only [mem_filter, mem_erase, mem_singleton]
    constructor
    · rintro ⟨⟨hi1, hi0, hiR⟩, hA⟩
      rcases h.col 2 (by omega) le_rfl i hiR hA with e | e
      · exact absurd e hi1
      · exact e
    · rintro rfl
      exact ⟨⟨hr12.symm, hr02.symm, h.mem_r 2 le_rfl⟩, by rw [h.e1 2 le_rfl]; norm_num⟩
  have hS1 : ((C.erase (cs 1)).erase (cs 2)).filter (fun j => A (rs 0) j ≠ 0) = {cs 0} := by
    ext j
    simp only [mem_filter, mem_erase, mem_singleton]
    constructor
    · rintro ⟨⟨hj2, hj1, hjC⟩, hA⟩
      rcases h.row 0 (by omega) j hjC hA with e | e
      · exact e
      · exact absurd e hj1
    · rintro rfl
      exact ⟨⟨hc02, hc01, h.mem_c 0 (by omega)⟩, by rw [h.e1 0 (by omega)]; norm_num⟩
  refine path_closure_realD h01 hnc (x₁ := rs 1) (x₃ := rs 0) (y₀ := cs 2) (y₂ := cs 1)
    (h.mem_r 1 (by omega)) (h.mem_r 0 (by omega)) hr01.symm (h.mem_c 2 le_rfl)
    (h.mem_c 1 (by omega)) hc12.symm (by rw [h.e2 1 (by omega)]; norm_num)
    (by rw [h.e1 1 (by omega)]; norm_num) (by rw [h.e2 0 (by omega)]; norm_num) ?_ ?_ ?_
    (by rw [hS0, card_singleton]) (by rw [hS0, card_singleton]; norm_num)
    (by rw [hS1, card_singleton]) (by rw [hS1, card_singleton]; norm_num) hmem
  · by_contra hA
    rcases h.row 0 (by omega) (cs 2) (h.mem_c 2 le_rfl) hA with e | e
    · exact hc02 e.symm
    · exact hc12 e.symm
  · intro j hj h1 h2
    by_contra hA
    rcases h.row 1 (by omega) j hj hA with e | e
    · exact h2 e
    · exact h1 e
  · intro i hi h1 h2
    by_contra hA
    rcases h.col 1 le_rfl (by omega) i hi hA with e | e
    · exact h2 e
    · exact h1 e

/-- **`L = 2`, the child `H - P - p₀ - q` a connected member, for `|det|`** (`path_closure_realD`;
needs `deg p₀, deg q ≤ 4`). -/
theorem EvenThreadIn.frame₂_twoD (h01 : ZeroOneOn A R C) (hnc : NoContain A R C)
    (h : EvenThreadIn A R C rs cs 1) (hadj : A (rs 1) (cs 0) = 0)
    (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs 1)) (ha4 : cdeg A R (cs 0) ≤ 4)
    (hb4 : rdeg A C (rs 1) ≤ 4)
    (hmem : IsMemberPartD A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs)) :
    IHBoundD A R C cStar ∨ IsMemberPartD A R C := by
  have c₀ := h.card_N₀ hadj
  have cq := h.card_Nq hadj
  have e1 : R \ (Ico 0 2).image rs = (R.erase (rs 1)).erase (rs 0) := by
    rw [show (2 : ℕ) = 0 + 2 from rfl, sdiff_image_Ico_two, erase_right_comm]
  have e2 : C \ (Ico 0 2).image cs = (C.erase (cs 1)).erase (cs 0) := by
    rw [show (2 : ℕ) = 0 + 2 from rfl, sdiff_image_Ico_two, erase_right_comm]
  rw [show (1 + 1 : ℕ) = 2 from rfl, e1] at c₀
  rw [show (1 + 1 : ℕ) = 2 from rfl, e2] at cq
  rw [e1, e2] at hmem
  have hr01 : rs 0 ≠ rs 1 := fun e => by have := h.inj_r 0 (by omega) 1 le_rfl e; omega
  have hc01 : cs 0 ≠ cs 1 := fun e => by have := h.inj_c 0 (by omega) 1 le_rfl e; omega
  refine path_closure_realD h01 hnc (x₁ := rs 0) (x₃ := rs 1) (y₀ := cs 0) (y₂ := cs 1)
    (h.mem_r 0 (by omega)) (h.mem_r 1 le_rfl) hr01 (h.mem_c 0 (by omega)) (h.mem_c 1 le_rfl)
    hc01 (by rw [h.e1 0 (by omega)]; norm_num) (by rw [h.e2 0 (by omega)]; norm_num)
    (by rw [h.e1 1 le_rfl]; norm_num) hadj ?_ ?_ (by rw [c₀]; omega) (by rw [c₀]; omega)
    (by rw [cq]; omega) (by rw [cq]; omega) hmem
  · intro j hj h1 h2
    by_contra hA
    rcases h.row 0 (by omega) j hj hA with e | e
    · exact h1 e
    · exact h2 e
  · intro i hi h1 h2
    by_contra hA
    rcases h.col 1 le_rfl le_rfl i hi hA with e | e
    · exact h1 e
    · exact h2 e

end Frames

end ABW
