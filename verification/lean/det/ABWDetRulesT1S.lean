import ABWDetRulesExc

/-!
# Rule lemmas for `|det|`: T1 with a parametrized grandchild sum (`Det.t1_rule_sumS`)

The permanent's `t1_rule_sum` (`ABWStepT1`, ported as `Det.t1_rule_sum` in `ABWDetRulesExc`) closes
T1 when the two grandchildren `G_{w₀}`, `G_{w₁}` of a child whose inner neighbours are both high
have bounds of sum `≤ 2.0591`. For `|det|` that sum can exceed `2.0591` (a `θ(3,3,3)` side
component hanging from `p` with pattern `(1,3)` has `b = 1.0508` without a low `u`), and the T1
step (`ABWDetStepT1`, `T1Cfg.grand_sumD`) proves `b′(G_{w₀}) + b′(G_{w₁}) ≤ 2.07` instead.

* `t1ChildSS S`, `t1_sum_leS S`, `Det.t1_rule_sumS S`: the permanent's `t1ChildS`, `t1_sum_le` and
  the rule with the sum constant `S` as a parameter, under the two closed-form conditions
  `S · 6θ³θ₀⁷/μ⁶ ≤ 1` (all four outer neighbours high) and `S θ₀⁶/μ⁴ + θ₀² c*/μ² ≤ c*` (one low).
  Exact thresholds (`runs/lean_support/t1/t1margins.py`): `S ≤ 2.083645` and `S ≤ 2.083452`.
* The rows at `S = 2.07`: `t1_sum_closed_allHigh₂` (value `0.99345`) and `t1_sum_closed_oneLow₂`
  (value `0.99682 c*`).
* `cStar_le_8753`: `c* ≤ 0.8753` (value `0.875228`), a constant of `grand_sumD`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

/-! ### The closed forms at `S = 2.07` -/

section Arith

/-- `c* ≤ 0.8753` (value `0.875228`). -/
theorem cStar_le_8753 : cStar ≤ 0.8753 := by
  have hθ := θ_pos
  rw [cStar]
  calc μ ^ 2 / (3 * θ ^ 4) ≤ (1.2548346929 : ℝ) ^ 2 / (3 * θ ^ 4) := by
        gcongr <;> first | exact μ_le | exact μ_pos.le
    _ ≤ 0.8753 := by norm_num [θ]

/-- The T1 closed form with sum-bounded children, all four outer neighbours high, at `S = 2.07`:
`2.07 · 6θ³θ₀⁷/μ⁶ ≤ 1` (value `0.99345`). -/
theorem t1_sum_closed_allHigh₂ : 2.07 * (6 * θ ^ 3 * θ₀ ^ 7 / μ ^ 6) ≤ 1 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (42 : ℕ) ≠ 0),
    show (2.07 * (6 * θ ^ 3 * θ₀ ^ 7 / μ ^ 6)) ^ 42 =
      2.07 ^ 42 * 6 ^ 42 * θ ^ 126 * (θ₀ ^ 42) ^ 7 / (μ ^ 42) ^ 6 by ring,
    θ₀_pow_42, μ_pow_42, θ]
  norm_num

/-- The T1 closed form with one low outer neighbour, at `S = 2.07`:
`2.07 θ₀⁶/μ⁴ + θ₀² c*/μ² ≤ c*` (value `0.99682 c*`). -/
theorem t1_sum_closed_oneLow₂ : 2.07 * (θ₀ ^ 6 / μ ^ 4) + θ₀ ^ 2 * cStar / μ ^ 2 ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have hμ' : μ ≠ 0 := hμ.ne'; have hθ' : θ ≠ 0 := hθ.ne'
  have e : 2.07 * (θ₀ ^ 6 / μ ^ 4) + θ₀ ^ 2 * cStar / μ ^ 2 =
      2.07 * θ₀ ^ 6 / μ ^ 4 + θ₀ ^ 2 / (3 * θ ^ 4) := by
    rw [cStar]; field_simp; ring
  rw [e, cStar]
  calc 2.07 * θ₀ ^ 6 / μ ^ 4 + θ₀ ^ 2 / (3 * θ ^ 4)
      ≤ 2.07 * (0.8945098943 : ℝ) ^ 6 / (1.2548346928 : ℝ) ^ 4 +
          (0.8945098943 : ℝ) ^ 2 / (3 * θ ^ 4) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- A T1 child, with the grandchild sum constant `S`: `min(class bound, S · t1Gx)` when both of its
inner neighbours are high, its class bound otherwise (`t1ChildS` with `S` for `2.0591`). -/
noncomputable def t1ChildSS (S : ℝ) (a b c d : ℕ) : ℝ :=
  if 3 < c ∧ 3 < d then min (t1One a b) (S * t1Gx a b c d) else t1One a b

/-- **The T1 certificate with sum-bounded children, constant `S`** (`t1_sum_le` with `S`): `≤ c*`
when at least three of the four outer neighbours are high, given the two closed forms. -/
theorem t1_sum_leS (S : ℝ) (hS₁ : S * (6 * θ ^ 3 * θ₀ ^ 7 / μ ^ 6) ≤ 1)
    (hS₂ : S * (θ₀ ^ 6 / μ ^ 4) + θ₀ ^ 2 * cStar / μ ^ 2 ≤ cStar)
    (a b c d : ℕ) (hhigh : 3 ≤ isHigh a + isHigh b + isHigh c + isHigh d) :
    t1ChildSS S a b c d + t1ChildSS S c d a b ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  have inner : ∀ a b c d : ℕ, 3 < c → 3 < d → t1ChildSS S a b c d ≤ S * t1Gx a b c d := by
    intro a b c d hc hd
    unfold t1ChildSS; rw [if_pos ⟨hc, hd⟩]; exact min_le_right _ _
  have one : ∀ a b c d : ℕ, ¬ (3 < c ∧ 3 < d) → t1ChildSS S a b c d = t1One a b := by
    intro a b c d h; unfold t1ChildSS; rw [if_neg h]
  by_cases h₁ : a ≤ 3 <;> by_cases h₂ : b ≤ 3 <;> by_cases h₃ : c ≤ 3 <;> by_cases h₄ : d ≤ 3 <;>
    simp only [isHigh, h₁, h₂, h₃, h₄, ↓reduceIte] at hhigh
  all_goals first
    | omega
    | (have k1 := inner a b c d (by omega) (by omega)
       have k2 := inner c d a b (by omega) (by omega)
       rw [t1Gx_val_allHigh h₁ h₂ h₃ h₄] at k1
       rw [t1Gx_val_allHigh h₃ h₄ h₁ h₂] at k2
       have key := mul_le_mul_of_nonneg_right hS₁ hcs.le
       have e : S * (3 * θ ^ 3 * θ₀ ^ 7 / μ ^ 6 * cStar) +
           S * (3 * θ ^ 3 * θ₀ ^ 7 / μ ^ 6 * cStar) =
           S * (6 * θ ^ 3 * θ₀ ^ 7 / μ ^ 6) * cStar := by ring
       linarith)
    | (have k1 := inner a b c d (by omega) (by omega)
       rw [t1Gx_val_oneLow (by tauto) h₃ h₄] at k1
       rw [one c d a b (by omega), t1One_high h₃ h₄]
       linarith)
    | (have k2 := inner c d a b (by omega) (by omega)
       rw [t1Gx_val_oneLow (by tauto) h₁ h₂] at k2
       rw [one a b c d (by omega), t1One_high h₁ h₂]
       linarith)

/-- The two closed forms hold at `S = 2.07`. -/
theorem t1_sum_le₂ (a b c d : ℕ) (hhigh : 3 ≤ isHigh a + isHigh b + isHigh c + isHigh d) :
    t1ChildSS 2.07 a b c d + t1ChildSS 2.07 c d a b ≤ cStar :=
  t1_sum_leS 2.07 t1_sum_closed_allHigh₂ t1_sum_closed_oneLow₂ a b c d hhigh

end Arith

namespace Det

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ}

/-- **T1 with sum-bounded children, sum constant `S`** (`Det.t1_rule_sum` with `S` for `2.0591`). A
child whose two inner neighbours are high (degree `≥ 4`) has grandchildren with bounds of sum
`≤ S`; the children themselves are bounded by `c*`. Given the two closed forms for `S`,
`|det H| ≤ c* Ψ(H)`. -/
theorem t1_rule_sumS (S : ℝ) (hS₁ : S * (6 * θ ^ 3 * θ₀ ^ 7 / μ ^ 6) ≤ 1)
    (hS₂ : S * (θ₀ ^ 6 / μ ^ 4) + θ₀ ^ 2 * cStar / μ ^ 2 ≤ cStar)
    (h : OddThreadIn A R C rs cs 0) {u₀ u₁ w₀ w₁ : ι} (hu : u₀ ≠ u₁)
    (hw : w₀ ≠ w₁)
    (hN₀ : (R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0) = {u₀, u₁})
    (hNq : (R.erase (rs 0)).filter (fun i => A i (cs 1) ≠ 0) = {w₀, w₁})
    (hu₀ : A u₀ (cs 0) = 1) (hu₁ : A u₁ (cs 0) = 1) (hw₀ : A w₀ (cs 1) = 1)
    (hw₁ : A w₁ (cs 1) = 1) (hw₀p : A w₀ (cs 0) = 0) (hw₁p : A w₁ (cs 0) = 0)
    (ha : 2 ≤ rdeg A C u₀) (hb : 2 ≤ rdeg A C u₁) (hc : 2 ≤ rdeg A C w₀) (hd : 2 ≤ rdeg A C w₁)
    (hhigh : 3 ≤ isHigh (rdeg A C u₀) + isHigh (rdeg A C u₁) + isHigh (rdeg A C w₀) +
      isHigh (rdeg A C w₁))
    {B₁ B₂ G₁₀ G₁₁ G₂₀ G₂₁ : ℝ}
    (hIH₁ : IHBoundD A (R.erase (rs 0)) (C.erase (cs 0)) B₁) (hB₁ : B₁ ≤ cStar)
    (hIH₂ : IHBoundD A (R.erase (rs 0)) (C.erase (cs 1)) B₂) (hB₂ : B₂ ≤ cStar)
    (hIH₁₀ : IHBoundD A ((R.erase (rs 0)).erase w₀) ((C.erase (cs 0)).erase (cs 1)) G₁₀)
    (hIH₁₁ : IHBoundD A ((R.erase (rs 0)).erase w₁) ((C.erase (cs 0)).erase (cs 1)) G₁₁)
    (hIH₂₀ : IHBoundD A ((R.erase (rs 0)).erase u₀) ((C.erase (cs 1)).erase (cs 0)) G₂₀)
    (hIH₂₁ : IHBoundD A ((R.erase (rs 0)).erase u₁) ((C.erase (cs 1)).erase (cs 0)) G₂₁)
    (h₁₀ : 0 ≤ G₁₀) (h₁₁ : 0 ≤ G₁₁) (h₂₀ : 0 ≤ G₂₀) (h₂₁ : 0 ≤ G₂₁)
    (hG₁ : 3 < rdeg A C w₀ → 3 < rdeg A C w₁ → G₁₀ + G₁₁ ≤ S)
    (hG₂ : 3 < rdeg A C u₀ → 3 < rdeg A C u₁ → G₂₀ + G₂₁ ≤ S) :
    IHBoundD A R C cStar := by
  have hx : rs 0 ∈ R := h.mem_r 0 le_rfl
  have hp : cs 0 ∈ C := h.mem_c 0 (by omega)
  have hq : cs 1 ∈ C := h.mem_c 1 le_rfl
  have hpq : cs 0 ≠ cs 1 := fun e => by have := h.inj_c 0 (by omega) 1 le_rfl e; omega
  have hxp : A (rs 0) (cs 0) ≠ 0 := by rw [h.e1 0 le_rfl]; norm_num
  have hxq : A (rs 0) (cs 1) ≠ 0 := by rw [h.e2 0 le_rfl]; norm_num
  have hrow : ∀ j ∈ C, A (rs 0) j ≠ 0 → j = cs 0 ∨ j = cs 1 := h.row 0 le_rfl
  have hrow' : ∀ j ∈ C, A (rs 0) j ≠ 0 → j = cs 1 ∨ j = cs 0 := fun j hj hA => (hrow j hj hA).symm
  -- the `u`'s are not adjacent to `q` (else they would be `w`'s, adjacent to `p₀`)
  have hnq : ∀ u ∈ ({u₀, u₁} : Finset ι), A u (cs 1) = 0 := by
    intro u hu'
    by_contra hA
    have hur : u ∈ R.erase (rs 0) := by rw [← hN₀] at hu'; exact (mem_filter.mp hu').1
    have hup : A u (cs 0) ≠ 0 := by rw [← hN₀] at hu'; exact (mem_filter.mp hu').2
    have huw : u ∈ ({w₀, w₁} : Finset ι) := by rw [← hNq]; exact mem_filter.mpr ⟨hur, hA⟩
    rcases mem_insert.mp huw with rfl | h'
    · exact hup hw₀p
    · rw [mem_singleton.mp h'] at hup; exact hup hw₁p
  have hu₀q := hnq u₀ (by simp)
  have hu₁q := hnq u₁ (by simp)
  have hNq' : (R.erase (rs 0)).filter (fun i => A i (cs 1) ≠ 0) = {w₁, w₀} := by
    rw [hNq, pair_comm]
  have hN₀' : (R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0) = {u₁, u₀} := by
    rw [hN₀, pair_comm]
  -- potentials
  have g10 := Psi_T1_grand A hx hp hq hpq hxp hxq hrow hu hw hN₀ hNq hw₀p hw₁p
  have g11 := Psi_T1_grand A hx hp hq hpq hxp hxq hrow hu hw.symm hN₀ hNq' hw₁p hw₀p
  have g20 := Psi_T1_grand A hx hq hp hpq.symm hxq hxp hrow' hw hu hNq hN₀ hu₀q hu₁q
  have g21 := Psi_T1_grand A hx hq hp hpq.symm hxq hxp hrow' hw hu.symm hNq hN₀' hu₁q hu₀q
  have hdp : cdeg A R (cs 0) = 3 := cdeg_three_of hx hxp hu hN₀
  have hdq : cdeg A R (cs 1) = 3 := cdeg_three_of hx hxq hw hNq
  have hdx : rdeg A C (rs 0) = 2 := rdeg_eq_two hp hq hpq hxp hxq hrow
  have f1 : (C.erase (cs 0)).filter (fun j => A (rs 0) j ≠ 0) = {cs 1} := by
    ext j; simp only [mem_filter, mem_erase, mem_singleton]; constructor
    · rintro ⟨⟨hjp, hj⟩, hA⟩
      rcases hrow j hj hA with e | e
      · exact absurd e hjp
      · exact e
    · rintro rfl; exact ⟨⟨hpq.symm, hq⟩, hxq⟩
  have f2 : (C.erase (cs 1)).filter (fun j => A (rs 0) j ≠ 0) = {cs 0} := by
    ext j; simp only [mem_filter, mem_erase, mem_singleton]; constructor
    · rintro ⟨⟨hjq, hj⟩, hA⟩
      rcases hrow j hj hA with e | e
      · exact e
      · exact absurd e hjq
    · rintro rfl; exact ⟨⟨hpq, hp⟩, hxp⟩
  have c1 := Psi_erase_pair A hx hp hxp
  rw [hdx, hdp, f1, prod_singleton, hN₀, prod_pair hu, hdq] at c1
  have c2 := Psi_erase_pair A hx hq hxq
  rw [hdx, hdq, f2, prod_singleton, hNq, prod_pair hw, hdp] at c2
  -- the inner steps
  have i1 := IHBoundD.col_two (mem_erase.mpr ⟨hpq.symm, hq⟩) hw hNq hw₀ hw₁ hIH₁₀ hIH₁₁
  have i2 := IHBoundD.col_two (mem_erase.mpr ⟨hpq, hp⟩) hu hN₀ hu₀ hu₁ hIH₂₀ hIH₂₁
  -- lengths of the second-neighbour lists
  have la := (length_degList _ (cdeg A R)).trans
    (card_nbr_erase_two A hp (by rw [hu₀]; norm_num) hu₀q)
  have lb := (length_degList _ (cdeg A R)).trans
    (card_nbr_erase_two A hp (by rw [hu₁]; norm_num) hu₁q)
  have lc := (length_degList _ (cdeg A R)).trans
    (card_nbr_erase_two A hq (by rw [hw₀]; norm_num) hw₀p)
  have ld := (length_degList _ (cdeg A R)).trans
    (card_nbr_erase_two A hq (by rw [hw₁]; norm_num) hw₁p)
  have key := t1_sum_leS S hS₁ hS₂ _ _ _ _ hhigh
  have hP := Psi_pos A R C
  have hμ := μ_pos; have hθ := θ_pos
  have hr : ∀ d, 0 ≤ r d := fun d => (r_pos d).le
  have cnn : ∀ y₁ y₂ : ι, 0 ≤ μ⁻¹ ^ 2 / (ψ 2 * ψ 3) * r 3 * (r (rdeg A C y₁) * r (rdeg A C y₂)) :=
    fun y₁ y₂ => mul_nonneg (mul_nonneg (div_nonneg (by positivity)
      (mul_pos (ψ_pos _) (ψ_pos _)).le) (hr _)) (mul_nonneg (hr _) (hr _))
  have idX : ∀ (z n₁ n₂ y : ι) (S : Finset κ), μ⁻¹ ^ 4 / (θ * ψ (rdeg A C z)) *
      (r (rdeg A C n₁) * r (rdeg A C n₂) * r (rdeg A C y)) * (∏ j ∈ S, r (cdeg A R j)) =
      t1GrandX (rdeg A C n₁) (rdeg A C n₂) (rdeg A C y) (rdeg A C z) (degList S (cdeg A R)) := by
    intro z n₁ n₂ y S
    unfold t1GrandX; rw [prod_degList, ψ_two, ψ_three]; ring
  -- the inner expansion of a child whose inner neighbours are high
  have inner : ∀ (z₀ z₁ n₁ n₂ : ι) (S₀ S₁ : Finset κ) (G₀ G₁ : ℝ),
      2 ≤ rdeg A C z₀ → 2 ≤ rdeg A C z₁ →
      (degList S₀ (cdeg A R)).length = rdeg A C z₀ - 1 →
      (degList S₁ (cdeg A R)).length = rdeg A C z₁ - 1 →
      0 ≤ G₀ → 0 ≤ G₁ → 3 < rdeg A C z₀ → 3 < rdeg A C z₁ → G₀ + G₁ ≤ S →
      G₀ * (Psi A R C * (μ⁻¹ ^ 4 / (θ * ψ (rdeg A C z₀)) *
          (r (rdeg A C n₁) * r (rdeg A C n₂) * r (rdeg A C z₁)) * ∏ j ∈ S₀, r (cdeg A R j))) +
        G₁ * (Psi A R C * (μ⁻¹ ^ 4 / (θ * ψ (rdeg A C z₁)) *
          (r (rdeg A C n₁) * r (rdeg A C n₂) * r (rdeg A C z₀)) * ∏ j ∈ S₁, r (cdeg A R j))) ≤
        S * t1Gx (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁) * Psi A R C := by
    intro z₀ z₁ n₁ n₂ S₀ S₁ G₀ G₁ hz₀ hz₁ l₀ l₁ hG₀ hG₁ hh₀ hh₁ hsum
    have hP0 := Psi_pos A R C
    have hT := t1Gx_nonneg (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁)
    have c0 := t1GrandX_le (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₁) (rdeg A C z₀) hz₀ _ l₀
    rw [t1Gx_swap_high hh₀ hh₁, ← idX z₀ n₁ n₂ z₁ S₀] at c0
    have c1 := t1GrandX_le (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁) hz₁ _ l₁
    rw [← idX z₁ n₁ n₂ z₀ S₁] at c1
    have a0 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c0 hP0.le) hG₀
    have a1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c1 hP0.le) hG₁
    have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hT) hP0.le
    calc _ ≤ G₀ * (Psi A R C * t1Gx (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁)) +
          G₁ * (Psi A R C * t1Gx (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁)) :=
          add_le_add a0 a1
      _ = (G₀ + G₁) * t1Gx (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁) *
          Psi A R C := by ring
      _ ≤ _ := hs
  have k1 : min B₁ ((G₁₀ * Psi A ((R.erase (rs 0)).erase w₀) ((C.erase (cs 0)).erase (cs 1)) +
      G₁₁ * Psi A ((R.erase (rs 0)).erase w₁) ((C.erase (cs 0)).erase (cs 1))) /
        Psi A (R.erase (rs 0)) (C.erase (cs 0))) * Psi A (R.erase (rs 0)) (C.erase (cs 0)) ≤
      t1ChildSS S (rdeg A C u₀) (rdeg A C u₁) (rdeg A C w₀) (rdeg A C w₁) * Psi A R C := by
    have one1 : B₁ * Psi A (R.erase (rs 0)) (C.erase (cs 0)) ≤
        t1One (rdeg A C u₀) (rdeg A C u₁) * Psi A R C := by
      rw [c1]
      refine (bound_mul_le hP.le (cnn u₀ u₁) hB₁).trans (le_of_eq ?_)
      unfold t1One; rw [cb_cons_of_le (le_refl 3)]; ring
    unfold t1ChildSS
    split_ifs with hcd
    · rw [min_mul_of_nonneg _ _ hP.le]
      refine min_mul_le_min (Psi_pos _ _ _) one1 ?_
      rw [div_mul_cancel₀ _ (Psi_pos _ _ _).ne', g10, g11]
      exact inner w₀ w₁ u₀ u₁ _ _ G₁₀ G₁₁ hc hd lc ld h₁₀ h₁₁ hcd.1 hcd.2 (hG₁ hcd.1 hcd.2)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Psi_pos _ _ _).le).trans one1
  have k2 : min B₂ ((G₂₀ * Psi A ((R.erase (rs 0)).erase u₀) ((C.erase (cs 1)).erase (cs 0)) +
      G₂₁ * Psi A ((R.erase (rs 0)).erase u₁) ((C.erase (cs 1)).erase (cs 0))) /
        Psi A (R.erase (rs 0)) (C.erase (cs 1))) * Psi A (R.erase (rs 0)) (C.erase (cs 1)) ≤
      t1ChildSS S (rdeg A C w₀) (rdeg A C w₁) (rdeg A C u₀) (rdeg A C u₁) * Psi A R C := by
    have one2 : B₂ * Psi A (R.erase (rs 0)) (C.erase (cs 1)) ≤
        t1One (rdeg A C w₀) (rdeg A C w₁) * Psi A R C := by
      rw [c2]
      refine (bound_mul_le hP.le (cnn w₀ w₁) hB₂).trans (le_of_eq ?_)
      unfold t1One; rw [cb_cons_of_le (le_refl 3)]; ring
    unfold t1ChildSS
    split_ifs with hab
    · rw [min_mul_of_nonneg _ _ hP.le]
      refine min_mul_le_min (Psi_pos _ _ _) one2 ?_
      rw [div_mul_cancel₀ _ (Psi_pos _ _ _).ne', g20, g21]
      exact inner u₀ u₁ w₀ w₁ _ _ G₂₀ G₂₁ ha hb la lb h₂₀ h₂₁ hab.1 hab.2 (hG₂ hab.1 hab.2)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Psi_pos _ _ _).le).trans one2
  -- the thread identity with the two-level child bounds
  have hR1 := sdiff_image_Ico_succ R rs 0
  have hC1 := sdiff_image_Ico_succ C cs 0
  have hC2 := sdiff_image_Ico_succ C cs 1
  refine thread_odd_rule A rs cs 0 R C h (by rw [hR1, hC1]; exact hIH₁.min i1)
    (by rw [hR1, hC2]; exact hIH₂.min i2) ?_
  rw [hR1, hC1, hC2]
  calc _ ≤ t1ChildSS S (rdeg A C u₀) (rdeg A C u₁) (rdeg A C w₀) (rdeg A C w₁) * Psi A R C +
      t1ChildSS S (rdeg A C w₀) (rdeg A C w₁) (rdeg A C u₀) (rdeg A C u₁) * Psi A R C := by
        rw [one_mul, one_mul]; exact add_le_add k1 k2
    _ = (t1ChildSS S (rdeg A C u₀) (rdeg A C u₁) (rdeg A C w₀) (rdeg A C w₁) +
      t1ChildSS S (rdeg A C w₀) (rdeg A C w₁) (rdeg A C u₀) (rdeg A C u₁)) * Psi A R C := by ring
    _ ≤ cStar * Psi A R C := mul_le_mul_of_nonneg_right key hP.le

end Det

end ABW
