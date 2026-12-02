import ABWDetStepP6

/-!
# Milestone 8, ninth part: T2 for `|det|` up to its frames (`c1T2ResD`)

The permanent's T2 residual (`ABWStepT2`, `c1T2Res`) for `|det|`. The T2 configuration: an even
thread `p₀ - x₁ - y - q` (`L = 2`, ends of degree 3, not adjacent), all four outer neighbours
`u₀, u₁` (of `p₀`) and `w₀, w₁` (of `q`) of degree `≥ 4`, no member component in either child.
The inner expansion of `X₁ = H - x₁ - y` at `p₀` has the grandchildren `G_u = H - x₁ - y - p₀ - u`.

* `t2_comp_mem`, `t2_not_both_split` (the permanent's, generic): every component of `G_u` contains
  `q` or `u'`, and the two grandchildren are not both split.
* **`t2_comp_le_K2D`** (the determinant `t2_comp_le_one`): a component of `G_u` without `q` hangs
  from `p₀` (through `u'` only, `α = 1`) and `u`; by the thick lemma
  (`memberPart_two_endsD_le_K2`) it has `b ≤ 1.0591`: `C₆` would need `α = β ≥ 2`. **It can
  exceed 1**: `θ(3,3,3)` attached `(1,3)` has `b = 1.0508` (the permanent's bound `b ≤ 1` fails).
* So every grandchild has `b′ ≤ hE · 1.0591 ≤ 1.17`, and **`Det.t2_rule_exc₁₇`** (`t2_rule_exc`
  with the exceptional grandchild at `1.17` instead of `hE`: `≤ 0.99435 c*`, row
  `t2_exc_closed₁₇`) closes with the other grandchild a connected non-member (`b′ = c*`).
* A grandchild that is itself a member part is a **T2 frame**: the hypothesis `C1T2FrameD` (the
  determinant T1/T2 grandchild frames, `t12Frame` without the `C₄` filter, not yet checked).

`c1T2ResD : C1T2FrameD ι κ → C1T2ResD ι κ`; `theoremDet_of_res₄`, `brConjecture_of_res₄`: the
determinant theorem and the conjecture from P4\*, T1 and the T2 frames.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

/-- `θ₀⁵c*/(θμ⁴) + 1.17 θ₀⁵/(θμ⁴) + θ₀⁴/(θ²μ⁴) ≤ c*` (value `0.99435 c*`): T2 with one grandchild
at its class bound `c*` and the other at `1.17 ≥ 1.0591 hE`. -/
theorem t2_exc_closed₁₇ :
    θ₀ ^ 5 * cStar / (θ * μ ^ 4) + 1.17 * (θ₀ ^ 5 / (θ * μ ^ 4)) + θ₀ ^ 4 / (θ ^ 2 * μ ^ 4) ≤
      cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : θ₀ ^ 5 * cStar / (θ * μ ^ 4) + 1.17 * (θ₀ ^ 5 / (θ * μ ^ 4)) +
      θ₀ ^ 4 / (θ ^ 2 * μ ^ 4) =
      θ₀ ^ 5 / (3 * θ ^ 5 * μ ^ 2) + 1.17 * θ₀ ^ 5 / (θ * μ ^ 4) + θ₀ ^ 4 / (θ ^ 2 * μ ^ 4) := by
    rw [cStar]; field_simp; ring
  rw [e, cStar]
  calc θ₀ ^ 5 / (3 * θ ^ 5 * μ ^ 2) + 1.17 * θ₀ ^ 5 / (θ * μ ^ 4) + θ₀ ^ 4 / (θ ^ 2 * μ ^ 4)
      ≤ (0.8945098943 : ℝ) ^ 5 / (3 * θ ^ 5 * (1.2548346928 : ℝ) ^ 2) +
          1.17 * (0.8945098943 : ℝ) ^ 5 / (θ * (1.2548346928 : ℝ) ^ 4) +
          (0.8945098943 : ℝ) ^ 4 / (θ ^ 2 * (1.2548346928 : ℝ) ^ 4) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

namespace Det

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ}

/-- **T2 with one grandchild at `1.17`** (`≥ 1.0591 hE`): as `Det.t2_rule_exc`, with the
exceptional grandchild bound `1.17` in place of `hE`; `≤ 0.99435 c*` (`t2_exc_closed₁₇`). -/
theorem t2_rule_exc₁₇ (h : EvenThreadIn A R C rs cs 1) (hadj : A (rs 1) (cs 0) = 0) {u₀ u₁ : ι}
    {w₀ w₁ : κ} (hu : u₀ ≠ u₁) (hw : w₀ ≠ w₁)
    (hN₀ : (R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0) = {u₀, u₁})
    (hNq : (C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0) = {w₀, w₁})
    (hu₀ : A u₀ (cs 0) = 1) (hu₁ : A u₁ (cs 0) = 1)
    (ha : 4 ≤ rdeg A C u₀) (hb : 4 ≤ rdeg A C u₁) (hc : 4 ≤ cdeg A R w₀) (hd : 4 ≤ cdeg A R w₁)
    {B₁ B₂ G₀ G₁ : ℝ}
    (hIH₁ : IHBoundD A (R.erase (rs 0)) (C.erase (cs 1)) B₁)
    (hIH₂ : IHBoundD A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs) B₂)
    (hB₂ : B₂ ≤ cb [rdeg A C u₀, rdeg A C u₁, cdeg A R w₀, cdeg A R w₁])
    (hIH₁₀ : IHBoundD A ((R.erase (rs 0)).erase u₀) ((C.erase (cs 1)).erase (cs 0)) G₀)
    (hIH₁₁ : IHBoundD A ((R.erase (rs 0)).erase u₁) ((C.erase (cs 1)).erase (cs 0)) G₁)
    (hG : (G₀ ≤ cb ([3, rdeg A C u₁] ++
        degList (((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₀ j ≠ 0)) (cdeg A R)) ∧
        G₁ ≤ 1.17) ∨
      (G₀ ≤ 1.17 ∧ G₁ ≤ cb ([3, rdeg A C u₀] ++
        degList (((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₁ j ≠ 0)) (cdeg A R)))) :
    IHBoundD A R C cStar := by
  have hp₁ : rs 0 ∈ R := h.mem_r 0 (by omega)
  have hq : rs 1 ∈ R := h.mem_r 1 le_rfl
  have hp₀ : cs 0 ∈ C := h.mem_c 0 (by omega)
  have hp₂ : cs 1 ∈ C := h.mem_c 1 le_rfl
  have hqp : rs 1 ≠ rs 0 := fun e => by have := h.inj_r 1 le_rfl 0 (by omega) e; omega
  have hpp : cs 0 ≠ cs 1 := fun e => by have := h.inj_c 0 (by omega) 1 le_rfl e; omega
  have h₁₀ : A (rs 0) (cs 0) ≠ 0 := by rw [h.e1 0 (by omega)]; norm_num
  have h₁₂ : A (rs 0) (cs 1) ≠ 0 := by rw [h.e2 0 (by omega)]; norm_num
  have hq₂ : A (rs 1) (cs 1) ≠ 0 := by rw [h.e1 1 le_rfl]; norm_num
  have hrow : ∀ j ∈ C, A (rs 0) j ≠ 0 → j = cs 0 ∨ j = cs 1 := h.row 0 (by omega)
  have hcol : ∀ i ∈ R, A i (cs 1) ≠ 0 → i = rs 0 ∨ i = rs 1 := h.col 1 le_rfl le_rfl
  have himR : ∀ i, i ∈ (Ico 0 2).image rs ↔ i = rs 0 ∨ i = rs 1 := by
    intro i; simp only [mem_image, mem_Ico]
    constructor
    · rintro ⟨k, ⟨_, hk⟩, rfl⟩
      interval_cases k
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
  have himC : ∀ j, j ∈ (Ico 0 2).image cs ↔ j = cs 0 ∨ j = cs 1 := by
    intro j; simp only [mem_image, mem_Ico]
    constructor
    · rintro ⟨k, ⟨_, hk⟩, rfl⟩
      interval_cases k
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
  -- the neighbourhoods inside `H - p₁` and `H - p₂`
  have hN₀' : (R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0) = {u₀, u₁} := by
    rw [← hN₀]; ext i
    simp only [mem_filter, mem_erase, mem_sdiff, himR]
    constructor
    · rintro ⟨⟨hi0, hiR⟩, hA⟩
      refine ⟨⟨hiR, ?_⟩, hA⟩
      rintro (e | e)
      · exact hi0 e
      · exact hA (by rw [e, hadj])
    · rintro ⟨⟨hiR, hi⟩, hA⟩
      exact ⟨⟨fun e => hi (Or.inl e), hiR⟩, hA⟩
  have hNq' : (C.erase (cs 1)).filter (fun j => A (rs 1) j ≠ 0) = {w₀, w₁} := by
    rw [← hNq]; ext j
    simp only [mem_filter, mem_erase, mem_sdiff, himC]
    constructor
    · rintro ⟨⟨hj1, hjC⟩, hA⟩
      refine ⟨⟨hjC, ?_⟩, hA⟩
      rintro (e | e)
      · exact hA (by rw [e, hadj])
      · exact hj1 e
    · rintro ⟨⟨hjC, hj⟩, hA⟩
      exact ⟨⟨fun e => hj (Or.inr e), hjC⟩, hA⟩
  have hdq : rdeg A C (rs 1) = 3 := rdeg_three_of hp₂ hq₂ hw hNq'
  have hd₀ : cdeg A R (cs 0) = 3 := cdeg_three_of hp₁ h₁₀ hu hN₀'
  have hu₀q : u₀ ≠ rs 1 := fun e => by rw [e, hadj] at hu₀; exact absurd hu₀ (by norm_num)
  have hu₁q : u₁ ≠ rs 1 := fun e => by rw [e, hadj] at hu₁; exact absurd hu₁ (by norm_num)
  have hN₀'' : (R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0) = {u₁, u₀} := by
    rw [hN₀', pair_comm]
  -- potentials
  have g0 := Psi_T2_grand A hp₁ hq hp₀ hp₂ hqp hpp h₁₀ h₁₂ hq₂ hrow hcol hdq hu hN₀' hu₀q hu₁q
  have g1 := Psi_T2_grand A hp₁ hq hp₀ hp₂ hqp hpp h₁₀ h₁₂ hq₂ hrow hcol hdq hu.symm hN₀'' hu₁q
    hu₀q
  have hd₁ : rdeg A C (rs 0) = 2 := rdeg_eq_two hp₀ hp₂ hpp h₁₀ h₁₂ hrow
  have hd₂ : cdeg A R (cs 1) = 2 := cdeg_eq_two hp₁ hq hqp.symm h₁₂ hq₂ hcol
  have f1 : (C.erase (cs 1)).filter (fun j => A (rs 0) j ≠ 0) = {cs 0} := by
    ext j; simp only [mem_filter, mem_erase, mem_singleton]; constructor
    · rintro ⟨⟨hj2, hj⟩, hA⟩
      rcases hrow j hj hA with e | e
      · exact e
      · exact absurd e hj2
    · rintro rfl; exact ⟨⟨hpp, hp₀⟩, h₁₀⟩
  have f2 : (R.erase (rs 0)).filter (fun i => A i (cs 1) ≠ 0) = {rs 1} := by
    ext i; simp only [mem_filter, mem_erase, mem_singleton]; constructor
    · rintro ⟨⟨hi1, hi⟩, hA⟩
      rcases hcol i hi hA with e | e
      · exact absurd e hi1
      · exact e
    · rintro rfl; exact ⟨⟨hqp, hq⟩, hq₂⟩
  have c1 := Psi_erase_pair A hp₁ hp₂ h₁₂
  rw [hd₁, hd₂, f1, f2, prod_singleton, prod_singleton, hd₀, hdq] at c1
  have c2 : Psi A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs) =
      Psi A R C * (μ⁻¹ ^ 4 * θ⁻¹ ^ 2 / (ψ (cdeg A R (cs 0)) * ψ (rdeg A C (rs 1))) *
        ((∏ i ∈ (R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0), r (rdeg A C i)) *
          ∏ j ∈ (C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0), r (cdeg A R j))) :=
    h.Psi_child₂
  rw [hN₀, hNq, prod_pair hu, prod_pair hw, hd₀, hdq] at c2
  -- the inner step at `p₀` inside `H - p₁ - p₂`
  have i1 := IHBoundD.col_two (mem_erase.mpr ⟨hpp, hp₀⟩) hu hN₀' hu₀ hu₁ hIH₁₀ hIH₁₁
  -- lengths
  have hu₀2 : A u₀ (cs 1) = 0 := by
    by_contra hA
    have hm : u₀ ∈ R := by
      have : u₀ ∈ ({u₀, u₁} : Finset ι) := by simp
      rw [← hN₀'] at this; exact mem_of_mem_erase (mem_filter.mp this).1
    rcases hcol u₀ hm hA with e | e
    · rw [e] at hu₀; have : u₀ ∈ ({u₀, u₁} : Finset ι) := by simp
      rw [← hN₀'] at this; exact ne_of_mem_erase (mem_filter.mp this).1 (by rw [e])
    · exact hu₀q e
  have hu₁2 : A u₁ (cs 1) = 0 := by
    by_contra hA
    have hm : u₁ ∈ R := by
      have : u₁ ∈ ({u₀, u₁} : Finset ι) := by simp
      rw [← hN₀'] at this; exact mem_of_mem_erase (mem_filter.mp this).1
    rcases hcol u₁ hm hA with e | e
    · have : u₁ ∈ ({u₀, u₁} : Finset ι) := by simp
      rw [← hN₀'] at this; exact ne_of_mem_erase (mem_filter.mp this).1 e
    · exact hu₁q e
  have la := (length_degList _ (cdeg A R)).trans
    (card_nbr_erase_two A hp₀ (by rw [hu₀]; norm_num) hu₀2)
  have lb := (length_degList _ (cdeg A R)).trans
    (card_nbr_erase_two A hp₀ (by rw [hu₁]; norm_num) hu₁2)
  have hP := Psi_pos A R C
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  have hr : ∀ d, 0 ≤ r d := fun d => (r_pos d).le
  have gnn : ∀ (z y : ι) (S : Finset κ), 0 ≤ μ⁻¹ ^ 4 / (θ * ψ (rdeg A C z)) * r (rdeg A C y) *
      ∏ j ∈ S, r (cdeg A R j) :=
    fun z y S => mul_nonneg (mul_nonneg (div_nonneg (by positivity)
      (mul_pos hθ (ψ_pos _)).le) (hr _)) (prod_r_nonneg' _ _)
  -- the grandchild factors, normal (with `cb`) and exceptional (bound `1.17`)
  have idX : ∀ (z y : ι) (S : Finset κ), μ⁻¹ ^ 4 / (θ * ψ (rdeg A C z)) * r (rdeg A C y) *
      ∏ j ∈ S, r (cdeg A R j) = t2GrandX (rdeg A C z) (rdeg A C y) (degList S (cdeg A R)) := by
    intro z y S
    have hψz := (ψ_pos (rdeg A C z)).ne'
    unfold t2GrandX; rw [prod_degList, ψ_two, ψ_three, r_of_le (le_refl 3)]; field_simp; ring
  have idN : ∀ (z y : ι) (S : Finset κ), μ⁻¹ ^ 4 / (θ * ψ (rdeg A C z)) * r (rdeg A C y) *
      (∏ j ∈ S, r (cdeg A R j)) * cb ([3, rdeg A C y] ++ degList S (cdeg A R)) =
      t2Grand (rdeg A C z) (rdeg A C y) (degList S (cdeg A R)) := by
    intro z y S
    have hψz := (ψ_pos (rdeg A C z)).ne'
    unfold t2Grand; rw [prod_degList, ψ_two, ψ_three, r_of_le (le_refl 3)]; field_simp; ring
  set S₀ := ((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₀ j ≠ 0) with hS₀
  set S₁ := ((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₁ j ≠ 0) with hS₁
  have n0 : μ⁻¹ ^ 4 / (θ * ψ (rdeg A C u₀)) * r (rdeg A C u₁) * (∏ j ∈ S₀, r (cdeg A R j)) *
      cb ([3, rdeg A C u₁] ++ degList S₀ (cdeg A R)) ≤ θ₀ ^ 5 * cStar / (θ * μ ^ 4) := by
    rw [idN]; exact t2Grand_le _ _ ha hb _ la
  have n1 : μ⁻¹ ^ 4 / (θ * ψ (rdeg A C u₁)) * r (rdeg A C u₀) * (∏ j ∈ S₁, r (cdeg A R j)) *
      cb ([3, rdeg A C u₀] ++ degList S₁ (cdeg A R)) ≤ θ₀ ^ 5 * cStar / (θ * μ ^ 4) := by
    rw [idN]; exact t2Grand_le _ _ hb ha _ lb
  have e0 : μ⁻¹ ^ 4 / (θ * ψ (rdeg A C u₀)) * r (rdeg A C u₁) * (∏ j ∈ S₀, r (cdeg A R j)) *
      1.17 ≤ 1.17 * (θ₀ ^ 5 / (θ * μ ^ 4)) := by
    rw [idX, mul_comm]
    exact mul_le_mul_of_nonneg_left (t2GrandX_le _ _ ha hb _ la) (by norm_num)
  have e1 : μ⁻¹ ^ 4 / (θ * ψ (rdeg A C u₁)) * r (rdeg A C u₀) * (∏ j ∈ S₁, r (cdeg A R j)) *
      1.17 ≤ 1.17 * (θ₀ ^ 5 / (θ * μ ^ 4)) := by
    rw [idX, mul_comm]
    exact mul_le_mul_of_nonneg_left (t2GrandX_le _ _ hb ha _ lb) (by norm_num)
  have k1 : min B₁ ((G₀ * Psi A ((R.erase (rs 0)).erase u₀) ((C.erase (cs 1)).erase (cs 0)) +
      G₁ * Psi A ((R.erase (rs 0)).erase u₁) ((C.erase (cs 1)).erase (cs 0))) /
        Psi A (R.erase (rs 0)) (C.erase (cs 1))) * Psi A (R.erase (rs 0)) (C.erase (cs 1)) ≤
      (θ₀ ^ 5 * cStar / (θ * μ ^ 4) + 1.17 * (θ₀ ^ 5 / (θ * μ ^ 4))) * Psi A R C := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Psi_pos _ _ _).le).trans ?_
    rw [div_mul_cancel₀ _ (Psi_pos _ _ _).ne', g0, g1]
    rcases hG with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have a0 := bound_mul_le hP.le (gnn u₀ u₁ S₀) h0
      have a1 := bound_mul_le hP.le (gnn u₁ u₀ S₁) h1
      have b0 := mul_le_mul_of_nonneg_right n0 hP.le
      have b1 := mul_le_mul_of_nonneg_right e1 hP.le
      linarith
    · have a0 := bound_mul_le hP.le (gnn u₀ u₁ S₀) h0
      have a1 := bound_mul_le hP.le (gnn u₁ u₀ S₁) h1
      have b0 := mul_le_mul_of_nonneg_right e0 hP.le
      have b1 := mul_le_mul_of_nonneg_right n1 hP.le
      linarith
  have k2 : B₂ * Psi A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs) ≤
      θ₀ ^ 4 / (θ ^ 2 * μ ^ 4) * Psi A R C := by
    rw [c2]
    refine (bound_mul_le hP.le ?_ hB₂).trans (le_of_eq ?_)
    · exact mul_nonneg (div_nonneg (by positivity) (mul_pos (ψ_pos _) (ψ_pos _)).le)
        (mul_nonneg (mul_nonneg (hr _) (hr _)) (mul_nonneg (hr _) (hr _)))
    · rw [r_of_gt (by omega : 3 < rdeg A C u₀), r_of_gt (by omega : 3 < rdeg A C u₁),
        r_of_gt (by omega : 3 < cdeg A R w₀), r_of_gt (by omega : 3 < cdeg A R w₁),
        cb_of_gt _ (by simp; omega), ψ_three]
      field_simp; ring
  have hR1 : R \ (Ico 0 1).image rs = R.erase (rs 0) := sdiff_image_Ico_succ R rs 0
  have hC1 : C \ (Ico 1 (1 + 1)).image cs = C.erase (cs 1) := sdiff_image_Ico_succ C cs 1
  refine thread_even_rule A rs cs 1 R C h (by rw [hR1, hC1]; exact hIH₁.min i1) hIH₂ ?_
  rw [hR1, hC1]
  calc _ ≤ (θ₀ ^ 5 * cStar / (θ * μ ^ 4) + 1.17 * (θ₀ ^ 5 / (θ * μ ^ 4))) * Psi A R C +
        θ₀ ^ 4 / (θ ^ 2 * μ ^ 4) * Psi A R C := by
        rw [one_mul, one_mul]; exact add_le_add k1 k2
    _ = (θ₀ ^ 5 * cStar / (θ * μ ^ 4) + 1.17 * (θ₀ ^ 5 / (θ * μ ^ 4)) +
        θ₀ ^ 4 / (θ ^ 2 * μ ^ 4)) * Psi A R C := by ring
    _ ≤ cStar * Psi A R C := mul_le_mul_of_nonneg_right t2_exc_closed₁₇ hP.le

end Det

/-! ### The components of a T2 grandchild -/

section T2

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ}

/-- **A component of `G_u` without `q` has `b ≤ 1.0591`, for `|det|`** (the determinant version of
`t2_comp_le_one`): it contains `u'`, hangs from `p₀` (through `u'` only) and `u`, and the thick
lemma excludes `C₆`. -/
theorem t2_comp_le_K2D (h01 : ZeroOneOn A R C) (hnc : NoContain A R C) (hconn : IsConn A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (hnb : ¬ HasBridge A R C)
    (hncv : ¬ HasCutVertex A R C) (hnp : ¬ HasP4D A R C) (h : EvenThreadIn A R C rs cs 1)
    (ha : cdeg A R (cs 0) = 3) {u u' : ι} (huR : u ∈ R) (hu'p : A u' (cs 0) ≠ 0)
    (hdu : 4 ≤ rdeg A C u) (hnbr : ∀ i ∈ R, A i (cs 0) ≠ 0 → i = rs 0 ∨ i = u ∨ i = u')
    {Y : Finset ι × Finset κ}
    (hY : Y ∈ comps A ((R.erase (rs 0)).erase u) ((C.erase (cs 1)).erase (cs 0)))
    (hqY : rs 1 ∉ Y.1) : bCompD A Y.1 Y.2 ≤ 1.0591 := by
  by_cases hm : IsMemberPartD A Y.1 Y.2
  swap
  · rw [bCompD_of_not_member hm]; exact classBound_le_one.trans (by norm_num)
  have hu'Y : u' ∈ Y.1 := (t2_comp_mem hncv h huR hnbr hY).resolve_left hqY
  have hpart := closedPart_of_mem_comps hY
  have hYR : ∀ i ∈ Y.1, i ∈ R ∧ i ≠ rs 0 ∧ i ≠ u := fun i hi => by
    have := hpart.subR hi
    exact ⟨mem_of_mem_erase (mem_of_mem_erase this), ne_of_mem_erase (mem_of_mem_erase this),
      ne_of_mem_erase this⟩
  have hYC : ∀ j ∈ Y.2, j ∈ C ∧ j ≠ cs 1 ∧ j ≠ cs 0 := fun j hj => by
    have := hpart.subC hj
    exact ⟨mem_of_mem_erase (mem_of_mem_erase this), ne_of_mem_erase (mem_of_mem_erase this),
      ne_of_mem_erase this⟩
  have hp₀ : cs 0 ∈ C := h.mem_c 0 (by omega)
  have hR : ∀ z ∈ Y.1, ∀ j ∈ C, A z j ≠ 0 → j ∈ Y.2 ∨ j = cs 0 := by
    intro z hz j hj hA
    obtain ⟨hzR, hz0, hzu⟩ := hYR z hz
    by_cases hj0 : j = cs 0
    · exact Or.inr hj0
    by_cases hj1 : j = cs 1
    · subst hj1
      rcases h.col 1 le_rfl le_rfl z hzR hA with e | e
      · exact absurd e hz0
      · exact absurd (e ▸ hz) hqY
    exact Or.inl (hpart.closedR z hz j (mem_erase.mpr ⟨hj0, mem_erase.mpr ⟨hj1, hj⟩⟩) hA)
  have hC : ∀ z ∈ Y.2, ∀ i ∈ R, A i z ≠ 0 → i ∈ Y.1 ∨ i = u := by
    intro z hz i hi hA
    obtain ⟨hzC, hz1, hz0⟩ := hYC z hz
    by_cases hiu : i = u
    · exact Or.inr hiu
    by_cases hi0 : i = rs 0
    · subst hi0
      rcases h.row 0 (by omega) z hzC hA with e | e
      · exact absurd e hz0
      · exact absurd e hz1
    exact Or.inl (hpart.closedC z hz i (mem_erase.mpr ⟨hiu, mem_erase.mpr ⟨hi0, hi⟩⟩) hA)
  have hpZ : cs 0 ∉ Y.2 := fun hh => (hYC _ hh).2.2 rfl
  have hqZ : u ∉ Y.1 := fun hh => (hYR _ hh).2.2 rfl
  have hα1 : 1 ≤ (Y.1.filter fun i => A i (cs 0) ≠ 0).card :=
    card_pos.mpr ⟨u', mem_filter.mpr ⟨hu'Y, hu'p⟩⟩
  have hα : (Y.1.filter fun i => A i (cs 0) ≠ 0) ⊆ {u'} := by
    intro i hi
    obtain ⟨hiY, hA⟩ := mem_filter.mp hi
    obtain ⟨hiR, hi0, hiu⟩ := hYR i hiY
    rcases hnbr i hiR hA with e | e | e
    · exact absurd e hi0
    · exact absurd e hiu
    · rw [e]; exact mem_singleton_self _
  have hαle := card_le_card hα
  rw [card_singleton] at hαle
  have hk := edgeBdry_card_two_ends (A := A) (fun i hi => (hYR i hi).1)
    (fun j hj => (hYC j hj).1) hp₀ huR hpZ hqZ hR hC
  have hβ1 : 1 ≤ (Y.2.filter fun j => A u j ≠ 0).card := by
    have h2 := two_le_card_edgeBdry hconn hnb (XR := Y.1) (XC := Y.2)
      (fun i hi => (hYR i hi).1) (fun j hj => (hYC j hj).1) (v := .inl u')
      (inl_mem_disjSum.mpr hu'Y) (w := .inr (cs 0)) (inr_mem_disjSum.mpr hp₀)
      (fun hh => hpZ (inr_mem_disjSum.mp hh))
    omega
  rcases memberPart_two_endsD_le_K2 h01 hnc hmin hnp (fun i hi => (hYR i hi).1)
      (fun j hj => (hYC j hj).1) hm hp₀ huR hpZ hqZ hR hC (by omega) (by omega) hα1 hβ1 with
    hle | ⟨-, -, h23, -⟩
  · exact hle
  · omega

end T2

/-! ### The T2 frames (hypothesis) and the T2 residual -/

/-- **The T2 frames for `|det|`** (not yet checked): a T2 configuration whose inner grandchild
`H - x₁ - y - p₀ - u` is a member part of `E_det`. In the permanent proof this is `t2_frame`
(`t12_closure_real`); for `|det|` it is the T1/T2 grandchild frame closure without the `C₄`
filter. -/
def C1T2FrameD (ι κ : Type) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → ¬ C4FreeOn A R C →
    IsConn A R C → ¬ IsMemberPartD A R C → ¬ IsFormerMemberPart A R C → NoContain A R C →
    R.card = C.card → (∀ v ∈ vset R C, 2 ≤ vdeg A R C v) → ¬ HasBridge A R C →
    ¬ HasCutVertex A R C → IHBelowD ι κ (gsize A R C) → ¬ HasP4D A R C →
    ¬ HasP4D (fun j i => A i j) C R →
    ∀ (rs : ℕ → ι) (cs : ℕ → κ), EvenThreadIn A R C rs cs 1 → A (rs 1) (cs 0) = 0 →
    cdeg A R (cs 0) = 3 → rdeg A C (rs 1) = 3 →
    (∀ d ∈ degList ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
        degList ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) (cdeg A R),
      4 ≤ d) →
    ∀ u ∈ (R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0),
      IsMemberPartD A ((R.erase (rs 0)).erase u) ((C.erase (cs 1)).erase (cs 0)) →
      IHBoundD A R C cStar

/-- **T2 for `|det|` from the T2 frames** (the permanent's `c1T2Res`). -/
theorem c1T2ResD {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (hF : C1T2FrameD ι κ) :
    C1T2ResD ι κ := by
  intro A R C h01 hC4 hconn hnm hf hnc hbal hmin hnb hncv IH hp hpT rs cs h hadj ha hb hhigh hm₁
    hX₂ _
  have hR0 : rs 0 ∈ R := h.mem_r 0 (by omega)
  have hR1 : rs 1 ∈ R := h.mem_r 1 le_rfl
  have hC0 : cs 0 ∈ C := h.mem_c 0 (by omega)
  have hC1 : cs 1 ∈ C := h.mem_c 1 le_rfl
  have hr10 : rs 1 ≠ rs 0 := fun e => by have := h.inj_r 1 le_rfl 0 (by omega) e; omega
  have hr1img : rs 1 ∈ (Ico 0 2).image rs := mem_image_Ico 0 2 (by omega) (by omega)
  have hr0img : rs 0 ∈ (Ico 0 2).image rs := mem_image_Ico 0 2 (by omega) (by omega)
  have hc₀ : ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)).card = 2 := by
    have := h.card_N₀ hadj; rw [ha] at this; exact this
  have hcq : ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)).card = 2 := by
    have := h.card_Nq hadj; rw [hb] at this; exact this
  obtain ⟨u₀, u₁, hu, hN₀⟩ := card_eq_two.mp hc₀
  obtain ⟨w₀, w₁, hw, hNq⟩ := card_eq_two.mp hcq
  have hmemN₀ : ∀ u ∈ ({u₀, u₁} : Finset ι), u ∈ R \ (Ico 0 2).image rs ∧ A u (cs 0) = 1 := by
    intro u hu'
    rw [← hN₀] at hu'
    obtain ⟨hu1, hu2⟩ := mem_filter.mp hu'
    exact ⟨hu1, by have := h01 u (mem_sdiff.mp hu1).1 (cs 0) hC0; omega⟩
  have hdeg₀ : ∀ u ∈ ({u₀, u₁} : Finset ι), 4 ≤ rdeg A C u := fun u hu' =>
    hhigh _ (List.mem_append_left _ (mem_degList.mpr ⟨u, by rw [hN₀]; exact hu', rfl⟩))
  have hdegq : ∀ w ∈ ({w₀, w₁} : Finset κ), 4 ≤ cdeg A R w := fun w hw' =>
    hhigh _ (List.mem_append_right _ (mem_degList.mpr ⟨w, by rw [hNq]; exact hw', rfl⟩))
  have mu₀ : u₀ ∈ ({u₀, u₁} : Finset ι) := by simp
  have mu₁ : u₁ ∈ ({u₀, u₁} : Finset ι) := by simp
  have hu₀R : u₀ ∈ R := (mem_sdiff.mp (hmemN₀ u₀ mu₀).1).1
  have hu₁R : u₁ ∈ R := (mem_sdiff.mp (hmemN₀ u₁ mu₁).1).1
  have hu₀t : u₀ ∉ (Ico 0 2).image rs := (mem_sdiff.mp (hmemN₀ u₀ mu₀).1).2
  have hu₁t : u₁ ∉ (Ico 0 2).image rs := (mem_sdiff.mp (hmemN₀ u₁ mu₁).1).2
  have hu₀0 : u₀ ≠ rs 0 := fun e => hu₀t (e ▸ hr0img)
  have hu₁0 : u₁ ≠ rs 0 := fun e => hu₁t (e ▸ hr0img)
  have hu₀1 : u₀ ≠ rs 1 := fun e => hu₀t (e ▸ hr1img)
  have hu₁1 : u₁ ≠ rs 1 := fun e => hu₁t (e ▸ hr1img)
  have hu₀p : A u₀ (cs 0) ≠ 0 := by rw [(hmemN₀ u₀ mu₀).2]; norm_num
  have hu₁p : A u₁ (cs 0) ≠ 0 := by rw [(hmemN₀ u₁ mu₁).2]; norm_num
  have hnbr : ∀ i ∈ R, A i (cs 0) ≠ 0 → i = rs 0 ∨ i = u₀ ∨ i = u₁ := by
    intro i hi hA
    by_cases hit : i ∈ (Ico 0 2).image rs
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hit
      have hk2 : k < 2 := by simp at hk; omega
      interval_cases k
      · exact Or.inl rfl
      · exact absurd hadj hA
    · have : i ∈ ({u₀, u₁} : Finset ι) := by
        rw [← hN₀]; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi, hit⟩, hA⟩
      rcases mem_insert.mp this with e | e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (mem_singleton.mp e))
  have hnbr' : ∀ i ∈ R, A i (cs 0) ≠ 0 → i = rs 0 ∨ i = u₁ ∨ i = u₀ := fun i hi hA => by
    rcases hnbr i hi hA with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr e)
    · exact Or.inr (Or.inl e)
  -- children
  have hX₁R : R.erase (rs 0) ⊆ R := erase_subset _ _
  have hX₁C : C.erase (cs 1) ⊆ C := erase_subset _ _
  have hIH₁ := IH.child' h01 hX₁R hX₁C hR0 (not_mem_erase _ _)
  have hX₂R : R \ (Ico 0 2).image rs ⊆ R := sdiff_subset
  have hX₂C : C \ (Ico 0 2).image cs ⊆ C := sdiff_subset
  have hIH₂ := IH.child' h01 hX₂R hX₂C hR0 (fun hh => (mem_sdiff.mp hh).2 hr0img)
  have hB₂ : bPrimeD A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs) ≤
      cb [rdeg A C u₀, rdeg A C u₁, cdeg A R w₀, cdeg A R w₁] := by
    rw [cb_eq_one_of]
    · exact Det.bPrimeD_le_one_of_noMember hX₂
    · intro d hd
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact hdeg₀ u₀ mu₀
      · exact hdeg₀ u₁ mu₁
      · exact hdegq w₀ (by simp)
      · exact hdegq w₁ (by simp)
  -- the grandchildren
  set GC := (C.erase (cs 1)).erase (cs 0) with hGC
  have hGsub : ∀ u : ι, (R.erase (rs 0)).erase u ⊆ R ∧ GC ⊆ C := fun u =>
    ⟨(erase_subset _ _).trans (erase_subset _ _), (erase_subset _ _).trans (erase_subset _ _)⟩
  have hIHG : ∀ u : ι, IHBoundD A ((R.erase (rs 0)).erase u) GC
      (bPrimeD A ((R.erase (rs 0)).erase u) GC) := fun u =>
    IH.child' h01 (hGsub u).1 (hGsub u).2 hR0
      (fun hh => not_mem_erase _ _ (mem_of_mem_erase hh))
  have hqG : ∀ u : ι, u ≠ rs 1 → rs 1 ∈ (R.erase (rs 0)).erase u := fun u hu1 =>
    mem_erase.mpr ⟨fun e => hu1 e.symm, mem_erase.mpr ⟨hr10, hR1⟩⟩
  -- a connected grandchild that is not a member has bound `c*` (`q` has degree 2 in it)
  have hconnG : ∀ u : ι, u ≠ rs 1 → IsConn A ((R.erase (rs 0)).erase u) GC →
      ¬ IsMemberPartD A ((R.erase (rs 0)).erase u) GC →
      bPrimeD A ((R.erase (rs 0)).erase u) GC ≤ cStar := by
    intro u hu1 hc hm
    rw [bPrimeD_of_isConn hc, bCompD_of_not_member hm]
    have hlow : HasLow A ((R.erase (rs 0)).erase u) GC := by
      refine Or.inl ⟨rs 1, hqG u hu1, ?_⟩
      have := rdeg_succ_le_of_adj_out (A := A) (i := rs 1) (C := C) (C' := GC) (hGsub u).2 hC1
        (fun hh => ne_of_mem_erase (mem_of_mem_erase hh) rfl) (by rw [h.e1 1 le_rfl]; norm_num)
      omega
    unfold classBound
    rw [if_pos hlow]
  -- every grandchild has bound `≤ hE · 1.0591 ≤ 1.17`
  have hEG : ∀ u u' : ι, u ∈ R → u' ∈ R → u ≠ u' → u ≠ rs 0 → u' ≠ rs 0 → u ≠ rs 1 →
      A u' (cs 0) ≠ 0 → 4 ≤ rdeg A C u → 4 ≤ rdeg A C u' →
      (∀ i ∈ R, A i (cs 0) ≠ 0 → i = rs 0 ∨ i = u ∨ i = u') →
      bPrimeD A ((R.erase (rs 0)).erase u) GC ≤ 1.17 := by
    intro u u' huR hu'R huu' hu0 hu'0 hu1 hu'p hdu hdu' hnb'
    have hv : (.inl (rs 1) : ι ⊕ κ) ∈ vset ((R.erase (rs 0)).erase u) GC :=
      inl_mem_disjSum.mpr (hqG u hu1)
    have hY₂ : (compR A ((R.erase (rs 0)).erase u) GC (.inl (rs 1)),
        compC A ((R.erase (rs 0)).erase u) GC (.inl (rs 1))) ∈
          comps A ((R.erase (rs 0)).erase u) GC := mem_comps.mpr ⟨_, hv, rfl⟩
    have hother : ∀ Z ∈ (comps A ((R.erase (rs 0)).erase u) GC).erase
        (compR A ((R.erase (rs 0)).erase u) GC (.inl (rs 1)),
          compC A ((R.erase (rs 0)).erase u) GC (.inl (rs 1))), rs 1 ∉ Z.1 ∧ u' ∈ Z.1 := by
      intro Z hZ
      have hZc := mem_of_mem_erase hZ
      obtain ⟨d1, -, -⟩ := comps_disjoint hZc hY₂ (ne_of_mem_erase hZ)
      have hqZ : rs 1 ∉ Z.1 := fun hh =>
        disjoint_left.mp d1 hh (mem_compR.mpr ⟨hqG u hu1, GReach.rfl' _⟩)
      exact ⟨hqZ, (t2_comp_mem hncv h huR hnb' hZc).resolve_left hqZ⟩
    have hle : ∏ Z ∈ (comps A ((R.erase (rs 0)).erase u) GC).erase
        (compR A ((R.erase (rs 0)).erase u) GC (.inl (rs 1)),
          compC A ((R.erase (rs 0)).erase u) GC (.inl (rs 1))), bCompD A Z.1 Z.2 ≤ 1.0591 := by
      rcases Finset.eq_empty_or_nonempty ((comps A ((R.erase (rs 0)).erase u) GC).erase
          (compR A ((R.erase (rs 0)).erase u) GC (.inl (rs 1)),
            compC A ((R.erase (rs 0)).erase u) GC (.inl (rs 1)))) with hemp | ⟨Z₀, hZ₀⟩
      · rw [hemp, prod_empty]; norm_num
      · have hs : (comps A ((R.erase (rs 0)).erase u) GC).erase
            (compR A ((R.erase (rs 0)).erase u) GC (.inl (rs 1)),
              compC A ((R.erase (rs 0)).erase u) GC (.inl (rs 1))) = {Z₀} := by
          refine eq_singleton_iff_unique_mem.mpr ⟨hZ₀, fun Z hZ => ?_⟩
          by_contra hne
          exact disjoint_left.mp (comps_disjoint (mem_of_mem_erase hZ) (mem_of_mem_erase hZ₀)
            hne).1 (hother Z hZ).2 (hother Z₀ hZ₀).2
        rw [hs, prod_singleton]
        exact t2_comp_le_K2D h01 hnc hconn hmin hnb hncv hp h ha huR hu'p hdu hnb'
          (mem_of_mem_erase hZ₀) (hother Z₀ hZ₀).1
    unfold bPrimeD
    rw [← mul_prod_erase _ _ hY₂]
    calc _ ≤ hE * 1.0591 :=
          mul_le_mul (bCompD_le_hE (h01.mono ((compR_subset _).trans (hGsub u).1)
            ((compC_subset _).trans (hGsub u).2))) hle (prod_nonneg fun Z _ => bCompD_nonneg)
            (by norm_num [hE])
      _ ≤ 1.17 := by norm_num [hE]
  -- connectedness of a grandchild from `u' ∈ comp(q)`
  have hconnOf : ∀ u u' : ι, u ∈ R → u ≠ rs 1 →
      (∀ i ∈ R, A i (cs 0) ≠ 0 → i = rs 0 ∨ i = u ∨ i = u') →
      u' ∈ compR A ((R.erase (rs 0)).erase u) GC (.inl (rs 1)) →
      IsConn A ((R.erase (rs 0)).erase u) GC := by
    intro u u' huR hu1 hnb' hu'c
    refine isConn_of_reach (z := .inl (rs 1)) (inl_mem_disjSum.mpr (hqG u hu1)) fun v hv => ?_
    have hYv : (compR A ((R.erase (rs 0)).erase u) GC v,
        compC A ((R.erase (rs 0)).erase u) GC v) ∈ comps A ((R.erase (rs 0)).erase u) GC :=
      mem_comps.mpr ⟨v, hv, rfl⟩
    rcases t2_comp_mem hncv h huR hnb' hYv with hq | hu'
    · exact (mem_compR.mp hq).2
    · exact (mem_compR.mp hu').2.trans (mem_compR.mp hu'c).2.symm
  have gIH₀ := hIHG u₀
  have gIH₁ := hIHG u₁
  have hE₀ := hEG u₀ u₁ hu₀R hu₁R hu hu₀0 hu₁0 hu₀1 hu₁p (hdeg₀ u₀ mu₀) (hdeg₀ u₁ mu₁) hnbr
  have hE₁ := hEG u₁ u₀ hu₁R hu₀R hu.symm hu₁0 hu₀0 hu₁1 hu₀p (hdeg₀ u₁ mu₁) (hdeg₀ u₀ mu₀)
    hnbr'
  have hfin : ∀ (G₀ G₁ : ℝ), IHBoundD A ((R.erase (rs 0)).erase u₀) GC G₀ →
      IHBoundD A ((R.erase (rs 0)).erase u₁) GC G₁ →
      ((G₀ ≤ cStar ∧ G₁ ≤ 1.17) ∨ (G₀ ≤ 1.17 ∧ G₁ ≤ cStar)) → IHBoundD A R C cStar := by
    intro G₀ G₁ i₀ i₁ hGG
    refine Det.t2_rule_exc₁₇ h hadj hu hw hN₀ hNq (hmemN₀ u₀ mu₀).2 (hmemN₀ u₁ mu₁).2
      (hdeg₀ u₀ mu₀) (hdeg₀ u₁ mu₁) (hdegq w₀ (by simp)) (hdegq w₁ (by simp)) hIH₁ hIH₂ hB₂
      i₀ i₁ ?_
    have e₀ : ∀ l : List ℕ, cb (3 :: l) = cStar := fun l => cb_cons_of_le (le_refl 3) l
    rcases hGG with ⟨g0, g1⟩ | ⟨g0, g1⟩
    · left; refine ⟨?_, g1⟩; rw [List.cons_append, e₀]; exact g0
    · right; refine ⟨g0, ?_⟩; rw [List.cons_append, e₀]; exact g1
  by_cases hc₀ : u₁ ∈ compR A ((R.erase (rs 0)).erase u₀) GC (.inl (rs 1))
  · -- `G_{u₀}` is connected
    have hconn₀ := hconnOf u₀ u₁ hu₀R hu₀1 hnbr hc₀
    by_cases hm₀ : IsMemberPartD A ((R.erase (rs 0)).erase u₀) GC
    · exact hF A R C h01 hC4 hconn hnm hf hnc hbal hmin hnb hncv IH hp hpT rs cs h hadj ha hb
        hhigh u₀ (by rw [hN₀]; exact mu₀) hm₀
    exact hfin _ _ gIH₀ gIH₁ (Or.inl ⟨hconnG u₀ hu₀1 hconn₀ hm₀, hE₁⟩)
  · -- `G_{u₀}` is split, so `G_{u₁}` is connected
    have hc₁ : u₀ ∈ compR A ((R.erase (rs 0)).erase u₁) GC (.inl (rs 1)) := by
      by_contra hc₁
      exact t2_not_both_split hconn hnb h hu hu₀R hu₀0 hu₁0 hnbr hc₀ hc₁ (hqG u₀ hu₀1)
        (hqG u₁ hu₁1)
    have hconn₁ := hconnOf u₁ u₀ hu₁R hu₁1 hnbr' hc₁
    by_cases hm₁' : IsMemberPartD A ((R.erase (rs 0)).erase u₁) GC
    · exact hF A R C h01 hC4 hconn hnm hf hnc hbal hmin hnb hncv IH hp hpT rs cs h hadj ha hb
        hhigh u₁ (by rw [hN₀]; exact mu₁) hm₁'
    exact hfin _ _ gIH₀ gIH₁ (Or.inr ⟨hE₀, hconnG u₁ hu₁1 hconn₁ hm₁'⟩)

/-- **The determinant theorem from P4\*, T1 and the T2 frames.** -/
theorem theoremDet_of_res₄
    (hP4 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], P4StepD ι κ)
    (hT1 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1T1ResD ι κ)
    (hT2F : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1T2FrameD ι κ) : TheoremDet :=
  theoremDet_of_res₃ hP4 hT1 fun ι κ _ _ => c1T2ResD (hT2F ι κ)

/-- **The Bruhn–Rautenbach conjecture from P4\*, T1 and the T2 frames.** -/
theorem brConjecture_of_res₄
    (hP4 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], P4StepD ι κ)
    (hT1 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1T1ResD ι κ)
    (hT2F : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1T2FrameD ι κ) : BRConjecture :=
  brConjecture_of_theoremDet (theoremDet_of_res₄ hP4 hT1 hT2F)

end ABW
