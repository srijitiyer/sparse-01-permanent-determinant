import ABWDetRulesCut

/-!
# Rule P6 for `|det|`: the thread rule with exact `K₂` components (Milestone 5)

The permanent's P6 route (`ABWStepP6Res`), for `|det|`. An even thread `P = p₀ - x₀ - y₀ - q` of
length 2 whose second child `X₂ = H - P - p₀ - q` has `J ≥ 1` components `K₂` (each a second thread
`p₀ - x - y - q`, `EvenThreadIn.k2_comp`). Instead of the parallel-thread identity (I5), the thread
inequality (I3) on `P`: `|det H| ≤ |det (H - P)| + |det X₂|`, with each `K₂` component bounded
exactly by `h_det(K₂) = h(K₂) = μ⁻²θ⁻⁴` (`bCompD_K2`).

* `Det.p6k_rule`: the rule with the accounting of the second child (as `ABW.p6k_rule`). The
  accounting `p6k_accounting` and the numeric rows (`p6k_num`, `p6k_num_E`, `row_A1` … `row_E2`)
  are the permanent's, imported unchanged.
* `Det.p6k_B₁`: the first child `H - P` (connected, not a member part of `E_det`) has
  `b′ ≤ cb [a, b]`.
* `Det.p6k_theta_whole`: when `p₀`, `q` have no neighbours outside the threads, `H` is
  `θ(3,3,3)` or `θ(3,3,3,3)`, a member part of `E_det` (`p6Mat_memD`).

**Not here** (they use `C₄`-freeness in the permanent proof): `p6k_rest_le` (a non-`K₂` component of
`X₂` has `bComp ≤ 1`, through `comp₂_member` and Fact K) and `p6k_theta_p4`, `p6k_rest_E` (the
P4\* pre-emption). In the determinant proof these are the closure `cert_p6_route_det` (251,386
attachment patterns, worst `0.97696`) and the determinant P4\* (`HasP4D`), Milestones 7–8.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

namespace Det

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ}

/-- **The thread rule on `P` (`L = 2`) with the accounting of the second child** for `|det|`, as
`ABW.p6k_rule`. -/
theorem p6k_rule (h : EvenThreadIn A R C rs cs 1) {B₁ B₂ Brest : ℝ} {J n : ℕ}
    (hIH₁ : IHBoundD A (R \ (Ico 0 1).image rs) (C \ (Ico 1 2).image cs) B₁)
    (hIH₂ : IHBoundD A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs) B₂)
    (hB₁ : B₁ ≤ cb [cdeg A R (cs 0), rdeg A C (rs 1)])
    (hacc : (∏ i ∈ (R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0), r (rdeg A C i)) *
        (∏ j ∈ (C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0), r (cdeg A R j)) *
          B₂ ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ J * θ₀ ^ n * Brest)
    (hnum : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (r (cdeg A R (cs 0)) * r (rdeg A C (rs 1))) *
        cb [cdeg A R (cs 0), rdeg A C (rs 1)] +
      μ⁻¹ ^ 4 * θ⁻¹ ^ 2 / (ψ (cdeg A R (cs 0)) * ψ (rdeg A C (rs 1))) *
        ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ J * θ₀ ^ n * Brest) ≤ cStar) :
    IHBoundD A R C cStar := by
  refine thread_even_rule A rs cs 1 R C h hIH₁ hIH₂ ?_
  rw [h.Psi_child₁, h.Psi_child₂]
  have hμ := μ_pos; have hθ := θ_pos
  have hP := Psi_pos A R C
  have hρ₁ : 0 ≤ μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (r (cdeg A R (cs 0)) * r (rdeg A C (rs 1))) :=
    mul_nonneg (by positivity) (mul_nonneg (r_pos _).le (r_pos _).le)
  have hρ₂ : 0 ≤ μ⁻¹ ^ 4 * θ⁻¹ ^ 2 / (ψ (cdeg A R (cs 0)) * ψ (rdeg A C (rs 1))) :=
    div_nonneg (by positivity) (mul_pos (ψ_pos _) (ψ_pos _)).le
  have e : ∀ X Y : ℝ, 1 * B₁ * (Psi A R C * (μ⁻¹ ^ (2 * 1) * θ⁻¹ ^ (2 * 1) *
      (r (cdeg A R (cs 0)) * r (rdeg A C (rs 1))))) +
      1 * B₂ * (Psi A R C * (μ⁻¹ ^ (2 * 1 + 2) * θ⁻¹ ^ (2 * 1) /
        (ψ (cdeg A R (cs 0)) * ψ (rdeg A C (rs 1))) * (X * Y))) =
      Psi A R C * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (r (cdeg A R (cs 0)) * r (rdeg A C (rs 1))) * B₁ +
        μ⁻¹ ^ 4 * θ⁻¹ ^ 2 / (ψ (cdeg A R (cs 0)) * ψ (rdeg A C (rs 1))) * (X * Y * B₂)) := by
    intro X Y; ring
  rw [e]
  calc Psi A R C * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (r (cdeg A R (cs 0)) * r (rdeg A C (rs 1))) * B₁ +
        μ⁻¹ ^ 4 * θ⁻¹ ^ 2 / (ψ (cdeg A R (cs 0)) * ψ (rdeg A C (rs 1))) *
          ((∏ i ∈ (R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0), r (rdeg A C i)) *
            (∏ j ∈ (C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0),
              r (cdeg A R j)) * B₂))
      ≤ Psi A R C * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (r (cdeg A R (cs 0)) * r (rdeg A C (rs 1))) *
          cb [cdeg A R (cs 0), rdeg A C (rs 1)] +
        μ⁻¹ ^ 4 * θ⁻¹ ^ 2 / (ψ (cdeg A R (cs 0)) * ψ (rdeg A C (rs 1))) *
          ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ J * θ₀ ^ n * Brest)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hB₁ hρ₁)
          (mul_le_mul_of_nonneg_left hacc hρ₂)) hP.le
    _ ≤ Psi A R C * cStar := mul_le_mul_of_nonneg_left hnum hP.le
    _ = cStar * Psi A R C := mul_comm _ _

/-- The first child `H - P` (a connected non-member of `E_det`) has `b′ ≤ cb [a, b]`, as
`ABW.p6k_B₁`. -/
theorem p6k_B₁ (hconn : IsConn A R C) (hncv : ¬ HasCutVertex A R C)
    (h : EvenThreadIn A R C rs cs 1) (hb : 3 ≤ rdeg A C (rs 1))
    (hm₁ : ¬ IsMemberPartD A (R \ (Ico 0 1).image rs) (C \ (Ico 1 2).image cs)) :
    bPrimeD A (R \ (Ico 0 1).image rs) (C \ (Ico 1 2).image cs) ≤
      cb [cdeg A R (cs 0), rdeg A C (rs 1)] := by
  have hc₁ := h.conn₁ hconn hncv (by omega)
  have hR0 : rs 0 ∈ R := h.mem_r 0 (by omega)
  have hR₁ : R \ (Ico 0 1).image rs ⊆ R := sdiff_subset
  have hC₁ : C \ (Ico 1 (1 + 1)).image cs ⊆ C := sdiff_subset
  have hr0₁ : rs 0 ∉ R \ (Ico 0 1).image rs :=
    fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 0 1 le_rfl (by omega))
  have hnm₁ : ∀ Y ∈ comps A (R \ (Ico 0 1).image rs) (C \ (Ico 1 (1 + 1)).image cs),
      ¬ IsMemberPartD A Y.1 Y.2 := by
    intro Y hY
    rw [comps_of_isConn hc₁, mem_singleton] at hY
    subst hY; exact hm₁
  have hp₁ : cs 0 ∈ C \ (Ico 1 (1 + 1)).image cs :=
    mem_sdiff.mpr ⟨h.mem_c 0 (by omega), not_mem_image_Ico fun x hx _ e => by
      have := h.inj_c x (by omega) 0 (by omega) e; omega⟩
  have hq₁ : rs 1 ∈ R \ (Ico 0 1).image rs :=
    mem_sdiff.mpr ⟨h.mem_r 1 le_rfl, not_mem_image_Ico fun x _ hx e => by
      have := h.inj_r x (by omega) 1 le_rfl e; omega⟩
  have hcm₁ : cs 1 ∉ C \ (Ico 1 (1 + 1)).image cs :=
    fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 1 (1 + 1) (by omega) (by omega))
  refine bPrimeD_le_cb_of_noMember hnm₁ _ ?_
  rintro ⟨d, hd, hd3⟩
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · refine Or.inr ⟨cs 0, hp₁, ?_⟩
    have := cdeg_succ_le_of_adj_out (A := A) (j := cs 0) hR₁ hR0 hr0₁
      (by rw [h.e1 0 (by omega)]; norm_num)
    omega
  · refine Or.inl ⟨rs 1, hq₁, ?_⟩
    have := rdeg_succ_le_of_adj_out (A := A) (i := rs 1) hC₁ (h.mem_c 1 le_rfl) hcm₁
      (by rw [h.e1 1 le_rfl]; norm_num)
    omega

/-- The `θ` patterns `C₆`, `θ(3,3,3)`, `θ(3,3,3,3)` are members of `E_det`. -/
theorem p6Mat_memD {t : ℕ} (ht : t = 2 ∨ t = 3 ∨ t = 4) :
    p6Mat t ∈ membersDetOfSize (t + 1) := by
  rcases ht with rfl | rfl | rfl
  · rw [p6Mat_two]; simp [membersDetOfSize]
  · rw [p6Mat_three]; simp [membersDetOfSize]
  · rw [p6Mat_four]; simp [membersDetOfSize]

/-- **`(J, a, b) = (2, 3, 3)`, `(3, 4, 4)`** for `|det|`: `p₀` and `q` have no neighbours outside
the threads, so `H` is the `θ` part, a member part of `E_det` (as `ABW.p6k_theta_whole`). -/
theorem p6k_theta_whole (hconn : IsConn A R C) (h : EvenThreadIn A R C rs cs 1)
    (hadj : A (rs 1) (cs 0) = 0) {K : Finset (Finset ι × Finset κ)}
    (hKc : K ⊆ comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs))
    {fx : Finset ι × Finset κ → ι} {fy : Finset ι × Finset κ → κ}
    (hf : ∀ Y ∈ K, Y = ({fx Y}, {fy Y}) ∧ K2Thr A R C rs cs (fx Y) (fy Y))
    (h₀ : ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)) \ K.image fx = ∅)
    (hq : ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) \ K.image fy = ∅)
    (ht : K.card + 1 = 2 ∨ K.card + 1 = 3 ∨ K.card + 1 = 4) : IsMemberPartD A R C := by
  obtain ⟨hcR, hcC⟩ := p6k_closed h hadj hf
  obtain ⟨hSR, hSC⟩ := thr_sub h hf
  have cR : ∀ i ∈ insert (rs 1) (univ.image (thrR (rs 0) K fx)), ∀ j ∈ C, A i j ≠ 0 →
      j ∈ insert (cs 0) (univ.image (thrC (cs 1) K fy)) := fun i hi j hj hA => by
    rcases hcR i hi j hj hA with h' | h'
    · exact h'
    · rw [hq] at h'; exact absurd h' (not_mem_empty _)
  have cC : ∀ j ∈ insert (cs 0) (univ.image (thrC (cs 1) K fy)), ∀ i ∈ R, A i j ≠ 0 →
      i ∈ insert (rs 1) (univ.image (thrR (rs 0) K fx)) := fun j hj i hi hA => by
    rcases hcC j hj i hi hA with h' | h'
    · exact h'
    · rw [h₀] at h'; exact absurd h' (not_mem_empty _)
  have hall : ∀ v ∈ vset R C, v ∈ vset (insert (rs 1) (univ.image (thrR (rs 0) K fx)))
      (insert (cs 0) (univ.image (thrC (cs 1) K fy))) := by
    intro v hv
    by_contra hv'
    exact false_of_closed_proper hconn hSR hSC cR cC
      (u := .inl (rs 1)) (inl_mem_disjSum.mpr (mem_insert_self _ _)) hv hv'
  have eR : R = insert (rs 1) (univ.image (thrR (rs 0) K fx)) :=
    subset_antisymm (fun i hi => inl_mem_disjSum.mp (hall _ (inl_mem_disjSum.mpr hi))) hSR
  have eC : C = insert (cs 0) (univ.image (thrC (cs 1) K fy)) :=
    subset_antisymm (fun j hj => inr_mem_disjSum.mp (hall _ (inr_mem_disjSum.mpr hj))) hSC
  obtain ⟨eR', eC', hX⟩ := p6k_theta h hadj hKc hf
  rw [eR, eC]
  exact ⟨K.card + 1 + 1, eR', eC', p6Mat (K.card + 1), p6Mat_memD ht, id, id, false,
    Function.injective_id, Function.injective_id, fun i j => by simp [hX]⟩

end Det

end ABW
