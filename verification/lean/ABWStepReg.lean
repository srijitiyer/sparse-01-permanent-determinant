import ABWStepC2

/-!
# Milestone 7: the regular 𝒞₂ cases (Q0 cubic, Q5 4-regular)

* **Q0** (`step_cubic`): expand at any row `u`. Every child `G - u - w` has a vertex of degree 2
  (another neighbour of `u`), and no component of it is a member (`e2_vertex`), so
  `b′ ≤ c*` (`bPrime_le_cStar_of_noMember`) and `cubic_rule` gives the factor `3 μ⁻² θ⁴ c* = 1`.
  Neither 3-edge-connectivity nor connected children are needed: a disconnected child has
  `b′ ≤ c*` as well, since `c* < 1`. (The 2-edge-cut rule `cubic_two_cut_rule'` is therefore not
  used; it gives the sharper `0.645`.)
* **Q5, 4-regular** (`step_four_regular`): the depth-3 certificate. Level 1 at a row `v`
  (`four_regular_rule`); level 2 in `H - v - w` at a second neighbour `u` of `w` (degree 3, its
  three other neighbours keep degree 4 by `C₄`-freeness; `q4_rule_row`, `y = 0.976021`, every
  listed degree is 4); level 3 in `H - v - w - u - x` at a third neighbour `r` of `w` (degree 3,
  its other neighbours keep degree 4; `q4_rule_row`, `y = 1`). The great-grandchildren have no
  member components by `e2_four` (`D = {v, u, r} ∪ {w, x, c}`, edge `v w`), and their class
  bounds come from `bPrime_child_le_cb`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

section Helpers

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- `cb l = 1` when every listed degree is `≥ 4`. -/
theorem cb_eq_one_of {l : List ℕ} (h : ∀ d ∈ l, 4 ≤ d) : cb l = 1 := by
  unfold cb
  rw [if_neg]
  intro hany
  obtain ⟨d, hd, hd3⟩ := List.any_eq_true.mp hany
  have h1 := h d hd
  have h2 := of_decide_eq_true hd3
  omega

/-- **The child bound of a vertex expansion at a row `v`** (three neighbours `a, b, c`): without
member components, the child `H - v - a` has `b′ ≤ cb (deg b, deg c, degrees of the other
neighbours of a)`. -/
theorem bPrime_child_le_cb {v : ι} (hv : v ∈ R) {a b c : κ}
    (ha : a ∈ C.filter (fun w => A v w ≠ 0)) (hb : b ∈ C.filter (fun w => A v w ≠ 0))
    (hc : c ∈ C.filter (fun w => A v w ≠ 0)) (hba : b ≠ a) (hca : c ≠ a)
    (hnm : ∀ Y ∈ comps A (R.erase v) (C.erase a), ¬ IsMemberPart A Y.1 Y.2) :
    bPrime A (R.erase v) (C.erase a) ≤
      1 * cb ([cdeg A R b, cdeg A R c] ++ nbrDeg A R C v a) := by
  rw [one_mul]
  refine bPrime_le_cb_of_noMember hnm _ ?_
  rintro ⟨d, hd, hd3⟩
  simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hd
  rcases hd with (rfl | rfl) | hd
  · refine Or.inr ⟨b, mem_erase.mpr ⟨hba, (mem_filter.mp hb).1⟩, ?_⟩
    rw [cdeg_erase A hv, if_pos (mem_filter.mp hb).2]; omega
  · refine Or.inr ⟨c, mem_erase.mpr ⟨hca, (mem_filter.mp hc).1⟩, ?_⟩
    rw [cdeg_erase A hv, if_pos (mem_filter.mp hc).2]; omega
  · obtain ⟨i, hi, rfl⟩ := mem_degList.mp hd
    obtain ⟨hiR, hia⟩ := mem_filter.mp hi
    refine Or.inl ⟨i, hiR, ?_⟩
    rw [rdeg_erase_of_adj (mem_filter.mp ha).1 hia]; omega

/-- Two distinct rows with a common neighbour `w` have no other common neighbour. -/
theorem C4FreeOn.zero_of_common {hC4 : C4FreeOn A R C} {i₁ i₂ : ι} (h₁ : i₁ ∈ R) (h₂ : i₂ ∈ R)
    (hne : i₁ ≠ i₂) {w x : κ} (hw : w ∈ C) (hx : x ∈ C) (hxw : x ≠ w) (hw₁ : A i₁ w ≠ 0)
    (hw₂ : A i₂ w ≠ 0) (hx₁ : A i₁ x ≠ 0) : A i₂ x = 0 := by
  rcases hC4 i₁ h₁ i₂ h₂ hne w hw x hx (Ne.symm hxw) with h | h | h | h
  · exact absurd h hw₁
  · exact absurd h hx₁
  · exact absurd h hw₂
  · exact h

end Helpers

/-! ### Q0: cubic graphs -/

section Cubic

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- **Rule Q0 in the induction** (cubic graphs): `pm(G) ≤ Ψ(G)`. -/
theorem step_cubic (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    (IH : IHBelow ι κ (gsize A R C)) (hR3 : ∀ i ∈ R, rdeg A C i = 3)
    (hC3 : ∀ j ∈ C, cdeg A R j = 3) {u : ι} (hu : u ∈ R) : IHBound A R C 1 := by
  have h1 : ∀ w ∈ C, A u w ≠ 0 → A u w = 1 := fun w hw hA => by
    have := h01 u hu w hw; omega
  have hXR : R.erase u ⊆ R := erase_subset _ _
  have hdR : ∀ i ∈ R, 3 ≤ rdeg A C i := fun i hi => (hR3 i hi).ge
  have hdC : ∀ j ∈ C, 3 ≤ cdeg A R j := fun j hj => (hC3 j hj).ge
  refine cubic_rule A R C u hu h1 hR3 hC3 (fun w => bPrime A (R.erase u) (C.erase w))
    (fun w _ => ?_) (fun w hw => ?_)
  · exact IH _ _ _ (gsize_lt hXR (erase_subset _ _) (Or.inl (erase_ssubset hu).ne))
      (h01.mono hXR (erase_subset _ _)) (hC4.mono hXR (erase_subset _ _))
  · obtain ⟨hwC, _⟩ := mem_filter.mp hw
    refine bPrime_le_cStar_of_noMember (fun Y hY => e2_vertex hC4 hdR hdC hu hwC
      (closedPart_of_mem_comps hY)) ?_
    -- a second neighbour of `u` has degree 2 in the child
    have hc : 1 < (C.filter fun w => A u w ≠ 0).card := by
      rw [show (C.filter fun w => A u w ≠ 0).card = 3 from hR3 u hu]; norm_num
    obtain ⟨w', hw', hne⟩ := exists_ne_of_one_lt_card hc w
    obtain ⟨hw'C, hA'⟩ := mem_filter.mp hw'
    refine Or.inr ⟨w', mem_erase.mpr ⟨hne, hw'C⟩, ?_⟩
    have := hC3 w' hw'C
    rw [cdeg_erase A hu, if_pos hA']; omega

end Cubic

/-! ### Q5: 4-regular graphs (the depth-3 certificate) -/

section FourRegular

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

theorem erase3_eq (R : Finset ι) (a b c : ι) :
    ((R.erase a).erase b).erase c = R \ {a, b, c} := by
  ext i; simp only [mem_erase, mem_sdiff, mem_insert, mem_singleton]; tauto

/-- **Level 3 of the depth-3 certificate**: in `H₂ = H - v - w - u - x` (`u, v ∼ w`, `u ∼ x`), a
third neighbour `r` of `w` has degree 3 and its other neighbours keep degree 4; `q4_rule_row`
with `y = 1` gives `pm(H₂) ≤ 0.976021 Ψ(H₂)`. -/
theorem four_regular_level3 (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    (IH : IHBelow ι κ (gsize A R C)) (hR4 : ∀ i ∈ R, rdeg A C i = 4)
    (hC4' : ∀ j ∈ C, cdeg A R j = 4) {v : ι} (hv : v ∈ R) {w : κ} (hw : w ∈ C)
    (hvw : A v w ≠ 0) {u : ι} (huR : u ∈ R) (huv : u ≠ v) (huw : A u w ≠ 0) {x : κ}
    (hxC : x ∈ C) (hxw : x ≠ w) (hux : A u x ≠ 0) :
    IHBound A ((R.erase v).erase u) ((C.erase w).erase x) 0.976021 := by
  have hdR : ∀ i ∈ R, 4 ≤ rdeg A C i := fun i hi => (hR4 i hi).ge
  have hdC : ∀ j ∈ C, 4 ≤ cdeg A R j := fun j hj => (hC4' j hj).ge
  -- a third neighbour `r` of `w`
  have hcw : ((R.filter fun i => A i w ≠ 0).erase v).erase u ≠ ∅ := by
    intro h0
    have h1 := card_erase_of_mem (s := R.filter fun i => A i w ≠ 0) (mem_filter.mpr ⟨hv, hvw⟩)
    have h2 := card_erase_of_mem (s := (R.filter fun i => A i w ≠ 0).erase v)
      (mem_erase.mpr ⟨huv, mem_filter.mpr ⟨huR, huw⟩⟩)
    rw [h0, card_empty] at h2
    have h4 : (R.filter fun i => A i w ≠ 0).card = 4 := hC4' w hw
    omega
  obtain ⟨r, hr⟩ := nonempty_iff_ne_empty.mpr hcw
  obtain ⟨hru, hr'⟩ := mem_erase.mp hr
  obtain ⟨hrv, hr''⟩ := mem_erase.mp hr'
  obtain ⟨hrR, hrw⟩ := mem_filter.mp hr''
  set R₂ := (R.erase v).erase u with hR₂
  set C₂ := (C.erase w).erase x with hC₂
  have hR₂R : R₂ ⊆ R := (erase_subset _ _).trans (erase_subset _ _)
  have hC₂C : C₂ ⊆ C := (erase_subset _ _).trans (erase_subset _ _)
  have hrR₂ : r ∈ R₂ := mem_erase.mpr ⟨hru, mem_erase.mpr ⟨hrv, hrR⟩⟩
  -- `r ≁ x`
  have hrx : A r x = 0 :=
    C4FreeOn.zero_of_common (hC4 := hC4) huR hrR (Ne.symm hru) hw hxC hxw huw hrw hux
  -- the neighbours of `r` in `H₂`
  have hNr : C₂.filter (fun j => A r j ≠ 0) = (C.filter (fun j => A r j ≠ 0)).erase w := by
    rw [hC₂, filter_erase, filter_erase, erase_eq_of_not_mem]
    simp [hrx]
  have hcard : (C₂.filter (fun j => A r j ≠ 0)).card = 3 := by
    rw [hNr, card_erase_of_mem (mem_filter.mpr ⟨hw, hrw⟩)]
    have : (C.filter (fun j => A r j ≠ 0)).card = 4 := hR4 r hrR
    omega
  -- their degrees in `H₂` are 4
  have hdeg : ∀ c ∈ C₂.filter (fun j => A r j ≠ 0), cdeg A R₂ c = 4 := by
    intro c hc
    rw [hNr] at hc
    obtain ⟨hcw, hc'⟩ := mem_erase.mp hc
    obtain ⟨hcC, hrc⟩ := mem_filter.mp hc'
    have hvc : A v c = 0 :=
      C4FreeOn.zero_of_common (hC4 := hC4) hrR hv hrv hw hcC hcw hrw hvw hrc
    have huc : A u c = 0 :=
      C4FreeOn.zero_of_common (hC4 := hC4) hrR huR hru hw hcC hcw hrw huw hrc
    rw [hR₂, cdeg_erase_of_zero A huc, cdeg_erase_of_zero A hvc, hC4' c hcC]
  obtain ⟨c₀, c₁, c₂, h01', h02', h12', hN⟩ := card_eq_three.mp hcard
  have hmem : ∀ c, c ∈ C₂.filter (fun j => A r j ≠ 0) ↔ c = c₀ ∨ c = c₁ ∨ c = c₂ := by
    intro c; rw [hN]; simp
  have hc₀ := (hmem c₀).mpr (Or.inl rfl)
  have hc₁ := (hmem c₁).mpr (Or.inr (Or.inl rfl))
  have hc₂ := (hmem c₂).mpr (Or.inr (Or.inr rfl))
  have d₀ := hdeg c₀ hc₀
  have d₁ := hdeg c₁ hc₁
  have d₂ := hdeg c₂ hc₂
  have h1 : ∀ c ∈ C₂, A r c ≠ 0 → A r c = 1 := fun c hc hA => by
    have := h01 r hrR c (hC₂C hc); omega
  -- the great-grandchildren
  have hIH : ∀ c ∈ C₂.filter (fun j => A r j ≠ 0),
      IHBound A (R₂.erase r) (C₂.erase c) (bPrime A (R₂.erase r) (C₂.erase c)) := by
    intro c _
    have hs : R₂.erase r ⊆ R := (erase_subset _ _).trans hR₂R
    have hs' : C₂.erase c ⊆ C := (erase_subset _ _).trans hC₂C
    exact IH _ _ _ (gsize_lt hs hs' (Or.inl fun h => by
        have : v ∈ R₂.erase r := h ▸ hv
        simp [hR₂] at this))
      (h01.mono hs hs') (hC4.mono hs hs')
  have hnm : ∀ c ∈ C₂.filter (fun j => A r j ≠ 0), ∀ Y ∈ comps A (R₂.erase r) (C₂.erase c),
      ¬ IsMemberPart A Y.1 Y.2 := by
    intro c hc Y hY
    have hcC : c ∈ C := hC₂C (mem_filter.mp hc).1
    have hpart := closedPart_of_mem_comps hY
    rw [hR₂, hC₂, erase3_eq, erase3_eq] at hpart
    refine e2_four hC4 hdR hdC (DR := {v, u, r}) (DC := {w, x, c}) ?_ ?_ ?_
      ⟨v, by simp, w, by simp, hvw⟩ hpart
    · intro i hi; simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> assumption
    · intro j hj; simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> assumption
    · have := card_le_three (a := v) (b := u) (c := r)
      have := card_le_three (a := w) (b := x) (c := c)
      omega
  refine (q4_rule_row A R₂ C₂ r c₀ c₁ c₂ hrR₂ hN h01' h02' h12' h1
    ⟨by omega, by omega, by omega, by omega, by omega⟩ zero_le_one
    (fun c => bPrime A (R₂.erase r) (C₂.erase c)) hIH
    (bPrime_child_le_cb hrR₂ hc₀ hc₁ hc₂ h01'.symm h02'.symm (hnm c₀ hc₀))
    (bPrime_child_le_cb hrR₂ hc₁ hc₀ hc₂ h01' h12'.symm (hnm c₁ hc₁))
    (bPrime_child_le_cb hrR₂ hc₂ hc₀ hc₁ h02' h12' (hnm c₂ hc₂))).mono (by norm_num)

/-- **Level 2 of the depth-3 certificate**: in `H₁ = H - v - w`, a second neighbour `u` of `w`
has degree 3, its other neighbours keep degree 4, and so do their other neighbours; `q4_rule_row`
with `y = 0.976021` and level 3 give `pm(H₁) ≤ 0.976021² Ψ(H₁)`. -/
theorem four_regular_level2 (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    (IH : IHBelow ι κ (gsize A R C)) (hR4 : ∀ i ∈ R, rdeg A C i = 4)
    (hC4' : ∀ j ∈ C, cdeg A R j = 4) {v : ι} (hv : v ∈ R) {w : κ} (hw : w ∈ C)
    (hvw : A v w ≠ 0) : IHBound A (R.erase v) (C.erase w) (0.976021 * 0.976021) := by
  -- a second neighbour `u` of `w`
  have hc : 1 < (R.filter fun i => A i w ≠ 0).card := by
    rw [show (R.filter fun i => A i w ≠ 0).card = 4 from hC4' w hw]; norm_num
  obtain ⟨u, hu, huv⟩ := exists_ne_of_one_lt_card hc v
  obtain ⟨huR, huw⟩ := mem_filter.mp hu
  set R₁ := R.erase v with hR₁
  set C₁ := C.erase w with hC₁
  have huR₁ : u ∈ R₁ := mem_erase.mpr ⟨huv, huR⟩
  -- the neighbours of `u` in `H₁`
  have hNu : C₁.filter (fun j => A u j ≠ 0) = (C.filter (fun j => A u j ≠ 0)).erase w := by
    rw [hC₁, filter_erase]
  have hcard : (C₁.filter (fun j => A u j ≠ 0)).card = 3 := by
    rw [hNu, card_erase_of_mem (mem_filter.mpr ⟨hw, huw⟩)]
    have : (C.filter (fun j => A u j ≠ 0)).card = 4 := hR4 u huR
    omega
  have hmemN : ∀ x ∈ C₁.filter (fun j => A u j ≠ 0), x ∈ C ∧ x ≠ w ∧ A u x ≠ 0 := by
    intro x hx
    rw [hNu] at hx
    obtain ⟨hxw, hx'⟩ := mem_erase.mp hx
    exact ⟨(mem_filter.mp hx').1, hxw, (mem_filter.mp hx').2⟩
  -- their degrees in `H₁` are 4
  have hdeg : ∀ x ∈ C₁.filter (fun j => A u j ≠ 0), cdeg A R₁ x = 4 := by
    intro x hx
    obtain ⟨hxC, hxw, hux⟩ := hmemN x hx
    have hvx : A v x = 0 :=
      C4FreeOn.zero_of_common (hC4 := hC4) huR hv huv hw hxC hxw huw hvw hux
    rw [hR₁, cdeg_erase_of_zero A hvx, hC4' x hxC]
  -- the other neighbours of such an `x` have degree 4 in `H₁`
  have hnbr : ∀ x ∈ C₁.filter (fun j => A u j ≠ 0), ∀ d ∈ nbrDeg A R₁ C₁ u x, 4 ≤ d := by
    intro x hx d hd
    obtain ⟨hxC, hxw, hux⟩ := hmemN x hx
    obtain ⟨i, hi, rfl⟩ := mem_degList.mp hd
    obtain ⟨hi', hix⟩ := mem_filter.mp hi
    obtain ⟨hiu, hiR₁⟩ := mem_erase.mp hi'
    have hiR : i ∈ R := mem_of_mem_erase hiR₁
    have hiw : A i w = 0 :=
      C4FreeOn.zero_of_common (hC4 := hC4) huR hiR (Ne.symm hiu) hxC hw (Ne.symm hxw) hux hix huw
    rw [hC₁, rdeg_erase_of_zero A hiw, hR4 i hiR]
  obtain ⟨x₀, x₁, x₂, h01', h02', h12', hN⟩ := card_eq_three.mp hcard
  have hmem : ∀ x, x ∈ C₁.filter (fun j => A u j ≠ 0) ↔ x = x₀ ∨ x = x₁ ∨ x = x₂ := by
    intro x; rw [hN]; simp
  have hx₀ := (hmem x₀).mpr (Or.inl rfl)
  have hx₁ := (hmem x₁).mpr (Or.inr (Or.inl rfl))
  have hx₂ := (hmem x₂).mpr (Or.inr (Or.inr rfl))
  have d₀ := hdeg x₀ hx₀
  have d₁ := hdeg x₁ hx₁
  have d₂ := hdeg x₂ hx₂
  have h1 : ∀ x ∈ C₁, A u x ≠ 0 → A u x = 1 := fun x hx hA => by
    have := h01 u huR x (mem_of_mem_erase hx); omega
  -- the grandchildren, by level 3
  have hIH : ∀ x ∈ C₁.filter (fun j => A u j ≠ 0),
      IHBound A (R₁.erase u) (C₁.erase x) ((fun _ => (0.976021 : ℝ)) x) := by
    intro x hx
    obtain ⟨hxC, hxw, hux⟩ := hmemN x hx
    exact four_regular_level3 h01 hC4 IH hR4 hC4' hv hw hvw huR huv huw hxC hxw hux
  have hB : ∀ x ∈ C₁.filter (fun j => A u j ≠ 0), ∀ y z : κ,
      y ∈ C₁.filter (fun j => A u j ≠ 0) → z ∈ C₁.filter (fun j => A u j ≠ 0) →
      (fun _ => (0.976021 : ℝ)) x ≤
        0.976021 * cb ([cdeg A R₁ y, cdeg A R₁ z] ++ nbrDeg A R₁ C₁ u x) := by
    intro x hx y z hy hz
    rw [cb_eq_one_of, mul_one]
    intro d hd
    simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hd
    rcases hd with (rfl | rfl) | hd
    · rw [hdeg y hy]
    · rw [hdeg z hz]
    · exact hnbr x hx d hd
  exact q4_rule_row A R₁ C₁ u x₀ x₁ x₂ huR₁ hN h01' h02' h12' h1
    ⟨by omega, by omega, by omega, by omega, by omega⟩ (by norm_num)
    (fun _ => 0.976021) hIH (hB x₀ hx₀ x₁ x₂ hx₁ hx₂) (hB x₁ hx₁ x₀ x₂ hx₀ hx₂)
    (hB x₂ hx₂ x₀ x₁ hx₀ hx₁)

/-- **Rule Q5 for 4-regular graphs in the induction** (the depth-3 certificate,
`pm(H) ≤ 0.99195 Ψ(H)`). -/
theorem step_four_regular (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    (IH : IHBelow ι κ (gsize A R C)) (hR4 : ∀ i ∈ R, rdeg A C i = 4)
    (hC4' : ∀ j ∈ C, cdeg A R j = 4) {v : ι} (hv : v ∈ R) : IHBound A R C 1 := by
  have h1 : ∀ w ∈ C, A v w ≠ 0 → A v w = 1 := fun w hw hA => by
    have := h01 v hv w hw; omega
  refine (four_regular_rule A R C v hv h1 hR4 hC4' (X := 0.976021 * 0.976021) le_rfl
    (fun _ => 0.976021 * 0.976021) (fun w hw => ?_) (fun _ _ => le_rfl)).mono (by norm_num)
  obtain ⟨hwC, hvw⟩ := mem_filter.mp hw
  exact four_regular_level2 h01 hC4 IH hR4 hC4' hv hwC hvw

end FourRegular

/-! ### `C2RegStep` -/

section Reg

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- A connected regular graph of positive degree has a row. -/
theorem exists_row_of_reg {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} (hconn : IsConn A R C)
    {d : ℕ} (hd : 0 < d) (hreg : ∀ v ∈ vset R C, vdeg A R C v = d) : ∃ u, u ∈ R := by
  obtain ⟨v₀, hv₀⟩ := hconn.1
  cases v₀ with
  | inl i => exact ⟨i, inl_mem_disjSum.mp hv₀⟩
  | inr j =>
    have h : 0 < cdeg A R j := by
      have := hreg (.inr j) hv₀
      change cdeg A R j = d at this
      omega
    obtain ⟨i, hi⟩ := card_pos.mp h
    exact ⟨i, (mem_filter.mp hi).1⟩

/-- **The regular 𝒞₂ step** (Q0 cubic and Q5 4-regular). -/
theorem c2RegStep : C2RegStep ι κ := by
  intro A R C h01 hC4 hconn _ IH _ hreg
  rcases hreg with h3 | h4
  · obtain ⟨u, hu⟩ := exists_row_of_reg hconn (by norm_num) h3
    exact step_cubic h01 hC4 IH (fun i hi => h3 (.inl i) (inl_mem_disjSum.mpr hi))
      (fun j hj => h3 (.inr j) (inr_mem_disjSum.mpr hj)) hu
  · obtain ⟨u, hu⟩ := exists_row_of_reg hconn (by norm_num) h4
    exact step_four_regular h01 hC4 IH (fun i hi => h4 (.inl i) (inl_mem_disjSum.mpr hi))
      (fun j hj => h4 (.inr j) (inr_mem_disjSum.mpr hj)) hu

end Reg

/-- **Theorem A from the 𝒞₁ step alone**: P6 and P7 for bridgeless 𝒞₁ graphs without P4\*
configurations. -/
theorem theoremA_of_noCut'
    (hT : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1NoCutStep ι κ) : TheoremA :=
  theoremA_of_noCut_reg hT (fun _ _ _ _ => c2RegStep)

end ABW
