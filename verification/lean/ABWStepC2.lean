import ABWStepCut

/-!
# Milestone 7: the 𝒞₂ step — bridges (Q1)

A connected graph of class `𝒞₂` (minimum degree `≥ 3`) with a bridge is handled by P3
(`step_bridge`, which needs only minimum degree `≥ 2` and gives `c* ≤ 1`). So `C2Step` reduces to
the bridgeless case `C2NoBridgeStep` (`c2Step_of_noBridge`), and Theorem A follows from the
bridgeless 𝒞₁ step without P4\* configurations and the bridgeless 𝒞₂ step
(`theoremA_of_noCut_noBridge`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

/-- **The 𝒞₂ step left after Q1**: rules Q0, Q3, Q4, Q5 for a connected bridgeless non-member of
minimum degree `≥ 3`. -/
def C2NoBridgeStep (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → C4FreeOn A R C →
    IsConn A R C → ¬ IsMemberPart A R C → IHBelow ι κ (gsize A R C) → ¬ HasLow A R C →
    ¬ HasBridge A R C → IHBound A R C 1

section Reduce

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- In `𝒞₂` every vertex has degree `≥ 3`. -/
theorem three_le_vdeg_of_not_hasLow {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}
    (hlow : ¬ HasLow A R C) : ∀ v ∈ vset R C, 3 ≤ vdeg A R C v := by
  intro v hv
  cases v with
  | inl i =>
    show 3 ≤ rdeg A C i
    by_contra h
    exact hlow (Or.inl ⟨i, inl_mem_disjSum.mp hv, by omega⟩)
  | inr j =>
    show 3 ≤ cdeg A R j
    by_contra h
    exact hlow (Or.inr ⟨j, inr_mem_disjSum.mp hv, by omega⟩)

/-- **Q1 reduces the 𝒞₂ step to the bridgeless case.** -/
theorem c2Step_of_noBridge (h : C2NoBridgeStep ι κ) : C2Step ι κ := by
  intro A R C h01 hC4 hconn hnm IH hlow
  by_cases hbr : HasBridge A R C
  · obtain ⟨RS, RT, CS, CT, s, t, hb⟩ := hbr
    have hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v := fun v hv =>
      le_trans (by norm_num) (three_le_vdeg_of_not_hasLow hlow v hv)
    exact (step_bridge h01 hC4 hconn hnm IH hmin hb).mono cStar_lt_one.le
  · exact h A R C h01 hC4 hconn hnm IH hlow hbr

end Reduce

/-- **Theorem A from the remaining steps**: P6 and P7 for bridgeless 𝒞₁ graphs without P4\*
configurations, and Q0, Q3–Q5 for bridgeless 𝒞₂ graphs. -/
theorem theoremA_of_noCut_noBridge
    (hT : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1NoCutStep ι κ)
    (h2 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C2NoBridgeStep ι κ) : TheoremA :=
  theoremA_of_noCut hT (fun ι κ _ _ => c2Step_of_noBridge (h2 ι κ))

/-! ### Children without member components -/

section Helpers

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- A component is a closed part. -/
theorem closedPart_of_mem_comps {Y : Finset ι × Finset κ} (hY : Y ∈ comps A R C) :
    ClosedPart A R Y.1 C Y.2 := by
  obtain ⟨v, -, rfl⟩ := mem_comps.mp hY
  exact ⟨compR_subset v, compC_subset v, fun i hi j hj hA => mem_compC_of_adj hi hj hA,
    fun j hj i hi hA => mem_compR_of_adj hj hi hA⟩

/-- Without member components, `b′ ≤ 1`. -/
theorem bPrime_le_one_of_noMember (h : ∀ Y ∈ comps A R C, ¬ IsMemberPart A Y.1 Y.2) :
    bPrime A R C ≤ 1 := by
  unfold bPrime
  calc ∏ Y ∈ comps A R C, bComp A Y.1 Y.2 ≤ ∏ _Y ∈ comps A R C, (1 : ℝ) :=
        prod_le_prod (fun Y _ => bComp_nonneg) fun Y hY => by
          rw [bComp_of_not_member (h Y hY)]; exact classBound_le_one
    _ = 1 := prod_const_one

/-- The degree of a row in its component is its degree. -/
theorem rdeg_comp {i : ι} (hi : i ∈ R) :
    rdeg A (compC A R C (.inl i)) i = rdeg A C i := by
  unfold rdeg
  congr 1
  ext j; simp only [mem_filter]; constructor
  · rintro ⟨hj, hA⟩; exact ⟨compC_subset _ hj, hA⟩
  · rintro ⟨hj, hA⟩; exact ⟨mem_compC_of_adj (mem_compR.mpr ⟨hi, GReach.rfl' _⟩) hj hA, hA⟩

/-- The degree of a column in its component is its degree. -/
theorem cdeg_comp {j : κ} (hj : j ∈ C) :
    cdeg A (compR A R C (.inr j)) j = cdeg A R j := by
  unfold cdeg
  congr 1
  ext i; simp only [mem_filter]; constructor
  · rintro ⟨hi, hA⟩; exact ⟨compR_subset _ hi, hA⟩
  · rintro ⟨hi, hA⟩; exact ⟨mem_compR_of_adj (mem_compC.mpr ⟨hj, GReach.rfl' _⟩) hi hA, hA⟩

/-- Without member components, a graph with a vertex of degree `≤ 2` has `b′ ≤ c*`. -/
theorem bPrime_le_cStar_of_noMember (h : ∀ Y ∈ comps A R C, ¬ IsMemberPart A Y.1 Y.2)
    (hlow : HasLow A R C) : bPrime A R C ≤ cStar := by
  obtain ⟨v, hv, hYlow⟩ : ∃ v ∈ vset R C, HasLow A (compR A R C v) (compC A R C v) := by
    rcases hlow with ⟨i, hi, hd⟩ | ⟨j, hj, hd⟩
    · exact ⟨.inl i, inl_mem_disjSum.mpr hi,
        Or.inl ⟨i, mem_compR.mpr ⟨hi, GReach.rfl' _⟩, by rw [rdeg_comp hi]; exact hd⟩⟩
    · exact ⟨.inr j, inr_mem_disjSum.mpr hj,
        Or.inr ⟨j, mem_compC.mpr ⟨hj, GReach.rfl' _⟩, by rw [cdeg_comp hj]; exact hd⟩⟩
  have hY : (compR A R C v, compC A R C v) ∈ comps A R C := mem_comps.mpr ⟨v, hv, rfl⟩
  unfold bPrime
  rw [← mul_prod_erase _ _ hY]
  have h1 : bComp A (compR A R C v) (compC A R C v) = cStar := by
    rw [bComp_of_not_member (h _ hY)]; unfold classBound; rw [if_pos hYlow]
  have h2 : ∏ Z ∈ (comps A R C).erase (compR A R C v, compC A R C v), bComp A Z.1 Z.2 ≤ 1 :=
    calc _ ≤ ∏ _Z ∈ (comps A R C).erase (compR A R C v, compC A R C v), (1 : ℝ) :=
          prod_le_prod (fun Z _ => bComp_nonneg) fun Z hZ => by
            rw [bComp_of_not_member (h Z (mem_of_mem_erase hZ))]; exact classBound_le_one
      _ = 1 := prod_const_one
  rw [h1]
  calc cStar * ∏ Z ∈ (comps A R C).erase (compR A R C v, compC A R C v), bComp A Z.1 Z.2
      ≤ cStar * 1 := mul_le_mul_of_nonneg_left h2 cStar_pos.le
    _ = cStar := mul_one _

/-- **The class bound of a child without member components**: `b′ ≤ cb l` when an entry `≤ 3`
of `l` gives a vertex of degree `≤ 2` in the child. -/
theorem bPrime_le_cb_of_noMember (h : ∀ Y ∈ comps A R C, ¬ IsMemberPart A Y.1 Y.2) (l : List ℕ)
    (hl : (∃ d ∈ l, d ≤ 3) → HasLow A R C) : bPrime A R C ≤ cb l := by
  unfold cb
  split_ifs with hany
  · obtain ⟨d, hd, hd3⟩ := List.any_eq_true.mp hany
    exact bPrime_le_cStar_of_noMember h (hl ⟨d, hd, of_decide_eq_true hd3⟩)
  · exact bPrime_le_one_of_noMember h

theorem mem_degList {α : Type*} {s : Finset α} {f : α → ℕ} {d : ℕ} :
    d ∈ degList s f ↔ ∃ x ∈ s, f x = d := by
  unfold degList; simp

/-- A property preserved along edges holds everywhere in a connected graph. -/
theorem IsConn.propagate (hconn : IsConn A R C) (P : ι ⊕ κ → Prop)
    (hP : ∀ u w, GAdj A R C u w → P u → P w) {v : ι ⊕ κ} (hv : v ∈ vset R C) (hPv : P v)
    {w : ι ⊕ κ} (hw : w ∈ vset R C) : P w := by
  have key : ∀ w, GReach A R C v w → P w := by
    intro w h
    induction h with
    | refl => exact hPv
    | tail _ hadj ih => exact hP _ _ hadj ih
  exact key w (hconn.2 v hv w hw)

theorem exists_sorted3 {α : Type*} [DecidableEq α] {N : Finset α} (h3 : N.card = 3)
    (f : α → ℕ) : ∃ x y z, N = {x, y, z} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ f y ≤ f x ∧ f z ≤ f y := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp h3
  rcases le_total (f b) (f a) with h1 | h1 <;> rcases le_total (f c) (f b) with h2 | h2 <;>
    rcases le_total (f c) (f a) with h3 | h3
  all_goals first
    | exact ⟨a, b, c, rfl, hab, hac, hbc, by omega, by omega⟩
    | exact ⟨a, c, b, by ext; simp; tauto, hac, hab, hbc.symm, by omega, by omega⟩
    | exact ⟨b, a, c, by ext; simp; tauto, hab.symm, hbc, hac, by omega, by omega⟩
    | exact ⟨b, c, a, by ext; simp; tauto, hbc, hab.symm, hac.symm, by omega, by omega⟩
    | exact ⟨c, a, b, by ext; simp; tauto, hac.symm, hbc.symm, hab, by omega, by omega⟩
    | exact ⟨c, b, a, by ext; simp; tauto, hbc.symm, hac.symm, hab.symm, by omega, by omega⟩

/-! #### Deleting an edge -/

theorem delEdge_le (u : ι) (w : κ) (i : ι) (j : κ) : delEdge A u w i j ≤ A i j := by
  unfold delEdge; split_ifs <;> omega

theorem ZeroOneOn.delEdge (h : ZeroOneOn A R C) (u : ι) (w : κ) :
    ZeroOneOn (delEdge A u w) R C :=
  fun i hi j hj => (delEdge_le u w i j).trans (h i hi j hj)

theorem C4FreeOn.delEdge (h : C4FreeOn A R C) (u : ι) (w : κ) :
    C4FreeOn (ABW.delEdge A u w) R C := by
  intro i₁ h₁ i₂ h₂ hi j₁ g₁ j₂ g₂ hj
  have hz : ∀ i j, A i j = 0 → ABW.delEdge A u w i j = 0 := fun i j hA => by
    have := delEdge_le (A := A) u w i j; omega
  rcases h i₁ h₁ i₂ h₂ hi j₁ g₁ j₂ g₂ hj with e | e | e | e
  · exact Or.inl (hz _ _ e)
  · exact Or.inr (Or.inl (hz _ _ e))
  · exact Or.inr (Or.inr (Or.inl (hz _ _ e)))
  · exact Or.inr (Or.inr (Or.inr (hz _ _ e)))

theorem gsize_delEdge_lt {u : ι} {w : κ} (hu : u ∈ R) (hw : w ∈ C) (hA : A u w ≠ 0) :
    gsize (delEdge A u w) R C < gsize A R C := by
  have hsub : (R ×ˢ C).filter (fun e => delEdge A u w e.1 e.2 ≠ 0) ⊂
      (R ×ˢ C).filter (fun e => A e.1 e.2 ≠ 0) := by
    rw [ssubset_iff_of_subset]
    · refine ⟨(u, w), mem_filter.mpr ⟨mem_product.mpr ⟨hu, hw⟩, hA⟩, fun h => ?_⟩
      have := (mem_filter.mp h).2
      simp [delEdge] at this
    · intro e he
      obtain ⟨he1, he2⟩ := mem_filter.mp he
      refine mem_filter.mpr ⟨he1, fun h0 => he2 ?_⟩
      have := delEdge_le (A := A) u w e.1 e.2; omega
  have := card_lt_card hsub
  unfold gsize edgeCount; omega

theorem cdeg_delEdge_self {u : ι} {w : κ} (hu : u ∈ R) (hA : A u w ≠ 0) :
    cdeg (delEdge A u w) R w = cdeg A R w - 1 := by
  unfold cdeg
  have : R.filter (fun i => delEdge A u w i w ≠ 0) = (R.filter fun i => A i w ≠ 0).erase u := by
    ext i
    simp only [mem_filter, mem_erase, delEdge]
    by_cases hiu : i = u
    · subst hiu; simp
    · simp [hiu]
  rw [this, card_erase_of_mem (mem_filter.mpr ⟨hu, hA⟩)]

theorem rdeg_erase_of_adj {x : ι} {y : κ} (hy : y ∈ C) (hA : A x y ≠ 0) :
    rdeg A (C.erase y) x = rdeg A C x - 1 := by
  unfold rdeg; rw [filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hy, hA⟩)]

end Helpers

/-! ### Q3, Q4, Q5 in the induction -/

section Steps

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- **Rule Q3 in the induction** (edge averaging at a row `u` of degree `≥ 6`). -/
theorem step_q3_row (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    (IH : IHBelow ι κ (gsize A R C)) (hdR : ∀ i ∈ R, 3 ≤ rdeg A C i) {u : ι} (hu : u ∈ R)
    (hd : 6 ≤ rdeg A C u) : IHBound A R C 1 := by
  refine (edge_rule_row A R C u hu hd (fun w => bPrime (delEdge A u w) R C) ?_ ?_).mono
    (by norm_num)
  · intro w hw
    obtain ⟨hwC, hA⟩ := mem_filter.mp hw
    exact IH _ R C (gsize_delEdge_lt hu hwC hA) (h01.delEdge u w) (hC4.delEdge u w)
  · intro w hw
    obtain ⟨hwC, hA⟩ := mem_filter.mp hw
    refine bPrime_le_cb_of_noMember (fun Y hY => edge_child_not_member hdR (by omega)
      (closedPart_of_mem_comps hY)) _ ?_
    rintro ⟨d, hd', hd3⟩
    simp only [List.mem_singleton] at hd'
    subst hd'
    refine Or.inr ⟨w, hwC, ?_⟩
    rw [cdeg_delEdge_self hu hA]; omega

/-- **Rule Q4 in the induction**: expansion at a row `v` of degree 3 with a neighbour of degree
`≥ 4`, all column degrees `≤ 5`, minimum degree `≥ 3`. -/
theorem step_q4_row (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    (IH : IHBelow ι κ (gsize A R C)) (hdR : ∀ i ∈ R, 3 ≤ rdeg A C i)
    (hdC : ∀ j ∈ C, 3 ≤ cdeg A R j) (hmaxC : ∀ j ∈ C, cdeg A R j ≤ 5) {v : ι} (hv : v ∈ R)
    (hv3 : rdeg A C v = 3) {w : κ} (hw : w ∈ C) (hvw : A v w ≠ 0) (hw4 : 4 ≤ cdeg A R w) :
    IHBound A R C 1 := by
  obtain ⟨x, y, z, hN, hxy, hxz, hyz, hyx, hzy⟩ := exists_sorted3 (N := C.filter fun w => A v w ≠ 0)
    hv3 (cdeg A R)
  have hmemN : ∀ c, c ∈ C.filter (fun w => A v w ≠ 0) ↔ c = x ∨ c = y ∨ c = z := by
    intro c; rw [hN]; simp
  have hxN := (hmemN x).mpr (Or.inl rfl)
  have hyN := (hmemN y).mpr (Or.inr (Or.inl rfl))
  have hzN := (hmemN z).mpr (Or.inr (Or.inr rfl))
  have hwN : w ∈ C.filter (fun w => A v w ≠ 0) := mem_filter.mpr ⟨hw, hvw⟩
  have hx4 : 4 ≤ cdeg A R x := by
    rcases (hmemN w).mp hwN with rfl | rfl | rfl <;> omega
  have hx5 := hmaxC x (mem_filter.mp hxN).1
  have hz3 := hdC z (mem_filter.mp hzN).1
  have h1 : ∀ w ∈ C, A v w ≠ 0 → A v w = 1 := fun w hw hA => by
    have := h01 v hv w hw; omega
  -- the children and their bounds
  have hXR : R.erase v ⊆ R := erase_subset _ _
  have hIH : ∀ w ∈ C.filter (fun w => A v w ≠ 0),
      IHBound A (R.erase v) (C.erase w) (bPrime A (R.erase v) (C.erase w)) := by
    intro w hw
    exact IH _ _ _ (gsize_lt hXR (erase_subset _ _) (Or.inl (erase_ssubset hv).ne))
      (h01.mono hXR (erase_subset _ _)) (hC4.mono hXR (erase_subset _ _))
  have hnm : ∀ w ∈ C, ∀ Y ∈ comps A (R.erase v) (C.erase w), ¬ IsMemberPart A Y.1 Y.2 :=
    fun w hw Y hY => e2_vertex hC4 hdR hdC hv hw (closedPart_of_mem_comps hY)
  -- a listed degree `≤ 3` gives a vertex of degree `≤ 2` in the child
  have hlowB : ∀ a ∈ C.filter (fun w => A v w ≠ 0), ∀ b c : κ,
      b ∈ C.filter (fun w => A v w ≠ 0) → c ∈ C.filter (fun w => A v w ≠ 0) → b ≠ a → c ≠ a →
      bPrime A (R.erase v) (C.erase a) ≤
        1 * cb ([cdeg A R b, cdeg A R c] ++ nbrDeg A R C v a) := by
    intro a ha b c hb hc hba hca
    rw [one_mul]
    refine bPrime_le_cb_of_noMember (hnm a (mem_filter.mp ha).1) _ ?_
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
  refine (q4_rule_row A R C v x y z hv hN hxy hxz hyz h1 ⟨hx5, hyx, hzy, hz3, hx4⟩ zero_le_one
    (fun w => bPrime A (R.erase v) (C.erase w)) hIH
    (hlowB x hxN y z hyN hzN hxy.symm hxz.symm)
    (hlowB y hyN x z hxN hzN hxy hyz.symm)
    (hlowB z hzN x y hxN hyN hxz hyz)).mono (by norm_num)

/-- **Rule Q5 with degrees 4 and 5 in the induction**: expansion at a row `v` of degree 4 with a
neighbour of degree 5; all degrees in `{4, 5}`. -/
theorem step_q5_row (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    (IH : IHBelow ι κ (gsize A R C)) (hdR : ∀ i ∈ R, 4 ≤ rdeg A C i)
    (hdC : ∀ j ∈ C, 4 ≤ cdeg A R j) (hmaxC : ∀ j ∈ C, cdeg A R j ≤ 5) {v : ι} (hv : v ∈ R)
    (hv4 : rdeg A C v = 4) {w : κ} (hw : w ∈ C) (hvw : A v w ≠ 0) (hw5 : cdeg A R w = 5) :
    IHBound A R C 1 := by
  have h1 : ∀ w ∈ C, A v w ≠ 0 → A v w = 1 := fun w hw hA => by
    have := h01 v hv w hw; omega
  have hXR : R.erase v ⊆ R := erase_subset _ _
  have hdR3 : ∀ i ∈ R, 3 ≤ rdeg A C i := fun i hi => le_trans (by norm_num) (hdR i hi)
  have hdC3 : ∀ j ∈ C, 3 ≤ cdeg A R j := fun j hj => le_trans (by norm_num) (hdC j hj)
  refine (q5_rule A R C v hv h1 hdR hdC hv4 (fun w hw => ?_) ?_
    (fun w => bPrime A (R.erase v) (C.erase w)) (fun w hw => ?_) (fun w hw => ?_)).mono
    (by norm_num)
  · have := hdC w (mem_filter.mp hw).1; have := hmaxC w (mem_filter.mp hw).1; omega
  · exact card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_filter.mpr ⟨hw, hvw⟩, hw5⟩⟩
  · exact IH _ _ _ (gsize_lt hXR (erase_subset _ _) (Or.inl (erase_ssubset hv).ne))
      (h01.mono hXR (erase_subset _ _)) (hC4.mono hXR (erase_subset _ _))
  · exact bPrime_le_one_of_noMember fun Y hY =>
      e2_vertex hC4 hdR3 hdC3 hv (mem_filter.mp hw).1 (closedPart_of_mem_comps hY)

/-- **Rule Q5, 5-regular, in the induction.** -/
theorem step_five_regular (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    (IH : IHBelow ι κ (gsize A R C)) (hR5 : ∀ i ∈ R, rdeg A C i = 5)
    (hC5 : ∀ j ∈ C, cdeg A R j = 5) {v : ι} (hv : v ∈ R) : IHBound A R C 1 := by
  have h1 : ∀ w ∈ C, A v w ≠ 0 → A v w = 1 := fun w hw hA => by
    have := h01 v hv w hw; omega
  have hXR : R.erase v ⊆ R := erase_subset _ _
  have hdR3 : ∀ i ∈ R, 3 ≤ rdeg A C i := fun i hi => by rw [hR5 i hi]; norm_num
  have hdC3 : ∀ j ∈ C, 3 ≤ cdeg A R j := fun j hj => by rw [hC5 j hj]; norm_num
  refine (five_regular_rule A R C v hv h1 hR5 hC5 (fun w => bPrime A (R.erase v) (C.erase w))
    (fun w hw => ?_) (fun w hw => ?_)).mono (by norm_num)
  · exact IH _ _ _ (gsize_lt hXR (erase_subset _ _) (Or.inl (erase_ssubset hv).ne))
      (h01.mono hXR (erase_subset _ _)) (hC4.mono hXR (erase_subset _ _))
  · exact bPrime_le_one_of_noMember fun Y hY =>
      e2_vertex hC4 hdR3 hdC3 hv (mem_filter.mp hw).1 (closedPart_of_mem_comps hY)

end Steps

/-! ### The reduction to the regular cases -/

/-- **The 𝒞₂ cases left after Q1, Q3, Q4 and the irregular Q5**: cubic graphs (Q0) and
4-regular graphs (Q5, the depth-3 certificate). -/
def C2RegStep (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → C4FreeOn A R C →
    IsConn A R C → ¬ IsMemberPart A R C → IHBelow ι κ (gsize A R C) → ¬ HasBridge A R C →
    ((∀ v ∈ vset R C, vdeg A R C v = 3) ∨ (∀ v ∈ vset R C, vdeg A R C v = 4)) →
    IHBound A R C 1

section RegReduce

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- **Q3, Q4 and Q5 (5-regular, or degrees 4 and 5) reduce the bridgeless 𝒞₂ step to the cubic
and 4-regular cases.** -/
theorem c2NoBridgeStep_of_reg (h : C2RegStep ι κ) : C2NoBridgeStep ι κ := by
  intro A R C h01 hC4 hconn hnm IH hlow hnb
  have hdeg := three_le_vdeg_of_not_hasLow hlow
  have hdR : ∀ i ∈ R, 3 ≤ rdeg A C i := fun i hi => hdeg (.inl i) (inl_mem_disjSum.mpr hi)
  have hdC : ∀ j ∈ C, 3 ≤ cdeg A R j := fun j hj => hdeg (.inr j) (inr_mem_disjSum.mpr hj)
  have IHT : IHBelow κ ι (gsize (fun j i => A i j) C R) := by
    rw [gsize_transpose]; exact IH.transpose
  -- Q3: a vertex of degree `≥ 6`
  by_cases h6R : ∃ i ∈ R, 6 ≤ rdeg A C i
  · obtain ⟨u, hu, hd⟩ := h6R
    exact step_q3_row h01 hC4 IH hdR hu hd
  by_cases h6C : ∃ j ∈ C, 6 ≤ cdeg A R j
  · obtain ⟨u, hu, hd⟩ := h6C
    exact IHBound_transpose.1 (step_q3_row h01.transpose hC4.transpose IHT hdC hu hd)
  push_neg at h6R h6C
  have hmaxR : ∀ i ∈ R, rdeg A C i ≤ 5 := fun i hi => by have := h6R i hi; omega
  have hmaxC : ∀ j ∈ C, cdeg A R j ≤ 5 := fun j hj => by have := h6C j hj; omega
  -- Q4: a vertex of degree 3 with a neighbour of degree `≥ 4`
  by_cases hq4R : ∃ i ∈ R, rdeg A C i = 3 ∧ ∃ j ∈ C, A i j ≠ 0 ∧ 4 ≤ cdeg A R j
  · obtain ⟨v, hv, hv3, w, hw, hvw, hw4⟩ := hq4R
    exact step_q4_row h01 hC4 IH hdR hdC hmaxC hv hv3 hw hvw hw4
  by_cases hq4C : ∃ j ∈ C, cdeg A R j = 3 ∧ ∃ i ∈ R, A i j ≠ 0 ∧ 4 ≤ rdeg A C i
  · obtain ⟨v, hv, hv3, w, hw, hvw, hw4⟩ := hq4C
    exact IHBound_transpose.1 (step_q4_row h01.transpose hC4.transpose IHT hdC hdR hmaxR hv hv3
      hw hvw hw4)
  push_neg at hq4R hq4C
  obtain ⟨v₀, hv₀⟩ := hconn.1
  -- a vertex of degree 3: the graph is cubic (Q0)
  by_cases h3 : ∃ v ∈ vset R C, vdeg A R C v = 3
  · obtain ⟨v, hv, hv3⟩ := h3
    refine h A R C h01 hC4 hconn hnm IH hnb (Or.inl fun w hw =>
      hconn.propagate (fun u => vdeg A R C u = 3) ?_ hv hv3 hw)
    intro u w hadj hu3
    cases u with
    | inl i =>
      cases w with
      | inl _ => exact (hadj : False).elim
      | inr j =>
        have h1 := hq4R i hadj.1 hu3 j hadj.2.1 hadj.2.2
        have h2 := hdC j hadj.2.1
        show cdeg A R j = 3
        omega
    | inr j =>
      cases w with
      | inr _ => exact (hadj : False).elim
      | inl i =>
        have h1 := hq4C j hadj.2.1 hu3 i hadj.1 hadj.2.2
        have h2 := hdR i hadj.1
        show rdeg A C i = 3
        omega
  push_neg at h3
  -- all degrees in `{4, 5}`
  have hdR4 : ∀ i ∈ R, 4 ≤ rdeg A C i := fun i hi => by
    have h1 := hdR i hi; have h2 : rdeg A C i ≠ 3 := h3 (.inl i) (inl_mem_disjSum.mpr hi)
    omega
  have hdC4 : ∀ j ∈ C, 4 ≤ cdeg A R j := fun j hj => by
    have h1 := hdC j hj; have h2 : cdeg A R j ≠ 3 := h3 (.inr j) (inr_mem_disjSum.mpr hj)
    omega
  -- Q5: a vertex of degree 4 with a neighbour of degree 5
  by_cases hq5R : ∃ i ∈ R, rdeg A C i = 4 ∧ ∃ j ∈ C, A i j ≠ 0 ∧ cdeg A R j = 5
  · obtain ⟨v, hv, hv4, w, hw, hvw, hw5⟩ := hq5R
    exact step_q5_row h01 hC4 IH hdR4 hdC4 hmaxC hv hv4 hw hvw hw5
  by_cases hq5C : ∃ j ∈ C, cdeg A R j = 4 ∧ ∃ i ∈ R, A i j ≠ 0 ∧ rdeg A C i = 5
  · obtain ⟨v, hv, hv4, w, hw, hvw, hw5⟩ := hq5C
    exact IHBound_transpose.1 (step_q5_row h01.transpose hC4.transpose IHT hdC4 hdR4 hmaxR hv
      hv4 hw hvw hw5)
  push_neg at hq5R hq5C
  -- regular of degree 4 or 5
  have hreg : ∀ d, vdeg A R C v₀ = d → ∀ w ∈ vset R C, vdeg A R C w = d := by
    intro d hv0 w hw
    refine hconn.propagate (fun u => vdeg A R C u = d) ?_ hv₀ hv0 hw
    intro u w hadj hud
    cases u with
    | inl i =>
      cases w with
      | inl _ => exact (hadj : False).elim
      | inr j =>
        have hi := hmaxR i hadj.1; have hi4 := hdR4 i hadj.1
        have hj := hmaxC j hadj.2.1; have hj4 := hdC4 j hadj.2.1
        have h1 := hq5R i hadj.1
        have h2 := hq5C j hadj.2.1
        show cdeg A R j = d
        have hud' : rdeg A C i = d := hud
        by_cases hi4' : rdeg A C i = 4
        · have := h1 hi4' j hadj.2.1 hadj.2.2; omega
        · by_cases hj4' : cdeg A R j = 4
          · have := h2 hj4' i hadj.1 hadj.2.2; omega
          · omega
    | inr j =>
      cases w with
      | inr _ => exact (hadj : False).elim
      | inl i =>
        have hi := hmaxR i hadj.1; have hi4 := hdR4 i hadj.1
        have hj := hmaxC j hadj.2.1; have hj4 := hdC4 j hadj.2.1
        have h1 := hq5R i hadj.1
        have h2 := hq5C j hadj.2.1
        show rdeg A C i = d
        have hud' : cdeg A R j = d := hud
        by_cases hi4' : rdeg A C i = 4
        · have := h1 hi4' j hadj.2.1 hadj.2.2; omega
        · by_cases hj4' : cdeg A R j = 4
          · have := h2 hj4' i hadj.1 hadj.2.2; omega
          · omega
  have hv0d : vdeg A R C v₀ = 4 ∨ vdeg A R C v₀ = 5 := by
    have h1 := hdeg v₀ hv₀
    have h2 : vdeg A R C v₀ ≠ 3 := h3 v₀ hv₀
    have h3' : vdeg A R C v₀ ≤ 5 := by
      cases v₀ with
      | inl i => exact hmaxR i (inl_mem_disjSum.mp hv₀)
      | inr j => exact hmaxC j (inr_mem_disjSum.mp hv₀)
    omega
  rcases hv0d with h4 | h5
  · exact h A R C h01 hC4 hconn hnm IH hnb (Or.inr (hreg 4 h4))
  · have hR5 : ∀ i ∈ R, rdeg A C i = 5 := fun i hi => hreg 5 h5 (.inl i) (inl_mem_disjSum.mpr hi)
    have hC5 : ∀ j ∈ C, cdeg A R j = 5 := fun j hj => hreg 5 h5 (.inr j) (inr_mem_disjSum.mpr hj)
    -- a row
    obtain ⟨v, hv⟩ : R.Nonempty := by
      cases v₀ with
      | inl i => exact ⟨i, inl_mem_disjSum.mp hv₀⟩
      | inr j =>
        have : 0 < cdeg A R j := by rw [hC5 j (inr_mem_disjSum.mp hv₀)]; norm_num
        obtain ⟨i, hi⟩ := card_pos.mp this
        exact ⟨i, (mem_filter.mp hi).1⟩
    exact step_five_regular h01 hC4 IH hR5 hC5 hv

end RegReduce

/-- **Theorem A from the remaining steps**: P6 and P7 for bridgeless 𝒞₁ graphs without P4\*
configurations; Q0 (cubic) and the 4-regular Q5 for bridgeless 𝒞₂ graphs. -/
theorem theoremA_of_noCut_reg
    (hT : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1NoCutStep ι κ)
    (h2 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C2RegStep ι κ) : TheoremA :=
  theoremA_of_noCut_noBridge hT (fun ι κ _ _ => c2NoBridgeStep_of_reg (h2 ι κ))

end ABW
