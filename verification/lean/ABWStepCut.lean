import ABWStepBridge

/-!
# Milestone 7: P4\* in the induction

* **The edge form of the component count.** `edgeBdry X` is the set of edges of `H` with exactly
  one end in the part `X`. In a connected graph every proper part has a boundary edge
  (`edgeBdry_nonempty`); a single boundary edge is a bridge (`hasBridge_of_edgeBdry_card_one`).
  So in a connected bridgeless graph every component of a proper part `X` has at least two
  boundary edges, and these are boundary edges of `X`, distinct for distinct components:
  `2 · #components(X) ≤ |∂X|` (`two_mul_card_comps_le`).
* **The boundary of `R - V(U)`** in a P4\* configuration has at most `bnd U` edges
  (`card_edgeBdry_le_bnd`): each boundary edge is a cut edge of an unused endpoint or an edge from
  a used endpoint into `R - O_U`. With the component count this is the hypothesis of
  `Cut.Cfg.prod_le_mult`.
* **P4\*** (`step_p4star`): a connected bridgeless non-member of minimum degree `≥ 2` with a P4\*
  configuration (`HasP4`) has `pm(H) ≤ c* Ψ(H)`. The outside `R` is connected (it has at most
  three boundary edges); if it is a member, `p4star_outside_member`; otherwise the outside bounds
  are `b(R)` (`U = ∅`, `c*` when an endpoint drops to degree `≤ 2`) and `b′(R - V(U)) ≤ mult U`.
* `c1NoBridgeStep_of_noCut`: the bridgeless step from the step without P4\* configurations.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

section EdgeBdry

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- The edges of `H = (R, C)` with exactly one end in the part `(XR, XC)`. -/
def edgeBdry (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (XR : Finset ι) (XC : Finset κ) :
    Finset (ι × κ) :=
  (R ×ˢ C).filter fun e => A e.1 e.2 ≠ 0 ∧ (e.1 ∈ XR ↔ e.2 ∉ XC)

theorem mem_edgeBdry {XR : Finset ι} {XC : Finset κ} {e : ι × κ} :
    e ∈ edgeBdry A R C XR XC ↔
      e.1 ∈ R ∧ e.2 ∈ C ∧ A e.1 e.2 ≠ 0 ∧ (e.1 ∈ XR ↔ e.2 ∉ XC) := by
  unfold edgeBdry; rw [mem_filter, mem_product, and_assoc]

/-- **A proper part of a connected graph has a boundary edge.** -/
theorem edgeBdry_nonempty (hconn : IsConn A R C) {XR : Finset ι} {XC : Finset κ} (hXR : XR ⊆ R)
    (hXC : XC ⊆ C) {v : ι ⊕ κ} (hv : v ∈ vset XR XC) {w : ι ⊕ κ} (hw : w ∈ vset R C)
    (hw' : w ∉ vset XR XC) : (edgeBdry A R C XR XC).Nonempty := by
  have hvH : v ∈ vset R C := disjSum_mono hXR hXC hv
  rcases reach_exit hv (hconn.2 v hvH w hw) with ⟨hwX, _⟩ | ⟨x, hx, -, y, hy, hxy⟩
  · exact absurd hwX hw'
  · have hyH := hxy.mem.2
    cases x with
    | inl i =>
      cases y with
      | inl _ => exact (hxy : False).elim
      | inr j =>
        refine ⟨(i, j), mem_edgeBdry.mpr ⟨hxy.1, hxy.2.1, hxy.2.2, ?_⟩⟩
        have hi : i ∈ XR := inl_mem_disjSum.mp hx
        have hj : j ∉ XC := fun hj => hy (inr_mem_disjSum.mpr hj)
        exact ⟨fun _ => hj, fun _ => hi⟩
    | inr j =>
      cases y with
      | inr _ => exact (hxy : False).elim
      | inl i =>
        refine ⟨(i, j), mem_edgeBdry.mpr ⟨hxy.1, hxy.2.1, hxy.2.2, ?_⟩⟩
        have hj : j ∈ XC := inr_mem_disjSum.mp hx
        have hi : i ∉ XR := fun hi => hy (inl_mem_disjSum.mpr hi)
        exact ⟨fun h => absurd h hi, fun h => absurd hj h⟩

/-- **A single boundary edge is a bridge.** -/
theorem hasBridge_of_edgeBdry_card_one {XR : Finset ι} {XC : Finset κ} (hXR : XR ⊆ R)
    (hXC : XC ⊆ C) (h1 : (edgeBdry A R C XR XC).card = 1) : HasBridge A R C := by
  obtain ⟨⟨i, j⟩, he⟩ := card_eq_one.mp h1
  have hmem : (i, j) ∈ edgeBdry A R C XR XC := by rw [he]; exact mem_singleton_self _
  obtain ⟨hi, hj, hA, hiff⟩ := mem_edgeBdry.mp hmem
  have huniq : ∀ i' j', i' ∈ R → j' ∈ C → A i' j' ≠ 0 → (i' ∈ XR ↔ j' ∉ XC) →
      (i', j') = (i, j) := by
    intro i' j' hi' hj' hA' hiff'
    have : (i', j') ∈ edgeBdry A R C XR XC := mem_edgeBdry.mpr ⟨hi', hj', hA', hiff'⟩
    rw [he] at this; exact mem_singleton.mp this
  by_cases hiX : i ∈ XR
  · have hjX : j ∉ XC := hiff.mp hiX
    refine ⟨XR, R \ XR, XC, C \ XC, i, j, ⟨disjoint_sdiff, disjoint_sdiff,
      union_sdiff_of_subset hXR, union_sdiff_of_subset hXC, hiX, mem_sdiff.mpr ⟨hj, hjX⟩, hA,
      ?_, ?_⟩⟩
    · intro i' hi' j' hj' hne
      rw [mem_sdiff] at hj'
      refine Classical.byContradiction fun hA' => hne (huniq i' j' (hXR hi') hj'.1 hA' ?_)
      exact ⟨fun _ => hj'.2, fun _ => hi'⟩
    · intro i' hi' j' hj'
      rw [mem_sdiff] at hi'
      refine Classical.byContradiction fun hA' => ?_
      have := huniq i' j' hi'.1 (hXC hj') hA' ⟨fun h => absurd h hi'.2, fun h => absurd hj' h⟩
      rw [Prod.mk.injEq] at this
      exact hi'.2 (this.1 ▸ hiX)
  · have hjX : j ∈ XC := by
      by_contra hjX; exact hiX (hiff.mpr hjX)
    refine ⟨R \ XR, XR, C \ XC, XC, i, j, ⟨sdiff_disjoint, sdiff_disjoint,
      sdiff_union_of_subset hXR, sdiff_union_of_subset hXC, mem_sdiff.mpr ⟨hi, hiX⟩, hjX, hA,
      ?_, ?_⟩⟩
    · intro i' hi' j' hj' hne
      rw [mem_sdiff] at hi'
      refine Classical.byContradiction fun hA' => hne (huniq i' j' hi'.1 (hXC hj') hA' ?_)
      exact ⟨fun h => absurd h hi'.2, fun h => absurd hj' h⟩
    · intro i' hi' j' hj'
      rw [mem_sdiff] at hj'
      refine Classical.byContradiction fun hA' => ?_
      have := huniq i' j' (hXR hi') hj'.1 hA' ⟨fun _ => hj'.2, fun _ => hi'⟩
      rw [Prod.mk.injEq] at this
      exact hiX (this.1 ▸ hi')

/-- In a connected bridgeless graph, a proper part has at least two boundary edges. -/
theorem two_le_card_edgeBdry (hconn : IsConn A R C) (hnb : ¬ HasBridge A R C) {XR : Finset ι}
    {XC : Finset κ} (hXR : XR ⊆ R) (hXC : XC ⊆ C) {v : ι ⊕ κ} (hv : v ∈ vset XR XC)
    {w : ι ⊕ κ} (hw : w ∈ vset R C) (hw' : w ∉ vset XR XC) :
    2 ≤ (edgeBdry A R C XR XC).card := by
  have h1 := (edgeBdry_nonempty hconn hXR hXC hv hw hw').card_pos
  by_contra h2
  exact hnb (hasBridge_of_edgeBdry_card_one hXR hXC (by omega))

/-- An edge of `X` from a vertex of a component stays in the component. -/
theorem mem_compC_of_adj {XR : Finset ι} {XC : Finset κ} {v : ι ⊕ κ} {i : ι} {j : κ}
    (hi : i ∈ compR A XR XC v) (hj : j ∈ XC) (hA : A i j ≠ 0) : j ∈ compC A XR XC v := by
  have hi' := mem_compR.mp hi
  exact mem_compC.mpr ⟨hj, hi'.2.tail ⟨hi'.1, hj, hA⟩⟩

theorem mem_compR_of_adj {XR : Finset ι} {XC : Finset κ} {v : ι ⊕ κ} {i : ι} {j : κ}
    (hj : j ∈ compC A XR XC v) (hi : i ∈ XR) (hA : A i j ≠ 0) : i ∈ compR A XR XC v := by
  have hj' := mem_compC.mp hj
  exact mem_compR.mpr ⟨hi, hj'.2.tail ⟨hi, hj'.1, hA⟩⟩

/-- The boundary edges of a component of `X` are boundary edges of `X`. -/
theorem edgeBdry_comp_subset {XR : Finset ι} {XC : Finset κ} {Y : Finset ι × Finset κ}
    (hY : Y ∈ comps A XR XC) : edgeBdry A R C Y.1 Y.2 ⊆ edgeBdry A R C XR XC := by
  obtain ⟨v, -, rfl⟩ := mem_comps.mp hY
  intro e he
  obtain ⟨hi, hj, hA, hiff⟩ := mem_edgeBdry.mp he
  refine mem_edgeBdry.mpr ⟨hi, hj, hA, ?_⟩
  by_cases hiY : e.1 ∈ compR A XR XC v
  · have hjY : e.2 ∉ compC A XR XC v := hiff.mp hiY
    have hiX : e.1 ∈ XR := compR_subset v hiY
    have hjX : e.2 ∉ XC := fun hjX => hjY (mem_compC_of_adj hiY hjX hA)
    exact ⟨fun _ => hjX, fun _ => hiX⟩
  · have hjY : e.2 ∈ compC A XR XC v := by
      by_contra hjY; exact hiY (hiff.mpr hjY)
    have hjX : e.2 ∈ XC := compC_subset v hjY
    have hiX : e.1 ∉ XR := fun hiX => hiY (mem_compR_of_adj hjY hiX hA)
    exact ⟨fun h => absurd h hiX, fun h => absurd hjX h⟩

/-- Distinct components of `X` have disjoint boundaries. -/
theorem edgeBdry_comps_disjoint {XR : Finset ι} {XC : Finset κ} {Y Y' : Finset ι × Finset κ}
    (hY : Y ∈ comps A XR XC) (hY' : Y' ∈ comps A XR XC) (hne : Y ≠ Y') :
    Disjoint (edgeBdry A R C Y.1 Y.2) (edgeBdry A R C Y'.1 Y'.2) := by
  rw [disjoint_left]
  intro e he he'
  obtain ⟨d1, d2, -⟩ := comps_disjoint hY hY' hne
  have hX := edgeBdry_comp_subset (R := R) (C := C) hY he
  obtain ⟨-, -, -, hiffX⟩ := mem_edgeBdry.mp hX
  obtain ⟨-, -, -, hiff⟩ := mem_edgeBdry.mp he
  obtain ⟨-, -, -, hiff'⟩ := mem_edgeBdry.mp he'
  obtain ⟨hY1, hY2⟩ := comps_subset hY
  obtain ⟨hY1', hY2'⟩ := comps_subset hY'
  by_cases hiX : e.1 ∈ XR
  · have hjX : e.2 ∉ XC := hiffX.mp hiX
    have hiY : e.1 ∈ Y.1 := by by_contra h; exact hjX (hY2 (by by_contra h'; exact h (hiff.mpr h')))
    have hiY' : e.1 ∈ Y'.1 := by
      by_contra h; exact hjX (hY2' (by by_contra h'; exact h (hiff'.mpr h')))
    exact disjoint_left.mp d1 hiY hiY'
  · have hjX : e.2 ∈ XC := by by_contra h; exact hiX (hiffX.mpr h)
    have hjY : e.2 ∈ Y.2 := by by_contra h; exact hiX (hY1 (hiff.mpr h))
    have hjY' : e.2 ∈ Y'.2 := by by_contra h; exact hiX (hY1' (hiff'.mpr h))
    exact disjoint_left.mp d2 hjY hjY'

/-- **The edge form of the component count.** In a connected bridgeless graph, a part `X` that
misses a vertex has `2 · #components(X) ≤ |∂X|`. -/
theorem two_mul_card_comps_le (hconn : IsConn A R C) (hnb : ¬ HasBridge A R C) {XR : Finset ι}
    {XC : Finset κ} (hXR : XR ⊆ R) (hXC : XC ⊆ C) {w : ι ⊕ κ} (hw : w ∈ vset R C)
    (hw' : w ∉ vset XR XC) :
    2 * (comps A XR XC).card ≤ (edgeBdry A R C XR XC).card := by
  have hsub : (comps A XR XC).biUnion (fun Y => edgeBdry A R C Y.1 Y.2) ⊆
      edgeBdry A R C XR XC := biUnion_subset.mpr fun Y hY => edgeBdry_comp_subset hY
  have hcard := card_le_card hsub
  rw [card_biUnion fun Y hY Y' hY' hne => edgeBdry_comps_disjoint hY hY' hne] at hcard
  refine le_trans ?_ hcard
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun Y hY => ?_
  obtain ⟨hY1, hY2⟩ := comps_subset hY
  obtain ⟨v, hv, rfl⟩ := mem_comps.mp hY
  exact two_le_card_edgeBdry hconn hnb (hY1.trans hXR) (hY2.trans hXC)
    (mem_comp_of_reach hv (GReach.rfl' v)) hw
    (fun h => hw' (disjSum_mono hY1 hY2 h))

end EdgeBdry

/-! ### The boundary of `R - V(U)` in a P4\* configuration -/

section P4Bdry

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ}

open Cut

/-- The boundary edges counted by `bndPart` at a row endpoint: its edges into `R - O_U` if it is
used, its cut edges if not. -/
def bdryR (A : ι → κ → ℕ) (CS CT : Finset κ) (U : Finset (ι × κ)) (i : ι) : Finset (ι × κ) :=
  if i ∈ U.image Prod.fst then ((CT \ U.image Prod.snd).filter fun j => A i j ≠ 0).image (i, ·)
  else (CS.filter fun j => A i j ≠ 0).image (i, ·)

/-- The boundary edges counted by `bndPart` at a column endpoint. -/
def bdryC (A : ι → κ → ℕ) (RS RT : Finset ι) (U : Finset (ι × κ)) (j : κ) : Finset (ι × κ) :=
  if j ∈ U.image Prod.snd then ((RT \ U.image Prod.fst).filter fun i => A i j ≠ 0).image (·, j)
  else (RS.filter fun i => A i j ≠ 0).image (·, j)

theorem card_image_pair_left {α β : Type*} [DecidableEq α] [DecidableEq β] (a : α)
    (s : Finset β) : (s.image (a, ·)).card = s.card :=
  card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2

theorem card_image_pair_right {α β : Type*} [DecidableEq α] [DecidableEq β] (b : β)
    (s : Finset α) : (s.image (·, b)).card = s.card :=
  card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1

variable {RS RT OR : Finset ι} {CS CT OC : Finset κ}

/-- The used rows of `R` are row endpoints. -/
theorem used_row_mem_OR (hR : Disjoint RS RT) {U : Finset (ι × κ)}
    (hU : U ∈ (realCfg A RS RT CS CT OR OC).matchings) {i : ι} (hiT : i ∈ RT)
    (hiU : i ∈ U.image Prod.fst) : i ∈ OR := by
  obtain ⟨e, he, rfl⟩ := mem_image.mp hiU
  have := mem_powerset.mp (mem_filter.mp hU).1 he
  simp only [Cfg.edges, realCfg, mem_filter, cutPairs, mem_union, mem_product] at this
  rcases this.1 with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact absurd hiT (disjoint_left.mp hR h1)
  · exact h1

/-- The used columns of `R` are column endpoints. -/
theorem used_col_mem_OC (hC : Disjoint CS CT) {U : Finset (ι × κ)}
    (hU : U ∈ (realCfg A RS RT CS CT OR OC).matchings) {j : κ} (hjT : j ∈ CT)
    (hjU : j ∈ U.image Prod.snd) : j ∈ OC := by
  obtain ⟨e, he, rfl⟩ := mem_image.mp hjU
  have := mem_powerset.mp (mem_filter.mp hU).1 he
  simp only [Cfg.edges, realCfg, mem_filter, cutPairs, mem_union, mem_product] at this
  rcases this.1 with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact h2
  · exact absurd hjT (disjoint_left.mp hC h2)

theorem card_bdryR (hC : Disjoint CS CT) (hOC : OC ⊆ CT) {U : Finset (ι × κ)}
    (hU : U ∈ (realCfg A RS RT CS CT OR OC).matchings) (i : ι) :
    (bdryR A CS CT U i).card = bndPart (Cfg.usedR U i)
      (rdeg A (CS ∪ CT) i) ((realCfg A RS RT CS CT OR OC).cR i)
      ((realCfg A RS RT CS CT OR OC).auR U i) := by
  unfold bdryR bndPart
  simp only [Cfg.usedR, Cfg.cR, Cfg.auR, realCfg, decide_eq_true_eq]
  split_ifs with hi
  · rw [card_image_pair_left, rdeg_union_disj A hC]
    -- `CT` splits into `CT \ U_C` and the used column endpoints
    have hsplit : (CT.filter fun j => A i j ≠ 0) = ((CT \ U.image Prod.snd).filter fun j => A i j ≠ 0) ∪
        (OC.filter fun j => j ∈ U.image Prod.snd ∧ A i j ≠ 0) := by
      ext j
      simp only [mem_filter, mem_union, mem_sdiff]
      constructor
      · rintro ⟨hj, hA⟩
        by_cases hjU : j ∈ U.image Prod.snd
        · exact Or.inr ⟨used_col_mem_OC hC hU hj hjU, hjU, hA⟩
        · exact Or.inl ⟨⟨hj, hjU⟩, hA⟩
      · rintro (⟨⟨hj, _⟩, hA⟩ | ⟨hj, _, hA⟩)
        · exact ⟨hj, hA⟩
        · exact ⟨hOC hj, hA⟩
    have hdisj : Disjoint ((CT \ U.image Prod.snd).filter fun j => A i j ≠ 0)
        (OC.filter fun j => j ∈ U.image Prod.snd ∧ A i j ≠ 0) := by
      rw [disjoint_left]
      intro j hj hj'
      exact (mem_sdiff.mp (mem_filter.mp hj).1).2 (mem_filter.mp hj').2.1
    have := congrArg Finset.card hsplit
    rw [card_union_of_disjoint hdisj] at this
    unfold rdeg
    omega
  · rw [card_image_pair_left]

theorem card_bdryC (hR : Disjoint RS RT) (hOR : OR ⊆ RT) {U : Finset (ι × κ)}
    (hU : U ∈ (realCfg A RS RT CS CT OR OC).matchings) (j : κ) :
    (bdryC A RS RT U j).card = bndPart (Cfg.usedC U j)
      (cdeg A (RS ∪ RT) j) ((realCfg A RS RT CS CT OR OC).cC j)
      ((realCfg A RS RT CS CT OR OC).auC U j) := by
  unfold bdryC bndPart
  simp only [Cfg.usedC, Cfg.cC, Cfg.auC, realCfg, decide_eq_true_eq]
  split_ifs with hj
  · rw [card_image_pair_right,
      show cdeg A (RS ∪ RT) j = cdeg A RS j + cdeg A RT j from
        rdeg_union_disj (fun j i => A i j) hR j]
    have hsplit : (RT.filter fun i => A i j ≠ 0) = ((RT \ U.image Prod.fst).filter fun i => A i j ≠ 0) ∪
        (OR.filter fun i => i ∈ U.image Prod.fst ∧ A i j ≠ 0) := by
      ext i
      simp only [mem_filter, mem_union, mem_sdiff]
      constructor
      · rintro ⟨hi, hA⟩
        by_cases hiU : i ∈ U.image Prod.fst
        · exact Or.inr ⟨used_row_mem_OR hR hU hi hiU, hiU, hA⟩
        · exact Or.inl ⟨⟨hi, hiU⟩, hA⟩
      · rintro (⟨⟨hi, _⟩, hA⟩ | ⟨hi, _, hA⟩)
        · exact ⟨hi, hA⟩
        · exact ⟨hOR hi, hA⟩
    have hdisj : Disjoint ((RT \ U.image Prod.fst).filter fun i => A i j ≠ 0)
        (OR.filter fun i => i ∈ U.image Prod.fst ∧ A i j ≠ 0) := by
      rw [disjoint_left]
      intro i hi hi'
      exact (mem_sdiff.mp (mem_filter.mp hi).1).2 (mem_filter.mp hi').2.1
    have := congrArg Finset.card hsplit
    rw [card_union_of_disjoint hdisj] at this
    unfold cdeg
    omega
  · rw [card_image_pair_right]

/-- **The boundary of `R - V(U)` has at most `bnd U` edges.** -/
theorem card_edgeBdry_le_bnd (hR : Disjoint RS RT) (hC : Disjoint CS CT) (hOR : OR ⊆ RT)
    (hOC : OC ⊆ CT) (hORe : ∀ i ∈ RT, i ∈ OR ↔ ∃ z ∈ CS, A i z ≠ 0)
    (hOCe : ∀ j ∈ CT, j ∈ OC ↔ ∃ z ∈ RS, A z j ≠ 0) {U : Finset (ι × κ)}
    (hU : U ∈ (realCfg A RS RT CS CT OR OC).matchings) :
    (edgeBdry A (RS ∪ RT) (CS ∪ CT) (RT \ U.image Prod.fst) (CT \ U.image Prod.snd)).card ≤
      (realCfg A RS RT CS CT OR OC).bnd U := by
  have hsub : edgeBdry A (RS ∪ RT) (CS ∪ CT) (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) ⊆
      OR.biUnion (bdryR A CS CT U) ∪ OC.biUnion (bdryC A RS RT U) := by
    rintro ⟨i, j⟩ he
    obtain ⟨hi, hj, hA, hiff⟩ := mem_edgeBdry.mp he
    simp only at hi hj hA hiff
    by_cases hiX : i ∈ RT \ U.image Prod.fst
    · have hjX : j ∉ CT \ U.image Prod.snd := hiff.mp hiX
      rw [mem_sdiff] at hiX
      by_cases hjT : j ∈ CT
      · have hjU : j ∈ U.image Prod.snd := by
          by_contra h; exact hjX (mem_sdiff.mpr ⟨hjT, h⟩)
        refine mem_union_right _ (mem_biUnion.mpr ⟨j, used_col_mem_OC hC hU hjT hjU, ?_⟩)
        rw [bdryC, if_pos hjU]
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_sdiff.mpr hiX, hA⟩, rfl⟩
      · have hjS : j ∈ CS := by
          rcases mem_union.mp hj with h | h
          · exact h
          · exact absurd h hjT
        have hiO : i ∈ OR := (hORe i hiX.1).mpr ⟨j, hjS, hA⟩
        refine mem_union_left _ (mem_biUnion.mpr ⟨i, hiO, ?_⟩)
        rw [bdryR, if_neg hiX.2]
        exact mem_image.mpr ⟨j, mem_filter.mpr ⟨hjS, hA⟩, rfl⟩
    · have hjX : j ∈ CT \ U.image Prod.snd := by
        by_contra h; exact hiX (hiff.mpr h)
      rw [mem_sdiff] at hjX
      by_cases hiT : i ∈ RT
      · have hiU : i ∈ U.image Prod.fst := by
          by_contra h; exact hiX (mem_sdiff.mpr ⟨hiT, h⟩)
        refine mem_union_left _ (mem_biUnion.mpr ⟨i, used_row_mem_OR hR hU hiT hiU, ?_⟩)
        rw [bdryR, if_pos hiU]
        exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_sdiff.mpr hjX, hA⟩, rfl⟩
      · have hiS : i ∈ RS := by
          rcases mem_union.mp hi with h | h
          · exact h
          · exact absurd h hiT
        have hjO : j ∈ OC := (hOCe j hjX.1).mpr ⟨i, hiS, hA⟩
        refine mem_union_right _ (mem_biUnion.mpr ⟨j, hjO, ?_⟩)
        rw [bdryC, if_neg hjX.2]
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hiS, hA⟩, rfl⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  unfold Cfg.bnd
  refine add_le_add ((card_biUnion_le).trans (le_of_eq ?_)) ((card_biUnion_le).trans (le_of_eq ?_))
  · exact sum_congr rfl fun i _ => card_bdryR hC hOC hU i
  · exact sum_congr rfl fun j _ => card_bdryC hR hOR hU j

/-- The boundary of the whole outside `R` consists of cut edges. -/
theorem edgeBdry_out_subset (hR : Disjoint RS RT) (hC : Disjoint CS CT)
    (hORe : ∀ i ∈ RT, i ∈ OR ↔ ∃ z ∈ CS, A i z ≠ 0)
    (hOCe : ∀ j ∈ CT, j ∈ OC ↔ ∃ z ∈ RS, A z j ≠ 0) :
    edgeBdry A (RS ∪ RT) (CS ∪ CT) RT CT ⊆ (realCfg A RS RT CS CT OR OC).edges := by
  rintro ⟨i, j⟩ he
  obtain ⟨hi, hj, hA, hiff⟩ := mem_edgeBdry.mp he
  simp only at hi hj hA hiff
  simp only [Cfg.edges, realCfg, mem_filter, cutPairs, mem_union, mem_product]
  refine ⟨?_, hA⟩
  by_cases hiT : i ∈ RT
  · have hjT : j ∉ CT := hiff.mp hiT
    have hjS : j ∈ CS := by
      rcases mem_union.mp hj with h | h
      · exact h
      · exact absurd h hjT
    exact Or.inr ⟨(hORe i hiT).mpr ⟨j, hjS, hA⟩, hjS⟩
  · have hjT : j ∈ CT := by by_contra h; exact hiT (hiff.mpr h)
    have hiS : i ∈ RS := by
      rcases mem_union.mp hi with h | h
      · exact h
      · exact absurd h hiT
    exact Or.inl ⟨hiS, (hOCe j hjT).mpr ⟨i, hiS, hA⟩⟩

end P4Bdry

/-! ### P4\* configurations and the rule -/

section P4Step

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- **A P4\* configuration** of `H = (R, C)`: the side `Z = (RS, CS)` is the admitted member `G`
(all but `K₂`, `M₈`) in the orientation `tr`, enumerated by `zr`, `zc`; it is cut off by 2 or 3
edges whose outside endpoints `OR`, `OC` have degree `≥ 3`, at most three of them for `C₆` and
two otherwise (`P4Config`). -/
structure P4Star (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (RS RT OR : Finset ι)
    (CS CT OC : Finset κ) {n : ℕ} (zr : Fin n ↪ ι) (zc : Fin n ↪ κ)
    (G : Matrix (Fin n) (Fin n) ℕ) (tr : Bool) : Prop where
  cfg : CutGadget.P4Config A RS RT OR CS CT OC zr zc
  hRU : RS ∪ RT = R
  hCU : CS ∪ CT = C
  hG : G ∈ PairJoin.pjZOfSize n
  hZ : ∀ x y, A (zr x) (zc y) = if tr then G y x else G x y
  hnb : OR.card + OC.card ≤ PairJoin.pjNblk n

/-- `H` has a P4\* configuration. -/
def HasP4 (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : Prop :=
  ∃ (RS RT OR : Finset ι) (CS CT OC : Finset κ) (n : ℕ) (zr : Fin n ↪ ι) (zc : Fin n ↪ κ)
    (G : Matrix (Fin n) (Fin n) ℕ) (tr : Bool), P4Star A R C RS RT OR CS CT OC zr zc G tr

theorem pjZOfSize_pos {n : ℕ} {G : Matrix (Fin n) (Fin n) ℕ} (hG : G ∈ PairJoin.pjZOfSize n) :
    0 < n := by
  rcases n with _ | n
  · simp [PairJoin.pjZOfSize] at hG
  · omega

variable {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}

open Cut CutGadget in
/-- **Rule P4\* in the induction.** A connected bridgeless non-member `H` of minimum degree `≥ 2`
with a P4\* configuration satisfies `pm(H) ≤ c* Ψ(H)`. -/
theorem step_p4star (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C) (hconn : IsConn A R C)
    (hnm : ¬ IsMemberPart A R C) (IH : IHBelow ι κ (gsize A R C))
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (hnbr : ¬ HasBridge A R C)
    {RS RT OR : Finset ι} {CS CT OC : Finset κ} {n : ℕ} {zr : Fin n ↪ ι} {zc : Fin n ↪ κ}
    {G : Matrix (Fin n) (Fin n) ℕ} {tr : Bool} (hp : P4Star A R C RS RT OR CS CT OC zr zc G tr) :
    IHBound A R C cStar := by
  obtain ⟨h, hRU, hCU, hG, hZ, hnb⟩ := hp
  subst hRU hCU
  have hr2 : ∀ i ∈ RS ∪ RT, 2 ≤ rdeg A (CS ∪ CT) i := fun i hi =>
    hmin (.inl i) (inl_mem_disjSum.mpr hi)
  have hc2 : ∀ j ∈ CS ∪ CT, 2 ≤ cdeg A (RS ∪ RT) j := fun j hj =>
    hmin (.inr j) (inr_mem_disjSum.mpr hj)
  -- the outside is a member: the pair-join closure
  by_cases hmR : IsMemberPart A RT CT
  · rcases PairJoin.p4star_outside_member h hG tr hZ hnb hmR hr2 hc2 with h' | h'
    · exact h'
    · exact absurd h' hnm
  have hn := pjZOfSize_pos hG
  have hz0 : zr ⟨0, hn⟩ ∈ RS := h.hzr ▸ mem_map_of_mem zr (mem_univ _)
  have hz0T : zr ⟨0, hn⟩ ∉ RT := disjoint_left.mp h.hR hz0
  have hwH : (.inl (zr ⟨0, hn⟩) : ι ⊕ κ) ∈ vset (RS ∪ RT) (CS ∪ CT) :=
    inl_mem_disjSum.mpr (mem_union_left _ hz0)
  set c := realCfg A RS RT CS CT OR OC with hc
  -- the outside pieces satisfy the induction hypothesis with `b′`
  set B : Finset (ι × κ) → ℝ := fun U =>
    bPrime A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) with hBd
  have hXR : ∀ U : Finset (ι × κ), RT \ U.image Prod.fst ⊆ RS ∪ RT :=
    fun U => sdiff_subset.trans subset_union_right
  have hXC : ∀ U : Finset (ι × κ), CT \ U.image Prod.snd ⊆ CS ∪ CT :=
    fun U => sdiff_subset.trans subset_union_right
  have hIH : ∀ U ∈ c.matchings,
      IHBound A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) (B U) := by
    intro U _
    refine IH A _ _ (gsize_lt (hXR U) (hXC U) (Or.inl fun e => ?_)) (h01.mono (hXR U) (hXC U))
      (hC4.mono (hXR U) (hXC U))
    have : zr ⟨0, hn⟩ ∈ RT \ U.image Prod.fst := by rw [e]; exact mem_union_left _ hz0
    exact hz0T (mem_sdiff.mp this).1
  have hw' : ∀ U : Finset (ι × κ), (.inl (zr ⟨0, hn⟩) : ι ⊕ κ) ∉
      vset (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) := fun U hh =>
    hz0T (mem_sdiff.mp (inl_mem_disjSum.mp hh)).1
  have hB : ∀ U ∈ c.matchings, B U ≤ c.mult U := by
    intro U hU
    by_cases hU0 : U = ∅
    · -- `U = ∅`: the outside `R` is connected, with its class bound
      subst hU0
      have hBe : B ∅ = bPrime A RT CT := by simp [hBd]
      rw [hBe]
      have hcount := two_mul_card_comps_le hconn hnbr (A := A) subset_union_right
        subset_union_right hwH (by simpa using hw' ∅)
      have hbd : (edgeBdry A (RS ∪ RT) (CS ∪ CT) RT CT).card ≤ c.edges.card :=
        card_le_card (edgeBdry_out_subset (OR := OR) (OC := OC) h.hR h.hC h.hORe h.hOCe)
      have hk : c.edges.card = 2 ∨ c.edges.card = 3 := h.hk
      have hc1 : (comps A RT CT).card ≤ 1 := by
        rcases hk with hk | hk <;> omega
      -- `R` is nonempty: it contains an endpoint
      have hne : (vset RT CT).Nonempty := by
        have : c.edges.Nonempty := card_pos.mp (by rcases hk with hk | hk <;> omega)
        obtain ⟨e, he⟩ := this
        simp only [hc, Cfg.edges, realCfg, mem_filter, cutPairs, mem_union, mem_product] at he
        rcases he.1 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact ⟨.inr e.2, inr_mem_disjSum.mpr (h.hOC h2)⟩
        · exact ⟨.inl e.1, inl_mem_disjSum.mpr (h.hOR h1)⟩
      have hRc := isConn_of_card_comps_le_one (A := A) hne hc1
      rw [bPrime_of_isConn hRc, bComp_of_not_member hmR]
      unfold Cfg.mult
      rw [if_pos rfl]
      split_ifs with hlow
      · -- an endpoint drops to degree `≤ 2`: `R` is in `𝒞₁`
        have hRlow : HasLow A RT CT := by
          rcases hlow with ⟨i, hi, hd⟩ | ⟨j, hj, hd⟩
          · refine Or.inl ⟨i, h.hOR hi, ?_⟩
            have e := rdeg_union_disj A h.hC i
            simp only [hc, realCfg, Cfg.cR] at hd
            unfold rdeg at e hd ⊢
            omega
          · refine Or.inr ⟨j, h.hOC hj, ?_⟩
            have e : cdeg A (RS ∪ RT) j = cdeg A RS j + cdeg A RT j :=
              rdeg_union_disj (fun j i => A i j) h.hR j
            simp only [hc, realCfg, Cfg.cC] at hd
            unfold cdeg at e hd ⊢
            omega
        unfold classBound; rw [if_pos hRlow]
      · exact classBound_le_one
    · -- `U ≠ ∅`: every component has two boundary edges
      have hcount := two_mul_card_comps_le hconn hnbr (A := A) (hXR U) (hXC U) hwH (hw' U)
      have hbnd := card_edgeBdry_le_bnd h.hR h.hC h.hOR h.hOC h.hORe h.hOCe hU
      exact c.prod_le_mult hU0 _ _ (fun Y _ => bComp_nonneg)
        (fun Y hY => bComp_le_hE (h01.mono ((comps_subset hY).1.trans (hXR U))
          ((comps_subset hY).2.trans (hXC U)))) (hcount.trans hbnd)
  -- the gadget checks
  have hcs : (0 : ℝ) < cStar := cStar_pos
  rcases Nat.lt_or_ge n 9 with hn9 | hn9
  · interval_cases n <;> simp only [PairJoin.pjZOfSize, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hG
    · subst hG
      exact (p4star_C6 h tr hZ (by simpa [PairJoin.pjNblk] using hnb) B hB hIH).mono
        (mul_le_of_le_one_left hcs.le (by norm_num))
    · rcases hG with rfl | rfl
      · exact (p4star_theta h tr hZ (by simpa [PairJoin.pjNblk] using hnb) B hB hIH).mono
          (mul_le_of_le_one_left hcs.le (by norm_num))
      · exact (p4star_others (by simp [p4OthersOfSize]) h tr hZ
          (by simpa [PairJoin.pjNblk] using hnb) B hB hIH).mono
          (mul_le_of_le_one_left hcs.le (by norm_num))
    all_goals
      exact (p4star_others (by simp [p4OthersOfSize, hG]) h tr hZ
        (by simpa [PairJoin.pjNblk] using hnb) B hB hIH).mono
        (mul_le_of_le_one_left hcs.le (by norm_num))
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    simp [PairJoin.pjZOfSize] at hG

end P4Step

/-! ### The remaining step without P4\* configurations -/

/-- **The 𝒞₁ step left after P3 and P4\***: rules P6 and P7 for a connected non-member of minimum
degree `≥ 2` without bridges and without P4\* configurations (in either orientation), with a
thread with distinct ends. -/
def C1NoCutStep (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → C4FreeOn A R C →
    IsConn A R C → ¬ IsMemberPart A R C → IHBelow ι κ (gsize A R C) →
    (∀ v ∈ vset R C, 2 ≤ vdeg A R C v) → ¬ HasBridge A R C → ¬ HasP4 A R C →
    ¬ HasP4 (fun j i => A i j) C R →
    (C1Thr A R C ∨ C1Thr (fun j i => A i j) C R) → IHBound A R C cStar

section Reduce

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

theorem hmin_transpose {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) :
    ∀ v ∈ vset C R, 2 ≤ vdeg (fun j i => A i j) C R v := by
  intro v hv
  cases v with
  | inl j => exact hmin (.inr j) (inr_mem_disjSum.mpr (inl_mem_disjSum.mp hv))
  | inr i => exact hmin (.inl i) (inl_mem_disjSum.mpr (inr_mem_disjSum.mp hv))

/-- **P4\* reduces the bridgeless step to the step without P4\* configurations.** -/
theorem c1NoBridgeStep_of_noCut (h : C1NoCutStep ι κ) : C1NoBridgeStep ι κ := by
  intro A R C h01 hC4 hconn hnm IH hmin hnb hth
  by_cases hp : HasP4 A R C
  · obtain ⟨RS, RT, OR, CS, CT, OC, n, zr, zc, G, tr, hp⟩ := hp
    exact step_p4star h01 hC4 hconn hnm IH hmin hnb hp
  by_cases hpT : HasP4 (fun j i => A i j) C R
  · obtain ⟨RS, RT, OR, CS, CT, OC, n, zr, zc, G, tr, hp⟩ := hpT
    exact IHBound_transpose.1 (step_p4star h01.transpose hC4.transpose hconn.transpose
      (fun h' => hnm (isMemberPart_transpose.1 h'))
      (by rw [gsize_transpose]; exact IH.transpose) (hmin_transpose hmin)
      (fun h' => hnb (hasBridge_transpose.1 h')) hp)
  exact h A R C h01 hC4 hconn hnm IH hmin hnb hp hpT hth

end Reduce

/-- **Theorem A from the 𝒞₁ step without bridges and P4\* configurations, and the 𝒞₂ step.** -/
theorem theoremA_of_noCut
    (hT : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1NoCutStep ι κ)
    (h2 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C2Step ι κ) : TheoremA :=
  theoremA_of_noBridge (fun ι κ _ _ => c1NoBridgeStep_of_noCut (hT ι κ)) h2

end ABW
