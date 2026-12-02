import ABWStepRes

/-!
# Milestone 7: T2 with a member component in an inner grandchild

The T2 configuration: an even thread `p₀ - x₁ - y - q` (`x₁ = rs 0`, `y = cs 1`, `p₀ = cs 0`,
`q = rs 1`), ends of degree 3 not adjacent, outer neighbours `u₀, u₁` of `p₀` and `w₀, w₁` of `q`
all of degree `≥ 4`. The inner expansion of `X₁ = H - x₁ - y` at `p₀` has the grandchildren
`G_u = H - x₁ - y - p₀ - u` (`u ∈ {u₀, u₁}`, `u'` the other one). In a 2-connected bridgeless
graph without P4\* configurations:

* every component of `G_u` contains `q` or `u'` (`t2_comp_mem`; otherwise `u` is a cut vertex);
* the two grandchildren are not both disconnected (`t2_not_both_split`): the component of `q` in
  `G_{u₀}` would either meet `u₀` (and then `q` reaches `u₀` in `G_{u₁}`), or be attached to the
  rest only by the edge `q y`, a bridge;
* in a disconnected `G_u`, the component of `u'` is attached by the edge `u' p₀` and at most two
  edges at `u`: if it is a member, it is `M₈` (`h ≤ 0.90465`): P4\* excludes the admitted members
  (`memberPart_two_ends`) and `K₂` would make `u'` a vertex of degree 2. So `b′(G_u) ≤ hE`;
* a connected member grandchild is the frame `t12_closure_real`; a connected non-member has
  `b′ = c*` (`q` has degree 2 in it).

So one grandchild is bounded by its class bound `c*` and the other by `hE`, and `t2_rule_exc`
closes: `c1T2Res : C1T2Res ι κ`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

section TwoEnds

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- **A member part attached only through a column `p` and a row `q`** (both of degree `≥ 3`,
each adjacent to it) in a graph without P4\* configurations is `K₂`, or has four attachment edges
and `h ≤ 1`, or is `M₈` (`h ≤ 0.90465`) with its leaf as a low outer neighbour. -/
theorem memberPart_two_ends (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (hnp : ¬ HasP4 A R C)
    {ZR : Finset ι} {ZC : Finset κ} (hZR : ZR ⊆ R) (hZC : ZC ⊆ C) (hm : IsMemberPart A ZR ZC)
    {p : κ} {q : ι} (hp : p ∈ C) (hq : q ∈ R) (hpZ : p ∉ ZC) (hqZ : q ∉ ZR)
    (hR : ∀ z ∈ ZR, ∀ j ∈ C, A z j ≠ 0 → j ∈ ZC ∨ j = p)
    (hC : ∀ z ∈ ZC, ∀ i ∈ R, A i z ≠ 0 → i ∈ ZR ∨ i = q)
    (hdp : 3 ≤ cdeg A R p) (hdq : 3 ≤ rdeg A C q)
    (hα1 : 1 ≤ (ZR.filter fun i => A i p ≠ 0).card)
    (hβ1 : 1 ≤ (ZC.filter fun j => A q j ≠ 0).card) :
    (ZR.card = 1 ∧ ZC.card = 1) ∨
      (4 ≤ (ZR.filter fun i => A i p ≠ 0).card + (ZC.filter fun j => A q j ≠ 0).card ∧
        bComp A ZR ZC ≤ 1) ∨
      (bComp A ZR ZC ≤ 0.90465 ∧
        ((∃ i ∈ ZR, A i p ≠ 0 ∧ rdeg A C i ≤ 3) ∨ (∃ j ∈ ZC, A q j ≠ 0 ∧ cdeg A R j ≤ 3))) := by
  have hcap := memberPart_attach_le_two hZR hZC hC4 hm
  have hα2 := hcap.1 p hp hpZ
  have hβ2 := hcap.2 q hq hqZ
  by_cases h4 : 4 ≤ (ZR.filter fun i => A i p ≠ 0).card + (ZC.filter fun j => A q j ≠ 0).card
  · refine Or.inr (Or.inl ⟨h4, bComp_le_of_IHBound hm ?_⟩)
    exact split_part_le_one hZR hZC hC4 hm hp hpZ (by omega) hq hqZ (by omega)
  have hk := edgeBdry_card_two_ends (A := A) hZR hZC hp hq hpZ hqZ hR hC
  rcases memberPart_trichotomy h01 hC4 hZR hZC hm (by omega)
      (fun i hi hiY ⟨z, hz, hA⟩ => by
        rcases hC z hz i hi hA with h' | h'
        · exact absurd h' hiY
        · rw [h']; exact hdq)
      (fun j hj hjY ⟨z, hz, hA⟩ => by
        rcases hR z hz j hj hA with h' | h'
        · exact absurd h' hjY
        · rw [h']; exact hdp)
      (by
        have h1 : ((R \ ZR).filter (fun i => ∃ z ∈ ZC, A i z ≠ 0)).card ≤ 1 := by
          refine card_le_one.mpr fun a ha' b hb' => ?_
          obtain ⟨ha1, z, hz, hA⟩ := mem_filter.mp ha'
          obtain ⟨hb1, z', hz', hB⟩ := mem_filter.mp hb'
          rcases hC z hz a (mem_sdiff.mp ha1).1 hA with e | e
          · exact absurd e (mem_sdiff.mp ha1).2
          rcases hC z' hz' b (mem_sdiff.mp hb1).1 hB with e' | e'
          · exact absurd e' (mem_sdiff.mp hb1).2
          rw [e, e']
        have h2 : ((C \ ZC).filter (fun j => ∃ z ∈ ZR, A z j ≠ 0)).card ≤ 1 := by
          refine card_le_one.mpr fun a ha' b hb' => ?_
          obtain ⟨ha1, z, hz, hA⟩ := mem_filter.mp ha'
          obtain ⟨hb1, z', hz', hB⟩ := mem_filter.mp hb'
          rcases hR z hz a (mem_sdiff.mp ha1).1 hA with e | e
          · exact absurd e (mem_sdiff.mp ha1).2
          rcases hR z' hz' b (mem_sdiff.mp hb1).1 hB with e' | e'
          · exact absurd e' (mem_sdiff.mp hb1).2
          rw [e, e']
        omega) with hP | hK | ⟨eR, eC, tr, hX⟩
  · exact absurd hP hnp
  · exact Or.inl hK
  · right; right
    have hmat : (Matrix.of fun k l => A (eR k) (eC l)) = if tr then E05.transpose else E05 := by
      ext k l; rw [Matrix.of_apply, hX]; split_ifs <;> rfl
    refine ⟨?_, ?_⟩
    · rw [bComp_of_member hm, bComp_member_eq eR eC (h01.mono hZR hZC), hmat]
      split_ifs
      · rw [hRatio_transpose]; exact hRatio_E05_le
      · exact hRatio_E05_le
    · cases tr with
      | false =>
        right
        set j₀ : κ := (eC 2 : κ)
        have hj₀ : j₀ ∈ ZC := (eC 2).2
        have hZdeg : (ZR.filter fun i => A i j₀ ≠ 0).card = 1 := by
          rw [← card_filter_enum eR (fun i => A i j₀ ≠ 0)]
          simp only [j₀, hX, if_false]
          decide
        have hsub : R.filter (fun i => A i j₀ ≠ 0) ⊆ insert q (ZR.filter fun i => A i j₀ ≠ 0) := by
          intro i hi
          obtain ⟨hiR, hA⟩ := mem_filter.mp hi
          rcases hC j₀ hj₀ i hiR hA with h' | h'
          · exact mem_insert_of_mem (mem_filter.mpr ⟨h', hA⟩)
          · rw [h']; exact mem_insert_self _ _
        have hd2 : 2 ≤ cdeg A R j₀ := hmin (.inr j₀) (inr_mem_disjSum.mpr (hZC hj₀))
        have hle := (card_le_card hsub).trans (card_insert_le _ _)
        refine ⟨j₀, hj₀, fun hA0 => ?_, by unfold cdeg; omega⟩
        have hsub' : R.filter (fun i => A i j₀ ≠ 0) ⊆ ZR.filter fun i => A i j₀ ≠ 0 := by
          intro i hi
          obtain ⟨hiR, hA⟩ := mem_filter.mp hi
          rcases hC j₀ hj₀ i hiR hA with h' | h'
          · exact mem_filter.mpr ⟨h', hA⟩
          · exact absurd (h' ▸ hA) (by simpa using hA0)
        have := card_le_card hsub'
        unfold cdeg at hd2; omega
      | true =>
        left
        set i₀ : ι := (eR 2 : ι)
        have hi₀ : i₀ ∈ ZR := (eR 2).2
        have hZdeg : (ZC.filter fun j => A i₀ j ≠ 0).card = 1 := by
          rw [← card_filter_enum eC (fun j => A i₀ j ≠ 0)]
          simp only [i₀, hX, if_true]
          decide
        have hsub : C.filter (fun j => A i₀ j ≠ 0) ⊆ insert p (ZC.filter fun j => A i₀ j ≠ 0) := by
          intro j hj
          obtain ⟨hjC, hA⟩ := mem_filter.mp hj
          rcases hR i₀ hi₀ j hjC hA with h' | h'
          · exact mem_insert_of_mem (mem_filter.mpr ⟨h', hA⟩)
          · rw [h']; exact mem_insert_self _ _
        have hd2 : 2 ≤ rdeg A C i₀ := hmin (.inl i₀) (inl_mem_disjSum.mpr (hZR hi₀))
        have hle := (card_le_card hsub).trans (card_insert_le _ _)
        refine ⟨i₀, hi₀, fun hA0 => ?_, by unfold rdeg; omega⟩
        have hsub' : C.filter (fun j => A i₀ j ≠ 0) ⊆ ZC.filter fun j => A i₀ j ≠ 0 := by
          intro j hj
          obtain ⟨hjC, hA⟩ := mem_filter.mp hj
          rcases hR i₀ hi₀ j hjC hA with h' | h'
          · exact mem_filter.mpr ⟨h', hA⟩
          · exact absurd (h' ▸ hA) (by simpa using hA0)
        have := card_le_card hsub'
        unfold rdeg at hd2; omega

end TwoEnds

section T2

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ}

/-- **In the T2 configuration every component of `G_u` contains `q` or `u'`.** -/
theorem t2_comp_mem (hncv : ¬ HasCutVertex A R C) (h : EvenThreadIn A R C rs cs 1)
    {u u' : ι} (huR : u ∈ R)
    (hnbr : ∀ i ∈ R, A i (cs 0) ≠ 0 → i = rs 0 ∨ i = u ∨ i = u')
    {Y : Finset ι × Finset κ}
    (hY : Y ∈ comps A ((R.erase (rs 0)).erase u) ((C.erase (cs 1)).erase (cs 0))) :
    rs 1 ∈ Y.1 ∨ u' ∈ Y.1 := by
  by_contra hn
  push_neg at hn
  obtain ⟨hq, hu'⟩ := hn
  have hpart := closedPart_of_mem_comps hY
  obtain ⟨v, hv, hYv⟩ := mem_comps.mp hY
  have hne : (vset Y.1 Y.2).Nonempty :=
    ⟨v, by rw [← hYv]; exact mem_comp_of_reach hv (GReach.rfl' v)⟩
  have hYR : ∀ i ∈ Y.1, i ∈ R ∧ i ≠ rs 0 ∧ i ≠ u := fun i hi => by
    have := hpart.subR hi
    exact ⟨mem_of_mem_erase (mem_of_mem_erase this), ne_of_mem_erase (mem_of_mem_erase this),
      ne_of_mem_erase this⟩
  have hYC : ∀ j ∈ Y.2, j ∈ C ∧ j ≠ cs 1 ∧ j ≠ cs 0 := fun j hj => by
    have := hpart.subC hj
    exact ⟨mem_of_mem_erase (mem_of_mem_erase this), ne_of_mem_erase (mem_of_mem_erase this),
      ne_of_mem_erase this⟩
  have hp₀ : cs 0 ∈ C := h.mem_c 0 (by omega)
  apply hncv
  refine hasCutVertex_of_closed_row huR (fun i hi => mem_erase.mpr ⟨(hYR i hi).2.2, (hYR i hi).1⟩)
    (fun j hj => (hYC j hj).1) ?_ ?_ hne (w := .inr (cs 0)) (inr_mem_disjSum.mpr hp₀)
    (fun hh => (hYC _ (inr_mem_disjSum.mp hh)).2.2 rfl)
  · intro i hi j hj hA
    obtain ⟨hiR, hi0, hiu⟩ := hYR i hi
    by_cases hj1 : j = cs 1
    · subst hj1
      rcases h.col 1 le_rfl le_rfl i hiR hA with e | e
      · exact absurd e hi0
      · exact absurd (e ▸ hi) hq
    by_cases hj0 : j = cs 0
    · subst hj0
      rcases hnbr i hiR hA with e | e | e
      · exact absurd e hi0
      · exact absurd e hiu
      · exact absurd (e ▸ hi) hu'
    exact hpart.closedR i hi j (mem_erase.mpr ⟨hj0, mem_erase.mpr ⟨hj1, hj⟩⟩) hA
  · intro j hj i hi hA
    obtain ⟨hjC, hj1, hj0⟩ := hYC j hj
    by_cases hiu : i = u
    · exact Or.inr hiu
    by_cases hi0 : i = rs 0
    · subst hi0
      rcases h.row 0 (by omega) j hjC hA with e | e
      · exact absurd e hj0
      · exact absurd e hj1
    exact Or.inl (hpart.closedC j hj i (mem_erase.mpr ⟨hiu, mem_erase.mpr ⟨hi0, hi⟩⟩) hA)

/-- **The two grandchildren of T2 are not both split** (else the edge `q y` is a bridge). -/
theorem t2_not_both_split (hconn : IsConn A R C) (hnb : ¬ HasBridge A R C)
    (h : EvenThreadIn A R C rs cs 1) {u₀ u₁ : ι} (hu : u₀ ≠ u₁) (hu₀R : u₀ ∈ R)
    (hu₀0 : u₀ ≠ rs 0) (hu₁0 : u₁ ≠ rs 0)
    (hnbr : ∀ i ∈ R, A i (cs 0) ≠ 0 → i = rs 0 ∨ i = u₀ ∨ i = u₁)
    (hs₀ : u₁ ∉ compR A ((R.erase (rs 0)).erase u₀) ((C.erase (cs 1)).erase (cs 0)) (.inl (rs 1)))
    (hs₁ : u₀ ∉ compR A ((R.erase (rs 0)).erase u₁) ((C.erase (cs 1)).erase (cs 0)) (.inl (rs 1)))
    (hq₀ : rs 1 ∈ (R.erase (rs 0)).erase u₀) (hq₁ : rs 1 ∈ (R.erase (rs 0)).erase u₁) :
    False := by
  set G₀R := (R.erase (rs 0)).erase u₀
  set G₁R := (R.erase (rs 0)).erase u₁
  set GC := (C.erase (cs 1)).erase (cs 0)
  set ZR := compR A G₀R GC (.inl (rs 1))
  set ZC := compC A G₀R GC (.inl (rs 1))
  have hqv : (.inl (rs 1) : ι ⊕ κ) ∈ vset G₀R GC := inl_mem_disjSum.mpr hq₀
  have hpart := closedPart_comp (A := A) hqv
  have hZR : ∀ i ∈ ZR, i ∈ R ∧ i ≠ rs 0 ∧ i ≠ u₀ := fun i hi => by
    have := hpart.subR hi
    exact ⟨mem_of_mem_erase (mem_of_mem_erase this), ne_of_mem_erase (mem_of_mem_erase this),
      ne_of_mem_erase this⟩
  have hZC : ∀ j ∈ ZC, j ∈ C ∧ j ≠ cs 1 ∧ j ≠ cs 0 := fun j hj => by
    have := hpart.subC hj
    exact ⟨mem_of_mem_erase (mem_of_mem_erase this), ne_of_mem_erase (mem_of_mem_erase this),
      ne_of_mem_erase this⟩
  have hqZ : rs 1 ∈ ZR := mem_compR.mpr ⟨hq₀, GReach.rfl' _⟩
  by_cases hc : ∃ c ∈ ZC, A u₀ c ≠ 0
  · -- `q` reaches `u₀` in `G_{u₁}`
    obtain ⟨c, hcZ, hA⟩ := hc
    apply hs₁
    have hsubR : ZR ⊆ G₁R := fun i hi => by
      obtain ⟨hiR, hi0, _⟩ := hZR i hi
      exact mem_erase.mpr ⟨fun e => hs₀ (e ▸ hi), mem_erase.mpr ⟨hi0, hiR⟩⟩
    have hsubC : ZC ⊆ GC := compC_subset _
    have hreach : GReach A G₁R GC (.inl (rs 1)) (.inr c) :=
      GReach.mono hsubR hsubC (reach_in_comp (mem_compC.mp hcZ).2)
    have hu₀G : u₀ ∈ G₁R := mem_erase.mpr ⟨hu, mem_erase.mpr ⟨hu₀0, hu₀R⟩⟩
    exact mem_compR.mpr ⟨hu₀G, hreach.tail ⟨hu₀G, hsubC hcZ, hA⟩⟩
  · -- the component of `q` is attached only by the edge `q y`: a bridge
    push_neg at hc
    have hsub : edgeBdry A R C ZR ZC ⊆ {(rs 1, cs 1)} := by
      intro e he
      obtain ⟨hi, hj, hA, hiff⟩ := mem_edgeBdry.mp he
      rw [mem_singleton]
      by_cases hiZ : e.1 ∈ ZR
      · have hjZ : e.2 ∉ ZC := hiff.mp hiZ
        obtain ⟨_, hi0, hiu⟩ := hZR _ hiZ
        by_cases hj1 : e.2 = cs 1
        · rcases h.col 1 le_rfl le_rfl e.1 hi (hj1 ▸ hA) with e' | e'
          · exact absurd e' hi0
          · exact Prod.ext e' hj1
        by_cases hj0 : e.2 = cs 0
        · exfalso
          rcases hnbr e.1 hi (hj0 ▸ hA) with e' | e' | e'
          · exact hi0 e'
          · exact hiu e'
          · exact hs₀ (e' ▸ hiZ)
        exact absurd (hpart.closedR _ hiZ _ (mem_erase.mpr ⟨hj0, mem_erase.mpr ⟨hj1, hj⟩⟩) hA)
          hjZ
      · have hjZ : e.2 ∈ ZC := by by_contra hh; exact hiZ (hiff.mpr hh)
        obtain ⟨_, hj1, hj0⟩ := hZC _ hjZ
        exfalso
        by_cases hiu : e.1 = u₀
        · exact (hiu ▸ hA) (hc e.2 hjZ)
        by_cases hi0 : e.1 = rs 0
        · rcases h.row 0 (by omega) e.2 hj (hi0 ▸ hA) with e' | e'
          · exact hj0 e'
          · exact hj1 e'
        exact hiZ (hpart.closedC _ hjZ _ (mem_erase.mpr ⟨hiu, mem_erase.mpr ⟨hi0, hi⟩⟩) hA)
    have h1 := (card_le_card hsub).trans (card_singleton _).le
    have h2 := two_le_card_edgeBdry hconn hnb (XR := ZR) (XC := ZC)
      (fun i hi => (hZR i hi).1) (fun j hj => (hZC j hj).1) (v := .inl (rs 1))
      (inl_mem_disjSum.mpr hqZ) (w := .inr (cs 0)) (inr_mem_disjSum.mpr (h.mem_c 0 (by omega)))
      (fun hh => (hZC _ (inr_mem_disjSum.mp hh)).2.2 rfl)
    omega

end T2

section T2Main

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ}

/-- A component of `G_u` without `q` has bound `≤ 1`: it contains `u'`, and is attached by the
edge `u' p₀` and at most two edges at `u`. -/
theorem t2_comp_le_one (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C) (hconn : IsConn A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (hnb : ¬ HasBridge A R C)
    (hncv : ¬ HasCutVertex A R C) (hnp : ¬ HasP4 A R C) (h : EvenThreadIn A R C rs cs 1)
    (ha : cdeg A R (cs 0) = 3) {u u' : ι} (huR : u ∈ R) (hu'R : u' ∈ R) (huu' : u ≠ u')
    (hu0 : u ≠ rs 0) (hu'0 : u' ≠ rs 0) (hu'p : A u' (cs 0) ≠ 0)
    (hdu : 4 ≤ rdeg A C u) (hdu' : 4 ≤ rdeg A C u')
    (hnbr : ∀ i ∈ R, A i (cs 0) ≠ 0 → i = rs 0 ∨ i = u ∨ i = u')
    {Y : Finset ι × Finset κ}
    (hY : Y ∈ comps A ((R.erase (rs 0)).erase u) ((C.erase (cs 1)).erase (cs 0)))
    (hqY : rs 1 ∉ Y.1) : bComp A Y.1 Y.2 ≤ 1 := by
  by_cases hm : IsMemberPart A Y.1 Y.2
  swap
  · rw [bComp_of_not_member hm]; exact classBound_le_one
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
  have hk := edgeBdry_card_two_ends (A := A) (fun i hi => (hYR i hi).1)
    (fun j hj => (hYC j hj).1) hp₀ huR hpZ hqZ hR hC
  have hβ1 : 1 ≤ (Y.2.filter fun j => A u j ≠ 0).card := by
    have h2 := two_le_card_edgeBdry hconn hnb (XR := Y.1) (XC := Y.2)
      (fun i hi => (hYR i hi).1) (fun j hj => (hYC j hj).1) (v := .inl u')
      (inl_mem_disjSum.mpr hu'Y) (w := .inr (cs 0)) (inr_mem_disjSum.mpr hp₀)
      (fun hh => hpZ (inr_mem_disjSum.mp hh))
    have := card_le_card hα
    rw [card_singleton] at this
    omega
  rcases memberPart_two_ends h01 hC4 hmin hnp (fun i hi => (hYR i hi).1)
      (fun j hj => (hYC j hj).1) hm hp₀ huR hpZ hqZ hR hC (by omega) (by omega) hα1 hβ1 with
    ⟨hK1, hK2⟩ | ⟨_, hle⟩ | ⟨hle, _⟩
  · -- `K₂` would make `u'` a vertex of degree 2
    exfalso
    obtain ⟨c, hc⟩ := card_eq_one.mp hK2
    have hsub : C.filter (fun j => A u' j ≠ 0) ⊆ {c, cs 0} := by
      intro j hj
      obtain ⟨hjC, hA⟩ := mem_filter.mp hj
      rcases hR u' hu'Y j hjC hA with h' | h'
      · rw [hc] at h'; rw [mem_singleton.mp h']; exact mem_insert_self _ _
      · rw [h']; exact mem_insert_of_mem (mem_singleton_self _)
    have := (card_le_card hsub).trans (card_le_two (a := c) (b := cs 0))
    unfold rdeg at hdu'; omega
  · exact hle
  · linarith

/-- **The T2 frame** (`t12_closure_real`): a grandchild `G_u` that is a member part. -/
theorem t2_frame (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C) (h : EvenThreadIn A R C rs cs 1)
    {u u' : ι} (huR : u ∈ R) (hu'R : u' ∈ R) (huu' : u ≠ u') (hu0 : u ≠ rs 0) (hu1 : u ≠ rs 1)
    (hu'0 : u' ≠ rs 0) (hup : A u (cs 0) ≠ 0) (hu'p : A u' (cs 0) ≠ 0) (hdu : 4 ≤ rdeg A C u)
    (hnbr : ∀ i ∈ R, A i (cs 0) ≠ 0 → i = rs 0 ∨ i = u ∨ i = u')
    (hm : IsMemberPart A ((R.erase (rs 0)).erase u) ((C.erase (cs 1)).erase (cs 0))) :
    IHBound A R C cStar ∨ IsMemberPart A R C := by
  have hR0 : rs 0 ∈ R := h.mem_r 0 (by omega)
  have hR1 : rs 1 ∈ R := h.mem_r 1 le_rfl
  have hC0 : cs 0 ∈ C := h.mem_c 0 (by omega)
  have hC1 : cs 1 ∈ C := h.mem_c 1 le_rfl
  have hr10 : rs 1 ≠ rs 0 := fun e => by have := h.inj_r 1 le_rfl 0 (by omega) e; omega
  have hc01 : cs 0 ≠ cs 1 := fun e => by have := h.inj_c 0 (by omega) 1 le_rfl e; omega
  rw [erase_right_comm, erase_right_comm (s := C)] at hm
  have hcol1 : ((R.erase u).erase (rs 0)).filter (fun i => A i (cs 1) ≠ 0) = {rs 1} := by
    ext i; simp only [mem_filter, mem_erase, mem_singleton]; constructor
    · rintro ⟨⟨hi0, hiu, hi⟩, hA⟩
      rcases h.col 1 le_rfl le_rfl i hi hA with e | e
      · exact absurd e hi0
      · exact e
    · rintro rfl; exact ⟨⟨hr10, fun e => hu1 e.symm, hR1⟩, by rw [h.e1 1 le_rfl]; norm_num⟩
  -- a further neighbour of `u`
  obtain ⟨j, hj, hjp, hjA⟩ : ∃ j ∈ C, j ≠ cs 0 ∧ A u j ≠ 0 := by
    have hc : 1 < (C.filter fun j => A u j ≠ 0).card := by unfold rdeg at hdu; omega
    obtain ⟨j, hj, hjm⟩ := exists_mem_ne hc (cs 0)
    exact ⟨j, (mem_filter.mp hj).1, hjm, (mem_filter.mp hj).2⟩
  have hu1' : A u (cs 1) = 0 := by
    by_contra hA
    rcases h.col 1 le_rfl le_rfl u huR hA with e | e
    · exact hu0 e
    · exact hu1 e
  refine t12_closure_real h01 hC4 (x := rs 0) (w := u) (sq := u') (p := cs 1) (q := cs 0) hR0
    huR (Ne.symm hu0) hC1 hC0 hc01.symm (by rw [h.e2 0 (by omega)]; norm_num)
    (by rw [h.e1 0 (by omega)]; norm_num) hup hu1' ?_ hu'R hu'0 (Ne.symm huu') hu'p ?_
    (by rw [hcol1, card_singleton]) (by rw [hcol1, card_singleton]; norm_num)
    ⟨j, hj, fun e => (e ▸ hjA) hu1', hjp, hjA⟩ hm
  · intro j' hj' h1 h0
    by_contra hA
    rcases h.row 0 (by omega) j' hj' hA with e | e
    · exact h0 e
    · exact h1 e
  · intro i hi h0 hu' hu''
    by_contra hA
    rcases hnbr i hi hA with e | e | e
    · exact h0 e
    · exact hu' e
    · exact hu'' e

end T2Main

section T2Res

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- **T2 in a 2-connected graph without P4\* configurations** (whatever the grandchildren):
`C1T2Res` holds. -/
theorem c1T2Res : C1T2Res ι κ := by
  intro A R C h01 hC4 hconn hnm IH hmin hnb hncv hp hpT rs cs h hadj ha hb hhigh hm₁ hX₂ _
  have hR0 : rs 0 ∈ R := h.mem_r 0 (by omega)
  have hR1 : rs 1 ∈ R := h.mem_r 1 le_rfl
  have hC0 : cs 0 ∈ C := h.mem_c 0 (by omega)
  have hC1 : cs 1 ∈ C := h.mem_c 1 le_rfl
  have hr10 : rs 1 ≠ rs 0 := fun e => by have := h.inj_r 1 le_rfl 0 (by omega) e; omega
  have hc01 : cs 0 ≠ cs 1 := fun e => by have := h.inj_c 0 (by omega) 1 le_rfl e; omega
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
  have hIH₁ := IH.child h01 hC4 hX₁R hX₁C hR0 (not_mem_erase _ _)
  have hX₂R : R \ (Ico 0 2).image rs ⊆ R := sdiff_subset
  have hX₂C : C \ (Ico 0 2).image cs ⊆ C := sdiff_subset
  have hIH₂ := IH.child h01 hC4 hX₂R hX₂C hR0 (fun hh => (mem_sdiff.mp hh).2 hr0img)
  have hB₂ : bPrime A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs) ≤
      cb [rdeg A C u₀, rdeg A C u₁, cdeg A R w₀, cdeg A R w₁] := by
    rw [cb_eq_one_of]
    · exact bPrime_le_one_of_noMember hX₂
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
  have hIHG : ∀ u : ι, IHBound A ((R.erase (rs 0)).erase u) GC
      (bPrime A ((R.erase (rs 0)).erase u) GC) := fun u =>
    IH.child h01 hC4 (hGsub u).1 (hGsub u).2 hR0
      (fun hh => not_mem_erase _ _ (mem_of_mem_erase hh))
  have hqG : ∀ u : ι, u ≠ rs 1 → rs 1 ∈ (R.erase (rs 0)).erase u := fun u hu1 =>
    mem_erase.mpr ⟨fun e => hu1 e.symm, mem_erase.mpr ⟨hr10, hR1⟩⟩
  -- a connected grandchild that is not a member has bound `c*` (`q` has degree 2 in it)
  have hconnG : ∀ u : ι, u ≠ rs 1 → IsConn A ((R.erase (rs 0)).erase u) GC →
      ¬ IsMemberPart A ((R.erase (rs 0)).erase u) GC →
      bPrime A ((R.erase (rs 0)).erase u) GC ≤ cStar := by
    intro u hu1 hc hm
    rw [bPrime_of_isConn hc, bComp_of_not_member hm]
    have hlow : HasLow A ((R.erase (rs 0)).erase u) GC := by
      refine Or.inl ⟨rs 1, hqG u hu1, ?_⟩
      have := rdeg_succ_le_of_adj_out (A := A) (i := rs 1) (C := C) (C' := GC) (hGsub u).2 hC1
        (fun hh => ne_of_mem_erase (mem_of_mem_erase hh) rfl) (by rw [h.e1 1 le_rfl]; norm_num)
      omega
    unfold classBound
    rw [if_pos hlow]
  -- every grandchild has bound `≤ hE`
  have hEG : ∀ u u' : ι, u ∈ R → u' ∈ R → u ≠ u' → u ≠ rs 0 → u' ≠ rs 0 → u ≠ rs 1 →
      A u' (cs 0) ≠ 0 → 4 ≤ rdeg A C u → 4 ≤ rdeg A C u' →
      (∀ i ∈ R, A i (cs 0) ≠ 0 → i = rs 0 ∨ i = u ∨ i = u') →
      bPrime A ((R.erase (rs 0)).erase u) GC ≤ hE := by
    intro u u' huR hu'R huu' hu0 hu'0 hu1 hu'p hdu hdu' hnb'
    have hv : (.inl (rs 1) : ι ⊕ κ) ∈ vset ((R.erase (rs 0)).erase u) GC :=
      inl_mem_disjSum.mpr (hqG u hu1)
    have hY₂ : (compR A ((R.erase (rs 0)).erase u) GC (.inl (rs 1)),
        compC A ((R.erase (rs 0)).erase u) GC (.inl (rs 1))) ∈
          comps A ((R.erase (rs 0)).erase u) GC := mem_comps.mpr ⟨_, hv, rfl⟩
    unfold bPrime
    rw [← mul_prod_erase _ _ hY₂]
    calc _ ≤ hE * 1 := by
          refine mul_le_mul (bComp_le_hE (h01.mono ((compR_subset _).trans (hGsub u).1)
            ((compC_subset _).trans (hGsub u).2))) (prod_le_one (fun Z _ => bComp_nonneg) ?_)
            (prod_nonneg fun Z _ => bComp_nonneg) (by norm_num [hE])
          intro Z hZ
          have hZc := mem_of_mem_erase hZ
          have hne := ne_of_mem_erase hZ
          obtain ⟨d1, -, -⟩ := comps_disjoint hZc hY₂ hne
          have hqZ : rs 1 ∉ Z.1 := fun hh =>
            disjoint_left.mp d1 hh (mem_compR.mpr ⟨hqG u hu1, GReach.rfl' _⟩)
          exact t2_comp_le_one h01 hC4 hconn hmin hnb hncv hp h ha huR hu'R huu' hu0 hu'0 hu'p
            hdu hdu' hnb' hZc hqZ
      _ = hE := mul_one _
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
  -- the grandchild bounds
  have gIH₀ := hIHG u₀
  have gIH₁ := hIHG u₁
  have hE₀ := hEG u₀ u₁ hu₀R hu₁R hu hu₀0 hu₁0 hu₀1 hu₁p (hdeg₀ u₀ mu₀) (hdeg₀ u₁ mu₁) hnbr
  have hE₁ := hEG u₁ u₀ hu₁R hu₀R hu.symm hu₁0 hu₀0 hu₁1 hu₀p (hdeg₀ u₁ mu₁) (hdeg₀ u₀ mu₀)
    hnbr'
  have hfin : ∀ (G₀ G₁ : ℝ), IHBound A ((R.erase (rs 0)).erase u₀) GC G₀ →
      IHBound A ((R.erase (rs 0)).erase u₁) GC G₁ →
      ((G₀ ≤ cStar ∧ G₁ ≤ hE) ∨ (G₀ ≤ hE ∧ G₁ ≤ cStar)) → IHBound A R C cStar := by
    intro G₀ G₁ i₀ i₁ hGG
    refine (t2_rule_exc h hadj hu hw hN₀ hNq (hmemN₀ u₀ mu₀).2 (hmemN₀ u₁ mu₁).2
      (hdeg₀ u₀ mu₀) (hdeg₀ u₁ mu₁) (hdegq w₀ (by simp)) (hdegq w₁ (by simp)) hIH₁ hIH₂ hB₂
      i₀ i₁ ?_).mono ?_
    · have e₀ : ∀ l : List ℕ, cb (3 :: l) = cStar := fun l => cb_cons_of_le (le_refl 3) l
      rcases hGG with ⟨g0, g1⟩ | ⟨g0, g1⟩
      · left; refine ⟨?_, g1⟩; rw [List.cons_append, e₀]; exact g0
      · right; refine ⟨g0, ?_⟩; rw [List.cons_append, e₀]; exact g1
    · have := cStar_pos; nlinarith
  by_cases hc₀ : u₁ ∈ compR A ((R.erase (rs 0)).erase u₀) GC (.inl (rs 1))
  · -- `G_{u₀}` is connected
    have hconn₀ := hconnOf u₀ u₁ hu₀R hu₀1 hnbr hc₀
    by_cases hm₀ : IsMemberPart A ((R.erase (rs 0)).erase u₀) GC
    · rcases t2_frame h01 hC4 h hu₀R hu₁R hu hu₀0 hu₀1 hu₁0 hu₀p hu₁p (hdeg₀ u₀ mu₀) hnbr hm₀
        with h' | h'
      · exact h'
      · exact absurd h' hnm
    exact hfin _ _ gIH₀ gIH₁ (Or.inl ⟨hconnG u₀ hu₀1 hconn₀ hm₀, hE₁⟩)
  · -- `G_{u₀}` is split, so `G_{u₁}` is connected
    have hc₁ : u₀ ∈ compR A ((R.erase (rs 0)).erase u₁) GC (.inl (rs 1)) := by
      by_contra hc₁
      exact t2_not_both_split hconn hnb h hu hu₀R hu₀0 hu₁0 hnbr hc₀ hc₁ (hqG u₀ hu₀1)
        (hqG u₁ hu₁1)
    have hconn₁ := hconnOf u₁ u₀ hu₁R hu₁1 hnbr' hc₁
    by_cases hm₁' : IsMemberPart A ((R.erase (rs 0)).erase u₁) GC
    · rcases t2_frame h01 hC4 h hu₁R hu₀R hu.symm hu₁0 hu₁1 hu₀0 hu₁p hu₀p (hdeg₀ u₁ mu₁) hnbr'
        hm₁' with h' | h'
      · exact h'
      · exact absurd h' hnm
    exact hfin _ _ gIH₀ gIH₁ (Or.inr ⟨hE₀, hconnG u₁ hu₁1 hconn₁ hm₁'⟩)

end T2Res

/-- **Theorem A from the T1 and P6 residuals.** -/
theorem theoremA_of_res5
    (hT1 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1T1Res ι κ)
    (hP6 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1P6Res ι κ) : TheoremA :=
  theoremA_of_res4 hT1 (fun _ _ _ _ => c1T2Res) hP6

end ABW
