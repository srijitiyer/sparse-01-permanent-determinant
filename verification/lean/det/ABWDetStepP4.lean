import ABWDetStepT2F
import ABWDetClosure6
import ABWDetClosure7

/-!
# Milestone 8, eleventh part: P4\* for `|det|` (`p4StepD`)

The hypothesis `P4StepD` of the thread step (`ABWDetStepThr2`): a graph of the step with a P4\*
configuration `HasP4D` (an admitted member part `Z` cut off by 2 or 3 edges, at most `pjNblk`
outside endpoints, each of degree `≥ 3`) has `|det H| ≤ c* Ψ(H)`. The proof is the permanent's
`step_p4star`:
* **the outside `R = H - Z` is a member part**: the pair joins (`p4star_outside_memberD`,
  `ABWDetPJ`, checked in `ABWDetClosure7`); `H` is then a member part (excluded) or closes;
* **otherwise** the gadget (`p4star_ruleD`, `ABWDetCut`, checked in `ABWDetClosure5/6`), with the
  outside pieces bounded as in the permanent proof (`R` connected, class bound `c*` or `1`; for
  `U ≠ ∅` at most `bnd U / 2` components, each `≤ hE`).
* **The bridge filter of the gadget** (`nout ≠ 1`, `realCfg_nout_ne_one`): the edges from the
  endpoints to the far side `W = (RT - OR, CT - OC)` are the whole boundary of `W`
  (`card_edgeBdry_far_le`); a nonempty `W` has at least two (no bridge), an empty one none.
* **Orientation**: `HasP4D` allows the member transposed (`tr`), and `P4StepD` both orientations of
  `H`; all four cases reduce to `step_p4D_core` (side `Z ≅ G` exactly) by transposing `H`.

`p4StepD : P4StepD ι κ`; `theoremDet_of_res₆`, `brConjecture_of_res₆`: the determinant theorem and
the conjecture from T1 alone.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

section P4

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ}

open Cut CutGadget

/-! ### The edges from the endpoints to the far side -/

/-- **The boundary of the far side** `W = (RT - OR, CT - OC)` consists of edges between `W` and the
endpoints (the far side has no edge to `Z`). -/
theorem card_edgeBdry_far_le {RS RT OR : Finset ι} {CS CT OC : Finset κ}
    (hORe : ∀ i ∈ RT, i ∈ OR ↔ ∃ z ∈ CS, A i z ≠ 0)
    (hOCe : ∀ j ∈ CT, j ∈ OC ↔ ∃ z ∈ RS, A z j ≠ 0) :
    (edgeBdry A (RS ∪ RT) (CS ∪ CT) (RT \ OR) (CT \ OC)).card ≤
      ∑ i ∈ OR, rdeg A (CT \ OC) i + ∑ j ∈ OC, cdeg A (RT \ OR) j := by
  have hsub : edgeBdry A (RS ∪ RT) (CS ∪ CT) (RT \ OR) (CT \ OC) ⊆
      OR.biUnion (fun i => ((CT \ OC).filter fun j => A i j ≠ 0).image fun j => (i, j)) ∪
        OC.biUnion (fun j => ((RT \ OR).filter fun i => A i j ≠ 0).image fun i => (i, j)) := by
    rintro ⟨i, j⟩ he
    obtain ⟨hi, hj, hA, hiff⟩ := mem_edgeBdry.mp he
    simp only at hi hj hA hiff
    by_cases hiW : i ∈ RT \ OR
    · have hjW : j ∉ CT \ OC := hiff.mp hiW
      obtain ⟨hiT, hiO⟩ := mem_sdiff.mp hiW
      have hjO : j ∈ OC := by
        rcases mem_union.mp hj with hjS | hjT
        · exact absurd ((hORe i hiT).mpr ⟨j, hjS, hA⟩) hiO
        · by_contra hjO; exact hjW (mem_sdiff.mpr ⟨hjT, hjO⟩)
      exact mem_union_right _
        (mem_biUnion.mpr ⟨j, hjO, mem_image.mpr ⟨i, mem_filter.mpr ⟨hiW, hA⟩, rfl⟩⟩)
    · have hjW : j ∈ CT \ OC := by
        by_contra hjW; exact hiW (hiff.mpr hjW)
      obtain ⟨hjT, hjO⟩ := mem_sdiff.mp hjW
      have hiO : i ∈ OR := by
        rcases mem_union.mp hi with hiS | hiT
        · exact absurd ((hOCe j hjT).mpr ⟨i, hiS, hA⟩) hjO
        · by_contra hiO; exact hiW (mem_sdiff.mpr ⟨hiT, hiO⟩)
      exact mem_union_left _
        (mem_biUnion.mpr ⟨i, hiO, mem_image.mpr ⟨j, mem_filter.mpr ⟨hjW, hA⟩, rfl⟩⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add ?_ ?_))
  · exact card_biUnion_le.trans (sum_le_sum fun i _ => card_image_le)
  · exact card_biUnion_le.trans (sum_le_sum fun j _ => card_image_le)

/-- `nout` of a real cut: the edges from the endpoints to the far side. -/
theorem realCfg_nout_eq {RS RT OR : Finset ι} {CS CT OC : Finset κ} (hR : Disjoint RS RT)
    (hC : Disjoint CS CT) (hOR : OR ⊆ RT) (hOC : OC ⊆ CT) :
    (realCfg A RS RT CS CT OR OC).nout =
      ∑ i ∈ OR, rdeg A (CT \ OC) i + ∑ j ∈ OC, cdeg A (RT \ OR) j := by
  unfold Cfg.nout
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    have h1 := rdeg_union_disj A hC i
    have h2 := rdeg_union_disj A (disjoint_sdiff : Disjoint OC (CT \ OC)) i
    rw [union_sdiff_of_subset hOC] at h2
    show rdeg A (CS ∪ CT) i - (rdeg A CS i + rdeg A OC i) = _
    omega
  · refine sum_congr rfl fun j _ => ?_
    have h1 : cdeg A (RS ∪ RT) j = cdeg A RS j + cdeg A RT j :=
      rdeg_union_disj (fun j i => A i j) hR j
    have h2 : cdeg A (OR ∪ (RT \ OR)) j = cdeg A OR j + cdeg A (RT \ OR) j :=
      rdeg_union_disj (fun j i => A i j) (disjoint_sdiff : Disjoint OR (RT \ OR)) j
    rw [union_sdiff_of_subset hOR] at h2
    show cdeg A (RS ∪ RT) j - (cdeg A RS j + cdeg A OR j) = _
    omega

/-- **No bridge from the endpoints**: in a connected bridgeless graph, the endpoints of a cut do not
have exactly one edge to the rest. -/
theorem realCfg_nout_ne_one {RS RT OR : Finset ι} {CS CT OC : Finset κ}
    (hconn : IsConn A (RS ∪ RT) (CS ∪ CT)) (hnb : ¬ HasBridge A (RS ∪ RT) (CS ∪ CT))
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) (hOR : OR ⊆ RT) (hOC : OC ⊆ CT)
    (hORe : ∀ i ∈ RT, i ∈ OR ↔ ∃ z ∈ CS, A i z ≠ 0)
    (hOCe : ∀ j ∈ CT, j ∈ OC ↔ ∃ z ∈ RS, A z j ≠ 0) {z : ι} (hz : z ∈ RS) :
    (realCfg A RS RT CS CT OR OC).nout ≠ 1 := by
  rw [realCfg_nout_eq hR hC hOR hOC]
  by_cases hW : (vset (RT \ OR) (CT \ OC)).Nonempty
  · obtain ⟨v, hv⟩ := hW
    have h2 := two_le_card_edgeBdry hconn hnb (XR := RT \ OR) (XC := CT \ OC)
      (sdiff_subset.trans subset_union_right) (sdiff_subset.trans subset_union_right) hv
      (w := .inl z) (inl_mem_disjSum.mpr (mem_union_left _ hz))
      (fun hh => disjoint_left.mp hR hz (mem_sdiff.mp (inl_mem_disjSum.mp hh)).1)
    have h3 := card_edgeBdry_far_le (A := A) hORe hOCe
    omega
  · have hRe : RT \ OR = ∅ := eq_empty_of_forall_not_mem fun i hi =>
      hW ⟨.inl i, inl_mem_disjSum.mpr hi⟩
    have hCe : CT \ OC = ∅ := eq_empty_of_forall_not_mem fun j hj =>
      hW ⟨.inr j, inr_mem_disjSum.mpr hj⟩
    rw [hRe, hCe]
    simp [rdeg, cdeg]

/-! ### P4\* with the side `Z ≅ G` exactly -/

/-- **P4\* for `|det|`, one orientation**: the side `Z = (ZR, ZC)` is the admitted member `G`
itself (not transposed). -/
theorem step_p4D_core {R : Finset ι} {C : Finset κ} (h01 : ZeroOneOn A R C)
    (hconn : IsConn A R C) (hnm : ¬ IsMemberPartD A R C) (hnc : NoContain A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (hnb : ¬ HasBridge A R C)
    (IH : IHBelowD ι κ (gsize A R C))
    {ZR : Finset ι} {ZC : Finset κ} {n : ℕ} (eR : Fin n ≃ ZR) (eC : Fin n ≃ ZC)
    {G : Matrix (Fin n) (Fin n) ℕ} (hZR : ZR ⊆ R) (hZC : ZC ⊆ C) (hG : G ∈ pjZDOfSize n)
    (hA : ∀ x y, A (eR x) (eC y) = G x y)
    (hk : (edgeBdry A R C ZR ZC).card = 2 ∨ (edgeBdry A R C ZR ZC).card = 3)
    (hdR : ∀ i ∈ R, i ∉ ZR → (∃ z ∈ ZC, A i z ≠ 0) → 3 ≤ rdeg A C i)
    (hdC : ∀ j ∈ C, j ∉ ZC → (∃ z ∈ ZR, A z j ≠ 0) → 3 ≤ cdeg A R j)
    (hnbk : ((R \ ZR).filter (fun i => ∃ z ∈ ZC, A i z ≠ 0)).card +
      ((C \ ZC).filter (fun j => ∃ z ∈ ZR, A z j ≠ 0)).card ≤ PairJoin.pjNblk n) :
    IHBoundD A R C cStar := by
  -- the decomposition `H = Z ∪ R`
  set RT := R \ ZR with hRT
  set CT := C \ ZC with hCT
  set OR := RT.filter (fun i => ∃ z ∈ ZC, A i z ≠ 0) with hORd
  set OC := CT.filter (fun j => ∃ z ∈ ZR, A z j ≠ 0) with hOCd
  have hRU : ZR ∪ RT = R := union_sdiff_of_subset hZR
  have hCU : ZC ∪ CT = C := union_sdiff_of_subset hZC
  have hRd : Disjoint ZR RT := disjoint_sdiff
  have hCd : Disjoint ZC CT := disjoint_sdiff
  have hOR : OR ⊆ RT := filter_subset _ _
  have hOC : OC ⊆ CT := filter_subset _ _
  set zr : Fin n ↪ ι := eR.toEmbedding.trans (Function.Embedding.subtype _) with hzrd
  set zc : Fin n ↪ κ := eC.toEmbedding.trans (Function.Embedding.subtype _) with hzcd
  have hzr : ZR = univ.map zr := by
    ext i; constructor
    · intro hi; exact mem_map.mpr ⟨eR.symm ⟨i, hi⟩, mem_univ _, by simp [hzrd]⟩
    · intro h; obtain ⟨x, -, rfl⟩ := mem_map.mp h; exact (eR x).2
  have hzc : ZC = univ.map zc := by
    ext j; constructor
    · intro hj; exact mem_map.mpr ⟨eC.symm ⟨j, hj⟩, mem_univ _, by simp [hzcd]⟩
    · intro h; obtain ⟨y, -, rfl⟩ := mem_map.mp h; exact (eC y).2
  have hG' : ∀ x y, A (zr x) (zc y) = G x y := hA
  have hORe : ∀ i ∈ RT, i ∈ OR ↔ ∃ z ∈ ZC, A i z ≠ 0 := fun i hi => by
    rw [hORd, mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
  have hOCe : ∀ j ∈ CT, j ∈ OC ↔ ∃ z ∈ ZR, A z j ≠ 0 := fun j hj => by
    rw [hOCd, mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hj, h⟩⟩
  -- the cut edges are the boundary edges of `Z`
  have hedges : (realCfg A ZR RT ZC CT OR OC).edges = edgeBdry A R C ZR ZC := by
    ext ⟨i, j⟩
    simp only [Cfg.edges, realCfg, mem_filter, cutPairs, mem_union, mem_product]
    rw [mem_edgeBdry]
    simp only
    constructor
    · rintro ⟨⟨hi, hj⟩ | ⟨hi, hj⟩, hA⟩
      · have hjT := hOC hj
        exact ⟨hZR hi, (mem_sdiff.mp hjT).1, hA, ⟨fun _ => (mem_sdiff.mp hjT).2,
          fun _ => hi⟩⟩
      · have hiT := hOR hi
        exact ⟨(mem_sdiff.mp hiT).1, hZC hj, hA, ⟨fun h => absurd h (mem_sdiff.mp hiT).2,
          fun h => absurd hj h⟩⟩
    · rintro ⟨hi, hj, hA, hiff⟩
      by_cases hiZ : i ∈ ZR
      · have hjZ : j ∉ ZC := hiff.mp hiZ
        exact ⟨Or.inl ⟨hiZ, (hOCe j (mem_sdiff.mpr ⟨hj, hjZ⟩)).mpr ⟨i, hiZ, hA⟩⟩, hA⟩
      · have hjZ : j ∈ ZC := by by_contra hjZ; exact hiZ (hiff.mpr hjZ)
        exact ⟨Or.inr ⟨(hORe i (mem_sdiff.mpr ⟨hi, hiZ⟩)).mpr ⟨j, hjZ, hA⟩, hjZ⟩, hA⟩
  have hk' : (realCfg A ZR RT ZC CT OR OC).edges.card = 2 ∨
      (realCfg A ZR RT ZC CT OR OC).edges.card = 3 := by rw [hedges]; exact hk
  have hdR' : ∀ i ∈ OR, 3 ≤ rdeg A (ZC ∪ CT) i := fun i hi => by
    rw [hCU]
    obtain ⟨hiT, hex⟩ := mem_filter.mp hi
    exact hdR i (mem_sdiff.mp hiT).1 (mem_sdiff.mp hiT).2 hex
  have hdC' : ∀ j ∈ OC, 3 ≤ cdeg A (ZR ∪ RT) j := fun j hj => by
    rw [hRU]
    obtain ⟨hjT, hex⟩ := mem_filter.mp hj
    exact hdC j (mem_sdiff.mp hjT).1 (mem_sdiff.mp hjT).2 hex
  -- the standing hypotheses on `Z ∪ R`
  rw [← hRU, ← hCU] at h01 hconn hnm hnc hmin hnb IH ⊢
  have hr2 : ∀ i ∈ ZR ∪ RT, 2 ≤ rdeg A (ZC ∪ CT) i := fun i hi =>
    hmin (.inl i) (inl_mem_disjSum.mpr hi)
  have hc2 : ∀ j ∈ ZC ∪ CT, 2 ≤ cdeg A (ZR ∪ RT) j := fun j hj =>
    hmin (.inr j) (inr_mem_disjSum.mpr hj)
  have hn : 0 < n := by
    rcases Nat.lt_or_ge n 1 with h | h
    · interval_cases n; simp [pjZDOfSize] at hG
    · omega
  have hz0 : zr ⟨0, hn⟩ ∈ ZR := hzr ▸ mem_map_of_mem zr (mem_univ _)
  -- the outside is a member: the pair joins
  by_cases hmR : IsMemberPartD A RT CT
  · obtain ⟨certs, hall⟩ := PairJoin.pjAllD_members n G hG
    rcases PairJoin.p4star_outside_memberD hRd hCd hOR hOC h01 hnc hzr hzc hORe hOCe hk' hdR'
        hdC' hall hG' hnbk hmR hr2 hc2 with h' | h'
    · exact h'
    · exact absurd h' hnm
  -- the gadget
  obtain ⟨bound, hb1, hchk⟩ := cutCheckZ_members n G hG
  set c := realCfg A ZR RT ZC CT OR OC with hc
  set B : Finset (ι × κ) → ℝ := fun U =>
    bPrimeD A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) with hBd
  have hXR : ∀ U : Finset (ι × κ), RT \ U.image Prod.fst ⊆ ZR ∪ RT :=
    fun U => sdiff_subset.trans subset_union_right
  have hXC : ∀ U : Finset (ι × κ), CT \ U.image Prod.snd ⊆ ZC ∪ CT :=
    fun U => sdiff_subset.trans subset_union_right
  have hz0T : zr ⟨0, hn⟩ ∉ RT := disjoint_left.mp hRd hz0
  have hwH : (.inl (zr ⟨0, hn⟩) : ι ⊕ κ) ∈ vset (ZR ∪ RT) (ZC ∪ CT) :=
    inl_mem_disjSum.mpr (mem_union_left _ hz0)
  have hIH : ∀ U ∈ c.matchings,
      IHBoundD A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) (B U) := by
    intro U _
    refine IH A _ _ (gsize_lt (hXR U) (hXC U) (Or.inl fun e => ?_)) (h01.mono (hXR U) (hXC U))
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
      have hBe : B ∅ = bPrimeD A RT CT := by simp [hBd]
      rw [hBe]
      have hcount := two_mul_card_comps_le hconn hnb (A := A) subset_union_right
        subset_union_right hwH (by simpa using hw' ∅)
      have hbd : (edgeBdry A (ZR ∪ RT) (ZC ∪ CT) RT CT).card ≤ c.edges.card :=
        card_le_card (edgeBdry_out_subset (OR := OR) (OC := OC) hRd hCd hORe hOCe)
      have hc1 : (comps A RT CT).card ≤ 1 := by
        rcases hk' with hk | hk <;> omega
      have hne : (vset RT CT).Nonempty := by
        have : c.edges.Nonempty := card_pos.mp (by rcases hk' with hk | hk <;> omega)
        obtain ⟨e, he⟩ := this
        simp only [hc, Cfg.edges, realCfg, mem_filter, cutPairs, mem_union, mem_product] at he
        rcases he.1 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact ⟨.inr e.2, inr_mem_disjSum.mpr (hOC h2)⟩
        · exact ⟨.inl e.1, inl_mem_disjSum.mpr (hOR h1)⟩
      have hRc := isConn_of_card_comps_le_one (A := A) hne hc1
      rw [bPrimeD_of_isConn hRc, bCompD_of_not_member hmR]
      unfold Cfg.mult
      rw [if_pos rfl]
      split_ifs with hlow
      · -- an endpoint drops to degree `≤ 2`: `R` is in `𝒞₁`
        have hRlow : HasLow A RT CT := by
          rcases hlow with ⟨i, hi, hd⟩ | ⟨j, hj, hd⟩
          · refine Or.inl ⟨i, hOR hi, ?_⟩
            have e := rdeg_union_disj A hCd i
            simp only [hc, realCfg, Cfg.cR] at hd
            unfold rdeg at e hd ⊢
            omega
          · refine Or.inr ⟨j, hOC hj, ?_⟩
            have e : cdeg A (ZR ∪ RT) j = cdeg A ZR j + cdeg A RT j :=
              rdeg_union_disj (fun j i => A i j) hRd j
            simp only [hc, realCfg, Cfg.cC] at hd
            unfold cdeg at e hd ⊢
            omega
        unfold classBound; rw [if_pos hRlow]
      · exact classBound_le_one
    · -- `U ≠ ∅`: every component has two boundary edges
      have hcount := two_mul_card_comps_le hconn hnb (A := A) (hXR U) (hXC U) hwH (hw' U)
      have hbnd := card_edgeBdry_le_bnd hRd hCd hOR hOC hORe hOCe hU
      exact c.prod_le_mult hU0 _ _ (fun Y _ => bCompD_nonneg)
        (fun Y hY => bCompD_le_hE (h01.mono ((comps_subset hY).1.trans (hXR U))
          ((comps_subset hY).2.trans (hXC U)))) (hcount.trans hbnd)
  have hbr : c.nout ≠ 1 := realCfg_nout_ne_one hconn hnb hRd hCd hOR hOC hORe hOCe hz0
  have hnb' : OR.card + OC.card ≤ PairJoin.pjNblk n := hnbk
  refine (p4star_ruleD hchk A hRd hCd hOR hOC h01 hnc zr zc hzr hzc hG' hORe hOCe hk' hnb'
    hdR' hdC' hbr B hB hIH).mono ?_
  have hcs : (0 : ℝ) < cStar := cStar_pos
  have hb : (bound : ℝ) ≤ 1 := by exact_mod_cast hb1
  nlinarith

/-! ### Both orientations -/

/-- `|edgeBdry|` is invariant under transposition. -/
theorem card_edgeBdry_transpose {R : Finset ι} {C : Finset κ} (XR : Finset ι) (XC : Finset κ) :
    (edgeBdry (fun j i => A i j) C R XC XR).card = (edgeBdry A R C XR XC).card := by
  refine card_bij (fun e _ => e.swap) (fun e he => ?_) (fun e _ e' _ h => ?_) (fun e he => ?_)
  · obtain ⟨h1, h2, h3, h4⟩ := mem_edgeBdry.mp he
    refine mem_edgeBdry.mpr ⟨h2, h1, h3, ?_⟩
    simp only [Prod.fst_swap, Prod.snd_swap]
    constructor
    · intro hi hj; exact (h4.mp hj) hi
    · intro hj; by_contra hi; exact hj (h4.mpr hi)
  · exact Prod.swap_injective h
  · obtain ⟨h1, h2, h3, h4⟩ := mem_edgeBdry.mp he
    refine ⟨e.swap, mem_edgeBdry.mpr ⟨h2, h1, h3, ?_⟩, Prod.swap_swap e⟩
    simp only [Prod.fst_swap, Prod.snd_swap]
    constructor
    · intro hi hj; exact (h4.mp hj) hi
    · intro hj; by_contra hi; exact hj (h4.mpr hi)

/-- **P4\* for `|det|` with the side in either orientation.** -/
theorem step_p4D {R : Finset ι} {C : Finset κ} (h01 : ZeroOneOn A R C)
    (hconn : IsConn A R C) (hnm : ¬ IsMemberPartD A R C) (hnc : NoContain A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (hnb : ¬ HasBridge A R C)
    (IH : IHBelowD ι κ (gsize A R C)) (hp : HasP4D A R C) : IHBoundD A R C cStar := by
  obtain ⟨ZR, ZC, n, eR, eC, G, tr, hZR, hZC, hG, hA, hk, hdR, hdC, hnbk⟩ := hp
  cases tr with
  | false =>
    exact step_p4D_core h01 hconn hnm hnc hmin hnb IH eR eC hZR hZC hG
      (fun x y => by simpa using hA x y) hk hdR hdC hnbk
  | true =>
    refine IHBoundD_transpose.1 (step_p4D_core (A := fun j i => A i j) h01.transpose
      hconn.transpose (fun h' => hnm (isMemberPartD_transpose.1 h')) hnc.transpose ?_
      (fun h' => hnb (hasBridge_transpose.1 h')) (by rw [gsize_transpose]; exact IH.transpose)
      eC eR hZC hZR hG (fun x y => by simpa using hA y x)
      (by rw [card_edgeBdry_transpose]; exact hk) hdC hdR (by rw [add_comm]; exact hnbk))
    intro w hw
    have := hmin w.swap (mem_vset_swap.1 (by rw [Sum.swap_swap]; exact hw))
    rwa [← vdeg_swap, Sum.swap_swap] at this

end P4

/-- **Rule P4\* for `|det|`.** -/
theorem p4StepD {ι κ : Type} [DecidableEq ι] [DecidableEq κ] : P4StepD ι κ := by
  intro A R C h01 _ hconn hnm _ hnc _ hmin hnb _ IH hp
  rcases hp with hp | hp
  · exact step_p4D h01 hconn hnm hnc hmin hnb IH hp
  · refine IHBoundD_transpose.1 (step_p4D h01.transpose hconn.transpose
      (fun h' => hnm (isMemberPartD_transpose.1 h')) hnc.transpose ?_
      (fun h' => hnb (hasBridge_transpose.1 h')) (by rw [gsize_transpose]; exact IH.transpose) hp)
    intro w hw
    have := hmin w.swap (mem_vset_swap.1 (by rw [Sum.swap_swap]; exact hw))
    rwa [← vdeg_swap, Sum.swap_swap] at this

/-- **The determinant theorem from T1.** -/
theorem theoremDet_of_res₆
    (hT1 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1T1ResD ι κ) : TheoremDet :=
  theoremDet_of_res₅ (fun _ _ _ _ => p4StepD) hT1

/-- **The Bruhn–Rautenbach conjecture from T1.** -/
theorem brConjecture_of_res₆
    (hT1 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1T1ResD ι κ) : BRConjecture :=
  brConjecture_of_theoremDet (theoremDet_of_res₆ hT1)

end ABW
