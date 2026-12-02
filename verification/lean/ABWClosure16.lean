import ABWClosure15

/-!
# Milestone 6: P4\* when the other side is a member (no `native_decide`)

The P4\* rule (`p4star_rule`, `ABWClosure4`) bounds the term without cut edges by the class bound
of the other side `R`. When `R` is itself a member of `E`, its bound is `h(R)` instead, which may
exceed `c*` and `1`. Then `H` is a join of two members, and `pairjoin_closure_member`
(`ABWClosure13`) applies. This file states that case for a real graph, in the setting of
`P4Config`:

* `sumEnum`: the enumeration of `RS ∪ RT` by `Fin (n1 + n2)` (the side `Z` first, then `R`);
* `rowDeg_of_enum`, `colDeg_of_enum`: degrees of an enumerated 0-1 graph;
* **`p4star_outside_member`**: if the other side `(RT, CT)` is a member part and `H` has minimum
  degree `≥ 2`, then `pm(H) ≤ c* Ψ(H)` or `H` itself is a member part.
-/

open Matrix Finset

namespace ABW

namespace PairJoin

section Enum

variable {α : Type*} [DecidableEq α]

/-- The enumeration of `S ∪ T` by `Fin (n1 + n2)`: `castAdd` through `z` (onto `S`), `natAdd`
through `e` (onto `T`). -/
noncomputable def sumEnum {n1 n2 : ℕ} {S T : Finset α} (z : Fin n1 ↪ α) (hS : S = univ.map z)
    (e : Fin n2 ≃ T) (hST : Disjoint S T) : Fin (n1 + n2) ≃ ↥(S ∪ T) :=
  Equiv.ofBijective
    (Fin.addCases (fun a => ⟨z a, mem_union_left _ (hS ▸ mem_map_of_mem z (mem_univ a))⟩)
      (fun r => ⟨e r, mem_union_right _ (e r).2⟩))
    ⟨by
      intro x y hxy
      induction x using Fin.addCases with
      | left a =>
        induction y using Fin.addCases with
        | left b =>
          simp only [Fin.addCases_left, Subtype.mk.injEq] at hxy
          rw [z.injective hxy]
        | right r =>
          simp only [Fin.addCases_left, Fin.addCases_right, Subtype.mk.injEq] at hxy
          exact absurd (show z a ∈ T by rw [hxy]; exact (e r).2)
            (disjoint_left.mp hST (hS ▸ mem_map_of_mem z (mem_univ a)))
      | right r =>
        induction y using Fin.addCases with
        | left b =>
          simp only [Fin.addCases_left, Fin.addCases_right, Subtype.mk.injEq] at hxy
          exact absurd (show z b ∈ T by rw [← hxy]; exact (e r).2)
            (disjoint_left.mp hST (hS ▸ mem_map_of_mem z (mem_univ b)))
        | right s =>
          simp only [Fin.addCases_right, Subtype.mk.injEq] at hxy
          rw [e.injective (Subtype.ext hxy)],
     by
      rintro ⟨x, hx⟩
      rcases mem_union.mp hx with h | h
      · rw [hS] at h
        obtain ⟨a, -, rfl⟩ := mem_map.mp h
        exact ⟨Fin.castAdd n2 a, by simp⟩
      · exact ⟨Fin.natAdd n1 (e.symm ⟨x, h⟩), by simp⟩⟩

@[simp] theorem sumEnum_castAdd {n1 n2 : ℕ} {S T : Finset α} (z : Fin n1 ↪ α)
    (hS : S = univ.map z) (e : Fin n2 ≃ T) (hST : Disjoint S T) (a : Fin n1) :
    (sumEnum z hS e hST (Fin.castAdd n2 a) : α) = z a := by
  simp [sumEnum]

@[simp] theorem sumEnum_natAdd {n1 n2 : ℕ} {S T : Finset α} (z : Fin n1 ↪ α)
    (hS : S = univ.map z) (e : Fin n2 ≃ T) (hST : Disjoint S T) (r : Fin n2) :
    (sumEnum z hS e hST (Fin.natAdd n1 r) : α) = e r := by
  simp [sumEnum]

end Enum

section Degrees

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
theorem rowDeg_of_enum (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ} {n : ℕ} (eR : Fin n ≃ R)
    (eC : Fin n ≃ C) (h01 : ∀ i ∈ R, ∀ j ∈ C, A i j ≤ 1) (k : Fin n) :
    rowDeg (Matrix.of fun k l => A (eR k) (eC l)) k = rdeg A C (eR k) := by
  unfold rowDeg rdeg
  rw [← sum_zeroOne_eq_card A _ C (fun j hj => h01 _ (eR k).2 j hj), ← Finset.sum_coe_sort C,
    ← Equiv.sum_comp eC]
  rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem colDeg_of_enum (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ} {n : ℕ} (eR : Fin n ≃ R)
    (eC : Fin n ≃ C) (h01 : ∀ i ∈ R, ∀ j ∈ C, A i j ≤ 1) (l : Fin n) :
    colDeg (Matrix.of fun k l => A (eR k) (eC l)) l = cdeg A R (eC l) := by
  unfold colDeg cdeg
  rw [← sum_zeroOne_eq_card (fun j i => A i j) _ R (fun i hi => h01 i hi _ (eC l).2),
    ← Finset.sum_coe_sort R, ← Equiv.sum_comp eR]
  rfl

end Degrees

/-! ### The bridge -/

section P4

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

open CutGadget Cut

/-- **P4\* when the other side is a member.** In the setting of `P4Config` (side `Z = (RS, CS)`
an admitted member `G1`, either orientation; outside endpoints `OR`, `OC`, at most `pjNblk n1` of
them), suppose the other side `(RT, CT)` is a member part and `H` has minimum degree `≥ 2`. Then
`pm(H) ≤ c* Ψ(H)`, or `H` itself is a member part. -/
theorem p4star_outside_member {A : ι → κ → ℕ} {RS RT OR : Finset ι} {CS CT OC : Finset κ}
    {n1 : ℕ} {zr : Fin n1 ↪ ι} {zc : Fin n1 ↪ κ} (h : P4Config A RS RT OR CS CT OC zr zc)
    {G1 : Matrix (Fin n1) (Fin n1) ℕ} (hG1 : G1 ∈ pjZOfSize n1) (tr : Bool)
    (hG : ∀ x y, A (zr x) (zc y) = if tr then G1 y x else G1 x y)
    (hnb : OR.card + OC.card ≤ pjNblk n1) (hm : IsMemberPart A RT CT)
    (hr2 : ∀ i ∈ RS ∪ RT, 2 ≤ rdeg A (CS ∪ CT) i) (hc2 : ∀ j ∈ CS ∪ CT, 2 ≤ cdeg A (RS ∪ RT) j) :
    IHBound A (RS ∪ RT) (CS ∪ CT) cStar ∨ IsMemberPart A (RS ∪ RT) (CS ∪ CT) := by
  obtain ⟨n2, eR, eC, G2, hG2, hX⟩ := hm.exists_eq
  set eH := sumEnum zr h.hzr eR h.hR with heH
  set eH' := sumEnum zc h.hzc eC h.hC with heH'
  set F : Matrix (Fin (n1 + n2)) (Fin (n1 + n2)) ℕ := Matrix.of fun k l => A (eH k) (eH' l)
    with hF
  have hmemR : ∀ k, (eH k : ι) ∈ RS ∪ RT := fun k => (eH k).2
  have hmemC : ∀ l, (eH' l : κ) ∈ CS ∪ CT := fun l => (eH' l).2
  have hzR : ∀ a, zr a ∈ RS := fun a => h.hzr ▸ mem_map_of_mem zr (mem_univ a)
  have hzC : ∀ a, zc a ∈ CS := fun a => h.hzc ▸ mem_map_of_mem zc (mem_univ a)
  have hF01 : IsZeroOne F := fun k l => h.h01 _ (hmemR k) _ (hmemC l)
  have hFC4 : IsC4Free F := by
    intro i₁ i₂ hi j₁ j₂ hj
    exact h.hC4 _ (hmemR i₁) _ (hmemR i₂) (fun e => hi (eH.injective (Subtype.ext e))) _
      (hmemC j₁) _ (hmemC j₂) (fun e => hj (eH'.injective (Subtype.ext e)))
  have Fcc : ∀ a b, F (Fin.castAdd n2 a) (Fin.castAdd n2 b) = A (zr a) (zc b) := by
    intro a b; simp [hF, heH, heH']
  have Fcn : ∀ a c, F (Fin.castAdd n2 a) (Fin.natAdd n1 c) = A (zr a) (eC c) := by
    intro a c; simp [hF, heH, heH']
  have Fnc : ∀ r b, F (Fin.natAdd n1 r) (Fin.castAdd n2 b) = A (eR r) (zc b) := by
    intro r b; simp [hF, heH, heH']
  have Fnn : ∀ r c, F (Fin.natAdd n1 r) (Fin.natAdd n1 c) = A (eR r) (eC c) := by
    intro r c; simp [hF, heH, heH']
  -- the cut edges of `H` are those of `F`
  set φP : Fin n1 × Fin n2 ↪ ι × κ := ⟨fun x => (zr x.1, (eC x.2 : κ)), fun x y hxy => by
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (zr.injective hxy.1) (eC.injective (Subtype.ext hxy.2))⟩ with hφP
  set φQ : Fin n2 × Fin n1 ↪ ι × κ := ⟨fun x => ((eR x.1 : ι), zc x.2), fun x y hxy => by
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (eR.injective (Subtype.ext hxy.1)) (zc.injective hxy.2)⟩ with hφQ
  have hedges : (realCfg A RS RT CS CT OR OC).edges = (cutP F).map φP ∪ (cutQ F).map φQ := by
    ext ⟨i, j⟩
    simp only [Cfg.edges, realCfg, mem_filter, cutPairs, mem_union, mem_product, mem_map]
    constructor
    · rintro ⟨⟨hi, hj⟩ | ⟨hi, hj⟩, hA⟩
      · rw [h.hzr] at hi
        obtain ⟨a, -, rfl⟩ := mem_map.mp hi
        left
        refine ⟨(a, eC.symm ⟨j, h.hOC hj⟩), ?_, by simp [hφP]⟩
        simp only [cutP, mem_filter, mem_univ, true_and, Fcn, Equiv.apply_symm_apply]
        exact hA
      · rw [h.hzc] at hj
        obtain ⟨b, -, rfl⟩ := mem_map.mp hj
        right
        refine ⟨(eR.symm ⟨i, h.hOR hi⟩, b), ?_, by simp [hφQ]⟩
        simp only [cutQ, mem_filter, mem_univ, true_and, Fnc, Equiv.apply_symm_apply]
        exact hA
    · rintro (⟨⟨a, c⟩, hx, hxe⟩ | ⟨⟨r, b⟩, hx, hxe⟩)
      · simp only [hφP, Function.Embedding.coeFn_mk, Prod.mk.injEq] at hxe
        obtain ⟨rfl, rfl⟩ := hxe
        simp only [cutP, mem_filter, mem_univ, true_and, Fcn] at hx
        refine ⟨Or.inl ⟨hzR a, (h.hOCe _ (eC c).2).mpr ⟨zr a, hzR a, hx⟩⟩, hx⟩
      · simp only [hφQ, Function.Embedding.coeFn_mk, Prod.mk.injEq] at hxe
        obtain ⟨rfl, rfl⟩ := hxe
        simp only [cutQ, mem_filter, mem_univ, true_and, Fnc] at hx
        refine ⟨Or.inr ⟨(h.hORe _ (eR r).2).mpr ⟨zc b, hzC b, hx⟩, hzC b⟩, hx⟩
  have hdisj : Disjoint ((cutP F).map φP) ((cutQ F).map φQ) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨⟨a, c⟩, -, rfl⟩ := mem_map.mp hx
    obtain ⟨⟨r, b⟩, -, he⟩ := mem_map.mp hx'
    simp only [hφP, hφQ, Function.Embedding.coeFn_mk, Prod.mk.injEq] at he
    exact disjoint_left.mp h.hR (hzR a) (he.1 ▸ (eR r).2)
  have hk : (cutP F).card + (cutQ F).card = 2 ∨ (cutP F).card + (cutQ F).card = 3 := by
    have := h.hk
    rwa [hedges, card_union_of_disjoint hdisj, card_map, card_map] at this
  have hOC' : ((cutP F).image Prod.snd).map ⟨fun c => (eC c : κ), fun c c' hc =>
      eC.injective (Subtype.ext hc)⟩ = OC := by
    ext j
    simp only [mem_map, mem_image, Function.Embedding.coeFn_mk, cutP, mem_filter, mem_univ,
      true_and, Prod.exists, exists_and_right, exists_eq_right, Fcn]
    constructor
    · rintro ⟨c, ⟨a, ha⟩, rfl⟩
      exact (h.hOCe _ (eC c).2).mpr ⟨zr a, hzR a, ha⟩
    · intro hj
      obtain ⟨z, hz, hA⟩ := (h.hOCe j (h.hOC hj)).mp hj
      rw [h.hzr] at hz
      obtain ⟨a, -, rfl⟩ := mem_map.mp hz
      exact ⟨eC.symm ⟨j, h.hOC hj⟩, ⟨a, by simpa using hA⟩, by simp⟩
  have hOR' : ((cutQ F).image Prod.fst).map ⟨fun r => (eR r : ι), fun r r' hr =>
      eR.injective (Subtype.ext hr)⟩ = OR := by
    ext i
    simp only [mem_map, mem_image, Function.Embedding.coeFn_mk, cutQ, mem_filter, mem_univ,
      true_and, Prod.exists, exists_and_right, exists_eq_right, Fnc]
    constructor
    · rintro ⟨r, ⟨b, hb⟩, rfl⟩
      exact (h.hORe _ (eR r).2).mpr ⟨zc b, hzC b, hb⟩
    · intro hi
      obtain ⟨z, hz, hA⟩ := (h.hORe i (h.hOR hi)).mp hi
      rw [h.hzc] at hz
      obtain ⟨b, -, rfl⟩ := mem_map.mp hz
      exact ⟨eR.symm ⟨i, h.hOR hi⟩, ⟨b, by simpa using hA⟩, by simp⟩
  have hnb' : ((cutP F).image Prod.snd).card + ((cutQ F).image Prod.fst).card ≤ pjNblk n1 := by
    have e1 := congrArg Finset.card hOC'
    have e2 := congrArg Finset.card hOR'
    rw [card_map] at e1 e2
    omega
  -- degrees
  have hrow : ∀ k, rowDeg F k = rdeg A (CS ∪ CT) (eH k) :=
    rowDeg_of_enum A eH eH' h.h01
  have hcol : ∀ l, colDeg F l = cdeg A (RS ∪ RT) (eH' l) :=
    colDeg_of_enum A eH eH' h.h01
  have hdP : ∀ x ∈ cutP F, 3 ≤ colDeg F (Fin.natAdd n1 x.2) := by
    rintro ⟨a, c⟩ hx
    simp only [cutP, mem_filter, mem_univ, true_and, Fcn] at hx
    rw [hcol, sumEnum_natAdd]
    exact h.hdC _ ((h.hOCe _ (eC c).2).mpr ⟨zr a, hzR a, hx⟩)
  have hdQ : ∀ x ∈ cutQ F, 3 ≤ rowDeg F (Fin.natAdd n1 x.1) := by
    rintro ⟨r, b⟩ hx
    simp only [cutQ, mem_filter, mem_univ, true_and, Fnc] at hx
    rw [hrow, sumEnum_natAdd]
    exact h.hdR _ ((h.hORe _ (eR r).2).mpr ⟨zc b, hzC b, hx⟩)
  have hr2' : ∀ i, 2 ≤ rowDeg F i := fun k => by rw [hrow]; exact hr2 _ (hmemR k)
  have hc2' : ∀ j, 2 ≤ colDeg F j := fun l => by rw [hcol]; exact hc2 _ (hmemC l)
  -- the pair-frame closure
  have key : hRatio F ≤ cStar ∨ ∃ G ∈ membersOfSize (n1 + n2),
      ∃ σ τ : Fin (n1 + n2) → Fin (n1 + n2), ∃ tr : Bool, IsoBy F G σ τ tr := by
    have hZ : ∀ i j, F (Fin.castAdd n2 i) (Fin.castAdd n2 j) =
        if tr then G1 ((Equiv.refl _) j) ((Equiv.refl _) i) else
          G1 ((Equiv.refl _) i) ((Equiv.refl _) j) := fun i j => by
      rw [Fcc, hG]; rfl
    rcases hX with hX | hX
    · exact pairjoin_closure_member G1 hG1 G2 hG2 F hF01 hFC4 (Equiv.refl _) (Equiv.refl _) tr hZ
        (Equiv.refl _) (Equiv.refl _) false (fun i j => by rw [Fnn, hX]; rfl) hk hnb' hdP hdQ
        hr2' hc2'
    · exact pairjoin_closure_member G1 hG1 G2 hG2 F hF01 hFC4 (Equiv.refl _) (Equiv.refl _) tr hZ
        (Equiv.refl _) (Equiv.refl _) true (fun i j => by rw [Fnn, hX]; rfl) hk hnb' hdP hdQ
        hr2' hc2'
  rcases key with hle | ⟨G, hG', σ, τ, tr', hiso⟩
  · left
    exact (IHBound_of_reindex A (RS ∪ RT) (CS ∪ CT) (n1 + n2) eH eH' h.h01).mono hle
  · right
    exact ⟨n1 + n2, eH, eH', G, hG', σ, τ, tr', hiso⟩

end P4

end PairJoin

end ABW
