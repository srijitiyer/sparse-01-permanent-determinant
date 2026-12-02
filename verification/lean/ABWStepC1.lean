import ABWCoverage

/-!
# Milestone 7: the 𝒞₁ step — leaves (P1) and cycles (P2)

* **Transposition** (`bPrime_transpose`, `IHBelow.transpose`): b′, the size and the induction
  hypothesis are invariant under exchanging rows and columns, so a rule may be applied to the
  transposed graph.
* **Component count** (`card_comps_le_bdry`): if `H` is connected and `X ⊊ H`, every component of
  `X` contains a vertex adjacent in `H` to a vertex outside `X` (`reach_exit`), so `X` has at most
  as many components as such boundary vertices. With `bComp ≤ hE` (`bComp_le_hE`) this bounds
  `b′(X) ≤ hE^{#components}` (`bPrime_le_pow`). This is the graph half of the component counts
  used by P1, P3 and P4\* (`Cut.Cfg.prod_le_mult`).
* **Real-graph bridge for the leaf closure** (`leaf_closure_real`, via `enumLast`).
* **P1** (`step_leaf`, `step_leaf_col`): a leaf `x` with neighbour `y` of degree `d`. If `d = 1`,
  `H = K₂` is a member. If `d = 2`, the child is connected: a member is handled by the leaf
  closure, a non-member by `leaf_rule_nonexc`. If `d ≥ 3`, the child has at most `d - 1`
  components, so `b′ ≤ hE^{d-1}`, and the factor is `≤ 0.9124 c*` (`leaf_factor_exc`).
* **P2** (`step_cycle`): `C₄` is excluded, `C₆` and `C₈` are members (`cycMat_two_iso`,
  `cycMat_three_iso`), longer cycles satisfy `cycle_rule`.
* **The 𝒞₁ step** (`connStep_C1`): unbalanced graphs have `pm = 0`; in a balanced connected graph
  every degree is `≥ 1`; leaves are P1; otherwise the coverage lemma gives a cycle (P2) or a
  thread. The thread cases (P3–P7, with P4\* and P6 first) are the hypothesis `C1ThreadStep`.
* **Theorem A from the remaining steps** (`theoremA_of_steps`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

/-! ### Transposition -/

section Transpose

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

theorem gReach_swap_iff {u v : ι ⊕ κ} :
    GReach (fun j i => A i j) C R u.swap v.swap ↔ GReach A R C u v := by
  constructor
  · intro h
    have := h.swap
    simpa using this
  · exact fun h => h.swap

theorem compR_swap (v : ι ⊕ κ) : compR (fun j i => A i j) C R v.swap = compC A R C v := by
  ext j
  rw [mem_compR, mem_compC, show (Sum.inl j : κ ⊕ ι) = (Sum.inr j : ι ⊕ κ).swap from rfl,
    gReach_swap_iff]

theorem compC_swap (v : ι ⊕ κ) : compC (fun j i => A i j) C R v.swap = compR A R C v := by
  ext i
  rw [mem_compC, mem_compR, show (Sum.inr i : κ ⊕ ι) = (Sum.inl i : ι ⊕ κ).swap from rfl,
    gReach_swap_iff]

theorem comps_transpose : comps (fun j i => A i j) C R = (comps A R C).image Prod.swap := by
  ext Y
  rw [mem_comps, mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(compR A R C w.swap, compC A R C w.swap),
      mem_comps.mpr ⟨w.swap, mem_vset_swap.2 hw, rfl⟩, ?_⟩
    have e1 := compR_swap (A := A) (R := R) (C := C) w.swap
    have e2 := compC_swap (A := A) (R := R) (C := C) w.swap
    rw [Sum.swap_swap] at e1 e2
    rw [Prod.swap_prod_mk, e1, e2]
  · rintro ⟨Y', hY', rfl⟩
    obtain ⟨v, hv, rfl⟩ := mem_comps.mp hY'
    exact ⟨v.swap, mem_vset_swap.2 hv, by rw [compR_swap, compC_swap]; rfl⟩

theorem IsMemberPart.transpose (h : IsMemberPart A R C) : IsMemberPart (fun j i => A i j) C R := by
  obtain ⟨n, eR, eC, G, hG, σ, τ, tr, hσ, hτ, hF⟩ := h
  refine ⟨n, eC, eR, G, hG, τ, σ, !tr, hτ, hσ, fun i j => ?_⟩
  have := hF j i
  cases tr <;> simpa using this

theorem isMemberPart_transpose :
    IsMemberPart (fun j i => A i j) C R ↔ IsMemberPart A R C :=
  ⟨fun h => h.transpose, fun h => h.transpose⟩

theorem hasLow_transpose : HasLow (fun j i => A i j) C R ↔ HasLow A R C := Or.comm

theorem classBound_transpose : classBound (fun j i => A i j) C R = classBound A R C := by
  unfold classBound
  by_cases h : HasLow A R C
  · rw [if_pos (hasLow_transpose.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hasLow_transpose.1 h')), if_neg h]

theorem bComp_transpose : bComp (fun j i => A i j) C R = bComp A R C := by
  unfold bComp
  rw [Psi_transpose, permSub_transpose (S := ℕ) A R C, classBound_transpose]
  by_cases h : IsMemberPart A R C
  · rw [if_pos (isMemberPart_transpose.2 h), if_pos h]
  · rw [if_neg (fun h' => h (isMemberPart_transpose.1 h')), if_neg h]

theorem bPrime_transpose : bPrime (fun j i => A i j) C R = bPrime A R C := by
  unfold bPrime
  rw [comps_transpose, prod_image (fun x _ y _ e => Prod.swap_injective e)]
  exact prod_congr rfl fun Y _ => bComp_transpose

theorem edgeCount_transpose : edgeCount (fun j i => A i j) C R = edgeCount A R C := by
  unfold edgeCount
  refine card_bij (fun e _ => e.swap) (fun e he => ?_) (fun e₁ _ e₂ _ h => ?_) (fun e he => ?_)
  · simp only [mem_filter, mem_product] at he ⊢
    exact ⟨⟨he.1.2, he.1.1⟩, he.2⟩
  · exact Prod.swap_injective h
  · refine ⟨e.swap, ?_, Prod.swap_swap e⟩
    simp only [mem_filter, mem_product] at he ⊢
    exact ⟨⟨he.1.2, he.1.1⟩, he.2⟩

theorem gsize_transpose : gsize (fun j i => A i j) C R = gsize A R C := by
  unfold gsize; rw [edgeCount_transpose]; ring

theorem IHBelow.transpose {N : ℕ} (h : IHBelow ι κ N) : IHBelow κ ι N := by
  intro B R' C' hlt h01 hC4
  have := h (fun i j => B j i) C' R' (by rw [gsize_transpose]; exact hlt) h01.transpose
    hC4.transpose
  rw [bPrime_transpose] at this
  exact IHBound_transpose.1 this

end Transpose

/-! ### Counting components -/

section Count

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

theorem gAdj_of_mem {R' : Finset ι} {C' : Finset κ} {b c : ι ⊕ κ} (hb : b ∈ vset R' C')
    (hc : c ∈ vset R' C') (h : GAdj A R C b c) : GAdj A R' C' b c := by
  cases b with
  | inl i => cases c with
    | inl i' => exact (h : False).elim
    | inr j => exact ⟨inl_mem_disjSum.mp hb, inr_mem_disjSum.mp hc, h.2.2⟩
  | inr j => cases c with
    | inl i => exact ⟨inl_mem_disjSum.mp hc, inr_mem_disjSum.mp hb, h.2.2⟩
    | inr j' => exact (h : False).elim

/-- **Leaving a part.** A path of `H` from a vertex of the part `X = (R', C')` stays in `X`, or
some vertex of `X` reachable inside `X` is adjacent in `H` to a vertex outside `X`. -/
theorem reach_exit {R' : Finset ι} {C' : Finset κ} {v w : ι ⊕ κ} (hv : v ∈ vset R' C')
    (h : GReach A R C v w) :
    (w ∈ vset R' C' ∧ GReach A R' C' v w) ∨
      ∃ u ∈ vset R' C', GReach A R' C' v u ∧ ∃ t, t ∉ vset R' C' ∧ GAdj A R C u t := by
  induction h with
  | refl => exact Or.inl ⟨hv, Relation.ReflTransGen.refl⟩
  | @tail b c _ hadj ih =>
    rcases ih with ⟨hb, hrb⟩ | hex
    · by_cases hc : c ∈ vset R' C'
      · exact Or.inl ⟨hc, hrb.tail (gAdj_of_mem hb hc hadj)⟩
      · exact Or.inr ⟨b, hb, hrb, c, hc, hadj⟩
    · exact Or.inr hex

open Classical in
/-- The vertices of the part `(R', C')` adjacent in `H` to a vertex outside the part. -/
noncomputable def bdry (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (R' : Finset ι)
    (C' : Finset κ) : Finset (ι ⊕ κ) :=
  (vset R' C').filter fun u => ∃ t, t ∉ vset R' C' ∧ GAdj A R C u t

theorem mem_bdry {R' : Finset ι} {C' : Finset κ} {u : ι ⊕ κ} :
    u ∈ bdry A R C R' C' ↔ u ∈ vset R' C' ∧ ∃ t, t ∉ vset R' C' ∧ GAdj A R C u t := by
  classical
  unfold bdry; exact mem_filter

/-- **The component count.** If `H` is connected and the part `X = (R', C')` misses a vertex of
`H`, then `X` has at most as many components as boundary vertices. -/
theorem card_comps_le_bdry (hconn : IsConn A R C) {R' : Finset ι} {C' : Finset κ}
    (hR : R' ⊆ R) (hC : C' ⊆ C) {w : ι ⊕ κ} (hw : w ∈ vset R C) (hw' : w ∉ vset R' C') :
    (comps A R' C').card ≤ (bdry A R C R' C').card := by
  have hsub : comps A R' C' ⊆
      (bdry A R C R' C').image (fun u => (compR A R' C' u, compC A R' C' u)) := by
    intro Y hY
    obtain ⟨v, hv, rfl⟩ := mem_comps.mp hY
    have hvH : v ∈ vset R C := disjSum_mono hR hC hv
    rcases reach_exit hv (hconn.2 v hvH w hw) with ⟨hwX, _⟩ | ⟨u, hu, hvu, t, ht, hadj⟩
    · exact absurd hwX hw'
    · refine mem_image.mpr ⟨u, mem_bdry.mpr ⟨hu, t, ht, hadj⟩, ?_⟩
      obtain ⟨e1, e2⟩ := comp_eq_of_reach hvu
      rw [e1, e2]
  exact (card_le_card hsub).trans card_image_le

/-- Every member has `h ≤ hE`. -/
theorem members_hRatio_le_hE (n : ℕ) (G : Matrix (Fin n) (Fin n) ℕ) (hG : G ∈ membersOfSize n) :
    hRatio G ≤ hE := by
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n
    · simp [membersOfSize] at hG
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG; exact E01_facts.hRatio_le_hE
    · simp [membersOfSize] at hG
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG; exact E02_facts.hRatio_le_hE
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [E03_facts.hRatio_le_hE, E04_facts.hRatio_le_hE, E05_facts.hRatio_le_hE]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [E06_facts.hRatio_le_hE, E07_facts.hRatio_le_hE, E08_facts.hRatio_le_hE]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [E09_facts.hRatio_le_hE, E10_facts.hRatio_le_hE, E11_facts.hRatio_le_hE]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [E12_facts.hRatio_le_hE, E13_facts.hRatio_le_hE, E14_facts.hRatio_le_hE]
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG; exact E15_facts.hRatio_le_hE
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    exact absurd hG (by simp [membersOfSize])

/-- The bound of a member part is its ratio `h(Y)`. -/
theorem bComp_member_eq {n : ℕ} (eR : Fin n ≃ R) (eC : Fin n ≃ C) (h01 : ZeroOneOn A R C) :
    ((permSub A R C : ℕ) : ℝ) / Psi A R C = hRatio (Matrix.of fun k l => A (eR k) (eC l)) := by
  rw [permSub_eq_permanent A R C n eR eC, Psi_eq_Ψ A R C n eR eC h01]; rfl

theorem bComp_le_hE (h01 : ZeroOneOn A R C) : bComp A R C ≤ hE := by
  by_cases hm : IsMemberPart A R C
  · rw [bComp_of_member hm]
    obtain ⟨n, eR, eC, G, hG, σ, τ, tr, hiso⟩ := hm
    rw [bComp_member_eq eR eC h01, hRatio_of_isoBy hiso]
    exact members_hRatio_le_hE n G hG
  · rw [bComp_of_not_member hm]; exact classBound_le_one.trans Cut.one_le_hE

theorem bPrime_nonneg : 0 ≤ bPrime A R C := prod_nonneg fun _ _ => bComp_nonneg

/-- `b′ ≤ hE^{#components}`. -/
theorem bPrime_le_pow (h01 : ZeroOneOn A R C) : bPrime A R C ≤ hE ^ (comps A R C).card := by
  unfold bPrime
  calc ∏ Y ∈ comps A R C, bComp A Y.1 Y.2 ≤ ∏ _Y ∈ comps A R C, hE :=
        prod_le_prod (fun Y _ => bComp_nonneg) (fun Y hY =>
          bComp_le_hE (h01.mono (comps_subset hY).1 (comps_subset hY).2))
    _ = hE ^ (comps A R C).card := prod_const _

/-- A nonempty part covered by a single component is connected. -/
theorem isConn_of_card_comps_le_one {R' : Finset ι} {C' : Finset κ}
    (hne : (vset R' C').Nonempty) (h1 : (comps A R' C').card ≤ 1) : IsConn A R' C' := by
  obtain ⟨v, hv⟩ := hne
  have hY : (compR A R' C' v, compC A R' C' v) ∈ comps A R' C' := mem_comps.mpr ⟨v, hv, rfl⟩
  have hsing : comps A R' C' = {(compR A R' C' v, compC A R' C' v)} :=
    (card_le_one_iff_subset_singleton.mp h1).elim fun Y hY' => by
      rw [Finset.eq_singleton_iff_unique_mem]
      exact ⟨hY, fun Z hZ => (mem_singleton.mp (hY' hZ)).trans (mem_singleton.mp (hY' hY)).symm⟩
  have hRe : compR A R' C' v = R' := by
    have := (comps_biUnion_fst (A := A) (R := R') (C := C'))
    rw [hsing, singleton_biUnion] at this; exact this
  have hCe : compC A R' C' v = C' := by
    have := (comps_biUnion_snd (A := A) (R := R') (C := C'))
    rw [hsing, singleton_biUnion] at this; exact this
  have := isConn_comp (A := A) hv
  rwa [hRe, hCe] at this

end Count

/-! ### The leaf rule (P1) -/

section Leaf

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- An enumeration of `S` by `Fin (n + 1)` extending one of `S.erase a`, with `a` last. -/
theorem exists_enumLast {α : Type*} [DecidableEq α] {S : Finset α} {n : ℕ} {a : α} (ha : a ∈ S)
    (e : Fin n ≃ S.erase a) :
    ∃ e' : Fin (n + 1) ≃ S, (e' (Fin.last n) : α) = a ∧ ∀ k, (e' k.castSucc : α) = e k := by
  let f : Fin (n + 1) → S := Fin.lastCases ⟨a, ha⟩ (fun k => ⟨e k, mem_of_mem_erase (e k).2⟩)
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      induction x using Fin.lastCases with
      | last =>
        induction y using Fin.lastCases with
        | last => rfl
        | cast l =>
          simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc, Subtype.mk.injEq] at hxy
          exact absurd hxy.symm (ne_of_mem_erase (e l).2)
      | cast k =>
        induction y using Fin.lastCases with
        | last =>
          simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc, Subtype.mk.injEq] at hxy
          exact absurd hxy (ne_of_mem_erase (e k).2)
        | cast l =>
          simp only [f, Fin.lastCases_castSucc, Subtype.mk.injEq] at hxy
          rw [e.injective (Subtype.ext hxy)]
    · rintro ⟨s, hs⟩
      by_cases h : s = a
      · subst h; exact ⟨Fin.last n, by simp [f]⟩
      · refine ⟨(e.symm ⟨s, mem_erase.mpr ⟨h, hs⟩⟩).castSucc, ?_⟩
        simp [f]
  exact ⟨Equiv.ofBijective f hf, by simp [f], fun k => by simp [f]⟩

/-- **The leaf closure for a real graph.** If `x` is a leaf with neighbour `y`, `y` has another
neighbour, and `H - x - y` is a member part, then `pm(H) ≤ c* Ψ(H)` or `H` is a member part. -/
theorem leaf_closure_real {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} (h01 : ZeroOneOn A R C)
    (hC4 : C4FreeOn A R C) {x : ι} {y : κ} (hx : x ∈ R) (hy : y ∈ C) (hxy : A x y ≠ 0)
    (hleaf : ∀ j ∈ C, j ≠ y → A x j = 0) (hS : ∃ i ∈ R, i ≠ x ∧ A i y ≠ 0)
    (hm : IsMemberPart A (R.erase x) (C.erase y)) :
    IHBound A R C cStar ∨ IsMemberPart A R C := by
  obtain ⟨n, eR, eC, G, hG, hX⟩ := hm.exists_eq
  obtain ⟨eR', hR1, hR2⟩ := exists_enumLast hx eR
  obtain ⟨eC', hC1, hC2⟩ := exists_enumLast hy eC
  set F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ := Matrix.of fun k l => A (eR' k) (eC' l) with hF
  have hmemR : ∀ k, (eR' k : ι) ∈ R := fun k => (eR' k).2
  have hmemC : ∀ l, (eC' l : κ) ∈ C := fun l => (eC' l).2
  have hF01 : IsZeroOne F := fun k l => h01 _ (hmemR k) _ (hmemC l)
  have hFC4 : IsC4Free F := by
    intro i₁ i₂ hi j₁ j₂ hj
    exact hC4 _ (hmemR i₁) _ (hmemR i₂) (fun e => hi (eR'.injective (Subtype.ext e))) _
      (hmemC j₁) _ (hmemC j₂) (fun e => hj (eC'.injective (Subtype.ext e)))
  have hleafF : ∀ j, F (Fin.last n) j = if j = Fin.last n then 1 else 0 := by
    intro j
    induction j using Fin.lastCases with
    | last =>
      simp only [hF, Matrix.of_apply, hR1, hC1, if_true]
      have := h01 x hx y hy; omega
    | cast l =>
      simp only [hF, Matrix.of_apply, hR1, hC2, Fin.castSucc_ne_last, if_false]
      exact hleaf _ (mem_of_mem_erase (eC l).2) (ne_of_mem_erase (eC l).2)
  have hSF : ∃ i : Fin n, F i.castSucc (Fin.last n) ≠ 0 := by
    obtain ⟨i, hi, hix, hA⟩ := hS
    refine ⟨eR.symm ⟨i, mem_erase.mpr ⟨hix, hi⟩⟩, ?_⟩
    simp only [hF, Matrix.of_apply, hR2, hC1, Equiv.apply_symm_apply]
    exact hA
  have key : hRatio F ≤ cStar ∨ ∃ G' ∈ membersOfSize (n + 1),
      ∃ σ' τ' : Fin (n + 1) → Fin (n + 1), ∃ tr' : Bool, IsoBy F G' σ' τ' tr' := by
    rcases hX with hX | hX
    · exact leaf_closure_member G hG F hF01 hFC4 hleafF hSF (Equiv.refl _) (Equiv.refl _) false
        (fun i j => by simp [hF, hR2, hC2, hX])
    · exact leaf_closure_member G hG F hF01 hFC4 hleafF hSF (Equiv.refl _) (Equiv.refl _) true
        (fun i j => by simp [hF, hR2, hC2, hX, Matrix.transpose_apply])
  rcases key with hle | ⟨G', hG', σ, τ, tr', hiso⟩
  · exact Or.inl ((IHBound_of_reindex A R C (n + 1) eR' eC' h01).mono hle)
  · exact Or.inr ⟨n + 1, eR', eC', G', hG', σ, τ, tr', hiso⟩

/-- The leaf factor with an exceptional child: for `d ≥ 3`, a child bound `≤ hE^{d-1}` gives
`≤ 0.9124 c*` (worst `d = 3`). -/
theorem leaf_factor_exc {d : ℕ} (hd : 3 ≤ d) {P B : ℝ} (hP0 : 0 ≤ P) (hP : P ≤ θ₀ ^ (d - 1))
    (hB0 : 0 ≤ B) (hB : B ≤ hE ^ (d - 1)) : μ⁻¹ ^ 2 / (ψ 1 * ψ d) * P * B ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  have hψd := ψ_pos d
  have hE0 : (0 : ℝ) ≤ hE := by norm_num [hE]
  have hq : 0 ≤ μ⁻¹ ^ 2 / (ψ 1 * ψ d) := div_nonneg (by positivity) (mul_pos (ψ_pos 1) hψd).le
  have h1 : μ⁻¹ ^ 2 / (ψ 1 * ψ d) * P * B ≤ μ⁻¹ ^ 2 / (ψ 1 * ψ d) * θ₀ ^ (d - 1) * hE ^ (d - 1) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hP hq) hB hB0 (mul_nonneg hq (by positivity))
  have h2 : μ⁻¹ ^ 2 / (ψ 1 * ψ d) * θ₀ ^ (d - 1) * hE ^ (d - 1) =
      μ⁻¹ ^ 2 / θ ^ 2 * (θ₀ ^ (2 * d - 4) * hE ^ (d - 1)) := by
    rw [← θ₀_pow_div_ψ hd, ψ_one]; ring
  have h3 : θ₀ ^ (2 * d - 4) * hE ^ (d - 1) ≤ θ₀ ^ 2 * hE ^ 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
    rw [show 2 * (k + 3) - 4 = 2 * k + 2 by omega, show k + 3 - 1 = k + 2 by omega]
    have e : θ₀ ^ (2 * k + 2) * hE ^ (k + 2) = (θ₀ ^ 2 * hE) ^ k * (θ₀ ^ 2 * hE ^ 2) := by ring
    rw [e]
    calc (θ₀ ^ 2 * hE) ^ k * (θ₀ ^ 2 * hE ^ 2) ≤ 1 * (θ₀ ^ 2 * hE ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) Cut.θ₀_sq_mul_hE_le_one)
            (by positivity)
      _ = θ₀ ^ 2 * hE ^ 2 := one_mul _
  have h4 : μ⁻¹ ^ 2 / θ ^ 2 * (θ₀ ^ 2 * hE ^ 2) =
      3 * θ ^ 2 * θ₀ ^ 2 / μ ^ 4 * hE ^ 2 * cStar := by
    rw [cStar]; field_simp; ring
  have h5 : 3 * θ ^ 2 * θ₀ ^ 2 / μ ^ 4 * hE ^ 2 ≤ 1 :=
    calc 3 * θ ^ 2 * θ₀ ^ 2 / μ ^ 4 * hE ^ 2 ≤ 0.74975 * hE ^ 2 :=
          mul_le_mul_of_nonneg_right leaf_three_high (by positivity)
      _ ≤ 1 := by norm_num [hE]
  calc μ⁻¹ ^ 2 / (ψ 1 * ψ d) * P * B
      ≤ μ⁻¹ ^ 2 / θ ^ 2 * (θ₀ ^ (2 * d - 4) * hE ^ (d - 1)) := h1.trans h2.le
    _ ≤ μ⁻¹ ^ 2 / θ ^ 2 * (θ₀ ^ 2 * hE ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (div_nonneg (by positivity) (by positivity))
    _ = 3 * θ ^ 2 * θ₀ ^ 2 / μ ^ 4 * hE ^ 2 * cStar := h4
    _ ≤ 1 * cStar := mul_le_mul_of_nonneg_right h5 hcs.le
    _ = cStar := one_mul _

/-- `K₂` is a member part. -/
theorem isMemberPart_K2 {A : ι → κ → ℕ} {x : ι} {y : κ} (hxy : A x y = 1) :
    IsMemberPart A {x} {y} := by
  refine ⟨1, ⟨fun _ => ⟨x, mem_singleton_self x⟩, fun _ => 0, fun _ => Subsingleton.elim _ _,
      fun ⟨i, hi⟩ => by rw [mem_singleton] at hi; subst hi; rfl⟩,
    ⟨fun _ => ⟨y, mem_singleton_self y⟩, fun _ => 0, fun _ => Subsingleton.elim _ _,
      fun ⟨j, hj⟩ => by rw [mem_singleton] at hj; subst hj; rfl⟩,
    E01, by simp [membersOfSize], id, id, false, Function.injective_id,
    Function.injective_id, fun i j => ?_⟩
  fin_cases i; fin_cases j
  simp [E01, hxy]

/-- **Rule P1 in the induction**: a leaf `x` (a row) with neighbour `y`. -/
theorem step_leaf {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} (h01 : ZeroOneOn A R C)
    (hC4 : C4FreeOn A R C) (hconn : IsConn A R C) (hnm : ¬ IsMemberPart A R C)
    (IH : IHBelow ι κ (gsize A R C)) {x : ι} {y : κ} (hx : x ∈ R) (hy : y ∈ C)
    (hxy : A x y ≠ 0) (hleaf : ∀ j ∈ C, j ≠ y → A x j = 0) : IHBound A R C cStar := by
  have hxy1 : A x y = 1 := by have := h01 x hx y hy; omega
  -- the child `X = H - x - y`
  have hXR : R.erase x ⊆ R := erase_subset _ _
  have hXC : C.erase y ⊆ C := erase_subset _ _
  have hIH := IH A (R.erase x) (C.erase y) (gsize_lt hXR hXC (Or.inl (erase_ssubset hx).ne))
    (h01.mono hXR hXC) (hC4.mono hXR hXC)
  -- the neighbours of `y` other than `x`
  set N := (R.erase x).filter (fun i => A i y ≠ 0) with hN
  have hcardN : N.card = cdeg A R y - 1 := by
    rw [hN]; unfold cdeg; rw [filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hx, hxy⟩)]
  -- the boundary of `X` lies in `N`
  have hbdry : (bdry A R C (R.erase x) (C.erase y)).card ≤ N.card := by
    rw [← card_map (Function.Embedding.inl : ι ↪ ι ⊕ κ)]
    refine card_le_card fun u hu => ?_
    obtain ⟨huX, t, ht, hadj⟩ := mem_bdry.mp hu
    have htH := hadj.mem.2
    cases u with
    | inl i =>
      cases t with
      | inl i' => exact (hadj : False).elim
      | inr j =>
        have hj : j = y := by
          refine Classical.byContradiction fun hne => ?_
          exact ht (inr_mem_disjSum.mpr (mem_erase.mpr ⟨hne, inr_mem_disjSum.mp htH⟩))
        subst hj
        exact mem_map_of_mem _ (mem_filter.mpr ⟨inl_mem_disjSum.mp huX, hadj.2.2⟩)
    | inr j =>
      cases t with
      | inl i =>
        exfalso
        have hi : i = x := by
          refine Classical.byContradiction fun hne => ?_
          exact ht (inl_mem_disjSum.mpr (mem_erase.mpr ⟨hne, inl_mem_disjSum.mp htH⟩))
        subst hi
        have hjX := inr_mem_disjSum.mp huX
        exact hadj.2.2 (hleaf j (mem_of_mem_erase hjX) (ne_of_mem_erase hjX))
      | inr j' => exact (hadj : False).elim
  have hcomps : (comps A (R.erase x) (C.erase y)).card ≤ cdeg A R y - 1 :=
    (card_comps_le_bdry hconn hXR hXC (w := .inl x) (inl_mem_disjSum.mpr hx)
      (fun h => by simp at h)).trans (hbdry.trans hcardN.le)
  have hdy1 : 1 ≤ cdeg A R y := by
    unfold cdeg; exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hxy⟩⟩
  rcases Nat.lt_or_ge (cdeg A R y) 2 with hd1 | hd2
  · -- `deg y = 1`: `H = K₂`
    exfalso
    have hNe : N = ∅ := card_eq_zero.mp (by omega)
    have hsub : ∀ w ∈ vset R C, w ∈ vset ({x} : Finset ι) ({y} : Finset κ) := by
      intro w hw
      refine Classical.byContradiction fun hw' => ?_
      rcases reach_exit (R' := {x}) (C' := {y}) (inl_mem_disjSum.mpr (mem_singleton_self x))
        (hconn.2 _ (inl_mem_disjSum.mpr hx) w hw) with ⟨hwX, _⟩ | ⟨u, hu, _, t, ht, hadj⟩
      · exact hw' hwX
      · cases u with
        | inl i =>
          rw [inl_mem_disjSum, mem_singleton] at hu; subst hu
          cases t with
          | inl i' => exact (hadj : False)
          | inr j =>
            have hj : j = y := by
              refine Classical.byContradiction fun hne => ?_; exact hadj.2.2 (hleaf j hadj.2.1 hne)
            exact ht (by rw [hj]; exact inr_mem_disjSum.mpr (mem_singleton_self y))
        | inr j =>
          rw [inr_mem_disjSum, mem_singleton] at hu; subst hu
          cases t with
          | inl i =>
            have hi : i = x := by
              refine Classical.byContradiction fun hne => ?_
              have : i ∈ N := mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hadj.1⟩, hadj.2.2⟩
              rw [hNe] at this; simp at this
            exact ht (by rw [hi]; exact inl_mem_disjSum.mpr (mem_singleton_self x))
          | inr j' => exact (hadj : False)
    have hR1 : R = {x} := by
      ext i; constructor
      · intro hi; exact inl_mem_disjSum.mp (hsub _ (inl_mem_disjSum.mpr hi))
      · intro hi; rw [mem_singleton.mp hi]; exact hx
    have hC1 : C = {y} := by
      ext j; constructor
      · intro hj; exact inr_mem_disjSum.mp (hsub _ (inr_mem_disjSum.mpr hj))
      · intro hj; rw [mem_singleton.mp hj]; exact hy
    exact hnm (by rw [hR1, hC1]; exact isMemberPart_K2 hxy1)
  rcases Nat.lt_or_ge (cdeg A R y) 3 with hd2' | hd3
  · -- `deg y = 2`: the child is connected
    have hd : cdeg A R y = 2 := by omega
    obtain ⟨i₁, hi₁⟩ : N.Nonempty := card_pos.mp (by omega)
    have hXne : (vset (R.erase x) (C.erase y)).Nonempty :=
      ⟨.inl i₁, inl_mem_disjSum.mpr (mem_filter.mp hi₁).1⟩
    have hXconn := isConn_of_card_comps_le_one (A := A) hXne (by omega)
    rw [bPrime_of_isConn hXconn] at hIH
    by_cases hm : IsMemberPart A (R.erase x) (C.erase y)
    · obtain ⟨i, hi⟩ := hXne
      have hS : ∃ i ∈ R, i ≠ x ∧ A i y ≠ 0 :=
        ⟨i₁, mem_of_mem_erase (mem_filter.mp hi₁).1, ne_of_mem_erase (mem_filter.mp hi₁).1,
          (mem_filter.mp hi₁).2⟩
      rcases leaf_closure_real h01 hC4 hx hy hxy hleaf hS hm with h' | h'
      · exact h'
      · exact absurd h' hnm
    · rw [bComp_of_not_member hm] at hIH
      exact leaf_rule_nonexc A R C x y hx hy hxy1 hleaf hd2 _ classBound_pos.le
        classBound_le_one hIH
  · -- `deg y ≥ 3`: at most `deg y - 1` components, each with bound `≤ hE`
    refine leaf_rule A R C x y hx hy hxy1 hleaf _ hIH ?_
    refine leaf_factor_exc hd3 (prod_nonneg fun i _ => (r_pos _).le) ?_ bPrime_nonneg ?_
    · have := prod_r_le_finset N (rdeg A C)
      rwa [hcardN] at this
    · exact (bPrime_le_pow (h01.mono hXR hXC)).trans
        (pow_le_pow_right₀ Cut.one_le_hE hcomps)

/-- **Rule P1, a leaf column** (by transposition). -/
theorem step_leaf_col {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} (h01 : ZeroOneOn A R C)
    (hC4 : C4FreeOn A R C) (hconn : IsConn A R C) (hnm : ¬ IsMemberPart A R C)
    (IH : IHBelow ι κ (gsize A R C)) {x : κ} {y : ι} (hx : x ∈ C) (hy : y ∈ R)
    (hxy : A y x ≠ 0) (hleaf : ∀ i ∈ R, i ≠ y → A i x = 0) : IHBound A R C cStar := by
  have := step_leaf (A := fun j i => A i j) (R := C) (C := R) h01.transpose hC4.transpose
    hconn.transpose (fun h => hnm (isMemberPart_transpose.1 h))
    (by rw [gsize_transpose]; exact IH.transpose) hx hy hxy hleaf
  exact IHBound_transpose.1 this

end Leaf

/-! ### Cycles (P2) -/

section Cycle

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- The cycle `C_{2(m+1)}` in its standard enumeration. -/
def cycMat (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℕ :=
  Matrix.of fun k l => if (l : ℕ) = k ∨ (l : ℕ) = ((k : ℕ) + 1) % (m + 1) then 1 else 0

theorem cycMat_two_iso : IsoBy (cycMat 2) E02 ![0, 2, 1] ![0, 1, 2] false := by decide

theorem cycMat_three_iso : IsoBy (cycMat 3) E04 ![0, 2, 3, 1] ![0, 1, 3, 2] false := by decide

theorem LoopIn.entry {rs : ℕ → ι} {cs : ℕ → κ} {m : ℕ} (h : LoopIn A R C rs cs m)
    {k l : ℕ} (hk : k ≤ m) (hl : l ≤ m) :
    A (rs k) (cs l) = if l = k ∨ l = (k + 1) % (m + 1) then 1 else 0 := by
  split_ifs with hkl
  · rcases hkl with rfl | hl'
    · exact h.e1 l hl
    · rcases Nat.lt_or_ge k m with hkm | hkm
      · rw [Nat.mod_eq_of_lt (by omega)] at hl'; subst hl'; exact h.e2 k hk
      · obtain rfl : k = m := by omega
        rw [Nat.mod_self] at hl'; subst hl'
        have := h.e2 k le_rfl; rwa [h.loop] at this
  · refine Classical.byContradiction fun hne => ?_
    rcases h.row k hk (cs l) (h.mem_c l hl) hne with e | e
    · exact hkl (Or.inl (h.inj_c l hl k hk e))
    · rcases Nat.lt_or_ge k m with hkm | hkm
      · have := h.inj_c l hl (k + 1) (by omega) e
        exact hkl (Or.inr (by rw [Nat.mod_eq_of_lt (by omega)]; exact this))
      · obtain rfl : k = m := by omega
        rw [h.loop] at e
        have := h.inj_c l hl 0 (by omega) e
        exact hkl (Or.inr (by rw [Nat.mod_self]; exact this))

/-- **Rule P2 in the induction.** A `C₄`-free cycle is `C₆` or `C₈` (members) or has length
`≥ 10` (`cycle_rule`). -/
theorem step_cycle (hC4 : C4FreeOn A R C) (hnm : ¬ IsMemberPart A R C) {rs : ℕ → ι} {cs : ℕ → κ}
    {m : ℕ} (h : LoopIn A R C rs cs m) (hR : R = (Ico 0 (m + 1)).image rs)
    (hC : C = (Ico 0 (m + 1)).image cs) : IHBound A R C cStar := by
  rcases Nat.lt_or_ge m 4 with hm | hm
  · exfalso
    have hm1 := h.one_le
    -- the enumerations by `Fin (m + 1)`
    have bR : Function.Bijective (fun k : Fin (m + 1) => (⟨rs k, h.mem_r k (by omega)⟩ : R)) :=
      ⟨fun a b e => Fin.ext (h.inj_r a (by omega) b (by omega) (congrArg Subtype.val e)),
        fun ⟨i, hi⟩ => by
          have hi' := hi; rw [hR] at hi'
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hi'
          exact ⟨⟨k, by rw [mem_Ico] at hk; omega⟩, rfl⟩⟩
    have bC : Function.Bijective (fun k : Fin (m + 1) => (⟨cs k, h.mem_c k (by omega)⟩ : C)) :=
      ⟨fun a b e => Fin.ext (h.inj_c a (by omega) b (by omega) (congrArg Subtype.val e)),
        fun ⟨j, hj⟩ => by
          have hj' := hj; rw [hC] at hj'
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hj'
          exact ⟨⟨k, by rw [mem_Ico] at hk; omega⟩, rfl⟩⟩
    have hF : (Matrix.of fun k l => A ((Equiv.ofBijective _ bR) k) ((Equiv.ofBijective _ bC) l)) =
        cycMat m := by
      ext k l
      simp only [Matrix.of_apply, Equiv.ofBijective_apply, cycMat]
      exact h.entry (by omega) (by omega)
    interval_cases m
    · -- `C₄`
      rcases hC4 (rs 0) (h.mem_r 0 (by omega)) (rs 1) (h.mem_r 1 le_rfl)
        (fun e => by have := h.inj_r 0 (by omega) 1 le_rfl e; omega)
        (cs 0) (h.mem_c 0 (by omega)) (cs 1) (h.mem_c 1 le_rfl)
        (fun e => by have := h.inj_c 0 (by omega) 1 le_rfl e; omega) with e | e | e | e
      · rw [h.e1 0 (by omega)] at e; omega
      · rw [h.e2 0 (by omega)] at e; omega
      · have := h.e2 1 le_rfl; rw [h.loop] at this; rw [this] at e; omega
      · rw [h.e1 1 le_rfl] at e; omega
    · exact hnm ⟨3, _, _, E02, by simp [membersOfSize], _, _, false, by rw [hF]; exact cycMat_two_iso⟩
    · exact hnm ⟨4, _, _, E04, by simp [membersOfSize], _, _, false,
        by rw [hF]; exact cycMat_three_iso⟩
  · exact cycle_rule h hR hC hm

end Cycle

/-! ### The 𝒞₁ step -/

section Step

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The thread cases of the coverage lemma (everything but the cycle). -/
inductive C1Thread (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : Prop
  | loop (rs : ℕ → ι) (cs : ℕ → κ) (m : ℕ) (h : LoopIn A R C rs cs m)
      (ha : 3 ≤ cdeg A R (cs 0))
  | odd (rs : ℕ → ι) (cs : ℕ → κ) (m : ℕ) (h : OddThreadIn A R C rs cs m)
      (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ cdeg A R (cs (m + 1)))
  | even (rs : ℕ → ι) (cs : ℕ → κ) (m : ℕ) (h : EvenThreadIn A R C rs cs m)
      (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m))

/-- **The part of the 𝒞₁ step left to the next sessions**: rules P3–P7 (bridges, P4\*, loops,
parallel threads, threads) for a connected non-member of minimum degree `≥ 2` with a thread. -/
def C1ThreadStep (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → C4FreeOn A R C →
    IsConn A R C → ¬ IsMemberPart A R C → IHBelow ι κ (gsize A R C) →
    (∀ v ∈ vset R C, 2 ≤ vdeg A R C v) →
    (C1Thread A R C ∨ C1Thread (fun j i => A i j) C R) → IHBound A R C cStar

/-- **The 𝒞₂ step** (rules Q0–Q5), left to the next sessions. -/
def C2Step (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → C4FreeOn A R C →
    IsConn A R C → ¬ IsMemberPart A R C → IHBelow ι κ (gsize A R C) → ¬ HasLow A R C →
    IHBound A R C 1

theorem C1Case.thread_or_cycle {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}
    (h : C1Case A R C) : C1Thread A R C ∨ ∃ (rs : ℕ → ι) (cs : ℕ → κ) (m : ℕ),
      LoopIn A R C rs cs m ∧ R = (Ico 0 (m + 1)).image rs ∧ C = (Ico 0 (m + 1)).image cs := by
  cases h with
  | cycle rs cs m h hR hC => exact Or.inr ⟨rs, cs, m, h, hR, hC⟩
  | loop rs cs m h ha => exact Or.inl (C1Thread.loop rs cs m h ha)
  | odd rs cs m h ha hb => exact Or.inl (C1Thread.odd rs cs m h ha hb)
  | even rs cs m h ha hb => exact Or.inl (C1Thread.even rs cs m h ha hb)

/-- In a connected graph with two vertices, every vertex has a neighbour. -/
theorem vdeg_pos_of_conn {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} (hconn : IsConn A R C)
    {v w : ι ⊕ κ} (hv : v ∈ vset R C) (hw : w ∈ vset R C) (hne : v ≠ w) :
    1 ≤ vdeg A R C v := by
  rcases Relation.ReflTransGen.cases_head (hconn.2 v hv w hw) with e | ⟨c, hc, -⟩
  · exact absurd e hne
  · rw [← card_nbrs]
    exact card_pos.mpr ⟨c, (mem_nbrs hv).2 hc⟩

/-- **The 𝒞₁ step from the thread cases.** -/
theorem connStep_C1 (hT : C1ThreadStep ι κ) (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ)
    (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C) (hconn : IsConn A R C)
    (hnm : ¬ IsMemberPart A R C) (IH : IHBelow ι κ (gsize A R C)) (hlow : HasLow A R C) :
    IHBound A R C cStar := by
  -- unbalanced graphs have no perfect matching
  by_cases hbal : R.card = C.card
  swap
  · unfold IHBound
    rw [permSub_eq_zero_of_card_ne A hbal, Nat.cast_zero]
    exact mul_nonneg cStar_pos.le (Psi_pos A R C).le
  -- every vertex has a neighbour
  have hcard : 1 < (vset R C).card := by
    obtain ⟨v, hv⟩ := hconn.1
    have : 1 ≤ R.card := by
      rcases v with i | j
      · exact card_pos.mpr ⟨i, inl_mem_disjSum.mp hv⟩
      · rw [hbal]; exact card_pos.mpr ⟨j, inr_mem_disjSum.mp hv⟩
    rw [card_disjSum]; omega
  have hpos : ∀ v ∈ vset R C, 1 ≤ vdeg A R C v := by
    intro v hv
    obtain ⟨w, hw, hwv⟩ := exists_mem_ne hcard v
    exact vdeg_pos_of_conn hconn hv hw hwv.symm
  -- leaves (P1)
  by_cases hleafR : ∃ x ∈ R, rdeg A C x = 1
  · obtain ⟨x, hx, hd⟩ := hleafR
    obtain ⟨y, hy⟩ := card_eq_one.mp hd
    have hyF : y ∈ C.filter (fun j => A x j ≠ 0) := by rw [hy]; exact mem_singleton_self y
    have hyC : y ∈ C := (mem_filter.mp hyF).1
    have hxy : A x y ≠ 0 := (mem_filter.mp hyF).2
    refine step_leaf h01 hC4 hconn hnm IH hx hyC hxy fun j hj hne => ?_
    refine Classical.byContradiction fun hA => ?_
    have : j ∈ C.filter (fun j => A x j ≠ 0) := mem_filter.mpr ⟨hj, hA⟩
    rw [hy, mem_singleton] at this
    exact hne this
  by_cases hleafC : ∃ x ∈ C, cdeg A R x = 1
  · obtain ⟨x, hx, hd⟩ := hleafC
    obtain ⟨y, hy⟩ := card_eq_one.mp hd
    have hyF : y ∈ R.filter (fun i => A i x ≠ 0) := by rw [hy]; exact mem_singleton_self y
    have hyR : y ∈ R := (mem_filter.mp hyF).1
    have hxy : A y x ≠ 0 := (mem_filter.mp hyF).2
    refine step_leaf_col h01 hC4 hconn hnm IH hx hyR hxy fun i hi hne => ?_
    refine Classical.byContradiction fun hA => ?_
    have : i ∈ R.filter (fun i => A i x ≠ 0) := mem_filter.mpr ⟨hi, hA⟩
    rw [hy, mem_singleton] at this
    exact hne this
  push_neg at hleafR hleafC
  -- minimum degree `≥ 2`
  have hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v := by
    intro v hv
    have := hpos v hv
    rcases v with i | j
    · have h1 : 1 ≤ rdeg A C i := this
      have := hleafR i (inl_mem_disjSum.mp hv); show 2 ≤ rdeg A C i; omega
    · have h1 : 1 ≤ cdeg A R j := this
      have := hleafC j (inr_mem_disjSum.mp hv); show 2 ≤ cdeg A R j; omega
  -- a vertex of degree 2
  obtain ⟨v, hv, hd⟩ : ∃ v ∈ vset R C, vdeg A R C v = 2 := by
    rcases hlow with ⟨i, hi, hd⟩ | ⟨j, hj, hd⟩
    · exact ⟨.inl i, inl_mem_disjSum.mpr hi, le_antisymm hd (hmin _ (inl_mem_disjSum.mpr hi))⟩
    · exact ⟨.inr j, inr_mem_disjSum.mpr hj, le_antisymm hd (hmin _ (inr_mem_disjSum.mpr hj))⟩
  rcases c1_coverage h01 hconn hmin hv hd with hcase | hcase
  · rcases hcase.thread_or_cycle with hth | ⟨rs, cs, m, h, hR, hC⟩
    · exact hT A R C h01 hC4 hconn hnm IH hmin (Or.inl hth)
    · exact step_cycle hC4 hnm h hR hC
  · rcases hcase.thread_or_cycle with hth | ⟨rs, cs, m, h, hR, hC⟩
    · exact hT A R C h01 hC4 hconn hnm IH hmin (Or.inr hth)
    · exact IHBound_transpose.1 (step_cycle hC4.transpose
        (fun h' => hnm (isMemberPart_transpose.1 h')) h hR hC)

/-- **The connected step from the 𝒞₁ thread cases and the 𝒞₂ step.** -/
theorem connStep_of (hT : C1ThreadStep ι κ) (h2 : C2Step ι κ) : ConnStep ι κ := by
  intro A R C h01 hC4 hconn hnm IH
  unfold classBound
  split_ifs with hlow
  · exact connStep_C1 hT A R C h01 hC4 hconn hnm IH hlow
  · exact h2 A R C h01 hC4 hconn hnm IH hlow

/-- **Theorem B and Theorem A from the remaining steps** (P3–P7 for threads, and 𝒞₂). -/
theorem theoremB_of_steps
    (hT : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1ThreadStep ι κ)
    (h2 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C2Step ι κ) : TheoremB :=
  theoremB_of_connStep fun ι κ _ _ => connStep_of (hT ι κ) (h2 ι κ)

theorem theoremA_of_steps
    (hT : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1ThreadStep ι κ)
    (h2 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C2Step ι κ) : TheoremA :=
  theoremA_of_theoremB (theoremB_of_steps hT h2)

end Step

end ABW
