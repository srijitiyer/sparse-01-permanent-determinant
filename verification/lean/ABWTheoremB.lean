import ABWClosure16

/-!
# Milestone 7: Theorem B, components, and the strong induction

A finite bipartite graph `H = (R, C)` is given by a weight matrix `A : ι → κ → ℕ` that is 0-1 and
`C₄`-free on `R × C` (`ZeroOneOn`, `C4FreeOn`).

* **Components.** `GAdj` is the adjacency of `H` on the vertex type `ι ⊕ κ`, `GReach` its
  reflexive-transitive closure. The component of a vertex `v` is `(compR v, compC v)`, and `comps`
  is the finite set of components. They cover `R` and `C` (`comps_biUnion_fst`/`_snd`), distinct
  components are disjoint and have no edges between them (`comps_disjoint`), and each component is
  connected (`isConn_of_mem_comps`).
* **b′.** `bComp Y` is `h(Y) = pm(Y)/Ψ(Y)` if `Y` is a member part (isomorphic to a member of `E`)
  and the class bound `b(Y)` otherwise; `bPrime H = ∏_{Y ∈ comps H} bComp Y`.
  `IHBound_of_comps`: the bounds of the components give the bound `b′(H)`.
* **Theorem B** (`TheoremB`): `pm(H) ≤ b′(H) Ψ(H)` for every finite `C₄`-free bipartite graph.
  For a member part this is an identity, so its content is the bound `b(H)` for connected
  non-members.
* **The induction** (`theoremBFor_of_connStep`): strong induction on `|V| + |E|` (`gsize`) reduces
  Theorem B to `ConnStep`: a connected non-member `H` satisfies `pm(H) ≤ b(H) Ψ(H)`, given Theorem B
  for all smaller graphs (`IHBelow`). Disconnected graphs follow from their components.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

section Graphs

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- `A` is 0-1 on `R × C`. -/
def ZeroOneOn (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : Prop :=
  ∀ i ∈ R, ∀ j ∈ C, A i j ≤ 1

/-- The graph on `(R, C)` has no 4-cycle: two distinct rows share at most one column. -/
def C4FreeOn (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : Prop :=
  ∀ i₁ ∈ R, ∀ i₂ ∈ R, i₁ ≠ i₂ → ∀ j₁ ∈ C, ∀ j₂ ∈ C, j₁ ≠ j₂ →
    A i₁ j₁ = 0 ∨ A i₁ j₂ = 0 ∨ A i₂ j₁ = 0 ∨ A i₂ j₂ = 0

theorem ZeroOneOn.mono {A : ι → κ → ℕ} {R R' : Finset ι} {C C' : Finset κ}
    (h : ZeroOneOn A R C) (hR : R' ⊆ R) (hC : C' ⊆ C) : ZeroOneOn A R' C' :=
  fun i hi j hj => h i (hR hi) j (hC hj)

theorem C4FreeOn.mono {A : ι → κ → ℕ} {R R' : Finset ι} {C C' : Finset κ}
    (h : C4FreeOn A R C) (hR : R' ⊆ R) (hC : C' ⊆ C) : C4FreeOn A R' C' :=
  fun i₁ h₁ i₂ h₂ hi j₁ g₁ j₂ g₂ hj => h i₁ (hR h₁) i₂ (hR h₂) hi j₁ (hC g₁) j₂ (hC g₂) hj

theorem ZeroOneOn.transpose {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}
    (h : ZeroOneOn A R C) : ZeroOneOn (fun j i => A i j) C R :=
  fun j hj i hi => h i hi j hj

theorem C4FreeOn.transpose {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}
    (h : C4FreeOn A R C) : C4FreeOn (fun j i => A i j) C R := by
  intro j₁ g₁ j₂ g₂ hj i₁ h₁ i₂ h₂ hi
  rcases h i₁ h₁ i₂ h₂ hi j₁ g₁ j₂ g₂ hj with e | e | e | e
  · exact Or.inl e
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inr e))

/-- The vertex set `R ⊕ C`. -/
abbrev vset (R : Finset ι) (C : Finset κ) : Finset (ι ⊕ κ) := R.disjSum C

/-- Adjacency in the graph on `(R, C)`, on the vertex type `ι ⊕ κ`. -/
def GAdj (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : ι ⊕ κ → ι ⊕ κ → Prop
  | .inl i, .inr j => i ∈ R ∧ j ∈ C ∧ A i j ≠ 0
  | .inr j, .inl i => i ∈ R ∧ j ∈ C ∧ A i j ≠ 0
  | .inl _, .inl _ => False
  | .inr _, .inr _ => False

/-- Reachability in the graph on `(R, C)`. -/
def GReach (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : ι ⊕ κ → ι ⊕ κ → Prop :=
  Relation.ReflTransGen (GAdj A R C)

variable {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}

theorem GAdj.symm {u v : ι ⊕ κ} (h : GAdj A R C u v) : GAdj A R C v u := by
  cases u with
  | inl i => cases v with
    | inl i' => exact (h : False).elim
    | inr j => exact h
  | inr j => cases v with
    | inl i => exact h
    | inr j' => exact (h : False).elim

theorem GAdj.mem {u v : ι ⊕ κ} (h : GAdj A R C u v) : u ∈ vset R C ∧ v ∈ vset R C := by
  cases u with
  | inl i => cases v with
    | inl i' => exact (h : False).elim
    | inr j => exact ⟨inl_mem_disjSum.mpr h.1, inr_mem_disjSum.mpr h.2.1⟩
  | inr j => cases v with
    | inl i => exact ⟨inr_mem_disjSum.mpr h.2.1, inl_mem_disjSum.mpr h.1⟩
    | inr j' => exact (h : False).elim

theorem gAdj_inl_inr {i : ι} {j : κ} : GAdj A R C (.inl i) (.inr j) ↔ i ∈ R ∧ j ∈ C ∧ A i j ≠ 0 :=
  Iff.rfl

theorem gAdj_inr_inl {i : ι} {j : κ} : GAdj A R C (.inr j) (.inl i) ↔ i ∈ R ∧ j ∈ C ∧ A i j ≠ 0 :=
  Iff.rfl

theorem GReach.symm {u v : ι ⊕ κ} (h : GReach A R C u v) : GReach A R C v u :=
  Relation.ReflTransGen.symmetric (fun _ _ => GAdj.symm) h

theorem GReach.trans {u v w : ι ⊕ κ} (h₁ : GReach A R C u v) (h₂ : GReach A R C v w) :
    GReach A R C u w :=
  Relation.ReflTransGen.trans h₁ h₂

theorem GReach.rfl' (v : ι ⊕ κ) : GReach A R C v v := Relation.ReflTransGen.refl

theorem GReach.mem {u v : ι ⊕ κ} (h : GReach A R C u v) (hu : u ∈ vset R C) : v ∈ vset R C := by
  induction h with
  | refl => exact hu
  | tail _ hadj _ => exact hadj.mem.2

/-- Reachability is monotone in the graph. -/
theorem GReach.mono {R' : Finset ι} {C' : Finset κ} (hR : R ⊆ R') (hC : C ⊆ C') {u v : ι ⊕ κ}
    (h : GReach A R C u v) : GReach A R' C' u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hadj ih =>
    refine ih.tail ?_
    cases b with
    | inl i => cases c with
      | inl i' => exact (hadj : False).elim
      | inr j => exact ⟨hR hadj.1, hC hadj.2.1, hadj.2.2⟩
    | inr j => cases c with
      | inl i => exact ⟨hR hadj.1, hC hadj.2.1, hadj.2.2⟩
      | inr j' => exact (hadj : False).elim

/-! ### Components -/

open Classical in
/-- The rows of the component of `v`. -/
noncomputable def compR (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (v : ι ⊕ κ) : Finset ι :=
  R.filter fun i => GReach A R C v (.inl i)

open Classical in
/-- The columns of the component of `v`. -/
noncomputable def compC (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (v : ι ⊕ κ) : Finset κ :=
  C.filter fun j => GReach A R C v (.inr j)

/-- The components of the graph on `(R, C)`. -/
noncomputable def comps (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) :
    Finset (Finset ι × Finset κ) :=
  (vset R C).image fun v => (compR A R C v, compC A R C v)

/-- The graph on `(R, C)` is connected (and nonempty). -/
def IsConn (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : Prop :=
  (vset R C).Nonempty ∧ ∀ u ∈ vset R C, ∀ w ∈ vset R C, GReach A R C u w

theorem mem_compR {v : ι ⊕ κ} {i : ι} :
    i ∈ compR A R C v ↔ i ∈ R ∧ GReach A R C v (.inl i) := by
  classical
  unfold compR; exact mem_filter

theorem mem_compC {v : ι ⊕ κ} {j : κ} :
    j ∈ compC A R C v ↔ j ∈ C ∧ GReach A R C v (.inr j) := by
  classical
  unfold compC; exact mem_filter

theorem compR_subset (v : ι ⊕ κ) : compR A R C v ⊆ R := by
  classical
  exact filter_subset _ _

theorem compC_subset (v : ι ⊕ κ) : compC A R C v ⊆ C := by
  classical
  exact filter_subset _ _

theorem mem_comps {Y : Finset ι × Finset κ} :
    Y ∈ comps A R C ↔ ∃ v ∈ vset R C, (compR A R C v, compC A R C v) = Y := by
  unfold comps; rw [mem_image]

theorem comp_eq_of_reach {u v : ι ⊕ κ} (h : GReach A R C u v) :
    compR A R C u = compR A R C v ∧ compC A R C u = compC A R C v := by
  constructor
  · ext i; rw [mem_compR, mem_compR]
    exact ⟨fun ⟨hi, hr⟩ => ⟨hi, h.symm.trans hr⟩, fun ⟨hi, hr⟩ => ⟨hi, h.trans hr⟩⟩
  · ext j; rw [mem_compC, mem_compC]
    exact ⟨fun ⟨hj, hr⟩ => ⟨hj, h.symm.trans hr⟩, fun ⟨hj, hr⟩ => ⟨hj, h.trans hr⟩⟩

theorem comp_disjoint_of_not_reach {u v : ι ⊕ κ} (h : ¬ GReach A R C u v) :
    Disjoint (compR A R C u) (compR A R C v) ∧ Disjoint (compC A R C u) (compC A R C v) := by
  constructor
  · rw [disjoint_left]
    intro i hu hv
    exact h ((mem_compR.mp hu).2.trans (mem_compR.mp hv).2.symm)
  · rw [disjoint_left]
    intro j hu hv
    exact h ((mem_compC.mp hu).2.trans (mem_compC.mp hv).2.symm)

/-- A vertex of the component of `v` is reachable from `v`. -/
theorem reach_of_mem_comp {v a : ι ⊕ κ} (ha : a ∈ vset (compR A R C v) (compC A R C v)) :
    GReach A R C v a := by
  cases a with
  | inl i => exact (mem_compR.mp (inl_mem_disjSum.mp ha)).2
  | inr j => exact (mem_compC.mp (inr_mem_disjSum.mp ha)).2

theorem mem_comp_of_reach {v a : ι ⊕ κ} (hv : v ∈ vset R C) (h : GReach A R C v a) :
    a ∈ vset (compR A R C v) (compC A R C v) := by
  have ha := h.mem hv
  cases a with
  | inl i => exact inl_mem_disjSum.mpr (mem_compR.mpr ⟨inl_mem_disjSum.mp ha, h⟩)
  | inr j => exact inr_mem_disjSum.mpr (mem_compC.mpr ⟨inr_mem_disjSum.mp ha, h⟩)

/-- A path from `v` stays inside the component of `v`. -/
theorem reach_in_comp {v w : ι ⊕ κ} (h : GReach A R C v w) :
    GReach A (compR A R C v) (compC A R C v) v w := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hb hadj ih =>
    refine ih.tail ?_
    have hc : GReach A R C v c := hb.tail hadj
    cases b with
    | inl i => cases c with
      | inl i' => exact (hadj : False).elim
      | inr j => exact ⟨mem_compR.mpr ⟨hadj.1, hb⟩, mem_compC.mpr ⟨hadj.2.1, hc⟩, hadj.2.2⟩
    | inr j => cases c with
      | inl i => exact ⟨mem_compR.mpr ⟨hadj.1, hc⟩, mem_compC.mpr ⟨hadj.2.1, hb⟩, hadj.2.2⟩
      | inr j' => exact (hadj : False).elim

/-- **Each component is connected.** -/
theorem isConn_comp {v : ι ⊕ κ} (hv : v ∈ vset R C) :
    IsConn A (compR A R C v) (compC A R C v) := by
  refine ⟨⟨v, mem_comp_of_reach hv (GReach.rfl' v)⟩, fun a ha b hb => ?_⟩
  exact (reach_in_comp (reach_of_mem_comp ha)).symm.trans (reach_in_comp (reach_of_mem_comp hb))

theorem isConn_of_mem_comps {Y : Finset ι × Finset κ} (hY : Y ∈ comps A R C) :
    IsConn A Y.1 Y.2 := by
  obtain ⟨v, hv, rfl⟩ := mem_comps.mp hY
  exact isConn_comp hv

theorem comps_subset {Y : Finset ι × Finset κ} (hY : Y ∈ comps A R C) : Y.1 ⊆ R ∧ Y.2 ⊆ C := by
  obtain ⟨v, -, rfl⟩ := mem_comps.mp hY
  exact ⟨compR_subset v, compC_subset v⟩

/-- **Distinct components are disjoint and have no edges between them.** -/
theorem comps_disjoint {Y Y' : Finset ι × Finset κ} (hY : Y ∈ comps A R C)
    (hY' : Y' ∈ comps A R C) (hne : Y ≠ Y') :
    Disjoint Y.1 Y'.1 ∧ Disjoint Y.2 Y'.2 ∧ ∀ i ∈ Y.1, ∀ j ∈ Y'.2, A i j = 0 := by
  obtain ⟨u, -, rfl⟩ := mem_comps.mp hY
  obtain ⟨v, -, rfl⟩ := mem_comps.mp hY'
  have hnr : ¬ GReach A R C u v := fun h => by
    obtain ⟨e1, e2⟩ := comp_eq_of_reach h
    exact hne (by rw [e1, e2])
  obtain ⟨d1, d2⟩ := comp_disjoint_of_not_reach hnr
  refine ⟨d1, d2, fun i hi j hj => ?_⟩
  by_contra hA
  have hi' := mem_compR.mp hi
  have hj' := mem_compC.mp hj
  have hadj : GAdj A R C (.inl i) (.inr j) := ⟨hi'.1, hj'.1, hA⟩
  exact hnr ((hi'.2.tail hadj).trans hj'.2.symm)

theorem comps_biUnion_fst : (comps A R C).biUnion Prod.fst = R := by
  ext i
  rw [mem_biUnion]
  constructor
  · rintro ⟨Y, hY, hi⟩; exact (comps_subset hY).1 hi
  · intro hi
    refine ⟨(compR A R C (.inl i), compC A R C (.inl i)),
      mem_comps.mpr ⟨.inl i, inl_mem_disjSum.mpr hi, rfl⟩, ?_⟩
    exact mem_compR.mpr ⟨hi, GReach.rfl' _⟩

theorem comps_biUnion_snd : (comps A R C).biUnion Prod.snd = C := by
  ext j
  rw [mem_biUnion]
  constructor
  · rintro ⟨Y, hY, hj⟩; exact (comps_subset hY).2 hj
  · intro hj
    refine ⟨(compR A R C (.inr j), compC A R C (.inr j)),
      mem_comps.mpr ⟨.inr j, inr_mem_disjSum.mpr hj, rfl⟩, ?_⟩
    exact mem_compC.mpr ⟨hj, GReach.rfl' _⟩

/-- A connected graph is its own unique component. -/
theorem comps_of_isConn (h : IsConn A R C) : comps A R C = {(R, C)} := by
  have hc : ∀ v ∈ vset R C, (compR A R C v, compC A R C v) = (R, C) := by
    intro v hv
    refine Prod.ext ?_ ?_
    · ext i; rw [mem_compR]
      exact ⟨fun h' => h'.1, fun hi => ⟨hi, h.2 v hv _ (inl_mem_disjSum.mpr hi)⟩⟩
    · ext j; rw [mem_compC]
      exact ⟨fun h' => h'.1, fun hj => ⟨hj, h.2 v hv _ (inr_mem_disjSum.mpr hj)⟩⟩
  unfold comps
  rw [image_congr (g := fun _ => (R, C)) (fun v hv => hc v hv), image_const h.1]

/-! ### b′ -/

open Classical in
/-- The bound of a component: `h(Y)` for a member part, the class bound otherwise. -/
noncomputable def bComp (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : ℝ :=
  if IsMemberPart A R C then ((permSub A R C : ℕ) : ℝ) / Psi A R C else classBound A R C

/-- **b′**: the product of the component bounds. -/
noncomputable def bPrime (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : ℝ :=
  ∏ Y ∈ comps A R C, bComp A Y.1 Y.2

theorem classBound_pos : 0 < classBound A R C := by
  unfold classBound; split_ifs
  · exact cStar_pos
  · exact one_pos

theorem classBound_le_one : classBound A R C ≤ 1 := by
  unfold classBound; split_ifs
  · exact cStar_lt_one.le
  · exact le_rfl

theorem bComp_nonneg : 0 ≤ bComp A R C := by
  unfold bComp; split_ifs
  · exact div_nonneg (Nat.cast_nonneg _) (Psi_pos A R C).le
  · exact classBound_pos.le

theorem bComp_of_not_member (h : ¬ IsMemberPart A R C) : bComp A R C = classBound A R C := by
  unfold bComp; rw [if_neg h]

theorem bComp_of_member (h : IsMemberPart A R C) :
    bComp A R C = ((permSub A R C : ℕ) : ℝ) / Psi A R C := by
  unfold bComp; rw [if_pos h]

/-- A member part satisfies its bound `h(Y)` with equality. -/
theorem IHBound_bComp_of_member (h : IsMemberPart A R C) : IHBound A R C (bComp A R C) := by
  unfold IHBound
  rw [bComp_of_member h, div_mul_cancel₀ _ (Psi_pos A R C).ne']

theorem bPrime_of_isConn (h : IsConn A R C) : bPrime A R C = bComp A R C := by
  unfold bPrime; rw [comps_of_isConn h, prod_singleton]

/-- **b′ from the components**: if every component `Y` satisfies `pm(Y) ≤ bComp(Y) Ψ(Y)`, then
`pm(H) ≤ b′(H) Ψ(H)`. -/
theorem IHBound_of_comps (h : ∀ Y ∈ comps A R C, IHBound A Y.1 Y.2 (bComp A Y.1 Y.2)) :
    IHBound A R C (bPrime A R C) := by
  have key := IHBound.prod_parts (A := A) (comps A R C) Prod.fst Prod.snd
    (fun Y => bComp A Y.1 Y.2)
    (fun Y hY Y' hY' hne => (comps_disjoint hY hY' hne).1)
    (fun Y hY Y' hY' hne => (comps_disjoint hY hY' hne).2.1)
    (fun Y hY Y' hY' hne => (comps_disjoint hY hY' hne).2.2)
    (fun Y _ => bComp_nonneg) h
  rwa [comps_biUnion_fst, comps_biUnion_snd] at key

/-! ### The size `|V| + |E|` -/

/-- The number of edges of the graph on `(R, C)`. -/
def edgeCount (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : ℕ :=
  ((R ×ˢ C).filter fun e => A e.1 e.2 ≠ 0).card

/-- The size `|V| + |E|` of the graph on `(R, C)`; the induction is on it. -/
def gsize (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : ℕ :=
  R.card + C.card + edgeCount A R C

theorem edgeCount_mono {R' : Finset ι} {C' : Finset κ} (hR : R' ⊆ R) (hC : C' ⊆ C) :
    edgeCount A R' C' ≤ edgeCount A R C :=
  card_le_card (filter_subset_filter _ (product_subset_product hR hC))

/-- Deleting at least one vertex makes the graph smaller. -/
theorem gsize_lt {R' : Finset ι} {C' : Finset κ} (hR : R' ⊆ R) (hC : C' ⊆ C)
    (hne : R' ≠ R ∨ C' ≠ C) : gsize A R' C' < gsize A R C := by
  have he := edgeCount_mono (A := A) hR hC
  have h1 := card_le_card hR
  have h2 := card_le_card hC
  have h3 : R'.card + C'.card < R.card + C.card := by
    rcases hne with h | h
    · have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hR, h⟩); omega
    · have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hC, h⟩); omega
  unfold gsize; omega

/-- A component of a disconnected graph is smaller. -/
theorem gsize_comp_lt {Y : Finset ι × Finset κ} (hY : Y ∈ comps A R C) (hc : ¬ IsConn A R C) :
    gsize A Y.1 Y.2 < gsize A R C := by
  obtain ⟨hR, hC⟩ := comps_subset hY
  refine gsize_lt hR hC ?_
  by_contra hne
  push_neg at hne
  have := isConn_of_mem_comps hY
  rw [hne.1, hne.2] at this
  exact hc this

/-! ### Theorem B and the induction -/

/-- The induction hypothesis below size `N`: Theorem B for every graph of size `< N`. -/
def IHBelow (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] (N : ℕ) : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), gsize A R C < N → ZeroOneOn A R C →
    C4FreeOn A R C → IHBound A R C (bPrime A R C)

/-- Theorem B for graphs with rows in `ι` and columns in `κ`. -/
def TheoremBFor (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → C4FreeOn A R C →
    IHBound A R C (bPrime A R C)

/-- The connected non-member step of the induction: a connected `C₄`-free graph that is not a
member part satisfies `pm(H) ≤ b(H) Ψ(H)`, given Theorem B for all smaller graphs. -/
def ConnStep (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → C4FreeOn A R C →
    IsConn A R C → ¬ IsMemberPart A R C → IHBelow ι κ (gsize A R C) →
      IHBound A R C (classBound A R C)

/-- **The strong induction on `|V| + |E|`.** The connected non-member step gives Theorem B. -/
theorem theoremBFor_of_connStep (h : ConnStep ι κ) : TheoremBFor ι κ := by
  suffices key : ∀ N, IHBelow ι κ N by
    intro A R C h01 hC4
    exact key (gsize A R C + 1) A R C (Nat.lt_succ_self _) h01 hC4
  intro N
  induction N with
  | zero => intro A R C hlt; omega
  | succ N ih =>
    intro A R C hlt h01 hC4
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
    · exact ih A R C hlt' h01 hC4
    · apply IHBound_of_comps
      intro Y hY
      by_cases hc : IsConn A R C
      · rw [comps_of_isConn hc, mem_singleton] at hY
        obtain rfl := hY
        show IHBound A R C (bComp A R C)
        by_cases hm : IsMemberPart A R C
        · exact IHBound_bComp_of_member hm
        · rw [bComp_of_not_member hm]
          exact h A R C h01 hC4 hc hm (heq ▸ ih)
      · have hlt2 := gsize_comp_lt hY hc
        obtain ⟨hR, hC⟩ := comps_subset hY
        have := ih A Y.1 Y.2 (by omega) (h01.mono hR hC) (hC4.mono hR hC)
        rwa [bPrime_of_isConn (isConn_of_mem_comps hY)] at this

end Graphs

/-- **Theorem B** (paper, Theorem 2), for graphs on row and column types in `Type`: every finite
`C₄`-free bipartite graph `H` satisfies `pm(H) ≤ b′(H) Ψ(H)`, where `b′(H)` is the product over the
components `Y` of `h(Y)` (members of `E`) or the class bound `b(Y)` (`c*` on `𝒞₁`, `1` on `𝒞₂`). -/
def TheoremB : Prop := ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], TheoremBFor ι κ

/-- Theorem B from the connected non-member step. -/
theorem theoremB_of_connStep (h : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], ConnStep ι κ) :
    TheoremB :=
  fun ι κ _ _ => theoremBFor_of_connStep (h ι κ)

/-! ### Theorem A from Theorem B -/

section TheoremA

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The vertex weight of Theorem A's bound, `θ₀^(3-d) = θ₀³/θ₀^d`. -/
noncomputable def ψA (d : ℕ) : ℝ := θ₀ ^ 3 / θ₀ ^ d

/-- Theorem A's bound for the graph on `(R, C)`: `μ^|V| ∏_v θ₀^(3 - deg v)`. -/
noncomputable def PsiA (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : ℝ :=
  μ ^ (R.card + C.card) * ((∏ i ∈ R, ψA (rdeg A C i)) * ∏ j ∈ C, ψA (cdeg A R j))

theorem ψA_pos (d : ℕ) : 0 < ψA d := by unfold ψA; have := θ₀_pos; positivity

theorem ψ_le_ψA (d : ℕ) : ψ d ≤ ψA d := by
  have hθ := θ_pos; have hθ₀ := θ₀_pos
  unfold ψ ψA
  split_ifs with h
  · have e : θ₀ ^ 3 = θ₀ ^ (3 - d) * θ₀ ^ d := by rw [← pow_add]; congr 1; omega
    rw [e, mul_div_cancel_right₀ _ (pow_pos hθ₀ d).ne']
    exact pow_le_pow_left₀ hθ.le θ_lt_θ₀.le _
  · apply le_of_eq
    have e : θ₀ ^ d = θ₀ ^ 3 * θ₀ ^ (d - 3) := by rw [← pow_add]; congr 1; omega
    rw [e]; field_simp

theorem Psi_le_PsiA (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : Psi A R C ≤ PsiA A R C := by
  unfold Psi PsiA
  have hμ := μ_pos
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul (prod_le_prod (fun i _ => (ψ_pos _).le) (fun i _ => ψ_le_ψA _))
    (prod_le_prod (fun j _ => (ψ_pos _).le) (fun j _ => ψ_le_ψA _))
    (prod_nonneg fun j _ => (ψ_pos _).le) (prod_nonneg fun i _ => (ψA_pos _).le)

/-- `PsiA` in closed form: `μ^|V| θ₀^(3|V|) / θ₀^(Σ deg)`. -/
theorem PsiA_eq (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) :
    PsiA A R C = μ ^ (R.card + C.card) *
      (θ₀ ^ (3 * (R.card + C.card)) / θ₀ ^ (∑ i ∈ R, rdeg A C i + ∑ j ∈ C, cdeg A R j)) := by
  unfold PsiA ψA
  rw [prod_div_distrib, prod_div_distrib, prod_const, prod_const, prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum]
  have := θ₀_pos
  rw [← pow_mul, ← pow_mul, pow_add]
  field_simp
  ring

theorem PsiA_union_noedge (A : ι → κ → ℕ) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) (h1 : ∀ i ∈ RS, ∀ j ∈ CT, A i j = 0)
    (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0) :
    PsiA A (RS ∪ RT) (CS ∪ CT) = PsiA A RS CS * PsiA A RT CT := by
  unfold PsiA
  rw [card_union_of_disjoint hR, card_union_of_disjoint hC, prod_union hR, prod_union hC]
  have eRS : ∏ i ∈ RS, ψA (rdeg A (CS ∪ CT) i) = ∏ i ∈ RS, ψA (rdeg A CS i) :=
    prod_congr rfl fun i hi => by rw [rdeg_union_of_zero A hC (h1 i hi)]
  have eRT : ∏ i ∈ RT, ψA (rdeg A (CS ∪ CT) i) = ∏ i ∈ RT, ψA (rdeg A CT i) :=
    prod_congr rfl fun i hi => by
      rw [union_comm, rdeg_union_of_zero A hC.symm (h2 i hi)]
  have eCS : ∏ j ∈ CS, ψA (cdeg A (RS ∪ RT) j) = ∏ j ∈ CS, ψA (cdeg A RS j) :=
    prod_congr rfl fun j hj => by rw [cdeg_union_of_zero A hR fun i hi => h2 i hi j hj]
  have eCT : ∏ j ∈ CT, ψA (cdeg A (RS ∪ RT) j) = ∏ j ∈ CT, ψA (cdeg A RT j) :=
    prod_congr rfl fun j hj => by
      rw [union_comm, cdeg_union_of_zero A hR.symm fun i hi => h1 i hi j hj]
  rw [eRS, eRT, eCS, eCT]
  ring

/-- Theorem A's inequality for the graph on `(R, C)`. -/
def TABound (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : Prop :=
  ((permSub A R C : ℕ) : ℝ) ≤ PsiA A R C

theorem TABound.union_noedge {A : ι → κ → ℕ} {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) (h1 : ∀ i ∈ RS, ∀ j ∈ CT, A i j = 0)
    (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0) (hS : TABound A RS CS) (hT : TABound A RT CT) :
    TABound A (RS ∪ RT) (CS ∪ CT) := by
  unfold TABound at *
  rw [permSub_union_noedge A hR hC h1 h2, Nat.cast_mul, PsiA_union_noedge A hR hC h1 h2]
  exact mul_le_mul hS hT (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hS)

/-- Theorem A's inequality is multiplicative over parts with no edges between them. -/
theorem TABound.prod_parts {A : ι → κ → ℕ} {γ : Type*} [DecidableEq γ] (s : Finset γ)
    (Rp : γ → Finset ι) (Cp : γ → Finset κ)
    (hdR : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (Rp a) (Rp b))
    (hdC : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (Cp a) (Cp b))
    (hno : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ i ∈ Rp a, ∀ j ∈ Cp b, A i j = 0)
    (hTA : ∀ a ∈ s, TABound A (Rp a) (Cp a)) :
    TABound A (s.biUnion Rp) (s.biUnion Cp) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [biUnion_empty]
    unfold TABound PsiA
    simp [permSub_empty]
  | @insert a s ha ih =>
    rw [biUnion_insert, biUnion_insert]
    have mem := mem_insert_self a s
    have sub : ∀ x ∈ s, x ∈ insert a s := fun x hx => mem_insert_of_mem hx
    refine TABound.union_noedge ?_ ?_ ?_ ?_ (hTA a mem)
      (ih (fun x hx y hy => hdR x (sub x hx) y (sub y hy))
        (fun x hx y hy => hdC x (sub x hx) y (sub y hy))
        (fun x hx y hy => hno x (sub x hx) y (sub y hy))
        (fun x hx => hTA x (sub x hx)))
    · exact (disjoint_biUnion_right _ _ _).mpr fun b hb =>
        hdR a mem b (sub b hb) (fun e => ha (e ▸ hb))
    · exact (disjoint_biUnion_right _ _ _).mpr fun b hb =>
        hdC a mem b (sub b hb) (fun e => ha (e ▸ hb))
    · intro i hi j hj
      obtain ⟨b, hb, hjb⟩ := mem_biUnion.mp hj
      exact hno a mem b (sub b hb) (fun e => ha (e ▸ hb)) i hi j hjb
    · intro i hi j hj
      obtain ⟨b, hb, hib⟩ := mem_biUnion.mp hi
      exact hno b (sub b hb) a mem (fun e => ha (e ▸ hb)) i hib j hj

/-- The real form of Theorem A's bound, with natural exponents. -/
theorem bound_natForm (n e : ℕ) : μ ^ (n + n) * (θ₀ ^ (3 * (n + n)) / θ₀ ^ (e + e)) =
    (2 : ℝ) ^ ((n : ℝ) - e / 3) * (24 : ℝ) ^ (((e : ℝ) - 2 * n) / 7) := by
  have e1 : θ₀ ^ (6 * n) = θ₀ ^ ((6 * n : ℤ)) := by rw [← zpow_natCast]; norm_num
  have e2 : θ₀ ^ (2 * e) = θ₀ ^ ((2 * e : ℤ)) := by rw [← zpow_natCast]; norm_num
  rw [← bound_eq_μ_θ₀, zpow_sub₀ θ₀_pos.ne', show n + n = 2 * n by ring,
    show 3 * (2 * n) = 6 * n by ring, show e + e = 2 * e by ring, e1, e2]

theorem permanent_of_isoBy {n : ℕ} {F G : Matrix (Fin n) (Fin n) ℕ} {σ τ : Fin n → Fin n}
    {tr : Bool} (h : IsoBy F G σ τ tr) : F.permanent = G.permanent := by
  obtain ⟨hσ, hτ, hFG⟩ := h
  set σ' := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ) with hσ'
  set τ' := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ) with hτ'
  cases tr with
  | false =>
    have : F = G.submatrix σ' τ' := by
      ext i j; simpa [hσ', hτ'] using hFG i j
    rw [this, permanent_submatrix_perm]
  | true =>
    have : F = G.transpose.submatrix σ' τ' := by
      ext i j; simpa [hσ', hτ', Matrix.transpose_apply] using hFG i j
    rw [this, permanent_submatrix_perm, Matrix.permanent_transpose]

theorem numOnes_submatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) (σ τ : Equiv.Perm (Fin n)) :
    numOnes (M.submatrix σ τ) = numOnes M := by
  unfold numOnes
  simp only [Matrix.submatrix_apply]
  rw [Equiv.sum_comp σ (fun i => ∑ j, M i (τ j))]
  exact sum_congr rfl fun i _ => Equiv.sum_comp τ (fun j => M i j)

theorem numOnes_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : numOnes M.transpose = numOnes M := by
  unfold numOnes; simp only [Matrix.transpose_apply]; exact Finset.sum_comm

theorem numOnes_of_isoBy {n : ℕ} {F G : Matrix (Fin n) (Fin n) ℕ} {σ τ : Fin n → Fin n}
    {tr : Bool} (h : IsoBy F G σ τ tr) : numOnes F = numOnes G := by
  obtain ⟨hσ, hτ, hFG⟩ := h
  set σ' := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ) with hσ'
  set τ' := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ) with hτ'
  cases tr with
  | false =>
    have : F = G.submatrix σ' τ' := by
      ext i j; simpa [hσ', hτ'] using hFG i j
    rw [this, numOnes_submatrix]
  | true =>
    have : F = G.transpose.submatrix σ' τ' := by
      ext i j; simpa [hσ', hτ', Matrix.transpose_apply] using hFG i j
    rw [this, numOnes_submatrix, numOnes_transpose]

/-- Every member of `E` satisfies Theorem A (`ExcFacts.bound`). -/
theorem members_theoremA (n : ℕ) (G : Matrix (Fin n) (Fin n) ℕ) (hG : G ∈ membersOfSize n) :
    ABWBound n (numOnes G) G.permanent := by
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n
    · simp [membersOfSize] at hG
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG; exact E01_facts.theoremA
    · simp [membersOfSize] at hG
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG; exact E02_facts.theoremA
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [E03_facts.theoremA, E04_facts.theoremA, E05_facts.theoremA]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [E06_facts.theoremA, E07_facts.theoremA, E08_facts.theoremA]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [E09_facts.theoremA, E10_facts.theoremA, E11_facts.theoremA]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [E12_facts.theoremA, E13_facts.theoremA, E14_facts.theoremA]
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG; exact E15_facts.theoremA
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    exact absurd hG (by simp [membersOfSize])

theorem card_eq_of_equiv_fin {α : Type*} {s : Finset α} {n : ℕ} (e : Fin n ≃ s) : s.card = n := by
  rw [← Fintype.card_coe s, ← Fintype.card_fin n]; exact (Fintype.card_congr e).symm

/-- The degree sums of an enumerated graph are its number of ones. -/
theorem sum_rdeg_of_enum {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {n : ℕ} (eR : Fin n ≃ R)
    (eC : Fin n ≃ C) (h01 : ZeroOneOn A R C) :
    ∑ i ∈ R, rdeg A C i = numOnes (Matrix.of fun k l => A (eR k) (eC l)) := by
  rw [← Finset.sum_coe_sort R, ← Equiv.sum_comp eR]
  unfold numOnes
  refine sum_congr rfl fun k _ => ?_
  rw [← PairJoin.rowDeg_of_enum A eR eC h01 k]; rfl

theorem sum_cdeg_of_enum {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {n : ℕ} (eR : Fin n ≃ R)
    (eC : Fin n ≃ C) (h01 : ZeroOneOn A R C) :
    ∑ j ∈ C, cdeg A R j = numOnes (Matrix.of fun k l => A (eR k) (eC l)) := by
  rw [← Finset.sum_coe_sort C, ← Equiv.sum_comp eC]
  unfold numOnes
  rw [Finset.sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← PairJoin.colDeg_of_enum A eR eC h01 l]; rfl

/-- A member part satisfies Theorem A. -/
theorem TABound_of_member {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} (h01 : ZeroOneOn A R C)
    (hm : IsMemberPart A R C) : TABound A R C := by
  obtain ⟨n, eR, eC, G, hG, σ, τ, tr, hiso⟩ := hm
  have hpm := permSub_eq_permanent A R C n eR eC
  have hbound := (abwBound_iff_real _ _ _).1 (members_theoremA n G hG)
  rw [← bound_natForm, ← permanent_of_isoBy hiso, ← numOnes_of_isoBy hiso] at hbound
  unfold TABound
  rw [PsiA_eq, card_eq_of_equiv_fin eR, card_eq_of_equiv_fin eC, sum_rdeg_of_enum eR eC h01,
    sum_cdeg_of_enum eR eC h01, hpm]
  exact hbound

/-- **Theorem A for every graph, from Theorem B** (for the same row and column types). -/
theorem TABound_of_theoremBFor (hB : TheoremBFor ι κ) {A : ι → κ → ℕ} {R : Finset ι}
    {C : Finset κ} (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C) : TABound A R C := by
  have key := TABound.prod_parts (A := A) (comps A R C) Prod.fst Prod.snd
    (fun Y hY Y' hY' hne => (comps_disjoint hY hY' hne).1)
    (fun Y hY Y' hY' hne => (comps_disjoint hY hY' hne).2.1)
    (fun Y hY Y' hY' hne => (comps_disjoint hY hY' hne).2.2) ?_
  · rwa [comps_biUnion_fst, comps_biUnion_snd] at key
  intro Y hY
  obtain ⟨hR, hC⟩ := comps_subset hY
  have hY01 := h01.mono hR hC
  by_cases hm : IsMemberPart A Y.1 Y.2
  · exact TABound_of_member hY01 hm
  · have hIH := hB A Y.1 Y.2 hY01 (hC4.mono hR hC)
    rw [bPrime_of_isConn (isConn_of_mem_comps hY), bComp_of_not_member hm] at hIH
    unfold TABound
    calc _ ≤ classBound A Y.1 Y.2 * Psi A Y.1 Y.2 := hIH
      _ ≤ 1 * Psi A Y.1 Y.2 := mul_le_mul_of_nonneg_right classBound_le_one (Psi_pos _ _ _).le
      _ = Psi A Y.1 Y.2 := one_mul _
      _ ≤ PsiA A Y.1 Y.2 := Psi_le_PsiA _ _ _

end TheoremA

/-- **Theorem A from Theorem B.** -/
theorem theoremA_of_theoremB (hB : TheoremB) : TheoremA := by
  intro n A h01 hC4
  have hTA := TABound_of_theoremBFor (hB (Fin n) (Fin n)) (A := A) (R := univ) (C := univ)
    (fun i _ j _ => h01 i j) (fun i₁ _ i₂ _ hi j₁ _ j₂ _ hj => hC4 i₁ i₂ hi j₁ j₂ hj)
  have hr : ∑ i ∈ (univ : Finset (Fin n)), rdeg A univ i = numOnes A := by
    unfold numOnes
    refine sum_congr rfl fun i _ => ?_
    rw [sum_zeroOne_eq_card A i univ (fun j _ => h01 i j)]; rfl
  have hc : ∑ j ∈ (univ : Finset (Fin n)), cdeg A univ j = numOnes A := by
    unfold numOnes
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_zeroOne_eq_card (fun j i => A i j) j univ (fun i _ => h01 i j)]; rfl
  unfold TABound at hTA
  rw [PsiA_eq, hr, hc, card_univ, Fintype.card_fin, ← PairJoin.permanent_eq_permSub,
    bound_natForm] at hTA
  exact (abwBound_iff_real _ _ _).2 hTA

end ABW
