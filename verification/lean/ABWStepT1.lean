import ABWStepP6Res
import ABWClosure19

/-!
# Milestone 7: T1 with member components in the inner grandchildren (`C1T1Res`)

The T1 configuration: an odd thread `p - x - q` (`x = rs 0`, `p = cs 0`, `q = cs 1`), both ends
of degree 3, the outer neighbours `u₀, u₁` of `p` and `w₀, w₁` of `q`, at least three of the four
of degree `≥ 4`. The child `X₁ = H - x - p` is expanded at `q` (degree 2 there), giving the
grandchildren `G_w = H - x - p - q - w` (`w ∈ {w₀, w₁}`, `w'` the other). The graph is
2-connected, bridgeless, without P4\* configurations, and the induction hypothesis holds.

**Components of `G_w`** (`T1Cfg.comp_mem`, `comp_attach_w`, `comp_attach_w'`). Every component
contains `w'`, `u₀` or `u₁` (else `w` is a cut vertex). A component `Y` without `w'` is attached
to `H - Y` only through `p` and `w`, and `w` is adjacent to it (else `p` is a cut vertex). A
component without `u₀, u₁` is adjacent to `w` (else `q` is a cut vertex).

**The bound of a component** (`T1Cfg.comp_bound`), when `w₀, w₁` have degree `≥ 4`:
* a member `Y` without `w'` is attached through `p` and `w` only (`memberPart_two_ends`): `K₂`
  (then its row is a `u` of degree 2, `h = 1.0590`), four attachment edges (`h ≤ 1`) or `M₈`;
* a member `Y ∋ w'` without `u`'s is attached through `q` and `w`: `K₂` is impossible (`w'` would
  have degree 2), so `h ≤ 1`;
* a member `Y ∋ w', u`: `w'` has `Y`-degree `≥ 3`, so `h ≤ 1.0591`; if `u` is high, two rows of
  `Y`-degree `≥ 3` give `h ≤ 1`; a row of `Y`-degree `≤ 1` gives `h ≤ 1` (`memberPart_deg_bounds`,
  the row-degree data of the members, `ABWClosure19`).
So every component has `bComp ≤ 1.0591`, and `bComp > 1` needs a low `u` inside it.

**One grandchild per child above 1** (`T1Cfg.grand_sum`). With at most one low `u`, each
`b′(G_w) ≤ 1.0591`, and not both `b′(G_{w₀})`, `b′(G_{w₁})` exceed 1: two `K₂`'s would give a
`C₄` through `q`; a `K₂` at `u` in one and a big main component in the other contradict
`deg u = 2`; two big main components make one grandchild connected, hence a member part (a frame,
excluded beforehand). Hence `b′(G_{w₀}) + b′(G_{w₁}) ≤ 2.0591`.

**The rule** `t1_rule_sum`. With this sum bound for a child whose inner neighbours are both high,
and the class bound `c*` for the other child, the T1 certificate is `≤ c*`: all high
`2.0591 · 6θ³θ₀⁷/μ⁶ ≤ 0.98822`, one low `2.0591 θ₀⁶/μ⁴ + θ₀²c*/μ² ≤ 0.99425 c*`.

**Frames.** A grandchild that is itself a member part is the frame `t12_closure_real`.

`c1T1Res : C1T1Res ι κ`, and **`theoremA : TheoremA`**.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

/-! ### The T1 configuration -/

/-- **The T1 configuration** around the row `x`: `x ∼ p, q` and no other column; the other
neighbours of `p` are `u₀ ≠ u₁`, those of `q` are `w₀ ≠ w₁`. -/
structure T1Cfg {ι κ : Type*} [DecidableEq ι] (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ)
    (x : ι) (p q : κ) (u₀ u₁ w₀ w₁ : ι) : Prop where
  hx : x ∈ R
  hp : p ∈ C
  hq : q ∈ C
  hpq : p ≠ q
  hxp : A x p ≠ 0
  hxq : A x q ≠ 0
  hrow : ∀ j ∈ C, A x j ≠ 0 → j = p ∨ j = q
  hu : u₀ ≠ u₁
  hw : w₀ ≠ w₁
  hN₀ : (R.erase x).filter (fun i => A i p ≠ 0) = {u₀, u₁}
  hNq : (R.erase x).filter (fun i => A i q ≠ 0) = {w₀, w₁}

section Cfg

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ} {x : ι} {p q : κ} {u₀ u₁ w₀ w₁ : ι}

namespace T1Cfg

/-- Exchange the two ends. -/
theorem swap (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) : T1Cfg A R C x q p w₀ w₁ u₀ u₁ :=
  ⟨t.hx, t.hq, t.hp, t.hpq.symm, t.hxq, t.hxp, fun j hj hA => (t.hrow j hj hA).symm, t.hw, t.hu,
    t.hNq, t.hN₀⟩

/-- Exchange `w₀` and `w₁`. -/
theorem swapW (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) : T1Cfg A R C x p q u₀ u₁ w₁ w₀ :=
  ⟨t.hx, t.hp, t.hq, t.hpq, t.hxp, t.hxq, t.hrow, t.hu, t.hw.symm, t.hN₀,
    by rw [t.hNq, pair_comm]⟩

/-- Exchange `u₀` and `u₁`. -/
theorem swapU (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) : T1Cfg A R C x p q u₁ u₀ w₀ w₁ :=
  ⟨t.hx, t.hp, t.hq, t.hpq, t.hxp, t.hxq, t.hrow, t.hu.symm, t.hw, by rw [t.hN₀, pair_comm],
    t.hNq⟩

theorem memU (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) {u : ι} (hu : u = u₀ ∨ u = u₁) :
    u ∈ R ∧ u ≠ x ∧ A u p ≠ 0 := by
  have h : u ∈ ({u₀, u₁} : Finset ι) := by rcases hu with rfl | rfl <;> simp
  rw [← t.hN₀] at h
  obtain ⟨h1, h2⟩ := mem_filter.mp h
  exact ⟨mem_of_mem_erase h1, ne_of_mem_erase h1, h2⟩

theorem memW (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) {w : ι} (hw : w = w₀ ∨ w = w₁) :
    w ∈ R ∧ w ≠ x ∧ A w q ≠ 0 :=
  t.swap.memU hw

/-- The neighbours of `p`. -/
theorem nbrP (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) {i : ι} (hi : i ∈ R) (hA : A i p ≠ 0) :
    i = x ∨ i = u₀ ∨ i = u₁ := by
  by_cases hix : i = x
  · exact Or.inl hix
  · have h : i ∈ (R.erase x).filter (fun i => A i p ≠ 0) :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨hix, hi⟩, hA⟩
    rw [t.hN₀] at h
    rcases mem_insert.mp h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (mem_singleton.mp h))

/-- The neighbours of `q`. -/
theorem nbrQ (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) {i : ι} (hi : i ∈ R) (hA : A i q ≠ 0) :
    i = x ∨ i = w₀ ∨ i = w₁ :=
  t.swap.nbrP hi hA

/-- The `u`'s are not adjacent to `q` (`C₄`). -/
theorem u_q (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) (hC4 : C4FreeOn A R C) {u : ι}
    (hu : u = u₀ ∨ u = u₁) : A u q = 0 := by
  obtain ⟨huR, hux, hup⟩ := t.memU hu
  exact C4FreeOn.zero_of_common (hC4 := hC4) t.hx huR (Ne.symm hux) t.hp t.hq t.hpq.symm t.hxp
    hup t.hxq

/-- The `w`'s are not adjacent to `p` (`C₄`). -/
theorem w_p (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) (hC4 : C4FreeOn A R C) {w : ι}
    (hw : w = w₀ ∨ w = w₁) : A w p = 0 :=
  t.swap.u_q hC4 hw

theorem u_ne_w (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) (hC4 : C4FreeOn A R C) {u w : ι}
    (hu : u = u₀ ∨ u = u₁) (hw : w = w₀ ∨ w = w₁) : u ≠ w := fun e =>
  (t.memW hw).2.2 (e ▸ t.u_q hC4 hu)

theorem cdeg_p (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) : cdeg A R p = 3 :=
  cdeg_three_of t.hx t.hxp t.hu t.hN₀

theorem cdeg_q (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) : cdeg A R q = 3 :=
  t.swap.cdeg_p

end T1Cfg

/-! ### Components of a T1 grandchild -/

/-- The vertices of a component of `G = H - x - w - p - q`. -/
theorem t1_comp_sub {x w : ι} {p q : κ} {Y : Finset ι × Finset κ}
    (hY : Y ∈ comps A ((R.erase x).erase w) ((C.erase p).erase q)) :
    (∀ i ∈ Y.1, i ∈ R ∧ i ≠ x ∧ i ≠ w) ∧ (∀ j ∈ Y.2, j ∈ C ∧ j ≠ p ∧ j ≠ q) := by
  have hpart := closedPart_of_mem_comps hY
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · have := hpart.subR hi
    exact ⟨mem_of_mem_erase (mem_of_mem_erase this), ne_of_mem_erase (mem_of_mem_erase this),
      ne_of_mem_erase this⟩
  · have := hpart.subC hj
    exact ⟨mem_of_mem_erase (mem_of_mem_erase this), ne_of_mem_erase (mem_of_mem_erase this),
      ne_of_mem_erase this⟩

/-- A component containing a vertex of another component is that component. -/
theorem comps_eq_of_mem {R' : Finset ι} {C' : Finset κ} {Y Z : Finset ι × Finset κ}
    (hY : Y ∈ comps A R' C') (hZ : Z ∈ comps A R' C') {i : ι} (hiY : i ∈ Y.1) (hiZ : i ∈ Z.1) :
    Z = Y := by
  by_contra hne
  exact disjoint_left.mp (comps_disjoint hZ hY hne).1 hiZ hiY

/-- A component is closed under reachability. -/
theorem mem_comp_of_greach {R' : Finset ι} {C' : Finset κ} {Z : Finset ι × Finset κ}
    (hZ : Z ∈ comps A R' C') {i i' : ι} (hi : i ∈ Z.1)
    (h : GReach A R' C' (.inl i) (.inl i')) : i' ∈ Z.1 := by
  obtain ⟨v, hv, rfl⟩ := mem_comps.mp hZ
  have hvi := (mem_compR.mp hi).2
  have hi' : (.inl i' : ι ⊕ κ) ∈ vset R' C' := h.mem (inl_mem_disjSum.mpr (mem_compR.mp hi).1)
  exact mem_compR.mpr ⟨inl_mem_disjSum.mp hi', hvi.trans h⟩

/-- A graph whose components all equal a member part `Y` is that member part. -/
theorem isMemberPart_of_all_comps {R' : Finset ι} {C' : Finset κ} {Y : Finset ι × Finset κ}
    (hY : Y ∈ comps A R' C') (hall : ∀ Z ∈ comps A R' C', Z = Y)
    (hm : IsMemberPart A Y.1 Y.2) : IsMemberPart A R' C' := by
  have hc : comps A R' C' = {Y} := by
    ext Z; rw [mem_singleton]
    exact ⟨hall Z, fun e => e ▸ hY⟩
  have e1 := comps_biUnion_fst (A := A) (R := R') (C := C')
  have e2 := comps_biUnion_snd (A := A) (R := R') (C := C')
  rw [hc, singleton_biUnion] at e1 e2
  rw [← e1, ← e2]; exact hm

namespace T1Cfg

/-- The neighbours of a row of a component of `G_{w₀}`. -/
theorem comp_row (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) {Y : Finset ι × Finset κ}
    (hY : Y ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q)) {z : ι} (hz : z ∈ Y.1)
    {j : κ} (hj : j ∈ C) (hA : A z j ≠ 0) :
    j ∈ Y.2 ∨ (j = p ∧ (z = u₀ ∨ z = u₁)) ∨ (j = q ∧ z = w₁) := by
  obtain ⟨hYR, -⟩ := t1_comp_sub hY
  obtain ⟨hzR, hzx, hzw⟩ := hYR z hz
  by_cases hjp : j = p
  · subst hjp
    rcases t.nbrP hzR hA with e | e | e
    · exact absurd e hzx
    · exact Or.inr (Or.inl ⟨rfl, Or.inl e⟩)
    · exact Or.inr (Or.inl ⟨rfl, Or.inr e⟩)
  by_cases hjq : j = q
  · subst hjq
    rcases t.nbrQ hzR hA with e | e | e
    · exact absurd e hzx
    · exact absurd e hzw
    · exact Or.inr (Or.inr ⟨rfl, e⟩)
  exact Or.inl ((closedPart_of_mem_comps hY).closedR z hz j
    (mem_erase.mpr ⟨hjq, mem_erase.mpr ⟨hjp, hj⟩⟩) hA)

/-- The neighbours of a column of a component of `G_{w₀}`. -/
theorem comp_col (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) {Y : Finset ι × Finset κ}
    (hY : Y ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q)) {z : κ} (hz : z ∈ Y.2)
    {i : ι} (hi : i ∈ R) (hA : A i z ≠ 0) : i ∈ Y.1 ∨ i = w₀ := by
  obtain ⟨-, hYC⟩ := t1_comp_sub hY
  obtain ⟨hzC, hzp, hzq⟩ := hYC z hz
  by_cases hiw : i = w₀
  · exact Or.inr hiw
  by_cases hix : i = x
  · subst hix
    rcases t.hrow z hzC hA with e | e
    · exact absurd e hzp
    · exact absurd e hzq
  exact Or.inl ((closedPart_of_mem_comps hY).closedC z hz i
    (mem_erase.mpr ⟨hiw, mem_erase.mpr ⟨hix, hi⟩⟩) hA)

/-- **Every component of `G_{w₀}` contains `w₁`, `u₀` or `u₁`** (else `w₀` is a cut vertex). -/
theorem comp_mem (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) (hncv : ¬ HasCutVertex A R C)
    {Y : Finset ι × Finset κ} (hY : Y ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q)) :
    w₁ ∈ Y.1 ∨ u₀ ∈ Y.1 ∨ u₁ ∈ Y.1 := by
  by_contra hn
  push_neg at hn
  obtain ⟨h1, h2, h3⟩ := hn
  obtain ⟨hYR, hYC⟩ := t1_comp_sub hY
  obtain ⟨v, hv, hYv⟩ := mem_comps.mp hY
  have hne : (vset Y.1 Y.2).Nonempty :=
    ⟨v, by rw [← hYv]; exact mem_comp_of_reach hv (GReach.rfl' v)⟩
  obtain ⟨hw₀R, hw₀x, -⟩ := t.memW (Or.inl rfl)
  apply hncv
  refine hasCutVertex_of_closed_row hw₀R (fun i hi => mem_erase.mpr ⟨(hYR i hi).2.2, (hYR i hi).1⟩)
    (fun j hj => (hYC j hj).1) ?_ ?_ hne (w := .inl x)
    (inl_mem_disjSum.mpr (mem_erase.mpr ⟨Ne.symm hw₀x, t.hx⟩))
    (fun hh => (hYR _ (inl_mem_disjSum.mp hh)).2.1 rfl)
  · intro i hi j hj hA
    rcases t.comp_row hY hi hj hA with h | ⟨-, e | e⟩ | ⟨-, e⟩
    · exact h
    · exact absurd (e ▸ hi) h2
    · exact absurd (e ▸ hi) h3
    · exact absurd (e ▸ hi) h1
  · intro j hj i hi hA
    exact t.comp_col hY hj hi hA

/-- **A component of `G_{w₀}` without `w₁` is adjacent to `w₀`** (else `p` is a cut vertex). -/
theorem comp_attach_w (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) (hncv : ¬ HasCutVertex A R C)
    {Y : Finset ι × Finset κ} (hY : Y ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q))
    (hw₁ : w₁ ∉ Y.1) : ∃ c ∈ Y.2, A w₀ c ≠ 0 := by
  by_contra hn
  push_neg at hn
  obtain ⟨hYR, hYC⟩ := t1_comp_sub hY
  obtain ⟨v, hv, hYv⟩ := mem_comps.mp hY
  have hne : (vset Y.1 Y.2).Nonempty :=
    ⟨v, by rw [← hYv]; exact mem_comp_of_reach hv (GReach.rfl' v)⟩
  apply hncv
  refine hasCutVertex_of_closed_col t.hp (fun i hi => (hYR i hi).1)
    (fun j hj => mem_erase.mpr ⟨(hYC j hj).2.1, (hYC j hj).1⟩) ?_ ?_ hne (w := .inl x)
    (inl_mem_disjSum.mpr t.hx) (fun hh => (hYR _ (inl_mem_disjSum.mp hh)).2.1 rfl)
  · intro i hi j hj hA
    rcases t.comp_row hY hi hj hA with h | ⟨e, -⟩ | ⟨-, e⟩
    · exact Or.inl h
    · exact Or.inr e
    · exact absurd (e ▸ hi) hw₁
  · intro j hj i hi hA
    rcases t.comp_col hY hj hi hA with h | e
    · exact h
    · exact absurd (e ▸ hA) (hn j hj ▸ by simp)

/-- **A component of `G_{w₀}` without `u₀, u₁` is adjacent to `w₀`** (else `q` is a cut
vertex). -/
theorem comp_attach_w' (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) (hncv : ¬ HasCutVertex A R C)
    {Y : Finset ι × Finset κ} (hY : Y ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q))
    (hu₀ : u₀ ∉ Y.1) (hu₁ : u₁ ∉ Y.1) : ∃ c ∈ Y.2, A w₀ c ≠ 0 := by
  by_contra hn
  push_neg at hn
  obtain ⟨hYR, hYC⟩ := t1_comp_sub hY
  obtain ⟨v, hv, hYv⟩ := mem_comps.mp hY
  have hne : (vset Y.1 Y.2).Nonempty :=
    ⟨v, by rw [← hYv]; exact mem_comp_of_reach hv (GReach.rfl' v)⟩
  apply hncv
  refine hasCutVertex_of_closed_col t.hq (fun i hi => (hYR i hi).1)
    (fun j hj => mem_erase.mpr ⟨(hYC j hj).2.2, (hYC j hj).1⟩) ?_ ?_ hne (w := .inl x)
    (inl_mem_disjSum.mpr t.hx) (fun hh => (hYR _ (inl_mem_disjSum.mp hh)).2.1 rfl)
  · intro i hi j hj hA
    rcases t.comp_row hY hi hj hA with h | ⟨-, e | e⟩ | ⟨e, -⟩
    · exact Or.inl h
    · exact absurd (e ▸ hi) hu₀
    · exact absurd (e ▸ hi) hu₁
    · exact Or.inr e
  · intro j hj i hi hA
    rcases t.comp_col hY hj hi hA with h | e
    · exact h
    · exact absurd (e ▸ hA) (hn j hj ▸ by simp)

end T1Cfg

/-! ### The bound of a component -/

/-- `h(K₂) = (μ²θ⁴)⁻¹ ≤ 1.0591`. -/
theorem hK2_le : (μ ^ 2 * θ ^ 4)⁻¹ ≤ 1.0591 := by
  have hμ := μ_pos; have hθ := θ_pos
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  calc (1.0591 : ℝ)⁻¹ ≤ (1.2548346928 : ℝ) ^ 2 * θ ^ 4 := by norm_num [θ]
    _ ≤ μ ^ 2 * θ ^ 4 := by gcongr; exact μ_ge

/-- A row whose neighbours lie in `Y2` and one more column `c` has at least `deg - 1` neighbours
in `Y2`. -/
theorem rdeg_le_filter_succ {z : ι} {Y2 : Finset κ} {c : κ}
    (hsub : ∀ j ∈ C, A z j ≠ 0 → j ∈ Y2 ∨ j = c) :
    rdeg A C z ≤ (Y2.filter fun j => A z j ≠ 0).card + 1 := by
  unfold rdeg
  have h : C.filter (fun j => A z j ≠ 0) ⊆ insert c (Y2.filter fun j => A z j ≠ 0) := by
    intro j hj
    obtain ⟨hjC, hA⟩ := mem_filter.mp hj
    rcases hsub j hjC hA with h | h
    · exact mem_insert_of_mem (mem_filter.mpr ⟨h, hA⟩)
    · rw [h]; exact mem_insert_self _ _
  exact (card_le_card h).trans (card_insert_le _ _)

namespace T1Cfg

/-- **The bound of a component of a T1 grandchild** `G_{w₀}`, with `w₀, w₁` of degree `≥ 4`:
`bComp ≤ 1.0591`, and `bComp > 1` only for a component containing a `u` of degree `≤ 3` that is
either a `K₂` (the `u` has degree 2, its other neighbour `c` is adjacent to `w₀`) or a member
containing `w₁` in which `u` has at least two neighbours. -/
theorem comp_bound (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (hncv : ¬ HasCutVertex A R C)
    (hnp : ¬ HasP4 A R C) (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) (hw₀ : 3 < rdeg A C w₀)
    (hw₁ : 3 < rdeg A C w₁) {Y : Finset ι × Finset κ}
    (hY : Y ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q)) :
    bComp A Y.1 Y.2 ≤ 1.0591 ∧ (1 < bComp A Y.1 Y.2 → ∃ u, (u = u₀ ∨ u = u₁) ∧
      rdeg A C u ≤ 3 ∧ u ∈ Y.1 ∧
      ((∃ c ∈ C, c ≠ p ∧ c ≠ q ∧ A u c ≠ 0 ∧ A w₀ c ≠ 0 ∧ ∀ j ∈ C, A u j ≠ 0 → j = p ∨ j = c) ∨
        (w₁ ∈ Y.1 ∧ IsMemberPart A Y.1 Y.2 ∧ 2 ≤ (Y.2.filter fun j => A u j ≠ 0).card))) := by
  obtain ⟨hYR, hYC⟩ := t1_comp_sub hY
  have hYsR : Y.1 ⊆ R := fun i hi => (hYR i hi).1
  have hYsC : Y.2 ⊆ C := fun j hj => (hYC j hj).1
  have le1 : ∀ b : ℝ, b ≤ 1 → b ≤ 1.0591 ∧ (1 < b → False) := fun b hb =>
    ⟨by linarith, fun h => by linarith⟩
  by_cases hm : IsMemberPart A Y.1 Y.2
  swap
  · rw [bComp_of_not_member hm]
    obtain ⟨h1, h2⟩ := le1 (classBound A Y.1 Y.2) classBound_le_one
    exact ⟨h1, fun h => (h2 h).elim⟩
  have hb := memberPart_deg_bounds h01 hYsR hYsC hm
  obtain ⟨hw₀R, -, -⟩ := t.memW (Or.inl rfl)
  obtain ⟨-, -, hw₁q⟩ := t.memW (Or.inr rfl)
  have hpY : p ∉ Y.2 := fun h => (hYC p h).2.1 rfl
  have hqY : q ∉ Y.2 := fun h => (hYC q h).2.2 rfl
  have hw₀Y : w₀ ∉ Y.1 := fun h => (hYR w₀ h).2.2 rfl
  have hdw₀ : 3 ≤ rdeg A C w₀ := by omega
  by_cases hw₁Y : w₁ ∈ Y.1
  · -- the main component
    have hdw₁ : 3 ≤ (Y.2.filter fun j => A w₁ j ≠ 0).card := by
      have := rdeg_le_filter_succ (A := A) (C := C) (z := w₁) (Y2 := Y.2) (c := q)
        (fun j hj hA => by
          rcases t.comp_row hY hw₁Y hj hA with h | ⟨-, e | e⟩ | ⟨e, -⟩
          · exact Or.inl h
          · exact absurd e (t.u_ne_w hC4 (Or.inl rfl) (Or.inr rfl)).symm
          · exact absurd e (t.u_ne_w hC4 (Or.inr rfl) (Or.inr rfl)).symm
          · exact Or.inr e)
      omega
    by_cases hU : u₀ ∈ Y.1 ∨ u₁ ∈ Y.1
    · by_cases hhi : ∃ u, (u = u₀ ∨ u = u₁) ∧ u ∈ Y.1 ∧ 3 < rdeg A C u
      · obtain ⟨u, hu, huY, hud⟩ := hhi
        have hdu : 3 ≤ (Y.2.filter fun j => A u j ≠ 0).card := by
          have := rdeg_le_filter_succ (A := A) (C := C) (z := u) (Y2 := Y.2) (c := p)
            (fun j hj hA => by
              rcases t.comp_row hY huY hj hA with h | ⟨e, -⟩ | ⟨-, e⟩
              · exact Or.inl h
              · exact Or.inr e
              · exact absurd e (t.u_ne_w hC4 hu (Or.inr rfl)))
          omega
        obtain ⟨h1, h2⟩ := le1 _ (hb.2.1 ⟨w₁, hw₁Y, u, huY,
          (t.u_ne_w hC4 hu (Or.inr rfl)).symm, hdw₁, hdu⟩)
        exact ⟨h1, fun h => (h2 h).elim⟩
      · push_neg at hhi
        obtain ⟨u, hu, huY⟩ : ∃ u, (u = u₀ ∨ u = u₁) ∧ u ∈ Y.1 := by
          rcases hU with h | h
          · exact ⟨u₀, Or.inl rfl, h⟩
          · exact ⟨u₁, Or.inr rfl, h⟩
        refine ⟨hb.1 ⟨w₁, hw₁Y, hdw₁⟩, fun hgt => ⟨u, hu, hhi u hu huY, huY,
          Or.inr ⟨hw₁Y, hm, ?_⟩⟩⟩
        by_contra hlt
        push_neg at hlt
        have := hb.2.2 ⟨w₁, hw₁Y, hdw₁⟩ ⟨u, huY, by omega⟩
        linarith
    · -- no `u`: attached through `q` and `w₀`
      push_neg at hU
      obtain ⟨hu₀Y, hu₁Y⟩ := hU
      have hR' : ∀ z ∈ Y.1, ∀ j ∈ C, A z j ≠ 0 → j ∈ Y.2 ∨ j = q := by
        intro z hz j hj hA
        rcases t.comp_row hY hz hj hA with h | ⟨-, e | e⟩ | ⟨e, -⟩
        · exact Or.inl h
        · exact absurd (e ▸ hz) hu₀Y
        · exact absurd (e ▸ hz) hu₁Y
        · exact Or.inr e
      obtain ⟨c, hcY, hc⟩ := t.comp_attach_w' hncv hY hu₀Y hu₁Y
      rcases memberPart_two_ends h01 hC4 hmin hnp hYsR hYsC hm t.hq hw₀R hqY hw₀Y hR'
          (fun z hz i hi hA => t.comp_col hY hz hi hA) (by rw [t.cdeg_q]) hdw₀
          (card_pos.mpr ⟨w₁, mem_filter.mpr ⟨hw₁Y, hw₁q⟩⟩)
          (card_pos.mpr ⟨c, mem_filter.mpr ⟨hcY, hc⟩⟩) with
        ⟨-, hK2⟩ | ⟨-, hle⟩ | ⟨hle, -⟩
      · -- `K₂` would make `w₁` a vertex of degree 2
        exfalso
        have := rdeg_le_filter_succ (A := A) (C := C) (z := w₁) (Y2 := Y.2) (c := q)
          (hR' w₁ hw₁Y)
        have h2 := card_le_card (filter_subset (fun j => A w₁ j ≠ 0) Y.2)
        omega
      · obtain ⟨h1, h2⟩ := le1 _ hle
        exact ⟨h1, fun h => (h2 h).elim⟩
      · obtain ⟨h1, h2⟩ := le1 (bComp A Y.1 Y.2) (by linarith)
        exact ⟨h1, fun h => (h2 h).elim⟩
  · -- a side component: attached through `p` and `w₀`
    have hR' : ∀ z ∈ Y.1, ∀ j ∈ C, A z j ≠ 0 → j ∈ Y.2 ∨ j = p := by
      intro z hz j hj hA
      rcases t.comp_row hY hz hj hA with h | ⟨e, -⟩ | ⟨-, e⟩
      · exact Or.inl h
      · exact Or.inr e
      · exact absurd (e ▸ hz) hw₁Y
    obtain ⟨u, hu, huY⟩ : ∃ u, (u = u₀ ∨ u = u₁) ∧ u ∈ Y.1 := by
      rcases t.comp_mem hncv hY with h | h | h
      · exact absurd h hw₁Y
      · exact ⟨u₀, Or.inl rfl, h⟩
      · exact ⟨u₁, Or.inr rfl, h⟩
    obtain ⟨huR, -, hup⟩ := t.memU hu
    obtain ⟨c, hcY, hc⟩ := t.comp_attach_w hncv hY hw₁Y
    rcases memberPart_two_ends h01 hC4 hmin hnp hYsR hYsC hm t.hp hw₀R hpY hw₀Y hR'
        (fun z hz i hi hA => t.comp_col hY hz hi hA) (by rw [t.cdeg_p]) hdw₀
        (card_pos.mpr ⟨u, mem_filter.mpr ⟨huY, hup⟩⟩)
        (card_pos.mpr ⟨c, mem_filter.mpr ⟨hcY, hc⟩⟩) with
      ⟨hK1, hK2⟩ | ⟨-, hle⟩ | ⟨hle, -⟩
    · -- `K₂`: its row is `u`, of degree 2
      obtain ⟨c', hc'⟩ := card_eq_one.mp hK2
      have hY2 : Y.2 = {c} := by
        rw [hc'] at hcY ⊢; rw [mem_singleton.mp hcY]
      obtain ⟨a, ha⟩ := card_eq_one.mp hK1
      have hY1 : Y.1 = {u} := by
        rw [ha] at huY ⊢; rw [mem_singleton.mp huY]
      have hnbr : ∀ j ∈ C, A u j ≠ 0 → j = p ∨ j = c := by
        intro j hj hA
        rcases hR' u huY j hj hA with h | h
        · rw [hY2] at h; exact Or.inr (mem_singleton.mp h)
        · exact Or.inl h
      have hdu2 : 2 ≤ rdeg A C u := hmin (.inl u) (inl_mem_disjSum.mpr huR)
      have hsub : C.filter (fun j => A u j ≠ 0) ⊆ {p, c} := by
        intro j hj
        obtain ⟨hjC, hA⟩ := mem_filter.mp hj
        rcases hnbr j hjC hA with rfl | rfl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_singleton_self _)
      have huc : A u c ≠ 0 := by
        intro h0
        have hsub' : C.filter (fun j => A u j ≠ 0) ⊆ {p} := by
          intro j hj
          obtain ⟨hjC, hA⟩ := mem_filter.mp hj
          rcases hnbr j hjC hA with rfl | rfl
          · exact mem_singleton_self _
          · exact absurd h0 hA
        have := card_le_card hsub'
        rw [card_singleton] at this
        unfold rdeg at hdu2; omega
      have hdu : rdeg A C u ≤ 3 := by
        have := (card_le_card hsub).trans card_le_two
        unfold rdeg; omega
      have hcC := (hYC c hcY).1
      have h1 : A u c = 1 := by have := h01 u huR c hcC; omega
      have hbK : bComp A Y.1 Y.2 = (μ ^ 2 * θ ^ 4)⁻¹ := by
        rw [hY1, hY2]; exact bComp_K2 h1
      refine ⟨by rw [hbK]; exact hK2_le, fun _ => ⟨u, hu, hdu, huY, Or.inl ⟨c, hcC,
        (hYC c hcY).2.1, (hYC c hcY).2.2, huc, hc, hnbr⟩⟩⟩
    · obtain ⟨h1, h2⟩ := le1 _ hle
      exact ⟨h1, fun h => (h2 h).elim⟩
    · obtain ⟨h1, h2⟩ := le1 (bComp A Y.1 Y.2) (by linarith)
      exact ⟨h1, fun h => (h2 h).elim⟩

/-- **A T1 grandchild has `b′ ≤ 1.0591`** (`w₀, w₁` high, at most one `u` low): only the
component of the low `u` can exceed 1. -/
theorem grand_bound (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (hncv : ¬ HasCutVertex A R C)
    (hnp : ¬ HasP4 A R C) (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) (hw₀ : 3 < rdeg A C w₀)
    (hw₁ : 3 < rdeg A C w₁) (hlow : 3 < rdeg A C u₀ ∨ 3 < rdeg A C u₁) :
    bPrime A ((R.erase x).erase w₀) ((C.erase p).erase q) ≤ 1.0591 := by
  by_cases hall : ∀ Y ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q),
      bComp A Y.1 Y.2 ≤ 1
  · exact (prod_le_one (fun _ _ => bComp_nonneg) hall).trans (by norm_num)
  push_neg at hall
  obtain ⟨Y, hY, hgt⟩ := hall
  obtain ⟨u, hu, hul, huY, -⟩ := (t.comp_bound h01 hC4 hmin hncv hnp hw₀ hw₁ hY).2 hgt
  unfold bPrime
  rw [← mul_prod_erase _ _ hY]
  have hrest : ∏ Z ∈ (comps A ((R.erase x).erase w₀) ((C.erase p).erase q)).erase Y,
      bComp A Z.1 Z.2 ≤ 1 := by
    refine prod_le_one (fun _ _ => bComp_nonneg) fun Z hZ => ?_
    by_contra hZgt
    push_neg at hZgt
    obtain ⟨u', hu', hul', hu'Z, -⟩ :=
      (t.comp_bound h01 hC4 hmin hncv hnp hw₀ hw₁ (mem_of_mem_erase hZ)).2 hZgt
    have huu : u' ≠ u := fun e =>
      ne_of_mem_erase hZ (comps_eq_of_mem hY (mem_of_mem_erase hZ) huY (e ▸ hu'Z))
    rcases hu with rfl | rfl <;> rcases hu' with rfl | rfl
    · exact huu rfl
    · omega
    · omega
    · exact huu rfl
  calc bComp A Y.1 Y.2 * ∏ Z ∈ (comps A ((R.erase x).erase w₀) ((C.erase p).erase q)).erase Y,
        bComp A Z.1 Z.2 ≤ 1.0591 * 1 :=
        mul_le_mul (t.comp_bound h01 hC4 hmin hncv hnp hw₀ hw₁ hY).1 hrest
          (prod_nonneg fun _ _ => bComp_nonneg) (by norm_num)
    _ = 1.0591 := mul_one _

/-- Every component of `G_{w₀}` is the component `Y` holding `w₁`, `u₀` and `u₁`. -/
theorem all_comps_eq (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) (hncv : ¬ HasCutVertex A R C)
    {Y : Finset ι × Finset κ} (hY : Y ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q))
    (h1 : w₁ ∈ Y.1) (h2 : u₀ ∈ Y.1) (h3 : u₁ ∈ Y.1) :
    ∀ Z ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q), Z = Y := by
  intro Z hZ
  rcases t.comp_mem hncv hZ with h | h | h
  · exact comps_eq_of_mem hY hZ h1 h
  · exact comps_eq_of_mem hY hZ h2 h
  · exact comps_eq_of_mem hY hZ h3 h

/-- **Two big main components** (members containing `w₁`, resp. `w₀`, and `u₀`) make one of
the grandchildren a member part: the component of `u₁` in `G_{w₀}` is attached to `w₀`, so in
`G_{w₁}` the component of `w₀` holds `u₀` and `u₁`, and it is everything. -/
theorem not_both_main (hC4 : C4FreeOn A R C) (hncv : ¬ HasCutVertex A R C)
    (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) {Y₀ Y₁ : Finset ι × Finset κ}
    (hY₀ : Y₀ ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q))
    (hY₁ : Y₁ ∈ comps A ((R.erase x).erase w₁) ((C.erase p).erase q))
    (hw₁Y₀ : w₁ ∈ Y₀.1) (hu₀Y₀ : u₀ ∈ Y₀.1) (hm₀ : IsMemberPart A Y₀.1 Y₀.2)
    (hw₀Y₁ : w₀ ∈ Y₁.1) (hu₀Y₁ : u₀ ∈ Y₁.1) (hm₁ : IsMemberPart A Y₁.1 Y₁.2)
    (hnm₀ : ¬ IsMemberPart A ((R.erase x).erase w₀) ((C.erase p).erase q))
    (hnm₁ : ¬ IsMemberPart A ((R.erase x).erase w₁) ((C.erase p).erase q)) : False := by
  have hu₁Y₀ : u₁ ∉ Y₀.1 := fun h =>
    hnm₀ (isMemberPart_of_all_comps hY₀ (t.all_comps_eq hncv hY₀ hw₁Y₀ hu₀Y₀ h) hm₀)
  obtain ⟨hu₁R, hu₁x, -⟩ := t.memU (Or.inr rfl)
  obtain ⟨hw₀R, hw₀x, -⟩ := t.memW (Or.inl rfl)
  have hu₁w₀ : u₁ ≠ w₀ := t.u_ne_w hC4 (Or.inr rfl) (Or.inl rfl)
  have hu₁G₀ : u₁ ∈ (R.erase x).erase w₀ := mem_erase.mpr ⟨hu₁w₀, mem_erase.mpr ⟨hu₁x, hu₁R⟩⟩
  have hv : (.inl u₁ : ι ⊕ κ) ∈ vset ((R.erase x).erase w₀) ((C.erase p).erase q) :=
    inl_mem_disjSum.mpr hu₁G₀
  have hK : (compR A ((R.erase x).erase w₀) ((C.erase p).erase q) (.inl u₁),
      compC A ((R.erase x).erase w₀) ((C.erase p).erase q) (.inl u₁)) ∈
        comps A ((R.erase x).erase w₀) ((C.erase p).erase q) :=
    mem_comps.mpr ⟨_, hv, rfl⟩
  have hu₁K : u₁ ∈ compR A ((R.erase x).erase w₀) ((C.erase p).erase q) (.inl u₁) :=
    mem_compR.mpr ⟨hu₁G₀, GReach.rfl' _⟩
  have hKY₀ : (compR A ((R.erase x).erase w₀) ((C.erase p).erase q) (.inl u₁),
      compC A ((R.erase x).erase w₀) ((C.erase p).erase q) (.inl u₁)) ≠ Y₀ := fun e =>
    hu₁Y₀ (by rw [← e]; exact hu₁K)
  have hw₁K : w₁ ∉ compR A ((R.erase x).erase w₀) ((C.erase p).erase q) (.inl u₁) := fun h =>
    disjoint_left.mp (comps_disjoint hK hY₀ hKY₀).1 h hw₁Y₀
  obtain ⟨c, hcK, hw₀c⟩ := t.comp_attach_w hncv hK hw₁K
  -- in `G_{w₁}`, `u₁` reaches `w₀` through its component in `G_{w₀}`
  have hKR : compR A ((R.erase x).erase w₀) ((C.erase p).erase q) (.inl u₁) ⊆
      (R.erase x).erase w₁ := by
    intro i hi
    exact mem_erase.mpr ⟨fun e => hw₁K (e ▸ hi), mem_of_mem_erase (compR_subset _ hi)⟩
  have hreach : GReach A ((R.erase x).erase w₁) ((C.erase p).erase q) (.inl u₁) (.inl w₀) := by
    have h1 := GReach.mono hKR (compC_subset _) (reach_in_comp (mem_compC.mp hcK).2)
    have hw₀G₁ : w₀ ∈ (R.erase x).erase w₁ := mem_erase.mpr ⟨t.hw, mem_erase.mpr ⟨hw₀x, hw₀R⟩⟩
    exact h1.tail ⟨hw₀G₁, compC_subset _ hcK, hw₀c⟩
  -- so every component of `G_{w₁}` is `Y₁`
  apply hnm₁
  refine isMemberPart_of_all_comps hY₁ (fun Z hZ => ?_) hm₁
  rcases t.swapW.comp_mem hncv hZ with h | h | h
  · exact comps_eq_of_mem hY₁ hZ hw₀Y₁ h
  · exact comps_eq_of_mem hY₁ hZ hu₀Y₁ h
  · exact comps_eq_of_mem hY₁ hZ hw₀Y₁ (mem_comp_of_greach hZ h hreach)

/-- **The two grandchildren of a T1 child** (`w₀, w₁` high, at most one `u` low, neither
grandchild a member part): `b′(G_{w₀}) + b′(G_{w₁}) ≤ 2.0591`. -/
theorem grand_sum (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (hncv : ¬ HasCutVertex A R C)
    (hnp : ¬ HasP4 A R C) (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) (hw₀ : 3 < rdeg A C w₀)
    (hw₁ : 3 < rdeg A C w₁) (hlow : 3 < rdeg A C u₀ ∨ 3 < rdeg A C u₁)
    (hnm₀ : ¬ IsMemberPart A ((R.erase x).erase w₀) ((C.erase p).erase q))
    (hnm₁ : ¬ IsMemberPart A ((R.erase x).erase w₁) ((C.erase p).erase q)) :
    bPrime A ((R.erase x).erase w₀) ((C.erase p).erase q) +
      bPrime A ((R.erase x).erase w₁) ((C.erase p).erase q) ≤ 2.0591 := by
  have t' := t.swapW
  have b₀ := t.grand_bound h01 hC4 hmin hncv hnp hw₀ hw₁ hlow
  have b₁ := t'.grand_bound h01 hC4 hmin hncv hnp hw₁ hw₀ hlow
  by_cases h0 : ∀ Y ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q), bComp A Y.1 Y.2 ≤ 1
  · have : bPrime A ((R.erase x).erase w₀) ((C.erase p).erase q) ≤ 1 :=
      prod_le_one (fun _ _ => bComp_nonneg) h0
    linarith
  by_cases h1 : ∀ Y ∈ comps A ((R.erase x).erase w₁) ((C.erase p).erase q), bComp A Y.1 Y.2 ≤ 1
  · have : bPrime A ((R.erase x).erase w₁) ((C.erase p).erase q) ≤ 1 :=
      prod_le_one (fun _ _ => bComp_nonneg) h1
    linarith
  exfalso
  push_neg at h0 h1
  obtain ⟨Y₀, hY₀, hg₀⟩ := h0
  obtain ⟨Y₁, hY₁, hg₁⟩ := h1
  obtain ⟨u, hu, hul, huY₀, hE₀⟩ := (t.comp_bound h01 hC4 hmin hncv hnp hw₀ hw₁ hY₀).2 hg₀
  obtain ⟨u', hu', hul', hu'Y₁, hE₁⟩ := (t'.comp_bound h01 hC4 hmin hncv hnp hw₁ hw₀ hY₁).2 hg₁
  have huu : u' = u := by
    by_contra hne
    rcases hu with rfl | rfl <;> rcases hu' with rfl | rfl
    · exact hne rfl
    · omega
    · omega
    · exact hne rfl
  rw [huu] at hu'Y₁ hE₁
  obtain ⟨hw₀R, -, hw₀q⟩ := t.memW (Or.inl rfl)
  obtain ⟨hw₁R, -, hw₁q⟩ := t.memW (Or.inr rfl)
  rcases hE₀ with ⟨c, hcC, hcp, hcq, huc, hw₀c, hnbr⟩ | ⟨hw₁Y₀, hm₀, hd₀⟩ <;>
    rcases hE₁ with ⟨c', hc'C, hc'p, hc'q, huc', hw₁c', hnbr'⟩ | ⟨hw₀Y₁, hm₁, hd₁⟩
  · -- two `K₂`'s at `u`: `w₀, w₁` share `q` and `c`, a `C₄`
    have hcc : c' = c := (hnbr c' hc'C huc').resolve_left hc'p
    rw [hcc] at hw₁c'
    rcases hC4 w₀ hw₀R w₁ hw₁R t.hw q t.hq c hcC (Ne.symm hcq) with h | h | h | h
    · exact hw₀q h
    · exact hw₀c h
    · exact hw₁q h
    · exact hw₁c' h
  · -- `u` has degree 2, so at most one neighbour in the main component of `G_{w₁}`
    have hsub : Y₁.2.filter (fun j => A u j ≠ 0) ⊆ {c} := by
      intro j hj
      obtain ⟨hjY, hA⟩ := mem_filter.mp hj
      obtain ⟨hjC, hjp, -⟩ := (t1_comp_sub hY₁).2 j hjY
      rcases hnbr j hjC hA with e | e
      · exact absurd e hjp
      · rw [e]; exact mem_singleton_self _
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  · have hsub : Y₀.2.filter (fun j => A u j ≠ 0) ⊆ {c'} := by
      intro j hj
      obtain ⟨hjY, hA⟩ := mem_filter.mp hj
      obtain ⟨hjC, hjp, -⟩ := (t1_comp_sub hY₀).2 j hjY
      rcases hnbr' j hjC hA with e | e
      · exact absurd e hjp
      · rw [e]; exact mem_singleton_self _
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  · -- two big main components
    rcases hu with rfl | rfl
    · exact t.not_both_main hC4 hncv hY₀ hY₁ hw₁Y₀ huY₀ hm₀ hw₀Y₁ hu'Y₁ hm₁ hnm₀ hnm₁
    · exact t.swapU.not_both_main hC4 hncv hY₀ hY₁ hw₁Y₀ huY₀ hm₀ hw₀Y₁ hu'Y₁ hm₁ hnm₀ hnm₁

/-- **The T1 grandchild frame** (`t12_closure_real`): if `G_{w₀}` is a member part, then
`pm(H) ≤ c* Ψ(H)` or `H` is a member part. -/
theorem frame (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁)
    (hm : IsMemberPart A ((R.erase x).erase w₀) ((C.erase p).erase q)) :
    IHBound A R C cStar ∨ IsMemberPart A R C := by
  obtain ⟨hw₀R, hw₀x, hw₀q⟩ := t.memW (Or.inl rfl)
  obtain ⟨hw₁R, hw₁x, hw₁q⟩ := t.memW (Or.inr rfl)
  have hw₀p := t.w_p hC4 (Or.inl rfl)
  have hNp : ((R.erase w₀).erase x).filter (fun i => A i p ≠ 0) = {u₀, u₁} := by
    rw [erase_right_comm, filter_erase, t.hN₀]
    refine erase_eq_of_not_mem ?_
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun e => t.u_ne_w hC4 (Or.inl rfl) (Or.inl rfl) e.symm,
      fun e => t.u_ne_w hC4 (Or.inr rfl) (Or.inl rfl) e.symm⟩
  have hW : ∃ j ∈ C, j ≠ p ∧ j ≠ q ∧ A w₀ j ≠ 0 := by
    have hd : 2 ≤ rdeg A C w₀ := hmin (.inl w₀) (inl_mem_disjSum.mpr hw₀R)
    obtain ⟨j, hj, hjq⟩ := exists_mem_ne
      (show 1 < (C.filter fun j => A w₀ j ≠ 0).card by unfold rdeg at hd; omega) q
    obtain ⟨hjC, hA⟩ := mem_filter.mp hj
    exact ⟨j, hjC, fun e => hA (e ▸ hw₀p), hjq, hA⟩
  refine t12_closure_real h01 hC4 (x := x) (w := w₀) (sq := w₁) (p := p) (q := q) t.hx hw₀R
    (Ne.symm hw₀x) t.hp t.hq t.hpq t.hxp t.hxq hw₀q hw₀p ?_ hw₁R hw₁x (Ne.symm t.hw) hw₁q ?_
    (by rw [hNp, card_pair t.hu]; norm_num) (by rw [hNp, card_pair t.hu]) hW
    (by rwa [erase_right_comm, erase_right_comm (s := C)] at hm)
  · intro j hj hjp hjq
    by_contra hA
    rcases t.hrow j hj hA with e | e
    · exact hjp e
    · exact hjq e
  · intro i hi hix hiw₀ hiw₁
    by_contra hA
    rcases t.nbrQ hi hA with e | e | e
    · exact hix e
    · exact hiw₀ e
    · exact hiw₁ e

end T1Cfg

end Cfg

/-! ### The numeric rule -/

section Arith

/-- The T1 closed form with sum-bounded children (all four outer neighbours high):
`2.0591 · 6 θ³ θ₀⁷/μ⁶ ≤ 1` (value 0.98822). -/
theorem t1_sum_closed_allHigh : 2.0591 * (6 * θ ^ 3 * θ₀ ^ 7 / μ ^ 6) ≤ 1 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (42 : ℕ) ≠ 0),
    show (2.0591 * (6 * θ ^ 3 * θ₀ ^ 7 / μ ^ 6)) ^ 42 =
      2.0591 ^ 42 * 6 ^ 42 * θ ^ 126 * (θ₀ ^ 42) ^ 7 / (μ ^ 42) ^ 6 by ring,
    θ₀_pow_42, μ_pow_42, θ]
  norm_num

/-- The T1 closed form with one low outer neighbour: `2.0591 θ₀⁶/μ⁴ + θ₀² c*/μ² ≤ c*`
(value 0.99425 c*). -/
theorem t1_sum_closed_oneLow : 2.0591 * (θ₀ ^ 6 / μ ^ 4) + θ₀ ^ 2 * cStar / μ ^ 2 ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have hμ' : μ ≠ 0 := hμ.ne'; have hθ' : θ ≠ 0 := hθ.ne'
  have e : 2.0591 * (θ₀ ^ 6 / μ ^ 4) + θ₀ ^ 2 * cStar / μ ^ 2 =
      2.0591 * θ₀ ^ 6 / μ ^ 4 + θ₀ ^ 2 / (3 * θ ^ 4) := by
    rw [cStar]; field_simp; ring
  rw [e, cStar]
  calc 2.0591 * θ₀ ^ 6 / μ ^ 4 + θ₀ ^ 2 / (3 * θ ^ 4)
      ≤ 2.0591 * (0.8945098943 : ℝ) ^ 6 / (1.2548346928 : ℝ) ^ 4 +
          (0.8945098943 : ℝ) ^ 2 / (3 * θ ^ 4) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- A T1 child: `min(class bound, 2.0591 · t1Gx)` when both of its inner neighbours are high (its
two grandchildren have bounds of sum `≤ 2.0591`), its class bound otherwise. -/
noncomputable def t1ChildS (a b c d : ℕ) : ℝ :=
  if 3 < c ∧ 3 < d then min (t1One a b) (2.0591 * t1Gx a b c d) else t1One a b

theorem t1Gx_swap_high {a b c d : ℕ} (h₃ : 3 < c) (h₄ : 3 < d) :
    t1Gx a b d c = t1Gx a b c d := by
  simp [t1Gx, gT, r, show ¬ c ≤ 3 by omega, show ¬ d ≤ 3 by omega]

theorem t1Gx_nonneg (a b c d : ℕ) : 0 ≤ t1Gx a b c d := by
  have hθ := θ_pos
  have hr : ∀ d, 0 ≤ r d := fun d => (r_pos d).le
  unfold t1Gx
  exact mul_nonneg (mul_nonneg (div_nonneg (by positivity) hθ.le) (gT_nonneg _))
    (mul_nonneg (mul_nonneg (hr _) (hr _)) (hr _))

theorem t1Gx_val_allHigh {a b c d : ℕ} (h₁ : ¬ a ≤ 3) (h₂ : ¬ b ≤ 3) (h₃ : ¬ c ≤ 3)
    (h₄ : ¬ d ≤ 3) : t1Gx a b c d = 3 * θ ^ 3 * θ₀ ^ 7 / μ ^ 6 * cStar := by
  have hμ := μ_pos; have hθ := θ_pos
  simp [t1Gx, gT, r, h₁, h₂, h₃, h₄, cStar]; field_simp; ring

theorem t1Gx_val_oneLow {a b c d : ℕ} (hab : (a ≤ 3 ∧ ¬ b ≤ 3) ∨ (¬ a ≤ 3 ∧ b ≤ 3))
    (h₃ : ¬ c ≤ 3) (h₄ : ¬ d ≤ 3) : t1Gx a b c d = θ₀ ^ 6 / μ ^ 4 := by
  have hμ := μ_pos; have hθ := θ_pos
  rcases hab with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    simp [t1Gx, gT, r, h₁, h₂, h₃, h₄] <;> field_simp <;> ring

/-- **The T1 certificate with sum-bounded children** is `≤ c*` when at least three of the four
outer neighbours are high: all high `0.98822`, one low `0.99425`. -/
theorem t1_sum_le (a b c d : ℕ) (hhigh : 3 ≤ isHigh a + isHigh b + isHigh c + isHigh d) :
    t1ChildS a b c d + t1ChildS c d a b ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  have inner : ∀ a b c d : ℕ, 3 < c → 3 < d → t1ChildS a b c d ≤ 2.0591 * t1Gx a b c d := by
    intro a b c d hc hd
    unfold t1ChildS; rw [if_pos ⟨hc, hd⟩]; exact min_le_right _ _
  have one : ∀ a b c d : ℕ, ¬ (3 < c ∧ 3 < d) → t1ChildS a b c d = t1One a b := by
    intro a b c d h; unfold t1ChildS; rw [if_neg h]
  by_cases h₁ : a ≤ 3 <;> by_cases h₂ : b ≤ 3 <;> by_cases h₃ : c ≤ 3 <;> by_cases h₄ : d ≤ 3 <;>
    simp only [isHigh, h₁, h₂, h₃, h₄, ↓reduceIte] at hhigh
  all_goals first
    | omega
    | (have k1 := inner a b c d (by omega) (by omega)
       have k2 := inner c d a b (by omega) (by omega)
       rw [t1Gx_val_allHigh h₁ h₂ h₃ h₄] at k1
       rw [t1Gx_val_allHigh h₃ h₄ h₁ h₂] at k2
       have key := mul_le_mul_of_nonneg_right t1_sum_closed_allHigh hcs.le
       have e : 2.0591 * (3 * θ ^ 3 * θ₀ ^ 7 / μ ^ 6 * cStar) +
           2.0591 * (3 * θ ^ 3 * θ₀ ^ 7 / μ ^ 6 * cStar) =
           2.0591 * (6 * θ ^ 3 * θ₀ ^ 7 / μ ^ 6) * cStar := by ring
       linarith)
    | (have k1 := inner a b c d (by omega) (by omega)
       rw [t1Gx_val_oneLow (by tauto) h₃ h₄] at k1
       rw [one c d a b (by omega), t1One_high h₃ h₄]
       have := t1_sum_closed_oneLow
       linarith)
    | (have k2 := inner c d a b (by omega) (by omega)
       rw [t1Gx_val_oneLow (by tauto) h₁ h₂] at k2
       rw [one a b c d (by omega), t1One_high h₁ h₂]
       have := t1_sum_closed_oneLow
       linarith)

end Arith

section Rule

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ}

/-- **T1 with sum-bounded children.** As `t1_rule_exc`, but a child whose two inner neighbours
are high (degree `≥ 4`) has grandchildren with bounds of sum `≤ 2.0591`; the children themselves
are bounded by `c*`. Then `pm(H) ≤ c* Ψ(H)`. -/
theorem t1_rule_sum (h : OddThreadIn A R C rs cs 0) {u₀ u₁ w₀ w₁ : ι} (hu : u₀ ≠ u₁)
    (hw : w₀ ≠ w₁)
    (hN₀ : (R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0) = {u₀, u₁})
    (hNq : (R.erase (rs 0)).filter (fun i => A i (cs 1) ≠ 0) = {w₀, w₁})
    (hu₀ : A u₀ (cs 0) = 1) (hu₁ : A u₁ (cs 0) = 1) (hw₀ : A w₀ (cs 1) = 1)
    (hw₁ : A w₁ (cs 1) = 1) (hw₀p : A w₀ (cs 0) = 0) (hw₁p : A w₁ (cs 0) = 0)
    (ha : 2 ≤ rdeg A C u₀) (hb : 2 ≤ rdeg A C u₁) (hc : 2 ≤ rdeg A C w₀) (hd : 2 ≤ rdeg A C w₁)
    (hhigh : 3 ≤ isHigh (rdeg A C u₀) + isHigh (rdeg A C u₁) + isHigh (rdeg A C w₀) +
      isHigh (rdeg A C w₁))
    {B₁ B₂ G₁₀ G₁₁ G₂₀ G₂₁ : ℝ}
    (hIH₁ : IHBound A (R.erase (rs 0)) (C.erase (cs 0)) B₁) (hB₁ : B₁ ≤ cStar)
    (hIH₂ : IHBound A (R.erase (rs 0)) (C.erase (cs 1)) B₂) (hB₂ : B₂ ≤ cStar)
    (hIH₁₀ : IHBound A ((R.erase (rs 0)).erase w₀) ((C.erase (cs 0)).erase (cs 1)) G₁₀)
    (hIH₁₁ : IHBound A ((R.erase (rs 0)).erase w₁) ((C.erase (cs 0)).erase (cs 1)) G₁₁)
    (hIH₂₀ : IHBound A ((R.erase (rs 0)).erase u₀) ((C.erase (cs 1)).erase (cs 0)) G₂₀)
    (hIH₂₁ : IHBound A ((R.erase (rs 0)).erase u₁) ((C.erase (cs 1)).erase (cs 0)) G₂₁)
    (h₁₀ : 0 ≤ G₁₀) (h₁₁ : 0 ≤ G₁₁) (h₂₀ : 0 ≤ G₂₀) (h₂₁ : 0 ≤ G₂₁)
    (hG₁ : 3 < rdeg A C w₀ → 3 < rdeg A C w₁ → G₁₀ + G₁₁ ≤ 2.0591)
    (hG₂ : 3 < rdeg A C u₀ → 3 < rdeg A C u₁ → G₂₀ + G₂₁ ≤ 2.0591) :
    IHBound A R C cStar := by
  have hx : rs 0 ∈ R := h.mem_r 0 le_rfl
  have hp : cs 0 ∈ C := h.mem_c 0 (by omega)
  have hq : cs 1 ∈ C := h.mem_c 1 le_rfl
  have hpq : cs 0 ≠ cs 1 := fun e => by have := h.inj_c 0 (by omega) 1 le_rfl e; omega
  have hxp : A (rs 0) (cs 0) ≠ 0 := by rw [h.e1 0 le_rfl]; norm_num
  have hxq : A (rs 0) (cs 1) ≠ 0 := by rw [h.e2 0 le_rfl]; norm_num
  have hrow : ∀ j ∈ C, A (rs 0) j ≠ 0 → j = cs 0 ∨ j = cs 1 := h.row 0 le_rfl
  have hrow' : ∀ j ∈ C, A (rs 0) j ≠ 0 → j = cs 1 ∨ j = cs 0 := fun j hj hA => (hrow j hj hA).symm
  -- the `u`'s are not adjacent to `q` (else they would be `w`'s, adjacent to `p₀`)
  have hnq : ∀ u ∈ ({u₀, u₁} : Finset ι), A u (cs 1) = 0 := by
    intro u hu'
    by_contra hA
    have hur : u ∈ R.erase (rs 0) := by rw [← hN₀] at hu'; exact (mem_filter.mp hu').1
    have hup : A u (cs 0) ≠ 0 := by rw [← hN₀] at hu'; exact (mem_filter.mp hu').2
    have huw : u ∈ ({w₀, w₁} : Finset ι) := by rw [← hNq]; exact mem_filter.mpr ⟨hur, hA⟩
    rcases mem_insert.mp huw with rfl | h'
    · exact hup hw₀p
    · rw [mem_singleton.mp h'] at hup; exact hup hw₁p
  have hu₀q := hnq u₀ (by simp)
  have hu₁q := hnq u₁ (by simp)
  have hNq' : (R.erase (rs 0)).filter (fun i => A i (cs 1) ≠ 0) = {w₁, w₀} := by
    rw [hNq, pair_comm]
  have hN₀' : (R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0) = {u₁, u₀} := by
    rw [hN₀, pair_comm]
  -- potentials
  have g10 := Psi_T1_grand A hx hp hq hpq hxp hxq hrow hu hw hN₀ hNq hw₀p hw₁p
  have g11 := Psi_T1_grand A hx hp hq hpq hxp hxq hrow hu hw.symm hN₀ hNq' hw₁p hw₀p
  have g20 := Psi_T1_grand A hx hq hp hpq.symm hxq hxp hrow' hw hu hNq hN₀ hu₀q hu₁q
  have g21 := Psi_T1_grand A hx hq hp hpq.symm hxq hxp hrow' hw hu.symm hNq hN₀' hu₁q hu₀q
  have hdp : cdeg A R (cs 0) = 3 := cdeg_three_of hx hxp hu hN₀
  have hdq : cdeg A R (cs 1) = 3 := cdeg_three_of hx hxq hw hNq
  have hdx : rdeg A C (rs 0) = 2 := rdeg_eq_two hp hq hpq hxp hxq hrow
  have f1 : (C.erase (cs 0)).filter (fun j => A (rs 0) j ≠ 0) = {cs 1} := by
    ext j; simp only [mem_filter, mem_erase, mem_singleton]; constructor
    · rintro ⟨⟨hjp, hj⟩, hA⟩
      rcases hrow j hj hA with e | e
      · exact absurd e hjp
      · exact e
    · rintro rfl; exact ⟨⟨hpq.symm, hq⟩, hxq⟩
  have f2 : (C.erase (cs 1)).filter (fun j => A (rs 0) j ≠ 0) = {cs 0} := by
    ext j; simp only [mem_filter, mem_erase, mem_singleton]; constructor
    · rintro ⟨⟨hjq, hj⟩, hA⟩
      rcases hrow j hj hA with e | e
      · exact e
      · exact absurd e hjq
    · rintro rfl; exact ⟨⟨hpq, hp⟩, hxp⟩
  have c1 := Psi_erase_pair A hx hp hxp
  rw [hdx, hdp, f1, prod_singleton, hN₀, prod_pair hu, hdq] at c1
  have c2 := Psi_erase_pair A hx hq hxq
  rw [hdx, hdq, f2, prod_singleton, hNq, prod_pair hw, hdp] at c2
  -- the inner steps
  have i1 := IHBound.col_two (mem_erase.mpr ⟨hpq.symm, hq⟩) hw hNq hw₀ hw₁ hIH₁₀ hIH₁₁
  have i2 := IHBound.col_two (mem_erase.mpr ⟨hpq, hp⟩) hu hN₀ hu₀ hu₁ hIH₂₀ hIH₂₁
  -- lengths of the second-neighbour lists
  have la := (length_degList _ (cdeg A R)).trans
    (card_nbr_erase_two A hp (by rw [hu₀]; norm_num) hu₀q)
  have lb := (length_degList _ (cdeg A R)).trans
    (card_nbr_erase_two A hp (by rw [hu₁]; norm_num) hu₁q)
  have lc := (length_degList _ (cdeg A R)).trans
    (card_nbr_erase_two A hq (by rw [hw₀]; norm_num) hw₀p)
  have ld := (length_degList _ (cdeg A R)).trans
    (card_nbr_erase_two A hq (by rw [hw₁]; norm_num) hw₁p)
  have key := t1_sum_le _ _ _ _ hhigh
  have hP := Psi_pos A R C
  have hμ := μ_pos; have hθ := θ_pos
  have hr : ∀ d, 0 ≤ r d := fun d => (r_pos d).le
  have gnn : ∀ (z : ι) (n₁ n₂ y : ι) (S : Finset κ), 0 ≤ μ⁻¹ ^ 4 / (θ * ψ (rdeg A C z)) *
      (r (rdeg A C n₁) * r (rdeg A C n₂) * r (rdeg A C y)) * ∏ j ∈ S, r (cdeg A R j) :=
    fun z n₁ n₂ y S => mul_nonneg (mul_nonneg (div_nonneg (by positivity)
      (mul_pos hθ (ψ_pos _)).le) (mul_nonneg (mul_nonneg (hr _) (hr _)) (hr _)))
      (prod_r_nonneg' _ _)
  have cnn : ∀ y₁ y₂ : ι, 0 ≤ μ⁻¹ ^ 2 / (ψ 2 * ψ 3) * r 3 * (r (rdeg A C y₁) * r (rdeg A C y₂)) :=
    fun y₁ y₂ => mul_nonneg (mul_nonneg (div_nonneg (by positivity)
      (mul_pos (ψ_pos _) (ψ_pos _)).le) (hr _)) (mul_nonneg (hr _) (hr _))
  have idX : ∀ (z n₁ n₂ y : ι) (S : Finset κ), μ⁻¹ ^ 4 / (θ * ψ (rdeg A C z)) *
      (r (rdeg A C n₁) * r (rdeg A C n₂) * r (rdeg A C y)) * (∏ j ∈ S, r (cdeg A R j)) =
      t1GrandX (rdeg A C n₁) (rdeg A C n₂) (rdeg A C y) (rdeg A C z) (degList S (cdeg A R)) := by
    intro z n₁ n₂ y S
    unfold t1GrandX; rw [prod_degList, ψ_two, ψ_three]; ring
  -- the inner expansion of a child whose inner neighbours are high
  have inner : ∀ (z₀ z₁ n₁ n₂ : ι) (S₀ S₁ : Finset κ) (G₀ G₁ : ℝ),
      2 ≤ rdeg A C z₀ → 2 ≤ rdeg A C z₁ →
      (degList S₀ (cdeg A R)).length = rdeg A C z₀ - 1 →
      (degList S₁ (cdeg A R)).length = rdeg A C z₁ - 1 →
      0 ≤ G₀ → 0 ≤ G₁ → 3 < rdeg A C z₀ → 3 < rdeg A C z₁ → G₀ + G₁ ≤ 2.0591 →
      G₀ * (Psi A R C * (μ⁻¹ ^ 4 / (θ * ψ (rdeg A C z₀)) *
          (r (rdeg A C n₁) * r (rdeg A C n₂) * r (rdeg A C z₁)) * ∏ j ∈ S₀, r (cdeg A R j))) +
        G₁ * (Psi A R C * (μ⁻¹ ^ 4 / (θ * ψ (rdeg A C z₁)) *
          (r (rdeg A C n₁) * r (rdeg A C n₂) * r (rdeg A C z₀)) * ∏ j ∈ S₁, r (cdeg A R j))) ≤
        2.0591 * t1Gx (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁) * Psi A R C := by
    intro z₀ z₁ n₁ n₂ S₀ S₁ G₀ G₁ hz₀ hz₁ l₀ l₁ hG₀ hG₁ hh₀ hh₁ hsum
    have hP0 := Psi_pos A R C
    have hT := t1Gx_nonneg (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁)
    have c0 := t1GrandX_le (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₁) (rdeg A C z₀) hz₀ _ l₀
    rw [t1Gx_swap_high hh₀ hh₁, ← idX z₀ n₁ n₂ z₁ S₀] at c0
    have c1 := t1GrandX_le (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁) hz₁ _ l₁
    rw [← idX z₁ n₁ n₂ z₀ S₁] at c1
    have a0 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c0 hP0.le) hG₀
    have a1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c1 hP0.le) hG₁
    have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hT) hP0.le
    calc _ ≤ G₀ * (Psi A R C * t1Gx (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁)) +
          G₁ * (Psi A R C * t1Gx (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁)) :=
          add_le_add a0 a1
      _ = (G₀ + G₁) * t1Gx (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁) *
          Psi A R C := by ring
      _ ≤ _ := hs
  have k1 : min B₁ ((G₁₀ * Psi A ((R.erase (rs 0)).erase w₀) ((C.erase (cs 0)).erase (cs 1)) +
      G₁₁ * Psi A ((R.erase (rs 0)).erase w₁) ((C.erase (cs 0)).erase (cs 1))) /
        Psi A (R.erase (rs 0)) (C.erase (cs 0))) * Psi A (R.erase (rs 0)) (C.erase (cs 0)) ≤
      t1ChildS (rdeg A C u₀) (rdeg A C u₁) (rdeg A C w₀) (rdeg A C w₁) * Psi A R C := by
    have one1 : B₁ * Psi A (R.erase (rs 0)) (C.erase (cs 0)) ≤
        t1One (rdeg A C u₀) (rdeg A C u₁) * Psi A R C := by
      rw [c1]
      refine (bound_mul_le hP.le (cnn u₀ u₁) hB₁).trans (le_of_eq ?_)
      unfold t1One; rw [cb_cons_of_le (le_refl 3)]; ring
    unfold t1ChildS
    split_ifs with hcd
    · rw [min_mul_of_nonneg _ _ hP.le]
      refine min_mul_le_min (Psi_pos _ _ _) one1 ?_
      rw [div_mul_cancel₀ _ (Psi_pos _ _ _).ne', g10, g11]
      exact inner w₀ w₁ u₀ u₁ _ _ G₁₀ G₁₁ hc hd lc ld h₁₀ h₁₁ hcd.1 hcd.2 (hG₁ hcd.1 hcd.2)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Psi_pos _ _ _).le).trans one1
  have k2 : min B₂ ((G₂₀ * Psi A ((R.erase (rs 0)).erase u₀) ((C.erase (cs 1)).erase (cs 0)) +
      G₂₁ * Psi A ((R.erase (rs 0)).erase u₁) ((C.erase (cs 1)).erase (cs 0))) /
        Psi A (R.erase (rs 0)) (C.erase (cs 1))) * Psi A (R.erase (rs 0)) (C.erase (cs 1)) ≤
      t1ChildS (rdeg A C w₀) (rdeg A C w₁) (rdeg A C u₀) (rdeg A C u₁) * Psi A R C := by
    have one2 : B₂ * Psi A (R.erase (rs 0)) (C.erase (cs 1)) ≤
        t1One (rdeg A C w₀) (rdeg A C w₁) * Psi A R C := by
      rw [c2]
      refine (bound_mul_le hP.le (cnn w₀ w₁) hB₂).trans (le_of_eq ?_)
      unfold t1One; rw [cb_cons_of_le (le_refl 3)]; ring
    unfold t1ChildS
    split_ifs with hab
    · rw [min_mul_of_nonneg _ _ hP.le]
      refine min_mul_le_min (Psi_pos _ _ _) one2 ?_
      rw [div_mul_cancel₀ _ (Psi_pos _ _ _).ne', g20, g21]
      exact inner u₀ u₁ w₀ w₁ _ _ G₂₀ G₂₁ ha hb la lb h₂₀ h₂₁ hab.1 hab.2 (hG₂ hab.1 hab.2)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Psi_pos _ _ _).le).trans one2
  -- the thread identity with the two-level child bounds
  have hR1 := sdiff_image_Ico_succ R rs 0
  have hC1 := sdiff_image_Ico_succ C cs 0
  have hC2 := sdiff_image_Ico_succ C cs 1
  refine thread_odd_rule A rs cs 0 R C h (by rw [hR1, hC1]; exact hIH₁.min i1)
    (by rw [hR1, hC2]; exact hIH₂.min i2) ?_
  rw [hR1, hC1, hC2]
  calc _ ≤ t1ChildS (rdeg A C u₀) (rdeg A C u₁) (rdeg A C w₀) (rdeg A C w₁) * Psi A R C +
      t1ChildS (rdeg A C w₀) (rdeg A C w₁) (rdeg A C u₀) (rdeg A C u₁) * Psi A R C := by
        rw [one_mul, one_mul]; exact add_le_add k1 k2
    _ = (t1ChildS (rdeg A C u₀) (rdeg A C u₁) (rdeg A C w₀) (rdeg A C w₁) +
      t1ChildS (rdeg A C w₀) (rdeg A C w₁) (rdeg A C u₀) (rdeg A C u₁)) * Psi A R C := by ring
    _ ≤ cStar * Psi A R C := mul_le_mul_of_nonneg_right key hP.le

end Rule

/-! ### `C1T1Res` and Theorem A -/

section Main

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- **T1 in a 2-connected graph without P4\* configurations**, whatever the grandchildren:
`C1T1Res` holds. A grandchild that is a member part is a frame (`T1Cfg.frame`); otherwise a child
whose inner neighbours are both high has grandchildren with `b′`-sum `≤ 2.0591`
(`T1Cfg.grand_sum`, applied to the reversed configuration for the second child), and
`t1_rule_sum` closes. -/
theorem c1T1Res : C1T1Res ι κ := by
  intro A R C h01 hC4 hconn hnm IH hmin hnb hncv hp hpT rs cs h ha hb hhigh hm₁ hm₂ _
  have hx : rs 0 ∈ R := h.mem_r 0 le_rfl
  have hpC : cs 0 ∈ C := h.mem_c 0 (by omega)
  have hqC : cs 1 ∈ C := h.mem_c 1 le_rfl
  have hpq : cs 0 ≠ cs 1 := fun e => by have := h.inj_c 0 (by omega) 1 le_rfl e; omega
  have hxp : A (rs 0) (cs 0) ≠ 0 := by rw [h.e1 0 le_rfl]; norm_num
  have hxq : A (rs 0) (cs 1) ≠ 0 := by rw [h.e2 0 le_rfl]; norm_num
  have e0 : R \ (Ico 0 (0 + 1)).image rs = R.erase (rs 0) := sdiff_image_Ico_succ R rs 0
  have e1 : C \ (Ico 0 (0 + 1)).image cs = C.erase (cs 0) := sdiff_image_Ico_succ C cs 0
  have e2 : C \ (Ico 1 (0 + 2)).image cs = C.erase (cs 1) := sdiff_image_Ico_succ C cs 1
  have hc₀ : ((R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0)).card = 2 := by
    have := h.card_N₀; rw [ha, e0] at this; exact this
  have hcq : ((R.erase (rs 0)).filter (fun i => A i (cs 1) ≠ 0)).card = 2 := by
    have := h.card_Nq; rw [hb, e0] at this; exact this
  obtain ⟨u₀, u₁, hu, hN₀⟩ := card_eq_two.mp hc₀
  obtain ⟨w₀, w₁, hw, hNq⟩ := card_eq_two.mp hcq
  have t : T1Cfg A R C (rs 0) (cs 0) (cs 1) u₀ u₁ w₀ w₁ :=
    ⟨hx, hpC, hqC, hpq, hxp, hxq, h.row 0 le_rfl, hu, hw, hN₀, hNq⟩
  -- the frames: a grandchild that is a member part
  by_cases hf₁₀ : IsMemberPart A ((R.erase (rs 0)).erase w₀) ((C.erase (cs 0)).erase (cs 1))
  · rcases t.frame h01 hC4 hmin hf₁₀ with h' | h'
    · exact h'
    · exact absurd h' hnm
  by_cases hf₁₁ : IsMemberPart A ((R.erase (rs 0)).erase w₁) ((C.erase (cs 0)).erase (cs 1))
  · rcases t.swapW.frame h01 hC4 hmin hf₁₁ with h' | h'
    · exact h'
    · exact absurd h' hnm
  by_cases hf₂₀ : IsMemberPart A ((R.erase (rs 0)).erase u₀) ((C.erase (cs 1)).erase (cs 0))
  · rcases t.swap.frame h01 hC4 hmin hf₂₀ with h' | h'
    · exact h'
    · exact absurd h' hnm
  by_cases hf₂₁ : IsMemberPart A ((R.erase (rs 0)).erase u₁) ((C.erase (cs 1)).erase (cs 0))
  · rcases t.swap.swapW.frame h01 hC4 hmin hf₂₁ with h' | h'
    · exact h'
    · exact absurd h' hnm
  -- degrees
  have one : ∀ i ∈ R, ∀ j ∈ C, A i j ≠ 0 → A i j = 1 := fun i hi j hj hA => by
    have := h01 i hi j hj; omega
  obtain ⟨hu₀R, -, hu₀p⟩ := t.memU (Or.inl rfl)
  obtain ⟨hu₁R, -, hu₁p⟩ := t.memU (Or.inr rfl)
  obtain ⟨hw₀R, -, hw₀q⟩ := t.memW (Or.inl rfl)
  obtain ⟨hw₁R, -, hw₁q⟩ := t.memW (Or.inr rfl)
  have hdeg2 : ∀ i ∈ R, 2 ≤ rdeg A C i := fun i hi => hmin (.inl i) (inl_mem_disjSum.mpr hi)
  have hhigh' : 3 ≤ isHigh (rdeg A C u₀) + isHigh (rdeg A C u₁) + isHigh (rdeg A C w₀) +
      isHigh (rdeg A C w₁) := by
    rw [isHigh_sum_eq_countP, List.countP_append]
    rw [hN₀, hNq, List.countP_append, countP_degList_pair hu, countP_degList_pair hw] at hhigh
    omega
  have hiH : ∀ d, isHigh d ≤ 1 := fun d => by unfold isHigh; split_ifs <;> omega
  have hiL : ∀ d, d ≤ 3 → isHigh d = 0 := fun d hd => by unfold isHigh; rw [if_pos hd]
  -- the children: connected non-members with a vertex of degree 2
  have hX₁ : bPrime A (R.erase (rs 0)) (C.erase (cs 0)) ≤ cStar := by
    have hc := h.conn₁ hncv
    rw [e0, e1] at hc
    refine bPrime_le_cStar_of_noMember (fun Y hY => ?_)
      (Or.inr ⟨cs 1, mem_erase.mpr ⟨hpq.symm, hqC⟩, ?_⟩)
    · rw [comps_of_isConn hc, mem_singleton] at hY; rw [hY]; exact hm₁
    · have := cdeg_succ_le_of_adj_out (A := A) (j := cs 1) (erase_subset _ _) hx
        (not_mem_erase _ _) hxq
      rw [hb] at this; omega
  have hX₂ : bPrime A (R.erase (rs 0)) (C.erase (cs 1)) ≤ cStar := by
    have hc := h.conn₂ hncv
    rw [e0, e2] at hc
    refine bPrime_le_cStar_of_noMember (fun Y hY => ?_)
      (Or.inr ⟨cs 0, mem_erase.mpr ⟨hpq, hpC⟩, ?_⟩)
    · rw [comps_of_isConn hc, mem_singleton] at hY; rw [hY]; exact hm₂
    · have := cdeg_succ_le_of_adj_out (A := A) (j := cs 0) (erase_subset _ _) hx
        (not_mem_erase _ _) hxp
      rw [ha] at this; omega
  have hsubG : ∀ (a : ι) (b c : κ), (R.erase (rs 0)).erase a ⊆ R ∧ (C.erase b).erase c ⊆ C :=
    fun _ _ _ => ⟨(erase_subset _ _).trans (erase_subset _ _),
      (erase_subset _ _).trans (erase_subset _ _)⟩
  have hxG : ∀ a : ι, rs 0 ∉ (R.erase (rs 0)).erase a :=
    fun _ hh => not_mem_erase _ _ (mem_of_mem_erase hh)
  refine t1_rule_sum h hu hw hN₀ hNq (one _ hu₀R _ hpC hu₀p) (one _ hu₁R _ hpC hu₁p)
    (one _ hw₀R _ hqC hw₀q) (one _ hw₁R _ hqC hw₁q) (t.w_p hC4 (Or.inl rfl))
    (t.w_p hC4 (Or.inr rfl)) (hdeg2 _ hu₀R) (hdeg2 _ hu₁R) (hdeg2 _ hw₀R) (hdeg2 _ hw₁R) hhigh'
    (IH.child h01 hC4 (erase_subset _ _) (erase_subset _ _) hx (not_mem_erase _ _)) hX₁
    (IH.child h01 hC4 (erase_subset _ _) (erase_subset _ _) hx (not_mem_erase _ _)) hX₂
    (IH.child h01 hC4 (hsubG w₀ (cs 0) (cs 1)).1 (hsubG w₀ (cs 0) (cs 1)).2 hx (hxG w₀))
    (IH.child h01 hC4 (hsubG w₁ (cs 0) (cs 1)).1 (hsubG w₁ (cs 0) (cs 1)).2 hx (hxG w₁))
    (IH.child h01 hC4 (hsubG u₀ (cs 1) (cs 0)).1 (hsubG u₀ (cs 1) (cs 0)).2 hx (hxG u₀))
    (IH.child h01 hC4 (hsubG u₁ (cs 1) (cs 0)).1 (hsubG u₁ (cs 1) (cs 0)).2 hx (hxG u₁))
    bPrime_nonneg bPrime_nonneg bPrime_nonneg bPrime_nonneg ?_ ?_
  · intro h₀ h₁
    have hlow : 3 < rdeg A C u₀ ∨ 3 < rdeg A C u₁ := by
      by_contra hn
      push_neg at hn
      have := hiL _ hn.1; have := hiL _ hn.2
      have := hiH (rdeg A C w₀); have := hiH (rdeg A C w₁)
      omega
    exact t.grand_sum h01 hC4 hmin hncv hp h₀ h₁ hlow hf₁₀ hf₁₁
  · intro h₀ h₁
    have hlow : 3 < rdeg A C w₀ ∨ 3 < rdeg A C w₁ := by
      by_contra hn
      push_neg at hn
      have := hiL _ hn.1; have := hiL _ hn.2
      have := hiH (rdeg A C u₀); have := hiH (rdeg A C u₁)
      omega
    exact t.swap.grand_sum h01 hC4 hmin hncv hp h₀ h₁ hlow hf₂₀ hf₂₁

end Main

/-- **Theorem A** (the strong form of the Araújo–Balogh–Wang conjecture), with no hypotheses:
for every C4-free 0-1 matrix `A` of order `n` with `e` ones, `perm A ≤ 2^(n - e/3) 24^((e-2n)/7)`
(in the integer form `ABWBound`). -/
theorem theoremA : TheoremA :=
  theoremA_of_res6 (fun _ _ _ _ => c1T1Res)

/-- **Theorem A, real-exponent form.** -/
theorem theoremA_real (n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ) (h01 : IsZeroOne A)
    (hC4 : IsC4Free A) :
    (A.permanent : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) - numOnes A / 3) * (24 : ℝ) ^ (((numOnes A : ℝ) - 2 * n) / 7) :=
  (abwBound_iff_real _ _ _).mp (theoremA n A h01 hC4)

/-- **The Araújo–Balogh–Wang conjecture** (Conjecture 2): a C4-free 0-1 matrix of order `n` with
at most `3n` ones has `(perm A)^7 ≤ 24^n`. -/
theorem abwConjecture2 : ABWConjecture2 :=
  abwConjecture2_of_theoremA theoremA

end ABW
