import ABWDetStepT1F
import ABWDetRulesT1S

/-!
# Milestone 8, thirteenth part: T1 with member grandchildren (`c1T1ResD`)

The T1 configuration (`T1Cfg`, `ABWStepT1`): an odd thread `p - x - q` (`x = rs 0`, `p = cs 0`,
`q = cs 1`), both ends of degree 3, the outer neighbours `u₀, u₁` of `p` and `w₀, w₁` of `q`, at
least three of the four of degree `≥ 4`, both children non-members, in a graph of the 2-connected
thread step without containment and without P4\* configurations. The grandchildren of
`X₁ = H - x - p` are `G_w = H - x - p - q - w`. The proof is the permanent's `c1T1Res` with three
changes (`runs/lean_support/T1_DESIGN.txt`).

**1. Frames.** A grandchild that is itself a member part is a T1 frame (`T1Cfg.frameD`,
`ABWDetStepT1F`; 21,813 frames, none exceptional).

**2. The grandchild sum** `T1Cfg.grand_sumD`: `b′(G_{w₀}) + b′(G_{w₁}) ≤ 2.07` when `w₀, w₁` are
high, a `u` is high and neither grandchild is a member part. In `G_{w₀}` the *main* component is
the one of `w₁`; a *side* is any other component (it holds a `u`, is adjacent to `w₀`, and is
attached to the rest only through `p` and `w₀`). The steps:
* `side_reach`, `side_mem_main` (A): a side of `G_{w₁}` lies in the main component of `G_{w₀}`;
* `side_u_unique` (C): no `u` lies in a side of `G_{w₀}` and in a side of `G_{w₁}`;
* `comp_boundD` (D): every component has `b ≤ 1.0591` (`memberPart_two_endsD_le_K2` for sides, its
  `C₆` exception needs both `u`'s of degree 3; the main component has a row of degree `≥ 3`);
* `side_low` (E): a side with `b > 1` is `K₂` (its row is a `u` of degree 2) or `θ(3,3,3)` (a row of
  degree 2 that is not a `u`; a row of degree 3);
* `main_theta`, `main_u_low` (F): a main component with `b > 1` is `θ(3,3,3)` with `w₁` at its hub,
  so a `u` in it has degree `≤ 3`;
* `main_le_of_side` (G): a side of `G_{w₀}` with `b > 1` forces `b(main of G_{w₁}) ≤ 0.9425`;
* `card_comps_le_three` (H), `comps_pair`, and the case analysis `grand_sum_side`, `grand_sum_le`.
The member facts: `h ≤ 0.9425` except `K₂`, `C₆`, `θ` (`membersDet_hRatioDet_le_9425`, kernel
`decide`), `h(C₆) > 1.0591` (`hRatioDet_E02_gt`) and the row degrees of `C₆`, `θ`
(`memberPartD_big`).

**3. The rule** `Det.t1_rule_sumS 2.07` (`ABWDetRulesT1S`): certificate `≤ 0.99345` (all four outer
neighbours high) and `≤ 0.99682 c*` (one low).

`c1T1ResD : C1T1ResD ι κ`.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace ABW

/-! ### Member facts -/

/-- **Every member of `E_det` other than `K₂`, `C₆` and `θ(3,3,3)` has `h_det ≤ 0.9425`** (the
largest is `E09`, `0.942313`; integer tests `HUpper … 377 400`, kernel `decide`). -/
theorem membersDet_hRatioDet_le_9425 : ∀ n (G : Matrix (Fin n) (Fin n) ℕ),
    G ∈ membersDetOfSize n → G ∉ thickOfSize n → n ≠ 1 → hRatioDet G ≤ 0.9425 := by
  intro n G hG hT hn1
  have key : ∀ {e p Dp Dm : ℕ}, ExcFacts G e p Dp Dm → HUpper n p Dp Dm 377 400 →
      hRatioDet G ≤ 0.9425 := fun hf hu => by
    have h := (hRatio_le_iff_hUpper G 377 400 (by norm_num)).2
      (by rw [hf.perm, hf.dplus, hf.dminus]; exact hu)
    refine (hRatioDet_le_hRatio G).trans (h.trans (le_of_eq ?_))
    norm_num
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n
    · simp [membersDetOfSize] at hG
    · exact absurd rfl hn1
    · simp [membersDetOfSize] at hG
    · simp only [membersDetOfSize, List.mem_singleton] at hG; subst hG
      exact absurd (by simp [thickOfSize]) hT
    · simp only [membersDetOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl
      · exact absurd (by simp [thickOfSize]) hT
      · exact (hRatioDet_le_hRatio _).trans (hRatio_E05_le.trans (by norm_num))
    · simp only [membersDetOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl | rfl
      · exact key E06_facts (by decide +kernel)
      · exact key E07_facts (by decide +kernel)
      · exact key E08_facts (by decide +kernel)
      · exact E16_hRatioDet_le.trans (by norm_num)
    · simp only [membersDetOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl
      · exact key E09_facts (by decide +kernel)
      · exact key E11_facts (by decide +kernel)
    · simp only [membersDetOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      · exact key E12_facts (by decide +kernel)
      · exact key E13_facts (by decide +kernel)
      · exact key E14_facts (by decide +kernel)
    · simp only [membersDetOfSize, List.mem_singleton] at hG; subst hG
      exact key E15_facts (by decide +kernel)
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    simp [membersDetOfSize] at hG

/-- The rows of `θ(3,3,3) = E03`: one of degree 3 (the hub), three of degree 2. -/
theorem rowDeg_E03 : ∀ k : Fin 4, rowDeg E03 k = if k = 3 then 3 else 2 := by decide
theorem rowDeg_E03T : ∀ k : Fin 4, rowDeg E03ᵀ k = if k = 0 then 3 else 2 := by decide

/-- `h(C₆) > 1.0591` (value `1.1031`): the integer test `HUpper 3 2 6 0 10591 10000` fails. -/
theorem hRatioDet_E02_gt : 1.0591 < hRatioDet E02 := by
  by_contra hle
  push_neg at hle
  have e : ((10591 : ℕ) : ℝ) / ((10000 : ℕ) : ℝ) = 1.0591 := by norm_num
  have key := (hRatioDet_le_iff_hUpper E02 10591 10000 (by norm_num)).1 (by rw [e]; exact hle)
  rw [E02_detFacts.det, E02_detFacts.dplus, E02_detFacts.dminus] at key
  exact absurd key (by decide +kernel)

section Parts

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- **A member part with `b > 0.9425`** is `K₂` (`b ≤ 1.0591`), `C₆` (all rows of degree 2,
`b > 1.0591`) or `θ(3,3,3)` (one row of degree 3, the others of degree 2, `b ≤ 1.0591`). -/
theorem memberPartD_big (h01 : ZeroOneOn A R C) {YR : Finset ι} {YC : Finset κ} (hYR : YR ⊆ R)
    (hYC : YC ⊆ C) (hm : IsMemberPartD A YR YC) (hb : 0.9425 < bCompD A YR YC) :
    (YR.card = 1 ∧ YC.card = 1 ∧ bCompD A YR YC ≤ 1.0591) ∨
      (YR.card = 3 ∧ (∀ z ∈ YR, rdeg A YC z = 2) ∧ 1.0591 < bCompD A YR YC) ∨
      (YR.card = 4 ∧ (∃ z₀ ∈ YR, rdeg A YC z₀ = 3 ∧ ∀ z ∈ YR, z ≠ z₀ → rdeg A YC z = 2) ∧
        bCompD A YR YC ≤ 1.0591) := by
  obtain ⟨n, eR, eC, G, hG, hX0⟩ := hm.exists_eq
  obtain ⟨tr, hX⟩ := exists_tr hX0
  have h01Z : ZeroOneOn A YR YC := h01.mono hYR hYC
  have hcR : YR.card = n := card_eq_of_equiv_fin eR
  have hcC : YC.card = n := card_eq_of_equiv_fin eC
  have hbG : bCompD A YR YC = hRatioDet G := by
    rw [bCompD_member_eq eR eC h01Z hm, enum_eq_ite hX]
    cases tr
    · rfl
    · exact hRatioDet_transpose G
  have hrow : ∀ k, rdeg A YC (eR k) = rowDeg (if tr then Gᵀ else G) k := by
    intro k
    rw [← enum_eq_ite hX, PairJoin.rowDeg_of_enum A eR eC h01Z]
  have hK2 : n ≠ 3 → bCompD A YR YC ≤ 1.0591 := fun hn3 => by
    rw [hbG]; exact membersDet_hRatioDet_le_K2 n G hG hn3
  by_cases hn1 : n = 1
  · exact Or.inl ⟨hcR.trans hn1, hcC.trans hn1, hK2 (by omega)⟩
  by_cases hT : G ∈ thickOfSize n
  swap
  · exfalso
    have := membersDet_hRatioDet_le_9425 n G hG hT hn1
    rw [hbG] at hb
    linarith
  rcases thickOfSize_data hT with ⟨hn3, -⟩ | ⟨hn4, -⟩
  · subst hn3
    have hG2 : G = E02 := by simpa [thickOfSize] using hT
    subst hG2
    refine Or.inr (Or.inl ⟨hcR, fun z hz => ?_, by rw [hbG]; exact hRatioDet_E02_gt⟩)
    obtain ⟨k, rfl⟩ : ∃ k, (eR k : ι) = z := ⟨eR.symm ⟨z, hz⟩, by simp⟩
    rw [hrow]
    cases tr
    · simpa using rowDeg_E02 k
    · simpa using rowDeg_E02T k
  · subst hn4
    have hG3 : G = E03 := by simpa [thickOfSize] using hT
    subst hG3
    refine Or.inr (Or.inr ⟨hcR, ?_, hK2 (by norm_num)⟩)
    have key : ∀ k₀ : Fin 4,
        (∀ k, rowDeg (if tr then E03ᵀ else E03) k = if k = k₀ then 3 else 2) →
        ∃ z₀ ∈ YR, rdeg A YC z₀ = 3 ∧ ∀ z ∈ YR, z ≠ z₀ → rdeg A YC z = 2 := by
      intro k₀ hk₀
      refine ⟨eR k₀, (eR k₀).2, by rw [hrow, hk₀, if_pos rfl], fun z hz hne => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, (eR k : ι) = z := ⟨eR.symm ⟨z, hz⟩, by simp⟩
      have hk : k ≠ k₀ := fun e => hne (by rw [e])
      rw [hrow, hk₀, if_neg hk]
    cases tr
    · exact key 3 (fun k => by simpa using rowDeg_E03 k)
    · exact key 0 (fun k => by simpa using rowDeg_E03T k)

/-- A part with `b > 1` is a member part (the class bound is `≤ 1`). -/
theorem isMemberPartD_of_one_lt {YR : Finset ι} {YC : Finset κ} (h : 1 < bCompD A YR YC) :
    IsMemberPartD A YR YC := by
  by_contra hm
  rw [bCompD_of_not_member hm] at h
  exact absurd classBound_le_one (not_le.mpr h)

theorem classBound_of_low {YR : Finset ι} {YC : Finset κ} (h : HasLow A YR YC) :
    classBound A YR YC = cStar := by
  unfold classBound; rw [if_pos h]

/-- A row of a component has its whole degree (in the columns of the graph) inside it. -/
theorem comp_rdeg_eq {R' : Finset ι} {C' : Finset κ} {Y : Finset ι × Finset κ}
    (hY : Y ∈ comps A R' C') {z : ι} (hz : z ∈ Y.1) : rdeg A Y.2 z = rdeg A C' z := by
  have hpart := closedPart_of_mem_comps hY
  unfold rdeg
  congr 1
  ext j
  simp only [mem_filter]
  exact ⟨fun ⟨hj, hA⟩ => ⟨hpart.subC hj, hA⟩, fun ⟨hj, hA⟩ => ⟨hpart.closedR z hz j hj hA, hA⟩⟩

/-- If all components equal `Y`, then `Y` is the whole graph. -/
theorem all_comps_whole {R' : Finset ι} {C' : Finset κ} {Y : Finset ι × Finset κ}
    (hY : Y ∈ comps A R' C') (hall : ∀ Z ∈ comps A R' C', Z = Y) :
    comps A R' C' = {Y} ∧ Y.1 = R' ∧ Y.2 = C' := by
  have hc : comps A R' C' = {Y} := by
    ext Z; rw [mem_singleton]; exact ⟨hall Z, fun e => e ▸ hY⟩
  have e1 := comps_biUnion_fst (A := A) (R := R') (C := C')
  have e2 := comps_biUnion_snd (A := A) (R := R') (C := C')
  rw [hc, singleton_biUnion] at e1 e2
  exact ⟨hc, e1, e2⟩

/-- A graph whose components all equal a member part `Y` is that member part (`|det|` version of
`isMemberPart_of_all_comps`). -/
theorem isMemberPartD_of_all_comps {R' : Finset ι} {C' : Finset κ} {Y : Finset ι × Finset κ}
    (hY : Y ∈ comps A R' C') (hall : ∀ Z ∈ comps A R' C', Z = Y)
    (hm : IsMemberPartD A Y.1 Y.2) : IsMemberPartD A R' C' := by
  obtain ⟨-, e1, e2⟩ := all_comps_whole hY hall
  rw [← e1, ← e2]; exact hm

/-- Every row lies in some component. -/
theorem exists_comp_mem {R' : Finset ι} {C' : Finset κ} {i : ι} (hi : i ∈ R') :
    ∃ Z ∈ comps A R' C', i ∈ Z.1 := by
  rw [← comps_biUnion_fst (A := A) (R := R') (C := C')] at hi
  exact mem_biUnion.mp hi

theorem rdeg_mono_sub {C' : Finset κ} (h : C' ⊆ C) (z : ι) : rdeg A C' z ≤ rdeg A C z :=
  card_le_card (filter_subset_filter _ h)

/-- A row not adjacent to `q` has at most one neighbour outside `C - p - q`. -/
theorem rdeg_le_GC_of_q {p q : κ} {z : ι} (hzq : A z q = 0) :
    rdeg A C z ≤ rdeg A ((C.erase p).erase q) z + 1 :=
  rdeg_le_filter_succ (c := p) fun j hj hA => by
    by_cases hjp : j = p
    · exact Or.inr hjp
    · exact Or.inl (mem_erase.mpr ⟨fun e => hA (by rw [e]; exact hzq), mem_erase.mpr ⟨hjp, hj⟩⟩)

/-- A row not adjacent to `p` has at most one neighbour outside `C - p - q`. -/
theorem rdeg_le_GC_of_p {p q : κ} {z : ι} (hzp : A z p = 0) :
    rdeg A C z ≤ rdeg A ((C.erase p).erase q) z + 1 :=
  rdeg_le_filter_succ (c := q) fun j hj hA => by
    by_cases hjq : j = q
    · exact Or.inr hjq
    · exact Or.inl (mem_erase.mpr ⟨hjq, mem_erase.mpr ⟨fun e => hA (by rw [e]; exact hzp), hj⟩⟩)

end Parts

/-! ### The components of a T1 grandchild -/

section Comps

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ} {x : ι} {p q : κ} {u₀ u₁ w₀ w₁ : ι}

namespace T1Cfg

/-- `w₁` keeps at least three neighbours in `C - p - q`. -/
theorem rdeg_GC_w₁ (h01 : ZeroOneOn A R C) (hnc : NoContain A R C)
    (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) (hw₁ : 3 < rdeg A C w₁) :
    3 ≤ rdeg A ((C.erase p).erase q) w₁ := by
  have := rdeg_le_GC_of_p (C := C) (q := q) (t.w_pD h01 hnc (Or.inr rfl))
  omega

/-- **(A) A side of `G_{w₁}` reaches `w₁` inside `G_{w₀}`**: it is connected, avoids `w₀`, and is
adjacent to `w₁` (the reachability step of the permanent's `not_both_main`). -/
theorem side_reach (hncv : ¬ HasCutVertex A R C) (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁)
    {Y : Finset ι × Finset κ} (hY : Y ∈ comps A ((R.erase x).erase w₁) ((C.erase p).erase q))
    (hw₀Y : w₀ ∉ Y.1) {i : ι} (hi : i ∈ Y.1) :
    GReach A ((R.erase x).erase w₀) ((C.erase p).erase q) (.inl i) (.inl w₁) := by
  obtain ⟨c, hcY, hw₁c⟩ := t.swapW.comp_attach_w hncv hY hw₀Y
  have hYR : Y.1 ⊆ (R.erase x).erase w₀ := by
    intro i' hi'
    have h1 := (comps_subset hY).1 hi'
    exact mem_erase.mpr ⟨fun e => hw₀Y (e ▸ hi'), mem_of_mem_erase h1⟩
  have hYC : Y.2 ⊆ (C.erase p).erase q := (comps_subset hY).2
  have h1 : GReach A Y.1 Y.2 (.inl i) (.inr c) :=
    (isConn_of_mem_comps hY).2 _ (inl_mem_disjSum.mpr hi) _ (inr_mem_disjSum.mpr hcY)
  obtain ⟨hw₁R, hw₁x, -⟩ := t.memW (Or.inr rfl)
  have hw₁G : w₁ ∈ (R.erase x).erase w₀ :=
    mem_erase.mpr ⟨Ne.symm t.hw, mem_erase.mpr ⟨hw₁x, hw₁R⟩⟩
  exact (GReach.mono hYR hYC h1).tail ⟨hw₁G, hYC hcY, hw₁c⟩

/-- A side of `G_{w₁}` lies in the main component of `G_{w₀}`. -/
theorem side_mem_main (hncv : ¬ HasCutVertex A R C) (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁)
    {Y : Finset ι × Finset κ} (hY : Y ∈ comps A ((R.erase x).erase w₁) ((C.erase p).erase q))
    (hw₀Y : w₀ ∉ Y.1)
    {Z : Finset ι × Finset κ} (hZ : Z ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q))
    (hw₁Z : w₁ ∈ Z.1) {i : ι} (hi : i ∈ Y.1) : i ∈ Z.1 :=
  mem_comp_of_greach hZ hw₁Z (t.side_reach hncv hY hw₀Y hi).symm

/-- **(C) No row lies in a side of `G_{w₀}` and in a side of `G_{w₁}`.** -/
theorem side_u_unique (hncv : ¬ HasCutVertex A R C) (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁)
    {X : Finset ι × Finset κ} (hX : X ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q))
    (hw₁X : w₁ ∉ X.1)
    {Y : Finset ι × Finset κ} (hY : Y ∈ comps A ((R.erase x).erase w₁) ((C.erase p).erase q))
    (hw₀Y : w₀ ∉ Y.1) {i : ι} (hiX : i ∈ X.1) : i ∉ Y.1 := fun hiY =>
  hw₁X (mem_comp_of_greach hX hiX (t.side_reach hncv hY hw₀Y hiY))

/-- **(D) Every component of `G_{w₀}` has `b ≤ 1.0591`** (`w₀, w₁` high, a `u` high). A side hangs
from `p` and `w₀` (`memberPart_two_endsD_le_K2`); its exception, a thick `C₆`, would contain both
`u`'s with degree `≤ 3`. The main component has the row `w₁` of degree `≥ 3`, so it is not `K₂` or
`C₆`. -/
theorem comp_boundD (h01 : ZeroOneOn A R C) (hnc : NoContain A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (hncv : ¬ HasCutVertex A R C)
    (hnp : ¬ HasP4D A R C) (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) (hw₀ : 3 < rdeg A C w₀)
    (hw₁ : 3 < rdeg A C w₁) (hlow : 3 < rdeg A C u₀ ∨ 3 < rdeg A C u₁) {Y : Finset ι × Finset κ}
    (hY : Y ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q)) :
    bCompD A Y.1 Y.2 ≤ 1.0591 := by
  obtain ⟨hYR, hYC⟩ := t1_comp_sub hY
  have hYsR : Y.1 ⊆ R := fun i hi => (hYR i hi).1
  have hYsC : Y.2 ⊆ C := fun j hj => (hYC j hj).1
  by_cases hm : IsMemberPartD A Y.1 Y.2
  swap
  · rw [bCompD_of_not_member hm]; exact classBound_le_one.trans (by norm_num)
  obtain ⟨hw₀R, -, -⟩ := t.memW (Or.inl rfl)
  have hpY : p ∉ Y.2 := fun h => (hYC p h).2.1 rfl
  have hw₀Y : w₀ ∉ Y.1 := fun h => (hYR w₀ h).2.2 rfl
  by_cases hw₁Y : w₁ ∈ Y.1
  · -- the main component
    have hd : 3 ≤ rdeg A Y.2 w₁ := by
      rw [comp_rdeg_eq hY hw₁Y]; exact t.rdeg_GC_w₁ h01 hnc hw₁
    by_contra hgt
    push_neg at hgt
    rcases memberPartD_big h01 hYsR hYsC hm (by linarith) with
      ⟨-, -, hle⟩ | ⟨-, h2, -⟩ | ⟨-, -, hle⟩
    · linarith
    · have := h2 w₁ hw₁Y; omega
    · linarith
  · -- a side component: hanging from `p` and `w₀`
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
    obtain ⟨-, -, hup⟩ := t.memU hu
    obtain ⟨c, hcY, hc⟩ := t.comp_attach_w hncv hY hw₁Y
    rcases memberPart_two_endsD_le_K2 h01 hnc hmin hnp hYsR hYsC hm t.hp hw₀R hpY hw₀Y hR'
        (fun z hz i hi hA => t.comp_col hY hz hi hA) (by rw [t.cdeg_p]) (by omega)
        (card_pos.mpr ⟨u, mem_filter.mpr ⟨huY, hup⟩⟩)
        (card_pos.mpr ⟨c, mem_filter.mpr ⟨hcY, hc⟩⟩) with hle | ⟨-, -, h23, hdeg⟩
    · exact hle
    · -- the exception `C₆` would contain both `u`'s, of degree `≤ 3`
      exfalso
      have hsub : Y.1.filter (fun i => A i p ≠ 0) ⊆ {u₀, u₁} := by
        intro i hi
        obtain ⟨hiY, hA⟩ := mem_filter.mp hi
        rcases t.nbrP (hYR i hiY).1 hA with e | e | e
        · exact absurd e (hYR i hiY).2.1
        · rw [e]; simp
        · rw [e]; simp
      have hin : ∀ v, (v = u₀ ∨ v = u₁) → v ∈ Y.1 := by
        intro v hv
        by_contra hvY
        have hsub' : Y.1.filter (fun i => A i p ≠ 0) ⊆ ({u₀, u₁} : Finset ι).erase v := by
          intro i hi
          exact mem_erase.mpr ⟨fun e => hvY (e ▸ (mem_filter.mp hi).1), hsub hi⟩
        have h1 := card_le_card hsub'
        rw [card_erase_of_mem (by rcases hv with rfl | rfl <;> simp), card_pair t.hu] at h1
        omega
      rcases hlow with h | h
      · have := hdeg u₀ (hin u₀ (Or.inl rfl)); omega
      · have := hdeg u₁ (hin u₁ (Or.inr rfl)); omega

/-- **(E) A side of `G_{w₀}` with `b > 1`** has a row of degree `≤ 2` in `H`; and it is `K₂` (its
row a `u` with one neighbour in `C - p - q`) or has a row with three neighbours in `C - p - q`
(`θ(3,3,3)`: three rows of degree 2, at most two of them `u`'s). -/
theorem side_low (h01 : ZeroOneOn A R C) (hnc : NoContain A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (hncv : ¬ HasCutVertex A R C)
    (hnp : ¬ HasP4D A R C) (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) (hw₀ : 3 < rdeg A C w₀)
    (hw₁ : 3 < rdeg A C w₁) (hlow : 3 < rdeg A C u₀ ∨ 3 < rdeg A C u₁) {X : Finset ι × Finset κ}
    (hX : X ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q)) (hw₁X : w₁ ∉ X.1)
    (hb : 1 < bCompD A X.1 X.2) :
    (∃ z ∈ X.1, rdeg A C z ≤ 2) ∧
      ((∃ u, (u = u₀ ∨ u = u₁) ∧ X.1 = {u} ∧ rdeg A ((C.erase p).erase q) u ≤ 1) ∨
        ∃ z ∈ X.1, 3 ≤ rdeg A ((C.erase p).erase q) z) := by
  obtain ⟨hXR, hXC⟩ := t1_comp_sub hX
  have hXsR : X.1 ⊆ R := fun i hi => (hXR i hi).1
  have hXsC : X.2 ⊆ C := fun j hj => (hXC j hj).1
  have hm := isMemberPartD_of_one_lt hb
  have hT4 := t.comp_boundD h01 hnc hmin hncv hnp hw₀ hw₁ hlow hX
  -- the rows of `X` other than `u₀`, `u₁` have all their neighbours in `X`
  have hrow : ∀ z ∈ X.1, z ≠ u₀ → z ≠ u₁ → rdeg A C z ≤ rdeg A X.2 z := by
    intro z hz h0 h1
    refine card_le_card fun j hj => ?_
    obtain ⟨hjC, hA⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨?_, hA⟩
    rcases t.comp_row hX hz hjC hA with h | ⟨-, e | e⟩ | ⟨-, e⟩
    · exact h
    · exact absurd e h0
    · exact absurd e h1
    · exact absurd (e ▸ hz) hw₁X
  rcases memberPartD_big h01 hXsR hXsC hm (by linarith) with
    ⟨h1, h1', -⟩ | ⟨-, -, hgt⟩ | ⟨h4, ⟨z₀, hz₀X, hz₀, hrest⟩, -⟩
  · -- `K₂`: its row is a `u`, of degree 2
    obtain ⟨a, ha⟩ := card_eq_one.mp h1
    have haX : a ∈ X.1 := by rw [ha]; exact mem_singleton_self a
    have hu : a = u₀ ∨ a = u₁ := by
      rcases t.comp_mem hncv hX with h | h | h
      · exact absurd h hw₁X
      · rw [ha, mem_singleton] at h; exact Or.inl h.symm
      · rw [ha, mem_singleton] at h; exact Or.inr h.symm
    have hdX : rdeg A X.2 a ≤ 1 := by
      unfold rdeg; exact (card_filter_le _ _).trans h1'.le
    have hdC : rdeg A C a ≤ 2 := by
      have := rdeg_le_filter_succ (A := A) (C := C) (z := a) (Y2 := X.2) (c := p)
        (fun j hj hA => by
          rcases t.comp_row hX haX hj hA with h | ⟨e, -⟩ | ⟨-, e⟩
          · exact Or.inl h
          · exact Or.inr e
          · exact absurd (e ▸ haX) hw₁X)
      unfold rdeg at hdX this ⊢; omega
    refine ⟨⟨a, haX, hdC⟩, Or.inl ⟨a, hu, ha, ?_⟩⟩
    rw [← comp_rdeg_eq hX haX]; exact hdX
  · linarith
  · -- `θ(3,3,3)`
    refine ⟨?_, Or.inr ⟨z₀, hz₀X, by rw [← comp_rdeg_eq hX hz₀X, hz₀]⟩⟩
    have hc : 1 ≤ (X.1 \ {z₀, u₀, u₁}).card := by
      have := le_card_sdiff ({z₀, u₀, u₁} : Finset ι) X.1
      have := card_le_three (a := z₀) (b := u₀) (c := u₁)
      omega
    obtain ⟨z, hz⟩ := card_pos.mp hc
    obtain ⟨hzX, hz3⟩ := mem_sdiff.mp hz
    simp only [mem_insert, mem_singleton, not_or] at hz3
    obtain ⟨hzz₀, hzu₀, hzu₁⟩ := hz3
    refine ⟨z, hzX, ?_⟩
    have := hrow z hzX hzu₀ hzu₁
    rw [hrest z hzX hzz₀] at this
    exact this

/-- **(F) A main component of `G_{w₀}` with `b > 1`** is `θ(3,3,3)` with `w₁` at its hub: its other
rows have at most two neighbours in `C - p - q`. -/
theorem main_theta (h01 : ZeroOneOn A R C) (hnc : NoContain A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (hncv : ¬ HasCutVertex A R C)
    (hnp : ¬ HasP4D A R C) (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) (hw₀ : 3 < rdeg A C w₀)
    (hw₁ : 3 < rdeg A C w₁) (hlow : 3 < rdeg A C u₀ ∨ 3 < rdeg A C u₁) {Z : Finset ι × Finset κ}
    (hZ : Z ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q)) (hw₁Z : w₁ ∈ Z.1)
    (hb : 1 < bCompD A Z.1 Z.2) :
    ∀ z ∈ Z.1, z ≠ w₁ → rdeg A ((C.erase p).erase q) z ≤ 2 := by
  obtain ⟨hZR, hZC⟩ := t1_comp_sub hZ
  have hm := isMemberPartD_of_one_lt hb
  have hd : 3 ≤ rdeg A Z.2 w₁ := by
    rw [comp_rdeg_eq hZ hw₁Z]; exact t.rdeg_GC_w₁ h01 hnc hw₁
  rcases memberPartD_big h01 (fun i hi => (hZR i hi).1) (fun j hj => (hZC j hj).1) hm
      (by linarith) with ⟨-, h1, -⟩ | ⟨-, -, hgt⟩ | ⟨-, ⟨z₀, hz₀Z, hz₀, hrest⟩, -⟩
  · exfalso
    have : rdeg A Z.2 w₁ ≤ 1 := by unfold rdeg; exact (card_filter_le _ _).trans h1.le
    omega
  · exfalso
    have := t.comp_boundD h01 hnc hmin hncv hnp hw₀ hw₁ hlow hZ
    linarith
  · have hw : w₁ = z₀ := by
      by_contra hne
      have := hrest w₁ hw₁Z hne
      omega
    intro z hz hzw
    rw [← comp_rdeg_eq hZ hz, hrest z hz (fun e => hzw (e.trans hw.symm))]

/-- A `u` in a main component of `G_{w₀}` with `b > 1` has degree `≤ 3`. -/
theorem main_u_low (h01 : ZeroOneOn A R C) (hnc : NoContain A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (hncv : ¬ HasCutVertex A R C)
    (hnp : ¬ HasP4D A R C) (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) (hw₀ : 3 < rdeg A C w₀)
    (hw₁ : 3 < rdeg A C w₁) (hlow : 3 < rdeg A C u₀ ∨ 3 < rdeg A C u₁) {Z : Finset ι × Finset κ}
    (hZ : Z ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q)) (hw₁Z : w₁ ∈ Z.1)
    (hb : 1 < bCompD A Z.1 Z.2) {u : ι} (hu : u = u₀ ∨ u = u₁) (huZ : u ∈ Z.1) :
    rdeg A C u ≤ 3 := by
  have h1 := t.main_theta h01 hnc hmin hncv hnp hw₀ hw₁ hlow hZ hw₁Z hb u huZ
    (t.u_ne_wD h01 hnc hu (Or.inr rfl))
  have h2 := rdeg_le_GC_of_q (C := C) (p := p) (t.u_qD h01 hnc hu)
  omega

/-- **(G) A side of `G_{w₀}` with `b > 1` forces `b ≤ 0.9425` on the main component of `G_{w₁}`.**
That component contains the side (A) and `w₀` (with three neighbours in `C - p - q`); it has a row
of degree `≤ 2` (E), so a non-member gives `c*`; a member is not `K₂`, `C₆`, nor `θ(3,3,3)` (a row
of degree 1, or a second row of degree 3), so `h ≤ 0.9425`. -/
theorem main_le_of_side (h01 : ZeroOneOn A R C) (hnc : NoContain A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (hncv : ¬ HasCutVertex A R C)
    (hnp : ¬ HasP4D A R C) (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) (hw₀ : 3 < rdeg A C w₀)
    (hw₁ : 3 < rdeg A C w₁) (hlow : 3 < rdeg A C u₀ ∨ 3 < rdeg A C u₁) {X : Finset ι × Finset κ}
    (hX : X ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q)) (hw₁X : w₁ ∉ X.1)
    (hb : 1 < bCompD A X.1 X.2)
    {Z : Finset ι × Finset κ} (hZ : Z ∈ comps A ((R.erase x).erase w₁) ((C.erase p).erase q))
    (hw₀Z : w₀ ∈ Z.1) : bCompD A Z.1 Z.2 ≤ 0.9425 := by
  obtain ⟨⟨z, hzX, hz2⟩, hshape⟩ := t.side_low h01 hnc hmin hncv hnp hw₀ hw₁ hlow hX hw₁X hb
  obtain ⟨hZR, hZC⟩ := t1_comp_sub hZ
  have hZsR : Z.1 ⊆ R := fun i hi => (hZR i hi).1
  have hZsC : Z.2 ⊆ C := fun j hj => (hZC j hj).1
  have hXZ : ∀ i ∈ X.1, i ∈ Z.1 := fun i hi => t.swapW.side_mem_main hncv hX hw₁X hZ hw₀Z hi
  have hd : 3 ≤ rdeg A Z.2 w₀ := by
    rw [comp_rdeg_eq hZ hw₀Z]; exact t.swapW.rdeg_GC_w₁ h01 hnc hw₀
  by_contra hgt
  push_neg at hgt
  by_cases hm : IsMemberPartD A Z.1 Z.2
  swap
  · rw [bCompD_of_not_member hm, classBound_of_low (Or.inl ⟨z, hXZ z hzX,
      (rdeg_mono_sub hZsC z).trans hz2⟩)] at hgt
    have := cStar_le_8753
    linarith
  rcases memberPartD_big h01 hZsR hZsC hm hgt with
    ⟨-, h1, -⟩ | ⟨-, -, hgt'⟩ | ⟨-, ⟨z₀, hz₀Z, hz₀, hrest⟩, -⟩
  · have : rdeg A Z.2 w₀ ≤ 1 := by unfold rdeg; exact (card_filter_le _ _).trans h1.le
    omega
  · have := t.swapW.comp_boundD h01 hnc hmin hncv hnp hw₁ hw₀ hlow hZ
    linarith
  · have hw : w₀ = z₀ := by
      by_contra hne
      have := hrest w₀ hw₀Z hne
      omega
    rcases hshape with ⟨u, hu, hXu, hdu⟩ | ⟨z', hz'X, hz'⟩
    · have huX : u ∈ X.1 := by rw [hXu]; exact mem_singleton_self u
      have huZ := hXZ u huX
      have h2 := hrest u huZ (fun e => t.u_ne_wD h01 hnc hu (Or.inl rfl) (e.trans hw.symm))
      rw [comp_rdeg_eq hZ huZ] at h2
      omega
    · have hz'Z := hXZ z' hz'X
      have hz'w : z' ≠ w₀ := ((t1_comp_sub hX).1 z' hz'X).2.2
      have h2 := hrest z' hz'Z (fun e => hz'w (e.trans hw.symm))
      rw [comp_rdeg_eq hZ hz'Z] at h2
      omega

/-- **(H) `G_{w₀}` has at most three components** (each holds `w₁`, `u₀` or `u₁`). -/
theorem card_comps_le_three (hncv : ¬ HasCutVertex A R C) (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) :
    (comps A ((R.erase x).erase w₀) ((C.erase p).erase q)).card ≤ 3 := by
  have hsub : comps A ((R.erase x).erase w₀) ((C.erase p).erase q) ⊆
      ({w₁, u₀, u₁} : Finset ι).image (fun v =>
        (compR A ((R.erase x).erase w₀) ((C.erase p).erase q) (.inl v),
          compC A ((R.erase x).erase w₀) ((C.erase p).erase q) (.inl v))) := by
    intro Y hY
    obtain ⟨v', -, hYv⟩ := mem_comps.mp hY
    have key : ∀ v ∈ Y.1, (compR A ((R.erase x).erase w₀) ((C.erase p).erase q) (.inl v),
        compC A ((R.erase x).erase w₀) ((C.erase p).erase q) (.inl v)) = Y := by
      intro v hv
      subst hYv
      obtain ⟨e1, e2⟩ := comp_eq_of_reach (mem_compR.mp hv).2
      rw [e1, e2]
    rw [mem_image]
    rcases t.comp_mem hncv hY with h | h | h
    · exact ⟨w₁, by simp, key w₁ h⟩
    · exact ⟨u₀, by simp, key u₀ h⟩
    · exact ⟨u₁, by simp, key u₁ h⟩
  exact (card_le_card hsub).trans (card_image_le.trans card_le_three)

/-- With a side `X` of `G_{w₀}` and a side `Y` of `G_{w₁}`, the components of `G_{w₀}` are its main
component `Z` and `X`: each `u` lies in `X` or in `Y` (C), and `Y` lies in `Z` (A). -/
theorem comps_pair (hncv : ¬ HasCutVertex A R C) (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁)
    {X : Finset ι × Finset κ} (hX : X ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q))
    (hw₁X : w₁ ∉ X.1)
    {Y : Finset ι × Finset κ} (hY : Y ∈ comps A ((R.erase x).erase w₁) ((C.erase p).erase q))
    (hw₀Y : w₀ ∉ Y.1)
    {Z : Finset ι × Finset κ} (hZ : Z ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q))
    (hw₁Z : w₁ ∈ Z.1) :
    comps A ((R.erase x).erase w₀) ((C.erase p).erase q) = {Z, X} := by
  have hXu : u₀ ∈ X.1 ∨ u₁ ∈ X.1 := by
    rcases t.comp_mem hncv hX with h | h | h
    · exact absurd h hw₁X
    · exact Or.inl h
    · exact Or.inr h
  have hYu : u₀ ∈ Y.1 ∨ u₁ ∈ Y.1 := by
    rcases t.swapW.comp_mem hncv hY with h | h | h
    · exact absurd h hw₀Y
    · exact Or.inl h
    · exact Or.inr h
  have hU : ∀ {i}, i ∈ X.1 → i ∉ Y.1 := fun hi => t.side_u_unique hncv hX hw₁X hY hw₀Y hi
  have huXY : ∀ u, (u = u₀ ∨ u = u₁) → u ∈ X.1 ∨ u ∈ Y.1 := by
    rintro u (rfl | rfl)
    · rcases hXu with h | h
      · exact Or.inl h
      · rcases hYu with h' | h'
        · exact Or.inr h'
        · exact absurd h' (hU h)
    · rcases hXu with h | h
      · rcases hYu with h' | h'
        · exact absurd h' (hU h)
        · exact Or.inr h'
      · exact Or.inl h
  have hcomp : ∀ u, (u = u₀ ∨ u = u₁) →
      ∀ W ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q), u ∈ W.1 → W = Z ∨ W = X := by
    intro u hu W hW huW
    rcases huXY u hu with h | h
    · exact Or.inr (comps_eq_of_mem hX hW h huW)
    · exact Or.inl (comps_eq_of_mem hZ hW (t.side_mem_main hncv hY hw₀Y hZ hw₁Z h) huW)
  ext W
  simp only [mem_insert, mem_singleton]
  constructor
  · intro hW
    rcases t.comp_mem hncv hW with h | h | h
    · exact Or.inl (comps_eq_of_mem hZ hW hw₁Z h)
    · exact hcomp u₀ (Or.inl rfl) W hW h
    · exact hcomp u₁ (Or.inr rfl) W hW h
  · rintro (rfl | rfl)
    · exact hZ
    · exact hX

/-- **The grandchild sum when `G_{w₀}` has a side with `b > 1`.** If `G_{w₁}` is connected, it has
a row of degree `≤ 2` (from the side), so `b′(G_{w₁}) = c*`, and `b′(G_{w₀}) ≤ 1.0591³`. Otherwise
both grandchildren have two components (`comps_pair`), and (G) bounds the main components. -/
theorem grand_sum_side (h01 : ZeroOneOn A R C) (hnc : NoContain A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (hncv : ¬ HasCutVertex A R C)
    (hnp : ¬ HasP4D A R C) (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) (hw₀ : 3 < rdeg A C w₀)
    (hw₁ : 3 < rdeg A C w₁) (hlow : 3 < rdeg A C u₀ ∨ 3 < rdeg A C u₁)
    (hnm₁ : ¬ IsMemberPartD A ((R.erase x).erase w₁) ((C.erase p).erase q))
    {X : Finset ι × Finset κ} (hX : X ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q))
    (hw₁X : w₁ ∉ X.1) (hb : 1 < bCompD A X.1 X.2) :
    bPrimeD A ((R.erase x).erase w₀) ((C.erase p).erase q) +
      bPrimeD A ((R.erase x).erase w₁) ((C.erase p).erase q) ≤ 2.07 := by
  have T4₀ : ∀ {Y}, Y ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q) →
      bCompD A Y.1 Y.2 ≤ 1.0591 := fun hY =>
    t.comp_boundD h01 hnc hmin hncv hnp hw₀ hw₁ hlow hY
  have T4₁ : ∀ {Y}, Y ∈ comps A ((R.erase x).erase w₁) ((C.erase p).erase q) →
      bCompD A Y.1 Y.2 ≤ 1.0591 := fun hY =>
    t.swapW.comp_boundD h01 hnc hmin hncv hnp hw₁ hw₀ hlow hY
  obtain ⟨hw₀R, hw₀x, -⟩ := t.memW (Or.inl rfl)
  obtain ⟨hw₁R, hw₁x, -⟩ := t.memW (Or.inr rfl)
  have hw₀G : w₀ ∈ (R.erase x).erase w₁ := mem_erase.mpr ⟨t.hw, mem_erase.mpr ⟨hw₀x, hw₀R⟩⟩
  have hw₁G : w₁ ∈ (R.erase x).erase w₀ :=
    mem_erase.mpr ⟨Ne.symm t.hw, mem_erase.mpr ⟨hw₁x, hw₁R⟩⟩
  obtain ⟨Z₀, hZ₀, hw₁Z₀⟩ := exists_comp_mem (A := A) (C' := (C.erase p).erase q) hw₁G
  obtain ⟨Z₁, hZ₁, hw₀Z₁⟩ := exists_comp_mem (A := A) (C' := (C.erase p).erase q) hw₀G
  have c8753 := cStar_le_8753
  by_cases hside : ∃ Y ∈ comps A ((R.erase x).erase w₁) ((C.erase p).erase q), w₀ ∉ Y.1
  · obtain ⟨Y, hY, hw₀Y⟩ := hside
    have hM₁ := t.main_le_of_side h01 hnc hmin hncv hnp hw₀ hw₁ hlow hX hw₁X hb hZ₁ hw₀Z₁
    have e₀ := t.comps_pair hncv hX hw₁X hY hw₀Y hZ₀ hw₁Z₀
    have e₁ := t.swapW.comps_pair hncv hY hw₀Y hX hw₁X hZ₁ hw₀Z₁
    have hZX : Z₀ ≠ X := fun e => hw₁X (e ▸ hw₁Z₀)
    have hZY : Z₁ ≠ Y := fun e => hw₀Y (e ▸ hw₀Z₁)
    have p₀ : bPrimeD A ((R.erase x).erase w₀) ((C.erase p).erase q) =
        bCompD A Z₀.1 Z₀.2 * bCompD A X.1 X.2 := by
      unfold bPrimeD; rw [e₀, prod_pair hZX]
    have p₁ : bPrimeD A ((R.erase x).erase w₁) ((C.erase p).erase q) =
        bCompD A Z₁.1 Z₁.2 * bCompD A Y.1 Y.2 := by
      unfold bPrimeD; rw [e₁, prod_pair hZY]
    rw [p₀, p₁]
    have bZ₀ := T4₀ hZ₀
    have bX := T4₀ hX
    have bY := T4₁ hY
    have nX : 0 ≤ bCompD A X.1 X.2 := bCompD_nonneg
    have nY : 0 ≤ bCompD A Y.1 Y.2 := bCompD_nonneg
    by_cases hbY : 1 < bCompD A Y.1 Y.2
    · have hM₀ := t.swapW.main_le_of_side h01 hnc hmin hncv hnp hw₁ hw₀ hlow hY hw₀Y hbY hZ₀
        hw₁Z₀
      have k₀ := mul_le_mul hM₀ bX nX (by norm_num)
      have k₁ := mul_le_mul hM₁ bY nY (by norm_num)
      linarith
    · push_neg at hbY
      have k₀ := mul_le_mul bZ₀ bX nX (by norm_num)
      have k₁ := mul_le_mul hM₁ hbY nY (by norm_num)
      linarith
  · push_neg at hside
    -- `G_{w₁}` is connected: its only component is the main one
    have hall : ∀ Y ∈ comps A ((R.erase x).erase w₁) ((C.erase p).erase q), Y = Z₁ :=
      fun Y hY => comps_eq_of_mem hZ₁ hY hw₀Z₁ (hside Y hY)
    obtain ⟨hc, e1, e2⟩ := all_comps_whole hZ₁ hall
    have p₁ : bPrimeD A ((R.erase x).erase w₁) ((C.erase p).erase q) = cStar := by
      unfold bPrimeD
      rw [hc, prod_singleton, e1, e2, bCompD_of_not_member hnm₁]
      obtain ⟨⟨z, hzX, hz2⟩, -⟩ := t.side_low h01 hnc hmin hncv hnp hw₀ hw₁ hlow hX hw₁X hb
      refine classBound_of_low (Or.inl ⟨z, ?_, ?_⟩)
      · obtain ⟨hzR, hzx, -⟩ := (t1_comp_sub hX).1 z hzX
        exact mem_erase.mpr ⟨fun e => hw₁X (e ▸ hzX), mem_erase.mpr ⟨hzx, hzR⟩⟩
      · exact (rdeg_mono_sub ((erase_subset _ _).trans (erase_subset _ _)) z).trans hz2
    have hP₀3 : bPrimeD A ((R.erase x).erase w₀) ((C.erase p).erase q) ≤ 1.0591 ^ 3 := by
      unfold bPrimeD
      calc ∏ Y ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q), bCompD A Y.1 Y.2
          ≤ ∏ _Y ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q), (1.0591 : ℝ) :=
            prod_le_prod (fun Y _ => bCompD_nonneg) (fun Y hY => T4₀ hY)
        _ = 1.0591 ^ (comps A ((R.erase x).erase w₀) ((C.erase p).erase q)).card := prod_const _
        _ ≤ 1.0591 ^ 3 := pow_le_pow_right₀ (by norm_num) (t.card_comps_le_three hncv)
    rw [p₁]
    norm_num at hP₀3
    linarith

/-- **The grandchild sum when no side has `b > 1`**: `b′(G_w) ≤ b(main of G_w) ≤ 1.0591`, and not
both main components exceed 1: two such components would be members, so both grandchildren have
sides; a `u` of the side of one lies in the main component of the other (A, C), and (F) makes both
`u`'s of degree `≤ 3`. -/
theorem grand_sum_le (h01 : ZeroOneOn A R C) (hnc : NoContain A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (hncv : ¬ HasCutVertex A R C)
    (hnp : ¬ HasP4D A R C) (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) (hw₀ : 3 < rdeg A C w₀)
    (hw₁ : 3 < rdeg A C w₁) (hlow : 3 < rdeg A C u₀ ∨ 3 < rdeg A C u₁)
    (hnm₀ : ¬ IsMemberPartD A ((R.erase x).erase w₀) ((C.erase p).erase q))
    (hnm₁ : ¬ IsMemberPartD A ((R.erase x).erase w₁) ((C.erase p).erase q))
    (h0 : ∀ X ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q), w₁ ∉ X.1 →
      bCompD A X.1 X.2 ≤ 1)
    (h1 : ∀ Y ∈ comps A ((R.erase x).erase w₁) ((C.erase p).erase q), w₀ ∉ Y.1 →
      bCompD A Y.1 Y.2 ≤ 1) :
    bPrimeD A ((R.erase x).erase w₀) ((C.erase p).erase q) +
      bPrimeD A ((R.erase x).erase w₁) ((C.erase p).erase q) ≤ 2.07 := by
  obtain ⟨hw₀R, hw₀x, -⟩ := t.memW (Or.inl rfl)
  obtain ⟨hw₁R, hw₁x, -⟩ := t.memW (Or.inr rfl)
  have hw₀G : w₀ ∈ (R.erase x).erase w₁ := mem_erase.mpr ⟨t.hw, mem_erase.mpr ⟨hw₀x, hw₀R⟩⟩
  have hw₁G : w₁ ∈ (R.erase x).erase w₀ :=
    mem_erase.mpr ⟨Ne.symm t.hw, mem_erase.mpr ⟨hw₁x, hw₁R⟩⟩
  obtain ⟨Z₀, hZ₀, hw₁Z₀⟩ := exists_comp_mem (A := A) (C' := (C.erase p).erase q) hw₁G
  obtain ⟨Z₁, hZ₁, hw₀Z₁⟩ := exists_comp_mem (A := A) (C' := (C.erase p).erase q) hw₀G
  -- `b′ ≤ b(main)`
  have hP : ∀ {R' : Finset ι} {Z : Finset ι × Finset κ} {w : ι},
      Z ∈ comps A R' ((C.erase p).erase q) → w ∈ Z.1 →
      (∀ X ∈ comps A R' ((C.erase p).erase q), w ∉ X.1 → bCompD A X.1 X.2 ≤ 1) →
      bPrimeD A R' ((C.erase p).erase q) ≤ bCompD A Z.1 Z.2 := by
    intro R' Z w hZ hwZ hs
    unfold bPrimeD
    rw [← mul_prod_erase _ _ hZ]
    have hrest : ∏ W ∈ (comps A R' ((C.erase p).erase q)).erase Z, bCompD A W.1 W.2 ≤ 1 :=
      prod_le_one (fun _ _ => bCompD_nonneg) fun W hW => hs W (mem_of_mem_erase hW)
        (fun hw => ne_of_mem_erase hW (comps_eq_of_mem hZ (mem_of_mem_erase hW) hwZ hw))
    calc bCompD A Z.1 Z.2 * ∏ W ∈ (comps A R' ((C.erase p).erase q)).erase Z, bCompD A W.1 W.2
        ≤ bCompD A Z.1 Z.2 * 1 := mul_le_mul_of_nonneg_left hrest bCompD_nonneg
      _ = bCompD A Z.1 Z.2 := mul_one _
  have hP₀ := hP hZ₀ hw₁Z₀ h0
  have hP₁ := hP hZ₁ hw₀Z₁ h1
  have bZ₀ := t.comp_boundD h01 hnc hmin hncv hnp hw₀ hw₁ hlow hZ₀
  have bZ₁ := t.swapW.comp_boundD h01 hnc hmin hncv hnp hw₁ hw₀ hlow hZ₁
  -- not both main components above 1
  have key : bCompD A Z₀.1 Z₀.2 ≤ 1 ∨ bCompD A Z₁.1 Z₁.2 ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨hb₀, hb₁⟩ := hcon
    obtain ⟨X, hX, hw₁X⟩ : ∃ X ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q),
        w₁ ∉ X.1 := by
      by_contra hno
      push_neg at hno
      exact hnm₀ (isMemberPartD_of_all_comps hZ₀
        (fun W hW => comps_eq_of_mem hZ₀ hW hw₁Z₀ (hno W hW)) (isMemberPartD_of_one_lt hb₀))
    obtain ⟨Y, hY, hw₀Y⟩ : ∃ Y ∈ comps A ((R.erase x).erase w₁) ((C.erase p).erase q),
        w₀ ∉ Y.1 := by
      by_contra hno
      push_neg at hno
      exact hnm₁ (isMemberPartD_of_all_comps hZ₁
        (fun W hW => comps_eq_of_mem hZ₁ hW hw₀Z₁ (hno W hW)) (isMemberPartD_of_one_lt hb₁))
    obtain ⟨ua, hua, huaX⟩ : ∃ u, (u = u₀ ∨ u = u₁) ∧ u ∈ X.1 := by
      rcases t.comp_mem hncv hX with h | h | h
      · exact absurd h hw₁X
      · exact ⟨u₀, Or.inl rfl, h⟩
      · exact ⟨u₁, Or.inr rfl, h⟩
    obtain ⟨ub, hub, hubY⟩ : ∃ u, (u = u₀ ∨ u = u₁) ∧ u ∈ Y.1 := by
      rcases t.swapW.comp_mem hncv hY with h | h | h
      · exact absurd h hw₀Y
      · exact ⟨u₀, Or.inl rfl, h⟩
      · exact ⟨u₁, Or.inr rfl, h⟩
    have hne : ua ≠ ub := fun e =>
      t.side_u_unique hncv hX hw₁X hY hw₀Y huaX (by rw [e]; exact hubY)
    have hubZ₀ := t.side_mem_main hncv hY hw₀Y hZ₀ hw₁Z₀ hubY
    have huaZ₁ := t.swapW.side_mem_main hncv hX hw₁X hZ₁ hw₀Z₁ huaX
    have da := t.swapW.main_u_low h01 hnc hmin hncv hnp hw₁ hw₀ hlow hZ₁ hw₀Z₁ hb₁ hua huaZ₁
    have db := t.main_u_low h01 hnc hmin hncv hnp hw₀ hw₁ hlow hZ₀ hw₁Z₀ hb₀ hub hubZ₀
    rcases hua with rfl | rfl <;> rcases hub with rfl | rfl
    · exact hne rfl
    · omega
    · omega
    · exact hne rfl
  rcases key with k | k <;> linarith

/-- **The two grandchildren of a T1 child, for `|det|`** (`w₀, w₁` high, a `u` high, neither
grandchild a member part): `b′(G_{w₀}) + b′(G_{w₁}) ≤ 2.07`. -/
theorem grand_sumD (h01 : ZeroOneOn A R C) (hnc : NoContain A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (hncv : ¬ HasCutVertex A R C)
    (hnp : ¬ HasP4D A R C) (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) (hw₀ : 3 < rdeg A C w₀)
    (hw₁ : 3 < rdeg A C w₁) (hlow : 3 < rdeg A C u₀ ∨ 3 < rdeg A C u₁)
    (hnm₀ : ¬ IsMemberPartD A ((R.erase x).erase w₀) ((C.erase p).erase q))
    (hnm₁ : ¬ IsMemberPartD A ((R.erase x).erase w₁) ((C.erase p).erase q)) :
    bPrimeD A ((R.erase x).erase w₀) ((C.erase p).erase q) +
      bPrimeD A ((R.erase x).erase w₁) ((C.erase p).erase q) ≤ 2.07 := by
  by_cases h0 : ∃ X ∈ comps A ((R.erase x).erase w₀) ((C.erase p).erase q),
      w₁ ∉ X.1 ∧ 1 < bCompD A X.1 X.2
  · obtain ⟨X, hX, hw₁X, hb⟩ := h0
    exact t.grand_sum_side h01 hnc hmin hncv hnp hw₀ hw₁ hlow hnm₁ hX hw₁X hb
  by_cases h1 : ∃ Y ∈ comps A ((R.erase x).erase w₁) ((C.erase p).erase q),
      w₀ ∉ Y.1 ∧ 1 < bCompD A Y.1 Y.2
  · obtain ⟨Y, hY, hw₀Y, hb⟩ := h1
    rw [add_comm]
    exact t.swapW.grand_sum_side h01 hnc hmin hncv hnp hw₁ hw₀ hlow hnm₀ hY hw₀Y hb
  push_neg at h0 h1
  exact t.grand_sum_le h01 hnc hmin hncv hnp hw₀ hw₁ hlow hnm₀ hnm₁ h0 h1

end T1Cfg

end Comps

/-! ### `C1T1ResD` -/

/-- **T1 for `|det|`, whatever the grandchildren** (the hypothesis `C1T1ResD` of the thread step):
a grandchild that is a member part is a T1 frame (`T1Cfg.frameD`); otherwise a child whose inner
neighbours are both high has grandchildren with `b′`-sum `≤ 2.07` (`T1Cfg.grand_sumD`, applied to
the reversed configuration for the second child), and `Det.t1_rule_sumS 2.07` closes. -/
theorem c1T1ResD {ι κ : Type} [DecidableEq ι] [DecidableEq κ] : C1T1ResD ι κ := by
  intro A R C h01 _ _ hnm _ hnc _ hmin _ hncv IH hp _ rs cs h ha hb hhigh hm₁ hm₂ _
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
  have hhigh' : 3 ≤ isHigh (rdeg A C u₀) + isHigh (rdeg A C u₁) + isHigh (rdeg A C w₀) +
      isHigh (rdeg A C w₁) := by
    rw [isHigh_sum_eq_countP, List.countP_append]
    rw [hN₀, hNq, List.countP_append, countP_degList_pair hu, countP_degList_pair hw] at hhigh
    omega
  -- the frames: a grandchild that is a member part
  by_cases hf₁₀ : IsMemberPartD A ((R.erase (rs 0)).erase w₀) ((C.erase (cs 0)).erase (cs 1))
  · rcases t.frameD h01 hnc hmin hhigh' hf₁₀ with h' | h'
    · exact h'
    · exact absurd h' hnm
  by_cases hf₁₁ : IsMemberPartD A ((R.erase (rs 0)).erase w₁) ((C.erase (cs 0)).erase (cs 1))
  · rcases t.swapW.frameD h01 hnc hmin (by omega) hf₁₁ with h' | h'
    · exact h'
    · exact absurd h' hnm
  by_cases hf₂₀ : IsMemberPartD A ((R.erase (rs 0)).erase u₀) ((C.erase (cs 1)).erase (cs 0))
  · rcases t.swap.frameD h01 hnc hmin (by omega) hf₂₀ with h' | h'
    · exact h'
    · exact absurd h' hnm
  by_cases hf₂₁ : IsMemberPartD A ((R.erase (rs 0)).erase u₁) ((C.erase (cs 1)).erase (cs 0))
  · rcases t.swap.swapW.frameD h01 hnc hmin (by omega) hf₂₁ with h' | h'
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
  have hiH : ∀ d, isHigh d ≤ 1 := fun d => by unfold isHigh; split_ifs <;> omega
  have hiL : ∀ d, d ≤ 3 → isHigh d = 0 := fun d hd => by unfold isHigh; rw [if_pos hd]
  -- the children: connected non-members with a vertex of degree 2
  have hX₁ : bPrimeD A (R.erase (rs 0)) (C.erase (cs 0)) ≤ cStar := by
    have hc := h.conn₁ hncv
    rw [e0, e1] at hc
    refine Det.bPrimeD_le_cStar_of_noMember (noMember_of_conn hc hm₁)
      (Or.inr ⟨cs 1, mem_erase.mpr ⟨hpq.symm, hqC⟩, ?_⟩)
    have := cdeg_succ_le_of_adj_out (A := A) (j := cs 1) (erase_subset _ _) hx
      (not_mem_erase _ _) hxq
    rw [hb] at this; omega
  have hX₂ : bPrimeD A (R.erase (rs 0)) (C.erase (cs 1)) ≤ cStar := by
    have hc := h.conn₂ hncv
    rw [e0, e2] at hc
    refine Det.bPrimeD_le_cStar_of_noMember (noMember_of_conn hc hm₂)
      (Or.inr ⟨cs 0, mem_erase.mpr ⟨hpq, hpC⟩, ?_⟩)
    have := cdeg_succ_le_of_adj_out (A := A) (j := cs 0) (erase_subset _ _) hx
      (not_mem_erase _ _) hxp
    rw [ha] at this; omega
  have hsubG : ∀ (a : ι) (b c : κ), (R.erase (rs 0)).erase a ⊆ R ∧ (C.erase b).erase c ⊆ C :=
    fun _ _ _ => ⟨(erase_subset _ _).trans (erase_subset _ _),
      (erase_subset _ _).trans (erase_subset _ _)⟩
  have hxG : ∀ a : ι, rs 0 ∉ (R.erase (rs 0)).erase a :=
    fun _ hh => not_mem_erase _ _ (mem_of_mem_erase hh)
  refine Det.t1_rule_sumS 2.07 t1_sum_closed_allHigh₂ t1_sum_closed_oneLow₂ h hu hw hN₀ hNq
    (one _ hu₀R _ hpC hu₀p) (one _ hu₁R _ hpC hu₁p) (one _ hw₀R _ hqC hw₀q)
    (one _ hw₁R _ hqC hw₁q) (t.w_pD h01 hnc (Or.inl rfl)) (t.w_pD h01 hnc (Or.inr rfl))
    (hdeg2 _ hu₀R) (hdeg2 _ hu₁R) (hdeg2 _ hw₀R) (hdeg2 _ hw₁R) hhigh'
    (IH.child' h01 (erase_subset _ _) (erase_subset _ _) hx (not_mem_erase _ _)) hX₁
    (IH.child' h01 (erase_subset _ _) (erase_subset _ _) hx (not_mem_erase _ _)) hX₂
    (IH.child' h01 (hsubG w₀ (cs 0) (cs 1)).1 (hsubG w₀ (cs 0) (cs 1)).2 hx (hxG w₀))
    (IH.child' h01 (hsubG w₁ (cs 0) (cs 1)).1 (hsubG w₁ (cs 0) (cs 1)).2 hx (hxG w₁))
    (IH.child' h01 (hsubG u₀ (cs 1) (cs 0)).1 (hsubG u₀ (cs 1) (cs 0)).2 hx (hxG u₀))
    (IH.child' h01 (hsubG u₁ (cs 1) (cs 0)).1 (hsubG u₁ (cs 1) (cs 0)).2 hx (hxG u₁))
    bPrimeD_nonneg bPrimeD_nonneg bPrimeD_nonneg bPrimeD_nonneg ?_ ?_
  · intro h₀ h₁
    have hlow : 3 < rdeg A C u₀ ∨ 3 < rdeg A C u₁ := by
      by_contra hn
      push_neg at hn
      have := hiL _ hn.1; have := hiL _ hn.2
      have := hiH (rdeg A C w₀); have := hiH (rdeg A C w₁)
      omega
    exact t.grand_sumD h01 hnc hmin hncv hp h₀ h₁ hlow hf₁₀ hf₁₁
  · intro h₀ h₁
    have hlow : 3 < rdeg A C w₀ ∨ 3 < rdeg A C w₁ := by
      by_contra hn
      push_neg at hn
      have := hiL _ hn.1; have := hiL _ hn.2
      have := hiH (rdeg A C u₀); have := hiH (rdeg A C u₁)
      omega
    exact t.swap.grand_sumD h01 hnc hmin hncv hp h₀ h₁ hlow hf₂₀ hf₂₁

end ABW
