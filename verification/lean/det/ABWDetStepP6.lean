import ABWDetStepThr2

/-!
# Milestone 8, eighth part: rule P6 for `|det|` (`c1P6ResD`)

The permanent's P6 route (`ABWStepP6Res`, `c1P6Res`) for `|det|`. The setting of `C1P6ResD`: an
even thread `P = p₀ - x₀ - y₀ - q` of length 2, ends of degree `≥ 3`, not adjacent (no
containment), the child `H - P` not a member part, and the child `X₂ = H - P - p₀ - q` with
`J ≥ 1` components `K₂` (second threads of length 2 between `p₀` and `q`) and every other
component of bound `≤ 1`.

**The thick lemma removes the only `C₄`-dependent step.** In the permanent proof the last condition
was `p6k_rest_le` (Fact K through `comp₂_member`). In the determinant step a component with
`b > 1` that is not `K₂` is thick, and the thread step closes it first by the thick margins
(`step_evenD`), so `C1P6ResD` assumes it. The rest is the permanent's argument:

* `Det.p6k_rule` with the exact `K₂` accounting (`p6k_accounting`) and the rows `p6k_num`;
* `(J, a, b) = (2, 3, 3)`, `(3, 4, 4)`: `H` is `θ(3,3,3)` or `θ(3,3,3,3)`, a member part
  (`Det.p6k_theta_whole`);
* `(J, a, b) = (1, 3, 3)`, `(2, 4, 4)`: the threads form `C₆` or `θ(3,3,3)` cut off by two edges:
  a P4\* configuration for `|det|` (`p6k_theta_p4D`) if both outer endpoints have degree `≥ 3`;
  otherwise the rest of `X₂` is one component with two attachment edges, `M₈` or a non-member with
  a low vertex (`p6k_rest_ED`, through `EvenThreadIn.comp₂_memberD`), and `p6k_num_E` closes.

`c1P6ResD : C1P6ResD ι κ`; `theoremDet_of_res₃`, `brConjecture_of_res₃`: the determinant theorem
and the conjecture from P4\*, T1 and T2 alone.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

/-- `C₆ = p6Mat 2` and `θ(3,3,3) = p6Mat 3` are admitted members for P4\*. -/
theorem p6Mat_pjZD {t : ℕ} (ht : t = 2 ∨ t = 3) : p6Mat t ∈ pjZDOfSize (t + 1) := by
  rcases ht with rfl | rfl
  · rw [p6Mat_two]; simp [pjZDOfSize]
  · rw [p6Mat_three]; simp [pjZDOfSize]

section P6

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ}

/-- **`(J, a, b) = (1, 3, 3)`, `(2, 4, 4)` with the outer neighbours `u` (of `p₀`) and `w` (of
`q`) of degree `≥ 3`**: the `θ` part (`C₆`, `θ(3,3,3)`) is cut off by the two edges `p₀ u`,
`q w`, a P4\* configuration for `|det|` (as `p6k_theta_p4`). -/
theorem p6k_theta_p4D (h : EvenThreadIn A R C rs cs 1) (hadj : A (rs 1) (cs 0) = 0)
    {K : Finset (Finset ι × Finset κ)}
    (hKc : K ⊆ comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs))
    {fx : Finset ι × Finset κ → ι} {fy : Finset ι × Finset κ → κ}
    (hf : ∀ Y ∈ K, Y = ({fx Y}, {fy Y}) ∧ K2Thr A R C rs cs (fx Y) (fy Y)) {u : ι} {w : κ}
    (h₀ : ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)) \ K.image fx = {u})
    (hq : ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) \ K.image fy = {w})
    (hu : 3 ≤ rdeg A C u) (hw : 3 ≤ cdeg A R w) (ht : K.card + 1 = 2 ∨ K.card + 1 = 3) :
    HasP4D A R C := by
  obtain ⟨hcR, hcC⟩ := p6k_closed h hadj hf
  obtain ⟨hSR, hSC⟩ := thr_sub h hf
  obtain ⟨eR', eC', hX⟩ := p6k_theta h hadj hKc hf
  have huS : u ∈ ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)) \ K.image fx := by
    rw [h₀]; exact mem_singleton_self u
  have hwS : w ∈ ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) \ K.image fy := by
    rw [hq]; exact mem_singleton_self w
  obtain ⟨hu1, huK⟩ := mem_sdiff.mp huS
  obtain ⟨huX, hup⟩ := mem_filter.mp hu1
  obtain ⟨hw1, hwK⟩ := mem_sdiff.mp hwS
  obtain ⟨hwX, hwq⟩ := mem_filter.mp hw1
  have huR := (mem_sdiff.mp huX).1
  have hwC := (mem_sdiff.mp hwX).1
  have huSR : u ∉ insert (rs 1) (univ.image (thrR (rs 0) K fx)) := by
    intro hh
    rcases mem_insert.mp hh with e | hh
    · exact (mem_sdiff.mp huX).2 (e ▸ mem_image_Ico 0 2 (by omega) (by omega))
    · obtain ⟨i, -, e⟩ := mem_image.mp hh
      rcases thr_cases (rs 0) (cs 1) K fx fy i with ⟨e1, -⟩ | ⟨Y, hY, e1, -⟩
      · rw [e1] at e; exact (mem_sdiff.mp huX).2 (e ▸ mem_image_Ico 0 2 le_rfl (by omega))
      · rw [e1] at e; exact huK (mem_image.mpr ⟨Y, hY, e⟩)
  have hwSC : w ∉ insert (cs 0) (univ.image (thrC (cs 1) K fy)) := by
    intro hh
    rcases mem_insert.mp hh with e | hh
    · exact (mem_sdiff.mp hwX).2 (e ▸ mem_image_Ico 0 2 le_rfl (by omega))
    · obtain ⟨i, -, e⟩ := mem_image.mp hh
      rcases thr_cases (rs 0) (cs 1) K fx fy i with ⟨-, e2⟩ | ⟨Y, hY, -, e2⟩
      · rw [e2] at e; exact (mem_sdiff.mp hwX).2 (e ▸ mem_image_Ico 0 2 (by omega) (by omega))
      · rw [e2] at e; exact hwK (mem_image.mpr ⟨Y, hY, e⟩)
  have cR : ∀ z ∈ insert (rs 1) (univ.image (thrR (rs 0) K fx)), ∀ j ∈ C, A z j ≠ 0 →
      j ∈ insert (cs 0) (univ.image (thrC (cs 1) K fy)) ∨ j = w := fun z hz j hj hA => by
    rcases hcR z hz j hj hA with h' | h'
    · exact Or.inl h'
    · rw [hq, mem_singleton] at h'; exact Or.inr h'
  have cC : ∀ z ∈ insert (cs 0) (univ.image (thrC (cs 1) K fy)), ∀ i ∈ R, A i z ≠ 0 →
      i ∈ insert (rs 1) (univ.image (thrR (rs 0) K fx)) ∨ i = u := fun z hz i hi hA => by
    rcases hcC z hz i hi hA with h' | h'
    · exact Or.inl h'
    · rw [h₀, mem_singleton] at h'; exact Or.inr h'
  have hk := edgeBdry_card_two_ends (A := A) hSR hSC hwC huR hwSC huSR cR cC
  have f1 : (insert (rs 1) (univ.image (thrR (rs 0) K fx))).filter (fun i => A i w ≠ 0) =
      {rs 1} := by
    ext z
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hz, hA⟩
      rcases mem_insert.mp hz with e | hz'
      · exact e
      · exfalso
        obtain ⟨i, -, rfl⟩ := mem_image.mp hz'
        rcases (thr_nbrs h hf i).1 w hwC hA with e | e
        · exact hwSC (e ▸ mem_insert_self _ _)
        · exact hwSC (e ▸ mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))
    · rintro rfl; exact ⟨mem_insert_self _ _, hwq⟩
  have f2 : (insert (cs 0) (univ.image (thrC (cs 1) K fy))).filter (fun j => A u j ≠ 0) =
      {cs 0} := by
    ext z
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hz, hA⟩
      rcases mem_insert.mp hz with e | hz'
      · exact e
      · exfalso
        obtain ⟨i, -, rfl⟩ := mem_image.mp hz'
        rcases (thr_nbrs h hf i).2.1 u huR hA with e | e
        · exact huSR (e ▸ mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))
        · exact huSR (e ▸ mem_insert_self _ _)
    · rintro rfl; exact ⟨mem_insert_self _ _, hup⟩
  rw [f1, f2, card_singleton, card_singleton] at hk
  refine ⟨_, _, _, eR', eC', p6Mat (K.card + 1), false, hSR, hSC, p6Mat_pjZD ht,
    fun x y => by rw [hX]; rfl, Or.inl hk, ?_, ?_, ?_⟩
  · rintro i hi hiS ⟨z, hz, hA⟩
    rcases cC z hz i hi hA with h' | rfl
    · exact absurd h' hiS
    · exact hu
  · rintro j hj hjS ⟨z, hz, hA⟩
    rcases cR z hz j hj hA with h' | rfl
    · exact absurd h' hjS
    · exact hw
  · refine ((add_le_add (card_le_card (t := {u}) ?_) (card_le_card (t := {w}) ?_)).trans
      (by rw [card_singleton, card_singleton])).trans (two_le_pjNblk _)
    · intro i hi
      obtain ⟨hi1, z, hz, hA⟩ := mem_filter.mp hi
      rcases cC z hz i (mem_sdiff.mp hi1).1 hA with h' | rfl
      · exact absurd h' (mem_sdiff.mp hi1).2
      · exact mem_singleton_self _
    · intro j hj
      obtain ⟨hj1, z, hz, hA⟩ := mem_filter.mp hj
      rcases cR z hz j (mem_sdiff.mp hj1).1 hA with h' | rfl
      · exact absurd h' (mem_sdiff.mp hj1).2
      · exact mem_singleton_self _

/-- **`(J, a, b) = (1, 3, 3)`, `(2, 4, 4)` with `u` or `w` of degree `≤ 2`**, for `|det|` (as
`p6k_rest_E`): the components of `X₂` other than the `K₂` threads form one component `T` with two
attachment edges; it is `M₈` (`h ≤ 0.90465`) or a non-member with a vertex of degree `≤ 2`. -/
theorem p6k_rest_ED (h01 : ZeroOneOn A R C) (hnc : NoContain A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (hncv : ¬ HasCutVertex A R C)
    (hnp : ¬ HasP4D A R C) (h : EvenThreadIn A R C rs cs 1) (ha : 3 ≤ cdeg A R (cs 0))
    (hb : 3 ≤ rdeg A C (rs 1))
    {fx : Finset ι × Finset κ → ι} {fy : Finset ι × Finset κ → κ}
    (hf : ∀ Y ∈ (comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs)).filter
      (fun Y => Y.1.card = 1 ∧ Y.2.card = 1), Y = ({fx Y}, {fy Y}) ∧ K2Thr A R C rs cs (fx Y) (fy Y))
    {u : ι} {w : κ}
    (h₀ : ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)) \
      ((comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs)).filter
        (fun Y => Y.1.card = 1 ∧ Y.2.card = 1)).image fx = {u})
    (hq : ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) \
      ((comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs)).filter
        (fun Y => Y.1.card = 1 ∧ Y.2.card = 1)).image fy = {w})
    (hlow : rdeg A C u ≤ 2 ∨ cdeg A R w ≤ 2) :
    ∏ Y ∈ (comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs)).filter
      (fun Y => ¬ (Y.1.card = 1 ∧ Y.2.card = 1)), bCompD A Y.1 Y.2 ≤ 0.90465 := by
  set cmp := comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs) with hcmp
  set K := cmp.filter (fun Y => Y.1.card = 1 ∧ Y.2.card = 1) with hK
  have m1 : ∀ Y ∈ K, fx Y ∈ Y.1 := fun Y hY => by
    have e : Y.1 = {fx Y} := congrArg Prod.fst (hf Y hY).1
    rw [e]; exact mem_singleton_self _
  have m2 : ∀ Y ∈ K, fy Y ∈ Y.2 := fun Y hY => by
    have e : Y.2 = {fy Y} := congrArg Prod.snd (hf Y hY).1
    rw [e]; exact mem_singleton_self _
  have huS : u ∈ ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)) \ K.image fx := by
    rw [h₀]; exact mem_singleton_self u
  have hwS : w ∈ ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) \ K.image fy := by
    rw [hq]; exact mem_singleton_self w
  have hrow : ∀ Y ∈ cmp, ¬ (Y.1.card = 1 ∧ Y.2.card = 1) → ∀ z ∈ Y.1, A z (cs 0) ≠ 0 → z = u := by
    intro Y hY hnP z hz hA
    have hzX := (closedPart_of_mem_comps hY).subR hz
    have hzK : z ∉ K.image fx := by
      intro hh
      obtain ⟨Y', hY', rfl⟩ := mem_image.mp hh
      have hne : Y ≠ Y' := fun e => hnP (e ▸ (mem_filter.mp hY').2)
      exact disjoint_left.mp (comps_disjoint hY (filter_subset _ _ hY') hne).1 hz (m1 Y' hY')
    have : z ∈ ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)) \ K.image fx :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzX, hA⟩, hzK⟩
    rw [h₀] at this; exact mem_singleton.mp this
  have hcol : ∀ Y ∈ cmp, ¬ (Y.1.card = 1 ∧ Y.2.card = 1) → ∀ z ∈ Y.2, A (rs 1) z ≠ 0 → z = w := by
    intro Y hY hnP z hz hA
    have hzX := (closedPart_of_mem_comps hY).subC hz
    have hzK : z ∉ K.image fy := by
      intro hh
      obtain ⟨Y', hY', rfl⟩ := mem_image.mp hh
      have hne : Y ≠ Y' := fun e => hnP (e ▸ (mem_filter.mp hY').2)
      exact disjoint_left.mp (comps_disjoint hY (filter_subset _ _ hY') hne).2.1 hz (m2 Y' hY')
    have : z ∈ ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) \ K.image fy :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzX, hA⟩, hzK⟩
    rw [hq] at this; exact mem_singleton.mp this
  have huY : ∀ Y ∈ cmp, ¬ (Y.1.card = 1 ∧ Y.2.card = 1) → u ∈ Y.1 ∧ w ∈ Y.2 := by
    intro Y hY hnP
    obtain ⟨⟨z, hz, hzA⟩, ⟨z', hz', hz'A⟩⟩ := h.comp₂_attach hncv hY
    exact ⟨hrow Y hY hnP z hz hzA ▸ hz, hcol Y hY hnP z' hz' hz'A ▸ hz'⟩
  have huX := (mem_filter.mp (mem_sdiff.mp huS).1).1
  have huK := (mem_sdiff.mp huS).2
  obtain ⟨T, hT, huT⟩ : ∃ T ∈ cmp, u ∈ T.1 := by
    have : u ∈ cmp.biUnion Prod.fst := by rw [hcmp, comps_biUnion_fst]; exact huX
    obtain ⟨T, hT, hu⟩ := mem_biUnion.mp this
    exact ⟨T, hT, hu⟩
  have hnPT : ¬ (T.1.card = 1 ∧ T.2.card = 1) := by
    intro hP
    have hTK : T ∈ K := mem_filter.mpr ⟨hT, hP⟩
    have e : T.1 = {fx T} := congrArg Prod.fst (hf T hTK).1
    rw [e, mem_singleton] at huT
    exact huK (mem_image.mpr ⟨T, hTK, huT.symm⟩)
  have hset : cmp.filter (fun Y => ¬ (Y.1.card = 1 ∧ Y.2.card = 1)) = {T} := by
    ext Y
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hY, hnP⟩
      refine Classical.byContradiction fun hne => ?_
      exact disjoint_left.mp (comps_disjoint hY hT hne).1 (huY Y hY hnP).1 huT
    · rintro rfl; exact ⟨hT, hnPT⟩
  rw [hset, prod_singleton]
  have hwT := (huY T hT hnPT).2
  have hTR : T.1 ⊆ R := fun i hi => (mem_sdiff.mp ((closedPart_of_mem_comps hT).subR hi)).1
  have hTC : T.2 ⊆ C := fun j hj => (mem_sdiff.mp ((closedPart_of_mem_comps hT).subC hj)).1
  have c1 : (T.1.filter fun i => A i (cs 0) ≠ 0).card ≤ 1 :=
    card_le_one.mpr fun x hx y hy =>
      (hrow T hT hnPT x (mem_filter.mp hx).1 (mem_filter.mp hx).2).trans
        (hrow T hT hnPT y (mem_filter.mp hy).1 (mem_filter.mp hy).2).symm
  have c2 : (T.2.filter fun j => A (rs 1) j ≠ 0).card ≤ 1 :=
    card_le_one.mpr fun x hx y hy =>
      (hcol T hT hnPT x (mem_filter.mp hx).1 (mem_filter.mp hx).2).trans
        (hcol T hT hnPT y (mem_filter.mp hy).1 (mem_filter.mp hy).2).symm
  by_cases hm : IsMemberPartD A T.1 T.2
  · rcases h.comp₂_memberD h01 hnc hmin hncv hnp ha hb hT hm with
      hK2 | ⟨h4, -⟩ | ⟨hle, -⟩ | ⟨h4, -⟩
    · exact absurd hK2 hnPT
    · exfalso; omega
    · exact hle
    · exfalso; omega
  · rw [bCompD_of_not_member hm]
    have hlowT : HasLow A T.1 T.2 := by
      rcases hlow with hu2 | hw2
      · refine Or.inl ⟨u, huT, ?_⟩
        have hc0 : cs 0 ∉ T.2 := fun hh =>
          (mem_sdiff.mp ((closedPart_of_mem_comps hT).subC hh)).2
            (mem_image_Ico 0 2 le_rfl (by omega))
        have := rdeg_succ_le_of_adj_out (A := A) hTC (h.mem_c 0 (by omega)) hc0
          (mem_filter.mp (mem_sdiff.mp huS).1).2
        omega
      · refine Or.inr ⟨w, hwT, ?_⟩
        have hr1 : rs 1 ∉ T.1 := fun hh =>
          (mem_sdiff.mp ((closedPart_of_mem_comps hT).subR hh)).2
            (mem_image_Ico 0 2 (by omega) (by omega))
        have := cdeg_succ_le_of_adj_out (A := A) hTR (h.mem_r 1 le_rfl) hr1
          (mem_filter.mp (mem_sdiff.mp hwS).1).2
        omega
    unfold classBound
    rw [if_pos hlowT]
    exact cStar_le_90465

end P6

/-- **Rule P6 for `|det|`** (the permanent's `c1P6Res`): `C1P6ResD` holds. -/
theorem c1P6ResD {ι κ : Type} [DecidableEq ι] [DecidableEq κ] : C1P6ResD ι κ := by
  intro A R C h01 hC4 hconn hnm hf hnc hbal hmin hnb hncv IH hp hpT rs cs h hadj ha hb hm₁
    hrestH hK
  have hR0 : rs 0 ∈ R := h.mem_r 0 (by omega)
  have hIH₁ : IHBoundD A (R \ (Ico 0 1).image rs) (C \ (Ico 1 2).image cs)
      (bPrimeD A (R \ (Ico 0 1).image rs) (C \ (Ico 1 2).image cs)) :=
    IH.child' h01 sdiff_subset sdiff_subset hR0
      (fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 0 1 le_rfl (by omega)))
  have hIH₂ : IHBoundD A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs)
      (bPrimeD A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs)) :=
    IH.child' h01 sdiff_subset sdiff_subset hR0
      (fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 0 2 le_rfl (by omega)))
  have hB₁ := Det.p6k_B₁ hconn hncv h hb hm₁
  have hK2 : ∀ Y ∈ (comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs)).filter
      (fun Y => Y.1.card = 1 ∧ Y.2.card = 1), ∃ x y, Y = ({x}, {y}) ∧ K2Thr A R C rs cs x y :=
    fun Y hY => h.k2_comp h01 hmin (mem_filter.mp hY).1 (mem_filter.mp hY).2.1
      (mem_filter.mp hY).2.2
  haveI : Nonempty ι := ⟨rs 0⟩
  haveI : Nonempty κ := ⟨cs 0⟩
  choose! fx fy hf using hK2
  have hKc : (comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs)).filter
      (fun Y => Y.1.card = 1 ∧ Y.2.card = 1) ⊆
        comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs) := filter_subset _ _
  obtain ⟨hfx, hfy⟩ := k2_inj hKc hf
  set K := (comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs)).filter
      (fun Y => Y.1.card = 1 ∧ Y.2.card = 1) with hKdef
  have hJ : 1 ≤ K.card := by
    obtain ⟨Y, hY, h1, h2⟩ := hK
    exact card_pos.mpr ⟨Y, mem_filter.mpr ⟨hY, h1, h2⟩⟩
  have c₀ : ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)).card =
      cdeg A R (cs 0) - 1 := h.card_N₀ hadj
  have cq : ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)).card =
      rdeg A C (rs 1) - 1 := h.card_Nq hadj
  have hKr : K.image fx ⊆ (R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0) := by
    intro i hi
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨(hf Y hY).2.memx, by rw [(hf Y hY).2.exp]; norm_num⟩
  have hKq : K.image fy ⊆ (C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0) := by
    intro j hj
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨(hf Y hY).2.memy, by rw [(hf Y hY).2.eqy]; norm_num⟩
  have cKr : (K.image fx).card = K.card :=
    card_image_of_injOn (fun Y hY Y' hY' e => hfx Y hY Y' hY' e)
  have cKq : (K.image fy).card = K.card :=
    card_image_of_injOn (fun Y hY Y' hY' e => hfy Y hY Y' hY' e)
  have hJa : K.card + 1 ≤ cdeg A R (cs 0) := by have := card_le_card hKr; omega
  have hJb : K.card + 1 ≤ rdeg A C (rs 1) := by have := card_le_card hKq; omega
  have hs₀ : (((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)) \ K.image fx).card =
      cdeg A R (cs 0) - 1 - K.card := by rw [card_sdiff hKr, cKr, c₀]
  have hsq : (((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) \ K.image fy).card =
      rdeg A C (rs 1) - 1 - K.card := by rw [card_sdiff hKq, cKq, cq]
  have hacc := p6k_accounting
    (s₀ := (R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0))
    (sq := (C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0))
    (fun Y : Finset ι × Finset κ => Y.1.card = 1 ∧ Y.2.card = 1) fx fy (rdeg A C) (cdeg A R)
    (fun Y => bCompD A Y.1 Y.2) hfx hfy (fun Y hY => hKr (mem_image_of_mem _ hY))
    (fun Y hY => hKq (mem_image_of_mem _ hY)) (fun Y hY => (hf Y hY).2.dx)
    (fun Y hY => (hf Y hY).2.dy)
    (fun Y hY => by rw [(hf Y hY).1]; exact Det.bCompD_K2 (hf Y hY).2.exy)
    (fun Y _ => bCompD_nonneg)
  rw [c₀, cq] at hacc
  have hrest : ∏ Y ∈ (comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs)).filter
      (fun Y => ¬ (Y.1.card = 1 ∧ Y.2.card = 1)), bCompD A Y.1 Y.2 ≤ 1 :=
    prod_le_one (fun Y _ => bCompD_nonneg) fun Y hY =>
      hrestH Y (mem_filter.mp hY).1 (mem_filter.mp hY).2
  by_cases hE3 : (K.card = 2 ∨ K.card = 3) ∧ cdeg A R (cs 0) = K.card + 1 ∧
      rdeg A C (rs 1) = K.card + 1
  · -- `θ(3,3,3)` or `θ(3,3,3,3)`: a member
    exfalso
    refine hnm (Det.p6k_theta_whole hconn h hadj hKc hf ?_ ?_ (by omega))
    · exact card_eq_zero.mp (by rw [hs₀]; omega)
    · exact card_eq_zero.mp (by rw [hsq]; omega)
  by_cases hE1 : (K.card = 1 ∨ K.card = 2) ∧ cdeg A R (cs 0) = K.card + 2 ∧
      rdeg A C (rs 1) = K.card + 2
  · -- two leaf ends: P4\* or the rest is `M₈` or low
    obtain ⟨u, hu⟩ := card_eq_one.mp (show
      (((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)) \ K.image fx).card = 1 by
        rw [hs₀]; omega)
    obtain ⟨w, hw⟩ := card_eq_one.mp (show
      (((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) \ K.image fy).card = 1 by
        rw [hsq]; omega)
    by_cases h3 : 3 ≤ rdeg A C u ∧ 3 ≤ cdeg A R w
    · exact absurd (p6k_theta_p4D h hadj hKc hf hu hw h3.1 h3.2 (by omega)) hp
    · have hlow : rdeg A C u ≤ 2 ∨ cdeg A R w ≤ 2 := by
        by_contra hh
        push_neg at hh
        exact h3 ⟨by omega, by omega⟩
      exact Det.p6k_rule h hIH₁ hIH₂ hB₁ hacc
        (p6k_num_E hE1 (p6k_rest_ED h01 hnc hmin hncv hp h ha hb hf hu hw hlow))
  · exact Det.p6k_rule h hIH₁ hIH₂ hB₁ hacc (p6k_num ha hb hJ hJa hJb hE1 hE3 hrest)

/-- **The determinant theorem from P4\*, T1 and T2** (P6 is `c1P6ResD`). -/
theorem theoremDet_of_res₃
    (hP4 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], P4StepD ι κ)
    (hT1 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1T1ResD ι κ)
    (hT2 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1T2ResD ι κ) : TheoremDet :=
  theoremDet_of_res hP4 hT1 hT2 fun _ _ _ _ => c1P6ResD

/-- **The Bruhn–Rautenbach conjecture from P4\*, T1 and T2.** -/
theorem brConjecture_of_res₃
    (hP4 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], P4StepD ι κ)
    (hT1 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1T1ResD ι κ)
    (hT2 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1T2ResD ι κ) : BRConjecture :=
  brConjecture_of_theoremDet (theoremDet_of_res₃ hP4 hT1 hT2)

end ABW
