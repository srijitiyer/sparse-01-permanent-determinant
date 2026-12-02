import ABWDetStepThr

/-!
# Milestone 8, seventh part: the thread step `C1ThrStepD` from P4\*, T1, T2 and P6

**The skeleton of the 2-connected thread step** (`c1ThrStepD_of_res`). With P4\* applied first
(the hypothesis `P4StepD`), a thread with distinct ends in a graph of the step closes as follows.

*Odd threads* (`step_oddD`; both children are connected, `OddThreadIn.conn₁/₂`):
* `L = 1`: a member child is an rc frame (`OddThreadIn.frame₁D/₂D`); otherwise the Table 2 rows
  (`Det.thread_odd_rule_row`, `Det.thread_one_rule_33`), or T1: with no member component in the
  inner grandchildren the certificate `Det.t1_rule` (`step_t1_cleanD`), else the hypothesis
  `C1T1ResD`.
* `L = 3`: a member child with its end of degree `≤ 4` is a path frame; otherwise a member child
  has its end of degree `≥ 5` and the margins `Det.thread_odd_rule_exc₁` (one member child,
  `≤ 0.94197`) and `Det.thread_odd_rule_exc₂` (two, `≤ 0.95416`) close; no member child: rows.
* `L ≥ 5`: `Det.thread_odd_rule_exc'`.

*Even threads* (`step_evenD`; `X₁ = H - P` is connected):
* `X₁` a member: frames for `L = 2, 4`, the margin `Det.thread_even_rule_multi` for `L ≥ 6`.
* `L ≥ 4`: `Det.thread_even_rule_multi`.
* `L = 2` (the ends are not adjacent: no containment):
  * `X₂` a connected member: the path frames (`deg p₀, deg q ≤ 4`), else the margins
    `Det.thread_even_rule_thick_low/high` with `k = 1`;
  * `X₂` disconnected with a `K₂` component: the hypothesis `C1P6ResD` (rule P6);
  * a component with `b > 1`: by `memberPart_two_endsD` it is thick (`C₆` or `θ(3,3,3)` with
    `≥ 4` attachment edges; two or three are P4\*), and the thick margins close
    (`EvenThreadIn.attach_count`; with four edges an unattached vertex of degree 2 makes
    `b(X₁) = c*`);
  * all components `b ≤ 1`: `Det.thread_even_rule_split` (an end `≥ 4`), or ends `(3,3)`, where
    the member component has two attachment edges and is `M₈` (`Det.thread_even_rule_M8`; `K₂`
    is P6 and the admitted members are P4\*);
  * no member component: the rows, or T2: with no member component in the inner grandchildren
    `Det.t2_rule` (`step_t2_cleanD`), else the hypothesis `C1T2ResD`.

**The hypotheses** are `P4StepD` (rule P4\*), `C1T1ResD` and `C1T2ResD` (T1 and T2 with a member
component in an inner grandchild) and `C1P6ResD` (P6). `theoremDet_of_res`, `brConjecture_of_res`:
the determinant theorem and the conjecture from them. All four are proved in later modules:
`c1P6ResD` (`ABWDetStepP6`), `c1T2ResD` (`ABWDetStepT2`, with the frames `c1T2FrameD` of
`ABWDetStepT2F`), `p4StepD` (`ABWDetStepP4`) and `c1T1ResD` (`ABWDetStepT1`); `ABWDetFinal` states
`theoremDet` and `brConjecture` with no hypotheses.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

/-! ### T1 and T2 without member grandchildren -/

section T12Clean

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ}

/-- The bound of a T1 inner grandchild `H - x - w - c₁ - c₂` without member components, for
`|det|` (as `grand_le_cb`). -/
theorem grand_le_cbD {x w : ι} {c₁ c₂ : κ} (hw : w ∈ R) (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (hnm : ∀ Y ∈ comps A ((R.erase x).erase w) ((C.erase c₁).erase c₂),
      ¬ IsMemberPartD A Y.1 Y.2)
    (l : List ι) (hl : ∀ a ∈ l, a ∈ (R.erase x).erase w ∧ (A a c₁ ≠ 0 ∨ A a c₂ ≠ 0)) :
    bPrimeD A ((R.erase x).erase w) ((C.erase c₁).erase c₂) ≤
      cb (l.map (rdeg A C) ++
        degList (((C.erase c₁).erase c₂).filter (fun j => A w j ≠ 0)) (cdeg A R)) := by
  have hGR : (R.erase x).erase w ⊆ R := (erase_subset _ _).trans (erase_subset _ _)
  have hGC : (C.erase c₁).erase c₂ ⊆ C := (erase_subset _ _).trans (erase_subset _ _)
  refine Det.bPrimeD_le_cb_of_noMember hnm _ ?_
  rintro ⟨d, hd, hd3⟩
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
    obtain ⟨haG, hadj⟩ := hl a ha
    refine Or.inl ⟨a, haG, ?_⟩
    rcases hadj with hA | hA
    · have := rdeg_succ_le_of_adj_out (A := A) (i := a) hGC hc₁
        (fun hh => not_mem_erase _ _ (mem_of_mem_erase hh)) hA
      omega
    · have := rdeg_succ_le_of_adj_out (A := A) (i := a) hGC hc₂ (not_mem_erase _ _) hA
      omega
  · obtain ⟨j, hj, rfl⟩ := mem_degList.mp hd
    obtain ⟨hjG, hjA⟩ := mem_filter.mp hj
    refine Or.inr ⟨j, hjG, ?_⟩
    have := cdeg_succ_le_of_adj_out (A := A) (j := j) hGR hw (not_mem_erase _ _) hjA
    omega

/-- **T1 in the induction for `|det|`** (`Det.t1_rule`, `≤ 0.95986 c*`): `L = 1`, ends of degree
3, at least three of the four outer neighbours of degree `≥ 4`; the children and the four inner
grandchildren have no member components. The `w`'s are not adjacent to `p₀` and the `u`'s not to
`q` by no containment (`N(x) = {p₀, q}`). -/
theorem step_t1_cleanD (h01 : ZeroOneOn A R C) (hnc : NoContain A R C)
    (IH : IHBelowD ι κ (gsize A R C)) (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v)
    (h : OddThreadIn A R C rs cs 0) (ha : cdeg A R (cs 0) = 3) (hb : cdeg A R (cs 1) = 3)
    (hhigh : 2 < (degList ((R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
      degList ((R.erase (rs 0)).filter (fun i => A i (cs 1) ≠ 0)) (rdeg A C)).countP
        (fun d => 3 < d))
    (hnm₁ : ∀ Y ∈ comps A (R.erase (rs 0)) (C.erase (cs 0)), ¬ IsMemberPartD A Y.1 Y.2)
    (hnm₂ : ∀ Y ∈ comps A (R.erase (rs 0)) (C.erase (cs 1)), ¬ IsMemberPartD A Y.1 Y.2)
    (hnmG₁ : ∀ w ∈ (R.erase (rs 0)).filter (fun i => A i (cs 1) ≠ 0),
      ∀ Y ∈ comps A ((R.erase (rs 0)).erase w) ((C.erase (cs 0)).erase (cs 1)),
        ¬ IsMemberPartD A Y.1 Y.2)
    (hnmG₂ : ∀ u ∈ (R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0),
      ∀ Y ∈ comps A ((R.erase (rs 0)).erase u) ((C.erase (cs 1)).erase (cs 0)),
        ¬ IsMemberPartD A Y.1 Y.2) :
    IHBoundD A R C cStar := by
  have hx : rs 0 ∈ R := h.mem_r 0 le_rfl
  have hp : cs 0 ∈ C := h.mem_c 0 (by omega)
  have hq : cs 1 ∈ C := h.mem_c 1 le_rfl
  have hpq : cs 0 ≠ cs 1 := fun e => by have := h.inj_c 0 (by omega) 1 le_rfl e; omega
  have hxp : A (rs 0) (cs 0) ≠ 0 := by rw [h.e1 0 le_rfl]; norm_num
  have hxq : A (rs 0) (cs 1) ≠ 0 := by rw [h.e2 0 le_rfl]; norm_num
  have hdx : rdeg A C (rs 0) ≤ 2 := (h.rdeg_r le_rfl).le
  have e0 : R \ (Ico 0 1).image rs = R.erase (rs 0) := sdiff_image_Ico_succ R rs 0
  have hc₀ : ((R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0)).card = 2 := by
    have := h.card_N₀; rw [ha] at this; rw [← e0]; exact this
  have hcq : ((R.erase (rs 0)).filter (fun i => A i (cs 1) ≠ 0)).card = 2 := by
    have := h.card_Nq; rw [hb] at this; rw [← e0]; exact this
  obtain ⟨u₀, u₁, hu, hN₀⟩ := card_eq_two.mp hc₀
  obtain ⟨w₀, w₁, hw, hNq⟩ := card_eq_two.mp hcq
  have memN₀ : ∀ u ∈ ({u₀, u₁} : Finset ι), u ∈ R.erase (rs 0) ∧ A u (cs 0) ≠ 0 := by
    intro u hu'; rw [← hN₀] at hu'; exact mem_filter.mp hu'
  have memNq : ∀ w ∈ ({w₀, w₁} : Finset ι), w ∈ R.erase (rs 0) ∧ A w (cs 1) ≠ 0 := by
    intro w hw'; rw [← hNq] at hw'; exact mem_filter.mp hw'
  have one : ∀ i ∈ R, ∀ j ∈ C, A i j ≠ 0 → A i j = 1 := fun i hi j hj hA => by
    have := h01 i hi j hj; omega
  have mu₀ : u₀ ∈ ({u₀, u₁} : Finset ι) := by simp
  have mu₁ : u₁ ∈ ({u₀, u₁} : Finset ι) := by simp
  have mw₀ : w₀ ∈ ({w₀, w₁} : Finset ι) := by simp
  have mw₁ : w₁ ∈ ({w₀, w₁} : Finset ι) := by simp
  have hR : ∀ i ∈ R.erase (rs 0), i ∈ R := fun i hi => mem_of_mem_erase hi
  -- the `w`'s are not adjacent to `p₀`, the `u`'s not to `q` (no containment)
  have hwp : ∀ w ∈ ({w₀, w₁} : Finset ι), A w (cs 0) = 0 := fun w hw' =>
    NoContain.zero_of_two h01 hnc hx (hR w (memNq w hw').1)
      (Ne.symm (ne_of_mem_erase (memNq w hw').1)) hq hp hpq hxq (memNq w hw').2 hxp hdx
  have huq : ∀ u ∈ ({u₀, u₁} : Finset ι), A u (cs 1) = 0 := fun u hu' =>
    NoContain.zero_of_two h01 hnc hx (hR u (memN₀ u hu').1)
      (Ne.symm (ne_of_mem_erase (memN₀ u hu').1)) hp hq hpq.symm hxp (memN₀ u hu').2 hxq hdx
  have hdeg2 : ∀ i ∈ R, 2 ≤ rdeg A C i := fun i hi => hmin (.inl i) (inl_mem_disjSum.mpr hi)
  have hhigh' : 3 ≤ isHigh (rdeg A C u₀) + isHigh (rdeg A C u₁) + isHigh (rdeg A C w₀) +
      isHigh (rdeg A C w₁) := by
    rw [isHigh_sum_eq_countP, List.countP_append]
    rw [hN₀, hNq, List.countP_append, countP_degList_pair hu, countP_degList_pair hw] at hhigh
    omega
  have hB₁ : bPrimeD A (R.erase (rs 0)) (C.erase (cs 0)) ≤ cStar := by
    refine Det.bPrimeD_le_cStar_of_noMember hnm₁
      (Or.inr ⟨cs 1, mem_erase.mpr ⟨hpq.symm, hq⟩, ?_⟩)
    have := cdeg_succ_le_of_adj_out (A := A) (j := cs 1) (erase_subset _ _) hx
      (not_mem_erase _ _) hxq
    omega
  have hB₂ : bPrimeD A (R.erase (rs 0)) (C.erase (cs 1)) ≤ cStar := by
    refine Det.bPrimeD_le_cStar_of_noMember hnm₂ (Or.inr ⟨cs 0, mem_erase.mpr ⟨hpq, hp⟩, ?_⟩)
    have := cdeg_succ_le_of_adj_out (A := A) (j := cs 0) (erase_subset _ _) hx
      (not_mem_erase _ _) hxp
    omega
  have hsubG : ∀ (a : ι) (b c : κ), (R.erase (rs 0)).erase a ⊆ R ∧ (C.erase b).erase c ⊆ C :=
    fun _ _ _ => ⟨(erase_subset _ _).trans (erase_subset _ _),
      (erase_subset _ _).trans (erase_subset _ _)⟩
  have hxG : ∀ a : ι, rs 0 ∉ (R.erase (rs 0)).erase a :=
    fun _ hh => not_mem_erase _ _ (mem_of_mem_erase hh)
  have hne_uw : ∀ u ∈ ({u₀, u₁} : Finset ι), ∀ w ∈ ({w₀, w₁} : Finset ι), u ≠ w :=
    fun u hu' w hw' e => by have := huq u hu'; rw [e] at this; exact (memNq w hw').2 this
  have inG : ∀ a b, a ∈ R.erase (rs 0) → a ≠ b → a ∈ (R.erase (rs 0)).erase b :=
    fun a b ha hab => mem_erase.mpr ⟨hab, ha⟩
  refine (Det.t1_rule h hu hw hN₀ hNq (one _ (hR _ (memN₀ u₀ mu₀).1) _ hp (memN₀ u₀ mu₀).2)
    (one _ (hR _ (memN₀ u₁ mu₁).1) _ hp (memN₀ u₁ mu₁).2)
    (one _ (hR _ (memNq w₀ mw₀).1) _ hq (memNq w₀ mw₀).2)
    (one _ (hR _ (memNq w₁ mw₁).1) _ hq (memNq w₁ mw₁).2) (hwp w₀ mw₀) (hwp w₁ mw₁)
    (hdeg2 _ (hR _ (memN₀ u₀ mu₀).1)) (hdeg2 _ (hR _ (memN₀ u₁ mu₁).1))
    (hdeg2 _ (hR _ (memNq w₀ mw₀).1)) (hdeg2 _ (hR _ (memNq w₁ mw₁).1)) hhigh'
    (IH.child' h01 (erase_subset _ _) (erase_subset _ _) hx (not_mem_erase _ _)) hB₁
    (IH.child' h01 (erase_subset _ _) (erase_subset _ _) hx (not_mem_erase _ _)) hB₂
    (IH.child' h01 (hsubG w₀ (cs 0) (cs 1)).1 (hsubG w₀ (cs 0) (cs 1)).2 hx (hxG w₀))
    (IH.child' h01 (hsubG w₁ (cs 0) (cs 1)).1 (hsubG w₁ (cs 0) (cs 1)).2 hx (hxG w₁))
    (IH.child' h01 (hsubG u₀ (cs 1) (cs 0)).1 (hsubG u₀ (cs 1) (cs 0)).2 hx (hxG u₀))
    (IH.child' h01 (hsubG u₁ (cs 1) (cs 0)).1 (hsubG u₁ (cs 1) (cs 0)).2 hx (hxG u₁))
    (grand_le_cbD (hR _ (memNq w₀ mw₀).1) hp hq (hnmG₁ w₀ (by rw [hNq]; exact mw₀)) [u₀, u₁, w₁]
      (by
        intro a ha'
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha'
        rcases ha' with rfl | rfl | rfl
        · exact ⟨inG _ _ (memN₀ _ mu₀).1 (hne_uw _ mu₀ _ mw₀), Or.inl (memN₀ _ mu₀).2⟩
        · exact ⟨inG _ _ (memN₀ _ mu₁).1 (hne_uw _ mu₁ _ mw₀), Or.inl (memN₀ _ mu₁).2⟩
        · exact ⟨inG _ _ (memNq _ mw₁).1 (Ne.symm hw), Or.inr (memNq _ mw₁).2⟩))
    (grand_le_cbD (hR _ (memNq w₁ mw₁).1) hp hq (hnmG₁ w₁ (by rw [hNq]; exact mw₁)) [u₀, u₁, w₀]
      (by
        intro a ha'
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha'
        rcases ha' with rfl | rfl | rfl
        · exact ⟨inG _ _ (memN₀ _ mu₀).1 (hne_uw _ mu₀ _ mw₁), Or.inl (memN₀ _ mu₀).2⟩
        · exact ⟨inG _ _ (memN₀ _ mu₁).1 (hne_uw _ mu₁ _ mw₁), Or.inl (memN₀ _ mu₁).2⟩
        · exact ⟨inG _ _ (memNq _ mw₀).1 hw, Or.inr (memNq _ mw₀).2⟩))
    (grand_le_cbD (hR _ (memN₀ u₀ mu₀).1) hq hp (hnmG₂ u₀ (by rw [hN₀]; exact mu₀)) [w₀, w₁, u₁]
      (by
        intro a ha'
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha'
        rcases ha' with rfl | rfl | rfl
        · exact ⟨inG _ _ (memNq _ mw₀).1 (Ne.symm (hne_uw _ mu₀ _ mw₀)), Or.inl (memNq _ mw₀).2⟩
        · exact ⟨inG _ _ (memNq _ mw₁).1 (Ne.symm (hne_uw _ mu₀ _ mw₁)), Or.inl (memNq _ mw₁).2⟩
        · exact ⟨inG _ _ (memN₀ _ mu₁).1 (Ne.symm hu), Or.inr (memN₀ _ mu₁).2⟩))
    (grand_le_cbD (hR _ (memN₀ u₁ mu₁).1) hq hp (hnmG₂ u₁ (by rw [hN₀]; exact mu₁)) [w₀, w₁, u₀]
      (by
        intro a ha'
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha'
        rcases ha' with rfl | rfl | rfl
        · exact ⟨inG _ _ (memNq _ mw₀).1 (Ne.symm (hne_uw _ mu₁ _ mw₀)), Or.inl (memNq _ mw₀).2⟩
        · exact ⟨inG _ _ (memNq _ mw₁).1 (Ne.symm (hne_uw _ mu₁ _ mw₁)), Or.inl (memNq _ mw₁).2⟩
        · exact ⟨inG _ _ (memN₀ _ mu₀).1 hu, Or.inr (memN₀ _ mu₀).2⟩))).mono ?_
  have := cStar_pos
  nlinarith

/-- **T2 in the induction for `|det|`** (`Det.t2_rule`, `≤ 0.90595 c*`): `L = 2`, ends of degree
3 not adjacent, all four outer neighbours of degree `≥ 4`; the children `H - P`, `H - P - p₀ - q`
and the two inner grandchildren `H - P - p₀ - u` have no member components. -/
theorem step_t2_cleanD (h01 : ZeroOneOn A R C) (IH : IHBelowD ι κ (gsize A R C))
    (h : EvenThreadIn A R C rs cs 1)
    (hadj : A (rs 1) (cs 0) = 0) (ha : cdeg A R (cs 0) = 3) (hb : rdeg A C (rs 1) = 3)
    (hhigh : ∀ d ∈ degList ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0))
        (rdeg A C) ++
      degList ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) (cdeg A R), 4 ≤ d)
    (hnm₁ : ∀ Y ∈ comps A (R.erase (rs 0)) (C.erase (cs 1)), ¬ IsMemberPartD A Y.1 Y.2)
    (hnm₂ : ∀ Y ∈ comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs),
      ¬ IsMemberPartD A Y.1 Y.2)
    (hnmG : ∀ u ∈ (R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0),
      ∀ Y ∈ comps A ((R.erase (rs 0)).erase u) ((C.erase (cs 1)).erase (cs 0)),
        ¬ IsMemberPartD A Y.1 Y.2) :
    IHBoundD A R C cStar := by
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
  have hX₁R : R.erase (rs 0) ⊆ R := erase_subset _ _
  have hX₁C : C.erase (cs 1) ⊆ C := erase_subset _ _
  have hIH₁ := IH.child' h01 hX₁R hX₁C hR0 (not_mem_erase _ _)
  have hB₁ : bPrimeD A (R.erase (rs 0)) (C.erase (cs 1)) ≤ cStar := by
    refine Det.bPrimeD_le_cStar_of_noMember hnm₁
      (Or.inr ⟨cs 0, mem_erase.mpr ⟨hc01, hC0⟩, ?_⟩)
    have := cdeg_succ_le_of_adj_out (A := A) (j := cs 0) hX₁R hR0 (not_mem_erase _ _)
      (by rw [h.e1 0 (by omega)]; norm_num)
    omega
  have hX₂R : R \ (Ico 0 2).image rs ⊆ R := sdiff_subset
  have hX₂C : C \ (Ico 0 2).image cs ⊆ C := sdiff_subset
  have hIH₂ := IH.child' h01 hX₂R hX₂C hR0 (fun hh => (mem_sdiff.mp hh).2 hr0img)
  have hB₂ : bPrimeD A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs) ≤
      cb [rdeg A C u₀, rdeg A C u₁, cdeg A R w₀, cdeg A R w₁] := by
    rw [cb_eq_one_of]
    · exact Det.bPrimeD_le_one_of_noMember hnm₂
    · intro d hd
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact hdeg₀ u₀ mu₀
      · exact hdeg₀ u₁ mu₁
      · exact hdegq w₀ (by simp)
      · exact hdegq w₁ (by simp)
  have hG : ∀ u ∈ ({u₀, u₁} : Finset ι),
      IHBoundD A ((R.erase (rs 0)).erase u) ((C.erase (cs 1)).erase (cs 0))
        (bPrimeD A ((R.erase (rs 0)).erase u) ((C.erase (cs 1)).erase (cs 0))) ∧
      bPrimeD A ((R.erase (rs 0)).erase u) ((C.erase (cs 1)).erase (cs 0)) ≤ cStar := by
    intro u hu'
    obtain ⟨huX, _⟩ := hmemN₀ u hu'
    have hGR : (R.erase (rs 0)).erase u ⊆ R := (erase_subset _ _).trans hX₁R
    have hGC : (C.erase (cs 1)).erase (cs 0) ⊆ C := (erase_subset _ _).trans hX₁C
    refine ⟨IH.child' h01 hGR hGC hR0 (fun hh => not_mem_erase _ _ (mem_of_mem_erase hh)), ?_⟩
    refine Det.bPrimeD_le_cStar_of_noMember (hnmG u (by rw [hN₀]; exact hu'))
      (Or.inl ⟨rs 1, ?_, ?_⟩)
    · exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp huX).2 (e ▸ hr1img), mem_erase.mpr ⟨hr10, hR1⟩⟩
    · have := rdeg_succ_le_of_adj_out (A := A) (i := rs 1) hGC hC1
        (fun hh => not_mem_erase _ _ (mem_of_mem_erase hh)) (by rw [h.e1 1 le_rfl]; norm_num)
      omega
  refine (Det.t2_rule h hadj hu hw hN₀ hNq (hmemN₀ u₀ mu₀).2 (hmemN₀ u₁ mu₁).2 (hdeg₀ u₀ mu₀)
    (hdeg₀ u₁ mu₁) (hdegq w₀ (by simp)) (hdegq w₁ (by simp)) hIH₁ hB₁ hIH₂ hB₂
    (hG u₀ mu₀).1 (hG u₁ mu₁).1 ((hG u₀ mu₀).2.trans (cStar_le_cb _))
    ((hG u₁ mu₁).2.trans (cStar_le_cb _))).mono ?_
  have := cStar_pos
  nlinarith

end T12Clean

/-! ### The named hypotheses -/

/-- **Rule P4\* for `|det|`** (proved: `p4StepD`, `ABWDetStepP4`): a graph of the 2-connected
thread step with a P4\* configuration, in either orientation, satisfies `|det H| ≤ c* Ψ(H)`. -/
def P4StepD (ι κ : Type) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → ¬ C4FreeOn A R C →
    IsConn A R C → ¬ IsMemberPartD A R C → ¬ IsFormerMemberPart A R C → NoContain A R C →
    R.card = C.card → (∀ v ∈ vset R C, 2 ≤ vdeg A R C v) → ¬ HasBridge A R C →
    ¬ HasCutVertex A R C → IHBelowD ι κ (gsize A R C) →
    (HasP4D A R C ∨ HasP4D (fun j i => A i j) C R) → IHBoundD A R C cStar

/-- **The T1 residual for `|det|`** (proved: `c1T1ResD`, `ABWDetStepT1`): the T1 configuration of
an odd thread `p₀ - x - q` (`x = rs 0`, ends of degree 3, at least three of the four outer
neighbours of degree `≥ 4`) in a graph of the 2-connected thread step without P4\* configurations,
whose children are not member parts and an inner grandchild `H - x - p₀ - q - w` (`w` an outer
neighbour of `q`) of which has a member component. (The grandchildren at `p₀` are the same case
for the reversed thread.) -/
def C1T1ResD (ι κ : Type) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → ¬ C4FreeOn A R C →
    IsConn A R C → ¬ IsMemberPartD A R C → ¬ IsFormerMemberPart A R C → NoContain A R C →
    R.card = C.card → (∀ v ∈ vset R C, 2 ≤ vdeg A R C v) → ¬ HasBridge A R C →
    ¬ HasCutVertex A R C → IHBelowD ι κ (gsize A R C) → ¬ HasP4D A R C →
    ¬ HasP4D (fun j i => A i j) C R →
    ∀ (rs : ℕ → ι) (cs : ℕ → κ), OddThreadIn A R C rs cs 0 →
    cdeg A R (cs 0) = 3 → cdeg A R (cs 1) = 3 →
    2 < (degList ((R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
      degList ((R.erase (rs 0)).filter (fun i => A i (cs 1) ≠ 0)) (rdeg A C)).countP
        (fun d => 3 < d) →
    ¬ IsMemberPartD A (R.erase (rs 0)) (C.erase (cs 0)) →
    ¬ IsMemberPartD A (R.erase (rs 0)) (C.erase (cs 1)) →
    (∃ w ∈ (R.erase (rs 0)).filter (fun i => A i (cs 1) ≠ 0),
      ∃ Y ∈ comps A ((R.erase (rs 0)).erase w) ((C.erase (cs 0)).erase (cs 1)),
        IsMemberPartD A Y.1 Y.2) →
    IHBoundD A R C cStar

/-- **The T2 residual for `|det|`** (proved: `c1T2ResD`, `ABWDetStepT2`): the T2 configuration of
an even thread `p₀ - x₁ - y - q` (`L = 2`, ends of degree 3, not adjacent, all four outer
neighbours of degree `≥ 4`) in a graph of the 2-connected thread step without P4\* configurations;
the children have no member components, and an inner grandchild `H - P - p₀ - u` (`u` an outer
neighbour of `p₀`) has one. -/
def C1T2ResD (ι κ : Type) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → ¬ C4FreeOn A R C →
    IsConn A R C → ¬ IsMemberPartD A R C → ¬ IsFormerMemberPart A R C → NoContain A R C →
    R.card = C.card → (∀ v ∈ vset R C, 2 ≤ vdeg A R C v) → ¬ HasBridge A R C →
    ¬ HasCutVertex A R C → IHBelowD ι κ (gsize A R C) → ¬ HasP4D A R C →
    ¬ HasP4D (fun j i => A i j) C R →
    ∀ (rs : ℕ → ι) (cs : ℕ → κ), EvenThreadIn A R C rs cs 1 → A (rs 1) (cs 0) = 0 →
    cdeg A R (cs 0) = 3 → rdeg A C (rs 1) = 3 →
    (∀ d ∈ degList ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
        degList ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) (cdeg A R),
      4 ≤ d) →
    ¬ IsMemberPartD A (R \ (Ico 0 1).image rs) (C \ (Ico 1 2).image cs) →
    (∀ Y ∈ comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs),
      ¬ IsMemberPartD A Y.1 Y.2) →
    (∃ u ∈ (R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0),
      ∃ Y ∈ comps A ((R.erase (rs 0)).erase u) ((C.erase (cs 1)).erase (cs 0)),
        IsMemberPartD A Y.1 Y.2) →
    IHBoundD A R C cStar

/-- **The P6 residual for `|det|`** (proved: `c1P6ResD`, `ABWDetStepP6`): an even thread of length
2 (ends of degree `≥ 3`, not adjacent) in a graph of the 2-connected thread step without P4\*
configurations, whose child `H - P` is not a member part, and whose child `H - P - p₀ - q` has a
`K₂` component (a second thread of length 2 between `p₀` and `q`) while every other component has
`b ≤ 1` (a thick component closes by the thick margins first). This is the permanent's `C1P6Res`
setting, where `p6k_rest_le` gave the last condition. -/
def C1P6ResD (ι κ : Type) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → ¬ C4FreeOn A R C →
    IsConn A R C → ¬ IsMemberPartD A R C → ¬ IsFormerMemberPart A R C → NoContain A R C →
    R.card = C.card → (∀ v ∈ vset R C, 2 ≤ vdeg A R C v) → ¬ HasBridge A R C →
    ¬ HasCutVertex A R C → IHBelowD ι κ (gsize A R C) → ¬ HasP4D A R C →
    ¬ HasP4D (fun j i => A i j) C R →
    ∀ (rs : ℕ → ι) (cs : ℕ → κ), EvenThreadIn A R C rs cs 1 → A (rs 1) (cs 0) = 0 →
    3 ≤ cdeg A R (cs 0) → 3 ≤ rdeg A C (rs 1) →
    ¬ IsMemberPartD A (R \ (Ico 0 1).image rs) (C \ (Ico 1 2).image cs) →
    (∀ Y ∈ comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs),
      ¬ (Y.1.card = 1 ∧ Y.2.card = 1) → bCompD A Y.1 Y.2 ≤ 1) →
    (∃ Y ∈ comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs),
      Y.1.card = 1 ∧ Y.2.card = 1) →
    IHBoundD A R C cStar

/-! ### The skeleton -/

section Skeleton

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ} {m : ℕ}

/-- A connected non-member has no member component. -/
theorem noMember_of_conn {XR : Finset ι} {XC : Finset κ} (hc : IsConn A XR XC)
    (hm : ¬ IsMemberPartD A XR XC) : ∀ Y ∈ comps A XR XC, ¬ IsMemberPartD A Y.1 Y.2 := by
  intro Y hY
  rw [comps_of_isConn hc, mem_singleton] at hY
  subst hY; exact hm

/-- **The member components of `X₂ = H - P - p₀ - q`, for `|det|`** (the determinant version of
`comp₂_member`): `K₂`; four or more attachment edges and `b ≤ 1`; `M₈` with a low attached vertex;
or thick (`ThickPart`). -/
theorem EvenThreadIn.comp₂_memberD (h01 : ZeroOneOn A R C) (hnc : NoContain A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (hncv : ¬ HasCutVertex A R C)
    (hnp : ¬ HasP4D A R C) (h : EvenThreadIn A R C rs cs m)
    (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m)) {Y : Finset ι × Finset κ}
    (hY : Y ∈ comps A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs))
    (hm : IsMemberPartD A Y.1 Y.2) :
    (Y.1.card = 1 ∧ Y.2.card = 1) ∨
      (4 ≤ (Y.1.filter fun i => A i (cs 0) ≠ 0).card + (Y.2.filter fun j => A (rs m) j ≠ 0).card ∧
        bCompD A Y.1 Y.2 ≤ 1) ∨
      (bCompD A Y.1 Y.2 ≤ 0.90465 ∧
        ((∃ i ∈ Y.1, A i (cs 0) ≠ 0 ∧ rdeg A C i ≤ 3) ∨
          (∃ j ∈ Y.2, A (rs m) j ≠ 0 ∧ cdeg A R j ≤ 3))) ∨
      (4 ≤ (Y.1.filter fun i => A i (cs 0) ≠ 0).card + (Y.2.filter fun j => A (rs m) j ≠ 0).card ∧
        ThickPart A R C Y.1 Y.2 (cs 0) (rs m)) := by
  have hpart := closedPart_of_mem_comps hY
  obtain ⟨hR', hC'⟩ := h.closed_attach hpart
  have hYR : Y.1 ⊆ R := fun i hi => (mem_sdiff.mp (hpart.subR hi)).1
  have hYC : Y.2 ⊆ C := fun j hj => (mem_sdiff.mp (hpart.subC hj)).1
  have hp₀Y : cs 0 ∉ Y.2 := fun hh =>
    (mem_sdiff.mp (hpart.subC hh)).2 (mem_image_Ico 0 (m + 1) le_rfl (by omega))
  have hqY : rs m ∉ Y.1 := fun hh =>
    (mem_sdiff.mp (hpart.subR hh)).2 (mem_image_Ico 0 (m + 1) (by omega) (by omega))
  obtain ⟨⟨u, hu, huA⟩, ⟨w, hw, hwA⟩⟩ := h.comp₂_attach hncv hY
  exact memberPart_two_endsD h01 hnc hmin hnp hYR hYC hm (h.mem_c 0 (by omega))
    (h.mem_r m le_rfl) hp₀Y hqY hR' hC' ha hb (card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, huA⟩⟩)
    (card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, hwA⟩⟩)

/-- **Odd threads in the 2-connected thread step**, given the T1 residual. -/
theorem step_oddD (hT1 : C1T1ResD ι κ) (h01 : ZeroOneOn A R C) (hC4 : ¬ C4FreeOn A R C)
    (hconn : IsConn A R C) (hnm : ¬ IsMemberPartD A R C) (hf : ¬ IsFormerMemberPart A R C)
    (hnc : NoContain A R C) (hbal : R.card = C.card) (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v)
    (hbr : ¬ HasBridge A R C) (hcv : ¬ HasCutVertex A R C) (IH : IHBelowD ι κ (gsize A R C))
    (hp : ¬ HasP4D A R C) (hpT : ¬ HasP4D (fun j i => A i j) C R)
    (h : OddThreadIn A R C rs cs m) (ha : 3 ≤ cdeg A R (cs 0))
    (hb : 3 ≤ cdeg A R (cs (m + 1))) : IHBoundD A R C cStar := by
  have hc₁ := h.conn₁ hcv
  have hc₂ := h.conn₂ hcv
  set XR := R \ (Ico 0 (m + 1)).image rs with hXR
  have hXRs : XR ⊆ R := sdiff_subset
  have hC₁ : C \ (Ico 0 (m + 1)).image cs ⊆ C := sdiff_subset
  have hC₂ : C \ (Ico 1 (m + 2)).image cs ⊆ C := sdiff_subset
  have hR0 : rs 0 ∈ R := h.mem_r 0 (by omega)
  have hr0 : rs 0 ∉ XR :=
    fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 0 (m + 1) le_rfl (by omega))
  have hrm : rs m ∉ XR :=
    fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 0 (m + 1) (by omega) (by omega))
  have hIH₁ := IH.child' h01 hXRs hC₁ hR0 hr0
  have hIH₂ := IH.child' h01 hXRs hC₂ hR0 hr0
  have hE₁ : bPrimeD A XR (C \ (Ico 0 (m + 1)).image cs) ≤ hE := by
    rw [bPrimeD_of_isConn hc₁]; exact bCompD_le_hE (h01.mono hXRs hC₁)
  have hE₂ : bPrimeD A XR (C \ (Ico 1 (m + 2)).image cs) ≤ hE := by
    rw [bPrimeD_of_isConn hc₂]; exact bCompD_le_hE (h01.mono hXRs hC₂)
  have hq₁ : cs (m + 1) ∈ C \ (Ico 0 (m + 1)).image cs :=
    mem_sdiff.mpr ⟨h.mem_c (m + 1) le_rfl, not_mem_image_Ico fun x _ hx e => by
      have := h.inj_c x (by omega) (m + 1) le_rfl e; omega⟩
  have hp₂ : cs 0 ∈ C \ (Ico 1 (m + 2)).image cs :=
    mem_sdiff.mpr ⟨h.mem_c 0 (by omega), not_mem_image_Ico fun x hx _ e => by
      have := h.inj_c x (by omega) 0 (by omega) e; omega⟩
  have hp₀del : cs 0 ∉ C \ (Ico 0 (m + 1)).image cs :=
    fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 0 (m + 1) le_rfl (by omega))
  have hqdel : cs (m + 1) ∉ C \ (Ico 1 (m + 2)).image cs :=
    fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 1 (m + 2) (by omega) (by omega))
  have hB₁ : ¬ IsMemberPartD A XR (C \ (Ico 0 (m + 1)).image cs) →
      bPrimeD A XR (C \ (Ico 0 (m + 1)).image cs) ≤ cb (cdeg A R (cs (m + 1)) ::
        degList (XR.filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C)) := by
    intro hm₁
    refine Det.bPrimeD_le_cb_of_noMember (noMember_of_conn hc₁ hm₁) _ ?_
    rintro ⟨d, hd, hd3⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · refine Or.inr ⟨cs (m + 1), hq₁, ?_⟩
      have := cdeg_succ_le_of_adj_out (A := A) (j := cs (m + 1)) hXRs (h.mem_r m le_rfl) hrm
        (by rw [h.e2 m le_rfl]; norm_num)
      omega
    · obtain ⟨i, hi, rfl⟩ := mem_degList.mp hd
      obtain ⟨hiX, hiA⟩ := mem_filter.mp hi
      refine Or.inl ⟨i, hiX, ?_⟩
      have := rdeg_succ_le_of_adj_out (A := A) hC₁ (h.mem_c 0 (by omega)) hp₀del hiA
      omega
  have hB₂ : ¬ IsMemberPartD A XR (C \ (Ico 1 (m + 2)).image cs) →
      bPrimeD A XR (C \ (Ico 1 (m + 2)).image cs) ≤ cb (cdeg A R (cs 0) ::
        degList (XR.filter (fun i => A i (cs (m + 1)) ≠ 0)) (rdeg A C)) := by
    intro hm₂
    refine Det.bPrimeD_le_cb_of_noMember (noMember_of_conn hc₂ hm₂) _ ?_
    rintro ⟨d, hd, hd3⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · refine Or.inr ⟨cs 0, hp₂, ?_⟩
      have := cdeg_succ_le_of_adj_out (A := A) (j := cs 0) hXRs hR0 hr0
        (by rw [h.e1 0 (by omega)]; norm_num)
      omega
    · obtain ⟨i, hi, rfl⟩ := mem_degList.mp hd
      obtain ⟨hiX, hiA⟩ := mem_filter.mp hi
      refine Or.inl ⟨i, hiX, ?_⟩
      have := rdeg_succ_le_of_adj_out (A := A) hC₂ (h.mem_c (m + 1) le_rfl) hqdel hiA
      omega
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  swap
  · exact Det.thread_odd_rule_exc' h hm2 ha hb hIH₁ hIH₂ hE₁ hE₂
  -- `L ≤ 3`: a member child whose end has degree `≤ 4` (any degree for `L = 1`) is a frame
  by_cases hf₁ : IsMemberPartD A XR (C \ (Ico 0 (m + 1)).image cs) ∧
      (m = 1 → cdeg A R (cs 0) ≤ 4)
  · rcases h.frame₁D h01 hnc (by omega) ha hf₁.2 hf₁.1 with h' | h'
    · exact h'
    · exact absurd h' hnm
  by_cases hf₂ : IsMemberPartD A XR (C \ (Ico 1 (m + 2)).image cs) ∧
      (m = 1 → cdeg A R (cs (m + 1)) ≤ 4)
  · rcases h.frame₂D h01 hnc (by omega) hb hf₂.2 hf₂.1 with h' | h'
    · exact h'
    · exact absurd h' hnm
  by_cases hm₁ : IsMemberPartD A XR (C \ (Ico 0 (m + 1)).image cs)
  · -- `L = 3`, `deg p₀ ≥ 5`: the margins with one or two children at `hE`
    have hm1 : m = 1 := by
      by_contra hne; exact hf₁ ⟨hm₁, fun h1 => absurd h1 hne⟩
    have ha5 : 4 < cdeg A R (cs 0) := by
      by_contra hle; exact hf₁ ⟨hm₁, fun _ => by omega⟩
    by_cases hm₂ : IsMemberPartD A XR (C \ (Ico 1 (m + 2)).image cs)
    · exact Det.thread_odd_rule_exc₂ h (by omega) ha hb (Or.inl (by omega)) hIH₁ hIH₂ hE₁ hE₂
    · exact Det.thread_odd_rule_exc₁ h (by omega) ha hb hIH₁ hIH₂ (Or.inl ⟨hE₁, hB₂ hm₂⟩)
  by_cases hm₂ : IsMemberPartD A XR (C \ (Ico 1 (m + 2)).image cs)
  · have hm1 : m = 1 := by
      by_contra hne; exact hf₂ ⟨hm₂, fun h1 => absurd h1 hne⟩
    exact Det.thread_odd_rule_exc₁ h (by omega) ha hb hIH₁ hIH₂ (Or.inr ⟨hB₁ hm₁, hE₂⟩)
  -- no member child: the rows, or T1
  by_cases hrow : 1 ≤ m ∨ 4 ≤ cdeg A R (cs 0) ∨ 4 ≤ cdeg A R (cs (m + 1))
  · exact Det.thread_odd_rule_row h ha hb hrow hIH₁ hIH₂ (hB₁ hm₁) (hB₂ hm₂)
  push_neg at hrow
  obtain ⟨hm0, h4a, h4b⟩ := hrow
  obtain rfl : m = 0 := by omega
  have ha3 : cdeg A R (cs 0) = 3 := by omega
  have hb3 : cdeg A R (cs 1) = 3 := by
    have h1 : cdeg A R (cs 1) < 4 := h4b
    have h2 : 3 ≤ cdeg A R (cs 1) := hb
    omega
  by_cases hhigh : (degList (XR.filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
      degList (XR.filter (fun i => A i (cs (0 + 1)) ≠ 0)) (rdeg A C)).countP
        (fun d => 3 < d) ≤ 2
  · exact Det.thread_one_rule_33 h ha3 hb3 hhigh hIH₁ hIH₂ (hB₁ hm₁) (hB₂ hm₂)
  push_neg at hhigh
  have e0 : R \ (Ico 0 (0 + 1)).image rs = R.erase (rs 0) := sdiff_image_Ico_succ R rs 0
  have e1 : C \ (Ico 0 (0 + 1)).image cs = C.erase (cs 0) := sdiff_image_Ico_succ C cs 0
  have e2 : C \ (Ico 1 (0 + 2)).image cs = C.erase (cs 1) := sdiff_image_Ico_succ C cs 1
  have hhigh' : 2 < (degList ((R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
      degList ((R.erase (rs 0)).filter (fun i => A i (cs 1) ≠ 0)) (rdeg A C)).countP
        (fun d => 3 < d) := by
    rw [← e0]; exact hhigh
  have hm₁' : ¬ IsMemberPartD A (R.erase (rs 0)) (C.erase (cs 0)) := by
    rw [← e0, ← e1]; exact hm₁
  have hm₂' : ¬ IsMemberPartD A (R.erase (rs 0)) (C.erase (cs 1)) := by
    rw [← e0, ← e2]; exact hm₂
  by_cases hGw : ∃ w ∈ (R.erase (rs 0)).filter (fun i => A i (cs 1) ≠ 0),
      ∃ Y ∈ comps A ((R.erase (rs 0)).erase w) ((C.erase (cs 0)).erase (cs 1)),
        IsMemberPartD A Y.1 Y.2
  · exact hT1 A R C h01 hC4 hconn hnm hf hnc hbal hmin hbr hcv IH hp hpT rs cs h ha3 hb3
      hhigh' hm₁' hm₂' hGw
  by_cases hGu : ∃ u ∈ (R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0),
      ∃ Y ∈ comps A ((R.erase (rs 0)).erase u) ((C.erase (cs 1)).erase (cs 0)),
        IsMemberPartD A Y.1 Y.2
  · -- the grandchildren at `p₀`: the reversed thread
    refine hT1 A R C h01 hC4 hconn hnm hf hnc hbal hmin hbr hcv IH hp hpT _ _ h.rev ?_ ?_ ?_ ?_
      ?_ ?_
    · simpa using hb3
    · simpa using ha3
    · simp only [Nat.sub_self, zero_add, Nat.sub_zero, Nat.add_sub_cancel] at hhigh' ⊢
      rw [List.countP_append] at hhigh' ⊢
      omega
    · simpa using hm₂'
    · simpa using hm₁'
    · simpa using hGu
  push_neg at hGw hGu
  have hc₁' : IsConn A (R.erase (rs 0)) (C.erase (cs 0)) := by rw [← e0, ← e1]; exact hc₁
  have hc₂' : IsConn A (R.erase (rs 0)) (C.erase (cs 1)) := by rw [← e0, ← e2]; exact hc₂
  exact step_t1_cleanD h01 hnc IH hmin h ha3 hb3 hhigh' (noMember_of_conn hc₁' hm₁')
    (noMember_of_conn hc₂' hm₂') hGw hGu

/-- **Even threads in the 2-connected thread step**, given the T2 and P6 residuals. -/
theorem step_evenD (hT2 : C1T2ResD ι κ) (hP6 : C1P6ResD ι κ) (h01 : ZeroOneOn A R C)
    (hC4 : ¬ C4FreeOn A R C) (hconn : IsConn A R C) (hnm : ¬ IsMemberPartD A R C)
    (hf : ¬ IsFormerMemberPart A R C) (hnc : NoContain A R C) (hbal : R.card = C.card)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (hbr : ¬ HasBridge A R C)
    (hcv : ¬ HasCutVertex A R C) (IH : IHBelowD ι κ (gsize A R C))
    (hp : ¬ HasP4D A R C) (hpT : ¬ HasP4D (fun j i => A i j) C R)
    (h : EvenThreadIn A R C rs cs m) (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m)) :
    IHBoundD A R C cStar := by
  have hm1 := h.one_le
  have hc₁ := h.conn₁ hconn hcv (by omega)
  have hR0 : rs 0 ∈ R := h.mem_r 0 (by omega)
  have hR₁ : R \ (Ico 0 m).image rs ⊆ R := sdiff_subset
  have hR₂ : R \ (Ico 0 (m + 1)).image rs ⊆ R := sdiff_subset
  have hC₁ : C \ (Ico 1 (m + 1)).image cs ⊆ C := sdiff_subset
  have hC₂ : C \ (Ico 0 (m + 1)).image cs ⊆ C := sdiff_subset
  have hr0₁ : rs 0 ∉ R \ (Ico 0 m).image rs :=
    fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 0 m le_rfl (by omega))
  have hr0₂ : rs 0 ∉ R \ (Ico 0 (m + 1)).image rs :=
    fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 0 (m + 1) le_rfl (by omega))
  have hrm₂ : rs m ∉ R \ (Ico 0 (m + 1)).image rs :=
    fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 0 (m + 1) (by omega) (by omega))
  have hIH₁ := IH.child' h01 hR₁ hC₁ hR0 hr0₁
  have hIH₂ := IH.child' h01 hR₂ hC₂ hR0 hr0₂
  have hk₂ := h.comps₂_le hconn hbr
  have hB₂pow := bPrimeD_le_pow (h01.mono hR₂ hC₂)
  by_cases hm₁ : IsMemberPartD A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs)
  · -- `X₁ = H - P` is a member
    rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | hm3
    · rcases h.frame₁_twoD h01 hnc hm₁ with h' | h'
      · exact h'
      · exact absurd h' hnm
    · rcases h.frame₁_fourD h01 hnc hm₁ with h' | h'
      · exact h'
      · exact absurd h' hnm
    · have hB₁ : bPrimeD A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) ≤ hE := by
        rw [bPrimeD_of_isConn hc₁]; exact bCompD_le_hE (h01.mono hR₁ hC₁)
      exact Det.thread_even_rule_multi h (by omega) ha hb hIH₁ hIH₂ (Or.inr ⟨hm3, hB₁⟩) hB₂pow
        hk₂
  have hnm₁ := noMember_of_conn hc₁ hm₁
  have hp₁ : cs 0 ∈ C \ (Ico 1 (m + 1)).image cs :=
    mem_sdiff.mpr ⟨h.mem_c 0 (by omega), not_mem_image_Ico fun x hx _ e => by
      have := h.inj_c x (by omega) 0 (by omega) e; omega⟩
  have hq₁ : rs m ∈ R \ (Ico 0 m).image rs :=
    mem_sdiff.mpr ⟨h.mem_r m le_rfl, not_mem_image_Ico fun x _ hx e => by
      have := h.inj_r x (by omega) m le_rfl e; omega⟩
  have hcm₁ : cs m ∉ C \ (Ico 1 (m + 1)).image cs :=
    fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 1 (m + 1) (by omega) (by omega))
  have hB₁ : bPrimeD A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) ≤
      cb [cdeg A R (cs 0), rdeg A C (rs m)] := by
    refine Det.bPrimeD_le_cb_of_noMember hnm₁ _ ?_
    rintro ⟨d, hd, hd3⟩
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · refine Or.inr ⟨cs 0, hp₁, ?_⟩
      have := cdeg_succ_le_of_adj_out (A := A) (j := cs 0) hR₁ hR0 hr0₁
        (by rw [h.e1 0 (by omega)]; norm_num)
      omega
    · refine Or.inl ⟨rs m, hq₁, ?_⟩
      have := rdeg_succ_le_of_adj_out (A := A) (i := rs m) hC₁ (h.mem_c m le_rfl) hcm₁
        (by rw [h.e1 m le_rfl]; norm_num)
      omega
  by_cases hm2 : 2 ≤ m
  · exact Det.thread_even_rule_multi h hm2 ha hb hIH₁ hIH₂ (Or.inl hB₁) hB₂pow hk₂
  obtain rfl : m = 1 := by omega
  -- `L = 2`: the ends are not adjacent (no containment)
  have hadj : A (rs 1) (cs 0) = 0 := h.not_adj_two h01 hnc
  have c₀ := h.card_N₀ hadj
  have cq := h.card_Nq hadj
  have hp₀₂ : cs 0 ∉ C \ (Ico 0 (1 + 1)).image cs :=
    fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 0 (1 + 1) le_rfl (by omega))
  by_cases hX₂ : ∃ Y ∈ comps A (R \ (Ico 0 (1 + 1)).image rs) (C \ (Ico 0 (1 + 1)).image cs),
      IsMemberPartD A Y.1 Y.2
  · by_cases hc₂ : IsConn A (R \ (Ico 0 (1 + 1)).image rs) (C \ (Ico 0 (1 + 1)).image cs)
    · -- `X₂` a connected member: frames for ends `≤ 4`, else margins with `k = 1`
      have hmX : IsMemberPartD A (R \ (Ico 0 (1 + 1)).image rs)
          (C \ (Ico 0 (1 + 1)).image cs) := by
        obtain ⟨Y, hY, hmY⟩ := hX₂
        rw [comps_of_isConn hc₂, mem_singleton] at hY
        subst hY; exact hmY
      by_cases h44 : cdeg A R (cs 0) ≤ 4 ∧ rdeg A C (rs 1) ≤ 4
      · rcases h.frame₂_twoD h01 hnc hadj ha hb h44.1 h44.2 hmX with h' | h'
        · exact h'
        · exact absurd h' hnm
      have hk1 : (comps A (R \ (Ico 0 (1 + 1)).image rs)
          (C \ (Ico 0 (1 + 1)).image cs)).card = 1 := by
        rw [comps_of_isConn hc₂, card_singleton]
      rw [hk1] at hB₂pow
      by_cases h3 : cdeg A R (cs 0) ≤ 3 ∨ rdeg A C (rs 1) ≤ 3
      · have hcb : cb [cdeg A R (cs 0), rdeg A C (rs 1)] = cStar := by
          rcases h3 with h' | h' <;> simp [cb, h']
        exact Det.thread_even_rule_thick_low h hadj ha hb hIH₁ (hB₁.trans hcb.le) hIH₂ hB₂pow
          (by omega) (by omega)
      · exact Det.thread_even_rule_thick_high h hadj ha hb hIH₁ hB₁ hIH₂ hB₂pow (by omega)
          (by omega)
    -- `X₂` disconnected
    obtain ⟨Y₀, hY₀, hmY₀⟩ := hX₂
    have hk2 := two_le_card_comps hY₀ hc₂
    by_cases hbig : ∃ Z ∈ comps A (R \ (Ico 0 (1 + 1)).image rs) (C \ (Ico 0 (1 + 1)).image cs),
        ¬ (Z.1.card = 1 ∧ Z.2.card = 1) ∧ 1 < bCompD A Z.1 Z.2
    · -- a thick component (`C₆` or `θ(3,3,3)` with `≥ 4` attachment edges); any `K₂`
      -- components are bounded by `hE` like the others
      obtain ⟨Z, hZ, hnK, hgt⟩ := hbig
      have hmZ : IsMemberPartD A Z.1 Z.2 := by
        by_contra hmZ
        rw [bCompD_of_not_member hmZ] at hgt
        linarith [classBound_le_one (A := A) (R := Z.1) (C := Z.2)]
      have hcount := h.attach_count hcv hZ
      rcases h.comp₂_memberD h01 hnc hmin hcv hp ha hb hZ hmZ with
        hK2 | ⟨-, hle⟩ | ⟨hle, -⟩ | ⟨h4, hthick⟩
      · exact absurd hK2 hnK
      · linarith
      · linarith
      · by_cases h4' : (Z.1.filter fun i => A i (cs 0) ≠ 0).card +
            (Z.2.filter fun j => A (rs 1) j ≠ 0).card = 4
        · -- an unattached vertex of degree 2 stays in `X₁`: `b(X₁) = c*`
          have hsubR : R \ (Ico 0 (1 + 1)).image rs ⊆ R \ (Ico 0 1).image rs :=
            sdiff_subset_sdiff (le_refl R) (image_subset_image (Ico_subset_Ico_right (by omega)))
          have hsubC : C \ (Ico 0 (1 + 1)).image cs ⊆ C \ (Ico 1 (1 + 1)).image cs :=
            sdiff_subset_sdiff (le_refl C) (image_subset_image (Ico_subset_Ico_left (by omega)))
          have hlowX₁ : HasLow A (R \ (Ico 0 1).image rs) (C \ (Ico 1 (1 + 1)).image cs) := by
            rcases hthick.2 h4' with ⟨i, hi, -, hd⟩ | ⟨j, hj, -, hd⟩
            · exact Or.inl ⟨i, hsubR ((comps_subset hZ).1 hi), (rdeg_mono sdiff_subset i).trans hd⟩
            · exact Or.inr ⟨j, hsubC ((comps_subset hZ).2 hj), (cdeg_mono sdiff_subset j).trans hd⟩
          exact Det.thread_even_rule_thick_low h hadj ha hb hIH₁
            (Det.bPrimeD_le_cStar_of_noMember hnm₁ hlowX₁) hIH₂ hB₂pow (by omega) (by omega)
        · exact Det.thread_even_rule_thick_high h hadj ha hb hIH₁ hB₁ hIH₂ hB₂pow (by omega)
            (by omega)
    have hrest : ∀ Z ∈ comps A (R \ (Ico 0 (1 + 1)).image rs) (C \ (Ico 0 (1 + 1)).image cs),
        ¬ (Z.1.card = 1 ∧ Z.2.card = 1) → bCompD A Z.1 Z.2 ≤ 1 :=
      fun Z hZ hnK => le_of_not_lt fun hgt => hbig ⟨Z, hZ, hnK, hgt⟩
    -- a `K₂` component: P6
    by_cases hK : ∃ Y ∈ comps A (R \ (Ico 0 (1 + 1)).image rs) (C \ (Ico 0 (1 + 1)).image cs),
        Y.1.card = 1 ∧ Y.2.card = 1
    · exact hP6 A R C h01 hC4 hconn hnm hf hnc hbal hmin hbr hcv IH hp hpT rs cs h hadj ha hb
        hm₁ hrest hK
    have hle1' : ∀ Z ∈ comps A (R \ (Ico 0 (1 + 1)).image rs) (C \ (Ico 0 (1 + 1)).image cs),
        bCompD A Z.1 Z.2 ≤ 1 := fun Z hZ => hrest Z hZ fun hK2 => hK ⟨Z, hZ, hK2⟩
    have hle1 : bPrimeD A (R \ (Ico 0 (1 + 1)).image rs) (C \ (Ico 0 (1 + 1)).image cs) ≤ 1 :=
      prod_le_one (fun _ _ => bCompD_nonneg) hle1'
    by_cases h4 : 4 ≤ cdeg A R (cs 0) ∨ 4 ≤ rdeg A C (rs 1)
    · exact Det.thread_even_rule_split h hadj ha hb (Or.inr h4) hIH₁ hIH₂ hB₁ hle1
    -- ends `(3,3)`: the member component has two attachment edges, so it is `M₈`
    push_neg at h4
    have hcount := h.attach_count hcv hY₀
    rcases h.comp₂_memberD h01 hnc hmin hcv hp ha hb hY₀ hmY₀ with
      hK2 | ⟨h4Y, -⟩ | ⟨h905, hlow⟩ | ⟨h4Y, -⟩
    · exact absurd ⟨Y₀, hY₀, hK2⟩ hK
    · omega
    · have hB905 : bPrimeD A (R \ (Ico 0 (1 + 1)).image rs) (C \ (Ico 0 (1 + 1)).image cs) ≤
          0.90465 := by
        unfold bPrimeD
        rw [← mul_prod_erase _ _ hY₀]
        calc bCompD A Y₀.1 Y₀.2 * ∏ Z ∈ (comps A (R \ (Ico 0 (1 + 1)).image rs)
              (C \ (Ico 0 (1 + 1)).image cs)).erase Y₀, bCompD A Z.1 Z.2
            ≤ 0.90465 * 1 :=
              mul_le_mul h905 (prod_le_one (fun Z _ => bCompD_nonneg)
                (fun Z hZ => hle1' Z (mem_of_mem_erase hZ)))
                (prod_nonneg fun Z _ => bCompD_nonneg) (by norm_num)
          _ = 0.90465 := mul_one _
      refine Det.thread_even_rule_M8 h hadj ha hb ?_ hIH₁ hB₁ hIH₂ hB905
      rcases hlow with ⟨i, hi, hA, hd⟩ | ⟨j, hj, hA, hd⟩
      · exact Or.inl ⟨i, mem_filter.mpr ⟨(comps_subset hY₀).1 hi, hA⟩, hd⟩
      · exact Or.inr ⟨j, mem_filter.mpr ⟨(comps_subset hY₀).2 hj, hA⟩, hd⟩
    · omega
  · -- no member component in `X₂`: the rows, or T2
    push_neg at hX₂
    have hB₂ : bPrimeD A (R \ (Ico 0 (1 + 1)).image rs) (C \ (Ico 0 (1 + 1)).image cs) ≤
        cb (degList ((R \ (Ico 0 (1 + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0))
            (rdeg A C) ++
          degList ((C \ (Ico 0 (1 + 1)).image cs).filter (fun j => A (rs 1) j ≠ 0))
            (cdeg A R)) := by
      refine Det.bPrimeD_le_cb_of_noMember hX₂ _ ?_
      rintro ⟨d, hd, hd3⟩
      rcases List.mem_append.mp hd with hd | hd
      · obtain ⟨i, hi, rfl⟩ := mem_degList.mp hd
        obtain ⟨hiX, hiA⟩ := mem_filter.mp hi
        refine Or.inl ⟨i, hiX, ?_⟩
        have := rdeg_succ_le_of_adj_out (A := A) hC₂ (h.mem_c 0 (by omega)) hp₀₂ hiA
        omega
      · obtain ⟨j, hj, rfl⟩ := mem_degList.mp hd
        obtain ⟨hjX, hjA⟩ := mem_filter.mp hj
        refine Or.inr ⟨j, hjX, ?_⟩
        have := cdeg_succ_le_of_adj_out (A := A) hR₂ (h.mem_r 1 le_rfl) hrm₂ hjA
        omega
    by_cases hrow : 4 ≤ cdeg A R (cs 0) ∨ 4 ≤ rdeg A C (rs 1)
    · exact Det.thread_even_rule_row h hadj ha hb (Or.inr hrow) hIH₁ hIH₂ hB₁ hB₂
    push_neg at hrow
    have ha3 : cdeg A R (cs 0) = 3 := by omega
    have hb3 : rdeg A C (rs 1) = 3 := by omega
    by_cases hlow : ∃ d ∈ degList ((R \ (Ico 0 (1 + 1)).image rs).filter
          (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
        degList ((C \ (Ico 0 (1 + 1)).image cs).filter (fun j => A (rs 1) j ≠ 0)) (cdeg A R),
        d ≤ 3
    · exact Det.thread_two_rule_33_low h hadj ha3 hb3 hlow hIH₁ hIH₂ hB₁ hB₂
    push_neg at hlow
    have hhigh : ∀ d ∈ degList ((R \ (Ico 0 (1 + 1)).image rs).filter
          (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
        degList ((C \ (Ico 0 (1 + 1)).image cs).filter (fun j => A (rs 1) j ≠ 0)) (cdeg A R),
        4 ≤ d := fun d hd => by have := hlow d hd; omega
    by_cases hG : ∃ u ∈ (R \ (Ico 0 (1 + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0),
        ∃ Y ∈ comps A ((R.erase (rs 0)).erase u) ((C.erase (cs 1)).erase (cs 0)),
          IsMemberPartD A Y.1 Y.2
    · exact hT2 A R C h01 hC4 hconn hnm hf hnc hbal hmin hbr hcv IH hp hpT rs cs h hadj ha3 hb3
        hhigh hm₁ hX₂ hG
    push_neg at hG
    have e1 : R \ (Ico 0 1).image rs = R.erase (rs 0) := sdiff_image_Ico_succ R rs 0
    have e2 : C \ (Ico 1 (1 + 1)).image cs = C.erase (cs 1) := sdiff_image_Ico_succ C cs 1
    have hnm₁' : ∀ Y ∈ comps A (R.erase (rs 0)) (C.erase (cs 1)), ¬ IsMemberPartD A Y.1 Y.2 := by
      intro Y hY; exact hnm₁ Y (by rw [e1, e2]; exact hY)
    exact step_t2_cleanD h01 IH h hadj ha3 hb3 hhigh hnm₁' hX₂ hG

end Skeleton

/-! ### The thread step and the determinant theorem from the four residuals -/

/-- **The 2-connected thread step from P4\*, T1, T2 and P6.** -/
theorem c1ThrStepD_of_res {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (hP4 : P4StepD ι κ)
    (hT1 : C1T1ResD ι κ) (hT2 : C1T2ResD ι κ) (hP6 : C1P6ResD ι κ) : C1ThrStepD ι κ := by
  intro A R C h01 hC4 hconn hnm hf hnc hbal hmin hbr hcv IH hth
  by_cases hp : HasP4D A R C ∨ HasP4D (fun j i => A i j) C R
  · exact hP4 A R C h01 hC4 hconn hnm hf hnc hbal hmin hbr hcv IH hp
  push_neg at hp
  cases hth with
  | odd rs cs m h ha hb =>
    exact step_oddD hT1 h01 hC4 hconn hnm hf hnc hbal hmin hbr hcv IH hp.1 hp.2 h ha hb
  | even rs cs m h ha hb =>
    exact step_evenD hT2 hP6 h01 hC4 hconn hnm hf hnc hbal hmin hbr hcv IH hp.1 hp.2 h ha hb

/-- **The determinant theorem from the four residual hypotheses** (P4\*, T1, T2, P6). -/
theorem theoremDet_of_res
    (hP4 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], P4StepD ι κ)
    (hT1 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1T1ResD ι κ)
    (hT2 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1T2ResD ι κ)
    (hP6 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1P6ResD ι κ) : TheoremDet :=
  theoremDet_of_thrStep fun ι κ _ _ =>
    c1ThrStepD_of_res (hP4 ι κ) (hT1 ι κ) (hT2 ι κ) (hP6 ι κ)

/-- **The Bruhn–Rautenbach conjecture from the four residual hypotheses.** -/
theorem brConjecture_of_res
    (hP4 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], P4StepD ι κ)
    (hT1 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1T1ResD ι κ)
    (hT2 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1T2ResD ι κ)
    (hP6 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1P6ResD ι κ) : BRConjecture :=
  brConjecture_of_theoremDet (theoremDet_of_res hP4 hT1 hT2 hP6)

end ABW
