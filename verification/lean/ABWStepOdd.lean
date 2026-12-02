import ABWStepCV

/-!
# Milestone 7: odd threads in 2-connected graphs

In a 2-connected graph (`¬ HasCutVertex`) both children of an odd thread are connected
(`OddThreadIn.conn₁`, `conn₂`): a component of `H - P - p₀` missing `q` would be cut off by `p₀`
(`hasCutVertex_of_closed_col`). So a member component of a child is the whole child, and:

* `L = 1`, `L = 3`: the frames `thread1_closure_real`, `path_closure_real`
  (`OddThreadIn.frame₁`, and `frame₂` through the reversed thread `OddThreadIn.rev`);
* `L ≥ 5`: the margin with both children bounded by `hE` (`thread_odd_rule_exc'`, `≤ 0.94194`);
* the only case left is T1 with a member component in an inner grandchild (`C1T1Res`).

`c1OddRes3_of_t1`: `C1OddRes3` from `C1T1Res`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

section CutHelpers

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- A closed part of `H - v` (`v` a row) that is nonempty and misses a vertex of `H - v` makes `v`
a cut row. -/
theorem hasCutRow_of_closed {v : ι} (hv : v ∈ R) {YR : Finset ι} {YC : Finset κ}
    (hYR : YR ⊆ R.erase v) (hYC : YC ⊆ C)
    (hcR : ∀ i ∈ YR, ∀ j ∈ C, A i j ≠ 0 → j ∈ YC)
    (hcC : ∀ j ∈ YC, ∀ i ∈ R, A i j ≠ 0 → i ∈ YR ∨ i = v)
    (hne : (vset YR YC).Nonempty) {w : ι ⊕ κ} (hw : w ∈ vset (R.erase v) C)
    (hw' : w ∉ vset YR YC) : HasCutRow A R C := by
  refine ⟨v, YR, R.erase v \ YR, YC, C \ YC, ⟨hv, union_sdiff_of_subset hYR,
    union_sdiff_of_subset hYC, disjoint_sdiff, disjoint_sdiff, ?_, ?_, hne, ?_⟩⟩
  · intro i hi j hj
    by_contra hA
    exact (mem_sdiff.mp hj).2 (hcR i hi j (mem_sdiff.mp hj).1 hA)
  · intro i hi j hj
    by_contra hA
    obtain ⟨hi1, hi2⟩ := mem_sdiff.mp hi
    rcases hcC j hj i (mem_of_mem_erase hi1) hA with h | h
    · exact hi2 h
    · exact ne_of_mem_erase hi1 h
  · refine ⟨w, ?_⟩
    cases w with
    | inl i => exact inl_mem_disjSum.mpr (mem_sdiff.mpr ⟨inl_mem_disjSum.mp hw,
        fun h => hw' (inl_mem_disjSum.mpr h)⟩)
    | inr j => exact inr_mem_disjSum.mpr (mem_sdiff.mpr ⟨inr_mem_disjSum.mp hw,
        fun h => hw' (inr_mem_disjSum.mpr h)⟩)

/-- The row form of `hasCutRow_of_closed`, as a cut vertex. -/
theorem hasCutVertex_of_closed_row {v : ι} (hv : v ∈ R) {YR : Finset ι} {YC : Finset κ}
    (hYR : YR ⊆ R.erase v) (hYC : YC ⊆ C)
    (hcR : ∀ i ∈ YR, ∀ j ∈ C, A i j ≠ 0 → j ∈ YC)
    (hcC : ∀ j ∈ YC, ∀ i ∈ R, A i j ≠ 0 → i ∈ YR ∨ i = v)
    (hne : (vset YR YC).Nonempty) {w : ι ⊕ κ} (hw : w ∈ vset (R.erase v) C)
    (hw' : w ∉ vset YR YC) : HasCutVertex A R C :=
  Or.inl (hasCutRow_of_closed hv hYR hYC hcR hcC hne hw hw')

/-- A closed part of `H - v` (`v` a column) that is nonempty and misses a vertex of `H - v` makes
`v` a cut vertex. -/
theorem hasCutVertex_of_closed_col {v : κ} (hv : v ∈ C) {YR : Finset ι} {YC : Finset κ}
    (hYR : YR ⊆ R) (hYC : YC ⊆ C.erase v)
    (hcR : ∀ i ∈ YR, ∀ j ∈ C, A i j ≠ 0 → j ∈ YC ∨ j = v)
    (hcC : ∀ j ∈ YC, ∀ i ∈ R, A i j ≠ 0 → i ∈ YR)
    (hne : (vset YR YC).Nonempty) {w : ι ⊕ κ} (hw : w ∈ vset R (C.erase v))
    (hw' : w ∉ vset YR YC) : HasCutVertex A R C := by
  refine Or.inr (hasCutRow_of_closed (A := fun j i => A i j) hv hYC hYR hcC hcR ?_
    (w := w.swap) ?_ ?_)
  · obtain ⟨u, hu⟩ := hne
    refine ⟨u.swap, ?_⟩
    cases u with
    | inl i => exact inr_mem_disjSum.mpr (inl_mem_disjSum.mp hu)
    | inr j => exact inl_mem_disjSum.mpr (inr_mem_disjSum.mp hu)
  · cases w with
    | inl i => exact inr_mem_disjSum.mpr (inl_mem_disjSum.mp hw)
    | inr j => exact inl_mem_disjSum.mpr (inr_mem_disjSum.mp hw)
  · intro hh
    cases w with
    | inl i => exact hw' (inl_mem_disjSum.mpr (inr_mem_disjSum.mp hh))
    | inr j => exact hw' (inr_mem_disjSum.mpr (inl_mem_disjSum.mp hh))

/-- A nonempty closed part of a connected graph is everything. -/
theorem false_of_closed_proper (hconn : IsConn A R C) {YR : Finset ι} {YC : Finset κ}
    (hYR : YR ⊆ R) (hYC : YC ⊆ C)
    (hcR : ∀ i ∈ YR, ∀ j ∈ C, A i j ≠ 0 → j ∈ YC)
    (hcC : ∀ j ∈ YC, ∀ i ∈ R, A i j ≠ 0 → i ∈ YR)
    {u : ι ⊕ κ} (hu : u ∈ vset YR YC) {w : ι ⊕ κ} (hw : w ∈ vset R C)
    (hw' : w ∉ vset YR YC) : False := by
  obtain ⟨e, he⟩ := edgeBdry_nonempty hconn hYR hYC hu hw hw'
  obtain ⟨hi, hj, hA, hiff⟩ := mem_edgeBdry.mp he
  by_cases hiY : e.1 ∈ YR
  · exact hiff.mp hiY (hcR _ hiY _ hj hA)
  · have hjY : e.2 ∈ YC := by by_contra hh; exact hiY (hiff.mpr hh)
    exact hiY (hcC _ hjY _ hi hA)

/-- Connectedness through a common vertex. -/
theorem isConn_of_reach {XR : Finset ι} {XC : Finset κ} {z : ι ⊕ κ} (hz : z ∈ vset XR XC)
    (h : ∀ u ∈ vset XR XC, GReach A XR XC u z) : IsConn A XR XC :=
  ⟨⟨z, hz⟩, fun u hu w hw => (h u hu).trans (h w hw).symm⟩

/-- The component of `u` is a closed part. -/
theorem closedPart_comp {XR : Finset ι} {XC : Finset κ} {u : ι ⊕ κ} (hu : u ∈ vset XR XC) :
    ClosedPart A XR (compR A XR XC u) XC (compC A XR XC u) :=
  closedPart_of_mem_comps (Y := (compR A XR XC u, compC A XR XC u)) (mem_comps.mpr ⟨u, hu, rfl⟩)

/-- A member component of a connected part is the whole part. -/
theorem isMemberPart_of_conn {XR : Finset ι} {XC : Finset κ} (hc : IsConn A XR XC)
    (h : ∃ Y ∈ comps A XR XC, IsMemberPart A Y.1 Y.2) : IsMemberPart A XR XC := by
  obtain ⟨Y, hY, hm⟩ := h
  rw [comps_of_isConn hc, mem_singleton] at hY
  subst hY; exact hm

end CutHelpers

/-! ### Odd threads: reversal and connected children -/

section OddConn

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ} {m : ℕ}

/-- **The reversed odd thread**, from `q` to `p₀`. -/
theorem OddThreadIn.rev (h : OddThreadIn A R C rs cs m) :
    OddThreadIn A R C (fun k => rs (m - k)) (fun k => cs (m + 1 - k)) m where
  mem_r k _ := h.mem_r _ (by omega)
  mem_c k _ := h.mem_c _ (by omega)
  inj_r k hk j hj e := by have := h.inj_r _ (by omega) _ (by omega) e; omega
  inj_c k hk j hj e := by have := h.inj_c _ (by omega) _ (by omega) e; omega
  row k hk c' hc' hA := by
    rcases h.row (m - k) (by omega) c' hc' hA with e | e
    · right; rw [e]; congr 1; omega
    · left; rw [e]; congr 1; omega
  col k h1 hk r' hr' hA := by
    rcases h.col (m + 1 - k) (by omega) (by omega) r' hr' hA with e | e
    · right; rw [e]; congr 1; omega
    · left; rw [e]; congr 1; omega
  e1 k hk := by
    have := h.e2 (m - k) (by omega)
    rwa [show m - k + 1 = m + 1 - k by omega] at this
  e2 k hk := by
    have := h.e1 (m - k) (by omega)
    rwa [show m + 1 - (k + 1) = m - k by omega]

omit [DecidableEq κ] in
theorem image_rev_rs (rs : ℕ → ι) (m : ℕ) :
    (Ico 0 (m + 1)).image (fun k => rs (m - k)) = (Ico 0 (m + 1)).image rs := by
  ext x; simp only [mem_image, mem_Ico]; constructor
  · rintro ⟨k, ⟨_, hk⟩, rfl⟩; exact ⟨m - k, ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨k, ⟨_, hk⟩, rfl⟩; exact ⟨m - k, ⟨by omega, by omega⟩, by congr 1; omega⟩

omit [DecidableEq ι] in
theorem image_rev_cs₁ (cs : ℕ → κ) (m : ℕ) :
    (Ico 0 (m + 1)).image (fun k => cs (m + 1 - k)) = (Ico 1 (m + 2)).image cs := by
  ext x; simp only [mem_image, mem_Ico]; constructor
  · rintro ⟨k, ⟨_, hk⟩, rfl⟩; exact ⟨m + 1 - k, ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨k, ⟨hk1, hk⟩, rfl⟩; exact ⟨m + 1 - k, ⟨by omega, by omega⟩, by congr 1; omega⟩

omit [DecidableEq ι] in
theorem image_rev_cs₂ (cs : ℕ → κ) (m : ℕ) :
    (Ico 1 (m + 2)).image (fun k => cs (m + 1 - k)) = (Ico 0 (m + 1)).image cs := by
  ext x; simp only [mem_image, mem_Ico]; constructor
  · rintro ⟨k, ⟨hk1, hk⟩, rfl⟩; exact ⟨m + 1 - k, ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨k, ⟨_, hk⟩, rfl⟩; exact ⟨m + 1 - k, ⟨by omega, by omega⟩, by congr 1; omega⟩

/-- **In a 2-connected graph the child `H - P - p₀` of an odd thread is connected.** A component
missing `q` is attached only through `p₀`. -/
theorem OddThreadIn.conn₁ (h : OddThreadIn A R C rs cs m) (hncv : ¬ HasCutVertex A R C) :
    IsConn A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) := by
  set XR := R \ (Ico 0 (m + 1)).image rs with hXR
  set XC := C \ (Ico 0 (m + 1)).image cs with hXC
  have hqC : cs (m + 1) ∈ C := h.mem_c (m + 1) le_rfl
  have hp₀C : cs 0 ∈ C := h.mem_c 0 (by omega)
  have hqp : cs (m + 1) ≠ cs 0 := fun e => by have := h.inj_c _ le_rfl 0 (by omega) e; omega
  have hq : cs (m + 1) ∈ XC := mem_sdiff.mpr ⟨hqC, not_mem_image_Ico fun x _ hx e => by
      have := h.inj_c x (by omega) (m + 1) le_rfl e; omega⟩
  refine isConn_of_reach (z := .inr (cs (m + 1))) (inr_mem_disjSum.mpr hq) fun u hu => ?_
  by_contra hreach
  have hY := closedPart_comp (A := A) hu
  have hqY : cs (m + 1) ∉ compC A XR XC u := fun hh => hreach (mem_compC.mp hh).2
  apply hncv
  refine hasCutVertex_of_closed_col hp₀C (YR := compR A XR XC u) (YC := compC A XR XC u)
    ((compR_subset u).trans sdiff_subset) ?_ ?_ ?_ ⟨u, mem_comp_of_reach (A := A) hu (GReach.rfl' u)⟩
    (w := .inr (cs (m + 1))) (inr_mem_disjSum.mpr (mem_erase.mpr ⟨hqp, hqC⟩))
    (fun hh => hqY (inr_mem_disjSum.mp hh))
  · intro j hj
    have hjX := compC_subset u hj
    refine mem_erase.mpr ⟨fun e => (mem_sdiff.mp hjX).2 ?_, (mem_sdiff.mp hjX).1⟩
    rw [e]; exact mem_image_Ico 0 (m + 1) le_rfl (by omega)
  · intro i hi j hj hA
    have hiX := compR_subset u hi
    by_cases hjt : j ∈ (Ico 0 (m + 1)).image cs
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hjt
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · exact Or.inr rfl
      · exact absurd (h.not_adj_interior (mem_sdiff.mp hiX).1 (mem_sdiff.mp hiX).2 hk1
          (by simp at hk; omega)) hA
    · exact Or.inl (hY.closedR i hi j (mem_sdiff.mpr ⟨hj, hjt⟩) hA)
  · intro j hj i hi hA
    have hjX := compC_subset u hj
    by_cases hit : i ∈ (Ico 0 (m + 1)).image rs
    · exfalso
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hit
      have hk' : k ≤ m := by simp at hk; omega
      rcases h.row k hk' j (mem_sdiff.mp hjX).1 hA with e | e
      · exact (mem_sdiff.mp hjX).2 (e ▸ mem_image.mpr ⟨k, by simp; omega, rfl⟩)
      · rcases Nat.lt_or_ge k m with hlt | hge
        · exact (mem_sdiff.mp hjX).2 (e ▸ mem_image.mpr ⟨k + 1, by simp; omega, rfl⟩)
        · rw [show k = m by omega] at e; exact hqY (e ▸ hj)
    · exact hY.closedC j hj i (mem_sdiff.mpr ⟨hi, hit⟩) hA

/-- **In a 2-connected graph the child `H - P - q` of an odd thread is connected.** -/
theorem OddThreadIn.conn₂ (h : OddThreadIn A R C rs cs m) (hncv : ¬ HasCutVertex A R C) :
    IsConn A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs) := by
  have := h.rev.conn₁ hncv
  rwa [image_rev_rs, image_rev_cs₁] at this

end OddConn

/-! ### Odd threads: frames and the margin -/

section OddFrames

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ} {m : ℕ}

theorem sdiff_image_Ico_two {α : Type*} [DecidableEq α] (s : Finset α) (f : ℕ → α) (a : ℕ) :
    s \ (Ico a (a + 2)).image f = (s.erase (f a)).erase (f (a + 1)) := by
  ext x
  simp only [mem_sdiff, mem_image, mem_Ico, mem_erase]
  constructor
  · rintro ⟨hx, hn⟩
    exact ⟨fun e => hn ⟨a + 1, by omega, e.symm⟩, fun e => hn ⟨a, by omega, e.symm⟩, hx⟩
  · rintro ⟨h1, h2, hx⟩
    refine ⟨hx, ?_⟩
    rintro ⟨k, ⟨hk1, hk2⟩, e⟩
    obtain rfl | rfl : k = a ∨ k = a + 1 := by omega
    · exact h2 e.symm
    · exact h1 e.symm

/-- **The frames for a member child `H - P - p₀` of an odd thread, `L ≤ 3`.** -/
theorem OddThreadIn.frame₁ (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    (h : OddThreadIn A R C rs cs m) (hm1 : m ≤ 1) (ha : 3 ≤ cdeg A R (cs 0))
    (hmem : IsMemberPart A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs)) :
    IHBound A R C cStar ∨ IsMemberPart A R C := by
  have hc01 : cs 0 ≠ cs 1 := fun e => by have := h.inj_c 0 (by omega) 1 (by omega) e; omega
  rcases Nat.lt_or_ge m 1 with hm | hm
  · obtain rfl : m = 0 := by omega
    rw [sdiff_image_Ico_succ, sdiff_image_Ico_succ] at hmem
    refine thread1_closure_real h01 hC4 (h.mem_r 0 le_rfl) (h.mem_c 0 (by omega))
      (h.mem_c 1 le_rfl) hc01.symm (by rw [h.e1 0 le_rfl]; norm_num)
      (by rw [h.e2 0 le_rfl]; norm_num) (fun j hj h1 h2 => ?_) hmem
    by_contra hA
    rcases h.row 0 le_rfl j hj hA with e | e
    · exact h1 e
    · exact h2 e
  · obtain rfl : m = 1 := by omega
    have e1 : R \ (Ico 0 2).image rs = (R.erase (rs 1)).erase (rs 0) := by
      rw [show (2 : ℕ) = 0 + 2 from rfl, sdiff_image_Ico_two, erase_right_comm]
    have e2 : C \ (Ico 0 2).image cs = (C.erase (cs 1)).erase (cs 0) := by
      rw [show (2 : ℕ) = 0 + 2 from rfl, sdiff_image_Ico_two, erase_right_comm]
    have hmem' := hmem
    rw [show (1 + 1 : ℕ) = 2 from rfl, e1, e2] at hmem'
    have hr01 : rs 0 ≠ rs 1 := fun e => by have := h.inj_r 0 (by omega) 1 le_rfl e; omega
    have hc12 : cs 1 ≠ cs 2 := fun e => by have := h.inj_c 1 (by omega) 2 le_rfl e; omega
    have hc02 : cs 0 ≠ cs 2 := fun e => by have := h.inj_c 0 (by omega) 2 le_rfl e; omega
    -- a further neighbour of `p₀`
    have hS0 : ∃ i ∈ R, i ≠ rs 0 ∧ i ≠ rs 1 ∧ A i (cs 0) ≠ 0 := by
      have hc := h.card_N₀
      obtain ⟨i, hi⟩ := card_pos.mp (show 0 < ((R \ (Ico 0 (1 + 1)).image rs).filter
        (fun i => A i (cs 0) ≠ 0)).card by omega)
      obtain ⟨hiX, hA⟩ := mem_filter.mp hi
      refine ⟨i, (mem_sdiff.mp hiX).1, fun e => (mem_sdiff.mp hiX).2 ?_,
        fun e => (mem_sdiff.mp hiX).2 ?_, hA⟩
      · rw [e]; exact mem_image_Ico 0 2 le_rfl (by omega)
      · rw [e]; exact mem_image_Ico 0 2 (by omega) (by omega)
    refine path_closure_real h01 hC4 (h.mem_r 0 (by omega)) (h.mem_r 1 le_rfl) hr01
      (h.mem_c 0 (by omega)) (h.mem_c 1 (by omega)) hc01 (by rw [h.e1 0 (by omega)]; norm_num)
      (by rw [h.e2 0 (by omega)]; norm_num) (by rw [h.e1 1 le_rfl]; norm_num) ?_ ?_ ?_ hS0
      ⟨cs 2, h.mem_c 2 le_rfl, hc02.symm, hc12.symm, by rw [h.e2 1 le_rfl]; norm_num⟩ hmem'
    · by_contra hA
      rcases h.row 1 le_rfl (cs 0) (h.mem_c 0 (by omega)) hA with e | e
      · exact hc01 e
      · exact hc02 e
    · intro j hj h1 h2
      by_contra hA
      rcases h.row 0 (by omega) j hj hA with e | e
      · exact h1 e
      · exact h2 e
    · intro i hi h1 h2
      by_contra hA
      rcases h.col 1 le_rfl le_rfl i hi hA with e | e
      · exact h1 e
      · exact h2 e

/-- **The frames for a member child `H - P - q` of an odd thread, `L ≤ 3`** (reversed thread). -/
theorem OddThreadIn.frame₂ (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    (h : OddThreadIn A R C rs cs m) (hm1 : m ≤ 1) (hb : 3 ≤ cdeg A R (cs (m + 1)))
    (hmem : IsMemberPart A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs)) :
    IHBound A R C cStar ∨ IsMemberPart A R C :=
  h.rev.frame₁ h01 hC4 hm1 (by simpa using hb) (by rwa [image_rev_rs, image_rev_cs₁])

/-- **P7, odd threads `L ≥ 5`, both children bounded by `hE`** (the margin of
`thread_odd_rule_exc`, `≤ 0.94194`). -/
theorem thread_odd_rule_exc' (h : OddThreadIn A R C rs cs m) (hm : 2 ≤ m)
    (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ cdeg A R (cs (m + 1))) {B₁ B₂ : ℝ}
    (hIH₁ : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₁)
    (hIH₂ : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs) B₂)
    (hB₁ : B₁ ≤ hE) (hB₂ : B₂ ≤ hE) : IHBound A R C cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hcs := cStar_pos
  have hE0 : (0 : ℝ) ≤ hE := by norm_num [hE]
  set s := hE / cStar with hs
  have hscb : ∀ l, hE ≤ s * cb l := fun l => by
    rw [hs, div_mul_eq_mul_div, le_div_iff₀ hcs]
    exact mul_le_mul_of_nonneg_left (cStar_le_cb l) hE0
  refine thread_odd_rule_scaled h hIH₁ hIH₂ (hB₁.trans (hscb _)) (hB₂.trans (hscb _)) ?_
  have l₀ := (length_degList _ (rdeg A C)).trans h.card_N₀
  have lq := (length_degList _ (rdeg A C)).trans h.card_Nq
  have h1 := thread_odd_long 1 _ _ le_rfl ha hb _ _ l₀ lq
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [threadOddFactor_succ]
  have hq : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k ≤ μ⁻¹ ^ 2 * θ⁻¹ ^ 2 := by
    simpa using q_pow_le (l := k) (l₀ := 1) (by omega)
  have hqk : 0 ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k := by positivity
  calc s * ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k * threadOddFactor 1 _ _ _ _)
      ≤ s * ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k * 0.91131) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hqk) (by positivity)
    _ ≤ s * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * 0.91131) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq (by norm_num)) (by positivity)
    _ ≤ 1 := ex_odd

end OddFrames

/-! ### The odd residual -/

/-- **The T1 residual**: the T1 configuration of an odd thread `p₀ - x - q` (`x = rs 0`,
`p₀ = cs 0`, `q = cs 1`, both ends of degree 3, at least three of the four outer neighbours of
degree `≥ 4`) in a 2-connected bridgeless graph without P4\* configurations; the children
`H - x - p₀` and `H - x - q` are not member parts, and an inner grandchild `H - x - p₀ - q - w`
(`w` an outer neighbour of `q`) has a member component. (The grandchildren at `p₀` are the same
case for the reversed thread.) -/
def C1T1Res (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → C4FreeOn A R C →
    IsConn A R C → ¬ IsMemberPart A R C → IHBelow ι κ (gsize A R C) →
    (∀ v ∈ vset R C, 2 ≤ vdeg A R C v) → ¬ HasBridge A R C → ¬ HasCutVertex A R C →
    ¬ HasP4 A R C → ¬ HasP4 (fun j i => A i j) C R →
    ∀ (rs : ℕ → ι) (cs : ℕ → κ), OddThreadIn A R C rs cs 0 →
    cdeg A R (cs 0) = 3 → cdeg A R (cs 1) = 3 →
    2 < (degList ((R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
      degList ((R.erase (rs 0)).filter (fun i => A i (cs 1) ≠ 0)) (rdeg A C)).countP
        (fun d => 3 < d) →
    ¬ IsMemberPart A (R.erase (rs 0)) (C.erase (cs 0)) →
    ¬ IsMemberPart A (R.erase (rs 0)) (C.erase (cs 1)) →
    (∃ w ∈ (R.erase (rs 0)).filter (fun i => A i (cs 1) ≠ 0),
      ∃ Y ∈ comps A ((R.erase (rs 0)).erase w) ((C.erase (cs 0)).erase (cs 1)),
        IsMemberPart A Y.1 Y.2) →
    IHBound A R C cStar

section OddRes

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- **The odd residual reduces to T1 with a member grandchild.** Both children are connected
(`conn₁`, `conn₂`), so a member component is a whole child: a frame for `L ≤ 3`
(`frame₁`, `frame₂`), the margin `thread_odd_rule_exc'` for `L ≥ 5`. -/
theorem c1OddRes3_of_t1 (hT : C1T1Res ι κ) : C1OddRes3 ι κ := by
  intro A R C h01 hC4 hconn hnm IH hmin hnb hncv hp hpT rs cs m h ha hb hres
  have hc₁ := h.conn₁ hncv
  have hc₂ := h.conn₂ hncv
  have hXR : R \ (Ico 0 (m + 1)).image rs ⊆ R := sdiff_subset
  have hR0 : rs 0 ∈ R := h.mem_r 0 (by omega)
  have hr0 : rs 0 ∉ R \ (Ico 0 (m + 1)).image rs :=
    fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 0 (m + 1) le_rfl (by omega))
  rcases Nat.lt_or_ge m 2 with hm | hm
  · -- `L ≤ 3`: a member child is a frame
    by_cases hm₁ : IsMemberPart A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs)
    · rcases h.frame₁ h01 hC4 (by omega) ha hm₁ with h' | h'
      · exact h'
      · exact absurd h' hnm
    by_cases hm₂ : IsMemberPart A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs)
    · rcases h.frame₂ h01 hC4 (by omega) hb hm₂ with h' | h'
      · exact h'
      · exact absurd h' hnm
    rcases hres with h1 | h2 | ⟨hm0, ha3, hb3, hhigh, hG⟩
    · exact absurd (isMemberPart_of_conn hc₁ h1) hm₁
    · exact absurd (isMemberPart_of_conn hc₂ h2) hm₂
    · subst hm0
      have e0 : R \ (Ico 0 (0 + 1)).image rs = R.erase (rs 0) := sdiff_image_Ico_succ R rs 0
      have e1 : C \ (Ico 0 (0 + 1)).image cs = C.erase (cs 0) := sdiff_image_Ico_succ C cs 0
      have e2 : C \ (Ico 1 (0 + 2)).image cs = C.erase (cs 1) := sdiff_image_Ico_succ C cs 1
      rw [e0, e1] at hm₁
      rw [e0, e2] at hm₂
      rw [e0] at hhigh
      rcases hG with hG | hG
      · exact hT A R C h01 hC4 hconn hnm IH hmin hnb hncv hp hpT rs cs h ha3 hb3 hhigh hm₁ hm₂ hG
      · -- the grandchildren at `p₀`: the reversed thread
        refine hT A R C h01 hC4 hconn hnm IH hmin hnb hncv hp hpT _ _ h.rev ?_ ?_ ?_ ?_ ?_ ?_
        · simpa using hb3
        · simpa using ha3
        · simp only [Nat.sub_self, zero_add, Nat.sub_zero, Nat.add_sub_cancel] at hhigh ⊢
          rw [List.countP_append] at hhigh ⊢
          omega
        · simpa using hm₂
        · simpa using hm₁
        · simpa using hG
  · have hB₁ : bPrime A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) ≤ hE := by
      rw [bPrime_of_isConn hc₁]; exact bComp_le_hE (h01.mono hXR sdiff_subset)
    have hB₂ : bPrime A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs) ≤ hE := by
      rw [bPrime_of_isConn hc₂]; exact bComp_le_hE (h01.mono hXR sdiff_subset)
    exact thread_odd_rule_exc' h hm ha hb (IH.child h01 hC4 hXR sdiff_subset hR0 hr0)
      (IH.child h01 hC4 hXR sdiff_subset hR0 hr0) hB₁ hB₂

end OddRes

end ABW
