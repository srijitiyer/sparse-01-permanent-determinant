import ABWDetStepBridge

/-!
# Milestone 8, fourth part: coverage, cycles and loops (P2, P5) in the 2-connected 𝒞₁ step

The graph `H` of the remaining step (`theoremDet_of_c1Step₂`) is connected, balanced, has a
4-cycle, no containment, no bridge and no cut vertex, and minimum degree `≥ 2` with a vertex of
degree 2. The coverage lemma `c1_coverage` gives, in `H` or in `Hᵀ`, a cycle, a loop thread, or a
thread with distinct ends. **Cycles and loops need no rule:**

* **No 4-cycle has a vertex of degree 2** (`NoContain.three_le_rdeg_of_c4`): a row `i₁` with
  `N(i₁) = {j₁, j₂}` on a 4-cycle `i₁ j₁ i₂ j₂` has `N(i₁) ⊆ N(i₂)`, a containment.
* **Cycles (P2).** Every row of a cycle has degree 2, so a cycle has no 4-cycle
  (`LoopIn.c4free_of_cycle`): it is not the graph of the step.
* **Loops (P5).** A loop thread at `p` with `deg p ≥ 3` makes `p` a cut vertex
  (`LoopIn.hasCutVertex`): the loop interior is closed in `H - p`, and `p` has a neighbour outside
  the loop. So the permanent's loop rule (`step_loop`, with its `m ≥ 2` from `C₄`-freeness) is
  not needed.

`connStepD_of_thr`, `theoremDet_of_thrStep`, `brConjecture_of_thrStep`: the determinant theorem
from the step for threads with distinct ends (`C1Thr`, odd or even), in one orientation.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

section NoContainLemmas

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- No containment is symmetric in rows and columns. -/
theorem NoContain.transpose (h : NoContain A R C) : NoContain (fun j i => A i j) C R :=
  ⟨h.2, h.1⟩

theorem noContain_transpose : NoContain (fun j i => A i j) C R ↔ NoContain A R C :=
  ⟨fun h => h.transpose, fun h => h.transpose⟩

omit [DecidableEq ι] in
/-- **A row on a 4-cycle has degree `≥ 3`** in a graph without containment: if
`N(i₁) = {j₁, j₂}`, then `N(i₁) ⊆ N(i₂)`. -/
theorem NoContain.three_le_rdeg_of_c4 (h01 : ZeroOneOn A R C) (hnc : NoContain A R C)
    {i₁ i₂ : ι} (hi₁ : i₁ ∈ R) (hi₂ : i₂ ∈ R) (hi : i₁ ≠ i₂) {j₁ j₂ : κ} (hj₁ : j₁ ∈ C)
    (hj₂ : j₂ ∈ C) (hj : j₁ ≠ j₂) (a11 : A i₁ j₁ ≠ 0) (a12 : A i₁ j₂ ≠ 0) (a21 : A i₂ j₁ ≠ 0)
    (a22 : A i₂ j₂ ≠ 0) : 3 ≤ rdeg A C i₁ := by
  have hsub : ({j₁, j₂} : Finset κ) ⊆ C.filter (fun j => A i₁ j ≠ 0) := by
    intro j hj'
    rcases mem_insert.mp hj' with rfl | h
    · exact mem_filter.mpr ⟨hj₁, a11⟩
    · rw [mem_singleton.mp h]; exact mem_filter.mpr ⟨hj₂, a12⟩
  have h2 : 2 ≤ rdeg A C i₁ := by
    have := card_le_card hsub
    rwa [card_pair hj] at this
  by_contra hlt
  have heq : C.filter (fun j => A i₁ j ≠ 0) = {j₁, j₂} := by
    refine (eq_of_subset_of_card_le hsub ?_).symm
    rw [card_pair hj]; unfold rdeg at hlt; omega
  refine hnc.1 i₁ hi₁ i₂ hi₂ hi h2 fun j hj => ?_
  by_cases hA : A i₁ j = 0
  · rw [hA]; exact Nat.zero_le _
  · have hjm : j ∈ ({j₁, j₂} : Finset κ) := heq ▸ mem_filter.mpr ⟨hj, hA⟩
    have h1 := h01 i₁ hi₁ j hj
    rcases mem_insert.mp hjm with rfl | h
    · omega
    · rw [mem_singleton.mp h]; rw [mem_singleton.mp h] at h1; omega

end NoContainLemmas

section Loops

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ} {m : ℕ}

/-- **A cycle has no 4-cycle** when there is no containment: all its rows have degree 2. -/
theorem LoopIn.c4free_of_cycle (h : LoopIn A R C rs cs m) (h01 : ZeroOneOn A R C)
    (hnc : NoContain A R C) (hR : R = (Ico 0 (m + 1)).image rs) : C4FreeOn A R C := by
  intro i₁ hi₁ i₂ hi₂ hi j₁ hj₁ j₂ hj₂ hj
  by_contra hne
  push_neg at hne
  obtain ⟨a11, a12, a21, a22⟩ := hne
  have h3 := hnc.three_le_rdeg_of_c4 h01 hi₁ hi₂ hi hj₁ hj₂ hj a11 a12 a21 a22
  have hi₁' := hi₁
  rw [hR] at hi₁'
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hi₁'
  have := h.rdeg_r (k := k) (by simp at hk; omega)
  omega

/-- **A loop at a vertex of degree `≥ 3` makes it a cut vertex**: the loop interior is closed in
`H - p`, and `p` has a neighbour outside the loop. -/
theorem LoopIn.hasCutVertex (h : LoopIn A R C rs cs m) (ha : 3 ≤ cdeg A R (cs 0)) :
    HasCutVertex A R C := by
  have hm1 := h.one_le
  have hcardN := h.card_N
  obtain ⟨u, hu⟩ : ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)).Nonempty := by
    rw [← card_pos, hcardN]; omega
  obtain ⟨huX, -⟩ := mem_filter.mp hu
  obtain ⟨huR, huX'⟩ := mem_sdiff.mp huX
  have hp : cs 0 ∈ C := h.mem_c 0 (by omega)
  have hcne : ∀ k, 1 ≤ k → k ≤ m → cs k ≠ cs 0 := fun k h1 hk e => by
    have := h.inj_c k hk 0 (by omega) e; omega
  refine hasCutVertex_of_closed_col hp (YR := (Ico 0 (m + 1)).image rs)
    (YC := (Ico 1 (m + 1)).image cs) ?_ ?_ ?_ ?_ ⟨.inl (rs 0), ?_⟩ (w := .inl u)
    (inl_mem_disjSum.mpr huR) ?_
  · intro i hi
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
    exact h.mem_r k (by simp at hk; omega)
  · intro j hj
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    simp only [mem_Ico] at hk
    exact mem_erase.mpr ⟨hcne k hk.1 (by omega), h.mem_c k (by omega)⟩
  · intro i hi j hj hA
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
    simp only [mem_Ico] at hk
    rcases h.row k (by omega) j hj hA with rfl | rfl
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact Or.inr rfl
      · exact Or.inl (mem_image.mpr ⟨k, by simp; omega, rfl⟩)
    · rcases Nat.lt_or_ge k m with hkm | hkm
      · exact Or.inl (mem_image.mpr ⟨k + 1, by simp; omega, rfl⟩)
      · rw [show k = m by omega, h.loop]; exact Or.inr rfl
  · intro j hj i hi hA
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    simp only [mem_Ico] at hk
    rcases h.col k hk.1 (by omega) i hi hA with rfl | rfl
    · exact mem_image.mpr ⟨k - 1, by simp; omega, rfl⟩
    · exact mem_image.mpr ⟨k, by simp; omega, rfl⟩
  · exact inl_mem_disjSum.mpr (mem_image.mpr ⟨0, by simp, rfl⟩)
  · exact fun hh => huX' (inl_mem_disjSum.mp hh)

end Loops

/-! ### The step for threads with distinct ends -/

/-- **The 2-connected thread step for `|det|`** (rules P4\*, P6, P7 with T1/T2): a balanced,
connected, bridgeless graph without cut vertex, of minimum degree `≥ 2`, with a 4-cycle and no
containment, neither a member part of `E_det` nor a former member, with a thread with distinct
ends (`C1Thr`), has `|det H| ≤ c* Ψ(H)`, given the induction hypothesis. -/
def C1ThrStepD (ι κ : Type) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → ¬ C4FreeOn A R C →
    IsConn A R C → ¬ IsMemberPartD A R C → ¬ IsFormerMemberPart A R C → NoContain A R C →
    R.card = C.card → (∀ v ∈ vset R C, 2 ≤ vdeg A R C v) → ¬ HasBridge A R C →
    ¬ HasCutVertex A R C → IHBelowD ι κ (gsize A R C) → C1Thr A R C → IHBoundD A R C cStar

section Reduce

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

/-- The thread step in the transposed orientation. -/
theorem C1ThrStepD.transpose (h : C1ThrStepD κ ι) {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}
    (h01 : ZeroOneOn A R C) (hC4 : ¬ C4FreeOn A R C) (hconn : IsConn A R C)
    (hnm : ¬ IsMemberPartD A R C) (hf : ¬ IsFormerMemberPart A R C) (hnc : NoContain A R C)
    (hbal : R.card = C.card) (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v)
    (hbr : ¬ HasBridge A R C) (hcv : ¬ HasCutVertex A R C) (IH : IHBelowD ι κ (gsize A R C))
    (hth : C1Thr (fun j i => A i j) C R) : IHBoundD A R C cStar := by
  refine IHBoundD_transpose.1 (h (fun j i => A i j) C R h01.transpose (fun h4 => hC4 ?_)
    hconn.transpose (fun h' => hnm (isMemberPartD_transpose.1 h'))
    (fun h' => hf (isFormerMemberPart_transpose.1 h')) hnc.transpose hbal.symm ?_
    (fun h' => hbr (hasBridge_transpose.1 h')) (fun h' => hcv (hasCutVertex_transpose.1 h'))
    (by rw [gsize_transpose]; exact IH.transpose) hth)
  · exact h4.transpose
  · intro w hw
    have := hmin w.swap (mem_vset_swap.1 (by rw [Sum.swap_swap]; exact hw))
    rwa [← vdeg_swap, Sum.swap_swap] at this

/-- **`ConnStepD` from the thread step**: after R⊆, P1, P3, C1 and the 𝒞₂ step, cycles have no
4-cycle and loops make a cut vertex, so only threads with distinct ends are left. -/
theorem connStepD_of_thr (h : C1ThrStepD ι κ) (h' : C1ThrStepD κ ι) : ConnStepD ι κ :=
  connStepD_of_c1_2conn fun A R C h01 hC4 hconn hnm hf hlow hnc hbal hmin hbr hcv IH => by
    obtain ⟨v, hv, hd⟩ : ∃ v ∈ vset R C, vdeg A R C v = 2 := by
      rcases hlow with ⟨i, hi, hd⟩ | ⟨j, hj, hd⟩
      · exact ⟨.inl i, inl_mem_disjSum.mpr hi, le_antisymm hd (hmin _ (inl_mem_disjSum.mpr hi))⟩
      · exact ⟨.inr j, inr_mem_disjSum.mpr hj, le_antisymm hd (hmin _ (inr_mem_disjSum.mpr hj))⟩
    rcases c1_coverage h01 hconn hmin hv hd with hcase | hcase
    · rcases hcase.thread_or_cycle with hth | ⟨rs, cs, m, hl, hR, -⟩
      · cases hth with
        | loop rs cs m hl ha => exact absurd (hl.hasCutVertex ha) hcv
        | odd rs cs m ho ha hb =>
          exact h A R C h01 hC4 hconn hnm hf hnc hbal hmin hbr hcv IH (C1Thr.odd rs cs m ho ha hb)
        | even rs cs m he ha hb =>
          exact h A R C h01 hC4 hconn hnm hf hnc hbal hmin hbr hcv IH (C1Thr.even rs cs m he ha hb)
      · exact absurd (hl.c4free_of_cycle h01 hnc hR) hC4
    · rcases hcase.thread_or_cycle with hth | ⟨rs, cs, m, hl, hR, -⟩
      · cases hth with
        | loop rs cs m hl ha =>
          exact absurd (hasCutVertex_transpose.1 (hl.hasCutVertex ha)) hcv
        | odd rs cs m ho ha hb =>
          exact h'.transpose h01 hC4 hconn hnm hf hnc hbal hmin hbr hcv IH
            (C1Thr.odd rs cs m ho ha hb)
        | even rs cs m he ha hb =>
          exact h'.transpose h01 hC4 hconn hnm hf hnc hbal hmin hbr hcv IH
            (C1Thr.even rs cs m he ha hb)
      · exact absurd (hl.c4free_of_cycle h01.transpose hnc.transpose hR).transpose hC4

end Reduce

/-- **The determinant theorem from the 2-connected thread step** (`C1ThrStepD`). -/
theorem theoremDet_of_thrStep
    (h : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1ThrStepD ι κ) : TheoremDet :=
  theoremDet_of_connStepD fun ι κ _ _ => connStepD_of_thr (h ι κ) (h κ ι)

/-- **The Bruhn–Rautenbach conjecture from the 2-connected thread step** (`C1ThrStepD`). -/
theorem brConjecture_of_thrStep
    (h : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1ThrStepD ι κ) : BRConjecture :=
  brConjecture_of_theoremDet (theoremDet_of_thrStep h)

end ABW
