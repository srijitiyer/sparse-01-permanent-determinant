import ABWDetStepT2
import ABWDetClosure4

/-!
# Milestone 8, tenth part: the T2 frames (`c1T2FrameD`)

The hypothesis `C1T2FrameD` of `ABWDetStepT2`: a T2 configuration whose inner grandchild
`G_u = H - x₁ - y - p₀ - u` is a member part of `E_det`. By `t2_frameD` (`ABWDetClosure4`, the T2
frame closure: 90 frames, 10 without containment, none exceptional, worst `0.75039 c*`) such an
`H` has `|det H| ≤ c* Ψ(H)` or is a member part, which the step excludes.

`theoremDet_of_res₅`, `brConjecture_of_res₅`: the determinant theorem and the conjecture from P4\*
and T1 alone.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

/-- **The T2 frames for `|det|`.** -/
theorem c1T2FrameD {ι κ : Type} [DecidableEq ι] [DecidableEq κ] : C1T2FrameD ι κ := by
  intro A R C h01 _ _ hnm _ hnc _ _ _ _ _ _ _ rs cs h hadj ha hb hhigh u hu hm
  have hR0 : rs 0 ∈ R := h.mem_r 0 (by omega)
  have hC0 : cs 0 ∈ C := h.mem_c 0 (by omega)
  have hr1img : rs 1 ∈ (Ico 0 2).image rs := mem_image_Ico 0 2 (by omega) (by omega)
  have hr0img : rs 0 ∈ (Ico 0 2).image rs := mem_image_Ico 0 2 (by omega) (by omega)
  have hc₀ : ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)).card = 2 := by
    have := h.card_N₀ hadj; rw [ha] at this; exact this
  obtain ⟨u₀, u₁, hu01, hN₀⟩ := card_eq_two.mp hc₀
  have hmemN₀ : ∀ v ∈ ({u₀, u₁} : Finset ι), v ∈ R \ (Ico 0 2).image rs ∧ A v (cs 0) = 1 := by
    intro v hv
    rw [← hN₀] at hv
    obtain ⟨hv1, hv2⟩ := mem_filter.mp hv
    exact ⟨hv1, by have := h01 v (mem_sdiff.mp hv1).1 (cs 0) hC0; omega⟩
  have hdeg₀ : ∀ v ∈ ({u₀, u₁} : Finset ι), 4 ≤ rdeg A C v := fun v hv =>
    hhigh _ (List.mem_append_left _ (mem_degList.mpr ⟨v, by rw [hN₀]; exact hv, rfl⟩))
  have mu₀ : u₀ ∈ ({u₀, u₁} : Finset ι) := by simp
  have mu₁ : u₁ ∈ ({u₀, u₁} : Finset ι) := by simp
  have hu₀R : u₀ ∈ R := (mem_sdiff.mp (hmemN₀ u₀ mu₀).1).1
  have hu₁R : u₁ ∈ R := (mem_sdiff.mp (hmemN₀ u₁ mu₁).1).1
  have hu₀t : u₀ ∉ (Ico 0 2).image rs := (mem_sdiff.mp (hmemN₀ u₀ mu₀).1).2
  have hu₁t : u₁ ∉ (Ico 0 2).image rs := (mem_sdiff.mp (hmemN₀ u₁ mu₁).1).2
  have hu₀0 : u₀ ≠ rs 0 := fun e => hu₀t (e ▸ hr0img)
  have hu₁0 : u₁ ≠ rs 0 := fun e => hu₁t (e ▸ hr0img)
  have hu₀1 : u₀ ≠ rs 1 := fun e => hu₀t (e ▸ hr1img)
  have hu₁1 : u₁ ≠ rs 1 := fun e => hu₁t (e ▸ hr1img)
  have hu₀p : A u₀ (cs 0) ≠ 0 := by rw [(hmemN₀ u₀ mu₀).2]; norm_num
  have hu₁p : A u₁ (cs 0) ≠ 0 := by rw [(hmemN₀ u₁ mu₁).2]; norm_num
  have hnbr : ∀ i ∈ R, A i (cs 0) ≠ 0 → i = rs 0 ∨ i = u₀ ∨ i = u₁ := by
    intro i hi hA
    by_cases hit : i ∈ (Ico 0 2).image rs
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hit
      have hk2 : k < 2 := by simp at hk; omega
      interval_cases k
      · exact Or.inl rfl
      · exact absurd hadj hA
    · have : i ∈ ({u₀, u₁} : Finset ι) := by
        rw [← hN₀]; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi, hit⟩, hA⟩
      rcases mem_insert.mp this with e | e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (mem_singleton.mp e))
  have hnbr' : ∀ i ∈ R, A i (cs 0) ≠ 0 → i = rs 0 ∨ i = u₁ ∨ i = u₀ := fun i hi hA => by
    rcases hnbr i hi hA with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr e)
    · exact Or.inr (Or.inl e)
  -- the further neighbours of `q` have degree `≥ 4`
  have hdN : ∀ j ∈ C, j ≠ cs 1 → j ≠ cs 0 → A (rs 1) j ≠ 0 → 4 ≤ cdeg A R j := by
    intro j hj h1 h0 hA
    refine hhigh _ (List.mem_append_right _ (mem_degList.mpr ⟨j, mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨hj, fun hh => ?_⟩, hA⟩, rfl⟩))
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hh
    have hk2 : k < 2 := by simp at hk; omega
    interval_cases k
    · exact h0 rfl
    · exact h1 rfl
  rw [hN₀] at hu
  rcases mem_insert.mp hu with rfl | hu'
  · rcases t2_frameD h01 hnc h hadj hu₀R hu₁R hu01 hu₀0 hu₀1 hu₁0 hu₀p hu₁p (hdeg₀ _ mu₀)
        (hdeg₀ _ mu₁) hb hdN hnbr hm with h' | h'
    · exact h'
    · exact absurd h' hnm
  · rw [mem_singleton.mp hu'] at hm
    rcases t2_frameD h01 hnc h hadj hu₁R hu₀R hu01.symm hu₁0 hu₁1 hu₀0 hu₁p hu₀p (hdeg₀ _ mu₁)
        (hdeg₀ _ mu₀) hb hdN hnbr' hm with h' | h'
    · exact h'
    · exact absurd h' hnm

/-- **The determinant theorem from P4\* and T1.** -/
theorem theoremDet_of_res₅
    (hP4 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], P4StepD ι κ)
    (hT1 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1T1ResD ι κ) : TheoremDet :=
  theoremDet_of_res₄ hP4 hT1 fun _ _ _ _ => c1T2FrameD

/-- **The Bruhn–Rautenbach conjecture from P4\* and T1.** -/
theorem brConjecture_of_res₅
    (hP4 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], P4StepD ι κ)
    (hT1 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1T1ResD ι κ) : BRConjecture :=
  brConjecture_of_theoremDet (theoremDet_of_res₅ hP4 hT1)

end ABW
