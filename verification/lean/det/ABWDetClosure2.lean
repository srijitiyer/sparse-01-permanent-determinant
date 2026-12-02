import ABWDetClosure

/-!
# Milestone 7 for `|det|`: frame closures, part 2 (path frames, small attachments)

**The path frame** `pathFrame X S0 S1` of `ABWClosure6`: four new vertices, a column `y₀`
(adjacent to the rows `S0` of `X`), a row `x₁`, a column `y₂` and a row `x₃` (adjacent to the
columns `S1` of `X`), forming the path `y₀ - x₁ - y₂ - x₃`. The cases:
* `L = 2`, child `X₂ = H - P - p₀ - q`: ends of degree `|S0| + 1`, `|S1| + 1`;
* `L = 3`, child `H - P - p₀`: `|S1| = 1`;
* `L = 4` with adjacent ends, child `H - P`: `|S0| = |S1| = 1`.

**Only `1 ≤ |S0|, |S1| ≤ 3` is checked.** The margins with `h ≤ hE` close every other case
(`runs/lean_support/e16margin.py`): for `L = 2` with `X₂` exceptional only the end degrees
`(3,3)` and `(4,4)` need a frame, `L = 3` never does, and `L = 4` only with adjacent ends.

Counts (`detframes.py path 3 3`), both orientations of the 14 members of `E_det`: 53,350 frames,
27,084 without containment, 26 exceptional, all isomorphic to members (the `C₆` frames with a
4-cycle are `E16`); the worst non-exceptional ratio is `0.98463`.

This file has the checks for every member except `E15`; `ABWDetClosure3` has `E15` and the
completeness theorems.
-/

open Matrix Finset

namespace ABW

/-- The number of indices in a set. -/
def cntB {m : ℕ} (S : Fin m → Bool) : ℕ := (List.finRange m).countP S

/-- The check of the path frames of `X` with `1 ≤ |S0|, |S1| ≤ 3`. -/
def PathClosedD {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (certs : List (IsoCert (m + 2))) : Prop :=
  ∀ a b : Fin (2 ^ m), 1 ≤ cntB (bitsOf (m := m) a.1) → cntB (bitsOf (m := m) a.1) ≤ 3 →
    1 ≤ cntB (bitsOf (m := m) b.1) → cntB (bitsOf (m := m) b.1) ≤ 3 →
      FrameOKD certs (arrMat (m + 2) (toArr (pathFrame X (bitsOf a.1) (bitsOf b.1))))

instance {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (certs : List (IsoCert (m + 2))) :
    Decidable (PathClosedD X certs) := by
  unfold PathClosedD; infer_instance

/-! #### The checks (`native_decide`), both orientations, all members but `E15` -/

/-- The path frames of `E01` (1 frames, 1 without containment, 1 exceptional). -/
theorem pathClosedD_E01 : PathClosedD E01 [⟨E02, ![0, 2, 1], ![0, 1, 2], false⟩] := by
  native_decide

/-- The path frames of `E01ᵀ` (1 frames, 1 without containment, 1 exceptional). -/
theorem pathClosedD_E01T : PathClosedD E01ᵀ [⟨E02, ![0, 2, 1], ![0, 1, 2], false⟩] := by
  native_decide

/-- The path frames of `E02` (49 frames, 22 without containment, 6 exceptional). -/
theorem pathClosedD_E02 : PathClosedD E02 [⟨E16, ![0, 1, 3, 2, 4], ![0, 2, 3, 1, 4], false⟩, ⟨E16, ![1, 0, 3, 2, 4], ![0, 3, 2, 1, 4], false⟩, ⟨E16, ![1, 3, 0, 2, 4], ![3, 0, 2, 1, 4], false⟩, ⟨E16, ![0, 4, 2, 3, 1], ![0, 1, 4, 2, 3], false⟩, ⟨E16, ![0, 2, 4, 3, 1], ![1, 0, 4, 2, 3], false⟩, ⟨E16, ![2, 0, 4, 3, 1], ![1, 4, 0, 2, 3], false⟩] := by
  native_decide

/-- The path frames of `E02ᵀ` (49 frames, 22 without containment, 6 exceptional). -/
theorem pathClosedD_E02T : PathClosedD E02ᵀ [⟨E16, ![0, 1, 3, 2, 4], ![0, 2, 3, 1, 4], false⟩, ⟨E16, ![1, 0, 3, 2, 4], ![0, 3, 2, 1, 4], false⟩, ⟨E16, ![1, 3, 0, 2, 4], ![3, 0, 2, 1, 4], false⟩, ⟨E16, ![0, 4, 2, 3, 1], ![0, 1, 4, 2, 3], false⟩, ⟨E16, ![0, 2, 4, 3, 1], ![1, 0, 4, 2, 3], false⟩, ⟨E16, ![2, 0, 4, 3, 1], ![1, 4, 0, 2, 3], false⟩] := by
  native_decide

/-- The path frames of `E03` (196 frames, 93 without containment, 3 exceptional). -/
theorem pathClosedD_E03 : PathClosedD E03 [⟨E11, ![0, 3, 4, 1, 5, 2], ![1, 0, 3, 4, 2, 5], false⟩, ⟨E11, ![3, 0, 4, 1, 5, 2], ![1, 3, 0, 4, 2, 5], false⟩, ⟨E11, ![4, 3, 0, 1, 5, 2], ![1, 4, 3, 0, 2, 5], false⟩] := by
  native_decide

/-- The path frames of `E03ᵀ` (196 frames, 93 without containment, 3 exceptional). -/
theorem pathClosedD_E03T : PathClosedD E03ᵀ [⟨E11, ![1, 0, 4, 3, 5, 2], ![0, 4, 3, 1, 2, 5], false⟩, ⟨E11, ![1, 3, 0, 4, 5, 2], ![3, 0, 4, 1, 2, 5], false⟩, ⟨E11, ![1, 3, 4, 0, 5, 2], ![3, 4, 0, 1, 2, 5], false⟩] := by
  native_decide

/-- The path frames of `E05` (196 frames, 84 without containment, 2 exceptional). -/
theorem pathClosedD_E05 : PathClosedD E05 [⟨E09, ![1, 0, 2, 5, 4, 3], ![0, 3, 1, 4, 2, 5], false⟩, ⟨E11, ![3, 0, 4, 1, 2, 5], ![1, 3, 2, 4, 0, 5], false⟩] := by
  native_decide

/-- The path frames of `E05ᵀ` (196 frames, 84 without containment, 2 exceptional). -/
theorem pathClosedD_E05T : PathClosedD E05ᵀ [⟨E09, ![0, 3, 2, 4, 5, 1], ![1, 0, 2, 5, 4, 3], false⟩, ⟨E11, ![1, 3, 2, 4, 5, 0], ![3, 0, 4, 1, 5, 2], false⟩] := by
  native_decide

/-- The path frames of `E06` (625 frames, 327 without containment, 0 exceptional). -/
theorem pathClosedD_E06 : PathClosedD E06 [] := by
  native_decide

/-- The path frames of `E06ᵀ` (625 frames, 327 without containment, 0 exceptional). -/
theorem pathClosedD_E06T : PathClosedD E06ᵀ [] := by
  native_decide

/-- The path frames of `E07` (625 frames, 324 without containment, 0 exceptional). -/
theorem pathClosedD_E07 : PathClosedD E07 [] := by
  native_decide

/-- The path frames of `E07ᵀ` (625 frames, 324 without containment, 0 exceptional). -/
theorem pathClosedD_E07T : PathClosedD E07ᵀ [] := by
  native_decide

/-- The path frames of `E08` (625 frames, 316 without containment, 1 exceptional). -/
theorem pathClosedD_E08 : PathClosedD E08 [⟨E13, ![2, 0, 3, 1, 6, 4, 5], ![0, 4, 2, 5, 3, 1, 6], false⟩] := by
  native_decide

/-- The path frames of `E08ᵀ` (625 frames, 316 without containment, 1 exceptional). -/
theorem pathClosedD_E08T : PathClosedD E08ᵀ [⟨E13, ![0, 3, 2, 5, 4, 6, 1], ![1, 0, 3, 2, 6, 5, 4], true⟩] := by
  native_decide

/-- The path frames of `E16` (625 frames, 309 without containment, 0 exceptional). -/
theorem pathClosedD_E16 : PathClosedD E16 [] := by
  native_decide

/-- The path frames of `E16ᵀ` (625 frames, 309 without containment, 0 exceptional). -/
theorem pathClosedD_E16T : PathClosedD E16ᵀ [] := by
  native_decide

/-- The path frames of `E09` (1681 frames, 724 without containment, 0 exceptional). -/
theorem pathClosedD_E09 : PathClosedD E09 [] := by
  native_decide

/-- The path frames of `E09ᵀ` (1681 frames, 724 without containment, 0 exceptional). -/
theorem pathClosedD_E09T : PathClosedD E09ᵀ [] := by
  native_decide

/-- The path frames of `E11` (1681 frames, 828 without containment, 0 exceptional). -/
theorem pathClosedD_E11 : PathClosedD E11 [] := by
  native_decide

/-- The path frames of `E11ᵀ` (1681 frames, 828 without containment, 0 exceptional). -/
theorem pathClosedD_E11T : PathClosedD E11ᵀ [] := by
  native_decide

/-- The path frames of `E12` (3969 frames, 2201 without containment, 0 exceptional). -/
theorem pathClosedD_E12 : PathClosedD E12 [] := by
  native_decide

/-- The path frames of `E12ᵀ` (3969 frames, 2201 without containment, 0 exceptional). -/
theorem pathClosedD_E12T : PathClosedD E12ᵀ [] := by
  native_decide

/-- The path frames of `E13` (3969 frames, 1908 without containment, 0 exceptional). -/
theorem pathClosedD_E13 : PathClosedD E13 [] := by
  native_decide

/-- The path frames of `E13ᵀ` (3969 frames, 1908 without containment, 0 exceptional). -/
theorem pathClosedD_E13T : PathClosedD E13ᵀ [] := by
  native_decide

/-- The path frames of `E14` (3969 frames, 1978 without containment, 0 exceptional). -/
theorem pathClosedD_E14 : PathClosedD E14 [] := by
  native_decide

/-- The path frames of `E14ᵀ` (3969 frames, 1978 without containment, 0 exceptional). -/
theorem pathClosedD_E14T : PathClosedD E14ᵀ [] := by
  native_decide

end ABW
