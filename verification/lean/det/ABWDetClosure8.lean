import ABWDetClosure4

/-!
# Milestone 7 for `|det|`: frame closures, part 8 (the T1 frames)

**The T1 configuration.** An odd thread `p - x - q` (`L = 1`, `x` a row of degree 2) whose ends
`p`, `q` (columns) have degree 3; `N(p) = {x, u₀, u₁}`, `N(q) = {x, w₀, w₁}`, and at least three of
`u₀, u₁, w₀, w₁` have degree `≥ 4`. The inner expansion of `X₁ = H - x - p` at `q` has the
grandchildren `G_w = H - x - p - q - w` (`w ∈ {w₀, w₁}`, `w'` the other one). When `G_w` is itself
a member part of `E_det`, `H` is a **T1 frame**: `G_w` plus the rows `x`, `w` and the columns `p`,
`q`.

**The frame** is the permanent's `t12Frame X Sp sq W` (`ABWClosure8`), with `|Sp| = 2`: new rows
`x` and `w`, new columns `p` and `q`; `x ∼ p, q`, `w ∼ q`; the column `p` is adjacent to the two rows
`Sp = {u₀, u₁}` of `X`, the column `q` to the row `sq = w'`, and `w` to the columns `W` (the further
neighbours of `w`). No containment gives `w ≁ p` and `u ≠ w'` (`N(x) = {p, q}`).

**The check** `T1ClosedD X certs` runs over `Sp = {i₀, i₁}` (`i₀ < i₁`), `sq ∉ Sp` and nonempty
`W` (bitmask) with the degree filter of the T1 configuration (**HIGH3**), read off `X` and `W`: at
least three of `deg u₀ = rowDeg X i₀ + 1`, `deg u₁ = rowDeg X i₁ + 1`, `deg w' = rowDeg X sq + 1`,
`deg w = |W| + 1` are `≥ 4`. The filter inside `FrameOKD` is no containment (`NoContainM`); there is
no `C₄` filter and no certificate is needed.

Counts (`runs/lean_support/t1/t1frames.py`, which mirrors this definition), both orientations of
the 14 members of `E_det`: **21,813 frames, 4,674 without containment, none exceptional**; the worst
ratio is `|det| ≤ 0.68365 c* Ψ` (an `E13` frame). Only `E07`, `E16`, `E11`, `E12`, `E13`, `E14`,
`E15` (with their transposes, except `E13ᵀ`) have frames: the others have fewer than two rows of
degree `≥ 3`. The same family, with the roles of `p` and `q` exchanged, covers the grandchildren
`H - x - q - p - u` of the other child.

This file has the checks for every member except `E15`; `ABWDetClosure9` has `E15` and the
completeness over `E_det`.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace ABW

/-! ### The check -/

/-- **The check of the T1 frames of `X`**: `Sp = {i₀, i₁}` (`i₀ < i₁`), `sq ∉ Sp`, `W` nonempty,
and at least three of `rowDeg X i₀ + 1`, `rowDeg X i₁ + 1`, `rowDeg X sq + 1`, `|W| + 1` at
least 4. -/
def T1ClosedD {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (certs : List (IsoCert (m + 2))) : Prop :=
  ∀ i₀ i₁ sq : Fin m, i₀ < i₁ → sq ≠ i₀ → sq ≠ i₁ → ∀ s : Fin (2 ^ m),
    1 ≤ cntB (bitsOf (m := m) s.1) →
    3 ≤ isHigh (rowDeg X i₀ + 1) + isHigh (rowDeg X i₁ + 1) + isHigh (rowDeg X sq + 1) +
      isHigh (cntB (bitsOf (m := m) s.1) + 1) →
    FrameOKD certs (arrMat (m + 2) (toArr
      (t12Frame X (fun i => i == i₀ || i == i₁) sq (bitsOf s.1))))

instance {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (certs : List (IsoCert (m + 2))) :
    Decidable (T1ClosedD X certs) := by
  unfold T1ClosedD; infer_instance

/-! #### The checks (`native_decide`), both orientations, every member of `E_det` but `E15` -/

/-- The T1 frames of `E01` (0 frames). -/
theorem t1ClosedD_E01 : T1ClosedD E01 [] := by native_decide
/-- The T1 frames of `E01ᵀ` (0 frames). -/
theorem t1ClosedD_E01T : T1ClosedD E01ᵀ [] := by native_decide
/-- The T1 frames of `E02` (0 frames). -/
theorem t1ClosedD_E02 : T1ClosedD E02 [] := by native_decide
/-- The T1 frames of `E02ᵀ` (0 frames). -/
theorem t1ClosedD_E02T : T1ClosedD E02ᵀ [] := by native_decide
/-- The T1 frames of `E03` (0 frames). -/
theorem t1ClosedD_E03 : T1ClosedD E03 [] := by native_decide
/-- The T1 frames of `E03ᵀ` (0 frames). -/
theorem t1ClosedD_E03T : T1ClosedD E03ᵀ [] := by native_decide
/-- The T1 frames of `E05` (0 frames). -/
theorem t1ClosedD_E05 : T1ClosedD E05 [] := by native_decide
/-- The T1 frames of `E05ᵀ` (0 frames). -/
theorem t1ClosedD_E05T : T1ClosedD E05ᵀ [] := by native_decide
/-- The T1 frames of `E06` (0 frames). -/
theorem t1ClosedD_E06 : T1ClosedD E06 [] := by native_decide
/-- The T1 frames of `E06ᵀ` (0 frames). -/
theorem t1ClosedD_E06T : T1ClosedD E06ᵀ [] := by native_decide
/-- The T1 frames of `E07` (144 frames, 33 without containment, 0 exceptional). -/
theorem t1ClosedD_E07 : T1ClosedD E07 [] := by native_decide
/-- The T1 frames of `E07ᵀ` (144 frames, 33 without containment, 0 exceptional). -/
theorem t1ClosedD_E07T : T1ClosedD E07ᵀ [] := by native_decide
/-- The T1 frames of `E08` (0 frames). -/
theorem t1ClosedD_E08 : T1ClosedD E08 [] := by native_decide
/-- The T1 frames of `E08ᵀ` (0 frames). -/
theorem t1ClosedD_E08T : T1ClosedD E08ᵀ [] := by native_decide
/-- The T1 frames of `E16` (144 frames, 26 without containment, 0 exceptional). -/
theorem t1ClosedD_E16 : T1ClosedD E16 [] := by native_decide
/-- The T1 frames of `E16ᵀ` (144 frames, 26 without containment, 0 exceptional). -/
theorem t1ClosedD_E16T : T1ClosedD E16ᵀ [] := by native_decide
/-- The T1 frames of `E09` (0 frames). -/
theorem t1ClosedD_E09 : T1ClosedD E09 [] := by native_decide
/-- The T1 frames of `E09ᵀ` (0 frames). -/
theorem t1ClosedD_E09T : T1ClosedD E09ᵀ [] := by native_decide
/-- The T1 frames of `E11` (504 frames, 98 without containment, 0 exceptional). -/
theorem t1ClosedD_E11 : T1ClosedD E11 [] := by native_decide
/-- The T1 frames of `E11ᵀ` (504 frames, 98 without containment, 0 exceptional). -/
theorem t1ClosedD_E11T : T1ClosedD E11ᵀ [] := by native_decide
/-- The T1 frames of `E12` (3,945 frames, 934 without containment, 0 exceptional). -/
theorem t1ClosedD_E12 : T1ClosedD E12 [] := by native_decide
/-- The T1 frames of `E12ᵀ` (3,945 frames, 934 without containment, 0 exceptional). -/
theorem t1ClosedD_E12T : T1ClosedD E12ᵀ [] := by native_decide
/-- The T1 frames of `E13` (1,485 frames, 306 without containment, 0 exceptional). -/
theorem t1ClosedD_E13 : T1ClosedD E13 [] := by native_decide
/-- The T1 frames of `E13ᵀ` (0 frames). -/
theorem t1ClosedD_E13T : T1ClosedD E13ᵀ [] := by native_decide
/-- The T1 frames of `E14` (1,485 frames, 265 without containment, 0 exceptional). -/
theorem t1ClosedD_E14 : T1ClosedD E14 [] := by native_decide
/-- The T1 frames of `E14ᵀ` (1,485 frames, 301 without containment, 0 exceptional). -/
theorem t1ClosedD_E14T : T1ClosedD E14ᵀ [] := by native_decide

end ABW
