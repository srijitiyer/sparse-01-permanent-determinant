import ABWDetPJ

/-!
# P4\* for `|det|`, part 5: joins of two members (closure file)

`native_decide` checks of `PJAllD` (`ABWDetPJ`) for every admitted member of `E_det` as the side
`Z` (`C₆ = E02` with three outside endpoints, the others with two), against every member of `E_det`
in both orientations. The certificates (to `E11`, `E12`) were found with `networkx` by
`runs/lean_support/pairjoin_lean.py E02 E03 --lean`, which mirrors the check.

Counts (`pairjoin_lean.py`): 4,251,944 frames; the frames satisfying the hypotheses with an
exceptional permanent are 300 (`Z = C₆`: 216, `Z = θ(3,3,3)`: 84, of order 6–8); 108 of them are
exceptional for `|det|`, all isomorphic to `E11` or `E12` (certificates), and 192 have
`h_det ≤ c*` (the exact fallback). For the other ten admitted members no frame satisfying the
hypotheses has an exceptional permanent.

* `pjAllD_members`: every admitted member is checked.
-/

open Matrix Finset

namespace ABW

namespace PairJoin

/-- The certificates for the joins of `E02` with members of order `m` (determinant). -/
def pjCertsD_E02 : (m : ℕ) → List (IsoCert (3 + m))
  | 3 => [⟨E11, ![1, 3, 4, 0, 2, 5], ![3, 4, 1, 0, 2, 5], false⟩,
      ⟨E11, ![1, 3, 4, 2, 0, 5], ![3, 4, 1, 0, 5, 2], false⟩,
      ⟨E11, ![0, 2, 5, 4, 3, 1], ![0, 2, 5, 1, 4, 3], false⟩,
      ⟨E11, ![0, 5, 2, 4, 3, 1], ![2, 0, 5, 1, 4, 3], false⟩,
      ⟨E11, ![1, 3, 4, 0, 5, 2], ![3, 4, 1, 2, 0, 5], false⟩,
      ⟨E11, ![0, 2, 5, 4, 1, 3], ![0, 2, 5, 4, 1, 3], false⟩,
      ⟨E11, ![0, 5, 2, 4, 1, 3], ![2, 0, 5, 4, 1, 3], false⟩,
      ⟨E11, ![1, 3, 4, 2, 5, 0], ![3, 4, 1, 5, 0, 2], false⟩,
      ⟨E11, ![0, 2, 5, 1, 4, 3], ![0, 2, 5, 4, 3, 1], false⟩,
      ⟨E11, ![0, 5, 2, 1, 4, 3], ![2, 0, 5, 4, 3, 1], false⟩,
      ⟨E11, ![1, 3, 4, 5, 0, 2], ![3, 4, 1, 2, 5, 0], false⟩,
      ⟨E11, ![1, 3, 4, 5, 2, 0], ![3, 4, 1, 5, 2, 0], false⟩,
      ⟨E11, ![3, 1, 4, 0, 2, 5], ![3, 1, 4, 0, 2, 5], false⟩,
      ⟨E11, ![3, 1, 4, 2, 0, 5], ![3, 1, 4, 0, 5, 2], false⟩,
      ⟨E11, ![2, 0, 5, 4, 3, 1], ![0, 5, 2, 1, 4, 3], false⟩,
      ⟨E11, ![5, 0, 2, 4, 3, 1], ![2, 5, 0, 1, 4, 3], false⟩,
      ⟨E11, ![3, 1, 4, 0, 5, 2], ![3, 1, 4, 2, 0, 5], false⟩,
      ⟨E11, ![2, 0, 5, 4, 1, 3], ![0, 5, 2, 4, 1, 3], false⟩,
      ⟨E11, ![5, 0, 2, 4, 1, 3], ![2, 5, 0, 4, 1, 3], false⟩,
      ⟨E11, ![3, 1, 4, 2, 5, 0], ![3, 1, 4, 5, 0, 2], false⟩,
      ⟨E11, ![2, 0, 5, 1, 4, 3], ![0, 5, 2, 4, 3, 1], false⟩,
      ⟨E11, ![5, 0, 2, 1, 4, 3], ![2, 5, 0, 4, 3, 1], false⟩,
      ⟨E11, ![3, 1, 4, 5, 0, 2], ![3, 1, 4, 2, 5, 0], false⟩,
      ⟨E11, ![3, 1, 4, 5, 2, 0], ![3, 1, 4, 5, 2, 0], false⟩,
      ⟨E11, ![4, 3, 1, 0, 2, 5], ![1, 4, 3, 0, 2, 5], false⟩,
      ⟨E11, ![4, 3, 1, 2, 0, 5], ![1, 4, 3, 0, 5, 2], false⟩,
      ⟨E11, ![2, 5, 0, 4, 3, 1], ![5, 0, 2, 1, 4, 3], false⟩,
      ⟨E11, ![5, 2, 0, 4, 3, 1], ![5, 2, 0, 1, 4, 3], false⟩,
      ⟨E11, ![4, 3, 1, 0, 5, 2], ![1, 4, 3, 2, 0, 5], false⟩,
      ⟨E11, ![2, 5, 0, 4, 1, 3], ![5, 0, 2, 4, 1, 3], false⟩,
      ⟨E11, ![5, 2, 0, 4, 1, 3], ![5, 2, 0, 4, 1, 3], false⟩,
      ⟨E11, ![4, 3, 1, 2, 5, 0], ![1, 4, 3, 5, 0, 2], false⟩,
      ⟨E11, ![2, 5, 0, 1, 4, 3], ![5, 0, 2, 4, 3, 1], false⟩,
      ⟨E11, ![5, 2, 0, 1, 4, 3], ![5, 2, 0, 4, 3, 1], false⟩,
      ⟨E11, ![4, 3, 1, 5, 0, 2], ![1, 4, 3, 2, 5, 0], false⟩,
      ⟨E11, ![4, 3, 1, 5, 2, 0], ![1, 4, 3, 5, 2, 0], false⟩]
  | 4 => [⟨E12, ![1, 3, 4, 0, 6, 5, 2], ![3, 4, 1, 2, 0, 6, 5], false⟩,
      ⟨E12, ![1, 3, 4, 6, 0, 5, 2], ![3, 4, 1, 2, 6, 0, 5], false⟩,
      ⟨E12, ![1, 3, 4, 6, 5, 0, 2], ![3, 4, 1, 2, 6, 5, 0], false⟩,
      ⟨E12, ![5, 2, 6, 0, 4, 3, 1], ![5, 2, 6, 1, 0, 4, 3], false⟩,
      ⟨E12, ![5, 2, 6, 4, 0, 3, 1], ![5, 2, 6, 1, 4, 0, 3], false⟩,
      ⟨E12, ![5, 2, 6, 4, 3, 0, 1], ![5, 2, 6, 1, 4, 3, 0], false⟩,
      ⟨E12, ![6, 5, 2, 0, 4, 3, 1], ![2, 6, 5, 1, 0, 4, 3], false⟩,
      ⟨E12, ![6, 5, 2, 4, 0, 3, 1], ![2, 6, 5, 1, 4, 0, 3], false⟩,
      ⟨E12, ![6, 5, 2, 4, 3, 0, 1], ![2, 6, 5, 1, 4, 3, 0], false⟩,
      ⟨E12, ![1, 3, 4, 2, 0, 5, 6], ![3, 4, 1, 0, 5, 6, 2], false⟩,
      ⟨E12, ![1, 3, 4, 2, 5, 0, 6], ![3, 4, 1, 5, 0, 6, 2], false⟩,
      ⟨E12, ![1, 3, 4, 2, 6, 5, 0], ![3, 4, 1, 6, 5, 0, 2], false⟩,
      ⟨E12, ![5, 2, 6, 1, 0, 3, 4], ![5, 2, 6, 0, 3, 4, 1], false⟩,
      ⟨E12, ![5, 2, 6, 1, 3, 0, 4], ![5, 2, 6, 3, 0, 4, 1], false⟩,
      ⟨E12, ![5, 2, 6, 1, 4, 3, 0], ![5, 2, 6, 4, 3, 0, 1], false⟩,
      ⟨E12, ![6, 5, 2, 1, 0, 3, 4], ![2, 6, 5, 0, 3, 4, 1], false⟩,
      ⟨E12, ![6, 5, 2, 1, 3, 0, 4], ![2, 6, 5, 3, 0, 4, 1], false⟩,
      ⟨E12, ![6, 5, 2, 1, 4, 3, 0], ![2, 6, 5, 4, 3, 0, 1], false⟩]
  | _ => []

/-- The certificates for the joins of `E03` with members of order `m` (determinant). -/
def pjCertsD_E03 : (m : ℕ) → List (IsoCert (4 + m))
  | 3 => [⟨E12, ![0, 3, 4, 1, 6, 5, 2], ![1, 0, 3, 4, 2, 6, 5], false⟩,
      ⟨E12, ![0, 3, 4, 1, 5, 2, 6], ![1, 0, 3, 4, 5, 2, 6], false⟩,
      ⟨E12, ![0, 3, 4, 1, 2, 5, 6], ![1, 0, 3, 4, 5, 6, 2], false⟩,
      ⟨E12, ![3, 0, 4, 1, 6, 5, 2], ![1, 3, 0, 4, 2, 6, 5], false⟩,
      ⟨E12, ![3, 0, 4, 1, 5, 2, 6], ![1, 3, 0, 4, 5, 2, 6], false⟩,
      ⟨E12, ![3, 0, 4, 1, 2, 5, 6], ![1, 3, 0, 4, 5, 6, 2], false⟩,
      ⟨E12, ![4, 3, 0, 1, 6, 5, 2], ![1, 4, 3, 0, 2, 6, 5], false⟩,
      ⟨E12, ![4, 3, 0, 1, 5, 2, 6], ![1, 4, 3, 0, 5, 2, 6], false⟩,
      ⟨E12, ![4, 3, 0, 1, 2, 5, 6], ![1, 4, 3, 0, 5, 6, 2], false⟩]
  | _ => []

/-! ### The checks (`native_decide`), one per admitted member, all `R` in both orientations -/

/-- `C₆` as the side `Z`, three outside endpoints. -/
theorem pjAllD_E02 : PJAllD E02 3 pjCertsD_E02 := by native_decide

/-- `θ(3,3,3)` as the side `Z`. -/
theorem pjAllD_E03 : PJAllD E03 2 pjCertsD_E03 := by native_decide

theorem pjAllD_E06 : PJAllD E06 2 (fun _ => []) := by native_decide
theorem pjAllD_E07 : PJAllD E07 2 (fun _ => []) := by native_decide
theorem pjAllD_E08 : PJAllD E08 2 (fun _ => []) := by native_decide
theorem pjAllD_E16 : PJAllD E16 2 (fun _ => []) := by native_decide
theorem pjAllD_E09 : PJAllD E09 2 (fun _ => []) := by native_decide
theorem pjAllD_E11 : PJAllD E11 2 (fun _ => []) := by native_decide
theorem pjAllD_E12 : PJAllD E12 2 (fun _ => []) := by native_decide
theorem pjAllD_E13 : PJAllD E13 2 (fun _ => []) := by native_decide
theorem pjAllD_E14 : PJAllD E14 2 (fun _ => []) := by native_decide
theorem pjAllD_E15 : PJAllD E15 2 (fun _ => []) := by native_decide

/-- **Every admitted member of `E_det` is checked against all members** (`pjNblk` endpoints). -/
theorem pjAllD_members (n : ℕ) (G : Matrix (Fin n) (Fin n) ℕ) (hG : G ∈ pjZDOfSize n) :
    ∃ certs, PJAllD G (pjNblk n) certs := by
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n <;> simp only [pjZDOfSize, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hG
    · subst hG; exact ⟨_, pjAllD_E02⟩
    · subst hG; exact ⟨_, pjAllD_E03⟩
    · rcases hG with rfl | rfl | rfl | rfl
      exacts [⟨_, pjAllD_E06⟩, ⟨_, pjAllD_E07⟩, ⟨_, pjAllD_E08⟩, ⟨_, pjAllD_E16⟩]
    · rcases hG with rfl | rfl
      exacts [⟨_, pjAllD_E09⟩, ⟨_, pjAllD_E11⟩]
    · rcases hG with rfl | rfl | rfl
      exacts [⟨_, pjAllD_E12⟩, ⟨_, pjAllD_E13⟩, ⟨_, pjAllD_E14⟩]
    · subst hG; exact ⟨_, pjAllD_E15⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    simp [pjZDOfSize] at hG

end PairJoin

end ABW
