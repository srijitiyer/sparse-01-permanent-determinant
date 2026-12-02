import ABWDetClosure5
import ABWDetThick

/-!
# P4\* for `|det|`, part 3: the gadget checks of `E12`–`E15` (closure file), and completeness

`native_decide` checks of `CutCheckZ` for `E12`, `E13`, `E14` and `E15` (two endpoints, bound
`0.91`; the values are `≤ 0.85911`), then `cutCheckZ_members`: every admitted member of `E_det`
(`pjZDOfSize`) passes `CutCheckZ` with `pjNblk` endpoints and a bound `≤ 1`.
-/

open Finset

namespace ABW

namespace CutGadget

theorem cutCheckZ_E12 : CutCheckZ E12 2 (91 / 100) := by native_decide
theorem cutCheckZ_E13 : CutCheckZ E13 2 (91 / 100) := by native_decide
theorem cutCheckZ_E14 : CutCheckZ E14 2 (91 / 100) := by native_decide
theorem cutCheckZ_E15 : CutCheckZ E15 2 (91 / 100) := by native_decide

/-- **Every admitted member of `E_det` passes the determinant P4\* check** with `pjNblk` endpoints
and a bound `≤ 1`. -/
theorem cutCheckZ_members : ∀ n (G : Matrix (Fin n) (Fin n) ℕ), G ∈ pjZDOfSize n →
    ∃ bound : ℚ, bound ≤ 1 ∧ CutCheckZ G (PairJoin.pjNblk n) bound := by
  intro n G hG
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n <;> simp only [pjZDOfSize, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hG
    · subst hG; exact ⟨_, by norm_num, cutCheckZ_E02⟩
    · subst hG; exact ⟨_, by norm_num, cutCheckZ_E03⟩
    · rcases hG with rfl | rfl | rfl | rfl
      · exact ⟨_, by norm_num, cutCheckZ_E06⟩
      · exact ⟨_, by norm_num, cutCheckZ_E07⟩
      · exact ⟨_, by norm_num, cutCheckZ_E08⟩
      · exact ⟨_, by norm_num, cutCheckZ_E16⟩
    · rcases hG with rfl | rfl
      · exact ⟨_, by norm_num, cutCheckZ_E09⟩
      · exact ⟨_, by norm_num, cutCheckZ_E11⟩
    · rcases hG with rfl | rfl | rfl
      · exact ⟨_, by norm_num, cutCheckZ_E12⟩
      · exact ⟨_, by norm_num, cutCheckZ_E13⟩
      · exact ⟨_, by norm_num, cutCheckZ_E14⟩
    · subst hG; exact ⟨_, by norm_num, cutCheckZ_E15⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    simp [pjZDOfSize] at hG

end CutGadget

end ABW
