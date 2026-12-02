import ABWDetClosure8

/-!
# Milestone 7 for `|det|`: frame closures, part 9 (the T1 frames of `E15`)

The T1 frame checks `T1ClosedD` (`ABWDetClosure8`) for `E15` and `E15ᵀ` (3,942 frames each, 810
without containment, none exceptional), and `t1ClosedD_members`: every member of `E_det`, in both
orientations, has checked T1 frames (no certificates).
-/

open Matrix Finset

namespace ABW

/-- The T1 frames of `E15` (3,942 frames, 810 without containment, 0 exceptional). -/
theorem t1ClosedD_E15 : T1ClosedD E15 [] := by native_decide
/-- The T1 frames of `E15ᵀ` (3,942 frames, 810 without containment, 0 exceptional). -/
theorem t1ClosedD_E15T : T1ClosedD E15ᵀ [] := by native_decide

/-- Every member of `E_det`, in both orientations, has checked T1 frames. -/
theorem t1ClosedD_members : ∀ m (G : Matrix (Fin m) (Fin m) ℕ), G ∈ membersDetOfSize m →
    (∃ c, T1ClosedD G c) ∧ ∃ c, T1ClosedD Gᵀ c :=
  membersDet_rec14 ⟨⟨_, t1ClosedD_E01⟩, ⟨_, t1ClosedD_E01T⟩⟩ ⟨⟨_, t1ClosedD_E02⟩, ⟨_, t1ClosedD_E02T⟩⟩
    ⟨⟨_, t1ClosedD_E03⟩, ⟨_, t1ClosedD_E03T⟩⟩ ⟨⟨_, t1ClosedD_E05⟩, ⟨_, t1ClosedD_E05T⟩⟩
    ⟨⟨_, t1ClosedD_E06⟩, ⟨_, t1ClosedD_E06T⟩⟩ ⟨⟨_, t1ClosedD_E07⟩, ⟨_, t1ClosedD_E07T⟩⟩
    ⟨⟨_, t1ClosedD_E08⟩, ⟨_, t1ClosedD_E08T⟩⟩ ⟨⟨_, t1ClosedD_E16⟩, ⟨_, t1ClosedD_E16T⟩⟩
    ⟨⟨_, t1ClosedD_E09⟩, ⟨_, t1ClosedD_E09T⟩⟩ ⟨⟨_, t1ClosedD_E11⟩, ⟨_, t1ClosedD_E11T⟩⟩
    ⟨⟨_, t1ClosedD_E12⟩, ⟨_, t1ClosedD_E12T⟩⟩ ⟨⟨_, t1ClosedD_E13⟩, ⟨_, t1ClosedD_E13T⟩⟩
    ⟨⟨_, t1ClosedD_E14⟩, ⟨_, t1ClosedD_E14T⟩⟩ ⟨⟨_, t1ClosedD_E15⟩, ⟨_, t1ClosedD_E15T⟩⟩

end ABW
