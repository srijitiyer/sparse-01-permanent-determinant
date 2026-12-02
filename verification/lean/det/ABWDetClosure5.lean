import ABWDetCut

/-!
# P4\* for `|det|`, part 2: the gadget checks of the smaller admitted members (closure file)

`native_decide` checks of `CutCheckZ` (`ABWDetCut`: the permanent's frame model and gadget upper
bounds, with the frame filter "no containment from `Z`" and `nout ≠ 1` in place of `C₄`-freeness)
for the admitted members `C₆ = E02` (three endpoints), `θ(3,3,3) = E03`, `E06`, `E07`, `E08`, `E16`,
`E09`, `E11` (two endpoints). `ABWDetClosure6` has `E12`–`E15` and the completeness lemma.

The bounds (`runs/lean_support/p4gadget_det.py`, this frame model): `C₆` `0.97416`, `θ(3,3,3)`
`0.98934`, the others `≤ 0.90880` (`E08`); `E16` `0.79876`.
-/

namespace ABW

namespace CutGadget

/-- `C₆` (`E02`), at most three endpoints: gadget `≤ 0.975`. -/
theorem cutCheckZ_E02 : CutCheckZ E02 3 (975 / 1000) := by native_decide

/-- `θ(3,3,3)` (`E03`): gadget `≤ 0.99`. -/
theorem cutCheckZ_E03 : CutCheckZ E03 2 (99 / 100) := by native_decide

theorem cutCheckZ_E06 : CutCheckZ E06 2 (91 / 100) := by native_decide
theorem cutCheckZ_E07 : CutCheckZ E07 2 (91 / 100) := by native_decide
theorem cutCheckZ_E08 : CutCheckZ E08 2 (91 / 100) := by native_decide
theorem cutCheckZ_E16 : CutCheckZ E16 2 (91 / 100) := by native_decide
theorem cutCheckZ_E09 : CutCheckZ E09 2 (91 / 100) := by native_decide
theorem cutCheckZ_E11 : CutCheckZ E11 2 (91 / 100) := by native_decide

end CutGadget

end ABW
