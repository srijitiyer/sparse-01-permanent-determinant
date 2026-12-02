import ABWDetClosure3

/-!
# Milestone 7 for `|det|`: frame closures, part 4 (the T2 frames)

**The T2 configuration.** An even thread `p₀ - x₁ - y - q` (`L = 2`) whose ends `p₀` (a column) and
`q` (a row) have degree 3 and are not adjacent; `N(p₀) = {x₁, u, u'}`, `N(q) = {y, w₀, w₁}`, and all
four outer neighbours have degree `≥ 4`. The inner expansion of `X₁ = H - x₁ - y` at `p₀` has the
grandchildren `G_u = H - x₁ - y - p₀ - u`. When `G_u` is itself a member part of `E_det`, `H` is a
**T2 frame**: `G_u` plus the rows `x₁`, `u` and the columns `y`, `p₀`.

**The frame** is the permanent's `t12Frame X (oneAt q) u' W` (`ABWClosure8`): new rows `x` (`= x₁`)
and `w` (`= u`), new columns `p` (`= y`) and `q'` (`= p₀`); `x ∼ p, q'`, `w ∼ q'`; the column `p` is
adjacent to the single row `q` of `X`, the column `q'` to the row `u'`, and `w` to the columns `W`
(the further neighbours of `u`).

**The check** `T2ClosedD X certs` runs over the frames allowed by the degrees of the T2
configuration, read off `X` and `W`: `q` has degree 2 in `X` (so 3 in `H`), `u'` has degree `≥ 3`
in `X`, `|W| ≥ 3`, and every column `j` of `X` adjacent to `q` has `colDeg X j + [j ∈ W] ≥ 4`. The
filter is no containment (`NoContainM`), with no `C₄` and no minimum-degree filter.

Counts (`runs/lean_support/t2frames_lean.py`, which mirrors this definition), both orientations of
the 14 members of `E_det`: **90 frames, 10 without containment, none exceptional**; the worst ratio
is `|det| ≤ 0.75039 c* Ψ`. Only `E07`, `E07ᵀ` (14 frames each) and `E14ᵀ` (62) have frames.
Kernel `decide` is too slow here (about 10 s for `E07` alone, minutes for `E14ᵀ`); the
`native_decide` checks take under a second each.

* `t2_closureD`: completeness for a matrix `F` with the T2 pattern on its last two rows and
  columns, with the degree conditions stated on `F`.
* `t2_closure_realD`: the real-graph form (as `t12_closure_real`, with no containment in place of
  `C₄`-freeness and the T2 degrees).
* `t2_frameD`: the T2 configuration of an even thread with a member grandchild is such a frame.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace ABW

/-! ### The check -/

/-- **The check of the T2 frames of `X`**: `q` a row of degree 2, `u'` a row of degree `≥ 3`, `W`
of size `≥ 3`, and every column adjacent to `q` of degree `≥ 4` in the frame. -/
def T2ClosedD {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (certs : List (IsoCert (m + 2))) : Prop :=
  ∀ q : Fin m, rowDeg X q = 2 → ∀ u' : Fin m, 3 ≤ rowDeg X u' → ∀ s : Fin (2 ^ m),
    3 ≤ cntB (bitsOf (m := m) s.1) →
    (∀ j, X q j ≠ 0 → 4 ≤ colDeg X j + (if bitsOf (m := m) s.1 j then 1 else 0)) →
      FrameOKD certs (arrMat (m + 2) (toArr (t12Frame X (oneAt q) u' (bitsOf s.1))))

instance {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (certs : List (IsoCert (m + 2))) :
    Decidable (T2ClosedD X certs) := by
  unfold T2ClosedD; infer_instance

/-! #### The checks (`native_decide`), both orientations of the 14 members of `E_det` -/

/-- The T2 frames of `E01` (none). -/
theorem t2ClosedD_E01 : T2ClosedD E01 [] := by native_decide
/-- The T2 frames of `E01ᵀ` (none). -/
theorem t2ClosedD_E01T : T2ClosedD E01ᵀ [] := by native_decide
/-- The T2 frames of `E02` (none). -/
theorem t2ClosedD_E02 : T2ClosedD E02 [] := by native_decide
/-- The T2 frames of `E02ᵀ` (none). -/
theorem t2ClosedD_E02T : T2ClosedD E02ᵀ [] := by native_decide
/-- The T2 frames of `E03` (none). -/
theorem t2ClosedD_E03 : T2ClosedD E03 [] := by native_decide
/-- The T2 frames of `E03ᵀ` (none). -/
theorem t2ClosedD_E03T : T2ClosedD E03ᵀ [] := by native_decide
/-- The T2 frames of `E05` (none). -/
theorem t2ClosedD_E05 : T2ClosedD E05 [] := by native_decide
/-- The T2 frames of `E05ᵀ` (none). -/
theorem t2ClosedD_E05T : T2ClosedD E05ᵀ [] := by native_decide
/-- The T2 frames of `E06` (none). -/
theorem t2ClosedD_E06 : T2ClosedD E06 [] := by native_decide
/-- The T2 frames of `E06ᵀ` (none). -/
theorem t2ClosedD_E06T : T2ClosedD E06ᵀ [] := by native_decide
/-- The T2 frames of `E07` (14 frames, 2 without containment, 0 exceptional). -/
theorem t2ClosedD_E07 : T2ClosedD E07 [] := by native_decide
/-- The T2 frames of `E07ᵀ` (14 frames, 2 without containment, 0 exceptional). -/
theorem t2ClosedD_E07T : T2ClosedD E07ᵀ [] := by native_decide
/-- The T2 frames of `E08` (none). -/
theorem t2ClosedD_E08 : T2ClosedD E08 [] := by native_decide
/-- The T2 frames of `E08ᵀ` (none). -/
theorem t2ClosedD_E08T : T2ClosedD E08ᵀ [] := by native_decide
/-- The T2 frames of `E16` (none). -/
theorem t2ClosedD_E16 : T2ClosedD E16 [] := by native_decide
/-- The T2 frames of `E16ᵀ` (none). -/
theorem t2ClosedD_E16T : T2ClosedD E16ᵀ [] := by native_decide
/-- The T2 frames of `E09` (none). -/
theorem t2ClosedD_E09 : T2ClosedD E09 [] := by native_decide
/-- The T2 frames of `E09ᵀ` (none). -/
theorem t2ClosedD_E09T : T2ClosedD E09ᵀ [] := by native_decide
/-- The T2 frames of `E11` (none). -/
theorem t2ClosedD_E11 : T2ClosedD E11 [] := by native_decide
/-- The T2 frames of `E11ᵀ` (none). -/
theorem t2ClosedD_E11T : T2ClosedD E11ᵀ [] := by native_decide
/-- The T2 frames of `E12` (none). -/
theorem t2ClosedD_E12 : T2ClosedD E12 [] := by native_decide
/-- The T2 frames of `E12ᵀ` (none). -/
theorem t2ClosedD_E12T : T2ClosedD E12ᵀ [] := by native_decide
/-- The T2 frames of `E13` (none). -/
theorem t2ClosedD_E13 : T2ClosedD E13 [] := by native_decide
/-- The T2 frames of `E13ᵀ` (none). -/
theorem t2ClosedD_E13T : T2ClosedD E13ᵀ [] := by native_decide
/-- The T2 frames of `E14` (none). -/
theorem t2ClosedD_E14 : T2ClosedD E14 [] := by native_decide
/-- The T2 frames of `E14ᵀ` (62 frames, 6 without containment, 0 exceptional). -/
theorem t2ClosedD_E14T : T2ClosedD E14ᵀ [] := by native_decide
/-- The T2 frames of `E15` (none). -/
theorem t2ClosedD_E15 : T2ClosedD E15 [] := by native_decide
/-- The T2 frames of `E15ᵀ` (none). -/
theorem t2ClosedD_E15T : T2ClosedD E15ᵀ [] := by native_decide

/-! #### Completeness -/

/-- Every member of `E_det`, in both orientations, has checked T2 frames. -/
theorem t2ClosedD_members : ∀ m (G : Matrix (Fin m) (Fin m) ℕ), G ∈ membersDetOfSize m →
    (∃ c, T2ClosedD G c) ∧ ∃ c, T2ClosedD Gᵀ c :=
  membersDet_rec14 ⟨⟨_, t2ClosedD_E01⟩, ⟨_, t2ClosedD_E01T⟩⟩ ⟨⟨_, t2ClosedD_E02⟩, ⟨_, t2ClosedD_E02T⟩⟩
    ⟨⟨_, t2ClosedD_E03⟩, ⟨_, t2ClosedD_E03T⟩⟩ ⟨⟨_, t2ClosedD_E05⟩, ⟨_, t2ClosedD_E05T⟩⟩
    ⟨⟨_, t2ClosedD_E06⟩, ⟨_, t2ClosedD_E06T⟩⟩ ⟨⟨_, t2ClosedD_E07⟩, ⟨_, t2ClosedD_E07T⟩⟩
    ⟨⟨_, t2ClosedD_E08⟩, ⟨_, t2ClosedD_E08T⟩⟩ ⟨⟨_, t2ClosedD_E16⟩, ⟨_, t2ClosedD_E16T⟩⟩
    ⟨⟨_, t2ClosedD_E09⟩, ⟨_, t2ClosedD_E09T⟩⟩ ⟨⟨_, t2ClosedD_E11⟩, ⟨_, t2ClosedD_E11T⟩⟩
    ⟨⟨_, t2ClosedD_E12⟩, ⟨_, t2ClosedD_E12T⟩⟩ ⟨⟨_, t2ClosedD_E13⟩, ⟨_, t2ClosedD_E13T⟩⟩
    ⟨⟨_, t2ClosedD_E14⟩, ⟨_, t2ClosedD_E14T⟩⟩ ⟨⟨_, t2ClosedD_E15⟩, ⟨_, t2ClosedD_E15T⟩⟩

/-! ### Degrees of a matrix with two new rows and columns -/

section Degrees

variable {m : ℕ} (F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (X : Matrix (Fin m) (Fin m) ℕ)
  (σ τ : Equiv.Perm (Fin m))

/-- The degree of an old row: its degree in the child plus its two new entries. -/
theorem rowDeg_castAdd_two
    (hchild : ∀ i j, F (Fin.castAdd 2 i) (Fin.castAdd 2 j) = X (σ i) (τ j)) (i : Fin m) :
    rowDeg F (Fin.castAdd 2 i) =
      rowDeg X (σ i) + F (Fin.castAdd 2 i) (Fin.natAdd m 0) +
        F (Fin.castAdd 2 i) (Fin.natAdd m 1) := by
  unfold rowDeg
  rw [Fin.sum_univ_add, Fin.sum_univ_two]
  simp only [hchild]
  rw [Equiv.sum_comp τ (fun j => X (σ i) j), add_assoc]

/-- The degree of an old column: its degree in the child plus its two new entries. -/
theorem colDeg_castAdd_two
    (hchild : ∀ i j, F (Fin.castAdd 2 i) (Fin.castAdd 2 j) = X (σ i) (τ j)) (j : Fin m) :
    colDeg F (Fin.castAdd 2 j) =
      colDeg X (τ j) + F (Fin.natAdd m 0) (Fin.castAdd 2 j) +
        F (Fin.natAdd m 1) (Fin.castAdd 2 j) := by
  unfold colDeg
  rw [Fin.sum_univ_add, Fin.sum_univ_two]
  simp only [hchild]
  rw [Equiv.sum_comp σ (fun i => X i (τ j)), add_assoc]

/-- The degree of a new row: its old neighbours plus its two new entries. -/
theorem rowDeg_natAdd_two (a : Fin 2) :
    rowDeg F (Fin.natAdd m a) =
      (∑ j : Fin m, F (Fin.natAdd m a) (Fin.castAdd 2 j)) + F (Fin.natAdd m a) (Fin.natAdd m 0) +
        F (Fin.natAdd m a) (Fin.natAdd m 1) := by
  unfold rowDeg
  rw [Fin.sum_univ_add, Fin.sum_univ_two, add_assoc]

end Degrees

/-- A 0-1 sum over `Fin m` counts the nonzero entries. -/
theorem sum_fin_zeroOne_eq_card {m : ℕ} (f : Fin m → ℕ) (h : ∀ j, f j ≤ 1) :
    ∑ j, f j = (univ.filter fun j => f j ≠ 0).card := by
  rw [card_eq_sum_ones, sum_filter]
  exact sum_congr rfl fun j _ => by have := h j; split_ifs with h' <;> omega

/-! ### Completeness -/

/-- **Completeness of a `t12Frame` family for `|det|`, with the frame read off `F`.** Let `F` (0-1,
no containment) have the new block `t12K` on its last two rows (`x`, `w`) and columns (`p`, `q`);
`x` has no other neighbour and `q` exactly the further neighbour `sq`. If the child (the first `m`
rows and columns) is `X` up to `σ`, `τ`, and the frame `t12Frame X Sp (σ sq) W` read off `F` (`Sp`:
the further neighbours of `p`, `W`: those of `w`, through `σ`, `τ`) passes `FrameOKD`, then
`FrameConcl F`. The T2 frames use it with `|Sp| = 1` (`t2_closureD`); the T1 frames can use it with
`|Sp| = 2`. -/
theorem t12_closureD_gen {m : ℕ} {X : Matrix (Fin m) (Fin m) ℕ} {certs : List (IsoCert (m + 2))}
    (F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (h01 : IsZeroOne F) (hnc : NoContainM F)
    (σ τ : Equiv.Perm (Fin m))
    (hchild : ∀ i j, F (Fin.castAdd 2 i) (Fin.castAdd 2 j) = X (σ i) (τ j))
    (hcorner : ∀ a b, F (Fin.natAdd m a) (Fin.natAdd m b) = if t12K a b then 1 else 0)
    (hx : ∀ j, F (Fin.natAdd m 0) (Fin.castAdd 2 j) = 0)
    (sq : Fin m) (hq : ∀ i, F (Fin.castAdd 2 i) (Fin.natAdd m 1) = if i = sq then 1 else 0)
    (hok : FrameOKD certs (t12Frame X
      (fun i => decide (F (Fin.castAdd 2 (σ.symm i)) (Fin.natAdd m 0) ≠ 0)) (σ sq)
      (fun j => decide (F (Fin.natAdd m 1) (Fin.castAdd 2 (τ.symm j)) ≠ 0)))) :
    FrameConcl F := by
  set Sp : Fin m → Bool := fun i => decide (F (Fin.castAdd 2 (σ.symm i)) (Fin.natAdd m 0) ≠ 0)
    with hSpd
  set W : Fin m → Bool := fun j => decide (F (Fin.natAdd m 1) (Fin.castAdd 2 (τ.symm j)) ≠ 0)
    with hWd
  have hFM := att_eq X t12K (t12cA Sp (σ sq)) (t12rA W) F σ τ hchild
    (fun i b => by
      fin_cases b
      · show F (Fin.castAdd 2 i) (Fin.natAdd m 0) = _
        simp only [t12cA, Fin.zero_eta, Fin.val_zero, if_true, hSpd, Equiv.symm_apply_apply]
        exact eq_ite_of_zeroOne h01 _ _
      · show F (Fin.castAdd 2 i) (Fin.natAdd m 1) = _
        simp only [t12cA, Fin.mk_one, Fin.val_one, one_ne_zero, if_false, hq, beq_iff_eq,
          σ.injective.eq_iff])
    (fun a j => by
      fin_cases a
      · show F (Fin.natAdd m 0) (Fin.castAdd 2 j) = _
        simp [t12rA, hx]
      · show F (Fin.natAdd m 1) (Fin.castAdd 2 j) = _
        simp only [t12rA, Fin.mk_one, Fin.val_one, decide_true, Bool.true_and, hWd,
          Equiv.symm_apply_apply]
        exact eq_ite_of_zeroOne h01 _ _)
    hcorner
  have hMnc : NoContainM (t12Frame X Sp (σ sq) W) := hnc.of_perm (extAdd 2 σ) (extAdd 2 τ) hFM
  exact (hok.concl hMnc).of_perm (extAdd 2 σ) (extAdd 2 τ) hFM

/-- **Completeness of the T2 frames for `|det|`.** Let `F` (0-1, no containment) have the new block
`t12K` on its last two rows (`x`, `w`) and columns (`p`, `q'`); `x` has no other neighbour, `p` has
exactly the further neighbour `q₀`, `q'` exactly `u₀`. Suppose `q₀` has degree 3, `u₀` and `w`
degree `≥ 4`, and every further neighbour of `q₀` degree `≥ 4`. If the child (the first `m` rows
and columns) is `X` up to `σ`, `τ`, then `h_det(F) ≤ c*` or `F` is isomorphic to a member of
`E_det`. -/
theorem t2_closureD {m : ℕ} {X : Matrix (Fin m) (Fin m) ℕ} {certs : List (IsoCert (m + 2))}
    (hX : T2ClosedD X certs) (F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (h01 : IsZeroOne F)
    (hnc : NoContainM F) (σ τ : Equiv.Perm (Fin m))
    (hchild : ∀ i j, F (Fin.castAdd 2 i) (Fin.castAdd 2 j) = X (σ i) (τ j))
    (hcorner : ∀ a b, F (Fin.natAdd m a) (Fin.natAdd m b) = if t12K a b then 1 else 0)
    (hx : ∀ j, F (Fin.natAdd m 0) (Fin.castAdd 2 j) = 0)
    (q₀ : Fin m) (hp : ∀ i, F (Fin.castAdd 2 i) (Fin.natAdd m 0) = if i = q₀ then 1 else 0)
    (u₀ : Fin m) (hq : ∀ i, F (Fin.castAdd 2 i) (Fin.natAdd m 1) = if i = u₀ then 1 else 0)
    (hdq : rowDeg F (Fin.castAdd 2 q₀) = 3) (hdu' : 4 ≤ rowDeg F (Fin.castAdd 2 u₀))
    (hdu : 4 ≤ rowDeg F (Fin.natAdd m 1))
    (hdw : ∀ j, F (Fin.castAdd 2 q₀) (Fin.castAdd 2 j) ≠ 0 → 4 ≤ colDeg F (Fin.castAdd 2 j)) :
    FrameConcl F := by
  set W : Fin m → Bool := fun j => decide (F (Fin.natAdd m 1) (Fin.castAdd 2 (τ.symm j)) ≠ 0)
    with hWd
  -- the frame read off `F` has `Sp = {σ q₀}`
  have hSp : (fun i => decide (F (Fin.castAdd 2 (σ.symm i)) (Fin.natAdd m 0) ≠ 0)) =
      oneAt (σ q₀) := by
    funext i
    rw [Bool.eq_iff_iff, decide_eq_true_eq, hp]
    simp only [oneAt, beq_iff_eq, Equiv.symm_apply_eq]
    split_ifs with h <;> simp [h]
  -- the degree conditions, read off `X` and `W`
  have hqu : q₀ ≠ u₀ := fun e => by rw [e] at hdq; omega
  have rq := rowDeg_castAdd_two F X σ τ hchild q₀
  rw [hp, hq, if_pos rfl, if_neg hqu] at rq
  have ru := rowDeg_castAdd_two F X σ τ hchild u₀
  rw [hp, hq, if_pos rfl, if_neg (Ne.symm hqu)] at ru
  have e10 : F (Fin.natAdd m 1) (Fin.natAdd m 0) = 0 := by rw [hcorner]; decide
  have e11 : F (Fin.natAdd m 1) (Fin.natAdd m 1) = 1 := by rw [hcorner]; decide
  have rw' := rowDeg_natAdd_two F (1 : Fin 2)
  rw [e10, e11] at rw'
  have hF1 : ∀ j, F (Fin.natAdd m 1) (Fin.castAdd 2 j) ≤ 1 := fun j => h01 _ _
  rw [sum_fin_zeroOne_eq_card _ hF1] at rw'
  have hcW : cntB W =
      (univ.filter fun j : Fin m => F (Fin.natAdd m 1) (Fin.castAdd 2 j) ≠ 0).card :=
    cntB_decide_perm τ (fun j => F (Fin.natAdd m 1) (Fin.castAdd 2 j) ≠ 0)
  have c1 : rowDeg X (σ q₀) = 2 := by omega
  have c2 : 3 ≤ rowDeg X (σ u₀) := by omega
  have c3 : 3 ≤ cntB W := by rw [hcW]; omega
  have c4 : ∀ j, X (σ q₀) j ≠ 0 → 4 ≤ colDeg X j + (if W j then 1 else 0) := by
    intro j hj
    have hj' : F (Fin.castAdd 2 q₀) (Fin.castAdd 2 (τ.symm j)) ≠ 0 := by
      rw [hchild, Equiv.apply_symm_apply]; exact hj
    have hc := hdw _ hj'
    rw [colDeg_castAdd_two F X σ τ hchild, Equiv.apply_symm_apply, hx, add_zero] at hc
    have e := eq_ite_of_zeroOne h01 (Fin.natAdd m 1) (Fin.castAdd 2 (τ.symm j))
    have hW : W j = decide (F (Fin.natAdd m 1) (Fin.castAdd 2 (τ.symm j)) ≠ 0) := rfl
    rw [hW]; rw [e] at hc; exact hc
  obtain ⟨s, hs⟩ := exists_bitsOf W
  have hchk := hX (σ q₀) c1 (σ u₀) c2 s (by rw [hs]; exact c3) (by rw [hs]; exact c4)
  rw [hs, arrMat_toArr, ← hSp] at hchk
  exact t12_closureD_gen F h01 hnc σ τ hchild hcorner hx u₀ hq hchk

/-- **Closure of `E_det` under the T2 inner step**, matrix form: the child is isomorphic to a
member `G` of `E_det` (rows to rows, or rows to columns if `tr`). -/
theorem t2_closure_memberD {m : ℕ} (G : Matrix (Fin m) (Fin m) ℕ) (hG : G ∈ membersDetOfSize m)
    (F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (h01 : IsZeroOne F) (hnc : NoContainM F)
    (hcorner : ∀ a b, F (Fin.natAdd m a) (Fin.natAdd m b) = if t12K a b then 1 else 0)
    (hx : ∀ j, F (Fin.natAdd m 0) (Fin.castAdd 2 j) = 0)
    (q₀ : Fin m) (hp : ∀ i, F (Fin.castAdd 2 i) (Fin.natAdd m 0) = if i = q₀ then 1 else 0)
    (u₀ : Fin m) (hq : ∀ i, F (Fin.castAdd 2 i) (Fin.natAdd m 1) = if i = u₀ then 1 else 0)
    (hdq : rowDeg F (Fin.castAdd 2 q₀) = 3) (hdu' : 4 ≤ rowDeg F (Fin.castAdd 2 u₀))
    (hdu : 4 ≤ rowDeg F (Fin.natAdd m 1))
    (hdw : ∀ j, F (Fin.castAdd 2 q₀) (Fin.castAdd 2 j) ≠ 0 → 4 ≤ colDeg F (Fin.castAdd 2 j))
    (σ τ : Equiv.Perm (Fin m)) (tr : Bool) (hchild : ∀ i j : Fin m,
      F (Fin.castAdd 2 i) (Fin.castAdd 2 j) = if tr then G (τ j) (σ i) else G (σ i) (τ j)) :
    FrameConcl F := by
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩⟩ := t2ClosedD_members m G hG
  cases tr with
  | false =>
    exact t2_closureD h₁ F h01 hnc σ τ (fun i j => by simpa using hchild i j) hcorner hx q₀ hp
      u₀ hq hdq hdu' hdu hdw
  | true =>
    exact t2_closureD h₂ F h01 hnc σ τ (fun i j => by simpa using hchild i j) hcorner hx q₀ hp
      u₀ hq hdq hdu' hdu hdw

/-! ### The real-graph form -/

section Real

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- **A `t12Frame` configuration of a real graph, enumerated** (for the T2 and T1 frame
transfers). New rows `x, w` and columns `p, q` with `x ∼ p, q`, `w ∼ q`, `w ≁ p`; `x` has no other
neighbours; `q` has exactly the further neighbour `sq`. If the grandchild `H - x - w - p - q` is a
member part of `E_det`, `H` has an enumeration `eR'`, `eC'` extending one of the grandchild (`eR`,
`eC`, isomorphic to a member `G`, transposed if `tr`) by `x, w` and `p, q`; its matrix `F` is 0-1,
has no containment, the block `t12K`, the empty row `x` and the column `q` with the single row `sq`.
If every such `F` satisfies `FrameConcl` (the family's check, with its own column `p` and degree
conditions), then `|det H| ≤ c* Ψ(H)` or `H` is a member part. -/
theorem t12_closure_realD_gen (h01 : ZeroOneOn A R C) (hnc : NoContain A R C) {x w sq : ι}
    {p q : κ} (hx : x ∈ R) (hw : w ∈ R) (hxw : x ≠ w) (hp : p ∈ C) (hq : q ∈ C) (hpq : p ≠ q)
    (hxp : A x p ≠ 0) (hxq : A x q ≠ 0) (hwq : A w q ≠ 0) (hwp : A w p = 0)
    (hxo : ∀ j ∈ C, j ≠ p → j ≠ q → A x j = 0)
    (hsq : sq ∈ R) (hsqq : A sq q ≠ 0)
    (hqo : ∀ i ∈ R, i ≠ x → i ≠ w → i ≠ sq → A i q = 0)
    (hm : IsMemberPartD A ((R.erase w).erase x) ((C.erase q).erase p))
    (hframe : ∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℕ), G ∈ membersDetOfSize n → ∀ (tr : Bool)
      (eR : Fin n ≃ ((R.erase w).erase x)) (eC : Fin n ≃ ((C.erase q).erase p))
      (eR' : Fin (n + 2) ≃ R) (eC' : Fin (n + 2) ≃ C),
      (∀ k, (eR' (Fin.castAdd 2 k) : ι) = eR k) → (∀ k, (eC' (Fin.castAdd 2 k) : κ) = eC k) →
      (eR' (Fin.natAdd n 0) : ι) = x → (eR' (Fin.natAdd n 1) : ι) = w →
      (eC' (Fin.natAdd n 0) : κ) = p → (eC' (Fin.natAdd n 1) : κ) = q →
      (∀ i j, A (eR i) (eC j) = if tr then G j i else G i j) →
      IsZeroOne (Matrix.of fun k l => A (eR' k) (eC' l)) →
      NoContainM (Matrix.of fun k l => A (eR' k) (eC' l)) →
      (∀ a b, (Matrix.of fun k l => A (eR' k) (eC' l)) (Fin.natAdd n a) (Fin.natAdd n b) =
        if t12K a b then 1 else 0) →
      (∀ j, (Matrix.of fun k l => A (eR' k) (eC' l)) (Fin.natAdd n 0) (Fin.castAdd 2 j) = 0) →
      (∀ i, (Matrix.of fun k l => A (eR' k) (eC' l)) (Fin.castAdd 2 i) (Fin.natAdd n 1) =
        if (eR i : ι) = sq then 1 else 0) →
      FrameConcl (Matrix.of fun k l => A (eR' k) (eC' l))) :
    IHBoundD A R C cStar ∨ IsMemberPartD A R C := by
  obtain ⟨n, eR, eC, G, hG, hX⟩ := hm.exists_eq
  obtain ⟨eR', hRc, hR0, hR1⟩ := exists_enumLast2 hw hx hxw.symm eR
  obtain ⟨eC', hCc, hC0, hC1⟩ := exists_enumLast2 hq hp hpq.symm eC
  refine closure_real_ofD h01 eR' eC' ?_
  have one_of : ∀ {i j}, i ∈ R → j ∈ C → A i j ≠ 0 → A i j = 1 := fun hi hj hA => by
    have := h01 _ hi _ hj; omega
  have hcorner : ∀ a b, (Matrix.of fun k l => A (eR' k) (eC' l)) (Fin.natAdd n a)
      (Fin.natAdd n b) = if t12K a b then 1 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [hR0, hR1, hC0, hC1, t12K, one_of hx hp hxp, one_of hx hq hxq, one_of hw hq hwq, hwp]
  have hxF : ∀ j, (Matrix.of fun k l => A (eR' k) (eC' l)) (Fin.natAdd n 0) (Fin.castAdd 2 j) =
      0 := by
    intro j
    simp only [Matrix.of_apply, hR0, hCc]
    have hj := (eC j).2
    exact hxo _ (mem_of_mem_erase (mem_of_mem_erase hj)) (ne_of_mem_erase hj)
      (ne_of_mem_erase (mem_of_mem_erase hj))
  have hqF : ∀ i, (Matrix.of fun k l => A (eR' k) (eC' l)) (Fin.castAdd 2 i) (Fin.natAdd n 1) =
      if (eR i : ι) = sq then 1 else 0 := by
    intro i
    simp only [Matrix.of_apply, hRc, hC1]
    have hiX := (eR i).2
    split_ifs with hi
    · rw [hi]; exact one_of hsq hq hsqq
    · exact hqo _ (mem_of_mem_erase (mem_of_mem_erase hiX)) (ne_of_mem_erase hiX)
        (ne_of_mem_erase (mem_of_mem_erase hiX)) hi
  have hX' : ∃ tr : Bool, ∀ i j, A (eR i) (eC j) = if tr then G j i else G i j := by
    rcases hX with hX | hX
    · exact ⟨false, fun i j => by rw [hX]; rfl⟩
    · exact ⟨true, fun i j => by rw [hX]; rfl⟩
  obtain ⟨tr, htr⟩ := hX'
  exact hframe n G hG tr eR eC eR' eC' hRc hCc hR0 hR1 hC0 hC1 htr
    (isZeroOne_of_enum h01 eR' eC') (noContainM_of_enum h01 hnc eR' eC') hcorner hxF hqF

/-- **The T2 frame closure for a real graph, for `|det|`.** New rows `x, w` and columns `p, q`
with `x ∼ p, q`, `w ∼ q`, `w ≁ p`; `x` has no other neighbours; `p` has exactly the further
neighbour `qq` (of degree 3, all of whose other neighbours have degree `≥ 4`), `q` exactly `sq`
(of degree `≥ 4`); `w` has degree `≥ 4`. If `H` has no containment and the grandchild
`H - x - w - p - q` is a member part of `E_det`, then `|det H| ≤ c* Ψ(H)` or `H` is a member part
of `E_det`. -/
theorem t2_closure_realD (h01 : ZeroOneOn A R C) (hnc : NoContain A R C) {x w qq sq : ι}
    {p q : κ} (hx : x ∈ R) (hw : w ∈ R) (hxw : x ≠ w) (hp : p ∈ C) (hq : q ∈ C) (hpq : p ≠ q)
    (hxp : A x p ≠ 0) (hxq : A x q ≠ 0) (hwq : A w q ≠ 0) (hwp : A w p = 0)
    (hxo : ∀ j ∈ C, j ≠ p → j ≠ q → A x j = 0)
    (hqq : qq ∈ R) (hqqx : qq ≠ x) (hqqw : qq ≠ w) (hqqp : A qq p ≠ 0)
    (hpo : ∀ i ∈ R, i ≠ x → i ≠ w → i ≠ qq → A i p = 0)
    (hsq : sq ∈ R) (hsqx : sq ≠ x) (hsqw : sq ≠ w) (hsqq : A sq q ≠ 0)
    (hqo : ∀ i ∈ R, i ≠ x → i ≠ w → i ≠ sq → A i q = 0)
    (hdqq : rdeg A C qq = 3) (hdsq : 4 ≤ rdeg A C sq) (hdw : 4 ≤ rdeg A C w)
    (hdN : ∀ j ∈ C, j ≠ p → j ≠ q → A qq j ≠ 0 → 4 ≤ cdeg A R j)
    (hm : IsMemberPartD A ((R.erase w).erase x) ((C.erase q).erase p)) :
    IHBoundD A R C cStar ∨ IsMemberPartD A R C := by
  have hqqX : qq ∈ (R.erase w).erase x := mem_erase.mpr ⟨hqqx, mem_erase.mpr ⟨hqqw, hqq⟩⟩
  have hsqX : sq ∈ (R.erase w).erase x := mem_erase.mpr ⟨hsqx, mem_erase.mpr ⟨hsqw, hsq⟩⟩
  refine t12_closure_realD_gen h01 hnc hx hw hxw hp hq hpq hxp hxq hwq hwp hxo hsq hsqq hqo hm ?_
  intro n G hG tr eR eC eR' eC' hRc hCc hR0 hR1 hC0 hC1 htr hF01 hncF hcorner hxF hqF'
  set F : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ := Matrix.of fun k l => A (eR' k) (eC' l) with hF
  have one_of : ∀ {i j}, i ∈ R → j ∈ C → A i j ≠ 0 → A i j = 1 := fun hi hj hA => by
    have := h01 _ hi _ hj; omega
  have hidx : ∀ {z : ι} (hz : z ∈ (R.erase w).erase x) (i : Fin n),
      (eR i : ι) = z ↔ i = eR.symm ⟨z, hz⟩ := fun hz i => by
    constructor
    · intro e; rw [← Equiv.symm_apply_apply eR i]; congr 1; exact Subtype.ext e
    · rintro rfl; simp
  have hqF : ∀ i, F (Fin.castAdd 2 i) (Fin.natAdd n 1) =
      if i = eR.symm ⟨sq, hsqX⟩ then 1 else 0 := fun i => by
    rw [hqF' i]; exact if_congr (hidx hsqX i) rfl rfl
  have hpF : ∀ i, F (Fin.castAdd 2 i) (Fin.natAdd n 0) =
      if i = eR.symm ⟨qq, hqqX⟩ then 1 else 0 := by
    intro i
    simp only [hF, Matrix.of_apply, hRc, hC0]
    split_ifs with hi
    · rw [hi, Equiv.apply_symm_apply]; exact one_of hqq hp hqqp
    · have hiX := (eR i).2
      exact hpo _ (mem_of_mem_erase (mem_of_mem_erase hiX)) (ne_of_mem_erase hiX)
        (ne_of_mem_erase (mem_of_mem_erase hiX)) fun e => hi ((hidx hqqX i).mp e)
  -- degrees, through the enumeration
  have h01' : ∀ i ∈ R, ∀ j ∈ C, A i j ≤ 1 := fun i hi j hj => h01 i hi j hj
  have hrd : ∀ k, rowDeg F k = rdeg A C (eR' k) := PairJoin.rowDeg_of_enum A eR' eC' h01'
  have hcd : ∀ l, colDeg F l = cdeg A R (eC' l) := PairJoin.colDeg_of_enum A eR' eC' h01'
  have hdqF : rowDeg F (Fin.castAdd 2 (eR.symm ⟨qq, hqqX⟩)) = 3 := by
    rw [hrd, hRc, Equiv.apply_symm_apply]; exact hdqq
  have hdsqF : 4 ≤ rowDeg F (Fin.castAdd 2 (eR.symm ⟨sq, hsqX⟩)) := by
    rw [hrd, hRc, Equiv.apply_symm_apply]; exact hdsq
  have hdwF : 4 ≤ rowDeg F (Fin.natAdd n 1) := by rw [hrd, hR1]; exact hdw
  have hdNF : ∀ j, F (Fin.castAdd 2 (eR.symm ⟨qq, hqqX⟩)) (Fin.castAdd 2 j) ≠ 0 →
      4 ≤ colDeg F (Fin.castAdd 2 j) := by
    intro j hA
    rw [hcd, hCc]
    simp only [hF, Matrix.of_apply, hRc, hCc, Equiv.apply_symm_apply] at hA
    have hj := (eC j).2
    exact hdN _ (mem_of_mem_erase (mem_of_mem_erase hj)) (ne_of_mem_erase hj)
      (ne_of_mem_erase (mem_of_mem_erase hj)) hA
  exact t2_closure_memberD G hG F hF01 hncF hcorner hxF _ hpF _ hqF hdqF hdsqF hdwF hdNF
    (Equiv.refl _) (Equiv.refl _) tr (fun i j => by
      simp only [hF, Matrix.of_apply, hRc, hCc, htr, Equiv.refl_apply])

/-- **The T2 frame for `|det|`**: in the T2 configuration (`L = 2`, `x₁ = rs 0`, `y = cs 1`,
`p₀ = cs 0`, `q = rs 1`, `N(p₀) = {x₁, u, u'}`), a grandchild `G_u = H - x₁ - y - p₀ - u` that is a
member part of `E_det` gives `|det H| ≤ c* Ψ(H)` or makes `H` a member part. -/
theorem t2_frameD (h01 : ZeroOneOn A R C) (hnc : NoContain A R C) {rs : ℕ → ι} {cs : ℕ → κ}
    (h : EvenThreadIn A R C rs cs 1) (hadj : A (rs 1) (cs 0) = 0)
    {u u' : ι} (huR : u ∈ R) (hu'R : u' ∈ R) (huu' : u ≠ u') (hu0 : u ≠ rs 0) (hu1 : u ≠ rs 1)
    (hu'0 : u' ≠ rs 0) (hup : A u (cs 0) ≠ 0) (hu'p : A u' (cs 0) ≠ 0)
    (hdu : 4 ≤ rdeg A C u) (hdu' : 4 ≤ rdeg A C u') (hdq : rdeg A C (rs 1) = 3)
    (hdN : ∀ j ∈ C, j ≠ cs 1 → j ≠ cs 0 → A (rs 1) j ≠ 0 → 4 ≤ cdeg A R j)
    (hnbr : ∀ i ∈ R, A i (cs 0) ≠ 0 → i = rs 0 ∨ i = u ∨ i = u')
    (hm : IsMemberPartD A ((R.erase (rs 0)).erase u) ((C.erase (cs 1)).erase (cs 0))) :
    IHBoundD A R C cStar ∨ IsMemberPartD A R C := by
  have hR0 : rs 0 ∈ R := h.mem_r 0 (by omega)
  have hR1 : rs 1 ∈ R := h.mem_r 1 le_rfl
  have hC0 : cs 0 ∈ C := h.mem_c 0 (by omega)
  have hC1 : cs 1 ∈ C := h.mem_c 1 le_rfl
  have hr10 : rs 1 ≠ rs 0 := fun e => by have := h.inj_r 1 le_rfl 0 (by omega) e; omega
  have hc01 : cs 0 ≠ cs 1 := fun e => by have := h.inj_c 0 (by omega) 1 le_rfl e; omega
  rw [erase_right_comm, erase_right_comm (s := C)] at hm
  have hu1' : A u (cs 1) = 0 := by
    by_contra hA
    rcases h.col 1 le_rfl le_rfl u huR hA with e | e
    · exact hu0 e
    · exact hu1 e
  have hu'1 : u' ≠ rs 1 := fun e => hu'p (by rw [e]; exact hadj)
  refine t2_closure_realD h01 hnc (x := rs 0) (w := u) (qq := rs 1) (sq := u') (p := cs 1)
    (q := cs 0) hR0 huR (Ne.symm hu0) hC1 hC0 hc01.symm (by rw [h.e2 0 (by omega)]; norm_num)
    (by rw [h.e1 0 (by omega)]; norm_num) hup hu1' ?_ hR1 hr10 (Ne.symm hu1)
    (by rw [h.e1 1 le_rfl]; norm_num) ?_ hu'R hu'0 (Ne.symm huu') hu'p ?_ hdq hdu' hdu hdN hm
  · intro j hj h1 h0
    by_contra hA
    rcases h.row 0 (by omega) j hj hA with e | e
    · exact h0 e
    · exact h1 e
  · intro i hi hi0 _ hi1
    by_contra hA
    rcases h.col 1 le_rfl le_rfl i hi hA with e | e
    · exact hi0 e
    · exact hi1 e
  · intro i hi hi0 hiu hiu'
    by_contra hA
    rcases hnbr i hi hA with e | e | e
    · exact hi0 e
    · exact hiu e
    · exact hiu' e

end Real

end ABW
