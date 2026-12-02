import ABWDetClosure9
import ABWDetStepThr2

/-!
# Milestone 8, twelfth part: the T1 frames (completeness and transfer)

**The T1 frames** (`ABWDetClosure8`, `ABWDetClosure9`: `T1ClosedD`, 21,813 frames, 4,674 without
containment, none exceptional) applied to a real graph.

* `t1_closureD`: completeness for a matrix `F` with the `t12Frame` pattern on its last two rows
  (`x`, `w`) and columns (`p`, `q`), where `p` has the two further neighbours `u₀`, `u₁` and `q` the
  one further neighbour `sq`; the HIGH3 condition is stated on the degrees of `F` and converted to
  the degrees of the child (`rowDeg_castAdd_two`). The frame-independent part is `t12_closureD_gen`
  (`ABWDetClosure4`).
* `t1_closure_realD`: the real-graph form, through `t12_closure_realD_gen`, with the real degrees
  read through the enumeration (`rowDeg_of_enum`).
* `T1Cfg.u_qD`, `T1Cfg.w_pD`, `T1Cfg.u_ne_wD`: in the T1 configuration (`ABWStepT1`) without
  containment the `u`'s are not adjacent to `q` and the `w`'s not to `p` (`N(x) = {p, q}` would lie
  in their neighbourhoods; `NoContain.zero_of_two`), in place of the permanent's `C₄` argument.
* `T1Cfg.frameD`: a T1 grandchild `H - x - p - q - w₀` that is a member part of `E_det` gives
  `|det H| ≤ c* Ψ(H)` or makes `H` a member part.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace ABW

/-! ### Completeness -/

/-- **Completeness of the T1 frames for `|det|`.** Let `F` (0-1, no containment) have the new block
`t12K` on its last two rows (`x`, `w`) and columns (`p`, `q`); `x` has no other neighbour, `p` has
exactly the further neighbours `u₀ ≠ u₁`, `q` exactly `sq ∉ {u₀, u₁}`; `w` has a further
neighbour, and at least three of `u₀`, `u₁`, `sq`, `w` have degree `≥ 4`. If the child (the first
`m` rows and columns) is `X` up to `σ`, `τ`, then `h_det(F) ≤ c*` or `F` is isomorphic to a member
of `E_det`. -/
theorem t1_closureD {m : ℕ} {X : Matrix (Fin m) (Fin m) ℕ} {certs : List (IsoCert (m + 2))}
    (hX : T1ClosedD X certs) (F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (h01 : IsZeroOne F)
    (hnc : NoContainM F) (σ τ : Equiv.Perm (Fin m))
    (hchild : ∀ i j, F (Fin.castAdd 2 i) (Fin.castAdd 2 j) = X (σ i) (τ j))
    (hcorner : ∀ a b, F (Fin.natAdd m a) (Fin.natAdd m b) = if t12K a b then 1 else 0)
    (hx : ∀ j, F (Fin.natAdd m 0) (Fin.castAdd 2 j) = 0)
    (u₀ u₁ : Fin m) (hu : u₀ ≠ u₁)
    (hp : ∀ i, F (Fin.castAdd 2 i) (Fin.natAdd m 0) = if i = u₀ ∨ i = u₁ then 1 else 0)
    (sq : Fin m) (hsq₀ : sq ≠ u₀) (hsq₁ : sq ≠ u₁)
    (hq : ∀ i, F (Fin.castAdd 2 i) (Fin.natAdd m 1) = if i = sq then 1 else 0)
    (hdw : 2 ≤ rowDeg F (Fin.natAdd m 1))
    (hhigh : 3 ≤ isHigh (rowDeg F (Fin.castAdd 2 u₀)) + isHigh (rowDeg F (Fin.castAdd 2 u₁)) +
      isHigh (rowDeg F (Fin.castAdd 2 sq)) + isHigh (rowDeg F (Fin.natAdd m 1))) :
    FrameConcl F := by
  set W : Fin m → Bool := fun j => decide (F (Fin.natAdd m 1) (Fin.castAdd 2 (τ.symm j)) ≠ 0)
    with hWd
  -- the degrees, read off `X` and `W`
  have ru₀ := rowDeg_castAdd_two F X σ τ hchild u₀
  rw [hp, hq, if_pos (Or.inl rfl), if_neg (Ne.symm hsq₀), add_zero] at ru₀
  have ru₁ := rowDeg_castAdd_two F X σ τ hchild u₁
  rw [hp, hq, if_pos (Or.inr rfl), if_neg (Ne.symm hsq₁), add_zero] at ru₁
  have rsq := rowDeg_castAdd_two F X σ τ hchild sq
  rw [hp, hq, if_neg (by tauto), if_pos rfl, add_zero] at rsq
  have e10 : F (Fin.natAdd m 1) (Fin.natAdd m 0) = 0 := by rw [hcorner]; decide
  have e11 : F (Fin.natAdd m 1) (Fin.natAdd m 1) = 1 := by rw [hcorner]; decide
  have rw' := rowDeg_natAdd_two F (1 : Fin 2)
  rw [e10, e11] at rw'
  have hF1 : ∀ j, F (Fin.natAdd m 1) (Fin.castAdd 2 j) ≤ 1 := fun j => h01 _ _
  rw [sum_fin_zeroOne_eq_card _ hF1] at rw'
  have hcW : cntB W =
      (univ.filter fun j : Fin m => F (Fin.natAdd m 1) (Fin.castAdd 2 j) ≠ 0).card :=
    cntB_decide_perm τ (fun j => F (Fin.natAdd m 1) (Fin.castAdd 2 j) ≠ 0)
  have c1 : 1 ≤ cntB W := by rw [hcW]; omega
  have hcw : rowDeg F (Fin.natAdd m 1) = cntB W + 1 := by rw [hcW]; omega
  rw [ru₀, ru₁, rsq, hcw] at hhigh
  -- the column `p` read off `F`
  have hSp : (fun i => decide (F (Fin.castAdd 2 (σ.symm i)) (Fin.natAdd m 0) ≠ 0)) =
      fun i => i == σ u₀ || i == σ u₁ := by
    funext i
    rw [hp]
    have e0 : (σ.symm i = u₀) ↔ (i = σ u₀) := Equiv.symm_apply_eq σ
    have e1 : (σ.symm i = u₁) ↔ (i = σ u₁) := Equiv.symm_apply_eq σ
    by_cases h0 : i = σ u₀ <;> by_cases h1 : i = σ u₁ <;> simp [e0, e1, h0, h1]
  obtain ⟨s, hs⟩ := exists_bitsOf W
  have hσ : σ u₀ ≠ σ u₁ := fun e => hu (σ.injective e)
  have hs₀ : σ sq ≠ σ u₀ := fun e => hsq₀ (σ.injective e)
  have hs₁ : σ sq ≠ σ u₁ := fun e => hsq₁ (σ.injective e)
  rcases lt_or_gt_of_ne hσ with hlt | hlt
  · have hchk := hX (σ u₀) (σ u₁) (σ sq) hlt hs₀ hs₁ s (by rw [hs]; exact c1)
      (by rw [hs]; omega)
    rw [hs, arrMat_toArr, ← hSp] at hchk
    exact t12_closureD_gen F h01 hnc σ τ hchild hcorner hx sq hq hchk
  · have hchk := hX (σ u₁) (σ u₀) (σ sq) hlt hs₁ hs₀ s (by rw [hs]; exact c1)
      (by rw [hs]; omega)
    have hcomm : (fun i => i == σ u₁ || i == σ u₀) = fun i => i == σ u₀ || i == σ u₁ := by
      funext i; exact Bool.or_comm _ _
    rw [hs, arrMat_toArr, hcomm, ← hSp] at hchk
    exact t12_closureD_gen F h01 hnc σ τ hchild hcorner hx sq hq hchk

/-- **Closure of `E_det` under the T1 inner step**, matrix form: the child is isomorphic to a
member `G` of `E_det` (rows to rows, or rows to columns if `tr`). -/
theorem t1_closure_memberD {m : ℕ} (G : Matrix (Fin m) (Fin m) ℕ) (hG : G ∈ membersDetOfSize m)
    (F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (h01 : IsZeroOne F) (hnc : NoContainM F)
    (hcorner : ∀ a b, F (Fin.natAdd m a) (Fin.natAdd m b) = if t12K a b then 1 else 0)
    (hx : ∀ j, F (Fin.natAdd m 0) (Fin.castAdd 2 j) = 0)
    (u₀ u₁ : Fin m) (hu : u₀ ≠ u₁)
    (hp : ∀ i, F (Fin.castAdd 2 i) (Fin.natAdd m 0) = if i = u₀ ∨ i = u₁ then 1 else 0)
    (sq : Fin m) (hsq₀ : sq ≠ u₀) (hsq₁ : sq ≠ u₁)
    (hq : ∀ i, F (Fin.castAdd 2 i) (Fin.natAdd m 1) = if i = sq then 1 else 0)
    (hdw : 2 ≤ rowDeg F (Fin.natAdd m 1))
    (hhigh : 3 ≤ isHigh (rowDeg F (Fin.castAdd 2 u₀)) + isHigh (rowDeg F (Fin.castAdd 2 u₁)) +
      isHigh (rowDeg F (Fin.castAdd 2 sq)) + isHigh (rowDeg F (Fin.natAdd m 1)))
    (σ τ : Equiv.Perm (Fin m)) (tr : Bool) (hchild : ∀ i j : Fin m,
      F (Fin.castAdd 2 i) (Fin.castAdd 2 j) = if tr then G (τ j) (σ i) else G (σ i) (τ j)) :
    FrameConcl F := by
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩⟩ := t1ClosedD_members m G hG
  cases tr with
  | false =>
    exact t1_closureD h₁ F h01 hnc σ τ (fun i j => by simpa using hchild i j) hcorner hx u₀ u₁ hu
      hp sq hsq₀ hsq₁ hq hdw hhigh
  | true =>
    exact t1_closureD h₂ F h01 hnc σ τ (fun i j => by simpa using hchild i j) hcorner hx u₀ u₁ hu
      hp sq hsq₀ hsq₁ hq hdw hhigh

/-! ### The real-graph form -/

section Real

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- **The T1 frame closure for a real graph, for `|det|`.** New rows `x, w` and columns `p, q` with
`x ∼ p, q`, `w ∼ q`, `w ≁ p`; `x` has no other neighbours; `p` has exactly the further neighbours
`u₀ ≠ u₁`, `q` exactly `sq ∉ {u₀, u₁}`; `w` has degree `≥ 2`, and at least three of `u₀, u₁, sq,
w` have degree `≥ 4`. If `H` has no containment and the grandchild `H - x - w - p - q` is a member
part of `E_det`, then `|det H| ≤ c* Ψ(H)` or `H` is a member part of `E_det`. -/
theorem t1_closure_realD (h01 : ZeroOneOn A R C) (hnc : NoContain A R C) {x w sq u₀ u₁ : ι}
    {p q : κ} (hx : x ∈ R) (hw : w ∈ R) (hxw : x ≠ w) (hp : p ∈ C) (hq : q ∈ C) (hpq : p ≠ q)
    (hxp : A x p ≠ 0) (hxq : A x q ≠ 0) (hwq : A w q ≠ 0) (hwp : A w p = 0)
    (hxo : ∀ j ∈ C, j ≠ p → j ≠ q → A x j = 0)
    (hu₀ : u₀ ∈ R) (hu₀x : u₀ ≠ x) (hu₀w : u₀ ≠ w) (hu₀p : A u₀ p ≠ 0)
    (hu₁ : u₁ ∈ R) (hu₁x : u₁ ≠ x) (hu₁w : u₁ ≠ w) (hu₁p : A u₁ p ≠ 0) (hu : u₀ ≠ u₁)
    (hpo : ∀ i ∈ R, i ≠ x → i ≠ w → i ≠ u₀ → i ≠ u₁ → A i p = 0)
    (hsq : sq ∈ R) (hsqx : sq ≠ x) (hsqw : sq ≠ w) (hsqq : A sq q ≠ 0)
    (hsq₀ : sq ≠ u₀) (hsq₁ : sq ≠ u₁)
    (hqo : ∀ i ∈ R, i ≠ x → i ≠ w → i ≠ sq → A i q = 0)
    (hdw : 2 ≤ rdeg A C w)
    (hhigh : 3 ≤ isHigh (rdeg A C u₀) + isHigh (rdeg A C u₁) + isHigh (rdeg A C sq) +
      isHigh (rdeg A C w))
    (hm : IsMemberPartD A ((R.erase w).erase x) ((C.erase q).erase p)) :
    IHBoundD A R C cStar ∨ IsMemberPartD A R C := by
  have hu₀X : u₀ ∈ (R.erase w).erase x := mem_erase.mpr ⟨hu₀x, mem_erase.mpr ⟨hu₀w, hu₀⟩⟩
  have hu₁X : u₁ ∈ (R.erase w).erase x := mem_erase.mpr ⟨hu₁x, mem_erase.mpr ⟨hu₁w, hu₁⟩⟩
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
      if i = eR.symm ⟨u₀, hu₀X⟩ ∨ i = eR.symm ⟨u₁, hu₁X⟩ then 1 else 0 := by
    intro i
    simp only [hF, Matrix.of_apply, hRc, hC0]
    by_cases h0 : i = eR.symm ⟨u₀, hu₀X⟩
    · rw [if_pos (Or.inl h0), h0, Equiv.apply_symm_apply]; exact one_of hu₀ hp hu₀p
    by_cases h1 : i = eR.symm ⟨u₁, hu₁X⟩
    · rw [if_pos (Or.inr h1), h1, Equiv.apply_symm_apply]; exact one_of hu₁ hp hu₁p
    rw [if_neg (by tauto)]
    have hiX := (eR i).2
    exact hpo _ (mem_of_mem_erase (mem_of_mem_erase hiX)) (ne_of_mem_erase hiX)
      (ne_of_mem_erase (mem_of_mem_erase hiX)) (fun e => h0 ((hidx hu₀X i).mp e))
      (fun e => h1 ((hidx hu₁X i).mp e))
  -- degrees, through the enumeration
  have h01' : ∀ i ∈ R, ∀ j ∈ C, A i j ≤ 1 := fun i hi j hj => h01 i hi j hj
  have hrd : ∀ k, rowDeg F k = rdeg A C (eR' k) := PairJoin.rowDeg_of_enum A eR' eC' h01'
  have hd : ∀ {z : ι} (hz : z ∈ (R.erase w).erase x),
      rowDeg F (Fin.castAdd 2 (eR.symm ⟨z, hz⟩)) = rdeg A C z := by
    intro z hz; rw [hrd, hRc, Equiv.apply_symm_apply]
  have hdwF : rowDeg F (Fin.natAdd n 1) = rdeg A C w := by rw [hrd, hR1]
  have hne : ∀ {a b : ι} (ha : a ∈ (R.erase w).erase x) (hb : b ∈ (R.erase w).erase x), a ≠ b →
      eR.symm ⟨a, ha⟩ ≠ eR.symm ⟨b, hb⟩ := fun ha hb hab e =>
    hab (congrArg Subtype.val (eR.symm.injective e))
  exact t1_closure_memberD G hG F hF01 hncF hcorner hxF _ _ (hne hu₀X hu₁X hu) hpF _
    (hne hsqX hu₀X hsq₀) (hne hsqX hu₁X hsq₁) hqF (by rw [hdwF]; exact hdw)
    (by rw [hd hu₀X, hd hu₁X, hd hsqX, hdwF]; exact hhigh)
    (Equiv.refl _) (Equiv.refl _) tr (fun i j => by
      simp only [hF, Matrix.of_apply, hRc, hCc, htr, Equiv.refl_apply])

end Real

/-! ### The T1 configuration without containment -/

section Cfg

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ} {x : ι} {p q : κ} {u₀ u₁ w₀ w₁ : ι}

namespace T1Cfg

/-- `deg x = 2`. -/
theorem rdeg_x (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) : rdeg A C x = 2 :=
  rdeg_eq_two t.hp t.hq t.hpq t.hxp t.hxq t.hrow

/-- **The `u`'s are not adjacent to `q`** (no containment: `N(x) = {p, q} ⊆ N(u)` otherwise). -/
theorem u_qD (h01 : ZeroOneOn A R C) (hnc : NoContain A R C)
    (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) {u : ι} (hu : u = u₀ ∨ u = u₁) : A u q = 0 := by
  obtain ⟨huR, hux, hup⟩ := t.memU hu
  exact NoContain.zero_of_two h01 hnc t.hx huR (Ne.symm hux) t.hp t.hq t.hpq.symm t.hxp hup
    t.hxq t.rdeg_x.le

/-- **The `w`'s are not adjacent to `p`** (no containment). -/
theorem w_pD (h01 : ZeroOneOn A R C) (hnc : NoContain A R C)
    (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) {w : ι} (hw : w = w₀ ∨ w = w₁) : A w p = 0 :=
  t.swap.u_qD h01 hnc hw

theorem u_ne_wD (h01 : ZeroOneOn A R C) (hnc : NoContain A R C)
    (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁) {u w : ι} (hu : u = u₀ ∨ u = u₁)
    (hw : w = w₀ ∨ w = w₁) : u ≠ w := fun e =>
  (t.memW hw).2.2 (e ▸ t.u_qD h01 hnc hu)

/-- **The T1 grandchild frame for `|det|`**: if `G_{w₀} = H - x - p - q - w₀` is a member part of
`E_det` and at least three of the four outer neighbours have degree `≥ 4`, then
`|det H| ≤ c* Ψ(H)` or `H` is a member part. -/
theorem frameD (h01 : ZeroOneOn A R C) (hnc : NoContain A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (t : T1Cfg A R C x p q u₀ u₁ w₀ w₁)
    (hhigh : 3 ≤ isHigh (rdeg A C u₀) + isHigh (rdeg A C u₁) + isHigh (rdeg A C w₀) +
      isHigh (rdeg A C w₁))
    (hm : IsMemberPartD A ((R.erase x).erase w₀) ((C.erase p).erase q)) :
    IHBoundD A R C cStar ∨ IsMemberPartD A R C := by
  obtain ⟨hw₀R, hw₀x, hw₀q⟩ := t.memW (Or.inl rfl)
  obtain ⟨hw₁R, hw₁x, hw₁q⟩ := t.memW (Or.inr rfl)
  obtain ⟨hu₀R, hu₀x, hu₀p⟩ := t.memU (Or.inl rfl)
  obtain ⟨hu₁R, hu₁x, hu₁p⟩ := t.memU (Or.inr rfl)
  have hdw : 2 ≤ rdeg A C w₀ := hmin (.inl w₀) (inl_mem_disjSum.mpr hw₀R)
  refine t1_closure_realD h01 hnc (x := x) (w := w₀) (sq := w₁) (u₀ := u₀) (u₁ := u₁) (p := p)
    (q := q) t.hx hw₀R (Ne.symm hw₀x) t.hp t.hq t.hpq t.hxp t.hxq hw₀q
    (t.w_pD h01 hnc (Or.inl rfl)) ?_ hu₀R hu₀x (t.u_ne_wD h01 hnc (Or.inl rfl) (Or.inl rfl)) hu₀p
    hu₁R hu₁x (t.u_ne_wD h01 hnc (Or.inr rfl) (Or.inl rfl)) hu₁p t.hu ?_ hw₁R hw₁x
    (Ne.symm t.hw) hw₁q (Ne.symm (t.u_ne_wD h01 hnc (Or.inl rfl) (Or.inr rfl)))
    (Ne.symm (t.u_ne_wD h01 hnc (Or.inr rfl) (Or.inr rfl))) ?_ hdw (by omega)
    (by rwa [erase_right_comm, erase_right_comm (s := C)] at hm)
  · intro j hj hjp hjq
    by_contra hA
    rcases t.hrow j hj hA with e | e
    · exact hjp e
    · exact hjq e
  · intro i hi hix hiw hiu₀ hiu₁
    by_contra hA
    rcases t.nbrP hi hA with e | e | e
    · exact hix e
    · exact hiu₀ e
    · exact hiu₁ e
  · intro i hi hix hiw₀ hiw₁
    by_contra hA
    rcases t.nbrQ hi hA with e | e | e
    · exact hix e
    · exact hiw₀ e
    · exact hiw₁ e

end T1Cfg

end Cfg

end ABW
