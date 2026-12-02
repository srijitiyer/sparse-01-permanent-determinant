import ABWDetClosure2

/-!
# Milestone 7 for `|det|`: frame closures, part 3 (path frames of `E15`; completeness)

The path-frame checks of `E15` (both orientations), then completeness:
* `path_closureD`: a 0-1 matrix `F` without containment whose last two rows and columns form the
  path pattern `y₀ - x₁ - y₂ - x₃` (`x₃ ≁ y₀`, `x₁` and `y₂` without other neighbours) and whose
  `y₀` and `x₃` have between one and three old neighbours, with child `X`, satisfies
  `h_det(F) ≤ c*` or is isomorphic to a member of `E_det`;
* `path_closure_realD`: the real-graph form (the permanent's `path_closure_real` without
  `C₄`-freeness, with no containment and the attachment bounds).
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace ABW

/-! #### The checks of `E15` (`native_decide`) -/

/-- The path frames of `E15` (8464 frames, 4427 without containment, 0 exceptional). -/
theorem pathClosedD_E15 : PathClosedD E15 [] := by
  native_decide

/-- The path frames of `E15ᵀ` (8464 frames, 4427 without containment, 0 exceptional). -/
theorem pathClosedD_E15T : PathClosedD E15ᵀ [] := by
  native_decide

/-! #### Completeness -/

/-- Every member of `E_det`, in both orientations, has checked path frames. -/
theorem pathClosedD_members : ∀ m (G : Matrix (Fin m) (Fin m) ℕ), G ∈ membersDetOfSize m →
    (∃ c, PathClosedD G c) ∧ ∃ c, PathClosedD Gᵀ c :=
  membersDet_rec14 ⟨⟨_, pathClosedD_E01⟩, ⟨_, pathClosedD_E01T⟩⟩
    ⟨⟨_, pathClosedD_E02⟩, ⟨_, pathClosedD_E02T⟩⟩ ⟨⟨_, pathClosedD_E03⟩, ⟨_, pathClosedD_E03T⟩⟩
    ⟨⟨_, pathClosedD_E05⟩, ⟨_, pathClosedD_E05T⟩⟩ ⟨⟨_, pathClosedD_E06⟩, ⟨_, pathClosedD_E06T⟩⟩
    ⟨⟨_, pathClosedD_E07⟩, ⟨_, pathClosedD_E07T⟩⟩ ⟨⟨_, pathClosedD_E08⟩, ⟨_, pathClosedD_E08T⟩⟩
    ⟨⟨_, pathClosedD_E16⟩, ⟨_, pathClosedD_E16T⟩⟩ ⟨⟨_, pathClosedD_E09⟩, ⟨_, pathClosedD_E09T⟩⟩
    ⟨⟨_, pathClosedD_E11⟩, ⟨_, pathClosedD_E11T⟩⟩ ⟨⟨_, pathClosedD_E12⟩, ⟨_, pathClosedD_E12T⟩⟩
    ⟨⟨_, pathClosedD_E13⟩, ⟨_, pathClosedD_E13T⟩⟩ ⟨⟨_, pathClosedD_E14⟩, ⟨_, pathClosedD_E14T⟩⟩
    ⟨⟨_, pathClosedD_E15⟩, ⟨_, pathClosedD_E15T⟩⟩

/-- The size of a set read off a matrix row, through a permutation. -/
theorem cntB_decide_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (P : Fin m → Prop) [DecidablePred P] :
    cntB (fun i => decide (P (σ.symm i))) = (univ.filter P).card := by
  unfold cntB
  rw [countP_finRange_eq_card]
  simp only [decide_eq_true_eq]
  exact card_filter_perm_symm σ P

/-- **Completeness of the path frames for `|det|`.** -/
theorem path_closureD {m : ℕ} {X : Matrix (Fin m) (Fin m) ℕ} {certs : List (IsoCert (m + 2))}
    (hX : PathClosedD X certs) (F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (h01 : IsZeroOne F)
    (hnc : NoContainM F) (σ τ : Equiv.Perm (Fin m))
    (hchild : ∀ i j : Fin m, F (Fin.castAdd 2 i) (Fin.castAdd 2 j) = X (σ i) (τ j))
    (hcorner : ∀ a b : Fin 2, F (Fin.natAdd m a) (Fin.natAdd m b) = if a = 1 ∧ b = 0 then 0 else 1)
    (hx1 : ∀ j : Fin m, F (Fin.natAdd m 0) (Fin.castAdd 2 j) = 0)
    (hy2 : ∀ i : Fin m, F (Fin.castAdd 2 i) (Fin.natAdd m 1) = 0)
    (hS0 : 1 ≤ (univ.filter fun i : Fin m => F (Fin.castAdd 2 i) (Fin.natAdd m 0) ≠ 0).card)
    (hS0' : (univ.filter fun i : Fin m => F (Fin.castAdd 2 i) (Fin.natAdd m 0) ≠ 0).card ≤ 3)
    (hS1 : 1 ≤ (univ.filter fun j : Fin m => F (Fin.natAdd m 1) (Fin.castAdd 2 j) ≠ 0).card)
    (hS1' : (univ.filter fun j : Fin m => F (Fin.natAdd m 1) (Fin.castAdd 2 j) ≠ 0).card ≤ 3) :
    FrameConcl F := by
  set S0 : Fin m → Bool := fun i => decide (F (Fin.castAdd 2 (σ.symm i)) (Fin.natAdd m 0) ≠ 0)
    with hS0d
  set S1 : Fin m → Bool := fun j => decide (F (Fin.natAdd m 1) (Fin.castAdd 2 (τ.symm j)) ≠ 0)
    with hS1d
  set M := pathFrame X S0 S1 with hM
  have hFM : ∀ i j, F i j = M (extAdd 2 σ i) (extAdd 2 τ j) := by
    intro i j
    induction i using Fin.addCases with
    | left a =>
      induction j using Fin.addCases with
      | left b => rw [extAdd_castAdd, extAdd_castAdd, hM, pathFrame_cc, hchild]
      | right b =>
        rw [extAdd_castAdd, extAdd_natAdd, hM]
        fin_cases b
        · show F (Fin.castAdd 2 a) (Fin.natAdd m 0) = pathFrame X S0 S1 _ (Fin.natAdd m 0)
          rw [pathFrame_c0]
          have := h01 (Fin.castAdd 2 a) (Fin.natAdd m 0)
          simp only [hS0d, Equiv.symm_apply_apply]
          by_cases h0 : F (Fin.castAdd 2 a) (Fin.natAdd m 0) = 0
          · simp [h0]
          · simp [h0]; omega
        · show F (Fin.castAdd 2 a) (Fin.natAdd m 1) = pathFrame X S0 S1 _ (Fin.natAdd m 1)
          rw [pathFrame_c1, hy2]
    | right a =>
      induction j using Fin.addCases with
      | left b =>
        rw [extAdd_natAdd, extAdd_castAdd, hM]
        fin_cases a
        · show F (Fin.natAdd m 0) (Fin.castAdd 2 b) = pathFrame X S0 S1 (Fin.natAdd m 0) _
          rw [pathFrame_0c, hx1]
        · show F (Fin.natAdd m 1) (Fin.castAdd 2 b) = pathFrame X S0 S1 (Fin.natAdd m 1) _
          rw [pathFrame_1c]
          have := h01 (Fin.natAdd m 1) (Fin.castAdd 2 b)
          simp only [hS1d, Equiv.symm_apply_apply]
          by_cases h0 : F (Fin.natAdd m 1) (Fin.castAdd 2 b) = 0
          · simp [h0]
          · simp [h0]; omega
      | right b => rw [extAdd_natAdd, extAdd_natAdd, hM, pathFrame_nn, hcorner]
  have hc0 : cntB S0 = (univ.filter fun i : Fin m => F (Fin.castAdd 2 i) (Fin.natAdd m 0) ≠ 0).card :=
    cntB_decide_perm σ (fun i => F (Fin.castAdd 2 i) (Fin.natAdd m 0) ≠ 0)
  have hc1 : cntB S1 = (univ.filter fun j : Fin m => F (Fin.natAdd m 1) (Fin.castAdd 2 j) ≠ 0).card :=
    cntB_decide_perm τ (fun j => F (Fin.natAdd m 1) (Fin.castAdd 2 j) ≠ 0)
  have hMnc : NoContainM M := hnc.of_perm (extAdd 2 σ) (extAdd 2 τ) hFM
  obtain ⟨a, ha⟩ := exists_bitsOf S0
  obtain ⟨b, hb⟩ := exists_bitsOf S1
  have hchk := hX a b (by rw [ha, hc0]; exact hS0) (by rw [ha, hc0]; exact hS0')
    (by rw [hb, hc1]; exact hS1) (by rw [hb, hc1]; exact hS1')
  rw [ha, hb, arrMat_toArr, ← hM] at hchk
  exact (hchk.concl hMnc).of_perm (extAdd 2 σ) (extAdd 2 τ) hFM

/-- **Closure of `E_det` under the thread rule with four new vertices**, matrix form: the child is
isomorphic to a member `G` of `E_det`. -/
theorem path_closure_memberD {m : ℕ} (G : Matrix (Fin m) (Fin m) ℕ) (hG : G ∈ membersDetOfSize m)
    (F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (h01 : IsZeroOne F) (hnc : NoContainM F)
    (hcorner : ∀ a b : Fin 2, F (Fin.natAdd m a) (Fin.natAdd m b) = if a = 1 ∧ b = 0 then 0 else 1)
    (hx1 : ∀ j : Fin m, F (Fin.natAdd m 0) (Fin.castAdd 2 j) = 0)
    (hy2 : ∀ i : Fin m, F (Fin.castAdd 2 i) (Fin.natAdd m 1) = 0)
    (hS0 : 1 ≤ (univ.filter fun i : Fin m => F (Fin.castAdd 2 i) (Fin.natAdd m 0) ≠ 0).card)
    (hS0' : (univ.filter fun i : Fin m => F (Fin.castAdd 2 i) (Fin.natAdd m 0) ≠ 0).card ≤ 3)
    (hS1 : 1 ≤ (univ.filter fun j : Fin m => F (Fin.natAdd m 1) (Fin.castAdd 2 j) ≠ 0).card)
    (hS1' : (univ.filter fun j : Fin m => F (Fin.natAdd m 1) (Fin.castAdd 2 j) ≠ 0).card ≤ 3)
    (σ τ : Equiv.Perm (Fin m)) (tr : Bool) (hchild : ∀ i j : Fin m,
      F (Fin.castAdd 2 i) (Fin.castAdd 2 j) = if tr then G (τ j) (σ i) else G (σ i) (τ j)) :
    FrameConcl F := by
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩⟩ := pathClosedD_members m G hG
  cases tr with
  | false =>
    exact path_closureD h₁ F h01 hnc σ τ (fun i j => by simpa using hchild i j) hcorner hx1 hy2
      hS0 hS0' hS1 hS1'
  | true =>
    exact path_closureD h₂ F h01 hnc σ τ (fun i j => by simpa using hchild i j) hcorner hx1 hy2
      hS0 hS0' hS1 hS1'

section Real

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- **The path frame closure for a real graph, for `|det|`** (`L = 2`, child `H - P - p₀ - q`;
`L = 3`, child `H - P - p₀`; `L = 4` with adjacent ends, child `H - P`). Rows `x₁, x₃`, columns
`y₀, y₂`, the path `y₀ - x₁ - y₂ - x₃` with `x₃ ≁ y₀`; `x₁` and `y₂` have no other neighbours;
`y₀` and `x₃` have between one and three neighbours in the child
`H - x₁ - x₃ - y₀ - y₂`. If `H` has no containment and the child is a member part of `E_det`,
then `|det H| ≤ c* Ψ(H)` or `H` is a member part of `E_det`. -/
theorem path_closure_realD (h01 : ZeroOneOn A R C) (hnc : NoContain A R C) {x₁ x₃ : ι}
    {y₀ y₂ : κ} (hx₁ : x₁ ∈ R) (hx₃ : x₃ ∈ R) (hx : x₁ ≠ x₃) (hy₀ : y₀ ∈ C) (hy₂ : y₂ ∈ C)
    (hy : y₀ ≠ y₂) (h10 : A x₁ y₀ ≠ 0) (h12 : A x₁ y₂ ≠ 0) (h32 : A x₃ y₂ ≠ 0) (h30 : A x₃ y₀ = 0)
    (hx₁o : ∀ j ∈ C, j ≠ y₀ → j ≠ y₂ → A x₁ j = 0)
    (hy₂o : ∀ i ∈ R, i ≠ x₁ → i ≠ x₃ → A i y₂ = 0)
    (hS0 : 1 ≤ (((R.erase x₃).erase x₁).filter fun i => A i y₀ ≠ 0).card)
    (hS0' : (((R.erase x₃).erase x₁).filter fun i => A i y₀ ≠ 0).card ≤ 3)
    (hS1 : 1 ≤ (((C.erase y₂).erase y₀).filter fun j => A x₃ j ≠ 0).card)
    (hS1' : (((C.erase y₂).erase y₀).filter fun j => A x₃ j ≠ 0).card ≤ 3)
    (hm : IsMemberPartD A ((R.erase x₃).erase x₁) ((C.erase y₂).erase y₀)) :
    IHBoundD A R C cStar ∨ IsMemberPartD A R C := by
  obtain ⟨n, eR, eC, G, hG, hX⟩ := hm.exists_eq
  obtain ⟨eR', hRc, hR0, hR1⟩ := exists_enumLast2 hx₃ hx₁ hx.symm eR
  obtain ⟨eC', hCc, hC0, hC1⟩ := exists_enumLast2 hy₂ hy₀ hy.symm eC
  set F : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ := Matrix.of fun k l => A (eR' k) (eC' l) with hF
  refine closure_real_ofD h01 eR' eC' ?_
  have one_of : ∀ {i j}, i ∈ R → j ∈ C → A i j ≠ 0 → A i j = 1 := fun hi hj hA => by
    have := h01 _ hi _ hj; omega
  have hcorner : ∀ a b : Fin 2, F (Fin.natAdd n a) (Fin.natAdd n b) =
      if a = 1 ∧ b = 0 then 0 else 1 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [hF, hR0, hR1, hC0, hC1, one_of hx₁ hy₀ h10, one_of hx₁ hy₂ h12,
        one_of hx₃ hy₂ h32, h30]
  have hx1 : ∀ j : Fin n, F (Fin.natAdd n 0) (Fin.castAdd 2 j) = 0 := by
    intro j
    simp only [hF, Matrix.of_apply, hR0, hCc]
    have hj := (eC j).2
    exact hx₁o _ (mem_of_mem_erase (mem_of_mem_erase hj)) (ne_of_mem_erase hj)
      (ne_of_mem_erase (mem_of_mem_erase hj))
  have hy2 : ∀ i : Fin n, F (Fin.castAdd 2 i) (Fin.natAdd n 1) = 0 := by
    intro i
    simp only [hF, Matrix.of_apply, hRc, hC1]
    have hi := (eR i).2
    exact hy₂o _ (mem_of_mem_erase (mem_of_mem_erase hi)) (ne_of_mem_erase hi)
      (ne_of_mem_erase (mem_of_mem_erase hi))
  have hc0 : (univ.filter fun i : Fin n => F (Fin.castAdd 2 i) (Fin.natAdd n 0) ≠ 0).card =
      (((R.erase x₃).erase x₁).filter fun i => A i y₀ ≠ 0).card := by
    simp only [hF, Matrix.of_apply, hRc, hC0]
    exact card_filter_enum eR (fun i => A i y₀ ≠ 0)
  have hc1 : (univ.filter fun j : Fin n => F (Fin.natAdd n 1) (Fin.castAdd 2 j) ≠ 0).card =
      (((C.erase y₂).erase y₀).filter fun j => A x₃ j ≠ 0).card := by
    simp only [hF, Matrix.of_apply, hR1, hCc]
    exact card_filter_enum eC (fun j => A x₃ j ≠ 0)
  have hncF := noContainM_of_enum h01 hnc eR' eC'
  rcases hX with hX | hX
  · exact path_closure_memberD G hG F (isZeroOne_of_enum h01 eR' eC') hncF hcorner hx1 hy2
      (hc0 ▸ hS0) (hc0 ▸ hS0') (hc1 ▸ hS1) (hc1 ▸ hS1') (Equiv.refl _) (Equiv.refl _) false
      (fun i j => by simp [hF, hRc, hCc, hX])
  · exact path_closure_memberD G hG F (isZeroOne_of_enum h01 eR' eC') hncF hcorner hx1 hy2
      (hc0 ▸ hS0) (hc0 ▸ hS0') (hc1 ▸ hS1) (hc1 ▸ hS1') (Equiv.refl _) (Equiv.refl _) true
      (fun i j => by simp [hF, hRc, hCc, hX, Matrix.transpose_apply])

end Real

end ABW
