import ABWDetStepThread

/-!
# Milestone 7 for `|det|`: frame closures, part 1 (infrastructure and one-row-one-column frames)

**The design.** As in the permanent library (`ABWClosure`, `ABWClosure2`), a *frame* is a member `X`
of `E_det` (either orientation) plus a few new vertices; a rule whose child is a member part makes
`H` isomorphic to a frame, and each frame is checked directly: either `h_det ≤ c*`, or the frame is
isomorphic to a member of `E_det` (then `H` is a member part, excluded in the step).

**Differences from the permanent checks.**
* **No 4-cycle filter.** The permanent frames were filtered by `C₄`-freeness; here the filter is
  *no containment* (`NoContainM`), the condition left after rule R⊆. A frame without a 4-cycle is
  checked as well (a superset), so the checks need no `C₄` hypothesis at all. (Almost every frame
  with containment-free attachments has a 4-cycle anyway: 11,679 of the 12,596 rc frames.)
* **Fast evaluation.** Each frame is evaluated once into an array (`toArr`, `arrMat`,
  `arrMat_toArr`), and attachment sets are enumerated as bitmasks (`bitsOf`, `exists_bitsOf`).
* `FrameOKD certs M`: no containment and `h_det(M) > c*` (computed with `detRec`) imply that `M`
  is isomorphic to a member of `E_det` by one of the certificates.

**One-row-one-column frames** (`rcFrame X T S` of `ABWClosure2`, `|T| = 1`): a new row `x`
adjacent to one old column `q` and to a new column `y`, which is adjacent to the old rows `S`.
They are the frames of a thread of length 1 (`x` interior, `y = p₀`, child `H - x - p₀ = X`) and
of a thread of length 2 with child `H - P = X` (`|S| = 1`). Counts (`runs/lean_support/
detframes.py rc`): 12,596 frames, 1,643 without containment, 49 exceptional, all isomorphic to
members of `E_det` (one `E05` frame is `E16`); the worst non-exceptional frame has
`|det| ≤ c* Ψ` (ratio 1.0000).

`thread1_closure_realD`: the real-graph form, as `thread1_closure_real` without `C₄`-freeness.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace ABW

/-! ### Fast evaluation: matrices stored in arrays, sets as bitmasks -/

/-- A square matrix read from a flat array (row-major). -/
@[noinline] def arrMat (n : ℕ) (a : Array ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j => a.getD (finProdFinEquiv (i, j) : ℕ) 0

/-- The entries of a square matrix, row-major. -/
def toArr {n : ℕ} (F : Matrix (Fin n) (Fin n) ℕ) : Array ℕ :=
  Array.ofFn fun k : Fin (n * n) => F (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem arrMat_toArr {n : ℕ} (F : Matrix (Fin n) (Fin n) ℕ) : arrMat n (toArr F) = F := by
  funext i j
  simp only [arrMat, Array.getD_eq_getD_getElem?, toArr, Array.getElem?_ofFn,
    dif_pos (finProdFinEquiv (i, j)).2, Option.getD_some, Fin.eta, Equiv.symm_apply_apply]

/-- The subset of `Fin m` coded by the binary digits of `a`. -/
def bitsOf {m : ℕ} (a : ℕ) : Fin m → Bool := fun i => a / 2 ^ (i : ℕ) % 2 == 1

/-- Every subset of `Fin m` is coded by a number below `2^m`. -/
theorem exists_bitsOf {m : ℕ} (S : Fin m → Bool) : ∃ a : Fin (2 ^ m), bitsOf a.1 = S := by
  refine ⟨finFunctionFinEquiv (fun i => if S i then 1 else 0), funext fun i => ?_⟩
  have h := congrFun (finFunctionFinEquiv.symm_apply_apply
    (fun i : Fin m => (if S i then 1 else 0 : Fin 2))) i
  have hv := congrArg Fin.val h
  rw [finFunctionFinEquiv_symm_apply_val] at hv
  unfold bitsOf
  rw [hv]
  cases S i <;> simp

/-- The indicator of one index. -/
def oneAt {m : ℕ} (q : Fin m) : Fin m → Bool := fun j => j == q

/-! ### No containment for matrices -/

/-- **No containment** for a matrix: no row's support of size `≥ 2` lies in another row's support,
and likewise for columns. -/
def NoContainM {n : ℕ} (F : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  (∀ x : Fin n, 2 ≤ rowDeg F x → ∀ y : Fin n, y ≠ x → ¬ ∀ j, F x j ≤ F y j) ∧
    (∀ x : Fin n, 2 ≤ colDeg F x → ∀ y : Fin n, y ≠ x → ¬ ∀ i, F i x ≤ F i y)

instance {n : ℕ} (F : Matrix (Fin n) (Fin n) ℕ) : Decidable (NoContainM F) := by
  unfold NoContainM; infer_instance

/-- No containment is invariant under row and column permutations. -/
theorem NoContainM.of_perm {n : ℕ} {F M : Matrix (Fin n) (Fin n) ℕ} (hF : NoContainM F)
    (σ τ : Equiv.Perm (Fin n)) (hFM : ∀ i j, F i j = M (σ i) (τ j)) : NoContainM M := by
  refine ⟨fun x hx y hyx hle => ?_, fun x hx y hyx hle => ?_⟩
  · refine hF.1 (σ.symm x) ?_ (σ.symm y) (fun e => hyx (σ.symm.injective e)) fun j => ?_
    · have : rowDeg F (σ.symm x) = rowDeg M x := by
        unfold rowDeg; simp only [hFM, Equiv.apply_symm_apply]
        exact Equiv.sum_comp τ (fun j => M x j)
      omega
    · rw [hFM, hFM, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hle _
  · refine hF.2 (τ.symm x) ?_ (τ.symm y) (fun e => hyx (τ.symm.injective e)) fun i => ?_
    · have : colDeg F (τ.symm x) = colDeg M x := by
        unfold colDeg; simp only [hFM, Equiv.apply_symm_apply]
        exact Equiv.sum_comp σ (fun i => M i x)
      omega
    · rw [hFM, hFM, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hle _

section Enum

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- **No containment in a graph gives no containment in any enumeration of it.** -/
theorem noContainM_of_enum (h01 : ZeroOneOn A R C) (hnc : NoContain A R C) {n : ℕ}
    (eR : Fin n ≃ R) (eC : Fin n ≃ C) : NoContainM (Matrix.of fun k l => A (eR k) (eC l)) := by
  refine ⟨fun x hx y hyx hle => ?_, fun x hx y hyx hle => ?_⟩
  · rw [PairJoin.rowDeg_of_enum A eR eC h01] at hx
    refine hnc.1 (eR x) (eR x).2 (eR y) (eR y).2
      (fun e => hyx (eR.injective (Subtype.ext e.symm))) hx fun j hj => ?_
    have := hle (eC.symm ⟨j, hj⟩)
    simpa using this
  · rw [PairJoin.colDeg_of_enum A eR eC h01] at hx
    refine hnc.2 (eC x) (eC x).2 (eC y) (eC y).2
      (fun e => hyx (eC.injective (Subtype.ext e.symm))) hx fun i hi => ?_
    have := hle (eR.symm ⟨i, hi⟩)
    simpa using this

end Enum

/-! ### The per-frame check -/

/-- **The check of one frame**: if `M` has no containment and `h_det(M) > c*`, then `M` is
isomorphic to a member of `E_det` by one of the certificates. -/
def FrameOKD {n : ℕ} (certs : List (IsoCert n)) (M : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  NoContainM M → excDetB M = true →
    ∃ c ∈ certs, c.G ∈ membersDetOfSize n ∧ IsoBy M c.G c.σ c.τ c.tr

instance {n : ℕ} (certs : List (IsoCert n)) (M : Matrix (Fin n) (Fin n) ℕ) :
    Decidable (FrameOKD certs M) := by
  unfold FrameOKD; infer_instance

/-- The conclusion of a frame check. -/
def FrameConcl {n : ℕ} (F : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  hRatioDet F ≤ cStar ∨ ∃ G ∈ membersDetOfSize n, ∃ σ τ : Fin n → Fin n, ∃ tr : Bool,
    IsoBy F G σ τ tr

theorem FrameOKD.concl {n : ℕ} {certs : List (IsoCert n)} {M : Matrix (Fin n) (Fin n) ℕ}
    (h : FrameOKD certs M) (hnc : NoContainM M) : FrameConcl M := by
  cases hb : excDetB M with
  | false => exact Or.inl (hRatioDet_le_of_excDetB hb)
  | true =>
    obtain ⟨c, -, hcG, hiso⟩ := h hnc hb
    exact Or.inr ⟨c.G, hcG, c.σ, c.τ, c.tr, hiso⟩

/-- The conclusion is invariant under row and column permutations. -/
theorem FrameConcl.of_perm {n : ℕ} {F M : Matrix (Fin n) (Fin n) ℕ} (σ τ : Equiv.Perm (Fin n))
    (hFM : ∀ i j, F i j = M (σ i) (τ j)) (h : FrameConcl M) : FrameConcl F := by
  rcases h with hle | ⟨G, hG, σ', τ', tr, hiso⟩
  · left
    rwa [hRatioDet_of_isoBy (σ := σ) (τ := τ) (tr := false)
      ⟨σ.injective, τ.injective, fun i j => by simpa using hFM i j⟩]
  · right
    refine ⟨G, hG, σ' ∘ σ, τ' ∘ τ, tr, hiso.1.comp σ.injective, hiso.2.1.comp τ.injective,
      fun i j => ?_⟩
    rw [hFM]; exact hiso.2.2 _ _

section Real

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- The conclusion of a frame check, transported to the real graph. -/
theorem closure_real_ofD (h01 : ZeroOneOn A R C) {n : ℕ} (eR : Fin n ≃ R) (eC : Fin n ≃ C)
    (h : FrameConcl (Matrix.of fun k l => A (eR k) (eC l))) :
    IHBoundD A R C cStar ∨ IsMemberPartD A R C := by
  rcases h with hle | ⟨G, hG, σ, τ, tr, hiso⟩
  · left
    have hΨ := Psi_pos A R C
    have e := detAbsSub_div_Psi A eR eC h01
    unfold IHBoundD
    rw [← e] at hle
    rwa [div_le_iff₀ hΨ] at hle
  · exact Or.inr ⟨n, eR, eC, G, hG, σ, τ, tr, hiso⟩

end Real

/-- **Recursion over the 14 members of `E_det`.** -/
theorem membersDet_rec14 {P : (n : ℕ) → Matrix (Fin n) (Fin n) ℕ → Prop}
    (h01 : P 1 E01) (h02 : P 3 E02) (h03 : P 4 E03) (h05 : P 4 E05) (h06 : P 5 E06)
    (h07 : P 5 E07) (h08 : P 5 E08) (h16 : P 5 E16) (h09 : P 6 E09) (h11 : P 6 E11)
    (h12 : P 7 E12) (h13 : P 7 E13) (h14 : P 7 E14) (h15 : P 8 E15) :
    ∀ n G, G ∈ membersDetOfSize n → P n G := by
  intro n G hG
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n <;>
      simp only [membersDetOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
    · subst hG; exact h01
    · subst hG; exact h02
    · rcases hG with rfl | rfl
      exacts [h03, h05]
    · rcases hG with rfl | rfl | rfl | rfl
      exacts [h06, h07, h08, h16]
    · rcases hG with rfl | rfl
      exacts [h09, h11]
    · rcases hG with rfl | rfl | rfl
      exacts [h12, h13, h14]
    · subst hG; exact h15
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    exact absurd hG (by simp [membersDetOfSize])

/-! ### One-row-one-column frames -/

/-- The check of the one-row-one-column frames of `X` with `|T| = 1` (`T = {q}`), every `S`. -/
def RCClosedD {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (certs : List (IsoCert (m + 1))) : Prop :=
  ∀ q : Fin m, ∀ s : Fin (2 ^ m),
    FrameOKD certs (arrMat (m + 1) (toArr (rcFrame X (oneAt q) (bitsOf s.1))))

instance {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (certs : List (IsoCert (m + 1))) :
    Decidable (RCClosedD X certs) := by
  unfold RCClosedD; infer_instance

/-! #### The checks (`native_decide`), both orientations of the 14 members of `E_det` -/

/-- The rc frames of `E01` (2 frames, 1 without containment, 0 exceptional). -/
theorem rcClosedD_E01 : RCClosedD E01 [] := by
  native_decide

/-- The rc frames of `E01ᵀ` (2 frames, 1 without containment, 0 exceptional). -/
theorem rcClosedD_E01T : RCClosedD E01ᵀ [] := by
  native_decide

/-- The rc frames of `E02` (24 frames, 6 without containment, 6 exceptional). -/
theorem rcClosedD_E02 : RCClosedD E02 [⟨E05, ![0, 2, 3, 1], ![0, 1, 3, 2], false⟩, ⟨E03, ![0, 1, 3, 2], ![0, 1, 2, 3], false⟩, ⟨E05, ![0, 3, 2, 1], ![1, 0, 3, 2], false⟩, ⟨E03, ![0, 3, 1, 2], ![1, 0, 2, 3], false⟩, ⟨E05, ![3, 0, 2, 1], ![1, 3, 0, 2], false⟩, ⟨E03, ![3, 0, 1, 2], ![1, 2, 0, 3], false⟩] := by
  native_decide

/-- The rc frames of `E02ᵀ` (24 frames, 6 without containment, 6 exceptional). -/
theorem rcClosedD_E02T : RCClosedD E02ᵀ [⟨E05, ![0, 2, 3, 1], ![0, 1, 3, 2], false⟩, ⟨E03, ![0, 1, 3, 2], ![0, 1, 2, 3], false⟩, ⟨E05, ![0, 3, 2, 1], ![1, 0, 3, 2], false⟩, ⟨E03, ![0, 3, 1, 2], ![1, 0, 2, 3], false⟩, ⟨E05, ![3, 0, 2, 1], ![1, 3, 0, 2], false⟩, ⟨E03, ![3, 0, 1, 2], ![1, 2, 0, 3], false⟩] := by
  native_decide

/-- The rc frames of `E03` (64 frames, 14 without containment, 8 exceptional). -/
theorem rcClosedD_E03 : RCClosedD E03 [⟨E08, ![0, 2, 3, 4, 1], ![0, 1, 3, 4, 2], false⟩, ⟨E06, ![0, 1, 2, 4, 3], ![0, 1, 2, 3, 4], false⟩, ⟨E07, ![0, 1, 2, 3, 4], ![0, 1, 2, 4, 3], false⟩, ⟨E07, ![0, 2, 1, 3, 4], ![0, 1, 4, 2, 3], false⟩, ⟨E07, ![1, 0, 2, 3, 4], ![0, 2, 1, 4, 3], false⟩, ⟨E07, ![2, 0, 1, 3, 4], ![0, 4, 1, 2, 3], false⟩, ⟨E07, ![1, 2, 0, 3, 4], ![0, 2, 4, 1, 3], false⟩, ⟨E07, ![2, 1, 0, 3, 4], ![0, 4, 2, 1, 3], false⟩] := by
  native_decide

/-- The rc frames of `E03ᵀ` (64 frames, 14 without containment, 8 exceptional). -/
theorem rcClosedD_E03T : RCClosedD E03ᵀ [⟨E07, ![1, 0, 3, 4, 2], ![0, 2, 3, 1, 4], false⟩, ⟨E07, ![1, 0, 4, 3, 2], ![0, 3, 2, 1, 4], false⟩, ⟨E07, ![1, 3, 0, 4, 2], ![2, 0, 3, 1, 4], false⟩, ⟨E07, ![1, 4, 0, 3, 2], ![3, 0, 2, 1, 4], false⟩, ⟨E07, ![1, 3, 4, 0, 2], ![2, 3, 0, 1, 4], false⟩, ⟨E07, ![1, 4, 3, 0, 2], ![3, 2, 0, 1, 4], false⟩, ⟨E08, ![4, 0, 2, 3, 1], ![1, 3, 4, 0, 2], false⟩, ⟨E06, ![4, 0, 1, 2, 3], ![1, 2, 3, 0, 4], false⟩] := by
  native_decide

/-- The rc frames of `E05` (64 frames, 15 without containment, 2 exceptional). -/
theorem rcClosedD_E05 : RCClosedD E05 [⟨E08, ![0, 1, 2, 4, 3], ![0, 1, 2, 3, 4], false⟩, ⟨E16, ![0, 1, 4, 2, 3], ![0, 1, 3, 4, 2], false⟩] := by
  native_decide

/-- The rc frames of `E05ᵀ` (64 frames, 14 without containment, 3 exceptional). -/
theorem rcClosedD_E05T : RCClosedD E05ᵀ [⟨E07, ![1, 2, 4, 3, 0], ![0, 3, 2, 4, 1], false⟩, ⟨E07, ![1, 3, 4, 2, 0], ![2, 3, 0, 4, 1], false⟩, ⟨E08, ![0, 1, 2, 3, 4], ![0, 1, 2, 4, 3], true⟩] := by
  native_decide

/-- The rc frames of `E06` (160 frames, 34 without containment, 0 exceptional). -/
theorem rcClosedD_E06 : RCClosedD E06 [] := by
  native_decide

/-- The rc frames of `E06ᵀ` (160 frames, 34 without containment, 0 exceptional). -/
theorem rcClosedD_E06T : RCClosedD E06ᵀ [] := by
  native_decide

/-- The rc frames of `E07` (160 frames, 28 without containment, 0 exceptional). -/
theorem rcClosedD_E07 : RCClosedD E07 [] := by
  native_decide

/-- The rc frames of `E07ᵀ` (160 frames, 28 without containment, 0 exceptional). -/
theorem rcClosedD_E07T : RCClosedD E07ᵀ [] := by
  native_decide

/-- The rc frames of `E08` (160 frames, 35 without containment, 0 exceptional). -/
theorem rcClosedD_E08 : RCClosedD E08 [] := by
  native_decide

/-- The rc frames of `E08ᵀ` (160 frames, 34 without containment, 0 exceptional). -/
theorem rcClosedD_E08T : RCClosedD E08ᵀ [] := by
  native_decide

/-- The rc frames of `E16` (160 frames, 25 without containment, 0 exceptional). -/
theorem rcClosedD_E16 : RCClosedD E16 [] := by
  native_decide

/-- The rc frames of `E16ᵀ` (160 frames, 25 without containment, 0 exceptional). -/
theorem rcClosedD_E16T : RCClosedD E16ᵀ [] := by
  native_decide

/-- The rc frames of `E09` (384 frames, 51 without containment, 6 exceptional). -/
theorem rcClosedD_E09 : RCClosedD E09 [⟨E13, ![0, 2, 1, 4, 5, 6, 3], ![0, 1, 2, 4, 3, 6, 5], false⟩, ⟨E14, ![0, 1, 2, 3, 5, 6, 4], ![0, 1, 2, 3, 4, 5, 6], false⟩, ⟨E14, ![0, 1, 2, 5, 3, 6, 4], ![0, 2, 1, 3, 4, 5, 6], false⟩, ⟨E14, ![0, 2, 1, 3, 4, 5, 6], ![0, 1, 2, 5, 3, 6, 4], true⟩, ⟨E14, ![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 5, 6, 4], true⟩, ⟨E13, ![0, 1, 2, 4, 3, 6, 5], ![0, 2, 1, 4, 5, 6, 3], true⟩] := by
  native_decide

/-- The rc frames of `E09ᵀ` (384 frames, 51 without containment, 6 exceptional). -/
theorem rcClosedD_E09T : RCClosedD E09ᵀ [⟨E13, ![0, 2, 1, 4, 5, 6, 3], ![0, 1, 2, 4, 3, 6, 5], false⟩, ⟨E14, ![0, 1, 2, 3, 5, 6, 4], ![0, 1, 2, 3, 4, 5, 6], false⟩, ⟨E14, ![0, 1, 2, 5, 3, 6, 4], ![0, 2, 1, 3, 4, 5, 6], false⟩, ⟨E14, ![0, 2, 1, 3, 4, 5, 6], ![0, 1, 2, 5, 3, 6, 4], true⟩, ⟨E14, ![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 5, 6, 4], true⟩, ⟨E13, ![0, 1, 2, 4, 3, 6, 5], ![0, 2, 1, 4, 5, 6, 3], true⟩] := by
  native_decide

/-- The rc frames of `E11` (384 frames, 53 without containment, 1 exceptional). -/
theorem rcClosedD_E11 : RCClosedD E11 [⟨E12, ![0, 1, 2, 4, 3, 5, 6], ![0, 1, 2, 4, 3, 5, 6], false⟩] := by
  native_decide

/-- The rc frames of `E11ᵀ` (384 frames, 53 without containment, 1 exceptional). -/
theorem rcClosedD_E11T : RCClosedD E11ᵀ [⟨E12, ![0, 1, 2, 4, 3, 5, 6], ![0, 1, 2, 4, 3, 5, 6], false⟩] := by
  native_decide

/-- The rc frames of `E12` (896 frames, 108 without containment, 0 exceptional). -/
theorem rcClosedD_E12 : RCClosedD E12 [] := by
  native_decide

/-- The rc frames of `E12ᵀ` (896 frames, 108 without containment, 0 exceptional). -/
theorem rcClosedD_E12T : RCClosedD E12ᵀ [] := by
  native_decide

/-- The rc frames of `E13` (896 frames, 107 without containment, 1 exceptional). -/
theorem rcClosedD_E13 : RCClosedD E13 [⟨E15, ![0, 2, 1, 3, 4, 5, 7, 6], ![0, 1, 2, 5, 4, 6, 7, 3], false⟩] := by
  native_decide

/-- The rc frames of `E13ᵀ` (896 frames, 115 without containment, 1 exceptional). -/
theorem rcClosedD_E13T : RCClosedD E13ᵀ [⟨E15, ![0, 2, 1, 4, 5, 6, 7, 3], ![0, 1, 2, 3, 5, 4, 7, 6], false⟩] := by
  native_decide

/-- The rc frames of `E14` (896 frames, 108 without containment, 0 exceptional). -/
theorem rcClosedD_E14 : RCClosedD E14 [] := by
  native_decide

/-- The rc frames of `E14ᵀ` (896 frames, 105 without containment, 0 exceptional). -/
theorem rcClosedD_E14T : RCClosedD E14ᵀ [] := by
  native_decide

/-- The rc frames of `E15` (2048 frames, 235 without containment, 0 exceptional). -/
theorem rcClosedD_E15 : RCClosedD E15 [] := by
  native_decide

/-- The rc frames of `E15ᵀ` (2048 frames, 235 without containment, 0 exceptional). -/
theorem rcClosedD_E15T : RCClosedD E15ᵀ [] := by
  native_decide

/-! #### Completeness -/

/-- Every member of `E_det`, in both orientations, has checked one-row-one-column frames. -/
theorem rcClosedD_members : ∀ m (G : Matrix (Fin m) (Fin m) ℕ), G ∈ membersDetOfSize m →
    (∃ c, RCClosedD G c) ∧ ∃ c, RCClosedD Gᵀ c :=
  membersDet_rec14 ⟨⟨_, rcClosedD_E01⟩, ⟨_, rcClosedD_E01T⟩⟩ ⟨⟨_, rcClosedD_E02⟩, ⟨_, rcClosedD_E02T⟩⟩
    ⟨⟨_, rcClosedD_E03⟩, ⟨_, rcClosedD_E03T⟩⟩ ⟨⟨_, rcClosedD_E05⟩, ⟨_, rcClosedD_E05T⟩⟩
    ⟨⟨_, rcClosedD_E06⟩, ⟨_, rcClosedD_E06T⟩⟩ ⟨⟨_, rcClosedD_E07⟩, ⟨_, rcClosedD_E07T⟩⟩
    ⟨⟨_, rcClosedD_E08⟩, ⟨_, rcClosedD_E08T⟩⟩ ⟨⟨_, rcClosedD_E16⟩, ⟨_, rcClosedD_E16T⟩⟩
    ⟨⟨_, rcClosedD_E09⟩, ⟨_, rcClosedD_E09T⟩⟩ ⟨⟨_, rcClosedD_E11⟩, ⟨_, rcClosedD_E11T⟩⟩
    ⟨⟨_, rcClosedD_E12⟩, ⟨_, rcClosedD_E12T⟩⟩ ⟨⟨_, rcClosedD_E13⟩, ⟨_, rcClosedD_E13T⟩⟩
    ⟨⟨_, rcClosedD_E14⟩, ⟨_, rcClosedD_E14T⟩⟩ ⟨⟨_, rcClosedD_E15⟩, ⟨_, rcClosedD_E15T⟩⟩

/-- **Completeness of the one-row-one-column frames for `|det|`.** If `F` (0-1, no containment)
minus its last row and column is `X` up to permutations `σ`, `τ`, the corner entry is 1, and the
last row has exactly one further neighbour `q`, then `h_det(F) ≤ c*` or `F` is isomorphic to a
member of `E_det`. -/
theorem rc_closureD {m : ℕ} {X : Matrix (Fin m) (Fin m) ℕ} {certs : List (IsoCert (m + 1))}
    (hX : RCClosedD X certs) (F : Matrix (Fin (m + 1)) (Fin (m + 1)) ℕ) (h01 : IsZeroOne F)
    (hnc : NoContainM F) (hll : F (Fin.last m) (Fin.last m) = 1) (σ τ : Equiv.Perm (Fin m))
    (hchild : ∀ i j : Fin m, F i.castSucc j.castSucc = X (σ i) (τ j)) (q : Fin m)
    (hx : ∀ j : Fin m, F (Fin.last m) j.castSucc ≠ 0 ↔ j = q) : FrameConcl F := by
  set S : Fin m → Bool := fun i => decide (F (σ.symm i).castSucc (Fin.last m) ≠ 0) with hSd
  set M := rcFrame X (oneAt (τ q)) S with hM
  have hFM : ∀ i j, F i j = M (extLast σ i) (extLast τ j) := by
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rw [extLast_last, extLast_last, hM, rcFrame_ll, hll]
      | cast b =>
        rw [extLast_last, extLast_castSucc, hM, rcFrame_lc]
        have := h01 (Fin.last m) b.castSucc
        have hb := hx b
        by_cases h0 : F (Fin.last m) b.castSucc = 0
        · have hbq : b ≠ q := fun e => (hb.2 e) h0
          have : oneAt (τ q) (τ b) = false := by
            simp only [oneAt, beq_eq_false_iff_ne, ne_eq]
            exact fun e => hbq (τ.injective e)
          rw [this, h0]; rfl
        · have hbq : b = q := hb.1 h0
          have : oneAt (τ q) (τ b) = true := by simp [oneAt, hbq]
          rw [this]; simp only [if_true]; omega
    | cast a =>
      induction j using Fin.lastCases with
      | last =>
        rw [extLast_castSucc, extLast_last, hM, rcFrame_cl]
        have := h01 a.castSucc (Fin.last m)
        simp only [hSd, Equiv.symm_apply_apply]
        by_cases h0 : F a.castSucc (Fin.last m) = 0
        · simp [h0]
        · simp [h0]; omega
      | cast b => rw [extLast_castSucc, extLast_castSucc, hM, rcFrame_cc, hchild]
  have hMnc : NoContainM M := hnc.of_perm (extLast σ) (extLast τ) hFM
  obtain ⟨s, hs⟩ := exists_bitsOf S
  have hchk := hX (τ q) s
  rw [hs, arrMat_toArr, ← hM] at hchk
  exact (hchk.concl hMnc).of_perm (extLast σ) (extLast τ) hFM

/-- **Closure of `E_det` under the thread rule, `L = 1` (and `L = 2`, child `H - P`)**, matrix
form: the child `F - x - y` is isomorphic to a member `G` of `E_det`. -/
theorem thread1_closure_memberD {m : ℕ} (G : Matrix (Fin m) (Fin m) ℕ)
    (hG : G ∈ membersDetOfSize m) (F : Matrix (Fin (m + 1)) (Fin (m + 1)) ℕ) (h01 : IsZeroOne F)
    (hnc : NoContainM F) (hll : F (Fin.last m) (Fin.last m) = 1) (q : Fin m)
    (hx : ∀ j : Fin m, F (Fin.last m) j.castSucc ≠ 0 ↔ j = q) (σ τ : Equiv.Perm (Fin m))
    (tr : Bool) (hchild : ∀ i j : Fin m,
      F i.castSucc j.castSucc = if tr then G (τ j) (σ i) else G (σ i) (τ j)) :
    FrameConcl F := by
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩⟩ := rcClosedD_members m G hG
  cases tr with
  | false => exact rc_closureD h₁ F h01 hnc hll σ τ (fun i j => by simpa using hchild i j) q hx
  | true => exact rc_closureD h₂ F h01 hnc hll σ τ (fun i j => by simpa using hchild i j) q hx

section Real

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- **The thread frame closure for a real graph (`L = 1`, child `H - x - p₀`; `L = 2`, child
`H - P`), for `|det|`.** The row `x` is adjacent exactly to the column `y` and one further column
`q`; if `H` has no containment and `H - x - y` is a member part of `E_det`, then
`|det H| ≤ c* Ψ(H)` or `H` is a member part of `E_det`. -/
theorem thread1_closure_realD (h01 : ZeroOneOn A R C) (hnc : NoContain A R C) {x : ι} {y q : κ}
    (hx : x ∈ R) (hy : y ∈ C) (hq : q ∈ C) (hqy : q ≠ y) (hxy : A x y ≠ 0) (hxq : A x q ≠ 0)
    (hxo : ∀ j ∈ C, j ≠ y → j ≠ q → A x j = 0)
    (hm : IsMemberPartD A (R.erase x) (C.erase y)) :
    IHBoundD A R C cStar ∨ IsMemberPartD A R C := by
  obtain ⟨n, eR, eC, G, hG, hX⟩ := hm.exists_eq
  obtain ⟨eR', hR1, hR2⟩ := exists_enumLast hx eR
  obtain ⟨eC', hC1, hC2⟩ := exists_enumLast hy eC
  set F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ := Matrix.of fun k l => A (eR' k) (eC' l) with hF
  refine closure_real_ofD h01 eR' eC' ?_
  have hll : F (Fin.last n) (Fin.last n) = 1 := by
    simp only [hF, Matrix.of_apply, hR1, hC1]; have := h01 x hx y hy; omega
  have hqC : q ∈ C.erase y := mem_erase.mpr ⟨hqy, hq⟩
  have hxF : ∀ j : Fin n, F (Fin.last n) j.castSucc ≠ 0 ↔ j = eC.symm ⟨q, hqC⟩ := by
    intro j
    simp only [hF, Matrix.of_apply, hR1, hC2]
    constructor
    · intro hA
      have hj := (eC j).2
      by_cases hjq : (eC j : κ) = q
      · rw [← Equiv.symm_apply_apply eC j]; congr 1; exact Subtype.ext hjq
      · exact absurd (hxo _ (mem_of_mem_erase hj) (ne_of_mem_erase hj) hjq) hA
    · rintro rfl; simpa using hxq
  have hncF := noContainM_of_enum h01 hnc eR' eC'
  rcases hX with hX | hX
  · exact thread1_closure_memberD G hG F (isZeroOne_of_enum h01 eR' eC') hncF hll _ hxF
      (Equiv.refl _) (Equiv.refl _) false (fun i j => by simp [hF, hR2, hC2, hX])
  · exact thread1_closure_memberD G hG F (isZeroOne_of_enum h01 eR' eC') hncF hll _ hxF
      (Equiv.refl _) (Equiv.refl _) true
      (fun i j => by simp [hF, hR2, hC2, hX, Matrix.transpose_apply])

end Real

end ABW
