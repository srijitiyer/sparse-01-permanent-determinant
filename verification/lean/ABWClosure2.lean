import ABWClosure
import ABWRules

/-!
# Milestone 6, second part: one-row-one-column frames, b′ from components

* `rcFrame X T S`: a member `X` plus a new row `x` (adjacent to the old columns `T` and to the new
  column) and a new column `y` (adjacent to the old rows `S` and to `x`). With `|T| = 1` these
  are the frames of a thread of length 1 (`x` interior, `y = p₀`, the child `H - x - p₀ = X`), and
  they include the frames of a thread of length 2 whose child `H - P` is `X` (`|T| = |S| = 1`).
  (`T = ∅` is the leaf family of `ABWClosure`.) Checks: 13172 frames, 1013 `C₄`-free,
  48 exceptional, all isomorphic to members (certificates below).
* The bridge between the `permSub` rules and the matrix checks: `Psi_eq_Ψ`,
  `IHBound_of_reindex`, `hRatio_of_isoBy`.
* b′: `IHBound.prod_parts` (the bound of a graph whose parts have no edges between them is the
  product of the parts' bounds), with `hRatio G` for a part isomorphic to a member `G`.
-/

open Matrix Finset

namespace ABW

/-! ### The frame family -/

/-- The one-row-one-column frame (corner entry 1). -/
def rcFrame {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (T S : Fin m → Bool) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℕ :=
  fun i j => if hi : (i : ℕ) < m then
      (if hj : (j : ℕ) < m then X ⟨i, hi⟩ ⟨j, hj⟩ else if S ⟨i, hi⟩ then 1 else 0)
    else if hj : (j : ℕ) < m then (if T ⟨j, hj⟩ then 1 else 0) else 1

/-- Exactly one old column is adjacent to the new row (thread of length 1). -/
def OneT {m : ℕ} (T _S : Fin m → Bool) : Prop := (univ.filter (fun j => T j = true)).card = 1

instance {m : ℕ} (T S : Fin m → Bool) : Decidable (OneT T S) := by unfold OneT; infer_instance

/-- The check of the frames of `X` selected by `P`. -/
def RCClosed {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ)
    (P : (Fin m → Bool) → (Fin m → Bool) → Prop) (certs : List (IsoCert (m + 1))) : Prop :=
  ∀ T S : Fin m → Bool, P T S → IsC4Free (rcFrame X T S) → excB (rcFrame X T S) = true →
    ∃ c ∈ certs, c.G ∈ membersOfSize (m + 1) ∧ IsoBy (rcFrame X T S) c.G c.σ c.τ c.tr

instance {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (certs : List (IsoCert (m + 1))) :
    Decidable (RCClosed X OneT certs) := by
  unfold RCClosed; infer_instance

/-! #### The checks (`native_decide`) -/

/-- The one-row-one-column frames of `E01` with `|T| = 1` are closed. -/
theorem thread1Closed_E01 : RCClosed E01 OneT [] := by native_decide

/-- The one-row-one-column frames of `E01ᵀ` with `|T| = 1` are closed. -/
theorem thread1Closed_E01T : RCClosed E01ᵀ OneT [] := by native_decide

/-- The one-row-one-column frames of `E02` with `|T| = 1` are closed. -/
theorem thread1Closed_E02 : RCClosed E02 OneT [⟨E05, ![0, 2, 3, 1], ![0, 1, 3, 2], false⟩, ⟨E03, ![0, 1, 3, 2], ![0, 1, 2, 3], false⟩, ⟨E05, ![0, 3, 2, 1], ![1, 0, 3, 2], false⟩, ⟨E03, ![0, 3, 1, 2], ![1, 0, 2, 3], false⟩, ⟨E05, ![3, 0, 2, 1], ![1, 3, 0, 2], false⟩, ⟨E03, ![3, 0, 1, 2], ![1, 2, 0, 3], false⟩] := by native_decide

/-- The one-row-one-column frames of `E02ᵀ` with `|T| = 1` are closed. -/
theorem thread1Closed_E02T : RCClosed E02ᵀ OneT [⟨E05, ![0, 2, 3, 1], ![0, 1, 3, 2], false⟩, ⟨E03, ![0, 1, 3, 2], ![0, 1, 2, 3], false⟩, ⟨E05, ![0, 3, 2, 1], ![1, 0, 3, 2], false⟩, ⟨E03, ![0, 3, 1, 2], ![1, 0, 2, 3], false⟩, ⟨E05, ![3, 0, 2, 1], ![1, 3, 0, 2], false⟩, ⟨E03, ![3, 0, 1, 2], ![1, 2, 0, 3], false⟩] := by native_decide

/-- The one-row-one-column frames of `E03` with `|T| = 1` are closed. -/
theorem thread1Closed_E03 : RCClosed E03 OneT [⟨E08, ![0, 2, 3, 4, 1], ![0, 1, 3, 4, 2], false⟩, ⟨E06, ![0, 1, 2, 4, 3], ![0, 1, 2, 3, 4], false⟩, ⟨E07, ![0, 1, 2, 3, 4], ![0, 1, 2, 4, 3], false⟩, ⟨E07, ![0, 2, 1, 3, 4], ![0, 1, 4, 2, 3], false⟩, ⟨E07, ![1, 0, 2, 3, 4], ![0, 2, 1, 4, 3], false⟩, ⟨E07, ![2, 0, 1, 3, 4], ![0, 4, 1, 2, 3], false⟩, ⟨E07, ![1, 2, 0, 3, 4], ![0, 2, 4, 1, 3], false⟩, ⟨E07, ![2, 1, 0, 3, 4], ![0, 4, 2, 1, 3], false⟩] := by native_decide

/-- The one-row-one-column frames of `E03ᵀ` with `|T| = 1` are closed. -/
theorem thread1Closed_E03T : RCClosed E03ᵀ OneT [⟨E07, ![1, 0, 3, 4, 2], ![0, 2, 3, 1, 4], false⟩, ⟨E07, ![1, 0, 4, 3, 2], ![0, 3, 2, 1, 4], false⟩, ⟨E07, ![1, 3, 0, 4, 2], ![2, 0, 3, 1, 4], false⟩, ⟨E07, ![1, 4, 0, 3, 2], ![3, 0, 2, 1, 4], false⟩, ⟨E07, ![1, 3, 4, 0, 2], ![2, 3, 0, 1, 4], false⟩, ⟨E07, ![1, 4, 3, 0, 2], ![3, 2, 0, 1, 4], false⟩, ⟨E08, ![4, 0, 2, 3, 1], ![1, 3, 4, 0, 2], false⟩, ⟨E06, ![4, 0, 1, 2, 3], ![1, 2, 3, 0, 4], false⟩] := by native_decide

/-- The one-row-one-column frames of `E04` with `|T| = 1` are closed. -/
theorem thread1Closed_E04 : RCClosed E04 OneT [] := by native_decide

/-- The one-row-one-column frames of `E04ᵀ` with `|T| = 1` are closed. -/
theorem thread1Closed_E04T : RCClosed E04ᵀ OneT [] := by native_decide

/-- The one-row-one-column frames of `E05` with `|T| = 1` are closed. -/
theorem thread1Closed_E05 : RCClosed E05 OneT [⟨E08, ![0, 1, 2, 4, 3], ![0, 1, 2, 3, 4], false⟩] := by native_decide

/-- The one-row-one-column frames of `E05ᵀ` with `|T| = 1` are closed. -/
theorem thread1Closed_E05T : RCClosed E05ᵀ OneT [⟨E07, ![1, 2, 4, 3, 0], ![0, 3, 2, 4, 1], false⟩, ⟨E07, ![1, 3, 4, 2, 0], ![2, 3, 0, 4, 1], false⟩, ⟨E08, ![0, 1, 2, 3, 4], ![0, 1, 2, 4, 3], true⟩] := by native_decide

/-- The one-row-one-column frames of `E06` with `|T| = 1` are closed. -/
theorem thread1Closed_E06 : RCClosed E06 OneT [] := by native_decide

/-- The one-row-one-column frames of `E06ᵀ` with `|T| = 1` are closed. -/
theorem thread1Closed_E06T : RCClosed E06ᵀ OneT [] := by native_decide

/-- The one-row-one-column frames of `E07` with `|T| = 1` are closed. -/
theorem thread1Closed_E07 : RCClosed E07 OneT [] := by native_decide

/-- The one-row-one-column frames of `E07ᵀ` with `|T| = 1` are closed. -/
theorem thread1Closed_E07T : RCClosed E07ᵀ OneT [] := by native_decide

/-- The one-row-one-column frames of `E08` with `|T| = 1` are closed. -/
theorem thread1Closed_E08 : RCClosed E08 OneT [] := by native_decide

/-- The one-row-one-column frames of `E08ᵀ` with `|T| = 1` are closed. -/
theorem thread1Closed_E08T : RCClosed E08ᵀ OneT [] := by native_decide

/-- The one-row-one-column frames of `E09` with `|T| = 1` are closed. -/
theorem thread1Closed_E09 : RCClosed E09 OneT [⟨E13, ![0, 1, 2, 4, 5, 6, 3], ![0, 1, 2, 3, 4, 6, 5], false⟩, ⟨E14, ![0, 1, 2, 3, 5, 6, 4], ![0, 1, 2, 3, 4, 5, 6], false⟩, ⟨E14, ![0, 1, 2, 5, 3, 6, 4], ![0, 2, 1, 3, 4, 5, 6], false⟩, ⟨E14, ![0, 2, 1, 3, 4, 5, 6], ![0, 1, 2, 5, 3, 6, 4], true⟩, ⟨E14, ![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 5, 6, 4], true⟩, ⟨E13, ![0, 1, 2, 3, 4, 6, 5], ![0, 1, 2, 4, 5, 6, 3], true⟩] := by native_decide

/-- The one-row-one-column frames of `E09ᵀ` with `|T| = 1` are closed. -/
theorem thread1Closed_E09T : RCClosed E09ᵀ OneT [⟨E13, ![0, 1, 2, 4, 5, 6, 3], ![0, 1, 2, 3, 4, 6, 5], false⟩, ⟨E14, ![0, 1, 2, 3, 5, 6, 4], ![0, 1, 2, 3, 4, 5, 6], false⟩, ⟨E14, ![0, 1, 2, 5, 3, 6, 4], ![0, 2, 1, 3, 4, 5, 6], false⟩, ⟨E14, ![0, 2, 1, 3, 4, 5, 6], ![0, 1, 2, 5, 3, 6, 4], true⟩, ⟨E14, ![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 5, 6, 4], true⟩, ⟨E13, ![0, 1, 2, 3, 4, 6, 5], ![0, 1, 2, 4, 5, 6, 3], true⟩] := by native_decide

/-- The one-row-one-column frames of `E10` with `|T| = 1` are closed. -/
theorem thread1Closed_E10 : RCClosed E10 OneT [] := by native_decide

/-- The one-row-one-column frames of `E10ᵀ` with `|T| = 1` are closed. -/
theorem thread1Closed_E10T : RCClosed E10ᵀ OneT [] := by native_decide

/-- The one-row-one-column frames of `E11` with `|T| = 1` are closed. -/
theorem thread1Closed_E11 : RCClosed E11 OneT [⟨E12, ![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 5, 6], false⟩] := by native_decide

/-- The one-row-one-column frames of `E11ᵀ` with `|T| = 1` are closed. -/
theorem thread1Closed_E11T : RCClosed E11ᵀ OneT [⟨E12, ![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 5, 6], false⟩] := by native_decide

/-- The one-row-one-column frames of `E12` with `|T| = 1` are closed. -/
theorem thread1Closed_E12 : RCClosed E12 OneT [] := by native_decide

/-- The one-row-one-column frames of `E12ᵀ` with `|T| = 1` are closed. -/
theorem thread1Closed_E12T : RCClosed E12ᵀ OneT [] := by native_decide

/-- The one-row-one-column frames of `E13` with `|T| = 1` are closed. -/
theorem thread1Closed_E13 : RCClosed E13 OneT [⟨E15, ![0, 1, 2, 3, 4, 5, 7, 6], ![0, 1, 2, 4, 5, 6, 7, 3], false⟩] := by native_decide

/-- The one-row-one-column frames of `E13ᵀ` with `|T| = 1` are closed. -/
theorem thread1Closed_E13T : RCClosed E13ᵀ OneT [⟨E15, ![0, 1, 2, 4, 5, 6, 7, 3], ![0, 1, 2, 3, 4, 5, 7, 6], false⟩] := by native_decide

/-- The one-row-one-column frames of `E14` with `|T| = 1` are closed. -/
theorem thread1Closed_E14 : RCClosed E14 OneT [] := by native_decide

/-- The one-row-one-column frames of `E14ᵀ` with `|T| = 1` are closed. -/
theorem thread1Closed_E14T : RCClosed E14ᵀ OneT [] := by native_decide

/-- The one-row-one-column frames of `E15` with `|T| = 1` are closed. -/
theorem thread1Closed_E15 : RCClosed E15 OneT [] := by native_decide

/-- The one-row-one-column frames of `E15ᵀ` with `|T| = 1` are closed. -/
theorem thread1Closed_E15T : RCClosed E15ᵀ OneT [] := by native_decide

/-! #### Completeness -/

theorem rcFrame_cc {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (T S : Fin m → Bool) (i j : Fin m) :
    rcFrame X T S i.castSucc j.castSucc = X i j := by simp [rcFrame]

theorem rcFrame_cl {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (T S : Fin m → Bool) (i : Fin m) :
    rcFrame X T S i.castSucc (Fin.last m) = if S i then 1 else 0 := by simp [rcFrame]

theorem rcFrame_lc {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (T S : Fin m → Bool) (j : Fin m) :
    rcFrame X T S (Fin.last m) j.castSucc = if T j then 1 else 0 := by simp [rcFrame]

theorem rcFrame_ll {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (T S : Fin m → Bool) :
    rcFrame X T S (Fin.last m) (Fin.last m) = 1 := by simp [rcFrame]

/-- **Completeness of the one-row-one-column frames.** If `F` (0-1, `C₄`-free) minus its last row
and column is the oriented member `X` up to permutations `σ`, `τ`, the corner entry is 1, and the
attachment pattern satisfies `P`, then the check applies: `h(F) ≤ c*` or `F` is isomorphic to a
member of `E`. -/
theorem rc_closure {m : ℕ} {X : Matrix (Fin m) (Fin m) ℕ}
    {P : (Fin m → Bool) → (Fin m → Bool) → Prop} {certs : List (IsoCert (m + 1))}
    (hX : RCClosed X P certs) (F : Matrix (Fin (m + 1)) (Fin (m + 1)) ℕ) (h01 : IsZeroOne F)
    (hC4 : IsC4Free F) (hll : F (Fin.last m) (Fin.last m) = 1) (σ τ : Equiv.Perm (Fin m))
    (hchild : ∀ i j : Fin m, F i.castSucc j.castSucc = X (σ i) (τ j))
    (hP : P (fun j => decide (F (Fin.last m) (τ.symm j).castSucc ≠ 0))
      (fun i => decide (F (σ.symm i).castSucc (Fin.last m) ≠ 0))) :
    hRatio F ≤ cStar ∨ ∃ G ∈ membersOfSize (m + 1), ∃ σ' τ' : Fin (m + 1) → Fin (m + 1),
      ∃ tr : Bool, IsoBy F G σ' τ' tr := by
  set T : Fin m → Bool := fun j => decide (F (Fin.last m) (τ.symm j).castSucc ≠ 0) with hTd
  set S : Fin m → Bool := fun i => decide (F (σ.symm i).castSucc (Fin.last m) ≠ 0) with hSd
  set M := rcFrame X T S with hM
  have hFM : ∀ i j, F i j = M (extLast σ i) (extLast τ j) := by
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rw [extLast_last, extLast_last, hM, rcFrame_ll, hll]
      | cast b =>
        rw [extLast_last, extLast_castSucc, hM, rcFrame_lc]
        have := h01 (Fin.last m) b.castSucc
        simp only [hTd, Equiv.symm_apply_apply]
        by_cases h0 : F (Fin.last m) b.castSucc = 0
        · simp [h0]
        · simp [h0]; omega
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
  have hFeq : F = M.submatrix (extLast σ) (extLast τ) := by
    ext i j; exact hFM i j
  have hRat : hRatio F = hRatio M := by rw [hFeq, hRatio_submatrix]
  have hM4 : IsC4Free M := by
    have : M = F.submatrix (extLast σ).symm (extLast τ).symm := by
      ext i j; rw [submatrix_apply, hFM]; simp
    rw [this]; exact hC4.submatrix (extLast σ).symm.injective (extLast τ).symm.injective
  cases hb : excB M with
  | false => left; rw [hRat]; exact hRatio_le_of_excB hb
  | true =>
    right
    obtain ⟨c, _, hcG, hiso⟩ := hX T S hP hM4 hb
    refine ⟨c.G, hcG, c.σ ∘ extLast σ, c.τ ∘ extLast τ, c.tr,
      hiso.1.comp (extLast σ).injective, hiso.2.1.comp (extLast τ).injective, fun i j => ?_⟩
    rw [hFM]; exact hiso.2.2 _ _

/-- Every member, in both orientations, has a checked family of frames with `|T| = 1`. -/
theorem thread1Closed_members (m : ℕ) (G : Matrix (Fin m) (Fin m) ℕ)
    (hG : G ∈ membersOfSize m) : (∃ c, RCClosed G OneT c) ∧ ∃ c, RCClosed Gᵀ OneT c := by
  rcases Nat.lt_or_ge m 9 with hm | hm
  · interval_cases m
    · simp [membersOfSize] at hG
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨⟨_, thread1Closed_E01⟩, ⟨_, thread1Closed_E01T⟩⟩
    · simp [membersOfSize] at hG
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨⟨_, thread1Closed_E02⟩, ⟨_, thread1Closed_E02T⟩⟩
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨⟨_, thread1Closed_E03⟩, ⟨_, thread1Closed_E03T⟩⟩,
        ⟨⟨_, thread1Closed_E04⟩, ⟨_, thread1Closed_E04T⟩⟩,
        ⟨⟨_, thread1Closed_E05⟩, ⟨_, thread1Closed_E05T⟩⟩]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨⟨_, thread1Closed_E06⟩, ⟨_, thread1Closed_E06T⟩⟩,
        ⟨⟨_, thread1Closed_E07⟩, ⟨_, thread1Closed_E07T⟩⟩,
        ⟨⟨_, thread1Closed_E08⟩, ⟨_, thread1Closed_E08T⟩⟩]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨⟨_, thread1Closed_E09⟩, ⟨_, thread1Closed_E09T⟩⟩,
        ⟨⟨_, thread1Closed_E10⟩, ⟨_, thread1Closed_E10T⟩⟩,
        ⟨⟨_, thread1Closed_E11⟩, ⟨_, thread1Closed_E11T⟩⟩]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨⟨_, thread1Closed_E12⟩, ⟨_, thread1Closed_E12T⟩⟩,
        ⟨⟨_, thread1Closed_E13⟩, ⟨_, thread1Closed_E13T⟩⟩,
        ⟨⟨_, thread1Closed_E14⟩, ⟨_, thread1Closed_E14T⟩⟩]
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨⟨_, thread1Closed_E15⟩, ⟨_, thread1Closed_E15T⟩⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 9 := ⟨m - 9, by omega⟩
    exact absurd hG (by simp [membersOfSize])

/-- **Closure of `E` under the thread rule, `L = 1` (and `L = 2`, child `H - P`).** Let the last
row `x` of `F` be adjacent exactly to the last column `y` and to one old column `q`. If the child
`F - x - y` is isomorphic to a member `G` of `E`, then `h(F) ≤ c*` or `F` is isomorphic to a
member of `E`. -/
theorem thread1_closure_member {m : ℕ} (G : Matrix (Fin m) (Fin m) ℕ)
    (hG : G ∈ membersOfSize m) (F : Matrix (Fin (m + 1)) (Fin (m + 1)) ℕ) (h01 : IsZeroOne F)
    (hC4 : IsC4Free F) (hll : F (Fin.last m) (Fin.last m) = 1) (q : Fin m)
    (hx : ∀ j : Fin m, F (Fin.last m) j.castSucc ≠ 0 ↔ j = q) (σ τ : Equiv.Perm (Fin m))
    (tr : Bool) (hchild : ∀ i j : Fin m,
      F i.castSucc j.castSucc = if tr then G (τ j) (σ i) else G (σ i) (τ j)) :
    hRatio F ≤ cStar ∨ ∃ G' ∈ membersOfSize (m + 1), ∃ σ' τ' : Fin (m + 1) → Fin (m + 1),
      ∃ tr' : Bool, IsoBy F G' σ' τ' tr' := by
  have hP : ∀ (S : Fin m → Bool),
      OneT (fun j => decide (F (Fin.last m) (τ.symm j).castSucc ≠ 0)) S := by
    intro S
    unfold OneT
    rw [card_eq_one]
    refine ⟨τ q, ?_⟩
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton, decide_eq_true_eq, hx]
    constructor
    · intro h; rw [← h, Equiv.apply_symm_apply]
    · intro h; rw [h, Equiv.symm_apply_apply]
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩⟩ := thread1Closed_members m G hG
  cases tr with
  | false =>
    exact rc_closure h₁ F h01 hC4 hll σ τ (fun i j => by simpa using hchild i j) (hP _)
  | true =>
    exact rc_closure h₂ F h01 hC4 hll σ τ (fun i j => by simpa using hchild i j) (hP _)

/-! ### The bridge between the `permSub` rules and the matrix checks -/

section Bridge

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
theorem sum_zeroOne_eq_card (A : ι → κ → ℕ) (i : ι) (C : Finset κ)
    (h01 : ∀ j ∈ C, A i j ≤ 1) : ∑ j ∈ C, A i j = (C.filter (fun j => A i j ≠ 0)).card := by
  rw [card_eq_sum_ones, sum_filter]
  exact sum_congr rfl fun j hj => by have := h01 j hj; split_ifs with h <;> omega

theorem ψ_eq_pow (d : ℕ) : ψ d = θ ^ (3 - d) / θ₀ ^ (d - 3) := by
  unfold ψ; split_ifs with h
  · rw [show d - 3 = 0 by omega, pow_zero, div_one]
  · rw [show 3 - d = 0 by omega, pow_zero, one_div]

theorem prod_ψ_eq {n : ℕ} (f : Fin n → ℕ) :
    ∏ k, ψ (f k) = θ ^ (∑ k, (3 - f k)) / θ₀ ^ (∑ k, (f k - 3)) := by
  simp only [ψ_eq_pow, prod_div_distrib, prod_pow_eq_pow_sum]

omit [DecidableEq ι] [DecidableEq κ] in
/-- **The potential of a graph is the matrix potential of any enumeration of it.** -/
theorem Psi_eq_Ψ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (n : ℕ) (eR : Fin n ≃ R)
    (eC : Fin n ≃ C) (h01 : ∀ i ∈ R, ∀ j ∈ C, A i j ≤ 1) :
    Psi A R C = Ψ (Matrix.of fun k l => A (eR k) (eC l)) := by
  set F : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun k l => A (eR k) (eC l) with hF
  have hRc : R.card = n := by
    rw [← Fintype.card_coe R, ← Fintype.card_fin n]; exact (Fintype.card_congr eR).symm
  have hCc : C.card = n := by
    rw [← Fintype.card_coe C, ← Fintype.card_fin n]; exact (Fintype.card_congr eC).symm
  have hrow : ∀ k, rdeg A C (eR k) = rowDeg F k := by
    intro k
    unfold rowDeg rdeg
    rw [← sum_zeroOne_eq_card A _ C (fun j hj => h01 _ (eR k).2 j hj), ← Finset.sum_coe_sort C,
      ← Equiv.sum_comp eC]
    rfl
  have hcol : ∀ l, cdeg A R (eC l) = colDeg F l := by
    intro l
    unfold colDeg cdeg
    rw [← sum_zeroOne_eq_card (fun j i => A i j) _ R (fun i hi => h01 i hi _ (eC l).2),
      ← Finset.sum_coe_sort R, ← Equiv.sum_comp eR]
    rfl
  have pR : ∏ i ∈ R, ψ (rdeg A C i) = ∏ k, ψ (rowDeg F k) := by
    rw [← Finset.prod_coe_sort R, ← Equiv.prod_comp eR]
    exact Finset.prod_congr rfl fun k _ => by rw [hrow]
  have pC : ∏ j ∈ C, ψ (cdeg A R j) = ∏ l, ψ (colDeg F l) := by
    rw [← Finset.prod_coe_sort C, ← Equiv.prod_comp eC]
    exact Finset.prod_congr rfl fun l _ => by rw [hcol]
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  unfold Psi Ψ defPlus defMinus
  rw [pR, pC, prod_ψ_eq, prod_ψ_eq, hRc, hCc, pow_add, pow_add]
  field_simp
  ring

/-- A graph isomorphic (by enumerations) to the matrix `F` satisfies `pm ≤ h(F) Ψ` (equality). -/
theorem IHBound_of_reindex (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (n : ℕ)
    (eR : Fin n ≃ R) (eC : Fin n ≃ C) (h01 : ∀ i ∈ R, ∀ j ∈ C, A i j ≤ 1) :
    IHBound A R C (hRatio (Matrix.of fun k l => A (eR k) (eC l))) := by
  unfold IHBound hRatio
  rw [Psi_eq_Ψ A R C n eR eC h01, permSub_eq_permanent A R C n eR eC]
  have hΨ : 0 < Ψ (Matrix.of fun k l => A (eR k) (eC l)) := by
    have := μ_pos; have := θ_pos; have := θ₀_pos
    unfold Ψ; positivity
  rw [div_mul_cancel₀ _ hΨ.ne']

theorem defPlus_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : defPlus Mᵀ = defPlus M := by
  unfold defPlus rowDeg colDeg; simp only [transpose_apply]; ring

theorem defMinus_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : defMinus Mᵀ = defMinus M := by
  unfold defMinus rowDeg colDeg; simp only [transpose_apply]; ring

theorem hRatio_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : hRatio Mᵀ = hRatio M := by
  unfold hRatio Ψ; rw [permanent_transpose, defPlus_transpose, defMinus_transpose]

/-- Isomorphic matrices (in the sense of the certificates) have the same potential ratio. -/
theorem hRatio_of_isoBy {n : ℕ} {F G : Matrix (Fin n) (Fin n) ℕ} {σ τ : Fin n → Fin n}
    {tr : Bool} (h : IsoBy F G σ τ tr) : hRatio F = hRatio G := by
  obtain ⟨hσ, hτ, hFG⟩ := h
  set σ' := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ) with hσ'
  set τ' := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ) with hτ'
  cases tr with
  | false =>
    have : F = G.submatrix σ' τ' := by
      ext i j; simpa [hσ', hτ'] using hFG i j
    rw [this, hRatio_submatrix]
  | true =>
    have : F = Gᵀ.submatrix σ' τ' := by
      ext i j; simpa [hσ', hτ', transpose_apply] using hFG i j
    rw [this, hRatio_submatrix, hRatio_transpose]

/-- The only member of `E` of deficiency `D₊ = 4` is `K₂` (`E01`); used by Q0. -/
theorem members_defPlus_four (n : ℕ) (G : Matrix (Fin n) (Fin n) ℕ) (hG : G ∈ membersOfSize n)
    (hd : defPlus G = 4) : n = 1 := by
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n
    · simp [membersOfSize] at hG
    · rfl
    · simp [membersOfSize] at hG
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      rw [E02_facts.dplus] at hd; omega
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      · rw [E03_facts.dplus] at hd; omega
      · rw [E04_facts.dplus] at hd; omega
      · rw [E05_facts.dplus] at hd; omega
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      · rw [E06_facts.dplus] at hd; omega
      · rw [E07_facts.dplus] at hd; omega
      · rw [E08_facts.dplus] at hd; omega
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      · rw [E09_facts.dplus] at hd; omega
      · rw [E10_facts.dplus] at hd; omega
      · rw [E11_facts.dplus] at hd; omega
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      · rw [E12_facts.dplus] at hd; omega
      · rw [E13_facts.dplus] at hd; omega
      · rw [E14_facts.dplus] at hd; omega
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      rw [E15_facts.dplus] at hd; omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    exact absurd hG (by simp [membersOfSize])

/-! ### b′: the bound of a child from its parts -/

/-- **The induction hypothesis is multiplicative over parts with no edges between them.** For a
child split into its components `Rp a`, `Cp a` (`a ∈ s`), each with a bound `B a` (the class
bound, or `hRatio G` for a component isomorphic to a member `G`, `IHBound_of_reindex` +
`hRatio_of_isoBy`), the child has the bound `b′ = ∏ B a`. -/
theorem IHBound.prod_parts {A : ι → κ → ℕ} {γ : Type*} [DecidableEq γ] (s : Finset γ)
    (Rp : γ → Finset ι) (Cp : γ → Finset κ) (B : γ → ℝ)
    (hdR : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (Rp a) (Rp b))
    (hdC : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (Cp a) (Cp b))
    (hno : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ i ∈ Rp a, ∀ j ∈ Cp b, A i j = 0)
    (hB0 : ∀ a ∈ s, 0 ≤ B a) (hIH : ∀ a ∈ s, IHBound A (Rp a) (Cp a) (B a)) :
    IHBound A (s.biUnion Rp) (s.biUnion Cp) (∏ a ∈ s, B a) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [biUnion_empty, prod_empty]
    unfold IHBound
    simp [Psi, permSub_empty]
  | @insert a s ha ih =>
    rw [biUnion_insert, biUnion_insert, prod_insert ha]
    have mem := mem_insert_self a s
    have sub : ∀ x ∈ s, x ∈ insert a s := fun x hx => mem_insert_of_mem hx
    refine IHBound.union_noedge ?_ ?_ ?_ ?_ (hB0 a mem) (hIH a mem)
      (ih (fun x hx y hy => hdR x (sub x hx) y (sub y hy))
        (fun x hx y hy => hdC x (sub x hx) y (sub y hy))
        (fun x hx y hy => hno x (sub x hx) y (sub y hy))
        (fun x hx => hB0 x (sub x hx)) (fun x hx => hIH x (sub x hx)))
    · exact (disjoint_biUnion_right _ _ _).mpr fun b hb =>
        hdR a mem b (sub b hb) (fun e => ha (e ▸ hb))
    · exact (disjoint_biUnion_right _ _ _).mpr fun b hb =>
        hdC a mem b (sub b hb) (fun e => ha (e ▸ hb))
    · intro i hi j hj
      obtain ⟨b, hb, hjb⟩ := mem_biUnion.mp hj
      exact hno a mem b (sub b hb) (fun e => ha (e ▸ hb)) i hi j hjb
    · intro i hi j hj
      obtain ⟨b, hb, hib⟩ := mem_biUnion.mp hi
      exact hno b (sub b hb) a mem (fun e => ha (e ▸ hb)) i hib j hj

end Bridge

end ABW
