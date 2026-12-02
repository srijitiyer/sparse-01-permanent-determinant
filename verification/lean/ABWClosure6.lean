import ABWClosure2

/-!
# Milestone 6: thread frames with four new vertices (closure file)

**The path frame** `pathFrame X S0 S1` adds four new vertices to a member `X`: a column `y₀`
(adjacent to the rows `S0` of `X`), a row `x₁`, a column `y₂` and a row `x₃` (adjacent to the
columns `S1` of `X`), forming the path `y₀ - x₁ - y₂ - x₃`. One family covers three cases of
`runs/closure_general.py` (`frames()`); `S0`, `S1` are nonempty in all of them:

* **L = 2, child `H - P - p₀ - q`**: the thread `p₀ = y₀`, `p₁ = x₁`, `p₂ = y₂`, `q = x₃`, with ends
  of degree `|S0| + 1` and `|S1| + 1` (both ≥ 3);
* **L = 3, child `H - P - p₀`**: the thread `y₀ - x₁ - y₂ - x₃ - f` with `S1 = {f}` and the removed
  end `y₀`;
* **L = 4 with adjacent ends, child `H - P`**: `S0 = {p}`, `S1 = {q}` with `p ∼ q` in `X`, and the
  new vertices are the four interior vertices.

The checks (`native_decide`) cover every nonempty `S0` and `S1` (any end degree, so no margin
argument is needed for high degrees). Two rows of `S0` (or two columns of `S1`) with a common
neighbour in `X` close a `C₄`; this cheap pre-filter (`RowsApart`, `ColsApart`) is proved from
`C₄`-freeness in the completeness theorem. Conversely the pre-filters make every frame
`C₄`-free, so the check needs no `C₄` test. Counts, both orientations of all 15 members: 3678
frames, all `C₄`-free, 14 exceptional, all isomorphic to members. `K₂` gives `C₆`, `θ(3,3,3)`
gives `E11`, `M₈` gives `E09` or `E11`, and `E08` gives `E13`.

* `extAdd`: a permutation of `Fin m` extended to `Fin (m + k)` by fixing the last `k` indices;
* `path_closure`: completeness. Suppose `F` (0-1, `C₄`-free) has its last two rows and columns in
  the path pattern, and its child (the first `m` rows and columns) is `X` up to permutations.
  Then `F` is isomorphic to a generated frame;
* `path_closure_member`: if the child is isomorphic to a member, then `h(F) ≤ c*` or `F` is
  isomorphic to a member.
-/

open Matrix Finset

namespace ABW

/-! ### Extending permutations by fixed indices -/

/-- A permutation of `Fin m`, extended to `Fin (m + k)` by fixing the last `k` indices. -/
def extAdd {m : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + k)) where
  toFun := Fin.addCases (fun i => Fin.castAdd k (σ i)) (fun a => Fin.natAdd m a)
  invFun := Fin.addCases (fun i => Fin.castAdd k (σ.symm i)) (fun a => Fin.natAdd m a)
  left_inv x := by
    induction x using Fin.addCases with
    | left i => simp
    | right a => simp
  right_inv x := by
    induction x using Fin.addCases with
    | left i => simp
    | right a => simp

@[simp] theorem extAdd_castAdd {m k : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    extAdd k σ (Fin.castAdd k i) = Fin.castAdd k (σ i) := by
  simp [extAdd]

@[simp] theorem extAdd_natAdd {m k : ℕ} (σ : Equiv.Perm (Fin m)) (a : Fin k) :
    extAdd k σ (Fin.natAdd m a) = Fin.natAdd m a := by
  simp [extAdd]

/-! ### The path frames -/

/-- The path frame of `X`: new column `y₀` (index `m`, adjacent to the rows `S0` of `X` and to
`x₁`), new row `x₁` (index `m`, adjacent to `y₀` and `y₂`), new column `y₂` (index `m + 1`,
adjacent to `x₁` and `x₃`), new row `x₃` (index `m + 1`, adjacent to `y₂` and the columns `S1`
of `X`). -/
def pathFrame {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (S0 S1 : Fin m → Bool) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ :=
  fun i j => if hi : (i : ℕ) < m then
      (if hj : (j : ℕ) < m then X ⟨i, hi⟩ ⟨j, hj⟩ else
        if (j : ℕ) = m then (if S0 ⟨i, hi⟩ then 1 else 0) else 0)
    else if hj : (j : ℕ) < m then
      (if (i : ℕ) = m + 1 then (if S1 ⟨j, hj⟩ then 1 else 0) else 0)
    else if (i : ℕ) = m + 1 then (if (j : ℕ) = m then 0 else 1) else 1

/-- The rows of `S` have pairwise no common neighbour in `X`. -/
def RowsApart {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (S : Fin m → Bool) : Prop :=
  ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → S i₁ = true → S i₂ = true → ∀ j, X i₁ j = 0 ∨ X i₂ j = 0

/-- The columns of `S` have pairwise no common neighbour in `X`. -/
def ColsApart {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (S : Fin m → Bool) : Prop :=
  ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → S j₁ = true → S j₂ = true → ∀ i, X i j₁ = 0 ∨ X i j₂ = 0

instance {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (S : Fin m → Bool) : Decidable (RowsApart X S) := by
  unfold RowsApart; infer_instance

instance {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (S : Fin m → Bool) : Decidable (ColsApart X S) := by
  unfold ColsApart; infer_instance

/-- The check of the path frames of `X`: every exceptional frame with nonempty `S0`, `S1` that pass
the pre-filters is isomorphic to a member, by one of the certificates. (The pre-filters make the
frame `C₄`-free, so no separate `C₄` test is needed.) -/
def PathClosed {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (certs : List (IsoCert (m + 2))) : Prop :=
  ∀ S0 : Fin m → Bool, (∃ i, S0 i = true) → RowsApart X S0 →
    ∀ S1 : Fin m → Bool, (∃ j, S1 j = true) → ColsApart X S1 →
      excB (pathFrame X S0 S1) = true →
        ∃ c ∈ certs, c.G ∈ membersOfSize (m + 2) ∧ IsoBy (pathFrame X S0 S1) c.G c.σ c.τ c.tr

instance {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (certs : List (IsoCert (m + 2))) :
    Decidable (PathClosed X certs) := by
  unfold PathClosed; infer_instance

/-! #### The checks (`native_decide`), both orientations of all 15 members -/

/-- The path frames of `E01` are closed. -/
theorem pathClosed_E01 : PathClosed E01 [⟨E02, ![0, 2, 1], ![0, 1, 2], false⟩] := by native_decide

/-- The path frames of `E01ᵀ` are closed. -/
theorem pathClosed_E01T : PathClosed E01ᵀ [⟨E02, ![0, 2, 1], ![0, 1, 2], false⟩] := by native_decide

/-- The path frames of `E02` are closed. -/
theorem pathClosed_E02 : PathClosed E02 [] := by native_decide

/-- The path frames of `E02ᵀ` are closed. -/
theorem pathClosed_E02T : PathClosed E02ᵀ [] := by native_decide

/-- The path frames of `E03` are closed. -/
theorem pathClosed_E03 : PathClosed E03 [⟨E11, ![0, 3, 4, 1, 5, 2], ![1, 0, 3, 4, 2, 5], false⟩, ⟨E11, ![3, 0, 4, 1, 5, 2], ![1, 3, 0, 4, 2, 5], false⟩, ⟨E11, ![3, 4, 0, 1, 5, 2], ![1, 3, 4, 0, 2, 5], false⟩] := by native_decide

/-- The path frames of `E03ᵀ` are closed. -/
theorem pathClosed_E03T : PathClosed E03ᵀ [⟨E11, ![1, 0, 3, 4, 5, 2], ![0, 3, 4, 1, 2, 5], false⟩, ⟨E11, ![1, 3, 0, 4, 5, 2], ![3, 0, 4, 1, 2, 5], false⟩, ⟨E11, ![1, 3, 4, 0, 5, 2], ![3, 4, 0, 1, 2, 5], false⟩] := by native_decide

/-- The path frames of `E04` are closed. -/
theorem pathClosed_E04 : PathClosed E04 [] := by native_decide

/-- The path frames of `E04ᵀ` are closed. -/
theorem pathClosed_E04T : PathClosed E04ᵀ [] := by native_decide

/-- The path frames of `E05` are closed. -/
theorem pathClosed_E05 : PathClosed E05 [⟨E09, ![1, 0, 2, 5, 4, 3], ![0, 3, 1, 4, 2, 5], false⟩, ⟨E11, ![3, 0, 4, 1, 2, 5], ![1, 3, 2, 4, 0, 5], false⟩] := by native_decide

/-- The path frames of `E05ᵀ` are closed. -/
theorem pathClosed_E05T : PathClosed E05ᵀ [⟨E09, ![0, 3, 1, 4, 5, 2], ![1, 0, 2, 5, 3, 4], false⟩, ⟨E11, ![1, 3, 2, 4, 5, 0], ![3, 0, 4, 1, 5, 2], false⟩] := by native_decide

/-- The path frames of `E06` are closed. -/
theorem pathClosed_E06 : PathClosed E06 [] := by native_decide

/-- The path frames of `E06ᵀ` are closed. -/
theorem pathClosed_E06T : PathClosed E06ᵀ [] := by native_decide

/-- The path frames of `E07` are closed. -/
theorem pathClosed_E07 : PathClosed E07 [] := by native_decide

/-- The path frames of `E07ᵀ` are closed. -/
theorem pathClosed_E07T : PathClosed E07ᵀ [] := by native_decide

/-- The path frames of `E08` are closed. -/
theorem pathClosed_E08 : PathClosed E08 [⟨E13, ![1, 0, 2, 3, 6, 5, 4], ![0, 3, 1, 4, 5, 2, 6], false⟩] := by native_decide

/-- The path frames of `E08ᵀ` are closed. -/
theorem pathClosed_E08T : PathClosed E08ᵀ [⟨E13, ![0, 3, 1, 4, 5, 6, 2], ![1, 0, 2, 3, 6, 4, 5], true⟩] := by native_decide

/-- The path frames of `E09` are closed. -/
theorem pathClosed_E09 : PathClosed E09 [] := by native_decide

/-- The path frames of `E09ᵀ` are closed. -/
theorem pathClosed_E09T : PathClosed E09ᵀ [] := by native_decide

/-- The path frames of `E10` are closed. -/
theorem pathClosed_E10 : PathClosed E10 [] := by native_decide

/-- The path frames of `E10ᵀ` are closed. -/
theorem pathClosed_E10T : PathClosed E10ᵀ [] := by native_decide

/-- The path frames of `E11` are closed. -/
theorem pathClosed_E11 : PathClosed E11 [] := by native_decide

/-- The path frames of `E11ᵀ` are closed. -/
theorem pathClosed_E11T : PathClosed E11ᵀ [] := by native_decide

/-- The path frames of `E12` are closed. -/
theorem pathClosed_E12 : PathClosed E12 [] := by native_decide

/-- The path frames of `E12ᵀ` are closed. -/
theorem pathClosed_E12T : PathClosed E12ᵀ [] := by native_decide

/-- The path frames of `E13` are closed. -/
theorem pathClosed_E13 : PathClosed E13 [] := by native_decide

/-- The path frames of `E13ᵀ` are closed. -/
theorem pathClosed_E13T : PathClosed E13ᵀ [] := by native_decide

/-- The path frames of `E14` are closed. -/
theorem pathClosed_E14 : PathClosed E14 [] := by native_decide

/-- The path frames of `E14ᵀ` are closed. -/
theorem pathClosed_E14T : PathClosed E14ᵀ [] := by native_decide

/-- The path frames of `E15` are closed. -/
theorem pathClosed_E15 : PathClosed E15 [] := by native_decide

/-- The path frames of `E15ᵀ` are closed. -/
theorem pathClosed_E15T : PathClosed E15ᵀ [] := by native_decide

/-! #### Completeness -/

section Completeness

variable {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (S0 S1 : Fin m → Bool)

theorem pathFrame_cc (i j : Fin m) :
    pathFrame X S0 S1 (Fin.castAdd 2 i) (Fin.castAdd 2 j) = X i j := by
  simp [pathFrame]

theorem pathFrame_c0 (i : Fin m) :
    pathFrame X S0 S1 (Fin.castAdd 2 i) (Fin.natAdd m 0) = if S0 i then 1 else 0 := by
  simp [pathFrame]

theorem pathFrame_c1 (i : Fin m) :
    pathFrame X S0 S1 (Fin.castAdd 2 i) (Fin.natAdd m 1) = 0 := by
  simp [pathFrame]

theorem pathFrame_0c (j : Fin m) :
    pathFrame X S0 S1 (Fin.natAdd m 0) (Fin.castAdd 2 j) = 0 := by
  simp [pathFrame]

theorem pathFrame_1c (j : Fin m) :
    pathFrame X S0 S1 (Fin.natAdd m 1) (Fin.castAdd 2 j) = if S1 j then 1 else 0 := by
  simp [pathFrame]

theorem pathFrame_nn (a b : Fin 2) :
    pathFrame X S0 S1 (Fin.natAdd m a) (Fin.natAdd m b) = if a = 1 ∧ b = 0 then 0 else 1 := by
  fin_cases a <;> fin_cases b <;> simp [pathFrame]

end Completeness

/-- **Completeness of the path frames.** Let `F` (0-1, `C₄`-free) have the last two rows `x₁`,
`x₃` and the last two columns `y₀`, `y₂` in the path pattern: `x₁ ∼ y₀, y₂`, `x₃ ∼ y₂`, `x₃ ≁ y₀`,
`x₁` and `y₂` have no other neighbours, and `y₀`, `x₃` have some. If the child (the first `m` rows
and columns) is the oriented member `X` up to `σ`, `τ`, then `h(F) ≤ c*` or `F` is isomorphic to
a member of `E`. -/
theorem path_closure {m : ℕ} {X : Matrix (Fin m) (Fin m) ℕ} {certs : List (IsoCert (m + 2))}
    (hX : PathClosed X certs) (F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (h01 : IsZeroOne F)
    (hC4 : IsC4Free F) (σ τ : Equiv.Perm (Fin m))
    (hchild : ∀ i j : Fin m, F (Fin.castAdd 2 i) (Fin.castAdd 2 j) = X (σ i) (τ j))
    (hcorner : ∀ a b : Fin 2, F (Fin.natAdd m a) (Fin.natAdd m b) = if a = 1 ∧ b = 0 then 0 else 1)
    (hx1 : ∀ j : Fin m, F (Fin.natAdd m 0) (Fin.castAdd 2 j) = 0)
    (hy2 : ∀ i : Fin m, F (Fin.castAdd 2 i) (Fin.natAdd m 1) = 0)
    (hS0 : ∃ i : Fin m, F (Fin.castAdd 2 i) (Fin.natAdd m 0) ≠ 0)
    (hS1 : ∃ j : Fin m, F (Fin.natAdd m 1) (Fin.castAdd 2 j) ≠ 0) :
    hRatio F ≤ cStar ∨ ∃ G ∈ membersOfSize (m + 2), ∃ σ' τ' : Fin (m + 2) → Fin (m + 2),
      ∃ tr : Bool, IsoBy F G σ' τ' tr := by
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
  have hFeq : F = M.submatrix (extAdd 2 σ) (extAdd 2 τ) := by
    ext i j; exact hFM i j
  have hRat : hRatio F = hRatio M := by rw [hFeq, hRatio_submatrix]
  have hM4 : IsC4Free M := by
    have : M = F.submatrix (extAdd 2 σ).symm (extAdd 2 τ).symm := by
      ext i j; rw [submatrix_apply, hFM]; simp
    rw [this]; exact hC4.submatrix (extAdd 2 σ).symm.injective (extAdd 2 τ).symm.injective
  have hS0ne : ∃ i, S0 i = true := by
    obtain ⟨i₀, hi₀⟩ := hS0
    exact ⟨σ i₀, by simp [hS0d, hi₀]⟩
  have hS1ne : ∃ j, S1 j = true := by
    obtain ⟨j₀, hj₀⟩ := hS1
    exact ⟨τ j₀, by simp [hS1d, hj₀]⟩
  have hRA : RowsApart X S0 := by
    intro i₁ i₂ hne h₁ h₂ j
    have := hM4 (Fin.castAdd 2 i₁) (Fin.castAdd 2 i₂) (fun h => hne (Fin.castAdd_injective _ _ h))
      (Fin.castAdd 2 j) (Fin.natAdd m 0) (by simp [Fin.ext_iff]; exact Nat.ne_of_lt j.isLt)
    simpa [hM, pathFrame_cc, pathFrame_c0, h₁, h₂] using this
  have hCA : ColsApart X S1 := by
    intro j₁ j₂ hne h₁ h₂ i
    have := hM4 (Fin.castAdd 2 i) (Fin.natAdd m 1) (by simp [Fin.ext_iff]; have := i.isLt; omega)
      (Fin.castAdd 2 j₁) (Fin.castAdd 2 j₂) (fun h => hne (Fin.castAdd_injective _ _ h))
    simpa [hM, pathFrame_cc, pathFrame_1c, h₁, h₂] using this
  cases hb : excB M with
  | false => left; rw [hRat]; exact hRatio_le_of_excB hb
  | true =>
    right
    obtain ⟨c, _, hcG, hiso⟩ := hX S0 hS0ne hRA S1 hS1ne hCA hb
    refine ⟨c.G, hcG, c.σ ∘ extAdd 2 σ, c.τ ∘ extAdd 2 τ, c.tr,
      hiso.1.comp (extAdd 2 σ).injective, hiso.2.1.comp (extAdd 2 τ).injective, fun i j => ?_⟩
    rw [hFM]; exact hiso.2.2 _ _

/-- Every member, in both orientations, has a checked family of path frames. -/
theorem pathClosed_members (m : ℕ) (G : Matrix (Fin m) (Fin m) ℕ) (hG : G ∈ membersOfSize m) :
    (∃ c, PathClosed G c) ∧ ∃ c, PathClosed Gᵀ c := by
  rcases Nat.lt_or_ge m 9 with hm | hm
  · interval_cases m
    · simp [membersOfSize] at hG
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨⟨_, pathClosed_E01⟩, ⟨_, pathClosed_E01T⟩⟩
    · simp [membersOfSize] at hG
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨⟨_, pathClosed_E02⟩, ⟨_, pathClosed_E02T⟩⟩
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨⟨_, pathClosed_E03⟩, ⟨_, pathClosed_E03T⟩⟩, ⟨⟨_, pathClosed_E04⟩, ⟨_, pathClosed_E04T⟩⟩,
        ⟨⟨_, pathClosed_E05⟩, ⟨_, pathClosed_E05T⟩⟩]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨⟨_, pathClosed_E06⟩, ⟨_, pathClosed_E06T⟩⟩, ⟨⟨_, pathClosed_E07⟩, ⟨_, pathClosed_E07T⟩⟩,
        ⟨⟨_, pathClosed_E08⟩, ⟨_, pathClosed_E08T⟩⟩]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨⟨_, pathClosed_E09⟩, ⟨_, pathClosed_E09T⟩⟩, ⟨⟨_, pathClosed_E10⟩, ⟨_, pathClosed_E10T⟩⟩,
        ⟨⟨_, pathClosed_E11⟩, ⟨_, pathClosed_E11T⟩⟩]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨⟨_, pathClosed_E12⟩, ⟨_, pathClosed_E12T⟩⟩, ⟨⟨_, pathClosed_E13⟩, ⟨_, pathClosed_E13T⟩⟩,
        ⟨⟨_, pathClosed_E14⟩, ⟨_, pathClosed_E14T⟩⟩]
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨⟨_, pathClosed_E15⟩, ⟨_, pathClosed_E15T⟩⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 9 := ⟨m - 9, by omega⟩
    exact absurd hG (by simp [membersOfSize])

/-- **The closure of `E` under the thread rule with four new vertices** (L = 2 with child
`H - P - p₀ - q`, L = 3 with child `H - P - p₀`, L = 4 with adjacent ends and child `H - P`).
If `F` has the path pattern on its last two rows and columns and the child is isomorphic to a
member `G` (rows to rows, or rows to columns if `tr`), then `h(F) ≤ c*` or `F` is isomorphic to
a member. -/
theorem path_closure_member {m : ℕ} (G : Matrix (Fin m) (Fin m) ℕ) (hG : G ∈ membersOfSize m)
    (F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (h01 : IsZeroOne F) (hC4 : IsC4Free F)
    (hcorner : ∀ a b : Fin 2, F (Fin.natAdd m a) (Fin.natAdd m b) = if a = 1 ∧ b = 0 then 0 else 1)
    (hx1 : ∀ j : Fin m, F (Fin.natAdd m 0) (Fin.castAdd 2 j) = 0)
    (hy2 : ∀ i : Fin m, F (Fin.castAdd 2 i) (Fin.natAdd m 1) = 0)
    (hS0 : ∃ i : Fin m, F (Fin.castAdd 2 i) (Fin.natAdd m 0) ≠ 0)
    (hS1 : ∃ j : Fin m, F (Fin.natAdd m 1) (Fin.castAdd 2 j) ≠ 0)
    (σ τ : Equiv.Perm (Fin m)) (tr : Bool) (hchild : ∀ i j : Fin m,
      F (Fin.castAdd 2 i) (Fin.castAdd 2 j) = if tr then G (τ j) (σ i) else G (σ i) (τ j)) :
    hRatio F ≤ cStar ∨ ∃ G' ∈ membersOfSize (m + 2), ∃ σ' τ' : Fin (m + 2) → Fin (m + 2),
      ∃ tr' : Bool, IsoBy F G' σ' τ' tr' := by
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩⟩ := pathClosed_members m G hG
  cases tr with
  | false =>
    exact path_closure h₁ F h01 hC4 σ τ (fun i j => by simpa using hchild i j) hcorner hx1 hy2
      hS0 hS1
  | true =>
    exact path_closure h₂ F h01 hC4 σ τ (fun i j => by simpa using hchild i j) hcorner hx1 hy2
      hS0 hS1

end ABW
