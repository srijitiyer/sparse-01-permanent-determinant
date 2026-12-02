import ABWClosure7

/-!
# Milestone 6: T1/T2 grandchild frames (closure file)

The rule lemmas `t1_rule` and `t2_rule` (`ABWRulesT12`) bound each inner grandchild by its class
bound, so they assume that no grandchild is exceptional. Here we close the case where a grandchild
is a member of `E`.

* **The attachment frame** `attFrame X K cA rA`: a member `X` plus `k` new rows and `k` new
  columns with a fixed new block `K`. Unlike `gadgetFrame`, every new vertex has its own
  attachment set: the new column `b` is adjacent to the rows `i` of `X` with `cA b i`, the new
  row `a` to the columns `j` with `rA a j`. `att_eq` is the generic completeness step.
* **The T1/T2 grandchild frame** `t12Frame X Sp sq W`. Its new rows are `x` and `w`, its new
  columns `p` and `q`. It has `x ∼ p, q` and `w ∼ q`. The column `p` is adjacent to the rows `Sp`
  of `X` (one or two), `q` to the single row `sq`, and `w` to the columns `W`. One family covers
  all four inner grandchildren of T1 and the two of T2:
  * **T1** (thread `p₀ - x - q`): in `H - x - p₀` the end `q` is expanded at `w₀`, giving the
    grandchild `H - x - p₀ - w₀ - q`. Here `p = p₀`, `Sp = {u₀, u₁}`, `w = w₀`, `sq = w₁`, and
    `W` is the rest of the neighbourhood of `w₀`. The other three grandchildren are symmetric.
  * **T2** (thread `p₀ - p₁ - p₂ - q`): in `H - p₁ - p₂` the end `p₀` is expanded at `u₀`, giving
    the grandchild `H - p₁ - p₂ - u₀ - p₀`. Here `x = p₁`, `p = p₂`, `Sp = {q}`, `q = p₀`, `w = u₀`
    and `sq = u₁`.
* **The checks** (`native_decide`) cover every `Sp` of one or two rows, every `sq ∉ Sp` and every
  nonempty `W`, subject to pre-filters. The pre-filters are `RowsApart X Sp`, `ColsApart X W`
  and `W ∩ N(sq) = ∅`. They follow from `C₄`-freeness, and they make every frame `C₄`-free.
  Counts, both orientations of all 15 members: 9593 frames, 15 exceptional, all isomorphic to
  members. `C₆` gives `E07`, and `E05` gives `E10` or `E11`.
* **Completeness**: `t12_closure` and, with the members, `t12_closure_member`. If the grandchild
  is isomorphic to a member, then `h(H) ≤ c*` or `H` is isomorphic to a member.
-/

open Matrix Finset

namespace ABW

/-! ### Frames with per-vertex attachments -/

/-- The attachment frame: `X` plus `k` new rows and `k` new columns with the new block `K`. The
new column `b` is adjacent to the rows `i` of `X` with `cA b i`, the new row `a` to the columns
`j` of `X` with `rA a j`. -/
def attFrame {m k : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (K : Fin k → Fin k → Bool)
    (cA rA : Fin k → Fin m → Bool) : Matrix (Fin (m + k)) (Fin (m + k)) ℕ :=
  fun i j => if hi : (i : ℕ) < m then
      (if hj : (j : ℕ) < m then X ⟨i, hi⟩ ⟨j, hj⟩ else
        if cA ⟨j - m, by omega⟩ ⟨i, hi⟩ then 1 else 0)
    else if hj : (j : ℕ) < m then
      (if rA ⟨i - m, by omega⟩ ⟨j, hj⟩ then 1 else 0)
    else if K ⟨i - m, by omega⟩ ⟨j - m, by omega⟩ then 1 else 0

section AttEval

variable {m k : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (K : Fin k → Fin k → Bool)
  (cA rA : Fin k → Fin m → Bool)

theorem attFrame_cc (i j : Fin m) :
    attFrame X K cA rA (Fin.castAdd k i) (Fin.castAdd k j) = X i j := by
  simp [attFrame]

theorem attFrame_cn (i : Fin m) (b : Fin k) :
    attFrame X K cA rA (Fin.castAdd k i) (Fin.natAdd m b) = if cA b i then 1 else 0 := by
  simp [attFrame]

theorem attFrame_nc (a : Fin k) (j : Fin m) :
    attFrame X K cA rA (Fin.natAdd m a) (Fin.castAdd k j) = if rA a j then 1 else 0 := by
  simp [attFrame]

theorem attFrame_nn (a b : Fin k) :
    attFrame X K cA rA (Fin.natAdd m a) (Fin.natAdd m b) = if K a b then 1 else 0 := by
  simp [attFrame]

end AttEval

/-- `F` is the attachment frame up to the permutations `extAdd k σ`, `extAdd k τ`, given its four
blocks. -/
theorem att_eq {m k : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (K : Fin k → Fin k → Bool)
    (cA rA : Fin k → Fin m → Bool) (F : Matrix (Fin (m + k)) (Fin (m + k)) ℕ)
    (σ τ : Equiv.Perm (Fin m))
    (hchild : ∀ i j, F (Fin.castAdd k i) (Fin.castAdd k j) = X (σ i) (τ j))
    (hcol : ∀ i b, F (Fin.castAdd k i) (Fin.natAdd m b) = if cA b (σ i) then 1 else 0)
    (hrow : ∀ a j, F (Fin.natAdd m a) (Fin.castAdd k j) = if rA a (τ j) then 1 else 0)
    (hcorner : ∀ a b, F (Fin.natAdd m a) (Fin.natAdd m b) = if K a b then 1 else 0) :
    ∀ i j, F i j = attFrame X K cA rA (extAdd k σ i) (extAdd k τ j) := by
  intro i j
  induction i using Fin.addCases with
  | left a =>
    induction j using Fin.addCases with
    | left b => rw [extAdd_castAdd, extAdd_castAdd, attFrame_cc, hchild]
    | right b => rw [extAdd_castAdd, extAdd_natAdd, attFrame_cn, hcol]
  | right a =>
    induction j using Fin.addCases with
    | left b => rw [extAdd_natAdd, extAdd_castAdd, attFrame_nc, hrow]
    | right b => rw [extAdd_natAdd, extAdd_natAdd, attFrame_nn, hcorner]

/-- A 0-1 entry is the indicator of its own nonvanishing. -/
theorem eq_ite_of_zeroOne {n : ℕ} {F : Matrix (Fin n) (Fin n) ℕ} (h01 : IsZeroOne F)
    (x y : Fin n) : F x y = if decide (F x y ≠ 0) = true then 1 else 0 := by
  have := h01 x y
  by_cases h : F x y = 0
  · simp [h]
  · simp [h]; omega

/-- The number of `i` with `f i` is the size of its filter. -/
theorem countP_finRange_eq_card {m : ℕ} (f : Fin m → Bool) :
    (List.finRange m).countP f = (univ.filter fun i => f i = true).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange m).filter _)]
  congr 1; ext z; simp

/-- Reindexing a filter by a permutation does not change its size. -/
theorem card_filter_perm_symm {m : ℕ} (σ : Equiv.Perm (Fin m)) (P : Fin m → Prop)
    [DecidablePred P] : (univ.filter fun i => P (σ.symm i)).card = (univ.filter P).card := by
  have : (univ.filter fun i => P (σ.symm i)) = (univ.filter P).map σ.toEmbedding := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro h; exact ⟨σ.symm i, h, by simp⟩
    · rintro ⟨a, ha, rfl⟩; simpa using ha
  rw [this, card_map]

/-! ### The T1/T2 grandchild frames -/

/-- The new block: rows `x` (0) and `w` (1), columns `p` (0) and `q` (1); `x ∼ p, q`, `w ∼ q`. -/
def t12K : Fin 2 → Fin 2 → Bool := fun a b => (a : ℕ) = 0 || (b : ℕ) = 1

/-- The column attachments: `p ∼ Sp`, `q ∼ sq`. -/
def t12cA {m : ℕ} (Sp : Fin m → Bool) (sq : Fin m) : Fin 2 → Fin m → Bool :=
  fun b i => if (b : ℕ) = 0 then Sp i else i == sq

/-- The row attachments: `x` has none, `w ∼ W`. -/
def t12rA {m : ℕ} (W : Fin m → Bool) : Fin 2 → Fin m → Bool :=
  fun a j => (a : ℕ) = 1 && W j

/-- The T1/T2 grandchild frame of `X`. -/
def t12Frame {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (Sp : Fin m → Bool) (sq : Fin m)
    (W : Fin m → Bool) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ :=
  attFrame X t12K (t12cA Sp sq) (t12rA W)

/-- One or two vertices. -/
def OneTwo {m : ℕ} (f : Fin m → Bool) : Prop := (List.finRange m).countP f ∈ [1, 2]

instance {m : ℕ} (f : Fin m → Bool) : Decidable (OneTwo f) := by unfold OneTwo; infer_instance

/-- The check of the T1/T2 grandchild frames of `X`: every exceptional frame passing the
pre-filters is isomorphic to a member, by one of the certificates. -/
def T12Closed {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (certs : List (IsoCert (m + 2))) : Prop :=
  ∀ Sp : Fin m → Bool, OneTwo Sp → RowsApart X Sp →
    ∀ sq : Fin m, Sp sq = false →
      ∀ W : Fin m → Bool, (∃ j, W j = true) → ColsApart X W → (∀ j, W j = true → X sq j = 0) →
        excB (t12Frame X Sp sq W) = true →
          ∃ c ∈ certs, c.G ∈ membersOfSize (m + 2) ∧ IsoBy (t12Frame X Sp sq W) c.G c.σ c.τ c.tr

instance {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (certs : List (IsoCert (m + 2))) :
    Decidable (T12Closed X certs) := by
  unfold T12Closed; infer_instance

/-! #### The checks (`native_decide`), both orientations of all 15 members -/

/-- The T1/T2 grandchild frames of `E01`. -/
theorem t12Closed_E01 : T12Closed E01 [] := by native_decide

/-- The T1/T2 grandchild frames of `E01ᵀ`. -/
theorem t12Closed_E01T : T12Closed E01ᵀ [] := by native_decide

/-- The T1/T2 grandchild frames of `E02`. -/
theorem t12Closed_E02 : T12Closed E02 [⟨E07, ![1, 3, 2, 4, 0], ![2, 0, 4, 3, 1], false⟩, ⟨E07, ![1, 2, 3, 4, 0], ![0, 2, 4, 3, 1], false⟩, ⟨E07, ![3, 1, 2, 4, 0], ![2, 4, 0, 3, 1], false⟩, ⟨E07, ![2, 1, 3, 4, 0], ![0, 4, 2, 3, 1], false⟩, ⟨E07, ![3, 2, 1, 4, 0], ![4, 2, 0, 3, 1], false⟩, ⟨E07, ![2, 3, 1, 4, 0], ![4, 0, 2, 3, 1], false⟩] := by native_decide

/-- The T1/T2 grandchild frames of `E02ᵀ`. -/
theorem t12Closed_E02T : T12Closed E02ᵀ [⟨E07, ![1, 3, 2, 4, 0], ![2, 0, 4, 3, 1], false⟩, ⟨E07, ![1, 2, 3, 4, 0], ![0, 2, 4, 3, 1], false⟩, ⟨E07, ![3, 1, 2, 4, 0], ![2, 4, 0, 3, 1], false⟩, ⟨E07, ![2, 1, 3, 4, 0], ![0, 4, 2, 3, 1], false⟩, ⟨E07, ![3, 2, 1, 4, 0], ![4, 2, 0, 3, 1], false⟩, ⟨E07, ![2, 3, 1, 4, 0], ![4, 0, 2, 3, 1], false⟩] := by native_decide

/-- The T1/T2 grandchild frames of `E03`. -/
theorem t12Closed_E03 : T12Closed E03 [] := by native_decide

/-- The T1/T2 grandchild frames of `E03ᵀ`. -/
theorem t12Closed_E03T : T12Closed E03ᵀ [] := by native_decide

/-- The T1/T2 grandchild frames of `E04`. -/
theorem t12Closed_E04 : T12Closed E04 [] := by native_decide

/-- The T1/T2 grandchild frames of `E04ᵀ`. -/
theorem t12Closed_E04T : T12Closed E04ᵀ [] := by native_decide

/-- The T1/T2 grandchild frames of `E05`. -/
theorem t12Closed_E05 : T12Closed E05 [⟨E11, ![0, 1, 2, 5, 3, 4], ![0, 2, 4, 5, 3, 1], false⟩, ⟨E11, ![2, 1, 0, 5, 3, 4], ![0, 5, 4, 2, 3, 1], false⟩, ⟨E10, ![1, 0, 2, 5, 4, 3], ![0, 3, 1, 4, 2, 5], false⟩] := by native_decide

/-- The T1/T2 grandchild frames of `E05ᵀ`. -/
theorem t12Closed_E05T : T12Closed E05ᵀ [] := by native_decide

/-- The T1/T2 grandchild frames of `E06`. -/
theorem t12Closed_E06 : T12Closed E06 [] := by native_decide

/-- The T1/T2 grandchild frames of `E06ᵀ`. -/
theorem t12Closed_E06T : T12Closed E06ᵀ [] := by native_decide

/-- The T1/T2 grandchild frames of `E07`. -/
theorem t12Closed_E07 : T12Closed E07 [] := by native_decide

/-- The T1/T2 grandchild frames of `E07ᵀ`. -/
theorem t12Closed_E07T : T12Closed E07ᵀ [] := by native_decide

/-- The T1/T2 grandchild frames of `E08`. -/
theorem t12Closed_E08 : T12Closed E08 [] := by native_decide

/-- The T1/T2 grandchild frames of `E08ᵀ`. -/
theorem t12Closed_E08T : T12Closed E08ᵀ [] := by native_decide

/-- The T1/T2 grandchild frames of `E09`. -/
theorem t12Closed_E09 : T12Closed E09 [] := by native_decide

/-- The T1/T2 grandchild frames of `E09ᵀ`. -/
theorem t12Closed_E09T : T12Closed E09ᵀ [] := by native_decide

/-- The T1/T2 grandchild frames of `E10`. -/
theorem t12Closed_E10 : T12Closed E10 [] := by native_decide

/-- The T1/T2 grandchild frames of `E10ᵀ`. -/
theorem t12Closed_E10T : T12Closed E10ᵀ [] := by native_decide

/-- The T1/T2 grandchild frames of `E11`. -/
theorem t12Closed_E11 : T12Closed E11 [] := by native_decide

/-- The T1/T2 grandchild frames of `E11ᵀ`. -/
theorem t12Closed_E11T : T12Closed E11ᵀ [] := by native_decide

/-- The T1/T2 grandchild frames of `E12`. -/
theorem t12Closed_E12 : T12Closed E12 [] := by native_decide

/-- The T1/T2 grandchild frames of `E12ᵀ`. -/
theorem t12Closed_E12T : T12Closed E12ᵀ [] := by native_decide

/-- The T1/T2 grandchild frames of `E13`. -/
theorem t12Closed_E13 : T12Closed E13 [] := by native_decide

/-- The T1/T2 grandchild frames of `E13ᵀ`. -/
theorem t12Closed_E13T : T12Closed E13ᵀ [] := by native_decide

/-- The T1/T2 grandchild frames of `E14`. -/
theorem t12Closed_E14 : T12Closed E14 [] := by native_decide

/-- The T1/T2 grandchild frames of `E14ᵀ`. -/
theorem t12Closed_E14T : T12Closed E14ᵀ [] := by native_decide

/-- The T1/T2 grandchild frames of `E15`. -/
theorem t12Closed_E15 : T12Closed E15 [] := by native_decide

/-- The T1/T2 grandchild frames of `E15ᵀ`. -/
theorem t12Closed_E15T : T12Closed E15ᵀ [] := by native_decide

/-! #### Completeness -/

/-- **Completeness of the T1/T2 grandchild frames.** Let `F` (0-1, `C₄`-free) have the new block
`t12K` on its last two rows (`x`, `w`) and columns (`p`, `q`). Suppose `x` has no other
neighbour, `q` has exactly one other neighbour `sq`, `p` has one or two others, and `w` has at
least one. If the grandchild (the first `m` rows and columns) is `X` up to `σ`, `τ`, then
`h(F) ≤ c*` or `F` is isomorphic to a member. -/
theorem t12_closure {m : ℕ} {X : Matrix (Fin m) (Fin m) ℕ} {certs : List (IsoCert (m + 2))}
    (hX : T12Closed X certs) (F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (h01 : IsZeroOne F)
    (hC4 : IsC4Free F) (σ τ : Equiv.Perm (Fin m))
    (hchild : ∀ i j, F (Fin.castAdd 2 i) (Fin.castAdd 2 j) = X (σ i) (τ j))
    (hcorner : ∀ a b, F (Fin.natAdd m a) (Fin.natAdd m b) = if t12K a b then 1 else 0)
    (hx : ∀ j, F (Fin.natAdd m 0) (Fin.castAdd 2 j) = 0)
    (sq : Fin m) (hq : ∀ i, F (Fin.castAdd 2 i) (Fin.natAdd m 1) = if i = sq then 1 else 0)
    (hp1 : 1 ≤ (univ.filter fun i => F (Fin.castAdd 2 i) (Fin.natAdd m 0) ≠ 0).card)
    (hp2 : (univ.filter fun i => F (Fin.castAdd 2 i) (Fin.natAdd m 0) ≠ 0).card ≤ 2)
    (hW : ∃ j, F (Fin.natAdd m 1) (Fin.castAdd 2 j) ≠ 0) :
    hRatio F ≤ cStar ∨ ∃ G ∈ membersOfSize (m + 2), ∃ σ' τ' : Fin (m + 2) → Fin (m + 2),
      ∃ tr : Bool, IsoBy F G σ' τ' tr := by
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
  have hM4 := isC4Free_of_eq hFM hC4
  have hne0 : ∀ i : Fin m, (Fin.castAdd 2 i : Fin (m + 2)) ≠ Fin.natAdd m 0 := by
    intro i; simp [Fin.ext_iff]; exact Nat.ne_of_lt i.isLt
  have hne1 : ∀ i : Fin m, (Fin.castAdd 2 i : Fin (m + 2)) ≠ Fin.natAdd m 1 := by
    intro i; simp [Fin.ext_iff]; have := i.isLt; omega
  have h01' : (Fin.natAdd m 0 : Fin (m + 2)) ≠ Fin.natAdd m 1 := by simp [Fin.ext_iff]
  refine closure_of_eq hFM (hX Sp ?_ ?_ (σ sq) ?_ W ?_ ?_ ?_)
  · -- one or two attachments at `p`
    unfold OneTwo
    rw [countP_finRange_eq_card]
    have e : (univ.filter fun i => Sp i = true).card =
        (univ.filter fun i => F (Fin.castAdd 2 i) (Fin.natAdd m 0) ≠ 0).card := by
      simp only [hSpd, decide_eq_true_eq]
      exact card_filter_perm_symm σ (fun i => F (Fin.castAdd 2 i) (Fin.natAdd m 0) ≠ 0)
    rw [e]
    interval_cases h : (univ.filter fun i => F (Fin.castAdd 2 i) (Fin.natAdd m 0) ≠ 0).card <;>
      simp
  · -- the rows of `Sp` are apart
    intro i₁ i₂ hne h₁ h₂ j
    have := hM4 (Fin.castAdd 2 i₁) (Fin.castAdd 2 i₂) (fun h => hne (Fin.castAdd_injective _ _ h))
      (Fin.castAdd 2 j) (Fin.natAdd m 0) (hne0 j)
    simpa [t12Frame, attFrame_cc, attFrame_cn, t12cA, h₁, h₂] using this
  · -- `sq ∉ Sp`
    cases hS : Sp (σ sq) with
    | false => rfl
    | true =>
      have := hM4 (Fin.castAdd 2 (σ sq)) (Fin.natAdd m 0) (hne0 _) (Fin.natAdd m 0)
        (Fin.natAdd m 1) h01'
      simp [t12Frame, attFrame_cn, attFrame_nn, t12cA, t12K, hS] at this
  · -- `W` is nonempty
    obtain ⟨j₀, hj₀⟩ := hW
    exact ⟨τ j₀, by simp only [hWd, Equiv.symm_apply_apply]; exact decide_eq_true hj₀⟩
  · -- the columns of `W` are apart
    intro j₁ j₂ hne h₁ h₂ i
    have := hM4 (Fin.castAdd 2 i) (Fin.natAdd m 1) (hne1 i) (Fin.castAdd 2 j₁)
      (Fin.castAdd 2 j₂) (fun h => hne (Fin.castAdd_injective _ _ h))
    simpa [t12Frame, attFrame_cc, attFrame_nc, t12rA, h₁, h₂] using this
  · -- `W` avoids the neighbours of `sq`
    intro j hj
    have := hM4 (Fin.castAdd 2 (σ sq)) (Fin.natAdd m 1) (hne1 _) (Fin.castAdd 2 j)
      (Fin.natAdd m 1) (by simp [Fin.ext_iff]; have := j.isLt; omega)
    simpa [t12Frame, attFrame_cc, attFrame_cn, attFrame_nc, attFrame_nn, t12cA, t12rA, t12K, hj]
      using this

/-- Every member, in both orientations, has checked T1/T2 grandchild frames. -/
theorem t12Closed_members (m : ℕ) (G : Matrix (Fin m) (Fin m) ℕ) (hG : G ∈ membersOfSize m) :
    (∃ c, T12Closed G c) ∧ ∃ c, T12Closed Gᵀ c := by
  rcases Nat.lt_or_ge m 9 with hm | hm
  · interval_cases m
    · simp [membersOfSize] at hG
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨⟨_, t12Closed_E01⟩, ⟨_, t12Closed_E01T⟩⟩
    · simp [membersOfSize] at hG
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨⟨_, t12Closed_E02⟩, ⟨_, t12Closed_E02T⟩⟩
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨⟨_, t12Closed_E03⟩, ⟨_, t12Closed_E03T⟩⟩, ⟨⟨_, t12Closed_E04⟩, ⟨_, t12Closed_E04T⟩⟩,
        ⟨⟨_, t12Closed_E05⟩, ⟨_, t12Closed_E05T⟩⟩]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨⟨_, t12Closed_E06⟩, ⟨_, t12Closed_E06T⟩⟩, ⟨⟨_, t12Closed_E07⟩, ⟨_, t12Closed_E07T⟩⟩,
        ⟨⟨_, t12Closed_E08⟩, ⟨_, t12Closed_E08T⟩⟩]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨⟨_, t12Closed_E09⟩, ⟨_, t12Closed_E09T⟩⟩, ⟨⟨_, t12Closed_E10⟩, ⟨_, t12Closed_E10T⟩⟩,
        ⟨⟨_, t12Closed_E11⟩, ⟨_, t12Closed_E11T⟩⟩]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨⟨_, t12Closed_E12⟩, ⟨_, t12Closed_E12T⟩⟩, ⟨⟨_, t12Closed_E13⟩, ⟨_, t12Closed_E13T⟩⟩,
        ⟨⟨_, t12Closed_E14⟩, ⟨_, t12Closed_E14T⟩⟩]
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨⟨_, t12Closed_E15⟩, ⟨_, t12Closed_E15T⟩⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 9 := ⟨m - 9, by omega⟩
    exact absurd hG (by simp [membersOfSize])

/-- **The closure of `E` under the T1/T2 inner steps.** If `F` has the T1/T2 grandchild pattern on
its last two rows and columns, and the grandchild is isomorphic to a member `G` (rows to rows, or
rows to columns if `tr`), then `h(F) ≤ c*` or `F` is isomorphic to a member. -/
theorem t12_closure_member {m : ℕ} (G : Matrix (Fin m) (Fin m) ℕ) (hG : G ∈ membersOfSize m)
    (F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (h01 : IsZeroOne F) (hC4 : IsC4Free F)
    (hcorner : ∀ a b, F (Fin.natAdd m a) (Fin.natAdd m b) = if t12K a b then 1 else 0)
    (hx : ∀ j, F (Fin.natAdd m 0) (Fin.castAdd 2 j) = 0)
    (sq : Fin m) (hq : ∀ i, F (Fin.castAdd 2 i) (Fin.natAdd m 1) = if i = sq then 1 else 0)
    (hp1 : 1 ≤ (univ.filter fun i => F (Fin.castAdd 2 i) (Fin.natAdd m 0) ≠ 0).card)
    (hp2 : (univ.filter fun i => F (Fin.castAdd 2 i) (Fin.natAdd m 0) ≠ 0).card ≤ 2)
    (hW : ∃ j, F (Fin.natAdd m 1) (Fin.castAdd 2 j) ≠ 0)
    (σ τ : Equiv.Perm (Fin m)) (tr : Bool) (hchild : ∀ i j : Fin m,
      F (Fin.castAdd 2 i) (Fin.castAdd 2 j) = if tr then G (τ j) (σ i) else G (σ i) (τ j)) :
    hRatio F ≤ cStar ∨ ∃ G' ∈ membersOfSize (m + 2), ∃ σ' τ' : Fin (m + 2) → Fin (m + 2),
      ∃ tr' : Bool, IsoBy F G' σ' τ' tr' := by
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩⟩ := t12Closed_members m G hG
  cases tr with
  | false =>
    exact t12_closure h₁ F h01 hC4 σ τ (fun i j => by simpa using hchild i j) hcorner hx sq hq
      hp1 hp2 hW
  | true =>
    exact t12_closure h₂ F h01 hC4 σ τ (fun i j => by simpa using hchild i j) hcorner hx sq hq
      hp1 hp2 hW

end ABW
