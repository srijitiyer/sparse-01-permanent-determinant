import ABWClosure8
import ABWRulesQ

/-!
# Milestone 6: (E2) and the 𝒞₂ frames (closure file)

The 𝒞₂ rules (`ABWRulesQ`: Q3 edge averaging, Q4 and Q5 vertex expansion, and the depth-3
certificate for 4-regular graphs) bound every child by its class bound. They therefore assume that
no component of a child, or of a descendant in the depth-3 certificate, is a member of `E` (paper,
(E2)). This file proves that assumption. Its special case "the whole child is a member" is the
𝒞₂ frame family, which is therefore empty.

**The deficit count.** Let `H` have minimum degree `δ`, and delete a set `D` of rows `DR` and
columns `DC`. A part `Z` of `H - D` that is closed (no edge leaves it inside `H - D`) gets its
missing degrees from `D`. A row of `Z` of degree `d` in `Z` has at least `δ - d` neighbours in
`DC` (`deficit_row`). By `C₄`-freeness the rows of `Z` adjacent to one deleted column are
pairwise apart, so there are at most `maxApart Z` of them. Summing over the rows gives
`rowDef Z δ ≤ |DC| · maxApart Z` (`rowDef_le`). The columns give the transposed inequality
(`colDef_le`). Both quantities are computed for every member (`E2Data`, `native_decide`):

* **Vertex expansion** in `𝒞₂` (`δ = 3`, `|DR| = |DC| = 1`; rules Q4, Q5, 5-regular, and level 1
  of the depth-3 certificate). Every member has row deficit `> maxApart`, in both orientations
  (`e2_vertex`). This is `final_checks.py` (6), without its degree cap.
* **Edge averaging** (rule Q3): in `H - uw` every row still has degree `≥ 3`, but every member
  has a row of degree `≤ 2` (`e2_edge`).
* **The 4-regular depth-3 certificate** (`δ = 4`, `|DR| + |DC| ≤ 6`, an edge inside `D`). The
  counts exclude every member except `K₂`. `K₂` would need all three deleted columns on one of
  its vertices and all three deleted rows on the other, and an edge inside `D` then closes a
  `C₄` (`e2_four`). This replaces the paper's edge count (`2|D| + 2 ≤ 14` edges leave `D`): the
  apart bound alone suffices, and no connectivity of `D` is needed.

The 𝒞₂ frames: a child `H - v - w` or `H - uw` of a `𝒞₂` graph is never a member
(`c2_child_not_member`, `edge_child_not_member`).
-/

open Matrix Finset

namespace ABW

/-! ### Per-member data: apart rows and deficits -/

/-- The largest number of pairwise apart rows of `X` (no two with a common column). -/
def maxApart {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) : ℕ :=
  ((univ : Finset (Fin m → Bool)).filter (fun S => RowsApart X S)).sup
    (fun S => (univ.filter fun i => S i = true).card)

theorem card_le_maxApart {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (S : Fin m → Bool)
    (hS : RowsApart X S) : (univ.filter fun i => S i = true).card ≤ maxApart X :=
  Finset.le_sup (f := fun S : Fin m → Bool => (univ.filter fun i => S i = true).card)
    (mem_filter.mpr ⟨mem_univ _, hS⟩)

/-- The total deficit of the rows of `X` below `δ`. -/
def rowDef {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (δ : ℕ) : ℕ := ∑ i, (δ - rowDeg X i)

/-- The deficit test for deleting `a` rows and `b` columns from a graph of minimum degree `δ`:
the rows or the columns of `X` cannot get their missing degrees. -/
def DefCheck {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (δ a b : ℕ) : Prop :=
  b * maxApart X < rowDef X δ ∨ a * maxApart Xᵀ < rowDef Xᵀ δ

instance {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) (δ a b : ℕ) : Decidable (DefCheck X δ a b) := by
  unfold DefCheck; infer_instance

/-- The (E2) data of an oriented member: the vertex-expansion test (`δ = 3`, one deleted row and
column), a row of degree `≤ 2`, and the tests for up to six deleted vertices at `δ = 4` (all
members except `K₂`, which is handled separately). -/
def E2Data {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) : Prop :=
  DefCheck X 3 1 1 ∧ 0 < rowDef X 3 ∧
    (m ≠ 1 → ∀ a, a < 7 → ∀ b, b < 7 → a + b ≤ 6 → DefCheck X 4 a b)

instance {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) : Decidable (E2Data X) := by
  unfold E2Data; infer_instance

/-! #### The checks (`native_decide`), both orientations of all 15 members -/

theorem e2Data_E01 : E2Data E01 := by native_decide
theorem e2Data_E01T : E2Data E01ᵀ := by native_decide
theorem e2Data_E02 : E2Data E02 := by native_decide
theorem e2Data_E02T : E2Data E02ᵀ := by native_decide
theorem e2Data_E03 : E2Data E03 := by native_decide
theorem e2Data_E03T : E2Data E03ᵀ := by native_decide
theorem e2Data_E04 : E2Data E04 := by native_decide
theorem e2Data_E04T : E2Data E04ᵀ := by native_decide
theorem e2Data_E05 : E2Data E05 := by native_decide
theorem e2Data_E05T : E2Data E05ᵀ := by native_decide
theorem e2Data_E06 : E2Data E06 := by native_decide
theorem e2Data_E06T : E2Data E06ᵀ := by native_decide
theorem e2Data_E07 : E2Data E07 := by native_decide
theorem e2Data_E07T : E2Data E07ᵀ := by native_decide
theorem e2Data_E08 : E2Data E08 := by native_decide
theorem e2Data_E08T : E2Data E08ᵀ := by native_decide
theorem e2Data_E09 : E2Data E09 := by native_decide
theorem e2Data_E09T : E2Data E09ᵀ := by native_decide
theorem e2Data_E10 : E2Data E10 := by native_decide
theorem e2Data_E10T : E2Data E10ᵀ := by native_decide
theorem e2Data_E11 : E2Data E11 := by native_decide
theorem e2Data_E11T : E2Data E11ᵀ := by native_decide
theorem e2Data_E12 : E2Data E12 := by native_decide
theorem e2Data_E12T : E2Data E12ᵀ := by native_decide
theorem e2Data_E13 : E2Data E13 := by native_decide
theorem e2Data_E13T : E2Data E13ᵀ := by native_decide
theorem e2Data_E14 : E2Data E14 := by native_decide
theorem e2Data_E14T : E2Data E14ᵀ := by native_decide
theorem e2Data_E15 : E2Data E15 := by native_decide
theorem e2Data_E15T : E2Data E15ᵀ := by native_decide

/-- Every member is a 0-1 matrix. -/
theorem members_zeroOne (n : ℕ) (G : Matrix (Fin n) (Fin n) ℕ) (hG : G ∈ membersOfSize n) :
    IsZeroOne G := by
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n
    · simp [membersOfSize] at hG
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG; exact E01_facts.zeroOne
    · simp [membersOfSize] at hG
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG; exact E02_facts.zeroOne
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [E03_facts.zeroOne, E04_facts.zeroOne, E05_facts.zeroOne]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [E06_facts.zeroOne, E07_facts.zeroOne, E08_facts.zeroOne]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [E09_facts.zeroOne, E10_facts.zeroOne, E11_facts.zeroOne]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [E12_facts.zeroOne, E13_facts.zeroOne, E14_facts.zeroOne]
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG; exact E15_facts.zeroOne
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    exact absurd hG (by simp [membersOfSize])

/-- Every member, in both orientations, has its (E2) data. -/
theorem e2Data_members (n : ℕ) (G : Matrix (Fin n) (Fin n) ℕ) (hG : G ∈ membersOfSize n) :
    E2Data G ∧ E2Data Gᵀ := by
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n
    · simp [membersOfSize] at hG
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨e2Data_E01, e2Data_E01T⟩
    · simp [membersOfSize] at hG
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨e2Data_E02, e2Data_E02T⟩
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨e2Data_E03, e2Data_E03T⟩, ⟨e2Data_E04, e2Data_E04T⟩, ⟨e2Data_E05, e2Data_E05T⟩]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨e2Data_E06, e2Data_E06T⟩, ⟨e2Data_E07, e2Data_E07T⟩, ⟨e2Data_E08, e2Data_E08T⟩]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨e2Data_E09, e2Data_E09T⟩, ⟨e2Data_E10, e2Data_E10T⟩, ⟨e2Data_E11, e2Data_E11T⟩]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨e2Data_E12, e2Data_E12T⟩, ⟨e2Data_E13, e2Data_E13T⟩, ⟨e2Data_E14, e2Data_E14T⟩]
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨e2Data_E15, e2Data_E15T⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    exact absurd hG (by simp [membersOfSize])

/-! ### Closed parts of a graph -/

section Parts

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- `(Rz, Cz)` is a closed part of the graph `A` on `(R', C')`: no edge leaves it inside
`(R', C')`. (A component, or a union of components.) -/
structure ClosedPart (A : ι → κ → ℕ) (R' Rz : Finset ι) (C' Cz : Finset κ) : Prop where
  subR : Rz ⊆ R'
  subC : Cz ⊆ C'
  closedR : ∀ i ∈ Rz, ∀ j ∈ C', A i j ≠ 0 → j ∈ Cz
  closedC : ∀ j ∈ Cz, ∀ i ∈ R', A i j ≠ 0 → i ∈ Rz

omit [DecidableEq ι] [DecidableEq κ] in
theorem ClosedPart.transpose {A : ι → κ → ℕ} {R' Rz : Finset ι} {C' Cz : Finset κ}
    (h : ClosedPart A R' Rz C' Cz) : ClosedPart (fun j i => A i j) C' Cz R' Rz :=
  ⟨h.subC, h.subR, h.closedC, h.closedR⟩

omit [DecidableEq ι] [DecidableEq κ] in
/-- The whole graph is a closed part of itself. -/
theorem ClosedPart.self (A : ι → κ → ℕ) (R' : Finset ι) (C' : Finset κ) :
    ClosedPart A R' R' C' C' :=
  ⟨subset_rfl, subset_rfl, fun _ _ _ hj _ => hj, fun _ _ _ hi _ => hi⟩

/-- `(Rz, Cz)` is isomorphic to a member of `E` (rows to rows, or rows to columns). -/
def IsMemberPart (A : ι → κ → ℕ) (Rz : Finset ι) (Cz : Finset κ) : Prop :=
  ∃ (n : ℕ) (eR : Fin n ≃ Rz) (eC : Fin n ≃ Cz), ∃ G ∈ membersOfSize n,
    ∃ (σ τ : Fin n → Fin n) (tr : Bool), IsoBy (Matrix.of fun k l => A (eR k) (eC l)) G σ τ tr

omit [DecidableEq ι] [DecidableEq κ] in
/-- A part isomorphic to a member is, after re-enumeration, equal to the member or to its
transpose. -/
theorem IsMemberPart.exists_eq {A : ι → κ → ℕ} {Rz : Finset ι} {Cz : Finset κ}
    (h : IsMemberPart A Rz Cz) : ∃ (n : ℕ) (eR : Fin n ≃ Rz) (eC : Fin n ≃ Cz),
      ∃ G ∈ membersOfSize n, (∀ i j, A (eR i) (eC j) = G i j) ∨
        (∀ i j, A (eR i) (eC j) = Gᵀ i j) := by
  obtain ⟨n, eR, eC, G, hG, σ, τ, tr, hσ, hτ, hF⟩ := h
  obtain ⟨σ', hσ'⟩ : ∃ σ' : Equiv.Perm (Fin n), ∀ i, σ' i = σ i :=
    ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ), fun _ => rfl⟩
  obtain ⟨τ', hτ'⟩ : ∃ τ' : Equiv.Perm (Fin n), ∀ i, τ' i = τ i :=
    ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ), fun _ => rfl⟩
  have hs : ∀ i, σ (σ'.symm i) = i := fun i => by rw [← hσ']; exact σ'.apply_symm_apply i
  have ht : ∀ j, τ (τ'.symm j) = j := fun j => by rw [← hτ']; exact τ'.apply_symm_apply j
  refine ⟨n, σ'.symm.trans eR, τ'.symm.trans eC, G, hG, ?_⟩
  cases tr with
  | false =>
    left; intro i j
    have h := hF (σ'.symm i) (τ'.symm j)
    rw [hs, ht] at h
    simpa using h
  | true =>
    right; intro i j
    have h := hF (σ'.symm i) (τ'.symm j)
    rw [hs, ht] at h
    simpa using h

omit [DecidableEq ι] [DecidableEq κ] in
/-- The degree of a row of the enumerated part is its number of neighbours in `Cz`. -/
theorem rowDeg_eq_card {A : ι → κ → ℕ} {Rz : Finset ι} {Cz : Finset κ} {n : ℕ}
    (eR : Fin n ≃ Rz) (eC : Fin n ≃ Cz) (X : Matrix (Fin n) (Fin n) ℕ)
    (hX : ∀ i j, A (eR i) (eC j) = X i j) (h01 : IsZeroOne X) (i : Fin n) :
    rowDeg X i = (Cz.filter fun j => A (eR i) j ≠ 0).card := by
  rw [← sum_zeroOne_eq_card A (eR i) Cz (fun j hj => by
    have h := hX i (eC.symm ⟨j, hj⟩)
    rw [Equiv.apply_symm_apply] at h
    change A (eR i) (↑(⟨j, hj⟩ : Cz)) ≤ 1
    rw [h]; exact h01 _ _)]
  unfold rowDeg
  rw [← Finset.sum_coe_sort Cz, ← Equiv.sum_comp eC]
  exact sum_congr rfl fun j _ => (hX i j).symm

/-- **The deficit of one row.** If `H` has minimum row degree `δ` and `(Rz, Cz)` is a closed part
of `H - D` enumerated as `X`, then every row of `X` has at least `δ - deg` neighbours among the
deleted columns `DC`. -/
theorem deficit_row {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {DR Rz : Finset ι}
    {DC Cz : Finset κ} (hpart : ClosedPart A (R \ DR) Rz (C \ DC) Cz) {n : ℕ} (eR : Fin n ≃ Rz)
    (eC : Fin n ≃ Cz) (X : Matrix (Fin n) (Fin n) ℕ) (hX : ∀ i j, A (eR i) (eC j) = X i j)
    (h01 : IsZeroOne X) {δ : ℕ} (hδ : ∀ i ∈ R, δ ≤ rdeg A C i) (i : Fin n) :
    δ - rowDeg X i ≤ (DC.filter fun d => A (eR i) d ≠ 0).card := by
  have hiR : (eR i : ι) ∈ R := (mem_sdiff.mp (hpart.subR (eR i).2)).1
  have hdeg := hδ _ hiR
  rw [rowDeg_eq_card eR eC X hX h01 i]
  have hsub : C.filter (fun j => A (eR i) j ≠ 0) ⊆
      Cz.filter (fun j => A (eR i) j ≠ 0) ∪ DC.filter (fun d => A (eR i) d ≠ 0) := by
    intro j hj
    obtain ⟨hjC, hA⟩ := mem_filter.mp hj
    by_cases hjD : j ∈ DC
    · exact mem_union_right _ (mem_filter.mpr ⟨hjD, hA⟩)
    · exact mem_union_left _ (mem_filter.mpr
        ⟨hpart.closedR _ (eR i).2 j (mem_sdiff.mpr ⟨hjC, hjD⟩) hA, hA⟩)
  have := (card_le_card hsub).trans (card_union_le _ _)
  unfold rdeg at hdeg
  omega

/-- **The deficit count.** If `H` (`C₄`-free) has minimum row degree `δ` and `(Rz, Cz)` is a
closed part of `H - D` enumerated as `X`, then `rowDef X δ ≤ |DC| · maxApart X`: each deleted
column meets a set of pairwise apart rows of `X`. -/
theorem rowDef_le {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {DR Rz : Finset ι}
    {DC Cz : Finset κ} (hDC : DC ⊆ C)
    (hC4 : ∀ i₁ ∈ R, ∀ i₂ ∈ R, i₁ ≠ i₂ → ∀ j₁ ∈ C, ∀ j₂ ∈ C, j₁ ≠ j₂ →
      A i₁ j₁ = 0 ∨ A i₁ j₂ = 0 ∨ A i₂ j₁ = 0 ∨ A i₂ j₂ = 0)
    (hpart : ClosedPart A (R \ DR) Rz (C \ DC) Cz) {n : ℕ} (eR : Fin n ≃ Rz)
    (eC : Fin n ≃ Cz) (X : Matrix (Fin n) (Fin n) ℕ) (hX : ∀ i j, A (eR i) (eC j) = X i j)
    (h01 : IsZeroOne X) {δ : ℕ} (hδ : ∀ i ∈ R, δ ≤ rdeg A C i) :
    rowDef X δ ≤ DC.card * maxApart X := by
  have hR : ∀ i : Fin n, (eR i : ι) ∈ R := fun i => (mem_sdiff.mp (hpart.subR (eR i).2)).1
  have hC : ∀ j : Fin n, (eC j : κ) ∈ C \ DC := fun j => hpart.subC (eC j).2
  calc rowDef X δ ≤ ∑ i, (DC.filter fun d => A (eR i) d ≠ 0).card :=
        sum_le_sum fun i _ => deficit_row hpart eR eC X hX h01 hδ i
    _ = ∑ d ∈ DC, (univ.filter fun i => A (eR i) d ≠ 0).card := by
        simp only [card_eq_sum_ones, sum_filter]
        exact sum_comm
    _ ≤ ∑ _d ∈ DC, maxApart X := by
        refine sum_le_sum fun d hd => ?_
        have hS : RowsApart X (fun i => decide (A (eR i) d ≠ 0)) := by
          intro i₁ i₂ hne h₁ h₂ j
          simp only [decide_eq_true_eq] at h₁ h₂
          have hjC := hC j
          rcases hC4 _ (hR i₁) _ (hR i₂) (fun e => hne (eR.injective (Subtype.ext e))) _
            (mem_sdiff.mp hjC).1 d (hDC hd) (fun e => (mem_sdiff.mp hjC).2 (e ▸ hd)) with
            h | h | h | h
          · left; rw [← hX]; exact h
          · exact absurd h h₁
          · right; rw [← hX]; exact h
          · exact absurd h h₂
        have := card_le_maxApart X _ hS
        simpa using this
    _ = DC.card * maxApart X := by rw [sum_const, smul_eq_mul]

/-- The transposed count: `rowDef Xᵀ δ ≤ |DR| · maxApart Xᵀ` from the minimum column degree. -/
theorem colDef_le {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {DR Rz : Finset ι}
    {DC Cz : Finset κ} (hDR : DR ⊆ R)
    (hC4 : ∀ i₁ ∈ R, ∀ i₂ ∈ R, i₁ ≠ i₂ → ∀ j₁ ∈ C, ∀ j₂ ∈ C, j₁ ≠ j₂ →
      A i₁ j₁ = 0 ∨ A i₁ j₂ = 0 ∨ A i₂ j₁ = 0 ∨ A i₂ j₂ = 0)
    (hpart : ClosedPart A (R \ DR) Rz (C \ DC) Cz) {n : ℕ} (eR : Fin n ≃ Rz)
    (eC : Fin n ≃ Cz) (X : Matrix (Fin n) (Fin n) ℕ) (hX : ∀ i j, A (eR i) (eC j) = X i j)
    (h01 : IsZeroOne X) {δ : ℕ} (hδ : ∀ j ∈ C, δ ≤ cdeg A R j) :
    rowDef Xᵀ δ ≤ DR.card * maxApart Xᵀ := by
  refine rowDef_le (A := fun j i => A i j) hDR ?_ hpart.transpose eC eR Xᵀ
    (fun j i => by rw [transpose_apply]; exact hX i j) (fun j i => h01 i j) hδ
  intro j₁ hj₁ j₂ hj₂ hj i₁ hi₁ i₂ hi₂ hi
  rcases hC4 i₁ hi₁ i₂ hi₂ hi j₁ hj₁ j₂ hj₂ hj with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))

/-- **(E2), the deficit form.** If `H` (`C₄`-free) has minimum degree `δ` and a closed part of
`H - D` is isomorphic to a member, then the member (in the right orientation) fails the deficit
test `DefCheck _ δ |DR| |DC|`. -/
theorem not_defCheck_of_memberPart {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}
    {DR Rz : Finset ι} {DC Cz : Finset κ} (hDR : DR ⊆ R) (hDC : DC ⊆ C)
    (hC4 : ∀ i₁ ∈ R, ∀ i₂ ∈ R, i₁ ≠ i₂ → ∀ j₁ ∈ C, ∀ j₂ ∈ C, j₁ ≠ j₂ →
      A i₁ j₁ = 0 ∨ A i₁ j₂ = 0 ∨ A i₂ j₁ = 0 ∨ A i₂ j₂ = 0)
    {δ : ℕ} (hδR : ∀ i ∈ R, δ ≤ rdeg A C i) (hδC : ∀ j ∈ C, δ ≤ cdeg A R j)
    (hpart : ClosedPart A (R \ DR) Rz (C \ DC) Cz) {n : ℕ} (eR : Fin n ≃ Rz)
    (eC : Fin n ≃ Cz) (X : Matrix (Fin n) (Fin n) ℕ) (hX : ∀ i j, A (eR i) (eC j) = X i j)
    (h01 : IsZeroOne X) : ¬ DefCheck X δ DR.card DC.card := by
  have h1 := rowDef_le hDC hC4 hpart eR eC X hX h01 hδR
  have h2 := colDef_le hDR hC4 hpart eR eC X hX h01 hδC
  unfold DefCheck
  exact fun h => h.elim (fun h' => absurd h1 (not_le.mpr h')) (fun h' => absurd h2 (not_le.mpr h'))

end Parts

/-! ### (E2) for the 𝒞₂ rules -/

section E2

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- **(E2) for vertex expansion** (rules Q4, Q5, 5-regular, level 1 of the depth-3 certificate).
If `H` (`C₄`-free) has minimum degree `≥ 3`, no closed part of a child `H - v - w` is isomorphic
to a member of `E`. -/
theorem e2_vertex {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}
    (hC4 : ∀ i₁ ∈ R, ∀ i₂ ∈ R, i₁ ≠ i₂ → ∀ j₁ ∈ C, ∀ j₂ ∈ C, j₁ ≠ j₂ →
      A i₁ j₁ = 0 ∨ A i₁ j₂ = 0 ∨ A i₂ j₁ = 0 ∨ A i₂ j₂ = 0)
    (hdR : ∀ i ∈ R, 3 ≤ rdeg A C i) (hdC : ∀ j ∈ C, 3 ≤ cdeg A R j) {v : ι} {w : κ}
    (hv : v ∈ R) (hw : w ∈ C) {Rz : Finset ι} {Cz : Finset κ}
    (hpart : ClosedPart A (R.erase v) Rz (C.erase w) Cz) : ¬ IsMemberPart A Rz Cz := by
  intro hm
  obtain ⟨n, eR, eC, G, hG, hX⟩ := hm.exists_eq
  have hpart' : ClosedPart A (R \ {v}) Rz (C \ {w}) Cz := by
    rw [← erase_eq, ← erase_eq]; exact hpart
  have hsub1 : ({v} : Finset ι) ⊆ R := singleton_subset_iff.mpr hv
  have hsub2 : ({w} : Finset κ) ⊆ C := singleton_subset_iff.mpr hw
  obtain ⟨d1, d2⟩ := e2Data_members n G hG
  rcases hX with hX | hX
  · exact not_defCheck_of_memberPart hsub1 hsub2 hC4 hdR hdC hpart' eR eC G hX
      (members_zeroOne n G hG) (by rw [card_singleton, card_singleton]; exact d1.1)
  · exact not_defCheck_of_memberPart hsub1 hsub2 hC4 hdR hdC hpart' eR eC Gᵀ hX
      (fun i j => members_zeroOne n G hG j i) (by rw [card_singleton, card_singleton]; exact d2.1)

/-- **The 𝒞₂ vertex-expansion frames are empty.** If `H` (`C₄`-free) has minimum degree `≥ 3`,
no child `H - v - w` is isomorphic to a member of `E`. -/
theorem c2_child_not_member {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}
    (hC4 : ∀ i₁ ∈ R, ∀ i₂ ∈ R, i₁ ≠ i₂ → ∀ j₁ ∈ C, ∀ j₂ ∈ C, j₁ ≠ j₂ →
      A i₁ j₁ = 0 ∨ A i₁ j₂ = 0 ∨ A i₂ j₁ = 0 ∨ A i₂ j₂ = 0)
    (hdR : ∀ i ∈ R, 3 ≤ rdeg A C i) (hdC : ∀ j ∈ C, 3 ≤ cdeg A R j) {v : ι} {w : κ}
    (hv : v ∈ R) (hw : w ∈ C) : ¬ IsMemberPart A (R.erase v) (C.erase w) :=
  e2_vertex hC4 hdR hdC hv hw (ClosedPart.self A _ _)

/-- **(E2) for edge averaging** (rule Q3). If every row of `H - uw` still has degree `≥ 3` (for
instance: `H` has minimum degree `≥ 3` and `deg u ≥ 4`), no closed part of `H - uw` is isomorphic
to a member of `E`: every member has a row of degree `≤ 2`. -/
theorem e2_edge {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}
    (hdR : ∀ i ∈ R, 3 ≤ rdeg A C i) {Rz : Finset ι} {Cz : Finset κ}
    (hpart : ClosedPart A R Rz C Cz) : ¬ IsMemberPart A Rz Cz := by
  intro hm
  obtain ⟨n, eR, eC, G, hG, hX⟩ := hm.exists_eq
  have hpart' : ClosedPart A (R \ ∅) Rz (C \ ∅) Cz := by simpa using hpart
  obtain ⟨d1, d2⟩ := e2Data_members n G hG
  have key : ∀ X : Matrix (Fin n) (Fin n) ℕ, (∀ i j, A (eR i) (eC j) = X i j) → IsZeroOne X →
      rowDef X 3 = 0 := by
    intro X hX h01
    unfold rowDef
    refine sum_eq_zero fun i _ => ?_
    have := deficit_row (DC := ∅) hpart' eR eC X hX h01 hdR i
    simp only [filter_empty, card_empty] at this
    omega
  rcases hX with hX | hX
  · have h1 := key G hX (members_zeroOne n G hG); have h2 := d1.2.1; omega
  · have h1 := key Gᵀ hX (fun i j => members_zeroOne n G hG j i); have h2 := d2.2.1; omega

/-- The rows of `H - uw` keep degree `≥ 3` when `H` has minimum row degree `≥ 3` and
`deg u ≥ 4`. -/
theorem rdeg_delEdge_ge {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {u : ι} {w : κ}
    (hdR : ∀ i ∈ R, 3 ≤ rdeg A C i) (hu : 4 ≤ rdeg A C u) :
    ∀ i ∈ R, 3 ≤ rdeg (delEdge A u w) C i := by
  intro i hi
  have hsub : (C.filter fun j => A i j ≠ 0).erase w ⊆ C.filter fun j => delEdge A u w i j ≠ 0 := by
    intro j hj
    obtain ⟨hjw, hj'⟩ := mem_erase.mp hj
    obtain ⟨hjC, hA⟩ := mem_filter.mp hj'
    refine mem_filter.mpr ⟨hjC, ?_⟩
    simp only [delEdge]
    rw [if_neg (fun h => hjw h.2)]; exact hA
  have h1 := card_le_card hsub
  have h2 := pred_card_le_card_erase (s := C.filter fun j => A i j ≠ 0) (a := w)
  by_cases hiu : i = u
  · subst hiu; unfold rdeg at hu ⊢; omega
  · have hsub' : C.filter (fun j => A i j ≠ 0) ⊆ C.filter fun j => delEdge A u w i j ≠ 0 := by
      intro j hj
      obtain ⟨hjC, hA⟩ := mem_filter.mp hj
      refine mem_filter.mpr ⟨hjC, ?_⟩
      simp only [delEdge]
      rw [if_neg (fun h => hiu h.1)]; exact hA
    have := hdR i hi
    unfold rdeg at this ⊢
    exact this.trans (card_le_card hsub')

/-- **The edge-averaging frames are empty** (rule Q3). If `H` has minimum row degree `≥ 3` and
`deg u ≥ 4`, then `H - uw` is not isomorphic to a member, and neither is any closed part of it. -/
theorem edge_child_not_member {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {u : ι} {w : κ}
    (hdR : ∀ i ∈ R, 3 ≤ rdeg A C i) (hu : 4 ≤ rdeg A C u) {Rz : Finset ι} {Cz : Finset κ}
    (hpart : ClosedPart (delEdge A u w) R Rz C Cz) : ¬ IsMemberPart (delEdge A u w) Rz Cz :=
  e2_edge (rdeg_delEdge_ge hdR hu) hpart

/-- **(E2) for the 4-regular depth-3 certificate.** If `H` (`C₄`-free) has minimum degree `≥ 4`
and `D` (rows `DR`, columns `DC`) has at most six vertices and an edge inside, then no closed
part of `H - D` is isomorphic to a member of `E`. -/
theorem e2_four {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}
    (hC4 : ∀ i₁ ∈ R, ∀ i₂ ∈ R, i₁ ≠ i₂ → ∀ j₁ ∈ C, ∀ j₂ ∈ C, j₁ ≠ j₂ →
      A i₁ j₁ = 0 ∨ A i₁ j₂ = 0 ∨ A i₂ j₁ = 0 ∨ A i₂ j₂ = 0)
    (hdR : ∀ i ∈ R, 4 ≤ rdeg A C i) (hdC : ∀ j ∈ C, 4 ≤ cdeg A R j) {DR : Finset ι}
    {DC : Finset κ} (hDR : DR ⊆ R) (hDC : DC ⊆ C) (hD : DR.card + DC.card ≤ 6)
    (hedge : ∃ r ∈ DR, ∃ c ∈ DC, A r c ≠ 0) {Rz : Finset ι} {Cz : Finset κ}
    (hpart : ClosedPart A (R \ DR) Rz (C \ DC) Cz) : ¬ IsMemberPart A Rz Cz := by
  intro hm
  obtain ⟨n, eR, eC, G, hG, hX⟩ := hm.exists_eq
  obtain ⟨d1, d2⟩ := e2Data_members n G hG
  by_cases hn : n = 1
  · -- `K₂`: both deficits are 3, so all of `D` is adjacent to it, and the edge inside `D`
    -- closes a `C₄`
    subst hn
    have hG' : G = E01 := by simpa [membersOfSize] using hG
    subst hG'
    have hE : ∀ i j : Fin 1, E01 i j = 1 := by decide
    have hEt : ∀ i j : Fin 1, E01ᵀ i j = 1 := by decide
    have hX' : ∀ i j, A (eR i) (eC j) = E01 i j := by
      rcases hX with hX | hX
      · exact hX
      · intro i j; rw [hX, hEt, hE]
    have h01 : IsZeroOne E01 := E01_facts.zeroOne
    have hrow := deficit_row hpart eR eC E01 hX' h01 hdR 0
    have hcol := deficit_row (A := fun j i => A i j) hpart.transpose eC eR E01ᵀ
      (fun j i => by rw [transpose_apply]; exact hX' i j) (fun j i => h01 i j) hdC 0
    have hr1 : rowDeg E01 0 = 1 := by decide
    have hc1 : rowDeg E01ᵀ 0 = 1 := by decide
    rw [hr1] at hrow; rw [hc1] at hcol
    have hfR := card_le_card (filter_subset (fun d => A (eR 0) d ≠ 0) DC)
    have hfC := card_le_card (filter_subset (fun d => A d (eC 0) ≠ 0) DR)
    have eqR : (DC.filter fun d => A (eR 0) d ≠ 0).card = DC.card := by omega
    have eqC : (DR.filter fun d => A d (eC 0) ≠ 0).card = DR.card := by omega
    obtain ⟨r, hr, c, hc, hrc⟩ := hedge
    have h1 := filter_card_eq eqR c hc
    have h2 := filter_card_eq eqC r hr
    have hz : A (eR 0) (eC 0) ≠ 0 := by rw [hX', hE]; norm_num
    have hrz : r ≠ (eR 0 : ι) := fun e => (mem_sdiff.mp (hpart.subR (eR 0).2)).2 (e ▸ hr)
    have hcz : c ≠ (eC 0 : κ) := fun e => (mem_sdiff.mp (hpart.subC (eC 0).2)).2 (e ▸ hc)
    rcases hC4 r (hDR hr) _ (mem_sdiff.mp (hpart.subR (eR 0).2)).1 hrz c (hDC hc) _
      (mem_sdiff.mp (hpart.subC (eC 0).2)).1 hcz with h | h | h | h
    · exact hrc h
    · exact h2 h
    · exact h1 h
    · exact hz h
  · have hab : ∀ a, a < 7 → ∀ b, b < 7 → a + b ≤ 6 → DefCheck G 4 a b ∧ DefCheck Gᵀ 4 a b :=
      fun a ha b hb hab => ⟨d1.2.2 hn a ha b hb hab, d2.2.2 hn a ha b hb hab⟩
    have hc := hab DR.card (by omega) DC.card (by omega) hD
    rcases hX with hX | hX
    · exact not_defCheck_of_memberPart hDR hDC hC4 hdR hdC hpart eR eC G hX
        (members_zeroOne n G hG) hc.1
    · exact not_defCheck_of_memberPart hDR hDC hC4 hdR hdC hpart eR eC Gᵀ hX
        (fun i j => members_zeroOne n G hG j i) hc.2

end E2

end ABW
