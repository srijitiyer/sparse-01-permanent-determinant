import ABWStepC1

/-!
# Milestone 6: row-degree data of the members (for T1)

Only three members have `h > 1`: `K₂` (1.0590), `C₆` (1.1031) and `θ(3,3,3)` (1.0508); all others
have `h ≤ 0.9424`. `K₂` and `C₆` have no vertex of degree `≥ 3`, and `θ(3,3,3)` has exactly one in
each class and no leaf. So for a member part `Z` (rows `Rz`, columns `Cz`):

* a row of `Z`-degree `≥ 3` gives `h(Z) ≤ 1.0591`;
* two rows of `Z`-degree `≥ 3` give `h(Z) ≤ 1`;
* a row of `Z`-degree `≥ 3` and a row of `Z`-degree `≤ 1` give `h(Z) ≤ 1`.

`DegData` states these three facts for an oriented member as an integer test (`HUpper`); it is
checked for both orientations of all 15 members by **kernel** `decide` (no `native_decide`).
`memberPart_deg_bounds` transfers them to member parts.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace ABW

/-! ### The data -/

/-- The number of rows of degree `≥ 3`. -/
def nHi {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) : ℕ := (univ.filter fun i => 3 ≤ rowDeg X i).card

/-- The number of rows of degree `≤ 1`. -/
def nLo {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) : ℕ := (univ.filter fun i => rowDeg X i ≤ 1).card

/-- The row-degree data of an oriented member: a row of degree `≥ 3` gives `h ≤ 1.0591`; two such
rows, or one together with a row of degree `≤ 1`, give `h ≤ 1`. -/
def DegData {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) : Prop :=
  (1 ≤ nHi X → HUpper m (permRec m X) (defPlus X) (defMinus X) 10591 10000) ∧
  (2 ≤ nHi X → HUpper m (permRec m X) (defPlus X) (defMinus X) 1 1) ∧
  (1 ≤ nHi X → 1 ≤ nLo X → HUpper m (permRec m X) (defPlus X) (defMinus X) 1 1)

instance {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) : Decidable (DegData X) := by
  unfold DegData; infer_instance

/-! #### The checks (kernel `decide`), both orientations of all 15 members -/

theorem degData_E01 : DegData E01 := by decide +kernel
theorem degData_E01T : DegData E01ᵀ := by decide +kernel
theorem degData_E02 : DegData E02 := by decide +kernel
theorem degData_E02T : DegData E02ᵀ := by decide +kernel
theorem degData_E03 : DegData E03 := by decide +kernel
theorem degData_E03T : DegData E03ᵀ := by decide +kernel
theorem degData_E04 : DegData E04 := by decide +kernel
theorem degData_E04T : DegData E04ᵀ := by decide +kernel
theorem degData_E05 : DegData E05 := by decide +kernel
theorem degData_E05T : DegData E05ᵀ := by decide +kernel
theorem degData_E06 : DegData E06 := by decide +kernel
theorem degData_E06T : DegData E06ᵀ := by decide +kernel
theorem degData_E07 : DegData E07 := by decide +kernel
theorem degData_E07T : DegData E07ᵀ := by decide +kernel
theorem degData_E08 : DegData E08 := by decide +kernel
theorem degData_E08T : DegData E08ᵀ := by decide +kernel
theorem degData_E09 : DegData E09 := by decide +kernel
theorem degData_E09T : DegData E09ᵀ := by decide +kernel
theorem degData_E10 : DegData E10 := by decide +kernel
theorem degData_E10T : DegData E10ᵀ := by decide +kernel
theorem degData_E11 : DegData E11 := by decide +kernel
theorem degData_E11T : DegData E11ᵀ := by decide +kernel
theorem degData_E12 : DegData E12 := by decide +kernel
theorem degData_E12T : DegData E12ᵀ := by decide +kernel
theorem degData_E13 : DegData E13 := by decide +kernel
theorem degData_E13T : DegData E13ᵀ := by decide +kernel
theorem degData_E14 : DegData E14 := by decide +kernel
theorem degData_E14T : DegData E14ᵀ := by decide +kernel
theorem degData_E15 : DegData E15 := by decide +kernel
theorem degData_E15T : DegData E15ᵀ := by decide +kernel

/-- Every member, in both orientations, has its row-degree data. -/
theorem degData_members (n : ℕ) (G : Matrix (Fin n) (Fin n) ℕ) (hG : G ∈ membersOfSize n) :
    DegData G ∧ DegData Gᵀ := by
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n
    · simp [membersOfSize] at hG
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨degData_E01, degData_E01T⟩
    · simp [membersOfSize] at hG
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨degData_E02, degData_E02T⟩
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨degData_E03, degData_E03T⟩, ⟨degData_E04, degData_E04T⟩,
        ⟨degData_E05, degData_E05T⟩]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨degData_E06, degData_E06T⟩, ⟨degData_E07, degData_E07T⟩,
        ⟨degData_E08, degData_E08T⟩]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨degData_E09, degData_E09T⟩, ⟨degData_E10, degData_E10T⟩,
        ⟨degData_E11, degData_E11T⟩]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨degData_E12, degData_E12T⟩, ⟨degData_E13, degData_E13T⟩,
        ⟨degData_E14, degData_E14T⟩]
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨degData_E15, degData_E15T⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    exact absurd hG (by simp [membersOfSize])

/-! ### Transfer to member parts -/

section Transfer

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- Rows of an enumerated part with the property `P` give rows of the matrix with `Q`. -/
theorem card_filter_rows_ge {Rz : Finset ι} {n : ℕ} (eR : Fin n ≃ Rz) (P : ι → Prop)
    [DecidablePred P] (Q : Fin n → Prop) [DecidablePred Q] (hPQ : ∀ k, P (eR k) → Q k)
    {S : Finset ι} (hS : S ⊆ Rz) (hSP : ∀ z ∈ S, P z) :
    S.card ≤ (univ.filter Q).card := by
  have h1 : S ⊆ Rz.filter P := fun z hz => mem_filter.mpr ⟨hS hz, hSP z hz⟩
  have h2 : (univ.filter fun k => P (eR k)) ⊆ univ.filter Q := fun k hk =>
    mem_filter.mpr ⟨mem_univ _, hPQ k (mem_filter.mp hk).2⟩
  calc S.card ≤ (Rz.filter P).card := card_le_card h1
    _ = (univ.filter fun k => P (eR k)).card := (card_filter_equiv eR P).symm
    _ ≤ (univ.filter Q).card := card_le_card h2

/-- **The row-degree bounds of a member part.** For a member part `(Rz, Cz)` of a 0-1 graph:
a row with at least three neighbours in `Cz` gives `bComp ≤ 1.0591`; two such rows, or one such
row together with a row with at most one neighbour in `Cz`, give `bComp ≤ 1`. -/
theorem memberPart_deg_bounds (h01 : ZeroOneOn A R C) {Rz : Finset ι} {Cz : Finset κ}
    (hRz : Rz ⊆ R) (hCz : Cz ⊆ C) (hm : IsMemberPart A Rz Cz) :
    ((∃ z ∈ Rz, 3 ≤ (Cz.filter fun j => A z j ≠ 0).card) → bComp A Rz Cz ≤ 1.0591) ∧
    ((∃ z₁ ∈ Rz, ∃ z₂ ∈ Rz, z₁ ≠ z₂ ∧ 3 ≤ (Cz.filter fun j => A z₁ j ≠ 0).card ∧
        3 ≤ (Cz.filter fun j => A z₂ j ≠ 0).card) → bComp A Rz Cz ≤ 1) ∧
    ((∃ z ∈ Rz, 3 ≤ (Cz.filter fun j => A z j ≠ 0).card) →
      (∃ z ∈ Rz, (Cz.filter fun j => A z j ≠ 0).card ≤ 1) → bComp A Rz Cz ≤ 1) := by
  obtain ⟨n, eR, eC, G, hG, hX⟩ := hm.exists_eq
  have h01' : ZeroOneOn A Rz Cz := h01.mono hRz hCz
  -- the part is the matrix `X` (the member or its transpose)
  have key : ∀ X : Matrix (Fin n) (Fin n) ℕ, (∀ i j, A (eR i) (eC j) = X i j) → DegData X →
      IsZeroOne X → hRatio X = hRatio G →
      ((∃ z ∈ Rz, 3 ≤ (Cz.filter fun j => A z j ≠ 0).card) → bComp A Rz Cz ≤ 1.0591) ∧
      ((∃ z₁ ∈ Rz, ∃ z₂ ∈ Rz, z₁ ≠ z₂ ∧ 3 ≤ (Cz.filter fun j => A z₁ j ≠ 0).card ∧
          3 ≤ (Cz.filter fun j => A z₂ j ≠ 0).card) → bComp A Rz Cz ≤ 1) ∧
      ((∃ z ∈ Rz, 3 ≤ (Cz.filter fun j => A z j ≠ 0).card) →
        (∃ z ∈ Rz, (Cz.filter fun j => A z j ≠ 0).card ≤ 1) → bComp A Rz Cz ≤ 1) := by
    intro X hX d hX01 _
    have hmat : (Matrix.of fun k l => A (eR k) (eC l)) = X := by
      ext k l; exact hX k l
    have hb : bComp A Rz Cz = hRatio X := by
      rw [bComp_of_member hm, bComp_member_eq eR eC h01', hmat]
    have hdeg : ∀ k, rowDeg X k = (Cz.filter fun j => A (eR k) j ≠ 0).card :=
      rowDeg_eq_card eR eC X hX hX01
    have hU : ∀ a b : ℕ, 0 < b → HUpper n (permRec n X) (defPlus X) (defMinus X) a b →
        bComp A Rz Cz ≤ a / b := by
      intro a b hb0 hU
      rw [permRec_eq_permanent, ← hRatio_le_iff_hUpper X a b hb0] at hU
      rw [hb]; exact hU
    have hi : ∀ z ∈ Rz, 3 ≤ (Cz.filter fun j => A z j ≠ 0).card → 1 ≤ nHi X := by
      intro z hz h3
      refine (card_filter_rows_ge eR (fun z => 3 ≤ (Cz.filter fun j => A z j ≠ 0).card)
        (fun k => 3 ≤ rowDeg X k) (fun k hk => by show 3 ≤ rowDeg X k; rw [hdeg]; exact hk)
        (S := {z}) (by simpa using hz) (by simpa using h3)).trans_eq' (card_singleton z).symm
    have hl : ∀ z ∈ Rz, (Cz.filter fun j => A z j ≠ 0).card ≤ 1 → 1 ≤ nLo X := by
      intro z hz h1
      refine (card_filter_rows_ge eR (fun z => (Cz.filter fun j => A z j ≠ 0).card ≤ 1)
        (fun k => rowDeg X k ≤ 1) (fun k hk => by show rowDeg X k ≤ 1; rw [hdeg]; exact hk)
        (S := {z}) (by simpa using hz) (by simpa using h1)).trans_eq' (card_singleton z).symm
    refine ⟨fun ⟨z, hz, h3⟩ => ?_, fun ⟨z₁, hz₁, z₂, hz₂, hne, h₁, h₂⟩ => ?_,
      fun ⟨z, hz, h3⟩ ⟨z', hz', h1⟩ => ?_⟩
    · have := hU 10591 10000 (by norm_num) (d.1 (hi z hz h3))
      calc bComp A Rz Cz ≤ ((10591 : ℕ) : ℝ) / ((10000 : ℕ) : ℝ) := this
        _ = 1.0591 := by norm_num
    · have h2 : 2 ≤ nHi X := by
        have := card_filter_rows_ge eR (fun z => 3 ≤ (Cz.filter fun j => A z j ≠ 0).card)
          (fun k => 3 ≤ rowDeg X k) (fun k hk => by show 3 ≤ rowDeg X k; rw [hdeg]; exact hk)
          (S := {z₁, z₂}) (by
            intro z hz; rcases mem_insert.mp hz with rfl | hz
            · exact hz₁
            · rw [mem_singleton.mp hz]; exact hz₂)
          (by
            intro z hz; rcases mem_insert.mp hz with rfl | hz
            · exact h₁
            · rw [mem_singleton.mp hz]; exact h₂)
        rw [card_pair hne] at this
        exact this
      have := hU 1 1 one_pos (d.2.1 h2)
      simpa using this
    · have := hU 1 1 one_pos (d.2.2 (hi z hz h3) (hl z' hz' h1))
      simpa using this
  have dd := degData_members n G hG
  rcases hX with hX | hX
  · exact key G hX dd.1 (members_zeroOne n G hG) rfl
  · exact key Gᵀ hX dd.2 (fun i j => members_zeroOne n G hG j i) (hRatio_transpose G)

end Transfer

end ABW
