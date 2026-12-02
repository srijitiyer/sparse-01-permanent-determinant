import ABWDetRulesExc
import ABWDetSpectral

/-!
# Milestone 8, first part: the 𝒞₂ step for `|det|`, and the reduction to class 𝒞₁

**(E2) without `C₄`-freeness.** In the permanent proof, (E2) — no child of a 𝒞₂ rule has a
member component — came from `C₄`-freeness (`e2_vertex`, `e2_four`, through `maxApart`). For
`|det|` it holds for each Q-rule *as it is applied*, by counting deficits (`deficit_row`):

* **Q3** (`Δ ≥ 6`, the child `H - uw`): every row of the child has degree `≥ 3`
  (`rdeg_delEdge_ge`), but every member has a row of degree `≤ 2` (`e2D_rows`).
* **Q4** (expansion at a row `v` of degree 3, the child `H - v - w`): a member component has no
  column of degree `≤ 1`, and each of its columns of degree 2 is adjacent to `v`, the only
  deleted row. Every member has a column of degree `≤ 1` or three columns of degree 2, so
  `deg v ≥ 4` (`e2D_vertex3`).
* **Q5, 5-regular** (minimum degree `≥ 4`, the child `H - v - w`): every vertex of a component
  has at most one deleted neighbour, so the component has minimum degree `≥ 3`; no member does
  (`e2D_four`).

The member data (F1) is `C2Deg`, checked for both orientations of the 15 permanent members and
`E16` by **kernel** `decide` (`c2Deg_membersDet`).

**The 𝒞₂ step** (`c2StepD`): the permanent's dispatch (`c2NoBridgeStep_of_reg`) with these
lemmas, and the spectral lemma (`IHBoundD_one_of_reg`) for cubic and 4-regular graphs. It needs
no 4-cycle rule, no Rule V, no closure, and no bridge rule.

**The reduction** (`connStepD_of_c1`, `theoremDet_of_c1Step`, `brConjecture_of_c1Step`): the
determinant theorem holds once the step holds for connected graphs **with a 4-cycle and a vertex
of degree `≤ 2`** that are neither member parts of `E_det` nor former members and contain **no
containment** `N(x) ⊆ N(y)`, `|N(x)| ≥ 2` (rule R⊆ is applied first).
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace ABW

/-! ### (F1): the degree data of the members -/

/-- **(F1)** for an oriented member `X`: a row of degree `≤ 2`; and a column of degree `≤ 1` or
at least three columns of degree 2. -/
def C2Deg {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) : Prop :=
  (∃ i, rowDeg X i ≤ 2) ∧
    ((∃ j, colDeg X j ≤ 1) ∨ 3 ≤ (univ.filter fun j => colDeg X j = 2).card)

instance {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) : Decidable (C2Deg X) := by
  unfold C2Deg; infer_instance

/-! #### The checks (kernel `decide`), both orientations of the 15 permanent members and `E16` -/

theorem c2Deg_E01 : C2Deg E01 := by decide +kernel
theorem c2Deg_E01T : C2Deg E01ᵀ := by decide +kernel
theorem c2Deg_E02 : C2Deg E02 := by decide +kernel
theorem c2Deg_E02T : C2Deg E02ᵀ := by decide +kernel
theorem c2Deg_E03 : C2Deg E03 := by decide +kernel
theorem c2Deg_E03T : C2Deg E03ᵀ := by decide +kernel
theorem c2Deg_E04 : C2Deg E04 := by decide +kernel
theorem c2Deg_E04T : C2Deg E04ᵀ := by decide +kernel
theorem c2Deg_E05 : C2Deg E05 := by decide +kernel
theorem c2Deg_E05T : C2Deg E05ᵀ := by decide +kernel
theorem c2Deg_E06 : C2Deg E06 := by decide +kernel
theorem c2Deg_E06T : C2Deg E06ᵀ := by decide +kernel
theorem c2Deg_E07 : C2Deg E07 := by decide +kernel
theorem c2Deg_E07T : C2Deg E07ᵀ := by decide +kernel
theorem c2Deg_E08 : C2Deg E08 := by decide +kernel
theorem c2Deg_E08T : C2Deg E08ᵀ := by decide +kernel
theorem c2Deg_E09 : C2Deg E09 := by decide +kernel
theorem c2Deg_E09T : C2Deg E09ᵀ := by decide +kernel
theorem c2Deg_E10 : C2Deg E10 := by decide +kernel
theorem c2Deg_E10T : C2Deg E10ᵀ := by decide +kernel
theorem c2Deg_E11 : C2Deg E11 := by decide +kernel
theorem c2Deg_E11T : C2Deg E11ᵀ := by decide +kernel
theorem c2Deg_E12 : C2Deg E12 := by decide +kernel
theorem c2Deg_E12T : C2Deg E12ᵀ := by decide +kernel
theorem c2Deg_E13 : C2Deg E13 := by decide +kernel
theorem c2Deg_E13T : C2Deg E13ᵀ := by decide +kernel
theorem c2Deg_E14 : C2Deg E14 := by decide +kernel
theorem c2Deg_E14T : C2Deg E14ᵀ := by decide +kernel
theorem c2Deg_E15 : C2Deg E15 := by decide +kernel
theorem c2Deg_E15T : C2Deg E15ᵀ := by decide +kernel
theorem c2Deg_E16 : C2Deg E16 := by decide +kernel
theorem c2Deg_E16T : C2Deg E16ᵀ := by decide +kernel

/-- (F1) for every member of the permanent's `E`, in both orientations. -/
theorem c2Deg_members (n : ℕ) (G : Matrix (Fin n) (Fin n) ℕ) (hG : G ∈ membersOfSize n) :
    C2Deg G ∧ C2Deg Gᵀ := by
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n
    · simp [membersOfSize] at hG
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨c2Deg_E01, c2Deg_E01T⟩
    · simp [membersOfSize] at hG
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨c2Deg_E02, c2Deg_E02T⟩
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨c2Deg_E03, c2Deg_E03T⟩, ⟨c2Deg_E04, c2Deg_E04T⟩, ⟨c2Deg_E05, c2Deg_E05T⟩]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨c2Deg_E06, c2Deg_E06T⟩, ⟨c2Deg_E07, c2Deg_E07T⟩, ⟨c2Deg_E08, c2Deg_E08T⟩]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨c2Deg_E09, c2Deg_E09T⟩, ⟨c2Deg_E10, c2Deg_E10T⟩, ⟨c2Deg_E11, c2Deg_E11T⟩]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨c2Deg_E12, c2Deg_E12T⟩, ⟨c2Deg_E13, c2Deg_E13T⟩, ⟨c2Deg_E14, c2Deg_E14T⟩]
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨c2Deg_E15, c2Deg_E15T⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    exact absurd hG (by simp [membersOfSize])

/-- **(F1) for `E_det`**, in both orientations. -/
theorem c2Deg_membersDet : ∀ n (G : Matrix (Fin n) (Fin n) ℕ), G ∈ membersDetOfSize n →
    C2Deg G ∧ C2Deg Gᵀ :=
  membersDet_rec c2Deg_members ⟨c2Deg_E16, c2Deg_E16T⟩

/-! ### Member parts of `E_det`, re-enumerated -/

section Parts

variable {ι κ : Type*}

/-- A part isomorphic to a member of `E_det` is, after re-enumeration, equal to the member or to
its transpose (as `IsMemberPart.exists_eq`). -/
theorem IsMemberPartD.exists_eq {A : ι → κ → ℕ} {Rz : Finset ι} {Cz : Finset κ}
    (h : IsMemberPartD A Rz Cz) : ∃ (n : ℕ) (eR : Fin n ≃ Rz) (eC : Fin n ≃ Cz),
      ∃ G ∈ membersDetOfSize n, (∀ i j, A (eR i) (eC j) = G i j) ∨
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

end Parts

/-! ### (E2) for the 𝒞₂ rules, without `C₄`-freeness -/

section E2

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- **(E2) for rule Q3.** If every row of `H` has degree `≥ 3`, no closed part of `H` is a
member part of `E_det`: every member has a row of degree `≤ 2`. -/
theorem e2D_rows (hdR : ∀ i ∈ R, 3 ≤ rdeg A C i) {Rz : Finset ι} {Cz : Finset κ}
    (hpart : ClosedPart A R Rz C Cz) : ¬ IsMemberPartD A Rz Cz := by
  intro hm
  obtain ⟨n, eR, eC, G, hG, hX⟩ := hm.exists_eq
  have hpart' : ClosedPart A (R \ ∅) Rz (C \ ∅) Cz := by simpa using hpart
  obtain ⟨d1, d2⟩ := c2Deg_membersDet n G hG
  have key : ∀ X : Matrix (Fin n) (Fin n) ℕ, (∀ i j, A (eR i) (eC j) = X i j) → IsZeroOne X →
      C2Deg X → False := by
    intro X hX hX01 hd
    obtain ⟨i, hi⟩ := hd.1
    have := deficit_row (DC := ∅) hpart' eR eC X hX hX01 hdR i
    simp only [filter_empty, card_empty] at this
    omega
  rcases hX with hX | hX
  · exact key G hX (membersDet_isZeroOne n G hG) d1
  · exact key Gᵀ hX (fun i j => membersDet_isZeroOne n G hG j i) d2

/-- **(E2) for rule Q4.** If every column of `H` has degree `≥ 3`, `v` is a row of degree 3 and
`w` a neighbour of `v`, then no closed part of `H - v - w` is a member part of `E_det`: its
columns of degree `≤ 2` all need `v`, and a member has three of them (or one of degree `≤ 1`). -/
theorem e2D_vertex3 (hdC : ∀ j ∈ C, 3 ≤ cdeg A R j) {v : ι} {w : κ} (hw : w ∈ C)
    (hvw : A v w ≠ 0) (hv3 : rdeg A C v = 3) {Rz : Finset ι} {Cz : Finset κ}
    (hpart : ClosedPart A (R.erase v) Rz (C.erase w) Cz) : ¬ IsMemberPartD A Rz Cz := by
  intro hm
  obtain ⟨n, eR, eC, G, hG, hX⟩ := hm.exists_eq
  have hpart' : ClosedPart A (R \ {v}) Rz (C \ {w}) Cz := by
    rw [← erase_eq, ← erase_eq]; exact hpart
  obtain ⟨d1, d2⟩ := c2Deg_membersDet n G hG
  have key : ∀ X : Matrix (Fin n) (Fin n) ℕ, (∀ i j, A (eR i) (eC j) = X i j) → IsZeroOne X →
      C2Deg X → False := by
    intro X hX hX01 hd
    -- the deficit of each column: `3 - colDeg X j ≤ #{v ∼ eC j}`
    have hdef : ∀ j, 3 - colDeg X j ≤ (({v} : Finset ι).filter fun d => A d (eC j) ≠ 0).card := by
      intro j
      have h := deficit_row (A := fun j i => A i j) hpart'.transpose eC eR Xᵀ
        (fun j i => by rw [transpose_apply]; exact hX i j) (fun j i => hX01 i j) hdC j
      have hcd : rowDeg Xᵀ j = colDeg X j := rfl
      rw [hcd] at h
      exact h
    have hle1 : ∀ j, (({v} : Finset ι).filter fun d => A d (eC j) ≠ 0).card ≤ 1 := fun j =>
      (card_filter_le _ _).trans (card_singleton v).le
    rcases hd.2 with ⟨j, hj⟩ | h3
    · have := hdef j; have := hle1 j; omega
    · -- three columns of degree 2, all adjacent to `v`, besides `w`
      have hadj : ∀ j, colDeg X j = 2 → A v (eC j) ≠ 0 := by
        intro j hj
        have h1 := hdef j
        rw [hj] at h1
        obtain ⟨d, hd'⟩ := card_pos.mp (by omega : 0 < (({v} : Finset ι).filter
          fun d => A d (eC j) ≠ 0).card)
        obtain ⟨hdv, hA⟩ := mem_filter.mp hd'
        rw [mem_singleton.mp hdv] at hA
        exact hA
      let f : Fin n ↪ κ := ⟨fun j => (eC j : κ), fun a b h => eC.injective (Subtype.ext h)⟩
      have hsub : (univ.filter fun j => colDeg X j = 2).map f ⊆
          (C.filter fun c => A v c ≠ 0).erase w := by
        intro c hc
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hc
        have hjC := mem_sdiff.mp (hpart'.subC (eC j).2)
        refine mem_erase.mpr ⟨fun e => hjC.2 (mem_singleton.mpr e), mem_filter.mpr
          ⟨hjC.1, hadj j (mem_filter.mp hj).2⟩⟩
      have hc := card_le_card hsub
      rw [card_map, card_erase_of_mem (mem_filter.mpr ⟨hw, hvw⟩)] at hc
      have : (C.filter fun c => A v c ≠ 0).card = 3 := hv3
      omega
  rcases hX with hX | hX
  · exact key G hX (membersDet_isZeroOne n G hG) d1
  · exact key Gᵀ hX (fun i j => membersDet_isZeroOne n G hG j i) d2

/-- **(E2) for rule Q5 and the 5-regular case.** If every row of `H` has degree `≥ 4`, no closed
part of `H - v - w` is a member part of `E_det`: each of its rows has at most one deleted
neighbour, so degree `≥ 3`, and every member has a row of degree `≤ 2`. -/
theorem e2D_four (hdR : ∀ i ∈ R, 4 ≤ rdeg A C i) {v : ι} {w : κ} {Rz : Finset ι}
    {Cz : Finset κ} (hpart : ClosedPart A (R.erase v) Rz (C.erase w) Cz) :
    ¬ IsMemberPartD A Rz Cz := by
  intro hm
  obtain ⟨n, eR, eC, G, hG, hX⟩ := hm.exists_eq
  have hpart' : ClosedPart A (R \ {v}) Rz (C \ {w}) Cz := by
    rw [← erase_eq, ← erase_eq]; exact hpart
  obtain ⟨d1, d2⟩ := c2Deg_membersDet n G hG
  have key : ∀ X : Matrix (Fin n) (Fin n) ℕ, (∀ i j, A (eR i) (eC j) = X i j) → IsZeroOne X →
      C2Deg X → False := by
    intro X hX hX01 hd
    obtain ⟨i, hi⟩ := hd.1
    have h1 := deficit_row hpart' eR eC X hX hX01 hdR i
    have h2 : (({w} : Finset κ).filter fun d => A (eR i) d ≠ 0).card ≤ 1 :=
      (card_filter_le _ _).trans (card_singleton w).le
    omega
  rcases hX with hX | hX
  · exact key G hX (membersDet_isZeroOne n G hG) d1
  · exact key Gᵀ hX (fun i j => membersDet_isZeroOne n G hG j i) d2

end E2

namespace Det

/-! ### The 𝒞₂ rules in the induction -/

section Steps

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- **Rule Q3 for `|det|` in the induction** (edge averaging at a row `u` of degree `≥ 6`). -/
theorem step_q3_row (h01 : ZeroOneOn A R C) (IH : IHBelowD ι κ (gsize A R C))
    (hdR : ∀ i ∈ R, 3 ≤ rdeg A C i) {u : ι} (hu : u ∈ R) (hd : 6 ≤ rdeg A C u) :
    IHBoundD A R C 1 := by
  refine (edge_rule_row A R C u hu hd (fun w => bPrimeD (delEdge A u w) R C) ?_ ?_).mono
    (by norm_num)
  · intro w hw
    obtain ⟨hwC, hA⟩ := mem_filter.mp hw
    exact IH.delEdge h01 hu hwC hA
  · intro w hw
    obtain ⟨hwC, hA⟩ := mem_filter.mp hw
    refine bPrimeD_le_cb_of_noMember (fun Y hY => e2D_rows (rdeg_delEdge_ge hdR (by omega))
      (closedPart_of_mem_comps hY)) _ ?_
    rintro ⟨d, hd', hd3⟩
    simp only [List.mem_singleton] at hd'
    subst hd'
    refine Or.inr ⟨w, hwC, ?_⟩
    rw [cdeg_delEdge_self hu hA]; omega

/-- **Rule Q4 for `|det|` in the induction**: expansion at a row `v` of degree 3 with a
neighbour of degree `≥ 4`, all column degrees `≤ 5`, minimum degree `≥ 3`. -/
theorem step_q4_row (h01 : ZeroOneOn A R C) (IH : IHBelowD ι κ (gsize A R C))
    (hdC : ∀ j ∈ C, 3 ≤ cdeg A R j) (hmaxC : ∀ j ∈ C, cdeg A R j ≤ 5) {v : ι} (hv : v ∈ R)
    (hv3 : rdeg A C v = 3) {w : κ} (hw : w ∈ C) (hvw : A v w ≠ 0) (hw4 : 4 ≤ cdeg A R w) :
    IHBoundD A R C 1 := by
  obtain ⟨x, y, z, hN, hxy, hxz, hyz, hyx, hzy⟩ :=
    exists_sorted3 (N := C.filter fun w => A v w ≠ 0) hv3 (cdeg A R)
  have hmemN : ∀ c, c ∈ C.filter (fun w => A v w ≠ 0) ↔ c = x ∨ c = y ∨ c = z := by
    intro c; rw [hN]; simp
  have hxN := (hmemN x).mpr (Or.inl rfl)
  have hyN := (hmemN y).mpr (Or.inr (Or.inl rfl))
  have hzN := (hmemN z).mpr (Or.inr (Or.inr rfl))
  have hwN : w ∈ C.filter (fun w => A v w ≠ 0) := mem_filter.mpr ⟨hw, hvw⟩
  have hx4 : 4 ≤ cdeg A R x := by
    rcases (hmemN w).mp hwN with rfl | rfl | rfl <;> omega
  have hx5 := hmaxC x (mem_filter.mp hxN).1
  have hz3 := hdC z (mem_filter.mp hzN).1
  have h1 : ∀ w ∈ C, A v w ≠ 0 → A v w = 1 := fun w hw hA => by
    have := h01 v hv w hw; omega
  have hXR : R.erase v ⊆ R := erase_subset _ _
  have hIH : ∀ w ∈ C.filter (fun w => A v w ≠ 0),
      IHBoundD A (R.erase v) (C.erase w) (bPrimeD A (R.erase v) (C.erase w)) := fun w _ =>
    IH.child h01 hXR (erase_subset _ _) (Or.inl (erase_ssubset hv).ne)
  have hnm : ∀ w ∈ C.filter (fun w => A v w ≠ 0), ∀ Y ∈ comps A (R.erase v) (C.erase w),
      ¬ IsMemberPartD A Y.1 Y.2 := fun w hw Y hY =>
    e2D_vertex3 hdC (mem_filter.mp hw).1 (mem_filter.mp hw).2 hv3 (closedPart_of_mem_comps hY)
  -- a listed degree `≤ 3` gives a vertex of degree `≤ 2` in the child
  have hlowB : ∀ a ∈ C.filter (fun w => A v w ≠ 0), ∀ b c : κ,
      b ∈ C.filter (fun w => A v w ≠ 0) → c ∈ C.filter (fun w => A v w ≠ 0) → b ≠ a → c ≠ a →
      bPrimeD A (R.erase v) (C.erase a) ≤
        1 * cb ([cdeg A R b, cdeg A R c] ++ nbrDeg A R C v a) := by
    intro a ha b c hb hc hba hca
    rw [one_mul]
    refine bPrimeD_le_cb_of_noMember (hnm a ha) _ ?_
    rintro ⟨d, hd, hd3⟩
    simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hd
    rcases hd with (rfl | rfl) | hd
    · refine Or.inr ⟨b, mem_erase.mpr ⟨hba, (mem_filter.mp hb).1⟩, ?_⟩
      rw [cdeg_erase A hv, if_pos (mem_filter.mp hb).2]; omega
    · refine Or.inr ⟨c, mem_erase.mpr ⟨hca, (mem_filter.mp hc).1⟩, ?_⟩
      rw [cdeg_erase A hv, if_pos (mem_filter.mp hc).2]; omega
    · obtain ⟨i, hi, rfl⟩ := mem_degList.mp hd
      obtain ⟨hiR, hia⟩ := mem_filter.mp hi
      refine Or.inl ⟨i, hiR, ?_⟩
      rw [rdeg_erase_of_adj (mem_filter.mp ha).1 hia]; omega
  refine (q4_rule_row A R C v x y z hv hN hxy hxz hyz h1 ⟨hx5, hyx, hzy, hz3, hx4⟩ zero_le_one
    (fun w => bPrimeD A (R.erase v) (C.erase w)) hIH
    (hlowB x hxN y z hyN hzN hxy.symm hxz.symm)
    (hlowB y hyN x z hxN hzN hxy hyz.symm)
    (hlowB z hzN x y hxN hyN hxz hyz)).mono (by norm_num)

/-- **Rule Q5 for `|det|` in the induction**: expansion at a row `v` of degree 4 with a
neighbour of degree 5; all degrees in `{4, 5}`. -/
theorem step_q5_row (h01 : ZeroOneOn A R C) (IH : IHBelowD ι κ (gsize A R C))
    (hdR : ∀ i ∈ R, 4 ≤ rdeg A C i) (hdC : ∀ j ∈ C, 4 ≤ cdeg A R j)
    (hmaxC : ∀ j ∈ C, cdeg A R j ≤ 5) {v : ι} (hv : v ∈ R) (hv4 : rdeg A C v = 4) {w : κ}
    (hw : w ∈ C) (hvw : A v w ≠ 0) (hw5 : cdeg A R w = 5) : IHBoundD A R C 1 := by
  have h1 : ∀ w ∈ C, A v w ≠ 0 → A v w = 1 := fun w hw hA => by
    have := h01 v hv w hw; omega
  have hXR : R.erase v ⊆ R := erase_subset _ _
  refine (q5_rule A R C v hv h1 hdR hdC hv4 (fun w hw => ?_) ?_
    (fun w => bPrimeD A (R.erase v) (C.erase w)) (fun w _ => ?_) (fun w _ => ?_)).mono
    (by norm_num)
  · have := hdC w (mem_filter.mp hw).1; have := hmaxC w (mem_filter.mp hw).1; omega
  · exact card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_filter.mpr ⟨hw, hvw⟩, hw5⟩⟩
  · exact IH.child h01 hXR (erase_subset _ _) (Or.inl (erase_ssubset hv).ne)
  · exact bPrimeD_le_one_of_noMember fun Y hY => e2D_four hdR (closedPart_of_mem_comps hY)

/-- **Rule Q5, 5-regular, for `|det|` in the induction.** -/
theorem step_five_regular (h01 : ZeroOneOn A R C) (IH : IHBelowD ι κ (gsize A R C))
    (hR5 : ∀ i ∈ R, rdeg A C i = 5) (hC5 : ∀ j ∈ C, cdeg A R j = 5) {v : ι} (hv : v ∈ R) :
    IHBoundD A R C 1 := by
  have h1 : ∀ w ∈ C, A v w ≠ 0 → A v w = 1 := fun w hw hA => by
    have := h01 v hv w hw; omega
  have hXR : R.erase v ⊆ R := erase_subset _ _
  have hdR4 : ∀ i ∈ R, 4 ≤ rdeg A C i := fun i hi => by rw [hR5 i hi]; norm_num
  refine (five_regular_rule A R C v hv h1 hR5 hC5 (fun w => bPrimeD A (R.erase v) (C.erase w))
    (fun w _ => ?_) (fun w _ => ?_)).mono (by norm_num)
  · exact IH.child h01 hXR (erase_subset _ _) (Or.inl (erase_ssubset hv).ne)
  · exact bPrimeD_le_one_of_noMember fun Y hY => e2D_four hdR4 (closedPart_of_mem_comps hY)

end Steps

/-! ### The 𝒞₂ step -/

section C2

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- **The 𝒞₂ step for `|det|`.** A connected 0-1 graph of minimum degree `≥ 3` satisfies
`|det H| ≤ Ψ(H)`, given Theorem B for `|det|` below its size: Q3 (`Δ ≥ 6`), Q4 (a vertex of
degree 3 with a neighbour of degree `≥ 4`), the spectral lemma (cubic, 4-regular), Q5 (degrees 4
and 5), and the 5-regular rule. No member part, 4-cycle, bridge or closure hypothesis is needed.
The dispatch is the permanent's `c2NoBridgeStep_of_reg`. -/
theorem c2StepD {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} (h01 : ZeroOneOn A R C)
    (hconn : IsConn A R C) (IH : IHBelowD ι κ (gsize A R C)) (hlow : ¬ HasLow A R C) :
    IHBoundD A R C 1 := by
  have hdeg := three_le_vdeg_of_not_hasLow hlow
  have hdR : ∀ i ∈ R, 3 ≤ rdeg A C i := fun i hi => hdeg (.inl i) (inl_mem_disjSum.mpr hi)
  have hdC : ∀ j ∈ C, 3 ≤ cdeg A R j := fun j hj => hdeg (.inr j) (inr_mem_disjSum.mpr hj)
  have IHT : IHBelowD κ ι (gsize (fun j i => A i j) C R) := by
    rw [gsize_transpose]; exact IH.transpose
  -- Q3: a vertex of degree `≥ 6`
  by_cases h6R : ∃ i ∈ R, 6 ≤ rdeg A C i
  · obtain ⟨u, hu, hd⟩ := h6R
    exact step_q3_row h01 IH hdR hu hd
  by_cases h6C : ∃ j ∈ C, 6 ≤ cdeg A R j
  · obtain ⟨u, hu, hd⟩ := h6C
    exact IHBoundD_transpose.1 (step_q3_row h01.transpose IHT hdC hu hd)
  push_neg at h6R h6C
  have hmaxR : ∀ i ∈ R, rdeg A C i ≤ 5 := fun i hi => by have := h6R i hi; omega
  have hmaxC : ∀ j ∈ C, cdeg A R j ≤ 5 := fun j hj => by have := h6C j hj; omega
  -- Q4: a vertex of degree 3 with a neighbour of degree `≥ 4`
  by_cases hq4R : ∃ i ∈ R, rdeg A C i = 3 ∧ ∃ j ∈ C, A i j ≠ 0 ∧ 4 ≤ cdeg A R j
  · obtain ⟨v, hv, hv3, w, hw, hvw, hw4⟩ := hq4R
    exact step_q4_row h01 IH hdC hmaxC hv hv3 hw hvw hw4
  by_cases hq4C : ∃ j ∈ C, cdeg A R j = 3 ∧ ∃ i ∈ R, A i j ≠ 0 ∧ 4 ≤ rdeg A C i
  · obtain ⟨v, hv, hv3, w, hw, hvw, hw4⟩ := hq4C
    exact IHBoundD_transpose.1 (step_q4_row h01.transpose IHT hdR hmaxR hv hv3 hw hvw hw4)
  push_neg at hq4R hq4C
  obtain ⟨v₀, hv₀⟩ := hconn.1
  -- a vertex of degree 3: the graph is cubic (the spectral lemma)
  by_cases h3 : ∃ v ∈ vset R C, vdeg A R C v = 3
  · obtain ⟨v, hv, hv3⟩ := h3
    refine IHBoundD_one_of_reg h01 (Or.inl fun w hw =>
      hconn.propagate (fun u => vdeg A R C u = 3) ?_ hv hv3 hw)
    intro u w hadj hu3
    cases u with
    | inl i =>
      cases w with
      | inl _ => exact (hadj : False).elim
      | inr j =>
        have h1 := hq4R i hadj.1 hu3 j hadj.2.1 hadj.2.2
        have h2 := hdC j hadj.2.1
        show cdeg A R j = 3
        omega
    | inr j =>
      cases w with
      | inr _ => exact (hadj : False).elim
      | inl i =>
        have h1 := hq4C j hadj.2.1 hu3 i hadj.1 hadj.2.2
        have h2 := hdR i hadj.1
        show rdeg A C i = 3
        omega
  push_neg at h3
  -- all degrees in `{4, 5}`
  have hdR4 : ∀ i ∈ R, 4 ≤ rdeg A C i := fun i hi => by
    have h1 := hdR i hi; have h2 : rdeg A C i ≠ 3 := h3 (.inl i) (inl_mem_disjSum.mpr hi)
    omega
  have hdC4 : ∀ j ∈ C, 4 ≤ cdeg A R j := fun j hj => by
    have h1 := hdC j hj; have h2 : cdeg A R j ≠ 3 := h3 (.inr j) (inr_mem_disjSum.mpr hj)
    omega
  -- Q5: a vertex of degree 4 with a neighbour of degree 5
  by_cases hq5R : ∃ i ∈ R, rdeg A C i = 4 ∧ ∃ j ∈ C, A i j ≠ 0 ∧ cdeg A R j = 5
  · obtain ⟨v, hv, hv4, w, hw, hvw, hw5⟩ := hq5R
    exact step_q5_row h01 IH hdR4 hdC4 hmaxC hv hv4 hw hvw hw5
  by_cases hq5C : ∃ j ∈ C, cdeg A R j = 4 ∧ ∃ i ∈ R, A i j ≠ 0 ∧ rdeg A C i = 5
  · obtain ⟨v, hv, hv4, w, hw, hvw, hw5⟩ := hq5C
    exact IHBoundD_transpose.1 (step_q5_row h01.transpose IHT hdC4 hdR4 hmaxR hv hv4 hw hvw hw5)
  push_neg at hq5R hq5C
  -- regular of degree 4 or 5
  have hreg : ∀ d, vdeg A R C v₀ = d → ∀ w ∈ vset R C, vdeg A R C w = d := by
    intro d hv0 w hw
    refine hconn.propagate (fun u => vdeg A R C u = d) ?_ hv₀ hv0 hw
    intro u w hadj hud
    cases u with
    | inl i =>
      cases w with
      | inl _ => exact (hadj : False).elim
      | inr j =>
        have hi := hmaxR i hadj.1; have hi4 := hdR4 i hadj.1
        have hj := hmaxC j hadj.2.1; have hj4 := hdC4 j hadj.2.1
        have h1 := hq5R i hadj.1
        have h2 := hq5C j hadj.2.1
        show cdeg A R j = d
        have hud' : rdeg A C i = d := hud
        by_cases hi4' : rdeg A C i = 4
        · have := h1 hi4' j hadj.2.1 hadj.2.2; omega
        · by_cases hj4' : cdeg A R j = 4
          · have := h2 hj4' i hadj.1 hadj.2.2; omega
          · omega
    | inr j =>
      cases w with
      | inr _ => exact (hadj : False).elim
      | inl i =>
        have hi := hmaxR i hadj.1; have hi4 := hdR4 i hadj.1
        have hj := hmaxC j hadj.2.1; have hj4 := hdC4 j hadj.2.1
        have h1 := hq5R i hadj.1
        have h2 := hq5C j hadj.2.1
        show rdeg A C i = d
        have hud' : cdeg A R j = d := hud
        by_cases hi4' : rdeg A C i = 4
        · have := h1 hi4' j hadj.2.1 hadj.2.2; omega
        · by_cases hj4' : cdeg A R j = 4
          · have := h2 hj4' i hadj.1 hadj.2.2; omega
          · omega
  have hv0d : vdeg A R C v₀ = 4 ∨ vdeg A R C v₀ = 5 := by
    have h1 := hdeg v₀ hv₀
    have h2 : vdeg A R C v₀ ≠ 3 := h3 v₀ hv₀
    have h3' : vdeg A R C v₀ ≤ 5 := by
      cases v₀ with
      | inl i => exact hmaxR i (inl_mem_disjSum.mp hv₀)
      | inr j => exact hmaxC j (inr_mem_disjSum.mp hv₀)
    omega
  rcases hv0d with h4 | h5
  · exact IHBoundD_one_of_reg h01 (Or.inr (hreg 4 h4))
  · have hR5 : ∀ i ∈ R, rdeg A C i = 5 := fun i hi => hreg 5 h5 (.inl i) (inl_mem_disjSum.mpr hi)
    have hC5 : ∀ j ∈ C, cdeg A R j = 5 := fun j hj => hreg 5 h5 (.inr j) (inr_mem_disjSum.mpr hj)
    obtain ⟨v, hv⟩ : R.Nonempty := by
      cases v₀ with
      | inl i => exact ⟨i, inl_mem_disjSum.mp hv₀⟩
      | inr j =>
        have : 0 < cdeg A R j := by rw [hC5 j (inr_mem_disjSum.mp hv₀)]; norm_num
        obtain ⟨i, hi⟩ := card_pos.mp this
        exact ⟨i, (mem_filter.mp hi).1⟩
    exact step_five_regular h01 IH hR5 hC5 hv

end C2

end Det

/-! ### The reduction to class 𝒞₁ -/

section Reduce

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

/-- **No containment** (the graph after rule R⊆): no row's neighbourhood of size `≥ 2` lies in
another row's, and likewise for columns. -/
def NoContain (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : Prop :=
  (∀ x ∈ R, ∀ y ∈ R, x ≠ y → 2 ≤ rdeg A C x → ¬ ∀ j ∈ C, A x j ≤ A y j) ∧
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ cdeg A R x → ¬ ∀ i ∈ R, A i x ≤ A i y)

/-- **The determinant step reduces to class 𝒞₁ without containment.** `ConnStepD` holds if the
step holds for every connected graph with a 4-cycle and a vertex of degree `≤ 2`, with no
containment `N(x) ⊆ N(y)` (`|N(x)| ≥ 2`), that is neither a member part of `E_det` nor a former
member; the bound to prove is `c*`. Graphs with a containment go to R⊆ (`step_containment`),
`C₄`-free graphs to the permanent's Theorem B, and 𝒞₂ graphs to `c2StepD`. -/
theorem connStepD_of_c1
    (h : ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → ¬ C4FreeOn A R C →
      IsConn A R C → ¬ IsMemberPartD A R C → ¬ IsFormerMemberPart A R C → HasLow A R C →
        NoContain A R C → IHBelowD ι κ (gsize A R C) → IHBoundD A R C cStar) :
    ConnStepD ι κ :=
  connStepD_of_c4_not_former fun A R C h01 hC4 hconn hnm hf IH => by
    -- R⊆ first: it closes with `c* ≤ b(H)`
    by_cases hcR : ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ 2 ≤ rdeg A C x ∧ ∀ j ∈ C, A x j ≤ A y j
    · obtain ⟨x, hx, y, hy, hxy, ha, hsub⟩ := hcR
      exact (Det.step_containment h01 hconn IH hx hy hxy hsub ha).mono
        (cStar_le_classBound A R C)
    by_cases hcC : ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ 2 ≤ cdeg A R x ∧ ∀ i ∈ R, A i x ≤ A i y
    · obtain ⟨x, hx, y, hy, hxy, ha, hsub⟩ := hcC
      exact (Det.step_containment_col h01 hconn IH hx hy hxy hsub ha).mono
        (cStar_le_classBound A R C)
    have hnc : NoContain A R C :=
      ⟨fun x hx y hy hxy ha hsub => hcR ⟨x, hx, y, hy, hxy, ha, hsub⟩,
        fun x hx y hy hxy ha hsub => hcC ⟨x, hx, y, hy, hxy, ha, hsub⟩⟩
    by_cases hlow : HasLow A R C
    · have hb : classBound A R C = cStar := by unfold classBound; rw [if_pos hlow]
      rw [hb]
      exact h A R C h01 hC4 hconn hnm hf hlow hnc IH
    · have hb : classBound A R C = 1 := by unfold classBound; rw [if_neg hlow]
      rw [hb]
      exact Det.c2StepD h01 hconn IH hlow

end Reduce

/-- **The determinant theorem from the 𝒞₁ step** for connected graphs with a 4-cycle, a vertex
of degree `≤ 2` and no containment, that are neither member parts of `E_det` nor former
members. -/
theorem theoremDet_of_c1Step
    (h : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ] (A : ι → κ → ℕ) (R : Finset ι)
      (C : Finset κ), ZeroOneOn A R C → ¬ C4FreeOn A R C → IsConn A R C →
        ¬ IsMemberPartD A R C → ¬ IsFormerMemberPart A R C → HasLow A R C →
          NoContain A R C → IHBelowD ι κ (gsize A R C) → IHBoundD A R C cStar) :
    TheoremDet :=
  theoremDet_of_connStepD fun ι κ _ _ => connStepD_of_c1 (h ι κ)

/-- **The Bruhn–Rautenbach conjecture from the 𝒞₁ step** (same hypothesis). -/
theorem brConjecture_of_c1Step
    (h : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ] (A : ι → κ → ℕ) (R : Finset ι)
      (C : Finset κ), ZeroOneOn A R C → ¬ C4FreeOn A R C → IsConn A R C →
        ¬ IsMemberPartD A R C → ¬ IsFormerMemberPart A R C → HasLow A R C →
          NoContain A R C → IHBelowD ι κ (gsize A R C) → IHBoundD A R C cStar) :
    BRConjecture :=
  brConjecture_of_theoremDet (theoremDet_of_c1Step h)

end ABW
