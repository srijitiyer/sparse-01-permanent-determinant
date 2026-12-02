import ABWClosure9

/-!
# Milestone 6: split children of the thread rule (closure file)

The thread rule P7 bounds each child by its class bound, so it assumes that no child component
is exceptional. This file treats the split children (`runs/multicomp.py`). Here a child of P7 has
several components, one of them a member `Z` of `E`.

* **Attachment capacity** (`attach_le_maxApart`, `memberPart_attach_le_two`). In a `C₄`-free
  graph, a vertex outside a part `Z` is adjacent to pairwise apart vertices of `Z`. Every member
  has at most two pairwise apart vertices in each class (`SplitData`, `native_decide`). So **a
  member part receives at most two edges from any outside vertex**.
* **Consequences for the thread rule.** `H - P` is connected, since otherwise the thread is a
  bridge (P3). So only the children that delete a thread end split.
  * **Odd threads**, child `H - P - p₀`. A member component `Z` not containing the far end `q` is
    attached to `H - Z` through `p₀` alone, by at most two edges. So it is cut off by a bridge
    (P3) or a 2-edge cut with the single endpoint `p₀` (P4\*). `multicomp.py`'s case "`m ≥ 4`
    edges from one end" is therefore empty. The case `q ∈ Z` is `farend.py` (not done here).
  * **Even threads**, child `H - P - p₀ - q`. A member component `Z` receives at most `2 + 2`
    edges from `p₀`, `q`. With at most three it is cut off by at most three edges (P4\*). With
    four it has two apart vertices in each class, and every such member has `h ≤ 1`
    (`SplitData`; the largest is `0.9423`). So the part satisfies the induction hypothesis with
    bound `1` (`split_part_le_one`).
* **The rule** `thread_even_rule_split`. An even thread is closed with a split second child of
  bound `≤ 1` instead of its class bound, with the factors of Table 2 (an end of degree `≥ 4`,
  or `L ≥ 4`). The second child's factor is dominated by the all-high one, where `cb = 1`.
  A split needs at least six boundary edges (four into `Z`, two more for another component),
  so `deg p₀ + deg q ≥ 8`, and one end has degree `≥ 4`.
-/

open Matrix Finset

namespace ABW

/-! ### Per-member attachment data -/

/-- The attachment data of an oriented member: at most two pairwise apart rows, and `h ≤ 1` when
both classes have two apart vertices. -/
def SplitData {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) : Prop :=
  maxApart X ≤ 2 ∧
    (2 ≤ maxApart X → 2 ≤ maxApart Xᵀ → HUpper m (permRec m X) (defPlus X) (defMinus X) 1 1)

instance {m : ℕ} (X : Matrix (Fin m) (Fin m) ℕ) : Decidable (SplitData X) := by
  unfold SplitData; infer_instance

/-! #### The checks (`native_decide`), both orientations of all 15 members -/

theorem splitData_E01 : SplitData E01 := by native_decide
theorem splitData_E01T : SplitData E01ᵀ := by native_decide
theorem splitData_E02 : SplitData E02 := by native_decide
theorem splitData_E02T : SplitData E02ᵀ := by native_decide
theorem splitData_E03 : SplitData E03 := by native_decide
theorem splitData_E03T : SplitData E03ᵀ := by native_decide
theorem splitData_E04 : SplitData E04 := by native_decide
theorem splitData_E04T : SplitData E04ᵀ := by native_decide
theorem splitData_E05 : SplitData E05 := by native_decide
theorem splitData_E05T : SplitData E05ᵀ := by native_decide
theorem splitData_E06 : SplitData E06 := by native_decide
theorem splitData_E06T : SplitData E06ᵀ := by native_decide
theorem splitData_E07 : SplitData E07 := by native_decide
theorem splitData_E07T : SplitData E07ᵀ := by native_decide
theorem splitData_E08 : SplitData E08 := by native_decide
theorem splitData_E08T : SplitData E08ᵀ := by native_decide
theorem splitData_E09 : SplitData E09 := by native_decide
theorem splitData_E09T : SplitData E09ᵀ := by native_decide
theorem splitData_E10 : SplitData E10 := by native_decide
theorem splitData_E10T : SplitData E10ᵀ := by native_decide
theorem splitData_E11 : SplitData E11 := by native_decide
theorem splitData_E11T : SplitData E11ᵀ := by native_decide
theorem splitData_E12 : SplitData E12 := by native_decide
theorem splitData_E12T : SplitData E12ᵀ := by native_decide
theorem splitData_E13 : SplitData E13 := by native_decide
theorem splitData_E13T : SplitData E13ᵀ := by native_decide
theorem splitData_E14 : SplitData E14 := by native_decide
theorem splitData_E14T : SplitData E14ᵀ := by native_decide
theorem splitData_E15 : SplitData E15 := by native_decide
theorem splitData_E15T : SplitData E15ᵀ := by native_decide

/-- Every member, in both orientations, has its attachment data. -/
theorem splitData_members (n : ℕ) (G : Matrix (Fin n) (Fin n) ℕ) (hG : G ∈ membersOfSize n) :
    SplitData G ∧ SplitData Gᵀ := by
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n
    · simp [membersOfSize] at hG
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨splitData_E01, splitData_E01T⟩
    · simp [membersOfSize] at hG
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨splitData_E02, splitData_E02T⟩
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨splitData_E03, splitData_E03T⟩, ⟨splitData_E04, splitData_E04T⟩,
        ⟨splitData_E05, splitData_E05T⟩]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨splitData_E06, splitData_E06T⟩, ⟨splitData_E07, splitData_E07T⟩,
        ⟨splitData_E08, splitData_E08T⟩]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨splitData_E09, splitData_E09T⟩, ⟨splitData_E10, splitData_E10T⟩,
        ⟨splitData_E11, splitData_E11T⟩]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨splitData_E12, splitData_E12T⟩, ⟨splitData_E13, splitData_E13T⟩,
        ⟨splitData_E14, splitData_E14T⟩]
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨splitData_E15, splitData_E15T⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    exact absurd hG (by simp [membersOfSize])

/-! ### Attachment capacity -/

section Capacity

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Counting a filter through an enumeration of the ground set. -/
theorem card_filter_equiv {α : Type*} {s : Finset α} {n : ℕ} (e : Fin n ≃ s) (P : α → Prop)
    [DecidablePred P] : (univ.filter fun k => P (e k)).card = (s.filter P).card := by
  rw [← card_map ⟨fun k => (e k : α), fun a b h => e.injective (Subtype.ext h)⟩]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨(e k).2, hk⟩
  · rintro ⟨hx, hP⟩; exact ⟨e.symm ⟨x, hx⟩, by simpa using hP, by simp⟩

omit [DecidableEq ι] [DecidableEq κ] in
/-- **Attachment capacity.** In a `C₄`-free graph, a column `d` outside a part `(Rz, Cz)`
enumerated as `X` is adjacent to at most `maxApart X` rows of the part: they are pairwise apart. -/
theorem attach_le_maxApart {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {Rz : Finset ι}
    {Cz : Finset κ} (hRz : Rz ⊆ R) (hCz : Cz ⊆ C)
    (hC4 : ∀ i₁ ∈ R, ∀ i₂ ∈ R, i₁ ≠ i₂ → ∀ j₁ ∈ C, ∀ j₂ ∈ C, j₁ ≠ j₂ →
      A i₁ j₁ = 0 ∨ A i₁ j₂ = 0 ∨ A i₂ j₁ = 0 ∨ A i₂ j₂ = 0)
    {n : ℕ} (eR : Fin n ≃ Rz) (eC : Fin n ≃ Cz) (X : Matrix (Fin n) (Fin n) ℕ)
    (hX : ∀ i j, A (eR i) (eC j) = X i j) {d : κ} (hd : d ∈ C) (hdz : d ∉ Cz) :
    (Rz.filter fun i => A i d ≠ 0).card ≤ maxApart X := by
  rw [← card_filter_equiv eR (fun i => A i d ≠ 0)]
  have hS : RowsApart X (fun i => decide (A (eR i) d ≠ 0)) := by
    intro i₁ i₂ hne h₁ h₂ j
    simp only [decide_eq_true_eq] at h₁ h₂
    rcases hC4 _ (hRz (eR i₁).2) _ (hRz (eR i₂).2) (fun e => hne (eR.injective (Subtype.ext e)))
      _ (hCz (eC j).2) d hd (fun e => hdz (e ▸ (eC j).2)) with h | h | h | h
    · left; rw [← hX]; exact h
    · exact absurd h h₁
    · right; rw [← hX]; exact h
    · exact absurd h h₂
  simpa using card_le_maxApart X _ hS

omit [DecidableEq ι] [DecidableEq κ] in
/-- **A member part receives at most two edges from any outside vertex** (in a `C₄`-free graph):
at most two rows of the part are adjacent to an outside column, and at most two columns to an
outside row. -/
theorem memberPart_attach_le_two {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}
    {Rz : Finset ι} {Cz : Finset κ} (hRz : Rz ⊆ R) (hCz : Cz ⊆ C)
    (hC4 : ∀ i₁ ∈ R, ∀ i₂ ∈ R, i₁ ≠ i₂ → ∀ j₁ ∈ C, ∀ j₂ ∈ C, j₁ ≠ j₂ →
      A i₁ j₁ = 0 ∨ A i₁ j₂ = 0 ∨ A i₂ j₁ = 0 ∨ A i₂ j₂ = 0)
    (hm : IsMemberPart A Rz Cz) :
    (∀ d ∈ C, d ∉ Cz → (Rz.filter fun i => A i d ≠ 0).card ≤ 2) ∧
      (∀ d ∈ R, d ∉ Rz → (Cz.filter fun j => A d j ≠ 0).card ≤ 2) := by
  obtain ⟨n, eR, eC, G, hG, hX⟩ := hm.exists_eq
  obtain ⟨d1, d2⟩ := splitData_members n G hG
  have hC4' : ∀ j₁ ∈ C, ∀ j₂ ∈ C, j₁ ≠ j₂ → ∀ i₁ ∈ R, ∀ i₂ ∈ R, i₁ ≠ i₂ →
      (fun j i => A i j) j₁ i₁ = 0 ∨ (fun j i => A i j) j₁ i₂ = 0 ∨
        (fun j i => A i j) j₂ i₁ = 0 ∨ (fun j i => A i j) j₂ i₂ = 0 := by
    intro j₁ hj₁ j₂ hj₂ hj i₁ hi₁ i₂ hi₂ hi
    rcases hC4 i₁ hi₁ i₂ hi₂ hi j₁ hj₁ j₂ hj₂ hj with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  rcases hX with hX | hX
  · refine ⟨fun d hd hdz => (attach_le_maxApart hRz hCz hC4 eR eC G hX hd hdz).trans d1.1,
      fun d hd hdz => ?_⟩
    exact (attach_le_maxApart (A := fun j i => A i j) hCz hRz hC4' eC eR Gᵀ
      (fun j i => by rw [transpose_apply]; exact hX i j) hd hdz).trans d2.1
  · refine ⟨fun d hd hdz => (attach_le_maxApart hRz hCz hC4 eR eC Gᵀ hX hd hdz).trans d2.1,
      fun d hd hdz => ?_⟩
    have := attach_le_maxApart (A := fun j i => A i j) hCz hRz hC4' eC eR Gᵀᵀ
      (fun j i => by rw [transpose_apply]; exact hX i j) hd hdz
    rw [transpose_transpose] at this
    exact this.trans d1.1

/-- **Split children: a member part with two attachments on each side has `h ≤ 1`.** If a part
isomorphic to a member has an outside column adjacent to two of its rows and an outside row
adjacent to two of its columns, it satisfies the induction hypothesis with bound `1`. -/
theorem split_part_le_one {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}
    {Rz : Finset ι} {Cz : Finset κ} (hRz : Rz ⊆ R) (hCz : Cz ⊆ C)
    (hC4 : ∀ i₁ ∈ R, ∀ i₂ ∈ R, i₁ ≠ i₂ → ∀ j₁ ∈ C, ∀ j₂ ∈ C, j₁ ≠ j₂ →
      A i₁ j₁ = 0 ∨ A i₁ j₂ = 0 ∨ A i₂ j₁ = 0 ∨ A i₂ j₂ = 0)
    (hm : IsMemberPart A Rz Cz) {p : κ} (hp : p ∈ C) (hpz : p ∉ Cz)
    (hp2 : 2 ≤ (Rz.filter fun i => A i p ≠ 0).card) {q : ι} (hq : q ∈ R) (hqz : q ∉ Rz)
    (hq2 : 2 ≤ (Cz.filter fun j => A q j ≠ 0).card) : IHBound A Rz Cz 1 := by
  obtain ⟨n, eR, eC, G, hG, hX⟩ := hm.exists_eq
  obtain ⟨d1, d2⟩ := splitData_members n G hG
  have hC4' : ∀ j₁ ∈ C, ∀ j₂ ∈ C, j₁ ≠ j₂ → ∀ i₁ ∈ R, ∀ i₂ ∈ R, i₁ ≠ i₂ →
      (fun j i => A i j) j₁ i₁ = 0 ∨ (fun j i => A i j) j₁ i₂ = 0 ∨
        (fun j i => A i j) j₂ i₁ = 0 ∨ (fun j i => A i j) j₂ i₂ = 0 := by
    intro j₁ hj₁ j₂ hj₂ hj i₁ hi₁ i₂ hi₂ hi
    rcases hC4 i₁ hi₁ i₂ hi₂ hi j₁ hj₁ j₂ hj₂ hj with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  -- the part is the matrix `X` (the member or its transpose), with `h(X) ≤ 1`
  have key : ∀ X : Matrix (Fin n) (Fin n) ℕ, (∀ i j, A (eR i) (eC j) = X i j) → SplitData X →
      SplitData Xᵀ → IsZeroOne X → IHBound A Rz Cz 1 := by
    intro X hX s1 s2 h01
    have a1 := (attach_le_maxApart hRz hCz hC4 eR eC X hX hp hpz)
    have a2 := (attach_le_maxApart (A := fun j i => A i j) hCz hRz hC4' eC eR Xᵀ
      (fun j i => by rw [transpose_apply]; exact hX i j) hq hqz)
    have hU := s1.2 (hp2.trans a1) (hq2.trans a2)
    rw [permRec_eq_permanent, ← hRatio_le_iff_hUpper X 1 1 one_pos] at hU
    have hmat : (Matrix.of fun k l => A (eR k) (eC l)) = X := by
      ext k l; exact hX k l
    have h01' : ∀ i ∈ Rz, ∀ j ∈ Cz, A i j ≤ 1 := by
      intro i hi j hj
      have := hX (eR.symm ⟨i, hi⟩) (eC.symm ⟨j, hj⟩)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      change A (↑(⟨i, hi⟩ : Rz)) (↑(⟨j, hj⟩ : Cz)) ≤ 1
      rw [this]; exact h01 _ _
    have hIH := IHBound_of_reindex A Rz Cz n eR eC h01'
    rw [hmat] at hIH
    exact hIH.mono (by simpa using hU)
  rcases hX with hX | hX
  · exact key G hX d1 d2 (members_zeroOne n G hG)
  · exact key Gᵀ hX d2 (by rw [transpose_transpose]; exact d1)
      (fun i j => members_zeroOne n G hG j i)

end Capacity

/-! ### The even thread rule with a split second child -/

section Rule

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ} {m : ℕ}

/-- The all-high replacement of a degree list: `Π r = θ₀^length` and `cb = 1`. -/
theorem prod_r_allHigh (N : List ℕ) : ((N.map fun _ => 4).map r).prod = θ₀ ^ N.length := by
  induction N with
  | nil => simp
  | cons d N ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ,
      r_of_gt (show 3 < 4 by norm_num)]
    ring

theorem cb_allHigh (N₀ Nq : List ℕ) : cb ((N₀.map fun _ => 4) ++ Nq.map fun _ => 4) = 1 :=
  cb_of_gt _ (fun d hd => by
    rcases List.mem_append.mp hd with h | h <;>
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; norm_num)

/-- **P7, even threads, with the second child bounded by `1`** (Table 2 rows "end of degree
`≥ 4`" and "`L ≥ 4`", ends not adjacent). This is the bound of a split second child
`H - P - p₀ - q` whose member components have `h ≤ 1` (`split_part_le_one`); the other
components have bound `≤ 1` anyway. The factor is at most the all-high one of
`thread_even_highEnd` / `thread_even_long`. -/
theorem thread_even_rule_split (h : EvenThreadIn A R C rs cs m) (hadj : A (rs m) (cs 0) = 0)
    (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m))
    (hrow : 2 ≤ m ∨ 4 ≤ cdeg A R (cs 0) ∨ 4 ≤ rdeg A C (rs m)) {B₁ B₂ : ℝ}
    (hIH₁ : IHBound A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁)
    (hIH₂ : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂)
    (hB₁ : B₁ ≤ cb [cdeg A R (cs 0), rdeg A C (rs m)]) (hB₂ : B₂ ≤ 1) :
    IHBound A R C cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  set s₀ := (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0) with hs₀
  set sq := (C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0) with hsq
  set N₀ := degList s₀ (rdeg A C) with hN₀
  set Nq := degList sq (cdeg A R) with hNq
  have l₀ : N₀.length = cdeg A R (cs 0) - 1 := (length_degList _ _).trans (h.card_N₀ hadj)
  have lq : Nq.length = rdeg A C (rs m) - 1 := (length_degList _ _).trans (h.card_Nq hadj)
  have l₀' : (N₀.map fun _ => 4).length = cdeg A R (cs 0) - 1 := by rw [List.length_map, l₀]
  have lq' : (Nq.map fun _ => 4).length = rdeg A C (rs m) - 1 := by rw [List.length_map, lq]
  -- the all-high factor is `≤ 1`
  have hfac : threadEvenFactor m (cdeg A R (cs 0)) (rdeg A C (rs m)) (N₀.map fun _ => 4)
      (Nq.map fun _ => 4) ≤ 1 := by
    rcases hrow with hm | hh
    · exact (thread_even_long m _ _ hm ha hb _ _ l₀' lq').trans (by norm_num)
    · exact (thread_even_highEnd m _ _ h.one_le ha hb hh _ _ l₀' lq').trans (by norm_num)
  unfold threadEvenFactor at hfac
  rw [div_le_one cStar_pos, List.map_append, List.prod_append, prod_r_allHigh, prod_r_allHigh,
    cb_allHigh, mul_one] at hfac
  refine thread_even_rule A rs cs m R C h hIH₁ hIH₂ ?_
  rw [h.Psi_child₁, h.Psi_child₂]
  refine two_child_bound (Psi_pos A R C) ?_ ?_ hB₁ hB₂ ?_
  · exact mul_nonneg (by positivity) (mul_nonneg (r_pos _).le (r_pos _).le)
  · exact mul_nonneg (div_nonneg (by positivity) (mul_pos (ψ_pos _) (ψ_pos _)).le)
      (mul_nonneg (prod_r_nonneg' _ _) (prod_r_nonneg' _ _))
  · -- the true second-child factor is at most the all-high one
    rw [← hs₀, ← hsq]
    have p₀ : ∏ i ∈ s₀, r (rdeg A C i) ≤ θ₀ ^ N₀.length := by
      rw [← prod_degList]; exact prod_r_le _
    have pq : ∏ j ∈ sq, r (cdeg A R j) ≤ θ₀ ^ Nq.length := by
      rw [← prod_degList]; exact prod_r_le _
    have hK : 0 ≤ μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m) /
        (ψ (cdeg A R (cs 0)) * ψ (rdeg A C (rs m))) :=
      div_nonneg (by positivity) (mul_pos (ψ_pos _) (ψ_pos _)).le
    have hprod : (∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j) ≤
        θ₀ ^ N₀.length * θ₀ ^ Nq.length :=
      mul_le_mul p₀ pq (prod_r_nonneg' _ _) (by positivity)
    have := mul_le_mul_of_nonneg_left hprod hK
    linarith [this, hfac]

end Rule

end ABW
