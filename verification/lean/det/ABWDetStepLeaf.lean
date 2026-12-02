import ABWDetStepC2

/-!
# Milestone 8, second part: `E16` is the only member with a 4-cycle; leaves (P1) without frames

**(F2).** The 13 members shared with the permanent's `E` are `C₄`-free (`ExcFacts.c4free`); the
new member `E16` has `h_det = 0.88981 ≤ 0.8899` (kernel `decide`). Hence a member part of `E_det`
that is not `C₄`-free has `b ≤ 0.8899` (`IsMemberPartD.c4free_or_E16`).

**P1 for `|det|`** (`Det.step_leaf`, `Det.step_leaf_col`), in a graph `H` **with a 4-cycle**: a
leaf `x` with neighbour `y` of degree `d`.
* `d = 1`: `H = K₂`, a member part.
* `d = 2`: the child `H - x - y` is connected and keeps every 4-cycle of `H` (neither `x` nor `y`
  lies on one), so a member child is `E16`; the leaf rule closes with `h(E16) μ⁻²θ⁻³θ₀ ≤ 0.742
  ≤ c*` (`leaf_factor_E16`). **No leaf frame family is needed** (the permanent's `leaf_closure`).
* `d ≥ 3`: at most `d - 1` components, `b′ ≤ hE^{d-1}` (`leaf_factor_exc`), as for the permanent.

**The reduction** (`connStepD_of_c1_min2`, `theoremDet_of_c1Step'`, `brConjecture_of_c1Step'`):
the remaining step may assume, besides a 4-cycle, a vertex of degree `≤ 2` and no containment,
that the graph is balanced and of minimum degree `≥ 2`.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace ABW

/-! ### (F2): `E16` is the only member of `E_det` with a 4-cycle -/

/-- Every member of the permanent's `E` is `C₄`-free. -/
theorem members_c4free (n : ℕ) (G : Matrix (Fin n) (Fin n) ℕ) (hG : G ∈ membersOfSize n) :
    IsC4Free G := by
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n
    · simp [membersOfSize] at hG
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG; exact E01_facts.c4free
    · simp [membersOfSize] at hG
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG; exact E02_facts.c4free
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [E03_facts.c4free, E04_facts.c4free, E05_facts.c4free]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [E06_facts.c4free, E07_facts.c4free, E08_facts.c4free]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [E09_facts.c4free, E10_facts.c4free, E11_facts.c4free]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [E12_facts.c4free, E13_facts.c4free, E14_facts.c4free]
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG; exact E15_facts.c4free
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    exact absurd hG (by simp [membersOfSize])

/-- `h_det(E16) ≤ 0.8899` (value `0.88981`). -/
theorem E16_hRatioDet_le : hRatioDet E16 ≤ 8899 / 10000 := by
  have key := (hRatioDet_le_iff_hUpper E16 8899 10000 (by norm_num)).2
    (by rw [E16_detFacts.det, E16_detFacts.dplus, E16_detFacts.dminus]; decide +kernel)
  convert key using 1

/-- **(F2) on the list**: a member of `E_det` is `C₄`-free or has `h_det ≤ 0.8899` (it is
`E16`). -/
theorem membersDet_c4free_or_E16 : ∀ n (G : Matrix (Fin n) (Fin n) ℕ),
    G ∈ membersDetOfSize n → IsC4Free G ∨ hRatioDet G ≤ 8899 / 10000 :=
  membersDet_rec (fun n G hG => Or.inl (members_c4free n G hG)) (Or.inr E16_hRatioDet_le)

/-- `C₄`-freeness is invariant under `IsoBy` (either orientation). -/
theorem isC4Free_of_isoBy {n : ℕ} {F G : Matrix (Fin n) (Fin n) ℕ} {σ τ : Fin n → Fin n}
    {tr : Bool} (h : IsoBy F G σ τ tr) (hG : IsC4Free G) : IsC4Free F := by
  obtain ⟨hσ, hτ, hF⟩ := h
  intro i₁ i₂ hi j₁ j₂ hj
  simp only [hF]
  cases tr with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    exact hG _ _ (hσ.ne hi) _ _ (hτ.ne hj)
  | true =>
    simp only [if_true]
    rcases hG _ _ (hτ.ne hj) _ _ (hσ.ne hi) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

section Parts

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- A part whose enumerated matrix is `C₄`-free is `C₄`-free (the converse of
`isC4Free_of_enum`). -/
theorem c4FreeOn_of_enum {n : ℕ} (eR : Fin n ≃ R) (eC : Fin n ≃ C)
    (h : IsC4Free (Matrix.of fun k l => A (eR k) (eC l))) : C4FreeOn A R C := by
  intro i₁ h₁ i₂ h₂ hi j₁ g₁ j₂ g₂ hj
  have := h (eR.symm ⟨i₁, h₁⟩) (eR.symm ⟨i₂, h₂⟩)
    (fun e => hi (congrArg Subtype.val (eR.symm.injective e)))
    (eC.symm ⟨j₁, g₁⟩) (eC.symm ⟨j₂, g₂⟩)
    (fun e => hj (congrArg Subtype.val (eC.symm.injective e)))
  simpa [Matrix.of_apply] using this

/-- **(F2) for parts.** A member part of `E_det` is `C₄`-free, or it is `E16` and its bound is
`≤ 0.8899`. -/
theorem IsMemberPartD.c4free_or_E16 (h01 : ZeroOneOn A R C) (hm : IsMemberPartD A R C) :
    C4FreeOn A R C ∨ bCompD A R C ≤ 8899 / 10000 := by
  obtain ⟨n, eR, eC, G, hG, σ, τ, tr, hiso⟩ := hm
  rcases membersDet_c4free_or_E16 n G hG with hc | hr
  · exact Or.inl (c4FreeOn_of_enum eR eC (isC4Free_of_isoBy hiso hc))
  · right
    rw [bCompD_of_member ⟨n, eR, eC, G, hG, σ, τ, tr, hiso⟩, detAbsSub_div_Psi A eR eC h01,
      hRatioDet_of_isoBy hiso]
    exact hr

/-- **A leaf keeps the 4-cycles.** If `x` is a leaf at `y` and `y` has degree 2, every 4-cycle of
`H` avoids `x` and `y`, so `H - x - y` is not `C₄`-free when `H` is not. -/
theorem not_c4free_leaf_child (hC4 : ¬ C4FreeOn A R C) {x : ι} {y : κ} (hx : x ∈ R)
    (hxy : A x y ≠ 0) (hleaf : ∀ j ∈ C, j ≠ y → A x j = 0) (hd : cdeg A R y = 2) :
    ¬ C4FreeOn A (R.erase x) (C.erase y) := by
  intro h'
  apply hC4
  intro i₁ h₁ i₂ h₂ hi j₁ g₁ j₂ g₂ hj
  by_contra hne
  push_neg at hne
  obtain ⟨a11, a12, a21, a22⟩ := hne
  -- the leaf has a single neighbour, so it is neither row
  have hrow : ∀ i, (A i j₁ ≠ 0) → (A i j₂ ≠ 0) → i ≠ x := by
    intro i b1 b2 e
    rw [e] at b1 b2
    have e1 : j₁ = y := by by_contra e'; exact b1 (hleaf j₁ g₁ e')
    have e2 : j₂ = y := by by_contra e'; exact b2 (hleaf j₂ g₂ e')
    exact hj (e1.trans e2.symm)
  have hx1 := hrow i₁ a11 a12
  have hx2 := hrow i₂ a21 a22
  -- `y` has only `x` and one more neighbour, so it is neither column
  have hcol : ∀ j, j = y → A i₁ j ≠ 0 → A i₂ j ≠ 0 → False := by
    intro j e b1 b2
    rw [e] at b1 b2
    have hsub : ({x, i₁, i₂} : Finset ι) ⊆ R.filter (fun i => A i y ≠ 0) := by
      intro i hi'
      simp only [mem_insert, mem_singleton] at hi'
      rcases hi' with e' | e' | e'
      · rw [e']; exact mem_filter.mpr ⟨hx, hxy⟩
      · rw [e']; exact mem_filter.mpr ⟨h₁, b1⟩
      · rw [e']; exact mem_filter.mpr ⟨h₂, b2⟩
    have h3 : ({x, i₁, i₂} : Finset ι).card = 3 :=
      card_eq_three.mpr ⟨x, i₁, i₂, Ne.symm hx1, Ne.symm hx2, hi, rfl⟩
    have hc := card_le_card hsub
    unfold cdeg at hd
    omega
  have hy1 : j₁ ≠ y := fun e => hcol j₁ e a11 a21
  have hy2 : j₂ ≠ y := fun e => hcol j₂ e a12 a22
  rcases h' i₁ (mem_erase.mpr ⟨hx1, h₁⟩) i₂ (mem_erase.mpr ⟨hx2, h₂⟩) hi j₁
    (mem_erase.mpr ⟨hy1, g₁⟩) j₂ (mem_erase.mpr ⟨hy2, g₂⟩) hj with e | e | e | e
  · exact a11 e
  · exact a12 e
  · exact a21 e
  · exact a22 e

end Parts

/-- **The leaf factor with an `E16` child** (`deg y = 2`): `μ⁻² θ⁻³ θ₀ · 0.8899 ≤ c*` (value
`0.742`, i.e. `0.848 c*`). -/
theorem leaf_factor_E16 {P B : ℝ} (hP : P ≤ θ₀) (hB0 : 0 ≤ B)
    (hB : B ≤ 8899 / 10000) : μ⁻¹ ^ 2 / (ψ 1 * ψ 2) * P * B ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  rw [ψ_one, ψ_two]
  have hq : 0 ≤ μ⁻¹ ^ 2 / (θ ^ 2 * θ) := by positivity
  have h1 : μ⁻¹ ^ 2 / (θ ^ 2 * θ) * P * B ≤ μ⁻¹ ^ 2 / (θ ^ 2 * θ) * θ₀ * (8899 / 10000) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hP hq) hB hB0 (mul_nonneg hq hθ₀.le)
  have e : μ⁻¹ ^ 2 / (θ ^ 2 * θ) * θ₀ * (8899 / 10000) =
      3 * θ * θ₀ * (8899 / 10000) / μ ^ 4 * cStar := by
    rw [cStar]; field_simp; ring
  have h2 : 3 * θ * θ₀ * (8899 / 10000) / μ ^ 4 ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc 3 * θ * θ₀ * (8899 / 10000) ≤ 3 * θ * 0.8945098943 * (8899 / 10000) := by
          gcongr; exact θ₀_le
      _ ≤ (1.2548346928 : ℝ) ^ 4 := by norm_num [θ]
      _ ≤ μ ^ 4 := by gcongr; exact μ_ge
  calc μ⁻¹ ^ 2 / (θ ^ 2 * θ) * P * B ≤ μ⁻¹ ^ 2 / (θ ^ 2 * θ) * θ₀ * (8899 / 10000) := h1
    _ = 3 * θ * θ₀ * (8899 / 10000) / μ ^ 4 * cStar := e
    _ ≤ 1 * cStar := mul_le_mul_of_nonneg_right h2 hcs.le
    _ = cStar := one_mul _

namespace Det

/-! ### Rule P1 for `|det|` in a graph with a 4-cycle -/

section Leaf

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- **Rule P1 for `|det|` in the induction** (a leaf row `x` with neighbour `y`), in a graph with a
4-cycle: no frame family is needed, a member child being `E16`. -/
theorem step_leaf (h01 : ZeroOneOn A R C) (hC4 : ¬ C4FreeOn A R C) (hconn : IsConn A R C)
    (hnm : ¬ IsMemberPartD A R C) (IH : IHBelowD ι κ (gsize A R C)) {x : ι} {y : κ}
    (hx : x ∈ R) (hy : y ∈ C) (hxy : A x y ≠ 0) (hleaf : ∀ j ∈ C, j ≠ y → A x j = 0) :
    IHBoundD A R C cStar := by
  have hxy1 : A x y = 1 := by have := h01 x hx y hy; omega
  -- the child `X = H - x - y`
  have hXR : R.erase x ⊆ R := erase_subset _ _
  have hXC : C.erase y ⊆ C := erase_subset _ _
  have hIH := IH.child h01 hXR hXC (Or.inl (erase_ssubset hx).ne)
  -- the neighbours of `y` other than `x`
  set N := (R.erase x).filter (fun i => A i y ≠ 0) with hN
  have hcardN : N.card = cdeg A R y - 1 := by
    rw [hN]; unfold cdeg; rw [filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hx, hxy⟩)]
  -- the boundary of `X` lies in `N`
  have hbdry : (bdry A R C (R.erase x) (C.erase y)).card ≤ N.card := by
    rw [← card_map (Function.Embedding.inl : ι ↪ ι ⊕ κ)]
    refine card_le_card fun u hu => ?_
    obtain ⟨huX, t, ht, hadj⟩ := mem_bdry.mp hu
    have htH := hadj.mem.2
    cases u with
    | inl i =>
      cases t with
      | inl i' => exact (hadj : False).elim
      | inr j =>
        have hj : j = y := by
          refine Classical.byContradiction fun hne => ?_
          exact ht (inr_mem_disjSum.mpr (mem_erase.mpr ⟨hne, inr_mem_disjSum.mp htH⟩))
        subst hj
        exact mem_map_of_mem _ (mem_filter.mpr ⟨inl_mem_disjSum.mp huX, hadj.2.2⟩)
    | inr j =>
      cases t with
      | inl i =>
        exfalso
        have hi : i = x := by
          refine Classical.byContradiction fun hne => ?_
          exact ht (inl_mem_disjSum.mpr (mem_erase.mpr ⟨hne, inl_mem_disjSum.mp htH⟩))
        subst hi
        have hjX := inr_mem_disjSum.mp huX
        exact hadj.2.2 (hleaf j (mem_of_mem_erase hjX) (ne_of_mem_erase hjX))
      | inr j' => exact (hadj : False).elim
  have hcomps : (comps A (R.erase x) (C.erase y)).card ≤ cdeg A R y - 1 :=
    (card_comps_le_bdry hconn hXR hXC (w := .inl x) (inl_mem_disjSum.mpr hx)
      (fun h => by simp at h)).trans (hbdry.trans hcardN.le)
  have hdy1 : 1 ≤ cdeg A R y := by
    unfold cdeg; exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hxy⟩⟩
  rcases Nat.lt_or_ge (cdeg A R y) 2 with hd1 | hd2
  · -- `deg y = 1`: `H = K₂`
    exfalso
    have hNe : N = ∅ := card_eq_zero.mp (by omega)
    have hsub : ∀ w ∈ vset R C, w ∈ vset ({x} : Finset ι) ({y} : Finset κ) := by
      intro w hw
      refine Classical.byContradiction fun hw' => ?_
      rcases reach_exit (R' := {x}) (C' := {y}) (inl_mem_disjSum.mpr (mem_singleton_self x))
        (hconn.2 _ (inl_mem_disjSum.mpr hx) w hw) with ⟨hwX, _⟩ | ⟨u, hu, _, t, ht, hadj⟩
      · exact hw' hwX
      · cases u with
        | inl i =>
          rw [inl_mem_disjSum, mem_singleton] at hu; subst hu
          cases t with
          | inl i' => exact (hadj : False)
          | inr j =>
            have hj : j = y := by
              refine Classical.byContradiction fun hne => ?_; exact hadj.2.2 (hleaf j hadj.2.1 hne)
            exact ht (by rw [hj]; exact inr_mem_disjSum.mpr (mem_singleton_self y))
        | inr j =>
          rw [inr_mem_disjSum, mem_singleton] at hu; subst hu
          cases t with
          | inl i =>
            have hi : i = x := by
              refine Classical.byContradiction fun hne => ?_
              have : i ∈ N := mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hadj.1⟩, hadj.2.2⟩
              rw [hNe] at this; simp at this
            exact ht (by rw [hi]; exact inl_mem_disjSum.mpr (mem_singleton_self x))
          | inr j' => exact (hadj : False)
    have hR1 : R = {x} := by
      ext i; constructor
      · intro hi; exact inl_mem_disjSum.mp (hsub _ (inl_mem_disjSum.mpr hi))
      · intro hi; rw [mem_singleton.mp hi]; exact hx
    have hC1 : C = {y} := by
      ext j; constructor
      · intro hj; exact inr_mem_disjSum.mp (hsub _ (inr_mem_disjSum.mpr hj))
      · intro hj; rw [mem_singleton.mp hj]; exact hy
    exact hnm (by rw [hR1, hC1]; exact isMemberPartD_K2 hxy1)
  rcases Nat.lt_or_ge (cdeg A R y) 3 with hd2' | hd3
  · -- `deg y = 2`: the child is connected and keeps the 4-cycles
    have hd : cdeg A R y = 2 := by omega
    obtain ⟨i₁, hi₁⟩ : N.Nonempty := card_pos.mp (by omega)
    have hXne : (vset (R.erase x) (C.erase y)).Nonempty :=
      ⟨.inl i₁, inl_mem_disjSum.mpr (mem_filter.mp hi₁).1⟩
    have hXconn := isConn_of_card_comps_le_one (A := A) hXne (by omega)
    rw [bPrimeD_of_isConn hXconn] at hIH
    by_cases hm : IsMemberPartD A (R.erase x) (C.erase y)
    · -- a member child has a 4-cycle, so it is `E16`
      rcases hm.c4free_or_E16 (h01.mono hXR hXC) with hc | hb
      · exact absurd hc (not_c4free_leaf_child hC4 hx hxy hleaf hd)
      · refine leaf_rule A R C x y hx hy hxy1 hleaf _ hIH ?_
        rw [hd]
        refine leaf_factor_E16 ?_ bCompD_nonneg hb
        have := prod_r_le_finset N (rdeg A C)
        rwa [hcardN, hd, show 2 - 1 = 1 from rfl, pow_one] at this
    · rw [bCompD_of_not_member hm] at hIH
      exact leaf_rule_nonexc A R C x y hx hy hxy1 hleaf hd2 _ classBound_pos.le
        classBound_le_one hIH
  · -- `deg y ≥ 3`: at most `deg y - 1` components, each with bound `≤ hE`
    refine leaf_rule A R C x y hx hy hxy1 hleaf _ hIH ?_
    refine leaf_factor_exc hd3 (prod_nonneg fun i _ => (r_pos _).le) ?_ bPrimeD_nonneg ?_
    · have := prod_r_le_finset N (rdeg A C)
      rwa [hcardN] at this
    · exact (bPrimeD_le_pow (h01.mono hXR hXC)).trans
        (pow_le_pow_right₀ Cut.one_le_hE hcomps)

/-- **Rule P1 for `|det|`, a leaf column** (by transposition). -/
theorem step_leaf_col (h01 : ZeroOneOn A R C) (hC4 : ¬ C4FreeOn A R C) (hconn : IsConn A R C)
    (hnm : ¬ IsMemberPartD A R C) (IH : IHBelowD ι κ (gsize A R C)) {x : κ} {y : ι}
    (hx : x ∈ C) (hy : y ∈ R) (hxy : A y x ≠ 0) (hleaf : ∀ i ∈ R, i ≠ y → A i x = 0) :
    IHBoundD A R C cStar := by
  have := step_leaf (A := fun j i => A i j) (R := C) (C := R) h01.transpose
    (fun h => hC4 h.transpose) hconn.transpose (fun h => hnm (isMemberPartD_transpose.1 h))
    (by rw [gsize_transpose]; exact IH.transpose) hx hy hxy hleaf
  exact IHBoundD_transpose.1 this

end Leaf

end Det

/-! ### The reduction to minimum degree `≥ 2` -/

section Reduce

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

/-- **The remaining step after R⊆, P1, the 𝒞₂ step and the unbalanced case.** `ConnStepD` holds if
the step holds for every balanced connected graph with a 4-cycle, a vertex of degree `≤ 2`,
minimum degree `≥ 2` and no containment, that is neither a member part of `E_det` nor a former
member; the bound to prove is `c*`. -/
theorem connStepD_of_c1_min2
    (h : ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → ¬ C4FreeOn A R C →
      IsConn A R C → ¬ IsMemberPartD A R C → ¬ IsFormerMemberPart A R C → HasLow A R C →
        NoContain A R C → R.card = C.card → (∀ v ∈ vset R C, 2 ≤ vdeg A R C v) →
          IHBelowD ι κ (gsize A R C) → IHBoundD A R C cStar) :
    ConnStepD ι κ :=
  connStepD_of_c1 fun A R C h01 hC4 hconn hnm hf hlow hnc IH => by
    -- unbalanced graphs have `|det| = 0`
    by_cases hbal : R.card = C.card
    swap
    · unfold IHBoundD
      rw [detAbsSub_of_card_ne A hbal, Nat.cast_zero]
      exact mul_nonneg cStar_pos.le (Psi_pos A R C).le
    -- every vertex has a neighbour
    have hcard : 1 < (vset R C).card := by
      obtain ⟨v, hv⟩ := hconn.1
      have : 1 ≤ R.card := by
        rcases v with i | j
        · exact card_pos.mpr ⟨i, inl_mem_disjSum.mp hv⟩
        · rw [hbal]; exact card_pos.mpr ⟨j, inr_mem_disjSum.mp hv⟩
      rw [card_disjSum]; omega
    have hpos : ∀ v ∈ vset R C, 1 ≤ vdeg A R C v := by
      intro v hv
      obtain ⟨w, hw, hwv⟩ := exists_mem_ne hcard v
      exact vdeg_pos_of_conn hconn hv hw hwv.symm
    -- leaves (P1)
    by_cases hleafR : ∃ x ∈ R, rdeg A C x = 1
    · obtain ⟨x, hx, hd⟩ := hleafR
      obtain ⟨y, hy⟩ := card_eq_one.mp hd
      have hyF : y ∈ C.filter (fun j => A x j ≠ 0) := by rw [hy]; exact mem_singleton_self y
      have hyC : y ∈ C := (mem_filter.mp hyF).1
      have hxy : A x y ≠ 0 := (mem_filter.mp hyF).2
      refine Det.step_leaf h01 hC4 hconn hnm IH hx hyC hxy fun j hj hne => ?_
      refine Classical.byContradiction fun hA => ?_
      have : j ∈ C.filter (fun j => A x j ≠ 0) := mem_filter.mpr ⟨hj, hA⟩
      rw [hy, mem_singleton] at this
      exact hne this
    by_cases hleafC : ∃ x ∈ C, cdeg A R x = 1
    · obtain ⟨x, hx, hd⟩ := hleafC
      obtain ⟨y, hy⟩ := card_eq_one.mp hd
      have hyF : y ∈ R.filter (fun i => A i x ≠ 0) := by rw [hy]; exact mem_singleton_self y
      have hyR : y ∈ R := (mem_filter.mp hyF).1
      have hxy : A y x ≠ 0 := (mem_filter.mp hyF).2
      refine Det.step_leaf_col h01 hC4 hconn hnm IH hx hyR hxy fun i hi hne => ?_
      refine Classical.byContradiction fun hA => ?_
      have : i ∈ R.filter (fun i => A i x ≠ 0) := mem_filter.mpr ⟨hi, hA⟩
      rw [hy, mem_singleton] at this
      exact hne this
    push_neg at hleafR hleafC
    -- minimum degree `≥ 2`
    have hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v := by
      intro v hv
      have := hpos v hv
      rcases v with i | j
      · have h1 : 1 ≤ rdeg A C i := this
        have := hleafR i (inl_mem_disjSum.mp hv); show 2 ≤ rdeg A C i; omega
      · have h1 : 1 ≤ cdeg A R j := this
        have := hleafC j (inr_mem_disjSum.mp hv); show 2 ≤ cdeg A R j; omega
    exact h A R C h01 hC4 hconn hnm hf hlow hnc hbal hmin IH

end Reduce

/-- **The determinant theorem from the remaining 𝒞₁ step**: balanced connected graphs with a
4-cycle, a vertex of degree `≤ 2`, minimum degree `≥ 2` and no containment, that are neither
member parts of `E_det` nor former members. -/
theorem theoremDet_of_c1Step'
    (h : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ] (A : ι → κ → ℕ) (R : Finset ι)
      (C : Finset κ), ZeroOneOn A R C → ¬ C4FreeOn A R C → IsConn A R C →
        ¬ IsMemberPartD A R C → ¬ IsFormerMemberPart A R C → HasLow A R C →
          NoContain A R C → R.card = C.card → (∀ v ∈ vset R C, 2 ≤ vdeg A R C v) →
            IHBelowD ι κ (gsize A R C) → IHBoundD A R C cStar) :
    TheoremDet :=
  theoremDet_of_connStepD fun ι κ _ _ => connStepD_of_c1_min2 (h ι κ)

/-- **The Bruhn–Rautenbach conjecture from the remaining 𝒞₁ step** (same hypothesis). -/
theorem brConjecture_of_c1Step'
    (h : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ] (A : ι → κ → ℕ) (R : Finset ι)
      (C : Finset κ), ZeroOneOn A R C → ¬ C4FreeOn A R C → IsConn A R C →
        ¬ IsMemberPartD A R C → ¬ IsFormerMemberPart A R C → HasLow A R C →
          NoContain A R C → R.card = C.card → (∀ v ∈ vset R C, 2 ≤ vdeg A R C v) →
            IHBelowD ι κ (gsize A R C) → IHBoundD A R C cStar) :
    BRConjecture :=
  brConjecture_of_theoremDet (theoremDet_of_c1Step' h)

end ABW
