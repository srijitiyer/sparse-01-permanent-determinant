import ABWDetRulesC4

/-!
# The P4\* rule for `|det|` in graph terms (Milestone 5)

The permanent's `ABWRulesCut` (the P4\* gadget for a real graph) for `|det|`. The configuration
`Cfg`, the endpoint factors `fac`, the bound `mult` of the outside pieces, `Ψ_Z` (`psiZ`) and the
outside potential (`rows_bound`, `psi_out_le`) are the permanent's, imported unchanged. Only the
exact side changes: `pm(Z - V(U))` becomes `|det (Z - V(U))|`.

* `Cfg.detZ`, `Cfg.termD`, `Cfg.gadgetD`: the gadget with `|det (Z - V(U))|`. Since
  `|det| ≤ pm`, `Cfg.gadgetD_le_gadget`: the determinant gadget is at most the permanent one.
* `Det.cut_rule_gadget`: **the P4\* rule for `|det|`**, from the cut inequality `detAbsSub_cut`.
  `Det.cut_rule_gadget'` takes the permanent gadget value instead.
* The frame tools of the permanent gadget, for `gadgetD`: `Cfg.gadgetD_le_cap` (endpoint degrees
  capped at 6), `push_gadgetD` (injective reindexing, through `detAbsSub_map`) and
  `transpose_gadgetD`. Each is derived from the permanent lemma: a term is
  `pm(Z - V(U)) · F(U)` with a factor `F(U)` that does not depend on the exact side, and
  `|det (Z - V(U))| = 0` whenever `pm(Z - V(U)) = 0`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

/-! ### Reindexing `|det|` -/

section Map

variable {ι κ ι' κ' : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ']

/-- **`|det|` under injective reindexing** (as `Cut.permSub_map`). -/
theorem detAbsSub_map (A : ι → κ → ℕ) (φ : ι' ↪ ι) (χ : κ' ↪ κ) (R : Finset ι')
    (C : Finset κ') :
    detAbsSub A (R.map φ) (C.map χ) = detAbsSub (fun x y => A (φ x) (χ y)) R C := by
  by_cases h : R.card = C.card
  · rw [detAbsSub_eq_absDet _ R.equivFin.symm ((finCongr h).trans C.equivFin.symm),
      detAbsSub_eq_absDet A (R.equivFin.symm.trans (Cut.mapEquivFinset R φ))
        (((finCongr h).trans C.equivFin.symm).trans (Cut.mapEquivFinset C χ))]
    rfl
  · rw [detAbsSub_of_card_ne _ h, detAbsSub_of_card_ne]
    rwa [card_map, card_map]

end Map

namespace Cut

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

namespace Cfg

variable (c : Cfg ι κ)

/-- `|det (Z - V(U))|`. -/
noncomputable def detZ (U : Finset (ι × κ)) : ℕ :=
  detAbsSub c.A (c.ZR \ U.image Prod.fst) (c.ZC \ U.image Prod.snd)

/-- The part of a term that does not depend on the exact side: the endpoint factors and the bound
of the outside piece. -/
noncomputable def facMult (U : Finset (ι × κ)) : ℝ :=
  ((∏ i ∈ c.OR, c.facR U i) * ∏ j ∈ c.OC, c.facC U j) * c.mult U

/-- The term of `U` for `|det|`. -/
noncomputable def termD (U : Finset (ι × κ)) : ℝ :=
  (c.detZ U : ℝ) * ((∏ i ∈ c.OR, c.facR U i) * ∏ j ∈ c.OC, c.facC U j) * c.mult U

/-- **The determinant gadget value** `Σ_U |det (Z - V(U))| ∏ fac · mult U / (Ψ_Z c*)`. -/
noncomputable def gadgetD : ℝ := (∑ U ∈ c.matchings, c.termD U) / (c.psiZ * cStar)

theorem detZ_le_pmZ (U : Finset (ι × κ)) : c.detZ U ≤ c.pmZ U :=
  detAbsSub_le_permSub _ _ _

theorem facMult_nonneg (U : Finset (ι × κ)) : 0 ≤ c.facMult U :=
  mul_nonneg (c.facs_nonneg U) (c.mult_nonneg U)

theorem term_eq_mul (U : Finset (ι × κ)) : c.term U = (c.pmZ U : ℝ) * c.facMult U := by
  unfold term facMult; ring

theorem termD_eq_mul (U : Finset (ι × κ)) : c.termD U = (c.detZ U : ℝ) * c.facMult U := by
  unfold termD facMult; ring

theorem termD_nonneg (U : Finset (ι × κ)) : 0 ≤ c.termD U := by
  rw [termD_eq_mul]; exact mul_nonneg (Nat.cast_nonneg _) (c.facMult_nonneg U)

/-- The determinant term is at most the permanent term. -/
theorem termD_le_term (U : Finset (ι × κ)) : c.termD U ≤ c.term U := by
  rw [termD_eq_mul, term_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast c.detZ_le_pmZ U) (c.facMult_nonneg U)

/-- **The determinant gadget is at most the permanent gadget.** -/
theorem gadgetD_le_gadget : c.gadgetD ≤ c.gadget := by
  unfold gadgetD gadget
  exact div_le_div_of_nonneg_right (sum_le_sum fun U _ => c.termD_le_term U)
    (mul_pos c.psiZ_pos cStar_pos).le

/-- **Transfer from the permanent terms.** If two configurations have the same exact values
(`pm` and `|det|`) at `U`, `U'` and the permanent terms compare, so do the determinant terms. -/
theorem termD_le_of_term_le {ι' κ' : Type*} [DecidableEq ι'] [DecidableEq κ'] (c' : Cfg ι' κ')
    {U : Finset (ι × κ)} {U' : Finset (ι' × κ')} (hpm : c.pmZ U = c'.pmZ U')
    (hdet : c.detZ U = c'.detZ U') (h : c.term U ≤ c'.term U') : c.termD U ≤ c'.termD U' := by
  rw [termD_eq_mul, termD_eq_mul, ← hdet]
  rcases Nat.eq_zero_or_pos (c.pmZ U) with h0 | hpos
  · have : c.detZ U = 0 := Nat.eq_zero_of_le_zero (h0 ▸ c.detZ_le_pmZ U)
    rw [this, Nat.cast_zero, zero_mul, zero_mul]
  · rw [term_eq_mul, term_eq_mul, ← hpm] at h
    have hF : c.facMult U ≤ c'.facMult U' :=
      le_of_mul_le_mul_left h (by exact_mod_cast hpos)
    exact mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg _)

/-- Equality version of `termD_le_of_term_le`. -/
theorem termD_eq_of_term_eq {ι' κ' : Type*} [DecidableEq ι'] [DecidableEq κ'] (c' : Cfg ι' κ')
    {U : Finset (ι × κ)} {U' : Finset (ι' × κ')} (hpm : c.pmZ U = c'.pmZ U')
    (hdet : c.detZ U = c'.detZ U') (h : c.term U = c'.term U') : c.termD U = c'.termD U' :=
  le_antisymm (c.termD_le_of_term_le c' hpm hdet h.le)
    (c'.termD_le_of_term_le c hpm.symm hdet.symm h.ge)

/-- **Capping the endpoint degrees at 6 does not decrease a determinant term** (from
`Cfg.term_le_cap`). -/
theorem termD_le_cap (hR : ∀ i ∈ c.OR, c.cR i + c.nR i ≤ 3)
    (hC : ∀ j ∈ c.OC, c.cC j + c.nC j ≤ 3) (U : Finset (ι × κ)) : c.termD U ≤ c.cap.termD U :=
  c.termD_le_of_term_le c.cap rfl rfl (c.term_le_cap hR hC U)

/-- **The determinant gadget does not decrease when the endpoint degrees are capped at 6.** -/
theorem gadgetD_le_cap (hR : ∀ i ∈ c.OR, c.cR i + c.nR i ≤ 3)
    (hC : ∀ j ∈ c.OC, c.cC j + c.nC j ≤ 3) : c.gadgetD ≤ c.cap.gadgetD := by
  unfold gadgetD
  exact div_le_div_of_nonneg_right (sum_le_sum fun U _ => c.termD_le_cap hR hC U)
    (mul_pos c.psiZ_pos cStar_pos).le

end Cfg

/-! ### Invariance under reindexing and transposition -/

section Push

variable {ι' κ' : Type*} [DecidableEq ι'] [DecidableEq κ'] (c' : Cfg ι' κ') (φ : ι' ↪ ι)
  (χ : κ' ↪ κ) (A : ι → κ → ℕ) (dR : ι → ℕ) (dC : κ → ℕ)

theorem push_pmZ (hA : ∀ x y, A (φ x) (χ y) = c'.A x y) (U : Finset (ι' × κ')) :
    (c'.push φ χ A dR dC).pmZ (U.map (φ.prodMap χ)) = c'.pmZ U := by
  simp only [Cfg.pmZ, Cfg.push, image_fst_map, image_snd_map, map_sdiff', permSub_map]
  exact permSub_congr fun x _ y _ => hA x y

theorem push_detZ (hA : ∀ x y, A (φ x) (χ y) = c'.A x y) (U : Finset (ι' × κ')) :
    (c'.push φ χ A dR dC).detZ (U.map (φ.prodMap χ)) = c'.detZ U := by
  simp only [Cfg.detZ, Cfg.push, image_fst_map, image_snd_map, map_sdiff', detAbsSub_map]
  exact detAbsSub_congr fun x _ y _ => hA x y

theorem push_termD (hA : ∀ x y, A (φ x) (χ y) = c'.A x y)
    (hdR : ∀ x ∈ c'.OR, dR (φ x) = c'.dR x) (hdC : ∀ y ∈ c'.OC, dC (χ y) = c'.dC y)
    (U : Finset (ι' × κ')) :
    (c'.push φ χ A dR dC).termD (U.map (φ.prodMap χ)) = c'.termD U :=
  Cfg.termD_eq_of_term_eq _ c' (push_pmZ c' φ χ A dR dC hA U) (push_detZ c' φ χ A dR dC hA U)
    (push_term hA hdR hdC U)

/-- **The determinant gadget is invariant under injective reindexing.** -/
theorem push_gadgetD (hA : ∀ x y, A (φ x) (χ y) = c'.A x y)
    (hdR : ∀ x ∈ c'.OR, dR (φ x) = c'.dR x) (hdC : ∀ y ∈ c'.OC, dC (χ y) = c'.dC y) :
    (c'.push φ χ A dR dC).gadgetD = c'.gadgetD := by
  unfold Cfg.gadgetD
  rw [push_matchings c' φ χ A dR dC hA, sum_map, push_psiZ hA]
  congr 1
  exact sum_congr rfl fun U _ => push_termD c' φ χ A dR dC hA hdR hdC U

end Push

section Transpose

theorem transpose_detZ (c : Cfg ι κ) (U : Finset (ι × κ)) :
    c.transpose.detZ (U.map swapEmb) = c.detZ U := by
  simp only [Cfg.detZ, Cfg.transpose, image_fst_swap, image_snd_swap]
  exact detAbsSub_transpose c.A _ _

theorem transpose_pmZ (c : Cfg ι κ) (U : Finset (ι × κ)) :
    c.transpose.pmZ (U.map swapEmb) = c.pmZ U := by
  simp only [Cfg.pmZ, Cfg.transpose, image_fst_swap, image_snd_swap]
  exact permSub_transpose c.A _ _

theorem transpose_termD (c : Cfg ι κ) (U : Finset (ι × κ)) :
    c.transpose.termD (U.map swapEmb) = c.termD U :=
  Cfg.termD_eq_of_term_eq _ c (transpose_pmZ c U) (transpose_detZ c U) (transpose_term c U)

/-- **The determinant gadget is invariant under transposition.** -/
theorem transpose_gadgetD (c : Cfg ι κ) : c.transpose.gadgetD = c.gadgetD := by
  unfold Cfg.gadgetD
  rw [transpose_matchings, sum_map, transpose_psiZ]
  congr 1
  exact sum_congr rfl fun U _ => transpose_termD c U

end Transpose

end Cut

/-! ### The P4\* rule for `|det|` -/

namespace Det

open Cut

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- **The P4\* rule for `|det|` for a real graph** (as `ABW.Cut.cut_rule_gadget`).
`H = (RS ∪ RT, CS ∪ CT)` with the exact side `Z = (RS, CS)`; `OR ⊆ RT`, `OC ⊆ CT` contain every
outside vertex with a cut edge. If each outside piece `R - V(U)` satisfies the induction hypothesis
for `|det|` with a bound `B U ≤ mult U`, and the determinant gadget value is at most `β`, then
`|det H| ≤ β c* Ψ(H)`. -/
theorem cut_rule_gadget (A : ι → κ → ℕ) {RS RT OR : Finset ι} {CS CT OC : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) (hOR : OR ⊆ RT) (hOC : OC ⊆ CT)
    (h01 : ∀ e ∈ cutPairs RS RT CS CT, A e.1 e.2 ≤ 1)
    (hRT : ∀ i ∈ RT, i ∉ OR → ∀ z ∈ CS, A i z = 0)
    (hCT : ∀ j ∈ CT, j ∉ OC → ∀ z ∈ RS, A z j = 0) (B : Finset (ι × κ) → ℝ)
    (hB : ∀ U ∈ (realCfg A RS RT CS CT OR OC).matchings,
      B U ≤ (realCfg A RS RT CS CT OR OC).mult U)
    (hIH : ∀ U ∈ (realCfg A RS RT CS CT OR OC).matchings,
      IHBoundD A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) (B U))
    {β : ℝ} (hg : (realCfg A RS RT CS CT OR OC).gadgetD ≤ β) :
    IHBoundD A (RS ∪ RT) (CS ∪ CT) (β * cStar) := by
  set c := realCfg A RS RT CS CT OR OC with hc
  have hsub : c.edges ⊆ cutPairs RS RT CS CT := by
    intro e he
    simp only [hc, Cfg.edges, realCfg, mem_filter, cutPairs, mem_union, mem_product] at he ⊢
    rcases he.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, hOC h2⟩
    · exact Or.inr ⟨hOR h1, h2⟩
  -- 1. the cut inequality over the matchings of cut edges
  have hid : detAbsSub A (RS ∪ RT) (CS ∪ CT) ≤
      ∑ U ∈ c.matchings,
        c.detZ U * detAbsSub A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) := by
    refine (detAbsSub_cut A hR hC).trans (le_of_eq ?_)
    symm
    refine sum_subset_zero_on_sdiff ?_ ?_ ?_
    · intro U hU
      simp only [Cfg.matchings, mem_filter, mem_powerset] at hU ⊢
      exact ⟨hU.1.trans hsub, hU.2⟩
    · intro U hU
      simp only [Cfg.matchings, mem_sdiff, mem_filter, mem_powerset] at hU
      have : ¬ U ⊆ c.edges := fun h => hU.2 ⟨h, hU.1.2⟩
      obtain ⟨e, heU, hne⟩ := not_subset.mp this
      have hA : A e.1 e.2 = 0 := by
        by_contra hA
        exact hne (mem_cut_edges A hRT hCT (hU.1.1 heU) hA)
      rw [prod_eq_zero heU hA, zero_mul]
    · intro U hU
      have hU' : U ⊆ c.edges := (mem_powerset.mp (mem_filter.mp hU).1)
      have h1 : ∏ e ∈ U, A e.1 e.2 = 1 := prod_eq_one fun e he => by
        have := hU' he
        simp only [hc, Cfg.edges, realCfg, mem_filter] at this
        have := h01 e (hsub (hU' he)); omega
      rw [h1, one_mul]; rfl
  -- 2. `Ψ(H) = Ψ_Z Ψ_R^H`
  set PO := μ ^ (RT.card + CT.card) * ((∏ i ∈ RT, ψ (rdeg A (CS ∪ CT) i)) *
    ∏ j ∈ CT, ψ (cdeg A (RS ∪ RT) j)) with hPO
  have hPsi : Psi A (RS ∪ RT) (CS ∪ CT) = c.psiZ * PO := by
    have ezR : ∀ z ∈ RS, c.zdR z = rdeg A (CS ∪ CT) z := by
      intro z hz
      rw [rdeg_union_disj A hC]
      simp only [hc, realCfg, Cfg.zdR, rdeg]
      congr 1
      congr 1; ext j; simp only [mem_filter]; constructor
      · rintro ⟨hj, hA⟩; exact ⟨hOC hj, hA⟩
      · rintro ⟨hj, hA⟩
        by_cases hjO : j ∈ OC
        · exact ⟨hjO, hA⟩
        · exact absurd (hCT j hj hjO z hz) hA
    have ezC : ∀ z ∈ CS, c.zdC z = cdeg A (RS ∪ RT) z := by
      intro z hz
      rw [show cdeg A (RS ∪ RT) z = cdeg A RS z + cdeg A RT z from
        rdeg_union_disj (fun j i => A i j) hR z]
      simp only [hc, realCfg, Cfg.zdC, cdeg]
      congr 1
      congr 1; ext i; simp only [mem_filter]; constructor
      · rintro ⟨hi, hA⟩; exact ⟨hOR hi, hA⟩
      · rintro ⟨hi, hA⟩
        by_cases hiO : i ∈ OR
        · exact ⟨hiO, hA⟩
        · exact absurd (hRT i hi hiO z hz) hA
    simp only [hc, Cfg.psiZ, realCfg] at ezR ezC ⊢
    unfold Psi
    rw [prod_union hR, prod_union hC, card_union_of_disjoint hR, card_union_of_disjoint hC,
      prod_congr rfl (fun z hz => congrArg ψ (ezR z hz)),
      prod_congr rfl (fun z hz => congrArg ψ (ezC z hz)), hPO]
    ring
  -- 3. each term
  have hterm : ∀ U ∈ c.matchings,
      ((c.detZ U * detAbsSub A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) : ℕ) : ℝ) ≤
        PO * c.termD U := by
    intro U hU
    have hU' : U ⊆ c.edges := mem_powerset.mp (mem_filter.mp hU).1
    have hX : ∀ i ∈ U.image Prod.fst, i ∈ RT → i ∈ OR := by
      intro i hi hiT
      obtain ⟨e, he, rfl⟩ := mem_image.mp hi
      have := hU' he
      simp only [hc, Cfg.edges, realCfg, mem_filter, cutPairs, mem_union, mem_product] at this
      rcases this.1 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd hiT (disjoint_left.mp hR h1)
      · exact h1
    have hY : ∀ j ∈ U.image Prod.snd, j ∈ CT → j ∈ OC := by
      intro j hj hjT
      obtain ⟨e, he, rfl⟩ := mem_image.mp hj
      have := hU' he
      simp only [hc, Cfg.edges, realCfg, mem_filter, cutPairs, mem_union, mem_product] at this
      rcases this.1 with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · exact absurd hjT (disjoint_left.mp hC h2)
    have hout := psi_out_le A hR hC hOR hOC hRT hCT hX hY
    have hI := hIH U hU
    unfold IHBoundD at hI
    have hPpos := Psi_pos A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd)
    have hM := c.mult_nonneg U
    have hdz : (0 : ℝ) ≤ c.detZ U := Nat.cast_nonneg _
    push_cast
    calc (c.detZ U : ℝ) * (detAbsSub A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) : ℕ)
        ≤ c.detZ U * (B U * Psi A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd)) :=
          mul_le_mul_of_nonneg_left hI hdz
      _ ≤ c.detZ U * (c.mult U * (PO * ((∏ i ∈ OR, c.facR U i) * ∏ j ∈ OC, c.facC U j))) := by
          apply mul_le_mul_of_nonneg_left _ hdz
          exact mul_le_mul (hB U hU) hout hPpos.le hM
      _ = PO * c.termD U := by
          simp only [Cfg.termD, hc, realCfg]; ring
  -- 4. the sum
  unfold IHBoundD
  rw [hPsi]
  have hsum := sum_le_sum hterm
  push_cast at hsum
  have hg' : ∑ U ∈ c.matchings, c.termD U ≤ β * (c.psiZ * cStar) := by
    have hpos : 0 < c.psiZ * cStar := mul_pos c.psiZ_pos cStar_pos
    have := hg
    unfold Cfg.gadgetD at this
    rwa [div_le_iff₀ hpos] at this
  have hPO0 : 0 ≤ PO := by
    rw [hPO]
    exact mul_nonneg (pow_nonneg μ_pos.le _)
      (mul_nonneg (prod_nonneg fun _ _ => (ψ_pos _).le) (prod_nonneg fun _ _ => (ψ_pos _).le))
  calc ((detAbsSub A (RS ∪ RT) (CS ∪ CT) : ℕ) : ℝ)
      ≤ ∑ U ∈ c.matchings, (c.detZ U : ℝ) *
          (detAbsSub A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) : ℕ) := by
        exact_mod_cast hid
    _ ≤ ∑ U ∈ c.matchings, PO * c.termD U := hsum
    _ = PO * ∑ U ∈ c.matchings, c.termD U := (mul_sum _ _ _).symm
    _ ≤ PO * (β * (c.psiZ * cStar)) := mul_le_mul_of_nonneg_left hg' hPO0
    _ = β * cStar * (c.psiZ * PO) := by ring

/-- **The P4\* rule for `|det|` from the permanent gadget value** (`gadgetD ≤ gadget`). -/
theorem cut_rule_gadget' (A : ι → κ → ℕ) {RS RT OR : Finset ι} {CS CT OC : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) (hOR : OR ⊆ RT) (hOC : OC ⊆ CT)
    (h01 : ∀ e ∈ cutPairs RS RT CS CT, A e.1 e.2 ≤ 1)
    (hRT : ∀ i ∈ RT, i ∉ OR → ∀ z ∈ CS, A i z = 0)
    (hCT : ∀ j ∈ CT, j ∉ OC → ∀ z ∈ RS, A z j = 0) (B : Finset (ι × κ) → ℝ)
    (hB : ∀ U ∈ (realCfg A RS RT CS CT OR OC).matchings,
      B U ≤ (realCfg A RS RT CS CT OR OC).mult U)
    (hIH : ∀ U ∈ (realCfg A RS RT CS CT OR OC).matchings,
      IHBoundD A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) (B U))
    {β : ℝ} (hg : (realCfg A RS RT CS CT OR OC).gadget ≤ β) :
    IHBoundD A (RS ∪ RT) (CS ∪ CT) (β * cStar) :=
  cut_rule_gadget A hR hC hOR hOC h01 hRT hCT B hB hIH ((Cfg.gadgetD_le_gadget _).trans hg)

end Det

end ABW
