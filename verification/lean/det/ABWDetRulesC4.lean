import ABWDetRulesT12

/-!
# Rule lemmas for `|det|`, third part: the determinant-specific rules (Milestone 5)

The rules of the determinant proof that the permanent proof does not have (README, "Rule order"),
in the namespace `ABW.Det`:

* **R⊆, containment** (`containment_rule`, `step_containment`, `step_containment_col`). If
  `N(x) ⊆ N(y)` for two rows with `|N(x)| = a ≥ 2`, the child `contMat A x y` (the row `y`
  replaced by `y - x`) has the same `|det|` (`detAbsSub_contMat`). The bookkeeping:
  - `Psi_contMat_le`: `Ψ(child) ≤ θ₀^{2a} Ψ(H)` (the row `y` loses `a` edges, each column of
    `N(x)` loses one);
  - `card_comps_contMat_le`: **the child has at most two components**: the row `x` is unchanged,
    so every column of `N(x)` stays in the component of `x`, and every vertex reaches `x` or `y`
    (`contMat_reach_or`);
  - hence `|det H| ≤ hE² θ₀⁴ Ψ(H) ≤ 0.779 Ψ(H) ≤ c* Ψ(H)` (`hE_θ₀_sq_sq_le`), even when both
    components are members of `E_det`. (The README counts `≤ a + 1` components, giving
    `hE^{a+1} θ₀^{2a} ≤ 0.8593`; the two-component bound is sharper and the same row as C1.)
* **C1, the cut-vertex rule** (`CutRow.term_le`, `step_cutRow`, `step_cutVertex`): the
  permanent's `ABWStepCV` with the inequality `CutRow.detAbsSub_le` in place of the identity; no
  `C₄`-freeness.
* **The 4-cycle rule** (`detAbsSub_le_c4`, `Psi_c4_child`, `c4_rule`): for 0-1 rows `r₁ ≠ r₂`,
  `|det H| ≤ Σ_{c ∈ N(r₁) Δ N(r₂)} |det (H - r₂ - c)|` (subtract `r₁` from `r₂`, expand `r₂`), with
  `Ψ(H - r₂ - c) = Ψ(H) · vTerm H r₂ c` for adjacent and non-adjacent pairs alike
  (`Psi_erase_two`).
  **In class 𝒞₂** (`c4_rule_c2`, where the determinant proof uses the rule): with all degrees
  `≥ 3` and `r ≤ θ₀`, each adjacent child costs `≤ μ⁻² θ₀^{2d-2}` and each non-adjacent one
  `≤ μ⁻² θ₀^{2d}` (`d = deg r₂`), so with children without member components
  `|det H| ≤ μ⁻² (a θ₀^{2d-2} + b θ₀^{2d}) Ψ(H)`, `a = |N(r₂) - N(r₁)|`, `b = |N(r₁) - N(r₂)|`.
  **The GOOD region** (`C4GoodCounts`, `c4_factor_good`, `c4_rule_good`): all eight GOOD triples
  of the README close with factor `≤ 0.8` (worst `(4,6,3)`: `0.79155`).
* **Rule V** (`detAbsSub_ruleV`, `ruleV_rule`): a 2-vertex cut `{r, c}` with a balanced side `Z`
  computed exactly: `|det G| ≤ |det Z| |det (Y + r + c)| + |det (Z + r + c)°| |det Y|`.
* **Child bounds without member components** (`bPrimeD_le_one_of_noMember`,
  `bPrimeD_le_cStar_of_noMember`, `bPrimeD_le_cb_of_noMember`) and `h_det(K₂) = μ⁻²θ⁻⁴`
  (`bCompD_K2`), the `|det|` versions of the permanent's `ABWStepC2`/`ABWStepP6Res` lemmas.

Not here: the 4-cycle children with member components (Rule V, `c4fin_c2`) and the Rule V factor
(the closure `vcut_c2`); `c4_rule` and `ruleV_rule` take their local factor as a hypothesis.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

namespace Det

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-! ### Child bounds without member components -/

section NoMember

variable {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}

/-- Without member components of `E_det`, `b′ ≤ 1`. -/
theorem bPrimeD_le_one_of_noMember (h : ∀ Y ∈ comps A R C, ¬ IsMemberPartD A Y.1 Y.2) :
    bPrimeD A R C ≤ 1 := by
  unfold bPrimeD
  calc ∏ Y ∈ comps A R C, bCompD A Y.1 Y.2 ≤ ∏ _Y ∈ comps A R C, (1 : ℝ) :=
        prod_le_prod (fun Y _ => bCompD_nonneg) fun Y hY => by
          rw [bCompD_of_not_member (h Y hY)]; exact classBound_le_one
    _ = 1 := prod_const_one

/-- Without member components of `E_det`, a graph with a vertex of degree `≤ 2` has `b′ ≤ c*`. -/
theorem bPrimeD_le_cStar_of_noMember (h : ∀ Y ∈ comps A R C, ¬ IsMemberPartD A Y.1 Y.2)
    (hlow : HasLow A R C) : bPrimeD A R C ≤ cStar := by
  obtain ⟨v, hv, hYlow⟩ : ∃ v ∈ vset R C, HasLow A (compR A R C v) (compC A R C v) := by
    rcases hlow with ⟨i, hi, hd⟩ | ⟨j, hj, hd⟩
    · exact ⟨.inl i, inl_mem_disjSum.mpr hi,
        Or.inl ⟨i, mem_compR.mpr ⟨hi, GReach.rfl' _⟩, by rw [rdeg_comp hi]; exact hd⟩⟩
    · exact ⟨.inr j, inr_mem_disjSum.mpr hj,
        Or.inr ⟨j, mem_compC.mpr ⟨hj, GReach.rfl' _⟩, by rw [cdeg_comp hj]; exact hd⟩⟩
  have hY : (compR A R C v, compC A R C v) ∈ comps A R C := mem_comps.mpr ⟨v, hv, rfl⟩
  unfold bPrimeD
  rw [← mul_prod_erase _ _ hY]
  have h1 : bCompD A (compR A R C v) (compC A R C v) = cStar := by
    rw [bCompD_of_not_member (h _ hY)]; unfold classBound; rw [if_pos hYlow]
  have h2 : ∏ Z ∈ (comps A R C).erase (compR A R C v, compC A R C v), bCompD A Z.1 Z.2 ≤ 1 :=
    calc _ ≤ ∏ _Z ∈ (comps A R C).erase (compR A R C v, compC A R C v), (1 : ℝ) :=
          prod_le_prod (fun Z _ => bCompD_nonneg) fun Z hZ => by
            rw [bCompD_of_not_member (h Z (mem_of_mem_erase hZ))]; exact classBound_le_one
      _ = 1 := prod_const_one
  rw [h1]
  calc cStar * ∏ Z ∈ (comps A R C).erase (compR A R C v, compC A R C v), bCompD A Z.1 Z.2
      ≤ cStar * 1 := mul_le_mul_of_nonneg_left h2 cStar_pos.le
    _ = cStar := mul_one _

/-- **The class bound of a child without member components of `E_det`**: `b′ ≤ cb l` when an
entry `≤ 3` of `l` gives a vertex of degree `≤ 2` in the child. -/
theorem bPrimeD_le_cb_of_noMember (h : ∀ Y ∈ comps A R C, ¬ IsMemberPartD A Y.1 Y.2)
    (l : List ℕ) (hl : (∃ d ∈ l, d ≤ 3) → HasLow A R C) : bPrimeD A R C ≤ cb l := by
  unfold cb
  split_ifs with hany
  · obtain ⟨d, hd, hd3⟩ := List.any_eq_true.mp hany
    exact bPrimeD_le_cStar_of_noMember h (hl ⟨d, hd, of_decide_eq_true hd3⟩)
  · exact bPrimeD_le_one_of_noMember h

/-- `K₂` is a member part of `E_det`. -/
theorem isMemberPartD_K2 {x : ι} {y : κ} (hxy : A x y = 1) : IsMemberPartD A {x} {y} := by
  refine ⟨1, ⟨fun _ => ⟨x, mem_singleton_self x⟩, fun _ => 0, fun _ => Subsingleton.elim _ _,
      fun ⟨i, hi⟩ => by rw [mem_singleton] at hi; subst hi; rfl⟩,
    ⟨fun _ => ⟨y, mem_singleton_self y⟩, fun _ => 0, fun _ => Subsingleton.elim _ _,
      fun ⟨j, hj⟩ => by rw [mem_singleton] at hj; subst hj; rfl⟩,
    E01, by simp [membersDetOfSize], id, id, false, Function.injective_id,
    Function.injective_id, fun i j => ?_⟩
  fin_cases i; fin_cases j
  simp [E01, hxy]

/-- **`h_det(K₂) = μ⁻²θ⁻⁴`**, the bound of a `K₂` component (as `ABW.bComp_K2`). -/
theorem bCompD_K2 {x : ι} {y : κ} (hxy : A x y = 1) : bCompD A {x} {y} = (μ ^ 2 * θ ^ 4)⁻¹ := by
  rw [bCompD_of_member (isMemberPartD_K2 hxy)]
  have hdet : detAbsSub A {x} {y} = 1 := by
    rw [detAbsSub_of_row_single A (mem_singleton_self x) (mem_singleton_self y)
      (fun c hc hne => absurd (mem_singleton.mp hc) hne), hxy, one_mul, erase_singleton,
      erase_singleton, detAbsSub_empty]
  have hr : rdeg A {y} x = 1 := by
    unfold rdeg; rw [filter_singleton, if_pos (by rw [hxy]; norm_num), card_singleton]
  have hc : cdeg A {x} y = 1 := by
    unfold cdeg; rw [filter_singleton, if_pos (by rw [hxy]; norm_num), card_singleton]
  have hΨ : Psi A {x} {y} = μ ^ 2 * θ ^ 4 := by
    unfold Psi
    rw [card_singleton, card_singleton, prod_singleton, prod_singleton, hr, hc, ψ_one]
    ring
  rw [hdet, hΨ]; push_cast; rw [one_div]

end NoMember

/-! ### R⊆: containment -/

section Containment

variable {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {x y : ι}

/-- **In the containment child every vertex reaches `x` or `y`.** Follow a path of `H` from `y`:
an edge of `H` missing in the child is an edge `y j` with `A y j ≤ A x j`, so `j ∼ x` in the
child (the row `x` is unchanged). -/
theorem contMat_reach_or (hx : x ∈ R) (hxy : x ≠ y) :
    ∀ w, GReach A R C (.inl y) w →
      GReach (contMat A x y) R C (.inl x) w ∨ GReach (contMat A x y) R C (.inl y) w := by
  intro w hw
  induction hw with
  | refl => exact Or.inr (GReach.rfl' _)
  | @tail b w' _ hadj ih =>
    cases b with
    | inl i =>
      cases w' with
      | inl _ => exact (hadj : False).elim
      | inr j =>
        obtain ⟨hi, hj, hA⟩ := hadj
        by_cases hA' : contMat A x y i j ≠ 0
        · have hadj' : GAdj (contMat A x y) R C (.inl i) (.inr j) := ⟨hi, hj, hA'⟩
          rcases ih with h | h
          · exact Or.inl (h.tail hadj')
          · exact Or.inr (h.tail hadj')
        · push_neg at hA'
          have hiy : i = y := by
            by_contra hne
            unfold contMat at hA'
            rw [if_neg hne] at hA'
            exact hA hA'
          rw [hiy] at hA hA'
          have hxj : A x j ≠ 0 := by
            unfold contMat at hA'
            rw [if_pos rfl] at hA'
            omega
          have hadj' : GAdj (contMat A x y) R C (.inl x) (.inr j) := by
            refine ⟨hx, hj, ?_⟩
            unfold contMat
            rw [if_neg hxy]
            exact hxj
          exact Or.inl (Relation.ReflTransGen.single hadj')
    | inr j =>
      cases w' with
      | inr _ => exact (hadj : False).elim
      | inl i =>
        obtain ⟨hi, hj, hA⟩ := hadj
        by_cases hiy : i = y
        · rw [hiy]; exact Or.inr (GReach.rfl' _)
        · have hadj' : GAdj (contMat A x y) R C (.inr j) (.inl i) := by
            refine ⟨hi, hj, ?_⟩
            unfold contMat
            rw [if_neg hiy]
            exact hA
          rcases ih with h | h
          · exact Or.inl (h.tail hadj')
          · exact Or.inr (h.tail hadj')

/-- **The containment child of a connected graph has at most two components** (those of `x` and
`y`). -/
theorem card_comps_contMat_le (hconn : IsConn A R C) (hx : x ∈ R) (hy : y ∈ R) (hxy : x ≠ y) :
    (comps (contMat A x y) R C).card ≤ 2 := by
  have hsub : comps (contMat A x y) R C ⊆
      {(compR (contMat A x y) R C (.inl x), compC (contMat A x y) R C (.inl x)),
        (compR (contMat A x y) R C (.inl y), compC (contMat A x y) R C (.inl y))} := by
    intro Y hY
    obtain ⟨v, hv, rfl⟩ := mem_comps.mp hY
    have hyv : (.inl y : ι ⊕ κ) ∈ vset R C := inl_mem_disjSum.mpr hy
    rcases contMat_reach_or hx hxy v (hconn.2 _ hyv v hv) with h | h
    · obtain ⟨e1, e2⟩ := comp_eq_of_reach h
      rw [← e1, ← e2]; exact mem_insert_self _ _
    · obtain ⟨e1, e2⟩ := comp_eq_of_reach h
      rw [← e1, ← e2]; exact mem_insert_of_mem (mem_singleton_self _)
  exact (card_le_card hsub).trans card_le_two

/-- **The potential of the containment child**: `Ψ(child) ≤ Ψ(H) θ₀^{2a}`, `a = |N(x)|`. The row
`y` loses the `a` edges to `N(x)`; each column of `N(x)` loses its edge to `y`; nothing else
changes. -/
theorem Psi_contMat_le (h01 : ZeroOneOn A R C) (hx : x ∈ R) (hy : y ∈ R)
    (hsub : ∀ j ∈ C, A x j ≤ A y j) :
    Psi (contMat A x y) R C ≤ Psi A R C * θ₀ ^ (2 * rdeg A C x) := by
  have hθ₀ := θ₀_pos
  have hμ := μ_pos
  -- the entries of the child
  have e_ne : ∀ i, i ≠ y → ∀ j, contMat A x y i j = A i j := fun i hi j => by
    unfold contMat; rw [if_neg hi]
  have e_y : ∀ j ∈ C, (contMat A x y y j ≠ 0 ↔ A y j ≠ 0 ∧ A x j = 0) := by
    intro j hj
    have h1 := h01 x hx j hj; have h2 := h01 y hy j hj; have h3 := hsub j hj
    unfold contMat; rw [if_pos rfl]; omega
  -- the rows
  have hr_ne : ∀ i, i ≠ y → rdeg (contMat A x y) C i = rdeg A C i := by
    intro i hi; unfold rdeg; congr 1; exact filter_congr fun j _ => by rw [e_ne i hi j]
  have hNx : C.filter (fun j => A x j ≠ 0) ⊆ C.filter (fun j => A y j ≠ 0) := by
    intro j hj
    rw [mem_filter] at hj ⊢
    exact ⟨hj.1, by have := hsub j hj.1; omega⟩
  have hNy : C.filter (fun j => contMat A x y y j ≠ 0) =
      C.filter (fun j => A y j ≠ 0) \ C.filter (fun j => A x j ≠ 0) := by
    ext j
    simp only [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hj, h⟩
      have h' := (e_y j hj).mp h
      exact ⟨⟨hj, h'.1⟩, fun h'' => h''.2 h'.2⟩
    · rintro ⟨⟨hj, h1⟩, h2⟩
      refine ⟨hj, (e_y j hj).mpr ⟨h1, ?_⟩⟩
      by_contra h
      exact h2 ⟨hj, h⟩
  have hr_y : rdeg (contMat A x y) C y = rdeg A C y - rdeg A C x := by
    unfold rdeg
    rw [hNy, card_sdiff hNx]
  have hle_y : rdeg A C x ≤ rdeg A C y := card_le_card hNx
  -- the columns
  have hc : ∀ j ∈ C, cdeg (contMat A x y) R j = cdeg A R j - (if A x j ≠ 0 then 1 else 0) ∧
      (if A x j ≠ 0 then 1 else 0) ≤ cdeg A R j := by
    intro j hj
    by_cases hxj : A x j ≠ 0
    · rw [if_pos hxj]
      have hyj : A y j ≠ 0 := by have := hsub j hj; omega
      have hset : R.filter (fun i => contMat A x y i j ≠ 0) =
          (R.filter fun i => A i j ≠ 0).erase y := by
        ext i
        simp only [mem_filter, mem_erase]
        constructor
        · rintro ⟨hi, h⟩
          by_cases hiy : i = y
          · rw [hiy] at h; exact absurd ((e_y j hj).mp h).2 hxj
          · exact ⟨hiy, hi, by rwa [e_ne i hiy] at h⟩
        · rintro ⟨hiy, hi, h⟩
          exact ⟨hi, by rwa [e_ne i hiy]⟩
      have hmem : y ∈ R.filter (fun i => A i j ≠ 0) := mem_filter.mpr ⟨hy, hyj⟩
      refine ⟨?_, card_pos.mpr ⟨y, hmem⟩⟩
      unfold cdeg
      rw [hset, card_erase_of_mem hmem]
    · rw [if_neg hxj]
      refine ⟨?_, Nat.zero_le _⟩
      rw [Nat.sub_zero]
      unfold cdeg
      congr 1
      refine filter_congr fun i _ => ?_
      by_cases hiy : i = y
      · rw [hiy, e_y j hj]; push_neg at hxj; simp [hxj]
      · rw [e_ne i hiy]
  -- the products
  have hrows : ∏ i ∈ R, ψ (rdeg (contMat A x y) C i) ≤
      (∏ i ∈ R, ψ (rdeg A C i)) * θ₀ ^ rdeg A C x := by
    rw [← mul_prod_erase R _ hy, ← mul_prod_erase R (fun i => ψ (rdeg A C i)) hy,
      prod_congr rfl (fun i hi => by rw [hr_ne i (ne_of_mem_erase hi)]), hr_y]
    have := Cut.ψ_sub_le hle_y
    have hp : 0 ≤ ∏ i ∈ R.erase y, ψ (rdeg A C i) := prod_nonneg fun _ _ => (ψ_pos _).le
    calc ψ (rdeg A C y - rdeg A C x) * ∏ i ∈ R.erase y, ψ (rdeg A C i)
        ≤ (ψ (rdeg A C y) * θ₀ ^ rdeg A C x) * ∏ i ∈ R.erase y, ψ (rdeg A C i) :=
          mul_le_mul_of_nonneg_right this hp
      _ = _ := by ring
  have hcols : ∏ j ∈ C, ψ (cdeg (contMat A x y) R j) ≤
      (∏ j ∈ C, ψ (cdeg A R j)) * θ₀ ^ rdeg A C x := by
    have hterm : ∀ j ∈ C, ψ (cdeg (contMat A x y) R j) ≤
        ψ (cdeg A R j) * θ₀ ^ (if A x j ≠ 0 then 1 else 0) := by
      intro j hj
      rw [(hc j hj).1]
      exact Cut.ψ_sub_le (hc j hj).2
    calc ∏ j ∈ C, ψ (cdeg (contMat A x y) R j)
        ≤ ∏ j ∈ C, ψ (cdeg A R j) * θ₀ ^ (if A x j ≠ 0 then 1 else 0) :=
          prod_le_prod (fun j _ => (ψ_pos _).le) hterm
      _ = (∏ j ∈ C, ψ (cdeg A R j)) * θ₀ ^ rdeg A C x := by
          rw [prod_mul_distrib, prod_pow_eq_pow_sum]
          congr 2
          unfold rdeg
          rw [card_filter]
  unfold Psi
  have hR0 : 0 ≤ ∏ i ∈ R, ψ (rdeg (contMat A x y) C i) := prod_nonneg fun _ _ => (ψ_pos _).le
  have hC0 : 0 ≤ ∏ j ∈ C, ψ (cdeg A R j) := prod_nonneg fun _ _ => (ψ_pos _).le
  calc μ ^ (R.card + C.card) * ((∏ i ∈ R, ψ (rdeg (contMat A x y) C i)) *
        ∏ j ∈ C, ψ (cdeg (contMat A x y) R j))
      ≤ μ ^ (R.card + C.card) * (((∏ i ∈ R, ψ (rdeg A C i)) * θ₀ ^ rdeg A C x) *
          ((∏ j ∈ C, ψ (cdeg A R j)) * θ₀ ^ rdeg A C x)) := by
        have hR1 : 0 ≤ (∏ i ∈ R, ψ (rdeg A C i)) * θ₀ ^ rdeg A C x :=
          mul_nonneg (prod_nonneg fun _ _ => (ψ_pos _).le) (pow_nonneg hθ₀.le _)
        exact mul_le_mul_of_nonneg_left (mul_le_mul hrows hcols
          (prod_nonneg fun _ _ => (ψ_pos _).le) hR1) (pow_nonneg hμ.le _)
    _ = μ ^ (R.card + C.card) * ((∏ i ∈ R, ψ (rdeg A C i)) * ∏ j ∈ C, ψ (cdeg A R j)) *
          θ₀ ^ (2 * rdeg A C x) := by rw [two_mul, pow_add]; ring

/-- **The containment rule R⊆.** `x ≠ y` are rows of a connected 0-1 graph with `N(x) ⊆ N(y)` and
`|N(x)| ≥ 2`. If the child `contMat A x y` satisfies Theorem B for `|det|` (bound `b′(child)`),
then `|det H| ≤ c* Ψ(H)`: `|det H| = |det child| ≤ hE² Ψ(child) ≤ hE² θ₀⁴ Ψ(H)`, even when both
components of the child are members. -/
theorem containment_rule (h01 : ZeroOneOn A R C) (hconn : IsConn A R C) (hx : x ∈ R)
    (hy : y ∈ R) (hxy : x ≠ y) (hsub : ∀ j ∈ C, A x j ≤ A y j) (ha : 2 ≤ rdeg A C x)
    (hIH : IHBoundD (contMat A x y) R C (bPrimeD (contMat A x y) R C)) :
    IHBoundD A R C cStar := by
  have hdet := detAbsSub_contMat hx hy hxy hsub
  have hb := bPrimeD_le_pow (h01.contMat x y)
  have hc := card_comps_contMat_le hconn hx hy hxy
  have hP := Psi_contMat_le h01 hx hy hsub
  have hθ₀ := θ₀_pos
  have hθ₀1 : θ₀ ≤ 1 := θ₀_le_one
  have hE1 : (1 : ℝ) ≤ hE := Cut.one_le_hE
  have hPH := Psi_pos A R C
  have hb2 : bPrimeD (contMat A x y) R C ≤ hE ^ 2 := hb.trans (pow_le_pow_right₀ hE1 hc)
  have hθ4 : θ₀ ^ (2 * rdeg A C x) ≤ θ₀ ^ 4 := pow_le_pow_of_le_one hθ₀.le hθ₀1 (by omega)
  unfold IHBoundD at hIH ⊢
  rw [← hdet]
  calc ((detAbsSub (contMat A x y) R C : ℕ) : ℝ)
      ≤ bPrimeD (contMat A x y) R C * Psi (contMat A x y) R C := hIH
    _ ≤ hE ^ 2 * (Psi A R C * θ₀ ^ 4) :=
        mul_le_mul hb2 (hP.trans (mul_le_mul_of_nonneg_left hθ4 hPH.le))
          (Psi_pos _ _ _).le (by positivity)
    _ = (hE * θ₀ ^ 2) ^ 2 * Psi A R C := by ring
    _ ≤ cStar * Psi A R C := mul_le_mul_of_nonneg_right hE_θ₀_sq_sq_le hPH.le

/-- **R⊆ in the induction** (rows): a connected 0-1 graph with rows `x ≠ y`, `N(x) ⊆ N(y)`,
`|N(x)| ≥ 2` satisfies `|det H| ≤ c* Ψ(H)`, given Theorem B for `|det|` below its size. -/
theorem step_containment (h01 : ZeroOneOn A R C) (hconn : IsConn A R C)
    (IH : IHBelowD ι κ (gsize A R C)) (hx : x ∈ R) (hy : y ∈ R) (hxy : x ≠ y)
    (hsub : ∀ j ∈ C, A x j ≤ A y j) (ha : 2 ≤ rdeg A C x) : IHBoundD A R C cStar := by
  obtain ⟨j₀, hj₀⟩ : (C.filter fun j => A x j ≠ 0).Nonempty :=
    card_pos.mp (by unfold rdeg at ha; omega)
  obtain ⟨hj₀C, hA⟩ := mem_filter.mp hj₀
  exact containment_rule h01 hconn hx hy hxy hsub ha (IH.contMat h01 hy hsub hj₀C hA)

/-- **R⊆ in the induction** (columns), by transposition. -/
theorem step_containment_col (h01 : ZeroOneOn A R C) (hconn : IsConn A R C)
    (IH : IHBelowD ι κ (gsize A R C)) {x y : κ} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y)
    (hsub : ∀ i ∈ R, A i x ≤ A i y) (ha : 2 ≤ cdeg A R x) : IHBoundD A R C cStar := by
  have IH' : IHBelowD κ ι (gsize (fun j i => A i j) C R) := by
    rw [gsize_transpose]; exact IH.transpose
  exact IHBoundD_transpose.1 (step_containment (A := fun j i => A i j) h01.transpose
    hconn.transpose IH' hx hy hxy hsub ha)

end Containment

/-! ### C1: the cut-vertex rule -/

section CutVertex

variable {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}
variable {v : ι} {RS RT : Finset ι} {CS CT : Finset κ}

/-- **One term of the cut-vertex inequality** for `|det|`: `|det (S + v)| |det T| ≤ c* Ψ(H)`, as
`ABW.CutRow.term_le` (no `C₄`-freeness: the induction hypothesis is Theorem B for `|det|`). -/
theorem _root_.ABW.CutRow.term_leD (h01 : ZeroOneOn A R C) (hconn : IsConn A R C)
    (hnb : ¬ HasBridge A R C) (IH : IHBelowD ι κ (gsize A R C))
    (h : CutRow A R C v RS RT CS CT) :
    ((detAbsSub A (insert v RS) CS : ℕ) : ℝ) * (detAbsSub A RT CT : ℕ) ≤ cStar * Psi A R C := by
  set d := (CT.filter fun j => A v j ≠ 0).card with hd
  have hvS := h.v_not_mem_S
  have hvT := h.v_not_mem_T
  have hS₁R := h.insert_sub
  have hS₁C := h.CS_sub
  have hTR := h.T_sub
  have hTC := h.CT_sub
  -- a vertex of `T` is not in `S + v`
  obtain ⟨w, hwT⟩ := h.hTne
  have hwH : w ∈ vset R C := disjSum_mono hTR hTC hwT
  have hwS : w ∉ vset (insert v RS) CS := by
    intro hw
    cases w with
    | inl i =>
      have hiT : i ∈ RT := inl_mem_disjSum.mp hwT
      rcases mem_insert.mp (inl_mem_disjSum.mp hw) with e | hiS
      · exact hvT (e ▸ hiT)
      · exact disjoint_left.mp h.hR hiS hiT
    | inr j => exact disjoint_left.mp h.hC (inr_mem_disjSum.mp hw) (inr_mem_disjSum.mp hwT)
  have hvH : (.inl v : ι ⊕ κ) ∈ vset R C := inl_mem_disjSum.mpr h.hv
  have hvT' : (.inl v : ι ⊕ κ) ∉ vset RT CT := fun hh => hvT (inl_mem_disjSum.mp hh)
  -- the induction hypothesis on both sides
  have hlt₁ : gsize A (insert v RS) CS < gsize A R C := by
    refine gsize_lt hS₁R hS₁C ?_
    by_contra hne
    push_neg at hne
    exact hwS (by rw [hne.1, hne.2]; exact hwH)
  have hlt₂ : gsize A RT CT < gsize A R C :=
    gsize_lt hTR hTC (Or.inl fun e => hvT (e ▸ h.hv))
  have hIH₁ := IH A _ _ hlt₁ (h01.mono hS₁R hS₁C)
  have hIH₂ := IH A _ _ hlt₂ (h01.mono hTR hTC)
  -- the component counts
  have hb₁ : (edgeBdry A R C (insert v RS) CS).card ≤ d :=
    (card_le_card h.edgeBdry_S_sub).trans card_image_le
  have hb₂ : (edgeBdry A R C RT CT).card ≤ d :=
    (card_le_card h.edgeBdry_T_sub).trans card_image_le
  have c₁ := two_mul_card_comps_le hconn hnb hS₁R hS₁C hwH hwS
  have c₂ := two_mul_card_comps_le hconn hnb hTR hTC hvH hvT'
  have hd2 : 2 ≤ d := by
    obtain ⟨u, hu⟩ := h.hTne
    have := two_le_card_edgeBdry hconn hnb hTR hTC hu hvH hvT'
    omega
  have hB₁ := bPrimeD_le_pow (h01.mono hS₁R hS₁C)
  have hB₂ := bPrimeD_le_pow (h01.mono hTR hTC)
  have hPsi := h.Psi_le
  rw [← hd] at hPsi
  have hE1 : (1 : ℝ) ≤ hE := Cut.one_le_hE
  have hθ₀ := θ₀_pos
  have hP₁ := Psi_pos A (insert v RS) CS
  have hP₂ := Psi_pos A RT CT
  have hcount : (comps A (insert v RS) CS).card + (comps A RT CT).card ≤ d := by omega
  have hx : 0 ≤ hE * θ₀ ^ 2 := by positivity
  have hx1 : hE * θ₀ ^ 2 ≤ 1 := by
    have := Cut.θ₀_sq_mul_hE_le_one; linarith [mul_comm (θ₀ ^ 2) hE]
  unfold IHBoundD at hIH₁ hIH₂
  calc ((detAbsSub A (insert v RS) CS : ℕ) : ℝ) * (detAbsSub A RT CT : ℕ)
      ≤ (bPrimeD A (insert v RS) CS * Psi A (insert v RS) CS) *
          (bPrimeD A RT CT * Psi A RT CT) :=
        mul_le_mul hIH₁ hIH₂ (Nat.cast_nonneg _) (mul_nonneg bPrimeD_nonneg hP₁.le)
    _ = (bPrimeD A (insert v RS) CS * bPrimeD A RT CT) *
          (Psi A (insert v RS) CS * Psi A RT CT) := by ring
    _ ≤ (hE ^ (comps A (insert v RS) CS).card * hE ^ (comps A RT CT).card) *
          (Psi A R C * θ₀ ^ (2 * d)) :=
        mul_le_mul (mul_le_mul hB₁ hB₂ bPrimeD_nonneg (by positivity)) hPsi
          (mul_nonneg hP₁.le hP₂.le) (by positivity)
    _ ≤ hE ^ d * (Psi A R C * θ₀ ^ (2 * d)) := by
        rw [← pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hE1 hcount)
          (mul_nonneg (Psi_pos A R C).le (by positivity))
    _ = (hE * θ₀ ^ 2) ^ d * Psi A R C := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ (hE * θ₀ ^ 2) ^ 2 * Psi A R C :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx hx1 hd2) (Psi_pos A R C).le
    _ ≤ cStar * Psi A R C := mul_le_mul_of_nonneg_right hE_θ₀_sq_sq_le (Psi_pos A R C).le

/-- **The cut-vertex rule C1 at a row** for `|det|`: by `CutRow.detAbsSub_le`,
`|det H| ≤ |det (S + v)| |det T| + |det S| |det (T + v)|`, and one term vanishes by balance. -/
theorem step_cutRow (h01 : ZeroOneOn A R C) (hconn : IsConn A R C)
    (hnb : ¬ HasBridge A R C) (IH : IHBelowD ι κ (gsize A R C))
    (h : CutRow A R C v RS RT CS CT) : IHBoundD A R C cStar := by
  unfold IHBoundD
  refine (Nat.cast_le.mpr h.detAbsSub_le).trans ?_
  by_cases hc : (insert v RS).card = CS.card
  · have h0 : detAbsSub A RS CS = 0 := by
      refine detAbsSub_of_card_ne A ?_
      rw [card_insert_of_not_mem h.v_not_mem_S] at hc; omega
    rw [h0, zero_mul, add_zero, Nat.cast_mul]
    exact h.term_leD h01 hconn hnb IH
  · have h0 : detAbsSub A (insert v RS) CS = 0 := detAbsSub_of_card_ne A hc
    rw [h0, zero_mul, zero_add, Nat.cast_mul, mul_comm]
    exact h.symm.term_leD h01 hconn hnb IH

/-- **The cut-vertex rule C1** for `|det|`: a connected bridgeless graph with a cut vertex
satisfies `|det H| ≤ c* Ψ(H)`. -/
theorem step_cutVertex (h01 : ZeroOneOn A R C) (hconn : IsConn A R C)
    (hnb : ¬ HasBridge A R C) (IH : IHBelowD ι κ (gsize A R C)) (h : HasCutVertex A R C) :
    IHBoundD A R C cStar := by
  rcases h with ⟨v, RS, RT, CS, CT, h⟩ | ⟨v, RS, RT, CS, CT, h⟩
  · exact step_cutRow h01 hconn hnb IH h
  · exact IHBoundD_transpose.1 (step_cutRow h01.transpose hconn.transpose
      (fun h' => hnb (hasBridge_transpose.1 h')) (by rw [gsize_transpose]; exact IH.transpose) h)

end CutVertex

/-! ### The 4-cycle rule -/

section FourCycle

variable {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {r₁ r₂ : ι}

/-- **The 4-cycle expansion for 0-1 rows**: subtracting the row `r₁` from `r₂` and expanding along
`r₂`, `|det H| ≤ Σ_{c ∈ N(r₁) Δ N(r₂)} |det (H - r₂ - c)|` (`detAbsZ_le_rowDiff`; for 0-1 entries
`|A r₂ c - A r₁ c|` is `1` on the symmetric difference and `0` elsewhere). -/
theorem detAbsSub_le_c4 (h01 : ZeroOneOn A R C) (h₁ : r₁ ∈ R) (h₂ : r₂ ∈ R) (hne : r₁ ≠ r₂) :
    detAbsSub A R C ≤
      ∑ c ∈ C.filter (fun c => A r₁ c ≠ A r₂ c), detAbsSub A (R.erase r₂) (C.erase c) := by
  have h := detAbsZ_le_rowDiff (fun i j => (A i j : ℤ)) (C := C) h₁ h₂ hne
  change detAbsSub A R C ≤
    ∑ c ∈ C, ((A r₂ c : ℤ) - A r₁ c).natAbs * detAbsSub A (R.erase r₂) (C.erase c) at h
  refine h.trans (le_of_eq ?_)
  rw [sum_filter]
  refine sum_congr rfl fun c hc => ?_
  have a1 := h01 r₁ h₁ c hc
  have a2 := h01 r₂ h₂ c hc
  split_ifs with hd
  · have : ((A r₂ c : ℤ) - A r₁ c).natAbs = 1 := by omega
    rw [this, one_mul]
  · have : A r₁ c = A r₂ c := by push_neg at hd; exact hd
    rw [this, sub_self, Int.natAbs_zero, zero_mul]

/-- **The potential of a 4-cycle child** `H - r₂ - c` (adjacent or not):
`Ψ(H - r₂ - c) = Ψ(H) · vTerm H r₂ c` (`Psi_erase_two`). For `c ∉ N(r₂)` the product over the
other neighbours of `c` includes `r₁` (and all neighbours of `c`). -/
theorem Psi_c4_child (h₂ : r₂ ∈ R) {c : κ} (hc : c ∈ C) :
    Psi A (R.erase r₂) (C.erase c) = Psi A R C * vTerm A R C r₂ c := by
  rw [Psi_erase_two A h₂ hc, vTerm]

/-- **The 4-cycle rule** for `|det|`: with children `H - r₂ - c`, `c ∈ N(r₁) Δ N(r₂)`, bounded by
`B c`, and `Σ_c vTerm(c) B c ≤ b`, `|det H| ≤ b Ψ(H)`. -/
theorem c4_rule (h01 : ZeroOneOn A R C) (h₁ : r₁ ∈ R) (h₂ : r₂ ∈ R) (hne : r₁ ≠ r₂)
    (B : κ → ℝ) {b : ℝ}
    (hIH : ∀ c ∈ C.filter (fun c => A r₁ c ≠ A r₂ c), IHBoundD A (R.erase r₂) (C.erase c) (B c))
    (hfac : ∑ c ∈ C.filter (fun c => A r₁ c ≠ A r₂ c), vTerm A R C r₂ c * B c ≤ b) :
    IHBoundD A R C b := by
  refine IHBoundD.of_sum (C.filter (fun c => A r₁ c ≠ A r₂ c)) (fun _ => A) (fun _ => R.erase r₂)
    (fun c => C.erase c) (fun _ => 1) B ?_ (fun _ _ => zero_le_one) hIH ?_
  · have := (Nat.cast_le (α := ℝ)).mpr (detAbsSub_le_c4 h01 h₁ h₂ hne)
    push_cast at this
    simpa using this
  · have hP := Psi_pos A R C
    calc ∑ c ∈ C.filter (fun c => A r₁ c ≠ A r₂ c), 1 * B c * Psi A (R.erase r₂) (C.erase c)
        = ∑ c ∈ C.filter (fun c => A r₁ c ≠ A r₂ c), Psi A R C * (vTerm A R C r₂ c * B c) := by
          refine sum_congr rfl fun c hc => ?_
          rw [Psi_c4_child h₂ (mem_filter.mp hc).1]; ring
      _ = Psi A R C * ∑ c ∈ C.filter (fun c => A r₁ c ≠ A r₂ c), vTerm A R C r₂ c * B c := by
          rw [mul_sum]
      _ ≤ Psi A R C * b := mul_le_mul_of_nonneg_left hfac hP.le
      _ = b * Psi A R C := mul_comm _ _

/-! #### The 4-cycle rule in class 𝒞₂ and the GOOD region -/

/-- **`vTerm` with ends of degree `≥ 3`**: `1/ψ(d) = θ₀^{d-3}` and `r ≤ θ₀` give
`vTerm H v w ≤ μ⁻² θ₀^{(d_v - 3) + (d_w - 3) + |N(v) - w| + |N(w) - v|}`. -/
theorem vTerm_le_of_three {v : ι} {w : κ} (hdv : 3 ≤ rdeg A C v) (hdw : 3 ≤ cdeg A R w) :
    vTerm A R C v w ≤ μ⁻¹ ^ 2 * θ₀ ^ ((rdeg A C v - 3) + (cdeg A R w - 3) +
      ((C.erase w).filter (fun j => A v j ≠ 0)).card +
      ((R.erase v).filter (fun i => A i w ≠ 0)).card) := by
  have hθ₀ := θ₀_pos
  have p1 := prod_r_le_finset ((C.erase w).filter (fun j => A v j ≠ 0)) (cdeg A R)
  have p2 := prod_r_le_finset ((R.erase v).filter (fun i => A i w ≠ 0)) (rdeg A C)
  have e : μ⁻¹ ^ 2 / (ψ (rdeg A C v) * ψ (cdeg A R w)) =
      μ⁻¹ ^ 2 * (θ₀ ^ (rdeg A C v - 3) * θ₀ ^ (cdeg A R w - 3)) := by
    rw [div_eq_mul_inv, mul_inv, Cut.ψ_inv_of_ge hdv, Cut.ψ_inv_of_ge hdw]
  have h0 : 0 ≤ μ⁻¹ ^ 2 * (θ₀ ^ (rdeg A C v - 3) * θ₀ ^ (cdeg A R w - 3)) := by positivity
  unfold vTerm
  rw [e]
  calc μ⁻¹ ^ 2 * (θ₀ ^ (rdeg A C v - 3) * θ₀ ^ (cdeg A R w - 3)) *
        (∏ j ∈ (C.erase w).filter (fun j => A v j ≠ 0), r (cdeg A R j)) *
        ∏ i ∈ (R.erase v).filter (fun i => A i w ≠ 0), r (rdeg A C i)
      ≤ μ⁻¹ ^ 2 * (θ₀ ^ (rdeg A C v - 3) * θ₀ ^ (cdeg A R w - 3)) *
          θ₀ ^ ((C.erase w).filter (fun j => A v j ≠ 0)).card *
          θ₀ ^ ((R.erase v).filter (fun i => A i w ≠ 0)).card :=
        mul_le_mul (mul_le_mul_of_nonneg_left p1 h0) p2 (prod_r_nonneg' _ _)
          (mul_nonneg h0 (pow_nonneg hθ₀.le _))
    _ = _ := by rw [pow_add, pow_add, pow_add]; ring

/-- **The 4-cycle rule in class 𝒞₂.** Columns of degree `≥ 3`, the expanded row `r₂` of degree
`d ≥ 3`, children without member components (`B c ≤ 1`):
`|det H| ≤ μ⁻² (a θ₀^{2d-2} + b θ₀^{2d}) Ψ(H)` with `a = |N(r₂) - N(r₁)|` (children `H - r₂ - c`,
`c ∼ r₂`) and `b = |N(r₁) - N(r₂)|` (`c ≁ r₂`: `r₂` keeps all its edges and `c` all of its). -/
theorem c4_rule_c2 (h01 : ZeroOneOn A R C) (hminC : ∀ j ∈ C, 3 ≤ cdeg A R j) (h₁ : r₁ ∈ R)
    (h₂ : r₂ ∈ R) (hne : r₁ ≠ r₂) (hd : 3 ≤ rdeg A C r₂) (B : κ → ℝ)
    (hIH : ∀ c ∈ C.filter (fun c => A r₁ c ≠ A r₂ c), IHBoundD A (R.erase r₂) (C.erase c) (B c))
    (hB : ∀ c ∈ C.filter (fun c => A r₁ c ≠ A r₂ c), B c ≤ 1) :
    IHBoundD A R C (μ⁻¹ ^ 2 *
      (((C.filter (fun c => A r₂ c ≠ 0 ∧ A r₁ c = 0)).card : ℝ) * θ₀ ^ (2 * rdeg A C r₂ - 2) +
        ((C.filter (fun c => A r₁ c ≠ 0 ∧ A r₂ c = 0)).card : ℝ) * θ₀ ^ (2 * rdeg A C r₂))) := by
  refine c4_rule h01 h₁ h₂ hne B hIH ?_
  have hθ₀ := θ₀_pos
  have hθ₀1 := θ₀_le_one
  have hμ := μ_pos
  have e1 : (C.filter (fun c => A r₁ c ≠ A r₂ c)).filter (fun c => A r₂ c ≠ 0) =
      C.filter (fun c => A r₂ c ≠ 0 ∧ A r₁ c = 0) := by
    ext c
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hc, hne'⟩, hA⟩
      have := h01 r₁ h₁ c hc; have := h01 r₂ h₂ c hc
      exact ⟨hc, hA, by omega⟩
    · rintro ⟨hc, hA, hA'⟩
      exact ⟨⟨hc, by omega⟩, hA⟩
  have e2 : (C.filter (fun c => A r₁ c ≠ A r₂ c)).filter (fun c => ¬ A r₂ c ≠ 0) =
      C.filter (fun c => A r₁ c ≠ 0 ∧ A r₂ c = 0) := by
    ext c
    simp only [mem_filter, not_not]
    constructor
    · rintro ⟨⟨hc, hne'⟩, hA⟩
      exact ⟨hc, by omega, hA⟩
    · rintro ⟨hc, hA, hA'⟩
      exact ⟨⟨hc, by omega⟩, hA'⟩
  have hS₂ : ∀ c ∈ C.filter (fun c => A r₂ c ≠ 0 ∧ A r₁ c = 0),
      vTerm A R C r₂ c * B c ≤ μ⁻¹ ^ 2 * θ₀ ^ (2 * rdeg A C r₂ - 2) := by
    intro c hc
    obtain ⟨hcC, hA, hA'⟩ := mem_filter.mp hc
    have hcS : c ∈ C.filter (fun c => A r₁ c ≠ A r₂ c) := mem_filter.mpr ⟨hcC, by omega⟩
    have hdc := hminC c hcC
    have k1 : ((C.erase c).filter (fun j => A r₂ j ≠ 0)).card = rdeg A C r₂ - 1 := by
      rw [filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hcC, hA⟩)]; rfl
    have k2 : ((R.erase r₂).filter (fun i => A i c ≠ 0)).card = cdeg A R c - 1 := by
      rw [filter_erase, card_erase_of_mem (mem_filter.mpr ⟨h₂, hA⟩)]; rfl
    have hv := vTerm_le_of_three (A := A) (R := R) (C := C) hd hdc
    rw [k1, k2] at hv
    calc vTerm A R C r₂ c * B c ≤ vTerm A R C r₂ c :=
          mul_le_of_le_one_right (vTerm_nonneg _ _ _ _ _) (hB c hcS)
      _ ≤ _ := hv
      _ ≤ μ⁻¹ ^ 2 * θ₀ ^ (2 * rdeg A C r₂ - 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ₀.le hθ₀1 (by omega))
            (by positivity)
  have hS₁ : ∀ c ∈ C.filter (fun c => A r₁ c ≠ 0 ∧ A r₂ c = 0),
      vTerm A R C r₂ c * B c ≤ μ⁻¹ ^ 2 * θ₀ ^ (2 * rdeg A C r₂) := by
    intro c hc
    obtain ⟨hcC, hA', hA⟩ := mem_filter.mp hc
    have hcS : c ∈ C.filter (fun c => A r₁ c ≠ A r₂ c) := mem_filter.mpr ⟨hcC, by omega⟩
    have hdc := hminC c hcC
    have k1 : ((C.erase c).filter (fun j => A r₂ j ≠ 0)).card = rdeg A C r₂ := by
      rw [filter_erase, erase_eq_of_not_mem (by simp [hA])]; rfl
    have k2 : ((R.erase r₂).filter (fun i => A i c ≠ 0)).card = cdeg A R c := by
      rw [filter_erase, erase_eq_of_not_mem (by simp [hA])]; rfl
    have hv := vTerm_le_of_three (A := A) (R := R) (C := C) hd hdc
    rw [k1, k2] at hv
    calc vTerm A R C r₂ c * B c ≤ vTerm A R C r₂ c :=
          mul_le_of_le_one_right (vTerm_nonneg _ _ _ _ _) (hB c hcS)
      _ ≤ _ := hv
      _ ≤ μ⁻¹ ^ 2 * θ₀ ^ (2 * rdeg A C r₂) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ₀.le hθ₀1 (by omega))
            (by positivity)
  rw [← sum_filter_add_sum_filter_not (C.filter (fun c => A r₁ c ≠ A r₂ c))
    (fun c => A r₂ c ≠ 0), e1, e2]
  calc ∑ c ∈ C.filter (fun c => A r₂ c ≠ 0 ∧ A r₁ c = 0), vTerm A R C r₂ c * B c +
        ∑ c ∈ C.filter (fun c => A r₁ c ≠ 0 ∧ A r₂ c = 0), vTerm A R C r₂ c * B c
      ≤ ∑ _c ∈ C.filter (fun c => A r₂ c ≠ 0 ∧ A r₁ c = 0), μ⁻¹ ^ 2 * θ₀ ^ (2 * rdeg A C r₂ - 2) +
        ∑ _c ∈ C.filter (fun c => A r₁ c ≠ 0 ∧ A r₂ c = 0), μ⁻¹ ^ 2 * θ₀ ^ (2 * rdeg A C r₂) :=
        add_le_add (sum_le_sum hS₂) (sum_le_sum hS₁)
    _ = _ := by rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring

/-- The counts of the 4-cycle rule: `|N(r₂) - N(r₁)| + |N(r₁) ∩ N(r₂)| = deg r₂`. -/
theorem c4_count₂ : (C.filter (fun c => A r₂ c ≠ 0 ∧ A r₁ c = 0)).card +
    (C.filter (fun c => A r₁ c ≠ 0 ∧ A r₂ c ≠ 0)).card = rdeg A C r₂ := by
  unfold rdeg
  rw [← filter_card_add_filter_neg_card_eq_card (s := C.filter (fun c => A r₂ c ≠ 0))
    (fun c => A r₁ c = 0), filter_filter, filter_filter]
  congr 2
  exact filter_congr fun c _ => by tauto

/-- The counts of the 4-cycle rule: `|N(r₁) - N(r₂)| + |N(r₁) ∩ N(r₂)| = deg r₁`. -/
theorem c4_count₁ : (C.filter (fun c => A r₁ c ≠ 0 ∧ A r₂ c = 0)).card +
    (C.filter (fun c => A r₁ c ≠ 0 ∧ A r₂ c ≠ 0)).card = rdeg A C r₁ := by
  unfold rdeg
  rw [← filter_card_add_filter_neg_card_eq_card (s := C.filter (fun c => A r₁ c ≠ 0))
    (fun c => A r₂ c = 0), filter_filter, filter_filter]

/-- **The factor of the 4-cycle rule in class 𝒞₂, numerically** (`μ ≥ 1.2548346928`,
`θ₀ ≤ 0.8945098943`). -/
theorem c4_factor_le {a b d : ℕ} {x : ℝ} (hd : 1 ≤ d)
    (h : ((a : ℝ) + b * 0.8945098943 ^ 2) * 0.8945098943 ^ (2 * d - 2) ≤ x * 1.2548346928 ^ 2) :
    μ⁻¹ ^ 2 * ((a : ℝ) * θ₀ ^ (2 * d - 2) + b * θ₀ ^ (2 * d)) ≤ x := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have h1 := θ₀_le; have h2 := μ_ge
  have hx : 0 ≤ x := by
    have : 0 ≤ ((a : ℝ) + b * 0.8945098943 ^ 2) * 0.8945098943 ^ (2 * d - 2) := by positivity
    nlinarith
  have e2 : 2 * d = (2 * d - 2) + 2 := by omega
  have e : μ⁻¹ ^ 2 * ((a : ℝ) * θ₀ ^ (2 * d - 2) + b * θ₀ ^ (2 * d)) =
      ((a : ℝ) + b * θ₀ ^ 2) * θ₀ ^ (2 * d - 2) / μ ^ 2 := by
    rw [e2, pow_add]; field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]
  calc ((a : ℝ) + b * θ₀ ^ 2) * θ₀ ^ (2 * d - 2)
      ≤ ((a : ℝ) + b * 0.8945098943 ^ 2) * 0.8945098943 ^ (2 * d - 2) := by gcongr
    _ ≤ x * 1.2548346928 ^ 2 := h
    _ ≤ x * μ ^ 2 := by gcongr

/-- **The GOOD 4-cycle triples** of the README, `(d₁, d₂, t)` = `(3,3,2)`, `(4,4,3)`, `(4,5,3)`,
`(4,6,3)`, `(5,5,4)`, `(5,6,4)`, `(6,6,4)`, `(6,6,5)` (`d₁ ≤ d₂` the degrees of the subtracted
and the expanded row, `t` the common neighbours), in the counts of `c4_rule_c2`:
`(a, b, d) = (d₂ - t, d₁ - t, d₂)`. -/
def C4GoodCounts (a b d : ℕ) : Prop :=
  (a, b, d) ∈ ([(1, 1, 3), (1, 1, 4), (2, 1, 5), (3, 1, 6), (1, 1, 5), (2, 1, 6), (2, 2, 6),
    (1, 1, 6)] : List (ℕ × ℕ × ℕ))

/-- **The GOOD region closes in class 𝒞₂**: every GOOD triple has factor `≤ 0.8` (worst `(4,6,3)`,
`0.79155`). -/
theorem c4_factor_good {a b d : ℕ} (h : C4GoodCounts a b d) :
    μ⁻¹ ^ 2 * ((a : ℝ) * θ₀ ^ (2 * d - 2) + b * θ₀ ^ (2 * d)) ≤ 0.8 := by
  simp only [C4GoodCounts, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    exact c4_factor_le (by norm_num) (by norm_num)

/-- **The 4-cycle rule at a GOOD 4-cycle in class 𝒞₂** (children without member components):
`|det H| ≤ 0.8 Ψ(H)`. -/
theorem c4_rule_good (h01 : ZeroOneOn A R C) (hminC : ∀ j ∈ C, 3 ≤ cdeg A R j) (h₁ : r₁ ∈ R)
    (h₂ : r₂ ∈ R) (hne : r₁ ≠ r₂) (hd : 3 ≤ rdeg A C r₂)
    (hgood : C4GoodCounts (C.filter (fun c => A r₂ c ≠ 0 ∧ A r₁ c = 0)).card
      (C.filter (fun c => A r₁ c ≠ 0 ∧ A r₂ c = 0)).card (rdeg A C r₂)) (B : κ → ℝ)
    (hIH : ∀ c ∈ C.filter (fun c => A r₁ c ≠ A r₂ c), IHBoundD A (R.erase r₂) (C.erase c) (B c))
    (hB : ∀ c ∈ C.filter (fun c => A r₁ c ≠ A r₂ c), B c ≤ 1) :
    IHBoundD A R C 0.8 :=
  (c4_rule_c2 h01 hminC h₁ h₂ hne hd B hIH hB).mono (c4_factor_good hgood)

end FourCycle

/-! ### Rule V: a 2-vertex cut with an exact side -/

section RuleV

variable {A : ι → κ → ℕ} {RZ RY : Finset ι} {CZ CY : Finset κ} {r : ι} {c : κ}

/-- **Rule V for the graph framework**: a row `r` and a column `c` separate the graph into a
balanced part `Z` and the rest `Y`; then
`|det G| ≤ |det Z| |det (Y + r + c)| + |det (Z + r + c)°| |det Y|` (`°`: the edge `rc` deleted). -/
theorem detAbsSub_ruleV (A : ι → κ → ℕ) (hR : Disjoint RZ RY) (hC : Disjoint CZ CY)
    (hrZ : r ∉ RZ) (hrY : r ∉ RY) (hcZ : c ∉ CZ) (hcY : c ∉ CY) (hZ : RZ.card = CZ.card)
    (hZY : ∀ i ∈ RZ, ∀ j ∈ CY, A i j = 0) (hYZ : ∀ i ∈ RY, ∀ j ∈ CZ, A i j = 0) :
    detAbsSub A (insert r (RZ ∪ RY)) (insert c (CZ ∪ CY)) ≤
      detAbsSub A RZ CZ * detAbsSub A (insert r RY) (insert c CY) +
        detAbsSub (delEdge A r c) (insert r RZ) (insert c CZ) * detAbsSub A RY CY := by
  have h := detAbsZ_ruleV (fun i j => (A i j : ℤ)) hR hC hrZ hrY hcZ hcY hZ
    (fun i hi j hj => by simp [hZY i hi j hj])
    (fun i hi j hj => by simp [hYZ i hi j hj])
  have e : (fun i j => if i = r ∧ j = c then (0 : ℤ) else (A i j : ℤ)) =
      fun i j => ((delEdge A r c i j : ℕ) : ℤ) := by
    ext i j; unfold delEdge; split_ifs <;> simp
  rw [e] at h
  exact h

/-- **Rule V** for `|det|`: with the exact side `Z` (`|det Z|` and `|det (Z + r + c)°|` computed)
and the induction hypothesis for `Y + r + c` and `Y`, the local factor inequality gives
`|det G| ≤ b Ψ(G)`. The factor is the closure `vcut_c2` (Milestone 7). -/
theorem ruleV_rule (A : ι → κ → ℕ) (hR : Disjoint RZ RY) (hC : Disjoint CZ CY)
    (hrZ : r ∉ RZ) (hrY : r ∉ RY) (hcZ : c ∉ CZ) (hcY : c ∉ CY) (hZ : RZ.card = CZ.card)
    (hZY : ∀ i ∈ RZ, ∀ j ∈ CY, A i j = 0) (hYZ : ∀ i ∈ RY, ∀ j ∈ CZ, A i j = 0) {B₁ B₂ b : ℝ}
    (hIH₁ : IHBoundD A (insert r RY) (insert c CY) B₁) (hIH₂ : IHBoundD A RY CY B₂)
    (hfac : (detAbsSub A RZ CZ : ℝ) * B₁ * Psi A (insert r RY) (insert c CY) +
        (detAbsSub (delEdge A r c) (insert r RZ) (insert c CZ) : ℝ) * B₂ * Psi A RY CY ≤
      b * Psi A (insert r (RZ ∪ RY)) (insert c (CZ ∪ CY))) :
    IHBoundD A (insert r (RZ ∪ RY)) (insert c (CZ ∪ CY)) b :=
  IHBoundD.of_two (by exact_mod_cast detAbsSub_ruleV A hR hC hrZ hrY hcZ hcY hZ hZY hYZ)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hIH₁ hIH₂ hfac

end RuleV

end Det

end ABW
