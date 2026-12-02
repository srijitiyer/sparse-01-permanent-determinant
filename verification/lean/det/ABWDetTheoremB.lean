import ABWDetExceptional

/-!
# Theorem B for `|det|`: components, b′ and the strong induction (Milestone 4)

The permanent's framework (`ABWTheoremB`) with `|det|` in place of the permanent, the exceptional
set `E_det` in place of `E`, and **no `C₄`-freeness hypothesis anywhere**. Everything graph-theoretic
is imported unchanged from `ABWTheoremB`: `ZeroOneOn`, `GReach`, the components `comps`, `IsConn`,
`comps_disjoint`, `gsize`, `gsize_lt`, `gsize_comp_lt`, `PsiA`, `bound_natForm`.

* **The induction hypothesis** `IHBoundD A R C B`: `|det H| ≤ B Ψ(H)`, with the rule combinators
  `IHBoundD.of_sum/of_one/of_two` (an identity *inequality* `|det H| ≤ Σ w |det(child)|`),
  `mono`, `min`, `union_noedge`, `prod_parts`, and `IHBound.toD` (`|det| ≤ pm`).
* **b′.** `bCompD Y` is `h_det(Y) = |det Y|/Ψ(Y)` if `Y` is a member part of `E_det`
  (`IsMemberPartD`), and the class bound otherwise; `bPrimeD H = ∏_{Y ∈ comps H} bCompD Y`.
  `IHBoundD_of_comps`: the component bounds give `|det H| ≤ b′(H) Ψ(H)` (`detAbsSub_union_noedge`).
* **Theorem B for `|det|`** (`TheoremBDet`): `|det H| ≤ b′(H) Ψ(H)` for every finite bipartite
  graph. **The induction** (`theoremBDetFor_of_connStepD`): strong induction on `|V| + |E|` reduces
  it to `ConnStepD`, the bound `b(H)` for connected graphs that are not member parts.
  `connStepD_of_not_former`: the former members `C₈`, `E10` need no rule.
* **The measure.** Deleting vertices (`gsize_lt`), an edge (`gsize_delEdge_lt`) or the containment
  rows (`gsize_contMat_lt`) decreases `|V| + |E|`; R⊆ keeps the vertices.
* **The determinant theorem from Theorem B** (`theoremDet_of_theoremBDet`), through
  `|det A| = detAbsSub (supportMat A) univ univ` (`detAbsSub_supportMat`); hence
  `brConjecture_of_connStepD`: the Bruhn–Rautenbach conjecture follows from `ConnStepD`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

section Graphs

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-! ### The induction hypothesis for `|det|` -/

/-- **The induction hypothesis for `|det|`** on `H = (R, C)` with bound `B`:
`|det H| ≤ B · Ψ(H)`. -/
def IHBoundD (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (B : ℝ) : Prop :=
  ((detAbsSub A R C : ℕ) : ℝ) ≤ B * Psi A R C

variable {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}

/-- The permanent's induction hypothesis implies the determinant's, since `|det| ≤ pm`. -/
theorem IHBound.toD {B : ℝ} (h : IHBound A R C B) : IHBoundD A R C B :=
  (Nat.cast_le.mpr (detAbsSub_le_permSub A R C)).trans h

theorem IHBoundD_transpose {B : ℝ} : IHBoundD (fun j i => A i j) C R B ↔ IHBoundD A R C B := by
  unfold IHBoundD; rw [Psi_transpose, detAbsSub_transpose]

theorem IHBoundD.mono {B B' : ℝ} (h : IHBoundD A R C B) (hB : B ≤ B') : IHBoundD A R C B' :=
  h.trans (mul_le_mul_of_nonneg_right hB (Psi_pos A R C).le)

/-- A graph bounded in two ways is bounded by the minimum (two-level certificates). -/
theorem IHBoundD.min {B₁ B₂ : ℝ} (h₁ : IHBoundD A R C B₁) (h₂ : IHBoundD A R C B₂) :
    IHBoundD A R C (min B₁ B₂) := by
  rcases min_choice B₁ B₂ with h | h <;> rw [h]
  · exact h₁
  · exact h₂

/-- **General rule combinator for `|det|`.** An identity inequality
`|det H| ≤ Σ_c w_c |det C_c|` (children with their own weight matrices), the induction hypothesis
for every child and the local factor inequality `Σ_c w_c B_c Ψ(C_c) ≤ b Ψ(H)` give
`|det H| ≤ b Ψ(H)`. -/
theorem IHBoundD.of_sum {γ : Type*} (s : Finset γ) (Ac : γ → ι → κ → ℕ) (Rc : γ → Finset ι)
    (Cc : γ → Finset κ) (w B : γ → ℝ) {b : ℝ}
    (hid : ((detAbsSub A R C : ℕ) : ℝ) ≤ ∑ c ∈ s, w c * detAbsSub (Ac c) (Rc c) (Cc c))
    (hw : ∀ c ∈ s, 0 ≤ w c) (hIH : ∀ c ∈ s, IHBoundD (Ac c) (Rc c) (Cc c) (B c))
    (hfac : ∑ c ∈ s, w c * B c * Psi (Ac c) (Rc c) (Cc c) ≤ b * Psi A R C) :
    IHBoundD A R C b := by
  unfold IHBoundD at hIH ⊢
  refine hid.trans ?_
  calc ∑ c ∈ s, w c * ((detAbsSub (Ac c) (Rc c) (Cc c) : ℕ) : ℝ)
      ≤ ∑ c ∈ s, w c * (B c * Psi (Ac c) (Rc c) (Cc c)) :=
        sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hIH c hc) (hw c hc)
    _ = ∑ c ∈ s, w c * B c * Psi (Ac c) (Rc c) (Cc c) := by
        refine sum_congr rfl fun c _ => by ring
    _ ≤ b * Psi A R C := hfac

/-- A rule with one child. -/
theorem IHBoundD.of_one {A₁ : ι → κ → ℕ} {R₁ : Finset ι} {C₁ : Finset κ} {w B b : ℝ}
    (hid : ((detAbsSub A R C : ℕ) : ℝ) ≤ w * detAbsSub A₁ R₁ C₁) (hw : 0 ≤ w)
    (hIH : IHBoundD A₁ R₁ C₁ B) (hfac : w * B * Psi A₁ R₁ C₁ ≤ b * Psi A R C) :
    IHBoundD A R C b := by
  unfold IHBoundD at hIH ⊢
  refine hid.trans ?_
  calc w * ((detAbsSub A₁ R₁ C₁ : ℕ) : ℝ) ≤ w * (B * Psi A₁ R₁ C₁) :=
        mul_le_mul_of_nonneg_left hIH hw
    _ = w * B * Psi A₁ R₁ C₁ := by ring
    _ ≤ b * Psi A R C := hfac

/-- A rule with two children. -/
theorem IHBoundD.of_two {A₁ A₂ : ι → κ → ℕ} {R₁ R₂ : Finset ι} {C₁ C₂ : Finset κ}
    {w₁ w₂ B₁ B₂ b : ℝ}
    (hid : ((detAbsSub A R C : ℕ) : ℝ) ≤ w₁ * detAbsSub A₁ R₁ C₁ + w₂ * detAbsSub A₂ R₂ C₂)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (h₁ : IHBoundD A₁ R₁ C₁ B₁) (h₂ : IHBoundD A₂ R₂ C₂ B₂)
    (hfac : w₁ * B₁ * Psi A₁ R₁ C₁ + w₂ * B₂ * Psi A₂ R₂ C₂ ≤ b * Psi A R C) :
    IHBoundD A R C b := by
  unfold IHBoundD at h₁ h₂ ⊢
  refine hid.trans ?_
  calc w₁ * ((detAbsSub A₁ R₁ C₁ : ℕ) : ℝ) + w₂ * ((detAbsSub A₂ R₂ C₂ : ℕ) : ℝ)
      ≤ w₁ * (B₁ * Psi A₁ R₁ C₁) + w₂ * (B₂ * Psi A₂ R₂ C₂) :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ hw₁) (mul_le_mul_of_nonneg_left h₂ hw₂)
    _ = w₁ * B₁ * Psi A₁ R₁ C₁ + w₂ * B₂ * Psi A₂ R₂ C₂ := by ring
    _ ≤ b * Psi A R C := hfac

/-- A rule with one child and the same `|det|` (R⊆, forced edges with weight `1`). -/
theorem IHBoundD.of_eq {A₁ : ι → κ → ℕ} {R₁ : Finset ι} {C₁ : Finset κ} {B b : ℝ}
    (hid : detAbsSub A R C = detAbsSub A₁ R₁ C₁) (hIH : IHBoundD A₁ R₁ C₁ B)
    (hfac : B * Psi A₁ R₁ C₁ ≤ b * Psi A R C) : IHBoundD A R C b :=
  IHBoundD.of_one (w := 1) (by rw [hid, one_mul]) zero_le_one hIH (by rw [one_mul]; exact hfac)

/-- **The induction hypothesis is multiplicative over parts with no edges between them.** -/
theorem IHBoundD.union_noedge {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) (h1 : ∀ i ∈ RS, ∀ j ∈ CT, A i j = 0)
    (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0) {BS BT : ℝ} (hBS : 0 ≤ BS)
    (hS : IHBoundD A RS CS BS) (hT : IHBoundD A RT CT BT) :
    IHBoundD A (RS ∪ RT) (CS ∪ CT) (BS * BT) := by
  have hdet := detAbsSub_union_noedge A hR hC h1 h2
  unfold IHBoundD at hS hT ⊢
  rw [hdet, Nat.cast_mul, Psi_union_noedge A hR hC h1 h2]
  have hT0 : (0 : ℝ) ≤ detAbsSub A RT CT := Nat.cast_nonneg _
  have hPS := Psi_pos A RS CS
  calc ((detAbsSub A RS CS : ℕ) : ℝ) * ((detAbsSub A RT CT : ℕ) : ℝ)
      ≤ (BS * Psi A RS CS) * (BT * Psi A RT CT) :=
        mul_le_mul hS hT hT0 (mul_nonneg hBS hPS.le)
    _ = BS * BT * (Psi A RS CS * Psi A RT CT) := by ring

/-- **The induction hypothesis over the parts of a graph** (no edges between distinct parts):
the bound of the union is the product of the bounds. -/
theorem IHBoundD.prod_parts {γ : Type*} [DecidableEq γ] (s : Finset γ)
    (Rp : γ → Finset ι) (Cp : γ → Finset κ) (B : γ → ℝ)
    (hdR : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (Rp a) (Rp b))
    (hdC : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (Cp a) (Cp b))
    (hno : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ i ∈ Rp a, ∀ j ∈ Cp b, A i j = 0)
    (hB0 : ∀ a ∈ s, 0 ≤ B a) (hIH : ∀ a ∈ s, IHBoundD A (Rp a) (Cp a) (B a)) :
    IHBoundD A (s.biUnion Rp) (s.biUnion Cp) (∏ a ∈ s, B a) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [biUnion_empty, prod_empty]
    unfold IHBoundD
    simp [Psi, detAbsSub_empty]
  | @insert a s ha ih =>
    rw [biUnion_insert, biUnion_insert, prod_insert ha]
    have mem := mem_insert_self a s
    have sub : ∀ x ∈ s, x ∈ insert a s := fun x hx => mem_insert_of_mem hx
    refine IHBoundD.union_noedge ?_ ?_ ?_ ?_ (hB0 a mem) (hIH a mem)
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

/-! ### b′ -/

open Classical in
/-- The bound of a component for `|det|`: `h_det(Y)` for a member part of `E_det`, the class bound
otherwise. -/
noncomputable def bCompD (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : ℝ :=
  if IsMemberPartD A R C then ((detAbsSub A R C : ℕ) : ℝ) / Psi A R C else classBound A R C

/-- **b′ for `|det|`**: the product of the component bounds. -/
noncomputable def bPrimeD (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : ℝ :=
  ∏ Y ∈ comps A R C, bCompD A Y.1 Y.2

theorem bCompD_nonneg : 0 ≤ bCompD A R C := by
  unfold bCompD; split_ifs
  · exact div_nonneg (Nat.cast_nonneg _) (Psi_pos A R C).le
  · exact classBound_pos.le

theorem bCompD_of_not_member (h : ¬ IsMemberPartD A R C) : bCompD A R C = classBound A R C := by
  unfold bCompD; rw [if_neg h]

theorem bCompD_of_member (h : IsMemberPartD A R C) :
    bCompD A R C = ((detAbsSub A R C : ℕ) : ℝ) / Psi A R C := by
  unfold bCompD; rw [if_pos h]

/-- The bound of a member part enumerated as `F` is `h_det(F)`. -/
theorem bCompD_member_eq {n : ℕ} (eR : Fin n ≃ R) (eC : Fin n ≃ C) (h01 : ZeroOneOn A R C)
    (h : IsMemberPartD A R C) :
    bCompD A R C = hRatioDet (Matrix.of fun k l => A (eR k) (eC l)) := by
  rw [bCompD_of_member h, detAbsSub_div_Psi A eR eC h01]

/-- A member part satisfies its bound `h_det(Y)` with equality. -/
theorem IHBoundD_bCompD_of_member (h : IsMemberPartD A R C) : IHBoundD A R C (bCompD A R C) := by
  unfold IHBoundD
  rw [bCompD_of_member h, div_mul_cancel₀ _ (Psi_pos A R C).ne']

theorem bPrimeD_of_isConn (h : IsConn A R C) : bPrimeD A R C = bCompD A R C := by
  unfold bPrimeD; rw [comps_of_isConn h, prod_singleton]

theorem bPrimeD_nonneg : 0 ≤ bPrimeD A R C := prod_nonneg fun _ _ => bCompD_nonneg

/-- `bCompD ≤ hE` (`hE = h(C₆)` is the largest `h_det` on `E_det`). -/
theorem bCompD_le_hE (h01 : ZeroOneOn A R C) : bCompD A R C ≤ hE := by
  by_cases hm : IsMemberPartD A R C
  · rw [bCompD_of_member hm]; exact hm.ratio_le_hE h01
  · rw [bCompD_of_not_member hm]; exact classBound_le_one.trans Cut.one_le_hE

/-- A member part has `bCompD > c*`. -/
theorem cStar_lt_bCompD (h01 : ZeroOneOn A R C) (hm : IsMemberPartD A R C) :
    cStar < bCompD A R C := by
  rw [bCompD_of_member hm]; exact hm.cStar_lt h01

/-- `b′ ≤ hE^{#components}`. -/
theorem bPrimeD_le_pow (h01 : ZeroOneOn A R C) : bPrimeD A R C ≤ hE ^ (comps A R C).card := by
  unfold bPrimeD
  calc ∏ Y ∈ comps A R C, bCompD A Y.1 Y.2 ≤ ∏ _Y ∈ comps A R C, hE :=
        prod_le_prod (fun Y _ => bCompD_nonneg) (fun Y hY =>
          bCompD_le_hE (h01.mono (comps_subset hY).1 (comps_subset hY).2))
    _ = hE ^ (comps A R C).card := prod_const _

/-- **b′ from the components**: if every component `Y` satisfies `|det Y| ≤ bCompD(Y) Ψ(Y)`, then
`|det H| ≤ b′(H) Ψ(H)`. -/
theorem IHBoundD_of_comps (h : ∀ Y ∈ comps A R C, IHBoundD A Y.1 Y.2 (bCompD A Y.1 Y.2)) :
    IHBoundD A R C (bPrimeD A R C) := by
  have key := IHBoundD.prod_parts (A := A) (comps A R C) Prod.fst Prod.snd
    (fun Y => bCompD A Y.1 Y.2)
    (fun Y hY Y' hY' hne => (comps_disjoint hY hY' hne).1)
    (fun Y hY Y' hY' hne => (comps_disjoint hY hY' hne).2.1)
    (fun Y hY Y' hY' hne => (comps_disjoint hY hY' hne).2.2)
    (fun Y _ => bCompD_nonneg) h
  rwa [comps_biUnion_fst, comps_biUnion_snd] at key

/-! ### The measure `|V| + |E|` -/

/-- Deleting edges (keeping the vertices) makes the graph smaller: if every edge of `A'` on
`R × C` is an edge of `A`, and some edge of `A` is not an edge of `A'`. -/
theorem gsize_lt_of_edges {A' : ι → κ → ℕ}
    (hsub : ∀ i ∈ R, ∀ j ∈ C, A' i j ≠ 0 → A i j ≠ 0) {i₀ : ι} {j₀ : κ} (hi₀ : i₀ ∈ R)
    (hj₀ : j₀ ∈ C) (hA : A i₀ j₀ ≠ 0) (hA' : A' i₀ j₀ = 0) : gsize A' R C < gsize A R C := by
  have hss : (R ×ˢ C).filter (fun e => A' e.1 e.2 ≠ 0) ⊂
      (R ×ˢ C).filter (fun e => A e.1 e.2 ≠ 0) := by
    rw [ssubset_iff_of_subset]
    · exact ⟨(i₀, j₀), mem_filter.mpr ⟨mem_product.mpr ⟨hi₀, hj₀⟩, hA⟩,
        fun h => (mem_filter.mp h).2 hA'⟩
    · intro e he
      obtain ⟨he1, he2⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨he1, hsub e.1 (mem_product.mp he1).1 e.2 (mem_product.mp he1).2 he2⟩
  have := card_lt_card hss
  unfold gsize edgeCount; omega

/-- **The containment child** (rule R⊆): the row `y` replaced by `y - x`. -/
def contMat (A : ι → κ → ℕ) (x y : ι) : ι → κ → ℕ :=
  fun i j => if i = y then A y j - A x j else A i j

/-- R⊆ keeps `|det|` (`detAbsSub_containment`). -/
theorem detAbsSub_contMat {x y : ι} (hx : x ∈ R) (hy : y ∈ R) (hxy : x ≠ y)
    (hsub : ∀ j ∈ C, A x j ≤ A y j) : detAbsSub (contMat A x y) R C = detAbsSub A R C :=
  detAbsSub_containment A hx hy hxy hsub

theorem ZeroOneOn.contMat (h : ZeroOneOn A R C) (x y : ι) : ZeroOneOn (ABW.contMat A x y) R C := by
  intro i hi j hj
  unfold ABW.contMat
  split_ifs with h'
  · subst h'; exact (Nat.sub_le _ _).trans (h i hi j hj)
  · exact h i hi j hj

/-- R⊆ (`N(x) ⊆ N(y)`, `x` with a neighbour) keeps the vertices and loses edges. -/
theorem gsize_contMat_lt {x y : ι} (hy : y ∈ R) (h01 : ZeroOneOn A R C)
    (hsub : ∀ j ∈ C, A x j ≤ A y j) {j₀ : κ} (hj₀ : j₀ ∈ C) (hA : A x j₀ ≠ 0) :
    gsize (contMat A x y) R C < gsize A R C := by
  have hy₀ : A y j₀ ≠ 0 := by have := hsub j₀ hj₀; omega
  refine gsize_lt_of_edges (fun i _ j _ hA' => ?_) hy hj₀ hy₀ ?_
  · unfold contMat at hA'
    split_ifs at hA' with h'
    · subst h'; omega
    · exact hA'
  · have h1 := h01 y hy j₀ hj₀
    have h2 := hsub j₀ hj₀
    unfold contMat; rw [if_pos rfl]; omega

/-! ### Theorem B for `|det|` and the induction -/

/-- The induction hypothesis below size `N`: Theorem B for `|det|` for every graph of size `< N`
(no `C₄`-freeness). -/
def IHBelowD (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] (N : ℕ) : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), gsize A R C < N → ZeroOneOn A R C →
    IHBoundD A R C (bPrimeD A R C)

/-- Theorem B for `|det|`, for graphs with rows in `ι` and columns in `κ`. -/
def TheoremBDetFor (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C →
    IHBoundD A R C (bPrimeD A R C)

/-- **The connected non-member step for `|det|`**: a connected graph that is not a member part of
`E_det` satisfies `|det H| ≤ b(H) Ψ(H)`, given Theorem B for `|det|` for all smaller graphs. -/
def ConnStepD (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C →
    IsConn A R C → ¬ IsMemberPartD A R C → IHBelowD ι κ (gsize A R C) →
      IHBoundD A R C (classBound A R C)

/-- **The strong induction on `|V| + |E|`.** The connected non-member step gives Theorem B for
`|det|`. -/
theorem theoremBDetFor_of_connStepD (h : ConnStepD ι κ) : TheoremBDetFor ι κ := by
  suffices key : ∀ N, IHBelowD ι κ N by
    intro A R C h01
    exact key (gsize A R C + 1) A R C (Nat.lt_succ_self _) h01
  intro N
  induction N with
  | zero => intro A R C hlt; omega
  | succ N ih =>
    intro A R C hlt h01
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
    · exact ih A R C hlt' h01
    · apply IHBoundD_of_comps
      intro Y hY
      by_cases hc : IsConn A R C
      · rw [comps_of_isConn hc, mem_singleton] at hY
        obtain rfl := hY
        show IHBoundD A R C (bCompD A R C)
        by_cases hm : IsMemberPartD A R C
        · exact IHBoundD_bCompD_of_member hm
        · rw [bCompD_of_not_member hm]
          exact h A R C h01 hc hm (heq ▸ ih)
      · have hlt2 := gsize_comp_lt hY hc
        obtain ⟨hR, hC⟩ := comps_subset hY
        have := ih A Y.1 Y.2 (by omega) (h01.mono hR hC)
        rwa [bPrimeD_of_isConn (isConn_of_mem_comps hY)] at this

/-! ### Transposition and children -/

theorem IsMemberPartD.transpose (h : IsMemberPartD A R C) :
    IsMemberPartD (fun j i => A i j) C R := by
  obtain ⟨n, eR, eC, G, hG, σ, τ, tr, hσ, hτ, hF⟩ := h
  refine ⟨n, eC, eR, G, hG, τ, σ, !tr, hτ, hσ, fun i j => ?_⟩
  have := hF j i
  cases tr <;> simpa using this

theorem isMemberPartD_transpose :
    IsMemberPartD (fun j i => A i j) C R ↔ IsMemberPartD A R C :=
  ⟨fun h => h.transpose, fun h => h.transpose⟩

theorem IsFormerMemberPart.transpose (h : IsFormerMemberPart A R C) :
    IsFormerMemberPart (fun j i => A i j) C R := by
  obtain ⟨n, eR, eC, G, hG, σ, τ, tr, hσ, hτ, hF⟩ := h
  refine ⟨n, eC, eR, G, hG, τ, σ, !tr, hτ, hσ, fun i j => ?_⟩
  have := hF j i
  cases tr <;> simpa using this

theorem isFormerMemberPart_transpose :
    IsFormerMemberPart (fun j i => A i j) C R ↔ IsFormerMemberPart A R C :=
  ⟨fun h => h.transpose, fun h => h.transpose⟩

theorem bCompD_transpose : bCompD (fun j i => A i j) C R = bCompD A R C := by
  unfold bCompD
  rw [Psi_transpose, detAbsSub_transpose, classBound_transpose]
  by_cases h : IsMemberPartD A R C
  · rw [if_pos (isMemberPartD_transpose.2 h), if_pos h]
  · rw [if_neg (fun h' => h (isMemberPartD_transpose.1 h')), if_neg h]

theorem bPrimeD_transpose : bPrimeD (fun j i => A i j) C R = bPrimeD A R C := by
  unfold bPrimeD
  rw [comps_transpose, prod_image (fun x _ y _ e => Prod.swap_injective e)]
  exact prod_congr rfl fun Y _ => bCompD_transpose

/-- The induction hypothesis is symmetric in rows and columns. -/
theorem IHBelowD.transpose {N : ℕ} (h : IHBelowD ι κ N) : IHBelowD κ ι N := by
  intro B R' C' hlt h01
  have := h (fun i j => B j i) C' R' (by rw [gsize_transpose]; exact hlt) h01.transpose
  rw [bPrimeD_transpose] at this
  exact IHBoundD_transpose.1 this

/-- The induction hypothesis for a child missing a vertex. -/
theorem IHBelowD.child (IH : IHBelowD ι κ (gsize A R C)) (h01 : ZeroOneOn A R C)
    {R' : Finset ι} {C' : Finset κ} (hR : R' ⊆ R) (hC : C' ⊆ C) (hne : R' ≠ R ∨ C' ≠ C) :
    IHBoundD A R' C' (bPrimeD A R' C') :=
  IH A R' C' (gsize_lt hR hC hne) (h01.mono hR hC)

/-- The induction hypothesis for the child `H - uw` (edge averaging, the cut inequality). -/
theorem IHBelowD.delEdge (IH : IHBelowD ι κ (gsize A R C)) (h01 : ZeroOneOn A R C) {u : ι}
    {w : κ} (hu : u ∈ R) (hw : w ∈ C) (hA : A u w ≠ 0) :
    IHBoundD (delEdge A u w) R C (bPrimeD (delEdge A u w) R C) :=
  IH _ R C (gsize_delEdge_lt hu hw hA) (h01.delEdge u w)

/-- The induction hypothesis for the containment child (R⊆). -/
theorem IHBelowD.contMat (IH : IHBelowD ι κ (gsize A R C)) (h01 : ZeroOneOn A R C) {x y : ι}
    (hy : y ∈ R) (hsub : ∀ j ∈ C, A x j ≤ A y j) {j₀ : κ} (hj₀ : j₀ ∈ C) (hA : A x j₀ ≠ 0) :
    IHBoundD (contMat A x y) R C (bPrimeD (contMat A x y) R C) :=
  IH _ R C (gsize_contMat_lt hy h01 hsub hj₀ hA) (h01.contMat x y)

/-- **The former members need no rule**: the step for connected graphs that are neither member
parts of `E_det` nor isomorphic to `C₈ = E04` or `E10` gives `ConnStepD`. -/
theorem connStepD_of_not_former
    (h : ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → IsConn A R C →
      ¬ IsMemberPartD A R C → ¬ IsFormerMemberPart A R C → IHBelowD ι κ (gsize A R C) →
        IHBoundD A R C (classBound A R C)) : ConnStepD ι κ := by
  intro A R C h01 hc hm hIH
  by_cases hf : IsFormerMemberPart A R C
  · exact hf.detAbsSub_le h01
  · exact h A R C h01 hc hm hf hIH

end Graphs

/-- **Theorem B for `|det|`**, for graphs on row and column types in `Type`: every finite bipartite
graph `H` (4-cycles allowed) satisfies `|det H| ≤ b′(H) Ψ(H)`, where `b′(H)` is the product over
the components `Y` of `h_det(Y)` (members of `E_det`) or the class bound `b(Y)` (`c*` on `𝒞₁`,
`1` on `𝒞₂`). -/
def TheoremBDet : Prop := ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], TheoremBDetFor ι κ

/-- Theorem B for `|det|` from the connected non-member step. -/
theorem theoremBDet_of_connStepD
    (h : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], ConnStepD ι κ) : TheoremBDet :=
  fun ι κ _ _ => theoremBDetFor_of_connStepD (h ι κ)

/-! ### The determinant theorem from Theorem B -/

section TheoremDet

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The inequality of the determinant theorem for the graph on `(R, C)`: `|det H| ≤ Ψ_A(H)`. -/
def TABoundD (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : Prop :=
  ((detAbsSub A R C : ℕ) : ℝ) ≤ PsiA A R C

theorem TABoundD.union_noedge {A : ι → κ → ℕ} {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) (h1 : ∀ i ∈ RS, ∀ j ∈ CT, A i j = 0)
    (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0) (hS : TABoundD A RS CS) (hT : TABoundD A RT CT) :
    TABoundD A (RS ∪ RT) (CS ∪ CT) := by
  unfold TABoundD at *
  rw [detAbsSub_union_noedge A hR hC h1 h2, Nat.cast_mul, PsiA_union_noedge A hR hC h1 h2]
  exact mul_le_mul hS hT (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hS)

/-- The inequality is multiplicative over parts with no edges between them. -/
theorem TABoundD.prod_parts {A : ι → κ → ℕ} {γ : Type*} [DecidableEq γ] (s : Finset γ)
    (Rp : γ → Finset ι) (Cp : γ → Finset κ)
    (hdR : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (Rp a) (Rp b))
    (hdC : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (Cp a) (Cp b))
    (hno : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ i ∈ Rp a, ∀ j ∈ Cp b, A i j = 0)
    (hTA : ∀ a ∈ s, TABoundD A (Rp a) (Cp a)) :
    TABoundD A (s.biUnion Rp) (s.biUnion Cp) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [biUnion_empty]
    unfold TABoundD PsiA
    simp [detAbsSub_empty]
  | @insert a s ha ih =>
    rw [biUnion_insert, biUnion_insert]
    have mem := mem_insert_self a s
    have sub : ∀ x ∈ s, x ∈ insert a s := fun x hx => mem_insert_of_mem hx
    refine TABoundD.union_noedge ?_ ?_ ?_ ?_ (hTA a mem)
      (ih (fun x hx y hy => hdR x (sub x hx) y (sub y hy))
        (fun x hx y hy => hdC x (sub x hx) y (sub y hy))
        (fun x hx y hy => hno x (sub x hx) y (sub y hy))
        (fun x hx => hTA x (sub x hx)))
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

/-- A member part of `E_det` satisfies the determinant theorem (`DetExcFacts.bound`). -/
theorem TABoundD_of_memberD {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}
    (h01 : ZeroOneOn A R C) (hm : IsMemberPartD A R C) : TABoundD A R C := by
  obtain ⟨n, eR, eC, G, hG, σ, τ, tr, hiso⟩ := hm
  have hbound := (abwBound_iff_real _ _ _).1 (membersDet_theoremDet n G hG)
  rw [← bound_natForm, ← absDet_of_isoBy hiso, ← numOnes_of_isoBy hiso] at hbound
  unfold TABoundD
  rw [PsiA_eq, card_eq_of_equiv_fin eR, card_eq_of_equiv_fin eC, sum_rdeg_of_enum eR eC h01,
    sum_cdeg_of_enum eR eC h01, detAbsSub_eq_absDet A eR eC]
  exact hbound

/-- **The determinant theorem for every graph, from Theorem B for `|det|`** (same row and column
types). -/
theorem TABoundD_of_theoremBDetFor (hB : TheoremBDetFor ι κ) {A : ι → κ → ℕ} {R : Finset ι}
    {C : Finset κ} (h01 : ZeroOneOn A R C) : TABoundD A R C := by
  have key := TABoundD.prod_parts (A := A) (comps A R C) Prod.fst Prod.snd
    (fun Y hY Y' hY' hne => (comps_disjoint hY hY' hne).1)
    (fun Y hY Y' hY' hne => (comps_disjoint hY hY' hne).2.1)
    (fun Y hY Y' hY' hne => (comps_disjoint hY hY' hne).2.2) ?_
  · rwa [comps_biUnion_fst, comps_biUnion_snd] at key
  intro Y hY
  obtain ⟨hR, hC⟩ := comps_subset hY
  have hY01 := h01.mono hR hC
  by_cases hm : IsMemberPartD A Y.1 Y.2
  · exact TABoundD_of_memberD hY01 hm
  · have hIH := hB A Y.1 Y.2 hY01
    unfold IHBoundD at hIH
    rw [bPrimeD_of_isConn (isConn_of_mem_comps hY), bCompD_of_not_member hm] at hIH
    unfold TABoundD
    calc _ ≤ classBound A Y.1 Y.2 * Psi A Y.1 Y.2 := hIH
      _ ≤ 1 * Psi A Y.1 Y.2 := mul_le_mul_of_nonneg_right classBound_le_one (Psi_pos _ _ _).le
      _ = Psi A Y.1 Y.2 := one_mul _
      _ ≤ PsiA A Y.1 Y.2 := Psi_le_PsiA _ _ _

end TheoremDet

/-- `|det A|` of an integer 0-1 matrix is `detAbsSub` of its support on all rows and columns. -/
theorem detAbsSub_supportMat {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (h01 : IsZeroOneZ A) :
    detAbsSub (supportMat A) univ univ = A.det.natAbs := by
  rw [detAbsSub_eq_absDet _ (Equiv.subtypeUnivEquiv mem_univ).symm
    (Equiv.subtypeUnivEquiv mem_univ).symm]
  show absDet (supportMat A) = _
  rw [absDet, supportMat_cast h01]

/-- **The determinant theorem from Theorem B for `|det|`.** -/
theorem theoremDet_of_theoremBDet (hB : TheoremBDet) : TheoremDet := by
  intro n A h01
  have hS01 : IsZeroOne (supportMat A) := isZeroOne_supportMat h01
  have hTA := TABoundD_of_theoremBDetFor (hB (Fin n) (Fin n)) (A := supportMat A) (R := univ)
    (C := univ) (fun i _ j _ => hS01 i j)
  have hr : ∑ i ∈ (univ : Finset (Fin n)), rdeg (supportMat A) univ i = numOnes (supportMat A) := by
    unfold numOnes
    refine sum_congr rfl fun i _ => ?_
    rw [sum_zeroOne_eq_card (supportMat A) i univ (fun j _ => hS01 i j)]; rfl
  have hc : ∑ j ∈ (univ : Finset (Fin n)), cdeg (supportMat A) univ j = numOnes (supportMat A) := by
    unfold numOnes
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_zeroOne_eq_card (fun j i => supportMat A i j) j univ (fun i _ => hS01 i j)]; rfl
  unfold TABoundD at hTA
  rw [PsiA_eq, hr, hc, card_univ, Fintype.card_fin, detAbsSub_supportMat h01,
    bound_natForm] at hTA
  exact (abwBound_iff_real _ _ _).2 hTA

/-- **The determinant theorem from the connected non-member step.** -/
theorem theoremDet_of_connStepD
    (h : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], ConnStepD ι κ) : TheoremDet :=
  theoremDet_of_theoremBDet (theoremBDet_of_connStepD h)

/-- **The Bruhn–Rautenbach conjecture from the connected non-member step.** -/
theorem brConjecture_of_connStepD
    (h : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], ConnStepD ι κ) : BRConjecture :=
  brConjecture_of_theoremDet (theoremDet_of_connStepD h)

end ABW
