import ABWDetDefs

/-!
# `|det|` of submatrices on finite vertex sets (Milestone 2, first part)

The permanent library counts perfect matchings of the graph on `(R, C)` (rows `R ⊆ ι`, columns
`C ⊆ κ`) by `permSub A R C`, and deletes vertices with `Finset.erase`. Here is the determinant
counterpart: `detAbsZ A R C` is `|det|` of the `R × C` submatrix of an integer weight matrix
`A : ι → κ → ℤ`, computed with any bijection `R ≃ C` (`detAbsZ_eq_of_equiv`: the value does not
depend on it), and `0` when `|R| ≠ |C|`. For the 0-1 weight matrices `A : ι → κ → ℕ` of the graph
framework, `detAbsSub A R C` is `detAbsZ` of the cast.

Only `|det|` is ever bounded, so no sign convention is fixed. Every expansion of the determinant
proof follows from five facts proved here, all from Mathlib's `Matrix.det`:
* **row splitting** `detAbsZ_le_add`: if row `r` of `A` is the sum of rows `r` of `A₁` and `A₂`
  (other rows equal), then `|det A| ≤ |det A₁| + |det A₂|` (`Matrix.det_updateRow_add`);
* **block triangular factorization** `detAbsZ_block₁₂`, `detAbsZ_block₂₁`: a zero off-diagonal
  block with balanced diagonal blocks multiplies `|det|` (`Matrix.det_fromBlocks_zero₁₂/₂₁`);
* **zero rows** `detAbsZ_eq_zero_of_row`;
* **row operations** `detAbsZ_row_add_smul` (`Matrix.det_updateRow_add_smul_self`);
* **transposition** `detAbsZ_transpose`.

From them: the **Laplace inequality** (vertex expansion, I1) `detAbsZ_le_row`
`|det H| ≤ Σ_c |A r c| · |det (H - r - c)|`, the forced-edge equality `detAbsZ_of_row_single`,
the column versions, the **row-difference expansion** of the 4-cycle rule `detAbsZ_le_rowDiff`, and
the **containment rule** `detAbsSub_containment` (same `|det|`, fewer ones).
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace ABW

section DetSub

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The integer matrix of `A` on `R × C`, with the columns indexed by `R` through a bijection
`e : R ≃ C`. -/
def subMatZ (A : ι → κ → ℤ) {R : Finset ι} {C : Finset κ} (e : R ≃ C) : Matrix R R ℤ :=
  Matrix.of fun i j => A i (e j)

/-- `|det|` of the `R × C` submatrix of an integer weight matrix `A`: `|det (subMatZ A e)|` for a
bijection `e : R ≃ C` (the value does not depend on `e`: `detAbsZ_eq_of_equiv`), and `0` if
`|R| ≠ |C|`. -/
noncomputable def detAbsZ (A : ι → κ → ℤ) (R : Finset ι) (C : Finset κ) : ℕ :=
  if h : R.card = C.card then
    (subMatZ A (Fintype.equivOfCardEq (by simpa using h) : R ≃ C)).det.natAbs
  else 0

/-- `|det|` of the `R × C` submatrix of a weight matrix over `ℕ` (the graph framework). -/
noncomputable def detAbsSub (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : ℕ :=
  detAbsZ (fun i j => (A i j : ℤ)) R C

theorem detAbsZ_of_card_ne (A : ι → κ → ℤ) {R : Finset ι} {C : Finset κ} (h : R.card ≠ C.card) :
    detAbsZ A R C = 0 := by
  unfold detAbsZ; rw [dif_neg h]

theorem card_eq_of_equiv {m : Type*} [Fintype m] {R : Finset ι} {C : Finset κ} (f : m ≃ R)
    (g : m ≃ C) : R.card = C.card := by
  rw [← Fintype.card_coe R, ← Fintype.card_coe C]
  exact (Fintype.card_congr f).symm.trans (Fintype.card_congr g)

/-- **Independence of the bijection**: for any finite type `m` with bijections `f : m ≃ R`,
`g : m ≃ C`, `detAbsZ A R C = |det (A (f a) (g b))_{a,b}|`. -/
theorem detAbsZ_eq_of_equiv (A : ι → κ → ℤ) {R : Finset ι} {C : Finset κ} {m : Type*} [Fintype m]
    [DecidableEq m] (f : m ≃ R) (g : m ≃ C) :
    detAbsZ A R C = (Matrix.of fun a b : m => A (f a) (g b)).det.natAbs := by
  have hcard := card_eq_of_equiv f g
  unfold detAbsZ
  rw [dif_pos hcard]
  set e : R ≃ C := Fintype.equivOfCardEq (by simpa using hcard)
  have hN : (Matrix.of fun a b : m => A (f a) (g b)) =
      ((subMatZ A e).submatrix id (f.symm.trans (g.trans e.symm))).submatrix f f := by
    ext a b
    simp [subMatZ]
  rw [hN, Matrix.det_submatrix_equiv_self, Matrix.det_permute', Int.natAbs_mul, Int.cast_id,
    Int.units_natAbs, one_mul]

/-- `detAbsZ` only depends on the entries in `R × C`. -/
theorem detAbsZ_congr {A A' : ι → κ → ℤ} {R : Finset ι} {C : Finset κ}
    (h : ∀ i ∈ R, ∀ j ∈ C, A i j = A' i j) : detAbsZ A R C = detAbsZ A' R C := by
  unfold detAbsZ
  split_ifs with hc
  · congr 3
    ext i j
    exact h i i.2 _ (Subtype.prop _)
  · rfl

/-- **Transposition.** -/
theorem detAbsZ_transpose (A : ι → κ → ℤ) (R : Finset ι) (C : Finset κ) :
    detAbsZ (fun j i => A i j) C R = detAbsZ A R C := by
  by_cases hc : R.card = C.card
  · set e : R ≃ C := Fintype.equivOfCardEq (by simpa using hc)
    rw [detAbsZ_eq_of_equiv A (Equiv.refl R) e, detAbsZ_eq_of_equiv _ e (Equiv.refl R),
      ← Matrix.det_transpose]
    rfl
  · rw [detAbsZ_of_card_ne _ (Ne.symm hc), detAbsZ_of_card_ne _ hc]

/-- A zero row (inside `C`) gives `|det| = 0`. -/
theorem detAbsZ_eq_zero_of_row (A : ι → κ → ℤ) {R : Finset ι} {C : Finset κ} {r : ι} (hr : r ∈ R)
    (h : ∀ j ∈ C, A r j = 0) : detAbsZ A R C = 0 := by
  unfold detAbsZ
  split_ifs with hc
  · rw [Matrix.det_eq_zero_of_row_eq_zero (⟨r, hr⟩ : R) fun j => h _ (Subtype.prop _)]
    rfl
  · rfl

/-- **Row splitting** (linearity of `det` in a row): if row `r` of `A` is the sum of rows `r` of
`A₁` and `A₂`, and the other rows agree, then `|det A| ≤ |det A₁| + |det A₂|`. -/
theorem detAbsZ_le_add (A A₁ A₂ : ι → κ → ℤ) {R : Finset ι} {C : Finset κ} {r : ι} (hr : r ∈ R)
    (hrow : ∀ j ∈ C, A r j = A₁ r j + A₂ r j)
    (h₁ : ∀ i ∈ R, i ≠ r → ∀ j ∈ C, A₁ i j = A i j)
    (h₂ : ∀ i ∈ R, i ≠ r → ∀ j ∈ C, A₂ i j = A i j) :
    detAbsZ A R C ≤ detAbsZ A₁ R C + detAbsZ A₂ R C := by
  unfold detAbsZ
  split_ifs with hc
  · set e : R ≃ C := Fintype.equivOfCardEq (by simpa using hc)
    set r' : R := ⟨r, hr⟩
    set M₁ := subMatZ A₁ e
    have hM : subMatZ A e = M₁.updateRow r' (M₁ r' + subMatZ A₂ e r') := by
      ext i j
      by_cases hi : i = r'
      · subst hi
        simp only [updateRow_self, Pi.add_apply, M₁, subMatZ, of_apply]
        exact hrow _ (Subtype.prop _)
      · rw [updateRow_ne hi]
        simp only [M₁, subMatZ, of_apply]
        exact (h₁ i i.2 (fun e' => hi (Subtype.ext e')) _ (Subtype.prop _)).symm
    have hM₂ : subMatZ A₂ e = M₁.updateRow r' (subMatZ A₂ e r') := by
      ext i j
      by_cases hi : i = r'
      · subst hi; rw [updateRow_self]
      · rw [updateRow_ne hi]
        simp only [M₁, subMatZ, of_apply]
        rw [h₂ i i.2 (fun e' => hi (Subtype.ext e')) _ (Subtype.prop _),
          h₁ i i.2 (fun e' => hi (Subtype.ext e')) _ (Subtype.prop _)]
    have hdet : (subMatZ A e).det = M₁.det + (subMatZ A₂ e).det := by
      rw [hM, det_updateRow_add, updateRow_eq_self, ← hM₂]
    rw [hdet]
    exact Int.natAbs_add_le _ _
  · exact Nat.zero_le _

/-- **Block triangular factorization**, zero block `R₁ × C₂`. -/
theorem detAbsZ_block₁₂ (A : ι → κ → ℤ) {R₁ R₂ : Finset ι} {C₁ C₂ : Finset κ}
    (hR : Disjoint R₁ R₂) (hC : Disjoint C₁ C₂) (hcard : R₁.card = C₁.card)
    (h0 : ∀ i ∈ R₁, ∀ j ∈ C₂, A i j = 0) :
    detAbsZ A (R₁ ∪ R₂) (C₁ ∪ C₂) = detAbsZ A R₁ C₁ * detAbsZ A R₂ C₂ := by
  by_cases h₂ : R₂.card = C₂.card
  · set e₁ : R₁ ≃ C₁ := Fintype.equivOfCardEq (by simpa using hcard)
    set e₂ : R₂ ≃ C₂ := Fintype.equivOfCardEq (by simpa using h₂)
    set f := Equiv.Finset.union R₁ R₂ hR
    set g := (Equiv.sumCongr e₁ e₂).trans (Equiv.Finset.union C₁ C₂ hC)
    have hN : (Matrix.of fun a b => A (f a) (g b)) =
        Matrix.fromBlocks (Matrix.of fun a b : R₁ => A a (e₁ b)) 0
          (Matrix.of fun (a : R₂) (b : R₁) => A a (e₁ b)) (Matrix.of fun a b : R₂ => A a (e₂ b)) := by
      ext (a | a) (b | b)
      · simp [f, g]
      · simp only [f, g, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
          Equiv.Finset.union_symm_inl, Equiv.Finset.union_symm_inr, of_apply,
          fromBlocks_apply₁₂, zero_apply]
        exact h0 _ a.2 _ (e₂ b).2
      · simp [f, g]
      · simp [f, g]
    rw [detAbsZ_eq_of_equiv A f g, hN, det_fromBlocks_zero₁₂, Int.natAbs_mul,
      detAbsZ_eq_of_equiv A (Equiv.refl R₁) e₁, detAbsZ_eq_of_equiv A (Equiv.refl R₂) e₂]
    rfl
  · rw [detAbsZ_of_card_ne A h₂, mul_zero, detAbsZ_of_card_ne]
    rw [card_union_of_disjoint hR, card_union_of_disjoint hC]
    omega

/-- **Block triangular factorization**, zero block `R₂ × C₁`. -/
theorem detAbsZ_block₂₁ (A : ι → κ → ℤ) {R₁ R₂ : Finset ι} {C₁ C₂ : Finset κ}
    (hR : Disjoint R₁ R₂) (hC : Disjoint C₁ C₂) (hcard : R₁.card = C₁.card)
    (h0 : ∀ i ∈ R₂, ∀ j ∈ C₁, A i j = 0) :
    detAbsZ A (R₁ ∪ R₂) (C₁ ∪ C₂) = detAbsZ A R₁ C₁ * detAbsZ A R₂ C₂ := by
  rw [← detAbsZ_transpose A, ← detAbsZ_transpose A R₁, ← detAbsZ_transpose A R₂]
  exact detAbsZ_block₁₂ (fun j i => A i j) hC hR hcard.symm fun j hj i hi => h0 i hi j hj

/-- A `1 × 1` submatrix. -/
theorem detAbsZ_singleton (A : ι → κ → ℤ) (r : ι) (c : κ) :
    detAbsZ A {r} {c} = (A r c).natAbs := by
  let f : Unit ≃ ({r} : Finset ι) := ⟨fun _ => ⟨r, mem_singleton_self r⟩, fun _ => (),
    fun _ => rfl, fun x => Subtype.ext (mem_singleton.mp x.2).symm⟩
  let g : Unit ≃ ({c} : Finset κ) := ⟨fun _ => ⟨c, mem_singleton_self c⟩, fun _ => (),
    fun _ => rfl, fun x => Subtype.ext (mem_singleton.mp x.2).symm⟩
  rw [detAbsZ_eq_of_equiv A f g, det_unique]
  rfl

/-- **Forced edge**: if `c` is the only possible neighbour of the row `r` in `C`, then
`|det H| = |A r c| · |det (H - r - c)|`. -/
theorem detAbsZ_of_row_single (A : ι → κ → ℤ) {R : Finset ι} {C : Finset κ} {r : ι} {c : κ}
    (hr : r ∈ R) (hc : c ∈ C) (h : ∀ j ∈ C, j ≠ c → A r j = 0) :
    detAbsZ A R C = (A r c).natAbs * detAbsZ A (R.erase r) (C.erase c) := by
  have eR : R = {r} ∪ R.erase r := by rw [← insert_eq, insert_erase hr]
  have eC : C = {c} ∪ C.erase c := by rw [← insert_eq, insert_erase hc]
  rw [eR, eC, detAbsZ_block₁₂ A (disjoint_singleton_left.mpr (not_mem_erase r R))
    (disjoint_singleton_left.mpr (not_mem_erase c C)) (by simp), detAbsZ_singleton,
    ← eR, ← eC]
  intro i hi j hj
  rw [mem_singleton.mp hi]
  exact h j (mem_of_mem_erase hj) (ne_of_mem_erase hj)

/-- **The Laplace inequality** (vertex expansion, I1): for a row `r ∈ R`,
`|det H| ≤ Σ_{c ∈ C} |A r c| · |det (H - r - c)|`. -/
theorem detAbsZ_le_row (A : ι → κ → ℤ) {R : Finset ι} {C : Finset κ} {r : ι} (hr : r ∈ R) :
    detAbsZ A R C ≤ ∑ c ∈ C, (A r c).natAbs * detAbsZ A (R.erase r) (C.erase c) := by
  -- the row `r` restricted to `S ⊆ C`
  suffices key : ∀ S : Finset κ, S ⊆ C → ∀ A' : ι → κ → ℤ,
      (∀ i ∈ R, i ≠ r → ∀ j ∈ C, A' i j = A i j) →
      (∀ j ∈ C, A' r j = if j ∈ S then A r j else 0) →
      detAbsZ A' R C ≤ ∑ c ∈ S, (A r c).natAbs * detAbsZ A (R.erase r) (C.erase c) by
    exact key C subset_rfl A (fun _ _ _ _ _ => rfl) fun j hj => by rw [if_pos hj]
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ A' _ hrow
    rw [detAbsZ_eq_zero_of_row A' hr fun j hj => by rw [hrow j hj, if_neg (not_mem_empty j)]]
    exact Nat.zero_le _
  | @insert c₀ S hc₀ ih =>
    intro hS A' hoff hrow
    have hc₀C : c₀ ∈ C := hS (mem_insert_self c₀ S)
    set A₁ : ι → κ → ℤ := fun i j => if i = r then (if j = c₀ then A r j else 0) else A' i j
    set A₂ : ι → κ → ℤ := fun i j => if i = r then (if j ∈ S then A r j else 0) else A' i j
    have hsplit := detAbsZ_le_add (C := C) A' A₁ A₂ hr
      (fun j hj => by
        rw [hrow j hj]
        simp only [A₁, A₂, if_true, mem_insert]
        by_cases h1 : j = c₀
        · subst h1; simp [hc₀]
        · by_cases h2 : j ∈ S <;> simp [h1, h2])
      (fun i _ hi j _ => by simp [A₁, hi]) (fun i _ hi j _ => by simp [A₂, hi])
    have h₁ : detAbsZ A₁ R C = (A r c₀).natAbs * detAbsZ A (R.erase r) (C.erase c₀) := by
      rw [detAbsZ_of_row_single A₁ hr hc₀C fun j _ hj => by simp [A₁, hj]]
      simp only [A₁, if_true]
      congr 1
      exact detAbsZ_congr fun i hi j hj => by
        rw [if_neg (ne_of_mem_erase hi)]
        exact hoff i (mem_of_mem_erase hi) (ne_of_mem_erase hi) j (mem_of_mem_erase hj)
    have h₂ := ih (fun j hj => hS (mem_insert_of_mem hj)) A₂
      (fun i hi hir j hj => by simp only [A₂, if_neg hir]; exact hoff i hi hir j hj)
      (fun j _ => by simp [A₂])
    rw [sum_insert hc₀]
    exact hsplit.trans (by rw [h₁]; exact Nat.add_le_add_left h₂ _)

/-- **The Laplace inequality along a column.** -/
theorem detAbsZ_le_col (A : ι → κ → ℤ) {R : Finset ι} {C : Finset κ} {c : κ} (hc : c ∈ C) :
    detAbsZ A R C ≤ ∑ r ∈ R, (A r c).natAbs * detAbsZ A (R.erase r) (C.erase c) := by
  rw [← detAbsZ_transpose]
  refine (detAbsZ_le_row (fun j i => A i j) hc).trans (le_of_eq (sum_congr rfl fun r _ => ?_))
  rw [detAbsZ_transpose]

/-- **Forced edge along a column.** -/
theorem detAbsZ_of_col_single (A : ι → κ → ℤ) {R : Finset ι} {C : Finset κ} {r : ι} {c : κ}
    (hr : r ∈ R) (hc : c ∈ C) (h : ∀ i ∈ R, i ≠ r → A i c = 0) :
    detAbsZ A R C = (A r c).natAbs * detAbsZ A (R.erase r) (C.erase c) := by
  rw [← detAbsZ_transpose, detAbsZ_of_row_single (fun j i => A i j) hc hr h, detAbsZ_transpose]

/-- **Row operations**: adding `t` times the row `x` to the row `y ≠ x` does not change `|det|`. -/
theorem detAbsZ_row_add_smul (A : ι → κ → ℤ) {R : Finset ι} {C : Finset κ} {x y : ι}
    (hx : x ∈ R) (hy : y ∈ R) (hxy : x ≠ y) (t : ℤ) :
    detAbsZ (fun i j => if i = y then A y j + t * A x j else A i j) R C = detAbsZ A R C := by
  unfold detAbsZ
  split_ifs with hc
  · set e : R ≃ C := Fintype.equivOfCardEq (by simpa using hc)
    set x' : R := ⟨x, hx⟩
    set y' : R := ⟨y, hy⟩
    have hne : y' ≠ x' := fun h => hxy (congrArg Subtype.val h).symm
    have hM : subMatZ (fun i j => if i = y then A y j + t * A x j else A i j) e =
        (subMatZ A e).updateRow y' (subMatZ A e y' + t • subMatZ A e x') := by
      ext i j
      by_cases hi : i = y'
      · subst hi; simp [subMatZ, y', x']
      · rw [updateRow_ne hi]
        have : (i : ι) ≠ y := fun h => hi (Subtype.ext h)
        simp [subMatZ, this]
    rw [hM, det_updateRow_add_smul_self _ hne]
  · rfl

/-- **The row-difference expansion** (the 4-cycle rule): for rows `r₁ ≠ r₂`, subtracting `r₁`
from `r₂` and expanding along `r₂` gives
`|det H| ≤ Σ_{c ∈ C} |A r₂ c - A r₁ c| · |det (H - r₂ - c)|`. For a 0-1 matrix the coefficient is
`1` exactly on `N(r₁) Δ N(r₂)` and `0` elsewhere. -/
theorem detAbsZ_le_rowDiff (A : ι → κ → ℤ) {R : Finset ι} {C : Finset κ} {r₁ r₂ : ι}
    (h₁ : r₁ ∈ R) (h₂ : r₂ ∈ R) (hne : r₁ ≠ r₂) :
    detAbsZ A R C ≤ ∑ c ∈ C, (A r₂ c - A r₁ c).natAbs * detAbsZ A (R.erase r₂) (C.erase c) := by
  rw [← detAbsZ_row_add_smul A h₁ h₂ hne (-1)]
  refine (detAbsZ_le_row _ h₂).trans (le_of_eq (sum_congr rfl fun c _ => ?_))
  congr 1
  · simp only [if_true]; ring_nf
  · exact detAbsZ_congr fun i hi j _ => by rw [if_neg (ne_of_mem_erase hi)]

/-- Rows `R₁ ⊆ R` whose entries inside `C` all lie in columns of `C₁`, with `|C₁| < |R₁|`, give
`|det| = 0` (the rows are dependent). Proved from the Laplace inequality by induction on `|C₁|`. -/
theorem detAbsZ_eq_zero_of_rows (A : ι → κ → ℤ) : ∀ (k : ℕ) (C₁ : Finset κ), C₁.card = k →
    ∀ (R R₁ : Finset ι) (C : Finset κ), R₁ ⊆ R → C₁.card < R₁.card →
      (∀ i ∈ R₁, ∀ j ∈ C, j ∉ C₁ → A i j = 0) → detAbsZ A R C = 0 := by
  intro k
  induction k with
  | zero =>
    intro C₁ hk R R₁ C hsub hlt h0
    obtain ⟨r, hr⟩ : R₁.Nonempty := card_pos.mp (by omega)
    exact detAbsZ_eq_zero_of_row A (hsub hr) fun j hj =>
      h0 r hr j hj (by rw [card_eq_zero.mp hk]; exact not_mem_empty j)
  | succ k ih =>
    intro C₁ hk R R₁ C hsub hlt h0
    obtain ⟨r, hr⟩ : R₁.Nonempty := card_pos.mp (by omega)
    refine Nat.eq_zero_of_le_zero ((detAbsZ_le_row A (hsub hr)).trans (le_of_eq ?_))
    refine sum_eq_zero fun c hc => ?_
    by_cases hc₁ : c ∈ C₁
    · rw [ih (C₁.erase c) (by rw [card_erase_of_mem hc₁, hk]; omega) (R.erase r) (R₁.erase r)
        (C.erase c) (erase_subset_erase r hsub)
        (by rw [card_erase_of_mem hc₁, card_erase_of_mem hr]; omega)
        (fun i hi j hj hj₁ => h0 i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)
          (fun h => hj₁ (mem_erase.mpr ⟨ne_of_mem_erase hj, h⟩))), mul_zero]
    · rw [h0 r hr c hc hc₁, Int.natAbs_zero, zero_mul]

/-- **Components** (no edges between the parts): `|det (S ∪ T)| = |det S| · |det T|`, including the
unbalanced case, where both sides vanish. -/
theorem detAbsZ_union_noedge (A : ι → κ → ℤ) {R₁ R₂ : Finset ι} {C₁ C₂ : Finset κ}
    (hR : Disjoint R₁ R₂) (hC : Disjoint C₁ C₂) (h12 : ∀ i ∈ R₁, ∀ j ∈ C₂, A i j = 0)
    (h21 : ∀ i ∈ R₂, ∀ j ∈ C₁, A i j = 0) :
    detAbsZ A (R₁ ∪ R₂) (C₁ ∪ C₂) = detAbsZ A R₁ C₁ * detAbsZ A R₂ C₂ := by
  by_cases hc : R₁.card = C₁.card
  · exact detAbsZ_block₁₂ A hR hC hc h12
  · rw [detAbsZ_of_card_ne A hc, zero_mul]
    rcases Nat.lt_or_gt_of_ne hc with hlt | hlt
    · by_cases hcard : (R₁ ∪ R₂).card = (C₁ ∪ C₂).card
      · rw [card_union_of_disjoint hR, card_union_of_disjoint hC] at hcard
        exact detAbsZ_eq_zero_of_rows A _ C₂ rfl (R₁ ∪ R₂) R₂ (C₁ ∪ C₂) subset_union_right
          (by omega) fun i hi j hj hj₂ => h21 i hi j ((mem_union.mp hj).resolve_right hj₂)
      · exact detAbsZ_of_card_ne A hcard
    · exact detAbsZ_eq_zero_of_rows A _ C₁ rfl (R₁ ∪ R₂) R₁ (C₁ ∪ C₂) subset_union_left hlt
        fun i hi j hj hj₁ => h12 i hi j ((mem_union.mp hj).resolve_left hj₁)

/-- **Edge expansion**: `|det H| ≤ |det (H - rc)| + |A r c| · |det (H - r - c)|`. -/
theorem detAbsZ_le_edge (A : ι → κ → ℤ) {R : Finset ι} {C : Finset κ} {r : ι} {c : κ}
    (hr : r ∈ R) (hc : c ∈ C) :
    detAbsZ A R C ≤ detAbsZ (fun i j => if i = r ∧ j = c then 0 else A i j) R C +
      (A r c).natAbs * detAbsZ A (R.erase r) (C.erase c) := by
  set A₁ : ι → κ → ℤ := fun i j => if i = r ∧ j = c then 0 else A i j
  set A₂ : ι → κ → ℤ := fun i j => if i = r then (if j = c then A r c else 0) else A i j
  refine (detAbsZ_le_add (C := C) A A₁ A₂ hr ?_ ?_ ?_).trans (le_of_eq ?_)
  · intro j _; by_cases hj : j = c <;> simp [A₁, A₂, hj]
  · intro i _ hi j _; simp [A₁, hi]
  · intro i _ hi j _; simp [A₂, hi]
  · rw [detAbsZ_of_row_single A₂ hr hc (fun j _ hj => by simp [A₂, hj])]
    congr 2
    · simp [A₂]
    · exact detAbsZ_congr fun i hi j _ => by simp [A₂, ne_of_mem_erase hi]

/-- **Bridges** (the cut identity I6 with the single cut edge `st`):
`|det H| ≤ |det S| |det T| + |A s t| |det (S - s)| |det (T - t)|`. -/
theorem detAbsZ_bridge (A : ι → κ → ℤ) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) {s : ι} {t : κ} (hs : s ∈ RS) (ht : t ∈ CT)
    (h1 : ∀ i ∈ RS, ∀ j ∈ CT, (i, j) ≠ (s, t) → A i j = 0)
    (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0) :
    detAbsZ A (RS ∪ RT) (CS ∪ CT) ≤ detAbsZ A RS CS * detAbsZ A RT CT +
      (A s t).natAbs * (detAbsZ A (RS.erase s) CS * detAbsZ A RT (CT.erase t)) := by
  have hsT : s ∉ RT := fun h => disjoint_left.mp hR hs h
  have htS : t ∉ CS := fun h => disjoint_right.mp hC ht h
  refine (detAbsZ_le_edge A (mem_union_left RT hs) (mem_union_right CS ht)).trans (le_of_eq ?_)
  congr 1
  · rw [detAbsZ_union_noedge _ hR hC]
    · congr 1
      · exact detAbsZ_congr fun i _ j hj => by
          simp only [ite_eq_right_iff, and_imp]; intro _ hjt; exact absurd (hjt ▸ hj) htS
      · exact detAbsZ_congr fun i hi j _ => by
          simp only [ite_eq_right_iff, and_imp]; intro his; exact absurd (his ▸ hi) hsT
    · intro i hi j hj
      by_cases hij : i = s ∧ j = t
      · simp [hij]
      · simp only [if_neg hij]
        exact h1 i hi j hj fun e => hij ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    · intro i hi j hj
      have : ¬ (i = s ∧ j = t) := fun h => hsT (h.1 ▸ hi)
      simp only [if_neg this]
      exact h2 i hi j hj
  · rw [erase_union_distrib, erase_union_distrib, erase_eq_of_not_mem hsT,
      erase_eq_of_not_mem htS, detAbsZ_union_noedge _ (disjoint_of_subset_left (erase_subset _ _) hR)
        (disjoint_of_subset_right (erase_subset _ _) hC)]
    · intro i hi j hj
      exact h1 i (mem_of_mem_erase hi) j (mem_of_mem_erase hj) fun e =>
        ne_of_mem_erase hi (congrArg Prod.fst e)
    · intro i hi j hj
      exact h2 i hi j hj

/-- **Rule V** (the 2-vertex-cut inequality). A row `r` and a column `c` separate the graph into a
balanced part `Z = (RZ, CZ)` and the rest `Y = (RY, CY)` (no edges between `Z` and `Y`). Then
`|det G| ≤ |det Z| · |det (Y + r + c)| + |det (Z + r + c)°| · |det Y|`, where `°` deletes the entry
`(r, c)`. Proof: split the row `r` into its part on `CZ` and its part on `{c} ∪ CY`; each piece is
block triangular. (This is the absolute-value form of the identity
`det G = det Z · det (Y + r + c) ± det (Z + r + c)° · det Y` of the informal proof.) -/
theorem detAbsZ_ruleV (A : ι → κ → ℤ) {RZ RY : Finset ι} {CZ CY : Finset κ} {r : ι} {c : κ}
    (hR : Disjoint RZ RY) (hC : Disjoint CZ CY) (hrZ : r ∉ RZ) (hrY : r ∉ RY) (hcZ : c ∉ CZ)
    (hcY : c ∉ CY) (hZ : RZ.card = CZ.card) (hZY : ∀ i ∈ RZ, ∀ j ∈ CY, A i j = 0)
    (hYZ : ∀ i ∈ RY, ∀ j ∈ CZ, A i j = 0) :
    detAbsZ A (insert r (RZ ∪ RY)) (insert c (CZ ∪ CY)) ≤
      detAbsZ A RZ CZ * detAbsZ A (insert r RY) (insert c CY) +
        detAbsZ (fun i j => if i = r ∧ j = c then 0 else A i j) (insert r RZ) (insert c CZ) *
          detAbsZ A RY CY := by
  set A₁ : ι → κ → ℤ := fun i j => if i = r then (if j ∈ CZ then A r j else 0) else A i j
  set A₂ : ι → κ → ℤ := fun i j => if i = r then (if j ∈ CZ then 0 else A r j) else A i j
  have hsplit := detAbsZ_le_add (R := insert r (RZ ∪ RY)) (C := insert c (CZ ∪ CY)) A A₁ A₂
    (mem_insert_self r _)
    (fun j _ => by by_cases hj : j ∈ CZ <;> simp [A₁, A₂, hj])
    (fun i _ hi j _ => by simp [A₁, hi]) (fun i _ hi j _ => by simp [A₂, hi])
  have hdisjY : Disjoint (insert r RZ) RY := disjoint_insert_left.mpr ⟨hrY, hR⟩
  have hdisjCY : Disjoint (insert c CZ) CY := disjoint_insert_left.mpr ⟨hcY, hC⟩
  have h₁ : detAbsZ A₁ (insert r (RZ ∪ RY)) (insert c (CZ ∪ CY)) =
      detAbsZ (fun i j => if i = r ∧ j = c then 0 else A i j) (insert r RZ) (insert c CZ) *
        detAbsZ A RY CY := by
    rw [← insert_union, ← insert_union, detAbsZ_block₁₂ A₁ hdisjY hdisjCY
      (by rw [card_insert_of_not_mem hrZ, card_insert_of_not_mem hcZ, hZ])]
    · congr 1
      · refine detAbsZ_congr fun i _ j hj => ?_
        by_cases hi : i = r
        · subst hi
          rcases mem_insert.mp hj with rfl | hj'
          · simp [A₁, hcZ]
          · have : j ≠ c := fun h => hcZ (h ▸ hj')
            simp [A₁, hj', this]
        · simp [A₁, hi]
      · exact detAbsZ_congr fun i hi j _ => by
          have : i ≠ r := fun h => hrY (h ▸ hi)
          simp [A₁, this]
    · intro i hi j hj
      have hjZ : j ∉ CZ := fun h => disjoint_left.mp hC h hj
      rcases mem_insert.mp hi with rfl | hi'
      · simp [A₁, hjZ]
      · have : i ≠ r := fun h => hrZ (h ▸ hi')
        simp only [A₁, if_neg this]
        exact hZY i hi' j hj
  have hdisjZ : Disjoint RZ (insert r RY) := disjoint_insert_right.mpr ⟨hrZ, hR⟩
  have hdisjCZ : Disjoint CZ (insert c CY) := disjoint_insert_right.mpr ⟨hcZ, hC⟩
  have h₂ : detAbsZ A₂ (insert r (RZ ∪ RY)) (insert c (CZ ∪ CY)) =
      detAbsZ A RZ CZ * detAbsZ A (insert r RY) (insert c CY) := by
    rw [← union_insert, ← union_insert, detAbsZ_block₂₁ A₂ hdisjZ hdisjCZ hZ]
    · congr 1
      · exact detAbsZ_congr fun i hi j _ => by
          have : i ≠ r := fun h => hrZ (h ▸ hi)
          simp [A₂, this]
      · refine detAbsZ_congr fun i _ j hj => ?_
        by_cases hi : i = r
        · subst hi
          have hjZ : j ∉ CZ := by
            rcases mem_insert.mp hj with rfl | hj'
            · exact hcZ
            · exact fun h => disjoint_left.mp hC h hj'
          simp [A₂, hjZ]
        · simp [A₂, hi]
    · intro i hi j hj
      rcases mem_insert.mp hi with rfl | hi'
      · simp [A₂, hj]
      · have : i ≠ r := fun h => hrY (h ▸ hi')
        simp only [A₂, if_neg this]
        exact hYZ i hi' j hj
  rw [h₁, h₂] at hsplit
  rw [add_comm (detAbsZ A RZ CZ * _)]
  exact hsplit

/-- Multilinearity of `det` in one row, over a finite sum. -/
theorem det_updateRow_finset_sum {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ)
    (u : n) {α : Type*} [DecidableEq α] (s : Finset α) (v : α → n → ℤ) :
    (M.updateRow u (∑ a ∈ s, v a)).det = ∑ a ∈ s, (M.updateRow u (v a)).det := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    exact det_eq_zero_of_row_eq_zero u fun j => by simp
  | @insert a s ha ih => rw [sum_insert ha, det_updateRow_add, ih, sum_insert ha]

/-! ### The `ℕ` weight matrices of the graph framework -/

theorem detAbsSub_of_card_ne (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ}
    (h : R.card ≠ C.card) : detAbsSub A R C = 0 :=
  detAbsZ_of_card_ne _ h

theorem detAbsSub_congr {A A' : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}
    (h : ∀ i ∈ R, ∀ j ∈ C, A i j = A' i j) : detAbsSub A R C = detAbsSub A' R C :=
  detAbsZ_congr fun i hi j hj => by rw [h i hi j hj]

theorem detAbsSub_transpose (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) :
    detAbsSub (fun j i => A i j) C R = detAbsSub A R C :=
  detAbsZ_transpose _ R C

/-- **The Laplace inequality** (vertex expansion at a row). -/
theorem detAbsSub_le_row (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ} {r : ι} (hr : r ∈ R) :
    detAbsSub A R C ≤ ∑ c ∈ C, A r c * detAbsSub A (R.erase r) (C.erase c) :=
  detAbsZ_le_row _ hr

/-- **The Laplace inequality** (vertex expansion at a column). -/
theorem detAbsSub_le_col (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ} {c : κ} (hc : c ∈ C) :
    detAbsSub A R C ≤ ∑ r ∈ R, A r c * detAbsSub A (R.erase r) (C.erase c) :=
  detAbsZ_le_col _ hc

/-- **Forced edge at a row.** -/
theorem detAbsSub_of_row_single (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ} {r : ι} {c : κ}
    (hr : r ∈ R) (hc : c ∈ C) (h : ∀ j ∈ C, j ≠ c → A r j = 0) :
    detAbsSub A R C = A r c * detAbsSub A (R.erase r) (C.erase c) := by
  unfold detAbsSub
  rw [detAbsZ_of_row_single _ hr hc fun j hj hjc => by rw [h j hj hjc, Nat.cast_zero]]
  rfl

/-- **Forced edge at a column.** -/
theorem detAbsSub_of_col_single (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ} {r : ι} {c : κ}
    (hr : r ∈ R) (hc : c ∈ C) (h : ∀ i ∈ R, i ≠ r → A i c = 0) :
    detAbsSub A R C = A r c * detAbsSub A (R.erase r) (C.erase c) := by
  unfold detAbsSub
  rw [detAbsZ_of_col_single _ hr hc fun i hi hir => by rw [h i hi hir, Nat.cast_zero]]
  rfl

/-- A row with no neighbour in `C` gives `|det| = 0`. -/
theorem detAbsSub_eq_zero_of_row (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ} {r : ι}
    (hr : r ∈ R) (h : ∀ j ∈ C, A r j = 0) : detAbsSub A R C = 0 :=
  detAbsZ_eq_zero_of_row _ hr fun j hj => by rw [h j hj, Nat.cast_zero]

/-- Block factorization with no edges from `R₁` to `C₂`. -/
theorem detAbsSub_block₁₂ (A : ι → κ → ℕ) {R₁ R₂ : Finset ι} {C₁ C₂ : Finset κ}
    (hR : Disjoint R₁ R₂) (hC : Disjoint C₁ C₂) (hcard : R₁.card = C₁.card)
    (h0 : ∀ i ∈ R₁, ∀ j ∈ C₂, A i j = 0) :
    detAbsSub A (R₁ ∪ R₂) (C₁ ∪ C₂) = detAbsSub A R₁ C₁ * detAbsSub A R₂ C₂ :=
  detAbsZ_block₁₂ _ hR hC hcard fun i hi j hj => by rw [h0 i hi j hj, Nat.cast_zero]

/-- Block factorization with no edges from `R₂` to `C₁`. -/
theorem detAbsSub_block₂₁ (A : ι → κ → ℕ) {R₁ R₂ : Finset ι} {C₁ C₂ : Finset κ}
    (hR : Disjoint R₁ R₂) (hC : Disjoint C₁ C₂) (hcard : R₁.card = C₁.card)
    (h0 : ∀ i ∈ R₂, ∀ j ∈ C₁, A i j = 0) :
    detAbsSub A (R₁ ∪ R₂) (C₁ ∪ C₂) = detAbsSub A R₁ C₁ * detAbsSub A R₂ C₂ :=
  detAbsZ_block₂₁ _ hR hC hcard fun i hi j hj => by rw [h0 i hi j hj, Nat.cast_zero]

/-- **The containment rule R⊆** (exact): if `N(x) ⊆ N(y)` inside `C` (as weights, `A x ≤ A y`),
replacing the row `y` by `y - x` does not change `|det|`. For a 0-1 matrix the new row is again
0-1, with `|N(x)|` fewer ones. -/
theorem detAbsSub_containment (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ} {x y : ι}
    (hx : x ∈ R) (hy : y ∈ R) (hxy : x ≠ y) (hsub : ∀ j ∈ C, A x j ≤ A y j) :
    detAbsSub (fun i j => if i = y then A y j - A x j else A i j) R C = detAbsSub A R C := by
  unfold detAbsSub
  rw [← detAbsZ_row_add_smul (fun i j => (A i j : ℤ)) hx hy hxy (-1)]
  refine detAbsZ_congr fun i _ j hj => ?_
  by_cases hi : i = y
  · subst hi
    simp only [if_true]
    rw [Nat.cast_sub (hsub j hj)]
    ring
  · simp [hi]

/-- **Edge expansion** for the graph framework: `|det H| ≤ |det (H - rc)| + A r c · |det (H - r - c)|`. -/
theorem detAbsSub_le_edge (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ} {r : ι} {c : κ}
    (hr : r ∈ R) (hc : c ∈ C) :
    detAbsSub A R C ≤ detAbsSub (delEdge A r c) R C + A r c * detAbsSub A (R.erase r) (C.erase c) := by
  have e : (fun i j => ((delEdge A r c i j : ℕ) : ℤ)) =
      fun i j => if i = r ∧ j = c then 0 else (A i j : ℤ) := by
    ext i j; unfold delEdge; split_ifs <;> simp
  unfold detAbsSub
  rw [e]
  exact detAbsZ_le_edge _ hr hc

/-- **Components** for the graph framework: no edges between the parts. -/
theorem detAbsSub_union_noedge (A : ι → κ → ℕ) {R₁ R₂ : Finset ι} {C₁ C₂ : Finset κ}
    (hR : Disjoint R₁ R₂) (hC : Disjoint C₁ C₂) (h12 : ∀ i ∈ R₁, ∀ j ∈ C₂, A i j = 0)
    (h21 : ∀ i ∈ R₂, ∀ j ∈ C₁, A i j = 0) :
    detAbsSub A (R₁ ∪ R₂) (C₁ ∪ C₂) = detAbsSub A R₁ C₁ * detAbsSub A R₂ C₂ :=
  detAbsZ_union_noedge _ hR hC (fun i hi j hj => by rw [h12 i hi j hj, Nat.cast_zero])
    (fun i hi j hj => by rw [h21 i hi j hj, Nat.cast_zero])

/-- **Bridges** for the graph framework. -/
theorem detAbsSub_bridge (A : ι → κ → ℕ) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) {s : ι} {t : κ} (hs : s ∈ RS) (ht : t ∈ CT)
    (h1 : ∀ i ∈ RS, ∀ j ∈ CT, (i, j) ≠ (s, t) → A i j = 0)
    (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0) :
    detAbsSub A (RS ∪ RT) (CS ∪ CT) ≤ detAbsSub A RS CS * detAbsSub A RT CT +
      A s t * (detAbsSub A (RS.erase s) CS * detAbsSub A RT (CT.erase t)) :=
  (detAbsZ_bridge (fun i j => (A i j : ℤ)) hR hC hs ht
    (fun i hi j hj hne => by simp only [h1 i hi j hj hne, Nat.cast_zero])
    (fun i hi j hj => by simp only [h2 i hi j hj, Nat.cast_zero])).trans (le_of_eq (by simp; rfl))

/-- **Edge averaging (I2), exact for determinants.** For a row `u` with neighbourhood `N` in `C`,
`Σ_{w ∈ N} det (H - uw) = (|N| - 1) det H` (row `u` of the left side sums to `(|N| - 1)` times row
`u`), hence `(|N| - 1) |det H| ≤ Σ_{w ∈ N} |det (H - uw)|`. -/
theorem detAbsSub_edge_average (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ} {u : ι}
    (hu : u ∈ R) :
    ((C.filter fun w => A u w ≠ 0).card - 1) * detAbsSub A R C ≤
      ∑ w ∈ C.filter (fun w => A u w ≠ 0), detAbsSub (delEdge A u w) R C := by
  set N := C.filter fun w => A u w ≠ 0 with hN
  unfold detAbsSub detAbsZ
  split_ifs with hc
  · set e : R ≃ C := Fintype.equivOfCardEq (by simpa using hc)
    set u' : R := ⟨u, hu⟩
    set M := subMatZ (fun i j => (A i j : ℤ)) e
    set v : κ → R → ℤ := fun w j => if (e j : κ) = w then 0 else (A u (e j) : ℤ)
    have hMw : ∀ w, subMatZ (fun i j => (delEdge A u w i j : ℤ)) e = M.updateRow u' (v w) := by
      intro w; ext i j
      by_cases hi : i = u'
      · subst hi
        by_cases hj : (e j : κ) = w <;> simp [M, v, subMatZ, delEdge, u', hj]
      · rw [updateRow_ne hi]
        have : (i : ι) ≠ u := fun h => hi (Subtype.ext h)
        simp [M, subMatZ, delEdge, this]
    have hsum : ∑ w ∈ N, v w = ((N.card : ℤ) - 1) • M u' := by
      ext j
      rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp only [v, M, subMatZ, of_apply, u']
      by_cases hj : (e j : κ) ∈ N
      · rw [← add_sum_erase N _ hj, if_pos rfl, zero_add,
          sum_congr rfl (fun w hw => if_neg (fun h => (ne_of_mem_erase hw) h.symm)), sum_const,
          card_erase_of_mem hj, nsmul_eq_mul, Nat.cast_sub (card_pos.mpr ⟨_, hj⟩)]
        push_cast; ring
      · have h0 : A u (e j) = 0 := by
          by_contra h; exact hj (mem_filter.mpr ⟨(e j).2, h⟩)
        simp [h0]
    have key : ((N.card : ℤ) - 1) * M.det =
        ∑ w ∈ N, (subMatZ (fun i j => (delEdge A u w i j : ℤ)) e).det := by
      rw [sum_congr rfl (fun w _ => by rw [hMw w]), ← det_updateRow_finset_sum, hsum,
        det_updateRow_smul, updateRow_eq_self]
    have habs : ((N.card - 1 : ℕ) : ℤ) * |M.det| ≤
        ∑ w ∈ N, |(subMatZ (fun i j => (delEdge A u w i j : ℤ)) e).det| := by
      rcases Nat.eq_zero_or_pos N.card with h0 | hpos
      · rw [h0, Nat.zero_sub, Nat.cast_zero, zero_mul]
        exact sum_nonneg fun _ _ => abs_nonneg _
      · rw [Nat.cast_sub hpos, Nat.cast_one]
        have hn1 : (0 : ℤ) ≤ (N.card : ℤ) - 1 := by
          have : (1 : ℤ) ≤ N.card := by exact_mod_cast hpos
          linarith
        calc ((N.card : ℤ) - 1) * |M.det| = |((N.card : ℤ) - 1) * M.det| := by
              rw [abs_mul, abs_of_nonneg hn1]
          _ = |∑ w ∈ N, (subMatZ (fun i j => (delEdge A u w i j : ℤ)) e).det| := by rw [key]
          _ ≤ _ := abs_sum_le_sum_abs _ _
    have h' : (((N.card - 1) * M.det.natAbs : ℕ) : ℤ) ≤
        ((∑ w ∈ N, (subMatZ (fun i j => (delEdge A u w i j : ℤ)) e).det.natAbs : ℕ) : ℤ) := by
      push_cast
      simpa only [Int.natCast_natAbs] using habs
    exact_mod_cast h'
  · simp

end DetSub

end ABW
