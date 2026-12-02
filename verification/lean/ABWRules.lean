import ABWMatchings
import ABWArith

/-!
# Rule lemmas (Milestone 5, first part)

The potential of a bipartite graph `H = (R, C)` (rows `R ⊆ ι`, columns `C ⊆ κ`, edges the nonzero
entries of a 0-1 matrix `A`) is `Ψ(H) = μ^|V| ∏_v ψ(deg v)`; degrees are computed inside `H`.
`IHBound A R C B` is the induction hypothesis `pm(H) ≤ B · Ψ(H)`, where `B` is the bound `b'`
(the product over the components of `H` of `h(Y)` for members of `E` and of the class bound `b(Y)`
otherwise; computing `B` from the components belongs to M6, so it is a parameter here).

We prove how `Ψ` changes when a row, a column, or an adjacent pair is deleted
(`Psi_erase_row`, `Psi_erase_col`, `Psi_erase_pair`), and turn identities + local factors + the
induction hypothesis into the parent bound for the leaf rule (P1), threads of length 1 and 2
(P7), and bridges (P3).
-/

open Finset

namespace ABW

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Degree of the row `i` in the graph on `(R, C)`. -/
def rdeg (A : ι → κ → ℕ) (C : Finset κ) (i : ι) : ℕ := (C.filter fun j => A i j ≠ 0).card

/-- Degree of the column `j` in the graph on `(R, C)`. -/
def cdeg (A : ι → κ → ℕ) (R : Finset ι) (j : κ) : ℕ := (R.filter fun i => A i j ≠ 0).card

/-- The potential `Ψ(H) = μ^|V| ∏_v ψ(deg v)`. -/
noncomputable def Psi (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : ℝ :=
  μ ^ (R.card + C.card) * ((∏ i ∈ R, ψ (rdeg A C i)) * ∏ j ∈ C, ψ (cdeg A R j))

/-- `H` has a vertex of degree `≤ 2` (class 𝒞₁ when `H` is connected). -/
def HasLow (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : Prop :=
  (∃ i ∈ R, rdeg A C i ≤ 2) ∨ ∃ j ∈ C, cdeg A R j ≤ 2

open Classical in
/-- The class bound `b(H)`: `c*` if `H` has a vertex of degree `≤ 2`, otherwise `1`. -/
noncomputable def classBound (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : ℝ :=
  if HasLow A R C then cStar else 1

/-- **The induction hypothesis** for `H = (R, C)` with bound `B`: `pm(H) ≤ B · Ψ(H)`. -/
def IHBound (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (B : ℝ) : Prop :=
  ((permSub A R C : ℕ) : ℝ) ≤ B * Psi A R C

omit [DecidableEq ι] [DecidableEq κ] in
theorem Psi_pos (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : 0 < Psi A R C := by
  have hμ := μ_pos
  unfold Psi
  exact mul_pos (pow_pos hμ _) (mul_pos (prod_pos fun i _ => ψ_pos _) (prod_pos fun j _ => ψ_pos _))

omit [DecidableEq ι] [DecidableEq κ] in
theorem Psi_transpose (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) :
    Psi (fun j i => A i j) C R = Psi A R C := by
  unfold Psi rdeg cdeg
  rw [add_comm C.card, mul_comm (∏ i ∈ C, _)]

theorem IHBound_transpose {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {B : ℝ} :
    IHBound (fun j i => A i j) C R B ↔ IHBound A R C B := by
  unfold IHBound
  rw [Psi_transpose]
  have := permSub_transpose (S := ℕ) A R C
  rw [this]

/-- `ψ(d - 1) = r(d) ψ(d)` for `d ≥ 1`: a vertex losing one edge. -/
theorem ψ_pred {d : ℕ} (hd : 1 ≤ d) : ψ (d - 1) = r d * ψ d := by
  rw [r_eq_ψ_div d hd, div_mul_cancel₀ _ (ψ_pos d).ne']

omit [DecidableEq κ] in
theorem cdeg_erase (A : ι → κ → ℕ) {R : Finset ι} {x : ι} (hx : x ∈ R) (j : κ) :
    cdeg A (R.erase x) j = if A x j ≠ 0 then cdeg A R j - 1 else cdeg A R j := by
  unfold cdeg
  rw [filter_erase]
  split_ifs with h
  · rw [card_erase_of_mem (mem_filter.mpr ⟨hx, h⟩)]
  · rw [erase_eq_of_not_mem (s := R.filter fun i => A i j ≠ 0) (a := x)
      (fun hm => h (mem_filter.mp hm).2)]

omit [DecidableEq ι] [DecidableEq κ] in
theorem cdeg_pos_of_mem (A : ι → κ → ℕ) {R : Finset ι} {x : ι} (hx : x ∈ R) {j : κ}
    (h : A x j ≠ 0) : 1 ≤ cdeg A R j :=
  card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, h⟩⟩

omit [DecidableEq κ] in
/-- **Deleting a row `x`**: `Ψ(H - x) = Ψ(H) · μ⁻¹ ψ(deg x)⁻¹ ∏_{j ∼ x} r(deg j)`. -/
theorem Psi_erase_row (A : ι → κ → ℕ) {R : Finset ι} (C : Finset κ) {x : ι} (hx : x ∈ R) :
    Psi A (R.erase x) C = Psi A R C *
      (μ⁻¹ / ψ (rdeg A C x) * ∏ j ∈ C.filter (fun j => A x j ≠ 0), r (cdeg A R j)) := by
  have hμ := μ_pos
  have hψx := ψ_pos (rdeg A C x)
  have hcol : ∏ j ∈ C, ψ (cdeg A (R.erase x) j) =
      (∏ j ∈ C, ψ (cdeg A R j)) * ∏ j ∈ C.filter (fun j => A x j ≠ 0), r (cdeg A R j) := by
    rw [prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [cdeg_erase A hx]
    split_ifs with h
    · rw [ψ_pred (cdeg_pos_of_mem A hx h), mul_comm]
    · rw [mul_one]
  have hrow : ∏ i ∈ R, ψ (rdeg A C i) = ψ (rdeg A C x) * ∏ i ∈ R.erase x, ψ (rdeg A C i) :=
    (mul_prod_erase _ _ hx).symm
  have hcard : R.card = (R.erase x).card + 1 := (card_erase_add_one hx).symm
  unfold Psi
  rw [hcol, hrow, hcard, show (R.erase x).card + 1 + C.card = (R.erase x).card + C.card + 1 by
    ring, pow_succ]
  field_simp
  ring

omit [DecidableEq ι] in
/-- **Deleting a column `y`**. -/
theorem Psi_erase_col (A : ι → κ → ℕ) (R : Finset ι) {C : Finset κ} {y : κ} (hy : y ∈ C) :
    Psi A R (C.erase y) = Psi A R C *
      (μ⁻¹ / ψ (cdeg A R y) * ∏ i ∈ R.filter (fun i => A i y ≠ 0), r (rdeg A C i)) := by
  rw [← Psi_transpose A R (C.erase y), Psi_erase_row (fun j i => A i j) R hy, Psi_transpose]
  rfl

/-- **Deleting an adjacent pair** (row `x`, column `y`, `A x y ≠ 0`):
`Ψ(H - x - y) = Ψ(H) · μ⁻² ψ(deg x)⁻¹ ψ(deg y)⁻¹ ∏_{j ∼ x, j ≠ y} r(deg j) ∏_{i ∼ y, i ≠ x} r(deg i)`.
In a bipartite graph no vertex loses two edges. -/
theorem Psi_erase_pair (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ} {x : ι} {y : κ}
    (hx : x ∈ R) (hy : y ∈ C) (hxy : A x y ≠ 0) :
    Psi A (R.erase x) (C.erase y) = Psi A R C *
      (μ⁻¹ ^ 2 / (ψ (rdeg A C x) * ψ (cdeg A R y)) *
        (∏ j ∈ (C.erase y).filter (fun j => A x j ≠ 0), r (cdeg A R j)) *
        ∏ i ∈ (R.erase x).filter (fun i => A i y ≠ 0), r (rdeg A C i)) := by
  have hμ := μ_pos
  have hψx := ψ_pos (rdeg A C x); have hψy := ψ_pos (cdeg A R y)
  have hdy : 1 ≤ cdeg A R y := cdeg_pos_of_mem A hx hxy
  have hψy' := ψ_pos (cdeg A R y - 1)
  rw [Psi_erase_col A (R.erase x) hy, Psi_erase_row A C hx, cdeg_erase A hx, if_pos hxy]
  have hsplit : ∏ j ∈ C.filter (fun j => A x j ≠ 0), r (cdeg A R j) =
      r (cdeg A R y) * ∏ j ∈ (C.erase y).filter (fun j => A x j ≠ 0), r (cdeg A R j) := by
    rw [filter_erase]
    exact (mul_prod_erase _ _ (mem_filter.mpr ⟨hy, hxy⟩)).symm
  rw [hsplit, ψ_pred hdy]
  have hr := r_pos (cdeg A R y)
  field_simp
  ring

/-! ### Rules -/

omit [DecidableEq ι] [DecidableEq κ] in
/-- `∏_{a ∈ S} r(f a) ≤ θ₀^|S|`. -/
theorem prod_r_le_finset {α : Type*} (S : Finset α) (f : α → ℕ) :
    ∏ a ∈ S, r (f a) ≤ θ₀ ^ S.card := by
  calc ∏ a ∈ S, r (f a) ≤ ∏ _a ∈ S, θ₀ :=
        prod_le_prod (fun a _ => (r_pos _).le) (fun a _ => r_le_θ₀ _)
    _ = θ₀ ^ S.card := prod_const _

omit [DecidableEq ι] [DecidableEq κ] in
theorem rdeg_eq_one {A : ι → κ → ℕ} {C : Finset κ} {x : ι} {y : κ} (hy : y ∈ C) (hxy : A x y ≠ 0)
    (hleaf : ∀ j ∈ C, j ≠ y → A x j = 0) : C.filter (fun j => A x j ≠ 0) = {y} := by
  ext j
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hj, hA⟩; by_contra hne; exact hA (hleaf j hj hne)
  · rintro rfl; exact ⟨hy, hxy⟩

/-- **Leaf rule (P1).** `x` is a row whose only neighbour in `C` is `y`. By the forced edge,
`pm(H) = pm(H - x - y)`; `Ψ(H - x - y) = Ψ(H) · μ⁻² ψ(1)⁻¹ ψ(deg y)⁻¹ ∏_{i ∼ y, i ≠ x} r(deg i)`.
If the child satisfies the induction hypothesis with bound `B` and the local factor times `B` is
at most `c*`, then `pm(H) ≤ c* · Ψ(H)` (`H` has the vertex `x` of degree 1, so `b(H) = c*`). -/
theorem leaf_rule (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (x : ι) (y : κ) (hx : x ∈ R)
    (hy : y ∈ C) (hxy : A x y = 1) (hleaf : ∀ j ∈ C, j ≠ y → A x j = 0) (B : ℝ)
    (hIH : IHBound A (R.erase x) (C.erase y) B)
    (hfac : μ⁻¹ ^ 2 / (ψ 1 * ψ (cdeg A R y)) *
        (∏ i ∈ (R.erase x).filter (fun i => A i y ≠ 0), r (rdeg A C i)) * B ≤ cStar) :
    IHBound A R C cStar := by
  have hxy' : A x y ≠ 0 := by rw [hxy]; norm_num
  have h1 := rdeg_eq_one hy hxy' hleaf
  have hdx : rdeg A C x = 1 := by unfold rdeg; rw [h1, card_singleton]
  have h0 : (C.erase y).filter (fun j => A x j ≠ 0) = ∅ := by
    rw [filter_erase, h1, erase_singleton]
  have hPsi := Psi_erase_pair A hx hy hxy'
  rw [hdx, h0, prod_empty, mul_one] at hPsi
  have hpm : permSub A R C = permSub A (R.erase x) (C.erase y) := by
    rw [permSub_row_single A hx hy hleaf, hxy, one_mul]
  have hP := Psi_pos A R C
  unfold IHBound at hIH ⊢
  rw [hpm]
  calc ((permSub A (R.erase x) (C.erase y) : ℕ) : ℝ) ≤ B * Psi A (R.erase x) (C.erase y) := hIH
    _ = (μ⁻¹ ^ 2 / (ψ 1 * ψ (cdeg A R y)) *
          (∏ i ∈ (R.erase x).filter (fun i => A i y ≠ 0), r (rdeg A C i)) * B) * Psi A R C := by
        rw [hPsi]; ring
    _ ≤ cStar * Psi A R C := mul_le_mul_of_nonneg_right hfac hP.le

/-- **Leaf rule with the Table 2 leaf rows**: if the child `H - x - y` satisfies the induction
hypothesis with a bound `B ≤ 1` (no exceptional component: every component bound is `≤ 1`) and
`deg y ≥ 2`, then `pm(H) ≤ c* · Ψ(H)` (the factor is at most `0.9525 c*`). -/
theorem leaf_rule_nonexc (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (x : ι) (y : κ)
    (hx : x ∈ R) (hy : y ∈ C) (hxy : A x y = 1) (hleaf : ∀ j ∈ C, j ≠ y → A x j = 0)
    (hdy : 2 ≤ cdeg A R y) (B : ℝ) (hB0 : 0 ≤ B) (hB : B ≤ 1)
    (hIH : IHBound A (R.erase x) (C.erase y) B) : IHBound A R C cStar := by
  refine leaf_rule A R C x y hx hy hxy hleaf B hIH ?_
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  have hxy' : A x y ≠ 0 := by rw [hxy]; norm_num
  have hcard : ((R.erase x).filter (fun i => A i y ≠ 0)).card = cdeg A R y - 1 := by
    unfold cdeg; rw [filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hx, hxy'⟩)]
  have hprod := prod_r_le_finset ((R.erase x).filter (fun i => A i y ≠ 0)) (rdeg A C)
  rw [hcard] at hprod
  have hψ := ψ_pos (cdeg A R y)
  have hp0 : 0 ≤ ∏ i ∈ (R.erase x).filter (fun i => A i y ≠ 0), r (rdeg A C i) :=
    prod_nonneg fun i _ => (r_pos _).le
  calc μ⁻¹ ^ 2 / (ψ 1 * ψ (cdeg A R y)) *
        (∏ i ∈ (R.erase x).filter (fun i => A i y ≠ 0), r (rdeg A C i)) * B
      ≤ μ⁻¹ ^ 2 / (ψ 1 * ψ (cdeg A R y)) * θ₀ ^ (cdeg A R y - 1) * 1 := by
        rw [ψ_one]; gcongr
    _ = μ⁻¹ ^ 2 / θ ^ 2 * (θ₀ ^ (cdeg A R y - 1) / ψ (cdeg A R y)) := by
        rw [ψ_one]; field_simp; ring
    _ ≤ cStar := by
        rcases Nat.eq_or_lt_of_le hdy with h | h
        · rw [← h]
          have e : μ⁻¹ ^ 2 / θ ^ 2 * (θ₀ ^ (2 - 1) / ψ 2) = 3 * θ * θ₀ / μ ^ 4 * cStar := by
            rw [ψ_two, cStar]; field_simp; ring
          rw [e]
          calc 3 * θ * θ₀ / μ ^ 4 * cStar ≤ 1 * cStar :=
                mul_le_mul_of_nonneg_right (leaf_two_high.trans (by norm_num)) hcs.le
            _ = cStar := one_mul _
        · have h3 : θ₀ ^ (cdeg A R y - 1) / ψ (cdeg A R y) ≤ θ₀ ^ 2 := by
            rw [θ₀_pow_div_ψ (by omega)]
            exact pow_le_pow_of_le_one hθ₀.le θ₀_le_one (by omega)
          calc μ⁻¹ ^ 2 / θ ^ 2 * (θ₀ ^ (cdeg A R y - 1) / ψ (cdeg A R y))
              ≤ μ⁻¹ ^ 2 / θ ^ 2 * θ₀ ^ 2 := by gcongr
            _ = 3 * θ ^ 2 * θ₀ ^ 2 / μ ^ 4 * cStar := by rw [cStar]; field_simp; ring
            _ ≤ 1 * cStar := mul_le_mul_of_nonneg_right (leaf_three_high.trans (by norm_num))
                hcs.le
            _ = cStar := one_mul _

/-- **Thread rule, `L = 1` (P7).** `x` is a row of degree 2 with neighbours `p ≠ q` (the ends). By
(I3), `pm(H) = pm(H - x - p) + pm(H - x - q)`. The children's potentials are given by
`Psi_erase_pair`: `Ψ(H - x - p) = Ψ(H) · μ⁻² ψ(2)⁻¹ ψ(deg p)⁻¹ r(deg q) ∏_{i ∼ p, i ≠ x} r(deg i)`
(the end `q` loses the edge to `x`). With the induction hypothesis for both children (bounds `B₁`,
`B₂`) and the local factor inequality, `pm(H) ≤ c* Ψ(H)`. -/
theorem thread_one_rule (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (x : ι) (p q : κ)
    (hx : x ∈ R) (hp : p ∈ C) (hq : q ∈ C) (hpq : p ≠ q) (hxp : A x p = 1) (hxq : A x q = 1)
    (hdeg : ∀ j ∈ C, j ≠ p → j ≠ q → A x j = 0) (B₁ B₂ : ℝ)
    (hIH₁ : IHBound A (R.erase x) (C.erase p) B₁) (hIH₂ : IHBound A (R.erase x) (C.erase q) B₂)
    (hfac : μ⁻¹ ^ 2 / (ψ 2 * ψ (cdeg A R p)) * r (cdeg A R q) *
          (∏ i ∈ (R.erase x).filter (fun i => A i p ≠ 0), r (rdeg A C i)) * B₁ +
        μ⁻¹ ^ 2 / (ψ 2 * ψ (cdeg A R q)) * r (cdeg A R p) *
          (∏ i ∈ (R.erase x).filter (fun i => A i q ≠ 0), r (rdeg A C i)) * B₂ ≤ cStar) :
    IHBound A R C cStar := by
  have hxp' : A x p ≠ 0 := by rw [hxp]; norm_num
  have hxq' : A x q ≠ 0 := by rw [hxq]; norm_num
  have hN : C.filter (fun j => A x j ≠ 0) = {p, q} := by
    ext j
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hj, hA⟩; by_contra hne; push_neg at hne; exact hA (hdeg j hj hne.1 hne.2)
    · rintro (rfl | rfl)
      · exact ⟨hp, hxp'⟩
      · exact ⟨hq, hxq'⟩
  have hdx : rdeg A C x = 2 := by unfold rdeg; rw [hN, card_pair hpq]
  have hNp : (C.erase p).filter (fun j => A x j ≠ 0) = {q} := by
    rw [filter_erase, hN, erase_insert (by simpa using hpq)]
  have hNq : (C.erase q).filter (fun j => A x j ≠ 0) = {p} := by
    rw [filter_erase, hN, Finset.pair_comm, erase_insert (by simpa using hpq.symm)]
  have hPsi₁ := Psi_erase_pair A hx hp hxp'
  have hPsi₂ := Psi_erase_pair A hx hq hxq'
  rw [hdx, hNp, prod_singleton] at hPsi₁
  rw [hdx, hNq, prod_singleton] at hPsi₂
  have hpm : permSub A R C = permSub A (R.erase x) (C.erase p) + permSub A (R.erase x) (C.erase q) := by
    rw [permSub_row_pair A hx hp hq hpq (fun c' hc' h1 h2 => hdeg c' hc' h1 h2), hxp, hxq, one_mul,
      one_mul]
  have hP := Psi_pos A R C
  unfold IHBound at hIH₁ hIH₂ ⊢
  rw [hpm, Nat.cast_add]
  calc ((permSub A (R.erase x) (C.erase p) : ℕ) : ℝ) + ((permSub A (R.erase x) (C.erase q) : ℕ) : ℝ)
      ≤ B₁ * Psi A (R.erase x) (C.erase p) + B₂ * Psi A (R.erase x) (C.erase q) :=
        add_le_add hIH₁ hIH₂
    _ = (μ⁻¹ ^ 2 / (ψ 2 * ψ (cdeg A R p)) * r (cdeg A R q) *
          (∏ i ∈ (R.erase x).filter (fun i => A i p ≠ 0), r (rdeg A C i)) * B₁ +
        μ⁻¹ ^ 2 / (ψ 2 * ψ (cdeg A R q)) * r (cdeg A R p) *
          (∏ i ∈ (R.erase x).filter (fun i => A i q ≠ 0), r (rdeg A C i)) * B₂) * Psi A R C := by
        rw [hPsi₁, hPsi₂]; ring
    _ ≤ cStar * Psi A R C := mul_le_mul_of_nonneg_right hfac hP.le

/-- **Thread rule, `L = 2` (P7).** The thread `p₀ - x₁ - x₂ - q`: the row `x₁` has the neighbours
`p₀, x₂` (columns), the column `x₂` the neighbours `x₁, q` (rows). By (I3),
`pm(H) = pm(H - x₁ - x₂) + pm(H - x₁ - x₂ - p₀ - q)`. With the induction hypothesis for both
children and the local factor inequality (stated with the children's potentials; the first is
`Psi_thread_two_child`), `pm(H) ≤ c* Ψ(H)`. -/
theorem thread_two_rule (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (x₁ q : ι) (p₀ x₂ : κ)
    (hx₁ : x₁ ∈ R) (hq : q ∈ R) (hp₀ : p₀ ∈ C) (hx₂ : x₂ ∈ C) (hqx : q ≠ x₁) (hpx : p₀ ≠ x₂)
    (h₁p : A x₁ p₀ = 1) (h₁₂ : A x₁ x₂ = 1) (hq₂ : A q x₂ = 1)
    (hrow : ∀ j ∈ C, j ≠ x₂ → j ≠ p₀ → A x₁ j = 0) (hcol : ∀ i ∈ R, i ≠ x₁ → i ≠ q → A i x₂ = 0)
    (B₁ B₂ : ℝ) (hIH₁ : IHBound A (R.erase x₁) (C.erase x₂) B₁)
    (hIH₂ : IHBound A ((R.erase x₁).erase q) ((C.erase p₀).erase x₂) B₂)
    (hfac : B₁ * Psi A (R.erase x₁) (C.erase x₂) +
        B₂ * Psi A ((R.erase x₁).erase q) ((C.erase p₀).erase x₂) ≤ cStar * Psi A R C) :
    IHBound A R C cStar := by
  have hpm : permSub A R C = permSub A (R.erase x₁) (C.erase x₂) +
      permSub A ((R.erase x₁).erase q) ((C.erase p₀).erase x₂) := by
    rw [permSub_row_pair A hx₁ hx₂ hp₀ (Ne.symm hpx) hrow, h₁₂, h₁p, one_mul, one_mul]
    congr 1
    rw [permSub_col_single A (mem_erase.mpr ⟨hqx, hq⟩) (mem_erase.mpr ⟨Ne.symm hpx, hx₂⟩)
      (fun i hi hne => hcol i (mem_of_mem_erase hi) (ne_of_mem_erase hi) hne), hq₂, one_mul]
  unfold IHBound at hIH₁ hIH₂ ⊢
  rw [hpm, Nat.cast_add]
  calc _ ≤ B₁ * Psi A (R.erase x₁) (C.erase x₂) +
        B₂ * Psi A ((R.erase x₁).erase q) ((C.erase p₀).erase x₂) := add_le_add hIH₁ hIH₂
    _ ≤ cStar * Psi A R C := hfac

/-- The potential of the first child `H - x₁ - x₂` of an `L = 2` thread:
`Ψ(H) · μ⁻² ψ(2)⁻² r(deg p₀) r(deg q)`. -/
theorem Psi_thread_two_child (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (x₁ q : ι)
    (p₀ x₂ : κ) (hx₁ : x₁ ∈ R) (hq : q ∈ R) (hp₀ : p₀ ∈ C) (hx₂ : x₂ ∈ C) (hqx : q ≠ x₁)
    (hpx : p₀ ≠ x₂) (h₁p : A x₁ p₀ = 1) (h₁₂ : A x₁ x₂ = 1) (hq₂ : A q x₂ = 1)
    (hrow : ∀ j ∈ C, j ≠ x₂ → j ≠ p₀ → A x₁ j = 0) (hcol : ∀ i ∈ R, i ≠ x₁ → i ≠ q → A i x₂ = 0) :
    Psi A (R.erase x₁) (C.erase x₂) =
      Psi A R C * (μ⁻¹ ^ 2 / (ψ 2 * ψ 2) * r (cdeg A R p₀) * r (rdeg A C q)) := by
  have h12' : A x₁ x₂ ≠ 0 := by rw [h₁₂]; norm_num
  have h1p' : A x₁ p₀ ≠ 0 := by rw [h₁p]; norm_num
  have hq2' : A q x₂ ≠ 0 := by rw [hq₂]; norm_num
  have hNr : C.filter (fun j => A x₁ j ≠ 0) = {x₂, p₀} := by
    ext j; simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hj, hA⟩; by_contra hne; push_neg at hne; exact hA (hrow j hj hne.1 hne.2)
    · rintro (rfl | rfl)
      · exact ⟨hx₂, h12'⟩
      · exact ⟨hp₀, h1p'⟩
  have hNc : R.filter (fun i => A i x₂ ≠ 0) = {x₁, q} := by
    ext i; simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hi, hA⟩; by_contra hne; push_neg at hne; exact hA (hcol i hi hne.1 hne.2)
    · rintro (rfl | rfl)
      · exact ⟨hx₁, h12'⟩
      · exact ⟨hq, hq2'⟩
  have hd1 : rdeg A C x₁ = 2 := by unfold rdeg; rw [hNr, card_pair (Ne.symm hpx)]
  have hd2 : cdeg A R x₂ = 2 := by unfold cdeg; rw [hNc, card_pair (Ne.symm hqx)]
  have e1 : (C.erase x₂).filter (fun j => A x₁ j ≠ 0) = {p₀} := by
    rw [filter_erase, hNr, erase_insert (by simpa using hpx.symm)]
  have e2 : (R.erase x₁).filter (fun i => A i x₂ ≠ 0) = {q} := by
    rw [filter_erase, hNc, erase_insert (by simpa using hqx.symm)]
  rw [Psi_erase_pair A hx₁ hx₂ h12', hd1, hd2, e1, e2, prod_singleton, prod_singleton]

/-! ### Bridges (P3) -/

section Bridge

variable {S : Type*} [CommSemiring S]

/-- **The bridge identity** (a case of the cut identity (I6)): if the only cut edge between
`(RS, CS)` and `(RT, CT)` is `s t` (`s ∈ RS`, `t ∈ CT`), then
`pm(H) = pm(S) pm(T) + A s t · pm(S - s) pm(T - t)`. -/
theorem permSub_bridge (A : ι → κ → S) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) {s : ι} {t : κ} (hs : s ∈ RS) (ht : t ∈ CT)
    (h1 : ∀ i ∈ RS, ∀ j ∈ CT, (i, j) ≠ (s, t) → A i j = 0) (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0) :
    permSub A (RS ∪ RT) (CS ∪ CT) =
      permSub A RS CS * permSub A RT CT + A s t * (permSub A (RS.erase s) CS *
        permSub A RT (CT.erase t)) := by
  rw [permSub_cut A hR hC]
  have hst : (s, t) ∈ cutPairs RS RT CS CT := mem_union_left _ (mem_product.mpr ⟨hs, ht⟩)
  have hm0 : (∅ : Finset (ι × κ)) ∈ (cutPairs RS RT CS CT).powerset.filter IsMatching :=
    mem_filter.mpr ⟨empty_mem_powerset _, by simp [IsMatching]⟩
  have hm1 : ({(s, t)} : Finset (ι × κ)) ∈ (cutPairs RS RT CS CT).powerset.filter IsMatching :=
    mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hst), by simp [IsMatching]⟩
  rw [sum_eq_add_of_mem ∅ {(s, t)} hm0 hm1 (singleton_ne_empty _).symm]
  · have hsT : s ∉ RT := disjoint_left.mp hR hs
    have htS : t ∉ CS := disjoint_right.mp hC ht
    have e1 : RS \ {s} = RS.erase s := sdiff_singleton_eq_erase s RS
    have e2 : CS \ {t} = CS := by rw [sdiff_singleton_eq_erase, erase_eq_of_not_mem htS]
    have e3 : RT \ {s} = RT := by rw [sdiff_singleton_eq_erase, erase_eq_of_not_mem hsT]
    have e4 : CT \ {t} = CT.erase t := sdiff_singleton_eq_erase t CT
    simp only [prod_empty, image_empty, sdiff_empty, one_mul, prod_singleton, image_singleton,
      e1, e2, e3, e4]
  · intro U hU hne
    rw [mem_filter, mem_powerset] at hU
    obtain ⟨e, he, hes⟩ : ∃ e ∈ U, e ≠ (s, t) := by
      by_contra hall
      push_neg at hall
      apply hne.2
      ext e
      simp only [mem_singleton]
      constructor
      · exact hall e
      · intro he
        rw [he]
        obtain ⟨f, hf⟩ := nonempty_iff_ne_empty.mpr hne.1
        have hfe := hall f hf
        rw [← hfe]; exact hf
    have hz : A e.1 e.2 = 0 := by
      rcases mem_union.mp (hU.1 he) with h | h <;> rw [mem_product] at h
      · exact h1 e.1 h.1 e.2 h.2 hes
      · exact h2 e.1 h.1 e.2 h.2
    rw [prod_eq_zero he hz, zero_mul]

/-- **Bridge never used**: the sides are balanced, so `pm(H) = pm(S) pm(T)`. -/
theorem permSub_bridge_never (A : ι → κ → S) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) {s : ι} {t : κ} (hs : s ∈ RS) (ht : t ∈ CT)
    (h1 : ∀ i ∈ RS, ∀ j ∈ CT, (i, j) ≠ (s, t) → A i j = 0) (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0)
    (hbal : RS.card = CS.card) :
    permSub A (RS ∪ RT) (CS ∪ CT) = permSub A RS CS * permSub A RT CT := by
  rw [permSub_bridge A hR hC hs ht h1 h2, permSub_eq_zero_of_card_ne A (R := RS.erase s) (C := CS)
    (by rw [card_erase_of_mem hs]; have := card_pos.mpr ⟨s, hs⟩; omega), zero_mul, mul_zero,
    add_zero]

/-- **Bridge always used**: `S` has one more row than columns, so
`pm(H) = A s t · pm(S - s) pm(T - t)`. -/
theorem permSub_bridge_always (A : ι → κ → S) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) {s : ι} {t : κ} (hs : s ∈ RS) (ht : t ∈ CT)
    (h1 : ∀ i ∈ RS, ∀ j ∈ CT, (i, j) ≠ (s, t) → A i j = 0) (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0)
    (hunb : RS.card = CS.card + 1) :
    permSub A (RS ∪ RT) (CS ∪ CT) =
      A s t * (permSub A (RS.erase s) CS * permSub A RT (CT.erase t)) := by
  rw [permSub_bridge A hR hC hs ht h1 h2, permSub_eq_zero_of_card_ne A (S := S) (R := RS) (C := CS)
    (by omega), zero_mul, zero_add]

/-- **Components**: without cross edges, `pm(S ∪ T) = pm(S) pm(T)` (the cut identity with an
empty cut). -/
theorem permSub_union_noedge (A : ι → κ → S) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) (h1 : ∀ i ∈ RS, ∀ j ∈ CT, A i j = 0)
    (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0) :
    permSub A (RS ∪ RT) (CS ∪ CT) = permSub A RS CS * permSub A RT CT := by
  rw [permSub_cut A hR hC, sum_eq_single_of_mem ∅ (mem_filter.mpr ⟨empty_mem_powerset _,
    by simp [IsMatching]⟩)]
  · simp
  · intro U hU hne
    rw [mem_filter, mem_powerset] at hU
    obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr hne
    have hz : A e.1 e.2 = 0 := by
      rcases mem_union.mp (hU.1 he) with h | h <;> rw [mem_product] at h
      · exact h1 e.1 h.1 e.2 h.2
      · exact h2 e.1 h.1 e.2 h.2
    rw [prod_eq_zero he hz, zero_mul]

end Bridge

omit [DecidableEq ι] in
theorem rdeg_union_of_zero (A : ι → κ → ℕ) {CS CT : Finset κ} (hC : Disjoint CS CT) {i : ι}
    (h : ∀ j ∈ CT, A i j = 0) : rdeg A (CS ∪ CT) i = rdeg A CS i := by
  unfold rdeg
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hC)]
  have : CT.filter (fun j => A i j ≠ 0) = ∅ := filter_eq_empty_iff.mpr fun j hj => by
    simp [h j hj]
  rw [this, card_empty, add_zero]

omit [DecidableEq κ] in
theorem cdeg_union_of_zero (A : ι → κ → ℕ) {RS RT : Finset ι} (hR : Disjoint RS RT) {j : κ}
    (h : ∀ i ∈ RT, A i j = 0) : cdeg A (RS ∪ RT) j = cdeg A RS j := by
  unfold cdeg
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hR)]
  have : RT.filter (fun i => A i j ≠ 0) = ∅ := filter_eq_empty_iff.mpr fun i hi => by
    simp [h i hi]
  rw [this, card_empty, add_zero]

/-- **`Ψ` is multiplicative over a disjoint union without cross edges** (components). -/
theorem Psi_union_noedge (A : ι → κ → ℕ) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) (h1 : ∀ i ∈ RS, ∀ j ∈ CT, A i j = 0)
    (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0) :
    Psi A (RS ∪ RT) (CS ∪ CT) = Psi A RS CS * Psi A RT CT := by
  unfold Psi
  rw [card_union_of_disjoint hR, card_union_of_disjoint hC, prod_union hR, prod_union hC]
  have eRS : ∏ i ∈ RS, ψ (rdeg A (CS ∪ CT) i) = ∏ i ∈ RS, ψ (rdeg A CS i) :=
    prod_congr rfl fun i hi => by rw [rdeg_union_of_zero A hC (h1 i hi)]
  have eRT : ∏ i ∈ RT, ψ (rdeg A (CS ∪ CT) i) = ∏ i ∈ RT, ψ (rdeg A CT i) :=
    prod_congr rfl fun i hi => by
      rw [union_comm, rdeg_union_of_zero A hC.symm (h2 i hi)]
  have eCS : ∏ j ∈ CS, ψ (cdeg A (RS ∪ RT) j) = ∏ j ∈ CS, ψ (cdeg A RS j) :=
    prod_congr rfl fun j hj => by rw [cdeg_union_of_zero A hR fun i hi => h2 i hi j hj]
  have eCT : ∏ j ∈ CT, ψ (cdeg A (RS ∪ RT) j) = ∏ j ∈ CT, ψ (cdeg A RT j) :=
    prod_congr rfl fun j hj => by
      rw [union_comm, cdeg_union_of_zero A hR.symm fun i hi => h1 i hi j hj]
  rw [eRS, eRT, eCS, eCT]
  ring

/-- **The induction hypothesis is multiplicative over components**: if `S` and `T` have no edges
between them and satisfy the induction hypothesis with bounds `B_S`, `B_T`, then `S ∪ T`
satisfies it with `B_S B_T` (so `b'` is a product over components). -/
theorem IHBound.union_noedge {A : ι → κ → ℕ} {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) (h1 : ∀ i ∈ RS, ∀ j ∈ CT, A i j = 0)
    (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0) {BS BT : ℝ} (hBS : 0 ≤ BS)
    (hS : IHBound A RS CS BS) (hT : IHBound A RT CT BT) :
    IHBound A (RS ∪ RT) (CS ∪ CT) (BS * BT) := by
  have hpm := permSub_union_noedge A hR hC h1 h2
  unfold IHBound at hS hT ⊢
  rw [hpm, Nat.cast_mul, Psi_union_noedge A hR hC h1 h2]
  have hT0 : (0 : ℝ) ≤ permSub A RT CT := Nat.cast_nonneg _
  have hPS := Psi_pos A RS CS
  calc ((permSub A RS CS : ℕ) : ℝ) * ((permSub A RT CT : ℕ) : ℝ)
      ≤ (BS * Psi A RS CS) * (BT * Psi A RT CT) :=
        mul_le_mul hS hT hT0 (mul_nonneg hBS hPS.le)
    _ = BS * BT * (Psi A RS CS * Psi A RT CT) := by ring

/-- **Bridge rule, always used (P3).** With the bridge `s t` in every perfect matching,
`pm(H) = pm(S - s) pm(T - t)` and `Ψ(S - s) Ψ(T - t) = Ψ(H - s - t) = Ψ(H) · F` with the pair
factor `F` of `Psi_erase_pair`. If the children satisfy the induction hypothesis with bounds
`B_S, B_T` and `F B_S B_T ≤ b`, then `pm(H) ≤ b Ψ(H)` (for `F` see `bridge_always_used`). -/
theorem bridge_always_rule (A : ι → κ → ℕ) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) {s : ι} {t : κ} (hs : s ∈ RS) (ht : t ∈ CT)
    (hst : A s t = 1) (h1 : ∀ i ∈ RS, ∀ j ∈ CT, (i, j) ≠ (s, t) → A i j = 0)
    (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0) (hunb : RS.card = CS.card + 1)
    {BS BT b : ℝ} (hBS : 0 ≤ BS) (hS : IHBound A (RS.erase s) CS BS)
    (hT : IHBound A RT (CT.erase t) BT)
    (hfac : μ⁻¹ ^ 2 / (ψ (rdeg A (CS ∪ CT) s) * ψ (cdeg A (RS ∪ RT) t)) *
        (∏ j ∈ ((CS ∪ CT).erase t).filter (fun j => A s j ≠ 0), r (cdeg A (RS ∪ RT) j)) *
        (∏ i ∈ ((RS ∪ RT).erase s).filter (fun i => A i t ≠ 0), r (rdeg A (CS ∪ CT) i)) *
        (BS * BT) ≤ b) :
    IHBound A (RS ∪ RT) (CS ∪ CT) b := by
  have hst' : A s t ≠ 0 := by rw [hst]; norm_num
  have hsT : s ∉ RT := disjoint_left.mp hR hs
  have htS : t ∉ CS := disjoint_right.mp hC ht
  -- the children form a disjoint union without cross edges
  have hEr : (RS ∪ RT).erase s = RS.erase s ∪ RT := by
    rw [erase_union_distrib, erase_eq_of_not_mem hsT]
  have hEc : (CS ∪ CT).erase t = CS ∪ CT.erase t := by
    rw [erase_union_distrib, erase_eq_of_not_mem htS]
  have hU := IHBound.union_noedge (A := A) (disjoint_of_subset_left (erase_subset _ _) hR)
    (disjoint_of_subset_right (erase_subset _ _) hC)
    (fun i hi j hj => h1 i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)
      (fun e => (mem_erase.mp hi).1 (Prod.mk.inj e).1))
    (fun i hi j hj => h2 i hi j hj) hBS hS hT
  have hPsi := Psi_erase_pair A (mem_union_left RT hs) (mem_union_right CS ht) hst'
  have hpm := permSub_bridge_always A hR hC hs ht h1 h2 hunb
  rw [hst, one_mul, ← permSub_union_noedge A (disjoint_of_subset_left (erase_subset _ _) hR)
    (disjoint_of_subset_right (erase_subset _ _) hC)
    (fun i hi j hj => h1 i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)
      (fun e => (mem_erase.mp hi).1 (Prod.mk.inj e).1))
    (fun i hi j hj => h2 i hi j hj)] at hpm
  have hP := Psi_pos A (RS ∪ RT) (CS ∪ CT)
  unfold IHBound at hU ⊢
  rw [hpm]
  calc _ ≤ BS * BT * Psi A (RS.erase s ∪ RT) (CS ∪ CT.erase t) := hU
    _ = BS * BT * Psi A ((RS ∪ RT).erase s) ((CS ∪ CT).erase t) := by rw [hEr, hEc]
    _ = (μ⁻¹ ^ 2 / (ψ (rdeg A (CS ∪ CT) s) * ψ (cdeg A (RS ∪ RT) t)) *
          (∏ j ∈ ((CS ∪ CT).erase t).filter (fun j => A s j ≠ 0), r (cdeg A (RS ∪ RT) j)) *
          (∏ i ∈ ((RS ∪ RT).erase s).filter (fun i => A i t ≠ 0), r (rdeg A (CS ∪ CT) i)) *
          (BS * BT)) * Psi A (RS ∪ RT) (CS ∪ CT) := by rw [hPsi]; ring
    _ ≤ b * Psi A (RS ∪ RT) (CS ∪ CT) := mul_le_mul_of_nonneg_right hfac hP.le

omit [DecidableEq ι] in
theorem rdeg_bridge_s (A : ι → κ → ℕ) {CS CT : Finset κ} (hC : Disjoint CS CT) {s : ι} {t : κ}
    (ht : t ∈ CT) (hst : A s t ≠ 0) (h1 : ∀ j ∈ CT, j ≠ t → A s j = 0) :
    rdeg A (CS ∪ CT) s = rdeg A CS s + 1 := by
  unfold rdeg
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hC)]
  have : CT.filter (fun j => A s j ≠ 0) = {t} := rdeg_eq_one ht hst h1
  rw [this, card_singleton]

omit [DecidableEq κ] in
theorem cdeg_bridge_t (A : ι → κ → ℕ) {RS RT : Finset ι} (hR : Disjoint RS RT) {s : ι} {t : κ}
    (hs : s ∈ RS) (hst : A s t ≠ 0) (h1 : ∀ i ∈ RS, i ≠ s → A i t = 0) :
    cdeg A (RS ∪ RT) t = cdeg A RT t + 1 := by
  unfold cdeg
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hR)]
  have : RS.filter (fun i => A i t ≠ 0) = {s} := by
    ext i; simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hi, hA⟩; by_contra hne; exact hA (h1 i hi hne)
    · rintro rfl; exact ⟨hs, hst⟩
  rw [this, card_singleton, add_comm]

/-- **`Ψ` across a bridge**: `Ψ(S) Ψ(T) = Ψ(H) · r(deg s) r(deg t)` (the ends lose the bridge). -/
theorem Psi_bridge (A : ι → κ → ℕ) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) {s : ι} {t : κ} (hs : s ∈ RS) (ht : t ∈ CT)
    (hst : A s t ≠ 0) (h1 : ∀ i ∈ RS, ∀ j ∈ CT, (i, j) ≠ (s, t) → A i j = 0)
    (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0) :
    Psi A RS CS * Psi A RT CT =
      Psi A (RS ∪ RT) (CS ∪ CT) * (r (rdeg A (CS ∪ CT) s) * r (cdeg A (RS ∪ RT) t)) := by
  have hds := rdeg_bridge_s A hC ht hst fun j hj hne => h1 s hs j hj fun e => hne (Prod.mk.inj e).2
  have hdt := cdeg_bridge_t A hR hs hst fun i hi hne => h1 i hi t ht fun e => hne (Prod.mk.inj e).1
  -- rows of `S`
  have eRS : ∏ i ∈ RS, ψ (rdeg A CS i) =
      (∏ i ∈ RS, ψ (rdeg A (CS ∪ CT) i)) * r (rdeg A (CS ∪ CT) s) := by
    rw [← mul_prod_erase _ _ hs, ← mul_prod_erase RS (fun i => ψ (rdeg A (CS ∪ CT) i)) hs]
    have hrest : ∏ i ∈ RS.erase s, ψ (rdeg A CS i) = ∏ i ∈ RS.erase s, ψ (rdeg A (CS ∪ CT) i) :=
      prod_congr rfl fun i hi => by
        rw [rdeg_union_of_zero A hC fun j hj => h1 i (mem_of_mem_erase hi) j hj
          fun e => (mem_erase.mp hi).1 (Prod.mk.inj e).1]
    have hp : ψ (rdeg A CS s) = r (rdeg A CS s + 1) * ψ (rdeg A CS s + 1) := by
      have := ψ_pred (d := rdeg A CS s + 1) (by omega)
      rwa [Nat.add_sub_cancel] at this
    rw [hrest, hds, hp]
    ring
  -- columns of `T`
  have eCT : ∏ j ∈ CT, ψ (cdeg A RT j) =
      (∏ j ∈ CT, ψ (cdeg A (RS ∪ RT) j)) * r (cdeg A (RS ∪ RT) t) := by
    rw [← mul_prod_erase _ _ ht, ← mul_prod_erase CT (fun j => ψ (cdeg A (RS ∪ RT) j)) ht]
    have hrest : ∏ j ∈ CT.erase t, ψ (cdeg A RT j) = ∏ j ∈ CT.erase t, ψ (cdeg A (RS ∪ RT) j) :=
      prod_congr rfl fun j hj => by
        rw [union_comm, cdeg_union_of_zero A hR.symm fun i hi => h1 i hi j (mem_of_mem_erase hj)
          fun e => (mem_erase.mp hj).1 (Prod.mk.inj e).2]
    have hp : ψ (cdeg A RT t) = r (cdeg A RT t + 1) * ψ (cdeg A RT t + 1) := by
      have := ψ_pred (d := cdeg A RT t + 1) (by omega)
      rwa [Nat.add_sub_cancel] at this
    rw [hrest, hdt, hp]
    ring
  have eRT : ∏ i ∈ RT, ψ (rdeg A CT i) = ∏ i ∈ RT, ψ (rdeg A (CS ∪ CT) i) :=
    prod_congr rfl fun i hi => by rw [union_comm, rdeg_union_of_zero A hC.symm (h2 i hi)]
  have eCS : ∏ j ∈ CS, ψ (cdeg A RS j) = ∏ j ∈ CS, ψ (cdeg A (RS ∪ RT) j) :=
    prod_congr rfl fun j hj => by rw [cdeg_union_of_zero A hR fun i hi => h2 i hi j hj]
  unfold Psi
  rw [eRS, eCT, eRT, eCS, card_union_of_disjoint hR, card_union_of_disjoint hC, prod_union hR,
    prod_union hC]
  ring

/-- **Bridge rule, never used (P3).** The sides are balanced, `pm(H) = pm(S) pm(T)`, and
`Ψ(S) Ψ(T) = Ψ(H) r(deg s) r(deg t)`. If `S`, `T` satisfy the induction hypothesis with bounds
`B_S, B_T` and `r(deg s) r(deg t) B_S B_T ≤ b`, then `pm(H) ≤ b Ψ(H)` (see `bridge_never_used`,
`ABWExceptional.bridge_C6_le` for the factor). -/
theorem bridge_never_rule (A : ι → κ → ℕ) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) {s : ι} {t : κ} (hs : s ∈ RS) (ht : t ∈ CT)
    (hst : A s t = 1) (h1 : ∀ i ∈ RS, ∀ j ∈ CT, (i, j) ≠ (s, t) → A i j = 0)
    (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0) (hbal : RS.card = CS.card)
    {BS BT b : ℝ} (hBS : 0 ≤ BS) (hS : IHBound A RS CS BS) (hT : IHBound A RT CT BT)
    (hfac : r (rdeg A (CS ∪ CT) s) * r (cdeg A (RS ∪ RT) t) * (BS * BT) ≤ b) :
    IHBound A (RS ∪ RT) (CS ∪ CT) b := by
  have hst' : A s t ≠ 0 := by rw [hst]; norm_num
  have hpm := permSub_bridge_never A hR hC hs ht h1 h2 hbal
  have hPsi := Psi_bridge A hR hC hs ht hst' h1 h2
  have hP := Psi_pos A (RS ∪ RT) (CS ∪ CT)
  have hPS := Psi_pos A RS CS
  have hT0 : (0 : ℝ) ≤ permSub A RT CT := Nat.cast_nonneg _
  unfold IHBound at hS hT ⊢
  rw [hpm, Nat.cast_mul]
  calc ((permSub A RS CS : ℕ) : ℝ) * ((permSub A RT CT : ℕ) : ℝ)
      ≤ (BS * Psi A RS CS) * (BT * Psi A RT CT) := mul_le_mul hS hT hT0 (mul_nonneg hBS hPS.le)
    _ = BS * BT * (Psi A RS CS * Psi A RT CT) := by ring
    _ = (r (rdeg A (CS ∪ CT) s) * r (cdeg A (RS ∪ RT) t) * (BS * BT)) *
          Psi A (RS ∪ RT) (CS ∪ CT) := by rw [hPsi]; ring
    _ ≤ b * Psi A (RS ∪ RT) (CS ∪ CT) := mul_le_mul_of_nonneg_right hfac hP.le

end ABW
