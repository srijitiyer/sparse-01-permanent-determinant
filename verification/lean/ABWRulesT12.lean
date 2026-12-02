import ABWRulesP6

/-!
# The two-level certificates T1 and T2 as rule lemmas (Milestone 5)

Both concern a thread whose ends `p₀`, `q` have degree 3 (rule P7).

* **T1** (`L = 1`, thread `p₀ - x - q`). In the child `H - x - p₀` the end `q` has degree 2; the
  inner step is the vertex expansion at `q` (a column: the transposed `vertex_rule_num`, packaged
  as `IHBound.col_two`), giving the grandchildren `H - x - p₀ - z - q` for the two other neighbours
  `z` of `q`. Symmetrically in `H - x - q`. Each child is bounded by the smaller of its class bound
  `c*` and the inner expansion (`IHBound.min`), which is the model of `t1_le` (`≤ 0.95986`).
* **T2** (`L = 2`, thread `p₀ - p₁ - p₂ - q`, all four outer neighbours of degree `≥ 4`). In
  `H - p₁ - p₂` the end `p₀` has degree 2 and is expanded; `H - P - p₀ - q` is bounded by its class
  bound. This is the model of `t2_le` (`≤ 0.90595`).

The grandchild potentials are exact (`Psi_T1_grand`, `Psi_T2_grand`: `Psi_erase_pair` and
`Psi_erase_two`), and are matched to `t1Grand` / `t2Grand`.

**Exceptional components.** Children `≤ c*`, grandchildren `≤ cb` of the affected degrees: no
exceptional component (the cases with one are `t12_thresh.py`, M6).
-/

open Finset

namespace ABW

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- **Inner vertex expansion at a column `v` of degree 2** (neighbours `z₀ ≠ z₁`, weights 1), by
the transposed `vertex_rule_num`: from bounds `G₀`, `G₁` of `H - z₀ - v` and `H - z₁ - v`, the graph
`H` has the bound `(G₀ Ψ(H - z₀ - v) + G₁ Ψ(H - z₁ - v)) / Ψ(H)`. -/
theorem IHBound.col_two {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {v : κ} (hv : v ∈ C)
    {z₀ z₁ : ι} (hz : z₀ ≠ z₁) (hN : R.filter (fun i => A i v ≠ 0) = {z₀, z₁})
    (h₀ : A z₀ v = 1) (h₁ : A z₁ v = 1) {G₀ G₁ : ℝ}
    (hG₀ : IHBound A (R.erase z₀) (C.erase v) G₀) (hG₁ : IHBound A (R.erase z₁) (C.erase v) G₁) :
    IHBound A R C ((G₀ * Psi A (R.erase z₀) (C.erase v) +
      G₁ * Psi A (R.erase z₁) (C.erase v)) / Psi A R C) := by
  have hNT : R.filter (fun w => (fun j i => A i j) v w ≠ 0) = {z₀, z₁} := hN
  have hmem : ∀ z ∈ ({z₀, z₁} : Finset ι), z ∈ R ∧ A z v ≠ 0 := fun z hz' => by
    rw [← hN] at hz'; exact mem_filter.mp hz'
  have key : ∀ z ∈ ({z₀, z₁} : Finset ι), vTerm (fun j i => A i j) C R v z =
      Psi A (R.erase z) (C.erase v) / Psi A R C := by
    intro z hz'
    obtain ⟨hzR, hA⟩ := hmem z hz'
    have e := Psi_erase_pair (fun j i => A i j) hv hzR hA
    rw [Psi_transpose A (R.erase z) (C.erase v), Psi_transpose A R C] at e
    rw [e, vTerm, mul_div_cancel_left₀ _ (Psi_pos A R C).ne']
  rw [← IHBound_transpose]
  refine vertex_rule_num (fun j i => A i j) C R v hv ?_ (fun z => if z = z₀ then G₀ else G₁)
    (fun z => if z = z₀ then G₀ else G₁) ?_ (fun _ _ => le_rfl) (le_of_eq ?_)
  · intro w hw hA
    have hw' : w ∈ ({z₀, z₁} : Finset ι) := by rw [← hN]; exact mem_filter.mpr ⟨hw, hA⟩
    rcases mem_insert.mp hw' with rfl | h'
    · exact h₀
    · rw [mem_singleton.mp h']; exact h₁
  · intro w hw
    rw [hNT] at hw
    rcases mem_insert.mp hw with rfl | h'
    · simp only [if_pos rfl]; exact IHBound_transpose.mpr hG₀
    · rw [mem_singleton.mp h']; simp only [if_neg hz.symm]; exact IHBound_transpose.mpr hG₁
  · rw [hNT, sum_pair hz]
    dsimp only
    rw [if_pos rfl, if_neg hz.symm, key z₀ (by simp), key z₁ (by simp)]
    ring

omit [DecidableEq κ] in
/-- A column `p` adjacent to `x` whose other neighbours are `n₁ ≠ n₂` has degree 3. -/
theorem cdeg_three_of {A : ι → κ → ℕ} {R : Finset ι} {x : ι} {p : κ} (hx : x ∈ R) (hA : A x p ≠ 0)
    {n₁ n₂ : ι} (hn : n₁ ≠ n₂) (hN : (R.erase x).filter (fun i => A i p ≠ 0) = {n₁, n₂}) :
    cdeg A R p = 3 := by
  have e := cdeg_erase A hx p
  rw [if_pos hA] at e
  have h1 := cdeg_pos_of_mem A hx hA
  have h2 : cdeg A (R.erase x) p = 2 := by unfold cdeg; rw [hN, card_pair hn]
  omega

omit [DecidableEq ι] in
/-- The other neighbours of `z` once the columns `b` (not adjacent) and `a` (adjacent) are deleted:
`deg z - 1` of them. -/
theorem card_nbr_erase_two (A : ι → κ → ℕ) {C : Finset κ} {z : ι} {a b : κ} (ha : a ∈ C)
    (hA : A z a ≠ 0) (hB : A z b = 0) :
    (((C.erase b).erase a).filter (fun j => A z j ≠ 0)).card = rdeg A C z - 1 := by
  have hb : b ∉ C.filter (fun j => A z j ≠ 0) := by simp [hB]
  rw [filter_erase, filter_erase, erase_eq_of_not_mem hb,
    card_erase_of_mem (mem_filter.mpr ⟨ha, hA⟩)]
  rfl

/-- **The T1 grandchild.** `x` is a row with exactly the neighbours `p ≠ v` (columns); the other
neighbours of `p` are `n₁ ≠ n₂`, those of `v` are `z ≠ y`, and `z`, `y` are not adjacent to `p`.
In the child `H - x - p` the vertex `v` has degree 2; expanding it at `z` gives
`H - x - p - z - v`, with
`Ψ = Ψ(H) μ⁻⁴/(θ ψ(deg z)) r(deg n₁) r(deg n₂) r(deg y) ∏_{j ∼ z, j ≠ v} r(deg j)`. -/
theorem Psi_T1_grand (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ} {x : ι} {p v : κ}
    (hx : x ∈ R) (hp : p ∈ C) (hv : v ∈ C) (hpv : p ≠ v) (hxp : A x p ≠ 0) (hxv : A x v ≠ 0)
    (hrow : ∀ j ∈ C, A x j ≠ 0 → j = p ∨ j = v) {n₁ n₂ z y : ι} (hn : n₁ ≠ n₂) (hzy : z ≠ y)
    (hNp : (R.erase x).filter (fun i => A i p ≠ 0) = {n₁, n₂})
    (hNv : (R.erase x).filter (fun i => A i v ≠ 0) = {z, y}) (hzp : A z p = 0) (hyp : A y p = 0) :
    Psi A ((R.erase x).erase z) ((C.erase p).erase v) = Psi A R C *
      (μ⁻¹ ^ 4 / (θ * ψ (rdeg A C z)) * (r (rdeg A C n₁) * r (rdeg A C n₂) * r (rdeg A C y)) *
        ∏ j ∈ ((C.erase p).erase v).filter (fun j => A z j ≠ 0), r (cdeg A R j)) := by
  have hdx : rdeg A C x = 2 := rdeg_eq_two hp hv hpv hxp hxv hrow
  have hdp : cdeg A R p = 3 := cdeg_three_of hx hxp hn hNp
  have hdv : cdeg A R v = 3 := cdeg_three_of hx hxv hzy hNv
  have hdv' : cdeg A (R.erase x) v = 2 := by unfold cdeg; rw [hNv, card_pair hzy]
  have hzm : z ∈ R.erase x := by
    have : z ∈ ({z, y} : Finset ι) := by simp
    rw [← hNv] at this; exact (mem_filter.mp this).1
  -- step 1: `H - x - p`
  have f1 : (C.erase p).filter (fun j => A x j ≠ 0) = {v} := by
    ext j; simp only [mem_filter, mem_erase, mem_singleton]; constructor
    · rintro ⟨⟨hjp, hj⟩, hA⟩
      rcases hrow j hj hA with e | e
      · exact absurd e hjp
      · exact e
    · rintro rfl; exact ⟨⟨hpv.symm, hv⟩, hxv⟩
  have s1 := Psi_erase_pair A hx hp hxp
  rw [hdx, hdp, f1, prod_singleton, hNp, prod_pair hn, hdv] at s1
  -- step 2: delete `z` and `v`
  have hvm : v ∈ C.erase p := mem_erase.mpr ⟨hpv.symm, hv⟩
  have f2 : ((R.erase x).erase z).filter (fun i => A i v ≠ 0) = {y} := by
    rw [filter_erase, hNv]
    ext i; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hiz, hi | hi⟩
      · exact absurd hi hiz
      · exact hi
    · rintro rfl; exact ⟨hzy.symm, Or.inr rfl⟩
  have e3 : ∏ j ∈ ((C.erase p).erase v).filter (fun j => A z j ≠ 0), r (cdeg A (R.erase x) j) =
      ∏ j ∈ ((C.erase p).erase v).filter (fun j => A z j ≠ 0), r (cdeg A R j) := by
    refine prod_congr rfl fun j hj => ?_
    obtain ⟨hjv, hj2⟩ := mem_erase.mp (mem_filter.mp hj).1
    obtain ⟨hjp, hjC⟩ := mem_erase.mp hj2
    have hxj : A x j = 0 := by
      by_contra hA
      rcases hrow j hjC hA with e | e
      · exact hjp e
      · exact hjv e
    rw [cdeg_erase_of_zero A hxj]
  rw [Psi_erase_two A hzm hvm, s1, rdeg_erase_of_zero A hzp, hdv', f2, prod_singleton, e3,
    rdeg_erase_of_zero A hyp, ψ_two, ψ_three, r_of_le (le_refl 3)]
  have hμ := μ_pos; have hθ := θ_pos; have := ψ_pos (rdeg A C z)
  field_simp
  ring

section T1

variable {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ}

omit [DecidableEq κ] in
theorem sdiff_image_Ico_succ {α : Type*} [DecidableEq α] (s : Finset α) (f : ℕ → α) (a : ℕ) :
    s \ (Ico a (a + 1)).image f = s.erase (f a) := by
  rw [Nat.Ico_succ_singleton, image_singleton, sdiff_singleton_eq_erase]

/-- **Two-level certificate T1 as a rule (Table 2, `t1_le`: `pm(H) ≤ 0.95986 c* Ψ(H)`).** Thread
`p₀ - x - q` (`x = rs 0`, `p₀ = cs 0`, `q = cs 1`); the other neighbours of `p₀` are `u₀ ≠ u₁`, those
of `q` are `w₀ ≠ w₁` (so both ends have degree 3), at least three of `u₀, u₁, w₀, w₁` have degree
`≥ 4`, and `w₀`, `w₁` are not adjacent to `p₀` (C4-freeness). By (I3),
`pm(H) = pm(H - x - p₀) + pm(H - x - q)`. Each child is bounded by the smaller of its class bound
`c*` and the vertex expansion at the end that dropped to degree 2 (`IHBound.col_two`), whose
grandchildren have no exceptional component (`G ≤ cb` of the affected degrees). -/
theorem t1_rule (h : OddThreadIn A R C rs cs 0) {u₀ u₁ w₀ w₁ : ι} (hu : u₀ ≠ u₁) (hw : w₀ ≠ w₁)
    (hN₀ : (R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0) = {u₀, u₁})
    (hNq : (R.erase (rs 0)).filter (fun i => A i (cs 1) ≠ 0) = {w₀, w₁})
    (hu₀ : A u₀ (cs 0) = 1) (hu₁ : A u₁ (cs 0) = 1) (hw₀ : A w₀ (cs 1) = 1)
    (hw₁ : A w₁ (cs 1) = 1) (hw₀p : A w₀ (cs 0) = 0) (hw₁p : A w₁ (cs 0) = 0)
    (ha : 2 ≤ rdeg A C u₀) (hb : 2 ≤ rdeg A C u₁) (hc : 2 ≤ rdeg A C w₀) (hd : 2 ≤ rdeg A C w₁)
    (hhigh : 3 ≤ isHigh (rdeg A C u₀) + isHigh (rdeg A C u₁) + isHigh (rdeg A C w₀) +
      isHigh (rdeg A C w₁))
    {B₁ B₂ G₁₀ G₁₁ G₂₀ G₂₁ : ℝ}
    (hIH₁ : IHBound A (R.erase (rs 0)) (C.erase (cs 0)) B₁) (hB₁ : B₁ ≤ cStar)
    (hIH₂ : IHBound A (R.erase (rs 0)) (C.erase (cs 1)) B₂) (hB₂ : B₂ ≤ cStar)
    (hIH₁₀ : IHBound A ((R.erase (rs 0)).erase w₀) ((C.erase (cs 0)).erase (cs 1)) G₁₀)
    (hIH₁₁ : IHBound A ((R.erase (rs 0)).erase w₁) ((C.erase (cs 0)).erase (cs 1)) G₁₁)
    (hIH₂₀ : IHBound A ((R.erase (rs 0)).erase u₀) ((C.erase (cs 1)).erase (cs 0)) G₂₀)
    (hIH₂₁ : IHBound A ((R.erase (rs 0)).erase u₁) ((C.erase (cs 1)).erase (cs 0)) G₂₁)
    (hG₁₀ : G₁₀ ≤ cb ([rdeg A C u₀, rdeg A C u₁, rdeg A C w₁] ++
      degList (((C.erase (cs 0)).erase (cs 1)).filter (fun j => A w₀ j ≠ 0)) (cdeg A R)))
    (hG₁₁ : G₁₁ ≤ cb ([rdeg A C u₀, rdeg A C u₁, rdeg A C w₀] ++
      degList (((C.erase (cs 0)).erase (cs 1)).filter (fun j => A w₁ j ≠ 0)) (cdeg A R)))
    (hG₂₀ : G₂₀ ≤ cb ([rdeg A C w₀, rdeg A C w₁, rdeg A C u₁] ++
      degList (((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₀ j ≠ 0)) (cdeg A R)))
    (hG₂₁ : G₂₁ ≤ cb ([rdeg A C w₀, rdeg A C w₁, rdeg A C u₀] ++
      degList (((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₁ j ≠ 0)) (cdeg A R))) :
    IHBound A R C (0.95986 * cStar) := by
  have hx : rs 0 ∈ R := h.mem_r 0 le_rfl
  have hp : cs 0 ∈ C := h.mem_c 0 (by omega)
  have hq : cs 1 ∈ C := h.mem_c 1 le_rfl
  have hpq : cs 0 ≠ cs 1 := fun e => by have := h.inj_c 0 (by omega) 1 le_rfl e; omega
  have hxp : A (rs 0) (cs 0) ≠ 0 := by rw [h.e1 0 le_rfl]; norm_num
  have hxq : A (rs 0) (cs 1) ≠ 0 := by rw [h.e2 0 le_rfl]; norm_num
  have hrow : ∀ j ∈ C, A (rs 0) j ≠ 0 → j = cs 0 ∨ j = cs 1 := h.row 0 le_rfl
  have hrow' : ∀ j ∈ C, A (rs 0) j ≠ 0 → j = cs 1 ∨ j = cs 0 := fun j hj hA => (hrow j hj hA).symm
  -- the `u`'s are not adjacent to `q` (else they would be `w`'s, adjacent to `p₀`)
  have hnq : ∀ u ∈ ({u₀, u₁} : Finset ι), A u (cs 1) = 0 := by
    intro u hu'
    by_contra hA
    have hur : u ∈ R.erase (rs 0) := by rw [← hN₀] at hu'; exact (mem_filter.mp hu').1
    have hup : A u (cs 0) ≠ 0 := by rw [← hN₀] at hu'; exact (mem_filter.mp hu').2
    have huw : u ∈ ({w₀, w₁} : Finset ι) := by rw [← hNq]; exact mem_filter.mpr ⟨hur, hA⟩
    rcases mem_insert.mp huw with rfl | h'
    · exact hup hw₀p
    · rw [mem_singleton.mp h'] at hup; exact hup hw₁p
  have hu₀q := hnq u₀ (by simp)
  have hu₁q := hnq u₁ (by simp)
  have hNq' : (R.erase (rs 0)).filter (fun i => A i (cs 1) ≠ 0) = {w₁, w₀} := by
    rw [hNq, pair_comm]
  have hN₀' : (R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0) = {u₁, u₀} := by
    rw [hN₀, pair_comm]
  -- potentials
  have g10 := Psi_T1_grand A hx hp hq hpq hxp hxq hrow hu hw hN₀ hNq hw₀p hw₁p
  have g11 := Psi_T1_grand A hx hp hq hpq hxp hxq hrow hu hw.symm hN₀ hNq' hw₁p hw₀p
  have g20 := Psi_T1_grand A hx hq hp hpq.symm hxq hxp hrow' hw hu hNq hN₀ hu₀q hu₁q
  have g21 := Psi_T1_grand A hx hq hp hpq.symm hxq hxp hrow' hw hu.symm hNq hN₀' hu₁q hu₀q
  have hdp : cdeg A R (cs 0) = 3 := cdeg_three_of hx hxp hu hN₀
  have hdq : cdeg A R (cs 1) = 3 := cdeg_three_of hx hxq hw hNq
  have hdx : rdeg A C (rs 0) = 2 := rdeg_eq_two hp hq hpq hxp hxq hrow
  have f1 : (C.erase (cs 0)).filter (fun j => A (rs 0) j ≠ 0) = {cs 1} := by
    ext j; simp only [mem_filter, mem_erase, mem_singleton]; constructor
    · rintro ⟨⟨hjp, hj⟩, hA⟩
      rcases hrow j hj hA with e | e
      · exact absurd e hjp
      · exact e
    · rintro rfl; exact ⟨⟨hpq.symm, hq⟩, hxq⟩
  have f2 : (C.erase (cs 1)).filter (fun j => A (rs 0) j ≠ 0) = {cs 0} := by
    ext j; simp only [mem_filter, mem_erase, mem_singleton]; constructor
    · rintro ⟨⟨hjq, hj⟩, hA⟩
      rcases hrow j hj hA with e | e
      · exact e
      · exact absurd e hjq
    · rintro rfl; exact ⟨⟨hpq, hp⟩, hxp⟩
  have c1 := Psi_erase_pair A hx hp hxp
  rw [hdx, hdp, f1, prod_singleton, hN₀, prod_pair hu, hdq] at c1
  have c2 := Psi_erase_pair A hx hq hxq
  rw [hdx, hdq, f2, prod_singleton, hNq, prod_pair hw, hdp] at c2
  -- the inner steps
  have i1 := IHBound.col_two (mem_erase.mpr ⟨hpq.symm, hq⟩) hw hNq hw₀ hw₁ hIH₁₀ hIH₁₁
  have i2 := IHBound.col_two (mem_erase.mpr ⟨hpq, hp⟩) hu hN₀ hu₀ hu₁ hIH₂₀ hIH₂₁
  -- lengths of the second-neighbour lists
  have la := (length_degList _ (cdeg A R)).trans
    (card_nbr_erase_two A hp (by rw [hu₀]; norm_num) hu₀q)
  have lb := (length_degList _ (cdeg A R)).trans
    (card_nbr_erase_two A hp (by rw [hu₁]; norm_num) hu₁q)
  have lc := (length_degList _ (cdeg A R)).trans
    (card_nbr_erase_two A hq (by rw [hw₀]; norm_num) hw₀p)
  have ld := (length_degList _ (cdeg A R)).trans
    (card_nbr_erase_two A hq (by rw [hw₁]; norm_num) hw₁p)
  have key := t1_le _ _ _ _ ha hb hc hd hhigh _ _ _ _ la lb lc ld
  unfold t1Value at key
  rw [div_le_iff₀ cStar_pos] at key
  -- the two children
  have hP := Psi_pos A R C
  have hμ := μ_pos; have hθ := θ_pos
  have hr : ∀ d, 0 ≤ r d := fun d => (r_pos d).le
  have gnn : ∀ (z : ι) (n₁ n₂ y : ι) (S : Finset κ), 0 ≤ μ⁻¹ ^ 4 / (θ * ψ (rdeg A C z)) *
      (r (rdeg A C n₁) * r (rdeg A C n₂) * r (rdeg A C y)) * ∏ j ∈ S, r (cdeg A R j) :=
    fun z n₁ n₂ y S => mul_nonneg (mul_nonneg (div_nonneg (by positivity)
      (mul_pos hθ (ψ_pos _)).le) (mul_nonneg (mul_nonneg (hr _) (hr _)) (hr _)))
      (prod_r_nonneg' _ _)
  have cnn : ∀ y₁ y₂ : ι, 0 ≤ μ⁻¹ ^ 2 / (ψ 2 * ψ 3) * r 3 * (r (rdeg A C y₁) * r (rdeg A C y₂)) :=
    fun y₁ y₂ => mul_nonneg (mul_nonneg (div_nonneg (by positivity)
      (mul_pos (ψ_pos _) (ψ_pos _)).le) (hr _)) (mul_nonneg (hr _) (hr _))
  have k1 : min B₁ ((G₁₀ * Psi A ((R.erase (rs 0)).erase w₀) ((C.erase (cs 0)).erase (cs 1)) +
      G₁₁ * Psi A ((R.erase (rs 0)).erase w₁) ((C.erase (cs 0)).erase (cs 1))) /
        Psi A (R.erase (rs 0)) (C.erase (cs 0))) * Psi A (R.erase (rs 0)) (C.erase (cs 0)) ≤
      t1Child (rdeg A C u₀) (rdeg A C u₁) (rdeg A C w₀) (rdeg A C w₁)
        (degList (((C.erase (cs 0)).erase (cs 1)).filter (fun j => A w₀ j ≠ 0)) (cdeg A R))
        (degList (((C.erase (cs 0)).erase (cs 1)).filter (fun j => A w₁ j ≠ 0)) (cdeg A R)) *
        Psi A R C := by
    unfold t1Child
    rw [min_mul_of_nonneg _ _ hP.le]
    refine min_mul_le_min (Psi_pos _ _ _) ?_ ?_
    · rw [c1]
      refine (bound_mul_le hP.le (cnn u₀ u₁) hB₁).trans (le_of_eq ?_)
      unfold t1One; rw [cb_cons_of_le (le_refl 3)]; ring
    · rw [div_mul_cancel₀ _ (Psi_pos _ _ _).ne', add_mul, g10, g11]
      refine add_le_add ((bound_mul_le hP.le (gnn _ _ _ _ _) hG₁₀).trans (le_of_eq ?_))
        ((bound_mul_le hP.le (gnn _ _ _ _ _) hG₁₁).trans (le_of_eq ?_))
      · unfold t1Grand; rw [prod_degList, ψ_two, ψ_three]; ring
      · unfold t1Grand; rw [prod_degList, ψ_two, ψ_three]; ring
  have k2 : min B₂ ((G₂₀ * Psi A ((R.erase (rs 0)).erase u₀) ((C.erase (cs 1)).erase (cs 0)) +
      G₂₁ * Psi A ((R.erase (rs 0)).erase u₁) ((C.erase (cs 1)).erase (cs 0))) /
        Psi A (R.erase (rs 0)) (C.erase (cs 1))) * Psi A (R.erase (rs 0)) (C.erase (cs 1)) ≤
      t1Child (rdeg A C w₀) (rdeg A C w₁) (rdeg A C u₀) (rdeg A C u₁)
        (degList (((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₀ j ≠ 0)) (cdeg A R))
        (degList (((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₁ j ≠ 0)) (cdeg A R)) *
        Psi A R C := by
    unfold t1Child
    rw [min_mul_of_nonneg _ _ hP.le]
    refine min_mul_le_min (Psi_pos _ _ _) ?_ ?_
    · rw [c2]
      refine (bound_mul_le hP.le (cnn w₀ w₁) hB₂).trans (le_of_eq ?_)
      unfold t1One; rw [cb_cons_of_le (le_refl 3)]; ring
    · rw [div_mul_cancel₀ _ (Psi_pos _ _ _).ne', add_mul, g20, g21]
      refine add_le_add ((bound_mul_le hP.le (gnn _ _ _ _ _) hG₂₀).trans (le_of_eq ?_))
        ((bound_mul_le hP.le (gnn _ _ _ _ _) hG₂₁).trans (le_of_eq ?_))
      · unfold t1Grand; rw [prod_degList, ψ_two, ψ_three]; ring
      · unfold t1Grand; rw [prod_degList, ψ_two, ψ_three]; ring
  -- the thread identity with the two-level child bounds
  have hR1 := sdiff_image_Ico_succ R rs 0
  have hC1 := sdiff_image_Ico_succ C cs 0
  have hC2 := sdiff_image_Ico_succ C cs 1
  refine thread_odd_rule A rs cs 0 R C h (by rw [hR1, hC1]; exact hIH₁.min i1)
    (by rw [hR1, hC2]; exact hIH₂.min i2) ?_
  rw [hR1, hC1, hC2]
  calc _ ≤ t1Child (rdeg A C u₀) (rdeg A C u₁) (rdeg A C w₀) (rdeg A C w₁)
        (degList (((C.erase (cs 0)).erase (cs 1)).filter (fun j => A w₀ j ≠ 0)) (cdeg A R))
        (degList (((C.erase (cs 0)).erase (cs 1)).filter (fun j => A w₁ j ≠ 0)) (cdeg A R)) *
        Psi A R C +
      t1Child (rdeg A C w₀) (rdeg A C w₁) (rdeg A C u₀) (rdeg A C u₁)
        (degList (((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₀ j ≠ 0)) (cdeg A R))
        (degList (((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₁ j ≠ 0)) (cdeg A R)) *
        Psi A R C := by rw [one_mul, one_mul]; exact add_le_add k1 k2
    _ = (t1Child (rdeg A C u₀) (rdeg A C u₁) (rdeg A C w₀) (rdeg A C w₁)
        (degList (((C.erase (cs 0)).erase (cs 1)).filter (fun j => A w₀ j ≠ 0)) (cdeg A R))
        (degList (((C.erase (cs 0)).erase (cs 1)).filter (fun j => A w₁ j ≠ 0)) (cdeg A R)) +
      t1Child (rdeg A C w₀) (rdeg A C w₁) (rdeg A C u₀) (rdeg A C u₁)
        (degList (((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₀ j ≠ 0)) (cdeg A R))
        (degList (((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₁ j ≠ 0)) (cdeg A R))) *
        Psi A R C := by ring
    _ ≤ 0.95986 * cStar * Psi A R C := mul_le_mul_of_nonneg_right key hP.le

/-- T1 with the combinator `thread_odd_rule_twoLevel` (conclusion `pm(H) ≤ c* Ψ(H)`). -/
theorem t1_rule' (h : OddThreadIn A R C rs cs 0) {u₀ u₁ w₀ w₁ : ι} (hu : u₀ ≠ u₁) (hw : w₀ ≠ w₁)
    (hN₀ : (R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0) = {u₀, u₁})
    (hNq : (R.erase (rs 0)).filter (fun i => A i (cs 1) ≠ 0) = {w₀, w₁})
    (hu₀ : A u₀ (cs 0) = 1) (hu₁ : A u₁ (cs 0) = 1) (hw₀ : A w₀ (cs 1) = 1)
    (hw₁ : A w₁ (cs 1) = 1) (hw₀p : A w₀ (cs 0) = 0) (hw₁p : A w₁ (cs 0) = 0)
    (ha : 2 ≤ rdeg A C u₀) (hb : 2 ≤ rdeg A C u₁) (hc : 2 ≤ rdeg A C w₀) (hd : 2 ≤ rdeg A C w₁)
    (hhigh : 3 ≤ isHigh (rdeg A C u₀) + isHigh (rdeg A C u₁) + isHigh (rdeg A C w₀) +
      isHigh (rdeg A C w₁))
    {B₁ B₂ G₁₀ G₁₁ G₂₀ G₂₁ : ℝ}
    (hIH₁ : IHBound A (R.erase (rs 0)) (C.erase (cs 0)) B₁) (hB₁ : B₁ ≤ cStar)
    (hIH₂ : IHBound A (R.erase (rs 0)) (C.erase (cs 1)) B₂) (hB₂ : B₂ ≤ cStar)
    (hIH₁₀ : IHBound A ((R.erase (rs 0)).erase w₀) ((C.erase (cs 0)).erase (cs 1)) G₁₀)
    (hIH₁₁ : IHBound A ((R.erase (rs 0)).erase w₁) ((C.erase (cs 0)).erase (cs 1)) G₁₁)
    (hIH₂₀ : IHBound A ((R.erase (rs 0)).erase u₀) ((C.erase (cs 1)).erase (cs 0)) G₂₀)
    (hIH₂₁ : IHBound A ((R.erase (rs 0)).erase u₁) ((C.erase (cs 1)).erase (cs 0)) G₂₁)
    (hG₁₀ : G₁₀ ≤ cb ([rdeg A C u₀, rdeg A C u₁, rdeg A C w₁] ++
      degList (((C.erase (cs 0)).erase (cs 1)).filter (fun j => A w₀ j ≠ 0)) (cdeg A R)))
    (hG₁₁ : G₁₁ ≤ cb ([rdeg A C u₀, rdeg A C u₁, rdeg A C w₀] ++
      degList (((C.erase (cs 0)).erase (cs 1)).filter (fun j => A w₁ j ≠ 0)) (cdeg A R)))
    (hG₂₀ : G₂₀ ≤ cb ([rdeg A C w₀, rdeg A C w₁, rdeg A C u₁] ++
      degList (((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₀ j ≠ 0)) (cdeg A R)))
    (hG₂₁ : G₂₁ ≤ cb ([rdeg A C w₀, rdeg A C w₁, rdeg A C u₀] ++
      degList (((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₁ j ≠ 0)) (cdeg A R))) :
    IHBound A R C cStar :=
  (t1_rule h hu hw hN₀ hNq hu₀ hu₁ hw₀ hw₁ hw₀p hw₁p ha hb hc hd hhigh hIH₁ hB₁ hIH₂ hB₂
    hIH₁₀ hIH₁₁ hIH₂₀ hIH₂₁ hG₁₀ hG₁₁ hG₂₀ hG₂₁).mono
    (by have := cStar_pos; nlinarith)

end T1

omit [DecidableEq ι] in
/-- A row `q` adjacent to `x` whose other neighbours are `n₁ ≠ n₂` has degree 3. -/
theorem rdeg_three_of {A : ι → κ → ℕ} {C : Finset κ} {q : ι} {x : κ} (hx : x ∈ C) (hA : A q x ≠ 0)
    {n₁ n₂ : κ} (hn : n₁ ≠ n₂) (hN : (C.erase x).filter (fun j => A q j ≠ 0) = {n₁, n₂}) :
    rdeg A C q = 3 :=
  cdeg_three_of (A := fun j i => A i j) hx hA hn hN

/-- **The T2 grandchild.** `p₁` is a row with exactly the neighbours `p₀ ≠ p₂`; `p₂` a column
with exactly the neighbours `p₁ ≠ q`; `q` has degree 3, and the other neighbours of `p₀` are
`z ≠ y` (neither is `q`). In `H - p₁ - p₂` the vertex `p₀` has degree 2; expanding it at `z` gives
`H - p₁ - p₂ - z - p₀`, with `Ψ = Ψ(H) μ⁻⁴/(θ ψ(deg z)) r(deg y) ∏_{j ∼ z, j ≠ p₀} r(deg j)`. -/
theorem Psi_T2_grand (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ} {p₁ q : ι} {p₀ p₂ : κ}
    (hp₁ : p₁ ∈ R) (hq : q ∈ R) (hp₀ : p₀ ∈ C) (hp₂ : p₂ ∈ C) (hqp : q ≠ p₁) (hpp : p₀ ≠ p₂)
    (h₁₀ : A p₁ p₀ ≠ 0) (h₁₂ : A p₁ p₂ ≠ 0) (hq₂ : A q p₂ ≠ 0)
    (hrow : ∀ j ∈ C, A p₁ j ≠ 0 → j = p₀ ∨ j = p₂) (hcol : ∀ i ∈ R, A i p₂ ≠ 0 → i = p₁ ∨ i = q)
    (hdq : rdeg A C q = 3) {z y : ι} (hzy : z ≠ y)
    (hN : (R.erase p₁).filter (fun i => A i p₀ ≠ 0) = {z, y}) (hzq : z ≠ q) (hyq : y ≠ q) :
    Psi A ((R.erase p₁).erase z) ((C.erase p₂).erase p₀) = Psi A R C *
      (μ⁻¹ ^ 4 / (θ * ψ (rdeg A C z)) * r (rdeg A C y) *
        ∏ j ∈ ((C.erase p₂).erase p₀).filter (fun j => A z j ≠ 0), r (cdeg A R j)) := by
  have hd₁ : rdeg A C p₁ = 2 := rdeg_eq_two hp₀ hp₂ hpp h₁₀ h₁₂ hrow
  have hd₂ : cdeg A R p₂ = 2 := cdeg_eq_two hp₁ hq hqp.symm h₁₂ hq₂ hcol
  have hd₀ : cdeg A R p₀ = 3 := cdeg_three_of hp₁ h₁₀ hzy hN
  have hd₀' : cdeg A (R.erase p₁) p₀ = 2 := by unfold cdeg; rw [hN, card_pair hzy]
  have hzm : z ∈ R.erase p₁ := by
    have : z ∈ ({z, y} : Finset ι) := by simp
    rw [← hN] at this; exact (mem_filter.mp this).1
  have hym : y ∈ R.erase p₁ := by
    have : y ∈ ({z, y} : Finset ι) := by simp
    rw [← hN] at this; exact (mem_filter.mp this).1
  have hz₂ : A z p₂ = 0 := by
    by_contra hA
    rcases hcol z (mem_of_mem_erase hzm) hA with e | e
    · exact ne_of_mem_erase hzm e
    · exact hzq e
  have hy₂ : A y p₂ = 0 := by
    by_contra hA
    rcases hcol y (mem_of_mem_erase hym) hA with e | e
    · exact ne_of_mem_erase hym e
    · exact hyq e
  -- step 1: `H - p₁ - p₂`
  have f1 : (C.erase p₂).filter (fun j => A p₁ j ≠ 0) = {p₀} := by
    ext j; simp only [mem_filter, mem_erase, mem_singleton]; constructor
    · rintro ⟨⟨hj2, hj⟩, hA⟩
      rcases hrow j hj hA with e | e
      · exact e
      · exact absurd e hj2
    · rintro rfl; exact ⟨⟨hpp, hp₀⟩, h₁₀⟩
  have f2 : (R.erase p₁).filter (fun i => A i p₂ ≠ 0) = {q} := by
    ext i; simp only [mem_filter, mem_erase, mem_singleton]; constructor
    · rintro ⟨⟨hi1, hi⟩, hA⟩
      rcases hcol i hi hA with e | e
      · exact absurd e hi1
      · exact e
    · rintro rfl; exact ⟨⟨hqp, hq⟩, hq₂⟩
  have s1 := Psi_erase_pair A hp₁ hp₂ h₁₂
  rw [hd₁, hd₂, f1, f2, prod_singleton, prod_singleton, hd₀, hdq] at s1
  -- step 2: delete `z` and `p₀`
  have hp₀m : p₀ ∈ C.erase p₂ := mem_erase.mpr ⟨hpp, hp₀⟩
  have f3 : ((R.erase p₁).erase z).filter (fun i => A i p₀ ≠ 0) = {y} := by
    rw [filter_erase, hN]
    ext i; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hiz, hi | hi⟩
      · exact absurd hi hiz
      · exact hi
    · rintro rfl; exact ⟨hzy.symm, Or.inr rfl⟩
  have e3 : ∏ j ∈ ((C.erase p₂).erase p₀).filter (fun j => A z j ≠ 0), r (cdeg A (R.erase p₁) j) =
      ∏ j ∈ ((C.erase p₂).erase p₀).filter (fun j => A z j ≠ 0), r (cdeg A R j) := by
    refine prod_congr rfl fun j hj => ?_
    obtain ⟨hj0, hj2⟩ := mem_erase.mp (mem_filter.mp hj).1
    obtain ⟨hj2', hjC⟩ := mem_erase.mp hj2
    have h1j : A p₁ j = 0 := by
      by_contra hA
      rcases hrow j hjC hA with e | e
      · exact hj0 e
      · exact hj2' e
    rw [cdeg_erase_of_zero A h1j]
  rw [Psi_erase_two A hzm hp₀m, s1, rdeg_erase_of_zero A hz₂, hd₀', f3, prod_singleton, e3,
    rdeg_erase_of_zero A hy₂, ψ_two, r_of_le (le_refl 3)]
  have hμ := μ_pos; have hθ := θ_pos; have := ψ_pos (rdeg A C z)
  field_simp
  ring

section T2

variable {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ}

/-- **Two-level certificate T2 as a rule (Table 2, `t2_le`: `pm(H) ≤ 0.90595 c* Ψ(H)`).** Thread
`p₀ - p₁ - p₂ - q` (`p₀ = cs 0`, `p₁ = rs 0`, `p₂ = cs 1`, `q = rs 1`), ends not adjacent; the other
neighbours of `p₀` are `u₀ ≠ u₁`, those of `q` are `w₀ ≠ w₁`, all four of degree `≥ 4`. By (I3),
`pm(H) = pm(H - P) + pm(H - P - p₀ - q)`. The child `H - P` is bounded by the smaller of its class
bound `c*` and the vertex expansion at `p₀` (degree 2 there), whose grandchildren have no
exceptional component; `H - P - p₀ - q` by its class bound. -/
theorem t2_rule (h : EvenThreadIn A R C rs cs 1) (hadj : A (rs 1) (cs 0) = 0) {u₀ u₁ : ι}
    {w₀ w₁ : κ} (hu : u₀ ≠ u₁) (hw : w₀ ≠ w₁)
    (hN₀ : (R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0) = {u₀, u₁})
    (hNq : (C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0) = {w₀, w₁})
    (hu₀ : A u₀ (cs 0) = 1) (hu₁ : A u₁ (cs 0) = 1)
    (ha : 4 ≤ rdeg A C u₀) (hb : 4 ≤ rdeg A C u₁) (hc : 4 ≤ cdeg A R w₀) (hd : 4 ≤ cdeg A R w₁)
    {B₁ B₂ G₀ G₁ : ℝ}
    (hIH₁ : IHBound A (R.erase (rs 0)) (C.erase (cs 1)) B₁) (hB₁ : B₁ ≤ cStar)
    (hIH₂ : IHBound A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs) B₂)
    (hB₂ : B₂ ≤ cb [rdeg A C u₀, rdeg A C u₁, cdeg A R w₀, cdeg A R w₁])
    (hIH₁₀ : IHBound A ((R.erase (rs 0)).erase u₀) ((C.erase (cs 1)).erase (cs 0)) G₀)
    (hIH₁₁ : IHBound A ((R.erase (rs 0)).erase u₁) ((C.erase (cs 1)).erase (cs 0)) G₁)
    (hG₀ : G₀ ≤ cb ([3, rdeg A C u₁] ++
      degList (((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₀ j ≠ 0)) (cdeg A R)))
    (hG₁ : G₁ ≤ cb ([3, rdeg A C u₀] ++
      degList (((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₁ j ≠ 0)) (cdeg A R))) :
    IHBound A R C (0.90595 * cStar) := by
  have hp₁ : rs 0 ∈ R := h.mem_r 0 (by omega)
  have hq : rs 1 ∈ R := h.mem_r 1 le_rfl
  have hp₀ : cs 0 ∈ C := h.mem_c 0 (by omega)
  have hp₂ : cs 1 ∈ C := h.mem_c 1 le_rfl
  have hqp : rs 1 ≠ rs 0 := fun e => by have := h.inj_r 1 le_rfl 0 (by omega) e; omega
  have hpp : cs 0 ≠ cs 1 := fun e => by have := h.inj_c 0 (by omega) 1 le_rfl e; omega
  have h₁₀ : A (rs 0) (cs 0) ≠ 0 := by rw [h.e1 0 (by omega)]; norm_num
  have h₁₂ : A (rs 0) (cs 1) ≠ 0 := by rw [h.e2 0 (by omega)]; norm_num
  have hq₂ : A (rs 1) (cs 1) ≠ 0 := by rw [h.e1 1 le_rfl]; norm_num
  have hrow : ∀ j ∈ C, A (rs 0) j ≠ 0 → j = cs 0 ∨ j = cs 1 := h.row 0 (by omega)
  have hcol : ∀ i ∈ R, A i (cs 1) ≠ 0 → i = rs 0 ∨ i = rs 1 := h.col 1 le_rfl le_rfl
  have himR : ∀ i, i ∈ (Ico 0 2).image rs ↔ i = rs 0 ∨ i = rs 1 := by
    intro i; simp only [mem_image, mem_Ico]
    constructor
    · rintro ⟨k, ⟨_, hk⟩, rfl⟩
      interval_cases k
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
  have himC : ∀ j, j ∈ (Ico 0 2).image cs ↔ j = cs 0 ∨ j = cs 1 := by
    intro j; simp only [mem_image, mem_Ico]
    constructor
    · rintro ⟨k, ⟨_, hk⟩, rfl⟩
      interval_cases k
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
  -- the neighbourhoods inside `H - p₁` and `H - p₂`
  have hN₀' : (R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0) = {u₀, u₁} := by
    rw [← hN₀]; ext i
    simp only [mem_filter, mem_erase, mem_sdiff, himR]
    constructor
    · rintro ⟨⟨hi0, hiR⟩, hA⟩
      refine ⟨⟨hiR, ?_⟩, hA⟩
      rintro (e | e)
      · exact hi0 e
      · exact hA (by rw [e, hadj])
    · rintro ⟨⟨hiR, hi⟩, hA⟩
      exact ⟨⟨fun e => hi (Or.inl e), hiR⟩, hA⟩
  have hNq' : (C.erase (cs 1)).filter (fun j => A (rs 1) j ≠ 0) = {w₀, w₁} := by
    rw [← hNq]; ext j
    simp only [mem_filter, mem_erase, mem_sdiff, himC]
    constructor
    · rintro ⟨⟨hj1, hjC⟩, hA⟩
      refine ⟨⟨hjC, ?_⟩, hA⟩
      rintro (e | e)
      · exact hA (by rw [e, hadj])
      · exact hj1 e
    · rintro ⟨⟨hjC, hj⟩, hA⟩
      exact ⟨⟨fun e => hj (Or.inr e), hjC⟩, hA⟩
  have hdq : rdeg A C (rs 1) = 3 := rdeg_three_of hp₂ hq₂ hw hNq'
  have hd₀ : cdeg A R (cs 0) = 3 := cdeg_three_of hp₁ h₁₀ hu hN₀'
  have hu₀q : u₀ ≠ rs 1 := fun e => by rw [e, hadj] at hu₀; exact absurd hu₀ (by norm_num)
  have hu₁q : u₁ ≠ rs 1 := fun e => by rw [e, hadj] at hu₁; exact absurd hu₁ (by norm_num)
  have hN₀'' : (R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0) = {u₁, u₀} := by
    rw [hN₀', pair_comm]
  -- potentials
  have g0 := Psi_T2_grand A hp₁ hq hp₀ hp₂ hqp hpp h₁₀ h₁₂ hq₂ hrow hcol hdq hu hN₀' hu₀q hu₁q
  have g1 := Psi_T2_grand A hp₁ hq hp₀ hp₂ hqp hpp h₁₀ h₁₂ hq₂ hrow hcol hdq hu.symm hN₀'' hu₁q
    hu₀q
  have hd₁ : rdeg A C (rs 0) = 2 := rdeg_eq_two hp₀ hp₂ hpp h₁₀ h₁₂ hrow
  have hd₂ : cdeg A R (cs 1) = 2 := cdeg_eq_two hp₁ hq hqp.symm h₁₂ hq₂ hcol
  have f1 : (C.erase (cs 1)).filter (fun j => A (rs 0) j ≠ 0) = {cs 0} := by
    ext j; simp only [mem_filter, mem_erase, mem_singleton]; constructor
    · rintro ⟨⟨hj2, hj⟩, hA⟩
      rcases hrow j hj hA with e | e
      · exact e
      · exact absurd e hj2
    · rintro rfl; exact ⟨⟨hpp, hp₀⟩, h₁₀⟩
  have f2 : (R.erase (rs 0)).filter (fun i => A i (cs 1) ≠ 0) = {rs 1} := by
    ext i; simp only [mem_filter, mem_erase, mem_singleton]; constructor
    · rintro ⟨⟨hi1, hi⟩, hA⟩
      rcases hcol i hi hA with e | e
      · exact absurd e hi1
      · exact e
    · rintro rfl; exact ⟨⟨hqp, hq⟩, hq₂⟩
  have c1 := Psi_erase_pair A hp₁ hp₂ h₁₂
  rw [hd₁, hd₂, f1, f2, prod_singleton, prod_singleton, hd₀, hdq] at c1
  have c2 : Psi A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs) =
      Psi A R C * (μ⁻¹ ^ 4 * θ⁻¹ ^ 2 / (ψ (cdeg A R (cs 0)) * ψ (rdeg A C (rs 1))) *
        ((∏ i ∈ (R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0), r (rdeg A C i)) *
          ∏ j ∈ (C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0), r (cdeg A R j))) :=
    h.Psi_child₂
  rw [hN₀, hNq, prod_pair hu, prod_pair hw, hd₀, hdq] at c2
  -- the inner step at `p₀` inside `H - p₁ - p₂`
  have i1 := IHBound.col_two (mem_erase.mpr ⟨hpp, hp₀⟩) hu hN₀' hu₀ hu₁ hIH₁₀ hIH₁₁
  -- lengths
  have hu₀2 : A u₀ (cs 1) = 0 := by
    by_contra hA
    have hm : u₀ ∈ R := by
      have : u₀ ∈ ({u₀, u₁} : Finset ι) := by simp
      rw [← hN₀'] at this; exact mem_of_mem_erase (mem_filter.mp this).1
    rcases hcol u₀ hm hA with e | e
    · rw [e] at hu₀; have : u₀ ∈ ({u₀, u₁} : Finset ι) := by simp
      rw [← hN₀'] at this; exact ne_of_mem_erase (mem_filter.mp this).1 (by rw [e])
    · exact hu₀q e
  have hu₁2 : A u₁ (cs 1) = 0 := by
    by_contra hA
    have hm : u₁ ∈ R := by
      have : u₁ ∈ ({u₀, u₁} : Finset ι) := by simp
      rw [← hN₀'] at this; exact mem_of_mem_erase (mem_filter.mp this).1
    rcases hcol u₁ hm hA with e | e
    · have : u₁ ∈ ({u₀, u₁} : Finset ι) := by simp
      rw [← hN₀'] at this; exact ne_of_mem_erase (mem_filter.mp this).1 e
    · exact hu₁q e
  have la := (length_degList _ (cdeg A R)).trans
    (card_nbr_erase_two A hp₀ (by rw [hu₀]; norm_num) hu₀2)
  have lb := (length_degList _ (cdeg A R)).trans
    (card_nbr_erase_two A hp₀ (by rw [hu₁]; norm_num) hu₁2)
  have key := t2_le _ _ _ _ ha hb hc hd _ _ la lb
  unfold t2Value at key
  rw [div_le_iff₀ cStar_pos] at key
  have hP := Psi_pos A R C
  have hμ := μ_pos; have hθ := θ_pos
  have hr : ∀ d, 0 ≤ r d := fun d => (r_pos d).le
  have hψ₀ := ψ_pos (rdeg A C u₀); have hψ₁ := ψ_pos (rdeg A C u₁)
  have gnn : ∀ (z y : ι) (S : Finset κ), 0 ≤ μ⁻¹ ^ 4 / (θ * ψ (rdeg A C z)) * r (rdeg A C y) *
      ∏ j ∈ S, r (cdeg A R j) :=
    fun z y S => mul_nonneg (mul_nonneg (div_nonneg (by positivity)
      (mul_pos hθ (ψ_pos _)).le) (hr _)) (prod_r_nonneg' _ _)
  have k1 : min B₁ ((G₀ * Psi A ((R.erase (rs 0)).erase u₀) ((C.erase (cs 1)).erase (cs 0)) +
      G₁ * Psi A ((R.erase (rs 0)).erase u₁) ((C.erase (cs 1)).erase (cs 0))) /
        Psi A (R.erase (rs 0)) (C.erase (cs 1))) * Psi A (R.erase (rs 0)) (C.erase (cs 1)) ≤
      min (μ⁻¹ ^ 2 / (ψ 2 * ψ 2) * (r 3 * r 3) * cb [3, 3])
        (t2Grand (rdeg A C u₀) (rdeg A C u₁)
          (degList (((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₀ j ≠ 0)) (cdeg A R)) +
        t2Grand (rdeg A C u₁) (rdeg A C u₀)
          (degList (((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₁ j ≠ 0)) (cdeg A R))) *
        Psi A R C := by
    rw [min_mul_of_nonneg _ _ hP.le]
    refine min_mul_le_min (Psi_pos _ _ _) ?_ ?_
    · rw [c1]
      refine (bound_mul_le hP.le ?_ hB₁).trans (le_of_eq ?_)
      · exact mul_nonneg (mul_nonneg (div_nonneg (by positivity)
          (mul_pos (ψ_pos _) (ψ_pos _)).le) (hr _)) (hr _)
      · rw [cb_cons_of_le (le_refl 3)]; ring
    · rw [div_mul_cancel₀ _ (Psi_pos _ _ _).ne', add_mul, g0, g1]
      refine add_le_add ((bound_mul_le hP.le (gnn _ _ _) hG₀).trans (le_of_eq ?_))
        ((bound_mul_le hP.le (gnn _ _ _) hG₁).trans (le_of_eq ?_))
      · unfold t2Grand; rw [prod_degList, ψ_two, ψ_three, r_of_le (le_refl 3)]; field_simp; ring
      · unfold t2Grand; rw [prod_degList, ψ_two, ψ_three, r_of_le (le_refl 3)]; field_simp; ring
  have k2 : B₂ * Psi A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs) ≤
      μ⁻¹ ^ 4 / (ψ 2 * ψ 2 * ψ 3 * ψ 3) *
        (r (rdeg A C u₀) * r (rdeg A C u₁) * r (cdeg A R w₀) * r (cdeg A R w₁)) *
        cb [rdeg A C u₀, rdeg A C u₁, cdeg A R w₀, cdeg A R w₁] * Psi A R C := by
    rw [c2]
    refine (bound_mul_le hP.le ?_ hB₂).trans (le_of_eq ?_)
    · exact mul_nonneg (div_nonneg (by positivity) (mul_pos (ψ_pos _) (ψ_pos _)).le)
        (mul_nonneg (mul_nonneg (hr _) (hr _)) (mul_nonneg (hr _) (hr _)))
    · rw [ψ_two]; field_simp; ring
  have hR1 : R \ (Ico 0 1).image rs = R.erase (rs 0) := sdiff_image_Ico_succ R rs 0
  have hC1 : C \ (Ico 1 (1 + 1)).image cs = C.erase (cs 1) := sdiff_image_Ico_succ C cs 1
  refine thread_even_rule A rs cs 1 R C h (by rw [hR1, hC1]; exact hIH₁.min i1) hIH₂ ?_
  rw [hR1, hC1]
  calc _ ≤ min (μ⁻¹ ^ 2 / (ψ 2 * ψ 2) * (r 3 * r 3) * cb [3, 3])
        (t2Grand (rdeg A C u₀) (rdeg A C u₁)
          (degList (((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₀ j ≠ 0)) (cdeg A R)) +
        t2Grand (rdeg A C u₁) (rdeg A C u₀)
          (degList (((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₁ j ≠ 0)) (cdeg A R))) *
        Psi A R C +
      μ⁻¹ ^ 4 / (ψ 2 * ψ 2 * ψ 3 * ψ 3) *
        (r (rdeg A C u₀) * r (rdeg A C u₁) * r (cdeg A R w₀) * r (cdeg A R w₁)) *
        cb [rdeg A C u₀, rdeg A C u₁, cdeg A R w₀, cdeg A R w₁] * Psi A R C := by
        rw [one_mul, one_mul]; exact add_le_add k1 k2
    _ ≤ 0.90595 * cStar * Psi A R C := by
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right key hP.le

/-- T2 in the form of the combinator `thread_even_rule_twoLevel` (`pm(H) ≤ c* Ψ(H)`). -/
theorem t2_rule' (h : EvenThreadIn A R C rs cs 1) (hadj : A (rs 1) (cs 0) = 0) {u₀ u₁ : ι}
    {w₀ w₁ : κ} (hu : u₀ ≠ u₁) (hw : w₀ ≠ w₁)
    (hN₀ : (R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0) = {u₀, u₁})
    (hNq : (C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0) = {w₀, w₁})
    (hu₀ : A u₀ (cs 0) = 1) (hu₁ : A u₁ (cs 0) = 1)
    (ha : 4 ≤ rdeg A C u₀) (hb : 4 ≤ rdeg A C u₁) (hc : 4 ≤ cdeg A R w₀) (hd : 4 ≤ cdeg A R w₁)
    {B₁ B₂ G₀ G₁ : ℝ}
    (hIH₁ : IHBound A (R.erase (rs 0)) (C.erase (cs 1)) B₁) (hB₁ : B₁ ≤ cStar)
    (hIH₂ : IHBound A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs) B₂)
    (hB₂ : B₂ ≤ cb [rdeg A C u₀, rdeg A C u₁, cdeg A R w₀, cdeg A R w₁])
    (hIH₁₀ : IHBound A ((R.erase (rs 0)).erase u₀) ((C.erase (cs 1)).erase (cs 0)) G₀)
    (hIH₁₁ : IHBound A ((R.erase (rs 0)).erase u₁) ((C.erase (cs 1)).erase (cs 0)) G₁)
    (hG₀ : G₀ ≤ cb ([3, rdeg A C u₁] ++
      degList (((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₀ j ≠ 0)) (cdeg A R)))
    (hG₁ : G₁ ≤ cb ([3, rdeg A C u₀] ++
      degList (((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₁ j ≠ 0)) (cdeg A R))) :
    IHBound A R C cStar :=
  (t2_rule h hadj hu hw hN₀ hNq hu₀ hu₁ ha hb hc hd hIH₁ hB₁ hIH₂ hB₂ hIH₁₀ hIH₁₁ hG₀ hG₁).mono
    (by have := cStar_pos; nlinarith)

end T2

end ABW
