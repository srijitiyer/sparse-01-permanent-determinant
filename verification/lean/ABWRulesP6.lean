import ABWRulesC

/-!
# Rule P6 (parallel even threads) with the local factors (Milestone 5)

`k` threads `p₀ = c i 0 - r i 0 - c i 1 - ⋯ - c i (m i) - r i (m i) = q` (`i < k`) with pairwise
disjoint interiors join the column `p₀` and the row `q`. By (I5) (`parallel_even_rule`),
`pm(H) = pm(X₀) + k pm(X₁)` with `X₀ = H - interiors` and `X₁ = X₀ - p₀ - q`.

* `ParallelEvenIn.Psi_X0`: `Ψ(X₀) = Ψ(H) (μ⁻²θ⁻²)^t ψ(a-k)/ψ(a) · ψ(b-k)/ψ(b)`, where `t = Σ m i`
  (there are `2t` interior vertices, all of degree 2), `a = deg p₀`, `b = deg q`; `p₀` and `q` lose
  exactly `k` edges each and no other survivor loses an edge (`Psi_delete_gen`).
* `ParallelEvenIn.Psi_X1`: `Ψ(X₁) = Ψ(H) (μ⁻²θ⁻²)^t μ⁻²/(ψ(a)ψ(b)) ∏_{N₀} r ∏_{N_q} r`.
* The rule lemmas with the Table 2 rows `p6_noLeaf`, `p6_oneLeaf`, `p6_twoLeaf` (`k ∈ {2,3}`) and
  `p6_allk` (`k ≥ 4`) discharged: `pm(H) ≤ 0.98464 c* Ψ(H)` (`ParallelEvenIn.rule_noLeaf`,
  `rule_oneLeaf`, `rule_oneLeaf'`, `rule_twoLeaf`, `rule_allk`). In the leaf cases `X₀` is bounded
  by the minimum of its class bound and the forced-edge step(s) inside `X₀` (`IHBound.min`).

**Adjacency.** The rows of `ABWArith` (the model of `runs/audit_independent/myp6.py`) assume that
the ends `p₀`, `q` are not adjacent, and in the two-leaf case that the third neighbours `u` (of `p₀`)
and `w` (of `q`) are not adjacent. The potentials `Psi_X0`, `Psi_X1` and `rule_gen`, `rule_num` do
not need either assumption. Adjacent ends without a leaf end reduce to the rows by padding
(`rule_noLeaf_adj`, `rule_allk_adj`: `p₀ ∼ q` forces `t ≥ 2k` by `C₄`-freeness, and
`(μ⁻²θ⁻²)^k ≤ θ₀²`). Not covered: adjacent ends with `deg p₀ = k + 1` or `deg q = k + 1` (then
`X₀ - p₀ - q = X₁`, and `X₀` may have a `K₂` component), and the two-leaf case with `u ∼ w`.

**Exceptional components.** `B₀ ≤ cb [a-k+1, b-k+1]` (class bound of `X₀`: `c*` if `p₀` or `q`
drops to degree `≤ 2`), `B₁ ≤ cb (N₀ ++ N_q)`, and for the leaf steps the grandchild bounds `≤ cb`
of the affected degrees: no component of a child is exceptional.
-/

open Finset

namespace ABW

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The hypotheses of identity (I5) for `k` parallel even threads between `p₀` and `q`
(those of `parallel_even_rule`). -/
structure ParallelEvenIn (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (r : ℕ → ℕ → ι)
    (c : ℕ → ℕ → κ) (m : ℕ → ℕ) (p₀ : κ) (q : ι) (k : ℕ) : Prop where
  thread : ∀ i < k, EvenThreadIn A R C (r i) (c i) (m i)
  hp : ∀ i < k, c i 0 = p₀
  hq : ∀ i < k, r i (m i) = q
  hdr : ∀ i < k, ∀ j < k, i ≠ j → ∀ a < m i, ∀ b < m j, r i a ≠ r j b
  hdc : ∀ i < k, ∀ j < k, i ≠ j → ∀ a, 1 ≤ a → a ≤ m i → ∀ b, 1 ≤ b → b ≤ m j → c i a ≠ c j b

section P6

variable {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {tr : ℕ → ℕ → ι} {tc : ℕ → ℕ → κ}
  {m : ℕ → ℕ} {p₀ : κ} {q : ι} {k : ℕ}

omit [DecidableEq κ] in
theorem mem_threadRows {x : ι} : x ∈ threadRows tr m k ↔ ∃ i < k, ∃ a < m i, tr i a = x := by
  simp [threadRows]

omit [DecidableEq ι] in
theorem mem_threadCols {y : κ} :
    y ∈ threadCols tc m k ↔ ∃ i < k, ∃ a, 1 ≤ a ∧ a ≤ m i ∧ tc i a = y := by
  simp only [threadCols, mem_biUnion, mem_range, mem_image, mem_Ico]
  constructor
  · rintro ⟨i, hi, a, ⟨h1, h2⟩, e⟩; exact ⟨i, hi, a, h1, by omega, e⟩
  · rintro ⟨i, hi, a, h1, h2, e⟩; exact ⟨i, hi, a, ⟨h1, by omega⟩, e⟩


/-- The other neighbours of `p₀` in `X₀` (besides `q`), with their degrees in `H` (they lose `p₀` in
`X₁`). -/
noncomputable def p6Np (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (tr : ℕ → ℕ → ι)
    (m : ℕ → ℕ) (k : ℕ) (p₀ : κ) (q : ι) : List ℕ :=
  degList (((R \ threadRows tr m k).erase q).filter (fun i => A i p₀ ≠ 0)) (rdeg A C)

/-- The other neighbours of `q` in `X₀` (besides `p₀`), with their degrees in `H`. -/
noncomputable def p6Nq (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (tc : ℕ → ℕ → κ)
    (m : ℕ → ℕ) (k : ℕ) (p₀ : κ) (q : ι) : List ℕ :=
  degList (((C \ threadCols tc m k).erase p₀).filter (fun j => A q j ≠ 0)) (cdeg A R)

theorem cb_append_comm (l₁ l₂ : List ℕ) : cb (l₁ ++ l₂) = cb (l₂ ++ l₁) := by
  unfold cb; rw [List.any_append, List.any_append, Bool.or_comm]

theorem p6X0_comm (k t a b : ℕ) : p6X0 k t a b = p6X0 k t b a := by
  unfold p6X0
  rw [show [a - k + 1, b - k + 1] = [a - k + 1] ++ [b - k + 1] from rfl, cb_append_comm]
  simp only [List.singleton_append]
  ring

theorem p6X1_comm (k t a b : ℕ) (N₀ Nq : List ℕ) : p6X1 k t a b N₀ Nq = p6X1 k t b a Nq N₀ := by
  unfold p6X1
  rw [cb_append_comm, List.map_append, List.map_append, List.prod_append, List.prod_append]
  ring

theorem degList_singleton {α : Type*} (a : α) (f : α → ℕ) : degList {a} f = [f a] := by
  simp [degList]

theorem bound_mul_le {B β P ρ : ℝ} (hP : 0 ≤ P) (hρ : 0 ≤ ρ) (hB : B ≤ β) :
    B * (P * ρ) ≤ ρ * β * P := by
  calc B * (P * ρ) = (P * ρ) * B := by ring
    _ ≤ (P * ρ) * β := mul_le_mul_of_nonneg_left hB (mul_nonneg hP hρ)
    _ = ρ * β * P := by ring


/-! #### Adjacent ends: padding to the non-adjacent rows -/

/-- `(μ⁻²θ⁻²)^k ≤ θ₀²` for `k ≥ 2` (`(μ⁻²θ⁻²)² ≤ 0.6726 ≤ 0.8001 ≤ θ₀²`). -/
theorem q_pow_le_θ₀_sq {k : ℕ} (hk : 2 ≤ k) : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k ≤ θ₀ ^ 2 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  refine (q_pow_le hk).trans ?_
  calc (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 = 1 / (μ ^ 4 * θ ^ 4) := by field_simp; ring
    _ ≤ 1 / ((1.2548346928 : ℝ) ^ 4 * θ ^ 4) := by gcongr; exact μ_ge
    _ ≤ (0.8945098942 : ℝ) ^ 2 := by norm_num [θ]
    _ ≤ θ₀ ^ 2 := by gcongr; exact θ₀_ge

/-- `X₀`-term with `k` fewer interior pairs: `p6X0 k t a b ≤ p6X0 k (t - k) a b`. -/
theorem p6X0_le_sub (k t a b : ℕ) : p6X0 k t a b ≤ p6X0 k (t - k) a b := by
  rw [p6X0_eq, p6X0_eq]
  exact q_pow_mul_le (Nat.sub_le t k) (mul_nonneg (mul_nonneg
    (div_nonneg (ψ_pos _).le (ψ_pos _).le) (div_nonneg (ψ_pos _).le (ψ_pos _).le))
    (cb_pos _).le)

/-- Padding: with `t ≥ k ≥ 2`, the `X₁`-term with lists shorter by one (adjacent ends) is at most
the `X₁`-term with `k` fewer interior pairs and a neighbour of degree 4 added on each side. -/
theorem p6X1_le_pad (k t a b : ℕ) (hk : 2 ≤ k) (ht : k ≤ t) (N₀ Nq : List ℕ) :
    p6X1 k t a b N₀ Nq ≤ p6X1 k (t - k) a b (N₀ ++ [4]) (Nq ++ [4]) := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have hcb : cb (N₀ ++ [4] ++ (Nq ++ [4])) = cb (N₀ ++ Nq) := by
    unfold cb; simp [List.any_append]
  have hpr : ((N₀ ++ [4] ++ (Nq ++ [4])).map r).prod = ((N₀ ++ Nq).map r).prod * θ₀ ^ 2 := by
    simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, r_of_gt (by norm_num : 3 < 4)]
    ring
  have hq : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t = (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ (t - k) * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel ht]
  unfold p6X1
  rw [hcb, hpr, hq]
  have h0 : 0 ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ (t - k) * μ⁻¹ ^ 2 / (ψ a * ψ b) *
      ((N₀ ++ Nq).map r).prod * cb (N₀ ++ Nq) :=
    mul_nonneg (mul_nonneg (div_nonneg (by positivity) (mul_pos (ψ_pos _) (ψ_pos _)).le)
      (prod_r_nonneg _)) (cb_pos _).le
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
  calc (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ (t - k) * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k * μ⁻¹ ^ 2 / (ψ a * ψ b) *
        ((N₀ ++ Nq).map r).prod * cb (N₀ ++ Nq)
      = ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ (t - k) * μ⁻¹ ^ 2 / (ψ a * ψ b) * ((N₀ ++ Nq).map r).prod *
          cb (N₀ ++ Nq)) * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k := by ring
    _ ≤ ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ (t - k) * μ⁻¹ ^ 2 / (ψ a * ψ b) * ((N₀ ++ Nq).map r).prod *
          cb (N₀ ++ Nq)) * θ₀ ^ 2 := mul_le_mul_of_nonneg_left (q_pow_le_θ₀_sq hk) h0
    _ = _ := by ring

theorem min_mul_le_min {B B' P x y : ℝ} (hP : 0 < P) (h₁ : B * P ≤ x) (h₂ : B' * P ≤ y) :
    min B B' * P ≤ min x y :=
  le_min ((mul_le_mul_of_nonneg_right (min_le_left _ _) hP.le).trans h₁)
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) hP.le).trans h₂)

/-- A forced edge transfers an induction bound: if `pm(H) = pm(H')`, then `H` has the bound
`B Ψ(H')/Ψ(H)`. -/
theorem IHBound.of_eq {A : ι → κ → ℕ} {R R' : Finset ι} {C C' : Finset κ} {B : ℝ}
    (hpm : permSub A R C = permSub A R' C') (h : IHBound A R' C' B) :
    IHBound A R C (B * Psi A R' C' / Psi A R C) := by
  unfold IHBound at h ⊢
  rw [hpm, div_mul_cancel₀ _ (Psi_pos A R C).ne']
  exact h

omit [DecidableEq ι] in
theorem rdeg_erase_of_zero (A : ι → κ → ℕ) {C : Finset κ} {x : ι} {y : κ} (h : A x y = 0) :
    rdeg A (C.erase y) x = rdeg A C x := by
  unfold rdeg; rw [filter_erase, erase_eq_of_not_mem (by simp [h])]

omit [DecidableEq κ] in
theorem cdeg_erase_of_zero (A : ι → κ → ℕ) {R : Finset ι} {x : ι} {y : κ} (h : A x y = 0) :
    cdeg A (R.erase x) y = cdeg A R y := by
  unfold cdeg; rw [filter_erase, erase_eq_of_not_mem (by simp [h])]

namespace ParallelEvenIn

variable (h : ParallelEvenIn A R C tr tc m p₀ q k)
include h

omit [DecidableEq κ] in
theorem rows_sub : threadRows tr m k ⊆ R := by
  intro x hx
  obtain ⟨i, hi, a, ha, rfl⟩ := mem_threadRows.mp hx
  exact (h.thread i hi).mem_r a ha.le

omit [DecidableEq ι] in
theorem cols_sub : threadCols tc m k ⊆ C := by
  intro y hy
  obtain ⟨i, hi, a, _, ha, rfl⟩ := mem_threadCols.mp hy
  exact (h.thread i hi).mem_c a ha

omit [DecidableEq ι] [DecidableEq κ] in
theorem q_mem (hk : 1 ≤ k) : q ∈ R := by
  rw [← h.hq 0 (by omega)]; exact (h.thread 0 (by omega)).mem_r _ le_rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem p_mem (hk : 1 ≤ k) : p₀ ∈ C := by
  rw [← h.hp 0 (by omega)]; exact (h.thread 0 (by omega)).mem_c 0 (by omega)

omit [DecidableEq κ] in
theorem q_not_mem : q ∉ threadRows tr m k := by
  intro hx
  obtain ⟨i, hi, a, ha, e⟩ := mem_threadRows.mp hx
  rw [← h.hq i hi] at e
  have := (h.thread i hi).inj_r a ha.le (m i) le_rfl e
  omega

omit [DecidableEq ι] in
theorem p_not_mem : p₀ ∉ threadCols tc m k := by
  intro hy
  obtain ⟨i, hi, a, h1, ha, e⟩ := mem_threadCols.mp hy
  rw [← h.hp i hi] at e
  have := (h.thread i hi).inj_c a ha 0 (by omega) e
  omega

omit [DecidableEq κ] in
theorem card_rows : (threadRows tr m k).card = ∑ i ∈ range k, m i := by
  unfold threadRows
  rw [card_biUnion]
  · refine sum_congr rfl fun i hi => ?_
    rw [card_image_of_injOn, card_range]
    intro a ha b hb e
    exact (h.thread i (mem_range.mp hi)).inj_r a (le_of_lt (mem_range.mp ha))
      b (le_of_lt (mem_range.mp hb)) e
  · intro i hi j hj hij
    simp only [Function.onFun]
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, e⟩ := mem_image.mp hx'
    exact h.hdr i (mem_range.mp hi) j (mem_range.mp hj) hij a (mem_range.mp ha) b
      (mem_range.mp hb) e.symm

omit [DecidableEq ι] in
theorem card_cols : (threadCols tc m k).card = ∑ i ∈ range k, m i := by
  unfold threadCols
  rw [card_biUnion]
  · refine sum_congr rfl fun i hi => ?_
    rw [card_image_of_injOn, Nat.card_Ico, Nat.add_sub_cancel]
    intro a ha b hb e
    have ha' := mem_Ico.mp ha; have hb' := mem_Ico.mp hb
    exact (h.thread i (mem_range.mp hi)).inj_c a (by omega) b (by omega) e
  · intro i hi j hj hij
    simp only [Function.onFun]
    rw [disjoint_left]
    intro y hy hy'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    obtain ⟨b, hb, e⟩ := mem_image.mp hy'
    have ha' := mem_Ico.mp ha; have hb' := mem_Ico.mp hb
    exact h.hdc i (mem_range.mp hi) j (mem_range.mp hj) hij a ha'.1 (by omega) b hb'.1
      (by omega) e.symm

omit [DecidableEq ι] [DecidableEq κ] in
/-- `t = Σ m i ≥ k`: every thread has at least two interior vertices. -/
theorem k_le_t : k ≤ ∑ i ∈ range k, m i := by
  calc k = ∑ _i ∈ range k, 1 := by simp
    _ ≤ ∑ i ∈ range k, m i := sum_le_sum fun i hi => (h.thread i (mem_range.mp hi)).one_le

theorem prod_rows : ∏ x ∈ threadRows tr m k, ψ (rdeg A C x) = θ ^ (∑ i ∈ range k, m i) := by
  rw [prod_congr rfl (g := fun _ => θ) (fun x hx => by
      obtain ⟨i, hi, a, ha, rfl⟩ := mem_threadRows.mp hx
      rw [(h.thread i hi).rdeg_r ha, ψ_two]), prod_const, h.card_rows]

theorem prod_cols : ∏ y ∈ threadCols tc m k, ψ (cdeg A R y) = θ ^ (∑ i ∈ range k, m i) := by
  rw [prod_congr rfl (g := fun _ => θ) (fun y hy => by
      obtain ⟨i, hi, a, h1, ha, rfl⟩ := mem_threadCols.mp hy
      rw [(h.thread i hi).cdeg_c h1 ha, ψ_two]), prod_const, h.card_cols]

/-- A row outside the interiors other than `q` has no neighbour among the interior columns. -/
theorem row_no_nbr {x : ι} (hx : x ∈ R) (hxI : x ∉ threadRows tr m k) (hxq : x ≠ q) :
    ∀ y ∈ threadCols tc m k, A x y = 0 := by
  intro y hy
  obtain ⟨i, hi, a, h1, ha, rfl⟩ := mem_threadCols.mp hy
  by_contra hA
  rcases (h.thread i hi).col a h1 ha x hx hA with e | e
  · exact hxI (mem_threadRows.mpr ⟨i, hi, a - 1, by omega, e.symm⟩)
  · rcases Nat.lt_or_ge a (m i) with h' | h'
    · exact hxI (mem_threadRows.mpr ⟨i, hi, a, h', e.symm⟩)
    · exact hxq (by rw [e, show a = m i by omega]; exact h.hq i hi)

/-- A column outside the interiors other than `p₀` has no neighbour among the interior rows. -/
theorem col_no_nbr {y : κ} (hy : y ∈ C) (hyI : y ∉ threadCols tc m k) (hyp : y ≠ p₀) :
    ∀ x ∈ threadRows tr m k, A x y = 0 := by
  intro x hx
  obtain ⟨i, hi, a, ha, rfl⟩ := mem_threadRows.mp hx
  by_contra hA
  rcases (h.thread i hi).row a ha y hy hA with e | e
  · rcases Nat.eq_zero_or_pos a with h0 | h0
    · exact hyp (by rw [e, h0]; exact h.hp i hi)
    · exact hyI (mem_threadCols.mpr ⟨i, hi, a, h0, ha.le, e.symm⟩)
  · exact hyI (mem_threadCols.mpr ⟨i, hi, a + 1, by omega, by omega, e.symm⟩)

omit [DecidableEq ι] in
/-- `q` has exactly `k` neighbours among the interior columns (one per thread). -/
theorem card_q_nbr : ((threadCols tc m k).filter (fun y => A q y ≠ 0)).card = k := by
  have e : (threadCols tc m k).filter (fun y => A q y ≠ 0) =
      (range k).image (fun i => tc i (m i)) := by
    ext y
    simp only [mem_filter, mem_image, mem_range]
    constructor
    · rintro ⟨hy, hA⟩
      obtain ⟨i, hi, a, h1, ha, rfl⟩ := mem_threadCols.mp hy
      refine ⟨i, hi, ?_⟩
      have hqR : q ∈ R := by rw [← h.hq i hi]; exact (h.thread i hi).mem_r _ le_rfl
      rcases (h.thread i hi).col a h1 ha q hqR hA with e | e
      · rw [← h.hq i hi] at e
        have := (h.thread i hi).inj_r (m i) le_rfl (a - 1) (by omega) e
        omega
      · rw [← h.hq i hi] at e
        have := (h.thread i hi).inj_r (m i) le_rfl a ha e
        rw [this]
    · rintro ⟨i, hi, rfl⟩
      refine ⟨mem_threadCols.mpr ⟨i, hi, m i, (h.thread i hi).one_le, le_rfl, rfl⟩, ?_⟩
      rw [← h.hq i hi, (h.thread i hi).e1 (m i) le_rfl]; norm_num
  rw [e, card_image_of_injOn, card_range]
  intro i hi j hj hij
  by_contra hne
  exact h.hdc i (mem_range.mp hi) j (mem_range.mp hj) hne (m i) (h.thread i (mem_range.mp hi)).one_le
    le_rfl (m j) (h.thread j (mem_range.mp hj)).one_le le_rfl hij

omit [DecidableEq κ] in
/-- `p₀` has exactly `k` neighbours among the interior rows (one per thread). -/
theorem card_p_nbr : ((threadRows tr m k).filter (fun x => A x p₀ ≠ 0)).card = k := by
  have e : (threadRows tr m k).filter (fun x => A x p₀ ≠ 0) = (range k).image (fun i => tr i 0) := by
    ext x
    simp only [mem_filter, mem_image, mem_range]
    constructor
    · rintro ⟨hx, hA⟩
      obtain ⟨i, hi, a, ha, rfl⟩ := mem_threadRows.mp hx
      refine ⟨i, hi, ?_⟩
      have hpC : p₀ ∈ C := by rw [← h.hp i hi]; exact (h.thread i hi).mem_c 0 (by omega)
      rcases (h.thread i hi).row a ha p₀ hpC hA with e | e
      · rw [← h.hp i hi] at e
        have := (h.thread i hi).inj_c 0 (by omega) a ha.le e
        rw [this]
      · rw [← h.hp i hi] at e
        have := (h.thread i hi).inj_c 0 (by omega) (a + 1) (by omega) e
        omega
    · rintro ⟨i, hi, rfl⟩
      refine ⟨mem_threadRows.mpr ⟨i, hi, 0, (h.thread i hi).one_le, rfl⟩, ?_⟩
      rw [← h.hp i hi, (h.thread i hi).e1 0 (by omega)]; norm_num
  rw [e, card_image_of_injOn, card_range]
  intro i hi j hj hij
  by_contra hne
  exact h.hdr i (mem_range.mp hi) j (mem_range.mp hj) hne 0 (h.thread i (mem_range.mp hi)).one_le
    0 (h.thread j (mem_range.mp hj)).one_le hij


/-! #### Degrees in `X₀ = H - interiors` -/

theorem rdeg_X0 {x : ι} (hx : x ∈ R) (hxI : x ∉ threadRows tr m k) (hxq : x ≠ q) :
    rdeg A (C \ threadCols tc m k) x = rdeg A C x := by
  have e := rdeg_sub A (sdiff_subset : C \ threadCols tc m k ⊆ C) x
  rw [sdiff_sdiff_eq_self h.cols_sub] at e
  have h0 : ((threadCols tc m k).filter (fun j => A x j ≠ 0)).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro j hj hA; exact hA (h.row_no_nbr hx hxI hxq j hj)
  omega

theorem cdeg_X0 {y : κ} (hy : y ∈ C) (hyI : y ∉ threadCols tc m k) (hyp : y ≠ p₀) :
    cdeg A (R \ threadRows tr m k) y = cdeg A R y := by
  have e := rdeg_sub (fun j i => A i j) (sdiff_subset : R \ threadRows tr m k ⊆ R) y
  rw [sdiff_sdiff_eq_self h.rows_sub] at e
  have h0 : ((threadRows tr m k).filter (fun i => A i y ≠ 0)).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro i hi hA; exact hA (h.col_no_nbr hy hyI hyp i hi)
  change cdeg A R y = cdeg A (R \ threadRows tr m k) y + _ at e
  omega

omit [DecidableEq ι] in
theorem rdeg_X0_q : rdeg A (C \ threadCols tc m k) q = rdeg A C q - k := by
  have e := rdeg_sub A (sdiff_subset : C \ threadCols tc m k ⊆ C) q
  rw [sdiff_sdiff_eq_self h.cols_sub, h.card_q_nbr] at e
  omega

omit [DecidableEq κ] in
theorem cdeg_X0_p : cdeg A (R \ threadRows tr m k) p₀ = cdeg A R p₀ - k := by
  have e := rdeg_sub (fun j i => A i j) (sdiff_subset : R \ threadRows tr m k ⊆ R) p₀
  rw [sdiff_sdiff_eq_self h.rows_sub] at e
  change cdeg A R p₀ = cdeg A (R \ threadRows tr m k) p₀ + _ at e
  rw [h.card_p_nbr] at e
  omega

omit [DecidableEq κ] in
theorem k_le_a : k ≤ cdeg A R p₀ := by
  have e := rdeg_sub (fun j i => A i j) (sdiff_subset : R \ threadRows tr m k ⊆ R) p₀
  rw [sdiff_sdiff_eq_self h.rows_sub] at e
  change cdeg A R p₀ = cdeg A (R \ threadRows tr m k) p₀ + _ at e
  rw [h.card_p_nbr] at e
  omega

omit [DecidableEq ι] in
theorem k_le_b : k ≤ rdeg A C q := by
  have e := rdeg_sub A (sdiff_subset : C \ threadCols tc m k ⊆ C) q
  rw [sdiff_sdiff_eq_self h.cols_sub, h.card_q_nbr] at e
  omega

/-! #### The potentials of the children -/

/-- **`Ψ(X₀)`.** The `2t` interior vertices (degree 2) are deleted; `p₀` and `q` lose exactly `k`
edges each; no other survivor loses an edge. -/
theorem Psi_X0 (hk : 1 ≤ k) :
    Psi A (R \ threadRows tr m k) (C \ threadCols tc m k) =
      Psi A R C * ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ (∑ i ∈ range k, m i) *
        (ψ (cdeg A R p₀ - k) / ψ (cdeg A R p₀)) * (ψ (rdeg A C q - k) / ψ (rdeg A C q))) := by
  have hqX : q ∈ R \ threadRows tr m k := mem_sdiff.mpr ⟨h.q_mem hk, h.q_not_mem⟩
  have hpY : p₀ ∈ C \ threadCols tc m k := mem_sdiff.mpr ⟨h.p_mem hk, h.p_not_mem⟩
  have hR : ∏ i ∈ R \ threadRows tr m k, ψ (rdeg A (C \ threadCols tc m k) i) / ψ (rdeg A C i) =
      ψ (rdeg A C q - k) / ψ (rdeg A C q) := by
    rw [← mul_prod_erase _ _ hqX, h.rdeg_X0_q, prod_eq_one (fun i hi => ?_), mul_one]
    obtain ⟨hi1, hi2⟩ := mem_erase.mp hi
    obtain ⟨hiR, hiX⟩ := mem_sdiff.mp hi2
    rw [h.rdeg_X0 hiR hiX hi1, div_self (ψ_pos _).ne']
  have hC : ∏ j ∈ C \ threadCols tc m k, ψ (cdeg A (R \ threadRows tr m k) j) / ψ (cdeg A R j) =
      ψ (cdeg A R p₀ - k) / ψ (cdeg A R p₀) := by
    rw [← mul_prod_erase _ _ hpY, h.cdeg_X0_p, prod_eq_one (fun j hj => ?_), mul_one]
    obtain ⟨hj1, hj2⟩ := mem_erase.mp hj
    obtain ⟨hjC, hjY⟩ := mem_sdiff.mp hj2
    rw [h.cdeg_X0 hjC hjY hj1, div_self (ψ_pos _).ne']
  rw [Psi_delete_gen A h.rows_sub h.cols_sub, h.card_rows, h.card_cols, h.prod_rows, h.prod_cols,
    hR, hC]
  have hμ := μ_pos; have hθ := θ_pos
  congr 1
  rw [inv_pow, inv_pow, ← mul_pow, ← inv_pow, pow_add, ← mul_pow]
  field_simp
  ring

/-- **`Ψ(X₁)`, `X₁ = X₀ - p₀ - q`.** Relative to `H`: the interiors, `p₀` and `q` are deleted, and
the other neighbours of `p₀` and `q` lose one edge each. -/
theorem Psi_X1 (hk : 1 ≤ k) :
    Psi A ((R \ threadRows tr m k).erase q) ((C \ threadCols tc m k).erase p₀) =
      Psi A R C * ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ (∑ i ∈ range k, m i) * μ⁻¹ ^ 2 /
        (ψ (cdeg A R p₀) * ψ (rdeg A C q)) *
        ((∏ i ∈ ((R \ threadRows tr m k).erase q).filter (fun i => A i p₀ ≠ 0), r (rdeg A C i)) *
          ∏ j ∈ ((C \ threadCols tc m k).erase p₀).filter (fun j => A q j ≠ 0),
            r (cdeg A R j))) := by
  have hqX : q ∈ R \ threadRows tr m k := mem_sdiff.mpr ⟨h.q_mem hk, h.q_not_mem⟩
  have hpY : p₀ ∈ C \ threadCols tc m k := mem_sdiff.mpr ⟨h.p_mem hk, h.p_not_mem⟩
  have e1 : ∏ j ∈ ((C \ threadCols tc m k).erase p₀).filter (fun j => A q j ≠ 0),
      r (cdeg A (R \ threadRows tr m k) j) =
      ∏ j ∈ ((C \ threadCols tc m k).erase p₀).filter (fun j => A q j ≠ 0), r (cdeg A R j) := by
    refine prod_congr rfl fun j hj => ?_
    obtain ⟨hj1, hj2⟩ := mem_erase.mp (mem_filter.mp hj).1
    obtain ⟨hjC, hjY⟩ := mem_sdiff.mp hj2
    rw [h.cdeg_X0 hjC hjY hj1]
  have e2 : ∏ i ∈ ((R \ threadRows tr m k).erase q).filter (fun i => A i p₀ ≠ 0),
      r (rdeg A (C \ threadCols tc m k) i) =
      ∏ i ∈ ((R \ threadRows tr m k).erase q).filter (fun i => A i p₀ ≠ 0), r (rdeg A C i) := by
    refine prod_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := mem_erase.mp (mem_filter.mp hi).1
    obtain ⟨hiR, hiX⟩ := mem_sdiff.mp hi2
    rw [h.rdeg_X0 hiR hiX hi1]
  rw [Psi_erase_two A hqX hpY, h.Psi_X0 hk, h.rdeg_X0_q, h.cdeg_X0_p, e1, e2]
  have hμ := μ_pos; have hθ := θ_pos
  have := ψ_pos (cdeg A R p₀ - k); have := ψ_pos (rdeg A C q - k)
  have := ψ_pos (cdeg A R p₀); have := ψ_pos (rdeg A C q)
  field_simp
  ring

/-! #### The rule lemmas -/

omit [DecidableEq κ] in
theorem length_p6Np (hpq : A q p₀ = 0) :
    (p6Np A R C tr m k p₀ q).length = cdeg A R p₀ - k := by
  have hq : q ∉ (R \ threadRows tr m k).filter (fun i => A i p₀ ≠ 0) := by simp [hpq]
  rw [p6Np, length_degList, filter_erase, erase_eq_of_not_mem hq]
  have := card_filter_sdiff (fun i => A i p₀ ≠ 0) h.rows_sub
  rw [h.card_p_nbr] at this
  unfold cdeg; omega

omit [DecidableEq ι] in
theorem length_p6Nq (hpq : A q p₀ = 0) :
    (p6Nq A R C tc m k p₀ q).length = rdeg A C q - k := by
  have hp : p₀ ∉ (C \ threadCols tc m k).filter (fun j => A q j ≠ 0) := by simp [hpq]
  rw [p6Nq, length_degList, filter_erase, erase_eq_of_not_mem hp]
  have := card_filter_sdiff (fun j => A q j ≠ 0) h.cols_sub
  rw [h.card_q_nbr] at this
  unfold rdeg; omega

/-- **P6, general form.** If `X₀` has an induction bound `B₀` with `B₀ Ψ(X₀) ≤ x₀ Ψ(H)` (for
instance the class bound, `x₀ = p6X0`, or the minimum with a leaf step), `X₁` has a bound
`B₁ ≤ cb (N₀ ++ N_q)` and `x₀ + p6X1 ≤ b`, then `pm(H) ≤ b Ψ(H)`. -/
theorem rule_gen (hk : 1 ≤ k) {B₀ B₁ x₀ b : ℝ}
    (hIH₀ : IHBound A (R \ threadRows tr m k) (C \ threadCols tc m k) B₀)
    (hIH₁ : IHBound A ((R \ threadRows tr m k).erase q) ((C \ threadCols tc m k).erase p₀) B₁)
    (hB₀ : B₀ * Psi A (R \ threadRows tr m k) (C \ threadCols tc m k) ≤ x₀ * Psi A R C)
    (hB₁ : B₁ ≤ cb (p6Np A R C tr m k p₀ q ++ p6Nq A R C tc m k p₀ q))
    (hfac : x₀ + p6X1 k (∑ i ∈ range k, m i) (cdeg A R p₀) (rdeg A C q)
      (p6Np A R C tr m k p₀ q) (p6Nq A R C tc m k p₀ q) ≤ b) :
    IHBound A R C b := by
  refine parallel_even_rule A tr tc m p₀ q R C k h.thread h.hp h.hq h.hdr h.hdc hIH₀ hIH₁ ?_
  rw [h.Psi_X1 hk]
  have hμ := μ_pos; have hθ := θ_pos
  have hP := Psi_pos A R C
  set P := Psi A R C
  set ρ₁ := (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ (∑ i ∈ range k, m i) * μ⁻¹ ^ 2 /
        (ψ (cdeg A R p₀) * ψ (rdeg A C q)) *
        ((∏ i ∈ ((R \ threadRows tr m k).erase q).filter (fun i => A i p₀ ≠ 0), r (rdeg A C i)) *
          ∏ j ∈ ((C \ threadCols tc m k).erase p₀).filter (fun j => A q j ≠ 0),
            r (cdeg A R j)) with hρ₁
  have hρ₁0 : 0 ≤ ρ₁ := mul_nonneg (div_nonneg (by positivity)
    (mul_pos (ψ_pos _) (ψ_pos _)).le) (mul_nonneg (prod_r_nonneg' _ _) (prod_r_nonneg' _ _))
  have e1 : p6X1 k (∑ i ∈ range k, m i) (cdeg A R p₀) (rdeg A C q)
      (p6Np A R C tr m k p₀ q) (p6Nq A R C tc m k p₀ q) =
      k * (ρ₁ * cb (p6Np A R C tr m k p₀ q ++ p6Nq A R C tc m k p₀ q)) := by
    rw [p6X1, List.map_append, List.prod_append, p6Np, p6Nq, prod_degList, prod_degList, hρ₁]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  calc 1 * B₀ * Psi A (R \ threadRows tr m k) (C \ threadCols tc m k) + k * B₁ * (P * ρ₁)
      = B₀ * Psi A (R \ threadRows tr m k) (C \ threadCols tc m k) + P * (k * (ρ₁ * B₁)) := by
        ring
    _ ≤ x₀ * P + P * (k * (ρ₁ * cb (p6Np A R C tr m k p₀ q ++ p6Nq A R C tc m k p₀ q))) :=
        add_le_add hB₀ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hB₁ hρ₁0) hk0) hP.le)
    _ = P * (x₀ + p6X1 k (∑ i ∈ range k, m i) (cdeg A R p₀) (rdeg A C q)
          (p6Np A R C tr m k p₀ q) (p6Nq A R C tc m k p₀ q)) := by rw [e1]; ring
    _ ≤ P * b := mul_le_mul_of_nonneg_left hfac hP.le
    _ = b * P := mul_comm _ _

/-- The class bound of `X₀` gives `B₀ Ψ(X₀) ≤ p6X0 · Ψ(H)`. -/
theorem X0_le (hk : 1 ≤ k) {B₀ : ℝ} (hB₀ : B₀ ≤ cb [cdeg A R p₀ - k + 1, rdeg A C q - k + 1]) :
    B₀ * Psi A (R \ threadRows tr m k) (C \ threadCols tc m k) ≤
      p6X0 k (∑ i ∈ range k, m i) (cdeg A R p₀) (rdeg A C q) * Psi A R C := by
  rw [h.Psi_X0 hk]
  have hμ := μ_pos; have hθ := θ_pos
  have hP := Psi_pos A R C
  have hρ : 0 ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ (∑ i ∈ range k, m i) *
      (ψ (cdeg A R p₀ - k) / ψ (cdeg A R p₀)) * (ψ (rdeg A C q - k) / ψ (rdeg A C q)) :=
    mul_nonneg (mul_nonneg (by positivity) (div_nonneg (ψ_pos _).le (ψ_pos _).le))
      (div_nonneg (ψ_pos _).le (ψ_pos _).le)
  calc B₀ * (Psi A R C * ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ (∑ i ∈ range k, m i) *
        (ψ (cdeg A R p₀ - k) / ψ (cdeg A R p₀)) * (ψ (rdeg A C q - k) / ψ (rdeg A C q))))
      = (Psi A R C * ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ (∑ i ∈ range k, m i) *
        (ψ (cdeg A R p₀ - k) / ψ (cdeg A R p₀)) * (ψ (rdeg A C q - k) / ψ (rdeg A C q)))) * B₀ :=
        mul_comm _ _
    _ ≤ (Psi A R C * ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ (∑ i ∈ range k, m i) *
        (ψ (cdeg A R p₀ - k) / ψ (cdeg A R p₀)) * (ψ (rdeg A C q - k) / ψ (rdeg A C q)))) *
          cb [cdeg A R p₀ - k + 1, rdeg A C q - k + 1] :=
        mul_le_mul_of_nonneg_left hB₀ (mul_nonneg hP.le hρ)
    _ = _ := by unfold p6X0; ring

/-- **P6 with the class bounds of both children**: `pm(H) ≤ b Ψ(H)` when `p6X0 + p6X1 ≤ b`. -/
theorem rule_num (hk : 1 ≤ k) {B₀ B₁ b : ℝ}
    (hIH₀ : IHBound A (R \ threadRows tr m k) (C \ threadCols tc m k) B₀)
    (hIH₁ : IHBound A ((R \ threadRows tr m k).erase q) ((C \ threadCols tc m k).erase p₀) B₁)
    (hB₀ : B₀ ≤ cb [cdeg A R p₀ - k + 1, rdeg A C q - k + 1])
    (hB₁ : B₁ ≤ cb (p6Np A R C tr m k p₀ q ++ p6Nq A R C tc m k p₀ q))
    (hfac : p6X0 k (∑ i ∈ range k, m i) (cdeg A R p₀) (rdeg A C q) +
      p6X1 k (∑ i ∈ range k, m i) (cdeg A R p₀) (rdeg A C q) (p6Np A R C tr m k p₀ q)
        (p6Nq A R C tc m k p₀ q) ≤ b) :
    IHBound A R C b :=
  h.rule_gen hk hIH₀ hIH₁ (h.X0_le hk hB₀) hB₁ hfac

/-- **P6, `k ∈ {2, 3}` threads, no leaf end (Table 2, `p6_noLeaf`): `pm(H) ≤ 0.98464 c* Ψ(H)`.**
Ends not adjacent, `deg p₀, deg q ≥ k + 2`; children without exceptional components. -/
theorem rule_noLeaf (hk : k = 2 ∨ k = 3) (hpq : A q p₀ = 0) (ha : k + 2 ≤ cdeg A R p₀)
    (hb : k + 2 ≤ rdeg A C q) {B₀ B₁ : ℝ}
    (hIH₀ : IHBound A (R \ threadRows tr m k) (C \ threadCols tc m k) B₀)
    (hIH₁ : IHBound A ((R \ threadRows tr m k).erase q) ((C \ threadCols tc m k).erase p₀) B₁)
    (hB₀ : B₀ ≤ cb [cdeg A R p₀ - k + 1, rdeg A C q - k + 1])
    (hB₁ : B₁ ≤ cb (p6Np A R C tr m k p₀ q ++ p6Nq A R C tc m k p₀ q)) :
    IHBound A R C (0.98464 * cStar) := by
  refine h.rule_num (by omega) hIH₀ hIH₁ hB₀ hB₁ ?_
  have key := p6_noLeaf k _ _ _ hk h.k_le_t ha hb _ _ (h.length_p6Np hpq) (h.length_p6Nq hpq)
  unfold p6NoLeaf at key
  rwa [div_le_iff₀ cStar_pos] at key

/-- **P6, any `k ≥ 4` threads (`p6_allk`): `pm(H) ≤ 0.98464 c* Ψ(H)`.** Ends not adjacent, of
degree `≥ k + 1`; children without exceptional components. -/
theorem rule_allk (hk : 4 ≤ k) (hpq : A q p₀ = 0) (ha : k + 1 ≤ cdeg A R p₀)
    (hb : k + 1 ≤ rdeg A C q) {B₀ B₁ : ℝ}
    (hIH₀ : IHBound A (R \ threadRows tr m k) (C \ threadCols tc m k) B₀)
    (hIH₁ : IHBound A ((R \ threadRows tr m k).erase q) ((C \ threadCols tc m k).erase p₀) B₁)
    (hB₀ : B₀ ≤ cb [cdeg A R p₀ - k + 1, rdeg A C q - k + 1])
    (hB₁ : B₁ ≤ cb (p6Np A R C tr m k p₀ q ++ p6Nq A R C tc m k p₀ q)) :
    IHBound A R C (0.98464 * cStar) := by
  refine h.rule_num (by omega) hIH₀ hIH₁ hB₀ hB₁ ?_
  have key := p6_allk k _ _ _ hk h.k_le_t ha hb _ _ (h.length_p6Np hpq) (h.length_p6Nq hpq)
  rwa [div_le_iff₀ cStar_pos] at key

/-! #### Adjacent ends (no leaf of `X₀`) -/

omit [DecidableEq κ] in
theorem length_p6Np_adj (hpq : A q p₀ ≠ 0) (hk : 1 ≤ k) :
    (p6Np A R C tr m k p₀ q).length = cdeg A R p₀ - k - 1 := by
  have hq : q ∈ (R \ threadRows tr m k).filter (fun i => A i p₀ ≠ 0) :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨h.q_mem hk, h.q_not_mem⟩, hpq⟩
  rw [p6Np, length_degList, filter_erase, card_erase_of_mem hq]
  have := card_filter_sdiff (fun i => A i p₀ ≠ 0) h.rows_sub
  rw [h.card_p_nbr] at this
  unfold cdeg; omega

omit [DecidableEq ι] in
theorem length_p6Nq_adj (hpq : A q p₀ ≠ 0) (hk : 1 ≤ k) :
    (p6Nq A R C tc m k p₀ q).length = rdeg A C q - k - 1 := by
  have hp : p₀ ∈ (C \ threadCols tc m k).filter (fun j => A q j ≠ 0) :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨h.p_mem hk, h.p_not_mem⟩, hpq⟩
  rw [p6Nq, length_degList, filter_erase, card_erase_of_mem hp]
  have := card_filter_sdiff (fun j => A q j ≠ 0) h.cols_sub
  rw [h.card_q_nbr] at this
  unfold rdeg; omega

/-- **P6, `k ∈ {2, 3}`, adjacent ends, no leaf end: `pm(H) ≤ 0.98464 c* Ψ(H)`.** With `p₀ ∼ q`
every thread has at least four interior vertices (else a `C₄`), i.e. `t ≥ 2k`; the factor is at most
the `p6_noLeaf` row at `t - k` with a neighbour of degree 4 added on each side (`p6X1_le_pad`). -/
theorem rule_noLeaf_adj (hk : k = 2 ∨ k = 3) (hpq : A q p₀ ≠ 0)
    (ht : 2 * k ≤ ∑ i ∈ range k, m i) (ha : k + 2 ≤ cdeg A R p₀) (hb : k + 2 ≤ rdeg A C q)
    {B₀ B₁ : ℝ}
    (hIH₀ : IHBound A (R \ threadRows tr m k) (C \ threadCols tc m k) B₀)
    (hIH₁ : IHBound A ((R \ threadRows tr m k).erase q) ((C \ threadCols tc m k).erase p₀) B₁)
    (hB₀ : B₀ ≤ cb [cdeg A R p₀ - k + 1, rdeg A C q - k + 1])
    (hB₁ : B₁ ≤ cb (p6Np A R C tr m k p₀ q ++ p6Nq A R C tc m k p₀ q)) :
    IHBound A R C (0.98464 * cStar) := by
  have hk1 : 1 ≤ k := by omega
  refine h.rule_num hk1 hIH₀ hIH₁ hB₀ hB₁ ?_
  have l₀ : (p6Np A R C tr m k p₀ q ++ [4]).length = cdeg A R p₀ - k := by
    rw [List.length_append, h.length_p6Np_adj hpq hk1]; simp; omega
  have lq : (p6Nq A R C tc m k p₀ q ++ [4]).length = rdeg A C q - k := by
    rw [List.length_append, h.length_p6Nq_adj hpq hk1]; simp; omega
  have key := p6_noLeaf k _ _ _ hk (by omega : k ≤ ∑ i ∈ range k, m i - k) ha hb _ _ l₀ lq
  unfold p6NoLeaf at key
  rw [div_le_iff₀ cStar_pos] at key
  exact (add_le_add (p6X0_le_sub _ _ _ _) (p6X1_le_pad _ _ _ _ (by omega) (by omega) _ _)).trans key

/-- **P6, any `k ≥ 4` threads, adjacent ends** (`t ≥ 2k`, ends of degree `≥ k + 1`):
`pm(H) ≤ 0.98464 c* Ψ(H)` (`p6_allk` at `t - k`, padded). -/
theorem rule_allk_adj (hk : 4 ≤ k) (hpq : A q p₀ ≠ 0) (ht : 2 * k ≤ ∑ i ∈ range k, m i)
    (ha : k + 1 ≤ cdeg A R p₀) (hb : k + 1 ≤ rdeg A C q) {B₀ B₁ : ℝ}
    (hIH₀ : IHBound A (R \ threadRows tr m k) (C \ threadCols tc m k) B₀)
    (hIH₁ : IHBound A ((R \ threadRows tr m k).erase q) ((C \ threadCols tc m k).erase p₀) B₁)
    (hB₀ : B₀ ≤ cb [cdeg A R p₀ - k + 1, rdeg A C q - k + 1])
    (hB₁ : B₁ ≤ cb (p6Np A R C tr m k p₀ q ++ p6Nq A R C tc m k p₀ q)) :
    IHBound A R C (0.98464 * cStar) := by
  have hk1 : 1 ≤ k := by omega
  refine h.rule_num hk1 hIH₀ hIH₁ hB₀ hB₁ ?_
  have l₀ : (p6Np A R C tr m k p₀ q ++ [4]).length = cdeg A R p₀ - k := by
    rw [List.length_append, h.length_p6Np_adj hpq hk1]; simp; omega
  have lq : (p6Nq A R C tc m k p₀ q ++ [4]).length = rdeg A C q - k := by
    rw [List.length_append, h.length_p6Nq_adj hpq hk1]; simp; omega
  have key := p6_allk k _ _ _ hk (by omega : k ≤ ∑ i ∈ range k, m i - k) ha hb _ _ l₀ lq
  rw [div_le_iff₀ cStar_pos] at key
  exact (add_le_add (p6X0_le_sub _ _ _ _) (p6X1_le_pad _ _ _ _ (by omega) (by omega) _ _)).trans key

/-! #### Leaf steps inside `X₀` (the two-level P6 certificates) -/


/-- `p₀` is a leaf of `X₀` with neighbour `u`: `pm(X₀) = pm(X₀ - u - p₀)`. -/
theorem pm_leaf_p (hk : 1 ≤ k) {u : ι} (hu : u ∈ R \ threadRows tr m k) (hup : A u p₀ = 1)
    (hleaf : ∀ i ∈ R \ threadRows tr m k, i ≠ u → A i p₀ = 0) :
    permSub A (R \ threadRows tr m k) (C \ threadCols tc m k) =
      permSub A ((R \ threadRows tr m k).erase u) ((C \ threadCols tc m k).erase p₀) := by
  rw [permSub_col_single A hu (mem_sdiff.mpr ⟨h.p_mem hk, h.p_not_mem⟩) hleaf, hup, one_mul]

/-- `q` is a leaf of `X₀` with neighbour `w`: `pm(X₀) = pm(X₀ - q - w)`. -/
theorem pm_leaf_q (hk : 1 ≤ k) {w : κ} (hw : w ∈ C \ threadCols tc m k) (hqw : A q w = 1)
    (hleaf : ∀ j ∈ C \ threadCols tc m k, j ≠ w → A q j = 0) :
    permSub A (R \ threadRows tr m k) (C \ threadCols tc m k) =
      permSub A ((R \ threadRows tr m k).erase q) ((C \ threadCols tc m k).erase w) := by
  rw [permSub_row_single A (mem_sdiff.mpr ⟨h.q_mem hk, h.q_not_mem⟩) hw hleaf, hqw, one_mul]

/-- The leaf-step grandchild at `p₀`: `Ψ(X₀ - u - p₀)`. -/
theorem Psi_leaf_p (hk : 1 ≤ k) (hpq : A q p₀ = 0) {u : ι} (hu : u ∈ R \ threadRows tr m k)
    (hup : A u p₀ ≠ 0) (hleaf : ∀ i ∈ R \ threadRows tr m k, i ≠ u → A i p₀ = 0) :
    Psi A ((R \ threadRows tr m k).erase u) ((C \ threadCols tc m k).erase p₀) =
      Psi A R C * ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ (∑ i ∈ range k, m i) * μ⁻¹ ^ 2 /
        (ψ (cdeg A R p₀) * ψ (rdeg A C u)) * (ψ (rdeg A C q - k) / ψ (rdeg A C q)) *
        ∏ j ∈ ((C \ threadCols tc m k).erase p₀).filter (fun j => A u j ≠ 0), r (cdeg A R j)) := by
  have huq : u ≠ q := fun e => hup (e ▸ hpq)
  have hpY : p₀ ∈ C \ threadCols tc m k := mem_sdiff.mpr ⟨h.p_mem hk, h.p_not_mem⟩
  have e0 : ((R \ threadRows tr m k).erase u).filter (fun i => A i p₀ ≠ 0) = ∅ :=
    filter_eq_empty_iff.mpr fun i hi hA => hA (hleaf i (mem_of_mem_erase hi) (ne_of_mem_erase hi))
  have e1 : ∏ j ∈ ((C \ threadCols tc m k).erase p₀).filter (fun j => A u j ≠ 0),
      r (cdeg A (R \ threadRows tr m k) j) =
      ∏ j ∈ ((C \ threadCols tc m k).erase p₀).filter (fun j => A u j ≠ 0), r (cdeg A R j) := by
    refine prod_congr rfl fun j hj => ?_
    obtain ⟨hj1, hj2⟩ := mem_erase.mp (mem_filter.mp hj).1
    obtain ⟨hjC, hjY⟩ := mem_sdiff.mp hj2
    rw [h.cdeg_X0 hjC hjY hj1]
  rw [Psi_erase_two A hu hpY, h.Psi_X0 hk, e0, prod_empty, mul_one, e1,
    h.rdeg_X0 (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2 huq, h.cdeg_X0_p]
  have hμ := μ_pos; have hθ := θ_pos
  have := ψ_pos (cdeg A R p₀ - k); have := ψ_pos (rdeg A C q - k)
  have := ψ_pos (cdeg A R p₀); have := ψ_pos (rdeg A C q); have := ψ_pos (rdeg A C u)
  field_simp
  ring

/-- The leaf-step grandchild at `q`: `Ψ(X₀ - q - w)`. -/
theorem Psi_leaf_q (hk : 1 ≤ k) (hpq : A q p₀ = 0) {w : κ} (hw : w ∈ C \ threadCols tc m k)
    (hqw : A q w ≠ 0) (hleaf : ∀ j ∈ C \ threadCols tc m k, j ≠ w → A q j = 0) :
    Psi A ((R \ threadRows tr m k).erase q) ((C \ threadCols tc m k).erase w) =
      Psi A R C * ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ (∑ i ∈ range k, m i) * μ⁻¹ ^ 2 /
        (ψ (rdeg A C q) * ψ (cdeg A R w)) * (ψ (cdeg A R p₀ - k) / ψ (cdeg A R p₀)) *
        ∏ i ∈ ((R \ threadRows tr m k).erase q).filter (fun i => A i w ≠ 0), r (rdeg A C i)) := by
  have hwp : w ≠ p₀ := fun e => hqw (e ▸ hpq)
  have hqX : q ∈ R \ threadRows tr m k := mem_sdiff.mpr ⟨h.q_mem hk, h.q_not_mem⟩
  have e0 : ((C \ threadCols tc m k).erase w).filter (fun j => A q j ≠ 0) = ∅ :=
    filter_eq_empty_iff.mpr fun j hj hA => hA (hleaf j (mem_of_mem_erase hj) (ne_of_mem_erase hj))
  have e1 : ∏ i ∈ ((R \ threadRows tr m k).erase q).filter (fun i => A i w ≠ 0),
      r (rdeg A (C \ threadCols tc m k) i) =
      ∏ i ∈ ((R \ threadRows tr m k).erase q).filter (fun i => A i w ≠ 0), r (rdeg A C i) := by
    refine prod_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := mem_erase.mp (mem_filter.mp hi).1
    obtain ⟨hiR, hiX⟩ := mem_sdiff.mp hi2
    rw [h.rdeg_X0 hiR hiX hi1]
  rw [Psi_erase_two A hqX hw, h.Psi_X0 hk, e0, prod_empty, mul_one, e1, h.rdeg_X0_q,
    h.cdeg_X0 (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2 hwp]
  have hμ := μ_pos; have hθ := θ_pos
  have := ψ_pos (cdeg A R p₀ - k); have := ψ_pos (rdeg A C q - k)
  have := ψ_pos (cdeg A R p₀); have := ψ_pos (rdeg A C q); have := ψ_pos (cdeg A R w)
  field_simp
  ring

/-- Both ends are leaves of `X₀` (neighbours `u`, `w`, not adjacent):
`pm(X₀) = pm(X₀ - u - p₀ - q - w)`. -/
theorem pm_leaf_pq (hk : 1 ≤ k) (hpq : A q p₀ = 0) {u : ι} {w : κ}
    (hu : u ∈ R \ threadRows tr m k) (hw : w ∈ C \ threadCols tc m k) (hup : A u p₀ = 1)
    (hqw : A q w = 1) (hleafp : ∀ i ∈ R \ threadRows tr m k, i ≠ u → A i p₀ = 0)
    (hleafq : ∀ j ∈ C \ threadCols tc m k, j ≠ w → A q j = 0) :
    permSub A (R \ threadRows tr m k) (C \ threadCols tc m k) =
      permSub A (((R \ threadRows tr m k).erase u).erase q)
        (((C \ threadCols tc m k).erase p₀).erase w) := by
  have huq : u ≠ q := fun e => by rw [e, hpq] at hup; exact absurd hup (by norm_num)
  have hwp : w ≠ p₀ := fun e => by rw [e, hpq] at hqw; exact absurd hqw (by norm_num)
  have hqX : q ∈ R \ threadRows tr m k := mem_sdiff.mpr ⟨h.q_mem hk, h.q_not_mem⟩
  rw [h.pm_leaf_p hk hu hup hleafp, permSub_row_single A (mem_erase.mpr ⟨huq.symm, hqX⟩)
    (mem_erase.mpr ⟨hwp, hw⟩) (fun j hj hne => hleafq j (mem_of_mem_erase hj) hne), hqw, one_mul]

/-- The two-leaf grandchild `X₀ - u - p₀ - q - w` (`u`, `w` not adjacent). -/
theorem Psi_leaf_pq (hk : 1 ≤ k) (hpq : A q p₀ = 0) {u : ι} {w : κ}
    (hu : u ∈ R \ threadRows tr m k) (hw : w ∈ C \ threadCols tc m k) (hup : A u p₀ ≠ 0)
    (hqw : A q w ≠ 0) (huw : A u w = 0) (hleafp : ∀ i ∈ R \ threadRows tr m k, i ≠ u → A i p₀ = 0)
    (hleafq : ∀ j ∈ C \ threadCols tc m k, j ≠ w → A q j = 0) :
    Psi A (((R \ threadRows tr m k).erase u).erase q) (((C \ threadCols tc m k).erase p₀).erase w) =
      Psi A R C * ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ (∑ i ∈ range k, m i) * μ⁻¹ ^ 4 /
        (ψ (cdeg A R p₀) * ψ (rdeg A C q) * ψ (rdeg A C u) * ψ (cdeg A R w)) *
        ((∏ j ∈ ((C \ threadCols tc m k).erase p₀).filter (fun j => A u j ≠ 0), r (cdeg A R j)) *
          ∏ i ∈ ((R \ threadRows tr m k).erase q).filter (fun i => A i w ≠ 0),
            r (rdeg A C i))) := by
  have huq : u ≠ q := fun e => hup (e ▸ hpq)
  have hwp : w ≠ p₀ := fun e => hqw (e ▸ hpq)
  have hqX : q ∈ R \ threadRows tr m k := mem_sdiff.mpr ⟨h.q_mem hk, h.q_not_mem⟩
  have hq' : q ∈ (R \ threadRows tr m k).erase u := mem_erase.mpr ⟨huq.symm, hqX⟩
  have hw' : w ∈ (C \ threadCols tc m k).erase p₀ := mem_erase.mpr ⟨hwp, hw⟩
  -- degrees after the first leaf step
  have dq : rdeg A ((C \ threadCols tc m k).erase p₀) q = rdeg A C q - k := by
    rw [rdeg_erase_of_zero A hpq, h.rdeg_X0_q]
  have dw : cdeg A ((R \ threadRows tr m k).erase u) w = cdeg A R w := by
    rw [cdeg_erase_of_zero A huw, h.cdeg_X0 (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2 hwp]
  have e0 : (((C \ threadCols tc m k).erase p₀).erase w).filter (fun j => A q j ≠ 0) = ∅ :=
    filter_eq_empty_iff.mpr fun j hj hA => hA (hleafq j
      (mem_of_mem_erase (mem_of_mem_erase hj)) (ne_of_mem_erase hj))
  have eS : (((R \ threadRows tr m k).erase u).erase q).filter (fun i => A i w ≠ 0) =
      ((R \ threadRows tr m k).erase q).filter (fun i => A i w ≠ 0) := by
    rw [erase_right_comm, filter_erase, erase_eq_of_not_mem (by simp [huw])]
  have e1 : ∏ i ∈ (((R \ threadRows tr m k).erase u).erase q).filter (fun i => A i w ≠ 0),
      r (rdeg A ((C \ threadCols tc m k).erase p₀) i) =
      ∏ i ∈ ((R \ threadRows tr m k).erase q).filter (fun i => A i w ≠ 0), r (rdeg A C i) := by
    rw [eS]
    refine prod_congr rfl fun i hi => ?_
    have hi' := mem_filter.mp hi
    obtain ⟨hi1, hi2⟩ := mem_erase.mp hi'.1
    obtain ⟨hiR, hiX⟩ := mem_sdiff.mp hi2
    have hiu : i ≠ u := fun e => hi'.2 (by rw [e, huw])
    rw [rdeg_erase_of_zero A (hleafp i hi2 hiu), h.rdeg_X0 hiR hiX hi1]
  rw [Psi_erase_two A hq' hw', h.Psi_leaf_p hk hpq hu hup hleafp, dq, dw, e0, prod_empty, mul_one,
    e1]
  have hμ := μ_pos; have hθ := θ_pos
  have := ψ_pos (cdeg A R p₀ - k); have := ψ_pos (rdeg A C q - k)
  have := ψ_pos (cdeg A R p₀); have := ψ_pos (rdeg A C q); have := ψ_pos (cdeg A R w)
  have := ψ_pos (rdeg A C u)
  field_simp
  ring

/-! #### The leaf rules -/

/-- **P6, `k ∈ {2, 3}`, `p₀` a leaf of `X₀` (Table 2, `p6_oneLeaf`): `pm(H) ≤ 0.98464 c* Ψ(H)`.**
`p₀` has the single neighbour `u` outside the threads (so `deg p₀ = k + 1`), `deg q ≥ k + 2`, and
the ends are not adjacent. `X₀` is bounded by the smaller of its class bound `B₀` and the leaf
step `pm(X₀) = pm(X₀ - u - p₀)` (grandchild bound `Bg`); `X₁` by `B₁`. -/
theorem rule_oneLeaf (hk : k = 2 ∨ k = 3) (hpq : A q p₀ = 0) {u : ι}
    (hu : u ∈ R \ threadRows tr m k) (hup : A u p₀ = 1)
    (hleaf : ∀ i ∈ R \ threadRows tr m k, i ≠ u → A i p₀ = 0)
    (hb : k + 2 ≤ rdeg A C q) (hdu : 2 ≤ rdeg A C u) {B₀ Bg B₁ : ℝ}
    (hIH₀ : IHBound A (R \ threadRows tr m k) (C \ threadCols tc m k) B₀)
    (hIHg : IHBound A ((R \ threadRows tr m k).erase u) ((C \ threadCols tc m k).erase p₀) Bg)
    (hIH₁ : IHBound A ((R \ threadRows tr m k).erase q) ((C \ threadCols tc m k).erase p₀) B₁)
    (hB₀ : B₀ ≤ cb [cdeg A R p₀ - k + 1, rdeg A C q - k + 1])
    (hBg : Bg ≤ cb ((rdeg A C q - k + 1) ::
      degList (((C \ threadCols tc m k).erase p₀).filter (fun j => A u j ≠ 0)) (cdeg A R)))
    (hB₁ : B₁ ≤ cb (rdeg A C u :: p6Nq A R C tc m k p₀ q)) :
    IHBound A R C (0.98464 * cStar) := by
  have hk1 : 1 ≤ k := by omega
  have hup' : A u p₀ ≠ 0 := by rw [hup]; norm_num
  have huq : u ≠ q := fun e => hup' (e ▸ hpq)
  have hpY : p₀ ∈ C \ threadCols tc m k := mem_sdiff.mpr ⟨h.p_mem hk1, h.p_not_mem⟩
  have hN : (R \ threadRows tr m k).filter (fun i => A i p₀ ≠ 0) = {u} := by
    ext i; simp only [mem_filter, mem_singleton]; constructor
    · rintro ⟨hi, hA⟩; by_contra hne; exact hA (hleaf i hi hne)
    · rintro rfl; exact ⟨hu, hup'⟩
  have ha : cdeg A R p₀ = k + 1 := by
    have e := h.cdeg_X0_p
    have e' : cdeg A (R \ threadRows tr m k) p₀ = 1 := by unfold cdeg; rw [hN, card_singleton]
    have := h.k_le_a
    omega
  have hNp : p6Np A R C tr m k p₀ q = [rdeg A C u] := by
    rw [p6Np, filter_erase, hN, erase_eq_of_not_mem (by simpa using huq.symm), degList_singleton]
  have lu : (degList (((C \ threadCols tc m k).erase p₀).filter (fun j => A u j ≠ 0))
      (cdeg A R)).length = rdeg A C u - 1 := by
    rw [length_degList, filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hpY, hup'⟩)]
    have e := h.rdeg_X0 (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2 huq
    unfold rdeg at e ⊢
    rw [e]
  have hP := Psi_pos A R C
  have hμ := μ_pos; have hθ := θ_pos
  refine h.rule_gen hk1 (hIH₀.min (IHBound.of_eq (h.pm_leaf_p hk1 hu hup hleaf) hIHg)) hIH₁
    (x₀ := min (p6X0 k (∑ i ∈ range k, m i) (cdeg A R p₀) (rdeg A C q))
      (p6Leaf1 k (∑ i ∈ range k, m i) (cdeg A R p₀) (rdeg A C q) (rdeg A C u)
        (degList (((C \ threadCols tc m k).erase p₀).filter (fun j => A u j ≠ 0)) (cdeg A R))))
    ?_ (by rw [hNp, List.singleton_append]; exact hB₁) ?_
  · rw [min_mul_of_nonneg _ _ hP.le]
    refine min_mul_le_min (Psi_pos _ _ _) (h.X0_le hk1 hB₀) ?_
    rw [div_mul_cancel₀ _ (Psi_pos _ _ _).ne', h.Psi_leaf_p hk1 hpq hu hup' hleaf]
    refine (bound_mul_le hP.le ?_ hBg).trans (le_of_eq ?_)
    · exact mul_nonneg (mul_nonneg (div_nonneg (by positivity) (mul_pos (ψ_pos _) (ψ_pos _)).le)
        (div_nonneg (ψ_pos _).le (ψ_pos _).le)) (prod_r_nonneg' _ _)
    · unfold p6Leaf1; rw [prod_degList]
  · have key := p6_oneLeaf k _ _ _ _ hk h.k_le_t ha hb hdu _ _ lu (h.length_p6Nq hpq)
    unfold p6OneLeaf at key
    rw [div_le_iff₀ cStar_pos] at key
    rw [hNp]
    exact key

/-- **P6, `k ∈ {2, 3}`, `q` a leaf of `X₀`** (the mirror image of `rule_oneLeaf`):
`q` has the single neighbour `w` outside the threads, `deg p₀ ≥ k + 2`. -/
theorem rule_oneLeaf' (hk : k = 2 ∨ k = 3) (hpq : A q p₀ = 0) {w : κ}
    (hw : w ∈ C \ threadCols tc m k) (hqw : A q w = 1)
    (hleaf : ∀ j ∈ C \ threadCols tc m k, j ≠ w → A q j = 0)
    (ha : k + 2 ≤ cdeg A R p₀) (hdw : 2 ≤ cdeg A R w) {B₀ Bg B₁ : ℝ}
    (hIH₀ : IHBound A (R \ threadRows tr m k) (C \ threadCols tc m k) B₀)
    (hIHg : IHBound A ((R \ threadRows tr m k).erase q) ((C \ threadCols tc m k).erase w) Bg)
    (hIH₁ : IHBound A ((R \ threadRows tr m k).erase q) ((C \ threadCols tc m k).erase p₀) B₁)
    (hB₀ : B₀ ≤ cb [cdeg A R p₀ - k + 1, rdeg A C q - k + 1])
    (hBg : Bg ≤ cb ((cdeg A R p₀ - k + 1) ::
      degList (((R \ threadRows tr m k).erase q).filter (fun i => A i w ≠ 0)) (rdeg A C)))
    (hB₁ : B₁ ≤ cb (p6Np A R C tr m k p₀ q ++ [cdeg A R w])) :
    IHBound A R C (0.98464 * cStar) := by
  have hk1 : 1 ≤ k := by omega
  have hqw' : A q w ≠ 0 := by rw [hqw]; norm_num
  have hwp : w ≠ p₀ := fun e => hqw' (e ▸ hpq)
  have hqX : q ∈ R \ threadRows tr m k := mem_sdiff.mpr ⟨h.q_mem hk1, h.q_not_mem⟩
  have hN : (C \ threadCols tc m k).filter (fun j => A q j ≠ 0) = {w} := by
    ext j; simp only [mem_filter, mem_singleton]; constructor
    · rintro ⟨hj, hA⟩; by_contra hne; exact hA (hleaf j hj hne)
    · rintro rfl; exact ⟨hw, hqw'⟩
  have hb : rdeg A C q = k + 1 := by
    have e := h.rdeg_X0_q
    have e' : rdeg A (C \ threadCols tc m k) q = 1 := by unfold rdeg; rw [hN, card_singleton]
    have := h.k_le_b
    omega
  have hNq : p6Nq A R C tc m k p₀ q = [cdeg A R w] := by
    rw [p6Nq, filter_erase, hN, erase_eq_of_not_mem (by simpa using hwp.symm), degList_singleton]
  have lw : (degList (((R \ threadRows tr m k).erase q).filter (fun i => A i w ≠ 0))
      (rdeg A C)).length = cdeg A R w - 1 := by
    rw [length_degList, filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hqX, hqw'⟩)]
    have e := h.cdeg_X0 (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2 hwp
    unfold cdeg at e ⊢
    rw [e]
  have hP := Psi_pos A R C
  have hμ := μ_pos; have hθ := θ_pos
  refine h.rule_gen hk1 (hIH₀.min (IHBound.of_eq (h.pm_leaf_q hk1 hw hqw hleaf) hIHg)) hIH₁
    (x₀ := min (p6X0 k (∑ i ∈ range k, m i) (cdeg A R p₀) (rdeg A C q))
      (p6Leaf1 k (∑ i ∈ range k, m i) (rdeg A C q) (cdeg A R p₀) (cdeg A R w)
        (degList (((R \ threadRows tr m k).erase q).filter (fun i => A i w ≠ 0)) (rdeg A C))))
    ?_ (by rw [hNq]; exact hB₁) ?_
  · rw [min_mul_of_nonneg _ _ hP.le]
    refine min_mul_le_min (Psi_pos _ _ _) (h.X0_le hk1 hB₀) ?_
    rw [div_mul_cancel₀ _ (Psi_pos _ _ _).ne', h.Psi_leaf_q hk1 hpq hw hqw' hleaf]
    refine (bound_mul_le hP.le ?_ hBg).trans (le_of_eq ?_)
    · exact mul_nonneg (mul_nonneg (div_nonneg (by positivity) (mul_pos (ψ_pos _) (ψ_pos _)).le)
        (div_nonneg (ψ_pos _).le (ψ_pos _).le)) (prod_r_nonneg' _ _)
    · unfold p6Leaf1; rw [prod_degList]
  · have key := p6_oneLeaf k _ _ _ _ hk h.k_le_t hb ha hdw _ _ lw (h.length_p6Np hpq)
    unfold p6OneLeaf at key
    rw [div_le_iff₀ cStar_pos, ← p6X0_comm, p6X1_comm] at key
    rw [hNq]
    exact key

/-- **P6, `k ∈ {2, 3}`, both ends leaves of `X₀` (Table 2, `p6_twoLeaf`, including the coupled
critical row `p6_two_two`): `pm(H) ≤ 0.98464 c* Ψ(H)`.** `p₀`, `q` have the single neighbours `u`,
`w` outside the threads (so `deg p₀ = deg q = k + 1`); the ends are not adjacent and `u`, `w` are
not adjacent. `X₀` is bounded by the smaller of its class bound and the double leaf step
`pm(X₀) = pm(X₀ - u - p₀ - q - w)`. -/
theorem rule_twoLeaf (hk : k = 2 ∨ k = 3) (hpq : A q p₀ = 0) {u : ι} {w : κ}
    (hu : u ∈ R \ threadRows tr m k) (hw : w ∈ C \ threadCols tc m k)
    (hup : A u p₀ = 1) (hqw : A q w = 1) (huw : A u w = 0)
    (hleafp : ∀ i ∈ R \ threadRows tr m k, i ≠ u → A i p₀ = 0)
    (hleafq : ∀ j ∈ C \ threadCols tc m k, j ≠ w → A q j = 0)
    (hdu : 2 ≤ rdeg A C u) (hdw : 2 ≤ cdeg A R w) {B₀ Bg B₁ : ℝ}
    (hIH₀ : IHBound A (R \ threadRows tr m k) (C \ threadCols tc m k) B₀)
    (hIHg : IHBound A (((R \ threadRows tr m k).erase u).erase q)
      (((C \ threadCols tc m k).erase p₀).erase w) Bg)
    (hIH₁ : IHBound A ((R \ threadRows tr m k).erase q) ((C \ threadCols tc m k).erase p₀) B₁)
    (hB₀ : B₀ ≤ cb [cdeg A R p₀ - k + 1, rdeg A C q - k + 1])
    (hBg : Bg ≤ cb (degList (((C \ threadCols tc m k).erase p₀).filter (fun j => A u j ≠ 0))
        (cdeg A R) ++
      degList (((R \ threadRows tr m k).erase q).filter (fun i => A i w ≠ 0)) (rdeg A C)))
    (hB₁ : B₁ ≤ cb [rdeg A C u, cdeg A R w]) :
    IHBound A R C (0.98464 * cStar) := by
  have hk1 : 1 ≤ k := by omega
  have hup' : A u p₀ ≠ 0 := by rw [hup]; norm_num
  have hqw' : A q w ≠ 0 := by rw [hqw]; norm_num
  have huq : u ≠ q := fun e => hup' (e ▸ hpq)
  have hwp : w ≠ p₀ := fun e => hqw' (e ▸ hpq)
  have hpY : p₀ ∈ C \ threadCols tc m k := mem_sdiff.mpr ⟨h.p_mem hk1, h.p_not_mem⟩
  have hqX : q ∈ R \ threadRows tr m k := mem_sdiff.mpr ⟨h.q_mem hk1, h.q_not_mem⟩
  have hNu : (R \ threadRows tr m k).filter (fun i => A i p₀ ≠ 0) = {u} := by
    ext i; simp only [mem_filter, mem_singleton]; constructor
    · rintro ⟨hi, hA⟩; by_contra hne; exact hA (hleafp i hi hne)
    · rintro rfl; exact ⟨hu, hup'⟩
  have hNw : (C \ threadCols tc m k).filter (fun j => A q j ≠ 0) = {w} := by
    ext j; simp only [mem_filter, mem_singleton]; constructor
    · rintro ⟨hj, hA⟩; by_contra hne; exact hA (hleafq j hj hne)
    · rintro rfl; exact ⟨hw, hqw'⟩
  have ha : cdeg A R p₀ = k + 1 := by
    have e := h.cdeg_X0_p
    have e' : cdeg A (R \ threadRows tr m k) p₀ = 1 := by unfold cdeg; rw [hNu, card_singleton]
    have := h.k_le_a
    omega
  have hb : rdeg A C q = k + 1 := by
    have e := h.rdeg_X0_q
    have e' : rdeg A (C \ threadCols tc m k) q = 1 := by unfold rdeg; rw [hNw, card_singleton]
    have := h.k_le_b
    omega
  have hNp : p6Np A R C tr m k p₀ q = [rdeg A C u] := by
    rw [p6Np, filter_erase, hNu, erase_eq_of_not_mem (by simpa using huq.symm), degList_singleton]
  have hNq : p6Nq A R C tc m k p₀ q = [cdeg A R w] := by
    rw [p6Nq, filter_erase, hNw, erase_eq_of_not_mem (by simpa using hwp.symm), degList_singleton]
  have lu : (degList (((C \ threadCols tc m k).erase p₀).filter (fun j => A u j ≠ 0))
      (cdeg A R)).length = rdeg A C u - 1 := by
    rw [length_degList, filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hpY, hup'⟩)]
    have e := h.rdeg_X0 (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2 huq
    unfold rdeg at e ⊢
    rw [e]
  have lw : (degList (((R \ threadRows tr m k).erase q).filter (fun i => A i w ≠ 0))
      (rdeg A C)).length = cdeg A R w - 1 := by
    rw [length_degList, filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hqX, hqw'⟩)]
    have e := h.cdeg_X0 (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2 hwp
    unfold cdeg at e ⊢
    rw [e]
  have hP := Psi_pos A R C
  have hμ := μ_pos; have hθ := θ_pos
  refine h.rule_gen hk1
    (hIH₀.min (IHBound.of_eq (h.pm_leaf_pq hk1 hpq hu hw hup hqw hleafp hleafq) hIHg)) hIH₁
    (x₀ := min (p6X0 k (∑ i ∈ range k, m i) (cdeg A R p₀) (rdeg A C q))
      (p6Leaf2 k (∑ i ∈ range k, m i) (cdeg A R p₀) (rdeg A C q) (rdeg A C u) (cdeg A R w)
        (degList (((C \ threadCols tc m k).erase p₀).filter (fun j => A u j ≠ 0)) (cdeg A R))
        (degList (((R \ threadRows tr m k).erase q).filter (fun i => A i w ≠ 0)) (rdeg A C))))
    ?_ (by rw [hNp, hNq]; exact hB₁) ?_
  · rw [min_mul_of_nonneg _ _ hP.le]
    refine min_mul_le_min (Psi_pos _ _ _) (h.X0_le hk1 hB₀) ?_
    rw [div_mul_cancel₀ _ (Psi_pos _ _ _).ne',
      h.Psi_leaf_pq hk1 hpq hu hw hup' hqw' huw hleafp hleafq]
    refine (bound_mul_le hP.le ?_ hBg).trans (le_of_eq ?_)
    · exact mul_nonneg (div_nonneg (by positivity)
        (mul_pos (mul_pos (mul_pos (ψ_pos _) (ψ_pos _)) (ψ_pos _)) (ψ_pos _)).le)
        (mul_nonneg (prod_r_nonneg' _ _) (prod_r_nonneg' _ _))
    · unfold p6Leaf2; rw [List.map_append, List.prod_append, prod_degList, prod_degList]
  · have key := p6_twoLeaf k _ _ _ _ _ hk h.k_le_t ha hb hdu hdw _ _ lu lw
    unfold p6TwoLeaf at key
    rw [div_le_iff₀ cStar_pos] at key
    rw [hNp, hNq]
    exact key

end ParallelEvenIn

end P6

end ABW
