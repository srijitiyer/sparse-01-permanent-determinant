import ABWDetRulesP6

/-!
# Rule lemmas for `|det|`, fourth part: threads with exceptional children (Milestone 5)

The rule lemmas that the permanent library keeps next to its closures and steps, for `|det|`, in
the namespace `ABW.Det` with the permanent's names. Each is a thread rule (I3,
`Det.thread_odd_rule`, `Det.thread_even_rule`) with a child bounded by `hE` (one or more member
components), by `0.90465 ≥ h(M₈)`, or by `1`; the numeric rows (`ex_odd`, `ex_ev*`, `ex_adj*`,
`m8_*`, `ex_multi_*`, `thread_K_le`, `even_terms_le`, `t1_exc_le`, `t2_exc_closed`, …) are the
permanent's, imported unchanged.

* from `ABWClosure17`: `thread_odd_rule_scaled`, `thread_odd_rule_exc`, `thread_even_rule_exc1`,
  `thread_even_rule_exc2`, `thread_even_rule_adj_exc1`, `thread_even_rule_adj_exc2`,
  `thread_even_rule_M8_adj`;
* from `ABWClosure14`: `thread_odd_rule_M8`, `thread_even_rule_M8`;
* from `ABWClosure10`: `thread_even_rule_split`;
* from `ABWStepEven`: `thread_even_rule_multi`;
* from `ABWStepOdd`: `thread_odd_rule_exc'`;
* the T1/T2 certificates with exceptional grandchildren: `t2_rule_exc`, `t1_rule_exc` (from
  `ABWClosure15`) and `t1_rule_sum` (from `ABWStepT1`, the rule that closes the permanent's last
  residual).

None of them uses `C₄`-freeness. Which children carry which bound is the business of the step
(Milestone 8): in the permanent proof it came from Fact K and the closures, in the determinant proof
from the det closures (`multicomp_det_cont`, `t1gap_det`, …).
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

namespace Det

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ} {m : ℕ}

/-! ### From `ABWClosure17` -/

/-- **P7, odd threads, child bounds scaled by `s`.** -/
theorem thread_odd_rule_scaled (h : OddThreadIn A R C rs cs m) {B₁ B₂ s : ℝ}
    (hIH₁ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₁)
    (hIH₂ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs) B₂)
    (hB₁ : B₁ ≤ s * cb (cdeg A R (cs (m + 1)) ::
      degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C)))
    (hB₂ : B₂ ≤ s * cb (cdeg A R (cs 0) ::
      degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0))
        (rdeg A C)))
    (hfac : s * threadOddFactor m (cdeg A R (cs 0)) (cdeg A R (cs (m + 1)))
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C))
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0))
        (rdeg A C)) ≤ 1) :
    IHBoundD A R C cStar := by
  have hμ := μ_pos; have hθ := θ_pos
  refine thread_odd_rule A rs cs m R C h hIH₁ hIH₂ ?_
  rw [h.Psi_child₁, h.Psi_child₂]
  refine two_child_bound (Psi_pos A R C) ?_ ?_ hB₁ hB₂ ?_
  · exact mul_nonneg (mul_nonneg (div_nonneg (by positivity) (ψ_pos _).le) (r_pos _).le)
      (prod_r_nonneg' _ _)
  · exact mul_nonneg (mul_nonneg (div_nonneg (by positivity) (ψ_pos _).le) (r_pos _).le)
      (prod_r_nonneg' _ _)
  · unfold threadOddFactor at hfac
    rw [prod_degList, prod_degList, mul_div_assoc', div_le_one cStar_pos] at hfac
    exact le_trans (le_of_eq (by ring)) hfac

/-- **P7, odd threads `L ≥ 5`, with one child bounded by `hE`** (the margin of `excmargin.py`,
every degree): factor `≤ 0.94194`. -/
theorem thread_odd_rule_exc (h : OddThreadIn A R C rs cs m) (hm : 2 ≤ m)
    (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ cdeg A R (cs (m + 1))) {B₁ B₂ : ℝ}
    (hIH₁ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₁)
    (hIH₂ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs) B₂)
    (hB : (B₁ ≤ hE ∧ B₂ ≤ cb (cdeg A R (cs 0) ::
        degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0))
          (rdeg A C))) ∨
      (B₁ ≤ cb (cdeg A R (cs (m + 1)) ::
        degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C)) ∧
        B₂ ≤ hE)) :
    IHBoundD A R C cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hcs := cStar_pos
  have hE0 : (0 : ℝ) ≤ hE := by norm_num [hE]
  set s := hE / cStar with hs
  have hs1 : 1 ≤ s := by rw [hs, le_div_iff₀ hcs, one_mul]; exact cStar_le_hE
  have hscb : ∀ l, hE ≤ s * cb l := fun l => by
    rw [hs, div_mul_eq_mul_div, le_div_iff₀ hcs]
    exact mul_le_mul_of_nonneg_left (cStar_le_cb l) hE0
  have hcbs : ∀ l, cb l ≤ s * cb l := fun l => le_mul_of_one_le_left (cb_pos l).le hs1
  have hB₁ : B₁ ≤ s * cb (cdeg A R (cs (m + 1)) ::
      degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C)) := by
    rcases hB with ⟨h1, -⟩ | ⟨h1, -⟩
    exacts [h1.trans (hscb _), h1.trans (hcbs _)]
  have hB₂ : B₂ ≤ s * cb (cdeg A R (cs 0) ::
      degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0))
        (rdeg A C)) := by
    rcases hB with ⟨-, h2⟩ | ⟨-, h2⟩
    exacts [h2.trans (hcbs _), h2.trans (hscb _)]
  refine thread_odd_rule_scaled h hIH₁ hIH₂ hB₁ hB₂ ?_
  have l₀ := (length_degList _ (rdeg A C)).trans h.card_N₀
  have lq := (length_degList _ (rdeg A C)).trans h.card_Nq
  have h1 := thread_odd_long 1 _ _ le_rfl ha hb _ _ l₀ lq
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [threadOddFactor_succ]
  have hq : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k ≤ μ⁻¹ ^ 2 * θ⁻¹ ^ 2 := by
    simpa using q_pow_le (l := k) (l₀ := 1) (by omega)
  have hqk : 0 ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k := by positivity
  calc s * ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k * threadOddFactor 1 _ _ _ _)
      ≤ s * ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k * 0.91131) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hqk) (by positivity)
    _ ≤ s * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * 0.91131) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq (by norm_num)) (by positivity)
    _ ≤ 1 := ex_odd

/-- **P7, even threads `L ≥ 4`, ends not adjacent, child `H - P - p₀ - q` bounded by `hE`.** -/
theorem thread_even_rule_exc2 (h : EvenThreadIn A R C rs cs m) (hadj : A (rs m) (cs 0) = 0)
    (hm : 2 ≤ m) (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m)) {B₁ B₂ : ℝ}
    (hIH₁ : IHBoundD A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁)
    (hB₁ : B₁ ≤ cb [cdeg A R (cs 0), rdeg A C (rs m)])
    (hIH₂ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂)
    (hB₂ : B₂ ≤ hE) : IHBoundD A R C cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have hE0 : (0 : ℝ) ≤ hE := by norm_num [hE]
  set a := cdeg A R (cs 0) with ha'
  set b := rdeg A C (rs m) with hb'
  set s₀ := (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0) with hs₀
  set sq := (C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0) with hsq
  have c₀ : s₀.card = a - 1 := h.card_N₀ hadj
  have cq : sq.card = b - 1 := h.card_Nq hadj
  refine thread_even_rule A rs cs m R C h hIH₁ hIH₂ ?_
  rw [h.Psi_child₁, h.Psi_child₂]
  refine two_child_bound (Psi_pos A R C) ?_ ?_ hB₁ hB₂ ?_
  · exact mul_nonneg (by positivity) (mul_nonneg (r_pos _).le (r_pos _).le)
  · exact mul_nonneg (div_nonneg (by positivity) (mul_pos (ψ_pos _) (ψ_pos _)).le)
      (mul_nonneg (prod_r_nonneg' _ _) (prod_r_nonneg' _ _))
  rw [← hs₀, ← hsq]
  have hP0 : 0 ≤ (∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j) :=
    mul_nonneg (prod_r_nonneg' _ _) (prod_r_nonneg' _ _)
  have hP : ((∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j)) * hE ≤
      θ₀ ^ (a - 1) * θ₀ ^ (b - 1) * hE := by
    have e1 := prod_r_le_finset s₀ (rdeg A C); have e2 := prod_r_le_finset sq (cdeg A R)
    rw [c₀] at e1; rw [cq] at e2
    exact mul_le_mul_of_nonneg_right (mul_le_mul e1 e2 (prod_r_nonneg' _ _) (by positivity)) hE0
  refine (even_terms_le hm (cb_pos _).le hP0 hE0 hP hE0 (le_gE ha) (le_gE hb)).trans ?_
  rcases Nat.lt_or_ge a 4 with ha3 | ha4 <;> rcases Nat.lt_or_ge b 4 with hb3 | hb4
  · rw [show a = 3 by omega, show b = 3 by omega, r_of_le (le_refl 3),
      cb_cons_of_le (le_refl 3), gE_three]
    exact le_trans (le_of_eq (by ring)) ex_ev2_33
  · rw [show a = 3 by omega, r_of_le (le_refl 3), r_of_gt (by omega : 3 < b),
      cb_cons_of_le (le_refl 3), gE_three, gE_of_gt (by omega : 3 < b)]
    exact le_trans (le_of_eq (by ring)) ex_ev2_34
  · rw [show b = 3 by omega, r_of_gt (by omega : 3 < a), r_of_le (le_refl 3),
      show cb [a, 3] = cStar by simp [cb], gE_three, gE_of_gt (by omega : 3 < a)]
    exact le_trans (le_of_eq (by ring)) ex_ev2_34
  · rw [r_of_gt (by omega : 3 < a), r_of_gt (by omega : 3 < b),
      cb_of_gt [a, b] (by simp; omega), gE_of_gt (by omega : 3 < a), gE_of_gt (by omega : 3 < b)]
    exact le_trans (le_of_eq (by ring)) ex_ev2_44

/-- **P7, even threads `L ≥ 4`, ends not adjacent, child `H - P` bounded by `hE`.** -/
theorem thread_even_rule_exc1 (h : EvenThreadIn A R C rs cs m) (hadj : A (rs m) (cs 0) = 0)
    (hm : 2 ≤ m) (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m)) {B₁ B₂ : ℝ}
    (hIH₁ : IHBoundD A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁)
    (hB₁ : B₁ ≤ hE)
    (hIH₂ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂)
    (hB₂ : B₂ ≤ cb
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
        degList ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)) (cdeg A R))) :
    IHBoundD A R C cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have hE0 : (0 : ℝ) ≤ hE := by norm_num [hE]
  set a := cdeg A R (cs 0) with ha'
  set b := rdeg A C (rs m) with hb'
  set s₀ := (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0) with hs₀
  set sq := (C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0) with hsq
  have c₀ : s₀.card = a - 1 := h.card_N₀ hadj
  have cq : sq.card = b - 1 := h.card_Nq hadj
  refine thread_even_rule A rs cs m R C h hIH₁ hIH₂ ?_
  rw [h.Psi_child₁, h.Psi_child₂]
  refine two_child_bound (Psi_pos A R C) ?_ ?_ hB₁ hB₂ ?_
  · exact mul_nonneg (by positivity) (mul_nonneg (r_pos _).le (r_pos _).le)
  · exact mul_nonneg (div_nonneg (by positivity) (mul_pos (ψ_pos _) (ψ_pos _)).le)
      (mul_nonneg (prod_r_nonneg' _ _) (prod_r_nonneg' _ _))
  rw [← hs₀, ← hsq]
  have hP0 : 0 ≤ (∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j) :=
    mul_nonneg (prod_r_nonneg' _ _) (prod_r_nonneg' _ _)
  have hP : ((∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j)) *
      cb (degList s₀ (rdeg A C) ++ degList sq (cdeg A R)) ≤ θ₀ ^ (a - 1) * θ₀ ^ (b - 1) * 1 := by
    have key := prod_r_mul_cb_le [] (degList s₀ (rdeg A C) ++ degList sq (cdeg A R))
    rw [List.nil_append, cb_nil, mul_one, List.length_append, length_degList, length_degList,
      c₀, cq, pow_add, List.map_append, List.prod_append, prod_degList, prod_degList] at key
    rw [mul_one]; exact key
  refine (even_terms_le hm hE0 hP0 (cb_pos _).le hP zero_le_one (le_gE ha) (le_gE hb)).trans ?_
  rcases Nat.lt_or_ge a 4 with ha3 | ha4 <;> rcases Nat.lt_or_ge b 4 with hb3 | hb4
  · rw [show a = 3 by omega, show b = 3 by omega, r_of_le (le_refl 3), gE_three]
    exact le_trans (le_of_eq (by ring)) ex_ev1_33
  · rw [show a = 3 by omega, r_of_le (le_refl 3), r_of_gt (by omega : 3 < b), gE_three,
      gE_of_gt (by omega : 3 < b)]
    exact le_trans (le_of_eq (by ring)) ex_ev1_34
  · rw [show b = 3 by omega, r_of_gt (by omega : 3 < a), r_of_le (le_refl 3), gE_three,
      gE_of_gt (by omega : 3 < a)]
    exact le_trans (le_of_eq (by ring)) ex_ev1_34
  · rw [r_of_gt (by omega : 3 < a), r_of_gt (by omega : 3 < b), gE_of_gt (by omega : 3 < a),
      gE_of_gt (by omega : 3 < b)]
    exact le_trans (le_of_eq (by ring)) ex_ev1_44

/-- **P7, even threads with adjacent ends (`L ≥ 4`), child `H - P - p₀ - q` bounded by `hE`.** -/
theorem thread_even_rule_adj_exc2 (h : EvenThreadIn A R C rs cs m) (hadj : A (rs m) (cs 0) ≠ 0)
    (hm : 2 ≤ m) (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m)) {B₁ B₂ : ℝ}
    (hIH₁ : IHBoundD A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁)
    (hB₁ : B₁ ≤ cb [cdeg A R (cs 0), rdeg A C (rs m)])
    (hIH₂ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂)
    (hB₂ : B₂ ≤ hE) : IHBoundD A R C cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have hE0 : (0 : ℝ) ≤ hE := by norm_num [hE]
  set a := cdeg A R (cs 0) with ha'
  set b := rdeg A C (rs m) with hb'
  set s₀ := (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0) with hs₀
  set sq := (C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0) with hsq
  have c₀ : s₀.card = a - 2 := h.card_N₀_adj hadj
  have cq : sq.card = b - 2 := h.card_Nq_adj hadj
  refine thread_even_rule A rs cs m R C h hIH₁ hIH₂ ?_
  rw [h.Psi_child₁, h.Psi_child₂]
  refine two_child_bound (Psi_pos A R C) ?_ ?_ hB₁ hB₂ ?_
  · exact mul_nonneg (by positivity) (mul_nonneg (r_pos _).le (r_pos _).le)
  · exact mul_nonneg (div_nonneg (by positivity) (mul_pos (ψ_pos _) (ψ_pos _)).le)
      (mul_nonneg (prod_r_nonneg' _ _) (prod_r_nonneg' _ _))
  rw [← hs₀, ← hsq]
  have hP0 : 0 ≤ (∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j) :=
    mul_nonneg (prod_r_nonneg' _ _) (prod_r_nonneg' _ _)
  have hP : ((∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j)) * hE ≤
      θ₀ ^ (a - 2) * θ₀ ^ (b - 2) * hE := by
    have e1 := prod_r_le_finset s₀ (rdeg A C); have e2 := prod_r_le_finset sq (cdeg A R)
    rw [c₀] at e1; rw [cq] at e2
    exact mul_le_mul_of_nonneg_right (mul_le_mul e1 e2 (prod_r_nonneg' _ _) (by positivity)) hE0
  refine (even_terms_le hm (cb_pos _).le hP0 hE0 hP hE0 (le_gA ha) (le_gA hb)).trans ?_
  rcases Nat.lt_or_ge a 4 with ha3 | ha4 <;> rcases Nat.lt_or_ge b 4 with hb3 | hb4
  · rw [show a = 3 by omega, show b = 3 by omega, r_of_le (le_refl 3),
      cb_cons_of_le (le_refl 3), gA_three]
    exact le_trans (le_of_eq (by ring)) ex_adj2_33
  · rw [show a = 3 by omega, r_of_le (le_refl 3), r_of_gt (by omega : 3 < b),
      cb_cons_of_le (le_refl 3), gA_three, gA_of_gt (by omega : 3 < b)]
    exact le_trans (le_of_eq (by ring)) ex_adj2_34
  · rw [show b = 3 by omega, r_of_gt (by omega : 3 < a), r_of_le (le_refl 3),
      show cb [a, 3] = cStar by simp [cb], gA_three, gA_of_gt (by omega : 3 < a)]
    exact le_trans (le_of_eq (by ring)) ex_adj2_34
  · rw [r_of_gt (by omega : 3 < a), r_of_gt (by omega : 3 < b),
      cb_of_gt [a, b] (by simp; omega), gA_of_gt (by omega : 3 < a), gA_of_gt (by omega : 3 < b)]
    exact le_trans (le_of_eq (by ring)) ex_adj2_44

/-- **P7, even threads with adjacent ends, `L ≥ 6`, child `H - P` bounded by `hE`.** -/
theorem thread_even_rule_adj_exc1 (h : EvenThreadIn A R C rs cs m) (hadj : A (rs m) (cs 0) ≠ 0)
    (hm : 3 ≤ m) (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m)) {B₁ B₂ : ℝ}
    (hIH₁ : IHBoundD A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁)
    (hB₁ : B₁ ≤ hE)
    (hIH₂ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂)
    (hB₂ : B₂ ≤ cb
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
        degList ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)) (cdeg A R))) :
    IHBoundD A R C cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have hE0 : (0 : ℝ) ≤ hE := by norm_num [hE]
  set a := cdeg A R (cs 0) with ha'
  set b := rdeg A C (rs m) with hb'
  set s₀ := (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0) with hs₀
  set sq := (C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0) with hsq
  have c₀ : s₀.card = a - 2 := h.card_N₀_adj hadj
  have cq : sq.card = b - 2 := h.card_Nq_adj hadj
  refine thread_even_rule A rs cs m R C h hIH₁ hIH₂ ?_
  rw [h.Psi_child₁, h.Psi_child₂]
  refine two_child_bound (Psi_pos A R C) ?_ ?_ hB₁ hB₂ ?_
  · exact mul_nonneg (by positivity) (mul_nonneg (r_pos _).le (r_pos _).le)
  · exact mul_nonneg (div_nonneg (by positivity) (mul_pos (ψ_pos _) (ψ_pos _)).le)
      (mul_nonneg (prod_r_nonneg' _ _) (prod_r_nonneg' _ _))
  rw [← hs₀, ← hsq]
  have hP0 : 0 ≤ (∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j) :=
    mul_nonneg (prod_r_nonneg' _ _) (prod_r_nonneg' _ _)
  have hP : ((∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j)) *
      cb (degList s₀ (rdeg A C) ++ degList sq (cdeg A R)) ≤ θ₀ ^ (a - 2) * θ₀ ^ (b - 2) * 1 := by
    have key := prod_r_mul_cb_le [] (degList s₀ (rdeg A C) ++ degList sq (cdeg A R))
    rw [List.nil_append, cb_nil, mul_one, List.length_append, length_degList, length_degList,
      c₀, cq, pow_add, List.map_append, List.prod_append, prod_degList, prod_degList] at key
    rw [mul_one]; exact key
  refine (even_terms_le hm hE0 hP0 (cb_pos _).le hP zero_le_one (le_gA ha) (le_gA hb)).trans ?_
  rcases Nat.lt_or_ge a 4 with ha3 | ha4 <;> rcases Nat.lt_or_ge b 4 with hb3 | hb4
  · rw [show a = 3 by omega, show b = 3 by omega, r_of_le (le_refl 3), gA_three]
    exact le_trans (le_of_eq (by ring)) ex_adj1_33
  · rw [show a = 3 by omega, r_of_le (le_refl 3), r_of_gt (by omega : 3 < b), gA_three,
      gA_of_gt (by omega : 3 < b)]
    exact le_trans (le_of_eq (by ring)) ex_adj1_34
  · rw [show b = 3 by omega, r_of_gt (by omega : 3 < a), r_of_le (le_refl 3), gA_three,
      gA_of_gt (by omega : 3 < a)]
    exact le_trans (le_of_eq (by ring)) ex_adj1_34
  · rw [r_of_gt (by omega : 3 < a), r_of_gt (by omega : 3 < b), gA_of_gt (by omega : 3 < a),
      gA_of_gt (by omega : 3 < b)]
    exact le_trans (le_of_eq (by ring)) ex_adj1_44

/-- **P7, even thread with adjacent ends, the child `H - P - p₀ - q` splits off `M₈`.** Since
`h(M₈) · b(Y) ≤ 0.90465 ≤ hE`, this is `thread_even_rule_adj_exc2`; no low neighbour is needed.
(For `L = 2` adjacent ends are a containment, rule R⊆.) -/
theorem thread_even_rule_M8_adj (h : EvenThreadIn A R C rs cs m) (hadj : A (rs m) (cs 0) ≠ 0)
    (hm : 2 ≤ m) (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m)) {B₁ B₂ : ℝ}
    (hIH₁ : IHBoundD A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁)
    (hB₁ : B₁ ≤ cb [cdeg A R (cs 0), rdeg A C (rs m)])
    (hIH₂ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂)
    (hB₂ : B₂ ≤ 0.90465) : IHBoundD A R C cStar :=
  thread_even_rule_adj_exc2 h hadj hm ha hb hIH₁ hB₁ hIH₂ (hB₂.trans (by norm_num [hE]))


/-! ### From `ABWClosure14` -/

/-- **P7, odd thread, the child `H - P - p₀` splits off `M₈` (`m8gap.py`).** `p₀ = cs 0` has
degree `≥ 4` and two neighbours off the thread of degree `≤ 3` (`y` and `c₂` of `M₈`); the split
child is bounded by `0.90465 ≥ h(M₈) · b(Y)` (`b(Y) ≤ 1`), the other child `H - P - q` by its
class bound. Then `|det H| ≤ c* Ψ(H)`. -/
theorem thread_odd_rule_M8 (h : OddThreadIn A R C rs cs m) (ha : 4 ≤ cdeg A R (cs 0))
    (hb : 3 ≤ cdeg A R (cs (m + 1))) {y₁ y₂ : ι} (hy : y₁ ≠ y₂)
    (hy₁ : y₁ ∈ (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0))
    (hy₂ : y₂ ∈ (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0))
    (hd₁ : rdeg A C y₁ ≤ 3) (hd₂ : rdeg A C y₂ ≤ 3) {B₁ B₂ : ℝ}
    (hIH₁ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₁)
    (hB₁ : B₁ ≤ 0.90465)
    (hIH₂ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs) B₂)
    (hB₂ : B₂ ≤ cb (cdeg A R (cs 0) ::
      degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0))
        (rdeg A C))) :
    IHBoundD A R C cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  set a := cdeg A R (cs 0) with ha'
  set b := cdeg A R (cs (m + 1)) with hb'
  set s₀ := (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0) with hs₀
  set sq := (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0) with hsq
  have c₀ : s₀.card = a - 1 := h.card_N₀
  have cq : sq.card = b - 1 := h.card_Nq
  set K := μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  have hKle := thread_K_le m
  refine thread_odd_rule A rs cs m R C h hIH₁ hIH₂ ?_
  rw [h.Psi_child₁, h.Psi_child₂]
  refine two_child_bound (Psi_pos A R C) ?_ ?_ hB₁ hB₂ ?_
  · exact mul_nonneg (mul_nonneg (div_nonneg (by positivity) (ψ_pos _).le) (r_pos _).le)
      (prod_r_nonneg' _ _)
  · exact mul_nonneg (mul_nonneg (div_nonneg (by positivity) (ψ_pos _).le) (r_pos _).le)
      (prod_r_nonneg' _ _)
  rw [← hK, ← hs₀, ← hsq]
  -- the split child: two low neighbours of `p₀`
  have p₀ : ∏ i ∈ s₀, r (rdeg A C i) ≤ θ ^ 2 * θ₀ ^ (a - 3) := by
    have := prod_r_le_two_low hy hy₁ hy₂ hd₁ hd₂
    rwa [c₀, show a - 1 - 2 = a - 3 by omega] at this
  -- the other child: all-high is the worst case, and `cb [a] = 1`
  have pq : (∏ i ∈ sq, r (rdeg A C i)) * cb (a :: degList sq (rdeg A C)) ≤ θ₀ ^ (b - 1) := by
    have key := prod_r_mul_cb_le [a] (degList sq (rdeg A C))
    rw [prod_degList, length_degList, cq, cb_of_gt [a] (by simp; omega), mul_one] at key
    simpa using key
  have hψa : (ψ a)⁻¹ = θ₀ ^ (a - 3) := by rw [ψ_of_ge3 (by omega), inv_inv]
  have hra : r a = θ₀ := r_of_gt (by omega)
  have hq₀ : θ₀ ^ (b - 1) / ψ b = θ₀ ^ (2 * b - 4) := θ₀_pow_div_ψ hb
  have hA2 : θ₀ ^ (2 * (a - 3)) ≤ θ₀ ^ 2 := pow_le_pow_of_le_one hθ₀.le θ₀_le_one (by omega)
  have hrb := r_pos b
  -- the first term
  have t1 : K / ψ a * r b * (∏ i ∈ s₀, r (rdeg A C i)) * 0.90465 ≤
      μ⁻¹ ^ 2 * θ⁻¹ * (r b * θ ^ 2 * θ₀ ^ 2 * 0.90465) := by
    calc K / ψ a * r b * (∏ i ∈ s₀, r (rdeg A C i)) * 0.90465
        ≤ K / ψ a * r b * (θ ^ 2 * θ₀ ^ (a - 3)) * 0.90465 := by
          gcongr
          exact mul_nonneg (div_nonneg hK0 (ψ_pos a).le) hrb.le
      _ = K * (r b * θ ^ 2 * θ₀ ^ (2 * (a - 3)) * 0.90465) := by
          rw [div_eq_mul_inv, hψa, mul_comm 2 (a - 3), pow_mul']; ring
      _ ≤ μ⁻¹ ^ 2 * θ⁻¹ * (r b * θ ^ 2 * θ₀ ^ 2 * 0.90465) := by gcongr
  -- the second term
  have t2 : K / ψ b * r a * (∏ i ∈ sq, r (rdeg A C i)) * cb (a :: degList sq (rdeg A C)) ≤
      μ⁻¹ ^ 2 * θ⁻¹ * (θ₀ * θ₀ ^ (2 * b - 4)) := by
    calc K / ψ b * r a * (∏ i ∈ sq, r (rdeg A C i)) * cb (a :: degList sq (rdeg A C))
        = K / ψ b * r a * ((∏ i ∈ sq, r (rdeg A C i)) * cb (a :: degList sq (rdeg A C))) := by
          ring
      _ ≤ K / ψ b * r a * θ₀ ^ (b - 1) := by
          exact mul_le_mul_of_nonneg_left pq
            (mul_nonneg (div_nonneg hK0 (ψ_pos b).le) (r_pos a).le)
      _ = K * (θ₀ * (θ₀ ^ (b - 1) / ψ b)) := by rw [hra]; ring
      _ = K * (θ₀ * θ₀ ^ (2 * b - 4)) := by rw [hq₀]
      _ ≤ μ⁻¹ ^ 2 * θ⁻¹ * (θ₀ * θ₀ ^ (2 * b - 4)) := by gcongr
  refine (add_le_add t1 t2).trans ?_
  rcases Nat.lt_or_ge b 4 with hb3 | hb4
  · have e : b = 3 := by omega
    rw [e, r_of_le (le_refl 3)]
    exact m8_odd_b3
  · rw [r_of_gt (by omega : 3 < b)]
    have h5 : θ₀ * θ₀ ^ (2 * b - 4) ≤ θ₀ ^ 5 := by
      rw [← pow_succ']; exact pow_le_pow_of_le_one hθ₀.le θ₀_le_one (by omega)
    calc μ⁻¹ ^ 2 * θ⁻¹ * (θ₀ * θ ^ 2 * θ₀ ^ 2 * 0.90465) + μ⁻¹ ^ 2 * θ⁻¹ * (θ₀ * θ₀ ^ (2 * b - 4))
        ≤ μ⁻¹ ^ 2 * θ⁻¹ * (θ₀ * θ ^ 2 * θ₀ ^ 2 * 0.90465) + μ⁻¹ ^ 2 * θ⁻¹ * θ₀ ^ 5 := by gcongr
      _ = μ⁻¹ ^ 2 * θ⁻¹ * (θ ^ 2 * θ₀ ^ 3 * 0.90465 + θ₀ ^ 5) := by ring
      _ ≤ cStar := m8_odd_b4

/-- **P7, even thread, the child `H - P - p₀ - q` splits off `M₈` (`m8gap.py`).** The ends are
not adjacent, of degrees `≥ 3`, and some neighbour of an end off the thread has degree `≤ 3`
(the leaf `y` of `M₈`, of degree 2). The split child is bounded by `0.90465 ≥ h(M₈) · b(Y)`, the
other child `H - P` by its class bound. Then `|det H| ≤ c* Ψ(H)`. -/
theorem thread_even_rule_M8 (h : EvenThreadIn A R C rs cs m) (hadj : A (rs m) (cs 0) = 0)
    (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m))
    (hlow : (∃ i ∈ (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0),
        rdeg A C i ≤ 3) ∨
      ∃ j ∈ (C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0), cdeg A R j ≤ 3)
    {B₁ B₂ : ℝ}
    (hIH₁ : IHBoundD A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁)
    (hB₁ : B₁ ≤ cb [cdeg A R (cs 0), rdeg A C (rs m)])
    (hIH₂ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂)
    (hB₂ : B₂ ≤ 0.90465) :
    IHBoundD A R C cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  set a := cdeg A R (cs 0) with ha'
  set b := rdeg A C (rs m) with hb'
  set s₀ := (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0) with hs₀
  set sq := (C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0) with hsq
  have c₀ : s₀.card = a - 1 := h.card_N₀ hadj
  have cq : sq.card = b - 1 := h.card_Nq hadj
  have hm := h.one_le
  refine thread_even_rule A rs cs m R C h hIH₁ hIH₂ ?_
  rw [h.Psi_child₁, h.Psi_child₂]
  refine two_child_bound (Psi_pos A R C) ?_ ?_ hB₁ hB₂ ?_
  · exact mul_nonneg (by positivity) (mul_nonneg (r_pos _).le (r_pos _).le)
  · exact mul_nonneg (div_nonneg (by positivity) (mul_pos (ψ_pos _) (ψ_pos _)).le)
      (mul_nonneg (prod_r_nonneg' _ _) (prod_r_nonneg' _ _))
  rw [← hs₀, ← hsq]
  -- one low neighbour
  have hprod : (∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j) ≤
      θ * θ₀⁻¹ * (θ₀ ^ (a - 1) * θ₀ ^ (b - 1)) := by
    rcases hlow with ⟨i, hi, hd⟩ | ⟨j, hj, hd⟩
    · have e1 := prod_r_le_one_low hi hd
      have e2 := prod_r_le_finset sq (cdeg A R)
      rw [c₀] at e1; rw [cq] at e2
      calc (∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j)
          ≤ (θ * θ₀ ^ (a - 1 - 1)) * θ₀ ^ (b - 1) :=
            mul_le_mul e1 e2 (prod_r_nonneg' _ _) (by positivity)
        _ = θ * θ₀⁻¹ * (θ₀ ^ (a - 1) * θ₀ ^ (b - 1)) := by
            rw [show a - 1 = a - 1 - 1 + 1 by omega, pow_succ]; field_simp; ring
    · have e1 := prod_r_le_finset s₀ (rdeg A C)
      have e2 := prod_r_le_one_low hj hd
      rw [c₀] at e1; rw [cq] at e2
      calc (∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j)
          ≤ θ₀ ^ (a - 1) * (θ * θ₀ ^ (b - 1 - 1)) :=
            mul_le_mul e1 e2 (prod_r_nonneg' _ _) (by positivity)
        _ = θ * θ₀⁻¹ * (θ₀ ^ (a - 1) * θ₀ ^ (b - 1)) := by
            rw [show b - 1 = b - 1 - 1 + 1 by omega, pow_succ]; field_simp; ring
  have hK' := thread_K'_le hm
  have hga := le_gE ha
  have hgb := le_gE hb
  have hga0 : 0 ≤ θ₀ ^ (a - 1) / ψ a := div_nonneg (by positivity) (ψ_pos a).le
  have hgb0 : 0 ≤ θ₀ ^ (b - 1) / ψ b := div_nonneg (by positivity) (ψ_pos b).le
  -- the second term
  have t2 : μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m) / (ψ a * ψ b) *
      ((∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j)) * 0.90465 ≤
      0.90465 * (μ⁻¹ ^ 4 * θ⁻¹ * θ₀⁻¹ * (gE a * gE b)) := by
    calc μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m) / (ψ a * ψ b) *
          ((∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j)) * 0.90465
        ≤ μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m) / (ψ a * ψ b) *
          (θ * θ₀⁻¹ * (θ₀ ^ (a - 1) * θ₀ ^ (b - 1))) * 0.90465 := by
          gcongr
          exact div_nonneg (by positivity) (mul_pos (ψ_pos _) (ψ_pos _)).le
      _ = 0.90465 * (μ⁻¹ ^ 2 * (μ⁻¹ ^ (2 * m) * θ⁻¹ ^ (2 * m)) * θ * θ₀⁻¹ *
          ((θ₀ ^ (a - 1) / ψ a) * (θ₀ ^ (b - 1) / ψ b))) := by
          rw [pow_add]; field_simp; ring
      _ ≤ 0.90465 * (μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) * θ * θ₀⁻¹ * (gE a * gE b)) := by
          have hgE : ∀ x, 0 ≤ gE x := fun x => by unfold gE; split_ifs <;> positivity
          gcongr
          exact hgE a
      _ = 0.90465 * (μ⁻¹ ^ 4 * θ⁻¹ * θ₀⁻¹ * (gE a * gE b)) := by field_simp; ring
  -- the first term
  have t1 : μ⁻¹ ^ (2 * m) * θ⁻¹ ^ (2 * m) * (r a * r b) * cb [a, b] ≤
      μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (r a * r b * cb [a, b]) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hK'
      (mul_nonneg (mul_nonneg (r_pos _).le (r_pos _).le) (cb_pos _).le)
  refine (add_le_add t1 t2).trans ?_
  rcases Nat.lt_or_ge a 4 with ha3 | ha4 <;> rcases Nat.lt_or_ge b 4 with hb3 | hb4
  · -- ends `(3, 3)`
    have ea : a = 3 := by omega
    have eb : b = 3 := by omega
    rw [ea, eb, r_of_le (le_refl 3), cb_cons_of_le (le_refl 3)]
    simp only [gE, le_refl, if_true]
    exact m8_even_33
  · -- ends `(3, ≥ 4)`
    have ea : a = 3 := by omega
    rw [ea, r_of_le (le_refl 3), r_of_gt (by omega : 3 < b), cb_cons_of_le (le_refl 3)]
    simp only [gE, le_refl, if_true, show ¬ b ≤ 3 by omega, if_false]
    exact m8_even_34
  · -- ends `(≥ 4, 3)`
    have eb : b = 3 := by omega
    rw [eb, r_of_gt (by omega : 3 < a), r_of_le (le_refl 3),
      show cb [a, 3] = cStar by simp [cb]]
    simp only [gE, le_refl, if_true, show ¬ a ≤ 3 by omega, if_false]
    exact m8_even_43
  · -- ends `(≥ 4, ≥ 4)`
    rw [r_of_gt (by omega : 3 < a), r_of_gt (by omega : 3 < b),
      cb_of_gt [a, b] (by simp; omega)]
    simp only [gE, show ¬ a ≤ 3 by omega, show ¬ b ≤ 3 by omega, if_false]
    exact m8_even_44


/-! ### From `ABWClosure10` -/

/-- **P7, even threads, with the second child bounded by `1`** (Table 2 rows "end of degree
`≥ 4`" and "`L ≥ 4`", ends not adjacent). This is the bound of a split second child
`H - P - p₀ - q` whose member components have `h ≤ 1` (`split_part_le_one`); the other
components have bound `≤ 1` anyway. The factor is at most the all-high one of
`thread_even_highEnd` / `thread_even_long`. -/
theorem thread_even_rule_split (h : EvenThreadIn A R C rs cs m) (hadj : A (rs m) (cs 0) = 0)
    (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m))
    (hrow : 2 ≤ m ∨ 4 ≤ cdeg A R (cs 0) ∨ 4 ≤ rdeg A C (rs m)) {B₁ B₂ : ℝ}
    (hIH₁ : IHBoundD A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁)
    (hIH₂ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂)
    (hB₁ : B₁ ≤ cb [cdeg A R (cs 0), rdeg A C (rs m)]) (hB₂ : B₂ ≤ 1) :
    IHBoundD A R C cStar := by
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


/-! ### From `ABWStepEven` -/

/-- **P7, even threads `L ≥ 4`, the second child with `k` exceptional components** (adjacent
ends or not): `B₂ ≤ hE^k` with `2k ≤ |N₀| + |N_q|`, and `B₁ ≤ cb`, or `B₁ ≤ hE` with `L ≥ 6`. -/
theorem thread_even_rule_multi (h : EvenThreadIn A R C rs cs m) (hm : 2 ≤ m)
    (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m)) {B₁ B₂ : ℝ} {k : ℕ}
    (hIH₁ : IHBoundD A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁)
    (hIH₂ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂)
    (hB₁ : B₁ ≤ cb [cdeg A R (cs 0), rdeg A C (rs m)] ∨ (3 ≤ m ∧ B₁ ≤ hE))
    (hB₂ : B₂ ≤ hE ^ k)
    (hk : 2 * k ≤ ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)).card +
      ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)).card) :
    IHBoundD A R C cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  have hE1 : (1 : ℝ) ≤ hE := Cut.one_le_hE
  have hn2 : ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)).card +
      ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)).card + 2 ≤
        cdeg A R (cs 0) + rdeg A C (rs m) ∧
      cdeg A R (cs 0) + rdeg A C (rs m) ≤
        ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)).card +
        ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)).card + 4 := by
    by_cases hadj : A (rs m) (cs 0) = 0
    · have c₀ := h.card_N₀ hadj; have cq := h.card_Nq hadj; omega
    · have c₀ := h.card_N₀_adj hadj; have cq := h.card_Nq_adj hadj; omega
  set a := cdeg A R (cs 0) with ha'
  set b := rdeg A C (rs m) with hb'
  set s₀ := (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0) with hs₀
  set sq := (C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0) with hsq
  set n := s₀.card + sq.card with hn
  have hP0 : 0 ≤ (∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j) :=
    mul_nonneg (prod_r_nonneg' _ _) (prod_r_nonneg' _ _)
  have hPle : (∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j) ≤ θ₀ ^ n := by
    rw [hn, pow_add]
    exact mul_le_mul (prod_r_le_finset _ _) (prod_r_le_finset _ _) (prod_r_nonneg' _ _)
      (by positivity)
  have hψ : (ψ a * ψ b)⁻¹ = θ₀ ^ ((a - 3) + (b - 3)) := by
    rw [mul_inv, Cut.ψ_inv_of_ge ha, Cut.ψ_inv_of_ge hb, pow_add]
  have hρ₁0 : 0 ≤ μ⁻¹ ^ (2 * m) * θ⁻¹ ^ (2 * m) * (r a * r b) :=
    mul_nonneg (by positivity) (mul_nonneg (r_pos _).le (r_pos _).le)
  have hρ₂0 : 0 ≤ μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m) / (ψ a * ψ b) *
      ((∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j)) :=
    mul_nonneg (div_nonneg (by positivity) (mul_pos (ψ_pos _) (ψ_pos _)).le) hP0
  have eρ₁ : μ⁻¹ ^ (2 * m) * θ⁻¹ ^ (2 * m) * (r a * r b) =
      (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m * (r a * r b) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  -- the second child's term
  have hX₂ : μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m) / (ψ a * ψ b) *
      ((∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j)) * hE ^ k ≤
      μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m * (θ₀ ^ (n + ((a - 3) + (b - 3))) * hE ^ k) := by
    have e : μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m) / (ψ a * ψ b) *
        ((∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j)) * hE ^ k =
        μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m *
          (((∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j)) *
            (θ₀ ^ ((a - 3) + (b - 3)) * hE ^ k)) := by
      rw [div_eq_mul_inv, hψ, mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [pow_add θ₀ n, mul_assoc (θ₀ ^ n)]
    exact mul_le_mul_of_nonneg_right hPle (by positivity)
  set q := μ⁻¹ ^ 2 * θ⁻¹ ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  set t := (a - 3) + (b - 3) with ht
  set ρ₂ := μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m) / (ψ a * ψ b) *
      ((∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j)) with hρ₂
  have hqm : q ^ m ≤ q ^ 2 := q_pow_le hm
  refine thread_even_rule A rs cs m R C h hIH₁ hIH₂ ?_
  rw [h.Psi_child₁, h.Psi_child₂]
  rcases hB₁ with hB₁ | ⟨hm3, hB₁⟩
  · refine two_child_bound (Psi_pos A R C) hρ₁0 hρ₂0 hB₁ hB₂ ?_
    rw [eρ₁]
    by_cases hlow : a ≤ 3 ∨ b ≤ 3
    · have hcb : cb [a, b] = cStar := by
        rcases hlow with h' | h' <;> simp [cb, h']
      have hrr : r a * r b ≤ θ * θ₀ := by
        rcases hlow with h' | h'
        · rw [r_of_le h']; exact mul_le_mul_of_nonneg_left (r_le_θ₀ b) hθ.le
        · rw [r_of_le h', mul_comm θ]; exact mul_le_mul_of_nonneg_right (r_le_θ₀ a) hθ.le
      have hQ := pow_hE_le_one_mul (e := n + t) hk (by omega) (by omega)
      rw [hcb]
      calc q ^ m * (r a * r b) * cStar + ρ₂ * hE ^ k
          ≤ q ^ 2 * (θ * θ₀ * cStar) + μ⁻¹ ^ 2 * q ^ 2 * (θ₀ ^ 2 * hE) := by
            refine add_le_add ?_ (hX₂.trans ?_)
            · rw [mul_assoc]
              exact mul_le_mul hqm (mul_le_mul_of_nonneg_right hrr hcs.le)
                (mul_nonneg (mul_nonneg (r_pos _).le (r_pos _).le) hcs.le) (by positivity)
            · exact mul_le_mul (mul_le_mul_of_nonneg_left hqm (by positivity)) hQ
                (by positivity) (by positivity)
        _ ≤ cStar := ex_multi_low
    · push_neg at hlow
      have hcb : cb [a, b] = 1 := cb_of_gt _ (by simp; omega)
      have hrr : r a * r b = θ₀ * θ₀ := by rw [r_of_gt hlow.1, r_of_gt hlow.2]
      have hQ := pow_hE_le_six (e := n + t) hk (by omega) (by omega)
      rw [hcb, hrr]
      calc q ^ m * (θ₀ * θ₀) * 1 + ρ₂ * hE ^ k
          ≤ q ^ 2 * (θ₀ * θ₀ * 1) + μ⁻¹ ^ 2 * q ^ 2 * (θ₀ ^ 6 * hE ^ 2) := by
            refine add_le_add ?_ (hX₂.trans ?_)
            · rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right hqm (by positivity)
            · exact mul_le_mul (mul_le_mul_of_nonneg_left hqm (by positivity)) hQ
                (by positivity) (by positivity)
        _ ≤ cStar := ex_multi_high
  · refine two_child_bound (Psi_pos A R C) hρ₁0 hρ₂0 hB₁ hB₂ ?_
    have hqm3 : q ^ m ≤ q ^ 3 := q_pow_le hm3
    have hrr : r a * r b ≤ θ₀ * θ₀ :=
      mul_le_mul (r_le_θ₀ a) (r_le_θ₀ b) (r_pos _).le hθ₀.le
    have hQ := pow_hE_le_one_mul (e := n + t) hk (by omega) (by omega)
    rw [eρ₁]
    calc q ^ m * (r a * r b) * hE + ρ₂ * hE ^ k
        ≤ q ^ 3 * (θ₀ * θ₀ * hE) + μ⁻¹ ^ 2 * q ^ 3 * (θ₀ ^ 2 * hE) := by
          refine add_le_add ?_ (hX₂.trans ?_)
          · rw [mul_assoc]
            exact mul_le_mul hqm3 (mul_le_mul_of_nonneg_right hrr (by linarith))
              (mul_nonneg (mul_nonneg (r_pos _).le (r_pos _).le) (by linarith)) (by positivity)
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hqm3 (by positivity)) hQ
              (by positivity) (by positivity)
      _ ≤ cStar := ex_multi_long


/-! ### From `ABWStepOdd` -/

/-- **P7, odd threads `L ≥ 5`, both children bounded by `hE`** (the margin of
`thread_odd_rule_exc`, `≤ 0.94194`). -/
theorem thread_odd_rule_exc' (h : OddThreadIn A R C rs cs m) (hm : 2 ≤ m)
    (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ cdeg A R (cs (m + 1))) {B₁ B₂ : ℝ}
    (hIH₁ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₁)
    (hIH₂ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs) B₂)
    (hB₁ : B₁ ≤ hE) (hB₂ : B₂ ≤ hE) : IHBoundD A R C cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hcs := cStar_pos
  have hE0 : (0 : ℝ) ≤ hE := by norm_num [hE]
  set s := hE / cStar with hs
  have hscb : ∀ l, hE ≤ s * cb l := fun l => by
    rw [hs, div_mul_eq_mul_div, le_div_iff₀ hcs]
    exact mul_le_mul_of_nonneg_left (cStar_le_cb l) hE0
  refine thread_odd_rule_scaled h hIH₁ hIH₂ (hB₁.trans (hscb _)) (hB₂.trans (hscb _)) ?_
  have l₀ := (length_degList _ (rdeg A C)).trans h.card_N₀
  have lq := (length_degList _ (rdeg A C)).trans h.card_Nq
  have h1 := thread_odd_long 1 _ _ le_rfl ha hb _ _ l₀ lq
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [threadOddFactor_succ]
  have hq : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k ≤ μ⁻¹ ^ 2 * θ⁻¹ ^ 2 := by
    simpa using q_pow_le (l := k) (l₀ := 1) (by omega)
  have hqk : 0 ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k := by positivity
  calc s * ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k * threadOddFactor 1 _ _ _ _)
      ≤ s * ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k * 0.91131) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hqk) (by positivity)
    _ ≤ s * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * 0.91131) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq (by norm_num)) (by positivity)
    _ ≤ 1 := ex_odd


/-! ### From `ABWClosure15` -/

/-- **T2 with one exceptional grandchild.** As `t2_rule`, but one of the two grandchildren of
the inner expansion at `p₀` may have any bound `≤ hE` (an exceptional component `Z`, `h(Z) ≤ hE`,
the rest of the grandchild at most 1); the other is bounded by its class bound. The child `H - P`
is bounded by the inner expansion alone, so its own bound `B₁` is arbitrary. Then
`|det H| ≤ 0.97431 c* Ψ(H)` (`t12_thresh.py`, T2). -/
theorem t2_rule_exc (h : EvenThreadIn A R C rs cs 1) (hadj : A (rs 1) (cs 0) = 0) {u₀ u₁ : ι}
    {w₀ w₁ : κ} (hu : u₀ ≠ u₁) (hw : w₀ ≠ w₁)
    (hN₀ : (R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0) = {u₀, u₁})
    (hNq : (C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0) = {w₀, w₁})
    (hu₀ : A u₀ (cs 0) = 1) (hu₁ : A u₁ (cs 0) = 1)
    (ha : 4 ≤ rdeg A C u₀) (hb : 4 ≤ rdeg A C u₁) (hc : 4 ≤ cdeg A R w₀) (hd : 4 ≤ cdeg A R w₁)
    {B₁ B₂ G₀ G₁ : ℝ}
    (hIH₁ : IHBoundD A (R.erase (rs 0)) (C.erase (cs 1)) B₁)
    (hIH₂ : IHBoundD A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs) B₂)
    (hB₂ : B₂ ≤ cb [rdeg A C u₀, rdeg A C u₁, cdeg A R w₀, cdeg A R w₁])
    (hIH₁₀ : IHBoundD A ((R.erase (rs 0)).erase u₀) ((C.erase (cs 1)).erase (cs 0)) G₀)
    (hIH₁₁ : IHBoundD A ((R.erase (rs 0)).erase u₁) ((C.erase (cs 1)).erase (cs 0)) G₁)
    (hG : (G₀ ≤ cb ([3, rdeg A C u₁] ++
        degList (((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₀ j ≠ 0)) (cdeg A R)) ∧
        G₁ ≤ hE) ∨
      (G₀ ≤ hE ∧ G₁ ≤ cb ([3, rdeg A C u₀] ++
        degList (((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₁ j ≠ 0)) (cdeg A R)))) :
    IHBoundD A R C (0.97431 * cStar) := by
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
  have i1 := IHBoundD.col_two (mem_erase.mpr ⟨hpp, hp₀⟩) hu hN₀' hu₀ hu₁ hIH₁₀ hIH₁₁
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
  have hP := Psi_pos A R C
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  have hr : ∀ d, 0 ≤ r d := fun d => (r_pos d).le
  have gnn : ∀ (z y : ι) (S : Finset κ), 0 ≤ μ⁻¹ ^ 4 / (θ * ψ (rdeg A C z)) * r (rdeg A C y) *
      ∏ j ∈ S, r (cdeg A R j) :=
    fun z y S => mul_nonneg (mul_nonneg (div_nonneg (by positivity)
      (mul_pos hθ (ψ_pos _)).le) (hr _)) (prod_r_nonneg' _ _)
  -- the grandchild factors, normal (with `cb`) and exceptional (bound `hE`)
  have idX : ∀ (z y : ι) (S : Finset κ), μ⁻¹ ^ 4 / (θ * ψ (rdeg A C z)) * r (rdeg A C y) *
      ∏ j ∈ S, r (cdeg A R j) = t2GrandX (rdeg A C z) (rdeg A C y) (degList S (cdeg A R)) := by
    intro z y S
    have hψz := (ψ_pos (rdeg A C z)).ne'
    unfold t2GrandX; rw [prod_degList, ψ_two, ψ_three, r_of_le (le_refl 3)]; field_simp; ring
  have idN : ∀ (z y : ι) (S : Finset κ), μ⁻¹ ^ 4 / (θ * ψ (rdeg A C z)) * r (rdeg A C y) *
      (∏ j ∈ S, r (cdeg A R j)) * cb ([3, rdeg A C y] ++ degList S (cdeg A R)) =
      t2Grand (rdeg A C z) (rdeg A C y) (degList S (cdeg A R)) := by
    intro z y S
    have hψz := (ψ_pos (rdeg A C z)).ne'
    unfold t2Grand; rw [prod_degList, ψ_two, ψ_three, r_of_le (le_refl 3)]; field_simp; ring
  set S₀ := ((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₀ j ≠ 0) with hS₀
  set S₁ := ((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₁ j ≠ 0) with hS₁
  have n0 : μ⁻¹ ^ 4 / (θ * ψ (rdeg A C u₀)) * r (rdeg A C u₁) * (∏ j ∈ S₀, r (cdeg A R j)) *
      cb ([3, rdeg A C u₁] ++ degList S₀ (cdeg A R)) ≤ θ₀ ^ 5 * cStar / (θ * μ ^ 4) := by
    rw [idN]; exact t2Grand_le _ _ ha hb _ la
  have n1 : μ⁻¹ ^ 4 / (θ * ψ (rdeg A C u₁)) * r (rdeg A C u₀) * (∏ j ∈ S₁, r (cdeg A R j)) *
      cb ([3, rdeg A C u₀] ++ degList S₁ (cdeg A R)) ≤ θ₀ ^ 5 * cStar / (θ * μ ^ 4) := by
    rw [idN]; exact t2Grand_le _ _ hb ha _ lb
  have e0 : μ⁻¹ ^ 4 / (θ * ψ (rdeg A C u₀)) * r (rdeg A C u₁) * (∏ j ∈ S₀, r (cdeg A R j)) *
      hE ≤ hE * (θ₀ ^ 5 / (θ * μ ^ 4)) := by
    rw [idX, mul_comm]
    exact mul_le_mul_of_nonneg_left (t2GrandX_le _ _ ha hb _ la) (by norm_num [hE])
  have e1 : μ⁻¹ ^ 4 / (θ * ψ (rdeg A C u₁)) * r (rdeg A C u₀) * (∏ j ∈ S₁, r (cdeg A R j)) *
      hE ≤ hE * (θ₀ ^ 5 / (θ * μ ^ 4)) := by
    rw [idX, mul_comm]
    exact mul_le_mul_of_nonneg_left (t2GrandX_le _ _ hb ha _ lb) (by norm_num [hE])
  have k1 : min B₁ ((G₀ * Psi A ((R.erase (rs 0)).erase u₀) ((C.erase (cs 1)).erase (cs 0)) +
      G₁ * Psi A ((R.erase (rs 0)).erase u₁) ((C.erase (cs 1)).erase (cs 0))) /
        Psi A (R.erase (rs 0)) (C.erase (cs 1))) * Psi A (R.erase (rs 0)) (C.erase (cs 1)) ≤
      (θ₀ ^ 5 * cStar / (θ * μ ^ 4) + hE * (θ₀ ^ 5 / (θ * μ ^ 4))) * Psi A R C := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Psi_pos _ _ _).le).trans ?_
    rw [div_mul_cancel₀ _ (Psi_pos _ _ _).ne', g0, g1]
    rcases hG with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have a0 := bound_mul_le hP.le (gnn u₀ u₁ S₀) h0
      have a1 := bound_mul_le hP.le (gnn u₁ u₀ S₁) h1
      have b0 := mul_le_mul_of_nonneg_right n0 hP.le
      have b1 := mul_le_mul_of_nonneg_right e1 hP.le
      linarith
    · have a0 := bound_mul_le hP.le (gnn u₀ u₁ S₀) h0
      have a1 := bound_mul_le hP.le (gnn u₁ u₀ S₁) h1
      have b0 := mul_le_mul_of_nonneg_right e0 hP.le
      have b1 := mul_le_mul_of_nonneg_right n1 hP.le
      linarith
  have k2 : B₂ * Psi A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs) ≤
      θ₀ ^ 4 / (θ ^ 2 * μ ^ 4) * Psi A R C := by
    rw [c2]
    refine (bound_mul_le hP.le ?_ hB₂).trans (le_of_eq ?_)
    · exact mul_nonneg (div_nonneg (by positivity) (mul_pos (ψ_pos _) (ψ_pos _)).le)
        (mul_nonneg (mul_nonneg (hr _) (hr _)) (mul_nonneg (hr _) (hr _)))
    · rw [r_of_gt (by omega : 3 < rdeg A C u₀), r_of_gt (by omega : 3 < rdeg A C u₁),
        r_of_gt (by omega : 3 < cdeg A R w₀), r_of_gt (by omega : 3 < cdeg A R w₁),
        cb_of_gt _ (by simp; omega), ψ_three]
      field_simp; ring
  have hR1 : R \ (Ico 0 1).image rs = R.erase (rs 0) := sdiff_image_Ico_succ R rs 0
  have hC1 : C \ (Ico 1 (1 + 1)).image cs = C.erase (cs 1) := sdiff_image_Ico_succ C cs 1
  refine thread_even_rule A rs cs 1 R C h (by rw [hR1, hC1]; exact hIH₁.min i1) hIH₂ ?_
  rw [hR1, hC1]
  calc _ ≤ (θ₀ ^ 5 * cStar / (θ * μ ^ 4) + hE * (θ₀ ^ 5 / (θ * μ ^ 4))) * Psi A R C +
        θ₀ ^ 4 / (θ ^ 2 * μ ^ 4) * Psi A R C := by
        rw [one_mul, one_mul]; exact add_le_add k1 k2
    _ = (θ₀ ^ 5 * cStar / (θ * μ ^ 4) + hE * (θ₀ ^ 5 / (θ * μ ^ 4)) +
        θ₀ ^ 4 / (θ ^ 2 * μ ^ 4)) * Psi A R C := by ring
    _ ≤ 0.97431 * cStar * Psi A R C := mul_le_mul_of_nonneg_right t2_exc_closed hP.le

/-- **T1 with exceptional grandchildren.** As `t1_rule`, but in each child one of the two
grandchildren of the inner expansion may have bound `≤ 1.0834` (an exceptional component `Z` with
`h(Z) ≤ 1.0834`, the rest at most 1); the other is bounded by its class bound. Then
`|det H| ≤ c* Ψ(H)` (`t12_thresh.py`, T1). -/
theorem t1_rule_exc (h : OddThreadIn A R C rs cs 0) {u₀ u₁ w₀ w₁ : ι} (hu : u₀ ≠ u₁) (hw : w₀ ≠ w₁)
    (hN₀ : (R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0) = {u₀, u₁})
    (hNq : (R.erase (rs 0)).filter (fun i => A i (cs 1) ≠ 0) = {w₀, w₁})
    (hu₀ : A u₀ (cs 0) = 1) (hu₁ : A u₁ (cs 0) = 1) (hw₀ : A w₀ (cs 1) = 1)
    (hw₁ : A w₁ (cs 1) = 1) (hw₀p : A w₀ (cs 0) = 0) (hw₁p : A w₁ (cs 0) = 0)
    (ha : 2 ≤ rdeg A C u₀) (hb : 2 ≤ rdeg A C u₁) (hc : 2 ≤ rdeg A C w₀) (hd : 2 ≤ rdeg A C w₁)
    (hhigh : 3 ≤ isHigh (rdeg A C u₀) + isHigh (rdeg A C u₁) + isHigh (rdeg A C w₀) +
      isHigh (rdeg A C w₁))
    {B₁ B₂ G₁₀ G₁₁ G₂₀ G₂₁ : ℝ}
    (hIH₁ : IHBoundD A (R.erase (rs 0)) (C.erase (cs 0)) B₁) (hB₁ : B₁ ≤ cStar)
    (hIH₂ : IHBoundD A (R.erase (rs 0)) (C.erase (cs 1)) B₂) (hB₂ : B₂ ≤ cStar)
    (hIH₁₀ : IHBoundD A ((R.erase (rs 0)).erase w₀) ((C.erase (cs 0)).erase (cs 1)) G₁₀)
    (hIH₁₁ : IHBoundD A ((R.erase (rs 0)).erase w₁) ((C.erase (cs 0)).erase (cs 1)) G₁₁)
    (hIH₂₀ : IHBoundD A ((R.erase (rs 0)).erase u₀) ((C.erase (cs 1)).erase (cs 0)) G₂₀)
    (hIH₂₁ : IHBoundD A ((R.erase (rs 0)).erase u₁) ((C.erase (cs 1)).erase (cs 0)) G₂₁)
    (hG₁ : (G₁₀ ≤ cb ([rdeg A C u₀, rdeg A C u₁, rdeg A C w₁] ++
        degList (((C.erase (cs 0)).erase (cs 1)).filter (fun j => A w₀ j ≠ 0)) (cdeg A R)) ∧
        G₁₁ ≤ 1.0834) ∨
      (G₁₀ ≤ 1.0834 ∧ G₁₁ ≤ cb ([rdeg A C u₀, rdeg A C u₁, rdeg A C w₀] ++
        degList (((C.erase (cs 0)).erase (cs 1)).filter (fun j => A w₁ j ≠ 0)) (cdeg A R))))
    (hG₂ : (G₂₀ ≤ cb ([rdeg A C w₀, rdeg A C w₁, rdeg A C u₁] ++
        degList (((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₀ j ≠ 0)) (cdeg A R)) ∧
        G₂₁ ≤ 1.0834) ∨
      (G₂₀ ≤ 1.0834 ∧ G₂₁ ≤ cb ([rdeg A C w₀, rdeg A C w₁, rdeg A C u₀] ++
        degList (((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₁ j ≠ 0)) (cdeg A R)))) :
    IHBoundD A R C cStar := by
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
  have i1 := IHBoundD.col_two (mem_erase.mpr ⟨hpq.symm, hq⟩) hw hNq hw₀ hw₁ hIH₁₀ hIH₁₁
  have i2 := IHBoundD.col_two (mem_erase.mpr ⟨hpq, hp⟩) hu hN₀ hu₀ hu₁ hIH₂₀ hIH₂₁
  -- lengths of the second-neighbour lists
  have la := (length_degList _ (cdeg A R)).trans
    (card_nbr_erase_two A hp (by rw [hu₀]; norm_num) hu₀q)
  have lb := (length_degList _ (cdeg A R)).trans
    (card_nbr_erase_two A hp (by rw [hu₁]; norm_num) hu₁q)
  have lc := (length_degList _ (cdeg A R)).trans
    (card_nbr_erase_two A hq (by rw [hw₀]; norm_num) hw₀p)
  have ld := (length_degList _ (cdeg A R)).trans
    (card_nbr_erase_two A hq (by rw [hw₁]; norm_num) hw₁p)
  have key := t1_exc_le _ _ _ _ hhigh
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
  have idN : ∀ (z n₁ n₂ y : ι) (S : Finset κ), μ⁻¹ ^ 4 / (θ * ψ (rdeg A C z)) *
      (r (rdeg A C n₁) * r (rdeg A C n₂) * r (rdeg A C y)) * (∏ j ∈ S, r (cdeg A R j)) *
      cb ([rdeg A C n₁, rdeg A C n₂, rdeg A C y] ++ degList S (cdeg A R)) =
      t1Grand (rdeg A C n₁) (rdeg A C n₂) (rdeg A C y) (rdeg A C z) (degList S (cdeg A R)) := by
    intro z n₁ n₂ y S
    unfold t1Grand; rw [prod_degList, ψ_two, ψ_three]; ring
  have idX : ∀ (z n₁ n₂ y : ι) (S : Finset κ), μ⁻¹ ^ 4 / (θ * ψ (rdeg A C z)) *
      (r (rdeg A C n₁) * r (rdeg A C n₂) * r (rdeg A C y)) * (∏ j ∈ S, r (cdeg A R j)) =
      t1GrandX (rdeg A C n₁) (rdeg A C n₂) (rdeg A C y) (rdeg A C z) (degList S (cdeg A R)) := by
    intro z n₁ n₂ y S
    unfold t1GrandX; rw [prod_degList, ψ_two, ψ_three]; ring
  -- the inner expansion of a child, with one exceptional grandchild
  have inner : ∀ (z₀ z₁ n₁ n₂ : ι) (S₀ S₁ : Finset κ) (G₀ G₁ : ℝ),
      2 ≤ rdeg A C z₀ → 2 ≤ rdeg A C z₁ →
      (degList S₀ (cdeg A R)).length = rdeg A C z₀ - 1 →
      (degList S₁ (cdeg A R)).length = rdeg A C z₁ - 1 →
      ((G₀ ≤ cb ([rdeg A C n₁, rdeg A C n₂, rdeg A C z₁] ++ degList S₀ (cdeg A R)) ∧
          G₁ ≤ 1.0834) ∨
        (G₀ ≤ 1.0834 ∧ G₁ ≤ cb ([rdeg A C n₁, rdeg A C n₂, rdeg A C z₀] ++
          degList S₁ (cdeg A R)))) →
      G₀ * (Psi A R C * (μ⁻¹ ^ 4 / (θ * ψ (rdeg A C z₀)) *
          (r (rdeg A C n₁) * r (rdeg A C n₂) * r (rdeg A C z₁)) * ∏ j ∈ S₀, r (cdeg A R j))) +
        G₁ * (Psi A R C * (μ⁻¹ ^ 4 / (θ * ψ (rdeg A C z₁)) *
          (r (rdeg A C n₁) * r (rdeg A C n₂) * r (rdeg A C z₀)) * ∏ j ∈ S₁, r (cdeg A R j))) ≤
        t1InX (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁) * Psi A R C := by
    intro z₀ z₁ n₁ n₂ S₀ S₁ G₀ G₁ hz₀ hz₁ l₀ l₁ hG
    have hP0 := Psi_pos A R C
    have c0 : 1.0834 * t1Gx (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₁) (rdeg A C z₀) ≥
        1.0834 * t1GrandX (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₁) (rdeg A C z₀)
          (degList S₀ (cdeg A R)) :=
      mul_le_mul_of_nonneg_left (t1GrandX_le _ _ _ _ hz₀ _ l₀) (by norm_num)
    have c1 : 1.0834 * t1Gx (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁) ≥
        1.0834 * t1GrandX (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁)
          (degList S₁ (cdeg A R)) :=
      mul_le_mul_of_nonneg_left (t1GrandX_le _ _ _ _ hz₁ _ l₁) (by norm_num)
    have d0 := t1Grand_le (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₁) (rdeg A C z₀) hz₀ _ l₀
    have d1 := t1Grand_le (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁) hz₁ _ l₁
    unfold t1InX
    have ρ0 := gnn z₀ n₁ n₂ z₁ S₀
    have ρ1 := gnn z₁ n₁ n₂ z₀ S₁
    rcases hG with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have a0 := bound_mul_le hP0.le ρ0 h0
      have a1 := bound_mul_le hP0.le ρ1 h1
      rw [idN] at a0
      have a1' : μ⁻¹ ^ 4 / (θ * ψ (rdeg A C z₁)) *
          (r (rdeg A C n₁) * r (rdeg A C n₂) * r (rdeg A C z₀)) * (∏ j ∈ S₁, r (cdeg A R j)) *
          1.0834 * Psi A R C ≤
          1.0834 * t1Gx (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁) * Psi A R C := by
        rw [idX]
        calc _ = 1.0834 * t1GrandX (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁)
              (degList S₁ (cdeg A R)) * Psi A R C := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right c1 hP0.le
      have a0' := mul_le_mul_of_nonneg_right d0 hP0.le
      have hm := mul_le_mul_of_nonneg_right (le_max_left
        (t1G (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₁) (rdeg A C z₀) +
          1.0834 * t1Gx (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁))
        (1.0834 * t1Gx (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₁) (rdeg A C z₀) +
          t1G (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁))) hP0.le
      linarith
    · have a0 := bound_mul_le hP0.le ρ0 h0
      have a1 := bound_mul_le hP0.le ρ1 h1
      rw [idN] at a1
      have a0' : μ⁻¹ ^ 4 / (θ * ψ (rdeg A C z₀)) *
          (r (rdeg A C n₁) * r (rdeg A C n₂) * r (rdeg A C z₁)) * (∏ j ∈ S₀, r (cdeg A R j)) *
          1.0834 * Psi A R C ≤
          1.0834 * t1Gx (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₁) (rdeg A C z₀) * Psi A R C := by
        rw [idX]
        calc _ = 1.0834 * t1GrandX (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₁) (rdeg A C z₀)
              (degList S₀ (cdeg A R)) * Psi A R C := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right c0 hP0.le
      have a1' := mul_le_mul_of_nonneg_right d1 hP0.le
      have hm := mul_le_mul_of_nonneg_right (le_max_right
        (t1G (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₁) (rdeg A C z₀) +
          1.0834 * t1Gx (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁))
        (1.0834 * t1Gx (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₁) (rdeg A C z₀) +
          t1G (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁))) hP0.le
      linarith
  have k1 : min B₁ ((G₁₀ * Psi A ((R.erase (rs 0)).erase w₀) ((C.erase (cs 0)).erase (cs 1)) +
      G₁₁ * Psi A ((R.erase (rs 0)).erase w₁) ((C.erase (cs 0)).erase (cs 1))) /
        Psi A (R.erase (rs 0)) (C.erase (cs 0))) * Psi A (R.erase (rs 0)) (C.erase (cs 0)) ≤
      t1ChildX (rdeg A C u₀) (rdeg A C u₁) (rdeg A C w₀) (rdeg A C w₁) * Psi A R C := by
    unfold t1ChildX
    rw [min_mul_of_nonneg _ _ hP.le]
    refine min_mul_le_min (Psi_pos _ _ _) ?_ ?_
    · rw [c1]
      refine (bound_mul_le hP.le (cnn u₀ u₁) hB₁).trans (le_of_eq ?_)
      unfold t1One; rw [cb_cons_of_le (le_refl 3)]; ring
    · rw [div_mul_cancel₀ _ (Psi_pos _ _ _).ne', g10, g11]
      exact inner w₀ w₁ u₀ u₁ _ _ G₁₀ G₁₁ hc hd lc ld hG₁
  have k2 : min B₂ ((G₂₀ * Psi A ((R.erase (rs 0)).erase u₀) ((C.erase (cs 1)).erase (cs 0)) +
      G₂₁ * Psi A ((R.erase (rs 0)).erase u₁) ((C.erase (cs 1)).erase (cs 0))) /
        Psi A (R.erase (rs 0)) (C.erase (cs 1))) * Psi A (R.erase (rs 0)) (C.erase (cs 1)) ≤
      t1ChildX (rdeg A C w₀) (rdeg A C w₁) (rdeg A C u₀) (rdeg A C u₁) * Psi A R C := by
    unfold t1ChildX
    rw [min_mul_of_nonneg _ _ hP.le]
    refine min_mul_le_min (Psi_pos _ _ _) ?_ ?_
    · rw [c2]
      refine (bound_mul_le hP.le (cnn w₀ w₁) hB₂).trans (le_of_eq ?_)
      unfold t1One; rw [cb_cons_of_le (le_refl 3)]; ring
    · rw [div_mul_cancel₀ _ (Psi_pos _ _ _).ne', g20, g21]
      exact inner u₀ u₁ w₀ w₁ _ _ G₂₀ G₂₁ ha hb la lb hG₂
  -- the thread identity with the two-level child bounds
  have hR1 := sdiff_image_Ico_succ R rs 0
  have hC1 := sdiff_image_Ico_succ C cs 0
  have hC2 := sdiff_image_Ico_succ C cs 1
  refine thread_odd_rule A rs cs 0 R C h (by rw [hR1, hC1]; exact hIH₁.min i1)
    (by rw [hR1, hC2]; exact hIH₂.min i2) ?_
  rw [hR1, hC1, hC2]
  calc _ ≤ t1ChildX (rdeg A C u₀) (rdeg A C u₁) (rdeg A C w₀) (rdeg A C w₁) * Psi A R C +
      t1ChildX (rdeg A C w₀) (rdeg A C w₁) (rdeg A C u₀) (rdeg A C u₁) * Psi A R C := by
        rw [one_mul, one_mul]; exact add_le_add k1 k2
    _ = (t1ChildX (rdeg A C u₀) (rdeg A C u₁) (rdeg A C w₀) (rdeg A C w₁) +
      t1ChildX (rdeg A C w₀) (rdeg A C w₁) (rdeg A C u₀) (rdeg A C u₁)) * Psi A R C := by ring
    _ ≤ cStar * Psi A R C := mul_le_mul_of_nonneg_right key hP.le


/-! ### From `ABWStepT1` -/

/-- **T1 with sum-bounded children.** As `t1_rule_exc`, but a child whose two inner neighbours
are high (degree `≥ 4`) has grandchildren with bounds of sum `≤ 2.0591`; the children themselves
are bounded by `c*`. Then `|det H| ≤ c* Ψ(H)`. -/
theorem t1_rule_sum (h : OddThreadIn A R C rs cs 0) {u₀ u₁ w₀ w₁ : ι} (hu : u₀ ≠ u₁)
    (hw : w₀ ≠ w₁)
    (hN₀ : (R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0) = {u₀, u₁})
    (hNq : (R.erase (rs 0)).filter (fun i => A i (cs 1) ≠ 0) = {w₀, w₁})
    (hu₀ : A u₀ (cs 0) = 1) (hu₁ : A u₁ (cs 0) = 1) (hw₀ : A w₀ (cs 1) = 1)
    (hw₁ : A w₁ (cs 1) = 1) (hw₀p : A w₀ (cs 0) = 0) (hw₁p : A w₁ (cs 0) = 0)
    (ha : 2 ≤ rdeg A C u₀) (hb : 2 ≤ rdeg A C u₁) (hc : 2 ≤ rdeg A C w₀) (hd : 2 ≤ rdeg A C w₁)
    (hhigh : 3 ≤ isHigh (rdeg A C u₀) + isHigh (rdeg A C u₁) + isHigh (rdeg A C w₀) +
      isHigh (rdeg A C w₁))
    {B₁ B₂ G₁₀ G₁₁ G₂₀ G₂₁ : ℝ}
    (hIH₁ : IHBoundD A (R.erase (rs 0)) (C.erase (cs 0)) B₁) (hB₁ : B₁ ≤ cStar)
    (hIH₂ : IHBoundD A (R.erase (rs 0)) (C.erase (cs 1)) B₂) (hB₂ : B₂ ≤ cStar)
    (hIH₁₀ : IHBoundD A ((R.erase (rs 0)).erase w₀) ((C.erase (cs 0)).erase (cs 1)) G₁₀)
    (hIH₁₁ : IHBoundD A ((R.erase (rs 0)).erase w₁) ((C.erase (cs 0)).erase (cs 1)) G₁₁)
    (hIH₂₀ : IHBoundD A ((R.erase (rs 0)).erase u₀) ((C.erase (cs 1)).erase (cs 0)) G₂₀)
    (hIH₂₁ : IHBoundD A ((R.erase (rs 0)).erase u₁) ((C.erase (cs 1)).erase (cs 0)) G₂₁)
    (h₁₀ : 0 ≤ G₁₀) (h₁₁ : 0 ≤ G₁₁) (h₂₀ : 0 ≤ G₂₀) (h₂₁ : 0 ≤ G₂₁)
    (hG₁ : 3 < rdeg A C w₀ → 3 < rdeg A C w₁ → G₁₀ + G₁₁ ≤ 2.0591)
    (hG₂ : 3 < rdeg A C u₀ → 3 < rdeg A C u₁ → G₂₀ + G₂₁ ≤ 2.0591) :
    IHBoundD A R C cStar := by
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
  have i1 := IHBoundD.col_two (mem_erase.mpr ⟨hpq.symm, hq⟩) hw hNq hw₀ hw₁ hIH₁₀ hIH₁₁
  have i2 := IHBoundD.col_two (mem_erase.mpr ⟨hpq, hp⟩) hu hN₀ hu₀ hu₁ hIH₂₀ hIH₂₁
  -- lengths of the second-neighbour lists
  have la := (length_degList _ (cdeg A R)).trans
    (card_nbr_erase_two A hp (by rw [hu₀]; norm_num) hu₀q)
  have lb := (length_degList _ (cdeg A R)).trans
    (card_nbr_erase_two A hp (by rw [hu₁]; norm_num) hu₁q)
  have lc := (length_degList _ (cdeg A R)).trans
    (card_nbr_erase_two A hq (by rw [hw₀]; norm_num) hw₀p)
  have ld := (length_degList _ (cdeg A R)).trans
    (card_nbr_erase_two A hq (by rw [hw₁]; norm_num) hw₁p)
  have key := t1_sum_le _ _ _ _ hhigh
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
  have idX : ∀ (z n₁ n₂ y : ι) (S : Finset κ), μ⁻¹ ^ 4 / (θ * ψ (rdeg A C z)) *
      (r (rdeg A C n₁) * r (rdeg A C n₂) * r (rdeg A C y)) * (∏ j ∈ S, r (cdeg A R j)) =
      t1GrandX (rdeg A C n₁) (rdeg A C n₂) (rdeg A C y) (rdeg A C z) (degList S (cdeg A R)) := by
    intro z n₁ n₂ y S
    unfold t1GrandX; rw [prod_degList, ψ_two, ψ_three]; ring
  -- the inner expansion of a child whose inner neighbours are high
  have inner : ∀ (z₀ z₁ n₁ n₂ : ι) (S₀ S₁ : Finset κ) (G₀ G₁ : ℝ),
      2 ≤ rdeg A C z₀ → 2 ≤ rdeg A C z₁ →
      (degList S₀ (cdeg A R)).length = rdeg A C z₀ - 1 →
      (degList S₁ (cdeg A R)).length = rdeg A C z₁ - 1 →
      0 ≤ G₀ → 0 ≤ G₁ → 3 < rdeg A C z₀ → 3 < rdeg A C z₁ → G₀ + G₁ ≤ 2.0591 →
      G₀ * (Psi A R C * (μ⁻¹ ^ 4 / (θ * ψ (rdeg A C z₀)) *
          (r (rdeg A C n₁) * r (rdeg A C n₂) * r (rdeg A C z₁)) * ∏ j ∈ S₀, r (cdeg A R j))) +
        G₁ * (Psi A R C * (μ⁻¹ ^ 4 / (θ * ψ (rdeg A C z₁)) *
          (r (rdeg A C n₁) * r (rdeg A C n₂) * r (rdeg A C z₀)) * ∏ j ∈ S₁, r (cdeg A R j))) ≤
        2.0591 * t1Gx (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁) * Psi A R C := by
    intro z₀ z₁ n₁ n₂ S₀ S₁ G₀ G₁ hz₀ hz₁ l₀ l₁ hG₀ hG₁ hh₀ hh₁ hsum
    have hP0 := Psi_pos A R C
    have hT := t1Gx_nonneg (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁)
    have c0 := t1GrandX_le (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₁) (rdeg A C z₀) hz₀ _ l₀
    rw [t1Gx_swap_high hh₀ hh₁, ← idX z₀ n₁ n₂ z₁ S₀] at c0
    have c1 := t1GrandX_le (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁) hz₁ _ l₁
    rw [← idX z₁ n₁ n₂ z₀ S₁] at c1
    have a0 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c0 hP0.le) hG₀
    have a1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c1 hP0.le) hG₁
    have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hT) hP0.le
    calc _ ≤ G₀ * (Psi A R C * t1Gx (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁)) +
          G₁ * (Psi A R C * t1Gx (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁)) :=
          add_le_add a0 a1
      _ = (G₀ + G₁) * t1Gx (rdeg A C n₁) (rdeg A C n₂) (rdeg A C z₀) (rdeg A C z₁) *
          Psi A R C := by ring
      _ ≤ _ := hs
  have k1 : min B₁ ((G₁₀ * Psi A ((R.erase (rs 0)).erase w₀) ((C.erase (cs 0)).erase (cs 1)) +
      G₁₁ * Psi A ((R.erase (rs 0)).erase w₁) ((C.erase (cs 0)).erase (cs 1))) /
        Psi A (R.erase (rs 0)) (C.erase (cs 0))) * Psi A (R.erase (rs 0)) (C.erase (cs 0)) ≤
      t1ChildS (rdeg A C u₀) (rdeg A C u₁) (rdeg A C w₀) (rdeg A C w₁) * Psi A R C := by
    have one1 : B₁ * Psi A (R.erase (rs 0)) (C.erase (cs 0)) ≤
        t1One (rdeg A C u₀) (rdeg A C u₁) * Psi A R C := by
      rw [c1]
      refine (bound_mul_le hP.le (cnn u₀ u₁) hB₁).trans (le_of_eq ?_)
      unfold t1One; rw [cb_cons_of_le (le_refl 3)]; ring
    unfold t1ChildS
    split_ifs with hcd
    · rw [min_mul_of_nonneg _ _ hP.le]
      refine min_mul_le_min (Psi_pos _ _ _) one1 ?_
      rw [div_mul_cancel₀ _ (Psi_pos _ _ _).ne', g10, g11]
      exact inner w₀ w₁ u₀ u₁ _ _ G₁₀ G₁₁ hc hd lc ld h₁₀ h₁₁ hcd.1 hcd.2 (hG₁ hcd.1 hcd.2)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Psi_pos _ _ _).le).trans one1
  have k2 : min B₂ ((G₂₀ * Psi A ((R.erase (rs 0)).erase u₀) ((C.erase (cs 1)).erase (cs 0)) +
      G₂₁ * Psi A ((R.erase (rs 0)).erase u₁) ((C.erase (cs 1)).erase (cs 0))) /
        Psi A (R.erase (rs 0)) (C.erase (cs 1))) * Psi A (R.erase (rs 0)) (C.erase (cs 1)) ≤
      t1ChildS (rdeg A C w₀) (rdeg A C w₁) (rdeg A C u₀) (rdeg A C u₁) * Psi A R C := by
    have one2 : B₂ * Psi A (R.erase (rs 0)) (C.erase (cs 1)) ≤
        t1One (rdeg A C w₀) (rdeg A C w₁) * Psi A R C := by
      rw [c2]
      refine (bound_mul_le hP.le (cnn w₀ w₁) hB₂).trans (le_of_eq ?_)
      unfold t1One; rw [cb_cons_of_le (le_refl 3)]; ring
    unfold t1ChildS
    split_ifs with hab
    · rw [min_mul_of_nonneg _ _ hP.le]
      refine min_mul_le_min (Psi_pos _ _ _) one2 ?_
      rw [div_mul_cancel₀ _ (Psi_pos _ _ _).ne', g20, g21]
      exact inner u₀ u₁ w₀ w₁ _ _ G₂₀ G₂₁ ha hb la lb h₂₀ h₂₁ hab.1 hab.2 (hG₂ hab.1 hab.2)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Psi_pos _ _ _).le).trans one2
  -- the thread identity with the two-level child bounds
  have hR1 := sdiff_image_Ico_succ R rs 0
  have hC1 := sdiff_image_Ico_succ C cs 0
  have hC2 := sdiff_image_Ico_succ C cs 1
  refine thread_odd_rule A rs cs 0 R C h (by rw [hR1, hC1]; exact hIH₁.min i1)
    (by rw [hR1, hC2]; exact hIH₂.min i2) ?_
  rw [hR1, hC1, hC2]
  calc _ ≤ t1ChildS (rdeg A C u₀) (rdeg A C u₁) (rdeg A C w₀) (rdeg A C w₁) * Psi A R C +
      t1ChildS (rdeg A C w₀) (rdeg A C w₁) (rdeg A C u₀) (rdeg A C u₁) * Psi A R C := by
        rw [one_mul, one_mul]; exact add_le_add k1 k2
    _ = (t1ChildS (rdeg A C u₀) (rdeg A C u₁) (rdeg A C w₀) (rdeg A C w₁) +
      t1ChildS (rdeg A C w₀) (rdeg A C w₁) (rdeg A C u₀) (rdeg A C u₁)) * Psi A R C := by ring
    _ ≤ cStar * Psi A R C := mul_le_mul_of_nonneg_right key hP.le


end Det

end ABW
