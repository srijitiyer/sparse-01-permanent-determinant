import ABWRulesNum

/-!
# Rules for class 𝒞₂ (Milestone 5): vertex expansion and edge averaging

Rule numbering as in `PROOF_general.md` (the docstrings of `ABWArith` use the paper's numbering,
one lower): Q3 = edge averaging at a vertex of degree `≥ 6`; Q4 = vertex expansion at a degree-3
vertex with a neighbour of degree `≥ 4`; Q5 = minimum degree `≥ 4` (degrees 4 and 5 both present,
5-regular, 4-regular with the depth-3 certificate).

**Exceptional components.** The children of the 𝒞₂ rules have minimum degree `≥ 2`. A child bound
`B w ≤ cb l` (resp. `B w ≤ 1` when every affected vertex keeps degree `≥ 3`) says that no component
of the child is exceptional (paper, (E2): no member of `E` can be a component of a child of a
𝒞₂ rule, nor of a descendant in Q5).
-/

open Finset

namespace ABW

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-! ### Vertex expansion (I1) -/

/-- The factor `Ψ(H - v - w) / Ψ(H)` of the child at the edge `vw` (`Psi_erase_pair`). -/
noncomputable def vTerm (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (v : ι) (w : κ) : ℝ :=
  μ⁻¹ ^ 2 / (ψ (rdeg A C v) * ψ (cdeg A R w)) *
    (∏ j ∈ (C.erase w).filter (fun j => A v j ≠ 0), r (cdeg A R j)) *
    ∏ i ∈ (R.erase v).filter (fun i => A i w ≠ 0), r (rdeg A C i)

theorem vTerm_nonneg (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (v : ι) (w : κ) :
    0 ≤ vTerm A R C v w := by
  have := μ_pos
  unfold vTerm
  exact mul_nonneg (mul_nonneg (div_nonneg (by positivity) (mul_pos (ψ_pos _) (ψ_pos _)).le)
    (prod_r_nonneg' _ _)) (prod_r_nonneg' _ _)

/-- **Rule (I1) with the local factor.** Vertex expansion at a row `v` whose edges have weight 1:
`pm(H) = Σ_{w ∼ v} pm(H - v - w)`. If every child satisfies the induction hypothesis with a bound
`B w ≤ β w` and `Σ_w vTerm(w) β(w) ≤ b`, then `pm(H) ≤ b Ψ(H)`. (Columns: transpose,
`IHBound_transpose`.) -/
theorem vertex_rule_num (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (v : ι) (hv : v ∈ R)
    (h1 : ∀ w ∈ C, A v w ≠ 0 → A v w = 1) (B β : κ → ℝ) {b : ℝ}
    (hIH : ∀ w ∈ C.filter (fun w => A v w ≠ 0), IHBound A (R.erase v) (C.erase w) (B w))
    (hB : ∀ w ∈ C.filter (fun w => A v w ≠ 0), B w ≤ β w)
    (hfac : ∑ w ∈ C.filter (fun w => A v w ≠ 0), vTerm A R C v w * β w ≤ b) :
    IHBound A R C b := by
  refine IHBound.of_sum (C.filter (fun w => A v w ≠ 0)) (fun _ => A) (fun _ => R.erase v)
    (fun w => C.erase w) (fun _ => 1) B ?_ (fun _ _ => zero_le_one) hIH ?_
  · rw [permSub_row A hv, ← sum_filter_of_ne (p := fun w => A v w ≠ 0)
      (fun w _ hw => by intro h0; exact hw (by rw [h0, zero_mul]))]
    push_cast
    refine sum_congr rfl fun w hw => ?_
    rw [h1 w (mem_filter.mp hw).1 (mem_filter.mp hw).2]; push_cast; ring
  · have hP := Psi_pos A R C
    calc ∑ w ∈ C.filter (fun w => A v w ≠ 0), 1 * B w * Psi A (R.erase v) (C.erase w)
        = ∑ w ∈ C.filter (fun w => A v w ≠ 0), Psi A R C * (vTerm A R C v w * B w) := by
          refine sum_congr rfl fun w hw => ?_
          obtain ⟨hwC, hA⟩ := mem_filter.mp hw
          rw [Psi_erase_pair A hv hwC hA, vTerm]; ring
      _ ≤ ∑ w ∈ C.filter (fun w => A v w ≠ 0), Psi A R C * (vTerm A R C v w * β w) :=
          sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hB w hw) (vTerm_nonneg _ _ _ _ _)) hP.le
      _ = Psi A R C * ∑ w ∈ C.filter (fun w => A v w ≠ 0), vTerm A R C v w * β w := by
          rw [mul_sum]
      _ ≤ Psi A R C * b := mul_le_mul_of_nonneg_left hfac hP.le
      _ = b * Psi A R C := by ring

/-- The degrees of the other neighbours of the column `w` (besides the row `v`). -/
noncomputable def nbrDeg (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (v : ι) (w : κ) :
    List ℕ :=
  degList ((R.erase v).filter (fun i => A i w ≠ 0)) (rdeg A C)

theorem vTerm_eq_of (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (v : ι) (w : κ)
    {o : Finset κ} (ho : (C.erase w).filter (fun j => A v j ≠ 0) = o) :
    vTerm A R C v w = μ⁻¹ ^ 2 / (ψ (rdeg A C v) * ψ (cdeg A R w)) *
      (∏ j ∈ o, r (cdeg A R j)) * ((nbrDeg A R C v w).map r).prod := by
  rw [vTerm, ho, nbrDeg, prod_degList]

theorem erase_triple_0 {a b c : κ} (hab : a ≠ b) (hac : a ≠ c) :
    ({a, b, c} : Finset κ).erase a = {b, c} := by
  rw [erase_insert]; simp [hab, hac]

theorem erase_triple_1 {a b c : κ} (hab : a ≠ b) (hbc : b ≠ c) :
    ({a, b, c} : Finset κ).erase b = {a, c} := by
  rw [erase_insert_of_ne hab, erase_insert]; simp [hbc]

theorem erase_triple_2 {a b c : κ} (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset κ).erase c = {a, b} := by
  rw [erase_insert_of_ne hac, erase_insert_of_ne hbc, erase_singleton, insert_empty]

/-- **Rule Q4 (degree-3 vertex), with the local factor.** Vertex expansion at a row `v` with
exactly the neighbours `w₀, w₁, w₂`. If the child at `wᵢ` has a bound
`B wᵢ ≤ y · cb (other degrees)` (no exceptional component; `y = 1` for the plain rule, `y < 1`
inside the depth-3 certificate), then `pm(H) ≤ y · q3Factor · Ψ(H)`. -/
theorem q4_rule (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (v : ι) (w₀ w₁ w₂ : κ)
    (hv : v ∈ R) (hN : C.filter (fun w => A v w ≠ 0) = {w₀, w₁, w₂}) (h01 : w₀ ≠ w₁)
    (h02 : w₀ ≠ w₂) (h12 : w₁ ≠ w₂) (h1 : ∀ w ∈ C, A v w ≠ 0 → A v w = 1) {y : ℝ} (B : κ → ℝ)
    (hIH : ∀ w ∈ C.filter (fun w => A v w ≠ 0), IHBound A (R.erase v) (C.erase w) (B w))
    (hB₀ : B w₀ ≤ y * cb ([cdeg A R w₁, cdeg A R w₂] ++ nbrDeg A R C v w₀))
    (hB₁ : B w₁ ≤ y * cb ([cdeg A R w₀, cdeg A R w₂] ++ nbrDeg A R C v w₁))
    (hB₂ : B w₂ ≤ y * cb ([cdeg A R w₀, cdeg A R w₁] ++ nbrDeg A R C v w₂)) :
    IHBound A R C (y * q3Factor (cdeg A R w₀) (cdeg A R w₁) (cdeg A R w₂)
      (nbrDeg A R C v w₀) (nbrDeg A R C v w₁) (nbrDeg A R C v w₂)) := by
  have h3 : rdeg A C v = 3 := by
    unfold rdeg; rw [hN]; exact card_eq_three.mpr ⟨w₀, w₁, w₂, h01, h02, h12, rfl⟩
  refine vertex_rule_num A R C v hv h1 B B hIH (fun _ _ => le_rfl) ?_
  have hw₀ : w₀ ∉ ({w₁, w₂} : Finset κ) := by simp [h01, h02]
  have hw₁ : w₁ ∉ ({w₂} : Finset κ) := by simp [h12]
  rw [hN, sum_insert hw₀, sum_insert hw₁, sum_singleton]
  have o₀ : (C.erase w₀).filter (fun j => A v j ≠ 0) = {w₁, w₂} := by
    rw [filter_erase, hN, erase_triple_0 h01 h02]
  have o₁ : (C.erase w₁).filter (fun j => A v j ≠ 0) = {w₀, w₂} := by
    rw [filter_erase, hN, erase_triple_1 h01 h12]
  have o₂ : (C.erase w₂).filter (fun j => A v j ≠ 0) = {w₀, w₁} := by
    rw [filter_erase, hN, erase_triple_2 h02 h12]
  rw [vTerm_eq_of A R C v w₀ o₀, vTerm_eq_of A R C v w₁ o₁, vTerm_eq_of A R C v w₂ o₂,
    prod_pair h12, prod_pair h02, prod_pair h01, h3]
  have hμ := μ_pos
  have t : ∀ (d d₁ d₂ : ℕ) (N : List ℕ) (Bw : ℝ), Bw ≤ y * cb ([d₁, d₂] ++ N) →
      μ⁻¹ ^ 2 / (ψ 3 * ψ d) * (r d₁ * r d₂) * (N.map r).prod * Bw ≤
        y * q3Term d [d₁, d₂] N := by
    intro d d₁ d₂ N Bw hBw
    have hc : 0 ≤ μ⁻¹ ^ 2 / (ψ 3 * ψ d) * (r d₁ * r d₂) * (N.map r).prod :=
      mul_nonneg (mul_nonneg (div_nonneg (by positivity) (mul_pos (ψ_pos _) (ψ_pos _)).le)
        (mul_nonneg (r_pos _).le (r_pos _).le)) (prod_r_nonneg N)
    calc _ ≤ μ⁻¹ ^ 2 / (ψ 3 * ψ d) * (r d₁ * r d₂) * (N.map r).prod * (y * cb ([d₁, d₂] ++ N)) :=
          mul_le_mul_of_nonneg_left hBw hc
      _ = y * q3Term d [d₁, d₂] N := by
          simp only [q3Term, List.cons_append, List.nil_append, List.map_cons, List.prod_cons]
          ring
  have := add_le_add (add_le_add (t (cdeg A R w₀) _ _ _ _ hB₀) (t (cdeg A R w₁) _ _ _ _ hB₁))
    (t (cdeg A R w₂) _ _ _ _ hB₂)
  calc _ ≤ y * q3Term (cdeg A R w₀) [cdeg A R w₁, cdeg A R w₂] (nbrDeg A R C v w₀) +
        y * q3Term (cdeg A R w₁) [cdeg A R w₀, cdeg A R w₂] (nbrDeg A R C v w₁) +
        y * q3Term (cdeg A R w₂) [cdeg A R w₀, cdeg A R w₁] (nbrDeg A R C v w₂) := by
        linarith
    _ = _ := by unfold q3Factor; ring

omit [DecidableEq κ] in
theorem length_nbrDeg (A : ι → κ → ℕ) {R : Finset ι} (C : Finset κ) {v : ι} {w : κ}
    (hv : v ∈ R) (hA : A v w ≠ 0) : (nbrDeg A R C v w).length = cdeg A R w - 1 := by
  rw [nbrDeg, length_degList, filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hv, hA⟩)]; rfl

/-- **Rule Q4 with Table 2 row Q3 of `ABWArith` (`≤ 0.976021`).** Neighbour degrees
`5 ≥ d₀ ≥ d₁ ≥ d₂ ≥ 3`, `d₀ ≥ 4`; children without exceptional components. -/
theorem q4_rule_row (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (v : ι) (w₀ w₁ w₂ : κ)
    (hv : v ∈ R) (hN : C.filter (fun w => A v w ≠ 0) = {w₀, w₁, w₂}) (h01 : w₀ ≠ w₁)
    (h02 : w₀ ≠ w₂) (h12 : w₁ ≠ w₂) (h1 : ∀ w ∈ C, A v w ≠ 0 → A v w = 1)
    (hd : cdeg A R w₀ ≤ 5 ∧ cdeg A R w₁ ≤ cdeg A R w₀ ∧ cdeg A R w₂ ≤ cdeg A R w₁ ∧
      3 ≤ cdeg A R w₂ ∧ 4 ≤ cdeg A R w₀) {y : ℝ} (hy : 0 ≤ y) (B : κ → ℝ)
    (hIH : ∀ w ∈ C.filter (fun w => A v w ≠ 0), IHBound A (R.erase v) (C.erase w) (B w))
    (hB₀ : B w₀ ≤ y * cb ([cdeg A R w₁, cdeg A R w₂] ++ nbrDeg A R C v w₀))
    (hB₁ : B w₁ ≤ y * cb ([cdeg A R w₀, cdeg A R w₂] ++ nbrDeg A R C v w₁))
    (hB₂ : B w₂ ≤ y * cb ([cdeg A R w₀, cdeg A R w₁] ++ nbrDeg A R C v w₂)) :
    IHBound A R C (y * 0.976021) := by
  have hw : ∀ w ∈ ({w₀, w₁, w₂} : Finset κ), A v w ≠ 0 := fun w hw => by
    rw [← hN] at hw; exact (mem_filter.mp hw).2
  refine (q4_rule A R C v w₀ w₁ w₂ hv hN h01 h02 h12 h1 B hIH hB₀ hB₁ hB₂).mono ?_
  exact mul_le_mul_of_nonneg_left (q3_row _ _ _ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2 _ _ _
    (length_nbrDeg A C hv (hw w₀ (by simp))) (length_nbrDeg A C hv (hw w₁ (by simp)))
    (length_nbrDeg A C hv (hw w₂ (by simp)))) hy

/-! #### Minimum degree `≥ 4` (rule Q5) -/

/-- When every vertex has degree `≥ 4`, the factor of the child at `vw` is
`μ⁻² θ₀^{2 deg v - 4} θ₀^{2 deg w - 4}`. -/
theorem vTerm_high (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ} {v : ι} {w : κ} (hv : v ∈ R)
    (hw : w ∈ C) (hA : A v w ≠ 0) (hminR : ∀ i ∈ R, 4 ≤ rdeg A C i)
    (hminC : ∀ j ∈ C, 4 ≤ cdeg A R j) :
    vTerm A R C v w = μ⁻¹ ^ 2 * θ₀ ^ (2 * rdeg A C v - 4) * θ₀ ^ (2 * cdeg A R w - 4) := by
  have p1 : ∏ j ∈ (C.erase w).filter (fun j => A v j ≠ 0), r (cdeg A R j) =
      θ₀ ^ (rdeg A C v - 1) := by
    rw [prod_congr rfl (fun j hj => r_of_gt (by
      have := hminC j (mem_of_mem_erase (mem_filter.mp hj).1); omega)), prod_const, filter_erase,
      card_erase_of_mem (mem_filter.mpr ⟨hw, hA⟩)]; rfl
  have p2 : ∏ i ∈ (R.erase v).filter (fun i => A i w ≠ 0), r (rdeg A C i) =
      θ₀ ^ (cdeg A R w - 1) := by
    rw [prod_congr rfl (fun i hi => r_of_gt (by
      have := hminR i (mem_of_mem_erase (mem_filter.mp hi).1); omega)), prod_const, filter_erase,
      card_erase_of_mem (mem_filter.mpr ⟨hv, hA⟩)]; rfl
  have ev := θ₀_pow_div_ψ (show 3 ≤ rdeg A C v by have := hminR v hv; omega)
  have ew := θ₀_pow_div_ψ (show 3 ≤ cdeg A R w by have := hminC w hw; omega)
  rw [vTerm, p1, p2, ← ev, ← ew]
  have := ψ_pos (rdeg A C v); have := ψ_pos (cdeg A R w)
  field_simp
  ring

/-- Vertex expansion when every vertex has degree `≥ 4` and every child has bound `≤ X`. -/
theorem vertex_rule_high (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (v : ι) (hv : v ∈ R)
    (h1 : ∀ w ∈ C, A v w ≠ 0 → A v w = 1) (hminR : ∀ i ∈ R, 4 ≤ rdeg A C i)
    (hminC : ∀ j ∈ C, 4 ≤ cdeg A R j) {X : ℝ} (B : κ → ℝ)
    (hIH : ∀ w ∈ C.filter (fun w => A v w ≠ 0), IHBound A (R.erase v) (C.erase w) (B w))
    (hB : ∀ w ∈ C.filter (fun w => A v w ≠ 0), B w ≤ X) :
    IHBound A R C (X * ∑ w ∈ C.filter (fun w => A v w ≠ 0),
      μ⁻¹ ^ 2 * θ₀ ^ (2 * rdeg A C v - 4) * θ₀ ^ (2 * cdeg A R w - 4)) := by
  refine vertex_rule_num A R C v hv h1 B (fun _ => X) hIH hB (le_of_eq ?_)
  rw [mul_sum]
  refine sum_congr rfl fun w hw => ?_
  obtain ⟨hwC, hA⟩ := mem_filter.mp hw
  rw [vTerm_high A hv hwC hA hminR hminC]; ring

/-- **Rule Q5, degrees 4 and 5 both present (Table 2 row Q4 of `ABWArith`, `≤ 0.9893`).**
Expansion at a degree-4 row `v` whose neighbours have degrees 4 or 5, at least one 5; minimum
degree `≥ 4`; children (minimum degree `≥ 3`) without exceptional components (`B w ≤ 1`). -/
theorem q5_rule (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (v : ι) (hv : v ∈ R)
    (h1 : ∀ w ∈ C, A v w ≠ 0 → A v w = 1) (hminR : ∀ i ∈ R, 4 ≤ rdeg A C i)
    (hminC : ∀ j ∈ C, 4 ≤ cdeg A R j) (h4 : rdeg A C v = 4)
    (h45 : ∀ w ∈ C.filter (fun w => A v w ≠ 0), cdeg A R w = 4 ∨ cdeg A R w = 5)
    (h5 : 1 ≤ ((C.filter (fun w => A v w ≠ 0)).filter (fun w => cdeg A R w = 5)).card)
    (B : κ → ℝ)
    (hIH : ∀ w ∈ C.filter (fun w => A v w ≠ 0), IHBound A (R.erase v) (C.erase w) (B w))
    (hB : ∀ w ∈ C.filter (fun w => A v w ≠ 0), B w ≤ 1) :
    IHBound A R C 0.9893 := by
  refine (vertex_rule_high A R C v hv h1 hminR hminC B hIH hB).mono ?_
  set N := C.filter (fun w => A v w ≠ 0) with hNd
  set j := (N.filter (fun w => cdeg A R w = 5)).card with hj
  have hcard : N.card = 4 := h4
  have hsplit := filter_card_add_filter_neg_card_eq_card (s := N) (fun w => cdeg A R w = 5)
  have hj4 : j ≤ 4 := by omega
  have hθ₀ := θ₀_pos
  have e : ∑ w ∈ N, μ⁻¹ ^ 2 * θ₀ ^ (2 * rdeg A C v - 4) * θ₀ ^ (2 * cdeg A R w - 4) =
      ((j : ℝ) * θ₀ ^ 10 + (4 - (j : ℝ)) * θ₀ ^ 8) / μ ^ 2 := by
    rw [h4, sum_congr rfl (g := fun w => if cdeg A R w = 5 then μ⁻¹ ^ 2 * θ₀ ^ 10 else
        μ⁻¹ ^ 2 * θ₀ ^ 8) (fun w hw => by
      rcases h45 w hw with h | h <;> simp only [h] <;> norm_num <;> ring), sum_ite, sum_const,
      sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have : ((N.filter (fun w => ¬ cdeg A R w = 5)).card : ℝ) = 4 - j := by
      have h' : (N.filter (fun w => ¬ cdeg A R w = 5)).card = 4 - j := by omega
      rw [h', Nat.cast_sub hj4]; push_cast; ring
    rw [this, ← hj]
    have := μ_pos
    field_simp
  rw [e, one_mul]
  exact deg_four_five_all j h5 hj4

/-- **Rule Q5, 5-regular (`5/6`).** -/
theorem five_regular_rule (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (v : ι) (hv : v ∈ R)
    (h1 : ∀ w ∈ C, A v w ≠ 0 → A v w = 1) (hR5 : ∀ i ∈ R, rdeg A C i = 5)
    (hC5 : ∀ j ∈ C, cdeg A R j = 5) (B : κ → ℝ)
    (hIH : ∀ w ∈ C.filter (fun w => A v w ≠ 0), IHBound A (R.erase v) (C.erase w) (B w))
    (hB : ∀ w ∈ C.filter (fun w => A v w ≠ 0), B w ≤ 1) :
    IHBound A R C (5 / 6) := by
  have hmR : ∀ i ∈ R, 4 ≤ rdeg A C i := fun i hi => by rw [hR5 i hi]; norm_num
  have hmC : ∀ j ∈ C, 4 ≤ cdeg A R j := fun j hj => by rw [hC5 j hj]; norm_num
  refine (vertex_rule_high A R C v hv h1 hmR hmC B hIH hB).mono (le_of_eq ?_)
  rw [sum_congr rfl (g := fun _ => μ⁻¹ ^ 2 * θ₀ ^ 6 * θ₀ ^ 6) (fun w hw => by
    rw [hR5 v hv, hC5 w (mem_filter.mp hw).1]), sum_const, nsmul_eq_mul,
    show (C.filter (fun w => A v w ≠ 0)).card = 5 from hR5 v hv, ← five_regular]
  have := μ_pos
  field_simp
  ring

/-- **Rule Q5, 4-regular, level 1 of the depth-3 certificate (`≤ 0.99195`).** If every child
`H - v - w` has the bound `X ≤ 0.976021²` — obtained by `q4_rule_row` twice inside the child: at a
vertex that became degree 3 (all its neighbours have degree 4, factor `≤ 0.976021` with
`y = 0.976021`), then at a vertex that became degree 3 in the grandchild (factor `≤ 0.976021`,
`y = 1`, great-grandchildren without exceptional components) — then `pm(H) ≤ 0.99195 Ψ(H)`. -/
theorem four_regular_rule (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (v : ι) (hv : v ∈ R)
    (h1 : ∀ w ∈ C, A v w ≠ 0 → A v w = 1) (hR4 : ∀ i ∈ R, rdeg A C i = 4)
    (hC4 : ∀ j ∈ C, cdeg A R j = 4) {X : ℝ} (hX : X ≤ 0.976021 * 0.976021)
    (B : κ → ℝ)
    (hIH : ∀ w ∈ C.filter (fun w => A v w ≠ 0), IHBound A (R.erase v) (C.erase w) (B w))
    (hB : ∀ w ∈ C.filter (fun w => A v w ≠ 0), B w ≤ X) :
    IHBound A R C 0.99195 := by
  have hmR : ∀ i ∈ R, 4 ≤ rdeg A C i := fun i hi => by rw [hR4 i hi]
  have hmC : ∀ j ∈ C, 4 ≤ cdeg A R j := fun j hj => by rw [hC4 j hj]
  refine (vertex_rule_high A R C v hv h1 hmR hmC B hIH hB).mono ?_
  rw [sum_congr rfl (g := fun _ => μ⁻¹ ^ 2 * θ₀ ^ 4 * θ₀ ^ 4) (fun w hw => by
    rw [hR4 v hv, hC4 w (mem_filter.mp hw).1]), sum_const, nsmul_eq_mul,
    show (C.filter (fun w => A v w ≠ 0)).card = 4 from hR4 v hv]
  have hμ := μ_pos; have hθ₀ := θ₀_pos
  have key := four_regular_depth_three (x := 0.976021) (y := 0.976021) (by norm_num) le_rfl
    (by norm_num) le_rfl
  have e : X * ((4 : ℕ) * (μ⁻¹ ^ 2 * θ₀ ^ 4 * θ₀ ^ 4)) = 4 * θ₀ ^ 8 / μ ^ 2 * X := by
    push_cast; field_simp; ring
  rw [e]
  calc 4 * θ₀ ^ 8 / μ ^ 2 * X ≤ 4 * θ₀ ^ 8 / μ ^ 2 * (0.976021 * 0.976021) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
    _ = 4 * θ₀ ^ 8 / μ ^ 2 * 0.976021 * 0.976021 := by ring
    _ ≤ 0.99195 := key

/-! ### Edge averaging (I2), rule Q3 -/

/-- `H - uw`: the edge `uw` deleted (its weight set to 0). -/
def delEdge (A : ι → κ → ℕ) (u : ι) (w : κ) : ι → κ → ℕ :=
  fun i j => if i = u ∧ j = w then 0 else A i j

theorem permSub_congr {S : Type*} [CommSemiring S] {A A' : ι → κ → S} {R : Finset ι}
    {C : Finset κ} (h : ∀ i ∈ R, ∀ j ∈ C, A i j = A' i j) : permSub A R C = permSub A' R C := by
  unfold permSub
  refine sum_congr rfl fun M hM => prod_congr rfl fun e he => ?_
  have hM' := mem_pms.mp hM
  exact h e.1 (hM'.fst_mem he) e.2 (hM'.snd_mem he)

/-- **Identity (I2), edge averaging.** For a row `u` with neighbourhood `N`,
`(|N| - 1) pm(H) = Σ_{w ∈ N} pm(H - uw)`. -/
theorem permSub_edge_average (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ} {u : ι}
    (hu : u ∈ R) :
    (((C.filter (fun w => A u w ≠ 0)).card : ℝ) - 1) * ((permSub A R C : ℕ) : ℝ) =
      ∑ w ∈ C.filter (fun w => A u w ≠ 0), ((permSub (delEdge A u w) R C : ℕ) : ℝ) := by
  set N := C.filter (fun w => A u w ≠ 0) with hNd
  have hchild : ∀ w ∈ N, ((permSub (delEdge A u w) R C : ℕ) : ℝ) =
      ∑ w' ∈ C, (if w' = w then 0 else (A u w' : ℝ)) *
        ((permSub A (R.erase u) (C.erase w') : ℕ) : ℝ) := by
    intro w _
    rw [permSub_row (delEdge A u w) hu]
    push_cast
    refine sum_congr rfl fun w' _ => ?_
    rw [permSub_congr (A := delEdge A u w) (A' := A) (fun i hi j _ => by
      simp [delEdge, ne_of_mem_erase hi])]
    by_cases e : w' = w <;> simp [delEdge, e]
  rw [sum_congr rfl hchild, sum_comm, permSub_row A hu]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun w' hw' => ?_
  rw [← sum_mul]
  by_cases hA : A u w' = 0
  · simp [hA]
  · have hw'N : w' ∈ N := mem_filter.mpr ⟨hw', hA⟩
    rw [← add_sum_erase N _ hw'N, if_pos rfl, zero_add,
      sum_congr rfl (fun w hw => if_neg (fun e => (ne_of_mem_erase hw) e.symm)), sum_const,
      card_erase_of_mem hw'N, nsmul_eq_mul, Nat.cast_sub (card_pos.mpr ⟨w', hw'N⟩)]
    push_cast; ring

/-- The potential of `H - uw`: both ends lose one edge. -/
theorem Psi_delEdge (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ} {u : ι} {w : κ} (hu : u ∈ R)
    (hw : w ∈ C) (hA : A u w ≠ 0) :
    Psi (delEdge A u w) R C = Psi A R C * (r (rdeg A C u) * r (cdeg A R w)) := by
  have hr : ∀ i, i ≠ u → rdeg (delEdge A u w) C i = rdeg A C i := by
    intro i hi; unfold rdeg; congr 1; apply filter_congr; intro j _; simp [delEdge, hi]
  have hru : rdeg (delEdge A u w) C u = rdeg A C u - 1 := by
    unfold rdeg
    have : C.filter (fun j => delEdge A u w u j ≠ 0) = (C.filter (fun j => A u j ≠ 0)).erase w := by
      ext j; by_cases e : j = w <;> simp [delEdge, e]
    rw [this, card_erase_of_mem (mem_filter.mpr ⟨hw, hA⟩)]
  have hc : ∀ j, j ≠ w → cdeg (delEdge A u w) R j = cdeg A R j := by
    intro j hj; unfold cdeg; congr 1; apply filter_congr; intro i _; simp [delEdge, hj]
  have hcw : cdeg (delEdge A u w) R w = cdeg A R w - 1 := by
    unfold cdeg
    have : R.filter (fun i => delEdge A u w i w ≠ 0) = (R.filter (fun i => A i w ≠ 0)).erase u := by
      ext i; by_cases e : i = u <;> simp [delEdge, e]
    rw [this, card_erase_of_mem (mem_filter.mpr ⟨hu, hA⟩)]
  have hdu : 1 ≤ rdeg A C u := card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, hA⟩⟩
  have hdw : 1 ≤ cdeg A R w := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hA⟩⟩
  have e1 : ∏ i ∈ R.erase u, ψ (rdeg (delEdge A u w) C i) = ∏ i ∈ R.erase u, ψ (rdeg A C i) :=
    prod_congr rfl fun i hi => by rw [hr i (ne_of_mem_erase hi)]
  have e2 : ∏ j ∈ C.erase w, ψ (cdeg (delEdge A u w) R j) = ∏ j ∈ C.erase w, ψ (cdeg A R j) :=
    prod_congr rfl fun j hj => by rw [hc j (ne_of_mem_erase hj)]
  unfold Psi
  rw [← mul_prod_erase R (fun i => ψ (rdeg (delEdge A u w) C i)) hu,
    ← mul_prod_erase R (fun i => ψ (rdeg A C i)) hu,
    ← mul_prod_erase C (fun j => ψ (cdeg (delEdge A u w) R j)) hw,
    ← mul_prod_erase C (fun j => ψ (cdeg A R j)) hw, e1, e2, hru, hcw, ψ_pred hdu, ψ_pred hdw]
  ring

/-- **Rule (I2) with the local factor.** Edge averaging at a row `u` of degree `d ≥ 2`: if every
`H - uw` satisfies the induction hypothesis with bound `B w`, and
`(Σ_w B w r(d) r(deg w)) / (d - 1) ≤ b`, then `pm(H) ≤ b Ψ(H)`. -/
theorem edge_rule (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (u : ι) (hu : u ∈ R)
    (hd : 2 ≤ rdeg A C u) (B : κ → ℝ) {b : ℝ}
    (hIH : ∀ w ∈ C.filter (fun w => A u w ≠ 0), IHBound (delEdge A u w) R C (B w))
    (hfac : (∑ w ∈ C.filter (fun w => A u w ≠ 0), B w * (r (rdeg A C u) * r (cdeg A R w))) /
      ((rdeg A C u : ℝ) - 1) ≤ b) : IHBound A R C b := by
  have hd' : (2 : ℝ) ≤ rdeg A C u := by exact_mod_cast hd
  have hpos : (0 : ℝ) < (rdeg A C u : ℝ) - 1 := by linarith
  have hid := permSub_edge_average A (C := C) hu
  have hP := Psi_pos A R C
  rw [div_le_iff₀ hpos] at hfac
  unfold IHBound
  have key : ((rdeg A C u : ℝ) - 1) * ((permSub A R C : ℕ) : ℝ) ≤
      ((rdeg A C u : ℝ) - 1) * (b * Psi A R C) := by
    rw [show (rdeg A C u : ℝ) = ((C.filter (fun w => A u w ≠ 0)).card : ℝ) from rfl, hid]
    calc ∑ w ∈ C.filter (fun w => A u w ≠ 0), ((permSub (delEdge A u w) R C : ℕ) : ℝ)
        ≤ ∑ w ∈ C.filter (fun w => A u w ≠ 0), B w * Psi (delEdge A u w) R C :=
          sum_le_sum fun w hw => hIH w hw
      _ = (∑ w ∈ C.filter (fun w => A u w ≠ 0), B w * (r (rdeg A C u) * r (cdeg A R w))) *
            Psi A R C := by
          rw [sum_mul]
          refine sum_congr rfl fun w hw => ?_
          rw [Psi_delEdge A hu (mem_filter.mp hw).1 (mem_filter.mp hw).2]; ring
      _ ≤ (b * ((rdeg A C u : ℝ) - 1)) * Psi A R C := mul_le_mul_of_nonneg_right hfac hP.le
      _ = ((C.filter (fun w => A u w ≠ 0)).card - 1) * (b * Psi A R C) := by
          rw [show (rdeg A C u : ℝ) = ((C.filter (fun w => A u w ≠ 0)).card : ℝ) from rfl]; ring
  exact le_of_mul_le_mul_left key hpos

/-- **Rule Q3 (edge averaging at a vertex of degree `d ≥ 6`), Table 2 row Q2 of `ABWArith`
(`≤ 0.9602`).** The child `H - uw` has bound `cb [deg w]` (`c*` if `w` drops to degree 2):
no exceptional components. -/
theorem edge_rule_row (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (u : ι) (hu : u ∈ R)
    (hd : 6 ≤ rdeg A C u) (B : κ → ℝ)
    (hIH : ∀ w ∈ C.filter (fun w => A u w ≠ 0), IHBound (delEdge A u w) R C (B w))
    (hB : ∀ w ∈ C.filter (fun w => A u w ≠ 0), B w ≤ cb [cdeg A R w]) :
    IHBound A R C 0.9602 := by
  refine edge_rule A R C u hu (by omega) B hIH ?_
  set N := C.filter (fun w => A u w ≠ 0) with hNd
  set d := rdeg A C u with hdd
  set k := (N.filter (fun w => cdeg A R w ≤ 3)).card with hk
  have hcard : N.card = d := rfl
  have hsplit := filter_card_add_filter_neg_card_eq_card (s := N) (fun w => cdeg A R w ≤ 3)
  have hkd : k ≤ d := by omega
  have hd' : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hθ₀ := θ₀_pos; have hθ := θ_pos; have hcs := cStar_pos
  have hru : r d = θ₀ := r_of_gt (by omega)
  have hsum : ∑ w ∈ N, B w * (r d * r (cdeg A R w)) ≤
      θ₀ * (k * θ * cStar + ((d : ℝ) - k) * θ₀) := by
    calc ∑ w ∈ N, B w * (r d * r (cdeg A R w))
        ≤ ∑ w ∈ N, θ₀ * (if cdeg A R w ≤ 3 then θ * cStar else θ₀) := by
          refine sum_le_sum fun w hw => ?_
          rw [hru]
          have hb := hB w hw
          by_cases hw3 : cdeg A R w ≤ 3
          · rw [if_pos hw3, r_of_le hw3]
            rw [cb_cons_of_le hw3] at hb
            nlinarith [mul_pos hθ₀ hθ]
          · rw [if_neg hw3, r_of_gt (by omega)]
            rw [cb_of_gt _ (by simp; omega)] at hb
            nlinarith [mul_pos hθ₀ hθ₀]
      _ = θ₀ * (k * θ * cStar + ((d : ℝ) - k) * θ₀) := by
          rw [← mul_sum, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
          have : ((N.filter (fun w => ¬ cdeg A R w ≤ 3)).card : ℝ) = (d : ℝ) - k := by
            have h' : (N.filter (fun w => ¬ cdeg A R w ≤ 3)).card = d - k := by omega
            rw [h', Nat.cast_sub hkd]
          rw [this, ← hk]; ring
  calc (∑ w ∈ N, B w * (r d * r (cdeg A R w))) / ((d : ℝ) - 1)
      ≤ θ₀ * (k * θ * cStar + ((d : ℝ) - k) * θ₀) / ((d : ℝ) - 1) :=
        div_le_div_of_nonneg_right hsum hpos.le
    _ = θ₀ / ((d : ℝ) - 1) * (k * θ * cStar + ((d : ℝ) - k) * θ₀) := by ring
    _ ≤ 0.9602 := edge_average_general d k hd hkd

end ABW
