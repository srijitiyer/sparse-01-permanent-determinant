import ABWDetRules

/-!
# Rule lemmas for `|det|`, second part: class 𝒞₂, bridges with rows, the cubic case (Milestone 5)

The permanent's `ABWRulesQ` and `ABWRulesC` for `|det|`, in the namespace `ABW.Det` with the
permanent's names:
* **Vertex expansion (I1)**: `vertex_rule_num`, `q4_rule`, `q4_rule_row`, `vertex_rule_high`,
  `q5_rule`, `five_regular_rule`, `four_regular_rule`, from the Laplace inequality
  `detAbsSub_le_row`;
* **Edge averaging (I2)**: `edge_rule`, `edge_rule_row`, from `detAbsSub_edge_average`
  (`(d - 1) |det H| ≤ Σ_w |det (H - uw)|`, exact for `det`);
* **Bridges with the Table 2 rows**: `bridge_never_rule_row`, `bridge_never_rule_C6`,
  `bridge_always_rule_row`;
* **Q0**: `cubic_rule` (3-edge-connected) and `cubic_two_cut_rule`, `cubic_two_cut_rule'`
  (2-edge cut), from `detAbsSub_two_cut`:
  `|det G| ≤ |det S| |det T| + |det (S - s - s')| |det (T - t' - t)|`
  (edge expansion at `t's'`, then the two bridge inequalities).

The potentials (`vTerm`, `vTerm_high`, `vTerm_cubic`, `Psi_delEdge`, `Psi_of_degs`,
`Psi_erase_degs`, …) and the rows (`q3_row`, `deg_four_five_all`, `five_regular`,
`four_regular_depth_three`, `edge_average_general`, `bridge_never_used`, `bridge_C6_le`,
`bridge_always_used`, `cut2_val_*`) are the permanent's, imported.

**Use in the determinant proof.** `four_regular_rule` is ported for completeness: the 4-regular
case of the determinant proof goes through the spectral lemma (Milestone 6), since the depth-3
certificate's premise (all level-2 neighbours of degree 4) needs `C₄`-freeness.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

namespace Det

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-! ### Vertex expansion (I1) -/

/-- **The Laplace inequality at a row with weights 1**, as the real `hid` of `IHBoundD.of_sum`. -/
theorem cast_detAbsSub_le_row (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ} {v : ι} (hv : v ∈ R)
    (h1 : ∀ w ∈ C, A v w ≠ 0 → A v w = 1) :
    ((detAbsSub A R C : ℕ) : ℝ) ≤ ∑ w ∈ C.filter (fun w => A v w ≠ 0),
      (fun _ => (1 : ℝ)) w * detAbsSub ((fun _ => A) w) ((fun _ => R.erase v) w)
        ((fun w => C.erase w) w) := by
  have h := (Nat.cast_le (α := ℝ)).mpr (detAbsSub_le_row A (C := C) hv)
  refine h.trans (le_of_eq ?_)
  rw [← sum_filter_of_ne (p := fun w => A v w ≠ 0)
    (fun w _ hw => by intro h0; exact hw (by rw [h0, zero_mul]))]
  push_cast
  refine sum_congr rfl fun w hw => ?_
  rw [h1 w (mem_filter.mp hw).1 (mem_filter.mp hw).2]; push_cast; ring

/-- **Rule (I1) with the local factor** for `|det|`, as `ABW.vertex_rule_num`. -/
theorem vertex_rule_num (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (v : ι) (hv : v ∈ R)
    (h1 : ∀ w ∈ C, A v w ≠ 0 → A v w = 1) (B β : κ → ℝ) {b : ℝ}
    (hIH : ∀ w ∈ C.filter (fun w => A v w ≠ 0), IHBoundD A (R.erase v) (C.erase w) (B w))
    (hB : ∀ w ∈ C.filter (fun w => A v w ≠ 0), B w ≤ β w)
    (hfac : ∑ w ∈ C.filter (fun w => A v w ≠ 0), vTerm A R C v w * β w ≤ b) :
    IHBoundD A R C b := by
  refine IHBoundD.of_sum (C.filter (fun w => A v w ≠ 0)) (fun _ => A) (fun _ => R.erase v)
    (fun w => C.erase w) (fun _ => 1) B (cast_detAbsSub_le_row A hv h1)
    (fun _ _ => zero_le_one) hIH ?_
  have hP := Psi_pos A R C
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

/-- **Rule Q4 (degree-3 vertex), with the local factor** for `|det|`, as `ABW.q4_rule`. -/
theorem q4_rule (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (v : ι) (w₀ w₁ w₂ : κ)
    (hv : v ∈ R) (hN : C.filter (fun w => A v w ≠ 0) = {w₀, w₁, w₂}) (h01 : w₀ ≠ w₁)
    (h02 : w₀ ≠ w₂) (h12 : w₁ ≠ w₂) (h1 : ∀ w ∈ C, A v w ≠ 0 → A v w = 1) {y : ℝ} (B : κ → ℝ)
    (hIH : ∀ w ∈ C.filter (fun w => A v w ≠ 0), IHBoundD A (R.erase v) (C.erase w) (B w))
    (hB₀ : B w₀ ≤ y * cb ([cdeg A R w₁, cdeg A R w₂] ++ nbrDeg A R C v w₀))
    (hB₁ : B w₁ ≤ y * cb ([cdeg A R w₀, cdeg A R w₂] ++ nbrDeg A R C v w₁))
    (hB₂ : B w₂ ≤ y * cb ([cdeg A R w₀, cdeg A R w₁] ++ nbrDeg A R C v w₂)) :
    IHBoundD A R C (y * q3Factor (cdeg A R w₀) (cdeg A R w₁) (cdeg A R w₂)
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

/-- **Rule Q4 with Table 2 row Q3 (`≤ 0.976021`)** for `|det|`, as `ABW.q4_rule_row`. -/
theorem q4_rule_row (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (v : ι) (w₀ w₁ w₂ : κ)
    (hv : v ∈ R) (hN : C.filter (fun w => A v w ≠ 0) = {w₀, w₁, w₂}) (h01 : w₀ ≠ w₁)
    (h02 : w₀ ≠ w₂) (h12 : w₁ ≠ w₂) (h1 : ∀ w ∈ C, A v w ≠ 0 → A v w = 1)
    (hd : cdeg A R w₀ ≤ 5 ∧ cdeg A R w₁ ≤ cdeg A R w₀ ∧ cdeg A R w₂ ≤ cdeg A R w₁ ∧
      3 ≤ cdeg A R w₂ ∧ 4 ≤ cdeg A R w₀) {y : ℝ} (hy : 0 ≤ y) (B : κ → ℝ)
    (hIH : ∀ w ∈ C.filter (fun w => A v w ≠ 0), IHBoundD A (R.erase v) (C.erase w) (B w))
    (hB₀ : B w₀ ≤ y * cb ([cdeg A R w₁, cdeg A R w₂] ++ nbrDeg A R C v w₀))
    (hB₁ : B w₁ ≤ y * cb ([cdeg A R w₀, cdeg A R w₂] ++ nbrDeg A R C v w₁))
    (hB₂ : B w₂ ≤ y * cb ([cdeg A R w₀, cdeg A R w₁] ++ nbrDeg A R C v w₂)) :
    IHBoundD A R C (y * 0.976021) := by
  have hw : ∀ w ∈ ({w₀, w₁, w₂} : Finset κ), A v w ≠ 0 := fun w hw => by
    rw [← hN] at hw; exact (mem_filter.mp hw).2
  refine (q4_rule A R C v w₀ w₁ w₂ hv hN h01 h02 h12 h1 B hIH hB₀ hB₁ hB₂).mono ?_
  exact mul_le_mul_of_nonneg_left (q3_row _ _ _ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2 _ _ _
    (length_nbrDeg A C hv (hw w₀ (by simp))) (length_nbrDeg A C hv (hw w₁ (by simp)))
    (length_nbrDeg A C hv (hw w₂ (by simp)))) hy

/-! #### Minimum degree `≥ 4` (rule Q5) -/

/-- Vertex expansion when every vertex has degree `≥ 4` and every child has bound `≤ X`, for `|det|`
(as `ABW.vertex_rule_high`). -/
theorem vertex_rule_high (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (v : ι) (hv : v ∈ R)
    (h1 : ∀ w ∈ C, A v w ≠ 0 → A v w = 1) (hminR : ∀ i ∈ R, 4 ≤ rdeg A C i)
    (hminC : ∀ j ∈ C, 4 ≤ cdeg A R j) {X : ℝ} (B : κ → ℝ)
    (hIH : ∀ w ∈ C.filter (fun w => A v w ≠ 0), IHBoundD A (R.erase v) (C.erase w) (B w))
    (hB : ∀ w ∈ C.filter (fun w => A v w ≠ 0), B w ≤ X) :
    IHBoundD A R C (X * ∑ w ∈ C.filter (fun w => A v w ≠ 0),
      μ⁻¹ ^ 2 * θ₀ ^ (2 * rdeg A C v - 4) * θ₀ ^ (2 * cdeg A R w - 4)) := by
  refine vertex_rule_num A R C v hv h1 B (fun _ => X) hIH hB (le_of_eq ?_)
  rw [mul_sum]
  refine sum_congr rfl fun w hw => ?_
  obtain ⟨hwC, hA⟩ := mem_filter.mp hw
  rw [vTerm_high A hv hwC hA hminR hminC]; ring

/-- **Rule Q5, degrees 4 and 5 both present (`≤ 0.9893`)** for `|det|`, as `ABW.q5_rule`. -/
theorem q5_rule (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (v : ι) (hv : v ∈ R)
    (h1 : ∀ w ∈ C, A v w ≠ 0 → A v w = 1) (hminR : ∀ i ∈ R, 4 ≤ rdeg A C i)
    (hminC : ∀ j ∈ C, 4 ≤ cdeg A R j) (h4 : rdeg A C v = 4)
    (h45 : ∀ w ∈ C.filter (fun w => A v w ≠ 0), cdeg A R w = 4 ∨ cdeg A R w = 5)
    (h5 : 1 ≤ ((C.filter (fun w => A v w ≠ 0)).filter (fun w => cdeg A R w = 5)).card)
    (B : κ → ℝ)
    (hIH : ∀ w ∈ C.filter (fun w => A v w ≠ 0), IHBoundD A (R.erase v) (C.erase w) (B w))
    (hB : ∀ w ∈ C.filter (fun w => A v w ≠ 0), B w ≤ 1) :
    IHBoundD A R C 0.9893 := by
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

/-- **Rule Q5, 5-regular (`5/6`)** for `|det|`, as `ABW.five_regular_rule`. -/
theorem five_regular_rule (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (v : ι) (hv : v ∈ R)
    (h1 : ∀ w ∈ C, A v w ≠ 0 → A v w = 1) (hR5 : ∀ i ∈ R, rdeg A C i = 5)
    (hC5 : ∀ j ∈ C, cdeg A R j = 5) (B : κ → ℝ)
    (hIH : ∀ w ∈ C.filter (fun w => A v w ≠ 0), IHBoundD A (R.erase v) (C.erase w) (B w))
    (hB : ∀ w ∈ C.filter (fun w => A v w ≠ 0), B w ≤ 1) :
    IHBoundD A R C (5 / 6) := by
  have hmR : ∀ i ∈ R, 4 ≤ rdeg A C i := fun i hi => by rw [hR5 i hi]; norm_num
  have hmC : ∀ j ∈ C, 4 ≤ cdeg A R j := fun j hj => by rw [hC5 j hj]; norm_num
  refine (vertex_rule_high A R C v hv h1 hmR hmC B hIH hB).mono (le_of_eq ?_)
  rw [sum_congr rfl (g := fun _ => μ⁻¹ ^ 2 * θ₀ ^ 6 * θ₀ ^ 6) (fun w hw => by
    rw [hR5 v hv, hC5 w (mem_filter.mp hw).1]), sum_const, nsmul_eq_mul,
    show (C.filter (fun w => A v w ≠ 0)).card = 5 from hR5 v hv, ← five_regular]
  have := μ_pos
  field_simp
  ring

/-- **Rule Q5, 4-regular, level 1 of the depth-3 certificate (`≤ 0.99195`)** for `|det|`, as
`ABW.four_regular_rule`. (Not used by the determinant proof: see the module docstring.) -/
theorem four_regular_rule (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (v : ι) (hv : v ∈ R)
    (h1 : ∀ w ∈ C, A v w ≠ 0 → A v w = 1) (hR4 : ∀ i ∈ R, rdeg A C i = 4)
    (hC4 : ∀ j ∈ C, cdeg A R j = 4) {X : ℝ} (hX : X ≤ 0.976021 * 0.976021)
    (B : κ → ℝ)
    (hIH : ∀ w ∈ C.filter (fun w => A v w ≠ 0), IHBoundD A (R.erase v) (C.erase w) (B w))
    (hB : ∀ w ∈ C.filter (fun w => A v w ≠ 0), B w ≤ X) :
    IHBoundD A R C 0.99195 := by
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

/-- **Edge averaging for `|det|`, over the reals**: for a row `u` of degree `d ≥ 1`,
`(d - 1) |det H| ≤ Σ_{w ∼ u} |det (H - uw)|` (`detAbsSub_edge_average`). -/
theorem cast_detAbsSub_edge_average (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ} {u : ι}
    (hu : u ∈ R) (hd : 1 ≤ rdeg A C u) :
    ((rdeg A C u : ℝ) - 1) * ((detAbsSub A R C : ℕ) : ℝ) ≤
      ∑ w ∈ C.filter (fun w => A u w ≠ 0), ((detAbsSub (delEdge A u w) R C : ℕ) : ℝ) := by
  have h := (Nat.cast_le (α := ℝ)).mpr (detAbsSub_edge_average A (C := C) hu)
  push_cast [Nat.cast_sub (show 1 ≤ (C.filter fun w => A u w ≠ 0).card from hd)] at h
  exact h

/-- **Rule (I2) with the local factor** for `|det|`, as `ABW.edge_rule`. -/
theorem edge_rule (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (u : ι) (hu : u ∈ R)
    (hd : 2 ≤ rdeg A C u) (B : κ → ℝ) {b : ℝ}
    (hIH : ∀ w ∈ C.filter (fun w => A u w ≠ 0), IHBoundD (delEdge A u w) R C (B w))
    (hfac : (∑ w ∈ C.filter (fun w => A u w ≠ 0), B w * (r (rdeg A C u) * r (cdeg A R w))) /
      ((rdeg A C u : ℝ) - 1) ≤ b) : IHBoundD A R C b := by
  have hd' : (2 : ℝ) ≤ rdeg A C u := by exact_mod_cast hd
  have hpos : (0 : ℝ) < (rdeg A C u : ℝ) - 1 := by linarith
  have hid := cast_detAbsSub_edge_average A (C := C) hu (by omega)
  have hP := Psi_pos A R C
  rw [div_le_iff₀ hpos] at hfac
  unfold IHBoundD
  have key : ((rdeg A C u : ℝ) - 1) * ((detAbsSub A R C : ℕ) : ℝ) ≤
      ((rdeg A C u : ℝ) - 1) * (b * Psi A R C) := by
    calc ((rdeg A C u : ℝ) - 1) * ((detAbsSub A R C : ℕ) : ℝ)
        ≤ ∑ w ∈ C.filter (fun w => A u w ≠ 0), ((detAbsSub (delEdge A u w) R C : ℕ) : ℝ) := hid
      _ ≤ ∑ w ∈ C.filter (fun w => A u w ≠ 0), B w * Psi (delEdge A u w) R C :=
          sum_le_sum fun w hw => hIH w hw
      _ = (∑ w ∈ C.filter (fun w => A u w ≠ 0), B w * (r (rdeg A C u) * r (cdeg A R w))) *
            Psi A R C := by
          rw [sum_mul]
          refine sum_congr rfl fun w hw => ?_
          rw [Psi_delEdge A hu (mem_filter.mp hw).1 (mem_filter.mp hw).2]; ring
      _ ≤ (b * ((rdeg A C u : ℝ) - 1)) * Psi A R C := mul_le_mul_of_nonneg_right hfac hP.le
      _ = ((rdeg A C u : ℝ) - 1) * (b * Psi A R C) := by ring
  exact le_of_mul_le_mul_left key hpos

/-- **Rule Q3 (edge averaging at a vertex of degree `d ≥ 6`, `≤ 0.9602`)** for `|det|`, as
`ABW.edge_rule_row`. -/
theorem edge_rule_row (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (u : ι) (hu : u ∈ R)
    (hd : 6 ≤ rdeg A C u) (B : κ → ℝ)
    (hIH : ∀ w ∈ C.filter (fun w => A u w ≠ 0), IHBoundD (delEdge A u w) R C (B w))
    (hB : ∀ w ∈ C.filter (fun w => A u w ≠ 0), B w ≤ cb [cdeg A R w]) :
    IHBoundD A R C 0.9602 := by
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

/-! ### Bridges with the Table 2 rows (`ABWRulesC`) -/

/-- **P3, bridge never used, Table 2 (`≤ 0.80015 b(H)`)** for `|det|`, as
`ABW.bridge_never_rule_row`. -/
theorem bridge_never_rule_row (A : ι → κ → ℕ) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) {s : ι} {t : κ} (hs : s ∈ RS) (ht : t ∈ CT)
    (hst : A s t = 1) (h1 : ∀ i ∈ RS, ∀ j ∈ CT, (i, j) ≠ (s, t) → A i j = 0)
    (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0) (hbal : RS.card = CS.card)
    {BS BT bS bT bH : ℝ} (hBS0 : 0 ≤ BS) (hBT0 : 0 ≤ BT) (hBS : BS ≤ bS) (hBT : BT ≤ bT)
    (hbS : bS = cStar ∨ bS = 1) (hbT : bT = cStar ∨ bT = 1) (hbH : bH = cStar ∨ bH = 1)
    (hlow : bH = cStar → bS = cStar ∨ bT = cStar)
    (hS : IHBoundD A RS CS BS) (hT : IHBoundD A RT CT BT) :
    IHBoundD A (RS ∪ RT) (CS ∪ CT) (0.80015 * bH) := by
  refine bridge_never_rule A hR hC hs ht hst h1 h2 hbal hBS0 hS hT ?_
  have hbS0 : 0 ≤ bS := hBS0.trans hBS
  have hr := mul_nonneg (r_pos (rdeg A (CS ∪ CT) s)).le (r_pos (cdeg A (RS ∪ RT) t)).le
  calc r (rdeg A (CS ∪ CT) s) * r (cdeg A (RS ∪ RT) t) * (BS * BT)
      ≤ r (rdeg A (CS ∪ CT) s) * r (cdeg A (RS ∪ RT) t) * (bS * bT) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hBS hBT hBT0 hbS0) hr
    _ = r (rdeg A (CS ∪ CT) s) * r (cdeg A (RS ∪ RT) t) * bS * bT := by ring
    _ ≤ 0.80015 * bH := bridge_never_used _ _ bS bT bH hbS hbT hbH hlow

/-- **P3, bridge never used, with an exceptional `C₆` side (`≤ 0.99212 c*`)** for `|det|`, as
`ABW.bridge_never_rule_C6` (`h_det(C₆) = h(C₆)`). -/
theorem bridge_never_rule_C6 (A : ι → κ → ℕ) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) {s : ι} {t : κ} (hs : s ∈ RS) (ht : t ∈ CT)
    (hst : A s t = 1) (h1 : ∀ i ∈ RS, ∀ j ∈ CT, (i, j) ≠ (s, t) → A i j = 0)
    (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0) (hbal : RS.card = CS.card)
    (hds : rdeg A (CS ∪ CT) s = 3) {BS BT : ℝ} (hBS0 : 0 ≤ BS) (hBT0 : 0 ≤ BT)
    (hBS : BS ≤ hRatio E02) (hBT : BT ≤ 1)
    (hS : IHBoundD A RS CS BS) (hT : IHBoundD A RT CT BT) :
    IHBoundD A (RS ∪ RT) (CS ∪ CT) (0.99212 * cStar) := by
  refine bridge_never_rule A hR hC hs ht hst h1 h2 hbal hBS0 hS hT ?_
  have hθ := θ_pos; have hθ₀ := θ₀_pos
  rw [hds, r_of_le (le_refl 3)]
  have hrt : r (cdeg A (RS ∪ RT) t) ≤ θ₀ := r_le_θ₀ _
  have hrt0 := (r_pos (cdeg A (RS ∪ RT) t)).le
  have hh0 : 0 ≤ hRatio E02 := hBS0.trans hBS
  calc θ * r (cdeg A (RS ∪ RT) t) * (BS * BT) ≤ θ * θ₀ * (hRatio E02 * 1) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hrt hθ.le) (mul_le_mul hBS hBT hBT0 hh0)
          (mul_nonneg hBS0 hBT0) (by positivity)
    _ = θ * θ₀ * hRatio E02 := by ring
    _ ≤ 0.99212 * cStar := bridge_C6_le

/-- **P3, bridge always used, Table 2 (`≤ 0.91231 c*`)** for `|det|`, as
`ABW.bridge_always_rule_row`. -/
theorem bridge_always_rule_row (A : ι → κ → ℕ) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) {s : ι} {t : κ} (hs : s ∈ RS) (ht : t ∈ CT)
    (hst : A s t = 1) (h1 : ∀ i ∈ RS, ∀ j ∈ CT, (i, j) ≠ (s, t) → A i j = 0)
    (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0) (hunb : RS.card = CS.card + 1)
    (hds : 2 ≤ rdeg A (CS ∪ CT) s) (hdt : 2 ≤ cdeg A (RS ∪ RT) t)
    {BS BT : ℝ} (hBS0 : 0 ≤ BS) (hBT0 : 0 ≤ BT)
    (hBS : BS ≤ hE ^ (rdeg A (CS ∪ CT) s - 1)) (hBT : BT ≤ hE ^ (cdeg A (RS ∪ RT) t - 1))
    (hS : IHBoundD A (RS.erase s) CS BS) (hT : IHBoundD A RT (CT.erase t) BT) :
    IHBoundD A (RS ∪ RT) (CS ∪ CT) (0.91231 * cStar) := by
  refine bridge_always_rule A hR hC hs ht hst h1 h2 hunb hBS0 hS hT ?_
  have hsR : s ∈ RS ∪ RT := mem_union_left RT hs
  have htC : t ∈ CS ∪ CT := mem_union_right CS ht
  have hA : A s t ≠ 0 := by rw [hst]; norm_num
  have ls : (degList (((CS ∪ CT).erase t).filter (fun j => A s j ≠ 0)) (cdeg A (RS ∪ RT))).length =
      rdeg A (CS ∪ CT) s - 1 := by
    rw [length_degList, filter_erase, card_erase_of_mem (mem_filter.mpr ⟨htC, hA⟩)]; rfl
  have lt : (degList (((RS ∪ RT).erase s).filter (fun i => A i t ≠ 0)) (rdeg A (CS ∪ CT))).length =
      cdeg A (RS ∪ RT) t - 1 := by
    rw [length_degList, filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hsR, hA⟩)]; rfl
  have key := bridge_always_used _ _ hds hdt _ _ ls lt BS BT hBS0 hBS hBT0 hBT
  unfold bridgeUsedFactor at key
  rw [prod_degList, prod_degList, div_le_iff₀ cStar_pos] at key
  calc _ = μ⁻¹ ^ 2 / (ψ (rdeg A (CS ∪ CT) s) * ψ (cdeg A (RS ∪ RT) t)) *
        (∏ x ∈ ((CS ∪ CT).erase t).filter (fun j => A s j ≠ 0), r (cdeg A (RS ∪ RT) x)) *
        (∏ x ∈ ((RS ∪ RT).erase s).filter (fun i => A i t ≠ 0), r (rdeg A (CS ∪ CT) x)) *
          BS * BT := by ring
    _ ≤ 0.91231 * cStar := key

/-! ### The cubic case (Q0) -/

/-- **Q0, `G` cubic and 3-edge-connected** for `|det|`, as `ABW.cubic_rule`: three children with
bounds `≤ c*` give `|det G| ≤ 3 μ⁻² θ⁴ c* Ψ(G) = Ψ(G)`. -/
theorem cubic_rule (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (u : ι) (hu : u ∈ R)
    (h1 : ∀ w ∈ C, A u w ≠ 0 → A u w = 1) (hR3 : ∀ i ∈ R, rdeg A C i = 3)
    (hC3 : ∀ j ∈ C, cdeg A R j = 3) (B : κ → ℝ)
    (hIH : ∀ w ∈ C.filter (fun w => A u w ≠ 0), IHBoundD A (R.erase u) (C.erase w) (B w))
    (hB : ∀ w ∈ C.filter (fun w => A u w ≠ 0), B w ≤ cStar) :
    IHBoundD A R C 1 := by
  refine vertex_rule_num A R C u hu h1 B (fun _ => cStar) hIH hB (le_of_eq ?_)
  rw [sum_congr rfl (g := fun _ => μ⁻¹ ^ 2 * θ ^ 4 * cStar) (fun w hw => by
      rw [vTerm_cubic A hu (mem_filter.mp hw).1 (mem_filter.mp hw).2 hR3 hC3]),
    sum_const, nsmul_eq_mul, show (C.filter (fun w => A u w ≠ 0)).card = 3 from hR3 u hu, cStar]
  have := μ_pos; have := θ_pos
  push_cast
  field_simp

/-- **The 2-edge-cut inequality** (Q0): with the cut edges `s t` (`s ∈ RS`, `t ∈ CT`) and `t' s'`
(`t' ∈ RT`, `s' ∈ CS`) and balanced sides,
`|det G| ≤ |det S| |det T| + |det (S - s - s')| |det (T - t' - t)|`. Edge expansion at `t's'`
(`detAbsSub_le_edge`); `G - t's'` has the single cut edge `st` with balanced sides
(`detAbsSub_bridge_never`), and `G - t' - s'` has it with an unbalanced side
(`detAbsSub_bridge_always`). -/
theorem detAbsSub_two_cut (A : ι → κ → ℕ) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) {s t' : ι} {t s' : κ} (hs : s ∈ RS)
    (ht' : t' ∈ RT) (ht : t ∈ CT) (hs' : s' ∈ CS) (hst : A s t = 1) (hts : A t' s' = 1)
    (h1 : ∀ i ∈ RS, ∀ j ∈ CT, (i, j) ≠ (s, t) → A i j = 0)
    (h2 : ∀ i ∈ RT, ∀ j ∈ CS, (i, j) ≠ (t', s') → A i j = 0) (hbal : RS.card = CS.card) :
    detAbsSub A (RS ∪ RT) (CS ∪ CT) ≤ detAbsSub A RS CS * detAbsSub A RT CT +
      detAbsSub A (RS.erase s) (CS.erase s') * detAbsSub A (RT.erase t') (CT.erase t) := by
  have ht'S : t' ∉ RS := disjoint_right.mp hR ht'
  have hs'T : s' ∉ CT := disjoint_left.mp hC hs'
  refine (detAbsSub_le_edge A (mem_union_right RS ht') (mem_union_left CT hs')).trans ?_
  rw [hts, one_mul]
  refine add_le_add ?_ ?_
  · refine (detAbsSub_bridge_never (delEdge A t' s') hR hC hs ht
      (fun i hi j hj hne => by
        simp only [delEdge, show i ≠ t' from fun e => ht'S (e ▸ hi), false_and, if_false]
        exact h1 i hi j hj hne)
      (fun i hi j hj => by
        by_cases e : i = t' ∧ j = s'
        · simp [delEdge, e]
        · simp only [delEdge, e, if_false]
          exact h2 i hi j hj (fun h => e (Prod.mk_inj.mp h)))
      hbal).trans (le_of_eq ?_)
    rw [detAbsSub_congr (A := delEdge A t' s') (A' := A) (R := RS) (C := CS)
        (fun i hi j _ => by simp [delEdge, show i ≠ t' from fun e => ht'S (e ▸ hi)]),
      detAbsSub_congr (A := delEdge A t' s') (A' := A) (R := RT) (C := CT)
        (fun i _ j hj => by simp [delEdge, show j ≠ s' from fun e => hs'T (e ▸ hj)])]
  · have eR : (RS ∪ RT).erase t' = RS ∪ RT.erase t' := by
      rw [erase_union_distrib, erase_eq_of_not_mem ht'S]
    have eC : (CS ∪ CT).erase s' = CS.erase s' ∪ CT := by
      rw [erase_union_distrib, erase_eq_of_not_mem hs'T]
    rw [eR, eC]
    refine (detAbsSub_bridge_always A (hR.mono_right (erase_subset _ _))
      (hC.mono_left (erase_subset _ _)) hs ht h1
      (fun i hi j hj => h2 i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)
        (fun h => ne_of_mem_erase hi (Prod.mk_inj.mp h).1))
      (by rw [card_erase_of_mem hs', hbal]; have := card_pos.mpr ⟨s', hs'⟩; omega)).trans
      (le_of_eq ?_)
    rw [hst, one_mul]

/-- **Q0, `G` cubic with a 2-edge cut (`|det G| ≤ 0.645 Ψ(G)`)** for `|det|`, as
`ABW.cubic_two_cut_rule`. -/
theorem cubic_two_cut_rule (A : ι → κ → ℕ) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) {s t' : ι} {t s' : κ} (hs : s ∈ RS)
    (ht' : t' ∈ RT) (ht : t ∈ CT) (hs' : s' ∈ CS) (hst : A s t = 1) (hts : A t' s' = 1)
    (h1 : ∀ i ∈ RS, ∀ j ∈ CT, (i, j) ≠ (s, t) → A i j = 0)
    (h2 : ∀ i ∈ RT, ∀ j ∈ CS, (i, j) ≠ (t', s') → A i j = 0) (hbal : RS.card = CS.card)
    (hR3 : ∀ i ∈ RS ∪ RT, rdeg A (CS ∪ CT) i = 3) (hC3 : ∀ j ∈ CS ∪ CT, cdeg A (RS ∪ RT) j = 3)
    (hdS : ∀ i ∈ RS, rdeg A CS i = if i = s then 2 else 3)
    (hdS' : ∀ j ∈ CS, cdeg A RS j = if j = s' then 2 else 3)
    (hdT : ∀ i ∈ RT, rdeg A CT i = if i = t' then 2 else 3)
    (hdT' : ∀ j ∈ CT, cdeg A RT j = if j = t then 2 else 3)
    {BS BT BS' BT' : ℝ} (h0S : 0 ≤ BS) (h0T : 0 ≤ BT) (h0S' : 0 ≤ BS') (h0T' : 0 ≤ BT')
    (hBS : BS ≤ cStar) (hBT : BT ≤ cStar)
    (hBS' : BS' ≤ if A s s' = 0 then hE else cStar) (hBT' : BT' ≤ if A t' t = 0 then hE else cStar)
    (hIS : IHBoundD A RS CS BS) (hIT : IHBoundD A RT CT BT)
    (hIS' : IHBoundD A (RS.erase s) (CS.erase s') BS')
    (hIT' : IHBoundD A (RT.erase t') (CT.erase t) BT') :
    IHBoundD A (RS ∪ RT) (CS ∪ CT) 0.645 := by
  have hid := detAbsSub_two_cut A hR hC hs ht' ht hs' hst hts h1 h2 hbal
  -- the potentials
  have hμ := μ_pos; have hθ := θ_pos
  have PS := Psi_of_degs A hs hs' hdS hdS'
  have PT := Psi_of_degs A ht' ht hdT hdT'
  have PG : Psi A (RS ∪ RT) (CS ∪ CT) = μ ^ (RS.card + RT.card + (CS.card + CT.card)) := by
    unfold Psi
    rw [prod_eq_one (fun i hi => by rw [hR3 i hi, ψ_three]),
      prod_eq_one (fun j hj => by rw [hC3 j hj, ψ_three]), card_union_of_disjoint hR,
      card_union_of_disjoint hC]; ring
  have hST : Psi A RS CS * Psi A RT CT = Psi A (RS ∪ RT) (CS ∪ CT) * θ ^ 4 := by
    rw [PS, PT, PG]; ring
  have PS' := Psi_erase_degs A hs hs' hdS hdS'
  have PT' := Psi_erase_degs A ht' ht hdT hdT'
  set ρS := if A s s' = 0 then μ⁻¹ ^ 2 * θ ^ 2 else μ⁻¹ ^ 2 with hρS
  set ρT := if A t' t = 0 then μ⁻¹ ^ 2 * θ ^ 2 else μ⁻¹ ^ 2 with hρT
  set βS := if A s s' = 0 then hE else cStar with hβS
  set βT := if A t' t = 0 then hE else cStar with hβT
  -- the numeric bound
  have hnum : cStar * cStar * θ ^ 4 + βS * βT * (ρS * ρT) * θ ^ 4 ≤ 0.645 := by
    by_cases a : A s s' = 0 <;> by_cases b : A t' t = 0
    · simp only [hρS, hρT, hβS, hβT, if_pos a, if_pos b]; exact cut2_val_00
    · simp only [hρS, hρT, hβS, hβT, if_pos a, if_neg b]
      calc _ = cStar * cStar * θ ^ 4 + cStar * hE * (μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ ^ 2)) * θ ^ 4 := by
            ring
        _ ≤ 0.645 := cut2_val_10
    · simp only [hρS, hρT, hβS, hβT, if_neg a, if_pos b]; exact cut2_val_10
    · simp only [hρS, hρT, hβS, hβT, if_neg a, if_neg b]; exact cut2_val_11
  unfold IHBoundD at hIS hIT hIS' hIT' ⊢
  have hpS := hIS; have hpT := hIT; have hpS' := hIS'; have hpT' := hIT'
  have hPS := Psi_pos A RS CS; have hPT := Psi_pos A RT CT
  have hPG := Psi_pos A (RS ∪ RT) (CS ∪ CT)
  have hρS0 : 0 ≤ ρS := by rw [hρS]; split_ifs <;> positivity
  have hρT0 : 0 ≤ ρT := by rw [hρT]; split_ifs <;> positivity
  calc ((detAbsSub A (RS ∪ RT) (CS ∪ CT) : ℕ) : ℝ)
      ≤ ((detAbsSub A RS CS : ℕ) : ℝ) * (detAbsSub A RT CT : ℕ) +
        ((detAbsSub A (RS.erase s) (CS.erase s') : ℕ) : ℝ) *
          (detAbsSub A (RT.erase t') (CT.erase t) : ℕ) := by exact_mod_cast hid
    _ ≤ (BS * Psi A RS CS) * (BT * Psi A RT CT) +
        (BS' * Psi A (RS.erase s) (CS.erase s')) * (BT' * Psi A (RT.erase t') (CT.erase t)) :=
        add_le_add (mul_le_mul hpS hpT (Nat.cast_nonneg _) (by positivity))
          (mul_le_mul hpS' hpT' (Nat.cast_nonneg _) (by rw [PS']; positivity))
    _ = (BS * BT + BS' * BT' * (ρS * ρT)) * (Psi A RS CS * Psi A RT CT) := by
        rw [PS', PT']; ring
    _ = Psi A (RS ∪ RT) (CS ∪ CT) * ((BS * BT + BS' * BT' * (ρS * ρT)) * θ ^ 4) := by
        rw [hST]; ring
    _ ≤ Psi A (RS ∪ RT) (CS ∪ CT) * (cStar * cStar * θ ^ 4 + βS * βT * (ρS * ρT) * θ ^ 4) := by
        apply mul_le_mul_of_nonneg_left _ hPG.le
        have hβS0 : 0 ≤ βS := h0S'.trans hBS'
        have e1 : BS * BT ≤ cStar * cStar := mul_le_mul hBS hBT h0T cStar_pos.le
        have e2 : BS' * BT' ≤ βS * βT := mul_le_mul hBS' hBT' h0T' hβS0
        have e3 : BS' * BT' * (ρS * ρT) ≤ βS * βT * (ρS * ρT) :=
          mul_le_mul_of_nonneg_right e2 (mul_nonneg hρS0 hρT0)
        have h4 : (0 : ℝ) ≤ θ ^ 4 := by positivity
        calc (BS * BT + BS' * BT' * (ρS * ρT)) * θ ^ 4
            = BS * BT * θ ^ 4 + BS' * BT' * (ρS * ρT) * θ ^ 4 := by ring
          _ ≤ cStar * cStar * θ ^ 4 + βS * βT * (ρS * ρT) * θ ^ 4 :=
            add_le_add (mul_le_mul_of_nonneg_right e1 h4) (mul_le_mul_of_nonneg_right e3 h4)
    _ ≤ Psi A (RS ∪ RT) (CS ∪ CT) * 0.645 := mul_le_mul_of_nonneg_left hnum hPG.le
    _ = 0.645 * Psi A (RS ∪ RT) (CS ∪ CT) := by ring

/-- **Q0 with a 2-edge cut, from the cut structure alone** for `|det|`, as
`ABW.cubic_two_cut_rule'` (the side degrees and the balance by `cubic_cut_degs`). -/
theorem cubic_two_cut_rule' (A : ι → κ → ℕ) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) {s t' : ι} {t s' : κ} (hs : s ∈ RS)
    (ht' : t' ∈ RT) (ht : t ∈ CT) (hs' : s' ∈ CS) (hst : A s t = 1) (hts : A t' s' = 1)
    (h1 : ∀ i ∈ RS, ∀ j ∈ CT, (i, j) ≠ (s, t) → A i j = 0)
    (h2 : ∀ i ∈ RT, ∀ j ∈ CS, (i, j) ≠ (t', s') → A i j = 0)
    (hR3 : ∀ i ∈ RS ∪ RT, rdeg A (CS ∪ CT) i = 3) (hC3 : ∀ j ∈ CS ∪ CT, cdeg A (RS ∪ RT) j = 3)
    {BS BT BS' BT' : ℝ} (h0S : 0 ≤ BS) (h0T : 0 ≤ BT) (h0S' : 0 ≤ BS') (h0T' : 0 ≤ BT')
    (hBS : BS ≤ cStar) (hBT : BT ≤ cStar)
    (hBS' : BS' ≤ if A s s' = 0 then hE else cStar) (hBT' : BT' ≤ if A t' t = 0 then hE else cStar)
    (hIS : IHBoundD A RS CS BS) (hIT : IHBoundD A RT CT BT)
    (hIS' : IHBoundD A (RS.erase s) (CS.erase s') BS')
    (hIT' : IHBoundD A (RT.erase t') (CT.erase t) BT') :
    IHBoundD A (RS ∪ RT) (CS ∪ CT) 0.645 := by
  obtain ⟨dRS, dCS, dRT, dCT, hbal⟩ :=
    cubic_cut_degs A hR hC hs ht' ht hs' hst hts h1 h2 hR3 hC3
  exact cubic_two_cut_rule A hR hC hs ht' ht hs' hst hts h1 h2 hbal hR3 hC3 dRS dCS dRT dCT
    h0S h0T h0S' h0T' hBS hBT hBS' hBT' hIS hIT hIS' hIT'

end Det

end ABW
