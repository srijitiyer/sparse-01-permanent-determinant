import ABWStepC1

/-!
# Milestone 6, remainder: margins for long threads, `M₈` with adjacent ends, real-graph bridges

* **The `excmargin` check** (`runs/excmargin.py`). A thread child that is a single exceptional
  graph (`h ≤ hE`) is enumerated as a frame only for short threads: the leaf, `L = 1`, `L = 2`
  (both children), `L = 3`, and `L = 4` with child `H - P` are the frame families of
  `ABWClosure`/`2`/`6`, for every end degree. Every other case closes by the margin, now for
  every degree and every length (`excmargin.py` stops at degree 7 and `L = 8`):
  * odd threads, `L ≥ 5`, either child `≤ hE`: `thread_odd_rule_exc` (`≤ 0.94194`, via the
    scaling `thread_odd_rule_scaled` and `threadOddFactor_succ`);
  * even threads, `L ≥ 4`, ends not adjacent, either child `≤ hE`: `thread_even_rule_exc2`
    (child `H - P - p₀ - q`, worst `0.86548`), `thread_even_rule_exc1` (child `H - P`, worst
    `0.96886`);
  * even threads with adjacent ends: child `H - P - p₀ - q`, `L ≥ 4` (`thread_even_rule_adj_exc2`,
    worst `0.95156`); child `H - P`, `L ≥ 6` (`thread_even_rule_adj_exc1`, worst `0.85855`). For
    `L = 4` the child `H - P` exceeds the margin (`1.0469` at ends `(3,3)`): it is the path frame
    family (`ABWClosure6`).
* **`M₈` with adjacent ends** (`thread_even_rule_M8_adj`): a corollary of
  `thread_even_rule_adj_exc2`, since `h(M₈) · b(Y) ≤ 0.90465 ≤ hE`. No low neighbour is needed.
* **Real-graph bridges** for the frame closures of threads: `thread1_closure_real` (`L = 1` with
  child `H - x - p₀`, and `L = 2` with child `H - P`) and `path_closure_real` (`L = 2` with child
  `H - P - p₀ - q`, `L = 3` with child `H - P - p₀`, `L = 4` with child `H - P`), as
  `leaf_closure_real` does for the leaf frames.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

/-! ### Numeric facts -/

section Numeric

/-- Value `0.86548 c*`. -/
theorem ex_ev2_33 :
    (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ * θ * cStar) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ ^ 2 * θ₀ ^ 2) * hE ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ * θ * cStar) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ ^ 2 * θ₀ ^ 2) * hE =
      1 / (3 * μ ^ 2 * θ ^ 6) + hE * θ₀ ^ 4 / (μ ^ 6 * θ ^ 4) := by
    (try rw [cStar]); field_simp; ring
  rw [e, cStar]
  calc 1 / (3 * μ ^ 2 * θ ^ 6) + hE * θ₀ ^ 4 / (μ ^ 6 * θ ^ 4)
      ≤ 1 / (3 * (1.2548346928 : ℝ) ^ 2 * θ ^ 6) + hE * (0.8945098943 : ℝ) ^ 4 / ((1.2548346928 : ℝ) ^ 6 * θ ^ 4) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge | norm_num [hE]
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ, hE]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- Value `0.80518 c*`. -/
theorem ex_ev2_34 :
    (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ * θ₀ * cStar) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ ^ 2 * θ₀ ^ 4) * hE ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ * θ₀ * cStar) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ ^ 2 * θ₀ ^ 4) * hE =
      θ₀ / (3 * μ ^ 2 * θ ^ 7) + hE * θ₀ ^ 6 / (μ ^ 6 * θ ^ 4) := by
    (try rw [cStar]); field_simp; ring
  rw [e, cStar]
  calc θ₀ / (3 * μ ^ 2 * θ ^ 7) + hE * θ₀ ^ 6 / (μ ^ 6 * θ ^ 4)
      ≤ (0.8945098943 : ℝ) / (3 * (1.2548346928 : ℝ) ^ 2 * θ ^ 7) + hE * (0.8945098943 : ℝ) ^ 6 / ((1.2548346928 : ℝ) ^ 6 * θ ^ 4) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge | norm_num [hE]
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ, hE]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- Value `0.83552 c*`. -/
theorem ex_ev2_44 :
    (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ * θ₀ * 1) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ ^ 4 * θ₀ ^ 4) * hE ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ * θ₀ * 1) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ ^ 4 * θ₀ ^ 4) * hE =
      θ₀ ^ 2 / (μ ^ 4 * θ ^ 4) + hE * θ₀ ^ 8 / (μ ^ 6 * θ ^ 4) := by
    (try rw [cStar]); field_simp; ring
  rw [e, cStar]
  calc θ₀ ^ 2 / (μ ^ 4 * θ ^ 4) + hE * θ₀ ^ 8 / (μ ^ 6 * θ ^ 4)
      ≤ (0.8945098943 : ℝ) ^ 2 / ((1.2548346928 : ℝ) ^ 4 * θ ^ 4) + hE * (0.8945098943 : ℝ) ^ 8 / ((1.2548346928 : ℝ) ^ 6 * θ ^ 4) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge | norm_num [hE]
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ, hE]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- Value `0.96886 c*`. -/
theorem ex_ev1_33 :
    (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ * θ * hE) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ ^ 2 * θ₀ ^ 2) * 1 ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ * θ * hE) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ ^ 2 * θ₀ ^ 2) * 1 =
      hE / (μ ^ 4 * θ ^ 2) + θ₀ ^ 4 / (μ ^ 6 * θ ^ 4) := by
    (try rw [cStar]); field_simp; ring
  rw [e, cStar]
  calc hE / (μ ^ 4 * θ ^ 2) + θ₀ ^ 4 / (μ ^ 6 * θ ^ 4)
      ≤ hE / ((1.2548346928 : ℝ) ^ 4 * θ ^ 2) + (0.8945098943 : ℝ) ^ 4 / ((1.2548346928 : ℝ) ^ 6 * θ ^ 4) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge | norm_num [hE]
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ, hE]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- Value `0.91724 c*`. -/
theorem ex_ev1_34 :
    (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ * θ₀ * hE) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ ^ 2 * θ₀ ^ 4) * 1 ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ * θ₀ * hE) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ ^ 2 * θ₀ ^ 4) * 1 =
      hE * θ₀ / (μ ^ 4 * θ ^ 3) + θ₀ ^ 6 / (μ ^ 6 * θ ^ 4) := by
    (try rw [cStar]); field_simp; ring
  rw [e, cStar]
  calc hE * θ₀ / (μ ^ 4 * θ ^ 3) + θ₀ ^ 6 / (μ ^ 6 * θ ^ 4)
      ≤ hE * (0.8945098943 : ℝ) / ((1.2548346928 : ℝ) ^ 4 * θ ^ 3) + (0.8945098943 : ℝ) ^ 6 / ((1.2548346928 : ℝ) ^ 6 * θ ^ 4) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge | norm_num [hE]
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ, hE]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- Value `0.87828 c*`. -/
theorem ex_ev1_44 :
    (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ * θ₀ * hE) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ ^ 4 * θ₀ ^ 4) * 1 ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ * θ₀ * hE) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ ^ 4 * θ₀ ^ 4) * 1 =
      hE * θ₀ ^ 2 / (μ ^ 4 * θ ^ 4) + θ₀ ^ 8 / (μ ^ 6 * θ ^ 4) := by
    (try rw [cStar]); field_simp; ring
  rw [e, cStar]
  calc hE * θ₀ ^ 2 / (μ ^ 4 * θ ^ 4) + θ₀ ^ 8 / (μ ^ 6 * θ ^ 4)
      ≤ hE * (0.8945098943 : ℝ) ^ 2 / ((1.2548346928 : ℝ) ^ 4 * θ ^ 4) + (0.8945098943 : ℝ) ^ 8 / ((1.2548346928 : ℝ) ^ 6 * θ ^ 4) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge | norm_num [hE]
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ, hE]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- Value `0.95156 c*`. -/
theorem ex_adj2_33 :
    (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ * θ * cStar) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ * θ₀) * hE ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ * θ * cStar) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ * θ₀) * hE =
      1 / (3 * μ ^ 2 * θ ^ 6) + hE * θ₀ ^ 2 / (μ ^ 6 * θ ^ 4) := by
    (try rw [cStar]); field_simp; ring
  rw [e, cStar]
  calc 1 / (3 * μ ^ 2 * θ ^ 6) + hE * θ₀ ^ 2 / (μ ^ 6 * θ ^ 4)
      ≤ 1 / (3 * (1.2548346928 : ℝ) ^ 2 * θ ^ 6) + hE * (0.8945098943 : ℝ) ^ 2 / ((1.2548346928 : ℝ) ^ 6 * θ ^ 4) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge | norm_num [hE]
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ, hE]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- Value `0.87406 c*`. -/
theorem ex_adj2_34 :
    (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ * θ₀ * cStar) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ * θ₀ ^ 3) * hE ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ * θ₀ * cStar) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ * θ₀ ^ 3) * hE =
      θ₀ / (3 * μ ^ 2 * θ ^ 7) + hE * θ₀ ^ 4 / (μ ^ 6 * θ ^ 4) := by
    (try rw [cStar]); field_simp; ring
  rw [e, cStar]
  calc θ₀ / (3 * μ ^ 2 * θ ^ 7) + hE * θ₀ ^ 4 / (μ ^ 6 * θ ^ 4)
      ≤ (0.8945098943 : ℝ) / (3 * (1.2548346928 : ℝ) ^ 2 * θ ^ 7) + hE * (0.8945098943 : ℝ) ^ 4 / ((1.2548346928 : ℝ) ^ 6 * θ ^ 4) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge | norm_num [hE]
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ, hE]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- Value `0.89063 c*`. -/
theorem ex_adj2_44 :
    (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ * θ₀ * 1) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ ^ 3 * θ₀ ^ 3) * hE ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ * θ₀ * 1) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ ^ 3 * θ₀ ^ 3) * hE =
      θ₀ ^ 2 / (μ ^ 4 * θ ^ 4) + hE * θ₀ ^ 6 / (μ ^ 6 * θ ^ 4) := by
    (try rw [cStar]); field_simp; ring
  rw [e, cStar]
  calc θ₀ ^ 2 / (μ ^ 4 * θ ^ 4) + hE * θ₀ ^ 6 / (μ ^ 6 * θ ^ 4)
      ≤ (0.8945098943 : ℝ) ^ 2 / ((1.2548346928 : ℝ) ^ 4 * θ ^ 4) + hE * (0.8945098943 : ℝ) ^ 6 / ((1.2548346928 : ℝ) ^ 6 * θ ^ 4) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge | norm_num [hE]
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ, hE]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- Value `0.85855 c*`. -/
theorem ex_adj1_33 :
    (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 3 * (θ * θ * hE) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 3 * (θ₀ * θ₀) * 1 ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 3 * (θ * θ * hE) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 3 * (θ₀ * θ₀) * 1 =
      hE / (μ ^ 6 * θ ^ 4) + θ₀ ^ 2 / (μ ^ 8 * θ ^ 6) := by
    (try rw [cStar]); field_simp; ring
  rw [e, cStar]
  calc hE / (μ ^ 6 * θ ^ 4) + θ₀ ^ 2 / (μ ^ 8 * θ ^ 6)
      ≤ hE / ((1.2548346928 : ℝ) ^ 6 * θ ^ 4) + (0.8945098943 : ℝ) ^ 2 / ((1.2548346928 : ℝ) ^ 8 * θ ^ 6) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge | norm_num [hE]
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ, hE]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- Value `0.80343 c*`. -/
theorem ex_adj1_34 :
    (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 3 * (θ * θ₀ * hE) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 3 * (θ₀ * θ₀ ^ 3) * 1 ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 3 * (θ * θ₀ * hE) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 3 * (θ₀ * θ₀ ^ 3) * 1 =
      hE * θ₀ / (μ ^ 6 * θ ^ 5) + θ₀ ^ 4 / (μ ^ 8 * θ ^ 6) := by
    (try rw [cStar]); field_simp; ring
  rw [e, cStar]
  calc hE * θ₀ / (μ ^ 6 * θ ^ 5) + θ₀ ^ 4 / (μ ^ 8 * θ ^ 6)
      ≤ hE * (0.8945098943 : ℝ) / ((1.2548346928 : ℝ) ^ 6 * θ ^ 5) + (0.8945098943 : ℝ) ^ 4 / ((1.2548346928 : ℝ) ^ 8 * θ ^ 6) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge | norm_num [hE]
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ, hE]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- Value `0.76125 c*`. -/
theorem ex_adj1_44 :
    (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 3 * (θ₀ * θ₀ * hE) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 3 * (θ₀ ^ 3 * θ₀ ^ 3) * 1 ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 3 * (θ₀ * θ₀ * hE) + μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 3 * (θ₀ ^ 3 * θ₀ ^ 3) * 1 =
      hE * θ₀ ^ 2 / (μ ^ 6 * θ ^ 6) + θ₀ ^ 6 / (μ ^ 8 * θ ^ 6) := by
    (try rw [cStar]); field_simp; ring
  rw [e, cStar]
  calc hE * θ₀ ^ 2 / (μ ^ 6 * θ ^ 6) + θ₀ ^ 6 / (μ ^ 8 * θ ^ 6)
      ≤ hE * (0.8945098943 : ℝ) ^ 2 / ((1.2548346928 : ℝ) ^ 6 * θ ^ 6) + (0.8945098943 : ℝ) ^ 6 / ((1.2548346928 : ℝ) ^ 8 * θ ^ 6) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge | norm_num [hE]
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ, hE]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- Odd threads, `L ≥ 5`: `(hE/c*) · q · 0.91131 ≤ 1` (value `0.94194`). -/
theorem ex_odd : hE / cStar * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * 0.91131) ≤ 1 := by
  have hμ := μ_pos; have hθ := θ_pos
  have e : hE / cStar * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * 0.91131) = 3 * θ ^ 2 * hE * 0.91131 / μ ^ 4 := by
    (try rw [cStar]); field_simp; ring
  rw [e, div_le_one (by positivity)]
  calc 3 * θ ^ 2 * hE * 0.91131 ≤ (1.2548346928 : ℝ) ^ 4 := by norm_num [θ, hE]
    _ ≤ μ ^ 4 := by gcongr; exact μ_ge

theorem gE_three : gE 3 = θ₀ ^ 2 := by simp [gE]
theorem gE_of_gt {x : ℕ} (h : 3 < x) : gE x = θ₀ ^ 4 := by simp [gE, show ¬ x ≤ 3 by omega]
theorem gA_three : gA 3 = θ₀ := by simp [gA]
theorem gA_of_gt {x : ℕ} (h : 3 < x) : gA x = θ₀ ^ 3 := by simp [gA, show ¬ x ≤ 3 by omega]

theorem cStar_le_cb (l : List ℕ) : cStar ≤ cb l := by
  unfold cb; split_ifs
  · exact le_rfl
  · exact cStar_lt_one.le

theorem cStar_le_hE : cStar ≤ hE := cStar_lt_one.le.trans Cut.one_le_hE

theorem threadOddFactor_succ (k a b : ℕ) (N₀ Nq : List ℕ) :
    threadOddFactor (k + 1) a b N₀ Nq =
      (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k * threadOddFactor 1 a b N₀ Nq := by
  unfold threadOddFactor; ring

/-- The two terms of an even thread (children `H - P`, `H - P - p₀ - q`) bounded by `q^k`. -/
theorem even_terms_le {m a b n₀ nq k : ℕ} (hk : k ≤ m) {P β₁ β₂ γ ga gb : ℝ} (hβ₁ : 0 ≤ β₁)
    (hP0 : 0 ≤ P) (hβ₂ : 0 ≤ β₂) (hP : P * β₂ ≤ θ₀ ^ n₀ * θ₀ ^ nq * γ) (hγ : 0 ≤ γ)
    (hga : θ₀ ^ n₀ / ψ a ≤ ga) (hgb : θ₀ ^ nq / ψ b ≤ gb) :
    μ⁻¹ ^ (2 * m) * θ⁻¹ ^ (2 * m) * (r a * r b) * β₁ +
        μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m) / (ψ a * ψ b) * P * β₂ ≤
      (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k * (r a * r b * β₁) +
        μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k * (ga * gb) * γ := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have hq : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k := q_pow_le hk
  have hra := r_pos a; have hrb := r_pos b
  have hψa := ψ_pos a; have hψb := ψ_pos b
  have hga0 : 0 ≤ θ₀ ^ n₀ / ψ a := div_nonneg (by positivity) hψa.le
  have hgb0 : 0 ≤ θ₀ ^ nq / ψ b := div_nonneg (by positivity) hψb.le
  have e1 : μ⁻¹ ^ (2 * m) * θ⁻¹ ^ (2 * m) * (r a * r b) * β₁ =
      (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m * (r a * r b * β₁) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]; ring
  have e2 : μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m) / (ψ a * ψ b) * P * β₂ =
      μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m * (P * β₂ / (ψ a * ψ b)) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring
  have h2 : P * β₂ / (ψ a * ψ b) ≤ ga * gb * γ := by
    calc P * β₂ / (ψ a * ψ b) ≤ θ₀ ^ n₀ * θ₀ ^ nq * γ / (ψ a * ψ b) :=
          div_le_div_of_nonneg_right hP (by positivity)
      _ = (θ₀ ^ n₀ / ψ a) * (θ₀ ^ nq / ψ b) * γ := by field_simp
      _ ≤ ga * gb * γ := by
          apply mul_le_mul_of_nonneg_right _ hγ
          exact mul_le_mul hga hgb hgb0 (hga0.trans hga)
  rw [e1, e2]
  calc (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m * (r a * r b * β₁) +
        μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m * (P * β₂ / (ψ a * ψ b))
      ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k * (r a * r b * β₁) +
        μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k * (ga * gb * γ) := by
        apply add_le_add (mul_le_mul_of_nonneg_right hq (by positivity))
        exact mul_le_mul (mul_le_mul_of_nonneg_left hq (by positivity)) h2
          (div_nonneg (mul_nonneg hP0 hβ₂) (by positivity)) (by positivity)
    _ = (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k * (r a * r b * β₁) +
        μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k * (ga * gb) * γ := by ring

end Numeric

/-! ### Margin rules for long threads -/

section Rules

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ} {m : ℕ}

/-- **P7, odd threads, child bounds scaled by `s`.** -/
theorem thread_odd_rule_scaled (h : OddThreadIn A R C rs cs m) {B₁ B₂ s : ℝ}
    (hIH₁ : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₁)
    (hIH₂ : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs) B₂)
    (hB₁ : B₁ ≤ s * cb (cdeg A R (cs (m + 1)) ::
      degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C)))
    (hB₂ : B₂ ≤ s * cb (cdeg A R (cs 0) ::
      degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0))
        (rdeg A C)))
    (hfac : s * threadOddFactor m (cdeg A R (cs 0)) (cdeg A R (cs (m + 1)))
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C))
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0))
        (rdeg A C)) ≤ 1) :
    IHBound A R C cStar := by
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
    (hIH₁ : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₁)
    (hIH₂ : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs) B₂)
    (hB : (B₁ ≤ hE ∧ B₂ ≤ cb (cdeg A R (cs 0) ::
        degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0))
          (rdeg A C))) ∨
      (B₁ ≤ cb (cdeg A R (cs (m + 1)) ::
        degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C)) ∧
        B₂ ≤ hE)) :
    IHBound A R C cStar := by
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
    (hIH₁ : IHBound A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁)
    (hB₁ : B₁ ≤ cb [cdeg A R (cs 0), rdeg A C (rs m)])
    (hIH₂ : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂)
    (hB₂ : B₂ ≤ hE) : IHBound A R C cStar := by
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
    (hIH₁ : IHBound A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁)
    (hB₁ : B₁ ≤ hE)
    (hIH₂ : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂)
    (hB₂ : B₂ ≤ cb
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
        degList ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)) (cdeg A R))) :
    IHBound A R C cStar := by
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
    (hIH₁ : IHBound A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁)
    (hB₁ : B₁ ≤ cb [cdeg A R (cs 0), rdeg A C (rs m)])
    (hIH₂ : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂)
    (hB₂ : B₂ ≤ hE) : IHBound A R C cStar := by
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
    (hIH₁ : IHBound A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁)
    (hB₁ : B₁ ≤ hE)
    (hIH₂ : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂)
    (hB₂ : B₂ ≤ cb
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
        degList ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)) (cdeg A R))) :
    IHBound A R C cStar := by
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
(For `L = 2` adjacent ends close a `C₄`.) -/
theorem thread_even_rule_M8_adj (h : EvenThreadIn A R C rs cs m) (hadj : A (rs m) (cs 0) ≠ 0)
    (hm : 2 ≤ m) (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m)) {B₁ B₂ : ℝ}
    (hIH₁ : IHBound A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁)
    (hB₁ : B₁ ≤ cb [cdeg A R (cs 0), rdeg A C (rs m)])
    (hIH₂ : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂)
    (hB₂ : B₂ ≤ 0.90465) : IHBound A R C cStar :=
  thread_even_rule_adj_exc2 h hadj hm ha hb hIH₁ hB₁ hIH₂ (hB₂.trans (by norm_num [hE]))

end Rules

/-! ### Real-graph bridges for the thread frame closures -/

section Bridges

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

theorem isZeroOne_of_enum {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} (h01 : ZeroOneOn A R C)
    {n : ℕ} (eR : Fin n ≃ R) (eC : Fin n ≃ C) :
    IsZeroOne (Matrix.of fun k l => A (eR k) (eC l)) :=
  fun k l => h01 _ (eR k).2 _ (eC l).2

theorem isC4Free_of_enum {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} (hC4 : C4FreeOn A R C)
    {n : ℕ} (eR : Fin n ≃ R) (eC : Fin n ≃ C) :
    IsC4Free (Matrix.of fun k l => A (eR k) (eC l)) := by
  intro i₁ i₂ hi j₁ j₂ hj
  exact hC4 _ (eR i₁).2 _ (eR i₂).2 (fun e => hi (eR.injective (Subtype.ext e))) _
    (eC j₁).2 _ (eC j₂).2 (fun e => hj (eC.injective (Subtype.ext e)))

/-- The conclusion of a frame closure, transported to the real graph. -/
theorem closure_real_of {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} (h01 : ZeroOneOn A R C)
    {n : ℕ} (eR : Fin n ≃ R) (eC : Fin n ≃ C)
    (h : hRatio (Matrix.of fun k l => A (eR k) (eC l)) ≤ cStar ∨
      ∃ G ∈ membersOfSize n, ∃ σ τ : Fin n → Fin n, ∃ tr : Bool,
        IsoBy (Matrix.of fun k l => A (eR k) (eC l)) G σ τ tr) :
    IHBound A R C cStar ∨ IsMemberPart A R C := by
  rcases h with hle | ⟨G, hG, σ, τ, tr, hiso⟩
  · exact Or.inl ((IHBound_of_reindex A R C n eR eC h01).mono hle)
  · exact Or.inr ⟨n, eR, eC, G, hG, σ, τ, tr, hiso⟩

/-- **The thread frame closure for a real graph (`L = 1`, child `H - x - p₀`; `L = 2`, child
`H - P`).** The row `x` is adjacent exactly to the column `y` and one further column `q`; if
`H - x - y` is a member part, then `pm(H) ≤ c* Ψ(H)` or `H` is a member part. -/
theorem thread1_closure_real {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}
    (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C) {x : ι} {y q : κ} (hx : x ∈ R) (hy : y ∈ C)
    (hq : q ∈ C) (hqy : q ≠ y) (hxy : A x y ≠ 0) (hxq : A x q ≠ 0)
    (hxo : ∀ j ∈ C, j ≠ y → j ≠ q → A x j = 0)
    (hm : IsMemberPart A (R.erase x) (C.erase y)) :
    IHBound A R C cStar ∨ IsMemberPart A R C := by
  obtain ⟨n, eR, eC, G, hG, hX⟩ := hm.exists_eq
  obtain ⟨eR', hR1, hR2⟩ := exists_enumLast hx eR
  obtain ⟨eC', hC1, hC2⟩ := exists_enumLast hy eC
  set F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ := Matrix.of fun k l => A (eR' k) (eC' l) with hF
  refine closure_real_of h01 eR' eC' ?_
  have hll : F (Fin.last n) (Fin.last n) = 1 := by
    simp only [hF, Matrix.of_apply, hR1, hC1]; have := h01 x hx y hy; omega
  have hqC : q ∈ C.erase y := mem_erase.mpr ⟨hqy, hq⟩
  have hxF : ∀ j : Fin n, F (Fin.last n) j.castSucc ≠ 0 ↔ j = eC.symm ⟨q, hqC⟩ := by
    intro j
    simp only [hF, Matrix.of_apply, hR1, hC2]
    constructor
    · intro hA
      have hj := (eC j).2
      by_cases hjq : (eC j : κ) = q
      · rw [← Equiv.symm_apply_apply eC j]; congr 1; exact Subtype.ext hjq
      · exact absurd (hxo _ (mem_of_mem_erase hj) (ne_of_mem_erase hj) hjq) hA
    · rintro rfl; simpa using hxq
  rcases hX with hX | hX
  · exact thread1_closure_member G hG F (isZeroOne_of_enum h01 eR' eC')
      (isC4Free_of_enum hC4 eR' eC') hll _ hxF (Equiv.refl _) (Equiv.refl _) false
      (fun i j => by simp [hF, hR2, hC2, hX])
  · exact thread1_closure_member G hG F (isZeroOne_of_enum h01 eR' eC')
      (isC4Free_of_enum hC4 eR' eC') hll _ hxF (Equiv.refl _) (Equiv.refl _) true
      (fun i j => by simp [hF, hR2, hC2, hX, Matrix.transpose_apply])

/-- An enumeration of `S` by `Fin (n + 2)` extending one of `(S.erase a).erase b`, with `b` and
then `a` last. -/
theorem exists_enumLast2 {α : Type*} [DecidableEq α] {S : Finset α} {n : ℕ} {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (e : Fin n ≃ (S.erase a).erase b) :
    ∃ e' : Fin (n + 2) ≃ S, (∀ k, (e' (Fin.castAdd 2 k) : α) = e k) ∧
      (e' (Fin.natAdd n 0) : α) = b ∧ (e' (Fin.natAdd n 1) : α) = a := by
  obtain ⟨e₁, h1l, h1c⟩ := exists_enumLast (S := S.erase a) (a := b)
    (mem_erase.mpr ⟨hab.symm, hb⟩) e
  obtain ⟨e₂, h2l, h2c⟩ := exists_enumLast (S := S) (a := a) ha e₁
  refine ⟨e₂, fun k => ?_, ?_, ?_⟩
  · rw [show Fin.castAdd 2 k = (k.castSucc).castSucc from Fin.ext rfl, h2c, h1c]
  · rw [show Fin.natAdd n (0 : Fin 2) = (Fin.last n).castSucc from Fin.ext (by simp), h2c, h1l]
  · rw [show Fin.natAdd n (1 : Fin 2) = Fin.last (n + 1) from Fin.ext (by simp), h2l]

/-- **The path frame closure for a real graph** (`L = 2`, child `H - P - p₀ - q`; `L = 3`, child
`H - P - p₀`; `L = 4` with adjacent ends, child `H - P`). Rows `x₁, x₃`, columns `y₀, y₂`, the path
`y₀ - x₁ - y₂ - x₃` with `x₃ ≁ y₀`; `x₁` and `y₂` have no other neighbours; `y₀` and `x₃` have
neighbours in the child `H - x₁ - x₃ - y₀ - y₂`. If the child is a member part, then
`pm(H) ≤ c* Ψ(H)` or `H` is a member part. -/
theorem path_closure_real {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} (h01 : ZeroOneOn A R C)
    (hC4 : C4FreeOn A R C) {x₁ x₃ : ι} {y₀ y₂ : κ} (hx₁ : x₁ ∈ R) (hx₃ : x₃ ∈ R) (hx : x₁ ≠ x₃)
    (hy₀ : y₀ ∈ C) (hy₂ : y₂ ∈ C) (hy : y₀ ≠ y₂)
    (h10 : A x₁ y₀ ≠ 0) (h12 : A x₁ y₂ ≠ 0) (h32 : A x₃ y₂ ≠ 0) (h30 : A x₃ y₀ = 0)
    (hx₁o : ∀ j ∈ C, j ≠ y₀ → j ≠ y₂ → A x₁ j = 0)
    (hy₂o : ∀ i ∈ R, i ≠ x₁ → i ≠ x₃ → A i y₂ = 0)
    (hS0 : ∃ i ∈ R, i ≠ x₁ ∧ i ≠ x₃ ∧ A i y₀ ≠ 0)
    (hS1 : ∃ j ∈ C, j ≠ y₀ ∧ j ≠ y₂ ∧ A x₃ j ≠ 0)
    (hm : IsMemberPart A ((R.erase x₃).erase x₁) ((C.erase y₂).erase y₀)) :
    IHBound A R C cStar ∨ IsMemberPart A R C := by
  obtain ⟨n, eR, eC, G, hG, hX⟩ := hm.exists_eq
  obtain ⟨eR', hRc, hR0, hR1⟩ := exists_enumLast2 hx₃ hx₁ hx.symm eR
  obtain ⟨eC', hCc, hC0, hC1⟩ := exists_enumLast2 hy₂ hy₀ hy.symm eC
  set F : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ := Matrix.of fun k l => A (eR' k) (eC' l) with hF
  refine closure_real_of h01 eR' eC' ?_
  have one_of : ∀ {i j}, i ∈ R → j ∈ C → A i j ≠ 0 → A i j = 1 := fun hi hj hA => by
    have := h01 _ hi _ hj; omega
  have hcorner : ∀ a b : Fin 2, F (Fin.natAdd n a) (Fin.natAdd n b) =
      if a = 1 ∧ b = 0 then 0 else 1 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [hF, hR0, hR1, hC0, hC1, one_of hx₁ hy₀ h10, one_of hx₁ hy₂ h12,
        one_of hx₃ hy₂ h32, h30]
  have hx1 : ∀ j : Fin n, F (Fin.natAdd n 0) (Fin.castAdd 2 j) = 0 := by
    intro j
    simp only [hF, Matrix.of_apply, hR0, hCc]
    have hj := (eC j).2
    exact hx₁o _ (mem_of_mem_erase (mem_of_mem_erase hj)) (ne_of_mem_erase hj)
      (ne_of_mem_erase (mem_of_mem_erase hj))
  have hy2 : ∀ i : Fin n, F (Fin.castAdd 2 i) (Fin.natAdd n 1) = 0 := by
    intro i
    simp only [hF, Matrix.of_apply, hRc, hC1]
    have hi := (eR i).2
    exact hy₂o _ (mem_of_mem_erase (mem_of_mem_erase hi)) (ne_of_mem_erase hi)
      (ne_of_mem_erase (mem_of_mem_erase hi))
  have hS0' : ∃ i : Fin n, F (Fin.castAdd 2 i) (Fin.natAdd n 0) ≠ 0 := by
    obtain ⟨i, hi, hi1, hi3, hA⟩ := hS0
    refine ⟨eR.symm ⟨i, mem_erase.mpr ⟨hi1, mem_erase.mpr ⟨hi3, hi⟩⟩⟩, ?_⟩
    simp only [hF, Matrix.of_apply, hRc, hC0, Equiv.apply_symm_apply]; exact hA
  have hS1' : ∃ j : Fin n, F (Fin.natAdd n 1) (Fin.castAdd 2 j) ≠ 0 := by
    obtain ⟨j, hj, hj0, hj2, hA⟩ := hS1
    refine ⟨eC.symm ⟨j, mem_erase.mpr ⟨hj0, mem_erase.mpr ⟨hj2, hj⟩⟩⟩, ?_⟩
    simp only [hF, Matrix.of_apply, hR1, hCc, Equiv.apply_symm_apply]; exact hA
  rcases hX with hX | hX
  · exact path_closure_member G hG F (isZeroOne_of_enum h01 eR' eC')
      (isC4Free_of_enum hC4 eR' eC') hcorner hx1 hy2 hS0' hS1' (Equiv.refl _) (Equiv.refl _)
      false (fun i j => by simp [hF, hRc, hCc, hX])
  · exact path_closure_member G hG F (isZeroOne_of_enum h01 eR' eC')
      (isC4Free_of_enum hC4 eR' eC') hcorner hx1 hy2 hS0' hS1' (Equiv.refl _) (Equiv.refl _)
      true (fun i j => by simp [hF, hRc, hCc, hX, Matrix.transpose_apply])

/-- Counting the old neighbours of a new vertex through an enumeration. -/
theorem card_filter_enum {α : Type*} [DecidableEq α] {S : Finset α} {n : ℕ} (e : Fin n ≃ S)
    (P : α → Prop) [DecidablePred P] :
    (univ.filter fun k : Fin n => P (e k)).card = (S.filter P).card := by
  refine card_bij (fun k _ => (e k : α)) (fun k hk => ?_) (fun k₁ _ k₂ _ h => ?_) (fun i hi => ?_)
  · exact mem_filter.mpr ⟨(e k).2, (mem_filter.mp hk).2⟩
  · exact e.injective (Subtype.ext h)
  · obtain ⟨hiS, hP⟩ := mem_filter.mp hi
    exact ⟨e.symm ⟨i, hiS⟩, mem_filter.mpr ⟨mem_univ _, by simpa using hP⟩, by simp⟩

/-- **The T1/T2 grandchild frame closure for a real graph.** New rows `x, w` and columns `p, q`
with `x ∼ p, q`, `w ∼ q`, `w ≁ p`; `x` has no other neighbours; `q` has exactly one further
neighbour `sq`; `p` has one or two further neighbours; `w` has a further neighbour. If the
grandchild `H - x - w - p - q` is a member part, then `pm(H) ≤ c* Ψ(H)` or `H` is a member
part. -/
theorem t12_closure_real {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} (h01 : ZeroOneOn A R C)
    (hC4 : C4FreeOn A R C) {x w sq : ι} {p q : κ} (hx : x ∈ R) (hw : w ∈ R) (hxw : x ≠ w)
    (hp : p ∈ C) (hq : q ∈ C) (hpq : p ≠ q)
    (hxp : A x p ≠ 0) (hxq : A x q ≠ 0) (hwq : A w q ≠ 0) (hwp : A w p = 0)
    (hxo : ∀ j ∈ C, j ≠ p → j ≠ q → A x j = 0)
    (hsq : sq ∈ R) (hsqx : sq ≠ x) (hsqw : sq ≠ w) (hsqq : A sq q ≠ 0)
    (hqo : ∀ i ∈ R, i ≠ x → i ≠ w → i ≠ sq → A i q = 0)
    (hp1 : 1 ≤ (((R.erase w).erase x).filter fun i => A i p ≠ 0).card)
    (hp2 : (((R.erase w).erase x).filter fun i => A i p ≠ 0).card ≤ 2)
    (hW : ∃ j ∈ C, j ≠ p ∧ j ≠ q ∧ A w j ≠ 0)
    (hm : IsMemberPart A ((R.erase w).erase x) ((C.erase q).erase p)) :
    IHBound A R C cStar ∨ IsMemberPart A R C := by
  obtain ⟨n, eR, eC, G, hG, hX⟩ := hm.exists_eq
  obtain ⟨eR', hRc, hR0, hR1⟩ := exists_enumLast2 hw hx hxw.symm eR
  obtain ⟨eC', hCc, hC0, hC1⟩ := exists_enumLast2 hq hp hpq.symm eC
  set F : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ := Matrix.of fun k l => A (eR' k) (eC' l) with hF
  refine closure_real_of h01 eR' eC' ?_
  have one_of : ∀ {i j}, i ∈ R → j ∈ C → A i j ≠ 0 → A i j = 1 := fun hi hj hA => by
    have := h01 _ hi _ hj; omega
  have hcorner : ∀ a b, F (Fin.natAdd n a) (Fin.natAdd n b) = if t12K a b then 1 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [hF, hR0, hR1, hC0, hC1, t12K, one_of hx hp hxp, one_of hx hq hxq, one_of hw hq hwq,
        hwp]
  have hxF : ∀ j, F (Fin.natAdd n 0) (Fin.castAdd 2 j) = 0 := by
    intro j
    simp only [hF, Matrix.of_apply, hR0, hCc]
    have hj := (eC j).2
    exact hxo _ (mem_of_mem_erase (mem_of_mem_erase hj)) (ne_of_mem_erase hj)
      (ne_of_mem_erase (mem_of_mem_erase hj))
  have hsqX : sq ∈ (R.erase w).erase x := mem_erase.mpr ⟨hsqx, mem_erase.mpr ⟨hsqw, hsq⟩⟩
  have hqF : ∀ i, F (Fin.castAdd 2 i) (Fin.natAdd n 1) =
      if i = eR.symm ⟨sq, hsqX⟩ then 1 else 0 := by
    intro i
    simp only [hF, Matrix.of_apply, hRc, hC1]
    split_ifs with hi
    · rw [hi, Equiv.apply_symm_apply]; exact one_of hsq hq hsqq
    · have hiX := (eR i).2
      refine hqo _ (mem_of_mem_erase (mem_of_mem_erase hiX)) (ne_of_mem_erase hiX)
        (ne_of_mem_erase (mem_of_mem_erase hiX)) fun e => hi ?_
      rw [← Equiv.symm_apply_apply eR i]; congr 1; exact Subtype.ext e
  have hcard : (univ.filter fun i => F (Fin.castAdd 2 i) (Fin.natAdd n 0) ≠ 0).card =
      (((R.erase w).erase x).filter fun i => A i p ≠ 0).card := by
    simp only [hF, Matrix.of_apply, hRc, hC0]
    exact card_filter_enum eR (fun i => A i p ≠ 0)
  have hWF : ∃ j, F (Fin.natAdd n 1) (Fin.castAdd 2 j) ≠ 0 := by
    obtain ⟨j, hj, hjp, hjq, hA⟩ := hW
    refine ⟨eC.symm ⟨j, mem_erase.mpr ⟨hjp, mem_erase.mpr ⟨hjq, hj⟩⟩⟩, ?_⟩
    simp only [hF, Matrix.of_apply, hR1, hCc, Equiv.apply_symm_apply]; exact hA
  rcases hX with hX | hX
  · exact t12_closure_member G hG F (isZeroOne_of_enum h01 eR' eC')
      (isC4Free_of_enum hC4 eR' eC') hcorner hxF _ hqF (hcard ▸ hp1) (hcard ▸ hp2) hWF
      (Equiv.refl _) (Equiv.refl _) false (fun i j => by simp [hF, hRc, hCc, hX])
  · exact t12_closure_member G hG F (isZeroOne_of_enum h01 eR' eC')
      (isC4Free_of_enum hC4 eR' eC') hcorner hxF _ hqF (hcard ▸ hp1) (hcard ▸ hp2) hWF
      (Equiv.refl _) (Equiv.refl _) true (fun i j => by simp [hF, hRc, hCc, hX, Matrix.transpose_apply])

/-- **The two-path gadget closure for a real graph** (P6 family (ii)). Two 2-paths
`p - b₀ - a₀ - q` and `p - b₁ - a₁ - q` (new rows `a₀, a₁`, new columns `b₀, b₁`) join the row `p`
and the column `q` of the child, with `p ≁ q`; the new vertices have no other neighbours. If the
child is a member part, then `pm(H) ≤ c* Ψ(H)` or `H` is a member part. -/
theorem twoPath_closure_real {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}
    (h01 : ZeroOneOn A R C) {a₀ a₁ p : ι} {b₀ b₁ q : κ} (ha₀ : a₀ ∈ R) (ha₁ : a₁ ∈ R)
    (ha : a₀ ≠ a₁) (hb₀ : b₀ ∈ C) (hb₁ : b₁ ∈ C) (hb : b₀ ≠ b₁)
    (hp : p ∈ R) (hpa₀ : p ≠ a₀) (hpa₁ : p ≠ a₁) (hq : q ∈ C) (hqb₀ : q ≠ b₀) (hqb₁ : q ≠ b₁)
    (h00 : A a₀ b₀ ≠ 0) (h11 : A a₁ b₁ ≠ 0) (h01' : A a₀ b₁ = 0) (h10 : A a₁ b₀ = 0)
    (hcol : ∀ i ∈ R, i ≠ a₀ → i ≠ a₁ → (A i b₀ ≠ 0 ↔ i = p) ∧ (A i b₁ ≠ 0 ↔ i = p))
    (hrow : ∀ j ∈ C, j ≠ b₀ → j ≠ b₁ → (A a₀ j ≠ 0 ↔ j = q) ∧ (A a₁ j ≠ 0 ↔ j = q))
    (hpq : A p q = 0)
    (hm : IsMemberPart A ((R.erase a₁).erase a₀) ((C.erase b₁).erase b₀)) :
    IHBound A R C cStar ∨ IsMemberPart A R C := by
  obtain ⟨n, eR, eC, G, hG, hX⟩ := hm.exists_eq
  obtain ⟨eR', hRc, hR0, hR1⟩ := exists_enumLast2 ha₁ ha₀ ha.symm eR
  obtain ⟨eC', hCc, hC0, hC1⟩ := exists_enumLast2 hb₁ hb₀ hb.symm eC
  set F : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ := Matrix.of fun k l => A (eR' k) (eC' l) with hF
  refine closure_real_of h01 eR' eC' ?_
  have one_of : ∀ {i j}, i ∈ R → j ∈ C → A i j ≠ 0 → A i j = 1 := fun hi hj hA => by
    have := h01 _ hi _ hj; omega
  have hcorner : ∀ a b, F (Fin.natAdd n a) (Fin.natAdd n b) = if twoK a b then 1 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [hF, hR0, hR1, hC0, hC1, twoK, one_of ha₀ hb₀ h00, one_of ha₁ hb₁ h11, h01', h10]
  have hpX : p ∈ (R.erase a₁).erase a₀ := mem_erase.mpr ⟨hpa₀, mem_erase.mpr ⟨hpa₁, hp⟩⟩
  have hqX : q ∈ (C.erase b₁).erase b₀ := mem_erase.mpr ⟨hqb₀, mem_erase.mpr ⟨hqb₁, hq⟩⟩
  have hcolF : ∀ i b, F (Fin.castAdd 2 i) (Fin.natAdd n b) =
      if i = eR.symm ⟨p, hpX⟩ then 1 else 0 := by
    intro i b
    have hiX := (eR i).2
    have hc := hcol _ (mem_of_mem_erase (mem_of_mem_erase hiX)) (ne_of_mem_erase hiX)
      (ne_of_mem_erase (mem_of_mem_erase hiX))
    have hiff : i = eR.symm ⟨p, hpX⟩ ↔ (eR i : ι) = p := by
      constructor
      · rintro rfl; simp
      · intro e; rw [← Equiv.symm_apply_apply eR i]; congr 1; exact Subtype.ext e
    fin_cases b
    · show F (Fin.castAdd 2 i) (Fin.natAdd n 0) = _
      simp only [hF, Matrix.of_apply, hRc, hC0]
      split_ifs with hi
      · exact one_of (mem_of_mem_erase (mem_of_mem_erase hiX)) hb₀ (hc.1.mpr (hiff.mp hi))
      · exact Classical.byContradiction fun hA => hi (hiff.mpr (hc.1.mp hA))
    · show F (Fin.castAdd 2 i) (Fin.natAdd n 1) = _
      simp only [hF, Matrix.of_apply, hRc, hC1]
      split_ifs with hi
      · exact one_of (mem_of_mem_erase (mem_of_mem_erase hiX)) hb₁ (hc.2.mpr (hiff.mp hi))
      · exact Classical.byContradiction fun hA => hi (hiff.mpr (hc.2.mp hA))
  have hrowF : ∀ a j, F (Fin.natAdd n a) (Fin.castAdd 2 j) =
      if j = eC.symm ⟨q, hqX⟩ then 1 else 0 := by
    intro a j
    have hjX := (eC j).2
    have hr := hrow _ (mem_of_mem_erase (mem_of_mem_erase hjX)) (ne_of_mem_erase hjX)
      (ne_of_mem_erase (mem_of_mem_erase hjX))
    have hiff : j = eC.symm ⟨q, hqX⟩ ↔ (eC j : κ) = q := by
      constructor
      · rintro rfl; simp
      · intro e; rw [← Equiv.symm_apply_apply eC j]; congr 1; exact Subtype.ext e
    fin_cases a
    · show F (Fin.natAdd n 0) (Fin.castAdd 2 j) = _
      simp only [hF, Matrix.of_apply, hR0, hCc]
      split_ifs with hj
      · exact one_of ha₀ (mem_of_mem_erase (mem_of_mem_erase hjX)) (hr.1.mpr (hiff.mp hj))
      · exact Classical.byContradiction fun hA => hj (hiff.mpr (hr.1.mp hA))
    · show F (Fin.natAdd n 1) (Fin.castAdd 2 j) = _
      simp only [hF, Matrix.of_apply, hR1, hCc]
      split_ifs with hj
      · exact one_of ha₁ (mem_of_mem_erase (mem_of_mem_erase hjX)) (hr.2.mpr (hiff.mp hj))
      · exact Classical.byContradiction fun hA => hj (hiff.mpr (hr.2.mp hA))
  have hpqF : F (Fin.castAdd 2 (eR.symm ⟨p, hpX⟩)) (Fin.castAdd 2 (eC.symm ⟨q, hqX⟩)) = 0 := by
    simp only [hF, Matrix.of_apply, hRc, hCc, Equiv.apply_symm_apply]; exact hpq
  rcases hX with hX | hX
  · exact twoPath_closure_member G hG F hcorner _ _ hcolF hrowF hpqF (Equiv.refl _)
      (Equiv.refl _) false (fun i j => by simp [hF, hRc, hCc, hX])
  · exact twoPath_closure_member G hG F hcorner _ _ hcolF hrowF hpqF (Equiv.refl _)
      (Equiv.refl _) true (fun i j => by simp [hF, hRc, hCc, hX, Matrix.transpose_apply])

end Bridges

end ABW
