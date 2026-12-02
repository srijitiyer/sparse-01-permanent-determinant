import ABWStepT2

/-!
# Milestone 7: the P6 residual (`C1P6Res`) through the thread rule with exact `K₂` components

The setting of `C1P6Res`: an even thread `P = p₀ - x₀ - y₀ - q` of length 2 (`p₀ = cs 0`,
`x₀ = rs 0`, `y₀ = cs 1`, `q = rs 1`), ends of degrees `a, b ≥ 3`, not adjacent, in a 2-connected
bridgeless graph without P4\* configurations; the child `H - P` is not a member, and the child
`X₂ = H - P - p₀ - q` has `J ≥ 1` components with one row and one column (`K₂`): each is a second
thread `p₀ - x - y - q` of length 2 (`EvenThreadIn.k2_comp`).

**The rule.** Instead of the parallel-thread identity, the thread rule P7 on `P` itself:
`pm(H) = pm(H - P) + pm(X₂)`, with

* `b′(H - P) ≤ cb [a, b]` (a connected non-member);
* `b′(X₂) = h(K₂)^J · B_rest`, where each `K₂` component is bounded **exactly** by
  `h(K₂) = μ⁻²θ⁻⁴`, and every other component has `bComp ≤ 1` (`comp₂_member`: P4\* excludes the
  admitted members with two or three attachment edges, `M₈` has `h ≤ 0.90465`, four attachment
  edges give `h ≤ 1`).

The two thread vertices of a `K₂` component have degree 2, so in `Ψ(X₂)/Ψ(H)` they contribute
`r(2)² = θ²`, and `θ² h(K₂) = μ⁻²θ⁻²`: a `K₂` component costs exactly one more factor
`μ⁻²θ⁻²` (`p6k_accounting`). The factor is then (`n₀ = a - 1 - J`, `n_q = b - 1 - J`)

`μ⁻²θ⁻² r(a) r(b) cb[a,b] + μ⁻⁴θ⁻² θ₀^{(a-3)+(b-3)} (μ⁻²θ⁻²)^J θ₀^{n₀+n_q} B_rest`,

and it is `≤ c*` with `B_rest ≤ 1` for every `(J, a, b)` except four (`p6k_num`, eight rows
`row_A1` … `row_E2`; the tightest is `J = 1`, ends `(4, 4)`: `0.99974 c*`):

* `(J, a, b) = (2, 3, 3)`, `(3, 4, 4)`: `H` is `θ(3,3,3)` or `θ(3,3,3,3)`, a member
  (`p6Mat_three`, `p6Mat_four`): contradiction;
* `(J, a, b) = (1, 3, 3)`, `(2, 4, 4)`: the `J + 1` threads with `p₀`, `q` form `Z = C₆` or
  `θ(3,3,3)`, cut off by the two edges `p₀ u`, `q w`. If `u`, `w` have degree `≥ 3`, this is a P4\*
  configuration; otherwise the only other component of `X₂` (it contains `u` and `w`) is `M₈` or
  a non-member with a vertex of degree `≤ 2`, so `B_rest ≤ 0.90465`, and the rows `row_E1`
  (`0.98833 c*`), `row_E2` (`0.98154 c*`) close.

No frame and no parallel-thread identity is needed. `c1P6Res : C1P6Res ι κ`, and
`theoremA_of_res6 : (∀ ι κ, C1T1Res ι κ) → TheoremA`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

/-! ### The numeric rows -/

section Rows

/-- The second-child term of the thread rule with `J` `K₂` components and `θ₀`-exponent `e`:
`μ⁻⁴θ⁻² (μ⁻²θ⁻²)^J θ₀^e`. -/
noncomputable def p6kTerm (J e : ℕ) : ℝ := μ⁻¹ ^ 4 * θ⁻¹ ^ 2 * ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ J * θ₀ ^ e)

theorem p6kTerm_nonneg (J e : ℕ) : 0 ≤ p6kTerm J e := by
  have := μ_pos; have := θ_pos; have := θ₀_pos; unfold p6kTerm; positivity

theorem p6kTerm_anti {J e e' : ℕ} (h : e ≤ e') : p6kTerm J e' ≤ p6kTerm J e := by
  have := μ_pos; have := θ_pos; have hθ₀ := θ₀_pos
  unfold p6kTerm
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hθ₀.le θ₀_le_one h) (by positivity)) (by positivity)

/-- `μ⁻²θ⁻²θ₀² ≤ 1` (`θ₀ ≤ μθ`). -/
theorem qθ₀_sq_le_one : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * θ₀ ^ 2 ≤ 1 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * θ₀ ^ 2 = θ₀ ^ 2 / (μ ^ 2 * θ ^ 2) := by field_simp
  rw [e, div_le_one (by positivity)]
  calc θ₀ ^ 2 ≤ (0.8945098943 : ℝ) ^ 2 := by gcongr; exact θ₀_le
    _ ≤ (1.2548346928 : ℝ) ^ 2 * θ ^ 2 := by norm_num [θ]
    _ ≤ μ ^ 2 * θ ^ 2 := by gcongr; exact μ_ge

theorem p6kTerm_shift (J e : ℕ) :
    p6kTerm (J + 1) (e + 2) = p6kTerm J e * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * θ₀ ^ 2) := by
  unfold p6kTerm; ring

/-- `J ≥ 4` threads: `p6kTerm J e ≤ p6kTerm 4 4` when `e ≥ 2J - 4`. -/
theorem p6kTerm_le_four {J e : ℕ} (hJ : 4 ≤ J) (he : 2 * J ≤ e + 4) :
    p6kTerm J e ≤ p6kTerm 4 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, J = k + 4 := ⟨J - 4, by omega⟩
  refine (p6kTerm_anti (show 2 * k + 4 ≤ e by omega)).trans ?_
  clear he hJ
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [show k + 1 + 4 = (k + 4) + 1 by omega, show 2 * (k + 1) + 4 = (2 * k + 4) + 2 by omega,
      p6kTerm_shift]
    calc p6kTerm (k + 4) (2 * k + 4) * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * θ₀ ^ 2)
        ≤ p6kTerm (k + 4) (2 * k + 4) * 1 :=
          mul_le_mul_of_nonneg_left qθ₀_sq_le_one (p6kTerm_nonneg _ _)
      _ ≤ p6kTerm 4 4 := by rw [mul_one]; exact ih

/-- `J = 1`, ends of degree `≥ 4`: `θ₀²/(μ²θ²) + θ₀⁶/(μ⁶θ⁴) ≤ c*` (value `0.99974 c*`). -/
theorem row_A1 : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (θ₀ * θ₀) * 1 + p6kTerm 1 6 ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (θ₀ * θ₀) * 1 + p6kTerm 1 6 =
      θ₀ ^ 2 / (μ ^ 2 * θ ^ 2) + θ₀ ^ 6 / (μ ^ 6 * θ ^ 4) := by
    unfold p6kTerm; field_simp; ring
  rw [e, cStar]
  calc θ₀ ^ 2 / (μ ^ 2 * θ ^ 2) + θ₀ ^ 6 / (μ ^ 6 * θ ^ 4)
      ≤ (0.8945098943 : ℝ) ^ 2 / ((1.2548346928 : ℝ) ^ 2 * θ ^ 2) +
        (0.8945098943 : ℝ) ^ 6 / ((1.2548346928 : ℝ) ^ 6 * θ ^ 4) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- `J = 2`, ends of degree `≥ 4`, not both 4: value `0.95476 c*`. -/
theorem row_A2 : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (θ₀ * θ₀) * 1 + p6kTerm 2 6 ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (θ₀ * θ₀) * 1 + p6kTerm 2 6 =
      θ₀ ^ 2 / (μ ^ 2 * θ ^ 2) + θ₀ ^ 6 / (μ ^ 8 * θ ^ 6) := by
    unfold p6kTerm; field_simp; ring
  rw [e, cStar]
  calc θ₀ ^ 2 / (μ ^ 2 * θ ^ 2) + θ₀ ^ 6 / (μ ^ 8 * θ ^ 6)
      ≤ (0.8945098943 : ℝ) ^ 2 / ((1.2548346928 : ℝ) ^ 2 * θ ^ 2) +
        (0.8945098943 : ℝ) ^ 6 / ((1.2548346928 : ℝ) ^ 8 * θ ^ 6) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- `J = 3`, ends of degree `≥ 4`, not both 4: value `0.95987 c*`. -/
theorem row_A3 : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (θ₀ * θ₀) * 1 + p6kTerm 3 4 ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (θ₀ * θ₀) * 1 + p6kTerm 3 4 =
      θ₀ ^ 2 / (μ ^ 2 * θ ^ 2) + θ₀ ^ 4 / (μ ^ 10 * θ ^ 8) := by
    unfold p6kTerm; field_simp; ring
  rw [e, cStar]
  calc θ₀ ^ 2 / (μ ^ 2 * θ ^ 2) + θ₀ ^ 4 / (μ ^ 10 * θ ^ 8)
      ≤ (0.8945098943 : ℝ) ^ 2 / ((1.2548346928 : ℝ) ^ 2 * θ ^ 2) +
        (0.8945098943 : ℝ) ^ 4 / ((1.2548346928 : ℝ) ^ 10 * θ ^ 8) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- `J ≥ 4`: value `0.92207 c*` at `J = 4`. -/
theorem row_A4 : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (θ₀ * θ₀) * 1 + p6kTerm 4 4 ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (θ₀ * θ₀) * 1 + p6kTerm 4 4 =
      θ₀ ^ 2 / (μ ^ 2 * θ ^ 2) + θ₀ ^ 4 / (μ ^ 12 * θ ^ 10) := by
    unfold p6kTerm; field_simp; ring
  rw [e, cStar]
  calc θ₀ ^ 2 / (μ ^ 2 * θ ^ 2) + θ₀ ^ 4 / (μ ^ 12 * θ ^ 10)
      ≤ (0.8945098943 : ℝ) ^ 2 / ((1.2548346928 : ℝ) ^ 2 * θ ^ 2) +
        (0.8945098943 : ℝ) ^ 4 / ((1.2548346928 : ℝ) ^ 12 * θ ^ 10) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- `J = 1`, ends of degrees `3` and `≥ 4`: value `0.95799 c*`. -/
theorem row_B1 : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (θ * θ₀) * cStar + p6kTerm 1 4 ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (θ * θ₀) * cStar + p6kTerm 1 4 =
      θ₀ / (3 * θ ^ 5) + θ₀ ^ 4 / (μ ^ 6 * θ ^ 4) := by
    unfold p6kTerm cStar; field_simp; ring
  rw [e, cStar]
  calc θ₀ / (3 * θ ^ 5) + θ₀ ^ 4 / (μ ^ 6 * θ ^ 4)
      ≤ (0.8945098943 : ℝ) / (3 * θ ^ 5) +
        (0.8945098943 : ℝ) ^ 4 / ((1.2548346928 : ℝ) ^ 6 * θ ^ 4) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- `J = 2`, ends of degrees `3` and `≥ 4`: value `0.96578 c*`. -/
theorem row_B2 : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (θ * θ₀) * cStar + p6kTerm 2 2 ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (θ * θ₀) * cStar + p6kTerm 2 2 =
      θ₀ / (3 * θ ^ 5) + θ₀ ^ 2 / (μ ^ 8 * θ ^ 6) := by
    unfold p6kTerm cStar; field_simp; ring
  rw [e, cStar]
  calc θ₀ / (3 * θ ^ 5) + θ₀ ^ 2 / (μ ^ 8 * θ ^ 6)
      ≤ (0.8945098943 : ℝ) / (3 * θ ^ 5) +
        (0.8945098943 : ℝ) ^ 2 / ((1.2548346928 : ℝ) ^ 8 * θ ^ 6) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- `J = 1`, ends `(3, 3)`, the rest bounded by `h(M₈) ≤ 0.90465`: value `0.98833 c*`. -/
theorem row_E1 : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (θ * θ) * cStar + p6kTerm 1 2 * 0.90465 ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (θ * θ) * cStar + p6kTerm 1 2 * 0.90465 =
      1 / (3 * θ ^ 4) + 0.90465 * θ₀ ^ 2 / (μ ^ 6 * θ ^ 4) := by
    unfold p6kTerm cStar; field_simp; ring
  rw [e, cStar]
  calc 1 / (3 * θ ^ 4) + 0.90465 * θ₀ ^ 2 / (μ ^ 6 * θ ^ 4)
      ≤ 1 / (3 * θ ^ 4) +
        0.90465 * (0.8945098943 : ℝ) ^ 2 / ((1.2548346928 : ℝ) ^ 6 * θ ^ 4) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- `J = 2`, ends `(4, 4)`, the rest bounded by `h(M₈) ≤ 0.90465`: value `0.98154 c*`. -/
theorem row_E2 : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (θ₀ * θ₀) * 1 + p6kTerm 2 4 * 0.90465 ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (θ₀ * θ₀) * 1 + p6kTerm 2 4 * 0.90465 =
      θ₀ ^ 2 / (μ ^ 2 * θ ^ 2) + 0.90465 * θ₀ ^ 4 / (μ ^ 8 * θ ^ 6) := by
    unfold p6kTerm; field_simp; ring
  rw [e, cStar]
  calc θ₀ ^ 2 / (μ ^ 2 * θ ^ 2) + 0.90465 * θ₀ ^ 4 / (μ ^ 8 * θ ^ 6)
      ≤ (0.8945098943 : ℝ) ^ 2 / ((1.2548346928 : ℝ) ^ 2 * θ ^ 2) +
        0.90465 * (0.8945098943 : ℝ) ^ 4 / ((1.2548346928 : ℝ) ^ 8 * θ ^ 6) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- The second-child term in the form produced by the accounting: `1/(ψ a ψ b)` becomes
`θ₀^{(a-3)+(b-3)}`. -/
theorem p6k_term_eq {a b J n : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (B : ℝ) :
    μ⁻¹ ^ 4 * θ⁻¹ ^ 2 / (ψ a * ψ b) * ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ J * θ₀ ^ n * B) =
      p6kTerm J ((a - 3) + (b - 3) + n) * B := by
  unfold p6kTerm
  rw [div_eq_mul_inv, mul_inv, Cut.ψ_inv_of_ge ha, Cut.ψ_inv_of_ge hb, pow_add, pow_add]
  ring

/-- **The numeric part**: the thread-rule factor with `J ≥ 1` `K₂` components and the rest
bounded by `B ≤ 1` is `≤ c*`, except for `(J, a, b) ∈ {(1,3,3), (2,4,4)}` (two leaf ends) and
`(2,3,3)`, `(3,4,4)` (`θ` graphs). -/
theorem p6k_num {a b J : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hJ : 1 ≤ J) (hJa : J + 1 ≤ a)
    (hJb : J + 1 ≤ b) (hE1 : ¬ ((J = 1 ∨ J = 2) ∧ a = J + 2 ∧ b = J + 2))
    (hE3 : ¬ ((J = 2 ∨ J = 3) ∧ a = J + 1 ∧ b = J + 1)) {B : ℝ} (hB : B ≤ 1) :
    μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (r a * r b) * cb [a, b] +
      μ⁻¹ ^ 4 * θ⁻¹ ^ 2 / (ψ a * ψ b) *
        ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ J * θ₀ ^ ((a - 1 - J) + (b - 1 - J)) * B) ≤ cStar := by
  rw [p6k_term_eq ha hb]
  set e := (a - 3) + (b - 3) + ((a - 1 - J) + (b - 1 - J)) with he
  have hT := p6kTerm_nonneg J e
  have hB' : p6kTerm J e * B ≤ p6kTerm J e := mul_le_of_le_one_right hT hB
  refine (add_le_add_left hB' _).trans ?_
  rcases (show a = 3 ∨ 4 ≤ a by omega) with rfl | ha4 <;>
    rcases (show b = 3 ∨ 4 ≤ b by omega) with rfl | hb4
  · exfalso
    rcases (show J = 1 ∨ J = 2 by omega) with rfl | rfl
    · exact hE1 ⟨Or.inl rfl, rfl, rfl⟩
    · exact hE3 ⟨Or.inl rfl, rfl, rfl⟩
  · rw [r_of_le le_rfl, r_of_gt (by omega), cb_pair_low (Or.inl le_rfl)]
    rcases (show J = 1 ∨ J = 2 by omega) with rfl | rfl
    · exact (add_le_add_left (p6kTerm_anti (by omega : 4 ≤ e)) _).trans row_B1
    · exact (add_le_add_left (p6kTerm_anti (by omega : 2 ≤ e)) _).trans row_B2
  · rw [r_of_gt (by omega), r_of_le le_rfl, cb_pair_low (Or.inr le_rfl), mul_comm θ₀ θ]
    rcases (show J = 1 ∨ J = 2 by omega) with rfl | rfl
    · exact (add_le_add_left (p6kTerm_anti (by omega : 4 ≤ e)) _).trans row_B1
    · exact (add_le_add_left (p6kTerm_anti (by omega : 2 ≤ e)) _).trans row_B2
  · rw [r_of_gt (by omega), r_of_gt (by omega), cb_pair_high (by omega) (by omega)]
    rcases (show J = 1 ∨ J = 2 ∨ J = 3 ∨ 4 ≤ J by omega) with rfl | rfl | rfl | hJ4
    · exact (add_le_add_left (p6kTerm_anti (by omega : 6 ≤ e)) _).trans row_A1
    · have : ¬ (a = 4 ∧ b = 4) := fun h' => hE1 ⟨Or.inr rfl, by omega, by omega⟩
      exact (add_le_add_left (p6kTerm_anti (by omega : 6 ≤ e)) _).trans row_A2
    · have : ¬ (a = 4 ∧ b = 4) := fun h' => hE3 ⟨Or.inr rfl, by omega, by omega⟩
      exact (add_le_add_left (p6kTerm_anti (by omega : 4 ≤ e)) _).trans row_A3
    · exact (add_le_add_left (p6kTerm_le_four hJ4 (by omega)) _).trans row_A4

/-- **Exceptional configurations `(1, 3, 3)` and `(2, 4, 4)`** with the rest bounded by
`h(M₈) ≤ 0.90465`. -/
theorem p6k_num_E {a b J : ℕ} (hE : (J = 1 ∨ J = 2) ∧ a = J + 2 ∧ b = J + 2) {B : ℝ}
    (hB : B ≤ 0.90465) :
    μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (r a * r b) * cb [a, b] +
      μ⁻¹ ^ 4 * θ⁻¹ ^ 2 / (ψ a * ψ b) *
        ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ J * θ₀ ^ ((a - 1 - J) + (b - 1 - J)) * B) ≤ cStar := by
  obtain ⟨hJ, rfl, rfl⟩ := hE
  rw [p6k_term_eq (by omega) (by omega)]
  rcases hJ with rfl | rfl
  · rw [r_of_le le_rfl, cb_pair_low (Or.inl le_rfl)]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left hB (p6kTerm_nonneg _ _)) _).trans row_E1
  · rw [r_of_gt (by omega), cb_pair_high (by omega) (by omega)]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left hB (p6kTerm_nonneg _ _)) _).trans row_E2

end Rows

/-! ### `K₂` components of `H - P - p₀ - q`: second threads of length 2 -/

section K2

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ}

/-- A thread `p₀ - x - y - q` of length 2 parallel to the thread `P` (`p₀ = cs 0`, `q = rs 1`),
with `x`, `y` outside `P` and of degree 2. -/
structure K2Thr (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (rs : ℕ → ι) (cs : ℕ → κ) (x : ι)
    (y : κ) : Prop where
  memx : x ∈ R \ (Ico 0 2).image rs
  memy : y ∈ C \ (Ico 0 2).image cs
  exy : A x y = 1
  exp : A x (cs 0) = 1
  eqy : A (rs 1) y = 1
  nx : ∀ j ∈ C, A x j ≠ 0 → j = cs 0 ∨ j = y
  ny : ∀ i ∈ R, A i y ≠ 0 → i = x ∨ i = rs 1
  dx : rdeg A C x = 2
  dy : cdeg A R y = 2

omit [DecidableEq ι] [DecidableEq κ] in
/-- A set inside `{x, y}` with at least two elements contains both. -/
theorem mem_of_subset_pair {α : Type*} [DecidableEq α] {s : Finset α} {x y : α}
    (hs : s ⊆ {x, y}) (h2 : 2 ≤ s.card) : x ∈ s ∧ y ∈ s ∧ s.card = 2 := by
  have hle : ({x, y} : Finset α).card ≤ 2 := card_le_two
  have heq : s = {x, y} := eq_of_subset_of_card_le hs (by have := card_le_card hs; omega)
  refine ⟨heq ▸ mem_insert_self _ _, heq ▸ mem_insert_of_mem (mem_singleton_self _), ?_⟩
  have := card_le_card hs; omega

/-- **A component of `H - P - p₀ - q` with one row and one column** (`P` of length 2, minimum
degree 2) is a second thread `p₀ - x - y - q` of length 2. -/
theorem EvenThreadIn.k2_comp (h01 : ZeroOneOn A R C) (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v)
    (h : EvenThreadIn A R C rs cs 1) {Y : Finset ι × Finset κ}
    (hY : Y ∈ comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs))
    (h1 : Y.1.card = 1) (h2 : Y.2.card = 1) :
    ∃ x y, Y = ({x}, {y}) ∧ K2Thr A R C rs cs x y := by
  obtain ⟨x, hx⟩ := card_eq_one.mp h1
  obtain ⟨y, hy⟩ := card_eq_one.mp h2
  have hpart := closedPart_of_mem_comps hY
  obtain ⟨hR, hC⟩ := h.closed_attach hpart
  have hxY : x ∈ Y.1 := by rw [hx]; exact mem_singleton_self x
  have hyY : y ∈ Y.2 := by rw [hy]; exact mem_singleton_self y
  have hxX : x ∈ R \ (Ico 0 2).image rs := hpart.subR hxY
  have hyX : y ∈ C \ (Ico 0 2).image cs := hpart.subC hyY
  have hxR := (mem_sdiff.mp hxX).1
  have hyC := (mem_sdiff.mp hyX).1
  have nx : ∀ j ∈ C, A x j ≠ 0 → j = cs 0 ∨ j = y := by
    intro j hj hA
    rcases hR x hxY j hj hA with h' | h'
    · rw [hy, mem_singleton] at h'; exact Or.inr h'
    · exact Or.inl h'
  have ny : ∀ i ∈ R, A i y ≠ 0 → i = x ∨ i = rs 1 := by
    intro i hi hA
    rcases hC y hyY i hi hA with h' | h'
    · rw [hx, mem_singleton] at h'; exact Or.inl h'
    · exact Or.inr h'
  have sx : C.filter (fun j => A x j ≠ 0) ⊆ {cs 0, y} := fun j hj => by
    obtain ⟨hjC, hA⟩ := mem_filter.mp hj
    rcases nx j hjC hA with rfl | rfl <;> simp
  have sy : R.filter (fun i => A i y ≠ 0) ⊆ {x, rs 1} := fun i hi => by
    obtain ⟨hiR, hA⟩ := mem_filter.mp hi
    rcases ny i hiR hA with rfl | rfl <;> simp
  have dx : 2 ≤ rdeg A C x := hmin (.inl x) (inl_mem_disjSum.mpr hxR)
  have dy : 2 ≤ cdeg A R y := hmin (.inr y) (inr_mem_disjSum.mpr hyC)
  obtain ⟨mx1, mx2, cx⟩ := mem_of_subset_pair sx dx
  obtain ⟨my1, my2, cy⟩ := mem_of_subset_pair sy dy
  have one : ∀ {i j}, i ∈ R → j ∈ C → A i j ≠ 0 → A i j = 1 := fun hi hj hA => by
    have := h01 _ hi _ hj; omega
  exact ⟨x, y, Prod.ext hx hy, hxX, hyX, one hxR hyC (mem_filter.mp mx2).2,
    one hxR (h.mem_c 0 (by omega)) (mem_filter.mp mx1).2,
    one (h.mem_r 1 le_rfl) hyC (mem_filter.mp my2).2, nx, ny, cx, cy⟩

/-- **`h(K₂) = μ⁻²θ⁻⁴`**, the bound of a `K₂` component. -/
theorem bComp_K2 {x : ι} {y : κ} (hxy : A x y = 1) : bComp A {x} {y} = (μ ^ 2 * θ ^ 4)⁻¹ := by
  rw [bComp_of_member (isMemberPart_K2 hxy)]
  have hpm : permSub A {x} {y} = 1 := by
    rw [permSub_row_single A (mem_singleton_self x) (mem_singleton_self y)
      (fun c hc hne => absurd (mem_singleton.mp hc) hne), hxy, one_mul, erase_singleton,
      erase_singleton, permSub_empty]
  have hr : rdeg A {y} x = 1 := by
    unfold rdeg; rw [filter_singleton, if_pos (by rw [hxy]; norm_num), card_singleton]
  have hc : cdeg A {x} y = 1 := by
    unfold cdeg; rw [filter_singleton, if_pos (by rw [hxy]; norm_num), card_singleton]
  have hΨ : Psi A {x} {y} = μ ^ 2 * θ ^ 4 := by
    unfold Psi
    rw [card_singleton, card_singleton, prod_singleton, prod_singleton, hr, hc, ψ_one]
    ring
  rw [hpm, hΨ]; push_cast; rw [one_div]

end K2

/-! ### `θ` parts: `C₆`, `θ(3,3,3)`, `θ(3,3,3,3)` -/

section Theta

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ}

/-- The pattern `p6K t` as a matrix: `t` paths of length 3 between a column and a row. -/
def p6Mat (t : ℕ) : Matrix (Fin (t + 1)) (Fin (t + 1)) ℕ :=
  Matrix.of fun a b => if p6K t a b then 1 else 0

theorem p6Mat_two : p6Mat 2 = E02 := by decide
theorem p6Mat_three : p6Mat 3 = E03 := by decide
theorem p6Mat_four : p6Mat 4 = E06 := by decide

theorem p6Mat_mem {t : ℕ} (ht : t = 2 ∨ t = 3 ∨ t = 4) : p6Mat t ∈ membersOfSize (t + 1) := by
  rcases ht with rfl | rfl | rfl
  · rw [p6Mat_two]; simp [membersOfSize]
  · rw [p6Mat_three]; simp [membersOfSize]
  · rw [p6Mat_four]; simp [membersOfSize]

theorem p6Mat_pjZ {t : ℕ} (ht : t = 2 ∨ t = 3) : p6Mat t ∈ PairJoin.pjZOfSize (t + 1) := by
  rcases ht with rfl | rfl
  · rw [p6Mat_two]; simp [PairJoin.pjZOfSize]
  · rw [p6Mat_three]; simp [PairJoin.pjZOfSize]

/-- **The enumeration of a `θ` part.** `t` threads `p₀ - xr i - yc i - q` of length 2, with no
other edges among these vertices, carry the pattern `p6Mat t`. -/
theorem theta_enum {t : ℕ} (xr : Fin t → ι) (yc : Fin t → κ) {p₀ : κ} {q : ι}
    (hxr : Function.Injective xr) (hyc : Function.Injective yc)
    (hqx : ∀ i, xr i ≠ q) (hpy : ∀ i, yc i ≠ p₀)
    (h1 : ∀ i, A (xr i) p₀ = 1) (h2 : ∀ i, A (xr i) (yc i) = 1) (h3 : ∀ i, A q (yc i) = 1)
    (h4 : ∀ i j, i ≠ j → A (xr i) (yc j) = 0) (h5 : A q p₀ = 0) :
    ∃ (eR : Fin (t + 1) ≃ ↥(insert q (univ.image xr)))
      (eC : Fin (t + 1) ≃ ↥(insert p₀ (univ.image yc))),
      ∀ a b, A (eR a) (eC b) = p6Mat t a b := by
  let ar : Fin (t + 1) → ι := Fin.snoc (α := fun _ => ι) xr q
  let bc : Fin (t + 1) → κ := Fin.cons (α := fun _ => κ) p₀ yc
  have ar_last : ar (Fin.last t) = q := Fin.snoc_last (α := fun _ => ι) _ _
  have ar_cs : ∀ i, ar i.castSucc = xr i := fun i => Fin.snoc_castSucc (α := fun _ => ι) _ _ _
  have bc_zero : bc 0 = p₀ := Fin.cons_zero (α := fun _ => κ) _ _
  have bc_succ : ∀ j, bc j.succ = yc j := fun j => Fin.cons_succ (α := fun _ => κ) _ _ _
  have ar_mem : ∀ a, ar a ∈ insert q (univ.image xr) := by
    intro a
    induction a using Fin.lastCases with
    | last => rw [ar_last]; exact mem_insert_self _ _
    | cast i => rw [ar_cs]; exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  have bc_mem : ∀ b, bc b ∈ insert p₀ (univ.image yc) := by
    intro b
    induction b using Fin.cases with
    | zero => rw [bc_zero]; exact mem_insert_self _ _
    | succ j => rw [bc_succ]; exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  have ar_inj : Function.Injective ar := by
    intro a a' e
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast i => rw [ar_last, ar_cs] at e; exact absurd e.symm (hqx i)
    | cast i =>
      induction a' using Fin.lastCases with
      | last => rw [ar_last, ar_cs] at e; exact absurd e (hqx i)
      | cast j => rw [ar_cs, ar_cs] at e; rw [hxr e]
  have bc_inj : Function.Injective bc := by
    intro b b' e
    induction b using Fin.cases with
    | zero =>
      induction b' using Fin.cases with
      | zero => rfl
      | succ j => rw [bc_zero, bc_succ] at e; exact absurd e.symm (hpy j)
    | succ i =>
      induction b' using Fin.cases with
      | zero => rw [bc_zero, bc_succ] at e; exact absurd e (hpy i)
      | succ j => rw [bc_succ, bc_succ] at e; rw [hyc e]
  have ar_surj : ∀ z ∈ insert q (univ.image xr), ∃ a, ar a = z := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨Fin.last t, ar_last⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.mp hz
      exact ⟨i.castSucc, ar_cs i⟩
  have bc_surj : ∀ z ∈ insert p₀ (univ.image yc), ∃ b, bc b = z := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨0, bc_zero⟩
    · obtain ⟨j, -, rfl⟩ := mem_image.mp hz
      exact ⟨j.succ, bc_succ j⟩
  refine ⟨Equiv.ofBijective (fun a => ⟨ar a, ar_mem a⟩) ⟨fun a a' e => ar_inj
      (congrArg Subtype.val e), fun ⟨z, hz⟩ => by
        obtain ⟨a, ha⟩ := ar_surj z hz; exact ⟨a, Subtype.ext ha⟩⟩,
    Equiv.ofBijective (fun b => ⟨bc b, bc_mem b⟩) ⟨fun b b' e => bc_inj
      (congrArg Subtype.val e), fun ⟨z, hz⟩ => by
        obtain ⟨b, hb⟩ := bc_surj z hz; exact ⟨b, Subtype.ext hb⟩⟩, fun a b => ?_⟩
  simp only [Equiv.ofBijective_apply]
  unfold p6Mat p6K
  rw [Matrix.of_apply]
  induction a using Fin.lastCases with
  | last =>
    rw [ar_last]
    induction b using Fin.cases with
    | zero => rw [bc_zero, h5]; simp
    | succ j => rw [bc_succ, h3 j]; simp
  | cast i =>
    rw [ar_cs]
    induction b using Fin.cases with
    | zero => rw [bc_zero, h1 i]; simp
    | succ j =>
      rw [bc_succ]
      by_cases hij : j = i
      · subst hij; rw [h2 j]; simp
      · rw [h4 i j (Ne.symm hij)]
        have : (j : ℕ) ≠ i := fun e => hij (Fin.ext e)
        simp [this]

end Theta

/-! ### The accounting of the `K₂` components -/

section Accounting

variable {ι κ β : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq β]

/-- **The `K₂` accounting.** The components `Y` of `X₂` with `P Y` (the `K₂` components) have
bound `h(K₂) = μ⁻²θ⁻⁴`, a row `fx Y` among the neighbours `s₀` of `p₀` and a column `fy Y` among
the neighbours `s_q` of `q`, both of degree 2 (`r = θ`). Each contributes `θ² h(K₂) = μ⁻²θ⁻²`; the
other neighbours contribute at most `θ₀` each. -/
theorem p6k_accounting {s₀ : Finset ι} {sq : Finset κ} {cmp : Finset β} (P : β → Prop)
    [DecidablePred P] (fx : β → ι) (fy : β → κ) (dr : ι → ℕ) (dc : κ → ℕ) (bc : β → ℝ)
    (hfx : ∀ Y ∈ cmp.filter P, ∀ Y' ∈ cmp.filter P, fx Y = fx Y' → Y = Y')
    (hfy : ∀ Y ∈ cmp.filter P, ∀ Y' ∈ cmp.filter P, fy Y = fy Y' → Y = Y')
    (hs₀ : ∀ Y ∈ cmp.filter P, fx Y ∈ s₀) (hsq : ∀ Y ∈ cmp.filter P, fy Y ∈ sq)
    (hdx : ∀ Y ∈ cmp.filter P, dr (fx Y) = 2) (hdy : ∀ Y ∈ cmp.filter P, dc (fy Y) = 2)
    (hb : ∀ Y ∈ cmp.filter P, bc Y = (μ ^ 2 * θ ^ 4)⁻¹)
    (hb0 : ∀ Y ∈ cmp, 0 ≤ bc Y) :
    (∏ i ∈ s₀, r (dr i)) * (∏ j ∈ sq, r (dc j)) * ∏ Y ∈ cmp, bc Y ≤
      (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ (cmp.filter P).card *
        θ₀ ^ ((s₀.card - (cmp.filter P).card) + (sq.card - (cmp.filter P).card)) *
          ∏ Y ∈ cmp.filter (fun Y => ¬ P Y), bc Y := by
  have hθ := θ_pos; have hθ₀ := θ₀_pos; have hμ := μ_pos
  have hKr : (cmp.filter P).image fx ⊆ s₀ := fun i hi => by
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp hi; exact hs₀ Y hY
  have hKc : (cmp.filter P).image fy ⊆ sq := fun j hj => by
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp hj; exact hsq Y hY
  have cKr : ((cmp.filter P).image fx).card = (cmp.filter P).card :=
    card_image_of_injOn (fun Y hY Y' hY' e => hfx Y hY Y' hY' e)
  have cKc : ((cmp.filter P).image fy).card = (cmp.filter P).card :=
    card_image_of_injOn (fun Y hY Y' hY' e => hfy Y hY Y' hY' e)
  have pKr : ∏ i ∈ (cmp.filter P).image fx, r (dr i) = θ ^ (cmp.filter P).card := by
    rw [prod_image hfx, prod_congr rfl (fun Y hY => by rw [hdx Y hY, r_of_le (by norm_num)]),
      prod_const]
  have pKc : ∏ j ∈ (cmp.filter P).image fy, r (dc j) = θ ^ (cmp.filter P).card := by
    rw [prod_image hfy, prod_congr rfl (fun Y hY => by rw [hdy Y hY, r_of_le (by norm_num)]),
      prod_const]
  have pK : ∏ Y ∈ cmp.filter P, bc Y = ((μ ^ 2 * θ ^ 4)⁻¹) ^ (cmp.filter P).card := by
    rw [prod_congr rfl hb, prod_const]
  rw [← prod_sdiff hKr, ← prod_sdiff hKc, ← prod_filter_mul_prod_filter_not cmp P, pKr, pKc, pK]
  have b₀ : ∏ i ∈ s₀ \ (cmp.filter P).image fx, r (dr i) ≤ θ₀ ^ (s₀.card - (cmp.filter P).card) := by
    rw [← cKr, ← card_sdiff hKr]; exact prod_r_le_finset _ _
  have b_q : ∏ j ∈ sq \ (cmp.filter P).image fy, r (dc j) ≤
      θ₀ ^ (sq.card - (cmp.filter P).card) := by
    rw [← cKc, ← card_sdiff hKc]; exact prod_r_le_finset _ _
  have hrest : 0 ≤ ∏ Y ∈ cmp.filter (fun Y => ¬ P Y), bc Y :=
    prod_nonneg fun Y hY => hb0 Y (mem_filter.mp hY).1
  have hq : θ * θ * (μ ^ 2 * θ ^ 4)⁻¹ = μ⁻¹ ^ 2 * θ⁻¹ ^ 2 := by field_simp; ring
  calc (∏ i ∈ s₀ \ (cmp.filter P).image fx, r (dr i)) * θ ^ (cmp.filter P).card *
        ((∏ j ∈ sq \ (cmp.filter P).image fy, r (dc j)) * θ ^ (cmp.filter P).card) *
        (((μ ^ 2 * θ ^ 4)⁻¹) ^ (cmp.filter P).card * ∏ Y ∈ cmp.filter (fun Y => ¬ P Y), bc Y)
      = ((∏ i ∈ s₀ \ (cmp.filter P).image fx, r (dr i)) *
          (∏ j ∈ sq \ (cmp.filter P).image fy, r (dc j))) *
          (θ * θ * (μ ^ 2 * θ ^ 4)⁻¹) ^ (cmp.filter P).card *
            ∏ Y ∈ cmp.filter (fun Y => ¬ P Y), bc Y := by
        rw [mul_pow, mul_pow]; ring
    _ ≤ (θ₀ ^ (s₀.card - (cmp.filter P).card) * θ₀ ^ (sq.card - (cmp.filter P).card)) *
          (θ * θ * (μ ^ 2 * θ ^ 4)⁻¹) ^ (cmp.filter P).card *
            ∏ Y ∈ cmp.filter (fun Y => ¬ P Y), bc Y := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hrest
        exact mul_le_mul b₀ b_q (prod_r_nonneg' _ _) (by positivity)
    _ = _ := by rw [hq, ← pow_add]; ring

end Accounting

/-! ### The thread rule on `P` -/

section Assembly

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ}

/-- **The thread rule on `P` (`L = 2`) with the accounting of the second child.** -/
theorem p6k_rule (h : EvenThreadIn A R C rs cs 1) {B₁ B₂ Brest : ℝ} {J n : ℕ}
    (hIH₁ : IHBound A (R \ (Ico 0 1).image rs) (C \ (Ico 1 2).image cs) B₁)
    (hIH₂ : IHBound A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs) B₂)
    (hB₁ : B₁ ≤ cb [cdeg A R (cs 0), rdeg A C (rs 1)])
    (hacc : (∏ i ∈ (R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0), r (rdeg A C i)) *
        (∏ j ∈ (C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0), r (cdeg A R j)) *
          B₂ ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ J * θ₀ ^ n * Brest)
    (hnum : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (r (cdeg A R (cs 0)) * r (rdeg A C (rs 1))) *
        cb [cdeg A R (cs 0), rdeg A C (rs 1)] +
      μ⁻¹ ^ 4 * θ⁻¹ ^ 2 / (ψ (cdeg A R (cs 0)) * ψ (rdeg A C (rs 1))) *
        ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ J * θ₀ ^ n * Brest) ≤ cStar) :
    IHBound A R C cStar := by
  refine thread_even_rule A rs cs 1 R C h hIH₁ hIH₂ ?_
  rw [h.Psi_child₁, h.Psi_child₂]
  have hμ := μ_pos; have hθ := θ_pos
  have hP := Psi_pos A R C
  have hρ₁ : 0 ≤ μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (r (cdeg A R (cs 0)) * r (rdeg A C (rs 1))) :=
    mul_nonneg (by positivity) (mul_nonneg (r_pos _).le (r_pos _).le)
  have hρ₂ : 0 ≤ μ⁻¹ ^ 4 * θ⁻¹ ^ 2 / (ψ (cdeg A R (cs 0)) * ψ (rdeg A C (rs 1))) :=
    div_nonneg (by positivity) (mul_pos (ψ_pos _) (ψ_pos _)).le
  have e : ∀ X Y : ℝ, 1 * B₁ * (Psi A R C * (μ⁻¹ ^ (2 * 1) * θ⁻¹ ^ (2 * 1) *
      (r (cdeg A R (cs 0)) * r (rdeg A C (rs 1))))) +
      1 * B₂ * (Psi A R C * (μ⁻¹ ^ (2 * 1 + 2) * θ⁻¹ ^ (2 * 1) /
        (ψ (cdeg A R (cs 0)) * ψ (rdeg A C (rs 1))) * (X * Y))) =
      Psi A R C * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (r (cdeg A R (cs 0)) * r (rdeg A C (rs 1))) * B₁ +
        μ⁻¹ ^ 4 * θ⁻¹ ^ 2 / (ψ (cdeg A R (cs 0)) * ψ (rdeg A C (rs 1))) * (X * Y * B₂)) := by
    intro X Y; ring
  rw [e]
  calc Psi A R C * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (r (cdeg A R (cs 0)) * r (rdeg A C (rs 1))) * B₁ +
        μ⁻¹ ^ 4 * θ⁻¹ ^ 2 / (ψ (cdeg A R (cs 0)) * ψ (rdeg A C (rs 1))) *
          ((∏ i ∈ (R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0), r (rdeg A C i)) *
            (∏ j ∈ (C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0),
              r (cdeg A R j)) * B₂))
      ≤ Psi A R C * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (r (cdeg A R (cs 0)) * r (rdeg A C (rs 1))) *
          cb [cdeg A R (cs 0), rdeg A C (rs 1)] +
        μ⁻¹ ^ 4 * θ⁻¹ ^ 2 / (ψ (cdeg A R (cs 0)) * ψ (rdeg A C (rs 1))) *
          ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ J * θ₀ ^ n * Brest)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hB₁ hρ₁)
          (mul_le_mul_of_nonneg_left hacc hρ₂)) hP.le
    _ ≤ Psi A R C * cStar := mul_le_mul_of_nonneg_left hnum hP.le
    _ = cStar * Psi A R C := mul_comm _ _

/-- The first child `H - P` (a connected non-member) has `b′ ≤ cb [a, b]`. -/
theorem p6k_B₁ (hconn : IsConn A R C) (hncv : ¬ HasCutVertex A R C)
    (h : EvenThreadIn A R C rs cs 1) (hb : 3 ≤ rdeg A C (rs 1))
    (hm₁ : ¬ IsMemberPart A (R \ (Ico 0 1).image rs) (C \ (Ico 1 2).image cs)) :
    bPrime A (R \ (Ico 0 1).image rs) (C \ (Ico 1 2).image cs) ≤
      cb [cdeg A R (cs 0), rdeg A C (rs 1)] := by
  have hc₁ := h.conn₁ hconn hncv (by omega)
  have hR0 : rs 0 ∈ R := h.mem_r 0 (by omega)
  have hR₁ : R \ (Ico 0 1).image rs ⊆ R := sdiff_subset
  have hC₁ : C \ (Ico 1 (1 + 1)).image cs ⊆ C := sdiff_subset
  have hr0₁ : rs 0 ∉ R \ (Ico 0 1).image rs :=
    fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 0 1 le_rfl (by omega))
  have hnm₁ : ∀ Y ∈ comps A (R \ (Ico 0 1).image rs) (C \ (Ico 1 (1 + 1)).image cs),
      ¬ IsMemberPart A Y.1 Y.2 := by
    intro Y hY
    rw [comps_of_isConn hc₁, mem_singleton] at hY
    subst hY; exact hm₁
  have hp₁ : cs 0 ∈ C \ (Ico 1 (1 + 1)).image cs :=
    mem_sdiff.mpr ⟨h.mem_c 0 (by omega), not_mem_image_Ico fun x hx _ e => by
      have := h.inj_c x (by omega) 0 (by omega) e; omega⟩
  have hq₁ : rs 1 ∈ R \ (Ico 0 1).image rs :=
    mem_sdiff.mpr ⟨h.mem_r 1 le_rfl, not_mem_image_Ico fun x _ hx e => by
      have := h.inj_r x (by omega) 1 le_rfl e; omega⟩
  have hcm₁ : cs 1 ∉ C \ (Ico 1 (1 + 1)).image cs :=
    fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 1 (1 + 1) (by omega) (by omega))
  refine bPrime_le_cb_of_noMember hnm₁ _ ?_
  rintro ⟨d, hd, hd3⟩
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · refine Or.inr ⟨cs 0, hp₁, ?_⟩
    have := cdeg_succ_le_of_adj_out (A := A) (j := cs 0) hR₁ hR0 hr0₁
      (by rw [h.e1 0 (by omega)]; norm_num)
    omega
  · refine Or.inl ⟨rs 1, hq₁, ?_⟩
    have := rdeg_succ_le_of_adj_out (A := A) (i := rs 1) hC₁ (h.mem_c 1 le_rfl) hcm₁
      (by rw [h.e1 1 le_rfl]; norm_num)
    omega

/-- A component of `X₂` that is not a `K₂` has `bComp ≤ 1` (`comp₂_member`). -/
theorem p6k_rest_le (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (hncv : ¬ HasCutVertex A R C)
    (hnp : ¬ HasP4 A R C) (h : EvenThreadIn A R C rs cs 1) (ha : 3 ≤ cdeg A R (cs 0))
    (hb : 3 ≤ rdeg A C (rs 1)) {Y : Finset ι × Finset κ}
    (hY : Y ∈ comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs))
    (hn : ¬ (Y.1.card = 1 ∧ Y.2.card = 1)) : bComp A Y.1 Y.2 ≤ 1 := by
  by_cases hm : IsMemberPart A Y.1 Y.2
  · rcases h.comp₂_member h01 hC4 hmin hncv hnp ha hb hY hm with hK | ⟨_, hle⟩ | ⟨hle, _⟩
    · exact absurd hK hn
    · exact hle
    · linarith
  · rw [bComp_of_not_member hm]; exact classBound_le_one

end Assembly

/-! ### The threads of the exceptional configurations -/

section Enum

variable {ι κ β : Type*}

/-- The interior rows of the threads: `rs 0` (thread `P`), then the rows of the `K₂` components. -/
noncomputable def thrR (r0 : ι) (K : Finset β) (fx : β → ι) : Fin (K.card + 1) → ι :=
  Fin.cons (α := fun _ => ι) r0 (fun i => fx (K.equivFin.symm i))

/-- The interior columns of the threads: `cs 1`, then the columns of the `K₂` components. -/
noncomputable def thrC (c1 : κ) (K : Finset β) (fy : β → κ) : Fin (K.card + 1) → κ :=
  Fin.cons (α := fun _ => κ) c1 (fun i => fy (K.equivFin.symm i))

theorem thr_cases (r0 : ι) (c1 : κ) (K : Finset β) (fx : β → ι) (fy : β → κ)
    (i : Fin (K.card + 1)) :
    (thrR r0 K fx i = r0 ∧ thrC c1 K fy i = c1) ∨
      ∃ Y ∈ K, thrR r0 K fx i = fx Y ∧ thrC c1 K fy i = fy Y := by
  induction i using Fin.cases with
  | zero =>
    left
    exact ⟨Fin.cons_zero (α := fun _ => ι) _ _, Fin.cons_zero (α := fun _ => κ) _ _⟩
  | succ j =>
    right
    exact ⟨K.equivFin.symm j, (K.equivFin.symm j).2, Fin.cons_succ (α := fun _ => ι) _ _ _,
      Fin.cons_succ (α := fun _ => κ) _ _ _⟩

theorem thr_of_mem (r0 : ι) (c1 : κ) (K : Finset β) (fx : β → ι) (fy : β → κ) {Y : β}
    (hY : Y ∈ K) : ∃ i, thrR r0 K fx i = fx Y ∧ thrC c1 K fy i = fy Y := by
  refine ⟨(K.equivFin ⟨Y, hY⟩).succ, ?_, ?_⟩
  · rw [thrR, Fin.cons_succ (α := fun _ => ι), Equiv.symm_apply_apply]
  · rw [thrC, Fin.cons_succ (α := fun _ => κ), Equiv.symm_apply_apply]

theorem thr_zero (r0 : ι) (c1 : κ) (K : Finset β) (fx : β → ι) (fy : β → κ) :
    thrR r0 K fx 0 = r0 ∧ thrC c1 K fy 0 = c1 :=
  ⟨Fin.cons_zero (α := fun _ => ι) _ _, Fin.cons_zero (α := fun _ => κ) _ _⟩

theorem thr_inj {α : Type*} (K : Finset β) (z0 : α) (f : β → α)
    (hf : ∀ Y ∈ K, ∀ Y' ∈ K, f Y = f Y' → Y = Y') (h0 : ∀ Y ∈ K, f Y ≠ z0) :
    Function.Injective (Fin.cons (α := fun _ => α) z0 (fun i => f (K.equivFin.symm i)) :
      Fin (K.card + 1) → α) := by
  intro i j e
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => rfl
    | succ j =>
      rw [Fin.cons_zero, Fin.cons_succ] at e
      exact absurd e.symm (h0 _ (K.equivFin.symm j).2)
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, Fin.cons_succ] at e
      exact absurd e (h0 _ (K.equivFin.symm i).2)
    | succ j =>
      rw [Fin.cons_succ, Fin.cons_succ] at e
      have := hf _ (K.equivFin.symm i).2 _ (K.equivFin.symm j).2 e
      rw [K.equivFin.symm.injective (Subtype.ext this)]

end Enum

section Exceptional

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ}

/-- The `K₂` data are injective: distinct `K₂` components have distinct rows and columns. -/
theorem k2_inj {K : Finset (Finset ι × Finset κ)}
    (hKc : K ⊆ comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs))
    {fx : Finset ι × Finset κ → ι} {fy : Finset ι × Finset κ → κ}
    (hf : ∀ Y ∈ K, Y = ({fx Y}, {fy Y}) ∧ K2Thr A R C rs cs (fx Y) (fy Y)) :
    (∀ Y ∈ K, ∀ Y' ∈ K, fx Y = fx Y' → Y = Y') ∧ (∀ Y ∈ K, ∀ Y' ∈ K, fy Y = fy Y' → Y = Y') := by
  have m1 : ∀ Y ∈ K, fx Y ∈ Y.1 := fun Y hY => by
    have e : Y.1 = {fx Y} := congrArg Prod.fst (hf Y hY).1
    rw [e]; exact mem_singleton_self _
  have m2 : ∀ Y ∈ K, fy Y ∈ Y.2 := fun Y hY => by
    have e : Y.2 = {fy Y} := congrArg Prod.snd (hf Y hY).1
    rw [e]; exact mem_singleton_self _
  refine ⟨fun Y hY Y' hY' e => ?_, fun Y hY Y' hY' e => ?_⟩
  · refine Classical.byContradiction fun hne => ?_
    have d := (comps_disjoint (hKc hY) (hKc hY') hne).1
    exact disjoint_left.mp d (m1 Y hY) (e ▸ m1 Y' hY')
  · refine Classical.byContradiction fun hne => ?_
    have d := (comps_disjoint (hKc hY) (hKc hY') hne).2.1
    exact disjoint_left.mp d (m2 Y hY) (e ▸ m2 Y' hY')

/-- The neighbours of the thread rows and columns. -/
theorem thr_nbrs (h : EvenThreadIn A R C rs cs 1) {K : Finset (Finset ι × Finset κ)}
    {fx : Finset ι × Finset κ → ι} {fy : Finset ι × Finset κ → κ}
    (hf : ∀ Y ∈ K, Y = ({fx Y}, {fy Y}) ∧ K2Thr A R C rs cs (fx Y) (fy Y))
    (i : Fin (K.card + 1)) :
    (∀ j ∈ C, A (thrR (rs 0) K fx i) j ≠ 0 → j = cs 0 ∨ j = thrC (cs 1) K fy i) ∧
      (∀ x ∈ R, A x (thrC (cs 1) K fy i) ≠ 0 → x = thrR (rs 0) K fx i ∨ x = rs 1) ∧
      A (thrR (rs 0) K fx i) (cs 0) = 1 ∧
      A (thrR (rs 0) K fx i) (thrC (cs 1) K fy i) = 1 ∧ A (rs 1) (thrC (cs 1) K fy i) = 1 := by
  rcases thr_cases (rs 0) (cs 1) K fx fy i with ⟨e1, e2⟩ | ⟨Y, hY, e1, e2⟩ <;> rw [e1, e2]
  · exact ⟨fun j hj hA => h.row 0 (by omega) j hj hA, fun x hx hA => h.col 1 le_rfl le_rfl x hx hA,
      h.e1 0 (by omega), h.e2 0 (by omega), h.e1 1 le_rfl⟩
  · have t := (hf Y hY).2
    exact ⟨t.nx, t.ny, t.exp, t.exy, t.eqy⟩

/-- The thread vertices are vertices of `H`. -/
theorem thr_mem (h : EvenThreadIn A R C rs cs 1) {K : Finset (Finset ι × Finset κ)}
    {fx : Finset ι × Finset κ → ι} {fy : Finset ι × Finset κ → κ}
    (hf : ∀ Y ∈ K, Y = ({fx Y}, {fy Y}) ∧ K2Thr A R C rs cs (fx Y) (fy Y))
    (i : Fin (K.card + 1)) : thrR (rs 0) K fx i ∈ R ∧ thrC (cs 1) K fy i ∈ C := by
  rcases thr_cases (rs 0) (cs 1) K fx fy i with ⟨e1, e2⟩ | ⟨Y, hY, e1, e2⟩ <;> rw [e1, e2]
  · exact ⟨h.mem_r 0 (by omega), h.mem_c 1 le_rfl⟩
  · exact ⟨(mem_sdiff.mp (hf Y hY).2.memx).1, (mem_sdiff.mp (hf Y hY).2.memy).1⟩

/-- **The `θ` part of the exceptional configurations**: the `K.card + 1` threads with `p₀`, `q`
carry the pattern `p6Mat (K.card + 1)`. -/
theorem p6k_theta (h : EvenThreadIn A R C rs cs 1) (hadj : A (rs 1) (cs 0) = 0)
    {K : Finset (Finset ι × Finset κ)}
    (hKc : K ⊆ comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs))
    {fx : Finset ι × Finset κ → ι} {fy : Finset ι × Finset κ → κ}
    (hf : ∀ Y ∈ K, Y = ({fx Y}, {fy Y}) ∧ K2Thr A R C rs cs (fx Y) (fy Y)) :
    ∃ (eR : Fin (K.card + 1 + 1) ≃ ↥(insert (rs 1) (univ.image (thrR (rs 0) K fx))))
      (eC : Fin (K.card + 1 + 1) ≃ ↥(insert (cs 0) (univ.image (thrC (cs 1) K fy)))),
      ∀ a b, A (eR a) (eC b) = p6Mat (K.card + 1) a b := by
  obtain ⟨hfx, hfy⟩ := k2_inj hKc hf
  have hr0 : rs 0 ∈ (Ico 0 2).image rs := mem_image_Ico 0 2 le_rfl (by omega)
  have hr1 : rs 1 ∈ (Ico 0 2).image rs := mem_image_Ico 0 2 (by omega) (by omega)
  have hc0 : cs 0 ∈ (Ico 0 2).image cs := mem_image_Ico 0 2 le_rfl (by omega)
  have hc1 : cs 1 ∈ (Ico 0 2).image cs := mem_image_Ico 0 2 (by omega) (by omega)
  have hxr : Function.Injective (thrR (rs 0) K fx) :=
    thr_inj K (rs 0) fx hfx fun Y hY e => (mem_sdiff.mp (hf Y hY).2.memx).2 (e ▸ hr0)
  have hyc : Function.Injective (thrC (cs 1) K fy) :=
    thr_inj K (cs 1) fy hfy fun Y hY e => (mem_sdiff.mp (hf Y hY).2.memy).2 (e ▸ hc1)
  have hr01 : rs 0 ≠ rs 1 := fun e => by have := h.inj_r 0 (by omega) 1 le_rfl e; omega
  have hc10 : cs 1 ≠ cs 0 := fun e => by have := h.inj_c 1 le_rfl 0 (by omega) e; omega
  have hqx : ∀ i, thrR (rs 0) K fx i ≠ rs 1 := by
    intro i
    rcases thr_cases (rs 0) (cs 1) K fx fy i with ⟨e1, -⟩ | ⟨Y, hY, e1, -⟩ <;> rw [e1]
    · exact hr01
    · exact fun e => (mem_sdiff.mp (hf Y hY).2.memx).2 (e ▸ hr1)
  have hpy : ∀ i, thrC (cs 1) K fy i ≠ cs 0 := by
    intro i
    rcases thr_cases (rs 0) (cs 1) K fx fy i with ⟨-, e2⟩ | ⟨Y, hY, -, e2⟩ <;> rw [e2]
    · exact hc10
    · exact fun e => (mem_sdiff.mp (hf Y hY).2.memy).2 (e ▸ hc0)
  refine theta_enum _ _ hxr hyc hqx hpy (fun i => (thr_nbrs h hf i).2.2.1)
    (fun i => (thr_nbrs h hf i).2.2.2.1) (fun i => (thr_nbrs h hf i).2.2.2.2) ?_ hadj
  intro i j hij
  by_contra hA
  rcases (thr_nbrs h hf i).1 _ (thr_mem h hf j).2 hA with e | e
  · exact hpy j e
  · exact hij (hyc e).symm

/-- **Closedness of the `θ` part** up to the other neighbours of `p₀` and `q`. -/
theorem p6k_closed (h : EvenThreadIn A R C rs cs 1) (hadj : A (rs 1) (cs 0) = 0)
    {K : Finset (Finset ι × Finset κ)}
    {fx : Finset ι × Finset κ → ι} {fy : Finset ι × Finset κ → κ}
    (hf : ∀ Y ∈ K, Y = ({fx Y}, {fy Y}) ∧ K2Thr A R C rs cs (fx Y) (fy Y)) :
    (∀ z ∈ insert (rs 1) (univ.image (thrR (rs 0) K fx)), ∀ j ∈ C, A z j ≠ 0 →
      j ∈ insert (cs 0) (univ.image (thrC (cs 1) K fy)) ∨
        j ∈ ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) \ K.image fy) ∧
    (∀ z ∈ insert (cs 0) (univ.image (thrC (cs 1) K fy)), ∀ i ∈ R, A i z ≠ 0 →
      i ∈ insert (rs 1) (univ.image (thrR (rs 0) K fx)) ∨
        i ∈ ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)) \ K.image fx) := by
  constructor
  · intro z hz j hj hA
    rcases mem_insert.mp hz with rfl | hz
    · by_cases hjt : j ∈ (Ico 0 2).image cs
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp hjt
        have hk' : k = 0 ∨ k = 1 := by simp only [mem_Ico] at hk; omega
        rcases hk' with rfl | rfl
        · exact absurd hadj hA
        · exact Or.inl (mem_insert_of_mem (mem_image.mpr
            ⟨0, mem_univ _, (thr_zero (rs 0) (cs 1) K fx fy).2⟩))
      · by_cases hjK : j ∈ K.image fy
        · obtain ⟨Y, hY, rfl⟩ := mem_image.mp hjK
          obtain ⟨i, -, hi⟩ := thr_of_mem (rs 0) (cs 1) K fx fy hY
          exact Or.inl (mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, hi⟩))
        · exact Or.inr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hj, hjt⟩, hA⟩, hjK⟩)
    · obtain ⟨i, -, rfl⟩ := mem_image.mp hz
      rcases (thr_nbrs h hf i).1 j hj hA with rfl | rfl
      · exact Or.inl (mem_insert_self _ _)
      · exact Or.inl (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))
  · intro z hz x hx hA
    rcases mem_insert.mp hz with rfl | hz
    · by_cases hxt : x ∈ (Ico 0 2).image rs
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp hxt
        have hk' : k = 0 ∨ k = 1 := by simp only [mem_Ico] at hk; omega
        rcases hk' with rfl | rfl
        · exact Or.inl (mem_insert_of_mem (mem_image.mpr
            ⟨0, mem_univ _, (thr_zero (rs 0) (cs 1) K fx fy).1⟩))
        · exact absurd hadj hA
      · by_cases hxK : x ∈ K.image fx
        · obtain ⟨Y, hY, rfl⟩ := mem_image.mp hxK
          obtain ⟨i, hi, -⟩ := thr_of_mem (rs 0) (cs 1) K fx fy hY
          exact Or.inl (mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, hi⟩))
        · exact Or.inr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx, hxt⟩, hA⟩, hxK⟩)
    · obtain ⟨i, -, rfl⟩ := mem_image.mp hz
      rcases (thr_nbrs h hf i).2.1 x hx hA with rfl | rfl
      · exact Or.inl (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))
      · exact Or.inl (mem_insert_self _ _)

theorem thr_sub (h : EvenThreadIn A R C rs cs 1) {K : Finset (Finset ι × Finset κ)}
    {fx : Finset ι × Finset κ → ι} {fy : Finset ι × Finset κ → κ}
    (hf : ∀ Y ∈ K, Y = ({fx Y}, {fy Y}) ∧ K2Thr A R C rs cs (fx Y) (fy Y)) :
    insert (rs 1) (univ.image (thrR (rs 0) K fx)) ⊆ R ∧
      insert (cs 0) (univ.image (thrC (cs 1) K fy)) ⊆ C := by
  constructor
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact h.mem_r 1 le_rfl
    · obtain ⟨i, -, rfl⟩ := mem_image.mp hz; exact (thr_mem h hf i).1
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact h.mem_c 0 (by omega)
    · obtain ⟨i, -, rfl⟩ := mem_image.mp hz; exact (thr_mem h hf i).2

/-- **`(J, a, b) = (2, 3, 3)`, `(3, 4, 4)`**: `p₀` and `q` have no neighbours outside the threads,
so `H` is the `θ` part, a member (`θ(3,3,3)`, `θ(3,3,3,3)`). -/
theorem p6k_theta_whole (hconn : IsConn A R C) (h : EvenThreadIn A R C rs cs 1)
    (hadj : A (rs 1) (cs 0) = 0) {K : Finset (Finset ι × Finset κ)}
    (hKc : K ⊆ comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs))
    {fx : Finset ι × Finset κ → ι} {fy : Finset ι × Finset κ → κ}
    (hf : ∀ Y ∈ K, Y = ({fx Y}, {fy Y}) ∧ K2Thr A R C rs cs (fx Y) (fy Y))
    (h₀ : ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)) \ K.image fx = ∅)
    (hq : ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) \ K.image fy = ∅)
    (ht : K.card + 1 = 2 ∨ K.card + 1 = 3 ∨ K.card + 1 = 4) : IsMemberPart A R C := by
  obtain ⟨hcR, hcC⟩ := p6k_closed h hadj hf
  obtain ⟨hSR, hSC⟩ := thr_sub h hf
  have cR : ∀ i ∈ insert (rs 1) (univ.image (thrR (rs 0) K fx)), ∀ j ∈ C, A i j ≠ 0 →
      j ∈ insert (cs 0) (univ.image (thrC (cs 1) K fy)) := fun i hi j hj hA => by
    rcases hcR i hi j hj hA with h' | h'
    · exact h'
    · rw [hq] at h'; exact absurd h' (not_mem_empty _)
  have cC : ∀ j ∈ insert (cs 0) (univ.image (thrC (cs 1) K fy)), ∀ i ∈ R, A i j ≠ 0 →
      i ∈ insert (rs 1) (univ.image (thrR (rs 0) K fx)) := fun j hj i hi hA => by
    rcases hcC j hj i hi hA with h' | h'
    · exact h'
    · rw [h₀] at h'; exact absurd h' (not_mem_empty _)
  have hall : ∀ v ∈ vset R C, v ∈ vset (insert (rs 1) (univ.image (thrR (rs 0) K fx)))
      (insert (cs 0) (univ.image (thrC (cs 1) K fy))) := by
    intro v hv
    by_contra hv'
    exact false_of_closed_proper hconn hSR hSC cR cC
      (u := .inl (rs 1)) (inl_mem_disjSum.mpr (mem_insert_self _ _)) hv hv'
  have eR : R = insert (rs 1) (univ.image (thrR (rs 0) K fx)) :=
    subset_antisymm (fun i hi => inl_mem_disjSum.mp (hall _ (inl_mem_disjSum.mpr hi))) hSR
  have eC : C = insert (cs 0) (univ.image (thrC (cs 1) K fy)) :=
    subset_antisymm (fun j hj => inr_mem_disjSum.mp (hall _ (inr_mem_disjSum.mpr hj))) hSC
  obtain ⟨eR', eC', hX⟩ := p6k_theta h hadj hKc hf
  rw [eR, eC]
  exact ⟨K.card + 1 + 1, eR', eC', p6Mat (K.card + 1), p6Mat_mem ht, id, id, false,
    Function.injective_id, Function.injective_id, fun i j => by simp [hX]⟩

/-- **`(J, a, b) = (1, 3, 3)`, `(2, 4, 4)` with the outer neighbours `u` (of `p₀`) and `w` (of `q`)
of degree `≥ 3`**: the `θ` part (`C₆`, `θ(3,3,3)`) is cut off by the two edges `p₀ u`, `q w`, a
P4\* configuration. -/
theorem p6k_theta_p4 (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    (h : EvenThreadIn A R C rs cs 1) (hadj : A (rs 1) (cs 0) = 0)
    {K : Finset (Finset ι × Finset κ)}
    (hKc : K ⊆ comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs))
    {fx : Finset ι × Finset κ → ι} {fy : Finset ι × Finset κ → κ}
    (hf : ∀ Y ∈ K, Y = ({fx Y}, {fy Y}) ∧ K2Thr A R C rs cs (fx Y) (fy Y)) {u : ι} {w : κ}
    (h₀ : ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)) \ K.image fx = {u})
    (hq : ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) \ K.image fy = {w})
    (hu : 3 ≤ rdeg A C u) (hw : 3 ≤ cdeg A R w) (ht : K.card + 1 = 2 ∨ K.card + 1 = 3) :
    HasP4 A R C := by
  obtain ⟨hcR, hcC⟩ := p6k_closed h hadj hf
  obtain ⟨hSR, hSC⟩ := thr_sub h hf
  obtain ⟨eR', eC', hX⟩ := p6k_theta h hadj hKc hf
  have huS : u ∈ ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)) \ K.image fx := by
    rw [h₀]; exact mem_singleton_self u
  have hwS : w ∈ ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) \ K.image fy := by
    rw [hq]; exact mem_singleton_self w
  obtain ⟨hu1, huK⟩ := mem_sdiff.mp huS
  obtain ⟨huX, hup⟩ := mem_filter.mp hu1
  obtain ⟨hw1, hwK⟩ := mem_sdiff.mp hwS
  obtain ⟨hwX, hwq⟩ := mem_filter.mp hw1
  have huR := (mem_sdiff.mp huX).1
  have hwC := (mem_sdiff.mp hwX).1
  have huSR : u ∉ insert (rs 1) (univ.image (thrR (rs 0) K fx)) := by
    intro hh
    rcases mem_insert.mp hh with e | hh
    · exact (mem_sdiff.mp huX).2 (e ▸ mem_image_Ico 0 2 (by omega) (by omega))
    · obtain ⟨i, -, e⟩ := mem_image.mp hh
      rcases thr_cases (rs 0) (cs 1) K fx fy i with ⟨e1, -⟩ | ⟨Y, hY, e1, -⟩
      · rw [e1] at e; exact (mem_sdiff.mp huX).2 (e ▸ mem_image_Ico 0 2 le_rfl (by omega))
      · rw [e1] at e; exact huK (mem_image.mpr ⟨Y, hY, e⟩)
  have hwSC : w ∉ insert (cs 0) (univ.image (thrC (cs 1) K fy)) := by
    intro hh
    rcases mem_insert.mp hh with e | hh
    · exact (mem_sdiff.mp hwX).2 (e ▸ mem_image_Ico 0 2 le_rfl (by omega))
    · obtain ⟨i, -, e⟩ := mem_image.mp hh
      rcases thr_cases (rs 0) (cs 1) K fx fy i with ⟨-, e2⟩ | ⟨Y, hY, -, e2⟩
      · rw [e2] at e; exact (mem_sdiff.mp hwX).2 (e ▸ mem_image_Ico 0 2 (by omega) (by omega))
      · rw [e2] at e; exact hwK (mem_image.mpr ⟨Y, hY, e⟩)
  have cR : ∀ z ∈ insert (rs 1) (univ.image (thrR (rs 0) K fx)), ∀ j ∈ C, A z j ≠ 0 →
      j ∈ insert (cs 0) (univ.image (thrC (cs 1) K fy)) ∨ j = w := fun z hz j hj hA => by
    rcases hcR z hz j hj hA with h' | h'
    · exact Or.inl h'
    · rw [hq, mem_singleton] at h'; exact Or.inr h'
  have cC : ∀ z ∈ insert (cs 0) (univ.image (thrC (cs 1) K fy)), ∀ i ∈ R, A i z ≠ 0 →
      i ∈ insert (rs 1) (univ.image (thrR (rs 0) K fx)) ∨ i = u := fun z hz i hi hA => by
    rcases hcC z hz i hi hA with h' | h'
    · exact Or.inl h'
    · rw [h₀, mem_singleton] at h'; exact Or.inr h'
  have hk := edgeBdry_card_two_ends (A := A) hSR hSC hwC huR hwSC huSR cR cC
  have f1 : (insert (rs 1) (univ.image (thrR (rs 0) K fx))).filter (fun i => A i w ≠ 0) =
      {rs 1} := by
    ext z
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hz, hA⟩
      rcases mem_insert.mp hz with e | hz'
      · exact e
      · exfalso
        obtain ⟨i, -, rfl⟩ := mem_image.mp hz'
        rcases (thr_nbrs h hf i).1 w hwC hA with e | e
        · exact hwSC (e ▸ mem_insert_self _ _)
        · exact hwSC (e ▸ mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))
    · rintro rfl; exact ⟨mem_insert_self _ _, hwq⟩
  have f2 : (insert (cs 0) (univ.image (thrC (cs 1) K fy))).filter (fun j => A u j ≠ 0) =
      {cs 0} := by
    ext z
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hz, hA⟩
      rcases mem_insert.mp hz with e | hz'
      · exact e
      · exfalso
        obtain ⟨i, -, rfl⟩ := mem_image.mp hz'
        rcases (thr_nbrs h hf i).2.1 u huR hA with e | e
        · exact huSR (e ▸ mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))
        · exact huSR (e ▸ mem_insert_self _ _)
    · rintro rfl; exact ⟨mem_insert_self _ _, hup⟩
  rw [f1, f2, card_singleton, card_singleton] at hk
  refine hasP4_of_enum h01 hC4 hSR hSC eR' eC' (p6Mat_pjZ ht) false
    (fun x y => by rw [hX]; rfl) (Or.inl hk) ?_ ?_ ?_
  · rintro i hi hiS ⟨z, hz, hA⟩
    rcases cC z hz i hi hA with h' | rfl
    · exact absurd h' hiS
    · exact hu
  · rintro j hj hjS ⟨z, hz, hA⟩
    rcases cR z hz j hj hA with h' | rfl
    · exact absurd h' hjS
    · exact hw
  · refine (add_le_add (card_le_card (t := {u}) ?_) (card_le_card (t := {w}) ?_)).trans
      (by rw [card_singleton, card_singleton])
    · intro i hi
      obtain ⟨hi1, z, hz, hA⟩ := mem_filter.mp hi
      rcases cC z hz i (mem_sdiff.mp hi1).1 hA with h' | rfl
      · exact absurd h' (mem_sdiff.mp hi1).2
      · exact mem_singleton_self _
    · intro j hj
      obtain ⟨hj1, z, hz, hA⟩ := mem_filter.mp hj
      rcases cR z hz j (mem_sdiff.mp hj1).1 hA with h' | rfl
      · exact absurd h' (mem_sdiff.mp hj1).2
      · exact mem_singleton_self _

theorem cStar_le_90465 : cStar ≤ 0.90465 := by
  have hμ := μ_pos
  rw [cStar]
  calc μ ^ 2 / (3 * θ ^ 4) ≤ (1.2548346929 : ℝ) ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_le
    _ ≤ 0.90465 := by norm_num [θ]

/-- **`(J, a, b) = (1, 3, 3)`, `(2, 4, 4)` with `u` or `w` of degree `≤ 2`**: the components of
`X₂` other than the `K₂` threads form one component `T` containing `u` and `w`, with two attachment
edges; it is `M₈` (`h ≤ 0.90465`) or a non-member with a vertex of degree `≤ 2` (`c*`). -/
theorem p6k_rest_E (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (hncv : ¬ HasCutVertex A R C)
    (hnp : ¬ HasP4 A R C) (h : EvenThreadIn A R C rs cs 1) (ha : 3 ≤ cdeg A R (cs 0))
    (hb : 3 ≤ rdeg A C (rs 1))
    {fx : Finset ι × Finset κ → ι} {fy : Finset ι × Finset κ → κ}
    (hf : ∀ Y ∈ (comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs)).filter
      (fun Y => Y.1.card = 1 ∧ Y.2.card = 1), Y = ({fx Y}, {fy Y}) ∧ K2Thr A R C rs cs (fx Y) (fy Y))
    {u : ι} {w : κ}
    (h₀ : ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)) \
      ((comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs)).filter
        (fun Y => Y.1.card = 1 ∧ Y.2.card = 1)).image fx = {u})
    (hq : ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) \
      ((comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs)).filter
        (fun Y => Y.1.card = 1 ∧ Y.2.card = 1)).image fy = {w})
    (hlow : rdeg A C u ≤ 2 ∨ cdeg A R w ≤ 2) :
    ∏ Y ∈ (comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs)).filter
      (fun Y => ¬ (Y.1.card = 1 ∧ Y.2.card = 1)), bComp A Y.1 Y.2 ≤ 0.90465 := by
  set cmp := comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs) with hcmp
  set K := cmp.filter (fun Y => Y.1.card = 1 ∧ Y.2.card = 1) with hK
  have m1 : ∀ Y ∈ K, fx Y ∈ Y.1 := fun Y hY => by
    have e : Y.1 = {fx Y} := congrArg Prod.fst (hf Y hY).1
    rw [e]; exact mem_singleton_self _
  have m2 : ∀ Y ∈ K, fy Y ∈ Y.2 := fun Y hY => by
    have e : Y.2 = {fy Y} := congrArg Prod.snd (hf Y hY).1
    rw [e]; exact mem_singleton_self _
  have huS : u ∈ ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)) \ K.image fx := by
    rw [h₀]; exact mem_singleton_self u
  have hwS : w ∈ ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) \ K.image fy := by
    rw [hq]; exact mem_singleton_self w
  -- every attachment row of a non-`K₂` component is `u`, every attachment column is `w`
  have hrow : ∀ Y ∈ cmp, ¬ (Y.1.card = 1 ∧ Y.2.card = 1) → ∀ z ∈ Y.1, A z (cs 0) ≠ 0 → z = u := by
    intro Y hY hnP z hz hA
    have hzX := (closedPart_of_mem_comps hY).subR hz
    have hzK : z ∉ K.image fx := by
      intro hh
      obtain ⟨Y', hY', rfl⟩ := mem_image.mp hh
      have hne : Y ≠ Y' := fun e => hnP (e ▸ (mem_filter.mp hY').2)
      exact disjoint_left.mp (comps_disjoint hY (filter_subset _ _ hY') hne).1 hz (m1 Y' hY')
    have : z ∈ ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)) \ K.image fx :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzX, hA⟩, hzK⟩
    rw [h₀] at this; exact mem_singleton.mp this
  have hcol : ∀ Y ∈ cmp, ¬ (Y.1.card = 1 ∧ Y.2.card = 1) → ∀ z ∈ Y.2, A (rs 1) z ≠ 0 → z = w := by
    intro Y hY hnP z hz hA
    have hzX := (closedPart_of_mem_comps hY).subC hz
    have hzK : z ∉ K.image fy := by
      intro hh
      obtain ⟨Y', hY', rfl⟩ := mem_image.mp hh
      have hne : Y ≠ Y' := fun e => hnP (e ▸ (mem_filter.mp hY').2)
      exact disjoint_left.mp (comps_disjoint hY (filter_subset _ _ hY') hne).2.1 hz (m2 Y' hY')
    have : z ∈ ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) \ K.image fy :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzX, hA⟩, hzK⟩
    rw [hq] at this; exact mem_singleton.mp this
  -- every non-`K₂` component contains `u` and `w`
  have huY : ∀ Y ∈ cmp, ¬ (Y.1.card = 1 ∧ Y.2.card = 1) → u ∈ Y.1 ∧ w ∈ Y.2 := by
    intro Y hY hnP
    obtain ⟨⟨z, hz, hzA⟩, ⟨z', hz', hz'A⟩⟩ := h.comp₂_attach hncv hY
    exact ⟨hrow Y hY hnP z hz hzA ▸ hz, hcol Y hY hnP z' hz' hz'A ▸ hz'⟩
  -- the component `T` of `u`
  have huX := (mem_filter.mp (mem_sdiff.mp huS).1).1
  have huK := (mem_sdiff.mp huS).2
  obtain ⟨T, hT, huT⟩ : ∃ T ∈ cmp, u ∈ T.1 := by
    have : u ∈ cmp.biUnion Prod.fst := by rw [hcmp, comps_biUnion_fst]; exact huX
    obtain ⟨T, hT, hu⟩ := mem_biUnion.mp this
    exact ⟨T, hT, hu⟩
  have hnPT : ¬ (T.1.card = 1 ∧ T.2.card = 1) := by
    intro hP
    have hTK : T ∈ K := mem_filter.mpr ⟨hT, hP⟩
    have e : T.1 = {fx T} := congrArg Prod.fst (hf T hTK).1
    rw [e, mem_singleton] at huT
    exact huK (mem_image.mpr ⟨T, hTK, huT.symm⟩)
  have hset : cmp.filter (fun Y => ¬ (Y.1.card = 1 ∧ Y.2.card = 1)) = {T} := by
    ext Y
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hY, hnP⟩
      refine Classical.byContradiction fun hne => ?_
      exact disjoint_left.mp (comps_disjoint hY hT hne).1 (huY Y hY hnP).1 huT
    · rintro rfl; exact ⟨hT, hnPT⟩
  rw [hset, prod_singleton]
  have hwT := (huY T hT hnPT).2
  have hTR : T.1 ⊆ R := fun i hi => (mem_sdiff.mp ((closedPart_of_mem_comps hT).subR hi)).1
  have hTC : T.2 ⊆ C := fun j hj => (mem_sdiff.mp ((closedPart_of_mem_comps hT).subC hj)).1
  by_cases hm : IsMemberPart A T.1 T.2
  · rcases h.comp₂_member h01 hC4 hmin hncv hnp ha hb hT hm with hK2 | ⟨h4, -⟩ | ⟨hle, -⟩
    · exact absurd hK2 hnPT
    · exfalso
      have c1 : (T.1.filter fun i => A i (cs 0) ≠ 0).card ≤ 1 :=
        card_le_one.mpr fun x hx y hy =>
          (hrow T hT hnPT x (mem_filter.mp hx).1 (mem_filter.mp hx).2).trans
            (hrow T hT hnPT y (mem_filter.mp hy).1 (mem_filter.mp hy).2).symm
      have c2 : (T.2.filter fun j => A (rs 1) j ≠ 0).card ≤ 1 :=
        card_le_one.mpr fun x hx y hy =>
          (hcol T hT hnPT x (mem_filter.mp hx).1 (mem_filter.mp hx).2).trans
            (hcol T hT hnPT y (mem_filter.mp hy).1 (mem_filter.mp hy).2).symm
      omega
    · exact hle
  · rw [bComp_of_not_member hm]
    have hlowT : HasLow A T.1 T.2 := by
      rcases hlow with hu2 | hw2
      · refine Or.inl ⟨u, huT, ?_⟩
        have hc0 : cs 0 ∉ T.2 := fun hh =>
          (mem_sdiff.mp ((closedPart_of_mem_comps hT).subC hh)).2
            (mem_image_Ico 0 2 le_rfl (by omega))
        have := rdeg_succ_le_of_adj_out (A := A) hTC (h.mem_c 0 (by omega)) hc0
          (mem_filter.mp (mem_sdiff.mp huS).1).2
        omega
      · refine Or.inr ⟨w, hwT, ?_⟩
        have hr1 : rs 1 ∉ T.1 := fun hh =>
          (mem_sdiff.mp ((closedPart_of_mem_comps hT).subR hh)).2
            (mem_image_Ico 0 2 (by omega) (by omega))
        have := cdeg_succ_le_of_adj_out (A := A) hTR (h.mem_r 1 le_rfl) hr1
          (mem_filter.mp (mem_sdiff.mp hwS).1).2
        omega
    unfold classBound
    rw [if_pos hlowT]
    exact cStar_le_90465

end Exceptional

/-! ### Rule P6 in the induction -/

section Main

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- **Rule P6 in the induction** (`C1P6Res`): the thread rule on `P` with the `K₂` components of
`H - P - p₀ - q` bounded exactly; the configurations where this factor exceeds `c*` are a member
(`θ(3,3,3)`, `θ(3,3,3,3)`), a P4\* configuration (`C₆`, `θ(3,3,3)` cut off by two edges), or close
with the rest bounded by `h(M₈)`. -/
theorem c1P6Res : C1P6Res ι κ := by
  intro A R C h01 hC4 hconn hnm IH hmin hnb hncv hp hpT rs cs h hadj ha hb hm₁ hK
  have hR0 : rs 0 ∈ R := h.mem_r 0 (by omega)
  have hIH₁ : IHBound A (R \ (Ico 0 1).image rs) (C \ (Ico 1 2).image cs)
      (bPrime A (R \ (Ico 0 1).image rs) (C \ (Ico 1 2).image cs)) :=
    IH.child h01 hC4 sdiff_subset sdiff_subset hR0
      (fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 0 1 le_rfl (by omega)))
  have hIH₂ : IHBound A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs)
      (bPrime A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs)) :=
    IH.child h01 hC4 sdiff_subset sdiff_subset hR0
      (fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 0 2 le_rfl (by omega)))
  have hB₁ := p6k_B₁ hconn hncv h hb hm₁
  -- the `K₂` components: second threads of length 2
  have hK2 : ∀ Y ∈ (comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs)).filter
      (fun Y => Y.1.card = 1 ∧ Y.2.card = 1), ∃ x y, Y = ({x}, {y}) ∧ K2Thr A R C rs cs x y :=
    fun Y hY => h.k2_comp h01 hmin (mem_filter.mp hY).1 (mem_filter.mp hY).2.1
      (mem_filter.mp hY).2.2
  haveI : Nonempty ι := ⟨rs 0⟩
  haveI : Nonempty κ := ⟨cs 0⟩
  choose! fx fy hf using hK2
  have hKc : (comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs)).filter
      (fun Y => Y.1.card = 1 ∧ Y.2.card = 1) ⊆
        comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs) := filter_subset _ _
  obtain ⟨hfx, hfy⟩ := k2_inj hKc hf
  set K := (comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs)).filter
      (fun Y => Y.1.card = 1 ∧ Y.2.card = 1) with hKdef
  have hJ : 1 ≤ K.card := by
    obtain ⟨Y, hY, h1, h2⟩ := hK
    exact card_pos.mpr ⟨Y, mem_filter.mpr ⟨hY, h1, h2⟩⟩
  -- the neighbours of `p₀` and `q` in `X₂`
  have c₀ : ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)).card =
      cdeg A R (cs 0) - 1 := h.card_N₀ hadj
  have cq : ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)).card =
      rdeg A C (rs 1) - 1 := h.card_Nq hadj
  have hKr : K.image fx ⊆ (R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0) := by
    intro i hi
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨(hf Y hY).2.memx, by rw [(hf Y hY).2.exp]; norm_num⟩
  have hKq : K.image fy ⊆ (C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0) := by
    intro j hj
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨(hf Y hY).2.memy, by rw [(hf Y hY).2.eqy]; norm_num⟩
  have cKr : (K.image fx).card = K.card :=
    card_image_of_injOn (fun Y hY Y' hY' e => hfx Y hY Y' hY' e)
  have cKq : (K.image fy).card = K.card :=
    card_image_of_injOn (fun Y hY Y' hY' e => hfy Y hY Y' hY' e)
  have hJa : K.card + 1 ≤ cdeg A R (cs 0) := by have := card_le_card hKr; omega
  have hJb : K.card + 1 ≤ rdeg A C (rs 1) := by have := card_le_card hKq; omega
  have hs₀ : (((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)) \ K.image fx).card =
      cdeg A R (cs 0) - 1 - K.card := by rw [card_sdiff hKr, cKr, c₀]
  have hsq : (((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) \ K.image fy).card =
      rdeg A C (rs 1) - 1 - K.card := by rw [card_sdiff hKq, cKq, cq]
  -- the accounting of the second child
  have hacc := p6k_accounting
    (s₀ := (R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0))
    (sq := (C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0))
    (fun Y : Finset ι × Finset κ => Y.1.card = 1 ∧ Y.2.card = 1) fx fy (rdeg A C) (cdeg A R)
    (fun Y => bComp A Y.1 Y.2) hfx hfy (fun Y hY => hKr (mem_image_of_mem _ hY))
    (fun Y hY => hKq (mem_image_of_mem _ hY)) (fun Y hY => (hf Y hY).2.dx)
    (fun Y hY => (hf Y hY).2.dy)
    (fun Y hY => by rw [(hf Y hY).1]; exact bComp_K2 (hf Y hY).2.exy)
    (fun Y _ => bComp_nonneg)
  rw [c₀, cq] at hacc
  have hrest : ∏ Y ∈ (comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs)).filter
      (fun Y => ¬ (Y.1.card = 1 ∧ Y.2.card = 1)), bComp A Y.1 Y.2 ≤ 1 :=
    prod_le_one (fun Y _ => bComp_nonneg) fun Y hY =>
      p6k_rest_le h01 hC4 hmin hncv hp h ha hb (mem_filter.mp hY).1 (mem_filter.mp hY).2
  by_cases hE3 : (K.card = 2 ∨ K.card = 3) ∧ cdeg A R (cs 0) = K.card + 1 ∧
      rdeg A C (rs 1) = K.card + 1
  · -- `θ(3,3,3)` or `θ(3,3,3,3)`: a member
    exfalso
    refine hnm (p6k_theta_whole hconn h hadj hKc hf ?_ ?_ (by omega))
    · exact card_eq_zero.mp (by rw [hs₀]; omega)
    · exact card_eq_zero.mp (by rw [hsq]; omega)
  by_cases hE1 : (K.card = 1 ∨ K.card = 2) ∧ cdeg A R (cs 0) = K.card + 2 ∧
      rdeg A C (rs 1) = K.card + 2
  · -- two leaf ends: P4\* or the rest is `M₈` or low
    obtain ⟨u, hu⟩ := card_eq_one.mp (show
      (((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)) \ K.image fx).card = 1 by
        rw [hs₀]; omega)
    obtain ⟨w, hw⟩ := card_eq_one.mp (show
      (((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) \ K.image fy).card = 1 by
        rw [hsq]; omega)
    by_cases h3 : 3 ≤ rdeg A C u ∧ 3 ≤ cdeg A R w
    · exact absurd (p6k_theta_p4 h01 hC4 h hadj hKc hf hu hw h3.1 h3.2 (by omega)) hp
    · have hlow : rdeg A C u ≤ 2 ∨ cdeg A R w ≤ 2 := by
        by_contra hh
        push_neg at hh
        exact h3 ⟨by omega, by omega⟩
      exact p6k_rule h hIH₁ hIH₂ hB₁ hacc
        (p6k_num_E hE1 (p6k_rest_E h01 hC4 hmin hncv hp h ha hb hf hu hw hlow))
  · exact p6k_rule h hIH₁ hIH₂ hB₁ hacc (p6k_num ha hb hJ hJa hJb hE1 hE3 hrest)

end Main

/-- **Theorem A from the T1 residual alone** (P6 is `c1P6Res`, T2 is `c1T2Res`). -/
theorem theoremA_of_res6
    (hT1 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1T1Res ι κ) : TheoremA :=
  theoremA_of_res5 hT1 (fun _ _ _ _ => c1P6Res)

end ABW
