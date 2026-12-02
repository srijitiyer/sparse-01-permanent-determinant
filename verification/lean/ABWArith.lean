import ABWDefs

/-!
# Local factor certificates (Milestone 4)

Numerical inequalities behind Table 2 of the paper ("worst factors, relative to the class bound
of `H`"), proved exactly. The only irrational constants are `μ = 24^(1/14)` and
`θ₀ = 108^(-1/42)`, with `μ¹⁴ = 24`, `θ₀⁴² = 1/108` and `μ² = 6 θ₀¹²` (`ABWDefs`).

* A *monomial* factor `c · θ^a θ₀^b μ^(-k)` is compared with a rational bound by raising both
  sides to the 42nd power: this is an exact comparison of integer powers, checked by `norm_num`.
* A factor that is a *sum* of monomials is bounded using rational brackets
  `μ ∈ [1.2548346928, 1.2548346929]` and `θ₀ ∈ [0.8945098942, 0.8945098943]`, themselves
  exact integer-power facts (`μ_ge`, `μ_le`, `θ₀_ge`, `θ₀_le`), then `norm_num`.

The second part defines the vertex weight `ψ`, the edge-loss factor `r` and the child class
bound `cb` used by the certificate scripts, and proves complete rows of the table for the leaf
rule P1 and the thread rule P7 with `L = 1` over *all* neighbour degrees.
-/

namespace ABW

/-! ### Rational brackets for `μ` and `θ₀` -/

theorem μ_ge : (1.2548346928 : ℝ) ≤ μ := by
  rw [← pow_le_pow_iff_left₀ (by norm_num) μ_pos.le (by norm_num : (14 : ℕ) ≠ 0), μ_pow_fourteen]
  norm_num

theorem μ_le : μ ≤ 1.2548346929 := by
  rw [← pow_le_pow_iff_left₀ μ_pos.le (by norm_num) (by norm_num : (14 : ℕ) ≠ 0), μ_pow_fourteen]
  norm_num

theorem θ₀_ge : (0.8945098942 : ℝ) ≤ θ₀ := by
  rw [← pow_le_pow_iff_left₀ (by norm_num) θ₀_pos.le (by norm_num : (42 : ℕ) ≠ 0), θ₀_pow_42]
  norm_num

theorem θ₀_le : θ₀ ≤ 0.8945098943 := by
  rw [← pow_le_pow_iff_left₀ θ₀_pos.le (by norm_num) (by norm_num : (42 : ℕ) ≠ 0), θ₀_pow_42]
  norm_num

/-- `θ c* < θ₀` (`0.7702 < 0.8945`); equivalently `μ² < 3 θ³ θ₀`. -/
theorem θ_mul_cStar_lt_θ₀ : θ * cStar < θ₀ := by
  have hμ := μ_pos; have hθ := θ_pos
  have h : θ * cStar = μ ^ 2 / (3 * θ ^ 3) := by
    rw [cStar]; field_simp; ring
  rw [h, div_lt_iff₀ (by positivity)]
  calc μ ^ 2 ≤ (1.2548346929 : ℝ) ^ 2 := by gcongr; exact μ_le
    _ < 3 * θ ^ 3 * 0.8945098942 := by norm_num [θ]
    _ ≤ θ₀ * (3 * θ ^ 3) := by rw [mul_comm θ₀]; gcongr; exact θ₀_ge

/-! ### Closed-form certificates -/

section ClosedForms

/-- Leaf (P1) whose neighbour has degree 2, the other neighbour of degree `≥ 4`:
`3 θ θ₀ μ⁻⁴ ≤ 0.9525` (value 0.952452). Integer form:
`3⁴² · 22⁴² · 400⁴² ≤ 381⁴² · 108 · 24¹² · 25⁴²`. -/
theorem leaf_two_high : 3 * θ * θ₀ / μ ^ 4 ≤ 0.9525 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (42 : ℕ) ≠ 0),
    div_pow, mul_pow, mul_pow, θ₀_pow_42, ← pow_mul, show 4 * 42 = 42 * 4 by norm_num, pow_mul,
    μ_pow_42, θ]
  norm_num

/-- Leaf whose neighbour has degree 2, the other neighbour of degree `≤ 3`:
`μ⁻² θ⁻² ≤ 0.8201` (value 0.820090). -/
theorem leaf_two_low : 1 / (μ ^ 2 * θ ^ 2) ≤ 0.8201 := by
  have hμ := μ_pos; have hθ := θ_pos
  rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (21 : ℕ) ≠ 0),
    div_pow, mul_pow, ← pow_mul, ← pow_mul, show 2 * 21 = 42 by norm_num, μ_pow_42, θ]
  norm_num

/-- Leaf whose neighbour has degree 3, both other neighbours of degree `≥ 4` (child bound 1):
`3 θ² θ₀² μ⁻⁴ ≤ 0.74975` (value 0.749740). -/
theorem leaf_three_high : 3 * θ ^ 2 * θ₀ ^ 2 / μ ^ 4 ≤ 0.74975 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (21 : ℕ) ≠ 0),
    div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, show 2 * 21 = 42 by norm_num,
    θ₀_pow_42, show 4 * 21 = 42 * 2 by norm_num, pow_mul, μ_pow_42, θ]
  norm_num

/-- Thread `L = 1` with ends of degree 3, configuration (HH, LL): the one-level factor
`μ⁻²(θ₀² + θ²) ≤ 0.999961` (value 0.99996053). This is the tightest entry of Table 2. -/
theorem thread_one_33_HHLL : (θ₀ ^ 2 + θ ^ 2) / μ ^ 2 ≤ 0.999961 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos
  calc (θ₀ ^ 2 + θ ^ 2) / μ ^ 2 ≤ ((0.8945098943 : ℝ) ^ 2 + θ ^ 2) / (1.2548346928 : ℝ) ^ 2 := by
        gcongr
        · exact θ₀_le
        · exact μ_ge
    _ ≤ 0.999961 := by norm_num [θ]

/-- Thread `L = 1`, ends of degree 3, all four other neighbours of degree `≥ 4`: the one-level
factor `2 μ⁻² θ₀² = 2^(4/3) 24^(-2/7) > 1.0163` (value 1.016312), so the two-level certificate T1
is needed. Integer form: `1.0163²¹ · 108 · 24³ < 2²¹`. -/
theorem thread_one_33_HHHH : 1.0163 < 2 * θ₀ ^ 2 / μ ^ 2 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos
  rw [← pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : (21 : ℕ) ≠ 0),
    div_pow, mul_pow, ← pow_mul, ← pow_mul, show 2 * 21 = 42 by norm_num, θ₀_pow_42, μ_pow_42]
  norm_num

/-- Thread `L = 1`, ends of degree 3, configuration (HH, HL): the one-level factor
`μ⁻²(θ₀² + θ θ₀) > 1.008` (value 1.008070), so T1 is needed. -/
theorem thread_one_33_HHHL : 1.008 < (θ₀ ^ 2 + θ * θ₀) / μ ^ 2 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  calc (1.008 : ℝ) < ((0.8945098942 : ℝ) ^ 2 + θ * 0.8945098942) / (1.2548346929 : ℝ) ^ 2 := by
        norm_num [θ]
    _ ≤ (θ₀ ^ 2 + θ * θ₀) / μ ^ 2 := by
        gcongr <;> first | exact θ₀_ge | exact μ_le

/-- Thread `L = 1` with ends of degrees 3 and 4, worst configuration (both other neighbours of
the degree-3 end of degree `≥ 4`): `3 θ³ θ₀³ μ⁻⁴ + θ₀⁴ μ⁻² ≤ 0.99678` (value 0.9967722).
This is the entry "threads with an end of degree `≥ 4`". -/
theorem thread_one_34 : 3 * θ ^ 3 * θ₀ ^ 3 / μ ^ 4 + θ₀ ^ 4 / μ ^ 2 ≤ 0.99678 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc 3 * θ ^ 3 * θ₀ ^ 3 / μ ^ 4 + θ₀ ^ 4 / μ ^ 2
      ≤ 3 * θ ^ 3 * (0.8945098943 : ℝ) ^ 3 / (1.2548346928 : ℝ) ^ 4 +
          (0.8945098943 : ℝ) ^ 4 / (1.2548346928 : ℝ) ^ 2 := by
        gcongr
        · exact θ₀_le
        · exact μ_ge
        · exact θ₀_le
        · exact μ_ge
    _ ≤ 0.99678 := by norm_num [θ]

/-- Thread `L = 4` with ends of degree 3 that are adjacent: `μ⁻⁴ θ⁻² + 3 θ₀² μ⁻⁸ ≤ 0.91131`
(value 0.9113017), the entry "threads with `L ≥ 3`". -/
theorem thread_four_33_adj : 1 / (μ ^ 4 * θ ^ 2) + 3 * θ₀ ^ 2 / μ ^ 8 ≤ 0.91131 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc 1 / (μ ^ 4 * θ ^ 2) + 3 * θ₀ ^ 2 / μ ^ 8
      ≤ 1 / ((1.2548346928 : ℝ) ^ 4 * θ ^ 2) + 3 * (0.8945098943 : ℝ) ^ 2 / (1.2548346928 : ℝ) ^ 8 := by
        gcongr
        · exact μ_ge
        · exact θ₀_le
        · exact μ_ge
    _ ≤ 0.91131 := by norm_num [θ]

/-- Q2 (edge averaging at a vertex of maximum degree `d ≥ 6`), all neighbours of degree `≥ 4`:
`d θ₀² / (d - 1)` for `d = 6, 7, 8` (values 0.960178, 0.933506, 0.914455). Integer forms:
`6²¹ ≤ 108 · (0.9602 · 5)²¹`, etc. -/
theorem edge_average_six : 6 * θ₀ ^ 2 / 5 ≤ 0.9602 := by
  have hθ₀ := θ₀_pos
  rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (21 : ℕ) ≠ 0),
    div_pow, mul_pow, ← pow_mul, show 2 * 21 = 42 by norm_num, θ₀_pow_42]
  norm_num

theorem edge_average_seven : 7 * θ₀ ^ 2 / 6 ≤ 0.9336 := by
  have hθ₀ := θ₀_pos
  rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (21 : ℕ) ≠ 0),
    div_pow, mul_pow, ← pow_mul, show 2 * 21 = 42 by norm_num, θ₀_pow_42]
  norm_num

theorem edge_average_eight : 8 * θ₀ ^ 2 / 7 ≤ 0.9145 := by
  have hθ₀ := θ₀_pos
  rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (21 : ℕ) ≠ 0),
    div_pow, mul_pow, ← pow_mul, show 2 * 21 = 42 by norm_num, θ₀_pow_42]
  norm_num

/-- Q2 in general: edge averaging at a vertex `u` of degree `d ≥ 6` with `k` neighbours of degree 3
(children `H - uv`: `u` loses an edge (`θ₀`), `v` loses an edge (`θ`, child bound `c*`, if
`deg v = 3`; `θ₀`, bound 1, otherwise)) has factor
`θ₀/(d-1) · (k θ c* + (d-k) θ₀) ≤ 6 θ₀²/5 ≤ 0.9602`. -/
theorem edge_average_general (d k : ℕ) (hd : 6 ≤ d) (hk : k ≤ d) :
    θ₀ / ((d : ℝ) - 1) * (k * θ * cStar + ((d : ℝ) - k) * θ₀) ≤ 0.9602 := by
  have hθ₀ := θ₀_pos
  have hd' : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (k : ℝ) ≤ d := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : (k : ℝ) * θ * cStar + ((d : ℝ) - k) * θ₀ ≤ d * θ₀ := by
    have := θ_mul_cStar_lt_θ₀
    have : (k : ℝ) * (θ * cStar) ≤ k * θ₀ := mul_le_mul_of_nonneg_left this.le hk0
    nlinarith
  have hpos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  calc θ₀ / ((d : ℝ) - 1) * (k * θ * cStar + ((d : ℝ) - k) * θ₀)
      ≤ θ₀ / ((d : ℝ) - 1) * (d * θ₀) := by gcongr
    _ = d * θ₀ ^ 2 / ((d : ℝ) - 1) := by ring
    _ ≤ 6 * θ₀ ^ 2 / 5 := by
        rw [div_le_div_iff₀ hpos (by norm_num)]
        nlinarith [sq_nonneg θ₀, mul_pos hθ₀ hθ₀]
    _ ≤ 0.9602 := edge_average_six

/-- Q4, `5`-regular: vertex expansion has factor exactly `5 μ⁻² θ₀¹² = 5/6`. -/
theorem five_regular : 5 * θ₀ ^ 12 / μ ^ 2 = 5 / 6 := by
  have hθ₀ := θ₀_pos
  rw [μ_sq_eq]; field_simp; ring

/-- Q4, a degree-4 vertex with `j` neighbours of degree 5 and `4 - j` of degree 4 (minimum degree
`≥ 4`): factor `μ⁻²(j θ₀¹⁰ + (4-j) θ₀⁸)`, worst at `j = 1`: `μ⁻²(θ₀¹⁰ + 3 θ₀⁸) ≤ 0.9893`
(value 0.989256). -/
theorem deg_four_five : (θ₀ ^ 10 + 3 * θ₀ ^ 8) / μ ^ 2 ≤ 0.9893 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos
  calc (θ₀ ^ 10 + 3 * θ₀ ^ 8) / μ ^ 2
      ≤ ((0.8945098943 : ℝ) ^ 10 + 3 * (0.8945098943 : ℝ) ^ 8) / (1.2548346928 : ℝ) ^ 2 := by
        gcongr
        · exact θ₀_le
        · exact θ₀_le
        · exact μ_ge
    _ ≤ 0.9893 := by norm_num

theorem deg_four_five_all (j : ℕ) (hj : 1 ≤ j) (_hj4 : j ≤ 4) :
    ((j : ℝ) * θ₀ ^ 10 + (4 - (j : ℝ)) * θ₀ ^ 8) / μ ^ 2 ≤ 0.9893 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h10 : θ₀ ^ 10 ≤ θ₀ ^ 8 := by
    have : θ₀ ^ 2 ≤ 1 := by
      have := θ₀_le; nlinarith
    calc θ₀ ^ 10 = θ₀ ^ 8 * θ₀ ^ 2 := by ring
      _ ≤ θ₀ ^ 8 * 1 := by gcongr
      _ = θ₀ ^ 8 := by ring
  have hnum : (j : ℝ) * θ₀ ^ 10 + (4 - (j : ℝ)) * θ₀ ^ 8 ≤ θ₀ ^ 10 + 3 * θ₀ ^ 8 := by
    nlinarith [mul_le_mul_of_nonneg_left h10 (by linarith : (0 : ℝ) ≤ j - 1)]
  calc ((j : ℝ) * θ₀ ^ 10 + (4 - (j : ℝ)) * θ₀ ^ 8) / μ ^ 2
      ≤ (θ₀ ^ 10 + 3 * θ₀ ^ 8) / μ ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ 0.9893 := deg_four_five

/-- Q5, `4`-regular, one level of vertex expansion: factor `4 μ⁻² θ₀⁸ > 1.0412` (value 1.041281),
supercritical; hence the depth-3 certificate. Integer form: `1.0412²¹ · 108⁴ · 24³ < 4²¹`. -/
theorem four_regular_one_level : 1.0412 < 4 * θ₀ ^ 8 / μ ^ 2 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos
  rw [← pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : (21 : ℕ) ≠ 0),
    div_pow, mul_pow, ← pow_mul, ← pow_mul, show 8 * 21 = 42 * 4 by norm_num, pow_mul,
    show 2 * 21 = 42 by norm_num, θ₀_pow_42, μ_pow_42]
  norm_num

end ClosedForms

/-! ### Complete rows: the leaf rule P1 and threads of length 1 (rule P7)

The definitions below follow the certificate script `runs/cert1.py`. A neighbour of degree 2
behaves like one of degree 3 and a neighbour of degree `≥ 5` like one of degree 4, because the
factors only depend on whether a degree is `≤ 3`; the theorems therefore quantify over *all*
neighbour degrees. -/

section Rows

/-- The vertex weight `ψ(d) = θ^(3-d)` for `d ≤ 3` and `θ₀^(3-d)` for `d ≥ 4`, so that
`Ψ(H) = μ^|V| ∏_v ψ(deg v)`. -/
noncomputable def ψ (d : ℕ) : ℝ := if d ≤ 3 then θ ^ (3 - d) else (θ₀ ^ (d - 3))⁻¹

/-- The factor by which `Ψ` changes when a surviving vertex of degree `d` loses one edge:
`θ` if `d ≤ 3`, `θ₀` if `d ≥ 4` (see `r_eq_ψ_div`). -/
noncomputable def r (d : ℕ) : ℝ := if d ≤ 3 then θ else θ₀

/-- The class bound of a child: `c*` if some affected vertex (one that loses an edge) has
degree `≤ 3` and is thus forced down to degree `≤ 2`, otherwise `1`. -/
noncomputable def cb (aff : List ℕ) : ℝ := if aff.any (fun d => decide (d ≤ 3)) then cStar else 1

theorem r_eq_ψ_div (d : ℕ) (hd : 1 ≤ d) : r d = ψ (d - 1) / ψ d := by
  have hθ := θ_pos; have hθ₀ := θ₀_pos
  rcases Nat.lt_or_ge d 5 with h | h
  · interval_cases d <;> simp [r, ψ] <;> field_simp <;> ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [r, ψ, show ¬ (5 + k ≤ 3) by omega, show ¬ (5 + k - 1 ≤ 3) by omega, if_false]
    rw [show 5 + k - 1 - 3 = k + 1 by omega, show 5 + k - 3 = k + 2 by omega]
    field_simp; ring

theorem r_of_le {d : ℕ} (h : d ≤ 3) : r d = θ := if_pos h

theorem r_of_gt {d : ℕ} (h : 3 < d) : r d = θ₀ := if_neg (by omega)

theorem r_pos (d : ℕ) : 0 < r d := by
  unfold r; split_ifs
  · exact θ_pos
  · exact θ₀_pos

theorem r_le_θ₀ (d : ℕ) : r d ≤ θ₀ := by
  unfold r; split_ifs
  · exact θ_lt_θ₀.le
  · exact le_rfl

theorem ψ_one : ψ 1 = θ ^ 2 := by simp [ψ]
theorem ψ_two : ψ 2 = θ := by simp [ψ]
theorem ψ_three : ψ 3 = 1 := by simp [ψ]
theorem ψ_four : ψ 4 = θ₀⁻¹ := by simp [ψ]

theorem cb_cons_of_le {d : ℕ} (h : d ≤ 3) (l : List ℕ) : cb (d :: l) = cStar := by
  simp [cb, h]

theorem cb_of_gt (l : List ℕ) (h : ∀ d ∈ l, 3 < d) : cb l = 1 := by
  have : l.any (fun d => decide (d ≤ 3)) = false := by
    rw [List.any_eq_false]; intro d hd; have := h d hd; simp; omega
  simp [cb, this]

/-- The relative factor of the leaf rule P1: a leaf `x` whose neighbour `y` has degree `dy`, the
other neighbours of `y` having degrees `Ny`. The child `H - x - y` has factor
`μ⁻² ψ(1)⁻¹ ψ(dy)⁻¹ ∏_{w ∈ Ny} r(deg w)` and class bound `cb Ny`; the parent's bound is `c*`. -/
noncomputable def leafFactor (dy : ℕ) (Ny : List ℕ) : ℝ :=
  μ⁻¹ ^ 2 / (ψ 1 * ψ dy) * (Ny.map r).prod * cb Ny / cStar

/-- Leaf row, neighbour of degree 2 (any degree for its other neighbour): factor `≤ 0.9525`. -/
theorem leafFactor_two (d : ℕ) : leafFactor 2 [d] ≤ 0.9525 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hc := cStar_pos
  rcases le_or_lt d 3 with h | h
  · have e : leafFactor 2 [d] = 1 / (μ ^ 2 * θ ^ 2) := by
      simp only [leafFactor, ψ_one, ψ_two, List.map, List.prod_cons, List.prod_nil, r_of_le h,
        cb_cons_of_le h]
      field_simp; ring
    rw [e]; linarith [leaf_two_low]
  · have e : leafFactor 2 [d] = 3 * θ * θ₀ / μ ^ 4 := by
      simp only [leafFactor, ψ_one, ψ_two, List.map, List.prod_cons, List.prod_nil, r_of_gt h,
        cb_of_gt [d] (by simpa using h), cStar]
      field_simp; ring
    rw [e]; exact leaf_two_high

/-- Leaf row, neighbour of degree 3 (any degrees for its two other neighbours): factor
`≤ 0.74975`. -/
theorem leafFactor_three (d₁ d₂ : ℕ) : leafFactor 3 [d₁, d₂] ≤ 0.74975 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hc := cStar_pos
  have hlt := θ_lt_θ₀
  rcases le_or_lt d₁ 3 with h₁ | h₁
  · -- bound `c*`: factor `μ⁻² θ⁻² r(d₁) r(d₂) ≤ μ⁻² θ⁻¹ θ₀`
    have e : leafFactor 3 [d₁, d₂] = θ * r d₂ / (μ ^ 2 * θ ^ 2) := by
      simp only [leafFactor, ψ_one, ψ_three, List.map, List.prod_cons, List.prod_nil, r_of_le h₁,
        cb_cons_of_le h₁]
      field_simp; ring
    rw [e]
    calc θ * r d₂ / (μ ^ 2 * θ ^ 2) ≤ θ * θ₀ / (μ ^ 2 * θ ^ 2) := by
          gcongr; exact r_le_θ₀ d₂
      _ ≤ 3 * θ ^ 2 * θ₀ ^ 2 / μ ^ 4 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h3 := θ_mul_cStar_lt_θ₀
          rw [cStar] at h3
          have h4 : μ ^ 2 / (3 * θ ^ 3) < θ₀ := by
            calc μ ^ 2 / (3 * θ ^ 3) = θ * (μ ^ 2 / (3 * θ ^ 4)) := by field_simp; ring
              _ < θ₀ := h3
          rw [div_lt_iff₀ (by positivity)] at h4
          nlinarith [mul_pos (mul_pos hθ hθ₀) (pow_pos hμ 2), pow_pos hθ 3]
      _ ≤ 0.74975 := leaf_three_high
  rcases le_or_lt d₂ 3 with h₂ | h₂
  · have e : leafFactor 3 [d₁, d₂] = θ₀ * θ / (μ ^ 2 * θ ^ 2) := by
      have hcb : cb [d₁, d₂] = cStar := by simp [cb, h₂]
      simp only [leafFactor, ψ_one, ψ_three, List.map, List.prod_cons, List.prod_nil, r_of_gt h₁,
        r_of_le h₂, hcb]
      field_simp; ring
    rw [e]
    calc θ₀ * θ / (μ ^ 2 * θ ^ 2) ≤ 3 * θ ^ 2 * θ₀ ^ 2 / μ ^ 4 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h3 := θ_mul_cStar_lt_θ₀
          have h4 : μ ^ 2 / (3 * θ ^ 3) < θ₀ := by
            calc μ ^ 2 / (3 * θ ^ 3) = θ * cStar := by rw [cStar]; field_simp; ring
              _ < θ₀ := h3
          rw [div_lt_iff₀ (by positivity)] at h4
          nlinarith [mul_pos (mul_pos hθ hθ₀) (pow_pos hμ 2), pow_pos hθ 3]
      _ ≤ 0.74975 := leaf_three_high
  · have e : leafFactor 3 [d₁, d₂] = 3 * θ ^ 2 * θ₀ ^ 2 / μ ^ 4 := by
      have hcb : cb [d₁, d₂] = 1 := cb_of_gt _ (by simp; omega)
      simp only [leafFactor, ψ_one, ψ_three, List.map, List.prod_cons, List.prod_nil, r_of_gt h₁,
        r_of_gt h₂, hcb, cStar]
      field_simp; ring
    rw [e]; exact leaf_three_high

/-- The one-level relative factor of rule P7 for a thread `p₀ - x - q` of length `L = 1`:
ends of degrees `a`, `b`, the other neighbours of `p₀` of degrees `N₀` and those of `q` of degrees
`Nq`. By (I3), `pm(H) = pm(H - x - p₀) + pm(H - x - q)`; the child `H - x - p₀` has factor
`μ⁻² θ⁻¹ ψ(a)⁻¹ r(b) ∏ r(N₀)` and class bound `cb (b :: N₀)`, symmetrically for `H - x - q`; the
parent's bound is `c*`. -/
noncomputable def threadOneFactor (a b : ℕ) (N₀ Nq : List ℕ) : ℝ :=
  (μ⁻¹ ^ 2 * θ⁻¹ / ψ a * r b * (N₀.map r).prod * cb (b :: N₀) +
    μ⁻¹ ^ 2 * θ⁻¹ / ψ b * r a * (Nq.map r).prod * cb (a :: Nq)) / cStar

theorem threadOneFactor_33 (n₁ n₂ n₃ n₄ : ℕ) :
    threadOneFactor 3 3 [n₁, n₂] [n₃, n₄] = (r n₁ * r n₂ + r n₃ * r n₄) / μ ^ 2 := by
  have hμ := μ_pos; have hθ := θ_pos; have hc := cStar_pos
  simp only [threadOneFactor, ψ_three, r_of_le (le_refl 3), cb_cons_of_le (le_refl 3),
    List.map, List.prod_cons, List.prod_nil]
  field_simp; ring

/-- `1` for a neighbour of degree `≥ 4` ("high"), `0` for degree `≤ 3`. -/
def isHigh (d : ℕ) : ℕ := if d ≤ 3 then 0 else 1

/-- **Thread row `L = 1`, ends of degree 3.** If at most two of the four other neighbours of the
ends have degree `≥ 4`, the one-level factor is at most `0.999961 < 1`. -/
theorem threadOne_33_le (n₁ n₂ n₃ n₄ : ℕ)
    (h : isHigh n₁ + isHigh n₂ + isHigh n₃ + isHigh n₄ ≤ 2) :
    threadOneFactor 3 3 [n₁, n₂] [n₃, n₄] ≤ 0.999961 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hlt := θ_lt_θ₀
  rw [threadOneFactor_33]
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) thread_one_33_HHLL
  by_cases h₁ : n₁ ≤ 3 <;> by_cases h₂ : n₂ ≤ 3 <;> by_cases h₃ : n₃ ≤ 3 <;>
    by_cases h₄ : n₄ ≤ 3 <;> simp only [isHigh, r, h₁, h₂, h₃, h₄, ↓reduceIte] at h ⊢ <;>
    first
    | omega
    | nlinarith [sq_nonneg (θ₀ - θ), mul_pos hθ hθ₀]

/-- **Thread row `L = 1`, ends of degree 3, the T1 case.** If at least three of the four other
neighbours have degree `≥ 4`, the one-level factor exceeds `1.008 > 1`; this is why the two-level
certificate T1 is needed. -/
theorem threadOne_33_gt (n₁ n₂ n₃ n₄ : ℕ)
    (h : 3 ≤ isHigh n₁ + isHigh n₂ + isHigh n₃ + isHigh n₄) :
    1.008 < threadOneFactor 3 3 [n₁, n₂] [n₃, n₄] := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hlt := θ_lt_θ₀
  rw [threadOneFactor_33]
  refine lt_of_lt_of_le thread_one_33_HHHL (div_le_div_of_nonneg_right ?_ (by positivity))
  by_cases h₁ : n₁ ≤ 3 <;> by_cases h₂ : n₂ ≤ 3 <;> by_cases h₃ : n₃ ≤ 3 <;>
    by_cases h₄ : n₄ ≤ 3 <;> simp only [isHigh, r, h₁, h₂, h₃, h₄, ↓reduceIte] at h ⊢ <;>
    first
    | omega
    | nlinarith [sq_nonneg (θ₀ - θ), mul_pos hθ hθ₀]

/-- **Thread row `L = 1`, ends of degrees 3 and 4** (any degrees of the five other neighbours):
the one-level factor is at most `0.99678`. -/
theorem threadOne_34 (n₁ n₂ n₃ n₄ n₅ : ℕ) :
    threadOneFactor 3 4 [n₁, n₂] [n₃, n₄, n₅] ≤ 0.99678 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hc := cStar_pos
  have e : threadOneFactor 3 4 [n₁, n₂] [n₃, n₄, n₅] =
      θ₀ * (r n₁ * r n₂) * cb [4, n₁, n₂] / (μ ^ 2 * θ * cStar) +
        θ₀ * (r n₃ * r n₄ * r n₅) / μ ^ 2 := by
    simp only [threadOneFactor, ψ_three, ψ_four, r_of_le (le_refl 3),
      r_of_gt (by norm_num : 3 < 4), cb_cons_of_le (le_refl 3), List.map, List.prod_cons,
      List.prod_nil]
    field_simp; ring
  rw [e]
  have h2 : θ₀ * (r n₃ * r n₄ * r n₅) / μ ^ 2 ≤ θ₀ ^ 4 / μ ^ 2 := by
    have := r_le_θ₀ n₃; have := r_le_θ₀ n₄; have := r_le_θ₀ n₅
    have := r_pos n₃; have := r_pos n₄; have := r_pos n₅
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc θ₀ * (r n₃ * r n₄ * r n₅) ≤ θ₀ * (θ₀ * θ₀ * θ₀) := by gcongr
      _ = θ₀ ^ 4 := by ring
  have h1 : θ₀ * (r n₁ * r n₂) * cb [4, n₁, n₂] / (μ ^ 2 * θ * cStar) ≤
      3 * θ ^ 3 * θ₀ ^ 3 / μ ^ 4 := by
    have hθc := θ_mul_cStar_lt_θ₀
    have hc' : cStar = μ ^ 2 / (3 * θ ^ 4) := rfl
    by_cases hlow : n₁ ≤ 3 ∨ n₂ ≤ 3
    · have hcb : cb [4, n₁, n₂] = cStar := by
        rcases hlow with hl | hl <;> simp [cb, hl]
      have hr : r n₁ * r n₂ ≤ θ * θ₀ := by
        have := r_le_θ₀ n₁; have := r_le_θ₀ n₂; have := r_pos n₁; have := r_pos n₂
        rcases hlow with hl | hl
        · rw [r_of_le hl]; gcongr
        · rw [r_of_le hl, mul_comm]; gcongr
      rw [hcb]
      calc θ₀ * (r n₁ * r n₂) * cStar / (μ ^ 2 * θ * cStar) = θ₀ * (r n₁ * r n₂) / (μ ^ 2 * θ) := by
            field_simp; ring
        _ ≤ θ₀ * (θ * θ₀) / (μ ^ 2 * θ) := by gcongr
        _ = θ₀ ^ 2 / μ ^ 2 := by field_simp; ring
        _ ≤ 3 * θ ^ 3 * θ₀ ^ 3 / μ ^ 4 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h4 : μ ^ 2 < 3 * θ ^ 3 * θ₀ := by
              have : θ * cStar = μ ^ 2 / (3 * θ ^ 3) := by rw [hc']; field_simp; ring
              rw [this, div_lt_iff₀ (by positivity)] at hθc
              linarith
            nlinarith [mul_lt_mul_of_pos_left h4 (by positivity : (0 : ℝ) < θ₀ ^ 2 * μ ^ 2)]
    · push_neg at hlow
      have hcb : cb [4, n₁, n₂] = 1 := cb_of_gt _ (by simp; omega)
      rw [hcb, r_of_gt hlow.1, r_of_gt hlow.2, hc']
      apply le_of_eq
      field_simp
      ring
  linarith [thread_one_34]

end Rows

/-! ### The key lemma: all-high second neighbours are the worst case -/

section KeyLemma

theorem ψ_pos (d : ℕ) : 0 < ψ d := by
  unfold ψ; split_ifs
  · exact pow_pos θ_pos _
  · exact inv_pos.mpr (pow_pos θ₀_pos _)

theorem cb_pos (l : List ℕ) : 0 < cb l := by
  unfold cb; split_ifs
  · exact cStar_pos
  · exact one_pos

theorem cb_nil : cb [] = 1 := by simp [cb]

theorem cb_le_one' (l : List ℕ) : cb l ≤ 1 := by
  unfold cb; split_ifs
  · exact cStar_lt_one.le
  · exact le_rfl

theorem cb_append_low (o : List ℕ) {d : ℕ} (h : d ≤ 3) : cb (o ++ [d]) = cStar := by
  simp [cb, h]

theorem cb_append_high (o : List ℕ) {d : ℕ} (h : 3 < d) : cb (o ++ [d]) = cb o := by
  have h' : ¬ d ≤ 3 := by omega
  simp [cb, h']

/-- One affected vertex: its edge-loss factor times the (possibly forced) child bound is at most
`θ₀` times the previous bound (this is `θ c* < θ₀`). -/
theorem r_mul_cb_append_le (o : List ℕ) (d : ℕ) : r d * cb (o ++ [d]) ≤ θ₀ * cb o := by
  by_cases h : d ≤ 3
  · rw [r_of_le h, cb_append_low o h]
    unfold cb; split_ifs
    · exact mul_le_mul_of_nonneg_right θ_lt_θ₀.le cStar_pos.le
    · rw [mul_one]; exact θ_mul_cStar_lt_θ₀.le
  · rw [r_of_gt (by omega), cb_append_high o (by omega)]

/-- **Key lemma.** If the vertices with degrees `N` each lose an edge, then the product of their
factors times the child's class bound is at most `θ₀^|N|` times the bound determined by the other
affected vertices `o`: all second neighbours of degree `≥ 4` is the worst case. -/
theorem prod_r_mul_cb_le (o N : List ℕ) : (N.map r).prod * cb (o ++ N) ≤ θ₀ ^ N.length * cb o := by
  induction N generalizing o with
  | nil => simp
  | cons d N ih =>
    have e : o ++ d :: N = (o ++ [d]) ++ N := by simp
    rw [e, List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    have h1 := ih (o ++ [d])
    have h2 := r_mul_cb_append_le o d
    have hr := (r_pos d).le
    have hθ₀ := θ₀_pos
    calc r d * (N.map r).prod * cb (o ++ [d] ++ N)
        = r d * ((N.map r).prod * cb (o ++ [d] ++ N)) := by ring
      _ ≤ r d * (θ₀ ^ N.length * cb (o ++ [d])) := mul_le_mul_of_nonneg_left h1 hr
      _ = θ₀ ^ N.length * (r d * cb (o ++ [d])) := by ring
      _ ≤ θ₀ ^ N.length * (θ₀ * cb o) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = θ₀ ^ N.length * θ₀ * cb o := by ring

theorem prod_r_nonneg (N : List ℕ) : 0 ≤ (N.map r).prod := by
  induction N with
  | nil => simp
  | cons d N ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_nonneg (r_pos d).le ih

theorem prod_r_le (N : List ℕ) : (N.map r).prod ≤ θ₀ ^ N.length := by
  induction N with
  | nil => simp
  | cons d N ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ, mul_comm (θ₀ ^ N.length)]
    exact mul_le_mul (r_le_θ₀ d) ih (prod_r_nonneg N) θ₀_pos.le

/-- `θ₀^(d-1) / ψ(d) = θ₀^(2d-4)` for `d ≥ 3`: a deleted vertex of degree `d` whose other `d - 1`
neighbours all have degree `≥ 4`. -/
theorem θ₀_pow_div_ψ {d : ℕ} (hd : 3 ≤ d) : θ₀ ^ (d - 1) / ψ d = θ₀ ^ (2 * d - 4) := by
  have hθ₀ := θ₀_pos
  rcases Nat.lt_or_ge d 4 with h | h
  · obtain rfl : d = 3 := by omega
    simp [ψ]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [ψ, show ¬ (4 + k ≤ 3) by omega, if_false, div_inv_eq_mul, ← pow_add]
    congr 1; omega

end KeyLemma

/-! ### More rows of Table 2 -/

section Rows2

/-- A leaf whose neighbour has degree `dy ≥ 3` and other neighbours `Ny`: the factor is at most
the all-high value `3 θ² θ₀^(2dy-4) μ⁻⁴`. -/
theorem leafFactor_le_allHigh (dy : ℕ) (hdy : 3 ≤ dy) (Ny : List ℕ) (hl : Ny.length = dy - 1) :
    leafFactor dy Ny ≤ 3 * θ ^ 2 * θ₀ ^ (2 * dy - 4) / μ ^ 4 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hψ := ψ_pos dy
  have key := prod_r_mul_cb_le [] Ny
  rw [List.nil_append, cb_nil, mul_one, hl] at key
  have e : 3 * θ ^ 2 * θ₀ ^ (2 * dy - 4) / μ ^ 4 =
      μ⁻¹ ^ 2 / (ψ 1 * ψ dy) * θ₀ ^ (dy - 1) / cStar := by
    rw [← θ₀_pow_div_ψ hdy, ψ_one, cStar]
    field_simp; ring
  rw [e, leafFactor, div_le_div_iff_of_pos_right cStar_pos, mul_assoc]
  exact mul_le_mul_of_nonneg_left key
    (div_nonneg (by positivity) (mul_pos (ψ_pos 1) (ψ_pos dy)).le)

/-- Leaf row, neighbour of degree 4 (any degrees for its three other neighbours): `≤ 0.59991`
(value 0.599903). -/
theorem leafFactor_four (Ny : List ℕ) (hl : Ny.length = 3) : leafFactor 4 Ny ≤ 0.59991 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos
  refine (leafFactor_le_allHigh 4 (by norm_num) Ny (by simpa using hl)).trans ?_
  rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (21 : ℕ) ≠ 0),
    show (3 * θ ^ 2 * θ₀ ^ (2 * 4 - 4) / μ ^ 4) ^ 21 = 3 ^ 21 * θ ^ 42 * (θ₀ ^ 42) ^ 2 /
      (μ ^ 42) ^ 2 by ring, θ₀_pow_42, μ_pow_42, θ]
  norm_num

/-- Leaf row, neighbour of degree 5: `≤ 0.48002` (value 0.480011). -/
theorem leafFactor_five (Ny : List ℕ) (hl : Ny.length = 4) : leafFactor 5 Ny ≤ 0.48002 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos
  refine (leafFactor_le_allHigh 5 (by norm_num) Ny (by simpa using hl)).trans ?_
  rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (7 : ℕ) ≠ 0),
    show (3 * θ ^ 2 * θ₀ ^ (2 * 5 - 4) / μ ^ 4) ^ 7 = 3 ^ 7 * θ ^ 14 * θ₀ ^ 42 /
      (μ ^ 14) ^ 2 by ring, θ₀_pow_42, μ_pow_fourteen, θ]
  norm_num

/-- Leaf row, neighbour of degree 6: `≤ 0.38409` (value 0.384080). -/
theorem leafFactor_six (Ny : List ℕ) (hl : Ny.length = 5) : leafFactor 6 Ny ≤ 0.38409 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos
  refine (leafFactor_le_allHigh 6 (by norm_num) Ny (by simpa using hl)).trans ?_
  rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (21 : ℕ) ≠ 0),
    show (3 * θ ^ 2 * θ₀ ^ (2 * 6 - 4) / μ ^ 4) ^ 21 = 3 ^ 21 * θ ^ 42 * (θ₀ ^ 42) ^ 4 /
      (μ ^ 42) ^ 2 by ring, θ₀_pow_42, μ_pow_42, θ]
  norm_num

/-- The leaf factor when the child may have an exceptional component (bound `hE` instead of
`cb Ny`); `runs/cert1.py` uses it when `y` has degree `≥ 7`. -/
noncomputable def leafFactorExc (dy : ℕ) (Ny : List ℕ) : ℝ :=
  μ⁻¹ ^ 2 / (ψ 1 * ψ dy) * (Ny.map r).prod * hE / cStar

/-- Leaf row, neighbour of degree 7 (child possibly with an exceptional component, bound `hE`):
`≤ 0.33901` (value 0.3390056). -/
theorem leafFactorExc_seven (Ny : List ℕ) (hl : Ny.length = 6) : leafFactorExc 7 Ny ≤ 0.33901 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have hc := cStar_pos; have hψ1 := ψ_pos 1; have hψ7 := ψ_pos 7
  have hE0 : (0 : ℝ) ≤ hE := by norm_num [hE]
  have h1 : leafFactorExc 7 Ny ≤ 3 * θ ^ 2 * θ₀ ^ 10 * hE / μ ^ 4 := by
    have hp := prod_r_le Ny
    rw [hl] at hp
    have e : 3 * θ ^ 2 * θ₀ ^ 10 * hE / μ ^ 4 = μ⁻¹ ^ 2 / (ψ 1 * ψ 7) * θ₀ ^ 6 * hE / cStar := by
      have := θ₀_pow_div_ψ (show 3 ≤ 7 by norm_num)
      rw [show 7 - 1 = 6 by norm_num, show 2 * 7 - 4 = 10 by norm_num] at this
      rw [← this, ψ_one, cStar]
      field_simp; ring
    rw [e, leafFactorExc, div_le_div_iff_of_pos_right hc]
    have hq : 0 ≤ μ⁻¹ ^ 2 / (ψ 1 * ψ 7) :=
      div_nonneg (by positivity) (mul_pos (ψ_pos 1) (ψ_pos 7)).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hq) hE0
  refine h1.trans ?_
  rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (21 : ℕ) ≠ 0),
    show (3 * θ ^ 2 * θ₀ ^ 10 * hE / μ ^ 4) ^ 21 = 3 ^ 21 * θ ^ 42 * (θ₀ ^ 42) ^ 5 * hE ^ 21 /
      (μ ^ 42) ^ 2 by ring, θ₀_pow_42, μ_pow_42, θ, hE]
  norm_num

end Rows2

/-! ### Rule Q3: a degree-3 vertex with a neighbour of degree `≥ 4` (`runs/cert2.py`, S1) -/

section Q3

-- the generated row proofs use one `first | …` bracket combinator for every row
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Rule Q3, one child of the vertex expansion at `v` (degree 3, minimum degree `≥ 3`): delete `v`
and its neighbour `w` of degree `dw`; `o` lists the degrees of the other two neighbours of `v`,
`N` those of the other neighbours of `w`. Factor `μ⁻² ψ(3)⁻¹ ψ(dw)⁻¹ ∏_{o ++ N} r`, class bound
`cb (o ++ N)`; the parent's class bound is 1. -/
noncomputable def q3Term (dw : ℕ) (o N : List ℕ) : ℝ :=
  μ⁻¹ ^ 2 / (ψ 3 * ψ dw) * ((o ++ N).map r).prod * cb (o ++ N)

/-- The Q3 factor `pm(H) = Σ_{w ∼ v} pm(H - v - w)` for neighbour degrees `d₀, d₁, d₂` with
second neighbours `N₀, N₁, N₂`. -/
noncomputable def q3Factor (d₀ d₁ d₂ : ℕ) (N₀ N₁ N₂ : List ℕ) : ℝ :=
  q3Term d₀ [d₁, d₂] N₀ + q3Term d₁ [d₀, d₂] N₁ + q3Term d₂ [d₀, d₁] N₂

/-- The all-high closed form of the Q3 factor. -/
noncomputable def q3Bound (d₀ d₁ d₂ : ℕ) : ℝ :=
  μ⁻¹ ^ 2 * θ₀ ^ (2 * d₀ - 4) * (r d₁ * r d₂) * cb [d₁, d₂] +
    μ⁻¹ ^ 2 * θ₀ ^ (2 * d₁ - 4) * (r d₀ * r d₂) * cb [d₀, d₂] +
    μ⁻¹ ^ 2 * θ₀ ^ (2 * d₂ - 4) * (r d₀ * r d₁) * cb [d₀, d₁]

theorem q3Term_nonneg (dw : ℕ) (o N : List ℕ) : 0 ≤ q3Term dw o N := by
  unfold q3Term
  exact mul_nonneg (mul_nonneg (div_nonneg (by have := μ_pos; positivity)
    (mul_pos (ψ_pos 3) (ψ_pos dw)).le) (prod_r_nonneg _)) (cb_pos _).le

theorem q3Factor_nonneg (d₀ d₁ d₂ : ℕ) (N₀ N₁ N₂ : List ℕ) : 0 ≤ q3Factor d₀ d₁ d₂ N₀ N₁ N₂ :=
  add_nonneg (add_nonneg (q3Term_nonneg _ _ _) (q3Term_nonneg _ _ _)) (q3Term_nonneg _ _ _)

theorem q3Term_le (dw : ℕ) (hdw : 3 ≤ dw) (a b : ℕ) (N : List ℕ) (hl : N.length = dw - 1) :
    q3Term dw [a, b] N ≤ μ⁻¹ ^ 2 * θ₀ ^ (2 * dw - 4) * (r a * r b) * cb [a, b] := by
  have hμ := μ_pos; have hψ := ψ_pos dw; have hra := r_pos a; have hrb := r_pos b
  have key := prod_r_mul_cb_le [a, b] N
  rw [hl] at key
  unfold q3Term
  rw [List.map_append, List.prod_append, ψ_three, one_mul, ← θ₀_pow_div_ψ hdw]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hq : 0 ≤ μ⁻¹ ^ 2 / ψ dw * (r a * r b) := mul_nonneg (div_nonneg (by positivity) hψ.le)
    (mul_nonneg hra.le hrb.le)
  calc μ⁻¹ ^ 2 / ψ dw * (r a * r b * (N.map r).prod) * cb ([a, b] ++ N)
      = μ⁻¹ ^ 2 / ψ dw * (r a * r b) * ((N.map r).prod * cb ([a, b] ++ N)) := by ring
    _ ≤ μ⁻¹ ^ 2 / ψ dw * (r a * r b) * (θ₀ ^ (dw - 1) * cb [a, b]) :=
        mul_le_mul_of_nonneg_left key hq
    _ = μ⁻¹ ^ 2 * (θ₀ ^ (dw - 1) / ψ dw) * (r a * r b) * cb [a, b] := by ring

theorem q3Factor_le_q3Bound (d₀ d₁ d₂ : ℕ) (h₀ : 3 ≤ d₀) (h₁ : 3 ≤ d₁) (h₂ : 3 ≤ d₂)
    (N₀ N₁ N₂ : List ℕ) (l₀ : N₀.length = d₀ - 1) (l₁ : N₁.length = d₁ - 1)
    (l₂ : N₂.length = d₂ - 1) : q3Factor d₀ d₁ d₂ N₀ N₁ N₂ ≤ q3Bound d₀ d₁ d₂ :=
  add_le_add (add_le_add (q3Term_le d₀ h₀ d₁ d₂ N₀ l₀) (q3Term_le d₁ h₁ d₀ d₂ N₁ l₁))
    (q3Term_le d₂ h₂ d₀ d₁ N₂ l₂)

theorem q3Bound_555 : q3Bound 5 5 5 ≤ 0.976021 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc q3Bound 5 5 5
      = θ₀ ^ 6 * (θ₀ * θ₀) / μ ^ 2 +
        θ₀ ^ 6 * (θ₀ * θ₀) / μ ^ 2 +
        θ₀ ^ 6 * (θ₀ * θ₀) / μ ^ 2 := by
        simp [q3Bound, r, cb, cStar]; field_simp
    _ ≤ (0.8945098943 : ℝ) ^ 6 * ((0.8945098943 : ℝ) * (0.8945098943 : ℝ)) / (1.2548346928 : ℝ) ^ 2 +
        (0.8945098943 : ℝ) ^ 6 * ((0.8945098943 : ℝ) * (0.8945098943 : ℝ)) / (1.2548346928 : ℝ) ^ 2 +
        (0.8945098943 : ℝ) ^ 6 * ((0.8945098943 : ℝ) * (0.8945098943 : ℝ)) / (1.2548346928 : ℝ) ^ 2 := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.976021 := by norm_num [θ]

theorem q3Bound_554 : q3Bound 5 5 4 ≤ 0.976021 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc q3Bound 5 5 4
      = θ₀ ^ 6 * (θ₀ * θ₀) / μ ^ 2 +
        θ₀ ^ 6 * (θ₀ * θ₀) / μ ^ 2 +
        θ₀ ^ 4 * (θ₀ * θ₀) / μ ^ 2 := by
        simp [q3Bound, r, cb, cStar]; field_simp
    _ ≤ (0.8945098943 : ℝ) ^ 6 * ((0.8945098943 : ℝ) * (0.8945098943 : ℝ)) / (1.2548346928 : ℝ) ^ 2 +
        (0.8945098943 : ℝ) ^ 6 * ((0.8945098943 : ℝ) * (0.8945098943 : ℝ)) / (1.2548346928 : ℝ) ^ 2 +
        (0.8945098943 : ℝ) ^ 4 * ((0.8945098943 : ℝ) * (0.8945098943 : ℝ)) / (1.2548346928 : ℝ) ^ 2 := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.976021 := by norm_num [θ]

theorem q3Bound_553 : q3Bound 5 5 3 ≤ 0.976021 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc q3Bound 5 5 3
      = θ₀ ^ 6 * (θ₀ * θ) / (3 * θ ^ 4) +
        θ₀ ^ 6 * (θ₀ * θ) / (3 * θ ^ 4) +
        θ₀ ^ 2 * (θ₀ * θ₀) / μ ^ 2 := by
        simp [q3Bound, r, cb, cStar]; field_simp
    _ ≤ (0.8945098943 : ℝ) ^ 6 * ((0.8945098943 : ℝ) * θ) / (3 * θ ^ 4) +
        (0.8945098943 : ℝ) ^ 6 * ((0.8945098943 : ℝ) * θ) / (3 * θ ^ 4) +
        (0.8945098943 : ℝ) ^ 2 * ((0.8945098943 : ℝ) * (0.8945098943 : ℝ)) / (1.2548346928 : ℝ) ^ 2 := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.976021 := by norm_num [θ]

theorem q3Bound_544 : q3Bound 5 4 4 ≤ 0.976021 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc q3Bound 5 4 4
      = θ₀ ^ 6 * (θ₀ * θ₀) / μ ^ 2 +
        θ₀ ^ 4 * (θ₀ * θ₀) / μ ^ 2 +
        θ₀ ^ 4 * (θ₀ * θ₀) / μ ^ 2 := by
        simp [q3Bound, r, cb, cStar]; field_simp
    _ ≤ (0.8945098943 : ℝ) ^ 6 * ((0.8945098943 : ℝ) * (0.8945098943 : ℝ)) / (1.2548346928 : ℝ) ^ 2 +
        (0.8945098943 : ℝ) ^ 4 * ((0.8945098943 : ℝ) * (0.8945098943 : ℝ)) / (1.2548346928 : ℝ) ^ 2 +
        (0.8945098943 : ℝ) ^ 4 * ((0.8945098943 : ℝ) * (0.8945098943 : ℝ)) / (1.2548346928 : ℝ) ^ 2 := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.976021 := by norm_num [θ]

theorem q3Bound_543 : q3Bound 5 4 3 ≤ 0.976021 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc q3Bound 5 4 3
      = θ₀ ^ 6 * (θ₀ * θ) / (3 * θ ^ 4) +
        θ₀ ^ 4 * (θ₀ * θ) / (3 * θ ^ 4) +
        θ₀ ^ 2 * (θ₀ * θ₀) / μ ^ 2 := by
        simp [q3Bound, r, cb, cStar]; field_simp
    _ ≤ (0.8945098943 : ℝ) ^ 6 * ((0.8945098943 : ℝ) * θ) / (3 * θ ^ 4) +
        (0.8945098943 : ℝ) ^ 4 * ((0.8945098943 : ℝ) * θ) / (3 * θ ^ 4) +
        (0.8945098943 : ℝ) ^ 2 * ((0.8945098943 : ℝ) * (0.8945098943 : ℝ)) / (1.2548346928 : ℝ) ^ 2 := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.976021 := by norm_num [θ]

theorem q3Bound_533 : q3Bound 5 3 3 ≤ 0.976021 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc q3Bound 5 3 3
      = θ₀ ^ 6 * (θ * θ) / (3 * θ ^ 4) +
        θ₀ ^ 2 * (θ₀ * θ) / (3 * θ ^ 4) +
        θ₀ ^ 2 * (θ₀ * θ) / (3 * θ ^ 4) := by
        simp [q3Bound, r, cb, cStar]; field_simp
    _ ≤ (0.8945098943 : ℝ) ^ 6 * (θ * θ) / (3 * θ ^ 4) +
        (0.8945098943 : ℝ) ^ 2 * ((0.8945098943 : ℝ) * θ) / (3 * θ ^ 4) +
        (0.8945098943 : ℝ) ^ 2 * ((0.8945098943 : ℝ) * θ) / (3 * θ ^ 4) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.976021 := by norm_num [θ]

theorem q3Bound_444 : q3Bound 4 4 4 ≤ 0.976021 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc q3Bound 4 4 4
      = θ₀ ^ 4 * (θ₀ * θ₀) / μ ^ 2 +
        θ₀ ^ 4 * (θ₀ * θ₀) / μ ^ 2 +
        θ₀ ^ 4 * (θ₀ * θ₀) / μ ^ 2 := by
        simp [q3Bound, r, cb, cStar]; field_simp
    _ ≤ (0.8945098943 : ℝ) ^ 4 * ((0.8945098943 : ℝ) * (0.8945098943 : ℝ)) / (1.2548346928 : ℝ) ^ 2 +
        (0.8945098943 : ℝ) ^ 4 * ((0.8945098943 : ℝ) * (0.8945098943 : ℝ)) / (1.2548346928 : ℝ) ^ 2 +
        (0.8945098943 : ℝ) ^ 4 * ((0.8945098943 : ℝ) * (0.8945098943 : ℝ)) / (1.2548346928 : ℝ) ^ 2 := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.976021 := by norm_num [θ]

theorem q3Bound_443 : q3Bound 4 4 3 ≤ 0.976021 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc q3Bound 4 4 3
      = θ₀ ^ 4 * (θ₀ * θ) / (3 * θ ^ 4) +
        θ₀ ^ 4 * (θ₀ * θ) / (3 * θ ^ 4) +
        θ₀ ^ 2 * (θ₀ * θ₀) / μ ^ 2 := by
        simp [q3Bound, r, cb, cStar]; field_simp
    _ ≤ (0.8945098943 : ℝ) ^ 4 * ((0.8945098943 : ℝ) * θ) / (3 * θ ^ 4) +
        (0.8945098943 : ℝ) ^ 4 * ((0.8945098943 : ℝ) * θ) / (3 * θ ^ 4) +
        (0.8945098943 : ℝ) ^ 2 * ((0.8945098943 : ℝ) * (0.8945098943 : ℝ)) / (1.2548346928 : ℝ) ^ 2 := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.976021 := by norm_num [θ]

theorem q3Bound_433 : q3Bound 4 3 3 ≤ 0.976021 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc q3Bound 4 3 3
      = θ₀ ^ 4 * (θ * θ) / (3 * θ ^ 4) +
        θ₀ ^ 2 * (θ₀ * θ) / (3 * θ ^ 4) +
        θ₀ ^ 2 * (θ₀ * θ) / (3 * θ ^ 4) := by
        simp [q3Bound, r, cb, cStar]; field_simp
    _ ≤ (0.8945098943 : ℝ) ^ 4 * (θ * θ) / (3 * θ ^ 4) +
        (0.8945098943 : ℝ) ^ 2 * ((0.8945098943 : ℝ) * θ) / (3 * θ ^ 4) +
        (0.8945098943 : ℝ) ^ 2 * ((0.8945098943 : ℝ) * θ) / (3 * θ ^ 4) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.976021 := by norm_num [θ]

/-- **Table 2, row Q3** (degree-3 vertex with a neighbour of degree `≥ 4`, class 𝒞₂): for
neighbour degrees `5 ≥ d₀ ≥ d₁ ≥ d₂ ≥ 3` with `d₀ ≥ 4` and *any* degrees of the second neighbours,
the factor is at most `0.976021` (worst case `(4,4,4)`: `3 μ⁻² θ₀⁶ = 0.97602089`; Table 2 says
`≤ 0.97603`). Degrees `≥ 6` are handled earlier by Q2. -/
theorem q3_row (d₀ d₁ d₂ : ℕ) (h5 : d₀ ≤ 5) (h01 : d₁ ≤ d₀) (h12 : d₂ ≤ d₁) (h3 : 3 ≤ d₂)
    (h4 : 4 ≤ d₀) (N₀ N₁ N₂ : List ℕ) (l₀ : N₀.length = d₀ - 1) (l₁ : N₁.length = d₁ - 1)
    (l₂ : N₂.length = d₂ - 1) : q3Factor d₀ d₁ d₂ N₀ N₁ N₂ ≤ 0.976021 := by
  refine (q3Factor_le_q3Bound d₀ d₁ d₂ (by omega) (by omega) h3 N₀ N₁ N₂ l₀ l₁ l₂).trans ?_
  have h1a : 3 ≤ d₁ := by omega
  have h1b : d₁ ≤ 5 := by omega
  have h2b : d₂ ≤ 5 := by omega
  interval_cases d₀ <;> interval_cases d₁ <;> interval_cases d₂ <;>
    first
    | omega
    | exact q3Bound_555 | exact q3Bound_554 | exact q3Bound_553 | exact q3Bound_544
    | exact q3Bound_543 | exact q3Bound_533 | exact q3Bound_444 | exact q3Bound_443
    | exact q3Bound_433

/-- **Table 2, row Q5** (4-regular, three levels; `cert2.py`): the level-1 factor `4 μ⁻² θ₀⁸`
times two further Q3 levels: `4 μ⁻² θ₀⁸ · x · y ≤ 0.99195` for `x, y ≤ 0.976021`
(value `4 μ⁻² θ₀⁸ · 0.97602089² = 0.9919422`). With the rounded Q3 bound `0.97603` the product
would be `0.991961 > 0.99195`, so the sharper Q3 bound is needed. -/
theorem four_regular_depth_three {x y : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 0.976021) (hy0 : 0 ≤ y)
    (hy : y ≤ 0.976021) : 4 * θ₀ ^ 8 / μ ^ 2 * x * y ≤ 0.99195 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos
  calc 4 * θ₀ ^ 8 / μ ^ 2 * x * y
      ≤ 4 * (0.8945098943 : ℝ) ^ 8 / (1.2548346928 : ℝ) ^ 2 * 0.976021 * 0.976021 := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.99195 := by norm_num

/-- The depth-3 certificate for two arbitrary Q3 configurations at levels 2 and 3. -/
theorem four_regular_depth_three_q3 (d₀ d₁ d₂ e₀ e₁ e₂ : ℕ) (N₀ N₁ N₂ M₀ M₁ M₂ : List ℕ)
    (hd : d₀ ≤ 5 ∧ d₁ ≤ d₀ ∧ d₂ ≤ d₁ ∧ 3 ≤ d₂ ∧ 4 ≤ d₀)
    (he : e₀ ≤ 5 ∧ e₁ ≤ e₀ ∧ e₂ ≤ e₁ ∧ 3 ≤ e₂ ∧ 4 ≤ e₀)
    (lN : N₀.length = d₀ - 1 ∧ N₁.length = d₁ - 1 ∧ N₂.length = d₂ - 1)
    (lM : M₀.length = e₀ - 1 ∧ M₁.length = e₁ - 1 ∧ M₂.length = e₂ - 1) :
    4 * θ₀ ^ 8 / μ ^ 2 * q3Factor d₀ d₁ d₂ N₀ N₁ N₂ * q3Factor e₀ e₁ e₂ M₀ M₁ M₂ ≤ 0.99195 :=
  four_regular_depth_three (q3Factor_nonneg _ _ _ _ _ _)
    (q3_row d₀ d₁ d₂ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2 N₀ N₁ N₂ lN.1 lN.2.1 lN.2.2)
    (q3Factor_nonneg _ _ _ _ _ _)
    (q3_row e₀ e₁ e₂ he.1 he.2.1 he.2.2.1 he.2.2.2.1 he.2.2.2.2 M₀ M₁ M₂ lM.1 lM.2.1 lM.2.2)

end Q3

/-! ### Two-level certificates T1 and T2 (`runs/audit_independent/mytwolevel.py`)

Both concern a thread whose ends `p₀`, `q` have degree 3. Their other neighbours are `u₀, u₁`
(of `p₀`, degrees `a`, `b`) and `w₀, w₁` (of `q`, degrees `c`, `d`). The lists `Na, Nb, Nc, Nd`
give the degrees of the other neighbours of `u₀, u₁, w₀, w₁`. Factors are relative to the parent's
bound `c*`, and each child is bounded by the smaller of its class bound and the inner expansion,
as in the clean-room script (`cap = True`). -/

section TwoLevel

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

theorem θ₀_le_one : θ₀ ≤ 1 := θ₀_le.trans (by norm_num)

/-- `gT d` bounds `θ₀^(d-1)/ψ(d)` for a deleted vertex of degree `d ≥ 2` whose other neighbours all
have degree `≥ 4`, by type: `θ₀/θ` for `d ≤ 3` (attained at `d = 2`), `θ₀⁴` for `d ≥ 4`
(attained at `d = 4`). -/
noncomputable def gT (d : ℕ) : ℝ := if d ≤ 3 then θ₀ / θ else θ₀ ^ 4

theorem θ₀_pow_div_ψ_le_gT {d : ℕ} (hd : 2 ≤ d) : θ₀ ^ (d - 1) / ψ d ≤ gT d := by
  have hθ := θ_pos; have hθ₀ := θ₀_pos
  rcases Nat.lt_or_ge d 4 with h | h
  · interval_cases d
    · simp [gT, ψ]
    · simp only [gT, ψ, show (3 : ℕ) ≤ 3 from le_rfl, if_true, show 3 - 1 = 2 by norm_num,
        show 3 - 3 = 0 by norm_num, pow_zero, div_one]
      rw [le_div_iff₀ hθ]
      have h1 := θ₀_le_one
      have h2 : θ ≤ 1 := by norm_num [θ]
      nlinarith [mul_le_mul h2 h1 hθ₀.le (by norm_num)]
  · rw [θ₀_pow_div_ψ (by omega)]
    simp only [gT, show ¬ d ≤ 3 by omega, if_false]
    exact pow_le_pow_of_le_one hθ₀.le θ₀_le_one (by omega)

theorem gT_nonneg (d : ℕ) : 0 ≤ gT d := by
  have hθ := θ_pos; have hθ₀ := θ₀_pos
  unfold gT; split_ifs <;> positivity

/-! #### T2: thread `p₀ - p₁ - p₂ - q`, all four other neighbours of degree `≥ 4` -/

/-- T2 grandchild `H - p₁ - p₂ - p₀ - x`: in `H - P` the end `p₀` has degree 2 and is expanded at
its neighbour `x` (degree `dx`, other neighbours `Nx`); `q` drops to degree 2, the other neighbour
`y` of `p₀` (degree `dy`) loses an edge. -/
noncomputable def t2Grand (dx dy : ℕ) (Nx : List ℕ) : ℝ :=
  μ⁻¹ ^ 4 / (ψ 2 * ψ 2 * ψ 3 * ψ dx) * (r 3 * r dy) * (Nx.map r).prod * cb ([3, dy] ++ Nx)

/-- The T2 certificate: by (I3), `pm(H) = pm(H - P) + pm(H - P - p₀ - q)`; the first child is
bounded by `min(c*-bound, inner expansion at p₀)`, the second by its class bound. -/
noncomputable def t2Value (a b c d : ℕ) (Na Nb : List ℕ) : ℝ :=
  (min (μ⁻¹ ^ 2 / (ψ 2 * ψ 2) * (r 3 * r 3) * cb [3, 3]) (t2Grand a b Na + t2Grand b a Nb) +
    μ⁻¹ ^ 4 / (ψ 2 * ψ 2 * ψ 3 * ψ 3) * (r a * r b * r c * r d) * cb [a, b, c, d]) / cStar

theorem t2Grand_le (dx dy : ℕ) (hdx : 4 ≤ dx) (hdy : 4 ≤ dy) (Nx : List ℕ)
    (hl : Nx.length = dx - 1) : t2Grand dx dy Nx ≤ θ₀ ^ 5 * cStar / (θ * μ ^ 4) := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hc := cStar_pos
  have hψ := ψ_pos dx
  have key := prod_r_mul_cb_le [3, dy] Nx
  rw [hl, cb_cons_of_le (le_refl 3)] at key
  have hq : 0 ≤ μ⁻¹ ^ 4 / (ψ 2 * ψ 2 * ψ 3 * ψ dx) * (r 3 * r dy) := by
    rw [ψ_two, ψ_three, r_of_le (le_refl 3), r_of_gt (by omega : 3 < dy)]; positivity
  calc t2Grand dx dy Nx
      = μ⁻¹ ^ 4 / (ψ 2 * ψ 2 * ψ 3 * ψ dx) * (r 3 * r dy) *
          ((Nx.map r).prod * cb ([3, dy] ++ Nx)) := by unfold t2Grand; ring
    _ ≤ μ⁻¹ ^ 4 / (ψ 2 * ψ 2 * ψ 3 * ψ dx) * (r 3 * r dy) * (θ₀ ^ (dx - 1) * cStar) :=
        mul_le_mul_of_nonneg_left key hq
    _ = θ₀ * (θ₀ ^ (dx - 1) / ψ dx) * cStar / (θ * μ ^ 4) := by
        rw [ψ_two, ψ_three, r_of_le (le_refl 3), r_of_gt (by omega : 3 < dy)]
        field_simp; ring
    _ ≤ θ₀ * θ₀ ^ 4 * cStar / (θ * μ ^ 4) := by
        rw [θ₀_pow_div_ψ (by omega)]
        have hp : θ₀ ^ (2 * dx - 4) ≤ θ₀ ^ 4 :=
          pow_le_pow_of_le_one hθ₀.le θ₀_le_one (by omega)
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hθ₀.le) hc.le
    _ = θ₀ ^ 5 * cStar / (θ * μ ^ 4) := by ring

/-- The T2 closed form `2 θ₀⁵/(θ μ⁴) + 3 θ² θ₀⁴/μ⁶` (value 0.9059461). -/
theorem t2_closed : 2 * θ₀ ^ 5 / (θ * μ ^ 4) + 3 * θ ^ 2 * θ₀ ^ 4 / μ ^ 6 ≤ 0.90595 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc 2 * θ₀ ^ 5 / (θ * μ ^ 4) + 3 * θ ^ 2 * θ₀ ^ 4 / μ ^ 6
      ≤ 2 * (0.8945098943 : ℝ) ^ 5 / (θ * (1.2548346928 : ℝ) ^ 4) +
          3 * θ ^ 2 * (0.8945098943 : ℝ) ^ 4 / (1.2548346928 : ℝ) ^ 6 := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.90595 := by norm_num [θ]

/-- **Table 2, row T2** (two-level certificate for a thread of length 2 whose ends have degree 3
and whose four other neighbours have degree `≥ 4`): for all such degrees and any degrees of the
second neighbours, the certified factor is at most `0.90595` (value 0.9059461 at all degrees 4;
independently confirmed value 0.90595). -/
theorem t2_le (a b c d : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ b) (hc : 4 ≤ c) (hd : 4 ≤ d)
    (Na Nb : List ℕ) (la : Na.length = a - 1) (lb : Nb.length = b - 1) :
    t2Value a b c d Na Nb ≤ 0.90595 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  have h1 := t2Grand_le a b ha hb Na la
  have h2 := t2Grand_le b a hb ha Nb lb
  have hthree : μ⁻¹ ^ 4 / (ψ 2 * ψ 2 * ψ 3 * ψ 3) * (r a * r b * r c * r d) * cb [a, b, c, d] =
      θ₀ ^ 4 / (θ ^ 2 * μ ^ 4) := by
    rw [r_of_gt (by omega : 3 < a), r_of_gt (by omega : 3 < b), r_of_gt (by omega : 3 < c),
      r_of_gt (by omega : 3 < d), cb_of_gt _ (by simp; omega), ψ_two, ψ_three]
    field_simp; ring
  unfold t2Value
  rw [hthree, div_le_iff₀ hcs]
  calc min (μ⁻¹ ^ 2 / (ψ 2 * ψ 2) * (r 3 * r 3) * cb [3, 3]) (t2Grand a b Na + t2Grand b a Nb) +
        θ₀ ^ 4 / (θ ^ 2 * μ ^ 4)
      ≤ (θ₀ ^ 5 * cStar / (θ * μ ^ 4) + θ₀ ^ 5 * cStar / (θ * μ ^ 4)) +
          θ₀ ^ 4 / (θ ^ 2 * μ ^ 4) := by
        gcongr
        exact (min_le_right _ _).trans (add_le_add h1 h2)
    _ = cStar * (2 * θ₀ ^ 5 / (θ * μ ^ 4) + 3 * θ ^ 2 * θ₀ ^ 4 / μ ^ 6) := by
        rw [cStar]; field_simp; ring
    _ ≤ cStar * 0.90595 := mul_le_mul_of_nonneg_left t2_closed hcs.le
    _ = 0.90595 * cStar := by ring

/-! #### T1: thread `p₀ - x - q` (`L = 1`), at least three of the four other neighbours high -/

/-- T1 grandchild: in the child `H - x - p₀`, the end `q` has degree 2 and is expanded at its
neighbour `z` (degree `dz`, other neighbours `Nz`); `p₀`'s other neighbours (degrees `a`, `b`)
lose `p₀`, and `q`'s other neighbour (degree `dy`) loses `q`. -/
noncomputable def t1Grand (a b dy dz : ℕ) (Nz : List ℕ) : ℝ :=
  μ⁻¹ ^ 4 / (ψ 2 * ψ 3 * ψ 3 * ψ dz) * (r a * r b * r dy) * (Nz.map r).prod * cb ([a, b, dy] ++ Nz)

/-- The child `H - x - p₀` bounded by its class bound `c*` (`q` drops to degree 2). -/
noncomputable def t1One (a b : ℕ) : ℝ := μ⁻¹ ^ 2 / (ψ 2 * ψ 3) * (r 3 * r a * r b) * cb [3, a, b]

/-- The child `H - x - p₀`, capped: `min(class bound, inner expansion at q)`. -/
noncomputable def t1Child (a b c d : ℕ) (Nc Nd : List ℕ) : ℝ :=
  min (t1One a b) (t1Grand a b d c Nc + t1Grand a b c d Nd)

/-- The T1 certificate: `(child H - x - p₀ + child H - x - q) / c*`. -/
noncomputable def t1Value (a b c d : ℕ) (Na Nb Nc Nd : List ℕ) : ℝ :=
  (t1Child a b c d Nc Nd + t1Child c d a b Na Nb) / cStar

/-- The type-level bound of a T1 grandchild. -/
noncomputable def t1G (a b dy dz : ℕ) : ℝ := μ⁻¹ ^ 4 / θ * gT dz * (r a * r b * r dy) * cb [a, b, dy]

theorem t1Grand_le (a b dy dz : ℕ) (hdz : 2 ≤ dz) (Nz : List ℕ) (hl : Nz.length = dz - 1) :
    t1Grand a b dy dz Nz ≤ t1G a b dy dz := by
  have hμ := μ_pos; have hθ := θ_pos; have hψ := ψ_pos dz
  have hra := r_pos a; have hrb := r_pos b; have hry := r_pos dy; have hcb := cb_pos [a, b, dy]
  have key := prod_r_mul_cb_le [a, b, dy] Nz
  rw [hl] at key
  have hq : 0 ≤ μ⁻¹ ^ 4 / (ψ 2 * ψ 3 * ψ 3 * ψ dz) * (r a * r b * r dy) := by
    rw [ψ_two, ψ_three]; positivity
  calc t1Grand a b dy dz Nz
      = μ⁻¹ ^ 4 / (ψ 2 * ψ 3 * ψ 3 * ψ dz) * (r a * r b * r dy) *
          ((Nz.map r).prod * cb ([a, b, dy] ++ Nz)) := by unfold t1Grand; ring
    _ ≤ μ⁻¹ ^ 4 / (ψ 2 * ψ 3 * ψ 3 * ψ dz) * (r a * r b * r dy) *
          (θ₀ ^ (dz - 1) * cb [a, b, dy]) := mul_le_mul_of_nonneg_left key hq
    _ = μ⁻¹ ^ 4 / θ * (θ₀ ^ (dz - 1) / ψ dz) * (r a * r b * r dy) * cb [a, b, dy] := by
        rw [ψ_two, ψ_three]; field_simp; ring
    _ ≤ t1G a b dy dz := by
        unfold t1G
        gcongr
        exact θ₀_pow_div_ψ_le_gT hdz

/-- The all-high T1 closed form `12 θ³ θ₀⁷ μ⁻⁶` (value 0.95985626). -/
theorem t1_closed_allHigh : 12 * θ ^ 3 * θ₀ ^ 7 / μ ^ 6 ≤ 0.95986 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (42 : ℕ) ≠ 0),
    show (12 * θ ^ 3 * θ₀ ^ 7 / μ ^ 6) ^ 42 = 12 ^ 42 * θ ^ 126 * (θ₀ ^ 42) ^ 7 / (μ ^ 42) ^ 6 by
      ring, θ₀_pow_42, μ_pow_42, θ]
  norm_num

/-- The T1 closed form with one neighbour of degree `≤ 3`: `2 θ₀⁶ μ⁻⁴ + θ₀² μ⁻²`
(value 0.921414). -/
theorem t1_closed_oneLow : 2 * θ₀ ^ 6 / μ ^ 4 + θ₀ ^ 2 / μ ^ 2 ≤ 0.95986 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos
  calc 2 * θ₀ ^ 6 / μ ^ 4 + θ₀ ^ 2 / μ ^ 2
      ≤ 2 * (0.8945098943 : ℝ) ^ 6 / (1.2548346928 : ℝ) ^ 4 +
          (0.8945098943 : ℝ) ^ 2 / (1.2548346928 : ℝ) ^ 2 := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.95986 := by norm_num

theorem t1_case_allHigh {a b c d : ℕ} (h₁ : ¬ a ≤ 3) (h₂ : ¬ b ≤ 3) (h₃ : ¬ c ≤ 3)
    (h₄ : ¬ d ≤ 3) :
    t1G a b d c + t1G a b c d + (t1G c d b a + t1G c d a b) ≤ 0.95986 * cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  calc t1G a b d c + t1G a b c d + (t1G c d b a + t1G c d a b)
      = 12 * θ ^ 3 * θ₀ ^ 7 / μ ^ 6 * cStar := by
        simp [t1G, gT, r, cb, h₁, h₂, h₃, h₄, cStar] <;> field_simp <;> ring
    _ ≤ 0.95986 * cStar := mul_le_mul_of_nonneg_right t1_closed_allHigh hcs.le

theorem t1_case_lowAB {a b c d : ℕ} (hab : (a ≤ 3 ∧ ¬ b ≤ 3) ∨ (¬ a ≤ 3 ∧ b ≤ 3))
    (h₃ : ¬ c ≤ 3) (h₄ : ¬ d ≤ 3) :
    t1G a b d c + t1G a b c d + t1One c d ≤ 0.95986 * cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  have e : t1G a b d c + t1G a b c d + t1One c d =
      (2 * θ₀ ^ 6 / μ ^ 4 + θ₀ ^ 2 / μ ^ 2) * cStar := by
    rcases hab with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      simp [t1G, t1One, gT, r, cb, h₁, h₂, h₃, h₄, ψ_two, ψ_three] <;> field_simp <;> ring
  rw [e]
  exact mul_le_mul_of_nonneg_right t1_closed_oneLow hcs.le

theorem t1_case_lowCD {a b c d : ℕ} (h₁ : ¬ a ≤ 3) (h₂ : ¬ b ≤ 3)
    (hcd : (c ≤ 3 ∧ ¬ d ≤ 3) ∨ (¬ c ≤ 3 ∧ d ≤ 3)) :
    t1One a b + (t1G c d b a + t1G c d a b) ≤ 0.95986 * cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  have e : t1One a b + (t1G c d b a + t1G c d a b) =
      (2 * θ₀ ^ 6 / μ ^ 4 + θ₀ ^ 2 / μ ^ 2) * cStar := by
    rcases hcd with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;>
      simp [t1G, t1One, gT, r, cb, h₁, h₂, h₃, h₄, ψ_two, ψ_three] <;> field_simp <;> ring
  rw [e]
  exact mul_le_mul_of_nonneg_right t1_closed_oneLow hcs.le

/-- **Table 2, row T1** (two-level certificate for a thread of length 1 whose ends have degree 3,
with at least three of the four other neighbours of degree `≥ 4`): for all such degrees `≥ 2` and
any degrees of the second neighbours, the certified factor is at most `0.95986` (value
0.95985626 at all degrees 4; independently confirmed value 0.95986). -/
theorem t1_le (a b c d : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (hhigh : 3 ≤ isHigh a + isHigh b + isHigh c + isHigh d) (Na Nb Nc Nd : List ℕ)
    (la : Na.length = a - 1) (lb : Nb.length = b - 1) (lc : Nc.length = c - 1)
    (ld : Nd.length = d - 1) : t1Value a b c d Na Nb Nc Nd ≤ 0.95986 := by
  have hB1 : t1Child a b c d Nc Nd ≤ t1G a b d c + t1G a b c d :=
    (min_le_right _ _).trans (add_le_add (t1Grand_le a b d c hc Nc lc) (t1Grand_le a b c d hd Nd ld))
  have hB2 : t1Child c d a b Na Nb ≤ t1G c d b a + t1G c d a b :=
    (min_le_right _ _).trans (add_le_add (t1Grand_le c d b a ha Na la) (t1Grand_le c d a b hb Nb lb))
  have hA1 : t1Child a b c d Nc Nd ≤ t1One a b := min_le_left _ _
  have hA2 : t1Child c d a b Na Nb ≤ t1One c d := min_le_left _ _
  unfold t1Value
  rw [div_le_iff₀ cStar_pos]
  by_cases h₁ : a ≤ 3 <;> by_cases h₂ : b ≤ 3 <;> by_cases h₃ : c ≤ 3 <;> by_cases h₄ : d ≤ 3 <;>
    simp only [isHigh, h₁, h₂, h₃, h₄, ↓reduceIte] at hhigh <;>
    first
    | omega
    | exact (add_le_add hB1 hB2).trans (t1_case_allHigh h₁ h₂ h₃ h₄)
    | exact (add_le_add hB1 hA2).trans (t1_case_lowAB (by tauto) h₃ h₄)
    | exact (add_le_add hA1 hB2).trans (t1_case_lowCD h₁ h₂ (by tauto))

end TwoLevel

/-! ### Parallel threads (rule P6), the critical row (`runs/audit_independent/myp6.py`) -/

section ParallelThreads

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- Rule P6 with `k = 2` threads `p₀ - s₁ - s₂ - q` and `p₀ - t₁ - t₂ - q` (two interior vertices
each) between ends of degree 3, whose third neighbours `u`, `w` have degrees `du`, `dw` and other
neighbours `Nu`, `Nw`. By (I5), `pm(H) = pm(X₀) + 2 pm(X₁)` with `X₀ = H - interiors` and
`X₁ = X₀ - p₀ - q`. In `X₀` both ends are leaves, so `pm(X₀) = pm(X₀ - p₀ - u - q - w)` (the
two-level step); the clean-room script caps it by the class bound of `X₀`. -/
noncomputable def p6Value (du dw : ℕ) (Nu Nw : List ℕ) : ℝ :=
  (min (μ⁻¹ ^ 4 / ψ 2 ^ 4 * (ψ 1 / ψ 3) ^ 2 * cStar)
      (μ⁻¹ ^ 8 / (ψ 2 ^ 4 * ψ 3 ^ 2 * ψ du * ψ dw) * ((Nu ++ Nw).map r).prod * cb (Nu ++ Nw)) +
    2 * (μ⁻¹ ^ 6 / (ψ 2 ^ 4 * ψ 3 ^ 2) * (r du * r dw) * cb [du, dw])) / cStar

theorem p6_inner_le (du dw : ℕ) (hu : 2 ≤ du) (hw : 2 ≤ dw) (Nu Nw : List ℕ)
    (lu : Nu.length = du - 1) (lw : Nw.length = dw - 1) :
    μ⁻¹ ^ 8 / (ψ 2 ^ 4 * ψ 3 ^ 2 * ψ du * ψ dw) * ((Nu ++ Nw).map r).prod * cb (Nu ++ Nw) ≤
      μ⁻¹ ^ 8 / θ ^ 4 * gT du * gT dw := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have hψu := ψ_pos du; have hψw := ψ_pos dw
  have key := prod_r_mul_cb_le [] (Nu ++ Nw)
  rw [List.nil_append, cb_nil, mul_one, List.length_append, lu, lw] at key
  have gu := θ₀_pow_div_ψ_le_gT hu
  have gw := θ₀_pow_div_ψ_le_gT hw
  have hq : 0 ≤ μ⁻¹ ^ 8 / (ψ 2 ^ 4 * ψ 3 ^ 2 * ψ du * ψ dw) := by
    rw [ψ_two, ψ_three]; positivity
  calc μ⁻¹ ^ 8 / (ψ 2 ^ 4 * ψ 3 ^ 2 * ψ du * ψ dw) * ((Nu ++ Nw).map r).prod * cb (Nu ++ Nw)
      ≤ μ⁻¹ ^ 8 / (ψ 2 ^ 4 * ψ 3 ^ 2 * ψ du * ψ dw) * θ₀ ^ (du - 1 + (dw - 1)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left key hq
    _ = μ⁻¹ ^ 8 / θ ^ 4 * (θ₀ ^ (du - 1) / ψ du) * (θ₀ ^ (dw - 1) / ψ dw) := by
        rw [ψ_two, ψ_three, pow_add]; field_simp; ring
    _ ≤ μ⁻¹ ^ 8 / θ ^ 4 * gT du * gT dw :=
        mul_le_mul (mul_le_mul_of_nonneg_left gu (by positivity)) gw
          (div_nonneg (by positivity) hψw.le) (mul_nonneg (by positivity) (gT_nonneg du))

/-- P6 closed form, both third neighbours of degree `≤ 3`: `3 θ₀²/(θ² μ¹⁰) + 2/(θ² μ⁶)`
(value 0.9817532, the worst case). -/
theorem p6_closed_LL : 3 * θ₀ ^ 2 / (θ ^ 2 * μ ^ 10) + 2 / (θ ^ 2 * μ ^ 6) ≤ 0.98176 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc 3 * θ₀ ^ 2 / (θ ^ 2 * μ ^ 10) + 2 / (θ ^ 2 * μ ^ 6)
      ≤ 3 * (0.8945098943 : ℝ) ^ 2 / (θ ^ 2 * (1.2548346928 : ℝ) ^ 10) +
          2 / (θ ^ 2 * (1.2548346928 : ℝ) ^ 6) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.98176 := by norm_num [θ]

/-- P6 closed form, one third neighbour of degree `≤ 3`: `3 θ₀⁵/(θ μ¹⁰) + 2 θ₀/(θ³ μ⁶)`
(value 0.874137). -/
theorem p6_closed_LH : 3 * θ₀ ^ 5 / (θ * μ ^ 10) + 2 * θ₀ / (θ ^ 3 * μ ^ 6) ≤ 0.98176 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc 3 * θ₀ ^ 5 / (θ * μ ^ 10) + 2 * θ₀ / (θ ^ 3 * μ ^ 6)
      ≤ 3 * (0.8945098943 : ℝ) ^ 5 / (θ * (1.2548346928 : ℝ) ^ 10) +
          2 * (0.8945098943 : ℝ) / (θ ^ 3 * (1.2548346928 : ℝ) ^ 6) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.98176 := by norm_num [θ]

/-- P6 closed form, both third neighbours of degree `≥ 4`: `3 θ₀⁸/μ¹⁰ + 6 θ₀²/μ⁸`
(value 0.908004, as printed by `runs/cert_p6.py`). -/
theorem p6_closed_HH : 3 * θ₀ ^ 8 / μ ^ 10 + 6 * θ₀ ^ 2 / μ ^ 8 ≤ 0.98176 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos
  calc 3 * θ₀ ^ 8 / μ ^ 10 + 6 * θ₀ ^ 2 / μ ^ 8
      ≤ 3 * (0.8945098943 : ℝ) ^ 8 / (1.2548346928 : ℝ) ^ 10 +
          6 * (0.8945098943 : ℝ) ^ 2 / (1.2548346928 : ℝ) ^ 8 := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.98176 := by norm_num

/-- **Table 2, row "parallel threads"** (P6), its critical configuration: `k = 2` threads with two
interior vertices each between ends of degree 3, any degrees `≥ 2` of the two third neighbours
and of their other neighbours. The factor is at most `0.98176 ≤ 0.98464` (worst value
0.9817532, at third neighbours of degree 2; the clean-room enumeration over all P6
configurations has the same maximum). Table 2's `0.98464` covers the exact value `0.98463125` of
`θ(1,5,5)` and `θ(3,3,5)` (P6 with adjacent ends; `ABWExceptional.theta155_hRatio_le`). -/
theorem p6_two_two (du dw : ℕ) (hu : 2 ≤ du) (hw : 2 ≤ dw) (Nu Nw : List ℕ)
    (lu : Nu.length = du - 1) (lw : Nw.length = dw - 1) : p6Value du dw Nu Nw ≤ 0.98176 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  unfold p6Value
  rw [div_le_iff₀ hcs]
  refine (add_le_add_right ((min_le_right _ _).trans (p6_inner_le du dw hu hw Nu Nw lu lw)) _).trans ?_
  by_cases h₁ : du ≤ 3 <;> by_cases h₂ : dw ≤ 3
  · calc μ⁻¹ ^ 8 / θ ^ 4 * gT du * gT dw +
          2 * (μ⁻¹ ^ 6 / (ψ 2 ^ 4 * ψ 3 ^ 2) * (r du * r dw) * cb [du, dw])
        = (3 * θ₀ ^ 2 / (θ ^ 2 * μ ^ 10) + 2 / (θ ^ 2 * μ ^ 6)) * cStar := by
          simp [gT, r, cb, h₁, h₂, ψ_two, ψ_three, cStar] <;> field_simp <;> ring
      _ ≤ 0.98176 * cStar := mul_le_mul_of_nonneg_right p6_closed_LL hcs.le
  · calc μ⁻¹ ^ 8 / θ ^ 4 * gT du * gT dw +
          2 * (μ⁻¹ ^ 6 / (ψ 2 ^ 4 * ψ 3 ^ 2) * (r du * r dw) * cb [du, dw])
        = (3 * θ₀ ^ 5 / (θ * μ ^ 10) + 2 * θ₀ / (θ ^ 3 * μ ^ 6)) * cStar := by
          simp [gT, r, cb, h₁, h₂, ψ_two, ψ_three, cStar] <;> field_simp <;> ring
      _ ≤ 0.98176 * cStar := mul_le_mul_of_nonneg_right p6_closed_LH hcs.le
  · calc μ⁻¹ ^ 8 / θ ^ 4 * gT du * gT dw +
          2 * (μ⁻¹ ^ 6 / (ψ 2 ^ 4 * ψ 3 ^ 2) * (r du * r dw) * cb [du, dw])
        = (3 * θ₀ ^ 5 / (θ * μ ^ 10) + 2 * θ₀ / (θ ^ 3 * μ ^ 6)) * cStar := by
          simp [gT, r, cb, h₁, h₂, ψ_two, ψ_three, cStar] <;> field_simp <;> ring
      _ ≤ 0.98176 * cStar := mul_le_mul_of_nonneg_right p6_closed_LH hcs.le
  · calc μ⁻¹ ^ 8 / θ ^ 4 * gT du * gT dw +
          2 * (μ⁻¹ ^ 6 / (ψ 2 ^ 4 * ψ 3 ^ 2) * (r du * r dw) * cb [du, dw])
        = (3 * θ₀ ^ 8 / μ ^ 10 + 6 * θ₀ ^ 2 / μ ^ 8) * cStar := by
          simp [gT, r, cb, h₁, h₂, ψ_two, ψ_three, cStar] <;> field_simp <;> ring
      _ ≤ 0.98176 * cStar := mul_le_mul_of_nonneg_right p6_closed_HH hcs.le

end ParallelThreads

/-! ### Threads of any length (rule P7) and loops (rule P5)

Factor formulas of `runs/cert1.py` (threads) and `runs/cert3.py` (loops). A thread has
`L = 2l+1` or `L = 2l` interior vertices of degree 2 and ends `p₀`, `q` of degrees `a`, `b ≥ 3`
with other neighbours `N₀`, `Nq`; for even `L ≥ 4` the ends may be adjacent, in which case `N₀`,
`Nq` exclude `q`, `p₀`. -/

section Threads

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

theorem tc_odd0_LH : 3 * θ ^ 3 * θ₀ ^ 3 / μ ^ 4 + θ₀ ^ 4 / μ ^ 2 ≤ 0.99678 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc 3 * θ ^ 3 * θ₀ ^ 3 / μ ^ 4 + θ₀ ^ 4 / μ ^ 2
      ≤ 3 * θ ^ 3 * (0.8945098943 : ℝ) ^ 3 / (1.2548346928 : ℝ) ^ 4 + (0.8945098943 : ℝ) ^ 4 / (1.2548346928 : ℝ) ^ 2 := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.99678 := by norm_num [θ]

theorem tc_odd0_HH : 6 * θ ^ 3 * θ₀ ^ 5 / μ ^ 4 ≤ 0.99678 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc 6 * θ ^ 3 * θ₀ ^ 5 / μ ^ 4
      ≤ 6 * θ ^ 3 * (0.8945098943 : ℝ) ^ 5 / (1.2548346928 : ℝ) ^ 4 := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.99678 := by norm_num [θ]

theorem tc_ev1_LH : θ₀ / (θ * μ ^ 2) + 3 * θ ^ 2 * θ₀ ^ 6 / μ ^ 6 ≤ 0.99678 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc θ₀ / (θ * μ ^ 2) + 3 * θ ^ 2 * θ₀ ^ 6 / μ ^ 6
      ≤ (0.8945098943 : ℝ) / (θ * (1.2548346928 : ℝ) ^ 2) + 3 * θ ^ 2 * (0.8945098943 : ℝ) ^ 6 / (1.2548346928 : ℝ) ^ 6 := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.99678 := by norm_num [θ]

theorem tc_ev1_HH : 3 * θ ^ 2 * θ₀ ^ 2 / μ ^ 4 + 3 * θ ^ 2 * θ₀ ^ 8 / μ ^ 6 ≤ 0.99678 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc 3 * θ ^ 2 * θ₀ ^ 2 / μ ^ 4 + 3 * θ ^ 2 * θ₀ ^ 8 / μ ^ 6
      ≤ 3 * θ ^ 2 * (0.8945098943 : ℝ) ^ 2 / (1.2548346928 : ℝ) ^ 4 + 3 * θ ^ 2 * (0.8945098943 : ℝ) ^ 8 / (1.2548346928 : ℝ) ^ 6 := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.99678 := by norm_num [θ]

theorem tc_ev2adj_LH : θ₀ / (θ ^ 3 * μ ^ 4) + 3 * θ₀ ^ 4 / μ ^ 8 ≤ 0.91131 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc θ₀ / (θ ^ 3 * μ ^ 4) + 3 * θ₀ ^ 4 / μ ^ 8
      ≤ (0.8945098943 : ℝ) / (θ ^ 3 * (1.2548346928 : ℝ) ^ 4) + 3 * (0.8945098943 : ℝ) ^ 4 / (1.2548346928 : ℝ) ^ 8 := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.91131 := by norm_num [θ]

theorem tc_ev2adj_HH : 3 * θ₀ ^ 2 / μ ^ 6 + 3 * θ₀ ^ 6 / μ ^ 8 ≤ 0.91131 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc 3 * θ₀ ^ 2 / μ ^ 6 + 3 * θ₀ ^ 6 / μ ^ 8
      ≤ 3 * (0.8945098943 : ℝ) ^ 2 / (1.2548346928 : ℝ) ^ 6 + 3 * (0.8945098943 : ℝ) ^ 6 / (1.2548346928 : ℝ) ^ 8 := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.91131 := by norm_num [θ]

theorem tc_ev2adj_LL : 1 / (θ ^ 2 * μ ^ 4) + 3 * θ₀ ^ 2 / μ ^ 8 ≤ 0.91131 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc 1 / (θ ^ 2 * μ ^ 4) + 3 * θ₀ ^ 2 / μ ^ 8
      ≤ 1 / (θ ^ 2 * (1.2548346928 : ℝ) ^ 4) + 3 * (0.8945098943 : ℝ) ^ 2 / (1.2548346928 : ℝ) ^ 8 := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.91131 := by norm_num [θ]

theorem tc_odd1_LL : 2 * θ₀ ^ 2 / (θ ^ 2 * μ ^ 4) ≤ 0.91131 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc 2 * θ₀ ^ 2 / (θ ^ 2 * μ ^ 4)
      ≤ 2 * (0.8945098943 : ℝ) ^ 2 / (θ ^ 2 * (1.2548346928 : ℝ) ^ 4) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.91131 := by norm_num [θ]

theorem tc_odd1_LH : 3 * θ * θ₀ ^ 3 / μ ^ 6 + θ₀ ^ 4 / (θ ^ 2 * μ ^ 4) ≤ 0.91131 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc 3 * θ * θ₀ ^ 3 / μ ^ 6 + θ₀ ^ 4 / (θ ^ 2 * μ ^ 4)
      ≤ 3 * θ * (0.8945098943 : ℝ) ^ 3 / (1.2548346928 : ℝ) ^ 6 + (0.8945098943 : ℝ) ^ 4 / (θ ^ 2 * (1.2548346928 : ℝ) ^ 4) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.91131 := by norm_num [θ]

theorem tc_odd1_HH : 6 * θ * θ₀ ^ 5 / μ ^ 6 ≤ 0.91131 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc 6 * θ * θ₀ ^ 5 / μ ^ 6
      ≤ 6 * θ * (0.8945098943 : ℝ) ^ 5 / (1.2548346928 : ℝ) ^ 6 := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.91131 := by norm_num [θ]

theorem tc_ev2_LL : 1 / (θ ^ 2 * μ ^ 4) + 3 * θ₀ ^ 4 / μ ^ 8 ≤ 0.91131 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc 1 / (θ ^ 2 * μ ^ 4) + 3 * θ₀ ^ 4 / μ ^ 8
      ≤ 1 / (θ ^ 2 * (1.2548346928 : ℝ) ^ 4) + 3 * (0.8945098943 : ℝ) ^ 4 / (1.2548346928 : ℝ) ^ 8 := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.91131 := by norm_num [θ]

theorem tc_ev2_LH : θ₀ / (θ ^ 3 * μ ^ 4) + 3 * θ₀ ^ 6 / μ ^ 8 ≤ 0.91131 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc θ₀ / (θ ^ 3 * μ ^ 4) + 3 * θ₀ ^ 6 / μ ^ 8
      ≤ (0.8945098943 : ℝ) / (θ ^ 3 * (1.2548346928 : ℝ) ^ 4) + 3 * (0.8945098943 : ℝ) ^ 6 / (1.2548346928 : ℝ) ^ 8 := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.91131 := by norm_num [θ]

theorem tc_ev2_HH : 3 * θ₀ ^ 2 / μ ^ 6 + 3 * θ₀ ^ 8 / μ ^ 8 ≤ 0.91131 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc 3 * θ₀ ^ 2 / μ ^ 6 + 3 * θ₀ ^ 8 / μ ^ 8
      ≤ 3 * (0.8945098943 : ℝ) ^ 2 / (1.2548346928 : ℝ) ^ 6 + 3 * (0.8945098943 : ℝ) ^ 8 / (1.2548346928 : ℝ) ^ 8 := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.91131 := by norm_num [θ]

theorem loop_a4 : 6 * θ₀ ^ 3 / (θ * μ ^ 8) ≤ 0.794 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc 6 * θ₀ ^ 3 / (θ * μ ^ 8)
      ≤ 6 * (0.8945098943 : ℝ) ^ 3 / (θ * (1.2548346928 : ℝ) ^ 8) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.794 := by norm_num [θ]

theorem loop_a5 : 6 * θ₀ ^ 5 * hE / (θ * μ ^ 8) ≤ 0.794 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc 6 * θ₀ ^ 5 * hE / (θ * μ ^ 8)
      ≤ 6 * (0.8945098943 : ℝ) ^ 5 * hE / (θ * (1.2548346928 : ℝ) ^ 8) := by
        have : (0 : ℝ) ≤ hE := by norm_num [hE]
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.794 := by norm_num [θ, hE]

/-- `q = μ⁻² θ⁻² < 1`: two more interior vertices multiply a thread factor by `q`. -/
theorem q_lt_one : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 < 1 := by
  have hμ := μ_pos; have hθ := θ_pos
  have h2 : 1 < μ ^ 2 * θ ^ 2 := by
    calc (1 : ℝ) < 1.2548346928 ^ 2 * θ ^ 2 := by norm_num [θ]
      _ ≤ μ ^ 2 * θ ^ 2 := by gcongr; exact μ_ge
  rw [inv_pow, inv_pow, ← mul_inv]
  exact inv_lt_one_of_one_lt₀ h2

theorem q_pow_le {l l₀ : ℕ} (h : l₀ ≤ l) : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ l ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ l₀ := by
  have hμ := μ_pos; have hθ := θ_pos
  exact pow_le_pow_of_le_one (by positivity) q_lt_one.le h

/-- `θ₀^(x-1)/ψ(x)` for an end of degree `x ≥ 3` (all other neighbours high), by type. -/
noncomputable def gE (x : ℕ) : ℝ := if x ≤ 3 then θ₀ ^ 2 else θ₀ ^ 4

/-- The same with one neighbour fewer (adjacent ends): `θ₀^(x-2)/ψ(x)`, by type. -/
noncomputable def gA (x : ℕ) : ℝ := if x ≤ 3 then θ₀ else θ₀ ^ 3

theorem le_gE {x : ℕ} (hx : 3 ≤ x) : θ₀ ^ (x - 1) / ψ x ≤ gE x := by
  rw [θ₀_pow_div_ψ hx]; unfold gE; split_ifs with h
  · rw [show 2 * x - 4 = 2 by omega]
  · exact pow_le_pow_of_le_one θ₀_pos.le θ₀_le_one (by omega)

theorem le_gA {x : ℕ} (hx : 3 ≤ x) : θ₀ ^ (x - 2) / ψ x ≤ gA x := by
  have hθ₀ := θ₀_pos
  have e : θ₀ ^ (x - 2) / ψ x = θ₀ ^ (2 * x - 5) := by
    rcases Nat.lt_or_ge x 4 with h | h
    · obtain rfl : x = 3 := by omega
      simp [ψ]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      simp only [ψ, show ¬ (4 + k ≤ 3) by omega, if_false, div_inv_eq_mul, ← pow_add]
      congr 1; omega
  rw [e]; unfold gA; split_ifs with h
  · rw [show 2 * x - 5 = 1 by omega, pow_one]
  · exact pow_le_pow_of_le_one hθ₀.le θ₀_le_one (by omega)

/-- One-level factor (rule P7) of a thread with `L = 2l+1` interior vertices: the children
`H - P - p₀` and `H - P - q`, relative to the parent's bound `c*` (generalizes
`threadOneFactor`, the case `l = 0`). -/
noncomputable def threadOddFactor (l a b : ℕ) (N₀ Nq : List ℕ) : ℝ :=
  (μ⁻¹ ^ (2 * l + 2) * θ⁻¹ ^ (2 * l + 1) / ψ a * r b * (N₀.map r).prod * cb (b :: N₀) +
    μ⁻¹ ^ (2 * l + 2) * θ⁻¹ ^ (2 * l + 1) / ψ b * r a * (Nq.map r).prod * cb (a :: Nq)) / cStar

/-- One-level factor (rule P7) of a thread with `L = 2l` interior vertices: the children
`H - P` and `H - P - p₀ - q`. -/
noncomputable def threadEvenFactor (l a b : ℕ) (N₀ Nq : List ℕ) : ℝ :=
  (μ⁻¹ ^ (2 * l) * θ⁻¹ ^ (2 * l) * (r a * r b) * cb [a, b] +
    μ⁻¹ ^ (2 * l + 2) * θ⁻¹ ^ (2 * l) / (ψ a * ψ b) * ((N₀ ++ Nq).map r).prod *
      cb (N₀ ++ Nq)) / cStar

theorem threadOdd_term_le (l x y : ℕ) (hx : 3 ≤ x) (N : List ℕ) (hN : N.length = x - 1) :
    μ⁻¹ ^ (2 * l + 2) * θ⁻¹ ^ (2 * l + 1) / ψ x * r y * (N.map r).prod * cb (y :: N) ≤
      μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ l * (gE x * r y * cb [y]) := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hψ := ψ_pos x
  have hry := r_pos y; have hcb := cb_pos [y]
  have key := prod_r_mul_cb_le [y] N
  rw [hN] at key
  have hg := le_gE hx
  have hK : 0 ≤ μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ l := by positivity
  calc μ⁻¹ ^ (2 * l + 2) * θ⁻¹ ^ (2 * l + 1) / ψ x * r y * (N.map r).prod * cb (y :: N)
      = (μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ l) * (r y / ψ x) *
          ((N.map r).prod * cb ([y] ++ N)) := by
        rw [List.singleton_append]; ring
    _ ≤ (μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ l) * (r y / ψ x) * (θ₀ ^ (x - 1) * cb [y]) :=
        mul_le_mul_of_nonneg_left key (mul_nonneg hK (div_nonneg hry.le hψ.le))
    _ = (μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ l) * (θ₀ ^ (x - 1) / ψ x) * (r y * cb [y]) := by
        ring
    _ ≤ (μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ l) * gE x * (r y * cb [y]) := by
        gcongr
    _ = μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ l * (gE x * r y * cb [y]) := by ring

theorem threadOddFactor_le (l a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (N₀ Nq : List ℕ)
    (h₀ : N₀.length = a - 1) (hq : Nq.length = b - 1) :
    threadOddFactor l a b N₀ Nq ≤
      μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ l * (gE a * r b * cb [b] + gE b * r a * cb [a]) /
        cStar := by
  unfold threadOddFactor
  rw [mul_add]
  exact div_le_div_of_nonneg_right (add_le_add (threadOdd_term_le l a b ha N₀ h₀)
    (threadOdd_term_le l b a hb Nq hq)) cStar_pos.le

theorem threadEvenFactor_le (l a b : ℕ) (N₀ Nq : List ℕ) :
    threadEvenFactor l a b N₀ Nq ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ l *
      (r a * r b * cb [a, b] + μ⁻¹ ^ 2 * (θ₀ ^ N₀.length / ψ a) * (θ₀ ^ Nq.length / ψ b)) /
        cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hψa := ψ_pos a
  have hψb := ψ_pos b
  have key := prod_r_mul_cb_le [] (N₀ ++ Nq)
  rw [List.nil_append, cb_nil, mul_one, List.length_append, pow_add] at key
  unfold threadEvenFactor
  apply div_le_div_of_nonneg_right _ cStar_pos.le
  have hq : 0 ≤ μ⁻¹ ^ (2 * l + 2) * θ⁻¹ ^ (2 * l) / (ψ a * ψ b) := by positivity
  calc μ⁻¹ ^ (2 * l) * θ⁻¹ ^ (2 * l) * (r a * r b) * cb [a, b] +
        μ⁻¹ ^ (2 * l + 2) * θ⁻¹ ^ (2 * l) / (ψ a * ψ b) * ((N₀ ++ Nq).map r).prod * cb (N₀ ++ Nq)
      = μ⁻¹ ^ (2 * l) * θ⁻¹ ^ (2 * l) * (r a * r b) * cb [a, b] +
          μ⁻¹ ^ (2 * l + 2) * θ⁻¹ ^ (2 * l) / (ψ a * ψ b) *
            (((N₀ ++ Nq).map r).prod * cb (N₀ ++ Nq)) := by ring
    _ ≤ μ⁻¹ ^ (2 * l) * θ⁻¹ ^ (2 * l) * (r a * r b) * cb [a, b] +
          μ⁻¹ ^ (2 * l + 2) * θ⁻¹ ^ (2 * l) / (ψ a * ψ b) *
            (θ₀ ^ N₀.length * θ₀ ^ Nq.length) := by
        gcongr
    _ = (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ l * (r a * r b * cb [a, b] +
          μ⁻¹ ^ 2 * (θ₀ ^ N₀.length / ψ a) * (θ₀ ^ Nq.length / ψ b)) := by
        field_simp; ring

/-- **Table 2, "threads with an end of degree ≥ 4", odd lengths** (`L = 2l+1`, any `l`, any end
degrees `a, b ≥ 3` with one of them `≥ 4`, any neighbour degrees): factor `≤ 0.99678`
(worst `L = 1`, ends `(3, 4)`: 0.9967722). -/
theorem thread_odd_highEnd (l a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (hh : 4 ≤ a ∨ 4 ≤ b)
    (N₀ Nq : List ℕ) (h₀ : N₀.length = a - 1) (hq : Nq.length = b - 1) :
    threadOddFactor l a b N₀ Nq ≤ 0.99678 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  refine (threadOddFactor_le l a b ha hb N₀ Nq h₀ hq).trans ?_
  have hql : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ l ≤ 1 := by simpa using q_pow_le (l₀ := 0) (Nat.zero_le l)
  have hV : 0 ≤ gE a * r b * cb [b] + gE b * r a * cb [a] := by
    have := r_pos a; have := r_pos b; have := cb_pos [a]; have := cb_pos [b]
    have : 0 ≤ gE a := by unfold gE; split_ifs <;> positivity
    have : 0 ≤ gE b := by unfold gE; split_ifs <;> positivity
    positivity
  calc μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ l * (gE a * r b * cb [b] + gE b * r a * cb [a]) /
        cStar
      ≤ μ⁻¹ ^ 2 * θ⁻¹ * 1 * (gE a * r b * cb [b] + gE b * r a * cb [a]) / cStar := by
        gcongr
    _ ≤ 0.99678 := by
      by_cases h₁ : a ≤ 3 <;> by_cases h₂ : b ≤ 3
      · omega
      · calc _ = 3 * θ ^ 3 * θ₀ ^ 3 / μ ^ 4 + θ₀ ^ 4 / μ ^ 2 := by
              simp [gE, r, cb, h₁, h₂, cStar] <;> field_simp <;> ring
          _ ≤ 0.99678 := tc_odd0_LH
      · calc _ = 3 * θ ^ 3 * θ₀ ^ 3 / μ ^ 4 + θ₀ ^ 4 / μ ^ 2 := by
              simp [gE, r, cb, h₁, h₂, cStar] <;> field_simp <;> ring
          _ ≤ 0.99678 := tc_odd0_LH
      · calc _ = 6 * θ ^ 3 * θ₀ ^ 5 / μ ^ 4 := by
              simp [gE, r, cb, h₁, h₂, cStar] <;> field_simp <;> ring
          _ ≤ 0.99678 := tc_odd0_HH

/-- **Table 2, "threads with L ≥ 3", odd lengths** (`L = 2l+1 ≥ 3`, any end degrees `≥ 3`,
any neighbour degrees): factor `≤ 0.91131` (worst odd case: ends `(3,3)`, 0.8334679). -/
theorem thread_odd_long (l a b : ℕ) (hl : 1 ≤ l) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (N₀ Nq : List ℕ) (h₀ : N₀.length = a - 1) (hq : Nq.length = b - 1) :
    threadOddFactor l a b N₀ Nq ≤ 0.91131 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  refine (threadOddFactor_le l a b ha hb N₀ Nq h₀ hq).trans ?_
  have hql : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ l ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 1 := q_pow_le hl
  have hV : 0 ≤ gE a * r b * cb [b] + gE b * r a * cb [a] := by
    have := r_pos a; have := r_pos b; have := cb_pos [a]; have := cb_pos [b]
    have : 0 ≤ gE a := by unfold gE; split_ifs <;> positivity
    have : 0 ≤ gE b := by unfold gE; split_ifs <;> positivity
    positivity
  calc μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ l * (gE a * r b * cb [b] + gE b * r a * cb [a]) /
        cStar
      ≤ μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 1 * (gE a * r b * cb [b] + gE b * r a * cb [a]) /
          cStar :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hql (by positivity)) hV) hcs.le
    _ ≤ 0.91131 := by
      by_cases h₁ : a ≤ 3 <;> by_cases h₂ : b ≤ 3
      · calc _ = 2 * θ₀ ^ 2 / (θ ^ 2 * μ ^ 4) := by
              simp [gE, r, cb, h₁, h₂, cStar] <;> field_simp <;> ring
          _ ≤ 0.91131 := tc_odd1_LL
      · calc _ = 3 * θ * θ₀ ^ 3 / μ ^ 6 + θ₀ ^ 4 / (θ ^ 2 * μ ^ 4) := by
              simp [gE, r, cb, h₁, h₂, cStar] <;> field_simp <;> ring
          _ ≤ 0.91131 := tc_odd1_LH
      · calc _ = 3 * θ * θ₀ ^ 3 / μ ^ 6 + θ₀ ^ 4 / (θ ^ 2 * μ ^ 4) := by
              simp [gE, r, cb, h₁, h₂, cStar] <;> field_simp <;> ring
          _ ≤ 0.91131 := tc_odd1_LH
      · calc _ = 6 * θ * θ₀ ^ 5 / μ ^ 6 := by
              simp [gE, r, cb, h₁, h₂, cStar] <;> field_simp <;> ring
          _ ≤ 0.91131 := tc_odd1_HH

/-- **Table 2, "threads with an end of degree ≥ 4", even lengths, non-adjacent ends**
(`L = 2l ≥ 2`): factor `≤ 0.99678` (worst `L = 2`, ends `(4,4)`: 0.9936610). -/
theorem thread_even_highEnd (l a b : ℕ) (hl : 1 ≤ l) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (hh : 4 ≤ a ∨ 4 ≤ b) (N₀ Nq : List ℕ) (h₀ : N₀.length = a - 1) (hq : Nq.length = b - 1) :
    threadEvenFactor l a b N₀ Nq ≤ 0.99678 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  have ga' := le_gE ha; have gb' := le_gE hb
  have hga : 0 ≤ θ₀ ^ (a - 1) / ψ a := div_nonneg (by positivity) (ψ_pos a).le
  have hgb : 0 ≤ θ₀ ^ (b - 1) / ψ b := div_nonneg (by positivity) (ψ_pos b).le
  have := r_pos a; have := r_pos b; have := cb_pos [a, b]
  refine (threadEvenFactor_le l a b N₀ Nq).trans ?_
  rw [h₀, hq]
  calc (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ l * (r a * r b * cb [a, b] +
        μ⁻¹ ^ 2 * (θ₀ ^ (a - 1) / ψ a) * (θ₀ ^ (b - 1) / ψ b)) / cStar
      ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 1 * (r a * r b * cb [a, b] + μ⁻¹ ^ 2 * gE a * gE b) / cStar := by
        have hgA : 0 ≤ gE a := ga'.trans' hga
        have hW : r a * r b * cb [a, b] + μ⁻¹ ^ 2 * (θ₀ ^ (a - 1) / ψ a) * (θ₀ ^ (b - 1) / ψ b) ≤
            r a * r b * cb [a, b] + μ⁻¹ ^ 2 * gE a * gE b :=
          add_le_add_left (mul_le_mul (mul_le_mul_of_nonneg_left ga' (by positivity)) gb' hgb
            (by positivity)) _
        exact div_le_div_of_nonneg_right (mul_le_mul (q_pow_le hl) hW (by positivity)
          (by positivity)) hcs.le
    _ ≤ 0.99678 := by
      by_cases h₁ : a ≤ 3 <;> by_cases h₂ : b ≤ 3
      · omega
      · calc _ = θ₀ / (θ * μ ^ 2) + 3 * θ ^ 2 * θ₀ ^ 6 / μ ^ 6 := by
              simp [gE, r, cb, h₁, h₂, cStar] <;> field_simp <;> ring
          _ ≤ 0.99678 := tc_ev1_LH
      · calc _ = θ₀ / (θ * μ ^ 2) + 3 * θ ^ 2 * θ₀ ^ 6 / μ ^ 6 := by
              simp [gE, r, cb, h₁, h₂, cStar] <;> field_simp <;> ring
          _ ≤ 0.99678 := tc_ev1_LH
      · calc _ = 3 * θ ^ 2 * θ₀ ^ 2 / μ ^ 4 + 3 * θ ^ 2 * θ₀ ^ 8 / μ ^ 6 := by
              simp [gE, r, cb, h₁, h₂, cStar] <;> field_simp <;> ring
          _ ≤ 0.99678 := tc_ev1_HH

/-- **Table 2, threads with adjacent ends** (`L = 2l ≥ 4`, the ends `p₀ ∼ q`, so `N₀`, `Nq` have
`a - 2`, `b - 2` elements), any end degrees `≥ 3`: factor `≤ 0.91131` (worst `L = 4`, ends
`(3,3)`: 0.9113017). This covers both "an end of degree ≥ 4" and "L ≥ 3". -/
theorem thread_even_adj (l a b : ℕ) (hl : 2 ≤ l) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (N₀ Nq : List ℕ) (h₀ : N₀.length = a - 2) (hq : Nq.length = b - 2) :
    threadEvenFactor l a b N₀ Nq ≤ 0.91131 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  have ga' := le_gA ha; have gb' := le_gA hb
  have hga : 0 ≤ θ₀ ^ (a - 2) / ψ a := div_nonneg (by positivity) (ψ_pos a).le
  have hgb : 0 ≤ θ₀ ^ (b - 2) / ψ b := div_nonneg (by positivity) (ψ_pos b).le
  have := r_pos a; have := r_pos b; have := cb_pos [a, b]
  refine (threadEvenFactor_le l a b N₀ Nq).trans ?_
  rw [h₀, hq]
  calc (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ l * (r a * r b * cb [a, b] +
        μ⁻¹ ^ 2 * (θ₀ ^ (a - 2) / ψ a) * (θ₀ ^ (b - 2) / ψ b)) / cStar
      ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (r a * r b * cb [a, b] + μ⁻¹ ^ 2 * gA a * gA b) / cStar := by
        have hgA : 0 ≤ gA a := ga'.trans' hga
        have hW : r a * r b * cb [a, b] + μ⁻¹ ^ 2 * (θ₀ ^ (a - 2) / ψ a) * (θ₀ ^ (b - 2) / ψ b) ≤
            r a * r b * cb [a, b] + μ⁻¹ ^ 2 * gA a * gA b :=
          add_le_add_left (mul_le_mul (mul_le_mul_of_nonneg_left ga' (by positivity)) gb' hgb
            (by positivity)) _
        exact div_le_div_of_nonneg_right (mul_le_mul (q_pow_le hl) hW (by positivity)
          (by positivity)) hcs.le
    _ ≤ 0.91131 := by
      by_cases h₁ : a ≤ 3 <;> by_cases h₂ : b ≤ 3
      · calc _ = 1 / (θ ^ 2 * μ ^ 4) + 3 * θ₀ ^ 2 / μ ^ 8 := by
              simp [gA, r, cb, h₁, h₂, cStar] <;> field_simp <;> ring
          _ ≤ 0.91131 := tc_ev2adj_LL
      · calc _ = θ₀ / (θ ^ 3 * μ ^ 4) + 3 * θ₀ ^ 4 / μ ^ 8 := by
              simp [gA, r, cb, h₁, h₂, cStar] <;> field_simp <;> ring
          _ ≤ 0.91131 := tc_ev2adj_LH
      · calc _ = θ₀ / (θ ^ 3 * μ ^ 4) + 3 * θ₀ ^ 4 / μ ^ 8 := by
              simp [gA, r, cb, h₁, h₂, cStar] <;> field_simp <;> ring
          _ ≤ 0.91131 := tc_ev2adj_LH
      · calc _ = 3 * θ₀ ^ 2 / μ ^ 6 + 3 * θ₀ ^ 6 / μ ^ 8 := by
              simp [gA, r, cb, h₁, h₂, cStar] <;> field_simp <;> ring
          _ ≤ 0.91131 := tc_ev2adj_HH

/-- **Table 2, "threads with L ≥ 3", even lengths, non-adjacent ends** (`L = 2l ≥ 4`), any end
degrees `≥ 3`: factor `≤ 0.91131` (worst ends `(3,3)`: 0.8332633). -/
theorem thread_even_long (l a b : ℕ) (hl : 2 ≤ l) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (N₀ Nq : List ℕ) (h₀ : N₀.length = a - 1) (hq : Nq.length = b - 1) :
    threadEvenFactor l a b N₀ Nq ≤ 0.91131 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  have ga' := le_gE ha; have gb' := le_gE hb
  have hga : 0 ≤ θ₀ ^ (a - 1) / ψ a := div_nonneg (by positivity) (ψ_pos a).le
  have hgb : 0 ≤ θ₀ ^ (b - 1) / ψ b := div_nonneg (by positivity) (ψ_pos b).le
  have := r_pos a; have := r_pos b; have := cb_pos [a, b]
  refine (threadEvenFactor_le l a b N₀ Nq).trans ?_
  rw [h₀, hq]
  calc (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ l * (r a * r b * cb [a, b] +
        μ⁻¹ ^ 2 * (θ₀ ^ (a - 1) / ψ a) * (θ₀ ^ (b - 1) / ψ b)) / cStar
      ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (r a * r b * cb [a, b] + μ⁻¹ ^ 2 * gE a * gE b) / cStar := by
        have hgA : 0 ≤ gE a := ga'.trans' hga
        have hW : r a * r b * cb [a, b] + μ⁻¹ ^ 2 * (θ₀ ^ (a - 1) / ψ a) * (θ₀ ^ (b - 1) / ψ b) ≤
            r a * r b * cb [a, b] + μ⁻¹ ^ 2 * gE a * gE b :=
          add_le_add_left (mul_le_mul (mul_le_mul_of_nonneg_left ga' (by positivity)) gb' hgb
            (by positivity)) _
        exact div_le_div_of_nonneg_right (mul_le_mul (q_pow_le hl) hW (by positivity)
          (by positivity)) hcs.le
    _ ≤ 0.91131 := by
      by_cases h₁ : a ≤ 3 <;> by_cases h₂ : b ≤ 3
      · calc _ = 1 / (θ ^ 2 * μ ^ 4) + 3 * θ₀ ^ 4 / μ ^ 8 := by
              simp [gE, r, cb, h₁, h₂, cStar] <;> field_simp <;> ring
          _ ≤ 0.91131 := tc_ev2_LL
      · calc _ = θ₀ / (θ ^ 3 * μ ^ 4) + 3 * θ₀ ^ 6 / μ ^ 8 := by
              simp [gE, r, cb, h₁, h₂, cStar] <;> field_simp <;> ring
          _ ≤ 0.91131 := tc_ev2_LH
      · calc _ = θ₀ / (θ ^ 3 * μ ^ 4) + 3 * θ₀ ^ 6 / μ ^ 8 := by
              simp [gE, r, cb, h₁, h₂, cStar] <;> field_simp <;> ring
          _ ≤ 0.91131 := tc_ev2_LH
      · calc _ = 3 * θ₀ ^ 2 / μ ^ 6 + 3 * θ₀ ^ 8 / μ ^ 8 := by
              simp [gE, r, cb, h₁, h₂, cStar] <;> field_simp <;> ring
          _ ≤ 0.91131 := tc_ev2_HH

/-- Rule P5 (`runs/cert3.py`): a loop with `2l+1` interior vertices at `p` of degree `a ≥ 4`,
`pm(H) = 2 pm(H - p - loop)` (identity (I4)); the other `a - 2` neighbours of `p` (degrees `N`)
lose an edge. The child is bounded by `cb N`, or by `hE` when `a - 2 ≥ 3` (it may then have an
exceptional component). -/
noncomputable def loopFactor (l a : ℕ) (N : List ℕ) : ℝ :=
  2 * μ⁻¹ ^ (2 * l + 2) * θ⁻¹ ^ (2 * l + 1) / ψ a * (N.map r).prod *
    (if 3 ≤ a - 2 then max (cb N) hE else cb N) / cStar

/-- **Table 2, row "loops"**: for loops with `2l+1 ≥ 5` interior vertices at a vertex of degree
`a ≥ 4`, any neighbour degrees: factor `≤ 0.794` (worst `a = 4`, five interior vertices:
0.7938380). -/
theorem loop_row (l a : ℕ) (hl : 2 ≤ l) (ha : 4 ≤ a) (N : List ℕ) (hN : N.length = a - 2) :
    loopFactor l a N ≤ 0.794 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  have hψ := ψ_pos a
  have hE1 : (1 : ℝ) ≤ hE := by norm_num [hE]
  have hql : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ l ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 := q_pow_le hl
  have hK : μ⁻¹ ^ (2 * l + 2) * θ⁻¹ ^ (2 * l + 1) = μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ l := by
    ring
  have hψa : θ₀ ^ (a - 2) / ψ a = θ₀ ^ (2 * a - 5) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
    simp only [ψ, show ¬ (4 + k ≤ 3) by omega, if_false, div_inv_eq_mul, ← pow_add]
    congr 1; omega
  unfold loopFactor
  rw [div_le_iff₀ hcs]
  by_cases h3 : 3 ≤ a - 2
  · -- `a ≥ 5`: bound `hE`
    rw [if_pos h3, max_eq_right ((cb_le_one' N).trans hE1)]
    have hp := prod_r_le N
    rw [hN] at hp
    calc 2 * μ⁻¹ ^ (2 * l + 2) * θ⁻¹ ^ (2 * l + 1) / ψ a * (N.map r).prod * hE
        ≤ 2 * μ⁻¹ ^ (2 * l + 2) * θ⁻¹ ^ (2 * l + 1) / ψ a * θ₀ ^ (a - 2) * hE := by
          gcongr
      _ = 2 * (μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ l) * (θ₀ ^ (a - 2) / ψ a) * hE := by
          rw [mul_assoc 2 (μ⁻¹ ^ (2 * l + 2)), hK]; ring
      _ ≤ 2 * (μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2) * θ₀ ^ 5 * hE := by
          rw [hψa]
          have hp5 : θ₀ ^ (2 * a - 5) ≤ θ₀ ^ 5 := pow_le_pow_of_le_one hθ₀.le θ₀_le_one (by omega)
          have hE0 : (0 : ℝ) ≤ hE := by linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hql (by positivity)) (by norm_num)) hp5 (by positivity)
            (by positivity)) hE0
      _ = 6 * θ₀ ^ 5 * hE / (θ * μ ^ 8) * cStar := by rw [cStar]; field_simp; ring
      _ ≤ 0.794 * cStar := mul_le_mul_of_nonneg_right loop_a5 hcs.le
  · -- `a = 4`: bound `cb N`
    rw [if_neg h3]
    have key := prod_r_mul_cb_le [] N
    rw [List.nil_append, cb_nil, mul_one, hN] at key
    obtain rfl : a = 4 := by omega
    calc 2 * μ⁻¹ ^ (2 * l + 2) * θ⁻¹ ^ (2 * l + 1) / ψ 4 * (N.map r).prod * cb N
        = 2 * μ⁻¹ ^ (2 * l + 2) * θ⁻¹ ^ (2 * l + 1) / ψ 4 * ((N.map r).prod * cb N) := by ring
      _ ≤ 2 * μ⁻¹ ^ (2 * l + 2) * θ⁻¹ ^ (2 * l + 1) / ψ 4 * θ₀ ^ (4 - 2) := by
          gcongr
      _ = 2 * (μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ l) * θ₀ ^ 3 := by
          rw [mul_assoc 2 (μ⁻¹ ^ (2 * l + 2)), hK, ψ_four, show (4 : ℕ) - 2 = 2 from rfl]
          field_simp; ring
      _ ≤ 2 * (μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2) * θ₀ ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hql (by positivity)) (by norm_num)) (by positivity)
      _ = 6 * θ₀ ^ 3 / (θ * μ ^ 8) * cStar := by rw [cStar]; field_simp; ring
      _ ≤ 0.794 * cStar := mul_le_mul_of_nonneg_right loop_a4 hcs.le

end Threads

/-! ### Bridges (rule P3) -/

/-- **Bridge `st` that is never used** (both sides even), neither side exceptional:
`h(H) = r(d_s) r(d_t) h(S) h(T)`, so the factor relative to `b(H)` is at most
`r(d_s) r(d_t) b(S) b(T) / b(H) ≤ θ₀² ≤ 0.80015`. If `b(H) = c*` (a vertex of degree `≤ 2`), one
side contains it and has bound `c*`. The exceptional-side case is
`ABWExceptional.bridge_C6_le` (worst factor 0.99211, larger than Table 2's `0.91`). -/
theorem bridge_never_used (ds dt : ℕ) (bS bT bH : ℝ) (hS : bS = cStar ∨ bS = 1)
    (hT : bT = cStar ∨ bT = 1) (hH : bH = cStar ∨ bH = 1)
    (hlow : bH = cStar → bS = cStar ∨ bT = cStar) :
    r ds * r dt * bS * bT ≤ 0.80015 * bH := by
  have hθ₀ := θ₀_pos; have hcs := cStar_pos; have hc1 := cStar_lt_one
  have hr : r ds * r dt ≤ θ₀ ^ 2 := by
    have := r_le_θ₀ ds; have := r_le_θ₀ dt; have := r_pos ds; have := r_pos dt
    nlinarith
  have hθ2 : θ₀ ^ 2 ≤ 0.80015 := by
    calc θ₀ ^ 2 ≤ (0.8945098943 : ℝ) ^ 2 := by gcongr; exact θ₀_le
      _ ≤ 0.80015 := by norm_num
  have hr0 : 0 ≤ r ds * r dt := mul_nonneg (r_pos ds).le (r_pos dt).le
  have hbS : 0 ≤ bS ∧ bS ≤ 1 := by
    rcases hS with h | h <;> rw [h] <;> constructor <;> linarith
  have hbT : 0 ≤ bT ∧ bT ≤ 1 := by
    rcases hT with h | h <;> rw [h] <;> constructor <;> linarith
  rcases hH with hH | hH
  · rw [hH]
    rcases hlow hH with h | h
    · rw [h]
      calc r ds * r dt * cStar * bT ≤ θ₀ ^ 2 * cStar * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hr hcs.le) hbT.2 hbT.1 (by positivity)
        _ ≤ 0.80015 * cStar := by nlinarith
    · rw [h]
      calc r ds * r dt * bS * cStar = r ds * r dt * cStar * bS := by ring
        _ ≤ θ₀ ^ 2 * cStar * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hr hcs.le) hbS.2 hbS.1 (by positivity)
        _ ≤ 0.80015 * cStar := by nlinarith
  · rw [hH]
    calc r ds * r dt * bS * bT ≤ θ₀ ^ 2 * 1 * 1 :=
          mul_le_mul (mul_le_mul hr hbS.2 hbS.1 (by positivity)) hbT.2 hbT.1 (by positivity)
      _ ≤ 0.80015 * 1 := by linarith

/-! ### Round 4: the L = 2 row with a low neighbour, and the always-used bridge -/

section Round4

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

theorem cb_of_low (l : List ℕ) (h : ∃ d ∈ l, d ≤ 3) : cb l = cStar := by
  obtain ⟨d, hd, hd3⟩ := h
  have : l.any (fun d => decide (d ≤ 3)) = true := List.any_eq_true.mpr ⟨d, hd, by simpa using hd3⟩
  simp [cb, this]

/-- If some affected vertex has degree `≤ 3`, its factor is `θ`. -/
theorem prod_r_le_of_low : ∀ (l : List ℕ), (∃ d ∈ l, d ≤ 3) →
    (l.map r).prod ≤ θ * θ₀ ^ (l.length - 1)
  | [], h => by simp at h
  | d :: l, h => by
    have hθ := θ_pos; have hθ₀ := θ₀_pos
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_cancel]
    by_cases hd : d ≤ 3
    · rw [r_of_le hd]
      exact mul_le_mul_of_nonneg_left (prod_r_le l) hθ.le
    · have h' : ∃ d ∈ l, d ≤ 3 := by
        obtain ⟨e, he, he3⟩ := h
        rcases List.mem_cons.mp he with rfl | he
        · exact absurd he3 hd
        · exact ⟨e, he, he3⟩
      have ih := prod_r_le_of_low l h'
      have hl : 1 ≤ l.length := by
        obtain ⟨e, he, _⟩ := h'; exact List.length_pos_of_mem he
      rw [r_of_gt (by omega)]
      obtain ⟨k, hk⟩ : ∃ k, l.length = k + 1 := ⟨l.length - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel] at ih
      rw [hk]
      calc θ₀ * (l.map r).prod ≤ θ₀ * (θ * θ₀ ^ k) := mul_le_mul_of_nonneg_left ih hθ₀.le
        _ = θ * θ₀ ^ (k + 1) := by ring

theorem tc_ev1_33low : 1 / μ ^ 2 + θ₀ ^ 3 / (θ * μ ^ 4) ≤ 0.96313 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc 1 / μ ^ 2 + θ₀ ^ 3 / (θ * μ ^ 4)
      ≤ 1 / (1.2548346928 : ℝ) ^ 2 + (0.8945098943 : ℝ) ^ 3 / (θ * (1.2548346928 : ℝ) ^ 4) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.96313 := by norm_num [θ]

/-- **Table 2, thread `L = 2` with ends of degree 3, some outer neighbour of degree `≤ 3`** (the
all-high case is T2): one-level factor `≤ 0.96313` (value 0.9631178). -/
theorem thread_two_33_low (N₀ Nq : List ℕ) (h₀ : N₀.length = 2) (hq : Nq.length = 2)
    (hlow : ∃ d ∈ N₀ ++ Nq, d ≤ 3) : threadEvenFactor 1 3 3 N₀ Nq ≤ 0.96313 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  have hp := prod_r_le_of_low (N₀ ++ Nq) hlow
  rw [List.length_append, h₀, hq] at hp
  have hcb := cb_of_low (N₀ ++ Nq) hlow
  unfold threadEvenFactor
  rw [div_le_iff₀ hcs, hcb, r_of_le (le_refl 3), cb_cons_of_le (le_refl 3), ψ_three]
  have hp0 := prod_r_nonneg (N₀ ++ Nq)
  calc μ⁻¹ ^ (2 * 1) * θ⁻¹ ^ (2 * 1) * (θ * θ) * cStar +
        μ⁻¹ ^ (2 * 1 + 2) * θ⁻¹ ^ (2 * 1) / (1 * 1) * ((N₀ ++ Nq).map r).prod * cStar
      ≤ μ⁻¹ ^ (2 * 1) * θ⁻¹ ^ (2 * 1) * (θ * θ) * cStar +
          μ⁻¹ ^ (2 * 1 + 2) * θ⁻¹ ^ (2 * 1) / (1 * 1) * (θ * θ₀ ^ (2 + 2 - 1)) * cStar := by
        gcongr
    _ = (1 / μ ^ 2 + θ₀ ^ 3 / (θ * μ ^ 4)) * cStar := by field_simp; ring
    _ ≤ 0.96313 * cStar := mul_le_mul_of_nonneg_right tc_ev1_33low hcs.le

/-- Rule P3, a bridge `st` that is **always used** (the sides are unbalanced): by (I6),
`pm(H) = pm(S - s) · pm(T - t)`. Deleting the adjacent pair `s, t` changes `Ψ` by
`μ⁻² ψ(d_s)⁻¹ ψ(d_t)⁻¹ ∏_{N_s} r ∏_{N_t} r`; the children `S - s`, `T - t` are bounded by
`B_S`, `B_T` (products over their components of `h ≤ hE` or `b ≤ 1`). Relative to `c*`. -/
noncomputable def bridgeUsedFactor (ds dt : ℕ) (Ns Nt : List ℕ) (BS BT : ℝ) : ℝ :=
  μ⁻¹ ^ 2 / (ψ ds * ψ dt) * (Ns.map r).prod * (Nt.map r).prod * BS * BT / cStar

/-- One side of an always-used bridge: `θ₀^(d-1)/ψ(d) · hE^(d-1) ≤ (θ₀/θ) · hE` for `d ≥ 2`
(at most `d - 1` components, each bounded by `hE`). -/
theorem bridge_side_le {d : ℕ} (hd : 2 ≤ d) :
    θ₀ ^ (d - 1) / ψ d * hE ^ (d - 1) ≤ θ₀ / θ * hE := by
  have hθ := θ_pos; have hθ₀ := θ₀_pos
  have hE1 : (1 : ℝ) ≤ hE := by norm_num [hE]
  rcases Nat.lt_or_ge d 3 with h | h
  · obtain rfl : d = 2 := by omega
    simp [ψ]
  · rw [θ₀_pow_div_ψ h]
    -- θ₀^(2d-4) hE^(d-1) = (θ₀² hE)^(d-2) · hE ≤ hE ≤ (θ₀/θ) hE
    have hx : θ₀ ^ 2 * hE ≤ 1 := by
      calc θ₀ ^ 2 * hE ≤ (0.8945098943 : ℝ) ^ 2 * 1.1031 := by
            gcongr
            · exact θ₀_le
            · norm_num [hE]
        _ ≤ 1 := by norm_num
    have e : θ₀ ^ (2 * d - 4) * hE ^ (d - 1) = (θ₀ ^ 2 * hE) ^ (d - 2) * hE := by
      rw [mul_pow, ← pow_mul, mul_assoc, ← pow_succ, show 2 * (d - 2) = 2 * d - 4 by omega,
        show d - 2 + 1 = d - 1 by omega]
    rw [e]
    have h1 : (θ₀ ^ 2 * hE) ^ (d - 2) ≤ 1 := pow_le_one₀ (by positivity) hx
    have h2 : (1 : ℝ) ≤ θ₀ / θ := by
      rw [le_div_iff₀ hθ, one_mul]; exact θ_lt_θ₀.le
    calc (θ₀ ^ 2 * hE) ^ (d - 2) * hE ≤ 1 * hE := by gcongr
      _ ≤ θ₀ / θ * hE := by gcongr

theorem tc_bridge_used : 3 * θ ^ 2 * θ₀ ^ 2 * hE ^ 2 / μ ^ 4 ≤ 0.91231 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (21 : ℕ) ≠ 0),
    show (3 * θ ^ 2 * θ₀ ^ 2 * hE ^ 2 / μ ^ 4) ^ 21 =
      3 ^ 21 * θ ^ 42 * θ₀ ^ 42 * hE ^ 42 / (μ ^ 42) ^ 2 by ring, θ₀_pow_42, μ_pow_42, θ, hE]
  norm_num

/-- **Table 2, bridge always used**: for end degrees `d_s, d_t ≥ 2`, any neighbour degrees, and
child bounds `B_S ≤ hE^(d_s - 1)`, `B_T ≤ hE^(d_t - 1)` (each child has at most `d - 1` components,
each bounded by `hE`), the factor is at most `0.91231` (worst `d_s = d_t = 2` with both children
exceptional: `3 θ² θ₀² hE² μ⁻⁴ = 0.9123061`; the paper's original `≤ 0.91` rounded this down). -/
theorem bridge_always_used (ds dt : ℕ) (hs : 2 ≤ ds) (ht : 2 ≤ dt) (Ns Nt : List ℕ)
    (ls : Ns.length = ds - 1) (lt : Nt.length = dt - 1) (BS BT : ℝ) (h0S : 0 ≤ BS)
    (hS : BS ≤ hE ^ (ds - 1)) (h0T : 0 ≤ BT) (hT : BT ≤ hE ^ (dt - 1)) :
    bridgeUsedFactor ds dt Ns Nt BS BT ≤ 0.91231 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  have hψs := ψ_pos ds; have hψt := ψ_pos dt
  have hE0 : (0 : ℝ) ≤ hE := by norm_num [hE]
  have pS := prod_r_le Ns; have pT := prod_r_le Nt
  rw [ls] at pS; rw [lt] at pT
  have p0S := prod_r_nonneg Ns; have p0T := prod_r_nonneg Nt
  have sideS : (Ns.map r).prod / ψ ds * BS ≤ θ₀ / θ * hE := by
    calc (Ns.map r).prod / ψ ds * BS ≤ θ₀ ^ (ds - 1) / ψ ds * hE ^ (ds - 1) := by gcongr
      _ ≤ θ₀ / θ * hE := bridge_side_le hs
  have sideT : (Nt.map r).prod / ψ dt * BT ≤ θ₀ / θ * hE := by
    calc (Nt.map r).prod / ψ dt * BT ≤ θ₀ ^ (dt - 1) / ψ dt * hE ^ (dt - 1) := by gcongr
      _ ≤ θ₀ / θ * hE := bridge_side_le ht
  have hS0 : 0 ≤ (Ns.map r).prod / ψ ds * BS := by positivity
  unfold bridgeUsedFactor
  rw [div_le_iff₀ hcs]
  calc μ⁻¹ ^ 2 / (ψ ds * ψ dt) * (Ns.map r).prod * (Nt.map r).prod * BS * BT
      = μ⁻¹ ^ 2 * (((Ns.map r).prod / ψ ds * BS) * ((Nt.map r).prod / ψ dt * BT)) := by
        field_simp; ring
    _ ≤ μ⁻¹ ^ 2 * ((θ₀ / θ * hE) * (θ₀ / θ * hE)) := by
        gcongr
    _ = 3 * θ ^ 2 * θ₀ ^ 2 * hE ^ 2 / μ ^ 4 * cStar := by rw [cStar]; field_simp; ring
    _ ≤ 0.91231 * cStar := mul_le_mul_of_nonneg_right tc_bridge_used hcs.le

end Round4

/-! ### The general parallel-thread table (rule P6), `k ∈ {2, 3}` threads

The model of `runs/audit_independent/myp6.py` (and `runs/cert_p6.py`): `k` threads with `2t`
interior vertices in all (each thread has an even number `≥ 2` of them, so `t ≥ k`) join `p₀`
(degree `a`) and `q` (degree `b`), `a, b ≥ k + 1`. By (I5), `pm(H) = pm(X₀) + k · pm(X₁)` with
`X₀ = H - interiors`, `X₁ = X₀ - p₀ - q`. If `p₀` becomes a leaf in `X₀` (`a = k + 1`), `X₀` is
bounded by the smaller of its class bound and the leaf step at `p₀` (deleting `p₀` and its third
neighbour `u`); likewise at `q`. -/

section P6General

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

theorem p6c_k2_NL22 : θ₀ ^ 2 / (θ ^ 2 * μ ^ 4) + 6 * θ₀ ^ 6 / μ ^ 8 ≤ 0.98464 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc θ₀ ^ 2 / (θ ^ 2 * μ ^ 4) + 6 * θ₀ ^ 6 / μ ^ 8
      ≤ (0.8945098943 : ℝ) ^ 2 / (θ ^ 2 * (1.2548346928 : ℝ) ^ 4) + 6 * (0.8945098943 : ℝ) ^ 6 / (1.2548346928 : ℝ) ^ 8 := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.98464 := by norm_num [θ]

theorem p6c_k2_NL2H : θ₀ ^ 3 / (θ ^ 3 * μ ^ 4) + 6 * θ₀ ^ 8 / μ ^ 8 ≤ 0.98464 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc θ₀ ^ 3 / (θ ^ 3 * μ ^ 4) + 6 * θ₀ ^ 8 / μ ^ 8
      ≤ (0.8945098943 : ℝ) ^ 3 / (θ ^ 3 * (1.2548346928 : ℝ) ^ 4) + 6 * (0.8945098943 : ℝ) ^ 8 / (1.2548346928 : ℝ) ^ 8 := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.98464 := by norm_num [θ]

theorem p6c_k2_NLHH : 3 * θ₀ ^ 4 / μ ^ 6 + 6 * θ₀ ^ 10 / μ ^ 8 ≤ 0.98464 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc 3 * θ₀ ^ 4 / μ ^ 6 + 6 * θ₀ ^ 10 / μ ^ 8
      ≤ 3 * (0.8945098943 : ℝ) ^ 4 / (1.2548346928 : ℝ) ^ 6 + 6 * (0.8945098943 : ℝ) ^ 10 / (1.2548346928 : ℝ) ^ 8 := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.98464 := by norm_num [θ]

theorem p6c_k2_OL12two : θ₀ ^ 2 / (θ ^ 4 * μ ^ 6) + 6 * θ₀ ^ 4 / μ ^ 8 ≤ 0.98464 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc θ₀ ^ 2 / (θ ^ 4 * μ ^ 6) + 6 * θ₀ ^ 4 / μ ^ 8
      ≤ (0.8945098943 : ℝ) ^ 2 / (θ ^ 4 * (1.2548346928 : ℝ) ^ 6) + 6 * (0.8945098943 : ℝ) ^ 4 / (1.2548346928 : ℝ) ^ 8 := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.98464 := by norm_num [θ]

theorem p6c_k2_OL12t3 : θ₀ / (θ ^ 3 * μ ^ 6) + 6 * θ₀ ^ 4 / (θ ^ 2 * μ ^ 10) ≤ 0.98464 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc θ₀ / (θ ^ 3 * μ ^ 6) + 6 * θ₀ ^ 4 / (θ ^ 2 * μ ^ 10)
      ≤ (0.8945098943 : ℝ) / (θ ^ 3 * (1.2548346928 : ℝ) ^ 6) + 6 * (0.8945098943 : ℝ) ^ 4 / (θ ^ 2 * (1.2548346928 : ℝ) ^ 10) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.98464 := by norm_num [θ]

theorem p6c_k2_TLt3 : 1 / (θ ^ 2 * μ ^ 6) + 6 * θ₀ ^ 2 / (θ ^ 2 * μ ^ 10) ≤ 0.98464 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc 1 / (θ ^ 2 * μ ^ 6) + 6 * θ₀ ^ 2 / (θ ^ 2 * μ ^ 10)
      ≤ 1 / (θ ^ 2 * (1.2548346928 : ℝ) ^ 6) + 6 * (0.8945098943 : ℝ) ^ 2 / (θ ^ 2 * (1.2548346928 : ℝ) ^ 10) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.98464 := by norm_num [θ]

theorem p6c_k3_NL22 : θ₀ ^ 4 / (θ ^ 4 * μ ^ 6) + 9 * θ₀ ^ 8 / (θ ^ 2 * μ ^ 10) ≤ 0.98464 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc θ₀ ^ 4 / (θ ^ 4 * μ ^ 6) + 9 * θ₀ ^ 8 / (θ ^ 2 * μ ^ 10)
      ≤ (0.8945098943 : ℝ) ^ 4 / (θ ^ 4 * (1.2548346928 : ℝ) ^ 6) + 9 * (0.8945098943 : ℝ) ^ 8 / (θ ^ 2 * (1.2548346928 : ℝ) ^ 10) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.98464 := by norm_num [θ]

theorem p6c_k3_NL2H : θ₀ ^ 5 / (θ ^ 5 * μ ^ 6) + 9 * θ₀ ^ 10 / (θ ^ 2 * μ ^ 10) ≤ 0.98464 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc θ₀ ^ 5 / (θ ^ 5 * μ ^ 6) + 9 * θ₀ ^ 10 / (θ ^ 2 * μ ^ 10)
      ≤ (0.8945098943 : ℝ) ^ 5 / (θ ^ 5 * (1.2548346928 : ℝ) ^ 6) + 9 * (0.8945098943 : ℝ) ^ 10 / (θ ^ 2 * (1.2548346928 : ℝ) ^ 10) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.98464 := by norm_num [θ]

theorem p6c_k3_NLHH : 3 * θ₀ ^ 6 / (θ ^ 2 * μ ^ 8) + 9 * θ₀ ^ 12 / (θ ^ 2 * μ ^ 10) ≤ 0.98464 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc 3 * θ₀ ^ 6 / (θ ^ 2 * μ ^ 8) + 9 * θ₀ ^ 12 / (θ ^ 2 * μ ^ 10)
      ≤ 3 * (0.8945098943 : ℝ) ^ 6 / (θ ^ 2 * (1.2548346928 : ℝ) ^ 8) + 9 * (0.8945098943 : ℝ) ^ 12 / (θ ^ 2 * (1.2548346928 : ℝ) ^ 10) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.98464 := by norm_num [θ]

theorem p6c_k3_OL12 : θ₀ ^ 3 / (θ ^ 3 * μ ^ 6) + 9 * θ₀ ^ 6 / (θ ^ 2 * μ ^ 10) ≤ 0.98464 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc θ₀ ^ 3 / (θ ^ 3 * μ ^ 6) + 9 * θ₀ ^ 6 / (θ ^ 2 * μ ^ 10)
      ≤ (0.8945098943 : ℝ) ^ 3 / (θ ^ 3 * (1.2548346928 : ℝ) ^ 6) + 9 * (0.8945098943 : ℝ) ^ 6 / (θ ^ 2 * (1.2548346928 : ℝ) ^ 10) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.98464 := by norm_num [θ]

theorem p6c_k3_TLtwo : 3 * θ₀ ^ 4 / (θ ^ 4 * μ ^ 12) + 9 * θ₀ ^ 4 / (θ ^ 2 * μ ^ 10) ≤ 0.98464 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc 3 * θ₀ ^ 4 / (θ ^ 4 * μ ^ 12) + 9 * θ₀ ^ 4 / (θ ^ 2 * μ ^ 10)
      ≤ 3 * (0.8945098943 : ℝ) ^ 4 / (θ ^ 4 * (1.2548346928 : ℝ) ^ 12) + 9 * (0.8945098943 : ℝ) ^ 4 / (θ ^ 2 * (1.2548346928 : ℝ) ^ 10) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.98464 := by norm_num [θ]

theorem p6c_k3_TLt4 : θ₀ ^ 2 / (θ ^ 4 * μ ^ 8) + 9 * θ₀ ^ 4 / (θ ^ 4 * μ ^ 12) ≤ 0.98464 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  calc θ₀ ^ 2 / (θ ^ 4 * μ ^ 8) + 9 * θ₀ ^ 4 / (θ ^ 4 * μ ^ 12)
      ≤ (0.8945098943 : ℝ) ^ 2 / (θ ^ 4 * (1.2548346928 : ℝ) ^ 8) + 9 * (0.8945098943 : ℝ) ^ 4 / (θ ^ 4 * (1.2548346928 : ℝ) ^ 12) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.98464 := by norm_num [θ]

theorem ψ_of_ge3 {d : ℕ} (h : 3 ≤ d) : ψ d = (θ₀ ^ (d - 3))⁻¹ := by
  unfold ψ; split_ifs with h'
  · obtain rfl : d = 3 := by omega
    simp
  · rfl

theorem psi_ratio_high {k a : ℕ} (h : k + 3 ≤ a) : ψ (a - k) / ψ a = θ₀ ^ k := by
  have hθ₀ := θ₀_pos
  rw [ψ_of_ge3 (by omega), ψ_of_ge3 (by omega), inv_div_inv, div_eq_iff (by positivity),
    ← pow_add]
  congr 1; omega

theorem G_high {k a : ℕ} (h : k + 3 ≤ a) : θ₀ ^ (a - k) / ψ a ≤ θ₀ ^ (k + 3) := by
  have hθ₀ := θ₀_pos
  rw [ψ_of_ge3 (by omega), div_inv_eq_mul, ← pow_add]
  exact pow_le_pow_of_le_one hθ₀.le θ₀_le_one (by omega)

theorem gT_le_θ₀_div_θ (d : ℕ) : gT d ≤ θ₀ / θ := by
  have hθ := θ_pos; have hθ₀ := θ₀_pos
  unfold gT; split_ifs
  · exact le_rfl
  · rw [le_div_iff₀ hθ]
    have h1 := θ₀_le_one
    have h2 : θ ≤ 1 := by norm_num [θ]
    have h3 : θ₀ ^ 3 ≤ 1 := pow_le_one₀ hθ₀.le h1
    nlinarith [mul_le_mul h3 h2 hθ.le (by norm_num : (0 : ℝ) ≤ 1)]

/-- `X₀` (deleting the interiors), with its class bound. -/
noncomputable def p6X0 (k t a b : ℕ) : ℝ :=
  (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t * (ψ (a - k) / ψ a) * (ψ (b - k) / ψ b) * cb [a - k + 1, b - k + 1]

/-- `k · X₁`, `X₁ = X₀ - p₀ - q`; `N₀`, `Nq` are the other neighbours of `p₀`, `q`. -/
noncomputable def p6X1 (k t a b : ℕ) (N₀ Nq : List ℕ) : ℝ :=
  k * ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t * μ⁻¹ ^ 2 / (ψ a * ψ b) * ((N₀ ++ Nq).map r).prod *
    cb (N₀ ++ Nq))

/-- The leaf step at `p₀` (`a = k + 1`): delete the interiors, `p₀`, and its third neighbour `u`
(degree `du`, other neighbours `Nu`); `q` loses its `k` thread edges. -/
noncomputable def p6Leaf1 (k t a b du : ℕ) (Nu : List ℕ) : ℝ :=
  (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t * μ⁻¹ ^ 2 / (ψ a * ψ du) * (ψ (b - k) / ψ b) * (Nu.map r).prod *
    cb ((b - k + 1) :: Nu)

/-- The leaf step at both ends (`a = b = k + 1`). -/
noncomputable def p6Leaf2 (_k t a b du dw : ℕ) (Nu Nw : List ℕ) : ℝ :=
  (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t * μ⁻¹ ^ 4 / (ψ a * ψ b * ψ du * ψ dw) * ((Nu ++ Nw).map r).prod *
    cb (Nu ++ Nw)

noncomputable def p6NoLeaf (k t a b : ℕ) (N₀ Nq : List ℕ) : ℝ :=
  (p6X0 k t a b + p6X1 k t a b N₀ Nq) / cStar

noncomputable def p6OneLeaf (k t a b du : ℕ) (Nu Nq : List ℕ) : ℝ :=
  (min (p6X0 k t a b) (p6Leaf1 k t a b du Nu) + p6X1 k t a b [du] Nq) / cStar

noncomputable def p6TwoLeaf (k t a b du dw : ℕ) (Nu Nw : List ℕ) : ℝ :=
  (min (p6X0 k t a b) (p6Leaf2 k t a b du dw Nu Nw) + p6X1 k t a b [du] [dw]) / cStar

theorem p6X1_le (k t a b : ℕ) (N₀ Nq : List ℕ) :
    p6X1 k t a b N₀ Nq ≤ k * ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t * μ⁻¹ ^ 2 *
      (θ₀ ^ N₀.length / ψ a) * (θ₀ ^ Nq.length / ψ b)) := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have hψa := ψ_pos a; have hψb := ψ_pos b
  have key := prod_r_mul_cb_le [] (N₀ ++ Nq)
  rw [List.nil_append, cb_nil, mul_one, List.length_append, pow_add] at key
  unfold p6X1
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
  calc (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t * μ⁻¹ ^ 2 / (ψ a * ψ b) * ((N₀ ++ Nq).map r).prod * cb (N₀ ++ Nq)
      = (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t * μ⁻¹ ^ 2 / (ψ a * ψ b) *
          (((N₀ ++ Nq).map r).prod * cb (N₀ ++ Nq)) := by ring
    _ ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t * μ⁻¹ ^ 2 / (ψ a * ψ b) * (θ₀ ^ N₀.length * θ₀ ^ Nq.length) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by field_simp <;> ring

theorem p6Leaf1_le (k t a b du : ℕ) (hdu : 2 ≤ du) (Nu : List ℕ) (hl : Nu.length = du - 1) :
    p6Leaf1 k t a b du Nu ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t * μ⁻¹ ^ 2 / ψ a * (ψ (b - k) / ψ b) *
      (θ₀ / θ) * cb [b - k + 1] := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have hψa := ψ_pos a; have hψb := ψ_pos b; have hψu := ψ_pos du
  have hψbk := ψ_pos (b - k); have hcb := cb_pos [b - k + 1]
  have key := prod_r_mul_cb_le [b - k + 1] Nu
  rw [hl, List.singleton_append] at key
  have hg := (θ₀_pow_div_ψ_le_gT hdu).trans (gT_le_θ₀_div_θ du)
  unfold p6Leaf1
  calc (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t * μ⁻¹ ^ 2 / (ψ a * ψ du) * (ψ (b - k) / ψ b) * (Nu.map r).prod *
        cb ((b - k + 1) :: Nu)
      = (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t * μ⁻¹ ^ 2 / ψ a * (ψ (b - k) / ψ b) * (1 / ψ du) *
          ((Nu.map r).prod * cb ((b - k + 1) :: Nu)) := by field_simp <;> ring
    _ ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t * μ⁻¹ ^ 2 / ψ a * (ψ (b - k) / ψ b) * (1 / ψ du) *
          (θ₀ ^ (du - 1) * cb [b - k + 1]) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t * μ⁻¹ ^ 2 / ψ a * (ψ (b - k) / ψ b) *
          (θ₀ ^ (du - 1) / ψ du) * cb [b - k + 1] := by field_simp <;> ring
    _ ≤ _ := by gcongr

theorem p6Leaf2_le (k t a b du dw : ℕ) (hdu : 2 ≤ du) (hdw : 2 ≤ dw) (Nu Nw : List ℕ)
    (lu : Nu.length = du - 1) (lw : Nw.length = dw - 1) :
    p6Leaf2 k t a b du dw Nu Nw ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t * μ⁻¹ ^ 4 / (ψ a * ψ b) * (θ₀ / θ) ^ 2 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have hψa := ψ_pos a; have hψb := ψ_pos b; have hψu := ψ_pos du; have hψw := ψ_pos dw
  have key := prod_r_mul_cb_le [] (Nu ++ Nw)
  rw [List.nil_append, cb_nil, mul_one, List.length_append, lu, lw, pow_add] at key
  have hgu := (θ₀_pow_div_ψ_le_gT hdu).trans (gT_le_θ₀_div_θ du)
  have hgw := (θ₀_pow_div_ψ_le_gT hdw).trans (gT_le_θ₀_div_θ dw)
  unfold p6Leaf2
  calc (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t * μ⁻¹ ^ 4 / (ψ a * ψ b * ψ du * ψ dw) * ((Nu ++ Nw).map r).prod *
        cb (Nu ++ Nw)
      = (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t * μ⁻¹ ^ 4 / (ψ a * ψ b) * (1 / (ψ du * ψ dw)) *
          (((Nu ++ Nw).map r).prod * cb (Nu ++ Nw)) := by ring
    _ ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t * μ⁻¹ ^ 4 / (ψ a * ψ b) * (1 / (ψ du * ψ dw)) *
          (θ₀ ^ (du - 1) * θ₀ ^ (dw - 1)) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t * μ⁻¹ ^ 4 / (ψ a * ψ b) *
          ((θ₀ ^ (du - 1) / ψ du) * (θ₀ ^ (dw - 1) / ψ dw)) := by field_simp <;> ring
    _ ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t * μ⁻¹ ^ 4 / (ψ a * ψ b) * ((θ₀ / θ) * (θ₀ / θ)) := by
        gcongr
    _ = _ := by ring

/-- `q^t ≤ q^t₀` for `t ≥ t₀`, multiplied by a nonnegative quantity. -/
theorem q_pow_mul_le {t t₀ : ℕ} (h : t₀ ≤ t) {C : ℝ} (hC : 0 ≤ C) :
    (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t * C ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t₀ * C :=
  mul_le_mul_of_nonneg_right (q_pow_le h) hC

theorem p6X0_eq (k t a b : ℕ) : p6X0 k t a b = (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t *
    ((ψ (a - k) / ψ a) * (ψ (b - k) / ψ b) * cb [a - k + 1, b - k + 1]) := by
  unfold p6X0; ring

theorem p6X1_le' (k t a b : ℕ) (N₀ Nq : List ℕ) :
    p6X1 k t a b N₀ Nq ≤ k * ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t *
      (μ⁻¹ ^ 2 * (θ₀ ^ N₀.length / ψ a) * (θ₀ ^ Nq.length / ψ b))) :=
  (p6X1_le k t a b N₀ Nq).trans (le_of_eq (by ring))

/-- Assembly of a P6 bound from bounds on `X₀`-part and `X₁`-part (relative to `c*`). -/
theorem p6_assemble {X0 X1 x0 x1 : ℝ} (h0 : X0 ≤ x0) (h1 : X1 ≤ x1)
    (hcf : (x0 + x1) / cStar ≤ 0.98464) : (X0 + X1) / cStar ≤ 0.98464 :=
  (div_le_div_of_nonneg_right (add_le_add h0 h1) cStar_pos.le).trans hcf

/-- The crude P6 bound (`X₀` by its class bound) in terms of the end types: `ψ(a-k)/ψ(a) = Ea`,
`θ₀^(a-k)/ψ(a) ≤ Ga`, and the class bound `cbv` of `X₀`. -/
theorem p6_crude (k t t₀ a b : ℕ) (ht : t₀ ≤ t) (N₀ Nq : List ℕ) (l₀ : N₀.length = a - k)
    (lq : Nq.length = b - k) {Ea Eb Ga Gb cbv : ℝ} (hEa : ψ (a - k) / ψ a = Ea)
    (hEb : ψ (b - k) / ψ b = Eb) (hGa : θ₀ ^ (a - k) / ψ a ≤ Ga) (hGb : θ₀ ^ (b - k) / ψ b ≤ Gb)
    (hcbv : cb [a - k + 1, b - k + 1] = cbv) (hE : 0 ≤ Ea * Eb * cbv) :
    p6X0 k t a b + p6X1 k t a b N₀ Nq ≤
      (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t₀ * (Ea * Eb * cbv) +
        k * ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t₀ * (μ⁻¹ ^ 2 * Ga * Gb)) := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos
  have hGa0 : 0 ≤ θ₀ ^ (a - k) / ψ a := div_nonneg (by positivity) (ψ_pos a).le
  have hGb0 : 0 ≤ θ₀ ^ (b - k) / ψ b := div_nonneg (by positivity) (ψ_pos b).le
  refine add_le_add ?_ ?_
  · rw [p6X0_eq, hEa, hEb, hcbv]; exact q_pow_mul_le ht hE
  · refine (p6X1_le' k t a b N₀ Nq).trans ?_
    rw [l₀, lq]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    calc (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t * (μ⁻¹ ^ 2 * (θ₀ ^ (a - k) / ψ a) * (θ₀ ^ (b - k) / ψ b))
        ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t * (μ⁻¹ ^ 2 * Ga * Gb) := by
          have hGa1 : 0 ≤ Ga := hGa0.trans hGa
          exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hGa
            (by positivity)) hGb hGb0 (by positivity)) (by positivity)
      _ ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t₀ * (μ⁻¹ ^ 2 * Ga * Gb) :=
          q_pow_mul_le ht (by have := hGa0.trans hGa; have := hGb0.trans hGb; positivity)

theorem cb_pair_low {x y : ℕ} (h : x ≤ 3 ∨ y ≤ 3) : cb [x, y] = cStar := by
  rcases h with h | h <;> simp [cb, h]

theorem cb_pair_high {x y : ℕ} (hx : 3 < x) (hy : 3 < y) : cb [x, y] = 1 :=
  cb_of_gt _ (by simp; omega)

-- end-type values for `k = 2` and `k = 3`
theorem E21 : ψ (3 - 2) / ψ 3 = θ ^ 2 := by simp [ψ]
theorem G21 : θ₀ ^ (3 - 2) / ψ 3 = θ₀ := by simp [ψ]
theorem E22 : ψ (4 - 2) / ψ 4 = θ * θ₀ := by simp [ψ]
theorem G22 : θ₀ ^ (4 - 2) / ψ 4 = θ₀ ^ 3 := by simp [ψ]; ring
theorem E31 : ψ (4 - 3) / ψ 4 = θ ^ 2 * θ₀ := by simp [ψ]
theorem G31 : θ₀ ^ (4 - 3) / ψ 4 = θ₀ ^ 2 := by simp [ψ]; ring
theorem E32 : ψ (5 - 3) / ψ 5 = θ * θ₀ ^ 2 := by simp [ψ]
theorem G32 : θ₀ ^ (5 - 3) / ψ 5 = θ₀ ^ 4 := by simp [ψ]; ring

/-- **Table 2, parallel threads, no leaf end** (`k ∈ {2,3}` threads, any lengths, ends
`a, b ≥ k + 2`, any neighbour degrees): factor `≤ 0.98464` (worst `k = 2`, ends `(4,4)`:
0.9167340). -/
theorem p6_noLeaf (k t a b : ℕ) (hk : k = 2 ∨ k = 3) (ht : k ≤ t) (ha : k + 2 ≤ a)
    (hb : k + 2 ≤ b) (N₀ Nq : List ℕ) (l₀ : N₀.length = a - k) (lq : Nq.length = b - k) :
    p6NoLeaf k t a b N₀ Nq ≤ 0.98464 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  unfold p6NoLeaf
  rcases hk with rfl | rfl
  · rcases Nat.eq_or_lt_of_le ha with rfl | ha' <;> rcases Nat.eq_or_lt_of_le hb with rfl | hb'
    · refine (div_le_div_of_nonneg_right (p6_crude 2 t 2 4 4 ht N₀ Nq l₀ lq E22 E22 G22.le G22.le
        (cb_pair_low (by norm_num)) (by positivity)) hcs.le).trans ?_
      calc _ = θ₀ ^ 2 / (θ ^ 2 * μ ^ 4) + 6 * θ₀ ^ 6 / μ ^ 8 := by
            push_cast; rw [cStar]; field_simp; ring
        _ ≤ 0.98464 := p6c_k2_NL22
    · refine (div_le_div_of_nonneg_right (p6_crude 2 t 2 4 b ht N₀ Nq l₀ lq E22
        (psi_ratio_high (by omega)) G22.le (G_high (by omega)) (cb_pair_low (by norm_num))
        (by positivity)) hcs.le).trans ?_
      calc _ = θ₀ ^ 3 / (θ ^ 3 * μ ^ 4) + 6 * θ₀ ^ 8 / μ ^ 8 := by
            push_cast; rw [cStar]; field_simp; ring
        _ ≤ 0.98464 := p6c_k2_NL2H
    · refine (div_le_div_of_nonneg_right (p6_crude 2 t 2 a 4 ht N₀ Nq l₀ lq
        (psi_ratio_high (by omega)) E22 (G_high (by omega)) G22.le (cb_pair_low (by norm_num))
        (by positivity)) hcs.le).trans ?_
      calc _ = θ₀ ^ 3 / (θ ^ 3 * μ ^ 4) + 6 * θ₀ ^ 8 / μ ^ 8 := by
            push_cast; rw [cStar]; field_simp; ring
        _ ≤ 0.98464 := p6c_k2_NL2H
    · refine (div_le_div_of_nonneg_right (p6_crude 2 t 2 a b ht N₀ Nq l₀ lq
        (psi_ratio_high (by omega)) (psi_ratio_high (by omega)) (G_high (by omega))
        (G_high (by omega)) (cb_pair_high (by omega) (by omega)) (by positivity)) hcs.le).trans ?_
      calc _ = 3 * θ₀ ^ 4 / μ ^ 6 + 6 * θ₀ ^ 10 / μ ^ 8 := by
            push_cast; rw [cStar]; field_simp; ring
        _ ≤ 0.98464 := p6c_k2_NLHH
  · rcases Nat.eq_or_lt_of_le ha with rfl | ha' <;> rcases Nat.eq_or_lt_of_le hb with rfl | hb'
    · refine (div_le_div_of_nonneg_right (p6_crude 3 t 3 5 5 ht N₀ Nq l₀ lq E32 E32 G32.le G32.le
        (cb_pair_low (by norm_num)) (by positivity)) hcs.le).trans ?_
      calc _ = θ₀ ^ 4 / (θ ^ 4 * μ ^ 6) + 9 * θ₀ ^ 8 / (θ ^ 2 * μ ^ 10) := by
            push_cast; rw [cStar]; field_simp; ring
        _ ≤ 0.98464 := p6c_k3_NL22
    · refine (div_le_div_of_nonneg_right (p6_crude 3 t 3 5 b ht N₀ Nq l₀ lq E32
        (psi_ratio_high (by omega)) G32.le (G_high (by omega)) (cb_pair_low (by norm_num))
        (by positivity)) hcs.le).trans ?_
      calc _ = θ₀ ^ 5 / (θ ^ 5 * μ ^ 6) + 9 * θ₀ ^ 10 / (θ ^ 2 * μ ^ 10) := by
            push_cast; rw [cStar]; field_simp; ring
        _ ≤ 0.98464 := p6c_k3_NL2H
    · refine (div_le_div_of_nonneg_right (p6_crude 3 t 3 a 5 ht N₀ Nq l₀ lq
        (psi_ratio_high (by omega)) E32 (G_high (by omega)) G32.le (cb_pair_low (by norm_num))
        (by positivity)) hcs.le).trans ?_
      calc _ = θ₀ ^ 5 / (θ ^ 5 * μ ^ 6) + 9 * θ₀ ^ 10 / (θ ^ 2 * μ ^ 10) := by
            push_cast; rw [cStar]; field_simp; ring
        _ ≤ 0.98464 := p6c_k3_NL2H
    · refine (div_le_div_of_nonneg_right (p6_crude 3 t 3 a b ht N₀ Nq l₀ lq
        (psi_ratio_high (by omega)) (psi_ratio_high (by omega)) (G_high (by omega))
        (G_high (by omega)) (cb_pair_high (by omega) (by omega)) (by positivity)) hcs.le).trans ?_
      calc _ = 3 * θ₀ ^ 6 / (θ ^ 2 * μ ^ 8) + 9 * θ₀ ^ 12 / (θ ^ 2 * μ ^ 10) := by
            push_cast; rw [cStar]; field_simp; ring
        _ ≤ 0.98464 := p6c_k3_NLHH

/-- **Table 2, parallel threads, one leaf end** (`a = k + 1`: `p₀` becomes a leaf in `X₀`; `k ∈ {2,3}`,
any lengths, `b ≥ k + 2`, any neighbour degrees): factor `≤ 0.98464`. The two-level leaf step is
needed exactly for `k = 2`, two interior vertices per thread, ends `(3,4)` (value 0.9666439);
otherwise the class bound of `X₀` suffices (worst 0.9167340). -/
theorem p6_oneLeaf (k t a b du : ℕ) (hk : k = 2 ∨ k = 3) (ht : k ≤ t) (ha : a = k + 1)
    (hb : k + 2 ≤ b) (hdu : 2 ≤ du) (Nu Nq : List ℕ) (lu : Nu.length = du - 1)
    (lq : Nq.length = b - k) : p6OneLeaf k t a b du Nu Nq ≤ 0.98464 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  unfold p6OneLeaf
  rcases hk with rfl | rfl <;> subst ha
  · have l₀ : [du].length = 2 + 1 - 2 := rfl
    rcases Nat.eq_or_lt_of_le hb with rfl | hb'
    · rcases Nat.eq_or_lt_of_le ht with rfl | ht'
      · -- two-level: `k = 2`, `t = 2`, ends `(3, 4)`
        have hL := (min_le_right (p6X0 2 2 (2 + 1) 4) _).trans (p6Leaf1_le 2 2 (2 + 1) 4 du hdu Nu lu)
        have hX := p6X1_le' 2 2 (2 + 1) 4 [du] Nq
        rw [lq, l₀] at hX
        refine p6_assemble hL hX ?_
        calc _ = θ₀ ^ 2 / (θ ^ 4 * μ ^ 6) + 6 * θ₀ ^ 4 / μ ^ 8 := by
              simp only [Nat.reduceAdd, Nat.reduceSub, ψ_three, ψ_two, ψ_four,
                cb_cons_of_le (le_refl 3)]
              push_cast; rw [cStar]; field_simp; ring
          _ ≤ 0.98464 := p6c_k2_OL12two
      · refine (div_le_div_of_nonneg_right (add_le_add_right (min_le_left _ _) _) hcs.le).trans ?_
        refine (div_le_div_of_nonneg_right (p6_crude 2 t 3 (2 + 1) 4 (by omega) [du] Nq l₀ lq E21
          E22 G21.le G22.le (cb_pair_low (by norm_num)) (by positivity)) hcs.le).trans ?_
        calc _ = θ₀ / (θ ^ 3 * μ ^ 6) + 6 * θ₀ ^ 4 / (θ ^ 2 * μ ^ 10) := by
              push_cast; rw [cStar]; field_simp; ring
          _ ≤ 0.98464 := p6c_k2_OL12t3
    · refine (div_le_div_of_nonneg_right (add_le_add_right (min_le_left _ _) _) hcs.le).trans ?_
      refine (div_le_div_of_nonneg_right (p6_crude 2 t 2 (2 + 1) b ht [du] Nq l₀ lq E21
        (psi_ratio_high (by omega)) G21.le (G_high (by omega)) (cb_pair_low (by norm_num))
        (by positivity)) hcs.le).trans ?_
      calc _ = θ₀ ^ 2 / (θ ^ 2 * μ ^ 4) + 6 * θ₀ ^ 6 / μ ^ 8 := by
            push_cast; rw [cStar]; field_simp; ring
        _ ≤ 0.98464 := p6c_k2_NL22
  · have l₀ : [du].length = 3 + 1 - 3 := rfl
    rcases Nat.eq_or_lt_of_le hb with rfl | hb'
    · refine (div_le_div_of_nonneg_right (add_le_add_right (min_le_left _ _) _) hcs.le).trans ?_
      refine (div_le_div_of_nonneg_right (p6_crude 3 t 3 (3 + 1) 5 ht [du] Nq l₀ lq E31 E32
        G31.le G32.le (cb_pair_low (by norm_num)) (by positivity)) hcs.le).trans ?_
      calc _ = θ₀ ^ 3 / (θ ^ 3 * μ ^ 6) + 9 * θ₀ ^ 6 / (θ ^ 2 * μ ^ 10) := by
            push_cast; rw [cStar]; field_simp; ring
        _ ≤ 0.98464 := p6c_k3_OL12
    · refine (div_le_div_of_nonneg_right (add_le_add_right (min_le_left _ _) _) hcs.le).trans ?_
      refine (div_le_div_of_nonneg_right (p6_crude 3 t 3 (3 + 1) b ht [du] Nq l₀ lq E31
        (psi_ratio_high (by omega)) G31.le (G_high (by omega)) (cb_pair_low (by norm_num))
        (by positivity)) hcs.le).trans ?_
      calc _ = θ₀ ^ 4 / (θ ^ 4 * μ ^ 6) + 9 * θ₀ ^ 8 / (θ ^ 2 * μ ^ 10) := by
            push_cast; rw [cStar]; field_simp; ring
        _ ≤ 0.98464 := p6c_k3_NL22

theorem p6TwoLeaf_eq_p6Value (du dw : ℕ) (Nu Nw : List ℕ) :
    p6TwoLeaf 2 2 3 3 du dw Nu Nw = p6Value du dw Nu Nw := by
  have hμ := μ_pos; have hθ := θ_pos
  have h0 : p6X0 2 2 3 3 = μ⁻¹ ^ 4 / ψ 2 ^ 4 * (ψ 1 / ψ 3) ^ 2 * cStar := by
    rw [p6X0, show (3 - 2 : ℕ) = 1 from rfl, show (1 + 1 : ℕ) = 2 from rfl,
      cb_pair_low (by norm_num), ψ_two]
    field_simp; ring
  have h1 : p6Leaf2 2 2 3 3 du dw Nu Nw = μ⁻¹ ^ 8 / (ψ 2 ^ 4 * ψ 3 ^ 2 * ψ du * ψ dw) *
      ((Nu ++ Nw).map r).prod * cb (Nu ++ Nw) := by
    rw [p6Leaf2, ψ_two]; field_simp; ring
  have h2 : p6X1 2 2 3 3 [du] [dw] = 2 * (μ⁻¹ ^ 6 / (ψ 2 ^ 4 * ψ 3 ^ 2) * (r du * r dw) *
      cb [du, dw]) := by
    rw [p6X1, ψ_two]; simp only [List.singleton_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; push_cast; field_simp; ring
  rw [p6TwoLeaf, p6Value, h0, h1, h2]

/-- **Table 2, parallel threads, two leaf ends** (`a = b = k + 1`, `k ∈ {2,3}`, any lengths, any
degrees `≥ 2` of the third neighbours and of their other neighbours): factor `≤ 0.98464`. The
two-level leaf step is needed for `k = 2` (coupled analysis `p6_two_two`, 0.9817532) and `k = 3`
(0.9788248) with two interior vertices per thread; longer threads close with the class bound. -/
theorem p6_twoLeaf (k t a b du dw : ℕ) (hk : k = 2 ∨ k = 3) (ht : k ≤ t) (ha : a = k + 1)
    (hb : b = k + 1) (hdu : 2 ≤ du) (hdw : 2 ≤ dw) (Nu Nw : List ℕ) (lu : Nu.length = du - 1)
    (lw : Nw.length = dw - 1) : p6TwoLeaf k t a b du dw Nu Nw ≤ 0.98464 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  rcases hk with rfl | rfl <;> subst ha hb
  · rcases Nat.eq_or_lt_of_le ht with rfl | ht'
    · rw [show (2 + 1 : ℕ) = 3 from rfl, p6TwoLeaf_eq_p6Value]
      exact (p6_two_two du dw hdu hdw Nu Nw lu lw).trans (by norm_num)
    · unfold p6TwoLeaf
      have l₁ : [du].length = 2 + 1 - 2 := rfl
      have l₂ : [dw].length = 2 + 1 - 2 := rfl
      refine (div_le_div_of_nonneg_right (add_le_add_right (min_le_left _ _) _) hcs.le).trans ?_
      refine (div_le_div_of_nonneg_right (p6_crude 2 t 3 (2 + 1) (2 + 1) (by omega) [du] [dw] l₁ l₂
        E21 E21 G21.le G21.le (cb_pair_low (by norm_num)) (by positivity)) hcs.le).trans ?_
      calc _ = 1 / (θ ^ 2 * μ ^ 6) + 6 * θ₀ ^ 2 / (θ ^ 2 * μ ^ 10) := by
            push_cast; rw [cStar]; field_simp; ring
        _ ≤ 0.98464 := p6c_k2_TLt3
  · unfold p6TwoLeaf
    have l₁ : [du].length = 3 + 1 - 3 := rfl
    have l₂ : [dw].length = 3 + 1 - 3 := rfl
    rcases Nat.eq_or_lt_of_le ht with rfl | ht'
    · have hL := (min_le_right (p6X0 3 3 (3 + 1) (3 + 1)) _).trans
        (p6Leaf2_le 3 3 (3 + 1) (3 + 1) du dw hdu hdw Nu Nw lu lw)
      have hX := p6X1_le' 3 3 (3 + 1) (3 + 1) [du] [dw]
      rw [l₁, l₂] at hX
      refine p6_assemble hL hX ?_
      calc _ = 3 * θ₀ ^ 4 / (θ ^ 4 * μ ^ 12) + 9 * θ₀ ^ 4 / (θ ^ 2 * μ ^ 10) := by
            simp [ψ]; rw [cStar]; field_simp; ring
        _ ≤ 0.98464 := p6c_k3_TLtwo
    · refine (div_le_div_of_nonneg_right (add_le_add_right (min_le_left _ _) _) hcs.le).trans ?_
      refine (div_le_div_of_nonneg_right (p6_crude 3 t 4 (3 + 1) (3 + 1) (by omega) [du] [dw] l₁ l₂
        E31 E31 G31.le G31.le (cb_pair_low (by norm_num)) (by positivity)) hcs.le).trans ?_
      calc _ = θ₀ ^ 2 / (θ ^ 4 * μ ^ 8) + 9 * θ₀ ^ 4 / (θ ^ 4 * μ ^ 12) := by
            push_cast; rw [cStar]; field_simp; ring
        _ ≤ 0.98464 := p6c_k3_TLt4

/-! #### Parallel threads with `k ≥ 4` threads (all `k`) -/

theorem p6_E_le_allk {k a : ℕ} (hk : 4 ≤ k) (ha : k + 1 ≤ a) : ψ (a - k) / ψ a ≤ θ₀ ^ k := by
  have hθ := θ_pos; have hθ₀ := θ₀_pos; have hlt := θ_lt_θ₀
  rw [ψ_of_ge3 (show 3 ≤ a by omega), div_inv_eq_mul]
  rcases Nat.lt_or_ge (a - k) 3 with h | h
  · interval_cases h' : a - k
    · omega
    · -- `a - k = 1`: `θ² θ₀^(k-2) ≤ θ₀^k`
      rw [show ψ 1 = θ ^ 2 by simp [ψ], show a - 3 = (k - 2) by omega]
      calc θ ^ 2 * θ₀ ^ (k - 2) ≤ θ₀ ^ 2 * θ₀ ^ (k - 2) := by gcongr
        _ = θ₀ ^ k := by rw [← pow_add]; congr 1; omega
    · rw [show ψ 2 = θ by simp [ψ], show a - 3 = (k - 1) by omega]
      calc θ * θ₀ ^ (k - 1) ≤ θ₀ * θ₀ ^ (k - 1) := by gcongr
        _ = θ₀ ^ k := by rw [← pow_succ']; congr 1; omega
  · rw [ψ_of_ge3 h, ← div_eq_inv_mul]
    apply le_of_eq
    rw [div_eq_iff (by positivity), ← pow_add]
    congr 1; omega

theorem p6_G_le_allk {k a : ℕ} (hk : 4 ≤ k) (ha : k + 1 ≤ a) :
    θ₀ ^ (a - k) / ψ a ≤ θ₀ ^ (k - 1) := by
  have hθ₀ := θ₀_pos
  rw [ψ_of_ge3 (show 3 ≤ a by omega), div_inv_eq_mul, ← pow_add]
  exact pow_le_pow_of_le_one hθ₀.le θ₀_le_one (by omega)

/-- `x = μ⁻²θ⁻²θ₀² ≤ 0.6563` (value 0.65619). -/
theorem p6x_le : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * θ₀ ^ 2 ≤ 0.6563 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  calc μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * θ₀ ^ 2 = θ₀ ^ 2 / (μ ^ 2 * θ ^ 2) := by field_simp
    _ ≤ (0.8945098943 : ℝ) ^ 2 / ((1.2548346928 : ℝ) ^ 2 * θ ^ 2) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.6563 := by norm_num [θ]

theorem p6x_step {x c : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 0.6563) (hc : 0 ≤ c) {k : ℕ} (hk : 2 ≤ k) :
    x ^ (k + 1) * (1 + (k + 1) * c) ≤ x ^ k * (1 + k * c) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hxk : 0 ≤ x ^ k := pow_nonneg hx0 k
  rw [pow_succ]
  have h1 : x * (1 + (k + 1) * c) ≤ 0.6563 * (1 + (k + 1) * c) :=
    mul_le_mul_of_nonneg_right hx (by positivity)
  have h2 : (0.6563 : ℝ) * (1 + (k + 1) * c) ≤ 1 + k * c := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk') hc]
  have : x * (1 + (k + 1) * c) ≤ 1 + k * c := h1.trans h2
  calc x ^ k * x * (1 + (k + 1) * c) = x ^ k * (x * (1 + (k + 1) * c)) := by ring
    _ ≤ x ^ k * (1 + k * c) := mul_le_mul_of_nonneg_left this hxk

theorem p6x_mono {x c : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 0.6563) (hc : 0 ≤ c) :
    ∀ k : ℕ, 4 ≤ k → x ^ k * (1 + k * c) ≤ x ^ 4 * (1 + 4 * c)
  | 0, h => absurd h (by norm_num)
  | 1, h => absurd h (by norm_num)
  | 2, h => absurd h (by norm_num)
  | 3, h => absurd h (by norm_num)
  | 4, _ => by norm_num
  | k + 5, _ => by
    have := p6x_step hx0 hx hc (k := k + 4) (by omega)
    have ih := p6x_mono hx0 hx hc (k + 4) (by omega)
    push_cast at this ih ⊢
    calc x ^ (k + 5) * (1 + (k + 5) * c) = x ^ (k + 4 + 1) * (1 + (k + 4 + 1) * c) := by ring_nf
      _ ≤ x ^ (k + 4) * (1 + (k + 4) * c) := this
      _ ≤ x ^ 4 * (1 + 4 * c) := ih

theorem p6_allk_closed : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * θ₀ ^ 2) ^ 4 * (1 + 4 * (μ⁻¹ ^ 2 / θ₀ ^ 2)) / cStar ≤
    0.98464 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  calc (μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * θ₀ ^ 2) ^ 4 * (1 + 4 * (μ⁻¹ ^ 2 / θ₀ ^ 2)) / cStar
      = 3 * θ₀ ^ 8 / (θ ^ 4 * μ ^ 10) + 12 * θ₀ ^ 6 / (θ ^ 4 * μ ^ 12) := by
        rw [cStar]; field_simp; ring
    _ ≤ 3 * (0.8945098943 : ℝ) ^ 8 / (θ ^ 4 * (1.2548346928 : ℝ) ^ 10) +
          12 * (0.8945098943 : ℝ) ^ 6 / (θ ^ 4 * (1.2548346928 : ℝ) ^ 12) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ 0.98464 := by norm_num [θ]

/-- **Parallel threads, any `k ≥ 4`** (the general bound for `X₀ + k X₁`, whatever the ends and
neighbours): `(X₀ + k X₁)/c* ≤ x^k (1 + k μ⁻²θ₀⁻²)/c* ≤ 0.98464` (value 0.88439 at `k = 4`,
decreasing in `k`). This covers `runs/cert_p6_k.py` and its analytic tail `k ≥ 7`. -/
theorem p6_allk (k t a b : ℕ) (hk : 4 ≤ k) (ht : k ≤ t) (ha : k + 1 ≤ a) (hb : k + 1 ≤ b)
    (N₀ Nq : List ℕ) (l₀ : N₀.length = a - k) (lq : Nq.length = b - k) :
    (p6X0 k t a b + p6X1 k t a b N₀ Nq) / cStar ≤ 0.98464 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  have hq0 : (0 : ℝ) ≤ μ⁻¹ ^ 2 * θ⁻¹ ^ 2 := by positivity
  have hqk : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ t ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k := q_pow_le ht
  have hEa := p6_E_le_allk hk ha; have hEb := p6_E_le_allk hk hb
  have hGa := p6_G_le_allk hk ha; have hGb := p6_G_le_allk hk hb
  have hEa0 : 0 ≤ ψ (a - k) / ψ a := div_nonneg (ψ_pos _).le (ψ_pos _).le
  have hEb0 : 0 ≤ ψ (b - k) / ψ b := div_nonneg (ψ_pos _).le (ψ_pos _).le
  have hGa0 : 0 ≤ θ₀ ^ (a - k) / ψ a := div_nonneg (by positivity) (ψ_pos _).le
  have hGb0 : 0 ≤ θ₀ ^ (b - k) / ψ b := div_nonneg (by positivity) (ψ_pos _).le
  have hcb := cb_le_one' [a - k + 1, b - k + 1]
  have hcb0 := (cb_pos [a - k + 1, b - k + 1]).le
  have hX0 : p6X0 k t a b ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k * (θ₀ ^ k * θ₀ ^ k * 1) := by
    rw [p6X0_eq]
    exact mul_le_mul hqk (mul_le_mul (mul_le_mul hEa hEb hEb0 (by positivity)) hcb hcb0
      (by positivity)) (by positivity) (by positivity)
  have hX1 : p6X1 k t a b N₀ Nq ≤ k * ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k *
      (μ⁻¹ ^ 2 * θ₀ ^ (k - 1) * θ₀ ^ (k - 1))) := by
    refine (p6X1_le' k t a b N₀ Nq).trans ?_
    rw [l₀, lq]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    exact mul_le_mul hqk (mul_le_mul (mul_le_mul_of_nonneg_left hGa (by positivity)) hGb hGb0
      (by positivity)) (by positivity) (by positivity)
  have hmono := p6x_mono (x := μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * θ₀ ^ 2) (c := μ⁻¹ ^ 2 / θ₀ ^ 2)
    (by positivity) p6x_le (by positivity) k hk
  have hk2 : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k * (θ₀ ^ k * θ₀ ^ k * 1) +
      k * ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k * (μ⁻¹ ^ 2 * θ₀ ^ (k - 1) * θ₀ ^ (k - 1))) =
      (μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * θ₀ ^ 2) ^ k * (1 + k * (μ⁻¹ ^ 2 / θ₀ ^ 2)) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    field_simp
    ring
  calc (p6X0 k t a b + p6X1 k t a b N₀ Nq) / cStar
      ≤ ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k * (θ₀ ^ k * θ₀ ^ k * 1) +
          k * ((μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k * (μ⁻¹ ^ 2 * θ₀ ^ (k - 1) * θ₀ ^ (k - 1)))) / cStar :=
        div_le_div_of_nonneg_right (add_le_add hX0 hX1) hcs.le
    _ = (μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * θ₀ ^ 2) ^ k * (1 + k * (μ⁻¹ ^ 2 / θ₀ ^ 2)) / cStar := by rw [hk2]
    _ ≤ (μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * θ₀ ^ 2) ^ 4 * (1 + 4 * (μ⁻¹ ^ 2 / θ₀ ^ 2)) / cStar :=
        div_le_div_of_nonneg_right hmono hcs.le
    _ ≤ 0.98464 := p6_allk_closed

end P6General

end ABW
