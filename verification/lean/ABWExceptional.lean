import ABWDefs
import ABWIdentities

/-!
# The exceptional set `E` (Milestone 3)

The 15 members of the exceptional set `E` (Table 1 of the paper), decoded from their graph6 codes
into biadjacency matrices (rows = one colour class, columns = the other). For each member we prove,
with kernel-checked `decide` (no `native_decide`):

* it is a 0-1 matrix and C4-free;
* its number of ones `e`, permanent `p` and deficiencies `D₊`, `D₋`;
* Theorem A's bound in integer form (`ABWBound`), hence the real-exponent form;
* the exceptional test `h > c*` in integer form (`ExcTest`), hence `c* < hRatio A`.

Permanents are evaluated through `permRec` (row expansion, proved equal to `Matrix.permanent`
in `ABWIdentities`). We also prove `perm(Fano) = 24`, `perm(C₆) = 2` and equality in Theorem A for
both, and `h = c*` exactly for the Heawood graph minus two adjacent vertices.
-/

namespace ABW

open Matrix

/-- The facts checked for a member of `E`. -/
structure ExcFacts {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (e p Dp Dm : ℕ) : Prop where
  zeroOne : IsZeroOne A
  c4free : IsC4Free A
  ones : numOnes A = e
  perm : A.permanent = p
  dplus : defPlus A = Dp
  dminus : defMinus A = Dm
  /-- Theorem A's bound, integer form. -/
  bound : ABWBound n e p
  /-- The exceptional test `h(A) > c*`, integer form. -/
  exc : ExcTest n p Dp Dm
  /-- `h(A) ≤ hE = 1.1031`, integer form. -/
  hle : HUpper n p Dp Dm 11031 10000

section
variable {n e p Dp Dm : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}

theorem ExcFacts.theoremA (h : ExcFacts A e p Dp Dm) : ABWBound n (numOnes A) A.permanent := by
  rw [h.ones, h.perm]; exact h.bound

/-- A member of `E` satisfies Theorem A in its real-exponent form. -/
theorem ExcFacts.theoremA_real (h : ExcFacts A e p Dp Dm) :
    (A.permanent : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - numOnes A / 3) * (24 : ℝ) ^ (((numOnes A : ℝ) - 2 * n) / 7) :=
  (abwBound_iff_real _ _ _).1 h.theoremA

/-- A member of `E` is exceptional: its potential ratio exceeds `c*`. -/
theorem ExcFacts.cStar_lt_hRatio (h : ExcFacts A e p Dp Dm) : cStar < hRatio A := by
  rw [cStar_lt_hRatio_iff, h.perm, h.dplus, h.dminus]; exact h.exc

/-- `hE = 1.1031` bounds the potential ratio on every member of `E`. -/
theorem ExcFacts.hRatio_le_hE (h : ExcFacts A e p Dp Dm) : hRatio A ≤ hE := by
  have key := (hRatio_le_iff_hUpper A 11031 10000 (by norm_num)).2
    (by rw [h.perm, h.dplus, h.dminus]; exact h.hle)
  rw [hE]
  convert key using 1
  norm_num

end

/-! ### The 15 members of `E` -/

/-- `E01`: K₂; graph6 `A_`; 2 vertices, 1 edge, pm = 1. -/
def E01 : Matrix (Fin 1) (Fin 1) ℕ := Matrix.of ![
  ![1]]

theorem E01_facts : ExcFacts E01 1 1 4 0 where
  zeroOne := by decide +kernel
  c4free := by decide +kernel
  ones := by decide +kernel
  perm := by rw [← permRec_eq_permanent]; decide +kernel
  dplus := by decide +kernel
  dminus := by decide +kernel
  bound := by decide +kernel
  exc := by decide +kernel
  hle := by decide +kernel

/-- `E02`: C₆; graph6 `EqCg`; 6 vertices, 6 edges, pm = 2. -/
def E02 : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of ![
  ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]]

theorem E02_facts : ExcFacts E02 6 2 6 0 where
  zeroOne := by decide +kernel
  c4free := by decide +kernel
  ones := by decide +kernel
  perm := by rw [← permRec_eq_permanent]; decide +kernel
  dplus := by decide +kernel
  dminus := by decide +kernel
  bound := by decide +kernel
  exc := by decide +kernel
  hle := by decide +kernel

/-- `E03`: θ(3,3,3); graph6 `GqOOPK`; 8 vertices, 9 edges, pm = 3. -/
def E03 : Matrix (Fin 4) (Fin 4) ℕ := Matrix.of ![
  ![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1], ![0, 1, 1, 1]]

theorem E03_facts : ExcFacts E03 9 3 6 0 where
  zeroOne := by decide +kernel
  c4free := by decide +kernel
  ones := by decide +kernel
  perm := by rw [← permRec_eq_permanent]; decide +kernel
  dplus := by decide +kernel
  dminus := by decide +kernel
  bound := by decide +kernel
  exc := by decide +kernel
  hle := by decide +kernel

/-- `E04`: C₈; graph6 `GqC_GS`; 8 vertices, 8 edges, pm = 2. -/
def E04 : Matrix (Fin 4) (Fin 4) ℕ := Matrix.of ![
  ![1, 1, 0, 0], ![1, 0, 1, 0], ![0, 1, 0, 1], ![0, 0, 1, 1]]

theorem E04_facts : ExcFacts E04 8 2 8 0 where
  zeroOne := by decide +kernel
  c4free := by decide +kernel
  ones := by decide +kernel
  perm := by rw [← permRec_eq_permanent]; decide +kernel
  dplus := by decide +kernel
  dminus := by decide +kernel
  bound := by decide +kernel
  exc := by decide +kernel
  hle := by decide +kernel

/-- `E05`: M₈ (C₆ with a pendant path of length 2); graph6 `GqOOPC`; 8 vertices, 8 edges, pm = 2. -/
def E05 : Matrix (Fin 4) (Fin 4) ℕ := Matrix.of ![
  ![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1], ![0, 1, 0, 1]]

theorem E05_facts : ExcFacts E05 8 2 8 0 where
  zeroOne := by decide +kernel
  c4free := by decide +kernel
  ones := by decide +kernel
  perm := by rw [← permRec_eq_permanent]; decide +kernel
  dplus := by decide +kernel
  dminus := by decide +kernel
  bound := by decide +kernel
  exc := by decide +kernel
  hle := by decide +kernel

/-- `E06`: θ(3,3,3,3); graph6 `IqP?_OCGw`; 10 vertices, 12 edges, pm = 4. -/
def E06 : Matrix (Fin 5) (Fin 5) ℕ := Matrix.of ![
  ![1, 1, 0, 0, 0], ![1, 0, 1, 0, 0], ![1, 0, 0, 1, 0], ![1, 0, 0, 0, 1],
  ![0, 1, 1, 1, 1]]

theorem E06_facts : ExcFacts E06 12 4 8 2 where
  zeroOne := by decide +kernel
  c4free := by decide +kernel
  ones := by decide +kernel
  perm := by rw [← permRec_eq_permanent]; decide +kernel
  dplus := by decide +kernel
  dminus := by decide +kernel
  bound := by decide +kernel
  exc := by decide +kernel
  hle := by decide +kernel

/-- `E07`: 10 vertices, degrees 3333222222; graph6 `IqOO_OdG_`; 10 vertices, 12 edges, pm = 4. -/
def E07 : Matrix (Fin 5) (Fin 5) ℕ := Matrix.of ![
  ![1, 1, 0, 0, 0], ![1, 0, 1, 1, 0], ![1, 0, 0, 0, 1], ![0, 1, 1, 0, 1],
  ![0, 1, 0, 1, 0]]

theorem E07_facts : ExcFacts E07 12 4 6 0 where
  zeroOne := by decide +kernel
  c4free := by decide +kernel
  ones := by decide +kernel
  perm := by rw [← permRec_eq_permanent]; decide +kernel
  dplus := by decide +kernel
  dminus := by decide +kernel
  bound := by decide +kernel
  exc := by decide +kernel
  hle := by decide +kernel

/-- `E08`: 10 vertices, degrees 4322222221; graph6 `IqP?_OCGW`; 10 vertices, 11 edges, pm = 3. -/
def E08 : Matrix (Fin 5) (Fin 5) ℕ := Matrix.of ![
  ![1, 1, 0, 0, 0], ![1, 0, 1, 0, 0], ![1, 0, 0, 1, 0], ![1, 0, 0, 0, 1],
  ![0, 1, 0, 1, 1]]

theorem E08_facts : ExcFacts E08 11 3 9 1 where
  zeroOne := by decide +kernel
  c4free := by decide +kernel
  ones := by decide +kernel
  perm := by rw [← permRec_eq_permanent]; decide +kernel
  dplus := by decide +kernel
  dminus := by decide +kernel
  bound := by decide +kernel
  exc := by decide +kernel
  hle := by decide +kernel

/-- `E09`: 12 vertices, degrees 332222222222; graph6 `KsP?OG_?G__W`; 12 vertices, 13 edges, pm = 4. -/
def E09 : Matrix (Fin 6) (Fin 6) ℕ := Matrix.of ![
  ![1, 1, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 1],
  ![0, 0, 1, 0, 0, 1], ![0, 0, 0, 1, 1, 0]]

theorem E09_facts : ExcFacts E09 13 4 10 0 where
  zeroOne := by decide +kernel
  c4free := by decide +kernel
  ones := by decide +kernel
  perm := by rw [← permRec_eq_permanent]; decide +kernel
  dplus := by decide +kernel
  dminus := by decide +kernel
  bound := by decide +kernel
  exc := by decide +kernel
  hle := by decide +kernel

/-- `E10`: 12 vertices, degrees 333322222222 (first); graph6 `KsP?OG_?G__Y`; 12 vertices, 14 edges, pm = 5. -/
def E10 : Matrix (Fin 6) (Fin 6) ℕ := Matrix.of ![
  ![1, 1, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 1],
  ![0, 0, 1, 0, 0, 1], ![0, 0, 0, 1, 1, 1]]

theorem E10_facts : ExcFacts E10 14 5 8 0 where
  zeroOne := by decide +kernel
  c4free := by decide +kernel
  ones := by decide +kernel
  perm := by rw [← permRec_eq_permanent]; decide +kernel
  dplus := by decide +kernel
  dminus := by decide +kernel
  bound := by decide +kernel
  exc := by decide +kernel
  hle := by decide +kernel

/-- `E11`: 12 vertices, degrees 333322222222 (second); graph6 `KsP?OOCG`AAC`; 12 vertices, 14 edges, pm = 5. -/
def E11 : Matrix (Fin 6) (Fin 6) ℕ := Matrix.of ![
  ![1, 1, 1, 0, 0, 0], ![1, 0, 0, 1, 1, 0], ![1, 0, 0, 0, 0, 1], ![0, 1, 0, 1, 0, 0],
  ![0, 1, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 1]]

theorem E11_facts : ExcFacts E11 14 5 8 0 where
  zeroOne := by decide +kernel
  c4free := by decide +kernel
  ones := by decide +kernel
  perm := by rw [← permRec_eq_permanent]; decide +kernel
  dplus := by decide +kernel
  dminus := by decide +kernel
  bound := by decide +kernel
  exc := by decide +kernel
  hle := by decide +kernel

/-- `E12`: 14 vertices, degrees 33333322222222; graph6 `MsP?OOC@@CCGCGCC?`; 14 vertices, 17 edges, pm = 8. -/
def E12 : Matrix (Fin 7) (Fin 7) ℕ := Matrix.of ![
  ![1, 1, 1, 0, 0, 0, 0], ![1, 0, 0, 1, 1, 0, 0], ![1, 0, 0, 0, 0, 1, 1], ![0, 1, 0, 1, 0, 0, 0],
  ![0, 1, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 0, 1]]

theorem E12_facts : ExcFacts E12 17 8 8 0 where
  zeroOne := by decide +kernel
  c4free := by decide +kernel
  ones := by decide +kernel
  perm := by rw [← permRec_eq_permanent]; decide +kernel
  dplus := by decide +kernel
  dminus := by decide +kernel
  bound := by decide +kernel
  exc := by decide +kernel
  hle := by decide +kernel

/-- `E13`: 14 vertices, degrees 43322222222222; graph6 `MsPA?OC?`??@C@?[?`; 14 vertices, 16 edges, pm = 6. -/
def E13 : Matrix (Fin 7) (Fin 7) ℕ := Matrix.of ![
  ![1, 1, 1, 0, 0, 0, 0], ![1, 0, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 0, 1, 0],
  ![0, 1, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 1], ![0, 0, 0, 1, 1, 1, 0]]

theorem E13_facts : ExcFacts E13 16 6 11 1 where
  zeroOne := by decide +kernel
  c4free := by decide +kernel
  ones := by decide +kernel
  perm := by rw [← permRec_eq_permanent]; decide +kernel
  dplus := by decide +kernel
  dminus := by decide +kernel
  bound := by decide +kernel
  exc := by decide +kernel
  hle := by decide +kernel

/-- `E14`: 14 vertices, degrees 33332222222222; graph6 `MsP?OG_G?@?ACB?o?`; 14 vertices, 16 edges, pm = 6. -/
def E14 : Matrix (Fin 7) (Fin 7) ℕ := Matrix.of ![
  ![1, 1, 1, 0, 0, 0, 0], ![1, 0, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 1, 0],
  ![0, 1, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 1, 1], ![0, 0, 0, 1, 1, 0, 0]]

theorem E14_facts : ExcFacts E14 16 6 10 0 where
  zeroOne := by decide +kernel
  c4free := by decide +kernel
  ones := by decide +kernel
  perm := by rw [← permRec_eq_permanent]; decide +kernel
  dplus := by decide +kernel
  dminus := by decide +kernel
  bound := by decide +kernel
  exc := by decide +kernel
  hle := by decide +kernel

/-- `E15`: 16 vertices, degrees 4433222222222222; graph6 `Os`AA?C?_AC??@C?`?O@o`; 16 vertices, 19 edges, pm = 9. -/
def E15 : Matrix (Fin 8) (Fin 8) ℕ := Matrix.of ![
  ![1, 1, 1, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 0, 0, 1, 0],
  ![0, 1, 0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 0, 1], ![0, 0, 0, 1, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 1, 1, 0]]

theorem E15_facts : ExcFacts E15 19 9 12 2 where
  zeroOne := by decide +kernel
  c4free := by decide +kernel
  ones := by decide +kernel
  perm := by rw [← permRec_eq_permanent]; decide +kernel
  dplus := by decide +kernel
  dminus := by decide +kernel
  bound := by decide +kernel
  exc := by decide +kernel
  hle := by decide +kernel

/-! ### Parallel threads with adjacent ends: `θ(1,5,5)` and `θ(3,3,5)`

Table 2's bound `0.98464` for parallel threads (rule P6) is attained by these two graphs
(clean-room audit): both have `h/c* = 9/(μ¹² θ⁴) = 0.98463125`. -/

/-- `θ(1,5,5)`: poles joined by paths with 1, 5 and 5 edges (10 vertices). -/
def theta155 : Matrix (Fin 5) (Fin 5) ℕ := Matrix.of ![
  ![1, 1, 0, 1, 0], ![0, 1, 1, 0, 0], ![1, 0, 1, 0, 0], ![0, 0, 0, 1, 1], ![1, 0, 0, 0, 1]]

/-- `θ(3,3,5)`: poles joined by paths with 3, 3 and 5 edges (10 vertices). -/
def theta335 : Matrix (Fin 5) (Fin 5) ℕ := Matrix.of ![
  ![0, 1, 1, 1, 0], ![1, 1, 0, 0, 0], ![1, 0, 1, 0, 0], ![0, 0, 0, 1, 1], ![1, 0, 0, 0, 1]]

theorem theta155_facts : IsZeroOne theta155 ∧ IsC4Free theta155 ∧ numOnes theta155 = 11 ∧
    theta155.permanent = 3 ∧ defPlus theta155 = 8 ∧ defMinus theta155 = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel,
    by decide +kernel⟩
  rw [← permRec_eq_permanent]; decide +kernel

theorem theta335_facts : IsZeroOne theta335 ∧ IsC4Free theta335 ∧ numOnes theta335 = 11 ∧
    theta335.permanent = 3 ∧ defPlus theta335 = 8 ∧ defMinus theta335 = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel,
    by decide +kernel⟩
  rw [← permRec_eq_permanent]; decide +kernel

/-- `9/(μ¹² θ⁴) ≤ 0.98464` (value 0.98463125); integer form `9⁷ ≤ 0.98464⁷ · 24⁶ · θ²⁸`. -/
theorem nine_div_le : 9 / (μ ^ 12 * θ ^ 4) ≤ 0.98464 := by
  have hμ := μ_pos; have hθ := θ_pos
  rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (7 : ℕ) ≠ 0),
    show (9 / (μ ^ 12 * θ ^ 4)) ^ 7 = 9 ^ 7 / ((μ ^ 14) ^ 6 * θ ^ 28) by ring, μ_pow_fourteen, θ]
  norm_num

/-- **Table 2, parallel threads with adjacent ends:** `h(θ(1,5,5)) ≤ 0.98464 · c*`. -/
theorem theta155_hRatio_le : hRatio theta155 ≤ 0.98464 * cStar := by
  have hμ := μ_pos; have hθ := θ_pos
  obtain ⟨-, -, -, hp, hd, hm⟩ := theta155_facts
  have e : hRatio theta155 = 9 / (μ ^ 12 * θ ^ 4) * cStar := by
    rw [hRatio, Ψ, hp, hd, hm, cStar]
    field_simp; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right nine_div_le cStar_pos.le

/-- **Table 2, parallel threads with adjacent ends:** `h(θ(3,3,5)) ≤ 0.98464 · c*`. -/
theorem theta335_hRatio_le : hRatio theta335 ≤ 0.98464 * cStar := by
  have hμ := μ_pos; have hθ := θ_pos
  obtain ⟨-, -, -, hp, hd, hm⟩ := theta335_facts
  have e : hRatio theta335 = 9 / (μ ^ 12 * θ ^ 4) * cStar := by
    rw [hRatio, Ψ, hp, hd, hm, cStar]
    field_simp; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right nine_div_le cStar_pos.le

/-! ### Bridges with an exceptional side -/

/-- `6 θ₀ / (θ μ⁸) ≤ 0.99212` (value 0.9921140); integer form via 42nd powers. -/
theorem six_θ₀_div_le : 6 * θ₀ / (θ * μ ^ 8) ≤ 0.99212 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (42 : ℕ) ≠ 0),
    show (6 * θ₀ / (θ * μ ^ 8)) ^ 42 = 6 ^ 42 * θ₀ ^ 42 / (θ ^ 42 * (μ ^ 42) ^ 8) by ring,
    θ₀_pow_42, μ_pow_42, θ]
  norm_num

/-- **Bridge with an exceptional side, the worst case** (`runs/final_checks.py` (3)): a bridge
`st` never used, `S = C₆` attached at a vertex `s` of degree 3 in `H` (factor `r(3) = θ`), the
other side bounded by 1 with `r(d_t) ≤ θ₀`: `θ · θ₀ · h(C₆) ≤ 0.99212 · c*` (value 0.9921140).
Table 2's bridge entry `≤ 0.91` does not cover this configuration. -/
theorem bridge_C6_le : θ * θ₀ * hRatio E02 ≤ 0.99212 * cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have h := E02_facts
  have e : θ * θ₀ * hRatio E02 = 6 * θ₀ / (θ * μ ^ 8) * cStar := by
    rw [hRatio, Ψ, h.perm, h.dplus, h.dminus, cStar]
    field_simp; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right six_θ₀_div_le cStar_pos.le

/-! ### The equality cases: the Heawood graph (Fano plane) and `C₆` -/

/-- Equality in Theorem A, integer form. -/
def ABWEq (n e p : ℕ) : Prop :=
  p ^ 21 * 2 ^ (7 * e) * 24 ^ (3 * (2 * n - e)) = 2 ^ (21 * n) * 24 ^ (3 * (e - 2 * n))

instance (n e p : ℕ) : Decidable (ABWEq n e p) := by unfold ABWEq; infer_instance

/-- The incidence matrix of the Fano plane, lines `{i, i+1, i+3} mod 7`: the biadjacency matrix
of the Heawood graph. -/
def fano : Matrix (Fin 7) (Fin 7) ℕ := Matrix.of ![
  ![1, 1, 0, 1, 0, 0, 0], ![0, 1, 1, 0, 1, 0, 0], ![0, 0, 1, 1, 0, 1, 0], ![0, 0, 0, 1, 1, 0, 1],
  ![1, 0, 0, 0, 1, 1, 0], ![0, 1, 0, 0, 0, 1, 1], ![1, 0, 1, 0, 0, 0, 1]]

theorem fano_eq_lines : fano = Matrix.of fun i j =>
    if (j.val + 7 - i.val) % 7 = 0 ∨ (j.val + 7 - i.val) % 7 = 1 ∨ (j.val + 7 - i.val) % 7 = 3
    then 1 else 0 := by
  ext i j; revert i j; decide +kernel

theorem fano_zeroOne : IsZeroOne fano := by decide +kernel
theorem fano_c4free : IsC4Free fano := by decide +kernel
theorem fano_ones : numOnes fano = 21 := by decide +kernel

/-- `perm(Fano) = 24`. -/
theorem fano_perm : fano.permanent = 24 := by rw [← permRec_eq_permanent]; decide +kernel

/-- Equality in Theorem A for the Heawood graph (integer form). -/
theorem fano_equality : ABWEq 7 (numOnes fano) fano.permanent := by
  rw [fano_ones, fano_perm]; decide +kernel

/-- Equality in Theorem A for the Heawood graph: `perm = 2^(n - e/3) · 24^((e - 2n)/7)`. -/
theorem fano_equality_real : (fano.permanent : ℝ) =
    (2 : ℝ) ^ ((7 : ℝ) - numOnes fano / 3) * (24 : ℝ) ^ (((numOnes fano : ℝ) - 2 * 7) / 7) := by
  rw [fano_ones, fano_perm]; norm_num

/-- The biadjacency matrix of `C₆` (rows `i` meet columns `i`, `i+1 mod 3`). -/
def c6 : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of ![![1, 1, 0], ![0, 1, 1], ![1, 0, 1]]

theorem c6_zeroOne : IsZeroOne c6 := by decide +kernel
theorem c6_c4free : IsC4Free c6 := by decide +kernel
theorem c6_ones : numOnes c6 = 6 := by decide +kernel

/-- `perm(C₆) = 2`. -/
theorem c6_perm : c6.permanent = 2 := by rw [← permRec_eq_permanent]; decide +kernel

/-- Equality in Theorem A for `C₆` (integer form). -/
theorem c6_equality : ABWEq 3 (numOnes c6) c6.permanent := by
  rw [c6_ones, c6_perm]; decide +kernel

/-- Equality in Theorem A for `C₆`: `perm = 2^(n - e/3) · 24^((e - 2n)/7)`. -/
theorem c6_equality_real : (c6.permanent : ℝ) =
    (2 : ℝ) ^ ((3 : ℝ) - numOnes c6 / 3) * (24 : ℝ) ^ (((numOnes c6 : ℝ) - 2 * 3) / 7) := by
  rw [c6_ones, c6_perm]; norm_num

/-- The Heawood graph minus two adjacent vertices (row 0 and column 0 of `fano`). -/
def heawoodMinusEdge : Matrix (Fin 6) (Fin 6) ℕ := fano.submatrix Fin.succ Fin.succ

theorem heawoodMinusEdge_perm : heawoodMinusEdge.permanent = 8 := by
  rw [← permRec_eq_permanent]; decide +kernel

theorem heawoodMinusEdge_defPlus : defPlus heawoodMinusEdge = 4 := by decide +kernel
theorem heawoodMinusEdge_defMinus : defMinus heawoodMinusEdge = 0 := by decide +kernel

/-- The equality case of the cubic step: `h = c*` exactly for the Heawood graph minus two adjacent
vertices (this is `μ¹⁴ = 24`). -/
theorem heawoodMinusEdge_hRatio : hRatio heawoodMinusEdge = cStar := by
  have hμ := μ_pos; have hθ := θ_pos
  rw [hRatio, Ψ, heawoodMinusEdge_perm, heawoodMinusEdge_defPlus, heawoodMinusEdge_defMinus, cStar]
  field_simp
  rw [show μ ^ 2 * (μ ^ (2 * 6) * θ ^ 4) = μ ^ 14 * θ ^ 4 by ring, μ_pow_fourteen]
  ring

end ABW
