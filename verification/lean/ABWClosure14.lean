import ABWClosure13

/-!
# Milestone 6: the `M₈` gap (closure file)

`M₈ = E05` (`C₆` with a pendant path of length 2) is excluded from P4\*, so a thread child (rule
P7) may split off an `M₈` component attached by 2 or 3 edges from the deleted thread ends
(`runs/audit_independent/m8gap.py`, PROOF_general §7). That child is then bounded by
`h(M₈) · b(Y)` (`Y` the rest), not by its class bound. Here `h(M₈) = 2 μ⁻⁸ θ⁻⁸ = 0.9046414`
(`hRatio_E05_le`: `≤ 0.90465`), so `h(M₈) ≤ 1 < 1.0337 c*`.

**Structure.** Let `y` be the leaf of `M₈` (degree 1 in `M₈`), `x` its neighbour, `c₀ … c₅` the
cycle with `c₀ ∼ x`.

* `y` has degree `≥ 2` in `H` (rule P1 comes first), and its only possible further neighbours
  are the deleted thread ends (interior thread vertices have degree 2). So `y` is adjacent to a
  thread end and has degree exactly 2 in `H`.
* **Odd threads** (`M₈ ∌ q`; the case `q ∈ M₈` is `farend_rule`): `M₈` is attached through `p₀`
  alone. With one edge it is a bridge (P3), so `p₀ ∼ y` and `p₀ ∼ c₂` (or `c₄`; these are the only
  vertices apart from `y` in its class), and `c₂` has degree 3 in `H`. If `p₀` had no further
  neighbour, the thread edge at `p₀` would be a bridge, so `deg p₀ ≥ 4`.
* **Even threads**: some end is adjacent to `y` (degree 2).

The rule lemmas below need only these degree facts and the bound `≤ 0.90465` for the split
child, so they cover every attachment of `M₈` (2, 3 or more edges):

* `thread_odd_rule_M8`: `deg p₀ ≥ 4`, two neighbours of `p₀` off the thread of degree `≤ 3`
  (worst case `b = deg q = 3`, `L = 1`: factor `0.99694`);
* `thread_even_rule_M8`: ends not adjacent, one neighbour of an end off the thread of degree
  `≤ 3` (worst case `L = 2`, ends `(3, 3)`: `0.97415`; `m8gap.py` reports `0.96864` with the
  exact `b(Y)`).

The other child is bounded by its class bound, as in `thread_odd_rule_num` /
`thread_even_rule_num`.
-/

open Matrix Finset

namespace ABW

/-! ### `h(M₈)` -/

/-- `h(M₈) ≤ 0.90465` (exact value `2 μ⁻⁸ θ⁻⁸ = 0.9046414`). -/
theorem hRatio_E05_le : hRatio E05 ≤ 0.90465 := by
  have key := (hRatio_le_iff_hUpper E05 90465 100000 (by norm_num)).2
    (by rw [E05_facts.perm, E05_facts.dplus, E05_facts.dminus]; decide +kernel)
  convert key using 1
  norm_num

/-! ### The numeric inequalities -/

section Numeric

theorem m8_odd_b3 : μ⁻¹ ^ 2 * θ⁻¹ * (θ * θ ^ 2 * θ₀ ^ 2 * 0.90465) +
    μ⁻¹ ^ 2 * θ⁻¹ * (θ₀ * θ₀ ^ (2 * 3 - 4)) ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have hμ' : μ ≠ 0 := hμ.ne'; have hθ' : θ ≠ 0 := hθ.ne'
  have e : μ⁻¹ ^ 2 * θ⁻¹ * (θ * θ ^ 2 * θ₀ ^ 2 * 0.90465) + μ⁻¹ ^ 2 * θ⁻¹ * (θ₀ * θ₀ ^ (2 * 3 - 4)) =
      (θ ^ 2 * θ₀ ^ 2 * 0.90465 + θ₀ ^ 3 / θ) / μ ^ 2 := by
    norm_num; field_simp; ring
  rw [e, cStar, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (θ ^ 2 * θ₀ ^ 2 * 0.90465 + θ₀ ^ 3 / θ) * (3 * θ ^ 4)
      ≤ (θ ^ 2 * (0.8945098943 : ℝ) ^ 2 * 0.90465 + (0.8945098943 : ℝ) ^ 3 / θ) * (3 * θ ^ 4) := by
        gcongr <;> exact θ₀_le
    _ ≤ (1.2548346928 : ℝ) ^ 2 * (1.2548346928 : ℝ) ^ 2 := by norm_num [θ]
    _ ≤ μ ^ 2 * μ ^ 2 := by gcongr <;> exact μ_ge

theorem m8_odd_b4 : μ⁻¹ ^ 2 * θ⁻¹ * (θ ^ 2 * θ₀ ^ 3 * 0.90465 + θ₀ ^ 5) ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have hμ' : μ ≠ 0 := hμ.ne'; have hθ' : θ ≠ 0 := hθ.ne'
  have e : μ⁻¹ ^ 2 * θ⁻¹ * (θ ^ 2 * θ₀ ^ 3 * 0.90465 + θ₀ ^ 5) =
      (θ * θ₀ ^ 3 * 0.90465 + θ₀ ^ 5 / θ) / μ ^ 2 := by
    field_simp; ring
  rw [e, cStar, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (θ * θ₀ ^ 3 * 0.90465 + θ₀ ^ 5 / θ) * (3 * θ ^ 4)
      ≤ (θ * (0.8945098943 : ℝ) ^ 3 * 0.90465 + (0.8945098943 : ℝ) ^ 5 / θ) * (3 * θ ^ 4) := by
        gcongr <;> exact θ₀_le
    _ ≤ (1.2548346928 : ℝ) ^ 2 * (1.2548346928 : ℝ) ^ 2 := by norm_num [θ]
    _ ≤ μ ^ 2 * μ ^ 2 := by gcongr <;> exact μ_ge

theorem m8_even_33 : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (θ * θ * cStar) +
    0.90465 * (μ⁻¹ ^ 4 * θ⁻¹ * θ₀⁻¹ * (θ₀ ^ 2 * θ₀ ^ 2)) ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have hμ' : μ ≠ 0 := hμ.ne'; have hθ' : θ ≠ 0 := hθ.ne'; have hθ₀' : θ₀ ≠ 0 := hθ₀.ne'
  have e : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (θ * θ * cStar) +
      0.90465 * (μ⁻¹ ^ 4 * θ⁻¹ * θ₀⁻¹ * (θ₀ ^ 2 * θ₀ ^ 2)) =
      1 / (3 * θ ^ 4) + 0.90465 * θ₀ ^ 3 / (θ * μ ^ 4) := by
    rw [cStar]; field_simp; ring
  rw [e, cStar]
  calc 1 / (3 * θ ^ 4) + 0.90465 * θ₀ ^ 3 / (θ * μ ^ 4)
      ≤ 1 / (3 * θ ^ 4) + 0.90465 * (0.8945098943 : ℝ) ^ 3 / (θ * (1.2548346928 : ℝ) ^ 4) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

theorem m8_even_34 : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (θ * θ₀ * cStar) +
    0.90465 * (μ⁻¹ ^ 4 * θ⁻¹ * θ₀⁻¹ * (θ₀ ^ 2 * θ₀ ^ 4)) ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have hμ' : μ ≠ 0 := hμ.ne'; have hθ' : θ ≠ 0 := hθ.ne'; have hθ₀' : θ₀ ≠ 0 := hθ₀.ne'
  have e : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (θ * θ₀ * cStar) +
      0.90465 * (μ⁻¹ ^ 4 * θ⁻¹ * θ₀⁻¹ * (θ₀ ^ 2 * θ₀ ^ 4)) =
      θ₀ / (3 * θ ^ 5) + 0.90465 * θ₀ ^ 5 / (θ * μ ^ 4) := by
    rw [cStar]; field_simp; ring
  rw [e, cStar]
  calc θ₀ / (3 * θ ^ 5) + 0.90465 * θ₀ ^ 5 / (θ * μ ^ 4)
      ≤ (0.8945098943 : ℝ) / (3 * θ ^ 5) +
          0.90465 * (0.8945098943 : ℝ) ^ 5 / (θ * (1.2548346928 : ℝ) ^ 4) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

theorem m8_even_43 : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (θ₀ * θ * cStar) +
    0.90465 * (μ⁻¹ ^ 4 * θ⁻¹ * θ₀⁻¹ * (θ₀ ^ 4 * θ₀ ^ 2)) ≤ cStar := by
  have := m8_even_34
  calc μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (θ₀ * θ * cStar) + 0.90465 * (μ⁻¹ ^ 4 * θ⁻¹ * θ₀⁻¹ * (θ₀ ^ 4 * θ₀ ^ 2))
      = μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (θ * θ₀ * cStar) +
          0.90465 * (μ⁻¹ ^ 4 * θ⁻¹ * θ₀⁻¹ * (θ₀ ^ 2 * θ₀ ^ 4)) := by ring
    _ ≤ cStar := this

theorem m8_even_44 : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (θ₀ * θ₀ * 1) +
    0.90465 * (μ⁻¹ ^ 4 * θ⁻¹ * θ₀⁻¹ * (θ₀ ^ 4 * θ₀ ^ 4)) ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have hμ' : μ ≠ 0 := hμ.ne'; have hθ' : θ ≠ 0 := hθ.ne'; have hθ₀' : θ₀ ≠ 0 := hθ₀.ne'
  have e : μ⁻¹ ^ 2 * θ⁻¹ ^ 2 * (θ₀ * θ₀ * 1) +
      0.90465 * (μ⁻¹ ^ 4 * θ⁻¹ * θ₀⁻¹ * (θ₀ ^ 4 * θ₀ ^ 4)) =
      θ₀ ^ 2 / (θ ^ 2 * μ ^ 2) + 0.90465 * θ₀ ^ 7 / (θ * μ ^ 4) := by
    field_simp; ring
  rw [e, cStar]
  calc θ₀ ^ 2 / (θ ^ 2 * μ ^ 2) + 0.90465 * θ₀ ^ 7 / (θ * μ ^ 4)
      ≤ (0.8945098943 : ℝ) ^ 2 / (θ ^ 2 * (1.2548346928 : ℝ) ^ 2) +
          0.90465 * (0.8945098943 : ℝ) ^ 7 / (θ * (1.2548346928 : ℝ) ^ 4) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

end Numeric

/-! ### Products with low factors -/

theorem prod_r_le_two_low {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℕ} {y₁ y₂ : α}
    (hy : y₁ ≠ y₂) (h₁ : y₁ ∈ s) (h₂ : y₂ ∈ s) (hd₁ : f y₁ ≤ 3) (hd₂ : f y₂ ≤ 3) :
    ∏ x ∈ s, r (f x) ≤ θ ^ 2 * θ₀ ^ (s.card - 2) := by
  have hθ := θ_pos; have hθ₀ := θ₀_pos
  have h₂' : y₂ ∈ s.erase y₁ := mem_erase.mpr ⟨hy.symm, h₂⟩
  rw [← mul_prod_erase s _ h₁, ← mul_prod_erase _ _ h₂', r_of_le hd₁, r_of_le hd₂]
  have hc : ((s.erase y₁).erase y₂).card = s.card - 2 := by
    rw [card_erase_of_mem h₂', card_erase_of_mem h₁]; omega
  have := prod_r_le_finset ((s.erase y₁).erase y₂) f
  rw [hc] at this
  calc θ * (θ * ∏ x ∈ (s.erase y₁).erase y₂, r (f x)) ≤ θ * (θ * θ₀ ^ (s.card - 2)) := by
        gcongr
    _ = θ ^ 2 * θ₀ ^ (s.card - 2) := by ring

theorem prod_r_le_one_low {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℕ} {y : α}
    (h : y ∈ s) (hd : f y ≤ 3) : ∏ x ∈ s, r (f x) ≤ θ * θ₀ ^ (s.card - 1) := by
  have hθ := θ_pos
  rw [← mul_prod_erase s _ h, r_of_le hd]
  have := prod_r_le_finset (s.erase y) f
  rw [card_erase_of_mem h] at this
  exact mul_le_mul_of_nonneg_left this hθ.le

/-! ### The rules -/

section Rules

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ} {m : ℕ}

theorem thread_K_le (m : ℕ) : μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m + 1) ≤ μ⁻¹ ^ 2 * θ⁻¹ := by
  have hμ := μ_pos; have hθ := θ_pos
  have hq := q_pow_le (l := m) (l₀ := 0) (Nat.zero_le m)
  rw [pow_zero] at hq
  calc μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m + 1) = μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m := by
        rw [mul_pow, ← pow_mul, ← pow_mul]; ring
    _ ≤ μ⁻¹ ^ 2 * θ⁻¹ * 1 := by gcongr
    _ = μ⁻¹ ^ 2 * θ⁻¹ := mul_one _

theorem thread_K'_le {m : ℕ} (hm : 1 ≤ m) : μ⁻¹ ^ (2 * m) * θ⁻¹ ^ (2 * m) ≤ μ⁻¹ ^ 2 * θ⁻¹ ^ 2 := by
  have hq := q_pow_le (l := m) (l₀ := 1) hm
  rw [pow_one] at hq
  calc μ⁻¹ ^ (2 * m) * θ⁻¹ ^ (2 * m) = (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ μ⁻¹ ^ 2 * θ⁻¹ ^ 2 := hq

/-- **P7, odd thread, the child `H - P - p₀` splits off `M₈` (`m8gap.py`).** `p₀ = cs 0` has
degree `≥ 4` and two neighbours off the thread of degree `≤ 3` (`y` and `c₂` of `M₈`); the split
child is bounded by `0.90465 ≥ h(M₈) · b(Y)` (`b(Y) ≤ 1`), the other child `H - P - q` by its
class bound. Then `pm(H) ≤ c* Ψ(H)`. -/
theorem thread_odd_rule_M8 (h : OddThreadIn A R C rs cs m) (ha : 4 ≤ cdeg A R (cs 0))
    (hb : 3 ≤ cdeg A R (cs (m + 1))) {y₁ y₂ : ι} (hy : y₁ ≠ y₂)
    (hy₁ : y₁ ∈ (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0))
    (hy₂ : y₂ ∈ (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0))
    (hd₁ : rdeg A C y₁ ≤ 3) (hd₂ : rdeg A C y₂ ≤ 3) {B₁ B₂ : ℝ}
    (hIH₁ : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₁)
    (hB₁ : B₁ ≤ 0.90465)
    (hIH₂ : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs) B₂)
    (hB₂ : B₂ ≤ cb (cdeg A R (cs 0) ::
      degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0))
        (rdeg A C))) :
    IHBound A R C cStar := by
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
other child `H - P` by its class bound. Then `pm(H) ≤ c* Ψ(H)`. -/
theorem thread_even_rule_M8 (h : EvenThreadIn A R C rs cs m) (hadj : A (rs m) (cs 0) = 0)
    (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m))
    (hlow : (∃ i ∈ (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0),
        rdeg A C i ≤ 3) ∨
      ∃ j ∈ (C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0), cdeg A R j ≤ 3)
    {B₁ B₂ : ℝ}
    (hIH₁ : IHBound A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁)
    (hB₁ : B₁ ≤ cb [cdeg A R (cs 0), rdeg A C (rs m)])
    (hIH₂ : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂)
    (hB₂ : B₂ ≤ 0.90465) :
    IHBound A R C cStar := by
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

end Rules

end ABW
