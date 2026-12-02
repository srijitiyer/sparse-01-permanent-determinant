import ABWClosure14
import ABWRulesT12

/-!
# Milestone 6: T1/T2 grandchildren containing an exceptional component (closure file)

The two-level certificates T1 and T2 (`ABWRulesT12`) bound each inner grandchild by its class bound
`cb`, so they assume that no grandchild has an exceptional component. `ABWClosure8` treats a
grandchild that *is* a member. Here a grandchild may *contain* an exceptional component `Z`
(`runs/t12_thresh.py`).

**The bound of such a grandchild.** It is `h(Z) · b(rest)` with `b(rest) ≤ 1`, so it is at most
`h(Z)` (absolute), while the factor `Ψ(grandchild)/Ψ(H)` is at most its all-high value. This is
the model of `t12_thresh.py`. One grandchild of each inner expansion may be exceptional.

* **T2** (`t2_rule_exc`): one of the two grandchildren may have any bound `≤ hE = 1.1031`, i.e.
  any single exceptional component (`C₆` included). The certificate stays `≤ 0.97431`
  (`t2_exc_closed`). (`t12_thresh.py` reports the tolerance 1.0641; its model bounds the other
  grandchild by `1` instead of by `c*`, which is its class bound since `q` has degree 2 there.)
* **T1** (`t1_rule_exc`): in each child, one of the two grandchildren may have bound `≤ 1.0834`
  (the tolerance of `t12_thresh.py`; the exact threshold is 1.08365). `K₂` (1.0591) and
  `θ(3,3,3)` (1.0508) fit; `C₆` (1.1031) does not, and a `C₆` component there is cut off by at
  most three edges from vertices of degree `≥ 3`, so P4\* applies first (M7).
-/

open Finset

namespace ABW

/-! ### Arithmetic -/

section Arith

/-- A T2 grandchild's factor without its class bound. -/
noncomputable def t2GrandX (dx dy : ℕ) (Nx : List ℕ) : ℝ :=
  μ⁻¹ ^ 4 / (ψ 2 * ψ 2 * ψ 3 * ψ dx) * (r 3 * r dy) * (Nx.map r).prod

theorem t2GrandX_le (dx dy : ℕ) (hdx : 4 ≤ dx) (hdy : 4 ≤ dy) (Nx : List ℕ)
    (hl : Nx.length = dx - 1) : t2GrandX dx dy Nx ≤ θ₀ ^ 5 / (θ * μ ^ 4) := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have hψ := ψ_pos dx
  have key := prod_r_le Nx
  rw [hl] at key
  have hq : 0 ≤ μ⁻¹ ^ 4 / (ψ 2 * ψ 2 * ψ 3 * ψ dx) * (r 3 * r dy) := by
    rw [ψ_two, ψ_three, r_of_le (le_refl 3), r_of_gt (by omega : 3 < dy)]; positivity
  calc t2GrandX dx dy Nx
      ≤ μ⁻¹ ^ 4 / (ψ 2 * ψ 2 * ψ 3 * ψ dx) * (r 3 * r dy) * θ₀ ^ (dx - 1) :=
        mul_le_mul_of_nonneg_left key hq
    _ = θ₀ * (θ₀ ^ (dx - 1) / ψ dx) / (θ * μ ^ 4) := by
        rw [ψ_two, ψ_three, r_of_le (le_refl 3), r_of_gt (by omega : 3 < dy)]
        field_simp; ring
    _ ≤ θ₀ * θ₀ ^ 4 / (θ * μ ^ 4) := by
        rw [θ₀_pow_div_ψ (by omega)]
        have hp : θ₀ ^ (2 * dx - 4) ≤ θ₀ ^ 4 :=
          pow_le_pow_of_le_one hθ₀.le θ₀_le_one (by omega)
        gcongr
    _ = θ₀ ^ 5 / (θ * μ ^ 4) := by ring

/-- The T2 closed form with one exceptional grandchild: `θ₀⁵ (c* + hE)/(θ μ⁴) + θ₀⁴/(θ² μ⁴)`
`≤ 0.97431 c*`. -/
theorem t2_exc_closed :
    θ₀ ^ 5 * cStar / (θ * μ ^ 4) + hE * (θ₀ ^ 5 / (θ * μ ^ 4)) + θ₀ ^ 4 / (θ ^ 2 * μ ^ 4) ≤
      0.97431 * cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have hμ' : μ ≠ 0 := hμ.ne'; have hθ' : θ ≠ 0 := hθ.ne'
  have e : θ₀ ^ 5 * cStar / (θ * μ ^ 4) + hE * (θ₀ ^ 5 / (θ * μ ^ 4)) + θ₀ ^ 4 / (θ ^ 2 * μ ^ 4) =
      θ₀ ^ 5 / (3 * θ ^ 5 * μ ^ 2) + hE * θ₀ ^ 5 / (θ * μ ^ 4) + θ₀ ^ 4 / (θ ^ 2 * μ ^ 4) := by
    rw [cStar]; field_simp; ring
  rw [e, cStar]
  calc θ₀ ^ 5 / (3 * θ ^ 5 * μ ^ 2) + hE * θ₀ ^ 5 / (θ * μ ^ 4) + θ₀ ^ 4 / (θ ^ 2 * μ ^ 4)
      ≤ (0.8945098943 : ℝ) ^ 5 / (3 * θ ^ 5 * (1.2548346928 : ℝ) ^ 2) +
          hE * (0.8945098943 : ℝ) ^ 5 / (θ * (1.2548346928 : ℝ) ^ 4) +
          (0.8945098943 : ℝ) ^ 4 / (θ ^ 2 * (1.2548346928 : ℝ) ^ 4) := by
        have := θ₀_le; have := μ_ge
        gcongr <;> first | exact θ₀_le | exact μ_ge | norm_num [hE]
    _ ≤ 0.97431 * ((1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4)) := by norm_num [θ, hE]
    _ ≤ 0.97431 * (μ ^ 2 / (3 * θ ^ 4)) := by gcongr; exact μ_ge

/-- A T1 grandchild's factor without its class bound. -/
noncomputable def t1GrandX (a b dy dz : ℕ) (Nz : List ℕ) : ℝ :=
  μ⁻¹ ^ 4 / (ψ 2 * ψ 3 * ψ 3 * ψ dz) * (r a * r b * r dy) * (Nz.map r).prod

/-- Its type-level bound (the all-high worst case of the second neighbours). -/
noncomputable def t1Gx (a b dy dz : ℕ) : ℝ := μ⁻¹ ^ 4 / θ * gT dz * (r a * r b * r dy)

theorem t1GrandX_le (a b dy dz : ℕ) (hdz : 2 ≤ dz) (Nz : List ℕ) (hl : Nz.length = dz - 1) :
    t1GrandX a b dy dz Nz ≤ t1Gx a b dy dz := by
  have hμ := μ_pos; have hθ := θ_pos; have hψ := ψ_pos dz
  have hra := r_pos a; have hrb := r_pos b; have hry := r_pos dy
  have key := prod_r_le Nz
  rw [hl] at key
  have hq : 0 ≤ μ⁻¹ ^ 4 / (ψ 2 * ψ 3 * ψ 3 * ψ dz) * (r a * r b * r dy) := by
    rw [ψ_two, ψ_three]; positivity
  calc t1GrandX a b dy dz Nz
      ≤ μ⁻¹ ^ 4 / (ψ 2 * ψ 3 * ψ 3 * ψ dz) * (r a * r b * r dy) * θ₀ ^ (dz - 1) :=
        mul_le_mul_of_nonneg_left key hq
    _ = μ⁻¹ ^ 4 / θ * (θ₀ ^ (dz - 1) / ψ dz) * (r a * r b * r dy) := by
        rw [ψ_two, ψ_three]; field_simp; ring
    _ ≤ t1Gx a b dy dz := by
        unfold t1Gx
        gcongr
        exact θ₀_pow_div_ψ_le_gT hdz

/-- The T1 closed form with one exceptional grandchild in each child (all four outer neighbours
high): `2.0834 · 6 θ³ θ₀⁷/μ⁶ ≤ 1` (value 0.99988). -/
theorem t1_exc_closed_allHigh : 2.0834 * (6 * θ ^ 3 * θ₀ ^ 7 / μ ^ 6) ≤ 1 := by
  have hμ := μ_pos; have hθ₀ := θ₀_pos; have hθ := θ_pos
  rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (42 : ℕ) ≠ 0),
    show (2.0834 * (6 * θ ^ 3 * θ₀ ^ 7 / μ ^ 6)) ^ 42 =
      2.0834 ^ 42 * 6 ^ 42 * θ ^ 126 * (θ₀ ^ 42) ^ 7 / (μ ^ 42) ^ 6 by ring,
    θ₀_pow_42, μ_pow_42, θ]
  norm_num

/-- The T1 closed form with one low outer neighbour and an exceptional grandchild:
`θ₀⁶ (c* + 1.0834)/μ⁴ + θ₀² c*/μ² ≤ c*` (value 0.97054). -/
theorem t1_exc_closed_oneLow :
    θ₀ ^ 6 * (cStar + 1.0834) / μ ^ 4 + θ₀ ^ 2 * cStar / μ ^ 2 ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have hμ' : μ ≠ 0 := hμ.ne'; have hθ' : θ ≠ 0 := hθ.ne'
  have e : θ₀ ^ 6 * (cStar + 1.0834) / μ ^ 4 + θ₀ ^ 2 * cStar / μ ^ 2 =
      θ₀ ^ 6 / (3 * θ ^ 4 * μ ^ 2) + 1.0834 * θ₀ ^ 6 / μ ^ 4 + θ₀ ^ 2 / (3 * θ ^ 4) := by
    rw [cStar]; field_simp; ring
  rw [e, cStar]
  calc θ₀ ^ 6 / (3 * θ ^ 4 * μ ^ 2) + 1.0834 * θ₀ ^ 6 / μ ^ 4 + θ₀ ^ 2 / (3 * θ ^ 4)
      ≤ (0.8945098943 : ℝ) ^ 6 / (3 * θ ^ 4 * (1.2548346928 : ℝ) ^ 2) +
          1.0834 * (0.8945098943 : ℝ) ^ 6 / (1.2548346928 : ℝ) ^ 4 +
          (0.8945098943 : ℝ) ^ 2 / (3 * θ ^ 4) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

end Arith


/-! ### The T1 value with one exceptional grandchild per child -/

section T1Exc

/-- The inner expansion of a T1 child with one exceptional grandchild (bound `1.0834`), either
one. -/
noncomputable def t1InX (a b c d : ℕ) : ℝ :=
  max (t1G a b d c + 1.0834 * t1Gx a b c d) (1.0834 * t1Gx a b d c + t1G a b c d)

/-- A T1 child: `min(class bound, inner expansion)`. -/
noncomputable def t1ChildX (a b c d : ℕ) : ℝ := min (t1One a b) (t1InX a b c d)

theorem t1Gx_allHigh {a b c d : ℕ} (h₁ : ¬ a ≤ 3) (h₂ : ¬ b ≤ 3) (h₃ : ¬ c ≤ 3) (h₄ : ¬ d ≤ 3) :
    t1InX a b c d = 2.0834 * (3 * θ ^ 3 * θ₀ ^ 7 / μ ^ 6) * cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e1 : t1G a b d c = 3 * θ ^ 3 * θ₀ ^ 7 / μ ^ 6 * cStar := by
    simp [t1G, gT, r, cb, h₁, h₂, h₃, h₄, cStar]; field_simp; ring
  have e2 : t1G a b c d = 3 * θ ^ 3 * θ₀ ^ 7 / μ ^ 6 * cStar := by
    simp [t1G, gT, r, cb, h₁, h₂, h₃, h₄, cStar]; field_simp; ring
  have e3 : t1Gx a b c d = 3 * θ ^ 3 * θ₀ ^ 7 / μ ^ 6 * cStar := by
    simp [t1Gx, gT, r, h₁, h₂, h₃, h₄, cStar]; field_simp; ring
  have e4 : t1Gx a b d c = 3 * θ ^ 3 * θ₀ ^ 7 / μ ^ 6 * cStar := by
    simp [t1Gx, gT, r, h₁, h₂, h₃, h₄, cStar]; field_simp; ring
  unfold t1InX
  rw [e1, e2, e3, e4, max_eq_left (le_of_eq (by ring))]; ring

theorem t1Gx_lowAB {a b c d : ℕ} (hab : (a ≤ 3 ∧ ¬ b ≤ 3) ∨ (¬ a ≤ 3 ∧ b ≤ 3)) (h₃ : ¬ c ≤ 3)
    (h₄ : ¬ d ≤ 3) : t1InX a b c d = θ₀ ^ 6 * (cStar + 1.0834) / μ ^ 4 := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : t1G a b d c = θ₀ ^ 6 * cStar / μ ^ 4 ∧ t1G a b c d = θ₀ ^ 6 * cStar / μ ^ 4 ∧
      t1Gx a b c d = θ₀ ^ 6 / μ ^ 4 ∧ t1Gx a b d c = θ₀ ^ 6 / μ ^ 4 := by
    rcases hab with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [t1G, t1Gx, gT, r, cb, h₁, h₂, h₃, h₄] <;> field_simp <;> ring
  unfold t1InX
  rw [e.1, e.2.1, e.2.2.1, e.2.2.2]
  rw [show θ₀ ^ 6 * cStar / μ ^ 4 + 1.0834 * (θ₀ ^ 6 / μ ^ 4) =
      1.0834 * (θ₀ ^ 6 / μ ^ 4) + θ₀ ^ 6 * cStar / μ ^ 4 by ring, max_self]
  field_simp; ring

theorem t1One_high {a b : ℕ} (h₁ : ¬ a ≤ 3) (h₂ : ¬ b ≤ 3) :
    t1One a b = θ₀ ^ 2 * cStar / μ ^ 2 := by
  have hμ := μ_pos; have hθ := θ_pos
  simp [t1One, r, cb, h₁, h₂, ψ_two, ψ_three]; field_simp; ring

/-- **T1 with one exceptional grandchild per child**: the certificate is `≤ 1` (relative to `c*`)
whenever at least three of the four outer neighbours have degree `≥ 4`. -/
theorem t1_exc_le (a b c d : ℕ) (hhigh : 3 ≤ isHigh a + isHigh b + isHigh c + isHigh d) :
    t1ChildX a b c d + t1ChildX c d a b ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  have hA1 : t1ChildX a b c d ≤ t1One a b := min_le_left _ _
  have hA2 : t1ChildX c d a b ≤ t1One c d := min_le_left _ _
  have hB1 : t1ChildX a b c d ≤ t1InX a b c d := min_le_right _ _
  have hB2 : t1ChildX c d a b ≤ t1InX c d a b := min_le_right _ _
  by_cases h₁ : a ≤ 3 <;> by_cases h₂ : b ≤ 3 <;> by_cases h₃ : c ≤ 3 <;> by_cases h₄ : d ≤ 3 <;>
    simp only [isHigh, h₁, h₂, h₃, h₄, ↓reduceIte] at hhigh
  all_goals first
    | omega
    | (rw [t1Gx_allHigh h₁ h₂ h₃ h₄] at hB1; rw [t1Gx_allHigh h₃ h₄ h₁ h₂] at hB2
       have := t1_exc_closed_allHigh
       have e : 2.0834 * (3 * θ ^ 3 * θ₀ ^ 7 / μ ^ 6) * cStar +
           2.0834 * (3 * θ ^ 3 * θ₀ ^ 7 / μ ^ 6) * cStar =
           2.0834 * (6 * θ ^ 3 * θ₀ ^ 7 / μ ^ 6) * cStar := by ring
       nlinarith)
    | (rw [t1Gx_lowAB (by tauto) h₃ h₄] at hB1; rw [t1One_high h₃ h₄] at hA2
       have := t1_exc_closed_oneLow
       linarith)
    | (rw [t1One_high h₁ h₂] at hA1; rw [t1Gx_lowAB (by tauto) h₁ h₂] at hB2
       have := t1_exc_closed_oneLow
       linarith)

end T1Exc

/-! ### The rules -/

section Rules

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ}

/-- **T2 with one exceptional grandchild.** As `t2_rule`, but one of the two grandchildren of
the inner expansion at `p₀` may have any bound `≤ hE` (an exceptional component `Z`, `h(Z) ≤ hE`,
the rest of the grandchild at most 1); the other is bounded by its class bound. The child `H - P`
is bounded by the inner expansion alone, so its own bound `B₁` is arbitrary. Then
`pm(H) ≤ 0.97431 c* Ψ(H)` (`t12_thresh.py`, T2). -/
theorem t2_rule_exc (h : EvenThreadIn A R C rs cs 1) (hadj : A (rs 1) (cs 0) = 0) {u₀ u₁ : ι}
    {w₀ w₁ : κ} (hu : u₀ ≠ u₁) (hw : w₀ ≠ w₁)
    (hN₀ : (R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0) = {u₀, u₁})
    (hNq : (C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0) = {w₀, w₁})
    (hu₀ : A u₀ (cs 0) = 1) (hu₁ : A u₁ (cs 0) = 1)
    (ha : 4 ≤ rdeg A C u₀) (hb : 4 ≤ rdeg A C u₁) (hc : 4 ≤ cdeg A R w₀) (hd : 4 ≤ cdeg A R w₁)
    {B₁ B₂ G₀ G₁ : ℝ}
    (hIH₁ : IHBound A (R.erase (rs 0)) (C.erase (cs 1)) B₁)
    (hIH₂ : IHBound A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs) B₂)
    (hB₂ : B₂ ≤ cb [rdeg A C u₀, rdeg A C u₁, cdeg A R w₀, cdeg A R w₁])
    (hIH₁₀ : IHBound A ((R.erase (rs 0)).erase u₀) ((C.erase (cs 1)).erase (cs 0)) G₀)
    (hIH₁₁ : IHBound A ((R.erase (rs 0)).erase u₁) ((C.erase (cs 1)).erase (cs 0)) G₁)
    (hG : (G₀ ≤ cb ([3, rdeg A C u₁] ++
        degList (((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₀ j ≠ 0)) (cdeg A R)) ∧
        G₁ ≤ hE) ∨
      (G₀ ≤ hE ∧ G₁ ≤ cb ([3, rdeg A C u₀] ++
        degList (((C.erase (cs 1)).erase (cs 0)).filter (fun j => A u₁ j ≠ 0)) (cdeg A R)))) :
    IHBound A R C (0.97431 * cStar) := by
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
`pm(H) ≤ c* Ψ(H)` (`t12_thresh.py`, T1). -/
theorem t1_rule_exc (h : OddThreadIn A R C rs cs 0) {u₀ u₁ w₀ w₁ : ι} (hu : u₀ ≠ u₁) (hw : w₀ ≠ w₁)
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
    IHBound A R C cStar := by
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

end Rules

end ABW
