import ABWRulesQ
import ABWExceptional

/-!
# Bridges (P3 / Q1) and the cubic case (Q0), with their local factors (Milestone 5)

* The bridge rules of `ABWRules` with the Table 2 rows `bridge_never_used`, `bridge_C6_le` and
  `bridge_always_used` discharged.
* Q0 (paper, Section "The cubic case"): the 3-edge-connected subcase (`cubic_rule`: the factor is
  exactly `3 μ⁻² θ⁴ c* = 1`) and the 2-edge-cut subcase (`cubic_two_cut_rule`, `≤ 0.645`).
  The equality case is the Heawood graph (`fano_equality`, `heawoodMinusEdge_hRatio` in M3).
-/

open Finset

namespace ABW

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-! ### Bridges -/

/-- **P3, bridge never used, Table 2 (`≤ 0.80015 b(H)`).** The sides `S`, `T` have class bounds
`bS`, `bT ∈ {c*, 1}` (no exceptional component), and `bH` is the class bound of `H`. -/
theorem bridge_never_rule_row (A : ι → κ → ℕ) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) {s : ι} {t : κ} (hs : s ∈ RS) (ht : t ∈ CT)
    (hst : A s t = 1) (h1 : ∀ i ∈ RS, ∀ j ∈ CT, (i, j) ≠ (s, t) → A i j = 0)
    (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0) (hbal : RS.card = CS.card)
    {BS BT bS bT bH : ℝ} (hBS0 : 0 ≤ BS) (hBT0 : 0 ≤ BT) (hBS : BS ≤ bS) (hBT : BT ≤ bT)
    (hbS : bS = cStar ∨ bS = 1) (hbT : bT = cStar ∨ bT = 1) (hbH : bH = cStar ∨ bH = 1)
    (hlow : bH = cStar → bS = cStar ∨ bT = cStar)
    (hS : IHBound A RS CS BS) (hT : IHBound A RT CT BT) :
    IHBound A (RS ∪ RT) (CS ∪ CT) (0.80015 * bH) := by
  refine bridge_never_rule A hR hC hs ht hst h1 h2 hbal hBS0 hS hT ?_
  have hbS0 : 0 ≤ bS := hBS0.trans hBS
  have hr := mul_nonneg (r_pos (rdeg A (CS ∪ CT) s)).le (r_pos (cdeg A (RS ∪ RT) t)).le
  calc r (rdeg A (CS ∪ CT) s) * r (cdeg A (RS ∪ RT) t) * (BS * BT)
      ≤ r (rdeg A (CS ∪ CT) s) * r (cdeg A (RS ∪ RT) t) * (bS * bT) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hBS hBT hBT0 hbS0) hr
    _ = r (rdeg A (CS ∪ CT) s) * r (cdeg A (RS ∪ RT) t) * bS * bT := by ring
    _ ≤ 0.80015 * bH := bridge_never_used _ _ bS bT bH hbS hbT hbH hlow

/-- **P3, bridge never used, with an exceptional `C₆` side (Table 2, `≤ 0.99212 c*`).** The side
`S` is `C₆` (`BS ≤ h(C₆)`), so `s` has degree 3 in `H`; the other side has bound `≤ 1`. -/
theorem bridge_never_rule_C6 (A : ι → κ → ℕ) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) {s : ι} {t : κ} (hs : s ∈ RS) (ht : t ∈ CT)
    (hst : A s t = 1) (h1 : ∀ i ∈ RS, ∀ j ∈ CT, (i, j) ≠ (s, t) → A i j = 0)
    (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0) (hbal : RS.card = CS.card)
    (hds : rdeg A (CS ∪ CT) s = 3) {BS BT : ℝ} (hBS0 : 0 ≤ BS) (hBT0 : 0 ≤ BT)
    (hBS : BS ≤ hRatio E02) (hBT : BT ≤ 1)
    (hS : IHBound A RS CS BS) (hT : IHBound A RT CT BT) :
    IHBound A (RS ∪ RT) (CS ∪ CT) (0.99212 * cStar) := by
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

/-- **P3, bridge always used, Table 2 (`≤ 0.91231 c*`).** `S - s` and `T - t` have at most
`d_s - 1`, `d_t - 1` components, each possibly exceptional (`B ≤ hE^(d-1)`). -/
theorem bridge_always_rule_row (A : ι → κ → ℕ) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) {s : ι} {t : κ} (hs : s ∈ RS) (ht : t ∈ CT)
    (hst : A s t = 1) (h1 : ∀ i ∈ RS, ∀ j ∈ CT, (i, j) ≠ (s, t) → A i j = 0)
    (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0) (hunb : RS.card = CS.card + 1)
    (hds : 2 ≤ rdeg A (CS ∪ CT) s) (hdt : 2 ≤ cdeg A (RS ∪ RT) t)
    {BS BT : ℝ} (hBS0 : 0 ≤ BS) (hBT0 : 0 ≤ BT)
    (hBS : BS ≤ hE ^ (rdeg A (CS ∪ CT) s - 1)) (hBT : BT ≤ hE ^ (cdeg A (RS ∪ RT) t - 1))
    (hS : IHBound A (RS.erase s) CS BS) (hT : IHBound A RT (CT.erase t) BT) :
    IHBound A (RS ∪ RT) (CS ∪ CT) (0.91231 * cStar) := by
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

/-- In a cubic graph the child at an edge `vw` has the factor `μ⁻² θ⁴`. -/
theorem vTerm_cubic (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ} {v : ι} {w : κ} (hv : v ∈ R)
    (hw : w ∈ C) (hA : A v w ≠ 0) (hR3 : ∀ i ∈ R, rdeg A C i = 3)
    (hC3 : ∀ j ∈ C, cdeg A R j = 3) : vTerm A R C v w = μ⁻¹ ^ 2 * θ ^ 4 := by
  have p1 : ∏ j ∈ (C.erase w).filter (fun j => A v j ≠ 0), r (cdeg A R j) = θ ^ 2 := by
    rw [prod_congr rfl (fun j hj => by
        rw [hC3 j (mem_of_mem_erase (mem_filter.mp hj).1), r_of_le (le_refl 3)]), prod_const,
      filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hw, hA⟩)]
    change θ ^ (rdeg A C v - 1) = θ ^ 2
    rw [hR3 v hv]
  have p2 : ∏ i ∈ (R.erase v).filter (fun i => A i w ≠ 0), r (rdeg A C i) = θ ^ 2 := by
    rw [prod_congr rfl (fun i hi => by
        rw [hR3 i (mem_of_mem_erase (mem_filter.mp hi).1), r_of_le (le_refl 3)]), prod_const,
      filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hv, hA⟩)]
    change θ ^ (cdeg A R w - 1) = θ ^ 2
    rw [hC3 w hw]
  rw [vTerm, p1, p2, hR3 v hv, hC3 w hw, ψ_three]; ring

/-- **Q0, `G` cubic and 3-edge-connected (paper, Section "The cubic case").** Expand at any row
`u`: each child `G - u - v_i` is connected with exactly four vertices of degree 2, hence not a
member of `E` (the only member of deficiency 4 is `K₂`: `members_defPlus_four` in
`ABWClosure2`), so its bound is `c*`. The factor is `3 · μ⁻² θ⁴ · c* = 1` exactly:
`pm(G) ≤ Ψ(G) = μ^{2n} = 24^{n/7}`. -/
theorem cubic_rule (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (u : ι) (hu : u ∈ R)
    (h1 : ∀ w ∈ C, A u w ≠ 0 → A u w = 1) (hR3 : ∀ i ∈ R, rdeg A C i = 3)
    (hC3 : ∀ j ∈ C, cdeg A R j = 3) (B : κ → ℝ)
    (hIH : ∀ w ∈ C.filter (fun w => A u w ≠ 0), IHBound A (R.erase u) (C.erase w) (B w))
    (hB : ∀ w ∈ C.filter (fun w => A u w ≠ 0), B w ≤ cStar) :
    IHBound A R C 1 := by
  refine vertex_rule_num A R C u hu h1 B (fun _ => cStar) hIH hB (le_of_eq ?_)
  rw [sum_congr rfl (g := fun _ => μ⁻¹ ^ 2 * θ ^ 4 * cStar) (fun w hw => by
      rw [vTerm_cubic A hu (mem_filter.mp hw).1 (mem_filter.mp hw).2 hR3 hC3]),
    sum_const, nsmul_eq_mul, show (C.filter (fun w => A u w ≠ 0)).card = 3 from hR3 u hu, cStar]
  have := μ_pos; have := θ_pos
  push_cast
  field_simp

/-! #### Q0 with a 2-edge cut -/

/-- Splitting off one entry: `pm(H) = pm(H - uw) + A u w · pm(H - u - w)`. -/
theorem permSub_entry_split (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ} {u : ι} {w : κ}
    (hu : u ∈ R) (hw : w ∈ C) :
    permSub A R C = permSub (delEdge A u w) R C + A u w * permSub A (R.erase u) (C.erase w) := by
  have hcong : ∀ c, permSub (delEdge A u w) (R.erase u) (C.erase c) =
      permSub A (R.erase u) (C.erase c) := fun c =>
    permSub_congr (fun i hi j _ => by simp [delEdge, ne_of_mem_erase hi])
  rw [permSub_row A hu, permSub_row (delEdge A u w) hu,
    ← add_sum_erase C (fun c => A u c * permSub A (R.erase u) (C.erase c)) hw,
    ← add_sum_erase C (fun c => delEdge A u w u c * permSub (delEdge A u w) (R.erase u) (C.erase c))
      hw]
  have hrest : ∑ c ∈ C.erase w, delEdge A u w u c * permSub (delEdge A u w) (R.erase u) (C.erase c)
      = ∑ c ∈ C.erase w, A u c * permSub A (R.erase u) (C.erase c) :=
    sum_congr rfl fun c hc => by rw [hcong]; simp [delEdge, ne_of_mem_erase hc]
  rw [hrest]
  simp only [delEdge, and_self, if_true, zero_mul, zero_add]
  ring

/-- `Ψ` after deleting one row `x` and one column `y` (adjacent or not). -/
theorem Psi_erase_two (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ} {x : ι} {y : κ}
    (hx : x ∈ R) (hy : y ∈ C) :
    Psi A (R.erase x) (C.erase y) = Psi A R C *
      (μ⁻¹ ^ 2 / (ψ (rdeg A C x) * ψ (cdeg A R y)) *
        (∏ j ∈ (C.erase y).filter (fun j => A x j ≠ 0), r (cdeg A R j)) *
        ∏ i ∈ (R.erase x).filter (fun i => A i y ≠ 0), r (rdeg A C i)) := by
  set X : Finset ι := {x} with hXd
  set Y : Finset κ := {y} with hYd
  have h1R : ∀ i ∈ R \ X, (Y.filter (fun j => A i j ≠ 0)).card ≤ 1 :=
    fun i _ => (card_filter_le _ _).trans (by rw [hYd, card_singleton])
  have h1C : ∀ j ∈ C \ Y, (X.filter (fun i => A i j ≠ 0)).card ≤ 1 :=
    fun j _ => (card_filter_le _ _).trans (by rw [hXd, card_singleton])
  have key := Psi_delete' A (X := X) (Y := Y) (by rw [hXd]; exact singleton_subset_iff.mpr hx)
    (by rw [hYd]; exact singleton_subset_iff.mpr hy) h1R h1C
  have fR : (R \ X).filter (fun i => ∃ j ∈ Y, A i j ≠ 0) =
      (R.erase x).filter (fun i => A i y ≠ 0) := by
    rw [hXd, sdiff_singleton_eq_erase]; exact filter_congr fun i _ => by simp [hYd]
  have fC : (C \ Y).filter (fun j => ∃ i ∈ X, A i j ≠ 0) =
      (C.erase y).filter (fun j => A x j ≠ 0) := by
    rw [hYd, sdiff_singleton_eq_erase]; exact filter_congr fun j _ => by simp [hXd]
  rw [fR, fC, hXd, hYd, sdiff_singleton_eq_erase, sdiff_singleton_eq_erase, prod_singleton,
    prod_singleton, card_singleton, card_singleton] at key
  rw [key]; ring

/-- A side of a 2-edge cut of a cubic graph: one row `x` and one column `y` of degree 2, the
other vertices of degree 3. -/
theorem Psi_of_degs (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ} {x : ι} {y : κ} (hx : x ∈ R)
    (hy : y ∈ C) (hdR : ∀ i ∈ R, rdeg A C i = if i = x then 2 else 3)
    (hdC : ∀ j ∈ C, cdeg A R j = if j = y then 2 else 3) :
    Psi A R C = μ ^ (R.card + C.card) * θ ^ 2 := by
  have pR : ∏ i ∈ R, ψ (rdeg A C i) = θ := by
    rw [prod_congr rfl (g := fun i => if x = i then θ else 1) (fun i hi => by
      show ψ (rdeg A C i) = if x = i then θ else 1
      by_cases h : i = x
      · subst h; simp [hdR _ hi, ψ_two]
      · rw [hdR i hi, if_neg h, if_neg (Ne.symm h), ψ_three]), prod_ite_eq, if_pos hx]
  have pC : ∏ j ∈ C, ψ (cdeg A R j) = θ := by
    rw [prod_congr rfl (g := fun j => if y = j then θ else 1) (fun j hj => by
      show ψ (cdeg A R j) = if y = j then θ else 1
      by_cases h : j = y
      · subst h; simp [hdC _ hj, ψ_two]
      · rw [hdC j hj, if_neg h, if_neg (Ne.symm h), ψ_three]), prod_ite_eq, if_pos hy]
  unfold Psi; rw [pR, pC]; ring

/-- Deleting the two degree-2 vertices of a cut side: `Ψ` changes by `μ⁻² θ²` (not adjacent) or
`μ⁻²` (adjacent). -/
theorem Psi_erase_degs (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ} {x : ι} {y : κ} (hx : x ∈ R)
    (hy : y ∈ C) (hdR : ∀ i ∈ R, rdeg A C i = if i = x then 2 else 3)
    (hdC : ∀ j ∈ C, cdeg A R j = if j = y then 2 else 3) :
    Psi A (R.erase x) (C.erase y) =
      Psi A R C * (if A x y = 0 then μ⁻¹ ^ 2 * θ ^ 2 else μ⁻¹ ^ 2) := by
  have hdx : rdeg A C x = 2 := by rw [hdR x hx, if_pos rfl]
  have hdy : cdeg A R y = 2 := by rw [hdC y hy, if_pos rfl]
  have pC : ∏ j ∈ (C.erase y).filter (fun j => A x j ≠ 0), r (cdeg A R j) =
      θ ^ (rdeg A C x - if A x y = 0 then 0 else 1) := by
    rw [prod_congr rfl (fun j hj => by
        have hj' := mem_filter.mp hj
        rw [hdC j (mem_of_mem_erase hj'.1), if_neg (ne_of_mem_erase hj'.1), r_of_le (le_refl 3)]),
      prod_const, filter_erase]
    by_cases h : A x y = 0
    · rw [erase_eq_of_not_mem (by simp [h]), if_pos h]; rfl
    · rw [card_erase_of_mem (mem_filter.mpr ⟨hy, h⟩), if_neg h]; rfl
  have pR : ∏ i ∈ (R.erase x).filter (fun i => A i y ≠ 0), r (rdeg A C i) =
      θ ^ (cdeg A R y - if A x y = 0 then 0 else 1) := by
    rw [prod_congr rfl (fun i hi => by
        have hi' := mem_filter.mp hi
        rw [hdR i (mem_of_mem_erase hi'.1), if_neg (ne_of_mem_erase hi'.1), r_of_le (le_refl 3)]),
      prod_const, filter_erase]
    by_cases h : A x y = 0
    · rw [erase_eq_of_not_mem (by simp [h]), if_pos h]; rfl
    · rw [card_erase_of_mem (mem_filter.mpr ⟨hx, h⟩), if_neg h]; rfl
  rw [Psi_erase_two A hx hy, pC, pR, hdx, hdy, ψ_two]
  have hθ := θ_pos; have hμ := μ_pos
  congr 1
  by_cases h : A x y = 0
  · rw [if_pos h, if_pos h, show (2 : ℕ) - 0 = 2 from rfl]; field_simp; ring
  · rw [if_neg h, if_neg h, show (2 : ℕ) - 1 = 1 from rfl, pow_one]; field_simp; ring

theorem cut2_val_00 : cStar * cStar * θ ^ 4 + hE * hE * (μ⁻¹ ^ 2 * θ ^ 2 * (μ⁻¹ ^ 2 * θ ^ 2)) *
    θ ^ 4 ≤ 0.645 := by
  have hμ := μ_pos; have hθ := θ_pos
  calc _ = μ ^ 4 / (9 * θ ^ 4) + hE ^ 2 * θ ^ 8 / μ ^ 4 := by rw [cStar]; field_simp; ring
    _ ≤ (1.2548346929 : ℝ) ^ 4 / (9 * θ ^ 4) + hE ^ 2 * θ ^ 8 / (1.2548346928 : ℝ) ^ 4 := by
        gcongr <;> first | exact μ_le | exact μ_ge
    _ ≤ 0.645 := by norm_num [θ, hE]

theorem cut2_val_10 : cStar * cStar * θ ^ 4 +
    cStar * hE * (μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ ^ 2)) * θ ^ 4 ≤ 0.645 := by
  have hμ := μ_pos; have hθ := θ_pos
  calc _ = μ ^ 4 / (9 * θ ^ 4) + hE * θ ^ 2 / (3 * μ ^ 2) := by rw [cStar]; field_simp; ring
    _ ≤ (1.2548346929 : ℝ) ^ 4 / (9 * θ ^ 4) + hE * θ ^ 2 / (3 * (1.2548346928 : ℝ) ^ 2) := by
        gcongr <;> first | exact μ_le | exact μ_ge | norm_num [hE, θ]
    _ ≤ 0.645 := by norm_num [θ, hE]

theorem cut2_val_11 : cStar * cStar * θ ^ 4 + cStar * cStar * (μ⁻¹ ^ 2 * μ⁻¹ ^ 2) * θ ^ 4 ≤
    0.645 := by
  have hμ := μ_pos; have hθ := θ_pos
  calc _ = (μ ^ 4 + 1) / (9 * θ ^ 4) := by rw [cStar]; field_simp; ring
    _ ≤ ((1.2548346929 : ℝ) ^ 4 + 1) / (9 * θ ^ 4) := by gcongr; exact μ_le
    _ ≤ 0.645 := by norm_num [θ]

/-- **Q0, `G` cubic with a 2-edge cut (paper, Section "The cubic case"): `pm(G) ≤ 0.645 Ψ(G)`.**
The cut edges are `s t` (`s ∈ RS`, `t ∈ CT`) and `t' s'` (`t' ∈ RT`, `s' ∈ CS`); by degree
counting the sides are balanced, `|RS| = |CS|`, and each side has exactly one row and one column
of degree 2. By (I6), `pm(G) = pm(S) pm(T) + pm(S - s - s') pm(T - t' - t)`.
*Exceptional components:* `S`, `T` have deficiency 2, so no exceptional component (`B ≤ c*`); a
reduced side has deficiency 4 (ends not adjacent: at most one exceptional component, `B ≤ hE`) or
2 (ends adjacent: none, `B ≤ c*`). Cases: `0.63589`, `0.64022`, `0.64467`. -/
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
    (hIS : IHBound A RS CS BS) (hIT : IHBound A RT CT BT)
    (hIS' : IHBound A (RS.erase s) (CS.erase s') BS')
    (hIT' : IHBound A (RT.erase t') (CT.erase t) BT') :
    IHBound A (RS ∪ RT) (CS ∪ CT) 0.645 := by
  have ht'S : t' ∉ RS := disjoint_right.mp hR ht'
  have hs'T : s' ∉ CT := disjoint_left.mp hC hs'
  -- the identity
  have hid : permSub A (RS ∪ RT) (CS ∪ CT) = permSub A RS CS * permSub A RT CT +
      permSub A (RS.erase s) (CS.erase s') * permSub A (RT.erase t') (CT.erase t) := by
    rw [permSub_entry_split A (mem_union_right RS ht') (mem_union_left CT hs'), hts, one_mul]
    congr 1
    · rw [permSub_bridge_never (delEdge A t' s') hR hC hs ht
        (fun i hi j hj hne => by
          simp only [delEdge, show i ≠ t' from fun e => ht'S (e ▸ hi), false_and, if_false]
          exact h1 i hi j hj hne)
        (fun i hi j hj => by
          by_cases e : i = t' ∧ j = s'
          · simp [delEdge, e]
          · simp only [delEdge, e, if_false]
            exact h2 i hi j hj (fun h => e (Prod.mk_inj.mp h)))
        hbal,
        permSub_congr (A := delEdge A t' s') (A' := A) (R := RS) (C := CS)
          (fun i hi j _ => by simp [delEdge, show i ≠ t' from fun e => ht'S (e ▸ hi)]),
        permSub_congr (A := delEdge A t' s') (A' := A) (R := RT) (C := CT)
          (fun i _ j hj => by simp [delEdge, show j ≠ s' from fun e => hs'T (e ▸ hj)])]
    · have eR : (RS ∪ RT).erase t' = RS ∪ RT.erase t' := by
        rw [erase_union_distrib, erase_eq_of_not_mem ht'S]
      have eC : (CS ∪ CT).erase s' = CS.erase s' ∪ CT := by
        rw [erase_union_distrib, erase_eq_of_not_mem hs'T]
      rw [eR, eC, permSub_bridge_always A (hR.mono_right (erase_subset _ _))
        (hC.mono_left (erase_subset _ _)) hs ht h1
        (fun i hi j hj => h2 i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)
          (fun h => ne_of_mem_erase hi (Prod.mk_inj.mp h).1))
        (by rw [card_erase_of_mem hs', hbal]; have := card_pos.mpr ⟨s', hs'⟩; omega),
        hst, one_mul]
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
  unfold IHBound at hIS hIT hIS' hIT' ⊢
  rw [hid]
  push_cast
  have hpS := hIS; have hpT := hIT; have hpS' := hIS'; have hpT' := hIT'
  have n1 := (Nat.cast_nonneg (permSub A RS CS) : (0 : ℝ) ≤ _)
  have n3 := (Nat.cast_nonneg (permSub A (RS.erase s) (CS.erase s')) : (0 : ℝ) ≤ _)
  have hPS := Psi_pos A RS CS; have hPT := Psi_pos A RT CT
  have hPG := Psi_pos A (RS ∪ RT) (CS ∪ CT)
  have hρS0 : 0 ≤ ρS := by rw [hρS]; split_ifs <;> positivity
  have hρT0 : 0 ≤ ρT := by rw [hρT]; split_ifs <;> positivity
  calc ((permSub A RS CS : ℕ) : ℝ) * (permSub A RT CT : ℕ) +
        ((permSub A (RS.erase s) (CS.erase s') : ℕ) : ℝ) * (permSub A (RT.erase t') (CT.erase t) : ℕ)
      ≤ (BS * Psi A RS CS) * (BT * Psi A RT CT) +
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

/-! ### The general deletion formula (survivors may lose several edges) -/

/-- **The potential after deleting vertices, general form.** Delete `X ⊆ R` and `Y ⊆ C`. Each
deleted vertex contributes `μ⁻¹ ψ(d)⁻¹`, and each surviving vertex `v` of degree `d_v` that keeps
degree `d'_v` contributes `ψ(d'_v)/ψ(d_v)` (`= ψ(d_v - ℓ_v)/ψ(d_v)` if it loses `ℓ_v` edges). -/
theorem Psi_delete_gen (A : ι → κ → ℕ) {R X : Finset ι} {C Y : Finset κ} (hX : X ⊆ R)
    (hY : Y ⊆ C) :
    Psi A (R \ X) (C \ Y) = Psi A R C * (μ⁻¹ ^ (X.card + Y.card) /
      ((∏ i ∈ X, ψ (rdeg A C i)) * ∏ j ∈ Y, ψ (cdeg A R j)) *
      ((∏ i ∈ R \ X, ψ (rdeg A (C \ Y) i) / ψ (rdeg A C i)) *
        ∏ j ∈ C \ Y, ψ (cdeg A (R \ X) j) / ψ (cdeg A R j))) := by
  have hμ := μ_pos
  have hX0 : (∏ i ∈ X, ψ (rdeg A C i)) ≠ 0 := (prod_pos fun i _ => ψ_pos _).ne'
  have hY0 : (∏ j ∈ Y, ψ (cdeg A R j)) ≠ 0 := (prod_pos fun j _ => ψ_pos _).ne'
  have hR0 : (∏ i ∈ R \ X, ψ (rdeg A C i)) ≠ 0 := (prod_pos fun i _ => ψ_pos _).ne'
  have hC0 : (∏ j ∈ C \ Y, ψ (cdeg A R j)) ≠ 0 := (prod_pos fun j _ => ψ_pos _).ne'
  unfold Psi
  rw [prod_div_distrib, prod_div_distrib, ← prod_sdiff hX (f := fun i => ψ (rdeg A C i)),
    ← prod_sdiff hY (f := fun j => ψ (cdeg A R j)), ← card_sdiff_add_card_eq_card hX,
    ← card_sdiff_add_card_eq_card hY, inv_pow]
  field_simp
  ring

/-! ### Q0: the cut structure of a cubic graph with a 2-edge cut -/

omit [DecidableEq ι] in
theorem rdeg_union_disj (A : ι → κ → ℕ) {CS CT : Finset κ} (hC : Disjoint CS CT) (i : ι) :
    rdeg A (CS ∪ CT) i = rdeg A CS i + rdeg A CT i := by
  unfold rdeg; rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hC)]

omit [DecidableEq κ] in
/-- One endpoint side of a single cut edge `x y` (`x ∈ R₁`, `y ∈ C₂`): the rows of `R₁` have
`[i = x]` neighbours in `C₂`. -/
theorem rdeg_cross (A : ι → κ → ℕ) {R₁ : Finset ι} {C₂ : Finset κ} {x : ι} {y : κ} (hy : y ∈ C₂)
    (hxy : A x y = 1) (h : ∀ i ∈ R₁, ∀ j ∈ C₂, (i, j) ≠ (x, y) → A i j = 0) :
    ∀ i ∈ R₁, rdeg A C₂ i = if i = x then 1 else 0 := by
  intro i hi
  unfold rdeg
  split_ifs with hix
  · rw [card_eq_one]
    refine ⟨y, ?_⟩
    ext j
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hj, hA⟩
      by_contra hne
      exact hA (h i hi j hj (fun e => hne (Prod.mk_inj.mp e).2))
    · rintro rfl; exact ⟨hy, by rw [hix, hxy]; norm_num⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro j hj hA
    exact hA (h i hi j hj (fun e => hix (Prod.mk_inj.mp e).1))

/-- **Degree counting for Q0.** In a cubic graph with exactly the two cut edges `s t` and `t' s'`,
each side has one row and one column of degree 2 (the rest degree 3), and the sides are
balanced (`|RS| = |CS|`). -/
theorem cubic_cut_degs (A : ι → κ → ℕ) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) {s t' : ι} {t s' : κ} (hs : s ∈ RS)
    (ht' : t' ∈ RT) (ht : t ∈ CT) (hs' : s' ∈ CS) (hst : A s t = 1) (hts : A t' s' = 1)
    (h1 : ∀ i ∈ RS, ∀ j ∈ CT, (i, j) ≠ (s, t) → A i j = 0)
    (h2 : ∀ i ∈ RT, ∀ j ∈ CS, (i, j) ≠ (t', s') → A i j = 0)
    (hR3 : ∀ i ∈ RS ∪ RT, rdeg A (CS ∪ CT) i = 3) (hC3 : ∀ j ∈ CS ∪ CT, cdeg A (RS ∪ RT) j = 3) :
    (∀ i ∈ RS, rdeg A CS i = if i = s then 2 else 3) ∧
    (∀ j ∈ CS, cdeg A RS j = if j = s' then 2 else 3) ∧
    (∀ i ∈ RT, rdeg A CT i = if i = t' then 2 else 3) ∧
    (∀ j ∈ CT, cdeg A RT j = if j = t then 2 else 3) ∧ RS.card = CS.card := by
  -- cross degrees (the transposed matrix handles columns)
  have cRS := rdeg_cross A ht hst h1
  have cRT := rdeg_cross A hs' hts h2
  have cCS : ∀ j ∈ CS, cdeg A RT j = if j = s' then 1 else 0 :=
    rdeg_cross (fun j i => A i j) ht' hts (fun j hj i hi hne => h2 i hi j hj
      (fun e => hne (by rw [(Prod.mk_inj.mp e).1, (Prod.mk_inj.mp e).2])))
  have cCT : ∀ j ∈ CT, cdeg A RS j = if j = t then 1 else 0 :=
    rdeg_cross (fun j i => A i j) hs hst (fun j hj i hi hne => h1 i hi j hj
      (fun e => hne (by rw [(Prod.mk_inj.mp e).1, (Prod.mk_inj.mp e).2])))
  have dRS : ∀ i ∈ RS, rdeg A CS i = if i = s then 2 else 3 := by
    intro i hi
    have := hR3 i (mem_union_left RT hi)
    rw [rdeg_union_disj A hC, cRS i hi] at this
    split_ifs at this ⊢ <;> omega
  have dRT : ∀ i ∈ RT, rdeg A CT i = if i = t' then 2 else 3 := by
    intro i hi
    have := hR3 i (mem_union_right RS hi)
    rw [rdeg_union_disj A hC, cRT i hi] at this
    split_ifs at this ⊢ <;> omega
  have dCS : ∀ j ∈ CS, cdeg A RS j = if j = s' then 2 else 3 := by
    intro j hj
    have := hC3 j (mem_union_left CT hj)
    rw [show cdeg A (RS ∪ RT) j = cdeg A RS j + cdeg A RT j from
      rdeg_union_disj (fun j i => A i j) hR j, cCS j hj] at this
    split_ifs at this ⊢ <;> omega
  have dCT : ∀ j ∈ CT, cdeg A RT j = if j = t then 2 else 3 := by
    intro j hj
    have := hC3 j (mem_union_right CS hj)
    rw [show cdeg A (RS ∪ RT) j = cdeg A RS j + cdeg A RT j from
      rdeg_union_disj (fun j i => A i j) hR j, cCT j hj] at this
    split_ifs at this ⊢ <;> omega
  refine ⟨dRS, dCS, dRT, dCT, ?_⟩
  -- double counting the edges inside `S`
  have hdc : ∑ i ∈ RS, rdeg A CS i = ∑ j ∈ CS, cdeg A RS j := by
    unfold rdeg cdeg
    simp only [card_eq_sum_ones, sum_filter]
    exact sum_comm
  have sR : ∑ i ∈ RS, rdeg A CS i = 2 + 3 * (RS.card - 1) := by
    rw [← add_sum_erase RS _ hs, dRS s hs, if_pos rfl,
      sum_congr rfl (fun i hi => by rw [dRS i (mem_of_mem_erase hi), if_neg (ne_of_mem_erase hi)]),
      sum_const, card_erase_of_mem hs, smul_eq_mul, mul_comm]
  have sC : ∑ j ∈ CS, cdeg A RS j = 2 + 3 * (CS.card - 1) := by
    rw [← add_sum_erase CS _ hs', dCS s' hs', if_pos rfl,
      sum_congr rfl (fun j hj => by
        rw [dCS j (mem_of_mem_erase hj), if_neg (ne_of_mem_erase hj)]),
      sum_const, card_erase_of_mem hs', smul_eq_mul, mul_comm]
  have p1 := card_pos.mpr ⟨s, hs⟩
  have p2 := card_pos.mpr ⟨s', hs'⟩
  omega

/-- **Q0 with a 2-edge cut, from the cut structure alone** (the balance and the side degrees are
derived by `cubic_cut_degs`). -/
theorem cubic_two_cut_rule' (A : ι → κ → ℕ) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) {s t' : ι} {t s' : κ} (hs : s ∈ RS)
    (ht' : t' ∈ RT) (ht : t ∈ CT) (hs' : s' ∈ CS) (hst : A s t = 1) (hts : A t' s' = 1)
    (h1 : ∀ i ∈ RS, ∀ j ∈ CT, (i, j) ≠ (s, t) → A i j = 0)
    (h2 : ∀ i ∈ RT, ∀ j ∈ CS, (i, j) ≠ (t', s') → A i j = 0)
    (hR3 : ∀ i ∈ RS ∪ RT, rdeg A (CS ∪ CT) i = 3) (hC3 : ∀ j ∈ CS ∪ CT, cdeg A (RS ∪ RT) j = 3)
    {BS BT BS' BT' : ℝ} (h0S : 0 ≤ BS) (h0T : 0 ≤ BT) (h0S' : 0 ≤ BS') (h0T' : 0 ≤ BT')
    (hBS : BS ≤ cStar) (hBT : BT ≤ cStar)
    (hBS' : BS' ≤ if A s s' = 0 then hE else cStar) (hBT' : BT' ≤ if A t' t = 0 then hE else cStar)
    (hIS : IHBound A RS CS BS) (hIT : IHBound A RT CT BT)
    (hIS' : IHBound A (RS.erase s) (CS.erase s') BS')
    (hIT' : IHBound A (RT.erase t') (CT.erase t) BT') :
    IHBound A (RS ∪ RT) (CS ∪ CT) 0.645 := by
  obtain ⟨dRS, dCS, dRT, dCT, hbal⟩ :=
    cubic_cut_degs A hR hC hs ht' ht hs' hst hts h1 h2 hR3 hC3
  exact cubic_two_cut_rule A hR hC hs ht' ht hs' hst hts h1 h2 hbal hR3 hC3 dRS dCS dRT dCT
    h0S h0T h0S' h0T' hBS hBT hBS' hBT' hIS hIT hIS' hIT'

/-! ### Ψ across a cut (for P4*) -/

/-- **Ψ across a cut.** For disjoint sides `S = (RS, CS)` and `T = (RT, CT)` of `H`, each vertex
keeps its degree inside its own side: `Ψ(S) Ψ(T) = Ψ(H) · ∏_v ψ(deg_side v)/ψ(deg_H v)`. The factor
is 1 for a vertex without cut edges and `ψ(d - c)/ψ(d)` for a vertex with `c` cut edges. -/
theorem Psi_cut (A : ι → κ → ℕ) {RS RT : Finset ι} {CS CT : Finset κ} (hR : Disjoint RS RT)
    (hC : Disjoint CS CT) :
    Psi A RS CS * Psi A RT CT = Psi A (RS ∪ RT) (CS ∪ CT) *
      ((∏ i ∈ RS, ψ (rdeg A CS i) / ψ (rdeg A (CS ∪ CT) i)) *
        (∏ i ∈ RT, ψ (rdeg A CT i) / ψ (rdeg A (CS ∪ CT) i)) *
        ((∏ j ∈ CS, ψ (cdeg A RS j) / ψ (cdeg A (RS ∪ RT) j)) *
          ∏ j ∈ CT, ψ (cdeg A RT j) / ψ (cdeg A (RS ∪ RT) j))) := by
  have h1 : (∏ i ∈ RS, ψ (rdeg A (CS ∪ CT) i)) ≠ 0 := (prod_pos fun _ _ => ψ_pos _).ne'
  have h2 : (∏ i ∈ RT, ψ (rdeg A (CS ∪ CT) i)) ≠ 0 := (prod_pos fun _ _ => ψ_pos _).ne'
  have h3 : (∏ j ∈ CS, ψ (cdeg A (RS ∪ RT) j)) ≠ 0 := (prod_pos fun _ _ => ψ_pos _).ne'
  have h4 : (∏ j ∈ CT, ψ (cdeg A (RS ∪ RT) j)) ≠ 0 := (prod_pos fun _ _ => ψ_pos _).ne'
  unfold Psi
  rw [prod_union hR, prod_union hC, card_union_of_disjoint hR, card_union_of_disjoint hC,
    prod_div_distrib, prod_div_distrib, prod_div_distrib, prod_div_distrib]
  field_simp
  ring

end ABW
