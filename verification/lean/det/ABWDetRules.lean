import ABWDetC4Free

/-!
# Rule lemmas for `|det|`, first part: leaves, bridges, threads, loops, cuts (Milestone 5)

The permanent's rule lemmas (`ABWRules`, `ABWRules2`, `ABWRulesNum`) for `|det|`. Each lemma is
the permanent's lemma with
* `IHBound` replaced by `IHBoundD` (`|det H| ≤ B Ψ(H)`), and
* the identity `pm(H) = Σ w pm(child)` replaced by the `|det|` inequality of Milestone 2
  (`detAbsSub_of_row_single`, `detAbsSub_bridge`, `EvenThreadIn/OddThreadIn.detAbsSub_le`,
  `detAbsSub_loop`, `detAbsSub_cut`).

Everything about `Ψ`, the local factors and the numeric rows is imported from the permanent library
unchanged (`Psi_erase_pair`, `Psi_bridge`, `EvenThreadIn.Psi_child₁/₂`, `OddThreadIn.Psi_child₁/₂`,
`LoopIn.Psi_child`, `two_child_bound`, `thread_odd_long`, `leaf_two_high`, …). None of the lemmas
here assumes `C₄`-freeness (neither did the permanent's rule lemmas).

**Naming.** The determinant lemmas live in the namespace `ABW.Det` and keep the permanent's names:
`ABW.Det.leaf_rule` is the `|det|` version of `ABW.leaf_rule`. Inside `namespace ABW.Det` a name
resolves to the `Det` version first, so the permanent proofs port almost verbatim.

**Not ported** (superseded, not used by the permanent's steps): `thread_one_rule`,
`thread_two_rule` (special cases of `thread_odd_rule`, `thread_even_rule`), and the parallel-thread
rules `parallel_even_rule`, `parallel_odd_rule` (identity I5; P6 now goes through I3, see
`ABWDetRulesP6`). `cycle_rule` needs no port: a cycle has no children, so the permanent's bound
transfers through `|det| ≤ pm` (`Det.cycle_rule`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

namespace Det

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-! ### Casting the `|det|` inequalities -/

/-- A `ℕ` inequality `a ≤ b + c` as the real `hid` of `IHBoundD.of_two` with weights `1`. -/
theorem cast_le_one_add {a b c : ℕ} (h : a ≤ b + c) :
    ((a : ℕ) : ℝ) ≤ 1 * (b : ℝ) + 1 * (c : ℝ) := by
  have := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at this
  linarith

/-- A `ℕ` inequality `a ≤ k * b` as the real `hid` of `IHBoundD.of_one`. -/
theorem cast_le_mul {a b k : ℕ} (h : a ≤ k * b) : ((a : ℕ) : ℝ) ≤ (k : ℝ) * (b : ℝ) := by
  exact_mod_cast h

/-! ### P1: leaves -/

/-- **Leaf rule (P1)** for `|det|`: the forced edge gives `|det H| = |det (H - x - y)|`
(`detAbsSub_of_row_single`). As `ABW.leaf_rule`. -/
theorem leaf_rule (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (x : ι) (y : κ) (hx : x ∈ R)
    (hy : y ∈ C) (hxy : A x y = 1) (hleaf : ∀ j ∈ C, j ≠ y → A x j = 0) (B : ℝ)
    (hIH : IHBoundD A (R.erase x) (C.erase y) B)
    (hfac : μ⁻¹ ^ 2 / (ψ 1 * ψ (cdeg A R y)) *
        (∏ i ∈ (R.erase x).filter (fun i => A i y ≠ 0), r (rdeg A C i)) * B ≤ cStar) :
    IHBoundD A R C cStar := by
  have hxy' : A x y ≠ 0 := by rw [hxy]; norm_num
  have h1 := rdeg_eq_one hy hxy' hleaf
  have hdx : rdeg A C x = 1 := by unfold rdeg; rw [h1, card_singleton]
  have h0 : (C.erase y).filter (fun j => A x j ≠ 0) = ∅ := by
    rw [filter_erase, h1, erase_singleton]
  have hPsi := Psi_erase_pair A hx hy hxy'
  rw [hdx, h0, prod_empty, mul_one] at hPsi
  have hdet : detAbsSub A R C = detAbsSub A (R.erase x) (C.erase y) := by
    rw [detAbsSub_of_row_single A hx hy hleaf, hxy, one_mul]
  refine IHBoundD.of_eq hdet hIH ?_
  have hP := Psi_pos A R C
  calc B * Psi A (R.erase x) (C.erase y)
      = (μ⁻¹ ^ 2 / (ψ 1 * ψ (cdeg A R y)) *
          (∏ i ∈ (R.erase x).filter (fun i => A i y ≠ 0), r (rdeg A C i)) * B) * Psi A R C := by
        rw [hPsi]; ring
    _ ≤ cStar * Psi A R C := mul_le_mul_of_nonneg_right hfac hP.le

/-- **The leaf factor** (the numeric part of `ABW.leaf_rule_nonexc`): with a child bound `B ≤ 1`
and `deg y ≥ 2`, the local factor of the leaf rule is at most `c*`. -/
theorem leaf_fac (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (x : ι) (y : κ)
    (hx : x ∈ R) (hxy : A x y = 1) (hdy : 2 ≤ cdeg A R y) (B : ℝ) (hB0 : 0 ≤ B) (hB : B ≤ 1) :
    μ⁻¹ ^ 2 / (ψ 1 * ψ (cdeg A R y)) *
        (∏ i ∈ (R.erase x).filter (fun i => A i y ≠ 0), r (rdeg A C i)) * B ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  have hxy' : A x y ≠ 0 := by rw [hxy]; norm_num
  have hcard : ((R.erase x).filter (fun i => A i y ≠ 0)).card = cdeg A R y - 1 := by
    unfold cdeg; rw [filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hx, hxy'⟩)]
  have hprod := prod_r_le_finset ((R.erase x).filter (fun i => A i y ≠ 0)) (rdeg A C)
  rw [hcard] at hprod
  have hψ := ψ_pos (cdeg A R y)
  have hp0 : 0 ≤ ∏ i ∈ (R.erase x).filter (fun i => A i y ≠ 0), r (rdeg A C i) :=
    prod_nonneg fun i _ => (r_pos _).le
  calc μ⁻¹ ^ 2 / (ψ 1 * ψ (cdeg A R y)) *
        (∏ i ∈ (R.erase x).filter (fun i => A i y ≠ 0), r (rdeg A C i)) * B
      ≤ μ⁻¹ ^ 2 / (ψ 1 * ψ (cdeg A R y)) * θ₀ ^ (cdeg A R y - 1) * 1 := by
        rw [ψ_one]; gcongr
    _ = μ⁻¹ ^ 2 / θ ^ 2 * (θ₀ ^ (cdeg A R y - 1) / ψ (cdeg A R y)) := by
        rw [ψ_one]; field_simp; ring
    _ ≤ cStar := by
        rcases Nat.eq_or_lt_of_le hdy with h | h
        · rw [← h]
          have e : μ⁻¹ ^ 2 / θ ^ 2 * (θ₀ ^ (2 - 1) / ψ 2) = 3 * θ * θ₀ / μ ^ 4 * cStar := by
            rw [ψ_two, cStar]; field_simp; ring
          rw [e]
          calc 3 * θ * θ₀ / μ ^ 4 * cStar ≤ 1 * cStar :=
                mul_le_mul_of_nonneg_right (leaf_two_high.trans (by norm_num)) hcs.le
            _ = cStar := one_mul _
        · have h3 : θ₀ ^ (cdeg A R y - 1) / ψ (cdeg A R y) ≤ θ₀ ^ 2 := by
            rw [θ₀_pow_div_ψ (by omega)]
            exact pow_le_pow_of_le_one hθ₀.le θ₀_le_one (by omega)
          calc μ⁻¹ ^ 2 / θ ^ 2 * (θ₀ ^ (cdeg A R y - 1) / ψ (cdeg A R y))
              ≤ μ⁻¹ ^ 2 / θ ^ 2 * θ₀ ^ 2 := by gcongr
            _ = 3 * θ ^ 2 * θ₀ ^ 2 / μ ^ 4 * cStar := by rw [cStar]; field_simp; ring
            _ ≤ 1 * cStar := mul_le_mul_of_nonneg_right (leaf_three_high.trans (by norm_num))
                hcs.le
            _ = cStar := one_mul _

/-- **Leaf rule with the Table 2 leaf rows** for `|det|`, as `ABW.leaf_rule_nonexc`. -/
theorem leaf_rule_nonexc (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (x : ι) (y : κ)
    (hx : x ∈ R) (hy : y ∈ C) (hxy : A x y = 1) (hleaf : ∀ j ∈ C, j ≠ y → A x j = 0)
    (hdy : 2 ≤ cdeg A R y) (B : ℝ) (hB0 : 0 ≤ B) (hB : B ≤ 1)
    (hIH : IHBoundD A (R.erase x) (C.erase y) B) : IHBoundD A R C cStar :=
  leaf_rule A R C x y hx hy hxy hleaf B hIH (leaf_fac A R C x y hx hxy hdy B hB0 hB)

/-! ### P3: bridges -/

/-- **Bridge never used** for `|det|`: balanced sides give `|det H| ≤ |det S| |det T|`
(`detAbsSub_bridge`; the other term has an unbalanced factor). -/
theorem detAbsSub_bridge_never (A : ι → κ → ℕ) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) {s : ι} {t : κ} (hs : s ∈ RS) (ht : t ∈ CT)
    (h1 : ∀ i ∈ RS, ∀ j ∈ CT, (i, j) ≠ (s, t) → A i j = 0) (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0)
    (hbal : RS.card = CS.card) :
    detAbsSub A (RS ∪ RT) (CS ∪ CT) ≤ detAbsSub A RS CS * detAbsSub A RT CT := by
  have h := detAbsSub_bridge A hR hC hs ht h1 h2
  rwa [detAbsSub_of_card_ne A (R := RS.erase s) (C := CS)
    (by rw [card_erase_of_mem hs]; have := card_pos.mpr ⟨s, hs⟩; omega), zero_mul, mul_zero,
    add_zero] at h

/-- **Bridge always used** for `|det|`: `S` has one more row than columns, so
`|det H| ≤ A s t · |det (S - s)| |det (T - t)|`. -/
theorem detAbsSub_bridge_always (A : ι → κ → ℕ) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) {s : ι} {t : κ} (hs : s ∈ RS) (ht : t ∈ CT)
    (h1 : ∀ i ∈ RS, ∀ j ∈ CT, (i, j) ≠ (s, t) → A i j = 0) (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0)
    (hunb : RS.card = CS.card + 1) :
    detAbsSub A (RS ∪ RT) (CS ∪ CT) ≤
      A s t * (detAbsSub A (RS.erase s) CS * detAbsSub A RT (CT.erase t)) := by
  have h := detAbsSub_bridge A hR hC hs ht h1 h2
  rwa [detAbsSub_of_card_ne A (R := RS) (C := CS) (by omega), zero_mul, zero_add] at h

/-- **Bridge rule, always used (P3)** for `|det|`, as `ABW.bridge_always_rule`. -/
theorem bridge_always_rule (A : ι → κ → ℕ) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) {s : ι} {t : κ} (hs : s ∈ RS) (ht : t ∈ CT)
    (hst : A s t = 1) (h1 : ∀ i ∈ RS, ∀ j ∈ CT, (i, j) ≠ (s, t) → A i j = 0)
    (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0) (hunb : RS.card = CS.card + 1)
    {BS BT b : ℝ} (hBS : 0 ≤ BS) (hS : IHBoundD A (RS.erase s) CS BS)
    (hT : IHBoundD A RT (CT.erase t) BT)
    (hfac : μ⁻¹ ^ 2 / (ψ (rdeg A (CS ∪ CT) s) * ψ (cdeg A (RS ∪ RT) t)) *
        (∏ j ∈ ((CS ∪ CT).erase t).filter (fun j => A s j ≠ 0), r (cdeg A (RS ∪ RT) j)) *
        (∏ i ∈ ((RS ∪ RT).erase s).filter (fun i => A i t ≠ 0), r (rdeg A (CS ∪ CT) i)) *
        (BS * BT) ≤ b) :
    IHBoundD A (RS ∪ RT) (CS ∪ CT) b := by
  have hst' : A s t ≠ 0 := by rw [hst]; norm_num
  have hsT : s ∉ RT := disjoint_left.mp hR hs
  have htS : t ∉ CS := disjoint_right.mp hC ht
  have hEr : (RS ∪ RT).erase s = RS.erase s ∪ RT := by
    rw [erase_union_distrib, erase_eq_of_not_mem hsT]
  have hEc : (CS ∪ CT).erase t = CS ∪ CT.erase t := by
    rw [erase_union_distrib, erase_eq_of_not_mem htS]
  have hRd : Disjoint (RS.erase s) RT := disjoint_of_subset_left (erase_subset _ _) hR
  have hCd : Disjoint CS (CT.erase t) := disjoint_of_subset_right (erase_subset _ _) hC
  have hx1 : ∀ i ∈ RS.erase s, ∀ j ∈ CT.erase t, A i j = 0 :=
    fun i hi j hj => h1 i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)
      (fun e => (mem_erase.mp hi).1 (Prod.mk.inj e).1)
  have hx2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0 := fun i hi j hj => h2 i hi j hj
  have hU := IHBoundD.union_noedge (A := A) hRd hCd hx1 hx2 hBS hS hT
  have hPsi := Psi_erase_pair A (mem_union_left RT hs) (mem_union_right CS ht) hst'
  have hdet := detAbsSub_bridge_always A hR hC hs ht h1 h2 hunb
  rw [hst, one_mul, ← detAbsSub_union_noedge A hRd hCd hx1 hx2] at hdet
  have hP := Psi_pos A (RS ∪ RT) (CS ∪ CT)
  unfold IHBoundD at hU ⊢
  calc ((detAbsSub A (RS ∪ RT) (CS ∪ CT) : ℕ) : ℝ)
      ≤ ((detAbsSub A (RS.erase s ∪ RT) (CS ∪ CT.erase t) : ℕ) : ℝ) := by exact_mod_cast hdet
    _ ≤ BS * BT * Psi A (RS.erase s ∪ RT) (CS ∪ CT.erase t) := hU
    _ = BS * BT * Psi A ((RS ∪ RT).erase s) ((CS ∪ CT).erase t) := by rw [hEr, hEc]
    _ = (μ⁻¹ ^ 2 / (ψ (rdeg A (CS ∪ CT) s) * ψ (cdeg A (RS ∪ RT) t)) *
          (∏ j ∈ ((CS ∪ CT).erase t).filter (fun j => A s j ≠ 0), r (cdeg A (RS ∪ RT) j)) *
          (∏ i ∈ ((RS ∪ RT).erase s).filter (fun i => A i t ≠ 0), r (rdeg A (CS ∪ CT) i)) *
          (BS * BT)) * Psi A (RS ∪ RT) (CS ∪ CT) := by rw [hPsi]; ring
    _ ≤ b * Psi A (RS ∪ RT) (CS ∪ CT) := mul_le_mul_of_nonneg_right hfac hP.le

/-- **Bridge rule, never used (P3)** for `|det|`, as `ABW.bridge_never_rule`. -/
theorem bridge_never_rule (A : ι → κ → ℕ) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) {s : ι} {t : κ} (hs : s ∈ RS) (ht : t ∈ CT)
    (hst : A s t = 1) (h1 : ∀ i ∈ RS, ∀ j ∈ CT, (i, j) ≠ (s, t) → A i j = 0)
    (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0) (hbal : RS.card = CS.card)
    {BS BT b : ℝ} (hBS : 0 ≤ BS) (hS : IHBoundD A RS CS BS) (hT : IHBoundD A RT CT BT)
    (hfac : r (rdeg A (CS ∪ CT) s) * r (cdeg A (RS ∪ RT) t) * (BS * BT) ≤ b) :
    IHBoundD A (RS ∪ RT) (CS ∪ CT) b := by
  have hst' : A s t ≠ 0 := by rw [hst]; norm_num
  have hdet := detAbsSub_bridge_never A hR hC hs ht h1 h2 hbal
  have hPsi := Psi_bridge A hR hC hs ht hst' h1 h2
  have hP := Psi_pos A (RS ∪ RT) (CS ∪ CT)
  have hPS := Psi_pos A RS CS
  have hT0 : (0 : ℝ) ≤ detAbsSub A RT CT := Nat.cast_nonneg _
  unfold IHBoundD at hS hT ⊢
  calc ((detAbsSub A (RS ∪ RT) (CS ∪ CT) : ℕ) : ℝ)
      ≤ ((detAbsSub A RS CS : ℕ) : ℝ) * ((detAbsSub A RT CT : ℕ) : ℝ) := by exact_mod_cast hdet
    _ ≤ (BS * Psi A RS CS) * (BT * Psi A RT CT) := mul_le_mul hS hT hT0 (mul_nonneg hBS hPS.le)
    _ = BS * BT * (Psi A RS CS * Psi A RT CT) := by ring
    _ = (r (rdeg A (CS ∪ CT) s) * r (cdeg A (RS ∪ RT) t) * (BS * BT)) *
          Psi A (RS ∪ RT) (CS ∪ CT) := by rw [hPsi]; ring
    _ ≤ b * Psi A (RS ∪ RT) (CS ∪ CT) := mul_le_mul_of_nonneg_right hfac hP.le

/-! ### P5 (loops), P7 (threads) -/

/-- **Rule P5 (loops)** for `|det|`: `|det H| ≤ 2 |det (H - p - loop)|` (I4, `detAbsSub_loop`). -/
theorem loop_rule (A : ι → κ → ℕ) (r : ℕ → ι) (c : ℕ → κ) (m : ℕ) (hm : 1 ≤ m)
    (R : Finset ι) (C : Finset κ) (hr : ∀ k ≤ m, r k ∈ R) (hc : ∀ k ≤ m, c k ∈ C)
    (hloop : c (m + 1) = c 0) (hri : ∀ k ≤ m, ∀ j ≤ m, r k = r j → k = j)
    (hci : ∀ k ≤ m, ∀ j ≤ m, c k = c j → k = j)
    (hrow : ∀ k ≤ m, ∀ c' ∈ C, A (r k) c' ≠ 0 → c' = c k ∨ c' = c (k + 1))
    (hcol : ∀ k, 1 ≤ k → k ≤ m → ∀ r' ∈ R, A r' (c k) ≠ 0 → r' = r (k - 1) ∨ r' = r k)
    (he1 : ∀ k ≤ m, A (r k) (c k) = 1) (he2 : ∀ k ≤ m, A (r k) (c (k + 1)) = 1) {B b : ℝ}
    (hIH : IHBoundD A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 0 (m + 1)).image c) B)
    (hfac : 2 * B * Psi A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 0 (m + 1)).image c) ≤
      b * Psi A R C) : IHBoundD A R C b :=
  IHBoundD.of_one (w := ((2 : ℕ) : ℝ)) (cast_le_mul
    (detAbsSub_loop A r c m hm R C hr hc hloop hri hci hrow hcol he1 he2))
    (by norm_num) hIH (by push_cast; exact hfac)

/-- **Rule P7 (threads), even length** for `|det|`:
`|det H| ≤ |det (H - P)| + |det (H - P - p₀ - q)|` (I3, `EvenThreadIn.detAbsSub_le`). -/
theorem thread_even_rule (A : ι → κ → ℕ) (r : ℕ → ι) (c : ℕ → κ) (m : ℕ)
    (R : Finset ι) (C : Finset κ) (h : EvenThreadIn A R C r c m) {B₁ B₂ b : ℝ}
    (hIH₁ : IHBoundD A (R \ (Ico 0 m).image r) (C \ (Ico 1 (m + 1)).image c) B₁)
    (hIH₂ : IHBoundD A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 0 (m + 1)).image c) B₂)
    (hfac : 1 * B₁ * Psi A (R \ (Ico 0 m).image r) (C \ (Ico 1 (m + 1)).image c) +
      1 * B₂ * Psi A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 0 (m + 1)).image c) ≤
        b * Psi A R C) : IHBoundD A R C b :=
  IHBoundD.of_two (cast_le_one_add h.detAbsSub_le) (by norm_num) (by norm_num) hIH₁ hIH₂ hfac

/-- **Rule P7 (threads), odd length** for `|det|`:
`|det H| ≤ |det (H - P - p₀)| + |det (H - P - q)|` (I3, `OddThreadIn.detAbsSub_le`). -/
theorem thread_odd_rule (A : ι → κ → ℕ) (r : ℕ → ι) (c : ℕ → κ) (m : ℕ)
    (R : Finset ι) (C : Finset κ) (h : OddThreadIn A R C r c m) {B₁ B₂ b : ℝ}
    (hIH₁ : IHBoundD A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 0 (m + 1)).image c) B₁)
    (hIH₂ : IHBoundD A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 1 (m + 2)).image c) B₂)
    (hfac : 1 * B₁ * Psi A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 0 (m + 1)).image c) +
      1 * B₂ * Psi A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 1 (m + 2)).image c) ≤
        b * Psi A R C) : IHBoundD A R C b :=
  IHBoundD.of_two (cast_le_one_add h.detAbsSub_le) (by norm_num) (by norm_num) hIH₁ hIH₂ hfac

/-! ### P4\* (cuts with an exact side) -/

/-- **Rule P4\* (cut with an exact side)** for `|det|`, as `ABW.cut_rule`: the side `Z = (RS, CS)`
enters through the exact values `|det (Z - V(U))|`, the outside pieces through the induction
hypothesis (the cut inequality `detAbsSub_cut`). -/
theorem cut_rule (A : ι → κ → ℕ) {RS RT : Finset ι} {CS CT : Finset κ} (hR : Disjoint RS RT)
    (hC : Disjoint CS CT) (B : Finset (ι × κ) → ℝ) {b : ℝ}
    (hIH : ∀ U ∈ (cutPairs RS RT CS CT).powerset.filter IsMatching,
      IHBoundD A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) (B U))
    (hfac : ∑ U ∈ (cutPairs RS RT CS CT).powerset.filter IsMatching,
        ((∏ e ∈ U, A e.1 e.2 : ℕ) *
          (detAbsSub A (RS \ U.image Prod.fst) (CS \ U.image Prod.snd) : ℕ) : ℝ) * B U *
            Psi A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) ≤
        b * Psi A (RS ∪ RT) (CS ∪ CT)) :
    IHBoundD A (RS ∪ RT) (CS ∪ CT) b := by
  refine IHBoundD.of_sum ((cutPairs RS RT CS CT).powerset.filter IsMatching) (fun _ => A)
    (fun U => RT \ U.image Prod.fst) (fun U => CT \ U.image Prod.snd)
    (fun U => (((∏ e ∈ U, A e.1 e.2 : ℕ) *
      (detAbsSub A (RS \ U.image Prod.fst) (CS \ U.image Prod.snd) : ℕ) : ℕ) : ℝ)) B ?_
    (fun U _ => Nat.cast_nonneg _) hIH ?_
  · have h := (Nat.cast_le (α := ℝ)).mpr (detAbsSub_cut A hR hC)
    refine h.trans (le_of_eq ?_)
    push_cast
    refine sum_congr rfl fun U _ => by ring
  · simpa using hfac

/-! ### The rules with their local factors (`ABWRulesNum`) -/

section RulesNum

variable {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ} {m : ℕ}

/-- (I4) for a `LoopIn` loop. -/
theorem _root_.ABW.LoopIn.detAbsSub_le (h : LoopIn A R C rs cs m) :
    detAbsSub A R C ≤
      2 * detAbsSub A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) :=
  detAbsSub_loop A rs cs m h.one_le R C h.mem_r h.mem_c h.loop h.inj_r h.inj_c h.row h.col h.e1 h.e2

/-- **The local factor of P7, odd threads** (the numeric part of `ABW.thread_odd_rule_num`). -/
theorem thread_odd_fac (h : OddThreadIn A R C rs cs m) {B₁ B₂ : ℝ}
    (hB₁ : B₁ ≤ cb (cdeg A R (cs (m + 1)) ::
      degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C)))
    (hB₂ : B₂ ≤ cb (cdeg A R (cs 0) ::
      degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0))
        (rdeg A C)))
    (hfac : threadOddFactor m (cdeg A R (cs 0)) (cdeg A R (cs (m + 1)))
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C))
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0))
        (rdeg A C)) ≤ 1) :
    1 * B₁ * Psi A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) +
      1 * B₂ * Psi A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs) ≤
        cStar * Psi A R C := by
  have hμ := μ_pos; have hθ := θ_pos
  rw [h.Psi_child₁, h.Psi_child₂]
  refine two_child_bound (Psi_pos A R C) ?_ ?_ hB₁ hB₂ ?_
  · exact mul_nonneg (mul_nonneg (div_nonneg (by positivity) (ψ_pos _).le) (r_pos _).le)
      (prod_r_nonneg' _ _)
  · exact mul_nonneg (mul_nonneg (div_nonneg (by positivity) (ψ_pos _).le) (r_pos _).le)
      (prod_r_nonneg' _ _)
  · unfold threadOddFactor at hfac
    rw [prod_degList, prod_degList, div_le_one cStar_pos] at hfac
    exact hfac

/-- **Rule P7, odd threads, with the local factor** for `|det|`, as `ABW.thread_odd_rule_num`. -/
theorem thread_odd_rule_num (h : OddThreadIn A R C rs cs m) {B₁ B₂ : ℝ}
    (hIH₁ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₁)
    (hIH₂ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs) B₂)
    (hB₁ : B₁ ≤ cb (cdeg A R (cs (m + 1)) ::
      degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C)))
    (hB₂ : B₂ ≤ cb (cdeg A R (cs 0) ::
      degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0))
        (rdeg A C)))
    (hfac : threadOddFactor m (cdeg A R (cs 0)) (cdeg A R (cs (m + 1)))
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C))
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0))
        (rdeg A C)) ≤ 1) :
    IHBoundD A R C cStar :=
  thread_odd_rule A rs cs m R C h hIH₁ hIH₂ (thread_odd_fac h hB₁ hB₂ hfac)

/-- **The local factor of P7, even threads** (the numeric part of `ABW.thread_even_rule_num`). -/
theorem thread_even_fac (h : EvenThreadIn A R C rs cs m) {B₁ B₂ : ℝ}
    (hB₁ : B₁ ≤ cb [cdeg A R (cs 0), rdeg A C (rs m)])
    (hB₂ : B₂ ≤ cb
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
        degList ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)) (cdeg A R)))
    (hfac : threadEvenFactor m (cdeg A R (cs 0)) (rdeg A C (rs m))
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C))
      (degList ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)) (cdeg A R)) ≤
        1) :
    1 * B₁ * Psi A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) +
      1 * B₂ * Psi A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) ≤
        cStar * Psi A R C := by
  have hμ := μ_pos; have hθ := θ_pos
  rw [h.Psi_child₁, h.Psi_child₂]
  refine two_child_bound (Psi_pos A R C) ?_ ?_ hB₁ hB₂ ?_
  · exact mul_nonneg (by positivity) (mul_nonneg (r_pos _).le (r_pos _).le)
  · exact mul_nonneg (div_nonneg (by positivity) (mul_pos (ψ_pos _) (ψ_pos _)).le)
      (mul_nonneg (prod_r_nonneg' _ _) (prod_r_nonneg' _ _))
  · unfold threadEvenFactor at hfac
    rw [List.map_append, List.prod_append, prod_degList, prod_degList,
      div_le_one cStar_pos] at hfac
    exact hfac

/-- **Rule P7, even threads, with the local factor** for `|det|`, as `ABW.thread_even_rule_num`. -/
theorem thread_even_rule_num (h : EvenThreadIn A R C rs cs m) {B₁ B₂ : ℝ}
    (hIH₁ : IHBoundD A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁)
    (hIH₂ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂)
    (hB₁ : B₁ ≤ cb [cdeg A R (cs 0), rdeg A C (rs m)])
    (hB₂ : B₂ ≤ cb
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
        degList ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)) (cdeg A R)))
    (hfac : threadEvenFactor m (cdeg A R (cs 0)) (rdeg A C (rs m))
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C))
      (degList ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)) (cdeg A R)) ≤
        1) :
    IHBoundD A R C cStar :=
  thread_even_rule A rs cs m R C h hIH₁ hIH₂ (thread_even_fac h hB₁ hB₂ hfac)

/-- **The local factor of P5** (the numeric part of `ABW.loop_rule_num`). -/
theorem loop_fac (h : LoopIn A R C rs cs m) {B : ℝ}
    (hB : B ≤ (if 3 ≤ cdeg A R (cs 0) - 2 then
        max (cb (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0))
          (rdeg A C))) hE
      else cb (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0))
          (rdeg A C))))
    (hfac : loopFactor m (cdeg A R (cs 0))
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C)) ≤
        1) :
    2 * B * Psi A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) ≤
      cStar * Psi A R C := by
  have hμ := μ_pos; have hθ := θ_pos
  rw [h.Psi_child]
  set ρ := μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m + 1) / ψ (cdeg A R (cs 0)) *
    ∏ i ∈ (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0), r (rdeg A C i) with hρ
  have hρ0 : 0 ≤ ρ := mul_nonneg (div_nonneg (by positivity) (ψ_pos _).le) (prod_r_nonneg' _ _)
  set β := (if 3 ≤ cdeg A R (cs 0) - 2 then
        max (cb (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0))
          (rdeg A C))) hE
      else cb (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0))
          (rdeg A C))) with hβ
  have e : loopFactor m (cdeg A R (cs 0))
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C)) =
        2 * (ρ * β) / cStar := by
    unfold loopFactor; rw [prod_degList, hρ, hβ]; ring
  rw [e, div_le_one cStar_pos] at hfac
  have hP := Psi_pos A R C
  calc 2 * B * (Psi A R C * ρ) = Psi A R C * (2 * (ρ * B)) := by ring
    _ ≤ Psi A R C * (2 * (ρ * β)) := by
        gcongr
    _ ≤ Psi A R C * cStar := mul_le_mul_of_nonneg_left hfac hP.le
    _ = cStar * Psi A R C := by ring

/-- **Rule P5 (loops), with the local factor** for `|det|`, as `ABW.loop_rule_num`. -/
theorem loop_rule_num (h : LoopIn A R C rs cs m) {B : ℝ}
    (hIH : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B)
    (hB : B ≤ (if 3 ≤ cdeg A R (cs 0) - 2 then
        max (cb (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0))
          (rdeg A C))) hE
      else cb (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0))
          (rdeg A C))))
    (hfac : loopFactor m (cdeg A R (cs 0))
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C)) ≤
        1) :
    IHBoundD A R C cStar :=
  IHBoundD.of_one (w := ((2 : ℕ) : ℝ)) (cast_le_mul h.detAbsSub_le) (by norm_num) hIH
    (by push_cast; exact loop_fac h hB hfac)

/-! #### Rule P7 and P5 with the Table 2 rows -/

/-- **P7, odd threads, Table 2 rows** for `|det|`, as `ABW.thread_odd_rule_row`. -/
theorem thread_odd_rule_row (h : OddThreadIn A R C rs cs m) (ha : 3 ≤ cdeg A R (cs 0))
    (hb : 3 ≤ cdeg A R (cs (m + 1)))
    (hrow : 1 ≤ m ∨ 4 ≤ cdeg A R (cs 0) ∨ 4 ≤ cdeg A R (cs (m + 1))) {B₁ B₂ : ℝ}
    (hIH₁ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₁)
    (hIH₂ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs) B₂)
    (hB₁ : B₁ ≤ cb (cdeg A R (cs (m + 1)) ::
      degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C)))
    (hB₂ : B₂ ≤ cb (cdeg A R (cs 0) ::
      degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0))
        (rdeg A C))) :
    IHBoundD A R C cStar := by
  refine thread_odd_rule_num h hIH₁ hIH₂ hB₁ hB₂ ?_
  have l₀ := (length_degList _ (rdeg A C)).trans h.card_N₀
  have lq := (length_degList _ (rdeg A C)).trans h.card_Nq
  rcases hrow with hm | hh
  · exact (thread_odd_long m _ _ hm ha hb _ _ l₀ lq).trans (by norm_num)
  · exact (thread_odd_highEnd m _ _ ha hb hh _ _ l₀ lq).trans (by norm_num)

/-- **P7, `L = 1`, ends of degree 3, Table 2 row 1** for `|det|`, as `ABW.thread_one_rule_33`. -/
theorem thread_one_rule_33 (h : OddThreadIn A R C rs cs 0) (ha : cdeg A R (cs 0) = 3)
    (hb : cdeg A R (cs 1) = 3)
    (hhigh : (degList ((R \ (Ico 0 1).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
      degList ((R \ (Ico 0 1).image rs).filter (fun i => A i (cs 1) ≠ 0)) (rdeg A C)).countP
        (fun d => 3 < d) ≤ 2) {B₁ B₂ : ℝ}
    (hIH₁ : IHBoundD A (R \ (Ico 0 1).image rs) (C \ (Ico 0 1).image cs) B₁)
    (hIH₂ : IHBoundD A (R \ (Ico 0 1).image rs) (C \ (Ico 1 2).image cs) B₂)
    (hB₁ : B₁ ≤ cb (cdeg A R (cs 1) ::
      degList ((R \ (Ico 0 1).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C)))
    (hB₂ : B₂ ≤ cb (cdeg A R (cs 0) ::
      degList ((R \ (Ico 0 1).image rs).filter (fun i => A i (cs 1) ≠ 0)) (rdeg A C))) :
    IHBoundD A R C cStar := by
  refine thread_odd_rule_num h hIH₁ hIH₂ hB₁ hB₂ ?_
  have l₀ := (length_degList _ (rdeg A C)).trans h.card_N₀
  have lq := (length_degList _ (rdeg A C)).trans h.card_Nq
  rw [ha] at l₀; rw [hb] at lq
  obtain ⟨n₁, n₂, e₀⟩ := List.length_eq_two.mp l₀
  obtain ⟨n₃, n₄, eq⟩ := List.length_eq_two.mp lq
  rw [e₀, eq] at hhigh ⊢
  rw [ha, hb, threadOddFactor_zero]
  exact (threadOne_33_le n₁ n₂ n₃ n₄ (by rw [isHigh_sum_eq_countP]; exact hhigh)).trans
    (by norm_num)

/-- **P7, even threads, Table 2 rows**, ends not adjacent, for `|det|`, as
`ABW.thread_even_rule_row`. -/
theorem thread_even_rule_row (h : EvenThreadIn A R C rs cs m) (hadj : A (rs m) (cs 0) = 0)
    (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m))
    (hrow : 2 ≤ m ∨ 4 ≤ cdeg A R (cs 0) ∨ 4 ≤ rdeg A C (rs m)) {B₁ B₂ : ℝ}
    (hIH₁ : IHBoundD A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁)
    (hIH₂ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂)
    (hB₁ : B₁ ≤ cb [cdeg A R (cs 0), rdeg A C (rs m)])
    (hB₂ : B₂ ≤ cb
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
        degList ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)) (cdeg A R))) :
    IHBoundD A R C cStar := by
  refine thread_even_rule_num h hIH₁ hIH₂ hB₁ hB₂ ?_
  have l₀ := (length_degList _ (rdeg A C)).trans (h.card_N₀ hadj)
  have lq := (length_degList _ (cdeg A R)).trans (h.card_Nq hadj)
  rcases hrow with hm | hh
  · exact (thread_even_long m _ _ hm ha hb _ _ l₀ lq).trans (by norm_num)
  · exact (thread_even_highEnd m _ _ h.one_le ha hb hh _ _ l₀ lq).trans (by norm_num)

/-- **P7, even threads with adjacent ends (`L = 2m ≥ 4`)** for `|det|`, as
`ABW.thread_even_rule_adj`. (For `L = 2` adjacent ends are a containment `N(x₁) ⊆ N(q)`, rule
R⊆.) -/
theorem thread_even_rule_adj (h : EvenThreadIn A R C rs cs m) (hadj : A (rs m) (cs 0) ≠ 0)
    (hm : 2 ≤ m) (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m)) {B₁ B₂ : ℝ}
    (hIH₁ : IHBoundD A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁)
    (hIH₂ : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂)
    (hB₁ : B₁ ≤ cb [cdeg A R (cs 0), rdeg A C (rs m)])
    (hB₂ : B₂ ≤ cb
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
        degList ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)) (cdeg A R))) :
    IHBoundD A R C cStar := by
  refine thread_even_rule_num h hIH₁ hIH₂ hB₁ hB₂ ?_
  have l₀ := (length_degList _ (rdeg A C)).trans (h.card_N₀_adj hadj)
  have lq := (length_degList _ (cdeg A R)).trans (h.card_Nq_adj hadj)
  exact (thread_even_adj m _ _ hm ha hb _ _ l₀ lq).trans (by norm_num)

/-- **P7, `L = 2`, ends of degree 3 with a low outer neighbour** for `|det|`, as
`ABW.thread_two_rule_33_low`. -/
theorem thread_two_rule_33_low (h : EvenThreadIn A R C rs cs 1) (hadj : A (rs 1) (cs 0) = 0)
    (ha : cdeg A R (cs 0) = 3) (hb : rdeg A C (rs 1) = 3)
    (hlow : ∃ d ∈ degList ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
        degList ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) (cdeg A R), d ≤ 3)
    {B₁ B₂ : ℝ}
    (hIH₁ : IHBoundD A (R \ (Ico 0 1).image rs) (C \ (Ico 1 2).image cs) B₁)
    (hIH₂ : IHBoundD A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs) B₂)
    (hB₁ : B₁ ≤ cb [cdeg A R (cs 0), rdeg A C (rs 1)])
    (hB₂ : B₂ ≤ cb
      (degList ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
        degList ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) (cdeg A R))) :
    IHBoundD A R C cStar := by
  refine thread_even_rule_num h hIH₁ hIH₂ hB₁ hB₂ ?_
  have l₀ := (length_degList _ (rdeg A C)).trans (h.card_N₀ hadj)
  have lq := (length_degList _ (cdeg A R)).trans (h.card_Nq hadj)
  rw [ha] at l₀; rw [hb] at lq
  rw [ha, hb]
  exact (thread_two_33_low _ _ l₀ lq hlow).trans (by norm_num)

/-- **P5 (loops), Table 2 row "loops"** for `|det|`, as `ABW.loop_rule_row`. -/
theorem loop_rule_row (h : LoopIn A R C rs cs m) (hm : 2 ≤ m) (ha : 4 ≤ cdeg A R (cs 0)) {B : ℝ}
    (hIH : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B)
    (hB : B ≤ (if 3 ≤ cdeg A R (cs 0) - 2 then
        max (cb (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0))
          (rdeg A C))) hE
      else cb (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0))
          (rdeg A C)))) :
    IHBoundD A R C cStar :=
  loop_rule_num h hIH hB ((loop_row m _ hm ha _
    ((length_degList _ (rdeg A C)).trans h.card_N)).trans (by norm_num))

/-! #### Rule P2 (cycles) -/

/-- **Rule P2** for `|det|`: a cycle of length `≥ 10` has `|det| ≤ pm = 2 ≤ c* Ψ`. No children, so
the permanent's bound `ABW.cycle_rule` transfers through `|det| ≤ pm`. (`|det C_{2n}|` is `0` or
`2`.) -/
theorem cycle_rule (h : LoopIn A R C rs cs m) (hR : R = (Ico 0 (m + 1)).image rs)
    (hC : C = (Ico 0 (m + 1)).image cs) (hm : 4 ≤ m) : IHBoundD A R C cStar :=
  (ABW.cycle_rule h hR hC hm).toD

/-! #### Two-level certificates T1 / T2 (confirmed reading) -/

/-- **T1 as a rule** for `|det|`, as `ABW.thread_odd_rule_twoLevel`. -/
theorem thread_odd_rule_twoLevel (h : OddThreadIn A R C rs cs m) {B₁d B₁i B₂d B₂i : ℝ}
    (h₁d : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₁d)
    (h₁i : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₁i)
    (h₂d : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs) B₂d)
    (h₂i : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs) B₂i)
    (hfac : 1 * min B₁d B₁i * Psi A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) +
      1 * min B₂d B₂i * Psi A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs) ≤
        cStar * Psi A R C) : IHBoundD A R C cStar :=
  thread_odd_rule A rs cs m R C h (h₁d.min h₁i) (h₂d.min h₂i) hfac

/-- **T2 as a rule** for `|det|`, as `ABW.thread_even_rule_twoLevel`. -/
theorem thread_even_rule_twoLevel (h : EvenThreadIn A R C rs cs m) {B₁d B₁i B₂d B₂i : ℝ}
    (h₁d : IHBoundD A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁d)
    (h₁i : IHBoundD A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁i)
    (h₂d : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂d)
    (h₂i : IHBoundD A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂i)
    (hfac : 1 * min B₁d B₁i * Psi A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) +
      1 * min B₂d B₂i * Psi A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) ≤
        cStar * Psi A R C) : IHBoundD A R C cStar :=
  thread_even_rule A rs cs m R C h (h₁d.min h₁i) (h₂d.min h₂i) hfac

end RulesNum

end Det

end ABW
