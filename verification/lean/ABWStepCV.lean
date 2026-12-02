import ABWStepP7

/-!
# Milestone 7: the cut-vertex rule C1

**The rule.** Let `v` be a cut vertex of a connected bridgeless graph `H`, say a row (columns by
transposition): `H - v` is the disjoint union of two nonempty parts `S = (RS, CS)` and
`T = (RT, CT)` with no edges between them (`CutRow`).

* **The identity** (`CutRow.permSub_eq`). Expanding at `v` and splitting the sum by the side of
  the partner of `v`,
  `pm(H) = pm(S + v) pm(T) + pm(S) pm(T + v)`.
  By balance at most one term is nonzero: `pm(S + v) ≠ 0` needs `|RS| + 1 = |CS|`, and
  `pm(S) ≠ 0` needs `|RS| = |CS|` (`permSub_eq_zero_of_card_ne`).
* **The potential** (`CutRow.Psi_le`). Only `v` (losing its `d_T` edges into `T`) and its
  neighbours in `T` (one edge each) change degree, so
  `Ψ(S + v) Ψ(T) ≤ Ψ(H) θ₀^{2 d_T}` (`ψ_sub_le`). With no bridge, `d_T ≥ 2`: the potential gain is
  at least `θ₀⁻⁴`.
* **The bound** (`CutRow.term_le`). Both `S + v` and `T` have exactly the `d_T` edges at `v` as
  boundary, so each has at most `d_T / 2` components (`two_mul_card_comps_le`), each with bound
  `≤ hE`. The term is at most `hE^{d_T} θ₀^{2 d_T} Ψ(H) ≤ (hE θ₀²)² Ψ(H) ≤ 0.78 Ψ(H) ≤ c* Ψ(H)`,
  even when both sides are members.
* `step_cutVertex`: a connected bridgeless graph with a cut vertex (in either orientation,
  `HasCutVertex`) satisfies `pm(H) ≤ c* Ψ(H)`, given the induction hypothesis.

**Its place in the step structure.** The rule needs only what P3 provides (a connected bridgeless
graph and the induction hypothesis), so it can be applied right after P3, before P4\*. P4\* does
not use the absence of a cut vertex and C1 does not use the absence of P4\* configurations, so in
Lean the rule is applied at the residual stage: `c1OddRes2_of_res3` and `c1EvenRes2_of_res3` reduce
`C1OddRes2`/`C1EvenRes2` to `C1OddRes3`/`C1EvenRes3`, which add `¬ HasCutVertex` (`H` is
2-connected). `theoremA_of_res3`: Theorem A from the two 2-connected residuals.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

section CutVertex

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- **A cut row** `v` of `H = (R, C)`: `H - v` is the union of the nonempty parts `S = (RS, CS)`
and `T = (RT, CT)`, with no edges between them. -/
structure CutRow (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (v : ι) (RS RT : Finset ι)
    (CS CT : Finset κ) : Prop where
  hv : v ∈ R
  hRU : RS ∪ RT = R.erase v
  hCU : CS ∪ CT = C
  hR : Disjoint RS RT
  hC : Disjoint CS CT
  hST : ∀ i ∈ RS, ∀ j ∈ CT, A i j = 0
  hTS : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0
  hSne : (vset RS CS).Nonempty
  hTne : (vset RT CT).Nonempty

/-- `H` has a cut row. -/
def HasCutRow (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : Prop :=
  ∃ (v : ι) (RS RT : Finset ι) (CS CT : Finset κ), CutRow A R C v RS RT CS CT

/-- `H` has a cut vertex: a cut row of `H` or of `Hᵀ`. -/
def HasCutVertex (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : Prop :=
  HasCutRow A R C ∨ HasCutRow (fun j i => A i j) C R

theorem hasCutVertex_transpose : HasCutVertex (fun j i => A i j) C R ↔ HasCutVertex A R C :=
  Or.comm

omit [DecidableEq κ] in
theorem cdeg_union_disj (A : ι → κ → ℕ) {RS RT : Finset ι} (hR : Disjoint RS RT) (j : κ) :
    cdeg A (RS ∪ RT) j = cdeg A RS j + cdeg A RT j :=
  rdeg_union_disj (fun j i => A i j) hR j

variable {v : ι} {RS RT : Finset ι} {CS CT : Finset κ}

theorem CutRow.symm (h : CutRow A R C v RS RT CS CT) : CutRow A R C v RT RS CT CS :=
  ⟨h.hv, by rw [union_comm]; exact h.hRU, by rw [union_comm]; exact h.hCU, h.hR.symm, h.hC.symm,
    h.hTS, h.hST, h.hTne, h.hSne⟩

theorem CutRow.v_not_mem_S (h : CutRow A R C v RS RT CS CT) : v ∉ RS := fun hv => by
  have : v ∈ R.erase v := h.hRU ▸ mem_union_left RT hv
  exact not_mem_erase v R this

theorem CutRow.v_not_mem_T (h : CutRow A R C v RS RT CS CT) : v ∉ RT := h.symm.v_not_mem_S

theorem CutRow.S_sub (h : CutRow A R C v RS RT CS CT) : RS ⊆ R := fun i hi =>
  mem_of_mem_erase (h.hRU ▸ mem_union_left RT hi : i ∈ R.erase v)

theorem CutRow.T_sub (h : CutRow A R C v RS RT CS CT) : RT ⊆ R := h.symm.S_sub

theorem CutRow.CS_sub (h : CutRow A R C v RS RT CS CT) : CS ⊆ C := h.hCU ▸ subset_union_left

theorem CutRow.CT_sub (h : CutRow A R C v RS RT CS CT) : CT ⊆ C := h.hCU ▸ subset_union_right

theorem CutRow.insert_union (h : CutRow A R C v RS RT CS CT) : insert v RS ∪ RT = R := by
  rw [Finset.insert_union, h.hRU, insert_erase h.hv]

theorem CutRow.insert_sub (h : CutRow A R C v RS RT CS CT) : insert v RS ⊆ R :=
  insert_subset h.hv h.S_sub

/-- **The cut-vertex identity**: `pm(H) = pm(S + v) pm(T) + pm(S) pm(T + v)`. -/
theorem CutRow.permSub_eq (h : CutRow A R C v RS RT CS CT) :
    permSub A R C = permSub A (insert v RS) CS * permSub A RT CT +
      permSub A RS CS * permSub A (insert v RT) CT := by
  have hvS := h.v_not_mem_S
  have hvT := h.v_not_mem_T
  rw [permSub_row A h.hv, ← h.hCU, sum_union h.hC, ← h.hRU,
    permSub_row A (mem_insert_self v RS), permSub_row A (mem_insert_self v RT),
    erase_insert hvS, erase_insert hvT, sum_mul, mul_sum]
  congr 1
  · refine sum_congr rfl fun c hc => ?_
    have hcT : c ∉ CT := disjoint_left.mp h.hC hc
    rw [erase_union_distrib, erase_eq_of_not_mem hcT,
      permSub_union_noedge A h.hR (disjoint_of_subset_left (erase_subset _ _) h.hC)
        (fun i hi j hj => h.hST i hi j hj) (fun i hi j hj => h.hTS i hi j (mem_of_mem_erase hj)),
      mul_assoc]
  · refine sum_congr rfl fun c hc => ?_
    have hcS : c ∉ CS := disjoint_right.mp h.hC hc
    rw [erase_union_distrib, erase_eq_of_not_mem hcS,
      permSub_union_noedge A h.hR (disjoint_of_subset_right (erase_subset _ _) h.hC)
        (fun i hi j hj => h.hST i hi j (mem_of_mem_erase hj)) (fun i hi j hj => h.hTS i hi j hj)]
    ring

/-- The boundary of `S + v` is the set of edges from `v` into `T`. -/
theorem CutRow.edgeBdry_S_sub (h : CutRow A R C v RS RT CS CT) :
    edgeBdry A R C (insert v RS) CS ⊆
      (CT.filter fun j => A v j ≠ 0).image (fun j => (v, j)) := by
  intro e he
  obtain ⟨hi, hj, hA, hiff⟩ := mem_edgeBdry.mp he
  rw [mem_image]
  by_cases hiS : e.1 ∈ insert v RS
  · have hjS : e.2 ∉ CS := hiff.mp hiS
    have hjT : e.2 ∈ CT := by
      rw [← h.hCU] at hj; exact (mem_union.mp hj).resolve_left hjS
    rcases mem_insert.mp hiS with hv | hiRS
    · refine ⟨e.2, mem_filter.mpr ⟨hjT, hv ▸ hA⟩, ?_⟩
      rw [← hv]
    · exact absurd (h.hST _ hiRS _ hjT) hA
  · have hjS : e.2 ∈ CS := by by_contra hc; exact hiS (hiff.mpr hc)
    have hiT : e.1 ∈ RT := by
      have : e.1 ∈ R.erase v := mem_erase.mpr ⟨fun e' => hiS (e' ▸ mem_insert_self _ _), hi⟩
      rw [← h.hRU] at this
      exact (mem_union.mp this).resolve_left fun h' => hiS (mem_insert_of_mem h')
    exact absurd (h.hTS _ hiT _ hjS) hA

/-- The boundary of `T` is the set of edges from `v` into `T`. -/
theorem CutRow.edgeBdry_T_sub (h : CutRow A R C v RS RT CS CT) :
    edgeBdry A R C RT CT ⊆ (CT.filter fun j => A v j ≠ 0).image (fun j => (v, j)) := by
  intro e he
  obtain ⟨hi, hj, hA, hiff⟩ := mem_edgeBdry.mp he
  rw [mem_image]
  by_cases hiT : e.1 ∈ RT
  · have hjT : e.2 ∉ CT := hiff.mp hiT
    have hjS : e.2 ∈ CS := by
      rw [← h.hCU] at hj; exact (mem_union.mp hj).resolve_right hjT
    exact absurd (h.hTS _ hiT _ hjS) hA
  · have hjT : e.2 ∈ CT := by by_contra hc; exact hiT (hiff.mpr hc)
    by_cases hv : e.1 = v
    · refine ⟨e.2, mem_filter.mpr ⟨hjT, hv ▸ hA⟩, ?_⟩
      rw [← hv]
    · have : e.1 ∈ R.erase v := mem_erase.mpr ⟨hv, hi⟩
      rw [← h.hRU] at this
      have hiS : e.1 ∈ RS := (mem_union.mp this).resolve_right hiT
      exact absurd (h.hST _ hiS _ hjT) hA

/-- **The potential across a cut vertex**: `Ψ(S + v) Ψ(T) ≤ Ψ(H) θ₀^{2 d_T}`. -/
theorem CutRow.Psi_le (h : CutRow A R C v RS RT CS CT) :
    Psi A (insert v RS) CS * Psi A RT CT ≤
      Psi A R C * θ₀ ^ (2 * (CT.filter fun j => A v j ≠ 0).card) := by
  have hvS := h.v_not_mem_S
  have hθ₀ := θ₀_pos
  have hdisj : Disjoint (insert v RS) RT := disjoint_insert_left.mpr ⟨h.v_not_mem_T, h.hR⟩
  have key := Psi_cut A hdisj h.hC
  rw [h.insert_union, h.hCU] at key
  rw [key]
  refine mul_le_mul_of_nonneg_left ?_ (Psi_pos A R C).le
  set d := (CT.filter fun j => A v j ≠ 0).card with hd
  -- the rows of `S` and `T` and the columns of `S` keep their degrees
  have hRS : ∏ i ∈ RS, ψ (rdeg A CS i) / ψ (rdeg A C i) = 1 := by
    refine prod_eq_one fun i hi => ?_
    have e : rdeg A C i = rdeg A CS i := by
      rw [← h.hCU, rdeg_union_disj A h.hC]
      have : rdeg A CT i = 0 := by
        unfold rdeg; rw [card_eq_zero, filter_eq_empty_iff]
        intro j hj; simp [h.hST i hi j hj]
      omega
    rw [e, div_self (ψ_pos _).ne']
  have hRT : ∏ i ∈ RT, ψ (rdeg A CT i) / ψ (rdeg A C i) = 1 := by
    refine prod_eq_one fun i hi => ?_
    have e : rdeg A C i = rdeg A CT i := by
      rw [← h.hCU, rdeg_union_disj A h.hC]
      have : rdeg A CS i = 0 := by
        unfold rdeg; rw [card_eq_zero, filter_eq_empty_iff]
        intro j hj; simp [h.hTS i hi j hj]
      omega
    rw [e, div_self (ψ_pos _).ne']
  have hCS : ∏ j ∈ CS, ψ (cdeg A (insert v RS) j) / ψ (cdeg A R j) = 1 := by
    refine prod_eq_one fun j hj => ?_
    rw [← h.insert_union, cdeg_union_of_zero A hdisj fun i hi => h.hTS i hi j hj,
      div_self (ψ_pos _).ne']
  -- `v` loses its `d` edges into `T`
  have hv : ψ (rdeg A CS v) / ψ (rdeg A C v) ≤ θ₀ ^ d := by
    have e : rdeg A C v = rdeg A CS v + d := by
      rw [← h.hCU, rdeg_union_disj A h.hC]; rfl
    rw [div_le_iff₀ (ψ_pos _)]
    have := Cut.ψ_sub_le (d := rdeg A C v) (ℓ := d) (by omega)
    rw [show rdeg A C v - d = rdeg A CS v by omega] at this
    linarith
  -- each column of `T` loses at most its edge to `v`
  have hCT : ∏ j ∈ CT, ψ (cdeg A RT j) / ψ (cdeg A R j) ≤ θ₀ ^ d := by
    have hterm : ∀ j ∈ CT, ψ (cdeg A RT j) / ψ (cdeg A R j) ≤
        θ₀ ^ (if A v j ≠ 0 then 1 else 0) := by
      intro j hj
      have e : cdeg A R j = cdeg A RT j + (if A v j ≠ 0 then 1 else 0) := by
        rw [← h.insert_union, union_comm, cdeg_union_disj A (disjoint_insert_right.mpr
          ⟨h.v_not_mem_T, h.hR.symm⟩)]
        congr 1
        unfold cdeg
        rw [filter_insert]
        have hS0 : RS.filter (fun i => A i j ≠ 0) = ∅ :=
          filter_eq_empty_iff.mpr fun i hi => by simp [h.hST i hi j hj]
        split_ifs with hA
        · rw [hS0, card_insert_of_not_mem (by simp)]; rfl
        · rw [hS0]; rfl
      rw [div_le_iff₀ (ψ_pos _)]
      have := Cut.ψ_sub_le (d := cdeg A R j) (ℓ := if A v j ≠ 0 then 1 else 0) (by omega)
      rw [show cdeg A R j - (if A v j ≠ 0 then 1 else 0) = cdeg A RT j by omega] at this
      linarith
    calc ∏ j ∈ CT, ψ (cdeg A RT j) / ψ (cdeg A R j)
        ≤ ∏ j ∈ CT, θ₀ ^ (if A v j ≠ 0 then 1 else 0) :=
          prod_le_prod (fun j _ => div_nonneg (ψ_pos _).le (ψ_pos _).le) hterm
      _ = θ₀ ^ d := by
          rw [prod_pow_eq_pow_sum, hd, card_filter]
  rw [prod_insert hvS, hRS, hRT, hCS, mul_one, mul_one, one_mul, pow_mul', sq]
  exact mul_le_mul hv hCT (prod_nonneg fun j _ => div_nonneg (ψ_pos _).le (ψ_pos _).le)
    (pow_nonneg hθ₀.le _)

/-- `(hE θ₀²)² ≤ c*`: the cut-vertex factor (`≈ 0.779`). -/
theorem hE_θ₀_sq_sq_le : (hE * θ₀ ^ 2) ^ 2 ≤ cStar := by
  have h1 := θ₀_sq_K2_le
  have h2 := θ₀_le
  have h3 := θ₀_pos
  have h4 : θ₀ ^ 2 * hE ^ 2 ≤ 1.0591 := by
    have : θ₀ ^ 2 ≤ 0.8945098943 ^ 2 := pow_le_pow_left₀ h3.le h2 2
    have : hE ^ 2 = 1.1031 ^ 2 := by norm_num [hE]
    nlinarith
  calc (hE * θ₀ ^ 2) ^ 2 = θ₀ ^ 2 * (θ₀ ^ 2 * hE ^ 2) := by ring
    _ ≤ θ₀ ^ 2 * 1.0591 := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = θ₀ * θ₀ * 1.0591 := by ring
    _ ≤ cStar := h1

/-- **One term of the cut-vertex identity**: `pm(S + v) pm(T) ≤ c* Ψ(H)`. -/
theorem CutRow.term_le (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C) (hconn : IsConn A R C)
    (hnb : ¬ HasBridge A R C) (IH : IHBelow ι κ (gsize A R C))
    (h : CutRow A R C v RS RT CS CT) :
    ((permSub A (insert v RS) CS : ℕ) : ℝ) * (permSub A RT CT : ℕ) ≤ cStar * Psi A R C := by
  set d := (CT.filter fun j => A v j ≠ 0).card with hd
  have hvS := h.v_not_mem_S
  have hvT := h.v_not_mem_T
  have hS₁R := h.insert_sub
  have hS₁C := h.CS_sub
  have hTR := h.T_sub
  have hTC := h.CT_sub
  -- a vertex of `T` is not in `S + v`
  obtain ⟨w, hwT⟩ := h.hTne
  have hwH : w ∈ vset R C := disjSum_mono hTR hTC hwT
  have hwS : w ∉ vset (insert v RS) CS := by
    intro hw
    cases w with
    | inl i =>
      have hiT : i ∈ RT := inl_mem_disjSum.mp hwT
      rcases mem_insert.mp (inl_mem_disjSum.mp hw) with e | hiS
      · exact hvT (e ▸ hiT)
      · exact disjoint_left.mp h.hR hiS hiT
    | inr j => exact disjoint_left.mp h.hC (inr_mem_disjSum.mp hw) (inr_mem_disjSum.mp hwT)
  have hvH : (.inl v : ι ⊕ κ) ∈ vset R C := inl_mem_disjSum.mpr h.hv
  have hvT' : (.inl v : ι ⊕ κ) ∉ vset RT CT := fun hh => hvT (inl_mem_disjSum.mp hh)
  -- the induction hypothesis on both sides
  have hlt₁ : gsize A (insert v RS) CS < gsize A R C := by
    refine gsize_lt hS₁R hS₁C ?_
    by_contra hne
    push_neg at hne
    exact hwS (by rw [hne.1, hne.2]; exact hwH)
  have hlt₂ : gsize A RT CT < gsize A R C :=
    gsize_lt hTR hTC (Or.inl fun e => hvT (e ▸ h.hv))
  have hIH₁ := IH A _ _ hlt₁ (h01.mono hS₁R hS₁C) (hC4.mono hS₁R hS₁C)
  have hIH₂ := IH A _ _ hlt₂ (h01.mono hTR hTC) (hC4.mono hTR hTC)
  -- the component counts
  have hb₁ : (edgeBdry A R C (insert v RS) CS).card ≤ d :=
    (card_le_card h.edgeBdry_S_sub).trans card_image_le
  have hb₂ : (edgeBdry A R C RT CT).card ≤ d :=
    (card_le_card h.edgeBdry_T_sub).trans card_image_le
  have c₁ := two_mul_card_comps_le hconn hnb hS₁R hS₁C hwH hwS
  have c₂ := two_mul_card_comps_le hconn hnb hTR hTC hvH hvT'
  have hd2 : 2 ≤ d := by
    obtain ⟨u, hu⟩ := h.hTne
    have := two_le_card_edgeBdry hconn hnb hTR hTC hu hvH hvT'
    omega
  have hB₁ := bPrime_le_pow (h01.mono hS₁R hS₁C)
  have hB₂ := bPrime_le_pow (h01.mono hTR hTC)
  have hPsi := h.Psi_le
  rw [← hd] at hPsi
  have hE1 : (1 : ℝ) ≤ hE := Cut.one_le_hE
  have hθ₀ := θ₀_pos
  have hP₁ := Psi_pos A (insert v RS) CS
  have hP₂ := Psi_pos A RT CT
  have hcount : (comps A (insert v RS) CS).card + (comps A RT CT).card ≤ d := by omega
  have hx : 0 ≤ hE * θ₀ ^ 2 := by positivity
  have hx1 : hE * θ₀ ^ 2 ≤ 1 := by
    have := Cut.θ₀_sq_mul_hE_le_one; linarith [mul_comm (θ₀ ^ 2) hE]
  calc ((permSub A (insert v RS) CS : ℕ) : ℝ) * (permSub A RT CT : ℕ)
      ≤ (bPrime A (insert v RS) CS * Psi A (insert v RS) CS) *
          (bPrime A RT CT * Psi A RT CT) :=
        mul_le_mul hIH₁ hIH₂ (Nat.cast_nonneg _) (mul_nonneg bPrime_nonneg hP₁.le)
    _ = (bPrime A (insert v RS) CS * bPrime A RT CT) *
          (Psi A (insert v RS) CS * Psi A RT CT) := by ring
    _ ≤ (hE ^ (comps A (insert v RS) CS).card * hE ^ (comps A RT CT).card) *
          (Psi A R C * θ₀ ^ (2 * d)) :=
        mul_le_mul (mul_le_mul hB₁ hB₂ bPrime_nonneg (by positivity)) hPsi
          (mul_nonneg hP₁.le hP₂.le) (by positivity)
    _ ≤ hE ^ d * (Psi A R C * θ₀ ^ (2 * d)) := by
        rw [← pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hE1 hcount)
          (mul_nonneg (Psi_pos A R C).le (by positivity))
    _ = (hE * θ₀ ^ 2) ^ d * Psi A R C := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ (hE * θ₀ ^ 2) ^ 2 * Psi A R C :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx hx1 hd2) (Psi_pos A R C).le
    _ ≤ cStar * Psi A R C := mul_le_mul_of_nonneg_right hE_θ₀_sq_sq_le (Psi_pos A R C).le

/-- **The cut-vertex rule C1 at a row.** -/
theorem step_cutRow (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C) (hconn : IsConn A R C)
    (hnb : ¬ HasBridge A R C) (IH : IHBelow ι κ (gsize A R C))
    (h : CutRow A R C v RS RT CS CT) : IHBound A R C cStar := by
  unfold IHBound
  rw [h.permSub_eq]
  by_cases hc : (insert v RS).card = CS.card
  · have h0 : permSub A RS CS = 0 := by
      refine permSub_eq_zero_of_card_ne A ?_
      rw [card_insert_of_not_mem h.v_not_mem_S] at hc; omega
    rw [h0, zero_mul, add_zero, Nat.cast_mul]
    exact h.term_le h01 hC4 hconn hnb IH
  · have h0 : permSub A (insert v RS) CS = 0 := permSub_eq_zero_of_card_ne A hc
    rw [h0, zero_mul, zero_add, Nat.cast_mul, mul_comm]
    exact h.symm.term_le h01 hC4 hconn hnb IH

/-- **The cut-vertex rule C1**: a connected bridgeless graph with a cut vertex satisfies
`pm(H) ≤ c* Ψ(H)`. -/
theorem step_cutVertex (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C) (hconn : IsConn A R C)
    (hnb : ¬ HasBridge A R C) (IH : IHBelow ι κ (gsize A R C)) (h : HasCutVertex A R C) :
    IHBound A R C cStar := by
  rcases h with ⟨v, RS, RT, CS, CT, h⟩ | ⟨v, RS, RT, CS, CT, h⟩
  · exact step_cutRow h01 hC4 hconn hnb IH h
  · exact IHBound_transpose.1 (step_cutRow h01.transpose hC4.transpose hconn.transpose
      (fun h' => hnb (hasBridge_transpose.1 h')) (by rw [gsize_transpose]; exact IH.transpose) h)

end CutVertex

/-! ### The residuals for 2-connected graphs -/

/-- **The odd-thread residual for 2-connected graphs**: `C1OddRes2` with `¬ HasCutVertex`. -/
def C1OddRes3 (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → C4FreeOn A R C →
    IsConn A R C → ¬ IsMemberPart A R C → IHBelow ι κ (gsize A R C) →
    (∀ v ∈ vset R C, 2 ≤ vdeg A R C v) → ¬ HasBridge A R C → ¬ HasCutVertex A R C →
    ¬ HasP4 A R C → ¬ HasP4 (fun j i => A i j) C R →
    ∀ (rs : ℕ → ι) (cs : ℕ → κ) (m : ℕ), OddThreadIn A R C rs cs m →
    3 ≤ cdeg A R (cs 0) → 3 ≤ cdeg A R (cs (m + 1)) →
    ((∃ Y ∈ comps A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs),
        IsMemberPart A Y.1 Y.2) ∨
      (∃ Y ∈ comps A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs),
        IsMemberPart A Y.1 Y.2) ∨
      (m = 0 ∧ cdeg A R (cs 0) = 3 ∧ cdeg A R (cs (m + 1)) = 3 ∧
        2 < (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0))
            (rdeg A C) ++
          degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0))
            (rdeg A C)).countP (fun d => 3 < d) ∧
        ((∃ w ∈ (R.erase (rs 0)).filter (fun i => A i (cs (m + 1)) ≠ 0),
            ∃ Y ∈ comps A ((R.erase (rs 0)).erase w) ((C.erase (cs 0)).erase (cs (m + 1))),
              IsMemberPart A Y.1 Y.2) ∨
          (∃ u ∈ (R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0),
            ∃ Y ∈ comps A ((R.erase (rs 0)).erase u) ((C.erase (cs (m + 1))).erase (cs 0)),
              IsMemberPart A Y.1 Y.2)))) →
    IHBound A R C cStar

/-- **The even-thread residual for 2-connected graphs**: `C1EvenRes2` with `¬ HasCutVertex`. -/
def C1EvenRes3 (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → C4FreeOn A R C →
    IsConn A R C → ¬ IsMemberPart A R C → IHBelow ι κ (gsize A R C) →
    (∀ v ∈ vset R C, 2 ≤ vdeg A R C v) → ¬ HasBridge A R C → ¬ HasCutVertex A R C →
    ¬ HasP4 A R C → ¬ HasP4 (fun j i => A i j) C R →
    ∀ (rs : ℕ → ι) (cs : ℕ → κ) (m : ℕ), EvenThreadIn A R C rs cs m →
    3 ≤ cdeg A R (cs 0) → 3 ≤ rdeg A C (rs m) →
    ((∃ Y ∈ comps A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs),
        IsMemberPart A Y.1 Y.2) ∨
      (∃ Y ∈ comps A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs),
        IsMemberPart A Y.1 Y.2) ∨
      (m = 1 ∧ A (rs m) (cs 0) = 0 ∧ cdeg A R (cs 0) = 3 ∧ rdeg A C (rs m) = 3 ∧
        (∀ d ∈ degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0))
            (rdeg A C) ++
          degList ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)) (cdeg A R),
          4 ≤ d) ∧
        ∃ u ∈ (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0),
          ∃ Y ∈ comps A ((R.erase (rs 0)).erase u) ((C.erase (cs m)).erase (cs 0)),
            IsMemberPart A Y.1 Y.2)) →
    IHBound A R C cStar

section Reduce3

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- **C1 reduces the odd residual to 2-connected graphs.** -/
theorem c1OddRes2_of_res3 (h : C1OddRes3 ι κ) : C1OddRes2 ι κ := by
  intro A R C h01 hC4 hconn hnm IH hmin hnb hp hpT rs cs m ht ha hb hres
  by_cases hcv : HasCutVertex A R C
  · exact step_cutVertex h01 hC4 hconn hnb IH hcv
  · exact h A R C h01 hC4 hconn hnm IH hmin hnb hcv hp hpT rs cs m ht ha hb hres

/-- **C1 reduces the even residual to 2-connected graphs.** -/
theorem c1EvenRes2_of_res3 (h : C1EvenRes3 ι κ) : C1EvenRes2 ι κ := by
  intro A R C h01 hC4 hconn hnm IH hmin hnb hp hpT rs cs m ht ha hb hres
  by_cases hcv : HasCutVertex A R C
  · exact step_cutVertex h01 hC4 hconn hnb IH hcv
  · exact h A R C h01 hC4 hconn hnm IH hmin hnb hcv hp hpT rs cs m ht ha hb hres

end Reduce3

/-- **Theorem A from the two residuals for 2-connected graphs.** -/
theorem theoremA_of_res3
    (hO : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1OddRes3 ι κ)
    (hE : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1EvenRes3 ι κ) : TheoremA :=
  theoremA_of_res2' (fun ι κ _ _ => c1OddRes2_of_res3 (hO ι κ))
    (fun ι κ _ _ => c1EvenRes2_of_res3 (hE ι κ))

end ABW
