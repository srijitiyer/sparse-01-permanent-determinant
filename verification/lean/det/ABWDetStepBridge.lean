import ABWDetStepLeaf

/-!
# Milestone 8, third part: bridges (P3) without the bridge-join closure, and C1

**P3 for `|det|`** (`Det.step_bridge`), in a graph `H` with a 4-cycle, of minimum degree `≥ 2`,
with a bridge `st` splitting it into `S ∋ s` and `T ∋ t`:
* never used (`|RS| = |CS|`): `|det H| ≤ |det S| |det T|`.
  - Neither side a member: `θ₀² ≤ c*`.
  - One member side: `r(d_s) θ₀ h(S) ≤ c*` (`memberPartD_bridge_row`): `C₆` by `bridge_C6_le`,
    every other member of `E_det` has `h_det ≤ 1.0591` (`membersDet_hRatioDet_le_K2`).
  - **Two member sides**: a bridge lies on no cycle, so the 4-cycle of `H` lies in one side
    (`c4free_union_of_bridge`), which is then `E16` (`IsMemberPartD.c4free_or_E16`):
    `θ₀² · 0.8899 · hE ≤ 0.786 ≤ c*` (`bridge_E16_le`). **The permanent's bridge-join closure
    (`bjAll`) is not needed.**
* always used (`|RS| = |CS| + 1`): `bridge_always_rule_row` with `b′ ≤ hE^{d-1}`.
* otherwise `|det H| = 0`.

**The reduction** (`connStepD_of_c1_2conn`, `theoremDet_of_c1Step₂`, `brConjecture_of_c1Step₂`):
after R⊆, P1, P3 and C1 (`step_cutVertex`), the remaining step is for balanced, bridgeless graphs
without a cut vertex, of minimum degree `≥ 2`, with a 4-cycle, a vertex of degree 2 and no
containment, that are neither member parts of `E_det` nor former members.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace ABW

/-! ### Member data for bridges -/

/-- `h_det(Gᵀ) = h_det(G)`. -/
theorem hRatioDet_transpose {n : ℕ} (G : Matrix (Fin n) (Fin n) ℕ) :
    hRatioDet Gᵀ = hRatioDet G :=
  hRatioDet_of_isoBy (σ := id) (τ := id) (tr := true)
    ⟨Function.injective_id, Function.injective_id, fun _ _ => rfl⟩

/-- **Every member of `E_det` other than `C₆` has `h_det ≤ 1.0591`.** -/
theorem membersDet_hRatioDet_le_K2 : ∀ n (G : Matrix (Fin n) (Fin n) ℕ),
    G ∈ membersDetOfSize n → n ≠ 3 → hRatioDet G ≤ 1.0591 :=
  membersDet_rec (fun n G hG hn => (hRatioDet_le_hRatio G).trans (members_hRatio_le_K2 n G hG hn))
    (fun _ => E16_hRatioDet_le.trans (by norm_num))

/-- `θ₀² · 0.8899 · hE ≤ c*` (value `0.7855`): a bridge between `E16` and any member. -/
theorem bridge_E16_le : θ₀ * θ₀ * (8899 / 10000 * hE) ≤ cStar := by
  have h := θ₀_le; have h0 := θ₀_pos; have hθ := θ_pos
  rw [cStar]
  have hq : (0 : ℝ) ≤ 8899 / 10000 * hE := by norm_num [hE]
  calc θ₀ * θ₀ * (8899 / 10000 * hE) ≤ 0.8945098943 * 0.8945098943 * (8899 / 10000 * hE) := by
        gcongr
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ, hE]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- Every row of `C₆ = E02` has degree 2, in both orientations. -/
theorem rowDeg_E02 : ∀ k : Fin 3, rowDeg E02 k = 2 := by decide
theorem rowDeg_E02T : ∀ k : Fin 3, rowDeg E02ᵀ k = 2 := by decide

section Bridge

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ}

/-- **The factor of a member side of a bridge** for `E_det`: `r(deg_S s + 1) θ₀ b(S) ≤ c*`. -/
theorem memberPartD_bridge_row {RS : Finset ι} {CS : Finset κ} (h01 : ZeroOneOn A RS CS)
    (hm : IsMemberPartD A RS CS) {s : ι} (hs : s ∈ RS) :
    r (rdeg A CS s + 1) * θ₀ * bCompD A RS CS ≤ cStar := by
  obtain ⟨n, eR, eC, G, hG, hX⟩ := hm.exists_eq
  have hb : bCompD A RS CS = hRatioDet G := by
    rw [bCompD_of_member hm, detAbsSub_div_Psi A eR eC h01]
    rcases hX with hX | hX
    · have hF : (Matrix.of fun k l => A (eR k) (eC l)) = G := by ext k l; exact hX k l
      rw [hF]
    · have hF : (Matrix.of fun k l => A (eR k) (eC l)) = Gᵀ := by ext k l; exact hX k l
      rw [hF, hRatioDet_transpose]
  rw [hb]
  have hθ₀ := θ₀_pos
  have hh0 : 0 ≤ hRatioDet G := by
    have := Ψ_pos G; unfold hRatioDet; positivity
  by_cases hn : n = 3
  · subst hn
    have hG' : G = E02 := by simpa [membersDetOfSize] using hG
    subst hG'
    have hd : rdeg A CS s = 2 := by
      have := PairJoin.rowDeg_of_enum A eR eC h01 (eR.symm ⟨s, hs⟩)
      rw [Equiv.apply_symm_apply] at this
      rw [← this]
      rcases hX with hX | hX
      · have hF : (Matrix.of fun k l => A (eR k) (eC l)) = E02 := by ext k l; exact hX k l
        rw [hF]; exact rowDeg_E02 _
      · have hF : (Matrix.of fun k l => A (eR k) (eC l)) = E02ᵀ := by ext k l; exact hX k l
        rw [hF]; exact rowDeg_E02T _
    rw [hd, r_of_le (by norm_num)]
    calc θ * θ₀ * hRatioDet E02 ≤ θ * θ₀ * hRatio E02 :=
          mul_le_mul_of_nonneg_left (hRatioDet_le_hRatio E02) (by have := θ_pos; positivity)
      _ ≤ 0.99212 * cStar := bridge_C6_le
      _ ≤ cStar := mul_le_of_le_one_left cStar_pos.le (by norm_num)
  · have h1 := membersDet_hRatioDet_le_K2 n G hG hn
    calc r (rdeg A CS s + 1) * θ₀ * hRatioDet G ≤ θ₀ * θ₀ * 1.0591 := by
          gcongr; exact r_le_θ₀ _
      _ ≤ cStar := θ₀_sq_K2_le

/-- The column form of `memberPartD_bridge_row`. -/
theorem memberPartD_bridge_col {RT : Finset ι} {CT : Finset κ} (h01 : ZeroOneOn A RT CT)
    (hm : IsMemberPartD A RT CT) {t : κ} (ht : t ∈ CT) :
    r (cdeg A RT t + 1) * θ₀ * bCompD A RT CT ≤ cStar := by
  have := memberPartD_bridge_row (A := fun j i => A i j) h01.transpose hm.transpose ht
  rwa [bCompD_transpose] at this

/-- **A bridge lies on no 4-cycle**: if both sides are `C₄`-free, so is the graph. -/
theorem c4free_union_of_bridge {RS RT : Finset ι} {CS CT : Finset κ} {s : ι} {t : κ}
    (hS : C4FreeOn A RS CS) (hT : C4FreeOn A RT CT)
    (h1 : ∀ i ∈ RS, ∀ j ∈ CT, (i, j) ≠ (s, t) → A i j = 0)
    (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0) : C4FreeOn A (RS ∪ RT) (CS ∪ CT) := by
  intro i₁ hi₁ i₂ hi₂ hi j₁ hj₁ j₂ hj₂ hj
  by_contra hne
  push_neg at hne
  obtain ⟨a11, a12, a21, a22⟩ := hne
  have e1 : ∀ i ∈ RS, ∀ j ∈ CT, A i j ≠ 0 → i = s ∧ j = t := by
    intro i hi j hj ha
    by_contra h
    exact ha (h1 i hi j hj fun e => h (Prod.mk.inj e))
  have e2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j ≠ 0 → False := fun i hi j hj ha => ha (h2 i hi j hj)
  rcases mem_union.mp hi₁ with r1 | r1 <;> rcases mem_union.mp hi₂ with r2 | r2 <;>
    rcases mem_union.mp hj₁ with c1 | c1 <;> rcases mem_union.mp hj₂ with c2 | c2
  all_goals first
    | exact (by rcases hS i₁ r1 i₂ r2 hi j₁ c1 j₂ c2 hj with e | e | e | e <;> contradiction)
    | exact (by rcases hT i₁ r1 i₂ r2 hi j₁ c1 j₂ c2 hj with e | e | e | e <;> contradiction)
    | exact e2 _ r1 _ c1 a11
    | exact e2 _ r1 _ c2 a12
    | exact e2 _ r2 _ c1 a21
    | exact e2 _ r2 _ c2 a22
    | exact hi ((e1 _ r1 _ c1 a11).1.trans (e1 _ r2 _ c1 a21).1.symm)
    | exact hi ((e1 _ r1 _ c2 a12).1.trans (e1 _ r2 _ c2 a22).1.symm)
    | exact hj ((e1 _ r1 _ c1 a11).2.trans (e1 _ r1 _ c2 a12).2.symm)
    | exact hj ((e1 _ r2 _ c1 a21).2.trans (e1 _ r2 _ c2 a22).2.symm)

end Bridge

namespace Det

/-! ### Rule P3 for `|det|` in a graph with a 4-cycle -/

section Step

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- **Rule P3 for `|det|` in the induction**, in a graph with a 4-cycle: a connected non-member of
minimum degree `≥ 2` with a bridge has `|det H| ≤ c* Ψ(H)`. -/
theorem step_bridge (h01 : ZeroOneOn A R C) (hC4 : ¬ C4FreeOn A R C) (hconn : IsConn A R C)
    (IH : IHBelowD ι κ (gsize A R C)) (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v)
    {RS RT : Finset ι} {CS CT : Finset κ} {s : ι} {t : κ}
    (hb : BridgeCut A R C RS RT CS CT s t) : IHBoundD A R C cStar := by
  have hSc := hb.isConn_S hconn
  have hTc := hb.isConn_T hconn
  obtain ⟨hR, hC, hRU, hCU, hs, ht, hst, h1, h2⟩ := hb
  subst hRU hCU
  have hst1 : A s t = 1 := by
    have := h01 s (mem_union_left _ hs) t (mem_union_right _ ht); omega
  have hds : rdeg A (CS ∪ CT) s = rdeg A CS s + 1 :=
    rdeg_bridge_s A hC ht hst fun j hj hne => h1 s hs j hj fun e => hne (Prod.mk.inj e).2
  have hdt : cdeg A (RS ∪ RT) t = cdeg A RT t + 1 :=
    cdeg_bridge_t A hR hs hst fun i hi hne => h1 i hi t ht fun e => hne (Prod.mk.inj e).1
  have hsT : s ∉ RT := disjoint_left.mp hR hs
  have htS : t ∉ CS := disjoint_right.mp hC ht
  have hr2 : ∀ i ∈ RS ∪ RT, 2 ≤ rdeg A (CS ∪ CT) i := fun i hi =>
    hmin (.inl i) (inl_mem_disjSum.mpr hi)
  have hc2 : ∀ j ∈ CS ∪ CT, 2 ≤ cdeg A (RS ∪ RT) j := fun j hj =>
    hmin (.inr j) (inr_mem_disjSum.mpr hj)
  have hS01 : ZeroOneOn A RS CS := h01.mono subset_union_left subset_union_left
  have hT01 : ZeroOneOn A RT CT := h01.mono subset_union_right subset_union_right
  -- an unbalanced bridge cut gives `|det H| = 0`
  have hzero : (RS.card ≠ CS.card ∧ RS.card ≠ CS.card + 1) → IHBoundD A (RS ∪ RT) (CS ∪ CT) cStar :=
    by
    intro ⟨hne1, hne2⟩
    have h := detAbsSub_bridge A hR hC hs ht h1 h2
    rw [detAbsSub_of_card_ne A (R := RS) (C := CS) hne1, detAbsSub_of_card_ne A (R := RS.erase s)
      (C := CS) (by rw [card_erase_of_mem hs]; omega)] at h
    simp only [zero_mul, mul_zero, add_zero, nonpos_iff_eq_zero] at h
    unfold IHBoundD
    rw [h, Nat.cast_zero]
    exact mul_nonneg cStar_pos.le (Psi_pos _ _ _).le
  rcases lt_trichotomy RS.card CS.card with hlt | heq | hgt
  · exact hzero ⟨by omega, by omega⟩
  · -- never used
    have hgS : gsize A RS CS < gsize A (RS ∪ RT) (CS ∪ CT) :=
      gsize_lt subset_union_left subset_union_left (Or.inr fun e => htS (e ▸ mem_union_right _ ht))
    have hgT : gsize A RT CT < gsize A (RS ∪ RT) (CS ∪ CT) :=
      gsize_lt subset_union_right subset_union_right (Or.inl fun e => hsT (e ▸ mem_union_left _ hs))
    have hIS := IH A RS CS hgS hS01
    have hIT := IH A RT CT hgT hT01
    rw [bPrimeD_of_isConn hSc] at hIS
    rw [bPrimeD_of_isConn hTc] at hIT
    have hθ₀ := θ₀_pos
    have hrs := r_pos (rdeg A (CS ∪ CT) s)
    have hrt := r_pos (cdeg A (RS ∪ RT) t)
    by_cases hmS : IsMemberPartD A RS CS
    · by_cases hmT : IsMemberPartD A RT CT
      · -- two member sides: the 4-cycle lies in one of them, which is `E16`
        refine bridge_never_rule A hR hC hs ht hst1 h1 h2 heq bCompD_nonneg hIS hIT ?_
        have hbS := bCompD_le_hE hS01
        have hbT := bCompD_le_hE hT01
        have hE0 : (0 : ℝ) ≤ hE := by norm_num [hE]
        have key : bCompD A RS CS * bCompD A RT CT ≤ 8899 / 10000 * hE := by
          rcases hmS.c4free_or_E16 hS01 with hcS | hbS'
          · rcases hmT.c4free_or_E16 hT01 with hcT | hbT'
            · exact absurd (c4free_union_of_bridge hcS hcT h1 h2) hC4
            · calc bCompD A RS CS * bCompD A RT CT ≤ hE * (8899 / 10000) :=
                    mul_le_mul hbS hbT' bCompD_nonneg hE0
                _ = 8899 / 10000 * hE := by ring
          · exact mul_le_mul hbS' hbT bCompD_nonneg (by norm_num)
        calc r (rdeg A (CS ∪ CT) s) * r (cdeg A (RS ∪ RT) t) * (bCompD A RS CS * bCompD A RT CT)
            ≤ θ₀ * θ₀ * (8899 / 10000 * hE) :=
              mul_le_mul (mul_le_mul (r_le_θ₀ _) (r_le_θ₀ _) hrt.le hθ₀.le) key
                (mul_nonneg bCompD_nonneg bCompD_nonneg) (by positivity)
          _ ≤ cStar := bridge_E16_le
      · -- `S` is a member
        refine bridge_never_rule A hR hC hs ht hst1 h1 h2 heq bCompD_nonneg hIS hIT ?_
        have hkey := memberPartD_bridge_row hS01 hmS hs
        rw [bCompD_of_not_member hmT, hds]
        have hbT := classBound_le_one (A := A) (R := RT) (C := CT)
        have hbS := bCompD_nonneg (A := A) (R := RS) (C := CS)
        calc r (rdeg A CS s + 1) * r (cdeg A (RS ∪ RT) t) * (bCompD A RS CS * classBound A RT CT)
            ≤ r (rdeg A CS s + 1) * θ₀ * (bCompD A RS CS * 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (r_le_θ₀ _) (r_pos _).le)
                (mul_le_mul_of_nonneg_left hbT hbS)
                (mul_nonneg hbS classBound_pos.le) (mul_nonneg (r_pos _).le hθ₀.le)
          _ = r (rdeg A CS s + 1) * θ₀ * bCompD A RS CS := by ring
          _ ≤ cStar := hkey
    · by_cases hmT : IsMemberPartD A RT CT
      · -- `T` is a member
        refine bridge_never_rule A hR hC hs ht hst1 h1 h2 heq bCompD_nonneg hIS hIT ?_
        have hkey := memberPartD_bridge_col hT01 hmT ht
        rw [bCompD_of_not_member hmS, hdt]
        have hbS := classBound_le_one (A := A) (R := RS) (C := CS)
        have hbT := bCompD_nonneg (A := A) (R := RT) (C := CT)
        calc r (rdeg A (CS ∪ CT) s) * r (cdeg A RT t + 1) * (classBound A RS CS * bCompD A RT CT)
            ≤ θ₀ * r (cdeg A RT t + 1) * (1 * bCompD A RT CT) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (r_le_θ₀ _) (r_pos _).le)
                (mul_le_mul_of_nonneg_right hbS hbT)
                (mul_nonneg classBound_pos.le hbT) (mul_nonneg hθ₀.le (r_pos _).le)
          _ = r (cdeg A RT t + 1) * θ₀ * bCompD A RT CT := by ring
          _ ≤ cStar := hkey
      · -- neither side is a member
        refine bridge_never_rule A hR hC hs ht hst1 h1 h2 heq bCompD_nonneg hIS hIT ?_
        rw [bCompD_of_not_member hmS, bCompD_of_not_member hmT]
        have hbS := classBound_le_one (A := A) (R := RS) (C := CS)
        have hbT := classBound_le_one (A := A) (R := RT) (C := CT)
        have hbS0 := (classBound_pos (A := A) (R := RS) (C := CS)).le
        have hbT0 := (classBound_pos (A := A) (R := RT) (C := CT)).le
        calc r (rdeg A (CS ∪ CT) s) * r (cdeg A (RS ∪ RT) t) *
              (classBound A RS CS * classBound A RT CT)
            ≤ θ₀ * θ₀ * (1 * 1) := by
              gcongr
              · exact r_le_θ₀ _
              · exact r_le_θ₀ _
          _ = θ₀ * θ₀ := by ring
          _ ≤ cStar := θ₀_sq_le_cStar
  · rcases Nat.lt_or_ge RS.card (CS.card + 2) with hgt1 | hgt2
    · -- always used
      have hunb : RS.card = CS.card + 1 := by omega
      have hXS : RS.erase s ⊆ RS ∪ RT := (erase_subset _ _).trans subset_union_left
      have hXT : CT.erase t ⊆ CS ∪ CT := (erase_subset _ _).trans subset_union_right
      have hgS : gsize A (RS.erase s) CS < gsize A (RS ∪ RT) (CS ∪ CT) :=
        gsize_lt hXS subset_union_left (Or.inr fun e => htS (e ▸ mem_union_right _ ht))
      have hgT : gsize A RT (CT.erase t) < gsize A (RS ∪ RT) (CS ∪ CT) :=
        gsize_lt subset_union_right hXT (Or.inl fun e => hsT (e ▸ mem_union_left _ hs))
      have hIS := IH A (RS.erase s) CS hgS (h01.mono hXS subset_union_left)
      have hIT := IH A RT (CT.erase t) hgT (h01.mono subset_union_right hXT)
      have hcS := card_comps_erase_row hSc hs
      have hcT := card_comps_erase_col hTc ht
      have hBS := (bPrimeD_le_pow (h01.mono hXS subset_union_left)).trans
        (pow_le_pow_right₀ Cut.one_le_hE hcS)
      have hBT := (bPrimeD_le_pow (h01.mono subset_union_right hXT)).trans
        (pow_le_pow_right₀ Cut.one_le_hE hcT)
      refine (bridge_always_rule_row A hR hC hs ht hst1 h1 h2 hunb (hr2 s (mem_union_left _ hs))
        (hc2 t (mem_union_right _ ht)) bPrimeD_nonneg bPrimeD_nonneg ?_ ?_ hIS hIT).mono
        (mul_le_of_le_one_left cStar_pos.le (by norm_num))
      · rw [hds, Nat.add_sub_cancel]; exact hBS
      · rw [hdt, Nat.add_sub_cancel]; exact hBT
    · exact hzero ⟨by omega, by omega⟩

end Step

end Det

/-! ### The reduction to 2-connected graphs -/

section Reduce

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

/-- **The remaining step after R⊆, P1, P3, C1 and the 𝒞₂ step.** `ConnStepD` holds if the step
holds for every balanced connected graph without bridges and cut vertices, of minimum degree
`≥ 2`, with a 4-cycle, a vertex of degree `≤ 2` and no containment, that is neither a member part
of `E_det` nor a former member; the bound to prove is `c*`. -/
theorem connStepD_of_c1_2conn
    (h : ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → ¬ C4FreeOn A R C →
      IsConn A R C → ¬ IsMemberPartD A R C → ¬ IsFormerMemberPart A R C → HasLow A R C →
        NoContain A R C → R.card = C.card → (∀ v ∈ vset R C, 2 ≤ vdeg A R C v) →
          ¬ HasBridge A R C → ¬ HasCutVertex A R C → IHBelowD ι κ (gsize A R C) →
            IHBoundD A R C cStar) :
    ConnStepD ι κ :=
  connStepD_of_c1_min2 fun A R C h01 hC4 hconn hnm hf hlow hnc hbal hmin IH => by
    by_cases hbr : HasBridge A R C
    · obtain ⟨RS, RT, CS, CT, s, t, hb⟩ := hbr
      exact Det.step_bridge h01 hC4 hconn IH hmin hb
    by_cases hcv : HasCutVertex A R C
    · exact Det.step_cutVertex h01 hconn hbr IH hcv
    exact h A R C h01 hC4 hconn hnm hf hlow hnc hbal hmin hbr hcv IH

end Reduce

/-- **The determinant theorem from the 2-connected 𝒞₁ step** (`connStepD_of_c1_2conn`). -/
theorem theoremDet_of_c1Step₂
    (h : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ] (A : ι → κ → ℕ) (R : Finset ι)
      (C : Finset κ), ZeroOneOn A R C → ¬ C4FreeOn A R C → IsConn A R C →
        ¬ IsMemberPartD A R C → ¬ IsFormerMemberPart A R C → HasLow A R C →
          NoContain A R C → R.card = C.card → (∀ v ∈ vset R C, 2 ≤ vdeg A R C v) →
            ¬ HasBridge A R C → ¬ HasCutVertex A R C → IHBelowD ι κ (gsize A R C) →
              IHBoundD A R C cStar) :
    TheoremDet :=
  theoremDet_of_connStepD fun ι κ _ _ => connStepD_of_c1_2conn (h ι κ)

/-- **The Bruhn–Rautenbach conjecture from the 2-connected 𝒞₁ step** (same hypothesis). -/
theorem brConjecture_of_c1Step₂
    (h : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ] (A : ι → κ → ℕ) (R : Finset ι)
      (C : Finset κ), ZeroOneOn A R C → ¬ C4FreeOn A R C → IsConn A R C →
        ¬ IsMemberPartD A R C → ¬ IsFormerMemberPart A R C → HasLow A R C →
          NoContain A R C → R.card = C.card → (∀ v ∈ vset R C, 2 ≤ vdeg A R C v) →
            ¬ HasBridge A R C → ¬ HasCutVertex A R C → IHBelowD ι κ (gsize A R C) →
              IHBoundD A R C cStar) :
    BRConjecture :=
  brConjecture_of_theoremDet (theoremDet_of_c1Step₂ h)

end ABW
