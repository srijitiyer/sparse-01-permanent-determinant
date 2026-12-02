import ABWClosure18

/-!
# Milestone 7: bridges (P3) in the induction

A **bridge cut** (`BridgeCut`) of `H = (R, C)` is a partition into `S = (RS, CS)` and
`T = (RT, CT)` whose only edge between the parts is `s t` (`s ∈ RS` a row, `t ∈ CT` a column).
Every bridge of `H` gives one (the sides are the two components of `H - st`), and `HasBridge` is
invariant under transposition (`hasBridge_transpose`).

* Both sides of a bridge cut of a connected graph are connected (`BridgeCut.isConn_S`,
  `isConn_T`: a path from a vertex of `S` to `t` leaves `S` through the bridge).
* Deleting a vertex `s` of a connected graph leaves at most `deg s` components
  (`card_comps_erase_row`, `card_comps_erase_col`).
* **P3** (`step_bridge`): a connected non-member of minimum degree `≥ 2` with a bridge has
  `pm(H) ≤ c* Ψ(H)`.
  - Never used (`|RS| = |CS|`): `pm(H) = pm(S) pm(T)`. Neither side a member: factor
    `≤ θ₀² ≤ c*`. One member side: `r(d_s) θ₀ h(S) ≤ c*` (`memberPart_bridge_row`; `C₆` by
    `bridge_C6_le`, every other member has `h ≤ 1.0591`, `members_hRatio_le_K2`). Two member
    sides: the bridge-join closure (`BridgeJoin.bridge_join_member`).
  - Always used (`|RS| = |CS| + 1`): `S - s` and `T - t` have at most `d_s - 1`, `d_t - 1`
    components, each with bound `≤ hE`, so `bridge_always_rule_row` gives `≤ 0.91231 c*`.
  - Otherwise `pm(H) = 0`.
* A loop at a vertex of degree 3 hangs on a bridge (`LoopIn.hasBridge`).
* **`c1RestStep_of_noBridge`**: `C1RestStep` follows from `C1NoBridgeStep`, the same step for
  bridgeless graphs with a thread with distinct ends. `theoremA_of_noBridge`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

section Bridge

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- A **bridge cut** of `H = (R, C)`: a partition into `S = (RS, CS)` and `T = (RT, CT)` whose only
edge between the parts is `s t`, from the row `s ∈ RS` to the column `t ∈ CT`. -/
structure BridgeCut (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (RS RT : Finset ι)
    (CS CT : Finset κ) (s : ι) (t : κ) : Prop where
  hR : Disjoint RS RT
  hC : Disjoint CS CT
  hRU : RS ∪ RT = R
  hCU : CS ∪ CT = C
  hs : s ∈ RS
  ht : t ∈ CT
  hst : A s t ≠ 0
  h1 : ∀ i ∈ RS, ∀ j ∈ CT, (i, j) ≠ (s, t) → A i j = 0
  h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0

/-- `H` has a bridge. -/
def HasBridge (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : Prop :=
  ∃ (RS RT : Finset ι) (CS CT : Finset κ) (s : ι) (t : κ), BridgeCut A R C RS RT CS CT s t

variable {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}

/-- A bridge cut of the transpose (the sides exchange roles). -/
theorem BridgeCut.transpose {RS RT : Finset ι} {CS CT : Finset κ} {s : ι} {t : κ}
    (h : BridgeCut A R C RS RT CS CT s t) :
    BridgeCut (fun j i => A i j) C R CT CS RT RS t s where
  hR := h.hC.symm
  hC := h.hR.symm
  hRU := by rw [union_comm]; exact h.hCU
  hCU := by rw [union_comm]; exact h.hRU
  hs := h.ht
  ht := h.hs
  hst := h.hst
  h1 := fun j hj i hi hne => h.h1 i hi j hj fun e => hne (by
    rw [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩)
  h2 := fun j hj i hi => h.h2 i hi j hj

theorem hasBridge_transpose : HasBridge (fun j i => A i j) C R ↔ HasBridge A R C := by
  constructor
  · rintro ⟨RS, RT, CS, CT, s, t, h⟩
    exact ⟨CT, CS, RT, RS, t, s, h.transpose⟩
  · rintro ⟨RS, RT, CS, CT, s, t, h⟩
    exact ⟨CT, CS, RT, RS, t, s, h.transpose⟩

/-- Every vertex of `S` reaches `s` inside `S`. -/
theorem BridgeCut.reach_s {RS RT : Finset ι} {CS CT : Finset κ} {s : ι} {t : κ}
    (h : BridgeCut A R C RS RT CS CT s t) (hconn : IsConn A R C) {u : ι ⊕ κ}
    (hu : u ∈ vset RS CS) : GReach A RS CS u (.inl s) := by
  have huH : u ∈ vset R C := by
    rw [← h.hRU, ← h.hCU]; exact disjSum_mono subset_union_left subset_union_left hu
  have htH : (.inr t : ι ⊕ κ) ∈ vset R C := inr_mem_disjSum.mpr (h.hCU ▸ mem_union_right _ h.ht)
  rcases reach_exit hu (hconn.2 u huH _ htH) with ⟨htS, _⟩ | ⟨x, hx, hux, y, hy, hxy⟩
  · exact absurd (inr_mem_disjSum.mp htS) (disjoint_right.mp h.hC h.ht)
  · -- the edge `x y` leaves `S`, so it is the bridge
    suffices hxs : x = .inl s by rw [← hxs]; exact hux
    have hyH := hxy.mem.2
    cases x with
    | inl i =>
      cases y with
      | inl _ => exact (hxy : False).elim
      | inr j =>
        have hi : i ∈ RS := inl_mem_disjSum.mp hx
        have hjC : j ∈ C := inr_mem_disjSum.mp hyH
        have hjT : j ∈ CT := by
          rw [← h.hCU] at hjC
          rcases mem_union.mp hjC with hj | hj
          · exact absurd (inr_mem_disjSum.mpr hj) hy
          · exact hj
        by_contra hne
        exact hxy.2.2 (h.h1 i hi j hjT fun e => hne (by rw [(Prod.mk.inj e).1]))
    | inr j =>
      cases y with
      | inr _ => exact (hxy : False).elim
      | inl i =>
        exfalso
        have hj : j ∈ CS := inr_mem_disjSum.mp hx
        have hiR : i ∈ R := inl_mem_disjSum.mp hyH
        have hiT : i ∈ RT := by
          rw [← h.hRU] at hiR
          rcases mem_union.mp hiR with hi | hi
          · exact absurd (inl_mem_disjSum.mpr hi) hy
          · exact hi
        exact hxy.2.2 (h.h2 i hiT j hj)

/-- **The side `S` of a bridge cut is connected.** -/
theorem BridgeCut.isConn_S {RS RT : Finset ι} {CS CT : Finset κ} {s : ι} {t : κ}
    (h : BridgeCut A R C RS RT CS CT s t) (hconn : IsConn A R C) : IsConn A RS CS :=
  ⟨⟨.inl s, inl_mem_disjSum.mpr h.hs⟩, fun _ hu _ hw =>
    (h.reach_s hconn hu).trans (h.reach_s hconn hw).symm⟩

/-- **The side `T` of a bridge cut is connected.** -/
theorem BridgeCut.isConn_T {RS RT : Finset ι} {CS CT : Finset κ} {s : ι} {t : κ}
    (h : BridgeCut A R C RS RT CS CT s t) (hconn : IsConn A R C) : IsConn A RT CT :=
  (h.transpose.isConn_S hconn.transpose).transpose

/-- **Deleting a row of a connected graph** leaves at most `deg s` components. -/
theorem card_comps_erase_row (hconn : IsConn A R C) {s : ι} (hs : s ∈ R) :
    (comps A (R.erase s) C).card ≤ rdeg A C s := by
  refine (card_comps_le_bdry hconn (erase_subset _ _) subset_rfl (w := .inl s)
    (inl_mem_disjSum.mpr hs) (by simp)).trans ?_
  unfold rdeg
  rw [← card_map (Function.Embedding.inr : κ ↪ ι ⊕ κ)]
  refine card_le_card fun u hu => ?_
  obtain ⟨huX, t, ht, hadj⟩ := mem_bdry.mp hu
  cases u with
  | inl i =>
    cases t with
    | inl _ => exact (hadj : False).elim
    | inr j => exact absurd (inr_mem_disjSum.mpr hadj.2.1) ht
  | inr j =>
    cases t with
    | inr _ => exact (hadj : False).elim
    | inl i =>
      have hi : i = s := by
        by_contra hne
        exact ht (inl_mem_disjSum.mpr (mem_erase.mpr ⟨hne, hadj.1⟩))
      subst hi
      exact mem_map_of_mem _ (mem_filter.mpr ⟨inr_mem_disjSum.mp huX, hadj.2.2⟩)

/-- **Deleting a column of a connected graph** leaves at most `deg t` components. -/
theorem card_comps_erase_col (hconn : IsConn A R C) {t : κ} (ht : t ∈ C) :
    (comps A R (C.erase t)).card ≤ cdeg A R t := by
  have := card_comps_erase_row (A := fun j i => A i j) hconn.transpose ht
  rwa [comps_transpose, card_image_of_injective _ Prod.swap_injective] at this

/-! ### The factor of a member side -/

/-- `θ₀² · 1.0591 ≤ c*` (value `0.8474 / 0.8752`). -/
theorem θ₀_sq_K2_le : θ₀ * θ₀ * 1.0591 ≤ cStar := by
  have h := θ₀_le; have h0 := θ₀_pos; have hθ := θ_pos
  rw [cStar]
  calc θ₀ * θ₀ * 1.0591 ≤ 0.8945098943 * 0.8945098943 * 1.0591 := by gcongr
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

theorem θ₀_sq_le_cStar : θ₀ * θ₀ ≤ cStar :=
  le_trans (le_mul_of_one_le_right (by have := θ₀_pos; positivity) (by norm_num)) θ₀_sq_K2_le

/-- From the facts of a member, `h ≤ 1.0591`. -/
theorem hRatio_le_K2_of_facts {n e p Dp Dm : ℕ} {G : Matrix (Fin n) (Fin n) ℕ}
    (hf : ExcFacts G e p Dp Dm) (hu : HUpper n p Dp Dm 10591 10000) : hRatio G ≤ 1.0591 := by
  have := (hRatio_le_iff_hUpper G 10591 10000 (by norm_num)).2
    (by rw [hf.perm, hf.dplus, hf.dminus]; exact hu)
  convert this using 1; norm_num

/-- **Every member other than `C₆` has `h ≤ 1.0591`** (the largest is `h(K₂) = 1.05900`). -/
theorem members_hRatio_le_K2 (n : ℕ) (G : Matrix (Fin n) (Fin n) ℕ) (hG : G ∈ membersOfSize n)
    (hn : n ≠ 3) : hRatio G ≤ 1.0591 := by
  rcases Nat.lt_or_ge n 9 with hn' | hn'
  · interval_cases n
    · simp [membersOfSize] at hG
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      exact hRatio_le_K2_of_facts E01_facts (by decide +kernel)
    · simp [membersOfSize] at hG
    · exact absurd rfl hn
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      · exact hRatio_le_K2_of_facts E03_facts (by decide +kernel)
      · exact hRatio_le_K2_of_facts E04_facts (by decide +kernel)
      · exact hRatio_le_K2_of_facts E05_facts (by decide +kernel)
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      · exact hRatio_le_K2_of_facts E06_facts (by decide +kernel)
      · exact hRatio_le_K2_of_facts E07_facts (by decide +kernel)
      · exact hRatio_le_K2_of_facts E08_facts (by decide +kernel)
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      · exact hRatio_le_K2_of_facts E09_facts (by decide +kernel)
      · exact hRatio_le_K2_of_facts E10_facts (by decide +kernel)
      · exact hRatio_le_K2_of_facts E11_facts (by decide +kernel)
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      · exact hRatio_le_K2_of_facts E12_facts (by decide +kernel)
      · exact hRatio_le_K2_of_facts E13_facts (by decide +kernel)
      · exact hRatio_le_K2_of_facts E14_facts (by decide +kernel)
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      exact hRatio_le_K2_of_facts E15_facts (by decide +kernel)
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    simp [membersOfSize] at hG

theorem hRatio_nonneg {n : ℕ} (G : Matrix (Fin n) (Fin n) ℕ) : 0 ≤ hRatio G := by
  have := μ_pos; have := θ_pos; have := θ₀_pos
  unfold hRatio Ψ; positivity

theorem rowDeg_orient_E02 (t : Bool) (k : Fin 3) : rowDeg (BridgeJoin.orient E02 t) k = 2 := by
  revert k; cases t <;> decide

/-- **The factor of a member side of a bridge**: `r(deg_S s + 1) θ₀ h(S) ≤ c*`. For `S = C₆` the
end `s` has degree 3 (`bridge_C6_le`); every other member has `h ≤ 1.0591`. -/
theorem memberPart_bridge_row {RS : Finset ι} {CS : Finset κ} (h01 : ZeroOneOn A RS CS)
    (hm : IsMemberPart A RS CS) {s : ι} (hs : s ∈ RS) :
    r (rdeg A CS s + 1) * θ₀ * bComp A RS CS ≤ cStar := by
  obtain ⟨n, eR, eC, G, hG, t, hX⟩ := BridgeJoin.IsMemberPart.exists_orient hm
  have hFX : (Matrix.of fun k l => A (eR k) (eC l)) = BridgeJoin.orient G t := by
    ext k l; exact hX k l
  have hb : bComp A RS CS = hRatio G := by
    rw [bComp_of_member hm, bComp_member_eq eR eC h01, hFX]
    cases t
    · rfl
    · exact hRatio_transpose G
  rw [hb]
  have hθ₀ := θ₀_pos
  have hh0 := hRatio_nonneg G
  by_cases hn : n = 3
  · subst hn
    have hG' : G = E02 := by simpa [membersOfSize] using hG
    subst hG'
    have hd : rdeg A CS s = 2 := by
      have := PairJoin.rowDeg_of_enum A eR eC h01 (eR.symm ⟨s, hs⟩)
      rw [Equiv.apply_symm_apply] at this
      rw [← this, hFX, rowDeg_orient_E02]
    rw [hd, r_of_le (by norm_num)]
    exact bridge_C6_le.trans (mul_le_of_le_one_left cStar_pos.le (by norm_num))
  · have h1 := members_hRatio_le_K2 n G hG hn
    calc r (rdeg A CS s + 1) * θ₀ * hRatio G ≤ θ₀ * θ₀ * 1.0591 := by
          gcongr; exact r_le_θ₀ _
      _ ≤ cStar := θ₀_sq_K2_le

/-- The column form of `memberPart_bridge_row`. -/
theorem memberPart_bridge_col {RT : Finset ι} {CT : Finset κ} (h01 : ZeroOneOn A RT CT)
    (hm : IsMemberPart A RT CT) {t : κ} (ht : t ∈ CT) :
    r (cdeg A RT t + 1) * θ₀ * bComp A RT CT ≤ cStar := by
  have := memberPart_bridge_row (A := fun j i => A i j) h01.transpose hm.transpose ht
  rwa [bComp_transpose] at this

/-! ### Rule P3 -/

/-- **Rule P3 in the induction.** A connected non-member `H` of minimum degree `≥ 2` with a bridge
satisfies `pm(H) ≤ c* Ψ(H)`. -/
theorem step_bridge (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C) (hconn : IsConn A R C)
    (hnm : ¬ IsMemberPart A R C) (IH : IHBelow ι κ (gsize A R C))
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) {RS RT : Finset ι} {CS CT : Finset κ} {s : ι}
    {t : κ} (hb : BridgeCut A R C RS RT CS CT s t) : IHBound A R C cStar := by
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
  rcases lt_trichotomy RS.card CS.card with hlt | heq | hgt
  · -- unbalanced: `pm(H) = 0`
    unfold IHBound
    rw [permSub_bridge A hR hC hs ht h1 h2, permSub_eq_zero_of_card_ne A (R := RS) (C := CS)
      (by omega), permSub_eq_zero_of_card_ne A (R := RS.erase s) (C := CS)
      (by rw [card_erase_of_mem hs]; omega)]
    simp only [zero_mul, mul_zero, add_zero, Nat.cast_zero]
    exact mul_nonneg cStar_pos.le (Psi_pos _ _ _).le
  · -- never used
    have hgS : gsize A RS CS < gsize A (RS ∪ RT) (CS ∪ CT) :=
      gsize_lt subset_union_left subset_union_left (Or.inr fun e => htS (e ▸ mem_union_right _ ht))
    have hgT : gsize A RT CT < gsize A (RS ∪ RT) (CS ∪ CT) :=
      gsize_lt subset_union_right subset_union_right (Or.inl fun e => hsT (e ▸ mem_union_left _ hs))
    have hIS := IH A RS CS hgS hS01 (hC4.mono subset_union_left subset_union_left)
    have hIT := IH A RT CT hgT hT01 (hC4.mono subset_union_right subset_union_right)
    rw [bPrime_of_isConn hSc] at hIS
    rw [bPrime_of_isConn hTc] at hIT
    have hrs := r_pos (rdeg A (CS ∪ CT) s)
    have hrt := r_pos (cdeg A (RS ∪ RT) t)
    have hθ₀ := θ₀_pos
    by_cases hmS : IsMemberPart A RS CS
    · by_cases hmT : IsMemberPart A RT CT
      · -- two member sides: the bridge-join closure
        rcases BridgeJoin.bridge_join_member h01 hR hC hs ht hst h1 h2 hmS hmT hr2 hc2 with h | h
        · exact h
        · exact absurd h hnm
      · -- `S` is a member
        refine bridge_never_rule A hR hC hs ht hst1 h1 h2 heq bComp_nonneg hIS hIT ?_
        have hkey := memberPart_bridge_row hS01 hmS hs
        rw [bComp_of_not_member hmT, hds]
        have hbT := classBound_le_one (A := A) (R := RT) (C := CT)
        have hbS := bComp_nonneg (A := A) (R := RS) (C := CS)
        calc r (rdeg A CS s + 1) * r (cdeg A (RS ∪ RT) t) * (bComp A RS CS * classBound A RT CT)
            ≤ r (rdeg A CS s + 1) * θ₀ * (bComp A RS CS * 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (r_le_θ₀ _) (r_pos _).le)
                (mul_le_mul_of_nonneg_left hbT hbS)
                (mul_nonneg hbS classBound_pos.le) (mul_nonneg (r_pos _).le hθ₀.le)
          _ = r (rdeg A CS s + 1) * θ₀ * bComp A RS CS := by ring
          _ ≤ cStar := hkey
    · by_cases hmT : IsMemberPart A RT CT
      · -- `T` is a member
        refine bridge_never_rule A hR hC hs ht hst1 h1 h2 heq bComp_nonneg hIS hIT ?_
        have hkey := memberPart_bridge_col hT01 hmT ht
        rw [bComp_of_not_member hmS, hdt]
        have hbS := classBound_le_one (A := A) (R := RS) (C := CS)
        have hbT := bComp_nonneg (A := A) (R := RT) (C := CT)
        calc r (rdeg A (CS ∪ CT) s) * r (cdeg A RT t + 1) * (classBound A RS CS * bComp A RT CT)
            ≤ θ₀ * r (cdeg A RT t + 1) * (1 * bComp A RT CT) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (r_le_θ₀ _) (r_pos _).le)
                (mul_le_mul_of_nonneg_right hbS hbT)
                (mul_nonneg classBound_pos.le hbT) (mul_nonneg hθ₀.le (r_pos _).le)
          _ = r (cdeg A RT t + 1) * θ₀ * bComp A RT CT := by ring
          _ ≤ cStar := hkey
      · -- neither side is a member
        refine bridge_never_rule A hR hC hs ht hst1 h1 h2 heq bComp_nonneg hIS hIT ?_
        rw [bComp_of_not_member hmS, bComp_of_not_member hmT]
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
        (hC4.mono hXS subset_union_left)
      have hIT := IH A RT (CT.erase t) hgT (h01.mono subset_union_right hXT)
        (hC4.mono subset_union_right hXT)
      have hcS := card_comps_erase_row hSc hs
      have hcT := card_comps_erase_col hTc ht
      have hBS := (bPrime_le_pow (h01.mono hXS subset_union_left)).trans
        (pow_le_pow_right₀ Cut.one_le_hE hcS)
      have hBT := (bPrime_le_pow (h01.mono subset_union_right hXT)).trans
        (pow_le_pow_right₀ Cut.one_le_hE hcT)
      refine (bridge_always_rule_row A hR hC hs ht hst1 h1 h2 hunb (hr2 s (mem_union_left _ hs))
        (hc2 t (mem_union_right _ ht)) bPrime_nonneg bPrime_nonneg ?_ ?_ hIS hIT).mono
        (mul_le_of_le_one_left cStar_pos.le (by norm_num))
      · rw [hds, Nat.add_sub_cancel]; exact hBS
      · rw [hdt, Nat.add_sub_cancel]; exact hBT
    · -- unbalanced: `pm(H) = 0`
      unfold IHBound
      rw [permSub_bridge A hR hC hs ht h1 h2, permSub_eq_zero_of_card_ne A (R := RS) (C := CS)
        (by omega), permSub_eq_zero_of_card_ne A (R := RS.erase s) (C := CS)
        (by rw [card_erase_of_mem hs]; omega)]
      simp only [zero_mul, mul_zero, add_zero, Nat.cast_zero]
      exact mul_nonneg cStar_pos.le (Psi_pos _ _ _).le

/-! ### A loop at a vertex of degree 3 hangs on a bridge -/

omit [DecidableEq κ] in
theorem card_filter_eq_three_mem {S : Finset ι} {f : ι → Prop} [DecidablePred f] {a b c : ι}
    (h3 : (S.filter f).card = 3) (ha : a ∈ S.filter f) (hb : b ∈ S.filter f)
    (hc : c ∈ S.filter f) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {x : ι}
    (hx : x ∈ S.filter f) : x = a ∨ x = b ∨ x = c := by
  have hsub : ({a, b, c} : Finset ι) ⊆ S.filter f := by
    intro y hy; simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset ι).card = 3 := by
    rw [card_insert_of_not_mem (by simp [hab, hac]), card_pair hbc]
  have heq := eq_of_subset_of_card_le hsub (by rw [h3, hcard])
  rw [← heq] at hx
  simpa using hx

/-- **A loop at a vertex `p` of degree 3 hangs on a bridge**: the third edge at `p`. -/
theorem LoopIn.hasBridge {rs : ℕ → ι} {cs : ℕ → κ} {m : ℕ} (h : LoopIn A R C rs cs m)
    (ha : cdeg A R (cs 0) = 3) : HasBridge A R C := by
  set X := (Ico 0 (m + 1)).image rs with hXd
  set Y := (Ico 0 (m + 1)).image cs with hYd
  have hm1 := h.one_le
  have hX : X ⊆ R := by
    intro i hi; obtain ⟨k, hk, rfl⟩ := mem_image.mp hi; exact h.mem_r k (by simp at hk; omega)
  have hY : Y ⊆ C := by
    intro j hj; obtain ⟨k, hk, rfl⟩ := mem_image.mp hj; exact h.mem_c k (by simp at hk; omega)
  have hrX : ∀ k ≤ m, rs k ∈ X := fun k hk => mem_image.mpr ⟨k, by simp; omega, rfl⟩
  have hcY : ∀ k ≤ m, cs k ∈ Y := fun k hk => mem_image.mpr ⟨k, by simp; omega, rfl⟩
  -- the neighbours of `p = cs 0`
  set N := R.filter (fun i => A i (cs 0) ≠ 0) with hN
  have h0N : rs 0 ∈ N := mem_filter.mpr ⟨h.mem_r 0 (by omega), by rw [h.e1 0 (by omega)]; norm_num⟩
  have hmN : rs m ∈ N := mem_filter.mpr ⟨h.mem_r m le_rfl, by
    have := h.e2 m le_rfl; rw [h.loop] at this; rw [this]; norm_num⟩
  have h0m : rs 0 ≠ rs m := fun e => by have := h.inj_r 0 (by omega) m le_rfl e; omega
  have hcardN : N.card = 3 := ha
  have hsub2 : ({rs 0, rs m} : Finset ι) ⊆ N := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact h0N
    · exact hmN
  obtain ⟨u, hu⟩ : ∃ u, N \ {rs 0, rs m} = {u} := by
    apply card_eq_one.mp
    rw [card_sdiff hsub2, hcardN, card_pair h0m]
  have huN : u ∈ N := (mem_sdiff.mp (hu ▸ mem_singleton_self u : u ∈ N \ {rs 0, rs m})).1
  have hu0 : u ≠ rs 0 := fun e => by
    have := (mem_sdiff.mp (hu ▸ mem_singleton_self u : u ∈ N \ {rs 0, rs m})).2; simp [e] at this
  have hum : u ≠ rs m := fun e => by
    have := (mem_sdiff.mp (hu ▸ mem_singleton_self u : u ∈ N \ {rs 0, rs m})).2; simp [e] at this
  have huR : u ∈ R := (mem_filter.mp huN).1
  have huX : u ∉ X := by
    intro hux
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hux
    have hk' : k ≤ m := by simp at hk; omega
    have hA := (mem_filter.mp huN).2
    rcases h.row k hk' (cs 0) (h.mem_c 0 (by omega)) hA with e | e
    · have := h.inj_c k hk' 0 (by omega) e.symm; subst this; exact hu0 rfl
    · rcases Nat.lt_or_ge k m with hkm | hkm
      · have := h.inj_c (k + 1) (by omega) 0 (by omega) e.symm; omega
      · exact hum (by rw [show k = m by omega])
  refine ⟨R \ X, X, C \ Y, Y, u, cs 0, ?_⟩
  refine ⟨sdiff_disjoint, sdiff_disjoint, sdiff_union_of_subset hX, sdiff_union_of_subset hY,
    mem_sdiff.mpr ⟨huR, huX⟩, hcY 0 (by omega), (mem_filter.mp huN).2, ?_, ?_⟩
  · intro i hi j hj hne
    rw [mem_sdiff] at hi
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    have hk' : k ≤ m := by simp at hk; omega
    refine Classical.byContradiction fun hA => ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have hiN : i ∈ N := mem_filter.mpr ⟨hi.1, hA⟩
      have hneu : i ≠ u := fun e => hne (by rw [e])
      rcases card_filter_eq_three_mem hcardN h0N hmN huN h0m hu0.symm hum.symm hiN with
        e | e | e
      · exact hi.2 (e ▸ hrX 0 (by omega))
      · exact hi.2 (e ▸ hrX m le_rfl)
      · exact hneu e
    · rcases h.col k hk0 hk' i hi.1 hA with e | e
      · exact hi.2 (e ▸ hrX (k - 1) (by omega))
      · exact hi.2 (e ▸ hrX k hk')
  · intro i hi j hj
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
    have hk' : k ≤ m := by simp at hk; omega
    rw [mem_sdiff] at hj
    refine Classical.byContradiction fun hA => ?_
    rcases h.row k hk' j hj.1 hA with e | e
    · exact hj.2 (e ▸ hcY k hk')
    · rcases Nat.lt_or_ge k m with hkm | hkm
      · exact hj.2 (e ▸ hcY (k + 1) (by omega))
      · rw [show k = m by omega, h.loop] at e
        exact hj.2 (e ▸ hcY 0 (by omega))

/-! ### The remaining step for bridgeless graphs -/

/-- The thread cases with distinct ends (`C1Rest` without the loop at a vertex of degree 3). -/
inductive C1Thr (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : Prop
  | odd (rs : ℕ → ι) (cs : ℕ → κ) (m : ℕ) (h : OddThreadIn A R C rs cs m)
      (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ cdeg A R (cs (m + 1)))
  | even (rs : ℕ → ι) (cs : ℕ → κ) (m : ℕ) (h : EvenThreadIn A R C rs cs m)
      (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m))

end Bridge

/-- **The 𝒞₁ step left after P3**: rules P4\*, P6 and P7 for a bridgeless connected non-member of
minimum degree `≥ 2` with a thread with distinct ends. -/
def C1NoBridgeStep (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → C4FreeOn A R C →
    IsConn A R C → ¬ IsMemberPart A R C → IHBelow ι κ (gsize A R C) →
    (∀ v ∈ vset R C, 2 ≤ vdeg A R C v) → ¬ HasBridge A R C →
    (C1Thr A R C ∨ C1Thr (fun j i => A i j) C R) → IHBound A R C cStar

section Reduce

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- **P3 reduces `C1RestStep` to the bridgeless case.** -/
theorem c1RestStep_of_noBridge (h : C1NoBridgeStep ι κ) : C1RestStep ι κ := by
  intro A R C h01 hC4 hconn hnm IH hmin hrest
  by_cases hbr : HasBridge A R C
  · obtain ⟨RS, RT, CS, CT, s, t, hb⟩ := hbr
    exact step_bridge h01 hC4 hconn hnm IH hmin hb
  · refine h A R C h01 hC4 hconn hnm IH hmin hbr ?_
    rcases hrest with hr | hr
    · cases hr with
      | loop3 rs cs m hl ha => exact absurd (hl.hasBridge ha) hbr
      | odd rs cs m ho ha hb => exact Or.inl (C1Thr.odd rs cs m ho ha hb)
      | even rs cs m he ha hb => exact Or.inl (C1Thr.even rs cs m he ha hb)
    · cases hr with
      | loop3 rs cs m hl ha => exact absurd (hasBridge_transpose.1 (hl.hasBridge ha)) hbr
      | odd rs cs m ho ha hb => exact Or.inr (C1Thr.odd rs cs m ho ha hb)
      | even rs cs m he ha hb => exact Or.inr (C1Thr.even rs cs m he ha hb)

end Reduce

/-- **Theorem A from the bridgeless 𝒞₁ step and the 𝒞₂ step.** -/
theorem theoremA_of_noBridge
    (hT : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1NoBridgeStep ι κ)
    (h2 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C2Step ι κ) : TheoremA :=
  theoremA_of_rest (fun ι κ _ _ => c1RestStep_of_noBridge (hT ι κ)) h2

end ABW
