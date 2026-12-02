import ABWClosure17

/-!
# Milestone 7: loops (P5) in the induction

A loop thread `p - x₁ - ⋯ - x_{2m+1} - p` at a vertex `p` of degree `a ≥ 4`
(`step_loop`). By (I4), `pm(H) = 2 pm(X)` with `X = H - p - loop`.

* `m ≥ 2`: three interior vertices would close a `C₄`.
* Every component of `X` contains a neighbour of `p` (`card_comps_le_bdry`; the loop interior
  has no neighbours outside the loop), so `X` has at most `a - 2` components and
  `b′(X) ≤ hE^{a-2}` (`bPrime_le_pow`). Exceptional components are allowed: no frame family is
  needed.
* The factor is `2 μ^{-(2m+2)} θ^{-(2m+1)} ψ(a)⁻¹ ∏ r · hE^{a-2} ≤ 2 μ⁻⁶ θ⁻⁵ θ₀³ hE² = 0.96661 c*`
  (`loop_factor_exc`, worst `m = 2`, `a = 4`).

A loop at a vertex of degree 3 hangs on a bridge (rule P3); it stays in the remaining step
`C1RestStep`, with the threads with distinct ends. `theoremA_of_rest`: Theorem A from
`C1RestStep` and `C2Step`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

/-- `2 μ⁻⁶ θ⁻⁵ θ₀³ hE² ≤ c*` (value `0.96661 c*`). -/
theorem loop_exc_num : 2 * (μ⁻¹ ^ 6 * θ⁻¹ ^ 5) * (θ₀ ^ 3 * hE ^ 2) ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : 2 * (μ⁻¹ ^ 6 * θ⁻¹ ^ 5) * (θ₀ ^ 3 * hE ^ 2) =
      2 * θ₀ ^ 3 * hE ^ 2 / (μ ^ 6 * θ ^ 5) := by
    field_simp; ring
  rw [e, cStar]
  calc 2 * θ₀ ^ 3 * hE ^ 2 / (μ ^ 6 * θ ^ 5)
      ≤ 2 * (0.8945098943 : ℝ) ^ 3 * hE ^ 2 / ((1.2548346928 : ℝ) ^ 6 * θ ^ 5) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge | norm_num [hE]
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ, hE]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- **The loop factor with exceptional components**: for `m ≥ 2`, `a ≥ 4`, a child bound
`≤ hE^{a-2}` gives `≤ c*`. -/
theorem loop_factor_exc {m a : ℕ} (hm : 2 ≤ m) (ha : 4 ≤ a) {P B : ℝ} (hP0 : 0 ≤ P)
    (hP : P ≤ θ₀ ^ (a - 2)) (hB0 : 0 ≤ B) (hB : B ≤ hE ^ (a - 2)) :
    2 * B * (μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m + 1) / ψ a * P) ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have hE0 : (0 : ℝ) ≤ hE := by norm_num [hE]
  have hK : μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m + 1) ≤ μ⁻¹ ^ 6 * θ⁻¹ ^ 5 := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    have e : μ⁻¹ ^ (2 * (k + 2) + 2) * θ⁻¹ ^ (2 * (k + 2) + 1) =
        (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k * (μ⁻¹ ^ 6 * θ⁻¹ ^ 5) := by ring
    rw [e]
    have := q_pow_le (l := k) (l₀ := 0) (Nat.zero_le k)
    rw [pow_zero] at this
    calc (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ k * (μ⁻¹ ^ 6 * θ⁻¹ ^ 5) ≤ 1 * (μ⁻¹ ^ 6 * θ⁻¹ ^ 5) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = μ⁻¹ ^ 6 * θ⁻¹ ^ 5 := one_mul _
  have hψ : (ψ a)⁻¹ = θ₀ ^ (a - 3) := Cut.ψ_inv_of_ge (by omega)
  have hD : θ₀ ^ (a - 3) * θ₀ ^ (a - 2) * hE ^ (a - 2) ≤ θ₀ ^ 3 * hE ^ 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, a = k + 4 := ⟨a - 4, by omega⟩
    rw [show k + 4 - 3 = k + 1 by omega, show k + 4 - 2 = k + 2 by omega]
    have e : θ₀ ^ (k + 1) * θ₀ ^ (k + 2) * hE ^ (k + 2) =
        (θ₀ ^ 2 * hE) ^ k * (θ₀ ^ 3 * hE ^ 2) := by ring
    rw [e]
    calc (θ₀ ^ 2 * hE) ^ k * (θ₀ ^ 3 * hE ^ 2) ≤ 1 * (θ₀ ^ 3 * hE ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) Cut.θ₀_sq_mul_hE_le_one)
            (by positivity)
      _ = θ₀ ^ 3 * hE ^ 2 := one_mul _
  have h1 : (ψ a)⁻¹ * P * B ≤ θ₀ ^ 3 * hE ^ 2 := by
    refine le_trans ?_ hD
    rw [hψ]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hP (by positivity)) hB hB0 (by positivity)
  calc 2 * B * (μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m + 1) / ψ a * P)
      = 2 * (μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m + 1)) * ((ψ a)⁻¹ * P * B) := by ring
    _ ≤ 2 * (μ⁻¹ ^ 6 * θ⁻¹ ^ 5) * (θ₀ ^ 3 * hE ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hK (by norm_num)) h1
          (mul_nonneg (mul_nonneg (inv_nonneg.mpr (ψ_pos a).le) hP0) hB0) (by positivity)
    _ ≤ cStar := loop_exc_num

section Step

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- A loop thread has at least five interior vertices (three would close a `C₄`). -/
theorem LoopIn.two_le {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ}
    {m : ℕ} (h : LoopIn A R C rs cs m) (hC4 : C4FreeOn A R C) : 2 ≤ m := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · exfalso
    obtain rfl : m = 1 := by have := h.one_le; omega
    rcases hC4 (rs 0) (h.mem_r 0 (by omega)) (rs 1) (h.mem_r 1 le_rfl)
      (fun e => by have := h.inj_r 0 (by omega) 1 le_rfl e; omega)
      (cs 0) (h.mem_c 0 (by omega)) (cs 1) (h.mem_c 1 le_rfl)
      (fun e => by have := h.inj_c 0 (by omega) 1 le_rfl e; omega) with e | e | e | e
    · rw [h.e1 0 (by omega)] at e; omega
    · rw [h.e2 0 (by omega)] at e; omega
    · have := h.e2 1 le_rfl; rw [h.loop] at this; rw [this] at e; omega
    · rw [h.e1 1 le_rfl] at e; omega
  · exact hm

/-- **Rule P5 in the induction**: a loop at a vertex of degree `≥ 4`. -/
theorem step_loop {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} (h01 : ZeroOneOn A R C)
    (hC4 : C4FreeOn A R C) (hconn : IsConn A R C) (IH : IHBelow ι κ (gsize A R C))
    {rs : ℕ → ι} {cs : ℕ → κ} {m : ℕ} (h : LoopIn A R C rs cs m) (ha : 4 ≤ cdeg A R (cs 0)) :
    IHBound A R C cStar := by
  have hm := h.two_le hC4
  have hXR : R \ (Ico 0 (m + 1)).image rs ⊆ R := sdiff_subset
  have hXC : C \ (Ico 0 (m + 1)).image cs ⊆ C := sdiff_subset
  have hp : cs 0 ∈ C := h.mem_c 0 (by omega)
  have hpX : cs 0 ∉ C \ (Ico 0 (m + 1)).image cs := fun hh =>
    (mem_sdiff.mp hh).2 (mem_image.mpr ⟨0, by simp, rfl⟩)
  have hIH := IH A _ _ (gsize_lt hXR hXC (Or.inr (fun e => hpX (by rw [e]; exact hp))))
    (h01.mono hXR hXC) (hC4.mono hXR hXC)
  have hcardN := h.card_N
  -- the boundary of the child lies among the other neighbours of `p`
  have hbdry : (bdry A R C (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs)).card ≤
      ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)).card := by
    rw [← card_map (Function.Embedding.inl : ι ↪ ι ⊕ κ)]
    refine card_le_card fun u hu => ?_
    obtain ⟨huX, t, ht, hadj⟩ := mem_bdry.mp hu
    have htH := hadj.mem.2
    cases u with
    | inl i =>
      cases t with
      | inl i' => exact (hadj : False).elim
      | inr j =>
        have hjC := inr_mem_disjSum.mp htH
        have hjdel : j ∈ (Ico 0 (m + 1)).image cs := by
          refine Classical.byContradiction fun hn => ?_
          exact ht (inr_mem_disjSum.mpr (mem_sdiff.mpr ⟨hjC, hn⟩))
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hjdel
        have hk' : k ≤ m := by rw [mem_Ico] at hk; omega
        have hiX := inl_mem_disjSum.mp huX
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · exact mem_map_of_mem _ (mem_filter.mpr ⟨hiX, hadj.2.2⟩)
        · exfalso
          rcases h.col k hk0 hk' i hadj.1 hadj.2.2 with e | e
          · exact (mem_sdiff.mp hiX).2 (mem_image.mpr ⟨k - 1, by rw [mem_Ico]; omega, e.symm⟩)
          · exact (mem_sdiff.mp hiX).2 (mem_image.mpr ⟨k, by rw [mem_Ico]; omega, e.symm⟩)
    | inr j =>
      cases t with
      | inl i =>
        exfalso
        have hiR := inl_mem_disjSum.mp htH
        have hidel : i ∈ (Ico 0 (m + 1)).image rs := by
          refine Classical.byContradiction fun hn => ?_
          exact ht (inl_mem_disjSum.mpr (mem_sdiff.mpr ⟨hiR, hn⟩))
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hidel
        have hk' : k ≤ m := by rw [mem_Ico] at hk; omega
        have hjX := inr_mem_disjSum.mp huX
        rcases h.row k hk' j hadj.2.1 hadj.2.2 with e | e
        · exact (mem_sdiff.mp hjX).2 (mem_image.mpr ⟨k, by rw [mem_Ico]; omega, e.symm⟩)
        · rcases Nat.lt_or_ge k m with hkm | hkm
          · exact (mem_sdiff.mp hjX).2 (mem_image.mpr ⟨k + 1, by rw [mem_Ico]; omega, e.symm⟩)
          · rw [show k = m by omega, h.loop] at e
            exact (mem_sdiff.mp hjX).2 (mem_image.mpr ⟨0, by rw [mem_Ico]; omega, e.symm⟩)
      | inr j' => exact (hadj : False).elim
  have hcomps : (comps A (R \ (Ico 0 (m + 1)).image rs)
      (C \ (Ico 0 (m + 1)).image cs)).card ≤ cdeg A R (cs 0) - 2 :=
    (card_comps_le_bdry hconn hXR hXC (w := .inr (cs 0)) (inr_mem_disjSum.mpr hp)
      (fun hh => hpX (inr_mem_disjSum.mp hh))).trans (hbdry.trans hcardN.le)
  have hB := (bPrime_le_pow (h01.mono hXR hXC)).trans (pow_le_pow_right₀ Cut.one_le_hE hcomps)
  refine IHBound.of_one (w := 2) ?_ (by norm_num) hIH ?_
  · rw [h.permSub_eq]; push_cast; ring
  · rw [h.Psi_child]
    have hP := prod_r_le_finset ((R \ (Ico 0 (m + 1)).image rs).filter
      (fun i => A i (cs 0) ≠ 0)) (rdeg A C)
    rw [hcardN] at hP
    have key := loop_factor_exc hm ha (prod_r_nonneg' _ _) hP bPrime_nonneg hB
    have hΨ := Psi_pos A R C
    calc 2 * bPrime A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) *
          (Psi A R C * (μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m + 1) / ψ (cdeg A R (cs 0)) *
            ∏ i ∈ (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0),
              r (rdeg A C i)))
        = (2 * bPrime A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) *
          (μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m + 1) / ψ (cdeg A R (cs 0)) *
            ∏ i ∈ (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0),
              r (rdeg A C i))) * Psi A R C := by ring
      _ ≤ cStar * Psi A R C := mul_le_mul_of_nonneg_right key hΨ.le

/-- The thread cases of `𝒞₁` left after P1, P2 and P5 at vertices of degree `≥ 4`. -/
inductive C1Rest (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : Prop
  /-- A loop at a vertex of degree 3 (its third edge is a bridge, rule P3). -/
  | loop3 (rs : ℕ → ι) (cs : ℕ → κ) (m : ℕ) (h : LoopIn A R C rs cs m)
      (ha : cdeg A R (cs 0) = 3)
  | odd (rs : ℕ → ι) (cs : ℕ → κ) (m : ℕ) (h : OddThreadIn A R C rs cs m)
      (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ cdeg A R (cs (m + 1)))
  | even (rs : ℕ → ι) (cs : ℕ → κ) (m : ℕ) (h : EvenThreadIn A R C rs cs m)
      (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m))

/-- **The part of the 𝒞₁ step left to the next sessions**: rules P3, P4\*, P6 and P7 for a
connected non-member of minimum degree `≥ 2` with a thread with distinct ends or a loop at a
vertex of degree 3. -/
def C1RestStep (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → C4FreeOn A R C →
    IsConn A R C → ¬ IsMemberPart A R C → IHBelow ι κ (gsize A R C) →
    (∀ v ∈ vset R C, 2 ≤ vdeg A R C v) →
    (C1Rest A R C ∨ C1Rest (fun j i => A i j) C R) → IHBound A R C cStar

theorem c1ThreadStep_of_rest (h : C1RestStep ι κ) : C1ThreadStep ι κ := by
  intro A R C h01 hC4 hconn hnm IH hmin hth
  rcases hth with hth | hth
  · cases hth with
    | loop rs cs m hl ha =>
      rcases Nat.lt_or_ge (cdeg A R (cs 0)) 4 with ha3 | ha4
      · exact h A R C h01 hC4 hconn hnm IH hmin (Or.inl (C1Rest.loop3 rs cs m hl (by omega)))
      · exact step_loop h01 hC4 hconn IH hl ha4
    | odd rs cs m ho ha hb =>
      exact h A R C h01 hC4 hconn hnm IH hmin (Or.inl (C1Rest.odd rs cs m ho ha hb))
    | even rs cs m he ha hb =>
      exact h A R C h01 hC4 hconn hnm IH hmin (Or.inl (C1Rest.even rs cs m he ha hb))
  · cases hth with
    | loop rs cs m hl ha =>
      rcases Nat.lt_or_ge (cdeg (fun j i => A i j) C (cs 0)) 4 with ha3 | ha4
      · exact h A R C h01 hC4 hconn hnm IH hmin (Or.inr (C1Rest.loop3 rs cs m hl (by omega)))
      · exact IHBound_transpose.1 (step_loop h01.transpose hC4.transpose hconn.transpose
          (by rw [gsize_transpose]; exact IH.transpose) hl ha4)
    | odd rs cs m ho ha hb =>
      exact h A R C h01 hC4 hconn hnm IH hmin (Or.inr (C1Rest.odd rs cs m ho ha hb))
    | even rs cs m he ha hb =>
      exact h A R C h01 hC4 hconn hnm IH hmin (Or.inr (C1Rest.even rs cs m he ha hb))

end Step

/-- **Theorem A from the remaining steps**: rules P3, P4\*, P6, P7 for threads (`C1RestStep`) and
the 𝒞₂ rules (`C2Step`). -/
theorem theoremA_of_rest
    (hT : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1RestStep ι κ)
    (h2 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C2Step ι κ) : TheoremA :=
  theoremA_of_steps (fun ι κ _ _ => c1ThreadStep_of_rest (hT ι κ)) h2

end ABW
