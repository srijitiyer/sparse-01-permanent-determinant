import ABWStepEven

/-!
# Milestone 7: the even residual, and Theorem A from T1, T2 and P6 residuals

`c1EvenRes3_of_res`: in a 2-connected graph (`¬ HasCutVertex`) without P4\* configurations, the
even-thread residual `C1EvenRes3` reduces to

* `C1T2Res`: the T2 configuration with a member component in an inner grandchild
  `H - P - p₀ - u` (the children have no member components);
* `C1P6Res`: a thread of length 2 whose child `H - P - p₀ - q` has a `K₂` component, i.e. a second
  thread of length 2 between the same ends (rule P6).

The dispatch (`X₁ = H - P` is connected, `conn₁`):

* `X₁` a member: `L = 2` (`frame₁_two`), `L = 4` (`frame₁_four`), `L ≥ 6` (the margin
  `thread_even_rule_multi` with `B₁ ≤ hE`);
* otherwise `B₁ ≤ cb`, and for `L ≥ 4` the margin with `B₂ ≤ hE^k` closes;
* `L = 2`: `X₂` a connected member (`frame₂_two`); a `K₂` component (P6); otherwise every member
  component of `X₂` has `h ≤ 1` (`comp₂_member`: P4\* excludes the admitted members with two or
  three attachment edges), so an end of degree `≥ 4` closes by `thread_even_rule_split`, and ends
  `(3,3)` force a split into two components, each with two attachment edges, so the member
  component is `M₈` (`thread_even_rule_M8`, with its leaf as low neighbour);
* no member component in either child: T2 with a member grandchild.

`theoremA_of_res4`: Theorem A from `C1T1Res`, `C1T2Res` and `C1P6Res`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

/-- **The T2 residual**: an even thread `p₀ - x₁ - y - q` (`L = 2`, ends `p₀ = cs 0`, `q = rs 1`
of degree 3, not adjacent, all four outer neighbours of degree `≥ 4`) in a 2-connected bridgeless
graph without P4\* configurations; the children have no member components, and an inner grandchild
`H - P - p₀ - u` (`u` an outer neighbour of `p₀`) has a member component. -/
def C1T2Res (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → C4FreeOn A R C →
    IsConn A R C → ¬ IsMemberPart A R C → IHBelow ι κ (gsize A R C) →
    (∀ v ∈ vset R C, 2 ≤ vdeg A R C v) → ¬ HasBridge A R C → ¬ HasCutVertex A R C →
    ¬ HasP4 A R C → ¬ HasP4 (fun j i => A i j) C R →
    ∀ (rs : ℕ → ι) (cs : ℕ → κ), EvenThreadIn A R C rs cs 1 → A (rs 1) (cs 0) = 0 →
    cdeg A R (cs 0) = 3 → rdeg A C (rs 1) = 3 →
    (∀ d ∈ degList ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
        degList ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) (cdeg A R),
      4 ≤ d) →
    ¬ IsMemberPart A (R \ (Ico 0 1).image rs) (C \ (Ico 1 2).image cs) →
    (∀ Y ∈ comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs),
      ¬ IsMemberPart A Y.1 Y.2) →
    (∃ u ∈ (R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0),
      ∃ Y ∈ comps A ((R.erase (rs 0)).erase u) ((C.erase (cs 1)).erase (cs 0)),
        IsMemberPart A Y.1 Y.2) →
    IHBound A R C cStar

/-- **The P6 residual**: an even thread of length 2 (ends `p₀ = cs 0`, `q = rs 1` of degree
`≥ 3`, not adjacent) in a 2-connected bridgeless graph without P4\* configurations, whose child
`H - P` is not a member, and whose child `H - P - p₀ - q` has a component with one row and one
column (a `K₂`: a second thread of length 2 between `p₀` and `q`). -/
def C1P6Res (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → C4FreeOn A R C →
    IsConn A R C → ¬ IsMemberPart A R C → IHBelow ι κ (gsize A R C) →
    (∀ v ∈ vset R C, 2 ≤ vdeg A R C v) → ¬ HasBridge A R C → ¬ HasCutVertex A R C →
    ¬ HasP4 A R C → ¬ HasP4 (fun j i => A i j) C R →
    ∀ (rs : ℕ → ι) (cs : ℕ → κ), EvenThreadIn A R C rs cs 1 → A (rs 1) (cs 0) = 0 →
    3 ≤ cdeg A R (cs 0) → 3 ≤ rdeg A C (rs 1) →
    ¬ IsMemberPart A (R \ (Ico 0 1).image rs) (C \ (Ico 1 2).image cs) →
    (∃ Y ∈ comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs),
      Y.1.card = 1 ∧ Y.2.card = 1) →
    IHBound A R C cStar

section EvenRes

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- **The even residual reduces to T2 with a member grandchild and to P6.** -/
theorem c1EvenRes3_of_res (hT2 : C1T2Res ι κ) (hP6 : C1P6Res ι κ) : C1EvenRes3 ι κ := by
  intro A R C h01 hC4 hconn hnm IH hmin hnb hncv hp hpT rs cs m h ha hb hres
  have hm1 := h.one_le
  have hc₁ := h.conn₁ hconn hncv (by omega)
  have hR0 : rs 0 ∈ R := h.mem_r 0 (by omega)
  have hR₁ : R \ (Ico 0 m).image rs ⊆ R := sdiff_subset
  have hR₂ : R \ (Ico 0 (m + 1)).image rs ⊆ R := sdiff_subset
  have hC₁ : C \ (Ico 1 (m + 1)).image cs ⊆ C := sdiff_subset
  have hC₂ : C \ (Ico 0 (m + 1)).image cs ⊆ C := sdiff_subset
  have hr0₁ : rs 0 ∉ R \ (Ico 0 m).image rs :=
    fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 0 m le_rfl (by omega))
  have hr0₂ : rs 0 ∉ R \ (Ico 0 (m + 1)).image rs :=
    fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 0 (m + 1) le_rfl (by omega))
  have hIH₁ := IH.child h01 hC4 hR₁ hC₁ hR0 hr0₁
  have hIH₂ := IH.child h01 hC4 hR₂ hC₂ hR0 hr0₂
  have hk₂ := h.comps₂_le hconn hnb
  have hB₂ := bPrime_le_pow (h01.mono hR₂ hC₂)
  by_cases hm₁ : IsMemberPart A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs)
  · -- `X₁ = H - P` is a member
    rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | hm3
    · rcases h.frame₁_two h01 hC4 hm₁ with h' | h'
      · exact h'
      · exact absurd h' hnm
    · rcases h.frame₁_four h01 hC4 hm₁ with h' | h'
      · exact h'
      · exact absurd h' hnm
    · have hB₁ : bPrime A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) ≤ hE := by
        rw [bPrime_of_isConn hc₁]; exact bComp_le_hE (h01.mono hR₁ hC₁)
      exact thread_even_rule_multi h (by omega) ha hb hIH₁ hIH₂ (Or.inr ⟨hm3, hB₁⟩) hB₂ hk₂
  -- `X₁` is not a member: its class bound
  have hnm₁ : ∀ Y ∈ comps A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs),
      ¬ IsMemberPart A Y.1 Y.2 := by
    intro Y hY
    rw [comps_of_isConn hc₁, mem_singleton] at hY
    subst hY; exact hm₁
  have hp₁ : cs 0 ∈ C \ (Ico 1 (m + 1)).image cs :=
    mem_sdiff.mpr ⟨h.mem_c 0 (by omega), not_mem_image_Ico fun x hx _ e => by
      have := h.inj_c x (by omega) 0 (by omega) e; omega⟩
  have hq₁ : rs m ∈ R \ (Ico 0 m).image rs :=
    mem_sdiff.mpr ⟨h.mem_r m le_rfl, not_mem_image_Ico fun x _ hx e => by
      have := h.inj_r x (by omega) m le_rfl e; omega⟩
  have hcm₁ : cs m ∉ C \ (Ico 1 (m + 1)).image cs :=
    fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 1 (m + 1) (by omega) (by omega))
  have hB₁ : bPrime A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) ≤
      cb [cdeg A R (cs 0), rdeg A C (rs m)] := by
    refine bPrime_le_cb_of_noMember hnm₁ _ ?_
    rintro ⟨d, hd, hd3⟩
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · refine Or.inr ⟨cs 0, hp₁, ?_⟩
      have := cdeg_succ_le_of_adj_out (A := A) (j := cs 0) hR₁ hR0 hr0₁
        (by rw [h.e1 0 (by omega)]; norm_num)
      omega
    · refine Or.inl ⟨rs m, hq₁, ?_⟩
      have := rdeg_succ_le_of_adj_out (A := A) (i := rs m) hC₁ (h.mem_c m le_rfl) hcm₁
        (by rw [h.e1 m le_rfl]; norm_num)
      omega
  by_cases hm2 : 2 ≤ m
  · exact thread_even_rule_multi h hm2 ha hb hIH₁ hIH₂ (Or.inl hB₁) hB₂ hk₂
  obtain rfl : m = 1 := by omega
  -- `L = 2`: the ends are not adjacent (else a `C₄`)
  have hadj : A (rs 1) (cs 0) = 0 := by
    by_contra hA
    have hne_r : rs 0 ≠ rs 1 := fun e => by have := h.inj_r 0 (by omega) 1 le_rfl e; omega
    have hne_c : cs 0 ≠ cs 1 := fun e => by have := h.inj_c 0 (by omega) 1 le_rfl e; omega
    rcases hC4 (rs 0) hR0 (rs 1) (h.mem_r 1 le_rfl) hne_r (cs 0) (h.mem_c 0 (by omega))
      (cs 1) (h.mem_c 1 le_rfl) hne_c with e | e | e | e
    · rw [h.e1 0 (by omega)] at e; exact absurd e one_ne_zero
    · rw [h.e2 0 (by omega)] at e; exact absurd e one_ne_zero
    · exact hA e
    · rw [h.e1 1 le_rfl] at e; exact absurd e one_ne_zero
  by_cases hX₂ : ∃ Y ∈ comps A (R \ (Ico 0 (1 + 1)).image rs) (C \ (Ico 0 (1 + 1)).image cs),
      IsMemberPart A Y.1 Y.2
  · by_cases hc₂ : IsConn A (R \ (Ico 0 (1 + 1)).image rs) (C \ (Ico 0 (1 + 1)).image cs)
    · rcases h.frame₂_two h01 hC4 hadj ha hb (isMemberPart_of_conn hc₂ hX₂) with h' | h'
      · exact h'
      · exact absurd h' hnm
    by_cases hK : ∃ Y ∈ comps A (R \ (Ico 0 (1 + 1)).image rs) (C \ (Ico 0 (1 + 1)).image cs),
        Y.1.card = 1 ∧ Y.2.card = 1
    · exact hP6 A R C h01 hC4 hconn hnm IH hmin hnb hncv hp hpT rs cs h hadj ha hb hm₁ hK
    push_neg at hK
    have hcls := fun (Y : Finset ι × Finset κ) hY hm =>
      h.comp₂_member h01 hC4 hmin hncv hp ha hb (Y := Y) hY hm
    have hcomp1 : ∀ Z ∈ comps A (R \ (Ico 0 (1 + 1)).image rs) (C \ (Ico 0 (1 + 1)).image cs),
        bComp A Z.1 Z.2 ≤ 1 := by
      intro Z hZ
      by_cases hmZ : IsMemberPart A Z.1 Z.2
      · rcases hcls Z hZ hmZ with hK' | ⟨_, hle⟩ | ⟨hle, _⟩
        · exact absurd hK'.2 (hK Z hZ hK'.1)
        · exact hle
        · linarith
      · rw [bComp_of_not_member hmZ]; exact classBound_le_one
    have hle1 : bPrime A (R \ (Ico 0 (1 + 1)).image rs) (C \ (Ico 0 (1 + 1)).image cs) ≤ 1 :=
      prod_le_one (fun Z _ => bComp_nonneg) hcomp1
    by_cases h4 : 4 ≤ cdeg A R (cs 0) ∨ 4 ≤ rdeg A C (rs 1)
    · exact thread_even_rule_split h hadj ha hb (Or.inr h4) hIH₁ hIH₂ hB₁ hle1
    -- ends `(3,3)`: two components, each with two attachment edges; the member one is `M₈`
    push_neg at h4
    obtain ⟨Y, hY, hmY⟩ := hX₂
    obtain ⟨Y', hY', hne⟩ : ∃ Y' ∈ comps A (R \ (Ico 0 (1 + 1)).image rs)
        (C \ (Ico 0 (1 + 1)).image cs), Y' ≠ Y := by
      by_contra hall
      push_neg at hall
      apply hc₂
      obtain ⟨v, hv, -⟩ := mem_comps.mp hY
      exact isConn_of_card_comps_le_one ⟨v, hv⟩
        (card_le_one.mpr fun a ha' b hb' => (hall a ha').trans (hall b hb').symm)
    obtain ⟨d1, d2, -⟩ := comps_disjoint hY hY' hne.symm
    obtain ⟨⟨u', hu', hu'A⟩, ⟨w', hw', hw'A⟩⟩ := h.comp₂_attach hncv hY'
    have hpart' := closedPart_of_mem_comps hY'
    have hpart := closedPart_of_mem_comps hY
    have c₀ := h.card_N₀ hadj
    have cq := h.card_Nq hadj
    have hα : (Y.1.filter fun i => A i (cs 0) ≠ 0).card ≤ 1 := by
      have hsub : Y.1.filter (fun i => A i (cs 0) ≠ 0) ⊆
          ((R \ (Ico 0 (1 + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)).erase u' := by
        intro i hi
        obtain ⟨hiY, hA⟩ := mem_filter.mp hi
        exact mem_erase.mpr ⟨fun e => disjoint_left.mp d1 hiY (e ▸ hu'),
          mem_filter.mpr ⟨hpart.subR hiY, hA⟩⟩
      have := card_le_card hsub
      rw [card_erase_of_mem (mem_filter.mpr ⟨hpart'.subR hu', hu'A⟩)] at this
      omega
    have hβ : (Y.2.filter fun j => A (rs 1) j ≠ 0).card ≤ 1 := by
      have hsub : Y.2.filter (fun j => A (rs 1) j ≠ 0) ⊆
          ((C \ (Ico 0 (1 + 1)).image cs).filter (fun j => A (rs 1) j ≠ 0)).erase w' := by
        intro j hj
        obtain ⟨hjY, hA⟩ := mem_filter.mp hj
        exact mem_erase.mpr ⟨fun e => disjoint_left.mp d2 hjY (e ▸ hw'),
          mem_filter.mpr ⟨hpart.subC hjY, hA⟩⟩
      have := card_le_card hsub
      rw [card_erase_of_mem (mem_filter.mpr ⟨hpart'.subC hw', hw'A⟩)] at this
      omega
    rcases hcls Y hY hmY with hK' | ⟨h4', _⟩ | ⟨hY905, hlow⟩
    · exact absurd hK'.2 (hK Y hY hK'.1)
    · omega
    · -- `M₈`: the second child is bounded by `0.90465`
      have hB905 : bPrime A (R \ (Ico 0 (1 + 1)).image rs) (C \ (Ico 0 (1 + 1)).image cs) ≤
          0.90465 := by
        unfold bPrime
        rw [← mul_prod_erase _ _ hY]
        calc bComp A Y.1 Y.2 * ∏ Z ∈ (comps A (R \ (Ico 0 (1 + 1)).image rs)
              (C \ (Ico 0 (1 + 1)).image cs)).erase Y, bComp A Z.1 Z.2
            ≤ 0.90465 * 1 :=
              mul_le_mul hY905 (prod_le_one (fun Z _ => bComp_nonneg)
                (fun Z hZ => hcomp1 Z (mem_of_mem_erase hZ)))
                (prod_nonneg fun Z _ => bComp_nonneg) (by norm_num)
          _ = 0.90465 := mul_one _
      refine thread_even_rule_M8 h hadj ha hb ?_ hIH₁ hB₁ hIH₂ hB905
      rcases hlow with ⟨i, hi, hA, hd⟩ | ⟨j, hj, hA, hd⟩
      · exact Or.inl ⟨i, mem_filter.mpr ⟨hpart.subR hi, hA⟩, hd⟩
      · exact Or.inr ⟨j, mem_filter.mpr ⟨hpart.subC hj, hA⟩, hd⟩
  · -- no member component in either child: the residual is T2 with a member grandchild
    rcases hres with h1 | h2 | ⟨_, _, ha3, hb3, hhigh, hG⟩
    · exact absurd (isMemberPart_of_conn hc₁ h1) hm₁
    · exact absurd h2 hX₂
    · push_neg at hX₂
      exact hT2 A R C h01 hC4 hconn hnm IH hmin hnb hncv hp hpT rs cs h hadj ha3 hb3 hhigh hm₁
        hX₂ hG

end EvenRes

/-- **Theorem A from the T1, T2 and P6 residuals** (2-connected graphs without P4\*
configurations). -/
theorem theoremA_of_res4
    (hT1 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1T1Res ι κ)
    (hT2 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1T2Res ι κ)
    (hP6 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1P6Res ι κ) : TheoremA :=
  theoremA_of_res3 (fun ι κ _ _ => c1OddRes3_of_t1 (hT1 ι κ))
    (fun ι κ _ _ => c1EvenRes3_of_res (hT2 ι κ) (hP6 ι κ))

end ABW
