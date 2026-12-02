import ABWStepReg
import ABWStepP6

/-!
# Milestone 7: P7 with the one-level rows, and the residual 𝒞₁ cases

`C1NoCutStep` (P6 and P7 for bridgeless graphs without P4\* configurations) is reduced to
one orientation (`c1NoCutStep_of_one`) and then to two residual hypotheses, one per thread parity:

* **Odd threads** (`OddThreadIn`, ends `p₀ = cs 0`, `q = cs (m+1)`, children
  `X₁ = H - P - p₀`, `X₂ = H - P - q`). If neither child has a member component, then
  `thread_odd_rule_row` (`L ≥ 3` or an end of degree `≥ 4`) or `thread_one_rule_33`
  (`L = 1`, ends of degree 3, at most two high outer neighbours) applies (`step_odd_clean`).
  Left: a child with a member component, or T1 (`C1OddRes`).
* **Even threads** (`EvenThreadIn`, ends `p₀ = cs 0`, `q = rs m`, children `X₁ = H - P`,
  `X₂ = H - P - p₀ - q`). If neither child has a member component, then `thread_even_rule_row`,
  `thread_even_rule_adj` (adjacent ends need `L ≥ 4`: `L = 2` closes a `C₄`) or
  `thread_two_rule_33_low` applies (`step_even_clean`). Left: a child with a member component,
  or T2 (`C1EvenRes`).

The children's bounds are their `b′` (the induction hypothesis), bounded by `cb` of the listed
degrees through `bPrime_le_cb_of_noMember`: a listed vertex of degree `≤ 3` is adjacent to a
deleted vertex, so it has degree `≤ 2` in the child (`rdeg_succ_le_of_adj_out`).

`theoremA_of_res`: Theorem A from `C1OddRes` and `C1EvenRes` (the 𝒞₂ step is `c2RegStep`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

section Degrees

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ}

/-- A row adjacent to a deleted column loses that edge. -/
theorem rdeg_succ_le_of_adj_out {C C' : Finset κ} (hC : C' ⊆ C) {i : ι} {j : κ} (hj : j ∈ C)
    (hj' : j ∉ C') (hA : A i j ≠ 0) : rdeg A C' i + 1 ≤ rdeg A C i := by
  unfold rdeg
  have hsub : C'.filter (fun j => A i j ≠ 0) ⊆ (C.filter (fun j => A i j ≠ 0)).erase j := by
    intro x hx
    obtain ⟨hxC', hxA⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨fun e => hj' (e ▸ hxC'), mem_filter.mpr ⟨hC hxC', hxA⟩⟩
  have h1 := card_le_card hsub
  rw [card_erase_of_mem (mem_filter.mpr ⟨hj, hA⟩)] at h1
  have h2 : 0 < (C.filter (fun j => A i j ≠ 0)).card := card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, hA⟩⟩
  omega

/-- A column adjacent to a deleted row loses that edge. -/
theorem cdeg_succ_le_of_adj_out {R R' : Finset ι} (hR : R' ⊆ R) {i : ι} {j : κ} (hi : i ∈ R)
    (hi' : i ∉ R') (hA : A i j ≠ 0) : cdeg A R' j + 1 ≤ cdeg A R j :=
  rdeg_succ_le_of_adj_out (A := fun j i => A i j) hR hi hi' hA

theorem not_mem_image_Ico {α : Type*} [DecidableEq α] {f : ℕ → α} {a b n : ℕ}
    (hinj : ∀ x, a ≤ x → x < b → f x = f n → False) : f n ∉ (Ico a b).image f := by
  intro hm
  obtain ⟨x, hx, e⟩ := mem_image.mp hm
  obtain ⟨h1, h2⟩ := mem_Ico.mp hx
  exact hinj x h1 h2 e

theorem mem_image_Ico {α : Type*} [DecidableEq α] {f : ℕ → α} (a b : ℕ) {n : ℕ} (h1 : a ≤ n)
    (h2 : n < b) :
    f n ∈ (Ico a b).image f :=
  mem_image.mpr ⟨n, mem_Ico.mpr ⟨h1, h2⟩, rfl⟩

end Degrees

/-! ### The one-level P7 steps for children without member components -/

section Clean

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ} {m : ℕ}

theorem OddThreadIn.rows_sub (h : OddThreadIn A R C rs cs m) : (Ico 0 (m + 1)).image rs ⊆ R := by
  intro i hi; obtain ⟨k, hk, rfl⟩ := mem_image.mp hi; exact h.mem_r k (by simp at hk; omega)

theorem OddThreadIn.cols_sub (h : OddThreadIn A R C rs cs m) {a b : ℕ} (hb : b ≤ m + 2) :
    (Ico a b).image cs ⊆ C := by
  intro j hj; obtain ⟨k, hk, rfl⟩ := mem_image.mp hj; exact h.mem_c k (by simp at hk; omega)

theorem EvenThreadIn.rows_sub (h : EvenThreadIn A R C rs cs m) {b : ℕ} (hb : b ≤ m + 1) :
    (Ico 0 b).image rs ⊆ R := by
  intro i hi; obtain ⟨k, hk, rfl⟩ := mem_image.mp hi; exact h.mem_r k (by simp at hk; omega)

theorem EvenThreadIn.cols_sub (h : EvenThreadIn A R C rs cs m) {a : ℕ} :
    (Ico a (m + 1)).image cs ⊆ C := by
  intro j hj; obtain ⟨k, hk, rfl⟩ := mem_image.mp hj; exact h.mem_c k (by simp at hk; omega)

/-- The induction hypothesis for a child that misses the row `x ∈ R`. -/
theorem IHBelow.child (IH : IHBelow ι κ (gsize A R C)) (h01 : ZeroOneOn A R C)
    (hC4 : C4FreeOn A R C) {R' : Finset ι} {C' : Finset κ} (hR : R' ⊆ R) (hC : C' ⊆ C) {x : ι}
    (hx : x ∈ R) (hx' : x ∉ R') : IHBound A R' C' (bPrime A R' C') :=
  IH A R' C' (gsize_lt hR hC (Or.inl fun e => hx' (e ▸ hx))) (h01.mono hR hC) (hC4.mono hR hC)

/-- **P7, odd threads, children without member components**: the one-level rows
(`thread_odd_rule_row`, `thread_one_rule_33`). -/
theorem step_odd_clean (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    (IH : IHBelow ι κ (gsize A R C)) (h : OddThreadIn A R C rs cs m)
    (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ cdeg A R (cs (m + 1)))
    (hnm₁ : ∀ Y ∈ comps A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs),
      ¬ IsMemberPart A Y.1 Y.2)
    (hnm₂ : ∀ Y ∈ comps A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs),
      ¬ IsMemberPart A Y.1 Y.2)
    (hcase : 1 ≤ m ∨ 4 ≤ cdeg A R (cs 0) ∨ 4 ≤ cdeg A R (cs (m + 1)) ∨
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
        degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0))
          (rdeg A C)).countP (fun d => 3 < d) ≤ 2) :
    IHBound A R C cStar := by
  set XR := R \ (Ico 0 (m + 1)).image rs with hXR
  have hXRs : XR ⊆ R := sdiff_subset
  have hC₁ : C \ (Ico 0 (m + 1)).image cs ⊆ C := sdiff_subset
  have hC₂ : C \ (Ico 1 (m + 2)).image cs ⊆ C := sdiff_subset
  have hr0 : rs 0 ∉ XR := fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 0 (m + 1) (by omega) (by omega))
  have hrm : rs m ∉ XR := fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 0 (m + 1) (by omega) (by omega))
  have hR0 : rs 0 ∈ R := h.mem_r 0 (by omega)
  have hIH₁ := IH.child h01 hC4 hXRs hC₁ hR0 hr0
  have hIH₂ := IH.child h01 hC4 hXRs hC₂ hR0 hr0
  -- the endpoints survive in the other child
  have hq₁ : cs (m + 1) ∈ C \ (Ico 0 (m + 1)).image cs :=
    mem_sdiff.mpr ⟨h.mem_c (m + 1) le_rfl, not_mem_image_Ico fun x _ hx e => by
      have := h.inj_c x (by omega) (m + 1) le_rfl e; omega⟩
  have hp₂ : cs 0 ∈ C \ (Ico 1 (m + 2)).image cs :=
    mem_sdiff.mpr ⟨h.mem_c 0 (by omega), not_mem_image_Ico fun x hx _ e => by
      have := h.inj_c x (by omega) 0 (by omega) e; omega⟩
  have hp₀del : cs 0 ∉ C \ (Ico 0 (m + 1)).image cs :=
    fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 0 (m + 1) le_rfl (by omega))
  have hqdel : cs (m + 1) ∉ C \ (Ico 1 (m + 2)).image cs :=
    fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 1 (m + 2) (by omega) (by omega))
  have hB₁ : bPrime A XR (C \ (Ico 0 (m + 1)).image cs) ≤ cb (cdeg A R (cs (m + 1)) ::
      degList (XR.filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C)) := by
    refine bPrime_le_cb_of_noMember hnm₁ _ ?_
    rintro ⟨d, hd, hd3⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · refine Or.inr ⟨cs (m + 1), hq₁, ?_⟩
      have := cdeg_succ_le_of_adj_out (A := A) (j := cs (m + 1)) hXRs (h.mem_r m le_rfl) hrm
        (by rw [h.e2 m le_rfl]; norm_num)
      omega
    · obtain ⟨i, hi, rfl⟩ := mem_degList.mp hd
      obtain ⟨hiX, hiA⟩ := mem_filter.mp hi
      refine Or.inl ⟨i, hiX, ?_⟩
      have := rdeg_succ_le_of_adj_out (A := A) hC₁ (h.mem_c 0 (by omega)) hp₀del hiA
      omega
  have hB₂ : bPrime A XR (C \ (Ico 1 (m + 2)).image cs) ≤ cb (cdeg A R (cs 0) ::
      degList (XR.filter (fun i => A i (cs (m + 1)) ≠ 0)) (rdeg A C)) := by
    refine bPrime_le_cb_of_noMember hnm₂ _ ?_
    rintro ⟨d, hd, hd3⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · refine Or.inr ⟨cs 0, hp₂, ?_⟩
      have := cdeg_succ_le_of_adj_out (A := A) (j := cs 0) hXRs hR0 hr0
        (by rw [h.e1 0 (by omega)]; norm_num)
      omega
    · obtain ⟨i, hi, rfl⟩ := mem_degList.mp hd
      obtain ⟨hiX, hiA⟩ := mem_filter.mp hi
      refine Or.inl ⟨i, hiX, ?_⟩
      have := rdeg_succ_le_of_adj_out (A := A) hC₂ (h.mem_c (m + 1) le_rfl) hqdel hiA
      omega
  by_cases hrow : 1 ≤ m ∨ 4 ≤ cdeg A R (cs 0) ∨ 4 ≤ cdeg A R (cs (m + 1))
  · exact thread_odd_rule_row h ha hb hrow hIH₁ hIH₂ hB₁ hB₂
  · push_neg at hrow
    obtain ⟨hm, h4a, h4b⟩ := hrow
    have hm0 : m = 0 := by omega
    subst hm0
    have hhigh : (degList (XR.filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
        degList (XR.filter (fun i => A i (cs (0 + 1)) ≠ 0)) (rdeg A C)).countP
          (fun d => 3 < d) ≤ 2 := by
      rcases hcase with h' | h' | h' | h'
      · omega
      · omega
      · omega
      · exact h'
    have e1 : cdeg A R (cs 1) = 3 := by
      have h1 : cdeg A R (cs 1) < 4 := h4b
      have h2 : 3 ≤ cdeg A R (cs 1) := hb
      omega
    exact thread_one_rule_33 h (by omega) e1 hhigh hIH₁ hIH₂ hB₁ hB₂

/-- **P7, even threads, children without member components**: the one-level rows
(`thread_even_rule_row`, `thread_even_rule_adj`, `thread_two_rule_33_low`). -/
theorem step_even_clean (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    (IH : IHBelow ι κ (gsize A R C)) (h : EvenThreadIn A R C rs cs m)
    (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m))
    (hnm₁ : ∀ Y ∈ comps A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs),
      ¬ IsMemberPart A Y.1 Y.2)
    (hnm₂ : ∀ Y ∈ comps A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs),
      ¬ IsMemberPart A Y.1 Y.2)
    (hcase : 2 ≤ m ∨ 4 ≤ cdeg A R (cs 0) ∨ 4 ≤ rdeg A C (rs m) ∨
      ∃ d ∈ degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0))
          (rdeg A C) ++
        degList ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)) (cdeg A R),
        d ≤ 3) :
    IHBound A R C cStar := by
  have hm1 := h.one_le
  have hR₁ : R \ (Ico 0 m).image rs ⊆ R := sdiff_subset
  have hR₂ : R \ (Ico 0 (m + 1)).image rs ⊆ R := sdiff_subset
  have hC₁ : C \ (Ico 1 (m + 1)).image cs ⊆ C := sdiff_subset
  have hC₂ : C \ (Ico 0 (m + 1)).image cs ⊆ C := sdiff_subset
  have hR0 : rs 0 ∈ R := h.mem_r 0 (by omega)
  have hr0₁ : rs 0 ∉ R \ (Ico 0 m).image rs :=
    fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 0 m le_rfl (by omega))
  have hr0₂ : rs 0 ∉ R \ (Ico 0 (m + 1)).image rs :=
    fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 0 (m + 1) le_rfl (by omega))
  have hrm₂ : rs m ∉ R \ (Ico 0 (m + 1)).image rs :=
    fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 0 (m + 1) (by omega) (by omega))
  have hIH₁ := IH.child h01 hC4 hR₁ hC₁ hR0 hr0₁
  have hIH₂ := IH.child h01 hC4 hR₂ hC₂ hR0 hr0₂
  -- the ends survive in `H - P`
  have hp₁ : cs 0 ∈ C \ (Ico 1 (m + 1)).image cs :=
    mem_sdiff.mpr ⟨h.mem_c 0 (by omega), not_mem_image_Ico fun x hx _ e => by
      have := h.inj_c x (by omega) 0 (by omega) e; omega⟩
  have hq₁ : rs m ∈ R \ (Ico 0 m).image rs :=
    mem_sdiff.mpr ⟨h.mem_r m le_rfl, not_mem_image_Ico fun x _ hx e => by
      have := h.inj_r x (by omega) m le_rfl e; omega⟩
  have hcm₁ : cs m ∉ C \ (Ico 1 (m + 1)).image cs :=
    fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 1 (m + 1) (by omega) (by omega))
  have hp₀₂ : cs 0 ∉ C \ (Ico 0 (m + 1)).image cs :=
    fun hh => (mem_sdiff.mp hh).2 (mem_image_Ico 0 (m + 1) le_rfl (by omega))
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
  have hB₂ : bPrime A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) ≤
      cb (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
        degList ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)) (cdeg A R)) := by
    refine bPrime_le_cb_of_noMember hnm₂ _ ?_
    rintro ⟨d, hd, hd3⟩
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨i, hi, rfl⟩ := mem_degList.mp hd
      obtain ⟨hiX, hiA⟩ := mem_filter.mp hi
      refine Or.inl ⟨i, hiX, ?_⟩
      have := rdeg_succ_le_of_adj_out (A := A) hC₂ (h.mem_c 0 (by omega)) hp₀₂ hiA
      omega
    · obtain ⟨j, hj, rfl⟩ := mem_degList.mp hd
      obtain ⟨hjX, hjA⟩ := mem_filter.mp hj
      refine Or.inr ⟨j, hjX, ?_⟩
      have := cdeg_succ_le_of_adj_out (A := A) hR₂ (h.mem_r m le_rfl) hrm₂ hjA
      omega
  by_cases hadj : A (rs m) (cs 0) = 0
  · by_cases hrow : 2 ≤ m ∨ 4 ≤ cdeg A R (cs 0) ∨ 4 ≤ rdeg A C (rs m)
    · exact thread_even_rule_row h hadj ha hb hrow hIH₁ hIH₂ hB₁ hB₂
    · push_neg at hrow
      obtain ⟨hm, h4a, h4b⟩ := hrow
      have hm1' : m = 1 := by omega
      subst hm1'
      have hlow : ∃ d ∈ degList ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0))
            (rdeg A C) ++
          degList ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) (cdeg A R),
          d ≤ 3 := by
        rcases hcase with h' | h' | h' | h'
        · omega
        · omega
        · omega
        · exact h'
      exact thread_two_rule_33_low h hadj (by omega) (by omega) hlow hIH₁ hIH₂ hB₁ hB₂
  · -- adjacent ends: `L = 2` would close a `C₄`
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1' : m = 1 := by omega
      subst hm1'
      have hne_r : rs 0 ≠ rs 1 := fun e => by have := h.inj_r 0 (by omega) 1 le_rfl e; omega
      have hne_c : cs 0 ≠ cs 1 := fun e => by have := h.inj_c 0 (by omega) 1 le_rfl e; omega
      rcases hC4 (rs 0) hR0 (rs 1) (h.mem_r 1 le_rfl) hne_r (cs 0) (h.mem_c 0 (by omega))
        (cs 1) (h.mem_c 1 le_rfl) hne_c with e | e | e | e
      · rw [h.e1 0 (by omega)] at e; exact absurd e one_ne_zero
      · rw [h.e2 0 (by omega)] at e; exact absurd e one_ne_zero
      · exact hadj e
      · rw [h.e1 1 le_rfl] at e; exact absurd e one_ne_zero
    exact thread_even_rule_adj h hadj hm2 ha hb hIH₁ hIH₂ hB₁ hB₂

end Clean

/-! ### The residual hypotheses and the reduction -/

/-- **The odd-thread residual of P6/P7**: an odd thread (ends `p₀ = cs 0`, `q = cs (m+1)` of
degree `≥ 3`) in a bridgeless graph without P4\* configurations, such that a child `H - P - p₀` or
`H - P - q` has a member component, or `L = 1`, both ends have degree 3 and at least three of the
four outer neighbours have degree `≥ 4` (T1). -/
def C1OddRes (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → C4FreeOn A R C →
    IsConn A R C → ¬ IsMemberPart A R C → IHBelow ι κ (gsize A R C) →
    (∀ v ∈ vset R C, 2 ≤ vdeg A R C v) → ¬ HasBridge A R C → ¬ HasP4 A R C →
    ¬ HasP4 (fun j i => A i j) C R →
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
            (rdeg A C)).countP (fun d => 3 < d))) →
    IHBound A R C cStar

/-- **The even-thread residual of P6/P7**: an even thread (ends `p₀ = cs 0`, `q = rs m` of degree
`≥ 3`) in a bridgeless graph without P4\* configurations, such that a child `H - P` or
`H - P - p₀ - q` has a member component, or `L = 2`, the ends are not adjacent, both have degree
3 and all four outer neighbours have degree `≥ 4` (T2). -/
def C1EvenRes (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → C4FreeOn A R C →
    IsConn A R C → ¬ IsMemberPart A R C → IHBelow ι κ (gsize A R C) →
    (∀ v ∈ vset R C, 2 ≤ vdeg A R C v) → ¬ HasBridge A R C → ¬ HasP4 A R C →
    ¬ HasP4 (fun j i => A i j) C R →
    ∀ (rs : ℕ → ι) (cs : ℕ → κ) (m : ℕ), EvenThreadIn A R C rs cs m →
    3 ≤ cdeg A R (cs 0) → 3 ≤ rdeg A C (rs m) →
    ((∃ Y ∈ comps A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs),
        IsMemberPart A Y.1 Y.2) ∨
      (∃ Y ∈ comps A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs),
        IsMemberPart A Y.1 Y.2) ∨
      (m = 1 ∧ A (rs m) (cs 0) = 0 ∧ cdeg A R (cs 0) = 3 ∧ rdeg A C (rs m) = 3 ∧
        ∀ d ∈ degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0))
            (rdeg A C) ++
          degList ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)) (cdeg A R),
          4 ≤ d)) →
    IHBound A R C cStar

/-- `C1NoCutStep` in one orientation: the thread lies in `H` itself. -/
def C1NoCutOne (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → C4FreeOn A R C →
    IsConn A R C → ¬ IsMemberPart A R C → IHBelow ι κ (gsize A R C) →
    (∀ v ∈ vset R C, 2 ≤ vdeg A R C v) → ¬ HasBridge A R C → ¬ HasP4 A R C →
    ¬ HasP4 (fun j i => A i j) C R → C1Thr A R C → IHBound A R C cStar

section Reduce

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- **The two orientations**: a thread in `Hᵀ` is handled in the transposed graph. -/
theorem c1NoCutStep_of_one (h : C1NoCutOne ι κ) (hT : C1NoCutOne κ ι) : C1NoCutStep ι κ := by
  intro A R C h01 hC4 hconn hnm IH hmin hnb hp hpT hth
  rcases hth with hth | hth
  · exact h A R C h01 hC4 hconn hnm IH hmin hnb hp hpT hth
  · exact IHBound_transpose.1 (hT (fun j i => A i j) C R h01.transpose hC4.transpose
      hconn.transpose (fun h' => hnm (isMemberPart_transpose.1 h'))
      (by rw [gsize_transpose]; exact IH.transpose) (hmin_transpose hmin)
      (fun h' => hnb (hasBridge_transpose.1 h')) hpT hp hth)

/-- **P7 with the one-level rows reduces one orientation to the two residuals.** -/
theorem c1NoCutOne_of_res (hO : C1OddRes ι κ) (hE : C1EvenRes ι κ) : C1NoCutOne ι κ := by
  intro A R C h01 hC4 hconn hnm IH hmin hnb hp hpT hth
  cases hth with
  | odd rs cs m h ha hb =>
    by_cases hres : (∃ Y ∈ comps A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs),
        IsMemberPart A Y.1 Y.2) ∨
      (∃ Y ∈ comps A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs),
        IsMemberPart A Y.1 Y.2) ∨
      (m = 0 ∧ cdeg A R (cs 0) = 3 ∧ cdeg A R (cs (m + 1)) = 3 ∧
        2 < (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0))
            (rdeg A C) ++
          degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0))
            (rdeg A C)).countP (fun d => 3 < d))
    · exact hO A R C h01 hC4 hconn hnm IH hmin hnb hp hpT rs cs m h ha hb hres
    · push_neg at hres
      obtain ⟨h₁, h₂, h₃⟩ := hres
      refine step_odd_clean h01 hC4 IH h ha hb h₁ h₂ ?_
      by_cases hm : 1 ≤ m
      · exact Or.inl hm
      by_cases h4a : 4 ≤ cdeg A R (cs 0)
      · exact Or.inr (Or.inl h4a)
      by_cases h4b : 4 ≤ cdeg A R (cs (m + 1))
      · exact Or.inr (Or.inr (Or.inl h4b))
      exact Or.inr (Or.inr (Or.inr (h₃ (by omega) (by omega) (by omega))))
  | even rs cs m h ha hb =>
    by_cases hres : (∃ Y ∈ comps A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs),
        IsMemberPart A Y.1 Y.2) ∨
      (∃ Y ∈ comps A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs),
        IsMemberPart A Y.1 Y.2) ∨
      (m = 1 ∧ A (rs m) (cs 0) = 0 ∧ cdeg A R (cs 0) = 3 ∧ rdeg A C (rs m) = 3 ∧
        ∀ d ∈ degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0))
            (rdeg A C) ++
          degList ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)) (cdeg A R),
          4 ≤ d)
    · exact hE A R C h01 hC4 hconn hnm IH hmin hnb hp hpT rs cs m h ha hb hres
    · push_neg at hres
      obtain ⟨h₁, h₂, h₃⟩ := hres
      refine step_even_clean h01 hC4 IH h ha hb h₁ h₂ ?_
      by_cases hm : 2 ≤ m
      · exact Or.inl hm
      by_cases h4a : 4 ≤ cdeg A R (cs 0)
      · exact Or.inr (Or.inl h4a)
      by_cases h4b : 4 ≤ rdeg A C (rs m)
      · exact Or.inr (Or.inr (Or.inl h4b))
      by_cases hadj : A (rs m) (cs 0) = 0
      · obtain ⟨d, hd, hd4⟩ := h₃ (by have := h.one_le; omega) hadj (by omega) (by omega)
        exact Or.inr (Or.inr (Or.inr ⟨d, hd, by omega⟩))
      · -- adjacent ends: `step_even_clean` does not use `hcase`; any disjunct will do
        exact Or.inr (Or.inr (Or.inr (by
          exfalso
          have hm1 : m = 1 := by have := h.one_le; omega
          subst hm1
          have hR0 : rs 0 ∈ R := h.mem_r 0 (by omega)
          have hne_r : rs 0 ≠ rs 1 := fun e => by
            have := h.inj_r 0 (by omega) 1 le_rfl e; omega
          have hne_c : cs 0 ≠ cs 1 := fun e => by
            have := h.inj_c 0 (by omega) 1 le_rfl e; omega
          rcases hC4 (rs 0) hR0 (rs 1) (h.mem_r 1 le_rfl) hne_r (cs 0) (h.mem_c 0 (by omega))
            (cs 1) (h.mem_c 1 le_rfl) hne_c with e | e | e | e
          · rw [h.e1 0 (by omega)] at e; exact absurd e one_ne_zero
          · rw [h.e2 0 (by omega)] at e; exact absurd e one_ne_zero
          · exact hadj e
          · rw [h.e1 1 le_rfl] at e; exact absurd e one_ne_zero)))

end Reduce

/-! ### T2 for children and inner grandchildren without member components -/

section T2

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ}

/-- **T2 in the induction** (`t2_rule`, `≤ 0.90595 c*`): `L = 2`, ends of degree 3 not adjacent,
all four outer neighbours of degree `≥ 4`; the children `H - P`, `H - P - p₀ - q` and the two
inner grandchildren `H - P - p₀ - u` (`u` an outer neighbour of `p₀`) have no member components. -/
theorem step_t2_clean (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    (IH : IHBelow ι κ (gsize A R C)) (h : EvenThreadIn A R C rs cs 1)
    (hadj : A (rs 1) (cs 0) = 0) (ha : cdeg A R (cs 0) = 3) (hb : rdeg A C (rs 1) = 3)
    (hhigh : ∀ d ∈ degList ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0))
        (rdeg A C) ++
      degList ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) (cdeg A R), 4 ≤ d)
    (hnm₁ : ∀ Y ∈ comps A (R.erase (rs 0)) (C.erase (cs 1)), ¬ IsMemberPart A Y.1 Y.2)
    (hnm₂ : ∀ Y ∈ comps A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs),
      ¬ IsMemberPart A Y.1 Y.2)
    (hnmG : ∀ u ∈ (R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0),
      ∀ Y ∈ comps A ((R.erase (rs 0)).erase u) ((C.erase (cs 1)).erase (cs 0)),
        ¬ IsMemberPart A Y.1 Y.2) :
    IHBound A R C cStar := by
  have hR0 : rs 0 ∈ R := h.mem_r 0 (by omega)
  have hR1 : rs 1 ∈ R := h.mem_r 1 le_rfl
  have hC0 : cs 0 ∈ C := h.mem_c 0 (by omega)
  have hC1 : cs 1 ∈ C := h.mem_c 1 le_rfl
  have hr10 : rs 1 ≠ rs 0 := fun e => by have := h.inj_r 1 le_rfl 0 (by omega) e; omega
  have hc01 : cs 0 ≠ cs 1 := fun e => by have := h.inj_c 0 (by omega) 1 le_rfl e; omega
  have hr1img : rs 1 ∈ (Ico 0 2).image rs := mem_image_Ico 0 2 (by omega) (by omega)
  have hr0img : rs 0 ∈ (Ico 0 2).image rs := mem_image_Ico 0 2 (by omega) (by omega)
  -- the outer neighbours
  have hc₀ : ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)).card = 2 := by
    have := h.card_N₀ hadj; rw [ha] at this; exact this
  have hcq : ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)).card = 2 := by
    have := h.card_Nq hadj; rw [hb] at this; exact this
  obtain ⟨u₀, u₁, hu, hN₀⟩ := card_eq_two.mp hc₀
  obtain ⟨w₀, w₁, hw, hNq⟩ := card_eq_two.mp hcq
  have hmemN₀ : ∀ u ∈ ({u₀, u₁} : Finset ι), u ∈ R \ (Ico 0 2).image rs ∧ A u (cs 0) = 1 := by
    intro u hu'
    rw [← hN₀] at hu'
    obtain ⟨hu1, hu2⟩ := mem_filter.mp hu'
    exact ⟨hu1, by have := h01 u (mem_sdiff.mp hu1).1 (cs 0) hC0; omega⟩
  have hdeg₀ : ∀ u ∈ ({u₀, u₁} : Finset ι), 4 ≤ rdeg A C u := fun u hu' =>
    hhigh _ (List.mem_append_left _ (mem_degList.mpr ⟨u, by rw [hN₀]; exact hu', rfl⟩))
  have hdegq : ∀ w ∈ ({w₀, w₁} : Finset κ), 4 ≤ cdeg A R w := fun w hw' =>
    hhigh _ (List.mem_append_right _ (mem_degList.mpr ⟨w, by rw [hNq]; exact hw', rfl⟩))
  have mu₀ : u₀ ∈ ({u₀, u₁} : Finset ι) := by simp
  have mu₁ : u₁ ∈ ({u₀, u₁} : Finset ι) := by simp
  -- children
  have hX₁R : R.erase (rs 0) ⊆ R := erase_subset _ _
  have hX₁C : C.erase (cs 1) ⊆ C := erase_subset _ _
  have hIH₁ := IH.child h01 hC4 hX₁R hX₁C hR0 (not_mem_erase _ _)
  have hB₁ : bPrime A (R.erase (rs 0)) (C.erase (cs 1)) ≤ cStar := by
    refine bPrime_le_cStar_of_noMember hnm₁ (Or.inr ⟨cs 0, mem_erase.mpr ⟨hc01, hC0⟩, ?_⟩)
    have := cdeg_succ_le_of_adj_out (A := A) (j := cs 0) hX₁R hR0 (not_mem_erase _ _)
      (by rw [h.e1 0 (by omega)]; norm_num)
    omega
  have hX₂R : R \ (Ico 0 2).image rs ⊆ R := sdiff_subset
  have hX₂C : C \ (Ico 0 2).image cs ⊆ C := sdiff_subset
  have hIH₂ := IH.child h01 hC4 hX₂R hX₂C hR0 (fun hh => (mem_sdiff.mp hh).2 hr0img)
  have hB₂ : bPrime A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs) ≤
      cb [rdeg A C u₀, rdeg A C u₁, cdeg A R w₀, cdeg A R w₁] := by
    rw [cb_eq_one_of]
    · exact bPrime_le_one_of_noMember hnm₂
    · intro d hd
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact hdeg₀ u₀ mu₀
      · exact hdeg₀ u₁ mu₁
      · exact hdegq w₀ (by simp)
      · exact hdegq w₁ (by simp)
  -- inner grandchildren
  have hG : ∀ u ∈ ({u₀, u₁} : Finset ι),
      IHBound A ((R.erase (rs 0)).erase u) ((C.erase (cs 1)).erase (cs 0))
        (bPrime A ((R.erase (rs 0)).erase u) ((C.erase (cs 1)).erase (cs 0))) ∧
      bPrime A ((R.erase (rs 0)).erase u) ((C.erase (cs 1)).erase (cs 0)) ≤ cStar := by
    intro u hu'
    obtain ⟨huX, _⟩ := hmemN₀ u hu'
    have hGR : (R.erase (rs 0)).erase u ⊆ R := (erase_subset _ _).trans hX₁R
    have hGC : (C.erase (cs 1)).erase (cs 0) ⊆ C := (erase_subset _ _).trans hX₁C
    refine ⟨IH.child h01 hC4 hGR hGC hR0 (fun hh => not_mem_erase _ _ (mem_of_mem_erase hh)), ?_⟩
    refine bPrime_le_cStar_of_noMember (hnmG u (by rw [hN₀]; exact hu'))
      (Or.inl ⟨rs 1, ?_, ?_⟩)
    · refine mem_erase.mpr ⟨fun e => (mem_sdiff.mp huX).2 (e ▸ hr1img), mem_erase.mpr ⟨hr10, hR1⟩⟩
    · have := rdeg_succ_le_of_adj_out (A := A) (i := rs 1) hGC hC1
        (fun hh => not_mem_erase _ _ (mem_of_mem_erase hh)) (by rw [h.e1 1 le_rfl]; norm_num)
      omega
  refine (t2_rule h hadj hu hw hN₀ hNq (hmemN₀ u₀ mu₀).2 (hmemN₀ u₁ mu₁).2 (hdeg₀ u₀ mu₀)
    (hdeg₀ u₁ mu₁) (hdegq w₀ (by simp)) (hdegq w₁ (by simp)) hIH₁ hB₁ hIH₂ hB₂
    (hG u₀ mu₀).1 (hG u₁ mu₁).1 ((hG u₀ mu₀).2.trans (cStar_le_cb _))
    ((hG u₁ mu₁).2.trans (cStar_le_cb _))).mono ?_
  have := cStar_pos
  nlinarith

end T2

/-- **The even-thread residual after T2**: as `C1EvenRes`, but in the T2 configuration an inner
grandchild `H - P - p₀ - u` (`u` an outer neighbour of `p₀`) has a member component. -/
def C1EvenRes2 (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → C4FreeOn A R C →
    IsConn A R C → ¬ IsMemberPart A R C → IHBelow ι κ (gsize A R C) →
    (∀ v ∈ vset R C, 2 ≤ vdeg A R C v) → ¬ HasBridge A R C → ¬ HasP4 A R C →
    ¬ HasP4 (fun j i => A i j) C R →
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

/-- **T2 reduces `C1EvenRes` to `C1EvenRes2`.** -/
theorem c1EvenRes_of_res2 {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (h : C1EvenRes2 ι κ) :
    C1EvenRes ι κ := by
  intro A R C h01 hC4 hconn hnm IH hmin hnb hp hpT rs cs m ht ha hb hres
  have go := h A R C h01 hC4 hconn hnm IH hmin hnb hp hpT rs cs m ht ha hb
  rcases hres with h1 | h2 | ⟨hm, hadj, ha3, hb3, hhigh⟩
  · exact go (Or.inl h1)
  · exact go (Or.inr (Or.inl h2))
  by_cases hX : (∃ Y ∈ comps A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs),
        IsMemberPart A Y.1 Y.2) ∨
      (∃ Y ∈ comps A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs),
        IsMemberPart A Y.1 Y.2)
  · rcases hX with h1 | h2
    · exact go (Or.inl h1)
    · exact go (Or.inr (Or.inl h2))
  by_cases hG : ∃ u ∈ (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0),
      ∃ Y ∈ comps A ((R.erase (rs 0)).erase u) ((C.erase (cs m)).erase (cs 0)),
        IsMemberPart A Y.1 Y.2
  · exact go (Or.inr (Or.inr ⟨hm, hadj, ha3, hb3, hhigh, hG⟩))
  push_neg at hX hG
  subst hm
  have e1 : R \ (Ico 0 1).image rs = R.erase (rs 0) := sdiff_image_Ico_succ R rs 0
  have e2 : C \ (Ico 1 2).image cs = C.erase (cs 1) := sdiff_image_Ico_succ C cs 1
  have hnm₁ : ∀ Y ∈ comps A (R.erase (rs 0)) (C.erase (cs 1)), ¬ IsMemberPart A Y.1 Y.2 := by
    have := hX.1; rw [show (Ico 0 1).image rs = (Ico 0 1).image rs from rfl] at this
    intro Y hY; exact this Y (by rw [e1, e2]; exact hY)
  exact step_t2_clean h01 hC4 IH ht hadj ha3 hb3 hhigh hnm₁ hX.2 hG

/-! ### T1 for children and inner grandchildren without member components -/

section T1

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ}

/-- The bound of a T1 inner grandchild `H - x - w - c₁ - c₂` without member components: every
listed row is adjacent to `c₁` or `c₂`, every listed column to `w`. -/
theorem grand_le_cb {x w : ι} {c₁ c₂ : κ} (hw : w ∈ R) (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (hnm : ∀ Y ∈ comps A ((R.erase x).erase w) ((C.erase c₁).erase c₂), ¬ IsMemberPart A Y.1 Y.2)
    (l : List ι) (hl : ∀ a ∈ l, a ∈ (R.erase x).erase w ∧ (A a c₁ ≠ 0 ∨ A a c₂ ≠ 0)) :
    bPrime A ((R.erase x).erase w) ((C.erase c₁).erase c₂) ≤
      cb (l.map (rdeg A C) ++
        degList (((C.erase c₁).erase c₂).filter (fun j => A w j ≠ 0)) (cdeg A R)) := by
  have hGR : (R.erase x).erase w ⊆ R := (erase_subset _ _).trans (erase_subset _ _)
  have hGC : (C.erase c₁).erase c₂ ⊆ C := (erase_subset _ _).trans (erase_subset _ _)
  refine bPrime_le_cb_of_noMember hnm _ ?_
  rintro ⟨d, hd, hd3⟩
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
    obtain ⟨haG, hadj⟩ := hl a ha
    refine Or.inl ⟨a, haG, ?_⟩
    rcases hadj with hA | hA
    · have := rdeg_succ_le_of_adj_out (A := A) (i := a) hGC hc₁
        (fun hh => not_mem_erase _ _ (mem_of_mem_erase hh)) hA
      omega
    · have := rdeg_succ_le_of_adj_out (A := A) (i := a) hGC hc₂ (not_mem_erase _ _) hA
      omega
  · obtain ⟨j, hj, rfl⟩ := mem_degList.mp hd
    obtain ⟨hjG, hjA⟩ := mem_filter.mp hj
    refine Or.inr ⟨j, hjG, ?_⟩
    have := cdeg_succ_le_of_adj_out (A := A) (j := j) hGR hw (not_mem_erase _ _) hjA
    omega

theorem countP_degList_pair {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) (f : α → ℕ)
    (p : ℕ → Bool) : (degList ({a, b} : Finset α) f).countP p = [f a, f b].countP p := by
  unfold degList
  have hperm : ((({a, b} : Finset α)).toList).Perm [a, b] := by
    have := Finset.toList_insert (s := ({b} : Finset α)) (a := a) (by simpa using hab)
    rwa [Finset.toList_singleton] at this
  exact (hperm.map f).countP_eq p

/-- **T1 in the induction** (`t1_rule`, `≤ 0.95986 c*`): `L = 1`, ends of degree 3, at least three
of the four outer neighbours of degree `≥ 4`; the children and the four inner grandchildren have no
member components. -/
theorem step_t1_clean (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    (IH : IHBelow ι κ (gsize A R C)) (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v)
    (h : OddThreadIn A R C rs cs 0) (ha : cdeg A R (cs 0) = 3) (hb : cdeg A R (cs 1) = 3)
    (hhigh : 2 < (degList ((R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
      degList ((R.erase (rs 0)).filter (fun i => A i (cs 1) ≠ 0)) (rdeg A C)).countP
        (fun d => 3 < d))
    (hnm₁ : ∀ Y ∈ comps A (R.erase (rs 0)) (C.erase (cs 0)), ¬ IsMemberPart A Y.1 Y.2)
    (hnm₂ : ∀ Y ∈ comps A (R.erase (rs 0)) (C.erase (cs 1)), ¬ IsMemberPart A Y.1 Y.2)
    (hnmG₁ : ∀ w ∈ (R.erase (rs 0)).filter (fun i => A i (cs 1) ≠ 0),
      ∀ Y ∈ comps A ((R.erase (rs 0)).erase w) ((C.erase (cs 0)).erase (cs 1)),
        ¬ IsMemberPart A Y.1 Y.2)
    (hnmG₂ : ∀ u ∈ (R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0),
      ∀ Y ∈ comps A ((R.erase (rs 0)).erase u) ((C.erase (cs 1)).erase (cs 0)),
        ¬ IsMemberPart A Y.1 Y.2) :
    IHBound A R C cStar := by
  have hx : rs 0 ∈ R := h.mem_r 0 le_rfl
  have hp : cs 0 ∈ C := h.mem_c 0 (by omega)
  have hq : cs 1 ∈ C := h.mem_c 1 le_rfl
  have hpq : cs 0 ≠ cs 1 := fun e => by have := h.inj_c 0 (by omega) 1 le_rfl e; omega
  have hxp : A (rs 0) (cs 0) ≠ 0 := by rw [h.e1 0 le_rfl]; norm_num
  have hxq : A (rs 0) (cs 1) ≠ 0 := by rw [h.e2 0 le_rfl]; norm_num
  have e0 : R \ (Ico 0 1).image rs = R.erase (rs 0) := sdiff_image_Ico_succ R rs 0
  have hc₀ : ((R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0)).card = 2 := by
    have := h.card_N₀; rw [ha] at this; rw [← e0]; exact this
  have hcq : ((R.erase (rs 0)).filter (fun i => A i (cs 1) ≠ 0)).card = 2 := by
    have := h.card_Nq; rw [hb] at this; rw [← e0]; exact this
  obtain ⟨u₀, u₁, hu, hN₀⟩ := card_eq_two.mp hc₀
  obtain ⟨w₀, w₁, hw, hNq⟩ := card_eq_two.mp hcq
  have memN₀ : ∀ u ∈ ({u₀, u₁} : Finset ι), u ∈ R.erase (rs 0) ∧ A u (cs 0) ≠ 0 := by
    intro u hu'; rw [← hN₀] at hu'; exact mem_filter.mp hu'
  have memNq : ∀ w ∈ ({w₀, w₁} : Finset ι), w ∈ R.erase (rs 0) ∧ A w (cs 1) ≠ 0 := by
    intro w hw'; rw [← hNq] at hw'; exact mem_filter.mp hw'
  have one : ∀ i ∈ R, ∀ j ∈ C, A i j ≠ 0 → A i j = 1 := fun i hi j hj hA => by
    have := h01 i hi j hj; omega
  have mu₀ : u₀ ∈ ({u₀, u₁} : Finset ι) := by simp
  have mu₁ : u₁ ∈ ({u₀, u₁} : Finset ι) := by simp
  have mw₀ : w₀ ∈ ({w₀, w₁} : Finset ι) := by simp
  have mw₁ : w₁ ∈ ({w₀, w₁} : Finset ι) := by simp
  have hR : ∀ i ∈ R.erase (rs 0), i ∈ R := fun i hi => mem_of_mem_erase hi
  -- the `w`'s are not adjacent to `p₀`, the `u`'s not to `q` (`C₄`)
  have hwp : ∀ w ∈ ({w₀, w₁} : Finset ι), A w (cs 0) = 0 := fun w hw' =>
    C4FreeOn.zero_of_common (hC4 := hC4) hx (hR w (memNq w hw').1)
      (Ne.symm (ne_of_mem_erase (memNq w hw').1)) hq hp hpq hxq (memNq w hw').2 hxp
  have huq : ∀ u ∈ ({u₀, u₁} : Finset ι), A u (cs 1) = 0 := fun u hu' =>
    C4FreeOn.zero_of_common (hC4 := hC4) hx (hR u (memN₀ u hu').1)
      (Ne.symm (ne_of_mem_erase (memN₀ u hu').1)) hp hq hpq.symm hxp (memN₀ u hu').2 hxq
  have hdeg2 : ∀ i ∈ R, 2 ≤ rdeg A C i := fun i hi => hmin (.inl i) (inl_mem_disjSum.mpr hi)
  -- the high count
  have hhigh' : 3 ≤ isHigh (rdeg A C u₀) + isHigh (rdeg A C u₁) + isHigh (rdeg A C w₀) +
      isHigh (rdeg A C w₁) := by
    rw [isHigh_sum_eq_countP, List.countP_append]
    rw [hN₀, hNq, List.countP_append, countP_degList_pair hu, countP_degList_pair hw] at hhigh
    omega
  -- children
  have hB₁ : bPrime A (R.erase (rs 0)) (C.erase (cs 0)) ≤ cStar := by
    refine bPrime_le_cStar_of_noMember hnm₁ (Or.inr ⟨cs 1, mem_erase.mpr ⟨hpq.symm, hq⟩, ?_⟩)
    have := cdeg_succ_le_of_adj_out (A := A) (j := cs 1) (erase_subset _ _) hx
      (not_mem_erase _ _) hxq
    omega
  have hB₂ : bPrime A (R.erase (rs 0)) (C.erase (cs 1)) ≤ cStar := by
    refine bPrime_le_cStar_of_noMember hnm₂ (Or.inr ⟨cs 0, mem_erase.mpr ⟨hpq, hp⟩, ?_⟩)
    have := cdeg_succ_le_of_adj_out (A := A) (j := cs 0) (erase_subset _ _) hx
      (not_mem_erase _ _) hxp
    omega
  have hsubG : ∀ (a : ι) (b c : κ), (R.erase (rs 0)).erase a ⊆ R ∧ (C.erase b).erase c ⊆ C :=
    fun _ _ _ => ⟨(erase_subset _ _).trans (erase_subset _ _),
      (erase_subset _ _).trans (erase_subset _ _)⟩
  have hxG : ∀ a : ι, rs 0 ∉ (R.erase (rs 0)).erase a :=
    fun _ hh => not_mem_erase _ _ (mem_of_mem_erase hh)
  have hne_uw : ∀ u ∈ ({u₀, u₁} : Finset ι), ∀ w ∈ ({w₀, w₁} : Finset ι), u ≠ w :=
    fun u hu' w hw' e => by have := huq u hu'; rw [e] at this; exact (memNq w hw').2 this
  have inG : ∀ a b, a ∈ R.erase (rs 0) → a ≠ b → a ∈ (R.erase (rs 0)).erase b :=
    fun a b ha hab => mem_erase.mpr ⟨hab, ha⟩
  refine (t1_rule h hu hw hN₀ hNq (one _ (hR _ (memN₀ u₀ mu₀).1) _ hp (memN₀ u₀ mu₀).2)
    (one _ (hR _ (memN₀ u₁ mu₁).1) _ hp (memN₀ u₁ mu₁).2)
    (one _ (hR _ (memNq w₀ mw₀).1) _ hq (memNq w₀ mw₀).2)
    (one _ (hR _ (memNq w₁ mw₁).1) _ hq (memNq w₁ mw₁).2) (hwp w₀ mw₀) (hwp w₁ mw₁)
    (hdeg2 _ (hR _ (memN₀ u₀ mu₀).1)) (hdeg2 _ (hR _ (memN₀ u₁ mu₁).1))
    (hdeg2 _ (hR _ (memNq w₀ mw₀).1)) (hdeg2 _ (hR _ (memNq w₁ mw₁).1)) hhigh'
    (IH.child h01 hC4 (erase_subset _ _) (erase_subset _ _) hx (not_mem_erase _ _)) hB₁
    (IH.child h01 hC4 (erase_subset _ _) (erase_subset _ _) hx (not_mem_erase _ _)) hB₂
    (IH.child h01 hC4 (hsubG w₀ (cs 0) (cs 1)).1 (hsubG w₀ (cs 0) (cs 1)).2 hx (hxG w₀))
    (IH.child h01 hC4 (hsubG w₁ (cs 0) (cs 1)).1 (hsubG w₁ (cs 0) (cs 1)).2 hx (hxG w₁))
    (IH.child h01 hC4 (hsubG u₀ (cs 1) (cs 0)).1 (hsubG u₀ (cs 1) (cs 0)).2 hx (hxG u₀))
    (IH.child h01 hC4 (hsubG u₁ (cs 1) (cs 0)).1 (hsubG u₁ (cs 1) (cs 0)).2 hx (hxG u₁))
    (grand_le_cb (hR _ (memNq w₀ mw₀).1) hp hq (hnmG₁ w₀ (by rw [hNq]; exact mw₀)) [u₀, u₁, w₁]
      (by
        intro a ha'
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha'
        rcases ha' with rfl | rfl | rfl
        · exact ⟨inG _ _ (memN₀ _ mu₀).1 (hne_uw _ mu₀ _ mw₀), Or.inl (memN₀ _ mu₀).2⟩
        · exact ⟨inG _ _ (memN₀ _ mu₁).1 (hne_uw _ mu₁ _ mw₀), Or.inl (memN₀ _ mu₁).2⟩
        · exact ⟨inG _ _ (memNq _ mw₁).1 (Ne.symm hw), Or.inr (memNq _ mw₁).2⟩))
    (grand_le_cb (hR _ (memNq w₁ mw₁).1) hp hq (hnmG₁ w₁ (by rw [hNq]; exact mw₁)) [u₀, u₁, w₀]
      (by
        intro a ha'
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha'
        rcases ha' with rfl | rfl | rfl
        · exact ⟨inG _ _ (memN₀ _ mu₀).1 (hne_uw _ mu₀ _ mw₁), Or.inl (memN₀ _ mu₀).2⟩
        · exact ⟨inG _ _ (memN₀ _ mu₁).1 (hne_uw _ mu₁ _ mw₁), Or.inl (memN₀ _ mu₁).2⟩
        · exact ⟨inG _ _ (memNq _ mw₀).1 hw, Or.inr (memNq _ mw₀).2⟩))
    (grand_le_cb (hR _ (memN₀ u₀ mu₀).1) hq hp (hnmG₂ u₀ (by rw [hN₀]; exact mu₀)) [w₀, w₁, u₁]
      (by
        intro a ha'
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha'
        rcases ha' with rfl | rfl | rfl
        · exact ⟨inG _ _ (memNq _ mw₀).1 (Ne.symm (hne_uw _ mu₀ _ mw₀)), Or.inl (memNq _ mw₀).2⟩
        · exact ⟨inG _ _ (memNq _ mw₁).1 (Ne.symm (hne_uw _ mu₀ _ mw₁)), Or.inl (memNq _ mw₁).2⟩
        · exact ⟨inG _ _ (memN₀ _ mu₁).1 (Ne.symm hu), Or.inr (memN₀ _ mu₁).2⟩))
    (grand_le_cb (hR _ (memN₀ u₁ mu₁).1) hq hp (hnmG₂ u₁ (by rw [hN₀]; exact mu₁)) [w₀, w₁, u₀]
      (by
        intro a ha'
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha'
        rcases ha' with rfl | rfl | rfl
        · exact ⟨inG _ _ (memNq _ mw₀).1 (Ne.symm (hne_uw _ mu₁ _ mw₀)), Or.inl (memNq _ mw₀).2⟩
        · exact ⟨inG _ _ (memNq _ mw₁).1 (Ne.symm (hne_uw _ mu₁ _ mw₁)), Or.inl (memNq _ mw₁).2⟩
        · exact ⟨inG _ _ (memN₀ _ mu₀).1 hu, Or.inr (memN₀ _ mu₀).2⟩))).mono ?_
  have := cStar_pos
  nlinarith

end T1

/-- **The odd-thread residual after T1**: as `C1OddRes`, but in the T1 configuration an inner
grandchild (`H - x - p₀ - q - w`, `w` an outer neighbour of `q`, or `H - x - q - p₀ - u`, `u` an
outer neighbour of `p₀`) has a member component. -/
def C1OddRes2 (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] : Prop :=
  ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → C4FreeOn A R C →
    IsConn A R C → ¬ IsMemberPart A R C → IHBelow ι κ (gsize A R C) →
    (∀ v ∈ vset R C, 2 ≤ vdeg A R C v) → ¬ HasBridge A R C → ¬ HasP4 A R C →
    ¬ HasP4 (fun j i => A i j) C R →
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

/-- **T1 reduces `C1OddRes` to `C1OddRes2`.** -/
theorem c1OddRes_of_res2 {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (h : C1OddRes2 ι κ) :
    C1OddRes ι κ := by
  intro A R C h01 hC4 hconn hnm IH hmin hnb hp hpT rs cs m ht ha hb hres
  have go := h A R C h01 hC4 hconn hnm IH hmin hnb hp hpT rs cs m ht ha hb
  rcases hres with h1 | h2 | ⟨hm, ha3, hb3, hhigh⟩
  · exact go (Or.inl h1)
  · exact go (Or.inr (Or.inl h2))
  by_cases hX : (∃ Y ∈ comps A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs),
        IsMemberPart A Y.1 Y.2) ∨
      (∃ Y ∈ comps A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs),
        IsMemberPart A Y.1 Y.2)
  · rcases hX with h1 | h2
    · exact go (Or.inl h1)
    · exact go (Or.inr (Or.inl h2))
  by_cases hG : (∃ w ∈ (R.erase (rs 0)).filter (fun i => A i (cs (m + 1)) ≠ 0),
        ∃ Y ∈ comps A ((R.erase (rs 0)).erase w) ((C.erase (cs 0)).erase (cs (m + 1))),
          IsMemberPart A Y.1 Y.2) ∨
      (∃ u ∈ (R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0),
        ∃ Y ∈ comps A ((R.erase (rs 0)).erase u) ((C.erase (cs (m + 1))).erase (cs 0)),
          IsMemberPart A Y.1 Y.2)
  · exact go (Or.inr (Or.inr ⟨hm, ha3, hb3, hhigh, hG⟩))
  push_neg at hX hG
  subst hm
  have e0 : R \ (Ico 0 1).image rs = R.erase (rs 0) := sdiff_image_Ico_succ R rs 0
  have e1 : C \ (Ico 0 1).image cs = C.erase (cs 0) := sdiff_image_Ico_succ C cs 0
  have e2 : C \ (Ico 1 2).image cs = C.erase (cs 1) := sdiff_image_Ico_succ C cs 1
  have hnm₁ : ∀ Y ∈ comps A (R.erase (rs 0)) (C.erase (cs 0)), ¬ IsMemberPart A Y.1 Y.2 :=
    fun Y hY => hX.1 Y (by rw [e0, e1]; exact hY)
  have hnm₂ : ∀ Y ∈ comps A (R.erase (rs 0)) (C.erase (cs 1)), ¬ IsMemberPart A Y.1 Y.2 :=
    fun Y hY => hX.2 Y (by rw [e0, e2]; exact hY)
  have hhigh' : 2 < (degList ((R.erase (rs 0)).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
      degList ((R.erase (rs 0)).filter (fun i => A i (cs 1) ≠ 0)) (rdeg A C)).countP
        (fun d => 3 < d) := by
    rw [← e0]; exact hhigh
  exact step_t1_clean h01 hC4 IH hmin ht ha3 hb3 hhigh' hnm₁ hnm₂ hG.1 hG.2

/-- **Theorem A from the two residual 𝒞₁ cases** (member components in a P7 child, T1, T2). -/
theorem theoremA_of_res
    (hO : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1OddRes ι κ)
    (hE : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1EvenRes ι κ) : TheoremA :=
  theoremA_of_noCut' fun ι κ _ _ =>
    c1NoCutStep_of_one (c1NoCutOne_of_res (hO ι κ) (hE ι κ)) (c1NoCutOne_of_res (hO κ ι) (hE κ ι))

/-- **Theorem A after T2**: from `C1OddRes` and `C1EvenRes2`. -/
theorem theoremA_of_res2
    (hO : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1OddRes ι κ)
    (hE : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1EvenRes2 ι κ) : TheoremA :=
  theoremA_of_res hO fun ι κ _ _ => c1EvenRes_of_res2 (hE ι κ)

end ABW

namespace ABW

/-- **Theorem A after T1 and T2**: from `C1OddRes2` and `C1EvenRes2` (a P7 child, or a T1/T2 inner
grandchild, with a member component). -/
theorem theoremA_of_res2'
    (hO : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1OddRes2 ι κ)
    (hE : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1EvenRes2 ι κ) : TheoremA :=
  theoremA_of_res2 (fun ι κ _ _ => c1OddRes_of_res2 (hO ι κ)) hE

end ABW
