import ABWStepOdd

/-!
# Milestone 7: even threads in 2-connected graphs

An even thread `p₀ = cs 0 - rs 0 - ⋯ - cs m - rs m = q` (`L = 2m`) has children `X₁ = H - P` and
`X₂ = H - P - p₀ - q`. In a 2-connected graph:

* `X₁` is connected (`EvenThreadIn.conn₁`), and every component of `X₂` has a row adjacent to
  `p₀` and a column adjacent to `q` (`EvenThreadIn.comp₂_attach`);
* the boundary of `X₂` consists of the edges at `p₀` and `q` (`EvenThreadIn.card_edgeBdry₂`), so
  `b′(X₂) ≤ hE^k` with `2k ≤ |N₀| + |N_q|` (`EvenThreadIn.bPrime₂_le`).

**The margin for `L ≥ 4`** (`thread_even_rule_multi`, adjacent ends or not): with `B₁ ≤ cb` and
`L ≥ 4`, or `B₁ ≤ hE` and `L ≥ 6`, and `B₂ ≤ hE^k`, `pm(H) ≤ c* Ψ(H)`. The child term is at most
`θ₀^{n+t} hE^k` with `n = |N₀| + |N_q| ≥ 2k`, `t = (a - 3) + (b - 3)`, which is `≤ θ₀² hE`
always and `≤ θ₀⁶ hE²` when both ends have degree `≥ 4` (`pow_hE_le_one_mul`, `pow_hE_le_six`).
The three numeric rows are `ex_multi_low` (`0.96015 c*`), `ex_multi_high` (`0.91904 c*`),
`ex_multi_long` (`0.90946 c*`).

**Frames.** `L = 2` with `X₁` a member (`thread1_closure_real`), `L = 4` with `X₁` a member and
`L = 2` with `X₂` a connected member (`path_closure_real`): `EvenThreadIn.frame₁_two`,
`frame₁_four`, `frame₂_two`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

/-! ### Connectivity -/

section EvenConn

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ} {m : ℕ}

/-- A closed part of `X₂ = H - P - p₀ - q` is attached to the rest of `H` only through `p₀` and
`q`. -/
theorem EvenThreadIn.closed_attach (h : EvenThreadIn A R C rs cs m) {Rz : Finset ι}
    {Cz : Finset κ}
    (hpart : ClosedPart A (R \ (Ico 0 (m + 1)).image rs) Rz (C \ (Ico 0 (m + 1)).image cs) Cz) :
    (∀ z ∈ Rz, ∀ j ∈ C, A z j ≠ 0 → j ∈ Cz ∨ j = cs 0) ∧
      (∀ j ∈ Cz, ∀ i ∈ R, A i j ≠ 0 → i ∈ Rz ∨ i = rs m) := by
  refine ⟨fun z hz j hj hA => ?_, fun j hj i hi hA => ?_⟩
  · have hzR := hpart.subR hz
    by_cases hjt : j ∈ (Ico 0 (m + 1)).image cs
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hjt
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · exact Or.inr rfl
      · exfalso
        rcases h.col k hk1 (by simp at hk; omega) z (mem_sdiff.mp hzR).1 hA with e | e
        · exact (mem_sdiff.mp hzR).2 (mem_image.mpr ⟨k - 1, by simp at hk ⊢; omega, e.symm⟩)
        · exact (mem_sdiff.mp hzR).2 (mem_image.mpr ⟨k, by simp at hk ⊢; omega, e.symm⟩)
    · exact Or.inl (hpart.closedR z hz j (mem_sdiff.mpr ⟨hj, hjt⟩) hA)
  · have hjC := hpart.subC hj
    by_cases hit : i ∈ (Ico 0 (m + 1)).image rs
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hit
      rcases Nat.lt_or_ge k m with hlt | hge
      · exfalso
        rcases h.row k hlt j (mem_sdiff.mp hjC).1 hA with e | e
        · exact (mem_sdiff.mp hjC).2 (e ▸ mem_image.mpr ⟨k, by simp; omega, rfl⟩)
        · exact (mem_sdiff.mp hjC).2 (e ▸ mem_image.mpr ⟨k + 1, by simp; omega, rfl⟩)
      · exact Or.inr (by rw [show k = m by simp at hk; omega])
    · exact Or.inl (hpart.closedC j hj i (mem_sdiff.mpr ⟨hi, hit⟩) hA)

/-- **In a 2-connected graph every component of `H - P - p₀ - q` is attached to both ends.** -/
theorem EvenThreadIn.comp₂_attach (h : EvenThreadIn A R C rs cs m)
    (hncv : ¬ HasCutVertex A R C) {Y : Finset ι × Finset κ}
    (hY : Y ∈ comps A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs)) :
    (∃ z ∈ Y.1, A z (cs 0) ≠ 0) ∧ (∃ z ∈ Y.2, A (rs m) z ≠ 0) := by
  have hpart := closedPart_of_mem_comps hY
  obtain ⟨hR, hC⟩ := h.closed_attach hpart
  obtain ⟨v, hv, hYv⟩ := mem_comps.mp hY
  have hne : (vset Y.1 Y.2).Nonempty := ⟨v, by rw [← hYv]; exact mem_comp_of_reach hv (GReach.rfl' v)⟩
  have hp₀ : cs 0 ∈ C := h.mem_c 0 (by omega)
  have hq : rs m ∈ R := h.mem_r m le_rfl
  have hp₀Y : cs 0 ∉ Y.2 := fun hh =>
    (mem_sdiff.mp (hpart.subC hh)).2 (mem_image_Ico 0 (m + 1) le_rfl (by omega))
  have hqY : rs m ∉ Y.1 := fun hh =>
    (mem_sdiff.mp (hpart.subR hh)).2 (mem_image_Ico 0 (m + 1) (by omega) (by omega))
  have hYR : Y.1 ⊆ R := fun i hi => (mem_sdiff.mp (hpart.subR hi)).1
  have hYC : Y.2 ⊆ C := fun j hj => (mem_sdiff.mp (hpart.subC hj)).1
  constructor
  · by_contra hn
    push_neg at hn
    apply hncv
    refine hasCutVertex_of_closed_row hq (fun i hi => mem_erase.mpr ⟨fun e => hqY (e ▸ hi), hYR hi⟩)
      hYC (fun i hi j hj hA => ?_) hC hne (w := .inr (cs 0)) (inr_mem_disjSum.mpr hp₀)
      (fun hh => hp₀Y (inr_mem_disjSum.mp hh))
    rcases hR i hi j hj hA with h' | h'
    · exact h'
    · exact absurd (h' ▸ hA) (by simpa using hn i hi)
  · by_contra hn
    push_neg at hn
    apply hncv
    refine hasCutVertex_of_closed_col hp₀ hYR
      (fun j hj => mem_erase.mpr ⟨fun e => hp₀Y (e ▸ hj), hYC hj⟩) hR (fun j hj i hi hA => ?_)
      hne (w := .inl (rs m)) (inl_mem_disjSum.mpr hq) (fun hh => hqY (inl_mem_disjSum.mp hh))
    rcases hC j hj i hi hA with h' | h'
    · exact h'
    · exact absurd (h' ▸ hA) (by simpa using hn j hj)

/-- **In a 2-connected graph the child `H - P` of an even thread is connected.** -/
theorem EvenThreadIn.conn₁ (h : EvenThreadIn A R C rs cs m) (hconn : IsConn A R C)
    (hncv : ¬ HasCutVertex A R C) (hb : 2 ≤ rdeg A C (rs m)) :
    IsConn A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) := by
  have hm1 := h.one_le
  set XR := R \ (Ico 0 m).image rs with hXR
  set XC := C \ (Ico 1 (m + 1)).image cs with hXC
  have hp₀C : cs 0 ∈ C := h.mem_c 0 (by omega)
  have hqR : rs m ∈ R := h.mem_r m le_rfl
  have hp₀ : cs 0 ∈ XC := mem_sdiff.mpr ⟨hp₀C, not_mem_image_Ico fun x hx _ e => by
      have := h.inj_c x (by omega) 0 (by omega) e; omega⟩
  have hq : rs m ∈ XR := mem_sdiff.mpr ⟨hqR, not_mem_image_Ico fun x _ hx e => by
      have := h.inj_r x (by omega) m le_rfl e; omega⟩
  -- rows of `X₁` other than `q` are not adjacent to interior columns
  have hrowI : ∀ i ∈ XR, i ≠ rs m → ∀ j ∈ C, A i j ≠ 0 → j ∈ (Ico 1 (m + 1)).image cs → False := by
    intro i hi hiq j _ hA hj
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    have hk' : 1 ≤ k ∧ k ≤ m := by simp at hk; omega
    rcases h.col k hk'.1 hk'.2 i (mem_sdiff.mp hi).1 hA with e | e
    · exact (mem_sdiff.mp hi).2 (e ▸ mem_image_Ico 0 m (Nat.zero_le _) (by omega))
    · rcases Nat.lt_or_ge k m with hlt | hge
      · exact (mem_sdiff.mp hi).2 (e ▸ mem_image_Ico 0 m (Nat.zero_le _) hlt)
      · exact hiq (by rw [e, show k = m by omega])
  -- columns of `X₁` other than `p₀` are not adjacent to interior rows
  have hcolI : ∀ j ∈ XC, j ≠ cs 0 → ∀ i ∈ R, A i j ≠ 0 → i ∈ (Ico 0 m).image rs → False := by
    intro j hj hjp i _ hA hi
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
    have hk' : k < m := by simp at hk; omega
    rcases h.row k hk' j (mem_sdiff.mp hj).1 hA with e | e
    · rcases Nat.eq_zero_or_pos k with rfl | hk1
      · exact hjp e
      · exact (mem_sdiff.mp hj).2 (e ▸ mem_image_Ico 1 (m + 1) hk1 (by omega))
    · exact (mem_sdiff.mp hj).2 (e ▸ mem_image_Ico 1 (m + 1) (by omega) (by omega))
  refine isConn_of_reach (z := .inr (cs 0)) (inr_mem_disjSum.mpr hp₀) fun u hu => ?_
  by_contra hreach
  have hY := closedPart_comp (A := A) hu
  have hp₀Y : cs 0 ∉ compC A XR XC u := fun hh => hreach (mem_compC.mp hh).2
  have huY : u ∈ vset (compR A XR XC u) (compC A XR XC u) :=
    mem_comp_of_reach (A := A) hu (GReach.rfl' u)
  by_cases hqY : rs m ∈ compR A XR XC u
  · -- the component contains `q` but not `p₀`: `q` is a cut vertex
    apply hncv
    -- a neighbour of `q` in `X₁`
    obtain ⟨j₀, hj₀C, hj₀A, hj₀m⟩ : ∃ j ∈ C, A (rs m) j ≠ 0 ∧ j ≠ cs m := by
      have hc : 1 < (C.filter fun j => A (rs m) j ≠ 0).card := by unfold rdeg at hb; omega
      obtain ⟨j, hj, hjm⟩ := exists_mem_ne hc (cs m)
      exact ⟨j, (mem_filter.mp hj).1, (mem_filter.mp hj).2, hjm⟩
    have hj₀X : j₀ ∈ XC := by
      refine mem_sdiff.mpr ⟨hj₀C, fun hj => ?_⟩
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
      have hk' : 1 ≤ k ∧ k ≤ m := by simp at hk; omega
      rcases h.col k hk'.1 hk'.2 (rs m) hqR hj₀A with e | e
      · have := h.inj_r m le_rfl (k - 1) (by omega) e; omega
      · have := h.inj_r m le_rfl k hk'.2 e; subst this; exact hj₀m rfl
    have hj₀Y : j₀ ∈ compC A XR XC u := hY.closedR _ hqY _ hj₀X hj₀A
    refine hasCutVertex_of_closed_row hqR (YR := (compR A XR XC u).erase (rs m))
      (YC := compC A XR XC u) (fun i hi => mem_erase.mpr ⟨ne_of_mem_erase hi,
        (mem_sdiff.mp (compR_subset u (mem_of_mem_erase hi))).1⟩)
      (fun j hj => (mem_sdiff.mp (compC_subset u hj)).1) ?_ ?_ ⟨.inr j₀, inr_mem_disjSum.mpr hj₀Y⟩
      (w := .inr (cs 0)) (inr_mem_disjSum.mpr hp₀C) (fun hh => hp₀Y (inr_mem_disjSum.mp hh))
    · intro i hi j hj hA
      have hiY := mem_of_mem_erase hi
      have hiX := compR_subset u hiY
      by_cases hjI : j ∈ (Ico 1 (m + 1)).image cs
      · exact (hrowI i hiX (ne_of_mem_erase hi) j hj hA hjI).elim
      · exact hY.closedR i hiY j (mem_sdiff.mpr ⟨hj, hjI⟩) hA
    · intro j hj i hi hA
      have hjX := compC_subset u hj
      by_cases hiI : i ∈ (Ico 0 m).image rs
      · exact (hcolI j hjX (fun e => hp₀Y (e ▸ hj)) i hi hA hiI).elim
      · have hiY := hY.closedC j hj i (mem_sdiff.mpr ⟨hi, hiI⟩) hA
        by_cases hiq : i = rs m
        · exact Or.inr hiq
        · exact Or.inl (mem_erase.mpr ⟨hiq, hiY⟩)
  · -- the component contains neither end: it is closed in `H`
    refine false_of_closed_proper hconn ((compR_subset u).trans sdiff_subset)
      ((compC_subset u).trans sdiff_subset) ?_ ?_ huY (w := .inr (cs 0))
      (inr_mem_disjSum.mpr hp₀C) (fun hh => hp₀Y (inr_mem_disjSum.mp hh))
    · intro i hi j hj hA
      have hiX := compR_subset u hi
      by_cases hjI : j ∈ (Ico 1 (m + 1)).image cs
      · exact (hrowI i hiX (fun e => hqY (e ▸ hi)) j hj hA hjI).elim
      · exact hY.closedR i hi j (mem_sdiff.mpr ⟨hj, hjI⟩) hA
    · intro j hj i hi hA
      have hjX := compC_subset u hj
      by_cases hiI : i ∈ (Ico 0 m).image rs
      · exact (hcolI j hjX (fun e => hp₀Y (e ▸ hj)) i hi hA hiI).elim
      · exact hY.closedC j hj i (mem_sdiff.mpr ⟨hi, hiI⟩) hA

/-- **The boundary of `X₂ = H - P - p₀ - q`** is the set of edges at `p₀` and `q`. -/
theorem EvenThreadIn.card_edgeBdry₂ (h : EvenThreadIn A R C rs cs m) :
    (edgeBdry A R C (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs)).card ≤
      ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)).card +
        ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)).card := by
  set s₀ := (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)
  set sq := (C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)
  have hsub : edgeBdry A R C (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) ⊆
      s₀.image (fun i => (i, cs 0)) ∪ sq.image (fun j => (rs m, j)) := by
    intro e he
    obtain ⟨hi, hj, hA, hiff⟩ := mem_edgeBdry.mp he
    by_cases hiX : e.1 ∈ R \ (Ico 0 (m + 1)).image rs
    · have hjX : e.2 ∉ C \ (Ico 0 (m + 1)).image cs := hiff.mp hiX
      have hjt : e.2 ∈ (Ico 0 (m + 1)).image cs := by
        by_contra hh; exact hjX (mem_sdiff.mpr ⟨hj, hh⟩)
      obtain ⟨k, hk, hke⟩ := mem_image.mp hjt
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · refine mem_union_left _ (mem_image.mpr ⟨e.1, mem_filter.mpr ⟨hiX, hke ▸ hA⟩, ?_⟩)
        rw [hke]
      · exfalso
        rw [← hke] at hA
        rcases h.col k hk1 (by simp at hk; omega) e.1 hi hA with e' | e'
        · exact (mem_sdiff.mp hiX).2 (mem_image.mpr ⟨k - 1, by simp at hk ⊢; omega, e'.symm⟩)
        · exact (mem_sdiff.mp hiX).2 (mem_image.mpr ⟨k, by simp at hk ⊢; omega, e'.symm⟩)
    · have hjX : e.2 ∈ C \ (Ico 0 (m + 1)).image cs := by
        by_contra hh; exact hiX (hiff.mpr hh)
      have hit : e.1 ∈ (Ico 0 (m + 1)).image rs := by
        by_contra hh; exact hiX (mem_sdiff.mpr ⟨hi, hh⟩)
      obtain ⟨k, hk, hke⟩ := mem_image.mp hit
      rcases Nat.lt_or_ge k m with hlt | hge
      · exfalso
        rw [← hke] at hA
        rcases h.row k hlt e.2 hj hA with e' | e'
        · exact (mem_sdiff.mp hjX).2 (e' ▸ mem_image.mpr ⟨k, by simp; omega, rfl⟩)
        · exact (mem_sdiff.mp hjX).2 (e' ▸ mem_image.mpr ⟨k + 1, by simp; omega, rfl⟩)
      · have hkm : k = m := by simp at hk; omega
        subst hkm
        refine mem_union_right _ (mem_image.mpr ⟨e.2, mem_filter.mpr ⟨hjX, hke ▸ hA⟩, ?_⟩)
        rw [hke]
  calc _ ≤ (s₀.image (fun i => (i, cs 0)) ∪ sq.image (fun j => (rs m, j))).card :=
        card_le_card hsub
    _ ≤ (s₀.image (fun i => (i, cs 0))).card + (sq.image (fun j => (rs m, j))).card :=
        card_union_le _ _
    _ ≤ s₀.card + sq.card := add_le_add card_image_le card_image_le

/-- **The bound of `X₂` by its number of components.** -/
theorem EvenThreadIn.comps₂_le (h : EvenThreadIn A R C rs cs m) (hconn : IsConn A R C)
    (hnb : ¬ HasBridge A R C) :
    2 * (comps A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs)).card ≤
      ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)).card +
        ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)).card := by
  have hp₀C : cs 0 ∈ C := h.mem_c 0 (by omega)
  refine (two_mul_card_comps_le hconn hnb sdiff_subset sdiff_subset
    (w := .inr (cs 0)) (inr_mem_disjSum.mpr hp₀C) ?_).trans h.card_edgeBdry₂
  intro hh
  exact (mem_sdiff.mp (inr_mem_disjSum.mp hh)).2 (mem_image_Ico 0 (m + 1) le_rfl (by omega))

end EvenConn

/-! ### The margin for `L ≥ 4` with several exceptional components -/

section Multi

/-- `q²(θθ₀c* + μ⁻²θ₀²hE) ≤ c*` (value `0.96015 c*`). -/
theorem ex_multi_low :
    (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ * θ₀ * cStar) +
      μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ ^ 2 * hE) ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ * θ₀ * cStar) +
      μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ ^ 2 * hE) =
      θ₀ / (3 * μ ^ 2 * θ ^ 7) + hE * θ₀ ^ 2 / (μ ^ 6 * θ ^ 4) := by
    rw [cStar]; field_simp; ring
  rw [e, cStar]
  calc θ₀ / (3 * μ ^ 2 * θ ^ 7) + hE * θ₀ ^ 2 / (μ ^ 6 * θ ^ 4)
      ≤ (0.8945098943 : ℝ) / (3 * (1.2548346928 : ℝ) ^ 2 * θ ^ 7) +
        hE * (0.8945098943 : ℝ) ^ 2 / ((1.2548346928 : ℝ) ^ 6 * θ ^ 4) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge | norm_num [hE]
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ, hE]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- `q²(θ₀² + μ⁻²θ₀⁶hE²) ≤ c*` (value `0.91904 c*`). -/
theorem ex_multi_high :
    (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ * θ₀ * 1) +
      μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ ^ 6 * hE ^ 2) ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ * θ₀ * 1) +
      μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 2 * (θ₀ ^ 6 * hE ^ 2) =
      θ₀ ^ 2 / (μ ^ 4 * θ ^ 4) + hE ^ 2 * θ₀ ^ 6 / (μ ^ 6 * θ ^ 4) := by
    field_simp; ring
  rw [e, cStar]
  calc θ₀ ^ 2 / (μ ^ 4 * θ ^ 4) + hE ^ 2 * θ₀ ^ 6 / (μ ^ 6 * θ ^ 4)
      ≤ (0.8945098943 : ℝ) ^ 2 / ((1.2548346928 : ℝ) ^ 4 * θ ^ 4) +
        hE ^ 2 * (0.8945098943 : ℝ) ^ 6 / ((1.2548346928 : ℝ) ^ 6 * θ ^ 4) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge | norm_num [hE]
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ, hE]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

/-- `q³(θ₀²hE + μ⁻²θ₀²hE) ≤ c*` (value `0.90946 c*`). -/
theorem ex_multi_long :
    (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 3 * (θ₀ * θ₀ * hE) +
      μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 3 * (θ₀ ^ 2 * hE) ≤ cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos
  have e : (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 3 * (θ₀ * θ₀ * hE) +
      μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ 3 * (θ₀ ^ 2 * hE) =
      hE * θ₀ ^ 2 / (μ ^ 6 * θ ^ 6) + hE * θ₀ ^ 2 / (μ ^ 8 * θ ^ 6) := by
    field_simp; ring
  rw [e, cStar]
  calc hE * θ₀ ^ 2 / (μ ^ 6 * θ ^ 6) + hE * θ₀ ^ 2 / (μ ^ 8 * θ ^ 6)
      ≤ hE * (0.8945098943 : ℝ) ^ 2 / ((1.2548346928 : ℝ) ^ 6 * θ ^ 6) +
        hE * (0.8945098943 : ℝ) ^ 2 / ((1.2548346928 : ℝ) ^ 8 * θ ^ 6) := by
        gcongr <;> first | exact θ₀_le | exact μ_ge | norm_num [hE]
    _ ≤ (1.2548346928 : ℝ) ^ 2 / (3 * θ ^ 4) := by norm_num [θ, hE]
    _ ≤ μ ^ 2 / (3 * θ ^ 4) := by gcongr; exact μ_ge

theorem θ₀_sq_hE_le_one : θ₀ ^ 2 * hE ≤ 1 := Cut.θ₀_sq_mul_hE_le_one

/-- `θ₀^e hE^k ≤ θ₀² hE` when `2k ≤ n ≤ e` and `e ≥ 2`. -/
theorem pow_hE_le_one_mul {e k n : ℕ} (hk : 2 * k ≤ n) (hn : n ≤ e) (he : 2 ≤ e) :
    θ₀ ^ e * hE ^ k ≤ θ₀ ^ 2 * hE := by
  have hθ₀ := θ₀_pos
  have hθ₀1 := θ₀_le_one
  have hE1 : (1 : ℝ) ≤ hE := Cut.one_le_hE
  have hx := θ₀_sq_hE_le_one
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [pow_zero, mul_one]
    calc θ₀ ^ e ≤ θ₀ ^ 2 := pow_le_pow_of_le_one hθ₀.le hθ₀1 he
      _ ≤ θ₀ ^ 2 * hE := le_mul_of_one_le_right (by positivity) hE1
  · calc θ₀ ^ e * hE ^ k ≤ θ₀ ^ (2 * k) * hE ^ k :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ₀.le hθ₀1 (by omega)) (by positivity)
      _ = (θ₀ ^ 2 * hE) ^ k := by rw [mul_pow, pow_mul]
      _ ≤ (θ₀ ^ 2 * hE) ^ 1 := pow_le_pow_of_le_one (by positivity) hx hk1
      _ = θ₀ ^ 2 * hE := pow_one _

/-- `θ₀^e hE^k ≤ θ₀⁶ hE²` when `2k ≤ n`, `n + 2 ≤ e` and `e ≥ 6`. -/
theorem pow_hE_le_six {e k n : ℕ} (hk : 2 * k ≤ n) (hn : n + 2 ≤ e) (he : 6 ≤ e) :
    θ₀ ^ e * hE ^ k ≤ θ₀ ^ 6 * hE ^ 2 := by
  have hθ₀ := θ₀_pos
  have hθ₀1 := θ₀_le_one
  have hE1 : (1 : ℝ) ≤ hE := Cut.one_le_hE
  have hx := θ₀_sq_hE_le_one
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · exact mul_le_mul (pow_le_pow_of_le_one hθ₀.le hθ₀1 he) (pow_le_pow_right₀ hE1 (by omega))
      (by positivity) (by positivity)
  · calc θ₀ ^ e * hE ^ k ≤ θ₀ ^ (2 * k + 2) * hE ^ k :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ₀.le hθ₀1 (by omega)) (by positivity)
      _ = θ₀ ^ 2 * (θ₀ ^ 2 * hE) ^ k := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ θ₀ ^ 2 * (θ₀ ^ 2 * hE) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hx (by omega))
            (by positivity)
      _ = θ₀ ^ 6 * hE ^ 2 := by ring

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ} {m : ℕ}

/-- **P7, even threads `L ≥ 4`, the second child with `k` exceptional components** (adjacent
ends or not): `B₂ ≤ hE^k` with `2k ≤ |N₀| + |N_q|`, and `B₁ ≤ cb`, or `B₁ ≤ hE` with `L ≥ 6`. -/
theorem thread_even_rule_multi (h : EvenThreadIn A R C rs cs m) (hm : 2 ≤ m)
    (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m)) {B₁ B₂ : ℝ} {k : ℕ}
    (hIH₁ : IHBound A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁)
    (hIH₂ : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂)
    (hB₁ : B₁ ≤ cb [cdeg A R (cs 0), rdeg A C (rs m)] ∨ (3 ≤ m ∧ B₁ ≤ hE))
    (hB₂ : B₂ ≤ hE ^ k)
    (hk : 2 * k ≤ ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)).card +
      ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)).card) :
    IHBound A R C cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  have hE1 : (1 : ℝ) ≤ hE := Cut.one_le_hE
  have hn2 : ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)).card +
      ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)).card + 2 ≤
        cdeg A R (cs 0) + rdeg A C (rs m) ∧
      cdeg A R (cs 0) + rdeg A C (rs m) ≤
        ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)).card +
        ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)).card + 4 := by
    by_cases hadj : A (rs m) (cs 0) = 0
    · have c₀ := h.card_N₀ hadj; have cq := h.card_Nq hadj; omega
    · have c₀ := h.card_N₀_adj hadj; have cq := h.card_Nq_adj hadj; omega
  set a := cdeg A R (cs 0) with ha'
  set b := rdeg A C (rs m) with hb'
  set s₀ := (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0) with hs₀
  set sq := (C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0) with hsq
  set n := s₀.card + sq.card with hn
  have hP0 : 0 ≤ (∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j) :=
    mul_nonneg (prod_r_nonneg' _ _) (prod_r_nonneg' _ _)
  have hPle : (∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j) ≤ θ₀ ^ n := by
    rw [hn, pow_add]
    exact mul_le_mul (prod_r_le_finset _ _) (prod_r_le_finset _ _) (prod_r_nonneg' _ _)
      (by positivity)
  have hψ : (ψ a * ψ b)⁻¹ = θ₀ ^ ((a - 3) + (b - 3)) := by
    rw [mul_inv, Cut.ψ_inv_of_ge ha, Cut.ψ_inv_of_ge hb, pow_add]
  have hρ₁0 : 0 ≤ μ⁻¹ ^ (2 * m) * θ⁻¹ ^ (2 * m) * (r a * r b) :=
    mul_nonneg (by positivity) (mul_nonneg (r_pos _).le (r_pos _).le)
  have hρ₂0 : 0 ≤ μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m) / (ψ a * ψ b) *
      ((∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j)) :=
    mul_nonneg (div_nonneg (by positivity) (mul_pos (ψ_pos _) (ψ_pos _)).le) hP0
  have eρ₁ : μ⁻¹ ^ (2 * m) * θ⁻¹ ^ (2 * m) * (r a * r b) =
      (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m * (r a * r b) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  -- the second child's term
  have hX₂ : μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m) / (ψ a * ψ b) *
      ((∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j)) * hE ^ k ≤
      μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m * (θ₀ ^ (n + ((a - 3) + (b - 3))) * hE ^ k) := by
    have e : μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m) / (ψ a * ψ b) *
        ((∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j)) * hE ^ k =
        μ⁻¹ ^ 2 * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ m *
          (((∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j)) *
            (θ₀ ^ ((a - 3) + (b - 3)) * hE ^ k)) := by
      rw [div_eq_mul_inv, hψ, mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [pow_add θ₀ n, mul_assoc (θ₀ ^ n)]
    exact mul_le_mul_of_nonneg_right hPle (by positivity)
  set q := μ⁻¹ ^ 2 * θ⁻¹ ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  set t := (a - 3) + (b - 3) with ht
  set ρ₂ := μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m) / (ψ a * ψ b) *
      ((∏ i ∈ s₀, r (rdeg A C i)) * ∏ j ∈ sq, r (cdeg A R j)) with hρ₂
  have hqm : q ^ m ≤ q ^ 2 := q_pow_le hm
  refine thread_even_rule A rs cs m R C h hIH₁ hIH₂ ?_
  rw [h.Psi_child₁, h.Psi_child₂]
  rcases hB₁ with hB₁ | ⟨hm3, hB₁⟩
  · refine two_child_bound (Psi_pos A R C) hρ₁0 hρ₂0 hB₁ hB₂ ?_
    rw [eρ₁]
    by_cases hlow : a ≤ 3 ∨ b ≤ 3
    · have hcb : cb [a, b] = cStar := by
        rcases hlow with h' | h' <;> simp [cb, h']
      have hrr : r a * r b ≤ θ * θ₀ := by
        rcases hlow with h' | h'
        · rw [r_of_le h']; exact mul_le_mul_of_nonneg_left (r_le_θ₀ b) hθ.le
        · rw [r_of_le h', mul_comm θ]; exact mul_le_mul_of_nonneg_right (r_le_θ₀ a) hθ.le
      have hQ := pow_hE_le_one_mul (e := n + t) hk (by omega) (by omega)
      rw [hcb]
      calc q ^ m * (r a * r b) * cStar + ρ₂ * hE ^ k
          ≤ q ^ 2 * (θ * θ₀ * cStar) + μ⁻¹ ^ 2 * q ^ 2 * (θ₀ ^ 2 * hE) := by
            refine add_le_add ?_ (hX₂.trans ?_)
            · rw [mul_assoc]
              exact mul_le_mul hqm (mul_le_mul_of_nonneg_right hrr hcs.le)
                (mul_nonneg (mul_nonneg (r_pos _).le (r_pos _).le) hcs.le) (by positivity)
            · exact mul_le_mul (mul_le_mul_of_nonneg_left hqm (by positivity)) hQ
                (by positivity) (by positivity)
        _ ≤ cStar := ex_multi_low
    · push_neg at hlow
      have hcb : cb [a, b] = 1 := cb_of_gt _ (by simp; omega)
      have hrr : r a * r b = θ₀ * θ₀ := by rw [r_of_gt hlow.1, r_of_gt hlow.2]
      have hQ := pow_hE_le_six (e := n + t) hk (by omega) (by omega)
      rw [hcb, hrr]
      calc q ^ m * (θ₀ * θ₀) * 1 + ρ₂ * hE ^ k
          ≤ q ^ 2 * (θ₀ * θ₀ * 1) + μ⁻¹ ^ 2 * q ^ 2 * (θ₀ ^ 6 * hE ^ 2) := by
            refine add_le_add ?_ (hX₂.trans ?_)
            · rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right hqm (by positivity)
            · exact mul_le_mul (mul_le_mul_of_nonneg_left hqm (by positivity)) hQ
                (by positivity) (by positivity)
        _ ≤ cStar := ex_multi_high
  · refine two_child_bound (Psi_pos A R C) hρ₁0 hρ₂0 hB₁ hB₂ ?_
    have hqm3 : q ^ m ≤ q ^ 3 := q_pow_le hm3
    have hrr : r a * r b ≤ θ₀ * θ₀ :=
      mul_le_mul (r_le_θ₀ a) (r_le_θ₀ b) (r_pos _).le hθ₀.le
    have hQ := pow_hE_le_one_mul (e := n + t) hk (by omega) (by omega)
    rw [eρ₁]
    calc q ^ m * (r a * r b) * hE + ρ₂ * hE ^ k
        ≤ q ^ 3 * (θ₀ * θ₀ * hE) + μ⁻¹ ^ 2 * q ^ 3 * (θ₀ ^ 2 * hE) := by
          refine add_le_add ?_ (hX₂.trans ?_)
          · rw [mul_assoc]
            exact mul_le_mul hqm3 (mul_le_mul_of_nonneg_right hrr (by linarith))
              (mul_nonneg (mul_nonneg (r_pos _).le (r_pos _).le) (by linarith)) (by positivity)
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hqm3 (by positivity)) hQ
              (by positivity) (by positivity)
      _ ≤ cStar := ex_multi_long

end Multi

/-! ### Frames for even threads -/

section EvenFrames

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ}

/-- **`L = 2`, the child `H - P` a member** (`thread1_closure_real`). -/
theorem EvenThreadIn.frame₁_two (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    (h : EvenThreadIn A R C rs cs 1)
    (hmem : IsMemberPart A (R \ (Ico 0 1).image rs) (C \ (Ico 1 2).image cs)) :
    IHBound A R C cStar ∨ IsMemberPart A R C := by
  have hc01 : cs 0 ≠ cs 1 := fun e => by have := h.inj_c 0 (by omega) 1 le_rfl e; omega
  rw [sdiff_image_Ico_succ, show (2 : ℕ) = 1 + 1 from rfl, sdiff_image_Ico_succ] at hmem
  refine thread1_closure_real h01 hC4 (h.mem_r 0 (by omega)) (h.mem_c 1 le_rfl)
    (h.mem_c 0 (by omega)) hc01 (by rw [h.e2 0 (by omega)]; norm_num)
    (by rw [h.e1 0 (by omega)]; norm_num) (fun j hj h1 h2 => ?_) hmem
  by_contra hA
  rcases h.row 0 (by omega) j hj hA with e | e
  · exact h2 e
  · exact h1 e

/-- **`L = 4`, the child `H - P` a member** (`path_closure_real`; adjacent ends or not). -/
theorem EvenThreadIn.frame₁_four (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    (h : EvenThreadIn A R C rs cs 2)
    (hmem : IsMemberPart A (R \ (Ico 0 2).image rs) (C \ (Ico 1 3).image cs)) :
    IHBound A R C cStar ∨ IsMemberPart A R C := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, sdiff_image_Ico_two, show (3 : ℕ) = 1 + 2 from rfl,
    sdiff_image_Ico_two] at hmem
  have hr01 : rs 0 ≠ rs 1 := fun e => by have := h.inj_r 0 (by omega) 1 (by omega) e; omega
  have hr02 : rs 0 ≠ rs 2 := fun e => by have := h.inj_r 0 (by omega) 2 le_rfl e; omega
  have hr12 : rs 1 ≠ rs 2 := fun e => by have := h.inj_r 1 (by omega) 2 le_rfl e; omega
  have hc12 : cs 1 ≠ cs 2 := fun e => by have := h.inj_c 1 (by omega) 2 le_rfl e; omega
  have hc01 : cs 0 ≠ cs 1 := fun e => by have := h.inj_c 0 (by omega) 1 (by omega) e; omega
  have hc02 : cs 0 ≠ cs 2 := fun e => by have := h.inj_c 0 (by omega) 2 le_rfl e; omega
  refine path_closure_real h01 hC4 (x₁ := rs 1) (x₃ := rs 0) (y₀ := cs 2) (y₂ := cs 1)
    (h.mem_r 1 (by omega)) (h.mem_r 0 (by omega)) hr01.symm (h.mem_c 2 le_rfl)
    (h.mem_c 1 (by omega)) hc12.symm (by rw [h.e2 1 (by omega)]; norm_num)
    (by rw [h.e1 1 (by omega)]; norm_num) (by rw [h.e2 0 (by omega)]; norm_num) ?_ ?_ ?_
    ⟨rs 2, h.mem_r 2 le_rfl, hr12.symm, hr02.symm, by rw [h.e1 2 le_rfl]; norm_num⟩
    ⟨cs 0, h.mem_c 0 (by omega), hc02, hc01, by rw [h.e1 0 (by omega)]; norm_num⟩ hmem
  · by_contra hA
    rcases h.row 0 (by omega) (cs 2) (h.mem_c 2 le_rfl) hA with e | e
    · exact hc02 e.symm
    · exact hc12 e.symm
  · intro j hj h1 h2
    by_contra hA
    rcases h.row 1 (by omega) j hj hA with e | e
    · exact h2 e
    · exact h1 e
  · intro i hi h1 h2
    by_contra hA
    rcases h.col 1 le_rfl (by omega) i hi hA with e | e
    · exact h2 e
    · exact h1 e

/-- **`L = 2`, the child `H - P - p₀ - q` a connected member** (`path_closure_real`). -/
theorem EvenThreadIn.frame₂_two (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    (h : EvenThreadIn A R C rs cs 1) (hadj : A (rs 1) (cs 0) = 0)
    (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs 1))
    (hmem : IsMemberPart A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs)) :
    IHBound A R C cStar ∨ IsMemberPart A R C := by
  have c₀ := h.card_N₀ hadj
  have cq := h.card_Nq hadj
  rw [show (2 : ℕ) = 0 + 2 from rfl, sdiff_image_Ico_two, sdiff_image_Ico_two, erase_right_comm,
    erase_right_comm (s := C)] at hmem
  have hr01 : rs 0 ≠ rs 1 := fun e => by have := h.inj_r 0 (by omega) 1 le_rfl e; omega
  have hc01 : cs 0 ≠ cs 1 := fun e => by have := h.inj_c 0 (by omega) 1 le_rfl e; omega
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < ((R \ (Ico 0 (1 + 1)).image rs).filter
    (fun i => A i (cs 0) ≠ 0)).card by omega)
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < ((C \ (Ico 0 (1 + 1)).image cs).filter
    (fun j => A (rs 1) j ≠ 0)).card by omega)
  obtain ⟨hiX, hiA⟩ := mem_filter.mp hi
  obtain ⟨hjX, hjA⟩ := mem_filter.mp hj
  refine path_closure_real h01 hC4 (x₁ := rs 0) (x₃ := rs 1) (y₀ := cs 0) (y₂ := cs 1)
    (h.mem_r 0 (by omega)) (h.mem_r 1 le_rfl) hr01 (h.mem_c 0 (by omega)) (h.mem_c 1 le_rfl)
    hc01 (by rw [h.e1 0 (by omega)]; norm_num) (by rw [h.e2 0 (by omega)]; norm_num)
    (by rw [h.e1 1 le_rfl]; norm_num) hadj ?_ ?_
    ⟨i, (mem_sdiff.mp hiX).1, fun e => (mem_sdiff.mp hiX).2 (e ▸ mem_image_Ico 0 2 le_rfl
      (by omega)), fun e => (mem_sdiff.mp hiX).2 (e ▸ mem_image_Ico 0 2 (by omega) (by omega)),
      hiA⟩
    ⟨j, (mem_sdiff.mp hjX).1, fun e => (mem_sdiff.mp hjX).2 (e ▸ mem_image_Ico 0 2 le_rfl
      (by omega)), fun e => (mem_sdiff.mp hjX).2 (e ▸ mem_image_Ico 0 2 (by omega) (by omega)),
      hjA⟩ hmem
  · intro j hj h1 h2
    by_contra hA
    rcases h.row 0 (by omega) j hj hA with e | e
    · exact h1 e
    · exact h2 e
  · intro i hi h1 h2
    by_contra hA
    rcases h.col 1 le_rfl le_rfl i hi hA with e | e
    · exact h1 e
    · exact h2 e

end EvenFrames

/-! ### Member parts cut off by two or three edges: P4\*, `K₂` or `M₈` -/

section P4Cons

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- The cut edges of the configuration whose endpoints are the outside neighbours of `Z` are the
boundary edges of `Z`. -/
theorem realCfg_edges_eq {ZR : Finset ι} {ZC : Finset κ} (hZR : ZR ⊆ R) (hZC : ZC ⊆ C) :
    (Cut.realCfg A ZR (R \ ZR) ZC (C \ ZC) ((R \ ZR).filter fun i => ∃ z ∈ ZC, A i z ≠ 0)
      ((C \ ZC).filter fun j => ∃ z ∈ ZR, A z j ≠ 0)).edges = edgeBdry A R C ZR ZC := by
  ext e
  simp only [Cut.Cfg.edges, Cut.realCfg, cutPairs, mem_filter, mem_union, mem_product,
    mem_sdiff, mem_edgeBdry]
  constructor
  · rintro ⟨(⟨h1, ⟨h2, h3⟩, _⟩ | ⟨⟨⟨h1, h4⟩, _⟩, h2⟩), hA⟩
    · exact ⟨hZR h1, h2, hA, ⟨fun _ => h3, fun _ => h1⟩⟩
    · exact ⟨h1, hZC h2, hA, ⟨fun h => absurd h h4, fun h => absurd h2 h⟩⟩
  · rintro ⟨h1, h2, hA, hiff⟩
    by_cases hz : e.1 ∈ ZR
    · exact ⟨Or.inl ⟨hz, ⟨h2, hiff.mp hz⟩, ⟨e.1, hz, hA⟩⟩, hA⟩
    · have hz2 : e.2 ∈ ZC := by by_contra hh; exact hz (hiff.mpr hh)
      exact ⟨Or.inr ⟨⟨⟨h1, hz⟩, ⟨e.2, hz2, hA⟩⟩, hz2⟩, hA⟩

/-- **The P4\* constructor**: an admitted member part `Z` (enumerated as `G` or `Gᵀ`) cut off by
two or three edges from at most two outside endpoints of degree `≥ 3` is a P4\* configuration. -/
theorem hasP4_of_enum (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    {ZR : Finset ι} {ZC : Finset κ} (hZR : ZR ⊆ R) (hZC : ZC ⊆ C)
    {n : ℕ} (eR : Fin n ≃ ZR) (eC : Fin n ≃ ZC) {G : Matrix (Fin n) (Fin n) ℕ}
    (hG : G ∈ PairJoin.pjZOfSize n) (tr : Bool)
    (hX : ∀ x y, A (eR x) (eC y) = if tr then G y x else G x y)
    (hk : (edgeBdry A R C ZR ZC).card = 2 ∨ (edgeBdry A R C ZR ZC).card = 3)
    (hdR : ∀ i ∈ R, i ∉ ZR → (∃ z ∈ ZC, A i z ≠ 0) → 3 ≤ rdeg A C i)
    (hdC : ∀ j ∈ C, j ∉ ZC → (∃ z ∈ ZR, A z j ≠ 0) → 3 ≤ cdeg A R j)
    (hnb : ((R \ ZR).filter (fun i => ∃ z ∈ ZC, A i z ≠ 0)).card +
      ((C \ ZC).filter (fun j => ∃ z ∈ ZR, A z j ≠ 0)).card ≤ 2) :
    HasP4 A R C := by
  have hRU : ZR ∪ (R \ ZR) = R := union_sdiff_of_subset hZR
  have hCU : ZC ∪ (C \ ZC) = C := union_sdiff_of_subset hZC
  let zr : Fin n ↪ ι := ⟨fun k => (eR k : ι), fun a b e => eR.injective (Subtype.ext e)⟩
  let zc : Fin n ↪ κ := ⟨fun k => (eC k : κ), fun a b e => eC.injective (Subtype.ext e)⟩
  refine ⟨ZR, R \ ZR, (R \ ZR).filter (fun i => ∃ z ∈ ZC, A i z ≠ 0), ZC, C \ ZC,
    (C \ ZC).filter (fun j => ∃ z ∈ ZR, A z j ≠ 0), n, zr, zc, G, tr,
    ⟨⟨disjoint_sdiff, disjoint_sdiff, filter_subset _ _, filter_subset _ _, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩, hRU, hCU, hG, hX, ?_⟩⟩
  · rw [hRU, hCU]; exact h01
  · rw [hRU, hCU]; exact hC4
  · ext i; simp only [mem_map, mem_univ, true_and]; constructor
    · intro hi; exact ⟨eR.symm ⟨i, hi⟩, by simp [zr]⟩
    · rintro ⟨k, rfl⟩; exact (eR k).2
  · ext j; simp only [mem_map, mem_univ, true_and]; constructor
    · intro hj; exact ⟨eC.symm ⟨j, hj⟩, by simp [zc]⟩
    · rintro ⟨k, rfl⟩; exact (eC k).2
  · intro i hi; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
  · intro j hj; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hj, h⟩⟩
  · rw [realCfg_edges_eq hZR hZC]; exact hk
  · intro i hi
    rw [hCU]
    obtain ⟨hi1, hi2⟩ := mem_filter.mp hi
    exact hdR i (mem_sdiff.mp hi1).1 (mem_sdiff.mp hi1).2 hi2
  · intro j hj
    rw [hRU]
    obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
    exact hdC j (mem_sdiff.mp hj1).1 (mem_sdiff.mp hj1).2 hj2
  · refine hnb.trans ?_
    unfold PairJoin.pjNblk; split_ifs <;> norm_num

/-- **A member part cut off by two or three edges** (outside endpoints of degree `≥ 3`, at most
two of them) is a P4\* configuration, or `K₂`, or `M₈` (`E05`, either orientation). -/
theorem memberPart_trichotomy (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    {ZR : Finset ι} {ZC : Finset κ} (hZR : ZR ⊆ R) (hZC : ZC ⊆ C) (hm : IsMemberPart A ZR ZC)
    (hk : (edgeBdry A R C ZR ZC).card = 2 ∨ (edgeBdry A R C ZR ZC).card = 3)
    (hdR : ∀ i ∈ R, i ∉ ZR → (∃ z ∈ ZC, A i z ≠ 0) → 3 ≤ rdeg A C i)
    (hdC : ∀ j ∈ C, j ∉ ZC → (∃ z ∈ ZR, A z j ≠ 0) → 3 ≤ cdeg A R j)
    (hnb : ((R \ ZR).filter (fun i => ∃ z ∈ ZC, A i z ≠ 0)).card +
      ((C \ ZC).filter (fun j => ∃ z ∈ ZR, A z j ≠ 0)).card ≤ 2) :
    HasP4 A R C ∨ (ZR.card = 1 ∧ ZC.card = 1) ∨
      ∃ (eR : Fin 4 ≃ ZR) (eC : Fin 4 ≃ ZC) (tr : Bool),
        ∀ x y, A (eR x) (eC y) = if tr then E05 y x else E05 x y := by
  obtain ⟨n, eR, eC, G, hG, hX⟩ := hm.exists_eq
  obtain ⟨tr, hX'⟩ : ∃ tr : Bool, ∀ x y, A (eR x) (eC y) = if tr then G y x else G x y := by
    rcases hX with hX | hX
    · exact ⟨false, fun x y => by simp [hX]⟩
    · exact ⟨true, fun x y => by simp [hX, Matrix.transpose_apply]⟩
  have P4 : G ∈ PairJoin.pjZOfSize n → HasP4 A R C := fun hp =>
    hasP4_of_enum h01 hC4 hZR hZC eR eC hp tr hX' hk hdR hdC hnb
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n <;> simp only [membersOfSize, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hG
    · exact Or.inr (Or.inl ⟨card_eq_of_equiv_fin eR, card_eq_of_equiv_fin eC⟩)
    · exact Or.inl (P4 (by simp [PairJoin.pjZOfSize, hG]))
    · rcases hG with rfl | rfl | rfl
      · exact Or.inl (P4 (by simp [PairJoin.pjZOfSize]))
      · exact Or.inl (P4 (by simp [PairJoin.pjZOfSize]))
      · exact Or.inr (Or.inr ⟨eR, eC, tr, hX'⟩)
    all_goals exact Or.inl (P4 (by simp [PairJoin.pjZOfSize, hG]))
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    simp [membersOfSize] at hG

/-- The boundary of a part attached only through the column `p` and the row `q`. -/
theorem edgeBdry_card_two_ends {ZR : Finset ι} {ZC : Finset κ} (hZR : ZR ⊆ R) (hZC : ZC ⊆ C)
    {p : κ} {q : ι} (hp : p ∈ C) (hq : q ∈ R) (hpZ : p ∉ ZC) (hqZ : q ∉ ZR)
    (hR : ∀ z ∈ ZR, ∀ j ∈ C, A z j ≠ 0 → j ∈ ZC ∨ j = p)
    (hC : ∀ z ∈ ZC, ∀ i ∈ R, A i z ≠ 0 → i ∈ ZR ∨ i = q) :
    (edgeBdry A R C ZR ZC).card =
      (ZR.filter fun i => A i p ≠ 0).card + (ZC.filter fun j => A q j ≠ 0).card := by
  have he : edgeBdry A R C ZR ZC = (ZR.filter fun i => A i p ≠ 0).image (fun i => (i, p)) ∪
      (ZC.filter fun j => A q j ≠ 0).image (fun j => (q, j)) := by
    ext e
    rw [mem_edgeBdry, mem_union, mem_image, mem_image]
    constructor
    · rintro ⟨hi, hj, hA, hiff⟩
      by_cases hz : e.1 ∈ ZR
      · have hjz := hiff.mp hz
        rcases hR _ hz _ hj hA with h' | h'
        · exact absurd h' hjz
        · refine Or.inl ⟨e.1, mem_filter.mpr ⟨hz, h' ▸ hA⟩, ?_⟩
          rw [← h']
      · have hjz : e.2 ∈ ZC := by by_contra hh; exact hz (hiff.mpr hh)
        rcases hC _ hjz _ hi hA with h' | h'
        · exact absurd h' hz
        · refine Or.inr ⟨e.2, mem_filter.mpr ⟨hjz, h' ▸ hA⟩, ?_⟩
          rw [← h']
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · obtain ⟨hiz, hA⟩ := mem_filter.mp hi
        exact ⟨hZR hiz, hp, hA, ⟨fun _ => hpZ, fun _ => hiz⟩⟩
      · obtain ⟨hjz, hA⟩ := mem_filter.mp hj
        exact ⟨hq, hZC hjz, hA, ⟨fun h => absurd h hqZ, fun h => absurd hjz h⟩⟩
  rw [he, card_union_of_disjoint, card_image_of_injective _ (fun a b e => (Prod.mk.inj e).1),
    card_image_of_injective _ (fun a b e => (Prod.mk.inj e).2)]
  rw [disjoint_left]
  rintro e he₁ he₂
  obtain ⟨i, hi, rfl⟩ := mem_image.mp he₁
  obtain ⟨j, -, hj⟩ := mem_image.mp he₂
  exact hqZ (by rw [(Prod.mk.inj hj).1]; exact (mem_filter.mp hi).1)

end P4Cons

/-! ### Member components of `H - P - p₀ - q` -/

section Comp2

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ} {m : ℕ}

theorem bComp_le_of_IHBound {ZR : Finset ι} {ZC : Finset κ} (hm : IsMemberPart A ZR ZC) {b : ℝ}
    (h : IHBound A ZR ZC b) : bComp A ZR ZC ≤ b := by
  rw [bComp_of_member hm, div_le_iff₀ (Psi_pos A ZR ZC)]; exact h

/-- **The member components of `X₂ = H - P - p₀ - q`** in a 2-connected graph without P4\*
configurations: `K₂` (another thread of length 2), or a part with four attachment edges
(`h ≤ 1`, `split_part_le_one`), or `M₈` (`h ≤ 0.90465`) with a low outer neighbour (its leaf). -/
theorem EvenThreadIn.comp₂_member (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (hncv : ¬ HasCutVertex A R C)
    (hnp : ¬ HasP4 A R C) (h : EvenThreadIn A R C rs cs m)
    (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m)) {Y : Finset ι × Finset κ}
    (hY : Y ∈ comps A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs))
    (hm : IsMemberPart A Y.1 Y.2) :
    (Y.1.card = 1 ∧ Y.2.card = 1) ∨
      (4 ≤ (Y.1.filter fun i => A i (cs 0) ≠ 0).card + (Y.2.filter fun j => A (rs m) j ≠ 0).card ∧
        bComp A Y.1 Y.2 ≤ 1) ∨
      (bComp A Y.1 Y.2 ≤ 0.90465 ∧
        ((∃ i ∈ Y.1, A i (cs 0) ≠ 0 ∧ rdeg A C i ≤ 3) ∨
          (∃ j ∈ Y.2, A (rs m) j ≠ 0 ∧ cdeg A R j ≤ 3))) := by
  have hpart := closedPart_of_mem_comps hY
  obtain ⟨hR, hC⟩ := h.closed_attach hpart
  have hYR : Y.1 ⊆ R := fun i hi => (mem_sdiff.mp (hpart.subR hi)).1
  have hYC : Y.2 ⊆ C := fun j hj => (mem_sdiff.mp (hpart.subC hj)).1
  have hp₀ : cs 0 ∈ C := h.mem_c 0 (by omega)
  have hq : rs m ∈ R := h.mem_r m le_rfl
  have hp₀Y : cs 0 ∉ Y.2 := fun hh =>
    (mem_sdiff.mp (hpart.subC hh)).2 (mem_image_Ico 0 (m + 1) le_rfl (by omega))
  have hqY : rs m ∉ Y.1 := fun hh =>
    (mem_sdiff.mp (hpart.subR hh)).2 (mem_image_Ico 0 (m + 1) (by omega) (by omega))
  obtain ⟨⟨u, hu, huA⟩, ⟨w, hw, hwA⟩⟩ := h.comp₂_attach hncv hY
  have hα1 : 1 ≤ (Y.1.filter fun i => A i (cs 0) ≠ 0).card :=
    card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, huA⟩⟩
  have hβ1 : 1 ≤ (Y.2.filter fun j => A (rs m) j ≠ 0).card :=
    card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, hwA⟩⟩
  have hcap := memberPart_attach_le_two hYR hYC hC4 hm
  have hα2 := hcap.1 (cs 0) hp₀ hp₀Y
  have hβ2 := hcap.2 (rs m) hq hqY
  by_cases h4 : 4 ≤ (Y.1.filter fun i => A i (cs 0) ≠ 0).card +
      (Y.2.filter fun j => A (rs m) j ≠ 0).card
  · refine Or.inr (Or.inl ⟨h4, bComp_le_of_IHBound hm ?_⟩)
    exact split_part_le_one hYR hYC hC4 hm hp₀ hp₀Y (by omega) hq hqY (by omega)
  have hk := edgeBdry_card_two_ends (A := A) hYR hYC hp₀ hq hp₀Y hqY hR hC
  rcases memberPart_trichotomy h01 hC4 hYR hYC hm (by omega)
      (fun i hi hiY ⟨z, hz, hA⟩ => by
        rcases hC z hz i hi hA with h' | h'
        · exact absurd h' hiY
        · rw [h']; exact hb)
      (fun j hj hjY ⟨z, hz, hA⟩ => by
        rcases hR z hz j hj hA with h' | h'
        · exact absurd h' hjY
        · rw [h']; exact ha)
      (by
        have h1 : ((R \ Y.1).filter (fun i => ∃ z ∈ Y.2, A i z ≠ 0)).card ≤ 1 := by
          refine card_le_one.mpr fun a ha' b hb' => ?_
          obtain ⟨ha1, z, hz, hA⟩ := mem_filter.mp ha'
          obtain ⟨hb1, z', hz', hB⟩ := mem_filter.mp hb'
          rcases hC z hz a (mem_sdiff.mp ha1).1 hA with e | e
          · exact absurd e (mem_sdiff.mp ha1).2
          rcases hC z' hz' b (mem_sdiff.mp hb1).1 hB with e' | e'
          · exact absurd e' (mem_sdiff.mp hb1).2
          rw [e, e']
        have h2 : ((C \ Y.2).filter (fun j => ∃ z ∈ Y.1, A z j ≠ 0)).card ≤ 1 := by
          refine card_le_one.mpr fun a ha' b hb' => ?_
          obtain ⟨ha1, z, hz, hA⟩ := mem_filter.mp ha'
          obtain ⟨hb1, z', hz', hB⟩ := mem_filter.mp hb'
          rcases hR z hz a (mem_sdiff.mp ha1).1 hA with e | e
          · exact absurd e (mem_sdiff.mp ha1).2
          rcases hR z' hz' b (mem_sdiff.mp hb1).1 hB with e' | e'
          · exact absurd e' (mem_sdiff.mp hb1).2
          rw [e, e']
        omega) with hP | hK | ⟨eR, eC, tr, hX⟩
  · exact absurd hP hnp
  · exact Or.inl hK
  · right; right
    -- `h(M₈) ≤ 0.90465`
    have hmat : (Matrix.of fun k l => A (eR k) (eC l)) = if tr then E05.transpose else E05 := by
      ext k l; rw [Matrix.of_apply, hX]; split_ifs <;> rfl
    refine ⟨?_, ?_⟩
    · rw [bComp_of_member hm, bComp_member_eq eR eC (h01.mono hYR hYC), hmat]
      split_ifs
      · rw [hRatio_transpose]; exact hRatio_E05_le
      · exact hRatio_E05_le
    · -- the leaf of `M₈`: a vertex of degree 1 in `Z`, of degree `≥ 2` in `H`
      cases tr with
      | false =>
        right
        set j₀ : κ := (eC 2 : κ)
        have hj₀ : j₀ ∈ Y.2 := (eC 2).2
        have hZdeg : (Y.1.filter fun i => A i j₀ ≠ 0).card = 1 := by
          rw [← card_filter_enum eR (fun i => A i j₀ ≠ 0)]
          simp only [j₀, hX, if_false]
          decide
        have hsub : R.filter (fun i => A i j₀ ≠ 0) ⊆
            insert (rs m) (Y.1.filter fun i => A i j₀ ≠ 0) := by
          intro i hi
          obtain ⟨hiR, hA⟩ := mem_filter.mp hi
          rcases hC j₀ hj₀ i hiR hA with h' | h'
          · exact mem_insert_of_mem (mem_filter.mpr ⟨h', hA⟩)
          · rw [h']; exact mem_insert_self _ _
        have hd2 : 2 ≤ cdeg A R j₀ := hmin (.inr j₀) (inr_mem_disjSum.mpr (hYC hj₀))
        have hle := (card_le_card hsub).trans (card_insert_le _ _)
        refine ⟨j₀, hj₀, fun hA0 => ?_, by unfold cdeg; omega⟩
        have hsub' : R.filter (fun i => A i j₀ ≠ 0) ⊆ Y.1.filter fun i => A i j₀ ≠ 0 := by
          intro i hi
          obtain ⟨hiR, hA⟩ := mem_filter.mp hi
          rcases hC j₀ hj₀ i hiR hA with h' | h'
          · exact mem_filter.mpr ⟨h', hA⟩
          · exact absurd (h' ▸ hA) (by simpa using hA0)
        have := card_le_card hsub'
        unfold cdeg at hd2; omega
      | true =>
        left
        set i₀ : ι := (eR 2 : ι)
        have hi₀ : i₀ ∈ Y.1 := (eR 2).2
        have hZdeg : (Y.2.filter fun j => A i₀ j ≠ 0).card = 1 := by
          rw [← card_filter_enum eC (fun j => A i₀ j ≠ 0)]
          simp only [i₀, hX, if_true]
          decide
        have hsub : C.filter (fun j => A i₀ j ≠ 0) ⊆
            insert (cs 0) (Y.2.filter fun j => A i₀ j ≠ 0) := by
          intro j hj
          obtain ⟨hjC, hA⟩ := mem_filter.mp hj
          rcases hR i₀ hi₀ j hjC hA with h' | h'
          · exact mem_insert_of_mem (mem_filter.mpr ⟨h', hA⟩)
          · rw [h']; exact mem_insert_self _ _
        have hd2 : 2 ≤ rdeg A C i₀ := hmin (.inl i₀) (inl_mem_disjSum.mpr (hYR hi₀))
        have hle := (card_le_card hsub).trans (card_insert_le _ _)
        refine ⟨i₀, hi₀, fun hA0 => ?_, by unfold rdeg; omega⟩
        have hsub' : C.filter (fun j => A i₀ j ≠ 0) ⊆ Y.2.filter fun j => A i₀ j ≠ 0 := by
          intro j hj
          obtain ⟨hjC, hA⟩ := mem_filter.mp hj
          rcases hR i₀ hi₀ j hjC hA with h' | h'
          · exact mem_filter.mpr ⟨h', hA⟩
          · exact absurd (h' ▸ hA) (by simpa using hA0)
        have := card_le_card hsub'
        unfold rdeg at hd2; omega

end Comp2

end ABW
