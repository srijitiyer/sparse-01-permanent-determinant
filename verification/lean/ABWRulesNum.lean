import ABWRules2

/-!
# Rule lemmas with the local factors computed (Milestone 5)

* `Psi_delete`: the potential of `H` minus any set of vertices, when every surviving vertex loses at
  most one edge (the situation of every rule: deleted vertices and their neighbourhoods).
* The potentials of the children of threads (P7), loops (P5) and cycles (P2), and the rules with
  their numeric hypotheses discharged from the Milestone-4 rows.

**Exceptional components.** A child bound `B` with `B ≤ cb l` (`l` the degrees in `H` of the
vertices that lose an edge) means: no component of the child is exceptional (each component bound
is `≤ 1`, and the component containing a vertex that drops to degree `≤ 2` has bound `c*`).
-/

open Finset

namespace ABW

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-! ### Deleting a set of vertices -/

omit [DecidableEq ι] in
theorem rdeg_sub (A : ι → κ → ℕ) {C C' : Finset κ} (hC : C' ⊆ C) (i : ι) :
    rdeg A C i = rdeg A C' i + ((C \ C').filter (fun j => A i j ≠ 0)).card := by
  unfold rdeg
  rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff), ← filter_union,
    union_sdiff_of_subset hC]

omit [DecidableEq ι] in
theorem ψ_rdeg_sub (A : ι → κ → ℕ) {C C' : Finset κ} (hC : C' ⊆ C) (i : ι)
    (h1 : ((C \ C').filter (fun j => A i j ≠ 0)).card ≤ 1) :
    ψ (rdeg A C' i) =
      (if ∃ j ∈ C \ C', A i j ≠ 0 then r (rdeg A C i) else 1) * ψ (rdeg A C i) := by
  have e := rdeg_sub A hC i
  split_ifs with h
  · have hpos : 0 < ((C \ C').filter (fun j => A i j ≠ 0)).card := by
      obtain ⟨j, hj, hA⟩ := h
      exact card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, hA⟩⟩
    have : rdeg A C' i = rdeg A C i - 1 := by omega
    rw [this, ψ_pred (by omega)]
  · have h0 : ((C \ C').filter (fun j => A i j ≠ 0)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro j hj hA; exact h ⟨j, hj, hA⟩
    rw [one_mul, e, h0, add_zero]

omit [DecidableEq ι] in
theorem prod_ψ_rdeg_sub (A : ι → κ → ℕ) (R' : Finset ι) {C C' : Finset κ} (hC : C' ⊆ C)
    (h1 : ∀ i ∈ R', ((C \ C').filter (fun j => A i j ≠ 0)).card ≤ 1) :
    ∏ i ∈ R', ψ (rdeg A C' i) =
      (∏ i ∈ R'.filter (fun i => ∃ j ∈ C \ C', A i j ≠ 0), r (rdeg A C i)) *
        ∏ i ∈ R', ψ (rdeg A C i) := by
  rw [prod_filter, ← prod_mul_distrib]
  exact prod_congr rfl fun i hi => ψ_rdeg_sub A hC i (h1 i hi)

/-- **The potential after deleting vertices.** Delete the rows `R \ R'` and the columns `C \ C'`.
If every surviving vertex loses at most one edge, then `Ψ` changes by `μ⁻¹` and `ψ(d)⁻¹` for every
deleted vertex of degree `d`, and by `r(d)` for every surviving vertex of degree `d` that loses
an edge. -/
theorem Psi_delete (A : ι → κ → ℕ) {R R' : Finset ι} {C C' : Finset κ} (hR : R' ⊆ R)
    (hC : C' ⊆ C)
    (h1R : ∀ i ∈ R', ((C \ C').filter (fun j => A i j ≠ 0)).card ≤ 1)
    (h1C : ∀ j ∈ C', ((R \ R').filter (fun i => A i j ≠ 0)).card ≤ 1) :
    Psi A R' C' = Psi A R C * (μ⁻¹ ^ ((R \ R').card + (C \ C').card) /
      ((∏ i ∈ R \ R', ψ (rdeg A C i)) * ∏ j ∈ C \ C', ψ (cdeg A R j)) *
      ((∏ i ∈ R'.filter (fun i => ∃ j ∈ C \ C', A i j ≠ 0), r (rdeg A C i)) *
        ∏ j ∈ C'.filter (fun j => ∃ i ∈ R \ R', A i j ≠ 0), r (cdeg A R j))) := by
  have hrow := prod_ψ_rdeg_sub A R' hC h1R
  have hcol : ∏ j ∈ C', ψ (cdeg A R' j) =
      (∏ j ∈ C'.filter (fun j => ∃ i ∈ R \ R', A i j ≠ 0), r (cdeg A R j)) *
        ∏ j ∈ C', ψ (cdeg A R j) := prod_ψ_rdeg_sub (fun j i => A i j) C' hR h1C
  have hμ := μ_pos
  have hX : (∏ i ∈ R \ R', ψ (rdeg A C i)) ≠ 0 := (prod_pos fun i _ => ψ_pos _).ne'
  have hY : (∏ j ∈ C \ C', ψ (cdeg A R j)) ≠ 0 := (prod_pos fun j _ => ψ_pos _).ne'
  unfold Psi
  rw [hrow, hcol, ← prod_sdiff hR (f := fun i => ψ (rdeg A C i)),
    ← prod_sdiff hC (f := fun j => ψ (cdeg A R j)), ← card_sdiff_add_card_eq_card hR,
    ← card_sdiff_add_card_eq_card hC, inv_pow]
  field_simp
  ring

/-- `Psi_delete` with the deleted sets `X ⊆ R`, `Y ⊆ C` given directly. -/
theorem Psi_delete' (A : ι → κ → ℕ) {R X : Finset ι} {C Y : Finset κ} (hX : X ⊆ R) (hY : Y ⊆ C)
    (h1R : ∀ i ∈ R \ X, (Y.filter (fun j => A i j ≠ 0)).card ≤ 1)
    (h1C : ∀ j ∈ C \ Y, (X.filter (fun i => A i j ≠ 0)).card ≤ 1) :
    Psi A (R \ X) (C \ Y) = Psi A R C * (μ⁻¹ ^ (X.card + Y.card) /
      ((∏ i ∈ X, ψ (rdeg A C i)) * ∏ j ∈ Y, ψ (cdeg A R j)) *
      ((∏ i ∈ (R \ X).filter (fun i => ∃ j ∈ Y, A i j ≠ 0), r (rdeg A C i)) *
        ∏ j ∈ (C \ Y).filter (fun j => ∃ i ∈ X, A i j ≠ 0), r (cdeg A R j))) := by
  have := Psi_delete A (R := R) (R' := R \ X) (C := C) (C' := C \ Y) sdiff_subset sdiff_subset
    (by simpa only [sdiff_sdiff_eq_self hY] using h1R)
    (by simpa only [sdiff_sdiff_eq_self hX] using h1C)
  simpa only [sdiff_sdiff_eq_self hX, sdiff_sdiff_eq_self hY] using this

/-! ### Degree lists (to use the Milestone-4 rows, which are stated for lists of degrees) -/

/-- The degrees `f x` of the elements of `s`, as a list. -/
noncomputable def degList {α : Type*} (s : Finset α) (f : α → ℕ) : List ℕ := s.toList.map f

theorem prod_degList {α : Type*} (s : Finset α) (f : α → ℕ) :
    ((degList s f).map r).prod = ∏ x ∈ s, r (f x) := by
  rw [degList, List.map_map, Finset.prod_map_toList]; rfl

theorem length_degList {α : Type*} (s : Finset α) (f : α → ℕ) :
    (degList s f).length = s.card := by
  simp [degList]

theorem prod_r_nonneg' {α : Type*} (s : Finset α) (f : α → ℕ) : 0 ≤ ∏ x ∈ s, r (f x) :=
  prod_nonneg fun _ _ => (r_pos _).le

/-! ### Small degree computations -/

omit [DecidableEq ι] in
theorem rdeg_eq_two {A : ι → κ → ℕ} {C : Finset κ} {i : ι} {j₁ j₂ : κ} (hj₁ : j₁ ∈ C)
    (hj₂ : j₂ ∈ C) (hne : j₁ ≠ j₂) (h₁ : A i j₁ ≠ 0) (h₂ : A i j₂ ≠ 0)
    (hrow : ∀ j ∈ C, A i j ≠ 0 → j = j₁ ∨ j = j₂) : rdeg A C i = 2 := by
  have : C.filter (fun j => A i j ≠ 0) = {j₁, j₂} := by
    ext j
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hj, hA⟩; exact hrow j hj hA
    · rintro (rfl | rfl)
      · exact ⟨hj₁, h₁⟩
      · exact ⟨hj₂, h₂⟩
  unfold rdeg; rw [this, card_pair hne]

omit [DecidableEq κ] in
theorem cdeg_eq_two {A : ι → κ → ℕ} {R : Finset ι} {j : κ} {i₁ i₂ : ι} (hi₁ : i₁ ∈ R)
    (hi₂ : i₂ ∈ R) (hne : i₁ ≠ i₂) (h₁ : A i₁ j ≠ 0) (h₂ : A i₂ j ≠ 0)
    (hcol : ∀ i ∈ R, A i j ≠ 0 → i = i₁ ∨ i = i₂) : cdeg A R j = 2 :=
  rdeg_eq_two (A := fun j i => A i j) hi₁ hi₂ hne h₁ h₂ hcol

theorem card_image_Ico {α : Type*} [DecidableEq α] (f : ℕ → α) {a b : ℕ}
    (hf : ∀ k, a ≤ k → k < b → ∀ j, a ≤ j → j < b → f k = f j → k = j) :
    ((Ico a b).image f).card = b - a := by
  rw [card_image_of_injOn, Nat.card_Ico]
  intro x hx y hy e
  have hx' := mem_Ico.mp hx; have hy' := mem_Ico.mp hy
  exact hf x hx'.1 hx'.2 y hy'.1 hy'.2 e

theorem prod_image_Ico {α : Type*} [DecidableEq α] (f : ℕ → α) (g : α → ℝ) {a b : ℕ}
    (hf : ∀ k, a ≤ k → k < b → ∀ j, a ≤ j → j < b → f k = f j → k = j) :
    ∏ x ∈ (Ico a b).image f, g x = ∏ k ∈ Ico a b, g (f k) := by
  rw [prod_image]
  intro x hx y hy e
  have hx' := mem_Ico.mp hx; have hy' := mem_Ico.mp hy
  exact hf x hx'.1 hx'.2 y hy'.1 hy'.2 e

theorem prod_Ico_const_of {g : ℕ → ℝ} {a b : ℕ} {x : ℝ} (h : ∀ k, a ≤ k → k < b → g k = x) :
    ∏ k ∈ Ico a b, g k = x ^ (b - a) := by
  rw [prod_congr rfl (fun k hk => h k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2), prod_const,
    Nat.card_Ico]

/-! ### Threads (rule P7) -/

section ThreadPsi

variable {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ} {m : ℕ}

omit [DecidableEq ι] in
theorem EvenThreadIn.rdeg_r (h : EvenThreadIn A R C rs cs m) {k : ℕ} (hk : k < m) :
    rdeg A C (rs k) = 2 :=
  rdeg_eq_two (h.mem_c k (by omega)) (h.mem_c (k + 1) (by omega))
    (fun e => by have := h.inj_c k (by omega) (k + 1) (by omega) e; omega)
    (by rw [h.e1 k (by omega)]; norm_num) (by rw [h.e2 k hk]; norm_num) (h.row k hk)

omit [DecidableEq κ] in
theorem EvenThreadIn.cdeg_c (h : EvenThreadIn A R C rs cs m) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ m) :
    cdeg A R (cs k) = 2 := by
  refine cdeg_eq_two (h.mem_r (k - 1) (by omega)) (h.mem_r k hk)
    (fun e => by have := h.inj_r (k - 1) (by omega) k hk e; omega) ?_
    (by rw [h.e1 k hk]; norm_num) (h.col k h1 hk)
  have := h.e2 (k - 1) (by omega)
  rw [Nat.sub_add_cancel h1] at this; rw [this]; norm_num

/-- The first child of an even thread (`H - P`, the ends `p₀ = cs 0`, `q = rs m` survive). -/
theorem EvenThreadIn.Psi_child₁ (h : EvenThreadIn A R C rs cs m) :
    Psi A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) =
      Psi A R C * (μ⁻¹ ^ (2 * m) * θ⁻¹ ^ (2 * m) *
        (r (cdeg A R (cs 0)) * r (rdeg A C (rs m)))) := by
  set X := (Ico 0 m).image rs with hXd
  set Y := (Ico 1 (m + 1)).image cs with hYd
  have hX : X ⊆ R := by
    intro i hi; obtain ⟨k, hk, rfl⟩ := mem_image.mp hi; exact h.mem_r k (by simp at hk; omega)
  have hY : Y ⊆ C := by
    intro j hj; obtain ⟨k, hk, rfl⟩ := mem_image.mp hj; exact h.mem_c k (by simp at hk; omega)
  have hrowY : ∀ i ∈ R, ∀ k, 1 ≤ k → k ≤ m → A i (cs k) ≠ 0 → i ∉ X → i = rs m ∧ k = m := by
    intro i hi k h1 h2 hA hiX
    rcases h.col k h1 h2 i hi hA with e | e
    · exact absurd (mem_image.mpr ⟨k - 1, by simp; omega, e.symm⟩) hiX
    · rcases Nat.lt_or_ge k m with hk | hk
      · exact absurd (mem_image.mpr ⟨k, by simp; omega, e.symm⟩) hiX
      · exact ⟨by rw [e, show k = m by omega], by omega⟩
  have hcolX : ∀ j ∈ C, ∀ k, k < m → A (rs k) j ≠ 0 → j ∉ Y → j = cs 0 ∧ k = 0 := by
    intro j hj k hk hA hjY
    rcases h.row k hk j hj hA with e | e
    · rcases Nat.eq_zero_or_pos k with h0 | h0
      · exact ⟨by rw [e, h0], h0⟩
      · exact absurd (mem_image.mpr ⟨k, by simp; omega, e.symm⟩) hjY
    · exact absurd (mem_image.mpr ⟨k + 1, by simp; omega, e.symm⟩) hjY
  have hrm : rs m ∉ X := by
    intro hm; obtain ⟨k, hk, e⟩ := mem_image.mp hm
    have := h.inj_r k (by simp at hk; omega) m le_rfl e; simp at hk; omega
  have hc0 : cs 0 ∉ Y := by
    intro hm; obtain ⟨k, hk, e⟩ := mem_image.mp hm
    have := h.inj_c k (by simp at hk; omega) 0 (by omega) e; simp at hk; omega
  have h1R : ∀ i ∈ R \ X, (Y.filter (fun j => A i j ≠ 0)).card ≤ 1 := by
    intro i hi
    rw [mem_sdiff] at hi
    calc _ ≤ ({cs m} : Finset κ).card := by
          apply card_le_card
          intro j hj
          obtain ⟨hjY, hA⟩ := mem_filter.mp hj
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hjY
          have hk' := mem_Ico.mp hk
          have := hrowY i hi.1 k hk'.1 (by omega) hA hi.2
          rw [this.2]; exact mem_singleton_self _
      _ = 1 := card_singleton _
  have h1C : ∀ j ∈ C \ Y, (X.filter (fun i => A i j ≠ 0)).card ≤ 1 := by
    intro j hj
    rw [mem_sdiff] at hj
    calc _ ≤ ({rs 0} : Finset ι).card := by
          apply card_le_card
          intro i hi
          obtain ⟨hiX, hA⟩ := mem_filter.mp hi
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hiX
          have := hcolX j hj.1 k (mem_Ico.mp hk).2 hA hj.2
          rw [this.2]; exact mem_singleton_self _
      _ = 1 := card_singleton _
  have fR : (R \ X).filter (fun i => ∃ j ∈ Y, A i j ≠ 0) = {rs m} := by
    ext i
    simp only [mem_filter, mem_sdiff, mem_singleton]
    constructor
    · rintro ⟨⟨hi, hiX⟩, j, hjY, hA⟩
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hjY
      exact (hrowY i hi k (mem_Ico.mp hk).1 (by have := (mem_Ico.mp hk).2; omega) hA hiX).1
    · rintro rfl
      exact ⟨⟨h.mem_r m le_rfl, hrm⟩, cs m, mem_image.mpr ⟨m, by simp; exact h.one_le, rfl⟩,
        by rw [h.e1 m le_rfl]; norm_num⟩
  have fC : (C \ Y).filter (fun j => ∃ i ∈ X, A i j ≠ 0) = {cs 0} := by
    ext j
    simp only [mem_filter, mem_sdiff, mem_singleton]
    constructor
    · rintro ⟨⟨hj, hjY⟩, i, hiX, hA⟩
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hiX
      exact (hcolX j hj k (mem_Ico.mp hk).2 hA hjY).1
    · rintro rfl
      exact ⟨⟨h.mem_c 0 (by omega), hc0⟩, rs 0, mem_image.mpr ⟨0, by simp; exact h.one_le, rfl⟩,
        by rw [h.e1 0 (by omega)]; norm_num⟩
  have injr : ∀ k, 0 ≤ k → k < m → ∀ j, 0 ≤ j → j < m → rs k = rs j → k = j :=
    fun k _ hk j _ hj e => h.inj_r k (by omega) j (by omega) e
  have injc : ∀ k, 1 ≤ k → k < m + 1 → ∀ j, 1 ≤ j → j < m + 1 → cs k = cs j → k = j :=
    fun k _ hk j _ hj e => h.inj_c k (by omega) j (by omega) e
  have cX : X.card = m := by rw [hXd, card_image_Ico rs injr]; simp
  have cY : Y.card = m := by rw [hYd, card_image_Ico cs injc]; simp
  have pX : ∏ i ∈ X, ψ (rdeg A C i) = θ ^ m := by
    rw [hXd, prod_image_Ico rs (fun i => ψ (rdeg A C i)) injr,
      prod_Ico_const_of (x := θ) (fun k _ hk => by rw [h.rdeg_r hk, ψ_two])]; simp
  have pY : ∏ j ∈ Y, ψ (cdeg A R j) = θ ^ m := by
    rw [hYd, prod_image_Ico cs (fun j => ψ (cdeg A R j)) injc,
      prod_Ico_const_of (x := θ) (fun k h1 hk => by rw [h.cdeg_c h1 (by omega), ψ_two])]; simp
  rw [Psi_delete' A hX hY h1R h1C, fR, fC, prod_singleton, prod_singleton, cX, cY, pX, pY]
  have hθ := θ_pos; have hμ := μ_pos
  rw [inv_pow, inv_pow, inv_pow]
  field_simp
  ring

/-- The second child of an even thread (`H - P - p₀ - q`). The vertices that lose an edge are the
other neighbours of `p₀` (rows) and of `q` (columns). -/
theorem EvenThreadIn.Psi_child₂ (h : EvenThreadIn A R C rs cs m) :
    Psi A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) =
      Psi A R C * (μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m) /
        (ψ (cdeg A R (cs 0)) * ψ (rdeg A C (rs m))) *
        ((∏ i ∈ (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0),
            r (rdeg A C i)) *
          ∏ j ∈ (C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0),
            r (cdeg A R j))) := by
  set X := (Ico 0 (m + 1)).image rs with hXd
  set Y := (Ico 0 (m + 1)).image cs with hYd
  have hX : X ⊆ R := by
    intro i hi; obtain ⟨k, hk, rfl⟩ := mem_image.mp hi; exact h.mem_r k (by simp at hk; omega)
  have hY : Y ⊆ C := by
    intro j hj; obtain ⟨k, hk, rfl⟩ := mem_image.mp hj; exact h.mem_c k (by simp at hk; omega)
  have hrowY : ∀ i ∈ R, ∀ k, k ≤ m → A i (cs k) ≠ 0 → i ∉ X → k = 0 := by
    intro i hi k h2 hA hiX
    by_contra hk0
    rcases h.col k (by omega) h2 i hi hA with e | e
    · exact hiX (mem_image.mpr ⟨k - 1, by simp; omega, e.symm⟩)
    · exact hiX (mem_image.mpr ⟨k, by simp; omega, e.symm⟩)
  have hcolX : ∀ j ∈ C, ∀ k, k ≤ m → A (rs k) j ≠ 0 → j ∉ Y → k = m := by
    intro j hj k hk hA hjY
    by_contra hkm
    rcases h.row k (by omega) j hj hA with e | e
    · exact hjY (mem_image.mpr ⟨k, by simp; omega, e.symm⟩)
    · exact hjY (mem_image.mpr ⟨k + 1, by simp; omega, e.symm⟩)
  have h1R : ∀ i ∈ R \ X, (Y.filter (fun j => A i j ≠ 0)).card ≤ 1 := by
    intro i hi
    rw [mem_sdiff] at hi
    calc _ ≤ ({cs 0} : Finset κ).card := by
          apply card_le_card
          intro j hj
          obtain ⟨hjY, hA⟩ := mem_filter.mp hj
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hjY
          have := hrowY i hi.1 k (by simp at hk; omega) hA hi.2
          rw [this]; exact mem_singleton_self _
      _ = 1 := card_singleton _
  have h1C : ∀ j ∈ C \ Y, (X.filter (fun i => A i j ≠ 0)).card ≤ 1 := by
    intro j hj
    rw [mem_sdiff] at hj
    calc _ ≤ ({rs m} : Finset ι).card := by
          apply card_le_card
          intro i hi
          obtain ⟨hiX, hA⟩ := mem_filter.mp hi
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hiX
          have := hcolX j hj.1 k (by simp at hk; omega) hA hj.2
          rw [this]; exact mem_singleton_self _
      _ = 1 := card_singleton _
  have fR : (R \ X).filter (fun i => ∃ j ∈ Y, A i j ≠ 0) =
      (R \ X).filter (fun i => A i (cs 0) ≠ 0) := by
    refine filter_congr fun i hi => ⟨fun ⟨j, hjY, hA⟩ => ?_, fun hA =>
      ⟨cs 0, mem_image.mpr ⟨0, by simp, rfl⟩, hA⟩⟩
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hjY
    rw [mem_sdiff] at hi
    have := hrowY i hi.1 k (by simp at hk; omega) hA hi.2
    rwa [this] at hA
  have fC : (C \ Y).filter (fun j => ∃ i ∈ X, A i j ≠ 0) =
      (C \ Y).filter (fun j => A (rs m) j ≠ 0) := by
    refine filter_congr fun j hj => ⟨fun ⟨i, hiX, hA⟩ => ?_, fun hA =>
      ⟨rs m, mem_image.mpr ⟨m, by simp, rfl⟩, hA⟩⟩
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hiX
    rw [mem_sdiff] at hj
    have := hcolX j hj.1 k (by simp at hk; omega) hA hj.2
    rwa [this] at hA
  have injr : ∀ k, 0 ≤ k → k < m + 1 → ∀ j, 0 ≤ j → j < m + 1 → rs k = rs j → k = j :=
    fun k _ hk j _ hj e => h.inj_r k (by omega) j (by omega) e
  have injc : ∀ k, 0 ≤ k → k < m + 1 → ∀ j, 0 ≤ j → j < m + 1 → cs k = cs j → k = j :=
    fun k _ hk j _ hj e => h.inj_c k (by omega) j (by omega) e
  have cX : X.card = m + 1 := by rw [hXd, card_image_Ico rs injr]; simp
  have cY : Y.card = m + 1 := by rw [hYd, card_image_Ico cs injc]; simp
  have pX : ∏ i ∈ X, ψ (rdeg A C i) = θ ^ m * ψ (rdeg A C (rs m)) := by
    rw [hXd, prod_image_Ico rs (fun i => ψ (rdeg A C i)) injr, prod_Ico_succ_top (Nat.zero_le m),
      prod_Ico_const_of (x := θ) (fun k _ hk => by rw [h.rdeg_r hk, ψ_two])]; simp
  have pY : ∏ j ∈ Y, ψ (cdeg A R j) = ψ (cdeg A R (cs 0)) * θ ^ m := by
    rw [hYd, prod_image_Ico cs (fun j => ψ (cdeg A R j)) injc,
      prod_eq_prod_Ico_succ_bot (by omega : 0 < m + 1),
      prod_Ico_const_of (x := θ) (fun k h1 hk => by rw [h.cdeg_c h1 (by omega), ψ_two])]; simp
  rw [Psi_delete' A hX hY h1R h1C, fR, fC, cX, cY, pX, pY]
  have hθ := θ_pos; have hμ := μ_pos
  have := ψ_pos (cdeg A R (cs 0)); have := ψ_pos (rdeg A C (rs m))
  congr 2
  rw [inv_pow, inv_pow, inv_pow]
  field_simp
  ring

omit [DecidableEq ι] in
theorem OddThreadIn.rdeg_r (h : OddThreadIn A R C rs cs m) {k : ℕ} (hk : k ≤ m) :
    rdeg A C (rs k) = 2 :=
  rdeg_eq_two (h.mem_c k (by omega)) (h.mem_c (k + 1) (by omega))
    (fun e => by have := h.inj_c k (by omega) (k + 1) (by omega) e; omega)
    (by rw [h.e1 k hk]; norm_num) (by rw [h.e2 k hk]; norm_num) (h.row k hk)

omit [DecidableEq κ] in
theorem OddThreadIn.cdeg_c (h : OddThreadIn A R C rs cs m) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ m) :
    cdeg A R (cs k) = 2 := by
  refine cdeg_eq_two (h.mem_r (k - 1) (by omega)) (h.mem_r k hk)
    (fun e => by have := h.inj_r (k - 1) (by omega) k hk e; omega) ?_
    (by rw [h.e1 k hk]; norm_num) (h.col k h1 hk)
  have := h.e2 (k - 1) (by omega)
  rw [Nat.sub_add_cancel h1] at this; rw [this]; norm_num

/-- The first child of an odd thread, `H - P - p₀` (`p₀ = cs 0`, `q = cs (m+1)`). -/
theorem OddThreadIn.Psi_child₁ (h : OddThreadIn A R C rs cs m) :
    Psi A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) =
      Psi A R C * (μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m + 1) / ψ (cdeg A R (cs 0)) *
        r (cdeg A R (cs (m + 1))) *
        ∏ i ∈ (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0), r (rdeg A C i)) := by
  set X := (Ico 0 (m + 1)).image rs with hXd
  set Y := (Ico 0 (m + 1)).image cs with hYd
  have hX : X ⊆ R := by
    intro i hi; obtain ⟨k, hk, rfl⟩ := mem_image.mp hi; exact h.mem_r k (by simp at hk; omega)
  have hY : Y ⊆ C := by
    intro j hj; obtain ⟨k, hk, rfl⟩ := mem_image.mp hj; exact h.mem_c k (by simp at hk; omega)
  have hrowY : ∀ i ∈ R, ∀ k, k ≤ m → A i (cs k) ≠ 0 → i ∉ X → k = 0 := by
    intro i hi k h2 hA hiX
    by_contra hk0
    rcases h.col k (by omega) h2 i hi hA with e | e
    · exact hiX (mem_image.mpr ⟨k - 1, by simp; omega, e.symm⟩)
    · exact hiX (mem_image.mpr ⟨k, by simp; omega, e.symm⟩)
  have hcolX : ∀ j ∈ C, ∀ k, k ≤ m → A (rs k) j ≠ 0 → j ∉ Y → k = m ∧ j = cs (m + 1) := by
    intro j hj k hk hA hjY
    rcases h.row k hk j hj hA with e | e
    · exact absurd (mem_image.mpr ⟨k, by simp; omega, e.symm⟩) hjY
    · rcases Nat.lt_or_ge k m with hkm | hkm
      · exact absurd (mem_image.mpr ⟨k + 1, by simp; omega, e.symm⟩) hjY
      · exact ⟨by omega, by rw [e, show k = m by omega]⟩
  have hq : cs (m + 1) ∉ Y := by
    intro hm; obtain ⟨k, hk, e⟩ := mem_image.mp hm
    have := h.inj_c k (by simp at hk; omega) (m + 1) le_rfl e; simp at hk; omega
  have h1R : ∀ i ∈ R \ X, (Y.filter (fun j => A i j ≠ 0)).card ≤ 1 := by
    intro i hi
    rw [mem_sdiff] at hi
    calc _ ≤ ({cs 0} : Finset κ).card := by
          apply card_le_card
          intro j hj
          obtain ⟨hjY, hA⟩ := mem_filter.mp hj
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hjY
          have := hrowY i hi.1 k (by simp at hk; omega) hA hi.2
          rw [this]; exact mem_singleton_self _
      _ = 1 := card_singleton _
  have h1C : ∀ j ∈ C \ Y, (X.filter (fun i => A i j ≠ 0)).card ≤ 1 := by
    intro j hj
    rw [mem_sdiff] at hj
    calc _ ≤ ({rs m} : Finset ι).card := by
          apply card_le_card
          intro i hi
          obtain ⟨hiX, hA⟩ := mem_filter.mp hi
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hiX
          have := hcolX j hj.1 k (by simp at hk; omega) hA hj.2
          rw [this.1]; exact mem_singleton_self _
      _ = 1 := card_singleton _
  have fR : (R \ X).filter (fun i => ∃ j ∈ Y, A i j ≠ 0) =
      (R \ X).filter (fun i => A i (cs 0) ≠ 0) := by
    refine filter_congr fun i hi => ⟨fun ⟨j, hjY, hA⟩ => ?_, fun hA =>
      ⟨cs 0, mem_image.mpr ⟨0, by simp, rfl⟩, hA⟩⟩
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hjY
    rw [mem_sdiff] at hi
    have := hrowY i hi.1 k (by simp at hk; omega) hA hi.2
    rwa [this] at hA
  have fC : (C \ Y).filter (fun j => ∃ i ∈ X, A i j ≠ 0) = {cs (m + 1)} := by
    ext j
    simp only [mem_filter, mem_sdiff, mem_singleton]
    constructor
    · rintro ⟨⟨hj, hjY⟩, i, hiX, hA⟩
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hiX
      exact (hcolX j hj k (by simp at hk; omega) hA hjY).2
    · rintro rfl
      exact ⟨⟨h.mem_c (m + 1) le_rfl, hq⟩, rs m, mem_image.mpr ⟨m, by simp, rfl⟩,
        by rw [h.e2 m le_rfl]; norm_num⟩
  have injr : ∀ k, 0 ≤ k → k < m + 1 → ∀ j, 0 ≤ j → j < m + 1 → rs k = rs j → k = j :=
    fun k _ hk j _ hj e => h.inj_r k (by omega) j (by omega) e
  have injc : ∀ k, 0 ≤ k → k < m + 1 → ∀ j, 0 ≤ j → j < m + 1 → cs k = cs j → k = j :=
    fun k _ hk j _ hj e => h.inj_c k (by omega) j (by omega) e
  have cX : X.card = m + 1 := by rw [hXd, card_image_Ico rs injr]; simp
  have cY : Y.card = m + 1 := by rw [hYd, card_image_Ico cs injc]; simp
  have pX : ∏ i ∈ X, ψ (rdeg A C i) = θ ^ (m + 1) := by
    rw [hXd, prod_image_Ico rs (fun i => ψ (rdeg A C i)) injr,
      prod_Ico_const_of (x := θ) (fun k _ hk => by rw [h.rdeg_r (by omega), ψ_two])]; simp
  have pY : ∏ j ∈ Y, ψ (cdeg A R j) = ψ (cdeg A R (cs 0)) * θ ^ m := by
    rw [hYd, prod_image_Ico cs (fun j => ψ (cdeg A R j)) injc,
      prod_eq_prod_Ico_succ_bot (by omega : 0 < m + 1),
      prod_Ico_const_of (x := θ) (fun k h1 hk => by rw [h.cdeg_c h1 (by omega), ψ_two])]; simp
  rw [Psi_delete' A hX hY h1R h1C, fR, fC, cX, cY, pX, pY, prod_singleton]
  have hθ := θ_pos; have hμ := μ_pos
  have := ψ_pos (cdeg A R (cs 0))
  rw [inv_pow, inv_pow, inv_pow]
  field_simp
  ring

/-- The second child of an odd thread, `H - P - q`. -/
theorem OddThreadIn.Psi_child₂ (h : OddThreadIn A R C rs cs m) :
    Psi A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs) =
      Psi A R C * (μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m + 1) / ψ (cdeg A R (cs (m + 1))) *
        r (cdeg A R (cs 0)) *
        ∏ i ∈ (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0),
          r (rdeg A C i)) := by
  set X := (Ico 0 (m + 1)).image rs with hXd
  set Y := (Ico 1 (m + 2)).image cs with hYd
  have hX : X ⊆ R := by
    intro i hi; obtain ⟨k, hk, rfl⟩ := mem_image.mp hi; exact h.mem_r k (by simp at hk; omega)
  have hY : Y ⊆ C := by
    intro j hj; obtain ⟨k, hk, rfl⟩ := mem_image.mp hj; exact h.mem_c k (by simp at hk; omega)
  have hrowY : ∀ i ∈ R, ∀ k, 1 ≤ k → k ≤ m + 1 → A i (cs k) ≠ 0 → i ∉ X → k = m + 1 := by
    intro i hi k h1 h2 hA hiX
    by_contra hk0
    rcases h.col k h1 (by omega) i hi hA with e | e
    · exact hiX (mem_image.mpr ⟨k - 1, by simp; omega, e.symm⟩)
    · exact hiX (mem_image.mpr ⟨k, by simp; omega, e.symm⟩)
  have hcolX : ∀ j ∈ C, ∀ k, k ≤ m → A (rs k) j ≠ 0 → j ∉ Y → k = 0 ∧ j = cs 0 := by
    intro j hj k hk hA hjY
    rcases h.row k hk j hj hA with e | e
    · rcases Nat.eq_zero_or_pos k with h0 | h0
      · exact ⟨h0, by rw [e, h0]⟩
      · exact absurd (mem_image.mpr ⟨k, by simp; omega, e.symm⟩) hjY
    · exact absurd (mem_image.mpr ⟨k + 1, by simp; omega, e.symm⟩) hjY
  have hp : cs 0 ∉ Y := by
    intro hm; obtain ⟨k, hk, e⟩ := mem_image.mp hm
    have := h.inj_c k (by simp at hk; omega) 0 (by omega) e; simp at hk; omega
  have h1R : ∀ i ∈ R \ X, (Y.filter (fun j => A i j ≠ 0)).card ≤ 1 := by
    intro i hi
    rw [mem_sdiff] at hi
    calc _ ≤ ({cs (m + 1)} : Finset κ).card := by
          apply card_le_card
          intro j hj
          obtain ⟨hjY, hA⟩ := mem_filter.mp hj
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hjY
          have hk' := mem_Ico.mp hk
          have := hrowY i hi.1 k hk'.1 (by omega) hA hi.2
          rw [this]; exact mem_singleton_self _
      _ = 1 := card_singleton _
  have h1C : ∀ j ∈ C \ Y, (X.filter (fun i => A i j ≠ 0)).card ≤ 1 := by
    intro j hj
    rw [mem_sdiff] at hj
    calc _ ≤ ({rs 0} : Finset ι).card := by
          apply card_le_card
          intro i hi
          obtain ⟨hiX, hA⟩ := mem_filter.mp hi
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hiX
          have := hcolX j hj.1 k (by simp at hk; omega) hA hj.2
          rw [this.1]; exact mem_singleton_self _
      _ = 1 := card_singleton _
  have fR : (R \ X).filter (fun i => ∃ j ∈ Y, A i j ≠ 0) =
      (R \ X).filter (fun i => A i (cs (m + 1)) ≠ 0) := by
    refine filter_congr fun i hi => ⟨fun ⟨j, hjY, hA⟩ => ?_, fun hA =>
      ⟨cs (m + 1), mem_image.mpr ⟨m + 1, by simp, rfl⟩, hA⟩⟩
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hjY
    rw [mem_sdiff] at hi
    have hk' := mem_Ico.mp hk
    have := hrowY i hi.1 k hk'.1 (by omega) hA hi.2
    rwa [this] at hA
  have fC : (C \ Y).filter (fun j => ∃ i ∈ X, A i j ≠ 0) = {cs 0} := by
    ext j
    simp only [mem_filter, mem_sdiff, mem_singleton]
    constructor
    · rintro ⟨⟨hj, hjY⟩, i, hiX, hA⟩
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hiX
      exact (hcolX j hj k (by simp at hk; omega) hA hjY).2
    · rintro rfl
      exact ⟨⟨h.mem_c 0 (by omega), hp⟩, rs 0, mem_image.mpr ⟨0, by simp, rfl⟩,
        by rw [h.e1 0 (by omega)]; norm_num⟩
  have injr : ∀ k, 0 ≤ k → k < m + 1 → ∀ j, 0 ≤ j → j < m + 1 → rs k = rs j → k = j :=
    fun k _ hk j _ hj e => h.inj_r k (by omega) j (by omega) e
  have injc : ∀ k, 1 ≤ k → k < m + 2 → ∀ j, 1 ≤ j → j < m + 2 → cs k = cs j → k = j :=
    fun k _ hk j _ hj e => h.inj_c k (by omega) j (by omega) e
  have cX : X.card = m + 1 := by rw [hXd, card_image_Ico rs injr]; simp
  have cY : Y.card = m + 1 := by rw [hYd, card_image_Ico cs injc]; omega
  have pX : ∏ i ∈ X, ψ (rdeg A C i) = θ ^ (m + 1) := by
    rw [hXd, prod_image_Ico rs (fun i => ψ (rdeg A C i)) injr,
      prod_Ico_const_of (x := θ) (fun k _ hk => by rw [h.rdeg_r (by omega), ψ_two])]; simp
  have pY : ∏ j ∈ Y, ψ (cdeg A R j) = θ ^ m * ψ (cdeg A R (cs (m + 1))) := by
    rw [hYd, prod_image_Ico cs (fun j => ψ (cdeg A R j)) injc,
      prod_Ico_succ_top (by omega : 1 ≤ m + 1),
      prod_Ico_const_of (x := θ) (fun k h1 hk => by rw [h.cdeg_c h1 (by omega), ψ_two])]; simp
  rw [Psi_delete' A hX hY h1R h1C, fR, fC, cX, cY, pX, pY, prod_singleton]
  have hθ := θ_pos; have hμ := μ_pos
  have := ψ_pos (cdeg A R (cs (m + 1)))
  rw [inv_pow, inv_pow, inv_pow]
  field_simp
  ring

/-- A loop thread `cs 0 - rs 0 - cs 1 - ⋯ - cs m - rs m - cs 0` at `p = cs 0` whose other vertices
have degree 2 (the hypotheses of identity (I4), `permSub_loop`). -/
structure LoopIn (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (rs : ℕ → ι) (cs : ℕ → κ)
    (m : ℕ) : Prop where
  one_le : 1 ≤ m
  mem_r : ∀ k ≤ m, rs k ∈ R
  mem_c : ∀ k ≤ m, cs k ∈ C
  loop : cs (m + 1) = cs 0
  inj_r : ∀ k ≤ m, ∀ j ≤ m, rs k = rs j → k = j
  inj_c : ∀ k ≤ m, ∀ j ≤ m, cs k = cs j → k = j
  row : ∀ k ≤ m, ∀ c' ∈ C, A (rs k) c' ≠ 0 → c' = cs k ∨ c' = cs (k + 1)
  col : ∀ k, 1 ≤ k → k ≤ m → ∀ r' ∈ R, A r' (cs k) ≠ 0 → r' = rs (k - 1) ∨ r' = rs k
  e1 : ∀ k ≤ m, A (rs k) (cs k) = 1
  e2 : ∀ k ≤ m, A (rs k) (cs (k + 1)) = 1

theorem LoopIn.permSub_eq (h : LoopIn A R C rs cs m) :
    permSub A R C = 2 * permSub A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) :=
  permSub_loop A rs cs m h.one_le R C h.mem_r h.mem_c h.loop h.inj_r h.inj_c h.row h.col h.e1 h.e2

omit [DecidableEq ι] [DecidableEq κ] in
theorem LoopIn.mem_c' (h : LoopIn A R C rs cs m) {k : ℕ} (hk : k ≤ m + 1) : cs k ∈ C := by
  rcases Nat.lt_or_ge k (m + 1) with h' | h'
  · exact h.mem_c k (by omega)
  · rw [show k = m + 1 by omega, h.loop]; exact h.mem_c 0 (by omega)

omit [DecidableEq ι] in
theorem LoopIn.rdeg_r (h : LoopIn A R C rs cs m) {k : ℕ} (hk : k ≤ m) : rdeg A C (rs k) = 2 := by
  refine rdeg_eq_two (h.mem_c k hk) (h.mem_c' (by omega)) ?_ (by rw [h.e1 k hk]; norm_num)
    (by rw [h.e2 k hk]; norm_num) (h.row k hk)
  intro e
  rcases Nat.lt_or_ge k m with hk' | hk'
  · have := h.inj_c k hk (k + 1) (by omega) e; omega
  · rw [show k = m by omega, h.loop] at e
    have := h.inj_c m le_rfl 0 (by omega) e; have := h.one_le; omega

omit [DecidableEq κ] in
theorem LoopIn.cdeg_c (h : LoopIn A R C rs cs m) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ m) :
    cdeg A R (cs k) = 2 := by
  refine cdeg_eq_two (h.mem_r (k - 1) (by omega)) (h.mem_r k hk)
    (fun e => by have := h.inj_r (k - 1) (by omega) k hk e; omega) ?_
    (by rw [h.e1 k hk]; norm_num) (h.col k h1 hk)
  have := h.e2 (k - 1) (by omega)
  rw [Nat.sub_add_cancel h1] at this; rw [this]; norm_num

/-- The child `H - p - loop` of a loop at `p = cs 0`: only the other neighbours of `p` lose an
edge. -/
theorem LoopIn.Psi_child (h : LoopIn A R C rs cs m) :
    Psi A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) =
      Psi A R C * (μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m + 1) / ψ (cdeg A R (cs 0)) *
        ∏ i ∈ (R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0), r (rdeg A C i)) := by
  set X := (Ico 0 (m + 1)).image rs with hXd
  set Y := (Ico 0 (m + 1)).image cs with hYd
  have hX : X ⊆ R := by
    intro i hi; obtain ⟨k, hk, rfl⟩ := mem_image.mp hi; exact h.mem_r k (by simp at hk; omega)
  have hY : Y ⊆ C := by
    intro j hj; obtain ⟨k, hk, rfl⟩ := mem_image.mp hj; exact h.mem_c k (by simp at hk; omega)
  have hrowY : ∀ i ∈ R, ∀ k, k ≤ m → A i (cs k) ≠ 0 → i ∉ X → k = 0 := by
    intro i hi k h2 hA hiX
    by_contra hk0
    rcases h.col k (by omega) h2 i hi hA with e | e
    · exact hiX (mem_image.mpr ⟨k - 1, by simp; omega, e.symm⟩)
    · exact hiX (mem_image.mpr ⟨k, by simp; omega, e.symm⟩)
  have hcolX : ∀ j ∈ C, ∀ k, k ≤ m → A (rs k) j ≠ 0 → j ∉ Y → False := by
    intro j hj k hk hA hjY
    rcases h.row k hk j hj hA with e | e
    · exact hjY (mem_image.mpr ⟨k, by simp; omega, e.symm⟩)
    · rcases Nat.lt_or_ge k m with hkm | hkm
      · exact hjY (mem_image.mpr ⟨k + 1, by simp; omega, e.symm⟩)
      · rw [show k = m by omega, h.loop] at e
        exact hjY (mem_image.mpr ⟨0, by simp, e.symm⟩)
  have h1R : ∀ i ∈ R \ X, (Y.filter (fun j => A i j ≠ 0)).card ≤ 1 := by
    intro i hi
    rw [mem_sdiff] at hi
    calc _ ≤ ({cs 0} : Finset κ).card := by
          apply card_le_card
          intro j hj
          obtain ⟨hjY, hA⟩ := mem_filter.mp hj
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hjY
          have := hrowY i hi.1 k (by simp at hk; omega) hA hi.2
          rw [this]; exact mem_singleton_self _
      _ = 1 := card_singleton _
  have h1C : ∀ j ∈ C \ Y, (X.filter (fun i => A i j ≠ 0)).card ≤ 1 := by
    intro j hj
    rw [mem_sdiff] at hj
    have : X.filter (fun i => A i j ≠ 0) = ∅ := by
      rw [filter_eq_empty_iff]
      intro i hiX hA
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hiX
      exact hcolX j hj.1 k (by simp at hk; omega) hA hj.2
    rw [this, card_empty]; omega
  have fR : (R \ X).filter (fun i => ∃ j ∈ Y, A i j ≠ 0) =
      (R \ X).filter (fun i => A i (cs 0) ≠ 0) := by
    refine filter_congr fun i hi => ⟨fun ⟨j, hjY, hA⟩ => ?_, fun hA =>
      ⟨cs 0, mem_image.mpr ⟨0, by simp, rfl⟩, hA⟩⟩
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hjY
    rw [mem_sdiff] at hi
    have := hrowY i hi.1 k (by simp at hk; omega) hA hi.2
    rwa [this] at hA
  have fC : (C \ Y).filter (fun j => ∃ i ∈ X, A i j ≠ 0) = ∅ := by
    rw [filter_eq_empty_iff]
    rintro j hj ⟨i, hiX, hA⟩
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hiX
    rw [mem_sdiff] at hj
    exact hcolX j hj.1 k (by simp at hk; omega) hA hj.2
  have injr : ∀ k, 0 ≤ k → k < m + 1 → ∀ j, 0 ≤ j → j < m + 1 → rs k = rs j → k = j :=
    fun k _ hk j _ hj e => h.inj_r k (by omega) j (by omega) e
  have injc : ∀ k, 0 ≤ k → k < m + 1 → ∀ j, 0 ≤ j → j < m + 1 → cs k = cs j → k = j :=
    fun k _ hk j _ hj e => h.inj_c k (by omega) j (by omega) e
  have cX : X.card = m + 1 := by rw [hXd, card_image_Ico rs injr]; simp
  have cY : Y.card = m + 1 := by rw [hYd, card_image_Ico cs injc]; simp
  have pX : ∏ i ∈ X, ψ (rdeg A C i) = θ ^ (m + 1) := by
    rw [hXd, prod_image_Ico rs (fun i => ψ (rdeg A C i)) injr,
      prod_Ico_const_of (x := θ) (fun k _ hk => by rw [h.rdeg_r (by omega), ψ_two])]; simp
  have pY : ∏ j ∈ Y, ψ (cdeg A R j) = ψ (cdeg A R (cs 0)) * θ ^ m := by
    rw [hYd, prod_image_Ico cs (fun j => ψ (cdeg A R j)) injc,
      prod_eq_prod_Ico_succ_bot (by omega : 0 < m + 1),
      prod_Ico_const_of (x := θ) (fun k h1 hk => by rw [h.cdeg_c h1 (by omega), ψ_two])]; simp
  rw [Psi_delete' A hX hY h1R h1C, fR, fC, cX, cY, pX, pY, prod_empty, mul_one]
  have hθ := θ_pos; have hμ := μ_pos
  have := ψ_pos (cdeg A R (cs 0))
  congr 2
  rw [inv_pow, inv_pow, inv_pow]
  field_simp
  ring

end ThreadPsi

/-! ### The rules with their local factors -/

section RulesNum

variable {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ} {m : ℕ}

theorem two_child_bound {P ρ₁ ρ₂ B₁ B₂ β₁ β₂ b : ℝ} (hP : 0 < P) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (h₁ : B₁ ≤ β₁) (h₂ : B₂ ≤ β₂) (hsum : ρ₁ * β₁ + ρ₂ * β₂ ≤ b) :
    1 * B₁ * (P * ρ₁) + 1 * B₂ * (P * ρ₂) ≤ b * P := by
  have e1 : ρ₁ * B₁ ≤ ρ₁ * β₁ := mul_le_mul_of_nonneg_left h₁ hρ₁
  have e2 : ρ₂ * B₂ ≤ ρ₂ * β₂ := mul_le_mul_of_nonneg_left h₂ hρ₂
  calc 1 * B₁ * (P * ρ₁) + 1 * B₂ * (P * ρ₂) = P * (ρ₁ * B₁ + ρ₂ * B₂) := by ring
    _ ≤ P * b := mul_le_mul_of_nonneg_left (by linarith) hP.le
    _ = b * P := by ring

/-- **Rule P7, odd threads (`L = 2m+1`), with the local factor.** The ends are `p₀ = cs 0` and
`q = cs (m+1)` of degrees `a`, `b`. Children `H - P - p₀` (bound `B₁`) and `H - P - q` (bound `B₂`).
*Exceptional components:* `B₁ ≤ cb (b :: N₀)`, `B₂ ≤ cb (a :: Nq)` say that no component of the
children is exceptional. If the factor of Table 2 is `≤ 1`, then `pm(H) ≤ c* Ψ(H)`. -/
theorem thread_odd_rule_num (h : OddThreadIn A R C rs cs m) {B₁ B₂ : ℝ}
    (hIH₁ : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₁)
    (hIH₂ : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs) B₂)
    (hB₁ : B₁ ≤ cb (cdeg A R (cs (m + 1)) ::
      degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C)))
    (hB₂ : B₂ ≤ cb (cdeg A R (cs 0) ::
      degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0))
        (rdeg A C)))
    (hfac : threadOddFactor m (cdeg A R (cs 0)) (cdeg A R (cs (m + 1)))
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C))
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0))
        (rdeg A C)) ≤ 1) :
    IHBound A R C cStar := by
  have hμ := μ_pos; have hθ := θ_pos
  refine thread_odd_rule A rs cs m R C h hIH₁ hIH₂ ?_
  rw [h.Psi_child₁, h.Psi_child₂]
  refine two_child_bound (Psi_pos A R C) ?_ ?_ hB₁ hB₂ ?_
  · exact mul_nonneg (mul_nonneg (div_nonneg (by positivity) (ψ_pos _).le) (r_pos _).le)
      (prod_r_nonneg' _ _)
  · exact mul_nonneg (mul_nonneg (div_nonneg (by positivity) (ψ_pos _).le) (r_pos _).le)
      (prod_r_nonneg' _ _)
  · unfold threadOddFactor at hfac
    rw [prod_degList, prod_degList, div_le_one cStar_pos] at hfac
    exact hfac

/-- **Rule P7, even threads (`L = 2m`), with the local factor.** Ends `p₀ = cs 0` (degree `a`)
and `q = rs m` (degree `b`); children `H - P` (bound `B₁ ≤ cb [a, b]`) and `H - P - p₀ - q`
(bound `B₂ ≤ cb (N₀ ++ Nq)`): no exceptional components. -/
theorem thread_even_rule_num (h : EvenThreadIn A R C rs cs m) {B₁ B₂ : ℝ}
    (hIH₁ : IHBound A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁)
    (hIH₂ : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂)
    (hB₁ : B₁ ≤ cb [cdeg A R (cs 0), rdeg A C (rs m)])
    (hB₂ : B₂ ≤ cb
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
        degList ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)) (cdeg A R)))
    (hfac : threadEvenFactor m (cdeg A R (cs 0)) (rdeg A C (rs m))
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C))
      (degList ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)) (cdeg A R)) ≤
        1) :
    IHBound A R C cStar := by
  have hμ := μ_pos; have hθ := θ_pos
  refine thread_even_rule A rs cs m R C h hIH₁ hIH₂ ?_
  rw [h.Psi_child₁, h.Psi_child₂]
  refine two_child_bound (Psi_pos A R C) ?_ ?_ hB₁ hB₂ ?_
  · exact mul_nonneg (by positivity) (mul_nonneg (r_pos _).le (r_pos _).le)
  · exact mul_nonneg (div_nonneg (by positivity) (mul_pos (ψ_pos _) (ψ_pos _)).le)
      (mul_nonneg (prod_r_nonneg' _ _) (prod_r_nonneg' _ _))
  · unfold threadEvenFactor at hfac
    rw [List.map_append, List.prod_append, prod_degList, prod_degList,
      div_le_one cStar_pos] at hfac
    exact hfac

/-- **Rule P5 (loops), with the local factor.** A loop at `p = cs 0` of degree `a`:
`pm(H) = 2 pm(H - p - loop)`. *Exceptional components:* the child bound is `cb N` (none), or
`max (cb N) hE` (at most one exceptional component) when `p` has at least three other
neighbours — the case analysis of `loopFactor`. -/
theorem loop_rule_num (h : LoopIn A R C rs cs m) {B : ℝ}
    (hIH : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B)
    (hB : B ≤ (if 3 ≤ cdeg A R (cs 0) - 2 then
        max (cb (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0))
          (rdeg A C))) hE
      else cb (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0))
          (rdeg A C))))
    (hfac : loopFactor m (cdeg A R (cs 0))
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C)) ≤
        1) :
    IHBound A R C cStar := by
  have hμ := μ_pos; have hθ := θ_pos
  refine IHBound.of_one (by rw [h.permSub_eq]; push_cast; ring) (by norm_num : (0 : ℝ) ≤ 2) hIH ?_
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


/-! #### Neighbour counts (the list lengths in the Milestone-4 rows) -/

omit [DecidableEq ι] [DecidableEq κ] in
theorem card_filter_sdiff {α : Type*} [DecidableEq α] {R X : Finset α} (p : α → Prop)
    [DecidablePred p] (hX : X ⊆ R) :
    ((R \ X).filter p).card + (X.filter p).card = (R.filter p).card := by
  rw [← card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint), ← filter_union,
    sdiff_union_of_subset hX]

omit [DecidableEq κ] in
theorem OddThreadIn.card_N₀ (h : OddThreadIn A R C rs cs m) :
    ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)).card =
      cdeg A R (cs 0) - 1 := by
  set X := (Ico 0 (m + 1)).image rs with hXd
  have hX : X ⊆ R := by
    intro i hi; obtain ⟨k, hk, rfl⟩ := mem_image.mp hi; exact h.mem_r k (by simp at hk; omega)
  have e : X.filter (fun i => A i (cs 0) ≠ 0) = {rs 0} := by
    ext i; simp only [mem_filter, mem_singleton]; constructor
    · rintro ⟨hiX, hA⟩
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hiX
      have hk' : k ≤ m := by simp at hk; omega
      rcases h.row k hk' (cs 0) (h.mem_c 0 (by omega)) hA with e | e
      · have := h.inj_c 0 (by omega) k (by omega) e; rw [← this]
      · have := h.inj_c 0 (by omega) (k + 1) (by omega) e; omega
    · rintro rfl; exact ⟨mem_image.mpr ⟨0, by simp, rfl⟩, by rw [h.e1 0 (by omega)]; norm_num⟩
  have := card_filter_sdiff (fun i => A i (cs 0) ≠ 0) hX
  rw [e, card_singleton] at this
  unfold cdeg; omega

omit [DecidableEq κ] in
theorem OddThreadIn.card_Nq (h : OddThreadIn A R C rs cs m) :
    ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0)).card =
      cdeg A R (cs (m + 1)) - 1 := by
  set X := (Ico 0 (m + 1)).image rs with hXd
  have hX : X ⊆ R := by
    intro i hi; obtain ⟨k, hk, rfl⟩ := mem_image.mp hi; exact h.mem_r k (by simp at hk; omega)
  have e : X.filter (fun i => A i (cs (m + 1)) ≠ 0) = {rs m} := by
    ext i; simp only [mem_filter, mem_singleton]; constructor
    · rintro ⟨hiX, hA⟩
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hiX
      have hk' : k ≤ m := by simp at hk; omega
      rcases h.row k hk' (cs (m + 1)) (h.mem_c (m + 1) le_rfl) hA with e | e
      · have := h.inj_c (m + 1) le_rfl k (by omega) e; omega
      · have := h.inj_c (m + 1) le_rfl (k + 1) (by omega) e
        rw [show k = m by omega]
    · rintro rfl; exact ⟨mem_image.mpr ⟨m, by simp, rfl⟩, by rw [h.e2 m le_rfl]; norm_num⟩
  have := card_filter_sdiff (fun i => A i (cs (m + 1)) ≠ 0) hX
  rw [e, card_singleton] at this
  unfold cdeg; omega

omit [DecidableEq κ] in
/-- Even thread, ends not adjacent: `p₀` has `a - 1` other neighbours outside the thread. -/
theorem EvenThreadIn.card_N₀ (h : EvenThreadIn A R C rs cs m) (hadj : A (rs m) (cs 0) = 0) :
    ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)).card =
      cdeg A R (cs 0) - 1 := by
  set X := (Ico 0 (m + 1)).image rs with hXd
  have hX : X ⊆ R := by
    intro i hi; obtain ⟨k, hk, rfl⟩ := mem_image.mp hi; exact h.mem_r k (by simp at hk; omega)
  have e : X.filter (fun i => A i (cs 0) ≠ 0) = {rs 0} := by
    ext i; simp only [mem_filter, mem_singleton]; constructor
    · rintro ⟨hiX, hA⟩
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hiX
      have hk' : k ≤ m := by simp at hk; omega
      rcases Nat.lt_or_ge k m with hkm | hkm
      · rcases h.row k hkm (cs 0) (h.mem_c 0 (by omega)) hA with e | e
        · have := h.inj_c 0 (by omega) k (by omega) e; rw [← this]
        · have := h.inj_c 0 (by omega) (k + 1) (by omega) e; omega
      · rw [show k = m by omega] at hA; exact absurd hadj hA
    · rintro rfl; exact ⟨mem_image.mpr ⟨0, by simp, rfl⟩, by rw [h.e1 0 (by omega)]; norm_num⟩
  have := card_filter_sdiff (fun i => A i (cs 0) ≠ 0) hX
  rw [e, card_singleton] at this
  unfold cdeg; omega

omit [DecidableEq ι] in
/-- Even thread, ends not adjacent: `q` has `b - 1` other neighbours outside the thread. -/
theorem EvenThreadIn.card_Nq (h : EvenThreadIn A R C rs cs m) (hadj : A (rs m) (cs 0) = 0) :
    ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)).card =
      rdeg A C (rs m) - 1 := by
  set Y := (Ico 0 (m + 1)).image cs with hYd
  have hY : Y ⊆ C := by
    intro j hj; obtain ⟨k, hk, rfl⟩ := mem_image.mp hj; exact h.mem_c k (by simp at hk; omega)
  have e : Y.filter (fun j => A (rs m) j ≠ 0) = {cs m} := by
    ext j; simp only [mem_filter, mem_singleton]; constructor
    · rintro ⟨hjY, hA⟩
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hjY
      have hk' : k ≤ m := by simp at hk; omega
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0] at hA; exact absurd hadj hA
      · rcases h.col k h0 hk' (rs m) (h.mem_r m le_rfl) hA with e | e
        · have := h.inj_r m le_rfl (k - 1) (by omega) e; omega
        · have := h.inj_r m le_rfl k hk' e; rw [← this]
    · rintro rfl
      exact ⟨mem_image.mpr ⟨m, by simp, rfl⟩, by rw [h.e1 m le_rfl]; norm_num⟩
  have := card_filter_sdiff (fun j => A (rs m) j ≠ 0) hY
  rw [e, card_singleton] at this
  unfold rdeg; omega

omit [DecidableEq κ] in
/-- Even thread with adjacent ends (`L = 2m ≥ 4`): `p₀` has `a - 2` other neighbours outside. -/
theorem EvenThreadIn.card_N₀_adj (h : EvenThreadIn A R C rs cs m) (hadj : A (rs m) (cs 0) ≠ 0) :
    ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)).card =
      cdeg A R (cs 0) - 2 := by
  set X := (Ico 0 (m + 1)).image rs with hXd
  have hX : X ⊆ R := by
    intro i hi; obtain ⟨k, hk, rfl⟩ := mem_image.mp hi; exact h.mem_r k (by simp at hk; omega)
  have hne : rs 0 ≠ rs m := fun e => by
    have := h.inj_r 0 (by omega) m le_rfl e; have := h.one_le; omega
  have e : X.filter (fun i => A i (cs 0) ≠ 0) = {rs 0, rs m} := by
    ext i; simp only [mem_filter, mem_insert, mem_singleton]; constructor
    · rintro ⟨hiX, hA⟩
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hiX
      have hk' : k ≤ m := by simp at hk; omega
      rcases Nat.lt_or_ge k m with hkm | hkm
      · rcases h.row k hkm (cs 0) (h.mem_c 0 (by omega)) hA with e | e
        · have := h.inj_c 0 (by omega) k (by omega) e; left; rw [← this]
        · have := h.inj_c 0 (by omega) (k + 1) (by omega) e; omega
      · right; rw [show k = m by omega]
    · rintro (rfl | rfl)
      · exact ⟨mem_image.mpr ⟨0, by simp, rfl⟩, by rw [h.e1 0 (by omega)]; norm_num⟩
      · exact ⟨mem_image.mpr ⟨m, by simp, rfl⟩, hadj⟩
  have := card_filter_sdiff (fun i => A i (cs 0) ≠ 0) hX
  rw [e, card_pair hne] at this
  unfold cdeg; omega

omit [DecidableEq ι] in
/-- Even thread with adjacent ends: `q` has `b - 2` other neighbours outside. -/
theorem EvenThreadIn.card_Nq_adj (h : EvenThreadIn A R C rs cs m) (hadj : A (rs m) (cs 0) ≠ 0) :
    ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)).card =
      rdeg A C (rs m) - 2 := by
  set Y := (Ico 0 (m + 1)).image cs with hYd
  have hY : Y ⊆ C := by
    intro j hj; obtain ⟨k, hk, rfl⟩ := mem_image.mp hj; exact h.mem_c k (by simp at hk; omega)
  have hne : cs m ≠ cs 0 := fun e => by
    have := h.inj_c m le_rfl 0 (by omega) e; have := h.one_le; omega
  have e : Y.filter (fun j => A (rs m) j ≠ 0) = {cs m, cs 0} := by
    ext j; simp only [mem_filter, mem_insert, mem_singleton]; constructor
    · rintro ⟨hjY, hA⟩
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hjY
      have hk' : k ≤ m := by simp at hk; omega
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · right; rw [h0]
      · rcases h.col k h0 hk' (rs m) (h.mem_r m le_rfl) hA with e | e
        · have := h.inj_r m le_rfl (k - 1) (by omega) e; omega
        · have := h.inj_r m le_rfl k hk' e; left; rw [← this]
    · rintro (rfl | rfl)
      · exact ⟨mem_image.mpr ⟨m, by simp, rfl⟩, by rw [h.e1 m le_rfl]; norm_num⟩
      · exact ⟨mem_image.mpr ⟨0, by simp, rfl⟩, hadj⟩
  have := card_filter_sdiff (fun j => A (rs m) j ≠ 0) hY
  rw [e, card_pair hne] at this
  unfold rdeg; omega

omit [DecidableEq κ] in
/-- The loop at `p = cs 0` uses two of its edges: `p` has `a - 2` other neighbours. -/
theorem LoopIn.card_N (h : LoopIn A R C rs cs m) :
    ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)).card =
      cdeg A R (cs 0) - 2 := by
  set X := (Ico 0 (m + 1)).image rs with hXd
  have hX : X ⊆ R := by
    intro i hi; obtain ⟨k, hk, rfl⟩ := mem_image.mp hi; exact h.mem_r k (by simp at hk; omega)
  have hne : rs 0 ≠ rs m := fun e => by
    have := h.inj_r 0 (by omega) m le_rfl e; have := h.one_le; omega
  have e : X.filter (fun i => A i (cs 0) ≠ 0) = {rs 0, rs m} := by
    ext i; simp only [mem_filter, mem_insert, mem_singleton]; constructor
    · rintro ⟨hiX, hA⟩
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hiX
      have hk' : k ≤ m := by simp at hk; omega
      rcases h.row k hk' (cs 0) (h.mem_c 0 (by omega)) hA with e | e
      · have := h.inj_c 0 (by omega) k hk' e; left; rw [← this]
      · rcases Nat.lt_or_ge k m with hkm | hkm
        · have := h.inj_c 0 (by omega) (k + 1) (by omega) e; omega
        · right; rw [show k = m by omega]
    · rintro (rfl | rfl)
      · exact ⟨mem_image.mpr ⟨0, by simp, rfl⟩, by rw [h.e1 0 (by omega)]; norm_num⟩
      · refine ⟨mem_image.mpr ⟨m, by simp, rfl⟩, ?_⟩
        have := h.e2 m le_rfl; rw [h.loop] at this; rw [this]; norm_num
  have := card_filter_sdiff (fun i => A i (cs 0) ≠ 0) hX
  rw [e, card_pair hne] at this
  unfold cdeg; omega

/-! #### Rule P7 and P5 with the Table 2 rows -/

/-- **P7, odd threads, Table 2 rows "end of degree `≥ 4`" (`≤ 0.99678`) and "`L ≥ 3`"
(`≤ 0.91131`).** Ends of degree `≥ 3`; children without exceptional components. -/
theorem thread_odd_rule_row (h : OddThreadIn A R C rs cs m) (ha : 3 ≤ cdeg A R (cs 0))
    (hb : 3 ≤ cdeg A R (cs (m + 1)))
    (hrow : 1 ≤ m ∨ 4 ≤ cdeg A R (cs 0) ∨ 4 ≤ cdeg A R (cs (m + 1))) {B₁ B₂ : ℝ}
    (hIH₁ : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₁)
    (hIH₂ : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs) B₂)
    (hB₁ : B₁ ≤ cb (cdeg A R (cs (m + 1)) ::
      degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C)))
    (hB₂ : B₂ ≤ cb (cdeg A R (cs 0) ::
      degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0))
        (rdeg A C))) :
    IHBound A R C cStar := by
  refine thread_odd_rule_num h hIH₁ hIH₂ hB₁ hB₂ ?_
  have l₀ := (length_degList _ (rdeg A C)).trans h.card_N₀
  have lq := (length_degList _ (rdeg A C)).trans h.card_Nq
  rcases hrow with hm | hh
  · exact (thread_odd_long m _ _ hm ha hb _ _ l₀ lq).trans (by norm_num)
  · exact (thread_odd_highEnd m _ _ ha hb hh _ _ l₀ lq).trans (by norm_num)

theorem threadOddFactor_zero (a b : ℕ) (N₀ Nq : List ℕ) :
    threadOddFactor 0 a b N₀ Nq = threadOneFactor a b N₀ Nq := by
  simp [threadOddFactor, threadOneFactor]

theorem isHigh_sum_eq_countP (n₁ n₂ n₃ n₄ : ℕ) :
    isHigh n₁ + isHigh n₂ + isHigh n₃ + isHigh n₄ =
      ([n₁, n₂] ++ [n₃, n₄]).countP (fun d => 3 < d) := by
  simp only [isHigh, List.cons_append, List.nil_append, List.countP_cons,
    List.countP_nil, decide_eq_true_eq]
  split_ifs <;> omega

/-- **P7, `L = 1`, ends of degree 3, Table 2 row 1 (`≤ 0.999961`):** at most two of the four other
neighbours of the ends have degree `≥ 4`. (Three or four: the two-level certificate T1.) -/
theorem thread_one_rule_33 (h : OddThreadIn A R C rs cs 0) (ha : cdeg A R (cs 0) = 3)
    (hb : cdeg A R (cs 1) = 3)
    (hhigh : (degList ((R \ (Ico 0 1).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
      degList ((R \ (Ico 0 1).image rs).filter (fun i => A i (cs 1) ≠ 0)) (rdeg A C)).countP
        (fun d => 3 < d) ≤ 2) {B₁ B₂ : ℝ}
    (hIH₁ : IHBound A (R \ (Ico 0 1).image rs) (C \ (Ico 0 1).image cs) B₁)
    (hIH₂ : IHBound A (R \ (Ico 0 1).image rs) (C \ (Ico 1 2).image cs) B₂)
    (hB₁ : B₁ ≤ cb (cdeg A R (cs 1) ::
      degList ((R \ (Ico 0 1).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C)))
    (hB₂ : B₂ ≤ cb (cdeg A R (cs 0) ::
      degList ((R \ (Ico 0 1).image rs).filter (fun i => A i (cs 1) ≠ 0)) (rdeg A C))) :
    IHBound A R C cStar := by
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

/-- **P7, even threads, Table 2 rows "end of degree `≥ 4`" (`≤ 0.99678`, `L ≥ 2`) and "`L ≥ 4`"
(`≤ 0.91131`)**, ends not adjacent. -/
theorem thread_even_rule_row (h : EvenThreadIn A R C rs cs m) (hadj : A (rs m) (cs 0) = 0)
    (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m))
    (hrow : 2 ≤ m ∨ 4 ≤ cdeg A R (cs 0) ∨ 4 ≤ rdeg A C (rs m)) {B₁ B₂ : ℝ}
    (hIH₁ : IHBound A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁)
    (hIH₂ : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂)
    (hB₁ : B₁ ≤ cb [cdeg A R (cs 0), rdeg A C (rs m)])
    (hB₂ : B₂ ≤ cb
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
        degList ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)) (cdeg A R))) :
    IHBound A R C cStar := by
  refine thread_even_rule_num h hIH₁ hIH₂ hB₁ hB₂ ?_
  have l₀ := (length_degList _ (rdeg A C)).trans (h.card_N₀ hadj)
  have lq := (length_degList _ (cdeg A R)).trans (h.card_Nq hadj)
  rcases hrow with hm | hh
  · exact (thread_even_long m _ _ hm ha hb _ _ l₀ lq).trans (by norm_num)
  · exact (thread_even_highEnd m _ _ h.one_le ha hb hh _ _ l₀ lq).trans (by norm_num)

/-- **P7, even threads with adjacent ends (`L = 2m ≥ 4`), Table 2 (`≤ 0.91131`).** (For `L = 2`
adjacent ends would close a `C₄`.) -/
theorem thread_even_rule_adj (h : EvenThreadIn A R C rs cs m) (hadj : A (rs m) (cs 0) ≠ 0)
    (hm : 2 ≤ m) (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m)) {B₁ B₂ : ℝ}
    (hIH₁ : IHBound A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁)
    (hIH₂ : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂)
    (hB₁ : B₁ ≤ cb [cdeg A R (cs 0), rdeg A C (rs m)])
    (hB₂ : B₂ ≤ cb
      (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
        degList ((C \ (Ico 0 (m + 1)).image cs).filter (fun j => A (rs m) j ≠ 0)) (cdeg A R))) :
    IHBound A R C cStar := by
  refine thread_even_rule_num h hIH₁ hIH₂ hB₁ hB₂ ?_
  have l₀ := (length_degList _ (rdeg A C)).trans (h.card_N₀_adj hadj)
  have lq := (length_degList _ (cdeg A R)).trans (h.card_Nq_adj hadj)
  exact (thread_even_adj m _ _ hm ha hb _ _ l₀ lq).trans (by norm_num)

/-- **P7, `L = 2`, ends of degree 3 with an outer neighbour of degree `≤ 3`, Table 2
(`≤ 0.96313`).** (All four outer neighbours high: the two-level certificate T2.) -/
theorem thread_two_rule_33_low (h : EvenThreadIn A R C rs cs 1) (hadj : A (rs 1) (cs 0) = 0)
    (ha : cdeg A R (cs 0) = 3) (hb : rdeg A C (rs 1) = 3)
    (hlow : ∃ d ∈ degList ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
        degList ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) (cdeg A R), d ≤ 3)
    {B₁ B₂ : ℝ}
    (hIH₁ : IHBound A (R \ (Ico 0 1).image rs) (C \ (Ico 1 2).image cs) B₁)
    (hIH₂ : IHBound A (R \ (Ico 0 2).image rs) (C \ (Ico 0 2).image cs) B₂)
    (hB₁ : B₁ ≤ cb [cdeg A R (cs 0), rdeg A C (rs 1)])
    (hB₂ : B₂ ≤ cb
      (degList ((R \ (Ico 0 2).image rs).filter (fun i => A i (cs 0) ≠ 0)) (rdeg A C) ++
        degList ((C \ (Ico 0 2).image cs).filter (fun j => A (rs 1) j ≠ 0)) (cdeg A R))) :
    IHBound A R C cStar := by
  refine thread_even_rule_num h hIH₁ hIH₂ hB₁ hB₂ ?_
  have l₀ := (length_degList _ (rdeg A C)).trans (h.card_N₀ hadj)
  have lq := (length_degList _ (cdeg A R)).trans (h.card_Nq hadj)
  rw [ha] at l₀; rw [hb] at lq
  rw [ha, hb]
  exact (thread_two_33_low _ _ l₀ lq hlow).trans (by norm_num)

/-- **P5 (loops), Table 2 row "loops" (`≤ 0.794`):** loop with `2m + 1 ≥ 5` interior vertices at a
vertex of degree `≥ 4`. -/
theorem loop_rule_row (h : LoopIn A R C rs cs m) (hm : 2 ≤ m) (ha : 4 ≤ cdeg A R (cs 0)) {B : ℝ}
    (hIH : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B)
    (hB : B ≤ (if 3 ≤ cdeg A R (cs 0) - 2 then
        max (cb (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0))
          (rdeg A C))) hE
      else cb (degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0))
          (rdeg A C)))) :
    IHBound A R C cStar :=
  loop_rule_num h hIH hB ((loop_row m _ hm ha _
    ((length_degList _ (rdeg A C)).trans h.card_N)).trans (by norm_num))

/-! #### Rule P2 (cycles) -/

omit [DecidableEq ι] [DecidableEq κ] in
theorem Psi_empty (A : ι → κ → ℕ) : Psi A (∅ : Finset ι) (∅ : Finset κ) = 1 := by
  simp [Psi]

theorem cycle_ten : 2 ≤ cStar * (μ * θ) ^ 10 := by
  have hμ := μ_pos; have hθ := θ_pos
  calc (2 : ℝ) ≤ (1.2548346928 : ℝ) ^ 12 * θ ^ 6 / 3 := by norm_num [θ]
    _ ≤ μ ^ 12 * θ ^ 6 / 3 := by gcongr; exact μ_ge
    _ = cStar * (μ * θ) ^ 10 := by rw [cStar]; field_simp; ring

/-- `h(C_{2n}) ≤ 0.742` for `n ≥ 5` (paper, rule P2). -/
theorem cycle_h_le {n : ℕ} (hn : 5 ≤ n) : 2 / (μ * θ) ^ (2 * n) ≤ 0.742 := by
  have hμ := μ_pos; have hθ := θ_pos
  have h1 : (1 : ℝ) ≤ μ * θ :=
    calc (1 : ℝ) ≤ 1.2548346928 * θ := by norm_num [θ]
      _ ≤ μ * θ := by gcongr; exact μ_ge
  have hmono : (μ * θ) ^ 10 ≤ (μ * θ) ^ (2 * n) := pow_le_pow_right₀ h1 (by omega)
  have h10 : (2 : ℝ) / 0.742 ≤ (μ * θ) ^ 10 := by
    calc (2 : ℝ) / 0.742 ≤ ((1.2548346928 : ℝ) * θ) ^ 10 := by norm_num [θ]
      _ ≤ (μ * θ) ^ 10 := by gcongr; exact μ_ge
  rw [div_le_iff₀ (by positivity)]
  have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.742)).mp h10
  nlinarith

/-- **Rule P2.** If `H` is the cycle `cs 0 - rs 0 - ⋯ - cs m - rs m - cs 0` (all of `R`, `C`),
then `pm(H) = 2` and `Ψ(H) = (μθ)^{2m+2}`; for `m + 1 ≥ 5` (length `≥ 10`), `pm(H) ≤ c* Ψ(H)`.
(`C₆` and `C₈` are members of `E`: `E02`, `E04`.) No children, so no exceptional components. -/
theorem cycle_rule (h : LoopIn A R C rs cs m) (hR : R = (Ico 0 (m + 1)).image rs)
    (hC : C = (Ico 0 (m + 1)).image cs) (hm : 4 ≤ m) : IHBound A R C cStar := by
  have hμ := μ_pos; have hθ := θ_pos
  have eR : R \ (Ico 0 (m + 1)).image rs = ∅ := by rw [hR, sdiff_self, bot_eq_empty]
  have eC : C \ (Ico 0 (m + 1)).image cs = ∅ := by rw [hC, sdiff_self, bot_eq_empty]
  have hpm : permSub A R C = 2 := by rw [h.permSub_eq, eR, eC, permSub_empty, mul_one]
  -- the degree of `p = cs 0` is 2
  have ha : cdeg A R (cs 0) = 2 := by
    refine cdeg_eq_two (h.mem_r 0 (by omega)) (h.mem_r m le_rfl)
      (fun e => by have := h.inj_r 0 (by omega) m le_rfl e; have := h.one_le; omega)
      (by rw [h.e1 0 (by omega)]; norm_num)
      (by have := h.e2 m le_rfl; rw [h.loop] at this; rw [this]; norm_num) ?_
    intro i hi hA
    rw [hR] at hi
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
    have hk' : k ≤ m := by simp at hk; omega
    rcases h.row k hk' (cs 0) (h.mem_c 0 (by omega)) hA with e | e
    · left; have := h.inj_c 0 (by omega) k hk' e; rw [← this]
    · rcases Nat.lt_or_ge k m with hkm | hkm
      · have := h.inj_c 0 (by omega) (k + 1) (by omega) e; omega
      · right; rw [show k = m by omega]
  have hP := h.Psi_child
  rw [eR, eC, Psi_empty, ha, ψ_two, filter_empty, prod_empty, mul_one] at hP
  have hPsi : Psi A R C = (μ * θ) ^ (2 * m + 2) := by
    have : (μ * θ) ^ (2 * m + 2) * (μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m + 1) / θ) = 1 := by
      rw [inv_pow, inv_pow]; field_simp; ring
    calc Psi A R C = Psi A R C * ((μ * θ) ^ (2 * m + 2) *
          (μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m + 1) / θ)) := by rw [this, mul_one]
      _ = (Psi A R C * (μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m + 1) / θ)) * (μ * θ) ^ (2 * m + 2) := by
          ring
      _ = (μ * θ) ^ (2 * m + 2) := by rw [← hP, one_mul]
  unfold IHBound
  rw [hpm, hPsi]
  have h1 : (1 : ℝ) ≤ μ * θ :=
    calc (1 : ℝ) ≤ 1.2548346928 * θ := by norm_num [θ]
      _ ≤ μ * θ := by gcongr; exact μ_ge
  calc ((2 : ℕ) : ℝ) = 2 := by norm_num
    _ ≤ cStar * (μ * θ) ^ 10 := cycle_ten
    _ ≤ cStar * (μ * θ) ^ (2 * m + 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) cStar_pos.le

/-! #### Two-level certificates T1 / T2 (confirmed reading) -/

/-- **T1 (thread `L = 1`) as a rule.** Each child `H - x - p₀`, `H - x - q` has an end that drops to
degree 2. Its bound is the smaller of (a) its class bound (direct induction hypothesis, `B₁d`) and
(b) the bound `B₁i` obtained by applying I3 to the *whole new thread* through that vertex and
bounding its children by their class bounds (`thread_odd_rule` / `thread_even_rule`, or their
`_num` forms, applied inside the child). `IHBound.min` combines the two. -/
theorem thread_odd_rule_twoLevel (h : OddThreadIn A R C rs cs m) {B₁d B₁i B₂d B₂i : ℝ}
    (h₁d : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₁d)
    (h₁i : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₁i)
    (h₂d : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs) B₂d)
    (h₂i : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs) B₂i)
    (hfac : 1 * min B₁d B₁i * Psi A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) +
      1 * min B₂d B₂i * Psi A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs) ≤
        cStar * Psi A R C) : IHBound A R C cStar :=
  thread_odd_rule A rs cs m R C h (h₁d.min h₁i) (h₂d.min h₂i) hfac

/-- **T2 (thread `L = 2`) as a rule:** the same two-level combination for even threads. -/
theorem thread_even_rule_twoLevel (h : EvenThreadIn A R C rs cs m) {B₁d B₁i B₂d B₂i : ℝ}
    (h₁d : IHBound A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁d)
    (h₁i : IHBound A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) B₁i)
    (h₂d : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂d)
    (h₂i : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) B₂i)
    (hfac : 1 * min B₁d B₁i * Psi A (R \ (Ico 0 m).image rs) (C \ (Ico 1 (m + 1)).image cs) +
      1 * min B₂d B₂i * Psi A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 0 (m + 1)).image cs) ≤
        cStar * Psi A R C) : IHBound A R C cStar :=
  thread_even_rule A rs cs m R C h (h₁d.min h₁i) (h₂d.min h₂i) hfac
end RulesNum


end ABW
