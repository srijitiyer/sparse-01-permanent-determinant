import ABWDetIdentities

/-!
# The exceptional set `E_det` (Milestone 3)

The exceptional set of the determinant theorem has 14 members (`../runs/E_det.pkl`, closure
`runs/closure_det2.py`):
* the 13 members of the permanent's `E` whose `|det|` equals the permanent: `E01`–`E03`,
  `E05`–`E09`, `E11`–`E15` (the matrices of `ABWExceptional`, unchanged);
* the new member `E16`: graph6 `Ii_H?CScO`, 10 vertices, 12 edges, degrees `3⁴2⁶`,
  `|det| = pm = 4`, `h = 0.8898`. Its support has a 4-cycle: rows `0` and `4` share the columns
  `0` and `2`, a `(3, 3, 2)` 4-cycle.

The permanent members `E04` (`C₈`, `det = 0`) and `E10` (`|det| = 3 < pm = 5`) are **former
members**: they fail the exceptional test for `|det|`, so a graph isomorphic to one of them
satisfies the class bound outright (`IsFormerMemberPart.detAbsSub_le`).

Determinants are evaluated by `detRec`, the signed Laplace expansion along row `0` skipping zero
entries, proved equal to `Matrix.det` (`detRec_eq_det`). Every finite fact below is checked by
kernel `decide` (no `native_decide`):
* `DetExcFacts`, for each of the 14 members: 0-1, `e`, `|det|`, `|det| = pm`, `D₊`, `D₋`, the
  bound of the determinant theorem (`ABWBound`), the exceptional test `h_det > c*` (`ExcTest`) and
  `h_det ≤ hE` (`HUpper`). For the 13 shared members only `|det|` is new; the other facts are the
  permanent's (`ExcFacts`), since `|det| = pm`;
* `E04`, `E10`: `|det| = 0, 3` and the failed exceptional test, so `h_det ≤ c*` (`h_det(E10) ≤ 0.55`);
* `DegData` (the row-degree data used by T1) for both orientations of `E16`.

For the closure files: `excDetB`, the computed exceptional test for `|det|`, with
`hRatioDet_le_of_excDetB` (the analogue of `excB`, `hRatio_le_of_excB`).

Graph level: `detAbsSub_eq_absDet` (the `|det|` of an enumerated part), `IsMemberPartD` (a part
isomorphic to a member of `E_det`), `IsFormerMemberPart`, and
`IsMemberPart.memberPartD_or_former` (a part isomorphic to a permanent member is a member part of
`E_det` or a former member part).
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace ABW

/-! ### A kernel-evaluable determinant -/

/-- The determinant by signed Laplace expansion along row `0`, skipping zero entries (so that the
kernel never evaluates minors multiplied by `0`). -/
def detRec : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n + 1, A => ∑ j : Fin (n + 1),
      if A 0 j = 0 then 0 else (-1) ^ (j : ℕ) * A 0 j * detRec n (A.submatrix Fin.succ j.succAbove)

theorem detRec_eq_det : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), detRec n A = A.det
  | 0, A => by rw [detRec, det_isEmpty]
  | n + 1, A => by
    rw [detRec, det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [h, mul_zero, zero_mul]
    · rw [detRec_eq_det n]

section Matrices

variable {n : ℕ}

/-- `|det|` of a square matrix over `ℕ`, computed over `ℤ`. -/
noncomputable def absDet (A : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  (A.map (Nat.cast : ℕ → ℤ)).det.natAbs

/-- `absDet` through `detRec` (kernel-evaluable). -/
def absDetRec (A : Matrix (Fin n) (Fin n) ℕ) : ℕ := (detRec n (A.map (Nat.cast : ℕ → ℤ))).natAbs

theorem absDetRec_eq (A : Matrix (Fin n) (Fin n) ℕ) : absDetRec A = absDet A := by
  rw [absDetRec, absDet, detRec_eq_det]

/-- `|det A| ≤ perm A`. -/
theorem absDet_le_permanent (A : Matrix (Fin n) (Fin n) ℕ) : absDet A ≤ A.permanent :=
  natAbs_det_cast_le_permanent A

theorem absDet_submatrix (M : Matrix (Fin n) (Fin n) ℕ) (σ τ : Equiv.Perm (Fin n)) :
    absDet (M.submatrix σ τ) = absDet M := by
  unfold absDet
  rw [← submatrix_map]
  set N := M.map (Nat.cast : ℕ → ℤ)
  have e : N.submatrix σ τ = (N.submatrix id (σ.symm.trans τ)).submatrix σ σ := by
    ext i j; simp
  rw [e, det_submatrix_equiv_self, det_permute', Int.natAbs_mul, Int.cast_id, Int.units_natAbs,
    one_mul]

theorem absDet_transpose (M : Matrix (Fin n) (Fin n) ℕ) : absDet Mᵀ = absDet M := by
  unfold absDet; rw [transpose_map, det_transpose]

/-- Isomorphic matrices (in the sense of the certificates) have the same `|det|`. -/
theorem absDet_of_isoBy {F G : Matrix (Fin n) (Fin n) ℕ} {σ τ : Fin n → Fin n} {tr : Bool}
    (h : IsoBy F G σ τ tr) : absDet F = absDet G := by
  obtain ⟨hσ, hτ, hFG⟩ := h
  set σ' := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ) with hσ'
  set τ' := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ) with hτ'
  cases tr with
  | false =>
    have : F = G.submatrix σ' τ' := by
      ext i j; simpa [hσ', hτ'] using hFG i j
    rw [this, absDet_submatrix]
  | true =>
    have : F = Gᵀ.submatrix σ' τ' := by
      ext i j; simpa [hσ', hτ', transpose_apply] using hFG i j
    rw [this, absDet_submatrix, absDet_transpose]

theorem Ψ_pos (M : Matrix (Fin n) (Fin n) ℕ) : 0 < Ψ M := by
  have := μ_pos; have := θ_pos; have := θ₀_pos
  unfold Ψ; positivity

theorem Ψ_submatrix (M : Matrix (Fin n) (Fin n) ℕ) (σ τ : Equiv.Perm (Fin n)) :
    Ψ (M.submatrix σ τ) = Ψ M := by
  unfold Ψ; rw [defPlus_submatrix, defMinus_submatrix]

theorem Ψ_transpose (M : Matrix (Fin n) (Fin n) ℕ) : Ψ Mᵀ = Ψ M := by
  unfold Ψ; rw [defPlus_transpose, defMinus_transpose]

/-- Isomorphic matrices have the same potential. -/
theorem Ψ_of_isoBy {F G : Matrix (Fin n) (Fin n) ℕ} {σ τ : Fin n → Fin n} {tr : Bool}
    (h : IsoBy F G σ τ tr) : Ψ F = Ψ G := by
  obtain ⟨hσ, hτ, hFG⟩ := h
  set σ' := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ) with hσ'
  set τ' := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ) with hτ'
  cases tr with
  | false =>
    have : F = G.submatrix σ' τ' := by
      ext i j; simpa [hσ', hτ'] using hFG i j
    rw [this, Ψ_submatrix]
  | true =>
    have : F = Gᵀ.submatrix σ' τ' := by
      ext i j; simpa [hσ', hτ', transpose_apply] using hFG i j
    rw [this, Ψ_submatrix, Ψ_transpose]

/-- The potential ratio of the determinant theorem, `h_det(A) = |det A| / Ψ(A)`. -/
noncomputable def hRatioDet (A : Matrix (Fin n) (Fin n) ℕ) : ℝ := absDet A / Ψ A

theorem hRatioDet_nonneg (A : Matrix (Fin n) (Fin n) ℕ) : 0 ≤ hRatioDet A :=
  div_nonneg (Nat.cast_nonneg _) (Ψ_pos A).le

theorem hRatioDet_le_hRatio (A : Matrix (Fin n) (Fin n) ℕ) : hRatioDet A ≤ hRatio A :=
  div_le_div_of_nonneg_right (by exact_mod_cast absDet_le_permanent A) (Ψ_pos A).le

theorem hRatioDet_of_isoBy {F G : Matrix (Fin n) (Fin n) ℕ} {σ τ : Fin n → Fin n} {tr : Bool}
    (h : IsoBy F G σ τ tr) : hRatioDet F = hRatioDet G := by
  unfold hRatioDet; rw [absDet_of_isoBy h, Ψ_of_isoBy h]

/-- The exceptional test for `|det|`: `c* < h_det(A)` is `ExcTest` with `|det A|`. -/
theorem cStar_lt_hRatioDet_iff (A : Matrix (Fin n) (Fin n) ℕ) :
    cStar < hRatioDet A ↔ ExcTest n (absDet A) (defPlus A) (defMinus A) :=
  cStar_lt_iff_excTest n _ _ _

/-- `h_det(A) ≤ a/b` is the integer test `HUpper` with `|det A|`. -/
theorem hRatioDet_le_iff_hUpper (A : Matrix (Fin n) (Fin n) ℕ) (a b : ℕ) (hb : 0 < b) :
    hRatioDet A ≤ a / b ↔ HUpper n (absDet A) (defPlus A) (defMinus A) a b :=
  le_div_iff_hUpper n _ _ _ a b hb

/-- A matrix failing the exceptional test for `|det|` has `h_det ≤ c*`. -/
theorem hRatioDet_le_cStar_iff (A : Matrix (Fin n) (Fin n) ℕ) :
    hRatioDet A ≤ cStar ↔ ¬ ExcTest n (absDet A) (defPlus A) (defMinus A) := by
  rw [← cStar_lt_hRatioDet_iff, not_lt]

/-- The exceptional test `h_det > c*`, computed (`detRec` is the determinant); the determinant
analogue of `excB`, for the closure files. -/
def excDetB (F : Matrix (Fin n) (Fin n) ℕ) : Bool :=
  decide (ExcTest n (absDetRec F) (defPlus F) (defMinus F))

/-- A frame failing the computed exceptional test for `|det|` has `h_det ≤ c*`. -/
theorem hRatioDet_le_of_excDetB {F : Matrix (Fin n) (Fin n) ℕ} (h : excDetB F = false) :
    hRatioDet F ≤ cStar := by
  unfold excDetB at h
  rw [decide_eq_false_iff_not, absDetRec_eq] at h
  exact (hRatioDet_le_cStar_iff F).2 h

end Matrices

/-! ### The facts of a member -/

/-- The facts checked for a member of `E_det`: those of `ExcFacts`, with `|det|` in place of the
permanent, together with `|det| = pm`. (No `C₄`-freeness: `E16` has a 4-cycle.) -/
structure DetExcFacts {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (e d Dp Dm : ℕ) : Prop where
  zeroOne : IsZeroOne A
  ones : numOnes A = e
  det : absDet A = d
  perm : A.permanent = d
  dplus : defPlus A = Dp
  dminus : defMinus A = Dm
  /-- The bound of the determinant theorem, integer form. -/
  bound : ABWBound n e d
  /-- The exceptional test `h_det(A) > c*`, integer form. -/
  exc : ExcTest n d Dp Dm
  /-- `h_det(A) ≤ hE = 1.1031`, integer form. -/
  hle : HUpper n d Dp Dm 11031 10000

section
variable {n e d p Dp Dm : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}

/-- A member of `E` with `|det| = pm` has the facts of a member of `E_det`. -/
theorem DetExcFacts.of_excFacts (h : ExcFacts A e p Dp Dm) (hd : absDet A = p) :
    DetExcFacts A e p Dp Dm :=
  ⟨h.zeroOne, h.ones, hd, h.perm, h.dplus, h.dminus, h.bound, h.exc, h.hle⟩

/-- A member of `E_det` satisfies the determinant theorem. -/
theorem DetExcFacts.theoremDet (h : DetExcFacts A e d Dp Dm) :
    ABWBound n (numOnes A) (absDet A) := by
  rw [h.ones, h.det]; exact h.bound

/-- A member of `E_det` is exceptional: `c* < h_det`. -/
theorem DetExcFacts.cStar_lt_hRatioDet (h : DetExcFacts A e d Dp Dm) : cStar < hRatioDet A := by
  rw [cStar_lt_hRatioDet_iff, h.det, h.dplus, h.dminus]; exact h.exc

/-- `hE = 1.1031` bounds `h_det` on every member of `E_det`. -/
theorem DetExcFacts.hRatioDet_le_hE (h : DetExcFacts A e d Dp Dm) : hRatioDet A ≤ hE := by
  have key := (hRatioDet_le_iff_hUpper A 11031 10000 (by norm_num)).2
    (by rw [h.det, h.dplus, h.dminus]; exact h.hle)
  rw [hE]
  convert key using 1
  norm_num

theorem DetExcFacts.absDet_eq_permanent (h : DetExcFacts A e d Dp Dm) :
    absDet A = A.permanent := by
  rw [h.det, h.perm]

/-- On a member of `E_det`, `h_det = h`. -/
theorem DetExcFacts.hRatioDet_eq_hRatio (h : DetExcFacts A e d Dp Dm) :
    hRatioDet A = hRatio A := by
  unfold hRatioDet hRatio; rw [h.absDet_eq_permanent]

end

/-! ### The 14 members of `E_det` -/

/-! #### The 13 members of `E` with `|det| = pm` (kernel `decide` on `detRec`) -/

theorem E01_detFacts : DetExcFacts E01 1 1 4 0 :=
  .of_excFacts E01_facts (by rw [← absDetRec_eq]; decide +kernel)

theorem E02_detFacts : DetExcFacts E02 6 2 6 0 :=
  .of_excFacts E02_facts (by rw [← absDetRec_eq]; decide +kernel)

theorem E03_detFacts : DetExcFacts E03 9 3 6 0 :=
  .of_excFacts E03_facts (by rw [← absDetRec_eq]; decide +kernel)

theorem E05_detFacts : DetExcFacts E05 8 2 8 0 :=
  .of_excFacts E05_facts (by rw [← absDetRec_eq]; decide +kernel)

theorem E06_detFacts : DetExcFacts E06 12 4 8 2 :=
  .of_excFacts E06_facts (by rw [← absDetRec_eq]; decide +kernel)

theorem E07_detFacts : DetExcFacts E07 12 4 6 0 :=
  .of_excFacts E07_facts (by rw [← absDetRec_eq]; decide +kernel)

theorem E08_detFacts : DetExcFacts E08 11 3 9 1 :=
  .of_excFacts E08_facts (by rw [← absDetRec_eq]; decide +kernel)

theorem E09_detFacts : DetExcFacts E09 13 4 10 0 :=
  .of_excFacts E09_facts (by rw [← absDetRec_eq]; decide +kernel)

theorem E11_detFacts : DetExcFacts E11 14 5 8 0 :=
  .of_excFacts E11_facts (by rw [← absDetRec_eq]; decide +kernel)

theorem E12_detFacts : DetExcFacts E12 17 8 8 0 :=
  .of_excFacts E12_facts (by rw [← absDetRec_eq]; decide +kernel)

theorem E13_detFacts : DetExcFacts E13 16 6 11 1 :=
  .of_excFacts E13_facts (by rw [← absDetRec_eq]; decide +kernel)

theorem E14_detFacts : DetExcFacts E14 16 6 10 0 :=
  .of_excFacts E14_facts (by rw [← absDetRec_eq]; decide +kernel)

theorem E15_detFacts : DetExcFacts E15 19 9 12 2 :=
  .of_excFacts E15_facts (by rw [← absDetRec_eq]; decide +kernel)

/-! #### The new member `E16` -/

/-- `E16`: graph6 `Ii_H?CScO`; 10 vertices, 12 edges, degrees `3333222222`, `|det| = pm = 4`.
Rows `0` and `4` share the columns `0` and `2`: a `(3, 3, 2)` 4-cycle. -/
def E16 : Matrix (Fin 5) (Fin 5) ℕ := Matrix.of ![
  ![1, 1, 1, 0, 0], ![1, 0, 0, 1, 0], ![0, 1, 0, 0, 1], ![0, 0, 1, 1, 0], ![1, 0, 1, 0, 1]]

theorem E16_detFacts : DetExcFacts E16 12 4 6 0 where
  zeroOne := by decide +kernel
  ones := by decide +kernel
  det := by rw [← absDetRec_eq]; decide +kernel
  perm := by rw [← permRec_eq_permanent]; decide +kernel
  dplus := by decide +kernel
  dminus := by decide +kernel
  bound := by decide +kernel
  exc := by decide +kernel
  hle := by decide +kernel

/-- `E16` is not `C₄`-free (it is not a member of the permanent's `E`). -/
theorem E16_not_c4free : ¬ IsC4Free E16 := by decide +kernel

/-- The row-degree data of `E16` (both orientations), as `degData_E01`–`degData_E15T`. -/
theorem degData_E16 : DegData E16 := by decide +kernel
theorem degData_E16T : DegData E16ᵀ := by decide +kernel

/-! #### The former members `E04 = C₈` and `E10` -/

/-- `C₈ = E04` has `det = 0`. -/
theorem E04_absDet : absDet E04 = 0 := by rw [← absDetRec_eq]; decide +kernel

/-- `E10` has `|det| = 3 < pm = 5`. -/
theorem E10_absDet : absDet E10 = 3 := by rw [← absDetRec_eq]; decide +kernel

/-- `C₈` is not exceptional for `|det|`: `h_det(C₈) = 0 ≤ c*`. -/
theorem E04_hRatioDet_le : hRatioDet E04 ≤ cStar := by
  rw [hRatioDet_le_cStar_iff, E04_absDet, E04_facts.dplus, E04_facts.dminus]
  decide +kernel

/-- `E10` is not exceptional for `|det|`: `h_det(E10) ≤ c*` (value `0.5473 = 0.6253 c*`). -/
theorem E10_hRatioDet_le : hRatioDet E10 ≤ cStar := by
  rw [hRatioDet_le_cStar_iff, E10_absDet, E10_facts.dplus, E10_facts.dminus]
  decide +kernel

/-- `h_det(E10) ≤ 0.55`. -/
theorem E10_hRatioDet_le_055 : hRatioDet E10 ≤ 55 / 100 := by
  have key := (hRatioDet_le_iff_hUpper E10 55 100 (by norm_num)).2
    (by rw [E10_absDet, E10_facts.dplus, E10_facts.dminus]; decide +kernel)
  convert key using 1

/-! ### The lists -/

/-- The members of `E_det` with `n` rows: `E` without `E04`, `E10`, plus `E16`. -/
def membersDetOfSize : (n : ℕ) → List (Matrix (Fin n) (Fin n) ℕ)
  | 1 => [E01]
  | 3 => [E02]
  | 4 => [E03, E05]
  | 5 => [E06, E07, E08, E16]
  | 6 => [E09, E11]
  | 7 => [E12, E13, E14]
  | 8 => [E15]
  | _ => []

/-- The former members (members of `E` that are not exceptional for `|det|`). -/
def formerMembersOfSize : (n : ℕ) → List (Matrix (Fin n) (Fin n) ℕ)
  | 4 => [E04]
  | 6 => [E10]
  | _ => []

/-- `E_det` has 14 members. -/
theorem membersDet_card :
    (List.range 9).foldr (fun n s => (membersDetOfSize n).length + s) 0 = 14 := by
  decide

/-- **The facts of every member of `E_det`.** -/
theorem membersDet_detFacts (n : ℕ) (G : Matrix (Fin n) (Fin n) ℕ)
    (hG : G ∈ membersDetOfSize n) : ∃ e d Dp Dm, DetExcFacts G e d Dp Dm := by
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n
    · simp [membersDetOfSize] at hG
    · simp only [membersDetOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨_, _, _, _, E01_detFacts⟩
    · simp [membersDetOfSize] at hG
    · simp only [membersDetOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨_, _, _, _, E02_detFacts⟩
    · simp only [membersDetOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl
      exacts [⟨_, _, _, _, E03_detFacts⟩, ⟨_, _, _, _, E05_detFacts⟩]
    · simp only [membersDetOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl | rfl
      exacts [⟨_, _, _, _, E06_detFacts⟩, ⟨_, _, _, _, E07_detFacts⟩,
        ⟨_, _, _, _, E08_detFacts⟩, ⟨_, _, _, _, E16_detFacts⟩]
    · simp only [membersDetOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl
      exacts [⟨_, _, _, _, E09_detFacts⟩, ⟨_, _, _, _, E11_detFacts⟩]
    · simp only [membersDetOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨_, _, _, _, E12_detFacts⟩, ⟨_, _, _, _, E13_detFacts⟩,
        ⟨_, _, _, _, E14_detFacts⟩]
    · simp only [membersDetOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨_, _, _, _, E15_detFacts⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    exact absurd hG (by simp [membersDetOfSize])

/-- Every member of `E_det` satisfies the determinant theorem. -/
theorem membersDet_theoremDet (n : ℕ) (G : Matrix (Fin n) (Fin n) ℕ)
    (hG : G ∈ membersDetOfSize n) : ABWBound n (numOnes G) (absDet G) := by
  obtain ⟨_, _, _, _, h⟩ := membersDet_detFacts n G hG; exact h.theoremDet

/-- Every member of `E_det` is exceptional for `|det|`. -/
theorem membersDet_cStar_lt (n : ℕ) (G : Matrix (Fin n) (Fin n) ℕ)
    (hG : G ∈ membersDetOfSize n) : cStar < hRatioDet G := by
  obtain ⟨_, _, _, _, h⟩ := membersDet_detFacts n G hG; exact h.cStar_lt_hRatioDet

/-- `h_det ≤ hE` on `E_det`. -/
theorem membersDet_hRatioDet_le_hE (n : ℕ) (G : Matrix (Fin n) (Fin n) ℕ)
    (hG : G ∈ membersDetOfSize n) : hRatioDet G ≤ hE := by
  obtain ⟨_, _, _, _, h⟩ := membersDet_detFacts n G hG; exact h.hRatioDet_le_hE

/-- `|det| = pm` on `E_det`. -/
theorem membersDet_absDet_eq_permanent (n : ℕ) (G : Matrix (Fin n) (Fin n) ℕ)
    (hG : G ∈ membersDetOfSize n) : absDet G = G.permanent := by
  obtain ⟨_, _, _, _, h⟩ := membersDet_detFacts n G hG; exact h.absDet_eq_permanent

theorem membersDet_isZeroOne (n : ℕ) (G : Matrix (Fin n) (Fin n) ℕ)
    (hG : G ∈ membersDetOfSize n) : IsZeroOne G := by
  obtain ⟨_, _, _, _, h⟩ := membersDet_detFacts n G hG; exact h.zeroOne

/-- **The former members satisfy the class bound outright:** `h_det ≤ c*`. -/
theorem formerMembers_hRatioDet_le (n : ℕ) (G : Matrix (Fin n) (Fin n) ℕ)
    (hG : G ∈ formerMembersOfSize n) : hRatioDet G ≤ cStar := by
  rcases Nat.lt_or_ge n 7 with hn | hn
  · interval_cases n <;> simp [formerMembersOfSize] at hG
    · subst hG; exact E04_hRatioDet_le
    · subst hG; exact E10_hRatioDet_le
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    exact absurd hG (by simp [formerMembersOfSize])

/-- **`E_det` against `E`.** Each member of `E` is a member of `E_det` or a former member. -/
theorem members_det_or_former (n : ℕ) (G : Matrix (Fin n) (Fin n) ℕ)
    (hG : G ∈ membersOfSize n) : G ∈ membersDetOfSize n ∨ G ∈ formerMembersOfSize n := by
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n <;>
      simp only [membersOfSize, membersDetOfSize, formerMembersOfSize, List.mem_cons,
        List.mem_singleton, List.not_mem_nil, or_false] at hG ⊢ <;> tauto
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    exact absurd hG (by simp [membersOfSize])

/-- **Recursion over `E_det`**: a property of the members of `E` and of `E16` holds on `E_det`. -/
theorem membersDet_rec {P : (n : ℕ) → Matrix (Fin n) (Fin n) ℕ → Prop}
    (hE : ∀ n G, G ∈ membersOfSize n → P n G) (h16 : P 5 E16) :
    ∀ n G, G ∈ membersDetOfSize n → P n G := by
  intro n G hG
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n <;>
      simp only [membersDetOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
    · subst hG; exact hE _ _ (by simp [membersOfSize])
    · subst hG; exact hE _ _ (by simp [membersOfSize])
    · rcases hG with rfl | rfl <;> exact hE _ _ (by simp [membersOfSize])
    · rcases hG with rfl | rfl | rfl | rfl
      · exact hE _ _ (by simp [membersOfSize])
      · exact hE _ _ (by simp [membersOfSize])
      · exact hE _ _ (by simp [membersOfSize])
      · exact h16
    · rcases hG with rfl | rfl <;> exact hE _ _ (by simp [membersOfSize])
    · rcases hG with rfl | rfl | rfl <;> exact hE _ _ (by simp [membersOfSize])
    · subst hG; exact hE _ _ (by simp [membersOfSize])
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    exact absurd hG (by simp [membersDetOfSize])

/-- The row-degree data of every member of `E_det`, in both orientations. -/
theorem degData_membersDet : ∀ n (G : Matrix (Fin n) (Fin n) ℕ), G ∈ membersDetOfSize n →
    DegData G ∧ DegData Gᵀ :=
  membersDet_rec degData_members ⟨degData_E16, degData_E16T⟩

/-! ### Parts of a graph -/

section Parts

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- `|det|` of a part enumerated by `eR`, `eC` is `absDet` of its matrix. -/
theorem detAbsSub_eq_absDet (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ} {n : ℕ}
    (eR : Fin n ≃ R) (eC : Fin n ≃ C) :
    detAbsSub A R C = absDet (Matrix.of fun k l => A (eR k) (eC l)) := by
  unfold detAbsSub absDet
  rw [detAbsZ_eq_of_equiv _ eR eC]
  rfl

/-- `|det|` of the empty graph is `1`. -/
theorem detAbsSub_empty (A : ι → κ → ℕ) : detAbsSub A ∅ ∅ = 1 := by
  have e : ∀ s : Finset ι, s = ∅ → Fin 0 ≃ s := fun s hs => by
    subst hs; exact (Equiv.equivOfIsEmpty _ _)
  have e' : ∀ s : Finset κ, s = ∅ → Fin 0 ≃ s := fun s hs => by
    subst hs; exact (Equiv.equivOfIsEmpty _ _)
  rw [detAbsSub_eq_absDet A (e ∅ rfl) (e' ∅ rfl), absDet, det_isEmpty]
  rfl

/-- `|det H| ≤ pm(H)` for a graph. -/
theorem detAbsSub_le_permSub (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) :
    detAbsSub A R C ≤ permSub A R C := by
  by_cases hc : R.card = C.card
  · have eR : Fin R.card ≃ R := R.equivFin.symm
    have eC : Fin R.card ≃ C := (finCongr hc).trans C.equivFin.symm
    rw [detAbsSub_eq_absDet A eR eC, permSub_eq_permanent A R C _ eR eC]
    exact absDet_le_permanent _
  · rw [detAbsSub_of_card_ne A hc]; exact Nat.zero_le _

/-- The ratio `|det| / Ψ` of a part enumerated as `F` is `h_det(F)`. -/
theorem detAbsSub_div_Psi (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ} {n : ℕ}
    (eR : Fin n ≃ R) (eC : Fin n ≃ C) (h01 : ZeroOneOn A R C) :
    (detAbsSub A R C : ℝ) / Psi A R C = hRatioDet (Matrix.of fun k l => A (eR k) (eC l)) := by
  rw [detAbsSub_eq_absDet A eR eC, Psi_eq_Ψ A R C n eR eC h01]; rfl

/-- `(R, C)` is isomorphic to a member of `E_det` (rows to rows, or rows to columns). -/
def IsMemberPartD (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : Prop :=
  ∃ (n : ℕ) (eR : Fin n ≃ R) (eC : Fin n ≃ C), ∃ G ∈ membersDetOfSize n,
    ∃ (σ τ : Fin n → Fin n) (tr : Bool), IsoBy (Matrix.of fun k l => A (eR k) (eC l)) G σ τ tr

/-- `(R, C)` is isomorphic to a former member, `C₈ = E04` or `E10`. -/
def IsFormerMemberPart (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : Prop :=
  ∃ (n : ℕ) (eR : Fin n ≃ R) (eC : Fin n ≃ C), ∃ G ∈ formerMembersOfSize n,
    ∃ (σ τ : Fin n → Fin n) (tr : Bool), IsoBy (Matrix.of fun k l => A (eR k) (eC l)) G σ τ tr

variable {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}

/-- The ratio of a member part of `E_det` is at most `hE`. -/
theorem IsMemberPartD.ratio_le_hE (h01 : ZeroOneOn A R C) (hm : IsMemberPartD A R C) :
    (detAbsSub A R C : ℝ) / Psi A R C ≤ hE := by
  obtain ⟨n, eR, eC, G, hG, σ, τ, tr, hiso⟩ := hm
  rw [detAbsSub_div_Psi A eR eC h01, hRatioDet_of_isoBy hiso]
  exact membersDet_hRatioDet_le_hE n G hG

/-- A member part of `E_det` is exceptional: its ratio exceeds `c*`. -/
theorem IsMemberPartD.cStar_lt (h01 : ZeroOneOn A R C) (hm : IsMemberPartD A R C) :
    cStar < (detAbsSub A R C : ℝ) / Psi A R C := by
  obtain ⟨n, eR, eC, G, hG, σ, τ, tr, hiso⟩ := hm
  rw [detAbsSub_div_Psi A eR eC h01, hRatioDet_of_isoBy hiso]
  exact membersDet_cStar_lt n G hG

theorem cStar_le_classBound (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) :
    cStar ≤ classBound A R C := by
  unfold classBound; split_ifs
  · exact le_rfl
  · exact cStar_lt_one.le

/-- **The former members satisfy the class bound outright.** A part isomorphic to `C₈ = E04`
(`det = 0`) or to `E10` (`|det| = 3`) has `|det| ≤ c* Ψ ≤ b Ψ`: the determinant step bounds it
without any rule. -/
theorem IsFormerMemberPart.detAbsSub_le (h01 : ZeroOneOn A R C) (h : IsFormerMemberPart A R C) :
    (detAbsSub A R C : ℝ) ≤ classBound A R C * Psi A R C := by
  obtain ⟨n, eR, eC, G, hG, σ, τ, tr, hiso⟩ := h
  have hPsi := Psi_pos A R C
  have hr : (detAbsSub A R C : ℝ) / Psi A R C ≤ cStar := by
    rw [detAbsSub_div_Psi A eR eC h01, hRatioDet_of_isoBy hiso]
    exact formerMembers_hRatioDet_le n G hG
  rw [div_le_iff₀ hPsi] at hr
  exact hr.trans (mul_le_mul_of_nonneg_right (cStar_le_classBound A R C) hPsi.le)

/-- A former member part is not a member part of `E_det`. -/
theorem IsFormerMemberPart.not_memberPartD (h01 : ZeroOneOn A R C)
    (h : IsFormerMemberPart A R C) : ¬ IsMemberPartD A R C := by
  intro hm
  obtain ⟨n, eR, eC, G, hG, σ, τ, tr, hiso⟩ := h
  have h1 := hm.cStar_lt h01
  rw [detAbsSub_div_Psi A eR eC h01, hRatioDet_of_isoBy hiso] at h1
  exact absurd (formerMembers_hRatioDet_le n G hG) (not_le.mpr h1)

/-- **Reusing the permanent's closures.** A part isomorphic to a member of `E` is a member part of
`E_det` or a former member part. -/
theorem IsMemberPart.memberPartD_or_former (h : IsMemberPart A R C) :
    IsMemberPartD A R C ∨ IsFormerMemberPart A R C := by
  obtain ⟨n, eR, eC, G, hG, σ, τ, tr, hiso⟩ := h
  rcases members_det_or_former n G hG with h' | h'
  · exact Or.inl ⟨n, eR, eC, G, h', σ, τ, tr, hiso⟩
  · exact Or.inr ⟨n, eR, eC, G, h', σ, τ, tr, hiso⟩

end Parts

end ABW
