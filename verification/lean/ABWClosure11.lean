import ABWClosure10
import ABWClosure4

/-!
# Milestone 6: far-end splits of the odd thread rule (closure file)

The model of `runs/farend.py`. In an odd thread `p₀ - P - q` (`L = 2m + 1` interior vertices)
the child `H - P - p₀` may split, with a component `Z` that is a member of `E` and contains the far
end `q`. That child is then bounded by `h(Z)` times the bound of the rest `Y`, instead of by its
class bound. Here `Z` is computed exactly from the member.

* **The configuration.** `Z` is attached to the rest of `H` by the thread edge at `q` and by the
  edges from `p₀` to a set `S` of rows of `Z`. `S` is nonempty, since otherwise the thread edges
  are bridges (P3). `p₀` has at least two further neighbours outside `Z` and the thread, the
  hypothesis `hY2`. Otherwise either `H` is a thread frame of `Z` (`ABWClosure2`, `ABWClosure6`),
  or a single edge joins `p₀` to the rest, which is a bridge (P3).
* **The check** `FarCheck` (`native_decide`) runs over every column `f` of the member (the far
  end, of degree `≥ 3` in `H`), every nonempty `S` of pairwise apart rows, and `L = 1` (with
  `S ∩ N(f) = ∅`, from `C₄`-freeness) or `L = 3`. It bounds the factor of the thread identity:
  * the first child, with the exact `h(Z)` and the exact degrees of `S` and `q`, and the
    worst case (bound 1, neighbours of degree `≥ 4`) for `Y`;
  * the second child `H - P - q`, by its class bound, with the exact degrees of the other
    neighbours of `q`.
  The value is decreasing in `L` (`q_pow_le`) and in `deg p₀` (`θ₀^{nY}/ψ(deg p₀) ≤ θ₀^{|S|+2}`).
* **`C₆` with `L = 1`** fails the bound (1.00406, as in `farend.py`). It is preempted by P6:
  `S = {s}` with `s` antipodal to `q` in `C₆`, and the two arcs of `C₆` between `q` and `s` are
  parallel threads of length 2. The rule lemma therefore assumes `L ≥ 3` when `|Z| = 6`
  (`hC6`).
* **`farend_rule`**: under these hypotheses, `pm(H) ≤ c* Ψ(H)`.
-/

open Matrix Finset

namespace ABW

namespace FarEnd

open CutGadget

/-! ### Monomials for the check -/

/-- `r(d)` as a monomial. -/
def rM (d : ℕ) : Mono := if d ≤ 3 then ⟨θq, 0, 0⟩ else ⟨1, 0, 1⟩

theorem rM_val (d : ℕ) : (rM d).val = r d := by
  unfold rM r Mono.val
  split_ifs with h
  · simp [θq, θ]
  · simp

theorem rM_q (d : ℕ) : 0 ≤ (rM d).q := by
  unfold rM; split_ifs <;> simp only [θq] <;> norm_num

/-- The thread constant `μ^{-(2m+2)} θ^{-(2m+1)}`. -/
def kM (m : ℕ) : Mono := ⟨(θq ^ (2 * m + 1))⁻¹, -((2 * m + 2 : ℕ) : ℤ), 0⟩

theorem kM_val (m : ℕ) : (kM m).val = μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m + 1) := by
  simp only [kM, Mono.val, θq, θ]
  rw [zpow_neg, zpow_natCast, zpow_zero, mul_one, inv_pow, inv_pow]
  push_cast
  ring

theorem kM_q (m : ℕ) : 0 ≤ (kM m).q := by simp only [kM, θq]; positivity

/-- `h(X) = pm(X)/Ψ(X)` as a monomial. -/
def hM {n : ℕ} (X : Matrix (Fin n) (Fin n) ℕ) : Mono :=
  natM (permRec n X) * muInvPowM (2 * n) *
    ((∏ i, psiInvM (rowDeg X i)) * ∏ j, psiInvM (colDeg X j))

theorem Ψ_eq_prod {n : ℕ} (X : Matrix (Fin n) (Fin n) ℕ) :
    Ψ X = μ ^ (2 * n) * ((∏ i, ψ (rowDeg X i)) * ∏ j, ψ (colDeg X j)) := by
  have hθ := θ_pos; have hθ₀ := θ₀_pos
  rw [prod_ψ_eq, prod_ψ_eq]
  unfold Ψ defPlus defMinus
  rw [pow_add, pow_add]
  field_simp

theorem hM_val {n : ℕ} (X : Matrix (Fin n) (Fin n) ℕ) : (hM X).val = hRatio X := by
  have hμ := μ_pos
  unfold hM hRatio
  rw [Mono.val_mul', Mono.val_mul', Mono.val_mul', Mono.val_prod, Mono.val_prod, natM_val,
    muInvPowM_val, permRec_eq_permanent, Ψ_eq_prod]
  simp only [psiInvM_val]
  rw [prod_inv_distrib, prod_inv_distrib, div_eq_mul_inv, mul_inv, mul_inv]
  ring

theorem hM_q {n : ℕ} (X : Matrix (Fin n) (Fin n) ℕ) : 0 ≤ (hM X).q := by
  unfold hM
  rw [Mono.q_mul', Mono.q_mul', Mono.q_mul', Mono.q_prod, Mono.q_prod]
  exact mul_nonneg (mul_nonneg (by simp [natM]) (by simp [muInvPowM]))
    (mul_nonneg (prod_nonneg fun _ _ => psiInvM_q _) (prod_nonneg fun _ _ => psiInvM_q _))

/-- The rows in `S`. -/
def sSet {n : ℕ} (S : Fin n → Bool) : Finset (Fin n) := univ.filter fun i => S i = true

/-- The degree in `H` of a row of `Z`: one more when it is adjacent to `p₀`. -/
def dS {n : ℕ} (X : Matrix (Fin n) (Fin n) ℕ) (S : Fin n → Bool) (i : Fin n) : ℕ :=
  rowDeg X i + if S i then 1 else 0

/-- Some other neighbour of the far end `f` has degree `≤ 3` in `H`. -/
def lowNbr {n : ℕ} (X : Matrix (Fin n) (Fin n) ℕ) (f : Fin n) (S : Fin n → Bool) : Prop :=
  ∃ i, X i f ≠ 0 ∧ dS X S i ≤ 3

instance {n : ℕ} (X : Matrix (Fin n) (Fin n) ℕ) (f : Fin n) (S : Fin n → Bool) :
    Decidable (lowNbr X f S) := by unfold lowNbr; infer_instance

/-- The first term, relative to `c*`: the child `H - P - p₀` with the exact member `Z`. -/
def t1M {n : ℕ} (X : Matrix (Fin n) (Fin n) ℕ) (f : Fin n) (S : Fin n → Bool) (mm : ℕ) : Mono :=
  kM mm * hM X * rM (colDeg X f + 1) * (∏ i ∈ sSet S, rM (rowDeg X i + 1)) *
    th0PowM ((sSet S).card + 2) * cStarInvM

/-- The second term, relative to `c*`: the child `H - P - q` with its class bound. -/
def t2M {n : ℕ} (X : Matrix (Fin n) (Fin n) ℕ) (f : Fin n) (S : Fin n → Bool) (mm : ℕ) : Mono :=
  kM mm * psiInvM (colDeg X f + 1) * th0PowM 1 *
    (∏ i ∈ univ.filter (fun i => X i f ≠ 0), rM (dS X S i)) *
    (if lowNbr X f S then cStarM else 1) * cStarInvM

/-- **The far-end check** of the oriented member `X` (`mmin = 1` excludes `L = 1`). -/
def FarCheck {n : ℕ} (X : Matrix (Fin n) (Fin n) ℕ) (mmin : ℕ) : Prop :=
  ∀ f : Fin n, 2 ≤ colDeg X f → ∀ S : Fin n → Bool, (∃ i, S i = true) → RowsApart X S →
    ∀ mm, mm < 2 → mmin ≤ mm → (mm = 0 → ∀ i, S i = true → X i f = 0) →
      (t1M X f S mm).ub + (t2M X f S mm).ub ≤ 1

instance {n : ℕ} (X : Matrix (Fin n) (Fin n) ℕ) (mmin : ℕ) : Decidable (FarCheck X mmin) := by
  unfold FarCheck; infer_instance

/-- The far-end data of an oriented member: `L = 1` is excluded for `C₆` only. -/
def FarData {n : ℕ} (X : Matrix (Fin n) (Fin n) ℕ) : Prop := FarCheck X (if n = 3 then 1 else 0)

instance {n : ℕ} (X : Matrix (Fin n) (Fin n) ℕ) : Decidable (FarData X) := by
  unfold FarData; infer_instance

/-! #### The checks (`native_decide`), both orientations of all 15 members -/

theorem farData_E01 : FarData E01 := by native_decide
theorem farData_E01T : FarData E01ᵀ := by native_decide
theorem farData_E02 : FarData E02 := by native_decide
theorem farData_E02T : FarData E02ᵀ := by native_decide
theorem farData_E03 : FarData E03 := by native_decide
theorem farData_E03T : FarData E03ᵀ := by native_decide
theorem farData_E04 : FarData E04 := by native_decide
theorem farData_E04T : FarData E04ᵀ := by native_decide
theorem farData_E05 : FarData E05 := by native_decide
theorem farData_E05T : FarData E05ᵀ := by native_decide
theorem farData_E06 : FarData E06 := by native_decide
theorem farData_E06T : FarData E06ᵀ := by native_decide
theorem farData_E07 : FarData E07 := by native_decide
theorem farData_E07T : FarData E07ᵀ := by native_decide
theorem farData_E08 : FarData E08 := by native_decide
theorem farData_E08T : FarData E08ᵀ := by native_decide
theorem farData_E09 : FarData E09 := by native_decide
theorem farData_E09T : FarData E09ᵀ := by native_decide
theorem farData_E10 : FarData E10 := by native_decide
theorem farData_E10T : FarData E10ᵀ := by native_decide
theorem farData_E11 : FarData E11 := by native_decide
theorem farData_E11T : FarData E11ᵀ := by native_decide
theorem farData_E12 : FarData E12 := by native_decide
theorem farData_E12T : FarData E12ᵀ := by native_decide
theorem farData_E13 : FarData E13 := by native_decide
theorem farData_E13T : FarData E13ᵀ := by native_decide
theorem farData_E14 : FarData E14 := by native_decide
theorem farData_E14T : FarData E14ᵀ := by native_decide
theorem farData_E15 : FarData E15 := by native_decide
theorem farData_E15T : FarData E15ᵀ := by native_decide

/-- Every member, in both orientations, has its far-end data. -/
theorem farData_members (n : ℕ) (G : Matrix (Fin n) (Fin n) ℕ) (hG : G ∈ membersOfSize n) :
    FarData G ∧ FarData Gᵀ := by
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n
    · simp [membersOfSize] at hG
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨farData_E01, farData_E01T⟩
    · simp [membersOfSize] at hG
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨farData_E02, farData_E02T⟩
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨farData_E03, farData_E03T⟩, ⟨farData_E04, farData_E04T⟩,
        ⟨farData_E05, farData_E05T⟩]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨farData_E06, farData_E06T⟩, ⟨farData_E07, farData_E07T⟩,
        ⟨farData_E08, farData_E08T⟩]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨farData_E09, farData_E09T⟩, ⟨farData_E10, farData_E10T⟩,
        ⟨farData_E11, farData_E11T⟩]
    · simp only [membersOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      exacts [⟨farData_E12, farData_E12T⟩, ⟨farData_E13, farData_E13T⟩,
        ⟨farData_E14, farData_E14T⟩]
    · simp only [membersOfSize, List.mem_singleton] at hG; subst hG
      exact ⟨farData_E15, farData_E15T⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    exact absurd hG (by simp [membersOfSize])

/-! ### Soundness of the check -/

theorem t1M_q {n : ℕ} (X : Matrix (Fin n) (Fin n) ℕ) (f : Fin n) (S : Fin n → Bool) (mm : ℕ) :
    0 ≤ (t1M X f S mm).q := by
  unfold t1M
  simp only [Mono.q_mul', Mono.q_prod]
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (kM_q _) (hM_q _))
    (rM_q _)) (prod_nonneg fun _ _ => rM_q _)) (by simp [th0PowM])) ?_
  simp only [cStarInvM, θq]; positivity

theorem t2M_q {n : ℕ} (X : Matrix (Fin n) (Fin n) ℕ) (f : Fin n) (S : Fin n → Bool) (mm : ℕ) :
    0 ≤ (t2M X f S mm).q := by
  unfold t2M
  simp only [Mono.q_mul', Mono.q_prod]
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (kM_q _) (psiInvM_q _))
    (by simp [th0PowM])) (prod_nonneg fun _ _ => rM_q _)) ?_) ?_
  · split_ifs
    · simp only [cStarM, θq]; positivity
    · simp [Mono.one_def, Mono.one]
  · simp only [cStarInvM, θq]; positivity

theorem t1M_val {n : ℕ} (X : Matrix (Fin n) (Fin n) ℕ) (f : Fin n) (S : Fin n → Bool) (mm : ℕ) :
    (t1M X f S mm).val = μ⁻¹ ^ (2 * mm + 2) * θ⁻¹ ^ (2 * mm + 1) * hRatio X *
      r (colDeg X f + 1) * (∏ i ∈ sSet S, r (rowDeg X i + 1)) * θ₀ ^ ((sSet S).card + 2) /
        cStar := by
  unfold t1M
  rw [Mono.val_mul', Mono.val_mul', Mono.val_mul', Mono.val_mul', Mono.val_mul', Mono.val_prod,
    kM_val, hM_val, rM_val, th0PowM_val, cStarInvM_val]
  simp only [rM_val]
  rw [div_eq_mul_inv]

theorem t2M_val {n : ℕ} (X : Matrix (Fin n) (Fin n) ℕ) (f : Fin n) (S : Fin n → Bool) (mm : ℕ) :
    (t2M X f S mm).val = μ⁻¹ ^ (2 * mm + 2) * θ⁻¹ ^ (2 * mm + 1) / ψ (colDeg X f + 1) * θ₀ *
      (∏ i ∈ univ.filter (fun i => X i f ≠ 0), r (dS X S i)) *
        (if lowNbr X f S then cStar else 1) / cStar := by
  unfold t2M
  rw [Mono.val_mul', Mono.val_mul', Mono.val_mul', Mono.val_mul', Mono.val_mul', Mono.val_prod,
    kM_val, psiInvM_val, th0PowM_val, cStarInvM_val, pow_one]
  simp only [rM_val]
  have : (if lowNbr X f S then cStarM else (1 : Mono)).val = if lowNbr X f S then cStar else 1 := by
    split_ifs
    · exact cStarM_val
    · exact Mono.val_one
  rw [this, div_eq_mul_inv, div_eq_mul_inv]

/-- A passed check bounds the real value. -/
theorem farCheck_val {n : ℕ} {X : Matrix (Fin n) (Fin n) ℕ} {mmin : ℕ} (h : FarCheck X mmin)
    {f : Fin n} (hf : 2 ≤ colDeg X f) {S : Fin n → Bool} (hS : ∃ i, S i = true)
    (hSa : RowsApart X S) {mm : ℕ} (hmm : mm < 2) (hmin : mmin ≤ mm)
    (h0 : mm = 0 → ∀ i, S i = true → X i f = 0) :
    (t1M X f S mm).val + (t2M X f S mm).val ≤ 1 := by
  have hc := h f hf S hS hSa mm hmm hmin h0
  calc (t1M X f S mm).val + (t2M X f S mm).val
      ≤ ((t1M X f S mm).ub : ℝ) + ((t2M X f S mm).ub : ℝ) :=
        add_le_add (Mono.val_le_ub _ (t1M_q _ _ _ _)) (Mono.val_le_ub _ (t2M_q _ _ _ _))
    _ ≤ 1 := by exact_mod_cast hc

end FarEnd

/-! ### Degrees in a closed part -/

section Degrees

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- **The degree of a row of a closed part** of `H - D`: its degree in the part plus its number of
neighbours among the deleted columns. -/
theorem rdeg_part_eq {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {DR Rz : Finset ι}
    {DC Cz : Finset κ} (hDC : DC ⊆ C) (hpart : ClosedPart A (R \ DR) Rz (C \ DC) Cz) {n : ℕ}
    (eR : Fin n ≃ Rz) (eC : Fin n ≃ Cz) (X : Matrix (Fin n) (Fin n) ℕ)
    (hX : ∀ i j, A (eR i) (eC j) = X i j) (h01 : IsZeroOne X) (i : Fin n) :
    rdeg A C (eR i) = rowDeg X i + (DC.filter fun d => A (eR i) d ≠ 0).card := by
  rw [rowDeg_eq_card eR eC X hX h01 i]
  unfold rdeg
  have hsplit : C.filter (fun j => A (eR i) j ≠ 0) =
      Cz.filter (fun j => A (eR i) j ≠ 0) ∪ DC.filter (fun d => A (eR i) d ≠ 0) := by
    ext j
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hjC, hA⟩
      by_cases hjD : j ∈ DC
      · exact Or.inr ⟨hjD, hA⟩
      · exact Or.inl ⟨hpart.closedR _ (eR i).2 j (mem_sdiff.mpr ⟨hjC, hjD⟩) hA, hA⟩
    · rintro (⟨hjz, hA⟩ | ⟨hjD, hA⟩)
      · exact ⟨(mem_sdiff.mp (hpart.subC hjz)).1, hA⟩
      · exact ⟨hDC hjD, hA⟩
  rw [hsplit, card_union_of_disjoint]
  rw [disjoint_left]
  intro j hj hj'
  exact (mem_sdiff.mp (hpart.subC (mem_filter.mp hj).1)).2 (mem_filter.mp hj').1

omit [DecidableEq ι] [DecidableEq κ] in
/-- Products over a filter through an enumeration of the ground set. -/
theorem prod_filter_equiv {α β : Type*} [CommMonoid β] {s : Finset α} {n : ℕ} (e : Fin n ≃ s)
    (P : α → Prop) [DecidablePred P] (g : α → β) :
    ∏ x ∈ s.filter P, g x = ∏ k ∈ univ.filter (fun k => P (e k)), g (e k) := by
  have : s.filter P = (univ.filter fun k => P (e k)).map
      ⟨fun k => (e k : α), fun a b h => e.injective (Subtype.ext h)⟩ := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hx, hP⟩; exact ⟨e.symm ⟨x, hx⟩, by simpa using hP, by simp⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨(e k).2, hk⟩
  rw [this, prod_map]
  rfl

end Degrees

/-! ### The far-end rule -/

section Rule

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {rs : ℕ → ι} {cs : ℕ → κ} {m : ℕ}

open FarEnd

omit [DecidableEq κ] in
/-- A row outside the thread is adjacent to no interior column of the thread. -/
theorem OddThreadIn.not_adj_interior (h : OddThreadIn A R C rs cs m) {z : ι} (hz : z ∈ R)
    (hzt : z ∉ (Ico 0 (m + 1)).image rs) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ m) : A z (cs k) = 0 := by
  by_contra hA
  rcases h.col k h1 hk z hz hA with e | e
  · exact hzt (mem_image.mpr ⟨k - 1, by simp; omega, e.symm⟩)
  · exact hzt (mem_image.mpr ⟨k, by simp; omega, e.symm⟩)

/-- The deleted columns `cs 0, …, cs m` met by a row outside the thread: only `p₀`. -/
theorem OddThreadIn.card_filter_ends (h : OddThreadIn A R C rs cs m) {z : ι} (hz : z ∈ R)
    (hzt : z ∉ (Ico 0 (m + 1)).image rs) :
    (((Ico 0 (m + 1)).image cs).filter fun d => A z d ≠ 0).card =
      if A z (cs 0) ≠ 0 then 1 else 0 := by
  have e : ((Ico 0 (m + 1)).image cs).filter (fun d => A z d ≠ 0) =
      if A z (cs 0) ≠ 0 then {cs 0} else ∅ := by
    ext d
    simp only [mem_filter, mem_image, mem_Ico]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, hA⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp [hA]
      · exact absurd (h.not_adj_interior hz hzt hk1 (by omega)) hA
    · intro hd
      split_ifs at hd with hA
      · rw [mem_singleton.mp hd]; exact ⟨⟨0, by omega, rfl⟩, hA⟩
      · simp at hd
  rw [e]; split_ifs <;> simp

/-- **The far-end rule (`farend.py`).** An odd thread `p₀ = cs 0`, `q = cs (m+1)` whose child
`H - P - p₀` has a closed part `Z` containing `q` and isomorphic to a member of `E`. Suppose:

* `Z` meets `p₀` (otherwise the thread edges are bridges);
* `p₀` has at least two neighbours outside `Z` and the thread (otherwise `H` is a thread frame of
  `Z`, or there is a bridge);
* `L ≥ 3` when `Z = C₆` (with `L = 1` the arcs of `C₆` are parallel threads, so P6 applies).

If the rest `Y` of that child satisfies the induction hypothesis with bound `≤ 1`, and the other
child `H - P - q` with its class bound, then `pm(H) ≤ c* Ψ(H)`. -/
theorem farend_rule (h : OddThreadIn A R C rs cs m)
    (hC4 : ∀ i₁ ∈ R, ∀ i₂ ∈ R, i₁ ≠ i₂ → ∀ j₁ ∈ C, ∀ j₂ ∈ C, j₁ ≠ j₂ →
      A i₁ j₁ = 0 ∨ A i₁ j₂ = 0 ∨ A i₂ j₁ = 0 ∨ A i₂ j₂ = 0)
    (hb : 3 ≤ cdeg A R (cs (m + 1))) {Rz : Finset ι} {Cz : Finset κ}
    (hpart : ClosedPart A (R \ (Ico 0 (m + 1)).image rs) Rz (C \ (Ico 0 (m + 1)).image cs) Cz)
    (hq : cs (m + 1) ∈ Cz) (hm : IsMemberPart A Rz Cz)
    (hS : ∃ z ∈ Rz, A z (cs 0) ≠ 0)
    (hY2 : 2 ≤ (((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs 0) ≠ 0)).filter
      (fun i => i ∉ Rz)).card)
    (hC6 : Rz.card = 3 → 1 ≤ m) {BY B₂ : ℝ}
    (hIHY : IHBound A ((R \ (Ico 0 (m + 1)).image rs) \ Rz)
      ((C \ (Ico 0 (m + 1)).image cs) \ Cz) BY) (hBY : BY ≤ 1)
    (hIH₂ : IHBound A (R \ (Ico 0 (m + 1)).image rs) (C \ (Ico 1 (m + 2)).image cs) B₂)
    (hB₂ : B₂ ≤ cb (cdeg A R (cs 0) ::
      degList ((R \ (Ico 0 (m + 1)).image rs).filter (fun i => A i (cs (m + 1)) ≠ 0))
        (rdeg A C))) :
    IHBound A R C cStar := by
  have hμ := μ_pos; have hθ := θ_pos; have hθ₀ := θ₀_pos; have hcs := cStar_pos
  set Rt := (Ico 0 (m + 1)).image rs with hRt
  set Ct := (Ico 0 (m + 1)).image cs with hCt
  have hRtR : Rt ⊆ R := by
    intro i hi; obtain ⟨k, hk, rfl⟩ := mem_image.mp hi; exact h.mem_r k (by simp at hk; omega)
  have hCtC : Ct ⊆ C := by
    intro j hj; obtain ⟨k, hk, rfl⟩ := mem_image.mp hj; exact h.mem_c k (by simp at hk; omega)
  obtain ⟨n, eR, eC, G, hG, hXG⟩ := hm.exists_eq
  obtain ⟨d1, d2⟩ := farData_members n G hG
  -- the oriented member `X` with its check
  obtain ⟨X, hX, h01, hfar⟩ : ∃ X : Matrix (Fin n) (Fin n) ℕ, (∀ i j, A (eR i) (eC j) = X i j) ∧
      IsZeroOne X ∧ FarData X := by
    rcases hXG with hX | hX
    · exact ⟨G, hX, members_zeroOne n G hG, d1⟩
    · exact ⟨Gᵀ, hX, fun i j => members_zeroOne n G hG j i, d2⟩
  have hn : Rz.card = n := by
    rw [← Fintype.card_coe Rz, ← Fintype.card_fin n]; exact (Fintype.card_congr eR).symm
  -- basic memberships
  have hzR : ∀ i : Fin n, (eR i : ι) ∈ R \ Rt := fun i => hpart.subR (eR i).2
  have hzC : ∀ j : Fin n, (eC j : κ) ∈ C \ Ct := fun j => hpart.subC (eC j).2
  set f₀ : Fin n := eC.symm ⟨cs (m + 1), hq⟩ with hf₀
  have hef : (eC f₀ : κ) = cs (m + 1) := by simp [hf₀]
  set S : Fin n → Bool := fun i => decide (A (eR i) (cs 0) ≠ 0) with hSd
  -- the degrees of the rows of `Z`
  have hrdeg : ∀ i, rdeg A C (eR i) = dS X S i := by
    intro i
    rw [rdeg_part_eq hCtC hpart eR eC X hX h01 i,
      h.card_filter_ends (mem_sdiff.mp (hzR i)).1 (mem_sdiff.mp (hzR i)).2]
    unfold dS
    simp only [hSd, decide_eq_true_eq]
  -- the degree of the far end
  have hpartT := hpart.transpose
  have hcdeg : cdeg A R (cs (m + 1)) = colDeg X f₀ + 1 := by
    have e := rdeg_part_eq (A := fun j i => A i j) hRtR hpartT eC eR Xᵀ
      (fun j i => by rw [transpose_apply]; exact hX i j) (fun j i => h01 i j) f₀
    have hrow : rowDeg Xᵀ f₀ = colDeg X f₀ := by unfold rowDeg colDeg; rfl
    rw [hrow, hef] at e
    have e2 : (Rt.filter fun d => A d (cs (m + 1)) ≠ 0) = {rs m} := by
      ext i; simp only [mem_filter, mem_singleton]; constructor
      · rintro ⟨hiX, hA⟩
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hiX
        have hk' : k ≤ m := by simp at hk; omega
        rcases h.row k hk' (cs (m + 1)) (h.mem_c (m + 1) le_rfl) hA with e | e
        · have := h.inj_c (m + 1) le_rfl k (by omega) e; omega
        · have := h.inj_c (m + 1) le_rfl (k + 1) (by omega) e
          rw [show k = m by omega]
      · rintro rfl; exact ⟨mem_image.mpr ⟨m, by simp, rfl⟩, by rw [h.e2 m le_rfl]; norm_num⟩
    unfold cdeg
    change rdeg (fun j i => A i j) R (cs (m + 1)) = _
    rw [e]
    rw [e2, card_singleton]
  have hfdeg : 2 ≤ colDeg X f₀ := by omega
  -- `S` is nonempty and apart
  have hSne : ∃ i, S i = true := by
    obtain ⟨z, hz, hA⟩ := hS
    exact ⟨eR.symm ⟨z, hz⟩, by simp [hSd, hA]⟩
  have hSa : RowsApart X S := by
    intro i₁ i₂ hne h₁ h₂ j
    simp only [hSd, decide_eq_true_eq] at h₁ h₂
    rcases hC4 _ (mem_sdiff.mp (hzR i₁)).1 _ (mem_sdiff.mp (hzR i₂)).1
      (fun e => hne (eR.injective (Subtype.ext e))) _ (mem_sdiff.mp (hzC j)).1 (cs 0)
      (h.mem_c 0 (by omega))
      (fun e => (mem_sdiff.mp (hzC j)).2 (e ▸ mem_image.mpr ⟨0, by simp, rfl⟩)) with
      e | e | e | e
    · left; rw [← hX]; exact e
    · exact absurd e h₁
    · right; rw [← hX]; exact e
    · exact absurd e h₂
  -- `L = 1`: `S` avoids the neighbours of `q`
  have h0 : m = 0 → ∀ i, S i = true → X i f₀ = 0 := by
    intro hm0 i hi
    subst hm0
    simp only [hSd, decide_eq_true_eq] at hi
    rw [← hX, hef]
    rcases hC4 _ (mem_sdiff.mp (hzR i)).1 (rs 0) (h.mem_r 0 le_rfl)
      (fun e => (mem_sdiff.mp (hzR i)).2 (e ▸ mem_image.mpr ⟨0, by simp, rfl⟩)) (cs 0)
      (h.mem_c 0 (by omega)) (cs 1) (h.mem_c 1 le_rfl)
      (fun e => by have := h.inj_c 0 (by omega) 1 le_rfl e; omega) with e | e | e | e
    · exact absurd e hi
    · exact e
    · rw [h.e1 0 le_rfl] at e; exact absurd e one_ne_zero
    · rw [h.e2 0 le_rfl] at e; exact absurd e one_ne_zero
  -- the check, at `mm = min m 1`
  set mm := min m 1 with hmmd
  have hcheck := farCheck_val hfar hfdeg hSne hSa (mm := mm) (by omega)
    (by
      split_ifs with h3
      · have := hC6 (hn.trans h3); omega
      · omega)
    (fun hmm => h0 (by omega))
  rw [t1M_val, t2M_val] at hcheck
  -- the neighbours of `p₀` outside the thread: `S` and the rest
  set N₀ := (R \ Rt).filter (fun i => A i (cs 0) ≠ 0) with hN₀
  have hN₀z : N₀.filter (fun i => i ∈ Rz) = Rz.filter (fun i => A i (cs 0) ≠ 0) := by
    ext i; simp only [hN₀, mem_filter]
    constructor
    · rintro ⟨⟨_, hA⟩, hiz⟩; exact ⟨hiz, hA⟩
    · rintro ⟨hiz, hA⟩; exact ⟨⟨hpart.subR hiz, hA⟩, hiz⟩
  have hkS : (Rz.filter fun i => A i (cs 0) ≠ 0).card = (sSet S).card := by
    rw [← card_filter_equiv eR (fun i => A i (cs 0) ≠ 0)]
    unfold sSet; congr 1; ext i; simp [hSd]
  set nY := (N₀.filter fun i => i ∉ Rz).card with hnY
  have ha : cdeg A R (cs 0) = 1 + (sSet S).card + nY := by
    have e1 := h.card_N₀
    have e2 := filter_card_add_filter_neg_card_eq_card (s := N₀) (fun i => i ∈ Rz)
    rw [hN₀z, hkS, ← hnY] at e2
    have hpos : 1 ≤ cdeg A R (cs 0) := by
      have hrs : rs 0 ∈ R.filter (fun i => A i (cs 0) ≠ 0) :=
        mem_filter.mpr ⟨h.mem_r 0 (Nat.zero_le _), by rw [h.e1 0 (Nat.zero_le _)]; norm_num⟩
      exact card_pos.mpr ⟨rs 0, hrs⟩
    rw [← hRt, ← hN₀] at e1
    omega
  have hk1 : 1 ≤ (sSet S).card := by
    obtain ⟨i, hi⟩ := hSne
    exact card_pos.mpr ⟨i, by simp [sSet, hi]⟩
  -- the products of the two children
  have hP₀ : ∏ i ∈ N₀, r (rdeg A C i) ≤ (∏ i ∈ sSet S, r (rowDeg X i + 1)) * θ₀ ^ nY := by
    rw [← prod_filter_mul_prod_filter_not N₀ (fun i => i ∈ Rz), hN₀z]
    refine mul_le_mul ?_ ?_ (prod_nonneg fun _ _ => (r_pos _).le)
      (prod_nonneg fun _ _ => (r_pos _).le)
    · rw [prod_filter_equiv eR (fun i => A i (cs 0) ≠ 0)]
      apply le_of_eq
      refine prod_congr ?_ fun i hi => ?_
      · unfold sSet; ext i; simp [hSd]
      · rw [hrdeg]; unfold dS
        have : S i = true := by simpa [hSd] using (mem_filter.mp hi).2
        rw [if_pos this]
    · rw [hnY]
      calc ∏ i ∈ N₀.filter (fun i => i ∉ Rz), r (rdeg A C i)
          ≤ ∏ _i ∈ N₀.filter (fun i => i ∉ Rz), θ₀ :=
            prod_le_prod (fun _ _ => (r_pos _).le) (fun _ _ => r_le_θ₀ _)
        _ = θ₀ ^ (N₀.filter fun i => i ∉ Rz).card := prod_const _
  have hNq : (R \ Rt).filter (fun i => A i (cs (m + 1)) ≠ 0) =
      Rz.filter (fun i => A i (cs (m + 1)) ≠ 0) := by
    ext i; simp only [mem_filter]
    constructor
    · rintro ⟨hi, hA⟩; exact ⟨hpart.closedC _ hq i hi hA, hA⟩
    · rintro ⟨hiz, hA⟩; exact ⟨hpart.subR hiz, hA⟩
  have hPq : ∏ i ∈ (R \ Rt).filter (fun i => A i (cs (m + 1)) ≠ 0), r (rdeg A C i) =
      ∏ i ∈ univ.filter (fun i => X i f₀ ≠ 0), r (dS X S i) := by
    rw [hNq, prod_filter_equiv eR (fun i => A i (cs (m + 1)) ≠ 0)]
    refine prod_congr ?_ fun i _ => by rw [hrdeg]
    ext i; simp only [mem_filter, mem_univ, true_and]; rw [← hX, hef]
  have hcb : cb (cdeg A R (cs 0) ::
      degList ((R \ Rt).filter (fun i => A i (cs (m + 1)) ≠ 0)) (rdeg A C)) =
      if lowNbr X f₀ S then cStar else 1 := by
    have h4 : ¬ cdeg A R (cs 0) ≤ 3 := by omega
    have hiff : (cdeg A R (cs 0) ::
        degList ((R \ Rt).filter (fun i => A i (cs (m + 1)) ≠ 0)) (rdeg A C)).any
          (fun d => decide (d ≤ 3)) = true ↔ lowNbr X f₀ S := by
      rw [List.any_cons, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
      simp only [h4, false_or, degList, List.mem_map, mem_toList, decide_eq_true_eq]
      rw [hNq]
      constructor
      · rintro ⟨d, ⟨z, hz, rfl⟩, hd⟩
        obtain ⟨hzR, hA⟩ := mem_filter.mp hz
        refine ⟨eR.symm ⟨z, hzR⟩, ?_, ?_⟩
        · rw [← hX, hef]; simpa using hA
        · rw [← hrdeg]; simpa using hd
      · rintro ⟨i, hA, hd⟩
        refine ⟨rdeg A C (eR i), ⟨eR i, mem_filter.mpr ⟨(eR i).2, ?_⟩, rfl⟩, ?_⟩
        · rw [← hef, hX]; exact hA
        · rw [hrdeg]; exact hd
    unfold cb
    by_cases hl : lowNbr X f₀ S
    · rw [if_pos (hiff.mpr hl), if_pos hl]
    · rw [if_neg (fun h' => hl (hiff.mp h')), if_neg hl]
  -- the child `H - P - p₀`: `Z` exact, `Y` bounded by `BY`
  have h01z : ∀ i ∈ Rz, ∀ j ∈ Cz, A i j ≤ 1 := by
    intro i hi j hj
    have e := hX (eR.symm ⟨i, hi⟩) (eC.symm ⟨j, hj⟩)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at e
    change A (↑(⟨i, hi⟩ : Rz)) (↑(⟨j, hj⟩ : Cz)) ≤ 1
    rw [e]; exact h01 _ _
  have hZ := IHBound_of_reindex A Rz Cz n eR eC h01z
  have hmat : (Matrix.of fun k l => A (eR k) (eC l)) = X := by ext k l; exact hX k l
  rw [hmat] at hZ
  have hX0 : 0 ≤ hRatio X := by
    have hΨ : 0 < Ψ X := by unfold Ψ; positivity
    unfold hRatio; exact div_nonneg (Nat.cast_nonneg _) hΨ.le
  have hunion := IHBound.union_noedge (A := A) (RS := Rz) (RT := (R \ Rt) \ Rz) (CS := Cz)
    (CT := (C \ Ct) \ Cz) disjoint_sdiff disjoint_sdiff
    (fun i hi j hj => by
      by_contra hA
      exact (mem_sdiff.mp hj).2 (hpart.closedR i hi j (mem_sdiff.mp hj).1 hA))
    (fun i hi j hj => by
      by_contra hA
      exact (mem_sdiff.mp hi).2 (hpart.closedC j hj i (mem_sdiff.mp hi).1 hA))
    hX0 hZ hIHY
  rw [union_sdiff_of_subset hpart.subR, union_sdiff_of_subset hpart.subC] at hunion
  -- the thread identity
  refine thread_odd_rule A rs cs m R C h hunion hIH₂ ?_
  rw [h.Psi_child₁, h.Psi_child₂]
  refine two_child_bound (Psi_pos A R C) ?_ ?_ le_rfl hB₂ ?_
  · exact mul_nonneg (mul_nonneg (div_nonneg (by positivity) (ψ_pos _).le) (r_pos _).le)
      (prod_nonneg fun _ _ => (r_pos _).le)
  · exact mul_nonneg (mul_nonneg (div_nonneg (by positivity) (ψ_pos _).le) (r_pos _).le)
      (prod_nonneg fun _ _ => (r_pos _).le)
  rw [hcb, hPq, hcdeg]
  -- the thread constant is at most that of the check
  have hK : μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m + 1) ≤ μ⁻¹ ^ (2 * mm + 2) * θ⁻¹ ^ (2 * mm + 1) := by
    have e : ∀ l : ℕ, μ⁻¹ ^ (2 * l + 2) * θ⁻¹ ^ (2 * l + 1) =
        μ⁻¹ ^ 2 * θ⁻¹ * (μ⁻¹ ^ 2 * θ⁻¹ ^ 2) ^ l := fun l => by ring
    rw [e, e]
    exact mul_le_mul_of_nonneg_left (q_pow_le (by omega)) (by positivity)
  set K := μ⁻¹ ^ (2 * m + 2) * θ⁻¹ ^ (2 * m + 1) with hKd
  set K' := μ⁻¹ ^ (2 * mm + 2) * θ⁻¹ ^ (2 * mm + 1) with hK'd
  have hK0 : 0 ≤ K := by positivity
  -- the end `p₀`: `θ₀^{nY}/ψ(deg p₀) ≤ θ₀^{|S|+2}`, and `r(deg p₀) = θ₀`
  have hA4 : 4 ≤ cdeg A R (cs 0) := by omega
  have hra : r (cdeg A R (cs 0)) = θ₀ := r_of_gt (by omega)
  have hpsi : θ₀ ^ nY / ψ (cdeg A R (cs 0)) ≤ θ₀ ^ ((sSet S).card + 2) := by
    have e := θ₀_pow_div_ψ (show 3 ≤ cdeg A R (cs 0) by omega)
    have hk0 : 0 < θ₀ ^ (sSet S).card := by positivity
    have hψa := ψ_pos (cdeg A R (cs 0))
    have hsplit : θ₀ ^ (cdeg A R (cs 0) - 1) = θ₀ ^ nY * θ₀ ^ (sSet S).card := by
      rw [← pow_add]; congr 1; omega
    have hpow : θ₀ ^ (2 * cdeg A R (cs 0) - 4) ≤
        θ₀ ^ ((sSet S).card + 2) * θ₀ ^ (sSet S).card := by
      rw [← pow_add]; exact pow_le_pow_of_le_one hθ₀.le θ₀_le_one (by omega)
    rw [hsplit] at e
    have e2 : θ₀ ^ nY * θ₀ ^ (sSet S).card =
        θ₀ ^ (2 * cdeg A R (cs 0) - 4) * ψ (cdeg A R (cs 0)) := by
      rw [← e, div_mul_cancel₀ _ hψa.ne']
    have h1 := mul_le_mul_of_nonneg_right hpow hψa.le
    rw [← e2] at h1
    have h2 : θ₀ ^ nY * θ₀ ^ (sSet S).card ≤
        (θ₀ ^ ((sSet S).card + 2) * ψ (cdeg A R (cs 0))) * θ₀ ^ (sSet S).card := by
      linarith [h1]
    rw [div_le_iff₀ hψa]
    exact le_of_mul_le_mul_right h2 hk0
  rw [hra]
  have hP₀' := hP₀
  -- assemble
  have hcb0 : 0 ≤ (if lowNbr X f₀ S then cStar else 1) := by split_ifs <;> linarith
  have hPS0 : 0 ≤ ∏ i ∈ sSet S, r (rowDeg X i + 1) := prod_nonneg fun _ _ => (r_pos _).le
  have hPq0 : 0 ≤ ∏ i ∈ univ.filter (fun i => X i f₀ ≠ 0), r (dS X S i) :=
    prod_nonneg fun _ _ => (r_pos _).le
  have hrb := r_pos (colDeg X f₀ + 1)
  have hψb := ψ_pos (colDeg X f₀ + 1)
  have hψa := ψ_pos (cdeg A R (cs 0))
  -- first term
  have T1 : K / ψ (cdeg A R (cs 0)) * r (colDeg X f₀ + 1) * (∏ i ∈ N₀, r (rdeg A C i)) *
      (hRatio X * BY) ≤ K' * hRatio X * r (colDeg X f₀ + 1) *
        (∏ i ∈ sSet S, r (rowDeg X i + 1)) * θ₀ ^ ((sSet S).card + 2) := by
    have hBY' : hRatio X * BY ≤ hRatio X := by nlinarith
    have hprod0 : 0 ≤ ∏ i ∈ N₀, r (rdeg A C i) := prod_nonneg fun _ _ => (r_pos _).le
    calc K / ψ (cdeg A R (cs 0)) * r (colDeg X f₀ + 1) * (∏ i ∈ N₀, r (rdeg A C i)) *
          (hRatio X * BY)
        ≤ K / ψ (cdeg A R (cs 0)) * r (colDeg X f₀ + 1) * (∏ i ∈ N₀, r (rdeg A C i)) *
            hRatio X := by
          apply mul_le_mul_of_nonneg_left hBY'
          exact mul_nonneg (mul_nonneg (div_nonneg hK0 hψa.le) hrb.le) hprod0
      _ ≤ K / ψ (cdeg A R (cs 0)) * r (colDeg X f₀ + 1) *
            ((∏ i ∈ sSet S, r (rowDeg X i + 1)) * θ₀ ^ nY) * hRatio X := by
          apply mul_le_mul_of_nonneg_right _ hX0
          exact mul_le_mul_of_nonneg_left hP₀' (mul_nonneg (div_nonneg hK0 hψa.le) hrb.le)
      _ = K * hRatio X * r (colDeg X f₀ + 1) * (∏ i ∈ sSet S, r (rowDeg X i + 1)) *
            (θ₀ ^ nY / ψ (cdeg A R (cs 0))) := by ring
      _ ≤ K * hRatio X * r (colDeg X f₀ + 1) * (∏ i ∈ sSet S, r (rowDeg X i + 1)) *
            θ₀ ^ ((sSet S).card + 2) :=
          mul_le_mul_of_nonneg_left hpsi
            (mul_nonneg (mul_nonneg (mul_nonneg hK0 hX0) hrb.le) hPS0)
      _ ≤ K' * hRatio X * r (colDeg X f₀ + 1) * (∏ i ∈ sSet S, r (rowDeg X i + 1)) *
            θ₀ ^ ((sSet S).card + 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hPS0
          apply mul_le_mul_of_nonneg_right _ hrb.le
          exact mul_le_mul_of_nonneg_right hK hX0
  -- second term
  have T2 : K / ψ (colDeg X f₀ + 1) * θ₀ *
      (∏ i ∈ univ.filter (fun i => X i f₀ ≠ 0), r (dS X S i)) *
        (if lowNbr X f₀ S then cStar else 1) ≤
      K' / ψ (colDeg X f₀ + 1) * θ₀ *
        (∏ i ∈ univ.filter (fun i => X i f₀ ≠ 0), r (dS X S i)) *
          (if lowNbr X f₀ S then cStar else 1) := by
    apply mul_le_mul_of_nonneg_right _ hcb0
    apply mul_le_mul_of_nonneg_right _ hPq0
    apply mul_le_mul_of_nonneg_right _ hθ₀.le
    exact div_le_div_of_nonneg_right hK hψb.le
  rw [div_add_div_same, div_le_one hcs] at hcheck
  linarith [T1, T2, hcheck]

/-! ### Split children: where a member component is attached -/

/-- **Odd threads, a member part of `H - P - p₀` without the far end** (`runs/multicomp.py`). It
is attached to the rest of `H` only through `p₀`, by at most two edges. So it is cut off by a
bridge or by a 2-edge cut with the single endpoint `p₀` (P3, P4\*); the case "`m ≥ 4` edges from
the removed end" is empty. -/
theorem OddThreadIn.split_attach (h : OddThreadIn A R C rs cs m)
    (hC4 : ∀ i₁ ∈ R, ∀ i₂ ∈ R, i₁ ≠ i₂ → ∀ j₁ ∈ C, ∀ j₂ ∈ C, j₁ ≠ j₂ →
      A i₁ j₁ = 0 ∨ A i₁ j₂ = 0 ∨ A i₂ j₁ = 0 ∨ A i₂ j₂ = 0) {Rz : Finset ι} {Cz : Finset κ}
    (hpart : ClosedPart A (R \ (Ico 0 (m + 1)).image rs) Rz (C \ (Ico 0 (m + 1)).image cs) Cz)
    (hq : cs (m + 1) ∉ Cz) (hm : IsMemberPart A Rz Cz) :
    (∀ z ∈ Rz, ∀ j ∈ C, A z j ≠ 0 → j ∈ Cz ∨ j = cs 0) ∧
      (∀ j ∈ Cz, ∀ i ∈ R, A i j ≠ 0 → i ∈ Rz) ∧
        (Rz.filter fun i => A i (cs 0) ≠ 0).card ≤ 2 := by
  refine ⟨fun z hz j hj hA => ?_, fun j hj i hi hA => ?_, ?_⟩
  · have hzR := hpart.subR hz
    by_cases hjt : j ∈ (Ico 0 (m + 1)).image cs
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hjt
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · exact Or.inr rfl
      · exact absurd (h.not_adj_interior (mem_sdiff.mp hzR).1 (mem_sdiff.mp hzR).2 hk1
          (by simp at hk; omega)) hA
    · exact Or.inl (hpart.closedR z hz j (mem_sdiff.mpr ⟨hj, hjt⟩) hA)
  · have hjC := hpart.subC hj
    by_cases hit : i ∈ (Ico 0 (m + 1)).image rs
    · exfalso
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hit
      have hk' : k ≤ m := by simp at hk; omega
      rcases h.row k hk' j (mem_sdiff.mp hjC).1 hA with e | e
      · exact (mem_sdiff.mp hjC).2 (e ▸ mem_image.mpr ⟨k, by simp; omega, rfl⟩)
      · rcases Nat.lt_or_ge k m with hlt | hge
        · exact (mem_sdiff.mp hjC).2 (e ▸ mem_image.mpr ⟨k + 1, by simp; omega, rfl⟩)
        · rw [show k = m by omega] at e; exact hq (e ▸ hj)
    · exact hpart.closedC j hj i (mem_sdiff.mpr ⟨hi, hit⟩) hA
  · have h0 : cs 0 ∈ C := h.mem_c 0 (by omega)
    have h0z : cs 0 ∉ Cz := fun hc =>
      (mem_sdiff.mp (hpart.subC hc)).2 (mem_image.mpr ⟨0, by simp, rfl⟩)
    exact (memberPart_attach_le_two (fun z hz => (mem_sdiff.mp (hpart.subR hz)).1)
      (fun j hj => (mem_sdiff.mp (hpart.subC hj)).1) hC4 hm).1 (cs 0) h0 h0z

/-- **Even threads, a member part of `H - P - p₀ - q`** (`runs/multicomp.py`). It is attached to
the rest of `H` only through `p₀ = cs 0` and `q = rs m`, by at most two edges each. If it receives
four edges, it satisfies the induction hypothesis with bound `1` (`split_part_le_one`); with at
most three it is cut off by at most three edges (P4\*). -/
theorem EvenThreadIn.split_attach {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {rs : ℕ → ι}
    {cs : ℕ → κ} {m : ℕ} (h : EvenThreadIn A R C rs cs m)
    (hC4 : ∀ i₁ ∈ R, ∀ i₂ ∈ R, i₁ ≠ i₂ → ∀ j₁ ∈ C, ∀ j₂ ∈ C, j₁ ≠ j₂ →
      A i₁ j₁ = 0 ∨ A i₁ j₂ = 0 ∨ A i₂ j₁ = 0 ∨ A i₂ j₂ = 0) {Rz : Finset ι} {Cz : Finset κ}
    (hpart : ClosedPart A (R \ (Ico 0 (m + 1)).image rs) Rz (C \ (Ico 0 (m + 1)).image cs) Cz)
    (hm : IsMemberPart A Rz Cz) :
    (∀ z ∈ Rz, ∀ j ∈ C, A z j ≠ 0 → j ∈ Cz ∨ j = cs 0) ∧
      (∀ j ∈ Cz, ∀ i ∈ R, A i j ≠ 0 → i ∈ Rz ∨ i = rs m) ∧
        (Rz.filter fun i => A i (cs 0) ≠ 0).card ≤ 2 ∧
          (Cz.filter fun j => A (rs m) j ≠ 0).card ≤ 2 ∧
            (4 ≤ (Rz.filter fun i => A i (cs 0) ≠ 0).card +
              (Cz.filter fun j => A (rs m) j ≠ 0).card → IHBound A Rz Cz 1) := by
  have hRz : Rz ⊆ R := fun z hz => (mem_sdiff.mp (hpart.subR hz)).1
  have hCz : Cz ⊆ C := fun j hj => (mem_sdiff.mp (hpart.subC hj)).1
  have h0 : cs 0 ∈ C := h.mem_c 0 (by omega)
  have h0z : cs 0 ∉ Cz := fun hc =>
    (mem_sdiff.mp (hpart.subC hc)).2 (mem_image.mpr ⟨0, by simp, rfl⟩)
  have hq : rs m ∈ R := h.mem_r m le_rfl
  have hqz : rs m ∉ Rz := fun hr =>
    (mem_sdiff.mp (hpart.subR hr)).2 (mem_image.mpr ⟨m, by simp, rfl⟩)
  have hcap := memberPart_attach_le_two hRz hCz hC4 hm
  have c1 := hcap.1 (cs 0) h0 h0z
  have c2 := hcap.2 (rs m) hq hqz
  refine ⟨fun z hz j hj hA => ?_, fun j hj i hi hA => ?_, c1, c2, fun h4 => ?_⟩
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
  · exact split_part_le_one hRz hCz hC4 hm h0 h0z (by omega) hq hqz (by omega)

end Rule

end ABW
