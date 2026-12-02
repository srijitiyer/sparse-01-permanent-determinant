import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Data.Matrix.Block

/-!
# Permanent identities (Milestone 2)

Laplace-type expansions of `Matrix.permanent` along a row or column, linearity in a row,
and the edge-averaging identity (I2) of the ABW proof. Mathlib (v4.19.0) only has the basic
facts about the permanent, so these are proved here from the definition
`permanent M = ∑ σ, ∏ i, M (σ i) i`.

We also define `permRec`, the permanent computed by recursive row-0 expansion (skipping zero
entries), and prove `permRec n A = A.permanent`. This lets the kernel evaluate permanents of the
small explicit matrices in `ABWExceptional.lean` by `decide +kernel`, without `native_decide`.
-/

open Equiv Finset

namespace Matrix

variable {R : Type*} [CommSemiring R]

/-- Expansion of the permanent along column `0`. -/
theorem permanent_succ_column_zero {n : ℕ} (A : Matrix (Fin n.succ) (Fin n.succ) R) :
    permanent A = ∑ i : Fin n.succ, A i 0 * permanent (A.submatrix i.succAbove Fin.succ) := by
  rw [permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ, Finset.sum_map,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.toEmbedding_apply, Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ, ← Finset.mul_sum]
  congr 1
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [permanent, Fin.succAbove_zero]
  · rw [← permanent_permute_cols i.cycleRange (A.submatrix (Fin.succ i).succAbove Fin.succ)]
    simp only [permanent, submatrix_apply, id, Fin.succAbove_cycleRange]

/-- Expansion of the permanent along row `0`. -/
theorem permanent_succ_row_zero {n : ℕ} (A : Matrix (Fin n.succ) (Fin n.succ) R) :
    permanent A = ∑ j : Fin n.succ, A 0 j * permanent (A.submatrix Fin.succ j.succAbove) := by
  rw [← permanent_transpose A, permanent_succ_column_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← permanent_transpose (A.submatrix Fin.succ j.succAbove)]
  simp only [transpose_apply, transpose_submatrix]

/-- **Row expansion** (vertex expansion, identity (I1)): the permanent of an `(n+1) × (n+1)` matrix
expanded along an arbitrary row `i`. The minor deletes row `i` and column `j`. -/
theorem permanent_succ_row {n : ℕ} (A : Matrix (Fin n.succ) (Fin n.succ) R) (i : Fin n.succ) :
    permanent A = ∑ j : Fin n.succ, A i j * permanent (A.submatrix i.succAbove j.succAbove) := by
  rw [← permanent_permute_cols i.cycleRange.symm A, permanent_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [submatrix_apply, submatrix_submatrix, Fin.cycleRange_symm_zero, id]
  congr 2
  ext a b
  simp [Fin.cycleRange_symm_succ]

/-- **Column expansion** along an arbitrary column `j`. -/
theorem permanent_succ_column {n : ℕ} (A : Matrix (Fin n.succ) (Fin n.succ) R) (j : Fin n.succ) :
    permanent A = ∑ i : Fin n.succ, A i j * permanent (A.submatrix i.succAbove j.succAbove) := by
  rw [← permanent_transpose A, permanent_succ_row _ j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← permanent_transpose (A.submatrix i.succAbove j.succAbove)]
  simp only [transpose_apply, transpose_submatrix]

/-- The permanent is linear in row `i`: replacing row `i` by `r` gives `∑ⱼ r j · (minor i j)`,
where the minors do not involve row `i`. -/
theorem permanent_updateRow {n : ℕ} (A : Matrix (Fin n.succ) (Fin n.succ) R) (i : Fin n.succ)
    (r : Fin n.succ → R) :
    permanent (A.updateRow i r) =
      ∑ j : Fin n.succ, r j * permanent (A.submatrix i.succAbove j.succAbove) := by
  rw [permanent_succ_row _ i]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [updateRow_self]
  congr 2
  ext a b
  simp [updateRow_ne (Fin.succAbove_ne i a)]

/-- Setting the entry `(i, j)` to zero removes exactly the term `A i j · (minor i j)`. -/
theorem permanent_updateRow_zero_add {n : ℕ} (A : Matrix (Fin n.succ) (Fin n.succ) R)
    (i j : Fin n.succ) :
    permanent (A.updateRow i (Function.update (A i) j 0)) +
        A i j * permanent (A.submatrix i.succAbove j.succAbove) = permanent A := by
  rw [permanent_updateRow, permanent_succ_row A i, ← Finset.sum_erase_add _ _ (mem_univ j),
    ← Finset.sum_erase_add _ _ (mem_univ j), Function.update_self, zero_mul, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- **Edge averaging** (identity (I2)), additive form valid over any commutative semiring:
if row `i` vanishes outside `S`, then
`∑_{j ∈ S} perm(A with entry (i,j) set to 0) + perm A = |S| · perm A`. -/
theorem permanent_edge_average_add {n : ℕ} (A : Matrix (Fin n.succ) (Fin n.succ) R)
    (i : Fin n.succ) (S : Finset (Fin n.succ)) (hS : ∀ j ∉ S, A i j = 0) :
    ∑ j ∈ S, permanent (A.updateRow i (Function.update (A i) j 0)) + permanent A =
      S.card • permanent A := by
  have hA : permanent A = ∑ j ∈ S, A i j * permanent (A.submatrix i.succAbove j.succAbove) := by
    rw [permanent_succ_row A i]
    refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_).symm
    rw [hS j hj, zero_mul]
  conv_lhs => rw [hA]
  rw [← Finset.sum_add_distrib, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun j _ => permanent_updateRow_zero_add A i j

/-! ### Rows and columns with one or two nonzero entries (forced edges, identity (I3)) -/

/-- **Forced edge.** If row `i` vanishes outside column `j`, then `perm A = A i j · perm(minor i j)`. -/
theorem permanent_succ_row_single {n : ℕ} (A : Matrix (Fin n.succ) (Fin n.succ) R)
    (i j : Fin n.succ) (h0 : ∀ k, k ≠ j → A i k = 0) :
    permanent A = A i j * permanent (A.submatrix i.succAbove j.succAbove) := by
  rw [permanent_succ_row A i]
  exact Fintype.sum_eq_single j fun k hk => by rw [h0 k hk, zero_mul]

/-- **Forced edge**, column form. -/
theorem permanent_succ_column_single {n : ℕ} (A : Matrix (Fin n.succ) (Fin n.succ) R)
    (i j : Fin n.succ) (h0 : ∀ k, k ≠ i → A k j = 0) :
    permanent A = A i j * permanent (A.submatrix i.succAbove j.succAbove) := by
  rw [permanent_succ_column A j]
  exact Fintype.sum_eq_single i fun k hk => by rw [h0 k hk, zero_mul]

/-- **Identity (I3), basic step.** If row `i` vanishes outside two distinct columns `j₁`, `j₂`
(a vertex of degree 2), then `perm A = A i j₁ · perm(minor i j₁) + A i j₂ · perm(minor i j₂)`. -/
theorem permanent_succ_row_pair {n : ℕ} (A : Matrix (Fin n.succ) (Fin n.succ) R)
    (i j₁ j₂ : Fin n.succ) (hne : j₁ ≠ j₂) (h0 : ∀ k, k ≠ j₁ → k ≠ j₂ → A i k = 0) :
    permanent A = A i j₁ * permanent (A.submatrix i.succAbove j₁.succAbove) +
      A i j₂ * permanent (A.submatrix i.succAbove j₂.succAbove) := by
  rw [permanent_succ_row A i]
  exact Fintype.sum_eq_add j₁ j₂ hne fun k hk => by rw [h0 k hk.1 hk.2, zero_mul]

/-- **Identity (I3), basic step**, column form. -/
theorem permanent_succ_column_pair {n : ℕ} (A : Matrix (Fin n.succ) (Fin n.succ) R)
    (i₁ i₂ j : Fin n.succ) (hne : i₁ ≠ i₂) (h0 : ∀ k, k ≠ i₁ → k ≠ i₂ → A k j = 0) :
    permanent A = A i₁ j * permanent (A.submatrix i₁.succAbove j.succAbove) +
      A i₂ j * permanent (A.submatrix i₂.succAbove j.succAbove) := by
  rw [permanent_succ_column A j]
  exact Fintype.sum_eq_add i₁ i₂ hne fun k hk => by rw [h0 k hk.1 hk.2, zero_mul]

/-- **Identity (I3) for a thread with two interior vertices**, `p₀ - p₁ - p₂ - q`, as an iterated
basic step. The row `i` (`= p₁`) vanishes outside the columns `c₀` (`= p₀`) and
`j = c₀.succAbove j'` (`= p₂`); the column `j` vanishes outside the rows `i` and
`i.succAbove r'` (`= q`). Then
`perm A = A i j · perm(A - p₁ - p₂) + A i c₀ · A q p₂ · perm(A - p₁ - p₀ - q - p₂)`,
i.e. `pm(H) = pm(H - P) + pm(H - P - p₀ - q)` for a 0-1 matrix. -/
theorem permanent_thread_two {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (i c₀ : Fin (n + 2)) (r' j' : Fin (n + 1)) (hne : c₀ ≠ c₀.succAbove j')
    (hrow : ∀ k, k ≠ c₀ → k ≠ c₀.succAbove j' → A i k = 0)
    (hcol : ∀ k, k ≠ i → k ≠ i.succAbove r' → A k (c₀.succAbove j') = 0) :
    permanent A =
      A i (c₀.succAbove j') * permanent (A.submatrix i.succAbove (c₀.succAbove j').succAbove) +
        A i c₀ * (A (i.succAbove r') (c₀.succAbove j') *
          permanent ((A.submatrix i.succAbove c₀.succAbove).submatrix r'.succAbove
            j'.succAbove)) := by
  rw [permanent_succ_row_pair A i c₀ (c₀.succAbove j') hne hrow, add_comm]
  congr 2
  refine permanent_succ_column_single (A.submatrix i.succAbove c₀.succAbove) r' j' fun k hk => ?_
  simp only [submatrix_apply]
  exact hcol _ (Fin.succAbove_ne i k) fun h => hk (Fin.succAbove_right_injective h)

/-! ### Block-triangular matrices (first step towards the cut identity (I6)) -/

open Equiv.Perm in
/-- The permanent of a block upper-triangular matrix is the product of the diagonal blocks'
permanents: in a bipartite graph whose cut edges all go from the rows of `S` to the columns of
`T` (both sides balanced), no perfect matching uses a cut edge. -/
theorem permanent_fromBlocks_zero₂₁ {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m m R) (B : Matrix m n R) (D : Matrix n n R) :
    (Matrix.fromBlocks A B 0 D).permanent = A.permanent * D.permanent := by
  classical
  simp_rw [permanent]
  convert Eq.symm <|
    sum_subset (M := R) (subset_univ ((sumCongrHom m n).range : Set (Perm (m ⊕ n))).toFinset) ?_
  · simp_rw [sum_mul_sum, ← sum_product', univ_product_univ]
    refine sum_nbij (fun σ ↦ σ.fst.sumCongr σ.snd) ?_ ?_ ?_ ?_
    · intro σ₁₂ _
      simp
    · intro σ₁ _ σ₂ _
      dsimp only
      intro h
      have h2 : ∀ x, Perm.sumCongr σ₁.fst σ₁.snd x = Perm.sumCongr σ₂.fst σ₂.snd x :=
        DFunLike.congr_fun h
      simp only [Sum.map_inr, Sum.map_inl, Perm.sumCongr_apply, Sum.forall, Sum.inl.injEq,
        Sum.inr.injEq] at h2
      ext x
      · exact h2.left x
      · exact h2.right x
    · intro σ hσ
      rw [mem_coe, Set.mem_toFinset] at hσ
      obtain ⟨σ₁₂, hσ₁₂⟩ := hσ
      use σ₁₂
      rw [← hσ₁₂]
      simp
    · simp only [forall_prop_of_true, Prod.forall, mem_univ]
      intro σ₁ σ₂
      rw [Fintype.prod_sum_type]
      simp_rw [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, fromBlocks_apply₁₁,
        fromBlocks_apply₂₂]
  · rintro σ - hσn
    have h1 : ¬∀ x, ∃ y, Sum.inl y = σ (Sum.inl x) := by
      rw [Set.mem_toFinset] at hσn
      simpa only [Set.MapsTo, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff] using
        mt mem_sumCongrHom_range_of_perm_mapsTo_inl hσn
    obtain ⟨a, ha⟩ := not_forall.mp h1
    rcases hx : σ (Sum.inl a) with a2 | b
    · have hn := (not_exists.mp ha) a2
      exact absurd hx.symm hn
    · rw [Finset.prod_eq_zero (Finset.mem_univ (Sum.inl a))]
      rw [hx, fromBlocks_apply₂₁, zero_apply]

/-- Block lower-triangular matrices. -/
theorem permanent_fromBlocks_zero₁₂ {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m m R) (C : Matrix n m R) (D : Matrix n n R) :
    (Matrix.fromBlocks A 0 C D).permanent = A.permanent * D.permanent := by
  rw [← permanent_transpose, fromBlocks_transpose, transpose_zero, permanent_fromBlocks_zero₂₁,
    permanent_transpose, permanent_transpose]

/-- **Block-diagonal matrices** (disjoint union of bipartite graphs):
`perm (diag(A, D)) = perm A · perm D`. -/
theorem permanent_fromBlocks_diag {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m m R) (D : Matrix n n R) :
    (Matrix.fromBlocks A 0 0 D).permanent = A.permanent * D.permanent :=
  permanent_fromBlocks_zero₂₁ A 0 D

end Matrix

namespace ABW

open Matrix

/-- **Edge averaging** (identity (I2)) for a natural-number matrix whose row `i` has `d` ones and
zeros elsewhere (e.g. a 0-1 matrix): summing, over the ones `(i, j)` of row `i`, the permanent of
`A` with that entry set to `0` gives `(d - 1) · perm A`. -/
theorem permanent_edge_average {n : ℕ} (A : Matrix (Fin n.succ) (Fin n.succ) ℕ) (i : Fin n.succ)
    (h01 : ∀ j, A i j ≤ 1) :
    ∑ j ∈ Finset.univ.filter (fun j => A i j = 1),
        (A.updateRow i (Function.update (A i) j 0)).permanent =
      ((Finset.univ.filter (fun j => A i j = 1)).card - 1) * A.permanent := by
  have key := permanent_edge_average_add A i (Finset.univ.filter (fun j => A i j = 1))
    (fun j hj => by
      have := h01 j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      omega)
  rw [smul_eq_mul] at key
  rw [Nat.sub_one_mul]
  omega

/-- **Vertex expansion** (identity (I1)) restricted to the support of row `i`. -/
theorem permanent_vertex_expansion {n : ℕ} (A : Matrix (Fin n.succ) (Fin n.succ) ℕ)
    (i : Fin n.succ) (h01 : ∀ j, A i j ≤ 1) :
    A.permanent = ∑ j ∈ Finset.univ.filter (fun j => A i j = 1),
        (A.submatrix i.succAbove j.succAbove).permanent := by
  rw [permanent_succ_row A i, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j => A i j = 1)]
  have h0 : ∑ j ∈ Finset.univ.filter (fun j => ¬ A i j = 1),
      A i j * (A.submatrix i.succAbove j.succAbove).permanent = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have : A i j = 0 := by have := h01 j; omega
    rw [this, zero_mul]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rw [hj, one_mul]

/-! ### A kernel-evaluable permanent -/

/-- The permanent by recursive expansion along row `0`, skipping zero entries
(so that the kernel never evaluates minors multiplied by `0`). -/
def permRec : (n : ℕ) → Matrix (Fin n) (Fin n) ℕ → ℕ
  | 0, _ => 1
  | n + 1, A => ∑ j : Fin (n + 1),
      if A 0 j = 0 then 0 else A 0 j * permRec n (A.submatrix Fin.succ j.succAbove)

theorem permRec_eq_permanent : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ),
    permRec n A = A.permanent
  | 0, A => by rw [permRec, permanent_isEmpty]
  | n + 1, A => by
    rw [permRec, permanent_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [h, zero_mul]
    · rw [permRec_eq_permanent n]

end ABW
