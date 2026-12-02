import ABWIdentities

/-!
# Perfect matchings between finite vertex sets (Milestone 2, graph-level framework)

A bipartite graph is given by a weight matrix `A : ι → κ → S` (rows `ι`, columns `κ`; for a 0-1
matrix the edges are the entries equal to 1). For finite sets of rows `R` and columns `C`, a
*perfect matching* between `R` and `C` is a finite set `M` of pairs whose first coordinates are
exactly `R`, whose second coordinates are exactly `C`, and in which no row and no column occurs
twice. `permSub A R C` is the weighted number of perfect matchings, i.e. the permanent of the
`R × C` submatrix (`permSub_eq_permanent`).

Deleting vertices is `Finset.erase` / `\`, so repeated deletions need no reindexing. We prove the
row and column expansions, forced edges, forced chains, and the identities of the paper:
the thread identity (I3) for every length, loops (I4), parallel threads (I5), and the cut identity
(I6) as a sum over matchings of cut edges.
-/

open Finset

namespace ABW

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- `M` is a perfect matching between the rows `R` and the columns `C`. -/
def IsPM (R : Finset ι) (C : Finset κ) (M : Finset (ι × κ)) : Prop :=
  M.image Prod.fst = R ∧ M.image Prod.snd = C ∧
    (∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e') ∧ (∀ e ∈ M, ∀ e' ∈ M, e.2 = e'.2 → e = e')

instance (R : Finset ι) (C : Finset κ) : DecidablePred (IsPM R C) := fun M => by
  unfold IsPM; infer_instance

/-- The perfect matchings between `R` and `C`. -/
def pms (R : Finset ι) (C : Finset κ) : Finset (Finset (ι × κ)) :=
  (R ×ˢ C).powerset.filter (IsPM R C)

theorem IsPM.subset {R : Finset ι} {C : Finset κ} {M : Finset (ι × κ)} (h : IsPM R C M) :
    M ⊆ R ×ˢ C := by
  intro e he
  rw [mem_product]
  exact ⟨h.1 ▸ mem_image_of_mem _ he, h.2.1 ▸ mem_image_of_mem _ he⟩

theorem mem_pms {R : Finset ι} {C : Finset κ} {M : Finset (ι × κ)} : M ∈ pms R C ↔ IsPM R C M := by
  unfold pms
  rw [mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.subset, h⟩⟩

theorem IsPM.fst_mem {R : Finset ι} {C : Finset κ} {M : Finset (ι × κ)} (h : IsPM R C M)
    {e : ι × κ} (he : e ∈ M) : e.1 ∈ R := h.1 ▸ mem_image_of_mem _ he

theorem IsPM.snd_mem {R : Finset ι} {C : Finset κ} {M : Finset (ι × κ)} (h : IsPM R C M)
    {e : ι × κ} (he : e ∈ M) : e.2 ∈ C := h.2.1 ▸ mem_image_of_mem _ he

/-- Every row of `R` has a partner. -/
theorem IsPM.exists_partner {R : Finset ι} {C : Finset κ} {M : Finset (ι × κ)} (h : IsPM R C M)
    {r : ι} (hr : r ∈ R) : ∃ c, (r, c) ∈ M := by
  rw [← h.1, mem_image] at hr
  obtain ⟨e, he, rfl⟩ := hr
  exact ⟨e.2, he⟩

theorem IsPM.partner_unique {R : Finset ι} {C : Finset κ} {M : Finset (ι × κ)} (h : IsPM R C M)
    {r : ι} {c c' : κ} (hc : (r, c) ∈ M) (hc' : (r, c') ∈ M) : c = c' := by
  have := h.2.2.1 _ hc _ hc' rfl
  exact (Prod.mk.inj this).2

/-- Removing a pair of a perfect matching gives a perfect matching of the smaller sets. -/
theorem IsPM.erase {R : Finset ι} {C : Finset κ} {M : Finset (ι × κ)} (h : IsPM R C M)
    {r : ι} {c : κ} (hrc : (r, c) ∈ M) : IsPM (R.erase r) (C.erase c) (M.erase (r, c)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, fun e he e' he' hee => h3 e (mem_of_mem_erase he) e' (mem_of_mem_erase he') hee,
    fun e he e' he' hee => h4 e (mem_of_mem_erase he) e' (mem_of_mem_erase he') hee⟩
  · ext x
    simp only [mem_image, mem_erase]
    constructor
    · rintro ⟨e, ⟨hne, he⟩, rfl⟩
      exact ⟨fun hx => hne (h3 e he (r, c) hrc hx), h1 ▸ mem_image_of_mem _ he⟩
    · rintro ⟨hx, hxR⟩
      rw [← h1, mem_image] at hxR
      obtain ⟨e, he, rfl⟩ := hxR
      exact ⟨e, ⟨fun h => hx (by rw [h]), he⟩, rfl⟩
  · ext x
    simp only [mem_image, mem_erase]
    constructor
    · rintro ⟨e, ⟨hne, he⟩, rfl⟩
      exact ⟨fun hx => hne (h4 e he (r, c) hrc hx), h2 ▸ mem_image_of_mem _ he⟩
    · rintro ⟨hx, hxC⟩
      rw [← h2, mem_image] at hxC
      obtain ⟨e, he, rfl⟩ := hxC
      exact ⟨e, ⟨fun h => hx (by rw [h]), he⟩, rfl⟩

/-- Adding a pair `(r, c)` to a perfect matching of `R - r` and `C - c`. -/
theorem IsPM.insert {R : Finset ι} {C : Finset κ} {M : Finset (ι × κ)} {r : ι} {c : κ}
    (h : IsPM (R.erase r) (C.erase c) M) (hr : r ∈ R) (hc : c ∈ C) :
    IsPM R C (insert (r, c) M) := by
  have hfst : ∀ e ∈ M, e.1 ≠ r := fun e he => (mem_erase.mp (h.fst_mem he)).1
  have hsnd : ∀ e ∈ M, e.2 ≠ c := fun e he => (mem_erase.mp (h.snd_mem he)).1
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [image_insert, h1, insert_erase hr]
  · rw [image_insert, h2, insert_erase hc]
  · intro e he e' he' hee
    rw [mem_insert] at he he'
    rcases he with rfl | he <;> rcases he' with rfl | he'
    · rfl
    · exact absurd hee.symm (hfst _ he')
    · exact absurd hee (hfst _ he)
    · exact h3 e he e' he' hee
  · intro e he e' he' hee
    rw [mem_insert] at he he'
    rcases he with rfl | he <;> rcases he' with rfl | he'
    · rfl
    · exact absurd hee.symm (hsnd _ he')
    · exact absurd hee (hsnd _ he)
    · exact h4 e he e' he' hee

theorem IsPM.not_mem_erase {R : Finset ι} {C : Finset κ} {M : Finset (ι × κ)} {r : ι} {c : κ}
    (h : IsPM (R.erase r) (C.erase c) M) : (r, c) ∉ M := fun hm =>
  (mem_erase.mp (h.fst_mem hm)).1 rfl

theorem IsPM.card_eq {R : Finset ι} {C : Finset κ} {M : Finset (ι × κ)} (h : IsPM R C M) :
    R.card = C.card := by
  rw [← h.1, ← h.2.1, card_image_of_injOn (fun e he e' he' hee => h.2.2.1 e he e' he' hee),
    card_image_of_injOn (fun e he e' he' hee => h.2.2.2 e he e' he' hee)]

theorem pms_empty : pms (∅ : Finset ι) (∅ : Finset κ) = {∅} := by
  ext M
  rw [mem_pms, mem_singleton]
  constructor
  · intro h
    have := h.1
    rwa [image_eq_empty] at this
  · rintro rfl
    simp [IsPM]

variable {S : Type*} [CommSemiring S]

/-- The permanent of `A` on the rows `R` and the columns `C`: the weighted number of perfect
matchings between `R` and `C` (for a 0-1 matrix, the number of perfect matchings of the induced
bipartite graph). -/
def permSub (A : ι → κ → S) (R : Finset ι) (C : Finset κ) : S :=
  ∑ M ∈ pms R C, ∏ e ∈ M, A e.1 e.2

@[simp]
theorem permSub_empty (A : ι → κ → S) : permSub A ∅ ∅ = 1 := by
  simp [permSub, pms_empty]

theorem permSub_eq_zero_of_card_ne (A : ι → κ → S) {R : Finset ι} {C : Finset κ}
    (h : R.card ≠ C.card) : permSub A R C = 0 := by
  refine sum_eq_zero fun M hM => ?_
  exact absurd (mem_pms.mp hM).card_eq h

/-- **Row expansion** (vertex expansion (I1) at a row `r`). -/
theorem permSub_row (A : ι → κ → S) {R : Finset ι} {C : Finset κ} {r : ι} (hr : r ∈ R) :
    permSub A R C = ∑ c ∈ C, A r c * permSub A (R.erase r) (C.erase c) := by
  unfold permSub
  have step1 : ∀ M ∈ pms R C, (∏ e ∈ M, A e.1 e.2) =
      ∑ c ∈ C, if (r, c) ∈ M then ∏ e ∈ M, A e.1 e.2 else 0 := by
    intro M hM
    rw [mem_pms] at hM
    obtain ⟨c₀, hc₀⟩ := hM.exists_partner hr
    have hc₀C : c₀ ∈ C := hM.snd_mem hc₀
    rw [sum_eq_single_of_mem c₀ hc₀C, if_pos hc₀]
    intro c _ hne
    rw [if_neg]
    intro hm
    exact hne (hM.partner_unique hm hc₀)
  rw [sum_congr rfl step1, sum_comm]
  refine sum_congr rfl fun c hc => ?_
  rw [← sum_filter, mul_sum]
  refine sum_nbij' (fun M => M.erase (r, c)) (fun M => insert (r, c) M) ?_ ?_ ?_ ?_ ?_
  · intro M hM
    rw [mem_filter, mem_pms] at hM
    rw [mem_pms]
    exact hM.1.erase hM.2
  · intro M hM
    rw [mem_pms] at hM
    rw [mem_filter, mem_pms]
    exact ⟨hM.insert hr hc, mem_insert_self _ _⟩
  · intro M hM
    rw [mem_filter] at hM
    exact insert_erase hM.2
  · intro M hM
    rw [mem_pms] at hM
    exact erase_insert hM.not_mem_erase
  · intro M hM
    rw [mem_filter] at hM
    rw [← mul_prod_erase _ _ hM.2]

theorem map_swap_swap {α β : Type*} (M : Finset (α × β)) :
    (M.map (Equiv.prodComm α β).toEmbedding).map (Equiv.prodComm β α).toEmbedding = M := by
  ext x; simp

/-- The transposed graph has the same perfect matchings (with coordinates swapped). -/
theorem permSub_transpose (A : ι → κ → S) (R : Finset ι) (C : Finset κ) :
    permSub (fun j i => A i j) C R = permSub A R C := by
  unfold permSub
  have hsw : ∀ M : Finset (ι × κ),
      IsPM C R (M.map (Equiv.prodComm ι κ).toEmbedding) ↔ IsPM R C M := by
    intro M
    simp only [IsPM, map_eq_image, Equiv.coe_toEmbedding, image_image]
    have e1 : Prod.fst ∘ (Equiv.prodComm ι κ) = Prod.snd := by ext; simp
    have e2 : Prod.snd ∘ (Equiv.prodComm ι κ) = Prod.fst := by ext; simp
    rw [e1, e2]
    simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Prod.swap_inj]
    tauto
  refine (sum_nbij' (fun M => M.map (Equiv.prodComm κ ι).toEmbedding)
    (fun M => M.map (Equiv.prodComm ι κ).toEmbedding) ?_ ?_ ?_ ?_ ?_)
  · intro M hM
    rw [mem_pms] at hM ⊢
    rw [← hsw, map_swap_swap]
    exact hM
  · intro M hM
    rw [mem_pms] at hM ⊢
    exact (hsw M).2 hM
  · intro M _
    exact map_swap_swap M
  · intro M _
    exact map_swap_swap M
  · intro M _
    rw [prod_map]
    rfl

/-- **Column expansion** at a column `c`. -/
theorem permSub_col (A : ι → κ → S) {R : Finset ι} {C : Finset κ} {c : κ} (hc : c ∈ C) :
    permSub A R C = ∑ r ∈ R, A r c * permSub A (R.erase r) (C.erase c) := by
  rw [← permSub_transpose, permSub_row _ hc]
  refine sum_congr rfl fun r _ => ?_
  rw [permSub_transpose]

/-- **Forced edge.** If the only neighbour of the row `r` in `C` is `c`, then
`pm = A r c · pm(R - r, C - c)`. -/
theorem permSub_row_single (A : ι → κ → S) {R : Finset ι} {C : Finset κ} {r : ι} {c : κ}
    (hr : r ∈ R) (hc : c ∈ C) (h0 : ∀ c' ∈ C, c' ≠ c → A r c' = 0) :
    permSub A R C = A r c * permSub A (R.erase r) (C.erase c) := by
  rw [permSub_row A hr, sum_eq_single_of_mem c hc fun c' hc' hne => by rw [h0 c' hc' hne, zero_mul]]

/-- **Forced edge**, column form. -/
theorem permSub_col_single (A : ι → κ → S) {R : Finset ι} {C : Finset κ} {r : ι} {c : κ}
    (hr : r ∈ R) (hc : c ∈ C) (h0 : ∀ r' ∈ R, r' ≠ r → A r' c = 0) :
    permSub A R C = A r c * permSub A (R.erase r) (C.erase c) := by
  rw [permSub_col A hc, sum_eq_single_of_mem r hr fun r' hr' hne => by rw [h0 r' hr' hne, zero_mul]]

/-- **Vertex of degree 2** (the basic step of (I3)): a row `r` with neighbours `c₁ ≠ c₂` in `C`. -/
theorem permSub_row_pair (A : ι → κ → S) {R : Finset ι} {C : Finset κ} {r : ι} {c₁ c₂ : κ}
    (hr : r ∈ R) (h₁ : c₁ ∈ C) (h₂ : c₂ ∈ C) (hne : c₁ ≠ c₂)
    (h0 : ∀ c' ∈ C, c' ≠ c₁ → c' ≠ c₂ → A r c' = 0) :
    permSub A R C = A r c₁ * permSub A (R.erase r) (C.erase c₁) +
      A r c₂ * permSub A (R.erase r) (C.erase c₂) := by
  rw [permSub_row A hr]
  exact sum_eq_add_of_mem c₁ c₂ h₁ h₂ hne fun c' hc' hn => by rw [h0 c' hc' hn.1 hn.2, zero_mul]

/-! ### Agreement with `Matrix.permanent` -/

/-- `permSub` on the images of two enumerations `Fin n ↪ ι`, `Fin n ↪ κ` is the permanent of the
corresponding square matrix. -/
theorem permSub_map_eq_permanent (A : ι → κ → S) :
    ∀ (n : ℕ) (e : Fin n ↪ ι) (e' : Fin n ↪ κ),
      permSub A (univ.map e) (univ.map e') = (Matrix.of fun k l => A (e k) (e' l)).permanent
  | 0, e, e' => by
    rw [Matrix.permanent_isEmpty]
    have h1 : (univ : Finset (Fin 0)).map e = ∅ := by simp
    have h2 : (univ : Finset (Fin 0)).map e' = ∅ := by simp
    rw [h1, h2, permSub_empty]
  | n + 1, e, e' => by
    rw [permSub_row A (mem_map_of_mem e (mem_univ 0)), Matrix.permanent_succ_row_zero, sum_map]
    refine sum_congr rfl fun l _ => ?_
    have hR : (univ.map e).erase (e 0) = univ.map ((Fin.succEmb n).trans e) := by
      ext x
      simp only [mem_erase, mem_map, mem_univ, true_and, Function.Embedding.trans_apply,
        Fin.coe_succEmb]
      constructor
      · rintro ⟨hx, k, rfl⟩
        have hk : k ≠ 0 := fun h => hx (by rw [h])
        obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr hk
        exact ⟨k', rfl⟩
      · rintro ⟨k', rfl⟩
        exact ⟨fun h => Fin.succ_ne_zero k' (e.injective h), _, rfl⟩
    have hC : (univ.map e').erase (e' l) = univ.map ((Fin.succAboveEmb l).trans e') := by
      ext x
      simp only [mem_erase, mem_map, mem_univ, true_and, Function.Embedding.trans_apply,
        Fin.succAboveEmb_apply]
      constructor
      · rintro ⟨hx, k, rfl⟩
        have hk : k ≠ l := fun h => hx (by rw [h])
        obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
        exact ⟨k', rfl⟩
      · rintro ⟨k', rfl⟩
        exact ⟨fun h => Fin.succAbove_ne l k' (e'.injective h), _, rfl⟩
    rw [hR, hC, permSub_map_eq_permanent A n]
    rfl

/-- **`permSub` is the permanent of the submatrix**: for any enumerations of `R` and `C` by
`Fin n` (so `|R| = |C| = n`), `permSub A R C` is the permanent of the `n × n` matrix
`A (eR k) (eC l)`. -/
theorem permSub_eq_permanent (A : ι → κ → S) (R : Finset ι) (C : Finset κ) (n : ℕ)
    (eR : Fin n ≃ R) (eC : Fin n ≃ C) :
    permSub A R C = (Matrix.of fun k l => A (eR k) (eC l)).permanent := by
  have hR : univ.map (eR.toEmbedding.trans (Function.Embedding.subtype (· ∈ R))) = R := by
    ext x
    simp only [mem_map, mem_univ, true_and, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
    exact ⟨by rintro ⟨k, rfl⟩; exact (eR k).2, fun hx => ⟨eR.symm ⟨x, hx⟩, by simp⟩⟩
  have hC : univ.map (eC.toEmbedding.trans (Function.Embedding.subtype (· ∈ C))) = C := by
    ext x
    simp only [mem_map, mem_univ, true_and, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
    exact ⟨by rintro ⟨k, rfl⟩; exact (eC k).2, fun hx => ⟨eC.symm ⟨x, hx⟩, by simp⟩⟩
  conv_lhs => rw [← hR, ← hC]
  rw [permSub_map_eq_permanent]
  rfl

/-! ### Forced chains -/

/-- **Forced chain (rows).** The rows `x 0, …, x (m-1)` are forced in turn: among the columns not
yet used, row `x k` has the single neighbour `y k`. Then the whole chain is matched. -/
theorem permSub_rowChain (A : ι → κ → S) (x : ℕ → ι) (y : ℕ → κ) :
    ∀ (m : ℕ) (R : Finset ι) (C : Finset κ), (∀ k < m, x k ∈ R) → (∀ k < m, y k ∈ C) →
      (∀ k < m, ∀ j < m, x k = x j → k = j) → (∀ k < m, ∀ j < m, y k = y j → k = j) →
      (∀ k < m, ∀ c ∈ C, A (x k) c ≠ 0 → c = y k ∨ ∃ j < k, c = y j) →
      permSub A R C = (∏ k ∈ range m, A (x k) (y k)) *
        permSub A (R \ (range m).image x) (C \ (range m).image y)
  | 0, R, C, _, _, _, _, _ => by simp
  | m + 1, R, C, hx, hy, hxi, hyi, hs => by
    rw [permSub_rowChain A x y m R C (fun k hk => hx k (by omega)) (fun k hk => hy k (by omega))
      (fun k hk j hj => hxi k (by omega) j (by omega))
      (fun k hk j hj => hyi k (by omega) j (by omega)) (fun k hk => hs k (by omega))]
    have hxm : x m ∈ R \ (range m).image x := by
      rw [mem_sdiff, mem_image]
      refine ⟨hx m (by omega), ?_⟩
      rintro ⟨j, hj, hjm⟩
      rw [mem_range] at hj
      have := hxi j (by omega) m (by omega) hjm
      omega
    have hym : y m ∈ C \ (range m).image y := by
      rw [mem_sdiff, mem_image]
      refine ⟨hy m (by omega), ?_⟩
      rintro ⟨j, hj, hjm⟩
      rw [mem_range] at hj
      have := hyi j (by omega) m (by omega) hjm
      omega
    have hsupp : ∀ c ∈ C \ (range m).image y, c ≠ y m → A (x m) c = 0 := by
      intro c hc hne
      by_contra hA
      rcases hs m (by omega) c (mem_sdiff.mp hc).1 hA with h | ⟨j, hj, rfl⟩
      · exact hne h
      · exact (mem_sdiff.mp hc).2 (mem_image_of_mem _ (mem_range.mpr hj))
    rw [permSub_row_single A hxm hym hsupp, prod_range_succ, range_succ, image_insert,
      image_insert, sdiff_insert, sdiff_insert]
    ring

/-- **Forced chain (columns).** The columns `y 0, …, y (m-1)` are forced in turn: among the rows
not yet used, column `y k` has the single neighbour `x k`. -/
theorem permSub_colChain (A : ι → κ → S) (x : ℕ → ι) (y : ℕ → κ) (m : ℕ) (R : Finset ι)
    (C : Finset κ) (hx : ∀ k < m, x k ∈ R) (hy : ∀ k < m, y k ∈ C)
    (hxi : ∀ k < m, ∀ j < m, x k = x j → k = j) (hyi : ∀ k < m, ∀ j < m, y k = y j → k = j)
    (hs : ∀ k < m, ∀ r ∈ R, A r (y k) ≠ 0 → r = x k ∨ ∃ j < k, r = x j) :
    permSub A R C = (∏ k ∈ range m, A (x k) (y k)) *
      permSub A (R \ (range m).image x) (C \ (range m).image y) := by
  rw [← permSub_transpose, permSub_rowChain (fun j i => A i j) y x m C R hy hx hyi hxi hs,
    permSub_transpose]

/-- Index bookkeeping: erasing `f a` and then the values `f (a+1+k)`, `k < n`. -/
theorem erase_sdiff_image_shift {α : Type*} [DecidableEq α] (s : Finset α) (f : ℕ → α)
    (a n : ℕ) :
    (s.erase (f a)) \ (range n).image (fun k => f (a + 1 + k)) =
      s \ (Ico a (a + 1 + n)).image f := by
  ext z
  simp only [mem_sdiff, mem_erase, mem_image, mem_range, mem_Ico]
  constructor
  · rintro ⟨⟨hz, hzs⟩, hno⟩
    refine ⟨hzs, ?_⟩
    rintro ⟨i, ⟨hai, hi⟩, hfi⟩
    rcases Nat.eq_or_lt_of_le hai with h | h
    · exact hz (by rw [← hfi, ← h])
    · exact hno ⟨i - (a + 1), by omega, by rw [← hfi]; congr 1; omega⟩
  · rintro ⟨hzs, hno⟩
    refine ⟨⟨fun h => hno ⟨a, ⟨le_rfl, by omega⟩, h.symm⟩, hzs⟩, ?_⟩
    rintro ⟨k, hk, hfk⟩
    exact hno ⟨a + 1 + k, ⟨by omega, by omega⟩, hfk⟩

/-! ### Threads, loops (identities (I3), (I4)) -/

/-- **Identity (I3), even threads.** The path `c 0 - r 0 - c 1 - r 1 - ⋯ - r (m-1) - c m - r m`
has interior `r 0, …, r (m-1)`, `c 1, …, c m` (all of degree 2) and ends `p₀ = c 0`, `q = r m`.
If all path edges have weight 1, then `pm(H) = pm(H - P) + pm(H - P - p₀ - q)`. -/
theorem permSub_thread_even (A : ι → κ → S) (r : ℕ → ι) (c : ℕ → κ) (m : ℕ) (hm : 1 ≤ m)
    (R : Finset ι) (C : Finset κ)
    (hr : ∀ k ≤ m, r k ∈ R) (hc : ∀ k ≤ m, c k ∈ C)
    (hri : ∀ k ≤ m, ∀ j ≤ m, r k = r j → k = j) (hci : ∀ k ≤ m, ∀ j ≤ m, c k = c j → k = j)
    (hrow : ∀ k < m, ∀ c' ∈ C, A (r k) c' ≠ 0 → c' = c k ∨ c' = c (k + 1))
    (hcol : ∀ k, 1 ≤ k → k ≤ m → ∀ r' ∈ R, A r' (c k) ≠ 0 → r' = r (k - 1) ∨ r' = r k)
    (he1 : ∀ k ≤ m, A (r k) (c k) = 1) (he2 : ∀ k < m, A (r k) (c (k + 1)) = 1) :
    permSub A R C = permSub A (R \ (Ico 0 m).image r) (C \ (Ico 1 (m + 1)).image c) +
      permSub A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 0 (m + 1)).image c) := by
  have hne01 : c 1 ≠ c 0 := fun h => by have := hci 1 hm 0 (by omega) h; omega
  rw [permSub_row_pair A (hr 0 (by omega)) (hc 1 hm) (hc 0 (by omega)) hne01
    (fun c' hc' h1 h0 => by
      by_contra hA
      rcases hrow 0 (by omega) c' hc' hA with h | h
      · exact h0 h
      · exact h1 h),
    he2 0 (by omega), he1 0 (by omega), one_mul, one_mul]
  congr 1
  · -- the branch through `c 1`: rows `r 1, …, r (m-1)` are forced onto `c 2, …, c m`
    rw [permSub_rowChain A (fun k => r (0 + 1 + k)) (fun k => c (1 + 1 + k)) (m - 1)
      (R.erase (r 0)) (C.erase (c 1))
      (fun k hk => mem_erase.mpr ⟨fun h => by have := hri _ (by omega) 0 (by omega) h; omega,
        hr _ (by omega)⟩)
      (fun k hk => mem_erase.mpr ⟨fun h => by have := hci _ (by omega) 1 (by omega) h; omega,
        hc _ (by omega)⟩)
      (fun k hk j hj h => by have := hri _ (by omega) _ (by omega) h; omega)
      (fun k hk j hj h => by have := hci _ (by omega) _ (by omega) h; omega)
      (fun k hk c' hc' hA => by
        rcases hrow (0 + 1 + k) (by omega) c' (mem_of_mem_erase hc') hA with h | h
        · rcases Nat.eq_zero_or_pos k with hk0 | hk0
          · subst hk0; exact absurd h (mem_erase.mp hc').1
          · exact Or.inr ⟨k - 1, by omega, by rw [h]; congr 1; omega⟩
        · exact Or.inl (by rw [h]; congr 1; omega)),
      prod_eq_one fun k hk => by
        have := he2 (0 + 1 + k) (by simp at hk; omega)
        rwa [show 0 + 1 + k + 1 = 1 + 1 + k by omega] at this,
      one_mul, erase_sdiff_image_shift, erase_sdiff_image_shift,
      show 0 + 1 + (m - 1) = m by omega, show 1 + 1 + (m - 1) = m + 1 by omega]
  · -- the branch through `c 0`: columns `c 1, …, c m` are forced onto `r 1, …, r m`
    rw [permSub_colChain A (fun k => r (0 + 1 + k)) (fun k => c (0 + 1 + k)) m
      (R.erase (r 0)) (C.erase (c 0))
      (fun k hk => mem_erase.mpr ⟨fun h => by have := hri _ (by omega) 0 (by omega) h; omega,
        hr _ (by omega)⟩)
      (fun k hk => mem_erase.mpr ⟨fun h => by have := hci _ (by omega) 0 (by omega) h; omega,
        hc _ (by omega)⟩)
      (fun k hk j hj h => by have := hri _ (by omega) _ (by omega) h; omega)
      (fun k hk j hj h => by have := hci _ (by omega) _ (by omega) h; omega)
      (fun k hk r' hr' hA => by
        rcases hcol (0 + 1 + k) (by omega) (by omega) r' (mem_of_mem_erase hr') hA with h | h
        · rcases Nat.eq_zero_or_pos k with hk0 | hk0
          · subst hk0; exact absurd h (mem_erase.mp hr').1
          · exact Or.inr ⟨k - 1, by omega, by rw [h]; congr 1; omega⟩
        · exact Or.inl h),
      prod_eq_one fun k hk => he1 (0 + 1 + k) (by simp at hk; omega),
      one_mul, erase_sdiff_image_shift, erase_sdiff_image_shift,
      show 0 + 1 + m = m + 1 by omega]

/-- **Identity (I3), odd threads.** The path `c 0 - r 0 - c 1 - ⋯ - c m - r m - c (m+1)` has
interior `r 0, …, r m`, `c 1, …, c m` (all of degree 2) and ends `p₀ = c 0`, `q = c (m+1)`.
If all path edges have weight 1, then `pm(H) = pm(H - P - p₀) + pm(H - P - q)`. The ends may
coincide (a loop, see `permSub_loop`). -/
theorem permSub_thread_odd (A : ι → κ → S) (r : ℕ → ι) (c : ℕ → κ) (m : ℕ)
    (R : Finset ι) (C : Finset κ)
    (hr : ∀ k ≤ m, r k ∈ R) (hc : ∀ k ≤ m + 1, c k ∈ C)
    (hri : ∀ k ≤ m, ∀ j ≤ m, r k = r j → k = j) (h01 : c 0 ≠ c 1)
    (hci0 : ∀ k ≤ m, ∀ j ≤ m, c k = c j → k = j)
    (hci1 : ∀ k, 1 ≤ k → k ≤ m + 1 → ∀ j, 1 ≤ j → j ≤ m + 1 → c k = c j → k = j)
    (hrow : ∀ k ≤ m, ∀ c' ∈ C, A (r k) c' ≠ 0 → c' = c k ∨ c' = c (k + 1))
    (hcol : ∀ k, 1 ≤ k → k ≤ m → ∀ r' ∈ R, A r' (c k) ≠ 0 → r' = r (k - 1) ∨ r' = r k)
    (he1 : ∀ k ≤ m, A (r k) (c k) = 1) (he2 : ∀ k ≤ m, A (r k) (c (k + 1)) = 1) :
    permSub A R C = permSub A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 0 (m + 1)).image c) +
      permSub A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 1 (m + 2)).image c) := by
  rw [permSub_row_pair A (hr 0 (by omega)) (hc 0 (by omega)) (hc 1 (by omega)) h01
    (fun c' hc' h0 h1 => by
      by_contra hA
      rcases hrow 0 (by omega) c' hc' hA with h | h
      · exact h0 h
      · exact h1 h),
    he1 0 (by omega), he2 0 (by omega), one_mul, one_mul]
  congr 1
  · -- the branch through `c 0`: columns `c 1, …, c m` are forced onto `r 1, …, r m`
    rw [permSub_colChain A (fun k => r (0 + 1 + k)) (fun k => c (0 + 1 + k)) m
      (R.erase (r 0)) (C.erase (c 0))
      (fun k hk => mem_erase.mpr ⟨fun h => by have := hri _ (by omega) 0 (by omega) h; omega,
        hr _ (by omega)⟩)
      (fun k hk => mem_erase.mpr ⟨fun h => by
          have := hci0 _ (by omega) 0 (by omega) h; omega, hc _ (by omega)⟩)
      (fun k hk j hj h => by have := hri _ (by omega) _ (by omega) h; omega)
      (fun k hk j hj h => by have := hci0 _ (by omega) _ (by omega) h; omega)
      (fun k hk r' hr' hA => by
        rcases hcol (0 + 1 + k) (by omega) (by omega) r' (mem_of_mem_erase hr') hA with h | h
        · rcases Nat.eq_zero_or_pos k with hk0 | hk0
          · subst hk0; exact absurd h (mem_erase.mp hr').1
          · exact Or.inr ⟨k - 1, by omega, by rw [h]; congr 1; omega⟩
        · exact Or.inl h),
      prod_eq_one fun k hk => he1 (0 + 1 + k) (by simp at hk; omega),
      one_mul, erase_sdiff_image_shift, erase_sdiff_image_shift,
      show 0 + 1 + m = m + 1 by omega]
  · -- the branch through `c 1`: rows `r 1, …, r m` are forced onto `c 2, …, c (m+1)`
    rw [permSub_rowChain A (fun k => r (0 + 1 + k)) (fun k => c (1 + 1 + k)) m
      (R.erase (r 0)) (C.erase (c 1))
      (fun k hk => mem_erase.mpr ⟨fun h => by have := hri _ (by omega) 0 (by omega) h; omega,
        hr _ (by omega)⟩)
      (fun k hk => mem_erase.mpr ⟨fun h => by
          have := hci1 _ (by omega) (by omega) 1 (by omega) (by omega) h; omega,
        hc _ (by omega)⟩)
      (fun k hk j hj h => by have := hri _ (by omega) _ (by omega) h; omega)
      (fun k hk j hj h => by
        have := hci1 _ (by omega) (by omega) _ (by omega) (by omega) h; omega)
      (fun k hk c' hc' hA => by
        rcases hrow (0 + 1 + k) (by omega) c' (mem_of_mem_erase hc') hA with h | h
        · rcases Nat.eq_zero_or_pos k with hk0 | hk0
          · subst hk0; exact absurd h (mem_erase.mp hc').1
          · exact Or.inr ⟨k - 1, by omega, by rw [h]; congr 1; omega⟩
        · exact Or.inl (by rw [h]; congr 1; omega)),
      prod_eq_one fun k hk => by
        have := he2 (0 + 1 + k) (by simp at hk; omega)
        rwa [show 0 + 1 + k + 1 = 1 + 1 + k by omega] at this,
      one_mul, erase_sdiff_image_shift, erase_sdiff_image_shift,
      show 0 + 1 + m = m + 1 by omega, show 1 + 1 + m = m + 2 by omega]

/-- **Identity (I4), loops.** A cycle `c 0 - r 0 - c 1 - ⋯ - c m - r m - c 0` through `p = c 0`
whose other vertices have degree 2 (all edges of weight 1): `pm(H) = 2 pm(H - p - loop)`. -/
theorem permSub_loop (A : ι → κ → S) (r : ℕ → ι) (c : ℕ → κ) (m : ℕ) (hm : 1 ≤ m)
    (R : Finset ι) (C : Finset κ)
    (hr : ∀ k ≤ m, r k ∈ R) (hc : ∀ k ≤ m, c k ∈ C) (hloop : c (m + 1) = c 0)
    (hri : ∀ k ≤ m, ∀ j ≤ m, r k = r j → k = j) (hci : ∀ k ≤ m, ∀ j ≤ m, c k = c j → k = j)
    (hrow : ∀ k ≤ m, ∀ c' ∈ C, A (r k) c' ≠ 0 → c' = c k ∨ c' = c (k + 1))
    (hcol : ∀ k, 1 ≤ k → k ≤ m → ∀ r' ∈ R, A r' (c k) ≠ 0 → r' = r (k - 1) ∨ r' = r k)
    (he1 : ∀ k ≤ m, A (r k) (c k) = 1) (he2 : ∀ k ≤ m, A (r k) (c (k + 1)) = 1) :
    permSub A R C = 2 * permSub A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 0 (m + 1)).image c) := by
  have hci1 : ∀ k, 1 ≤ k → k ≤ m + 1 → ∀ j, 1 ≤ j → j ≤ m + 1 → c k = c j → k = j := by
    intro k hk1 hk j hj1 hj h
    rcases Nat.lt_or_ge k (m + 1) with hk' | hk' <;> rcases Nat.lt_or_ge j (m + 1) with hj' | hj'
    · exact hci k (by omega) j (by omega) h
    · rw [show j = m + 1 by omega, hloop] at h; have := hci k (by omega) 0 (by omega) h; omega
    · rw [show k = m + 1 by omega, hloop] at h; have := hci 0 (by omega) j (by omega) h; omega
    · omega
  have himg : (Ico 1 (m + 2)).image c = (Ico 0 (m + 1)).image c := by
    ext z
    simp only [mem_image, mem_Ico]
    constructor
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      rcases Nat.lt_or_ge i (m + 1) with h | h
      · exact ⟨i, ⟨by omega, h⟩, rfl⟩
      · exact ⟨0, ⟨le_rfl, by omega⟩, by rw [show i = m + 1 by omega, hloop]⟩
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      rcases Nat.eq_zero_or_pos i with h | h
      · exact ⟨m + 1, ⟨by omega, by omega⟩, by rw [hloop, h]⟩
      · exact ⟨i, ⟨by omega, by omega⟩, rfl⟩
  rw [permSub_thread_odd A r c m R C hr (fun k hk => by
      rcases Nat.lt_or_ge k (m + 1) with h | h
      · exact hc k (by omega)
      · rw [show k = m + 1 by omega, hloop]; exact hc 0 (by omega))
    hri (fun h => by have := hci 0 (by omega) 1 hm h; omega) hci hci1 hrow hcol he1 he2, himg]
  ring

/-! ### The cut identity (I6) -/

/-- A matching: no two pairs share a row or a column. -/
def IsMatching (U : Finset (ι × κ)) : Prop :=
  (∀ e ∈ U, ∀ e' ∈ U, e.1 = e'.1 → e = e') ∧ (∀ e ∈ U, ∀ e' ∈ U, e.2 = e'.2 → e = e')

instance : DecidablePred (IsMatching : Finset (ι × κ) → Prop) := fun U => by
  unfold IsMatching; infer_instance

section Cut

variable (RS RT : Finset ι) (CS CT : Finset κ)

/-- The cut edges between `S = RS ∪ CS` and `T = RT ∪ CT`. -/
def cutPairs : Finset (ι × κ) := (RS ×ˢ CT) ∪ (RT ×ˢ CS)

variable {RS RT CS CT}

/-- A perfect matching restricted to `S × S` is a perfect matching of `H[S] - V(U)`, where `U`
is its set of cut edges. -/
theorem IsPM.restrict_left (hR : Disjoint RS RT) (hC : Disjoint CS CT)
    {M : Finset (ι × κ)} (hM : IsPM (RS ∪ RT) (CS ∪ CT) M) :
    IsPM (RS \ (M.filter (· ∈ cutPairs RS RT CS CT)).image Prod.fst)
      (CS \ (M.filter (· ∈ cutPairs RS RT CS CT)).image Prod.snd)
      (M.filter (· ∈ RS ×ˢ CS)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hM
  have hM' : IsPM (RS ∪ RT) (CS ∪ CT) M := ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, fun e he e' he' h => h3 e (mem_filter.mp he).1 e' (mem_filter.mp he').1 h,
    fun e he e' he' h => h4 e (mem_filter.mp he).1 e' (mem_filter.mp he').1 h⟩
  · ext i
    simp only [mem_image, mem_filter, mem_sdiff, mem_product, cutPairs, mem_union]
    constructor
    · rintro ⟨e, ⟨heM, hi1, hi2⟩, rfl⟩
      refine ⟨hi1, ?_⟩
      rintro ⟨e', ⟨he'M, hcut⟩, he'1⟩
      have := h3 e' he'M e heM he'1
      subst this
      rcases hcut with ⟨_, h⟩ | ⟨h, _⟩
      · exact Finset.disjoint_left.mp hC hi2 h
      · exact Finset.disjoint_left.mp hR hi1 h
    · rintro ⟨hiS, hiU⟩
      obtain ⟨j, hj⟩ := hM'.exists_partner (mem_union_left _ hiS)
      have hjC : j ∈ CS ∪ CT := hM'.snd_mem hj
      rcases mem_union.mp hjC with hjS | hjT
      · exact ⟨(i, j), ⟨hj, hiS, hjS⟩, rfl⟩
      · exact absurd ⟨(i, j), ⟨hj, Or.inl ⟨hiS, hjT⟩⟩, rfl⟩ hiU
  · ext j
    simp only [mem_image, mem_filter, mem_sdiff, mem_product, cutPairs, mem_union]
    constructor
    · rintro ⟨e, ⟨heM, hi1, hi2⟩, rfl⟩
      refine ⟨hi2, ?_⟩
      rintro ⟨e', ⟨he'M, hcut⟩, he'2⟩
      have := h4 e' he'M e heM he'2
      subst this
      rcases hcut with ⟨_, h⟩ | ⟨h, _⟩
      · exact Finset.disjoint_left.mp hC hi2 h
      · exact Finset.disjoint_left.mp hR hi1 h
    · rintro ⟨hjS, hjU⟩
      have hjC : j ∈ CS ∪ CT := mem_union_left _ hjS
      rw [← h2, mem_image] at hjC
      obtain ⟨e, heM, rfl⟩ := hjC
      have hiR : e.1 ∈ RS ∪ RT := hM'.fst_mem heM
      rcases mem_union.mp hiR with hiS | hiT
      · exact ⟨e, ⟨heM, hiS, hjS⟩, rfl⟩
      · exact absurd ⟨e, ⟨heM, Or.inr ⟨hiT, hjS⟩⟩, rfl⟩ hjU

theorem cutPairs_comm : cutPairs RT RS CT CS = cutPairs RS RT CS CT := by
  unfold cutPairs; rw [union_comm]

theorem IsPM.restrict_right (hR : Disjoint RS RT) (hC : Disjoint CS CT)
    {M : Finset (ι × κ)} (hM : IsPM (RS ∪ RT) (CS ∪ CT) M) :
    IsPM (RT \ (M.filter (· ∈ cutPairs RS RT CS CT)).image Prod.fst)
      (CT \ (M.filter (· ∈ cutPairs RS RT CS CT)).image Prod.snd)
      (M.filter (· ∈ RT ×ˢ CT)) := by
  have := IsPM.restrict_left hR.symm hC.symm (RS := RT) (RT := RS) (CS := CT) (CT := CS)
    (M := M) (by rwa [union_comm RT RS, union_comm CT CS])
  rwa [cutPairs_comm] at this

theorem not_mem_SS_of_mem_cut (hR : Disjoint RS RT) (hC : Disjoint CS CT) {e : ι × κ}
    (he : e ∈ cutPairs RS RT CS CT) : e ∉ RS ×ˢ CS := by
  intro h
  rw [mem_product] at h
  rcases mem_union.mp he with h' | h' <;> rw [mem_product] at h'
  · exact Finset.disjoint_left.mp hC h.2 h'.2
  · exact Finset.disjoint_left.mp hR h.1 h'.1

theorem not_mem_TT_of_mem_cut (hR : Disjoint RS RT) (hC : Disjoint CS CT) {e : ι × κ}
    (he : e ∈ cutPairs RS RT CS CT) : e ∉ RT ×ˢ CT := by
  intro h
  rw [mem_product] at h
  rcases mem_union.mp he with h' | h' <;> rw [mem_product] at h'
  · exact Finset.disjoint_left.mp hR h'.1 h.1
  · exact Finset.disjoint_left.mp hC h'.2 h.2

omit [DecidableEq ι] [DecidableEq κ] in
theorem not_mem_TT_of_mem_SS (hR : Disjoint RS RT) {e : ι × κ} (he : e ∈ RS ×ˢ CS) :
    e ∉ RT ×ˢ CT := by
  intro h
  rw [mem_product] at h he
  exact Finset.disjoint_left.mp hR he.1 h.1

/-- Gluing: a matching `U` of cut edges together with perfect matchings of `H[S] - V(U)` and
`H[T] - V(U)` is a perfect matching of `H`. -/
theorem IsPM.glue (hR : Disjoint RS RT) (hC : Disjoint CS CT) {U MS MT : Finset (ι × κ)}
    (hU : U ⊆ cutPairs RS RT CS CT) (hUm : IsMatching U)
    (hS : IsPM (RS \ U.image Prod.fst) (CS \ U.image Prod.snd) MS)
    (hT : IsPM (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) MT) :
    IsPM (RS ∪ RT) (CS ∪ CT) (U ∪ MS ∪ MT) := by
  have hU1 : ∀ e ∈ U, e.1 ∈ RS ∪ RT := fun e he => by
    rcases mem_union.mp (hU he) with h | h <;> rw [mem_product] at h
    · exact mem_union_left _ h.1
    · exact mem_union_right _ h.1
  have hU2 : ∀ e ∈ U, e.2 ∈ CS ∪ CT := fun e he => by
    rcases mem_union.mp (hU he) with h | h <;> rw [mem_product] at h
    · exact mem_union_right _ h.2
    · exact mem_union_left _ h.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [image_union, image_union, hS.1, hT.1]
    ext x
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro ((hx | ⟨hx, _⟩) | ⟨hx, _⟩)
      · obtain ⟨e, he, rfl⟩ := mem_image.mp hx
        exact mem_union.mp (hU1 e he)
      · exact Or.inl hx
      · exact Or.inr hx
    · intro hx
      by_cases hU' : x ∈ U.image Prod.fst
      · exact Or.inl (Or.inl hU')
      · rcases hx with hx | hx
        · exact Or.inl (Or.inr ⟨hx, hU'⟩)
        · exact Or.inr ⟨hx, hU'⟩
  · rw [image_union, image_union, hS.2.1, hT.2.1]
    ext x
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro ((hx | ⟨hx, _⟩) | ⟨hx, _⟩)
      · obtain ⟨e, he, rfl⟩ := mem_image.mp hx
        exact mem_union.mp (hU2 e he)
      · exact Or.inl hx
      · exact Or.inr hx
    · intro hx
      by_cases hU' : x ∈ U.image Prod.snd
      · exact Or.inl (Or.inl hU')
      · rcases hx with hx | hx
        · exact Or.inl (Or.inr ⟨hx, hU'⟩)
        · exact Or.inr ⟨hx, hU'⟩
  · intro e he e' he' h
    have hSf : ∀ f ∈ MS, f.1 ∈ RS ∧ f.1 ∉ U.image Prod.fst := fun f hf => mem_sdiff.mp (hS.fst_mem hf)
    have hTf : ∀ f ∈ MT, f.1 ∈ RT ∧ f.1 ∉ U.image Prod.fst := fun f hf => mem_sdiff.mp (hT.fst_mem hf)
    simp only [mem_union] at he he'
    rcases he with (he | he) | he <;> rcases he' with (he' | he') | he'
    · exact hUm.1 e he e' he' h
    · exact absurd (h ▸ mem_image_of_mem Prod.fst he) (hSf e' he').2
    · exact absurd (h ▸ mem_image_of_mem Prod.fst he) (hTf e' he').2
    · exact absurd (h.symm ▸ mem_image_of_mem Prod.fst he') (hSf e he).2
    · exact hS.2.2.1 e he e' he' h
    · exact absurd (h ▸ (hSf e he).1) (Finset.disjoint_left.mp hR · (hTf e' he').1)
    · exact absurd (h.symm ▸ mem_image_of_mem Prod.fst he') (hTf e he).2
    · exact absurd (h.symm ▸ (hSf e' he').1) (Finset.disjoint_left.mp hR · (hTf e he).1)
    · exact hT.2.2.1 e he e' he' h
  · intro e he e' he' h
    have hSf : ∀ f ∈ MS, f.2 ∈ CS ∧ f.2 ∉ U.image Prod.snd := fun f hf => mem_sdiff.mp (hS.snd_mem hf)
    have hTf : ∀ f ∈ MT, f.2 ∈ CT ∧ f.2 ∉ U.image Prod.snd := fun f hf => mem_sdiff.mp (hT.snd_mem hf)
    simp only [mem_union] at he he'
    rcases he with (he | he) | he <;> rcases he' with (he' | he') | he'
    · exact hUm.2 e he e' he' h
    · exact absurd (h ▸ mem_image_of_mem Prod.snd he) (hSf e' he').2
    · exact absurd (h ▸ mem_image_of_mem Prod.snd he) (hTf e' he').2
    · exact absurd (h.symm ▸ mem_image_of_mem Prod.snd he') (hSf e he).2
    · exact hS.2.2.2 e he e' he' h
    · exact absurd (h ▸ (hSf e he).1) (Finset.disjoint_left.mp hC · (hTf e' he').1)
    · exact absurd (h.symm ▸ mem_image_of_mem Prod.snd he') (hTf e he).2
    · exact absurd (h.symm ▸ (hSf e' he').1) (Finset.disjoint_left.mp hC · (hTf e he).1)
    · exact hT.2.2.2 e he e' he' h

/-- **Identity (I6), the cut identity.** Split the rows into `RS ∪ RT` and the columns into
`CS ∪ CT` (disjoint unions); the cut edges join `RS` to `CT` and `RT` to `CS`. Then
`pm(H) = Σ_U w(U) · pm(H[S] - V(U)) · pm(H[T] - V(U))`, the sum over all matchings `U` of cut
pairs, where `w(U) = ∏_{e ∈ U} A e` (for a 0-1 matrix only matchings of cut *edges* contribute). -/
theorem permSub_cut (A : ι → κ → S) (hR : Disjoint RS RT) (hC : Disjoint CS CT) :
    permSub A (RS ∪ RT) (CS ∪ CT) =
      ∑ U ∈ (cutPairs RS RT CS CT).powerset.filter IsMatching,
        (∏ e ∈ U, A e.1 e.2) * (permSub A (RS \ U.image Prod.fst) (CS \ U.image Prod.snd) *
          permSub A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd)) := by
  unfold permSub
  set F := cutPairs RS RT CS CT with hF
  rw [← sum_fiberwise_of_maps_to (g := fun M => M.filter (· ∈ F))
    (t := F.powerset.filter IsMatching)]
  swap
  · intro M hM
    rw [mem_pms] at hM
    rw [mem_filter, mem_powerset]
    refine ⟨fun e he => (mem_filter.mp he).2, ?_, ?_⟩
    · exact fun e he e' he' h => hM.2.2.1 e (mem_filter.mp he).1 e' (mem_filter.mp he').1 h
    · exact fun e he e' he' h => hM.2.2.2 e (mem_filter.mp he).1 e' (mem_filter.mp he').1 h
  refine sum_congr rfl fun U hU => ?_
  rw [mem_filter, mem_powerset] at hU
  rw [sum_mul_sum, ← sum_product', mul_sum]
  refine sum_nbij' (fun M => (M.filter (· ∈ RS ×ˢ CS), M.filter (· ∈ RT ×ˢ CT)))
    (fun p => U ∪ p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro M hM
    rw [mem_filter, mem_pms] at hM
    obtain ⟨hM, hMU⟩ := hM
    rw [mem_product, mem_pms, mem_pms]
    have h1 := hM.restrict_left hR hC
    have h2 := hM.restrict_right hR hC
    rw [← hF, hMU] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨MS, MT⟩ hp
    rw [mem_product, mem_pms, mem_pms] at hp
    rw [mem_filter, mem_pms]
    refine ⟨IsPM.glue hR hC hU.1 hU.2 hp.1 hp.2, ?_⟩
    ext e
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨(he | he) | he, hcut⟩
      · exact he
      · have := hp.1.subset he
        exact absurd (mem_product.mpr ⟨(mem_sdiff.mp (mem_product.mp this).1).1,
          (mem_sdiff.mp (mem_product.mp this).2).1⟩) (not_mem_SS_of_mem_cut hR hC hcut)
      · have := hp.2.subset he
        exact absurd (mem_product.mpr ⟨(mem_sdiff.mp (mem_product.mp this).1).1,
          (mem_sdiff.mp (mem_product.mp this).2).1⟩) (not_mem_TT_of_mem_cut hR hC hcut)
    · intro he
      exact ⟨Or.inl (Or.inl he), hU.1 he⟩
  · intro M hM
    rw [mem_filter, mem_pms] at hM
    obtain ⟨hM, hMU⟩ := hM
    rw [← hMU]
    ext e
    simp only [mem_union, mem_filter]
    constructor
    · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
    · intro he
      have hRC := mem_product.mp (hM.subset he)
      rcases mem_union.mp hRC.1 with hr | hr <;> rcases mem_union.mp hRC.2 with hc | hc
      · exact Or.inl (Or.inr ⟨he, mem_product.mpr ⟨hr, hc⟩⟩)
      · exact Or.inl (Or.inl ⟨he, mem_union_left _ (mem_product.mpr ⟨hr, hc⟩)⟩)
      · exact Or.inl (Or.inl ⟨he, mem_union_right _ (mem_product.mpr ⟨hr, hc⟩)⟩)
      · exact Or.inr ⟨he, mem_product.mpr ⟨hr, hc⟩⟩
  · rintro ⟨MS, MT⟩ hp
    rw [mem_product, mem_pms, mem_pms] at hp
    have hSS : ∀ e ∈ MS, e ∈ RS ×ˢ CS := fun e he => by
      have := mem_product.mp (hp.1.subset he)
      exact mem_product.mpr ⟨(mem_sdiff.mp this.1).1, (mem_sdiff.mp this.2).1⟩
    have hTT : ∀ e ∈ MT, e ∈ RT ×ˢ CT := fun e he => by
      have := mem_product.mp (hp.2.subset he)
      exact mem_product.mpr ⟨(mem_sdiff.mp this.1).1, (mem_sdiff.mp this.2).1⟩
    simp only [Prod.mk.injEq]
    constructor
    · ext e
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨(he | he) | he, hs⟩
        · exact absurd hs (not_mem_SS_of_mem_cut hR hC (hU.1 he))
        · exact he
        · exact absurd hs (fun h => not_mem_TT_of_mem_SS hR h (hTT e he))
      · intro he
        exact ⟨Or.inl (Or.inr he), hSS e he⟩
    · ext e
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨(he | he) | he, ht⟩
        · exact absurd ht (not_mem_TT_of_mem_cut hR hC (hU.1 he))
        · exact absurd ht (not_mem_TT_of_mem_SS hR (hSS e he))
        · exact he
      · intro he
        exact ⟨Or.inr he, hTT e he⟩
  · intro M hM
    rw [mem_filter, mem_pms] at hM
    obtain ⟨hM, hMU⟩ := hM
    have hdec : M = (M.filter (· ∈ F) ∪ M.filter (· ∈ RS ×ˢ CS)) ∪ M.filter (· ∈ RT ×ˢ CT) := by
      ext e
      simp only [mem_union, mem_filter]
      constructor
      · intro he
        have hRC := mem_product.mp (hM.subset he)
        rcases mem_union.mp hRC.1 with hr | hr <;> rcases mem_union.mp hRC.2 with hc | hc
        · exact Or.inl (Or.inr ⟨he, mem_product.mpr ⟨hr, hc⟩⟩)
        · exact Or.inl (Or.inl ⟨he, mem_union_left _ (mem_product.mpr ⟨hr, hc⟩)⟩)
        · exact Or.inl (Or.inl ⟨he, mem_union_right _ (mem_product.mpr ⟨hr, hc⟩)⟩)
        · exact Or.inr ⟨he, mem_product.mpr ⟨hr, hc⟩⟩
      · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
    have hd1 : Disjoint (M.filter (· ∈ F)) (M.filter (· ∈ RS ×ˢ CS)) :=
      disjoint_filter.mpr fun e _ h1 h2 => not_mem_SS_of_mem_cut hR hC h1 h2
    have hd2 : Disjoint (M.filter (· ∈ F) ∪ M.filter (· ∈ RS ×ˢ CS)) (M.filter (· ∈ RT ×ˢ CT)) := by
      rw [disjoint_union_left]
      exact ⟨disjoint_filter.mpr fun e _ h1 h2 => not_mem_TT_of_mem_cut hR hC h1 h2,
        disjoint_filter.mpr fun e _ h1 h2 => not_mem_TT_of_mem_SS hR h1 h2⟩
    conv_lhs => rw [hdec]
    rw [prod_union hd2, prod_union hd1, hMU, mul_assoc]

end Cut

/-! ### Parallel threads (I5) -/

/-- The hypotheses of `permSub_thread_even` for the thread `c 0 - r 0 - c 1 - ⋯ - c m - r m` in
the graph on `(R, C)`. -/
structure EvenThreadIn (A : ι → κ → S) (R : Finset ι) (C : Finset κ) (r : ℕ → ι) (c : ℕ → κ)
    (m : ℕ) : Prop where
  one_le : 1 ≤ m
  mem_r : ∀ k ≤ m, r k ∈ R
  mem_c : ∀ k ≤ m, c k ∈ C
  inj_r : ∀ k ≤ m, ∀ j ≤ m, r k = r j → k = j
  inj_c : ∀ k ≤ m, ∀ j ≤ m, c k = c j → k = j
  row : ∀ k < m, ∀ c' ∈ C, A (r k) c' ≠ 0 → c' = c k ∨ c' = c (k + 1)
  col : ∀ k, 1 ≤ k → k ≤ m → ∀ r' ∈ R, A r' (c k) ≠ 0 → r' = r (k - 1) ∨ r' = r k
  e1 : ∀ k ≤ m, A (r k) (c k) = 1
  e2 : ∀ k < m, A (r k) (c (k + 1)) = 1

omit [DecidableEq ι] [DecidableEq κ] in
/-- A thread stays a thread in a smaller graph containing it. -/
theorem EvenThreadIn.mono {A : ι → κ → S} {R R' : Finset ι} {C C' : Finset κ} {r : ℕ → ι}
    {c : ℕ → κ} {m : ℕ} (h : EvenThreadIn A R C r c m) (hR : R' ⊆ R) (hC : C' ⊆ C)
    (hr : ∀ k ≤ m, r k ∈ R') (hc : ∀ k ≤ m, c k ∈ C') : EvenThreadIn A R' C' r c m :=
  ⟨h.one_le, hr, hc, h.inj_r, h.inj_c, fun k hk c' hc' => h.row k hk c' (hC hc'),
    fun k h1 h2 r' hr' => h.col k h1 h2 r' (hR hr'), h.e1, h.e2⟩

theorem EvenThreadIn.permSub_eq {A : ι → κ → S} {R : Finset ι} {C : Finset κ} {r : ℕ → ι}
    {c : ℕ → κ} {m : ℕ} (h : EvenThreadIn A R C r c m) :
    permSub A R C = permSub A (R \ (Ico 0 m).image r) (C \ (Ico 1 (m + 1)).image c) +
      permSub A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 0 (m + 1)).image c) :=
  permSub_thread_even A r c m h.one_le R C h.mem_r h.mem_c h.inj_r h.inj_c h.row h.col h.e1 h.e2

/-- If the end `c 0` of a thread has been deleted, its interior is forced. -/
theorem EvenThreadIn.permSub_forced {A : ι → κ → S} {R : Finset ι} {C : Finset κ} {r : ℕ → ι}
    {c : ℕ → κ} {m : ℕ} (h : EvenThreadIn A R C r c m) {R' : Finset ι} {C' : Finset κ}
    (hC : C' ⊆ C) (hr : ∀ k < m, r k ∈ R') (hc : ∀ k, 1 ≤ k → k ≤ m → c k ∈ C')
    (h0 : c 0 ∉ C') :
    permSub A R' C' = permSub A (R' \ (range m).image r) (C' \ (Ico 1 (m + 1)).image c) := by
  rw [permSub_rowChain A r (fun k => c (k + 1)) m R' C' hr (fun k hk => hc (k + 1) (by omega)
      (by omega)) (fun k hk j hj e => h.inj_r k (by omega) j (by omega) e)
      (fun k hk j hj e => by have := h.inj_c (k + 1) (by omega) (j + 1) (by omega) e; omega)
      (fun k hk c' hc' hA => by
        rcases h.row k hk c' (hC hc') hA with e | e
        · rcases Nat.eq_zero_or_pos k with hk0 | hk0
          · subst hk0; exact absurd (e ▸ hc') h0
          · exact Or.inr ⟨k - 1, by omega, by rw [e]; congr 1; omega⟩
        · exact Or.inl e),
    prod_eq_one fun k hk => h.e2 k (mem_range.mp hk), one_mul]
  congr 2
  ext z
  simp only [mem_image, mem_range, mem_Ico]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k + 1, ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; exact ⟨k - 1, by omega, by congr 1; omega⟩

/-- Interior rows of the threads `0, …, k-1`. -/
def threadRows (r : ℕ → ℕ → ι) (m : ℕ → ℕ) (k : ℕ) : Finset ι :=
  (range k).biUnion fun i => (range (m i)).image (r i)

/-- Interior columns of the threads `0, …, k-1`. -/
def threadCols (c : ℕ → ℕ → κ) (m : ℕ → ℕ) (k : ℕ) : Finset κ :=
  (range k).biUnion fun i => (Ico 1 (m i + 1)).image (c i)

/-- **Identity (I5), parallel threads with even interiors.** `k` threads
`p₀ = c i 0 - r i 0 - c i 1 - ⋯ - c i (m i) - r i (m i) = q` (`i < k`) with pairwise disjoint
interiors join the column `p₀` and the row `q`. Then
`pm(H) = pm(H - I) + k · pm(H - I - p₀ - q)`, `I` the union of the interiors. -/
theorem permSub_parallel_even (A : ι → κ → S) (r : ℕ → ℕ → ι) (c : ℕ → ℕ → κ) (m : ℕ → ℕ)
    (p₀ : κ) (q : ι) (R : Finset ι) (C : Finset κ) :
    ∀ k : ℕ, (∀ i < k, EvenThreadIn A R C (r i) (c i) (m i)) → (∀ i < k, c i 0 = p₀) →
      (∀ i < k, r i (m i) = q) →
      (∀ i < k, ∀ j < k, i ≠ j → ∀ a < m i, ∀ b < m j, r i a ≠ r j b) →
      (∀ i < k, ∀ j < k, i ≠ j → ∀ a, 1 ≤ a → a ≤ m i → ∀ b, 1 ≤ b → b ≤ m j → c i a ≠ c j b) →
      permSub A R C = permSub A (R \ threadRows r m k) (C \ threadCols c m k) +
        k * permSub A ((R \ threadRows r m k).erase q) ((C \ threadCols c m k).erase p₀)
  | 0, _, _, _, _, _ => by simp [threadRows, threadCols]
  | k + 1, hT, hp, hq, hdr, hdc => by
    have IH := permSub_parallel_even A r c m p₀ q R C k (fun i hi => hT i (by omega))
      (fun i hi => hp i (by omega)) (fun i hi => hq i (by omega))
      (fun i hi j hj => hdr i (by omega) j (by omega))
      (fun i hi j hj => hdc i (by omega) j (by omega))
    have t := hT k (by omega)
    -- the vertices of thread `k` avoid the interiors of the threads `< k`
    have hrk : ∀ a ≤ m k, r k a ∉ threadRows r m k := by
      intro a ha hmem
      simp only [threadRows, mem_biUnion, mem_range, mem_image] at hmem
      obtain ⟨i, hi, b, hb, hrb⟩ := hmem
      rcases Nat.lt_or_ge a (m k) with h | h
      · exact hdr i (by omega) k (by omega) (by omega) b hb a h hrb
      · have hqa : r k a = q := by rw [show a = m k by omega]; exact hq k (by omega)
        rw [hqa, ← hq i (by omega)] at hrb
        have := (hT i (by omega)).inj_r b (by omega) (m i) le_rfl hrb
        omega
    have hck : ∀ a ≤ m k, c k a ∉ threadCols c m k := by
      intro a ha hmem
      simp only [threadCols, mem_biUnion, mem_range, mem_image, mem_Ico] at hmem
      obtain ⟨i, hi, b, ⟨hb1, hb2⟩, hcb⟩ := hmem
      rcases Nat.eq_zero_or_pos a with h | h
      · rw [h, hp k (by omega), ← hp i (by omega)] at hcb
        have := (hT i (by omega)).inj_c b (by omega) 0 (by omega) hcb
        omega
      · exact hdc i (by omega) k (by omega) (by omega) b hb1 (by omega) a h ha hcb
    have hRk : threadRows r m (k + 1) = threadRows r m k ∪ (range (m k)).image (r k) := by
      simp only [threadRows, range_succ, biUnion_insert]; rw [union_comm]
    have hCk : threadCols c m (k + 1) = threadCols c m k ∪ (Ico 1 (m k + 1)).image (c k) := by
      simp only [threadCols, range_succ, biUnion_insert]; rw [union_comm]
    -- the thread identity for thread `k` in `H - I_k`
    have t' : EvenThreadIn A (R \ threadRows r m k) (C \ threadCols c m k) (r k) (c k) (m k) :=
      t.mono sdiff_subset sdiff_subset
        (fun a ha => mem_sdiff.mpr ⟨t.mem_r a ha, hrk a ha⟩)
        (fun a ha => mem_sdiff.mpr ⟨t.mem_c a ha, hck a ha⟩)
    have E1 := t'.permSub_eq
    -- forcing of thread `k` in `H - I_k - p₀ - q`
    have hq_notin : ∀ a < m k, r k a ≠ q := fun a ha e => by
      rw [← hq k (by omega)] at e; have := t.inj_r a (by omega) (m k) le_rfl e; omega
    have hp_notin : ∀ a, 1 ≤ a → a ≤ m k → c k a ≠ p₀ := fun a h1 h2 e => by
      rw [← hp k (by omega)] at e; have := t.inj_c a h2 0 (by omega) e; omega
    have E2 := t.permSub_forced (R' := (R \ threadRows r m k).erase q)
      (C' := (C \ threadCols c m k).erase p₀)
      ((erase_subset _ _).trans sdiff_subset)
      (fun a ha => mem_erase.mpr ⟨hq_notin a ha, mem_sdiff.mpr ⟨t.mem_r a (by omega),
        hrk a (by omega)⟩⟩)
      (fun a h1 h2 => mem_erase.mpr ⟨hp_notin a h1 h2, mem_sdiff.mpr ⟨t.mem_c a h2,
        hck a h2⟩⟩)
      (by rw [hp k (by omega)]; exact not_mem_erase _ _)
    -- set bookkeeping
    have S1 : (R \ threadRows r m k) \ (Ico 0 (m k)).image (r k) = R \ threadRows r m (k + 1) := by
      rw [hRk]; ext z; simp [and_assoc]
    have S2 : (C \ threadCols c m k) \ (Ico 1 (m k + 1)).image (c k) =
        C \ threadCols c m (k + 1) := by
      rw [hCk]; ext z; simp [and_assoc]
    have S3 : (R \ threadRows r m k) \ (Ico 0 (m k + 1)).image (r k) =
        (R \ threadRows r m (k + 1)).erase q := by
      rw [hRk]
      ext z
      simp only [mem_sdiff, mem_erase, mem_union, mem_image, mem_Ico, mem_range]
      constructor
      · rintro ⟨⟨hzR, hzI⟩, hz⟩
        refine ⟨fun e => hz ⟨m k, ⟨by omega, by omega⟩, by rw [e]; exact hq k (by omega)⟩,
          hzR, ?_⟩
        rintro (h | ⟨a, ha, rfl⟩)
        · exact hzI h
        · exact hz ⟨a, ⟨by omega, by omega⟩, rfl⟩
      · rintro ⟨hzq, hzR, hzI⟩
        refine ⟨⟨hzR, fun h => hzI (Or.inl h)⟩, ?_⟩
        rintro ⟨a, ⟨_, ha⟩, rfl⟩
        rcases Nat.lt_or_ge a (m k) with h | h
        · exact hzI (Or.inr ⟨a, h, rfl⟩)
        · exact hzq (by rw [show a = m k by omega]; exact hq k (by omega))
    have S4 : (C \ threadCols c m k) \ (Ico 0 (m k + 1)).image (c k) =
        (C \ threadCols c m (k + 1)).erase p₀ := by
      rw [hCk]
      ext z
      simp only [mem_sdiff, mem_erase, mem_union, mem_image, mem_Ico]
      constructor
      · rintro ⟨⟨hzC, hzI⟩, hz⟩
        refine ⟨fun e => hz ⟨0, ⟨le_rfl, by omega⟩, by rw [e]; exact hp k (by omega)⟩, hzC, ?_⟩
        rintro (h | ⟨a, ⟨ha1, ha2⟩, rfl⟩)
        · exact hzI h
        · exact hz ⟨a, ⟨by omega, ha2⟩, rfl⟩
      · rintro ⟨hzp, hzC, hzI⟩
        refine ⟨⟨hzC, fun h => hzI (Or.inl h)⟩, ?_⟩
        rintro ⟨a, ⟨_, ha⟩, rfl⟩
        rcases Nat.eq_zero_or_pos a with h | h
        · exact hzp (by rw [h]; exact hp k (by omega))
        · exact hzI (Or.inr ⟨a, ⟨h, ha⟩, rfl⟩)
    have S5 : ((R \ threadRows r m k).erase q) \ (range (m k)).image (r k) =
        (R \ threadRows r m (k + 1)).erase q := by
      rw [hRk]; ext z; simp [and_assoc, and_comm, and_left_comm]
    have S6 : ((C \ threadCols c m k).erase p₀) \ (Ico 1 (m k + 1)).image (c k) =
        (C \ threadCols c m (k + 1)).erase p₀ := by
      rw [hCk]; ext z; simp [and_assoc, and_comm, and_left_comm]
    rw [IH, E1, E2, S1, S2, S3, S4, S5, S6]
    push_cast
    ring

/-- The hypotheses of `permSub_thread_odd` for the thread
`c 0 - r 0 - c 1 - ⋯ - c m - r m - c (m+1)` with distinct ends, in the graph on `(R, C)`. -/
structure OddThreadIn (A : ι → κ → S) (R : Finset ι) (C : Finset κ) (r : ℕ → ι) (c : ℕ → κ)
    (m : ℕ) : Prop where
  mem_r : ∀ k ≤ m, r k ∈ R
  mem_c : ∀ k ≤ m + 1, c k ∈ C
  inj_r : ∀ k ≤ m, ∀ j ≤ m, r k = r j → k = j
  inj_c : ∀ k ≤ m + 1, ∀ j ≤ m + 1, c k = c j → k = j
  row : ∀ k ≤ m, ∀ c' ∈ C, A (r k) c' ≠ 0 → c' = c k ∨ c' = c (k + 1)
  col : ∀ k, 1 ≤ k → k ≤ m → ∀ r' ∈ R, A r' (c k) ≠ 0 → r' = r (k - 1) ∨ r' = r k
  e1 : ∀ k ≤ m, A (r k) (c k) = 1
  e2 : ∀ k ≤ m, A (r k) (c (k + 1)) = 1

theorem OddThreadIn.permSub_eq {A : ι → κ → S} {R : Finset ι} {C : Finset κ} {r : ℕ → ι}
    {c : ℕ → κ} {m : ℕ} (h : OddThreadIn A R C r c m) :
    permSub A R C = permSub A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 0 (m + 1)).image c) +
      permSub A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 1 (m + 2)).image c) :=
  permSub_thread_odd A r c m R C h.mem_r h.mem_c h.inj_r
    (fun e => by have := h.inj_c 0 (by omega) 1 (by omega) e; omega)
    (fun k hk j hj e => h.inj_c k (by omega) j (by omega) e)
    (fun k _ hk j _ hj e => h.inj_c k hk j hj e) h.row h.col h.e1 h.e2

/-- **Identity (I5), two parallel threads with odd interiors** between the columns
`p₀ = c 0 = c' 0` and `q = c (m+1) = c' (m'+1)`, with disjoint interiors:
`pm(H) = 2 · pm(H - I - p₀ - q)` (both threads, ends included, deleted). -/
theorem permSub_parallel_odd (A : ι → κ → S) (r r' : ℕ → ι) (c c' : ℕ → κ) (m m' : ℕ)
    (R : Finset ι) (C : Finset κ) (h : OddThreadIn A R C r c m) (h' : OddThreadIn A R C r' c' m')
    (hp : c' 0 = c 0) (hq : c' (m' + 1) = c (m + 1))
    (hdr : ∀ a ≤ m, ∀ b ≤ m', r a ≠ r' b)
    (hdc : ∀ a, 1 ≤ a → a ≤ m → ∀ b, 1 ≤ b → b ≤ m' → c a ≠ c' b) :
    permSub A R C = 2 * permSub A ((R \ (Ico 0 (m + 1)).image r) \ (Ico 0 (m' + 1)).image r')
      ((C \ (Ico 0 (m + 2)).image c) \ (Ico 0 (m' + 2)).image c') := by
  rw [h.permSub_eq]
  -- where the vertices of the second thread lie relative to the first
  have hr'R : ∀ b ≤ m', r' b ∈ R \ (Ico 0 (m + 1)).image r := fun b hb =>
    mem_sdiff.mpr ⟨h'.mem_r b hb, by
      simp only [mem_image, mem_Ico, not_exists, not_and]
      exact fun a ha e => hdr a (by omega) b hb e⟩
  have hc'mid : ∀ b, 1 ≤ b → b ≤ m' → ∀ a ≤ m + 1, c a ≠ c' b := by
    intro b hb1 hb2 a ha e
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0, ← hp] at e; have := h'.inj_c 0 (by omega) b (by omega) e; omega
    · rcases Nat.lt_or_ge a (m + 1) with h1 | h1
      · exact hdc a h0 (by omega) b hb1 hb2 e
      · rw [show a = m + 1 by omega, ← hq] at e
        have := h'.inj_c (m' + 1) le_rfl b (by omega) e; omega
  -- first branch `H - P - p₀`: the second thread is forced from the `p₀` side
  have B1 : permSub A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 0 (m + 1)).image c) =
      permSub A ((R \ (Ico 0 (m + 1)).image r) \ (Ico 0 (m' + 1)).image r')
        ((C \ (Ico 0 (m + 2)).image c) \ (Ico 0 (m' + 2)).image c') := by
    rw [permSub_rowChain A r' (fun b => c' (b + 1)) (m' + 1) _ _
      (fun b hb => hr'R b (by omega))
      (fun b hb => mem_sdiff.mpr ⟨h'.mem_c (b + 1) (by omega), by
        simp only [mem_image, mem_Ico, not_exists, not_and]
        intro a ha e
        rcases Nat.lt_or_ge (b + 1) (m' + 1) with h1 | h1
        · exact hc'mid (b + 1) (by omega) (by omega) a (by omega) e
        · rw [show b + 1 = m' + 1 by omega, hq] at e
          have := h.inj_c a (by omega) (m + 1) le_rfl e; omega⟩)
      (fun a ha b hb e => h'.inj_r a (by omega) b (by omega) e)
      (fun a ha b hb e => by have := h'.inj_c (a + 1) (by omega) (b + 1) (by omega) e; omega)
      (fun b hb x hx hA => by
        rcases h'.row b (by omega) x (mem_sdiff.mp hx).1 hA with e | e
        · rcases Nat.eq_zero_or_pos b with h0 | h0
          · exfalso; apply (mem_sdiff.mp hx).2
            rw [e, h0, hp]; exact mem_image_of_mem _ (by simp)
          · exact Or.inr ⟨b - 1, by omega, by rw [e]; congr 1; omega⟩
        · exact Or.inl e),
      prod_eq_one fun b hb => h'.e2 b (by simp at hb; omega), one_mul]
    congr 1
    · rw [range_eq_Ico]
    · ext z
      simp only [mem_sdiff, mem_image, mem_range, mem_Ico]
      constructor
      · rintro ⟨⟨hzC, hz1⟩, hz2⟩
        refine ⟨⟨hzC, fun ⟨a, ha, e⟩ => ?_⟩, fun ⟨b, hb, e⟩ => ?_⟩
        · rcases Nat.lt_or_ge a (m + 1) with h1 | h1
          · exact hz1 ⟨a, ⟨by omega, h1⟩, e⟩
          · exact hz2 ⟨m', by omega, by rw [← e, show a = m + 1 by omega, ← hq]⟩
        · rcases Nat.eq_zero_or_pos b with h0 | h0
          · exact hz1 ⟨0, ⟨le_rfl, by omega⟩, by rw [← e, h0, hp]⟩
          · exact hz2 ⟨b - 1, by omega, by rw [← e]; congr 1; omega⟩
      · rintro ⟨⟨hzC, hz1⟩, hz2⟩
        exact ⟨⟨hzC, fun ⟨a, ha, e⟩ => hz1 ⟨a, ⟨by omega, by omega⟩, e⟩⟩,
          fun ⟨b, hb, e⟩ => hz2 ⟨b + 1, ⟨by omega, by omega⟩, e⟩⟩
  -- second branch `H - P - q`: the second thread is forced from the `q` side
  have B2 : permSub A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 1 (m + 2)).image c) =
      permSub A ((R \ (Ico 0 (m + 1)).image r) \ (Ico 0 (m' + 1)).image r')
        ((C \ (Ico 0 (m + 2)).image c) \ (Ico 0 (m' + 2)).image c') := by
    rw [permSub_rowChain A (fun b => r' (m' - b)) (fun b => c' (m' - b)) (m' + 1) _ _
      (fun b hb => hr'R (m' - b) (by omega))
      (fun b hb => mem_sdiff.mpr ⟨h'.mem_c (m' - b) (by omega), by
        simp only [mem_image, mem_Ico, not_exists, not_and]
        intro a ha e
        rcases Nat.eq_zero_or_pos (m' - b) with h0 | h0
        · rw [h0, hp] at e; have := h.inj_c a (by omega) 0 (by omega) e; omega
        · exact hc'mid (m' - b) h0 (by omega) a (by omega) e⟩)
      (fun a ha b hb e => by have := h'.inj_r _ (by omega) _ (by omega) e; omega)
      (fun a ha b hb e => by have := h'.inj_c _ (by omega) _ (by omega) e; omega)
      (fun b hb x hx hA => by
        rcases h'.row (m' - b) (by omega) x (mem_sdiff.mp hx).1 hA with e | e
        · exact Or.inl e
        · rcases Nat.eq_zero_or_pos b with h0 | h0
          · exfalso; apply (mem_sdiff.mp hx).2
            rw [e, h0, Nat.sub_zero, hq]; exact mem_image_of_mem _ (by simp)
          · exact Or.inr ⟨b - 1, by omega, by rw [e]; congr 1; omega⟩),
      prod_eq_one fun b hb => h'.e1 (m' - b) (by omega), one_mul]
    congr 1
    · congr 1
      ext z
      simp only [mem_image, mem_range, mem_Ico]
      constructor
      · rintro ⟨b, hb, rfl⟩; exact ⟨m' - b, ⟨by omega, by omega⟩, rfl⟩
      · rintro ⟨b, ⟨_, hb⟩, rfl⟩; exact ⟨m' - b, by omega, by congr 1; omega⟩
    · ext z
      simp only [mem_sdiff, mem_image, mem_range, mem_Ico]
      constructor
      · rintro ⟨⟨hzC, hz1⟩, hz2⟩
        refine ⟨⟨hzC, fun ⟨a, ha, e⟩ => ?_⟩, fun ⟨b, hb, e⟩ => ?_⟩
        · rcases Nat.eq_zero_or_pos a with h0 | h0
          · exact hz2 ⟨m', by omega, by rw [← e, h0, Nat.sub_self, hp]⟩
          · exact hz1 ⟨a, ⟨h0, by omega⟩, e⟩
        · rcases Nat.lt_or_ge b (m' + 1) with h1 | h1
          · exact hz2 ⟨m' - b, by omega, by rw [← e]; congr 1; omega⟩
          · exact hz1 ⟨m + 1, ⟨by omega, by omega⟩, by rw [← e, show b = m' + 1 by omega, hq]⟩
      · rintro ⟨⟨hzC, hz1⟩, hz2⟩
        exact ⟨⟨hzC, fun ⟨a, ha, e⟩ => hz1 ⟨a, ⟨by omega, by omega⟩, e⟩⟩,
          fun ⟨b, hb, e⟩ => hz2 ⟨m' - b, ⟨by omega, by omega⟩, e⟩⟩
  rw [B1, B2]
  ring

end ABW
