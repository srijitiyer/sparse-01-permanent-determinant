import ABWClosure11
import ABWClosure5

open Matrix Finset

namespace ABW

namespace PairJoin

variable {n1 n2 : ℕ}

/-! ### The join of two members -/

section Frame

variable (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ)
  (P : Finset (Fin n1 × Fin n2)) (Q : Finset (Fin n2 × Fin n1))

/-- The join of `G1` (the side `Z`) and `G2` (the side `R`) by the cut edges `P` (rows of `G1`
to columns of `G2`) and `Q` (rows of `G2` to columns of `G1`), indexed by `Fin n1 ⊕ Fin n2`. -/
def joinFun : Fin n1 ⊕ Fin n2 → Fin n1 ⊕ Fin n2 → ℕ
  | .inl a, .inl b => G1 a b
  | .inl a, .inr c => if (a, c) ∈ P then 1 else 0
  | .inr r, .inl b => if (r, b) ∈ Q then 1 else 0
  | .inr r, .inr c => G2 r c

/-- The join as a square matrix of order `n1 + n2`: `castAdd` indexes `Z`, `natAdd` indexes `R`. -/
def joinMat : Matrix (Fin (n1 + n2)) (Fin (n1 + n2)) ℕ :=
  fun i j => joinFun G1 G2 P Q (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

@[simp] theorem joinMat_cc (a b : Fin n1) :
    joinMat G1 G2 P Q (Fin.castAdd n2 a) (Fin.castAdd n2 b) = G1 a b := by
  simp [joinMat, joinFun]

@[simp] theorem joinMat_cn (a : Fin n1) (c : Fin n2) :
    joinMat G1 G2 P Q (Fin.castAdd n2 a) (Fin.natAdd n1 c) = if (a, c) ∈ P then 1 else 0 := by
  simp [joinMat, joinFun]

@[simp] theorem joinMat_nc (r : Fin n2) (b : Fin n1) :
    joinMat G1 G2 P Q (Fin.natAdd n1 r) (Fin.castAdd n2 b) = if (r, b) ∈ Q then 1 else 0 := by
  simp [joinMat, joinFun]

@[simp] theorem joinMat_nn (r c : Fin n2) :
    joinMat G1 G2 P Q (Fin.natAdd n1 r) (Fin.natAdd n1 c) = G2 r c := by
  simp [joinMat, joinFun]

end Frame

/-! ### The permanent of a join with at most three cut edges -/

/-- The permanent of `G` with row `i` and column `j` deleted. -/
def minor {n : ℕ} (G : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) : ℕ :=
  permSub G (univ.erase i) (univ.erase j)

theorem permanent_eq_permSub {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) :
    M.permanent = permSub M univ univ := by
  have h := permSub_map_eq_permanent M n (Function.Embedding.refl _) (Function.Embedding.refl _)
  rw [map_refl] at h
  rw [h]; rfl

section Perm

variable (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ)
  (P : Finset (Fin n1 × Fin n2)) (Q : Finset (Fin n2 × Fin n1))

theorem joinMat_permanent_eq :
    (joinMat G1 G2 P Q).permanent = permSub (joinFun G1 G2 P Q) univ univ := by
  rw [permanent_eq_permSub]
  have h := Cut.permSub_map (joinFun G1 G2 P Q) finSumFinEquiv.symm.toEmbedding
    finSumFinEquiv.symm.toEmbedding univ univ
  rw [map_univ_equiv] at h
  rw [h]; rfl

/-- The rows (or columns) of `Z`. -/
abbrev SS : Finset (Fin n1 ⊕ Fin n2) := univ.map Function.Embedding.inl
/-- The rows (or columns) of `R`. -/
abbrev TT : Finset (Fin n1 ⊕ Fin n2) := univ.map Function.Embedding.inr

theorem univ_eq_SS_union_TT : (univ : Finset (Fin n1 ⊕ Fin n2)) = SS ∪ TT := by
  ext x; cases x <;> simp

theorem disjoint_SS_TT : Disjoint (SS : Finset (Fin n1 ⊕ Fin n2)) TT := by
  rw [disjoint_left]; intro x hx hx'
  simp only [mem_map, mem_univ, true_and, Function.Embedding.inl_apply,
    Function.Embedding.inr_apply] at hx hx'
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, hb⟩ := hx'; cases hb

/-- The matching `{(z₁, c₁), (r₂, z₂)}` of one cut edge in each direction. -/
def pairU (x : (Fin n1 × Fin n2) × (Fin n2 × Fin n1)) :
    Finset ((Fin n1 ⊕ Fin n2) × (Fin n1 ⊕ Fin n2)) :=
  {(.inl x.1.1, .inr x.1.2), (.inr x.2.1, .inl x.2.2)}

theorem pairU_ne_empty (x : (Fin n1 × Fin n2) × (Fin n2 × Fin n1)) : pairU x ≠ ∅ := by
  simp [pairU]

theorem pairU_inj {x y : (Fin n1 × Fin n2) × (Fin n2 × Fin n1)} (h : pairU x = pairU y) : x = y := by
  have h1 : ((.inl x.1.1, .inr x.1.2) : (Fin n1 ⊕ Fin n2) × (Fin n1 ⊕ Fin n2)) ∈ pairU y := by
    rw [← h]; simp [pairU]
  have h2 : ((.inr x.2.1, .inl x.2.2) : (Fin n1 ⊕ Fin n2) × (Fin n1 ⊕ Fin n2)) ∈ pairU y := by
    rw [← h]; simp [pairU]
  simp only [pairU, mem_insert, mem_singleton, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, false_and, and_false, or_false, false_or] at h1 h2
  obtain ⟨⟨a, c⟩, ⟨r, b⟩⟩ := x
  obtain ⟨⟨a', c'⟩, ⟨r', b'⟩⟩ := y
  simp only at h1 h2
  obtain ⟨rfl, rfl⟩ := h1; obtain ⟨rfl, rfl⟩ := h2; rfl

/-- The term of a matching `U` in the cut identity. -/
noncomputable def cutTerm (U : Finset ((Fin n1 ⊕ Fin n2) × (Fin n1 ⊕ Fin n2))) : ℕ :=
  (∏ e ∈ U, joinFun G1 G2 P Q e.1 e.2) *
    (permSub (joinFun G1 G2 P Q) (SS \ U.image Prod.fst) (SS \ U.image Prod.snd) *
      permSub (joinFun G1 G2 P Q) (TT \ U.image Prod.fst) (TT \ U.image Prod.snd))

/-- The cut pairs of the join. -/
abbrev cutPJ : Finset ((Fin n1 ⊕ Fin n2) × (Fin n1 ⊕ Fin n2)) := cutPairs SS TT SS TT

theorem mem_cutPJ {e : (Fin n1 ⊕ Fin n2) × (Fin n1 ⊕ Fin n2)} :
    e ∈ (cutPJ : Finset ((Fin n1 ⊕ Fin n2) × (Fin n1 ⊕ Fin n2))) ↔
      (e.1.isLeft = true ∧ e.2.isLeft = false) ∨ (e.1.isLeft = false ∧ e.2.isLeft = true) := by
  obtain ⟨x, y⟩ := e
  cases x <;> cases y <;> simp [cutPairs]

theorem pairU_mem (x : (Fin n1 × Fin n2) × (Fin n2 × Fin n1)) :
    pairU x ∈ (cutPJ : Finset ((Fin n1 ⊕ Fin n2) × (Fin n1 ⊕ Fin n2))).powerset.filter IsMatching := by
  rw [mem_filter, mem_powerset]
  refine ⟨fun e he => ?_, ?_, ?_⟩
  · simp only [pairU, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl <;> simp [mem_cutPJ]
  · intro e he e' he' h
    simp only [pairU, mem_insert, mem_singleton] at he he'
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> simp_all
  · intro e he e' he' h
    simp only [pairU, mem_insert, mem_singleton] at he he'
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> simp_all

/-- Every term other than `∅` and the `pairU` matchings vanishes, if there are at most three cut
edges. -/
theorem cutTerm_eq_zero (hk : P.card + Q.card ≤ 3)
    {U : Finset ((Fin n1 ⊕ Fin n2) × (Fin n1 ⊕ Fin n2))}
    (hU : U ∈ (cutPJ : Finset ((Fin n1 ⊕ Fin n2) × (Fin n1 ⊕ Fin n2))).powerset.filter IsMatching)
    (hV : U ∉ insert ∅ ((P ×ˢ Q).image pairU)) : cutTerm G1 G2 P Q U = 0 := by
  rw [mem_filter, mem_powerset] at hU
  obtain ⟨hsub, hm1, hm2⟩ := hU
  by_contra hne
  unfold cutTerm at hne
  have hA : ∀ e ∈ U, joinFun G1 G2 P Q e.1 e.2 ≠ 0 := by
    intro e he h0; apply hne; rw [prod_eq_zero he h0, zero_mul]
  have hbal : (SS \ U.image Prod.fst).card = (SS \ U.image Prod.snd).card := by
    by_contra h; apply hne; rw [permSub_eq_zero_of_card_ne _ h]; simp
  -- the two kinds of cut edges
  set UP := U.filter (fun e => e.1.isLeft = true) with hUP
  set UQ := U.filter (fun e => ¬ e.1.isLeft = true) with hUQ
  have hcard : UP.card + UQ.card = U.card := filter_card_add_filter_neg_card_eq_card _
  have hiP : (SS ∩ U.image Prod.fst : Finset (Fin n1 ⊕ Fin n2)) = UP.image Prod.fst := by
    ext x; simp only [mem_inter, mem_map, mem_univ, true_and, Function.Embedding.inl_apply,
      mem_image, hUP, mem_filter]
    constructor
    · rintro ⟨⟨a, rfl⟩, e, he, h1⟩; exact ⟨e, ⟨he, by rw [h1]; rfl⟩, h1⟩
    · rintro ⟨e, ⟨he, hl⟩, rfl⟩
      refine ⟨?_, e, he, rfl⟩
      obtain ⟨x, y⟩ := e; cases x with
      | inl a => exact ⟨a, rfl⟩
      | inr _ => simp at hl
  have hiQ : (SS ∩ U.image Prod.snd : Finset (Fin n1 ⊕ Fin n2)) = UQ.image Prod.snd := by
    ext x; simp only [mem_inter, mem_map, mem_univ, true_and, Function.Embedding.inl_apply,
      mem_image, hUQ, mem_filter]
    constructor
    · rintro ⟨⟨a, rfl⟩, e, he, h2⟩
      refine ⟨e, ⟨he, ?_⟩, h2⟩
      have := (mem_cutPJ.mp (hsub he))
      rw [h2] at this; simp at this; simp [this]
    · rintro ⟨e, ⟨he, hl⟩, rfl⟩
      refine ⟨?_, e, he, rfl⟩
      have := (mem_cutPJ.mp (hsub he))
      simp only [hl, false_and, false_or, Bool.not_eq_true] at this
      obtain ⟨x, y⟩ := e; cases y with
      | inl a => exact ⟨a, rfl⟩
      | inr _ => simp at this
  have hinjP : Set.InjOn Prod.fst (UP : Set _) := fun e he e' he' h =>
    hm1 e (mem_filter.mp he).1 e' (mem_filter.mp he').1 h
  have hinjQ : Set.InjOn Prod.snd (UQ : Set _) := fun e he e' he' h =>
    hm2 e (mem_filter.mp he).1 e' (mem_filter.mp he').1 h
  have hcP := card_sdiff_add_card_inter (SS : Finset (Fin n1 ⊕ Fin n2)) (U.image Prod.fst)
  have hcQ := card_sdiff_add_card_inter (SS : Finset (Fin n1 ⊕ Fin n2)) (U.image Prod.snd)
  rw [hiP, card_image_of_injOn hinjP] at hcP
  rw [hiQ, card_image_of_injOn hinjQ] at hcQ
  have hPQ : UP.card = UQ.card := by omega
  -- at most three cut edges in total
  have hsubPQ : U ⊆ P.map ⟨fun x => (.inl x.1, .inr x.2), fun x y h => by
      simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h; exact Prod.ext h.1 h.2⟩ ∪
      Q.map ⟨fun x => (.inr x.1, .inl x.2), fun x y h => by
      simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h; exact Prod.ext h.1 h.2⟩ := by
    intro e he
    have h0 := hA e he
    obtain ⟨x, y⟩ := e
    cases x with
    | inl a =>
      cases y with
      | inl b => simpa [mem_cutPJ] using hsub he
      | inr c =>
        simp only [joinFun, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h0
        exact mem_union_left _ (mem_map.mpr ⟨(a, c), h0, rfl⟩)
    | inr r =>
      cases y with
      | inl b =>
        simp only [joinFun, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h0
        exact mem_union_right _ (mem_map.mpr ⟨(r, b), h0, rfl⟩)
      | inr c => simpa [mem_cutPJ] using hsub he
  have hUc : U.card ≤ 3 := by
    have := card_le_card hsubPQ
    have := card_union_le (P.map ⟨fun x => ((.inl x.1 : Fin n1 ⊕ Fin n2), (.inr x.2 : Fin n1 ⊕ Fin n2)), fun x y h => by
      simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h; exact Prod.ext h.1 h.2⟩)
      (Q.map ⟨fun x => ((.inr x.1 : Fin n1 ⊕ Fin n2), (.inl x.2 : Fin n1 ⊕ Fin n2)), fun x y h => by
      simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h; exact Prod.ext h.1 h.2⟩)
    rw [card_map, card_map] at this
    omega
  have hle : UP.card ≤ 1 := by omega
  interval_cases h : UP.card
  · -- no cut edge is used: `U = ∅`
    have : U.card = 0 := by omega
    exact hV (mem_insert.mpr (Or.inl (card_eq_zero.mp this)))
  · -- one cut edge in each direction
    obtain ⟨e, he⟩ := card_eq_one.mp h
    have hq1 : UQ.card = 1 := by omega
    obtain ⟨f, hf⟩ := card_eq_one.mp hq1
    have heU : e ∈ UP := he ▸ mem_singleton_self e
    have hfU : f ∈ UQ := hf ▸ mem_singleton_self f
    rw [hUP, mem_filter] at heU
    rw [hUQ, mem_filter] at hfU
    have hUeq : U = {e, f} := by
      ext g; constructor
      · intro hg
        by_cases hgl : g.1.isLeft = true
        · have : g ∈ UP := mem_filter.mpr ⟨hg, hgl⟩
          rw [he] at this; simp [mem_singleton.mp this]
        · have : g ∈ UQ := mem_filter.mpr ⟨hg, hgl⟩
          rw [hf] at this; simp [mem_singleton.mp this]
      · intro hg; simp only [mem_insert, mem_singleton] at hg
        rcases hg with rfl | rfl
        · exact heU.1
        · exact hfU.1
    apply hV
    apply mem_insert_of_mem
    rw [mem_image]
    have hce := mem_cutPJ.mp (hsub heU.1)
    have hcf := mem_cutPJ.mp (hsub hfU.1)
    have hAe := hA e heU.1
    have hAf := hA f hfU.1
    obtain ⟨ex, ey⟩ := e
    obtain ⟨fx, fy⟩ := f
    cases ex with
    | inr _ => simp at heU
    | inl a =>
      cases ey with
      | inl _ => simp at hce
      | inr c =>
        cases fx with
        | inl _ => simp at hfU
        | inr r =>
          cases fy with
          | inr _ => simp at hcf
          | inl b =>
            simp only [joinFun, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hAe hAf
            exact ⟨((a, c), (r, b)), mem_product.mpr ⟨hAe, hAf⟩, by rw [hUeq]; rfl⟩

theorem SS_sdiff_pair (a : Fin n1) (r : Fin n2) :
    (SS : Finset (Fin n1 ⊕ Fin n2)) \ {.inl a, .inr r} = (univ.erase a).map Function.Embedding.inl := by
  ext x; cases x <;> simp

theorem SS_sdiff_pair' (b : Fin n1) (c : Fin n2) :
    (SS : Finset (Fin n1 ⊕ Fin n2)) \ {.inr c, .inl b} = (univ.erase b).map Function.Embedding.inl := by
  ext x; cases x <;> simp

theorem TT_sdiff_pair (a : Fin n1) (r : Fin n2) :
    (TT : Finset (Fin n1 ⊕ Fin n2)) \ {.inl a, .inr r} = (univ.erase r).map Function.Embedding.inr := by
  ext x; cases x <;> simp

theorem TT_sdiff_pair' (b : Fin n1) (c : Fin n2) :
    (TT : Finset (Fin n1 ⊕ Fin n2)) \ {.inr c, .inl b} = (univ.erase c).map Function.Embedding.inr := by
  ext x; cases x <;> simp

theorem permSub_SS (R C : Finset (Fin n1)) :
    permSub (joinFun G1 G2 P Q) (R.map Function.Embedding.inl) (C.map Function.Embedding.inl) =
      permSub G1 R C := by
  rw [Cut.permSub_map]; rfl

theorem permSub_TT (R C : Finset (Fin n2)) :
    permSub (joinFun G1 G2 P Q) (R.map Function.Embedding.inr) (C.map Function.Embedding.inr) =
      permSub G2 R C := by
  rw [Cut.permSub_map]; rfl

theorem cutTerm_empty : cutTerm G1 G2 P Q ∅ = permSub G1 univ univ * permSub G2 univ univ := by
  unfold cutTerm
  simp only [prod_empty, image_empty, sdiff_empty, one_mul]
  rw [permSub_SS, permSub_TT]

theorem cutTerm_pairU {x : (Fin n1 × Fin n2) × (Fin n2 × Fin n1)} (hx : x ∈ P ×ˢ Q) :
    cutTerm G1 G2 P Q (pairU x) = minor G1 x.1.1 x.2.2 * minor G2 x.2.1 x.1.2 := by
  obtain ⟨⟨a, c⟩, ⟨r, b⟩⟩ := x
  rw [mem_product] at hx
  unfold cutTerm pairU
  have hne : ((.inl a, .inr c) : (Fin n1 ⊕ Fin n2) × (Fin n1 ⊕ Fin n2)) ≠ (.inr r, .inl b) := by
    simp
  rw [prod_pair hne]
  simp only [joinFun, hx.1, hx.2, if_true, one_mul, image_insert, image_singleton]
  rw [SS_sdiff_pair, SS_sdiff_pair', TT_sdiff_pair, TT_sdiff_pair', permSub_SS, permSub_TT]
  rfl

/-- **The permanent of a join with at most three cut edges**: a perfect matching uses no cut edge,
or one in each direction. -/
theorem joinMat_permanent (hk : P.card + Q.card ≤ 3) :
    (joinMat G1 G2 P Q).permanent = G1.permanent * G2.permanent +
      ∑ e ∈ P, ∑ f ∈ Q, minor G1 e.1 f.2 * minor G2 f.1 e.2 := by
  rw [joinMat_permanent_eq, univ_eq_SS_union_TT, permSub_cut _ disjoint_SS_TT disjoint_SS_TT,
    permanent_eq_permSub G1, permanent_eq_permSub G2]
  change ∑ U ∈ (cutPJ : Finset ((Fin n1 ⊕ Fin n2) × (Fin n1 ⊕ Fin n2))).powerset.filter IsMatching,
    cutTerm G1 G2 P Q U = _
  rw [← sum_subset (s₁ := insert ∅ ((P ×ˢ Q).image pairU)) ?_ ?_]
  · rw [sum_insert (fun h => by
        obtain ⟨x, _, hx⟩ := mem_image.mp h; exact pairU_ne_empty x hx),
      sum_image (fun x _ y _ h => pairU_inj h), cutTerm_empty, ← sum_product']
    congr 1
    exact sum_congr rfl fun x hx => cutTerm_pairU G1 G2 P Q hx
  · intro U hU
    rcases mem_insert.mp hU with rfl | hU
    · simp [IsMatching]
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hU; exact pairU_mem x
  · intro U hU hV
    exact cutTerm_eq_zero G1 G2 P Q hk hU hV

end Perm


/-! ### Degrees and deficiencies of a join -/

section Degrees

variable (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ)
  (P : Finset (Fin n1 × Fin n2)) (Q : Finset (Fin n2 × Fin n1))

/-- Cut edges at the row `a` of `Z`. -/
def cP1 (a : Fin n1) : ℕ := (P.filter (·.1 = a)).card
/-- Cut edges at the column `c` of `R`. -/
def cP2 (c : Fin n2) : ℕ := (P.filter (·.2 = c)).card
/-- Cut edges at the row `r` of `R`. -/
def cQ1 (r : Fin n2) : ℕ := (Q.filter (·.1 = r)).card
/-- Cut edges at the column `b` of `Z`. -/
def cQ2 (b : Fin n1) : ℕ := (Q.filter (·.2 = b)).card

theorem sum_ite_fst {α β : Type*} [Fintype β] [DecidableEq α] [DecidableEq β]
    (S : Finset (α × β)) (x : α) :
    ∑ y : β, (if (x, y) ∈ S then 1 else 0) = (S.filter (·.1 = x)).card := by
  rw [sum_boole, Nat.cast_id]
  have : S.filter (·.1 = x) = (univ.filter fun y => (x, y) ∈ S).map
      ⟨fun y => (x, y), fun y y' h => (Prod.mk.inj h).2⟩ := by
    ext ⟨u, v⟩
    simp only [mem_filter, mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk,
      Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨v, h, rfl, rfl⟩
    · rintro ⟨y, hy, rfl, rfl⟩; exact ⟨hy, rfl⟩
  rw [this, card_map]

theorem sum_ite_snd {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (S : Finset (α × β)) (y : β) :
    ∑ x : α, (if (x, y) ∈ S then 1 else 0) = (S.filter (·.2 = y)).card := by
  rw [sum_boole, Nat.cast_id]
  have : S.filter (·.2 = y) = (univ.filter fun x => (x, y) ∈ S).map
      ⟨fun x => (x, y), fun x x' h => (Prod.mk.inj h).1⟩ := by
    ext ⟨u, v⟩
    simp only [mem_filter, mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk,
      Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨u, h, rfl, rfl⟩
    · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨hx, rfl⟩
  rw [this, card_map]

theorem rowDeg_joinMat_castAdd (a : Fin n1) :
    rowDeg (joinMat G1 G2 P Q) (Fin.castAdd n2 a) = rowDeg G1 a + cP1 P a := by
  unfold rowDeg
  rw [Fin.sum_univ_add]
  simp only [joinMat_cc, joinMat_cn]
  rw [sum_ite_fst]; rfl

theorem rowDeg_joinMat_natAdd (r : Fin n2) :
    rowDeg (joinMat G1 G2 P Q) (Fin.natAdd n1 r) = rowDeg G2 r + cQ1 Q r := by
  unfold rowDeg
  rw [Fin.sum_univ_add]
  simp only [joinMat_nc, joinMat_nn]
  rw [sum_ite_fst, add_comm]; rfl

theorem colDeg_joinMat_castAdd (b : Fin n1) :
    colDeg (joinMat G1 G2 P Q) (Fin.castAdd n2 b) = colDeg G1 b + cQ2 Q b := by
  unfold colDeg
  rw [Fin.sum_univ_add]
  simp only [joinMat_cc, joinMat_nc]
  rw [sum_ite_snd]; rfl

theorem colDeg_joinMat_natAdd (c : Fin n2) :
    colDeg (joinMat G1 G2 P Q) (Fin.natAdd n1 c) = colDeg G2 c + cP2 P c := by
  unfold colDeg
  rw [Fin.sum_univ_add]
  simp only [joinMat_cn, joinMat_nn]
  rw [sum_ite_snd, add_comm]; rfl

/-- The deficiency absorbed by the cut edges: `Σ_v min(c_v, 3 - d_v)` over all vertices. -/
def jAll : ℕ :=
  (∑ a, min (cP1 P a) (3 - rowDeg G1 a) + ∑ r, min (cQ1 Q r) (3 - rowDeg G2 r)) +
    (∑ b, min (cQ2 Q b) (3 - colDeg G1 b) + ∑ c, min (cP2 P c) (3 - colDeg G2 c))

theorem sum_cP1 : ∑ a, cP1 P a = P.card :=
  (card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) fun _ _ => mem_coe.mpr (mem_univ _)).symm

theorem sum_cP2 : ∑ c, cP2 P c = P.card :=
  (card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) fun _ _ => mem_coe.mpr (mem_univ _)).symm

theorem sum_cQ1 : ∑ r, cQ1 Q r = Q.card :=
  (card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) fun _ _ => mem_coe.mpr (mem_univ _)).symm

theorem sum_cQ2 : ∑ b, cQ2 Q b = Q.card :=
  (card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) fun _ _ => mem_coe.mpr (mem_univ _)).symm

theorem sum_tsub_add_min {ι : Type*} (s : Finset ι) (d c : ι → ℕ) :
    ∑ i ∈ s, (3 - (d i + c i)) + ∑ i ∈ s, min (c i) (3 - d i) = ∑ i ∈ s, (3 - d i) := by
  rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by omega

theorem sum_sub_add_min {ι : Type*} (s : Finset ι) (d c : ι → ℕ) :
    ∑ i ∈ s, (d i + c i - 3) + ∑ i ∈ s, min (c i) (3 - d i) =
      ∑ i ∈ s, (d i - 3) + ∑ i ∈ s, c i := by
  rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by omega

/-- `D₊(H) + J = D₊(Z) + D₊(R)`. -/
theorem defPlus_joinMat :
    defPlus (joinMat G1 G2 P Q) + jAll G1 G2 P Q = defPlus G1 + defPlus G2 := by
  unfold defPlus jAll
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [rowDeg_joinMat_castAdd, rowDeg_joinMat_natAdd, colDeg_joinMat_castAdd,
    colDeg_joinMat_natAdd]
  have e1 := sum_tsub_add_min univ (rowDeg G1) (cP1 P)
  have e2 := sum_tsub_add_min univ (rowDeg G2) (cQ1 Q)
  have e3 := sum_tsub_add_min univ (colDeg G1) (cQ2 Q)
  have e4 := sum_tsub_add_min univ (colDeg G2) (cP2 P)
  omega

/-- `D₋(H) + J = D₋(Z) + D₋(R) + 2k`, `k` the number of cut edges. -/
theorem defMinus_joinMat :
    defMinus (joinMat G1 G2 P Q) + jAll G1 G2 P Q =
      defMinus G1 + defMinus G2 + 2 * (P.card + Q.card) := by
  unfold defMinus jAll
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [rowDeg_joinMat_castAdd, rowDeg_joinMat_natAdd, colDeg_joinMat_castAdd,
    colDeg_joinMat_natAdd]
  have e1 := sum_sub_add_min univ (rowDeg G1) (cP1 P)
  have e2 := sum_sub_add_min univ (rowDeg G2) (cQ1 Q)
  have e3 := sum_sub_add_min univ (colDeg G1) (cQ2 Q)
  have e4 := sum_sub_add_min univ (colDeg G2) (cP2 P)
  have s1 := sum_cP1 P; have s2 := sum_cP2 P; have s3 := sum_cQ1 Q; have s4 := sum_cQ2 Q
  omega

theorem jAll_le : jAll G1 G2 P Q ≤ 2 * (P.card + Q.card) := by
  unfold jAll
  have h1 : ∑ a, min (cP1 P a) (3 - rowDeg G1 a) ≤ ∑ a, cP1 P a :=
    sum_le_sum fun _ _ => min_le_left _ _
  have h2 : ∑ r, min (cQ1 Q r) (3 - rowDeg G2 r) ≤ ∑ r, cQ1 Q r :=
    sum_le_sum fun _ _ => min_le_left _ _
  have h3 : ∑ b, min (cQ2 Q b) (3 - colDeg G1 b) ≤ ∑ b, cQ2 Q b :=
    sum_le_sum fun _ _ => min_le_left _ _
  have h4 : ∑ c, min (cP2 P c) (3 - colDeg G2 c) ≤ ∑ c, cP2 P c :=
    sum_le_sum fun _ _ => min_le_left _ _
  have s1 := sum_cP1 P; have s2 := sum_cP2 P; have s3 := sum_cQ1 Q; have s4 := sum_cQ2 Q
  omega

theorem sum_min_image {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (S : Finset (α × β)) (f : α → ℕ) :
    ∑ a, min ((S.filter (·.1 = a)).card) (f a) =
      ∑ a ∈ S.image Prod.fst, min ((S.filter (·.1 = a)).card) (f a) := by
  refine (sum_subset (subset_univ _) fun a _ ha => ?_).symm
  have : S.filter (·.1 = a) = ∅ := by
    rw [filter_eq_empty_iff]; intro x hx hxa
    exact ha (mem_image.mpr ⟨x, hx, hxa⟩)
  rw [this, card_empty, Nat.zero_min]

theorem sum_min_image' {α β : Type*} [Fintype β] [DecidableEq α] [DecidableEq β]
    (S : Finset (α × β)) (f : β → ℕ) :
    ∑ b, min ((S.filter (·.2 = b)).card) (f b) =
      ∑ b ∈ S.image Prod.snd, min ((S.filter (·.2 = b)).card) (f b) := by
  refine (sum_subset (subset_univ _) fun b _ hb => ?_).symm
  have : S.filter (·.2 = b) = ∅ := by
    rw [filter_eq_empty_iff]; intro x hx hxb
    exact hb (mem_image.mpr ⟨x, hx, hxb⟩)
  rw [this, card_empty, Nat.zero_min]

end Degrees

/-! ### Monotonicity of the exceptional test -/

theorem excTest_mono {n p p' Dp Dm : ℕ} (hp : p ≤ p') (h : ExcTest n p Dp Dm) :
    ExcTest n p' Dp Dm := by
  unfold ExcTest at h ⊢
  calc 24 ^ (6 * n + 6) * 108 ^ Dm * 22 ^ (42 * Dp) * 25 ^ 168
      < (3 * p) ^ 42 * 25 ^ (42 * Dp) * 22 ^ 168 := h
    _ ≤ (3 * p') ^ 42 * 25 ^ (42 * Dp) * 22 ^ 168 := by gcongr

/-- One more unit of `D₊` and of `D₋` makes the test easier: `θ/θ₀ < 1`. -/
theorem excTest_succ {n p Dp Dm : ℕ} (h : ExcTest n p Dp Dm) :
    ExcTest n p (Dp + 1) (Dm + 1) := by
  unfold ExcTest at h ⊢
  have hc : 108 * 22 ^ 42 ≤ 25 ^ 42 := by norm_num
  have e1 : 24 ^ (6 * n + 6) * 108 ^ (Dm + 1) * 22 ^ (42 * (Dp + 1)) * 25 ^ 168 =
      (24 ^ (6 * n + 6) * 108 ^ Dm * 22 ^ (42 * Dp) * 25 ^ 168) * (108 * 22 ^ 42) := by ring
  have e2 : (3 * p) ^ 42 * 25 ^ (42 * (Dp + 1)) * 22 ^ 168 =
      ((3 * p) ^ 42 * 25 ^ (42 * Dp) * 22 ^ 168) * 25 ^ 42 := by ring
  rw [e1, e2]
  calc (24 ^ (6 * n + 6) * 108 ^ Dm * 22 ^ (42 * Dp) * 25 ^ 168) * (108 * 22 ^ 42)
      < ((3 * p) ^ 42 * 25 ^ (42 * Dp) * 22 ^ 168) * (108 * 22 ^ 42) :=
        Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ ≤ ((3 * p) ^ 42 * 25 ^ (42 * Dp) * 22 ^ 168) * 25 ^ 42 := Nat.mul_le_mul_left _ hc

theorem excTest_add {n p Dp Dm : ℕ} (j : ℕ) (h : ExcTest n p Dp Dm) :
    ExcTest n p (Dp + j) (Dm + j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact excTest_succ ih


/-! ### Precomputed data -/

/-- A square table as nested arrays. -/
def tab {n : ℕ} (f : Fin n → Fin n → ℕ) : Array (Array ℕ) :=
  Array.ofFn fun i => Array.ofFn fun j => f i j

/-- Lookup in a table (`0` out of range). -/
def tabGet (t : Array (Array ℕ)) (i j : ℕ) : ℕ := (t.getD i #[]).getD j 0

theorem tabGet_tab {n : ℕ} (f : Fin n → Fin n → ℕ) (i j : Fin n) :
    tabGet (tab f) i j = f i j := by
  simp [tabGet, tab, Array.getD, Array.size_ofFn, i.isLt, j.isLt]

/-- A vector as an array. -/
def vec {n : ℕ} (f : Fin n → ℕ) : Array ℕ := Array.ofFn f

/-- Lookup in a vector (`0` out of range). -/
def getV (v : Array ℕ) (i : ℕ) : ℕ := v.getD i 0

theorem getV_vec {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : getV (vec f) i = f i := by
  simp [getV, vec, Array.getD, Array.size_ofFn, i.isLt]

/-- The minor computed by row expansion. -/
def minorC {n : ℕ} (G : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) : ℕ :=
  CutGadget.pmL' G ((List.finRange n).filter (· ≠ i)) (univ.erase j)

theorem minorC_eq {n : ℕ} (G : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) :
    minorC G i j = minor G i j := by
  unfold minorC minor
  rw [CutGadget.pmL'_eq G _ ((List.nodup_finRange n).filter _)]
  congr 1
  ext x; simp

/-- Bisection for the largest non-exceptional permanent (untrusted: the check verifies it). -/
def excThrGo (n Dp Dm : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if hi ≤ lo + 1 then lo else
    if decide (ExcTest n ((lo + hi) / 2) Dp Dm) then excThrGo n Dp Dm f lo ((lo + hi) / 2)
    else excThrGo n Dp Dm f ((lo + hi) / 2) hi

/-- The largest `p < 2^40` with `¬ExcTest n p Dp Dm`, by bisection. -/
def excThr (n Dp Dm : ℕ) : ℕ := excThrGo n Dp Dm 40 0 (2 ^ 40)

/-- The data of a pair `(G1, G2)`, computed once per check. -/
structure PJData where
  rd1 : Array ℕ
  cd1 : Array ℕ
  rd2 : Array ℕ
  cd2 : Array ℕ
  mn1 : Array (Array ℕ)
  mn2 : Array (Array ℕ)
  pm12 : ℕ
  dp12 : ℕ
  dm12 : ℕ
  M12 : ℕ
  thr : Array (Array ℕ)

/-- The data of a pair: degrees, minors, `pm(G1) pm(G2)`, deficiencies, the largest product of
minors, and the thresholds `thr[k][j]` for `k` cut edges absorbing `j` units of `D₊`. -/
def pjData (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ) : PJData where
  rd1 := vec (rowDeg G1)
  cd1 := vec (colDeg G1)
  rd2 := vec (rowDeg G2)
  cd2 := vec (colDeg G2)
  mn1 := tab (minorC G1)
  mn2 := tab (minorC G2)
  pm12 := permRec n1 G1 * permRec n2 G2
  dp12 := defPlus G1 + defPlus G2
  dm12 := defMinus G1 + defMinus G2
  M12 := (univ.sup fun x : Fin n1 × Fin n1 => minorC G1 x.1 x.2) *
    (univ.sup fun x : Fin n2 × Fin n2 => minorC G2 x.1 x.2)
  thr := Array.ofFn (n := 4) fun k => Array.ofFn (n := 7) fun j =>
    excThr (n1 + n2) (defPlus G1 + defPlus G2 - (j : ℕ)) (defMinus G1 + defMinus G2 + 2 * (k : ℕ) - (j : ℕ))

/-- The deficiency absorbed by the cut edges, from the data (sums over the endpoints). -/
def jSum (d : PJData) (P : Finset (Fin n1 × Fin n2)) (Q : Finset (Fin n2 × Fin n1)) : ℕ :=
  (∑ a ∈ P.image Prod.fst, min (cP1 P a) (3 - getV d.rd1 a) +
    ∑ r ∈ Q.image Prod.fst, min (cQ1 Q r) (3 - getV d.rd2 r)) +
  (∑ b ∈ Q.image Prod.snd, min (cQ2 Q b) (3 - getV d.cd1 b) +
    ∑ c ∈ P.image Prod.snd, min (cP2 P c) (3 - getV d.cd2 c))

/-- The permanent of the join, from the data. -/
def pjP (d : PJData) (P : Finset (Fin n1 × Fin n2)) (Q : Finset (Fin n2 × Fin n1)) : ℕ :=
  d.pm12 + ∑ e ∈ P, ∑ f ∈ Q, tabGet d.mn1 e.1 f.2 * tabGet d.mn2 f.1 e.2

section DataLemmas

variable (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ)
  (P : Finset (Fin n1 × Fin n2)) (Q : Finset (Fin n2 × Fin n1))

theorem jSum_eq : jSum (pjData G1 G2) P Q = jAll G1 G2 P Q := by
  unfold jSum jAll
  simp only [pjData, getV_vec]
  have e1 := sum_min_image P (fun a => 3 - rowDeg G1 a)
  have e2 := sum_min_image Q (fun r => 3 - rowDeg G2 r)
  have e3 := sum_min_image' Q (fun b => 3 - colDeg G1 b)
  have e4 := sum_min_image' P (fun c => 3 - colDeg G2 c)
  beta_reduce at e1 e2 e3 e4
  unfold cP1 cQ1 cQ2 cP2
  rw [e1, e2, e3, e4]

theorem pjP_eq (hk : P.card + Q.card ≤ 3) :
    pjP (pjData G1 G2) P Q = (joinMat G1 G2 P Q).permanent := by
  rw [joinMat_permanent G1 G2 P Q hk]
  unfold pjP
  simp only [pjData, tabGet_tab, minorC_eq, permRec_eq_permanent]

theorem pjP_le : pjP (pjData G1 G2) P Q ≤
    (pjData G1 G2).pm12 + P.card * Q.card * (pjData G1 G2).M12 := by
  unfold pjP
  apply Nat.add_le_add_left
  calc ∑ e ∈ P, ∑ f ∈ Q, tabGet (pjData G1 G2).mn1 e.1 f.2 * tabGet (pjData G1 G2).mn2 f.1 e.2
      ≤ ∑ _e ∈ P, ∑ _f ∈ Q, (pjData G1 G2).M12 := by
        refine sum_le_sum fun e _ => sum_le_sum fun f _ => ?_
        simp only [pjData, tabGet_tab]
        exact Nat.mul_le_mul
          (le_sup (f := fun x : Fin n1 × Fin n1 => minorC G1 x.1 x.2) (mem_univ (e.1, f.2)))
          (le_sup (f := fun x : Fin n2 × Fin n2 => minorC G2 x.1 x.2) (mem_univ (f.1, e.2)))
    _ = P.card * Q.card * (pjData G1 G2).M12 := by
        rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_assoc]

end DataLemmas

/-! ### The check -/

/-- `∀ a ∈ s, p a`, decided by running through `s` (the default instance would run through all
subsets of the ambient type when `s` is a set of finsets). -/
def FAll {α : Type*} (s : Finset α) (p : α → Prop) : Prop := ∀ a ∈ s, p a

instance {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] : Decidable (FAll s p) :=
  Finset.decidableDforallFinset

/-- The `C₄`s of a join through two cut edges: two cut edges at one vertex reach two vertices
with a common neighbour, or one cut edge in each direction closes a square. -/
def C4Local (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ)
    (P : Finset (Fin n1 × Fin n2)) (Q : Finset (Fin n2 × Fin n1)) : Prop :=
  (∀ e ∈ P, ∀ e' ∈ P, e ≠ e' → e.2 = e'.2 → ∀ b, G1 e.1 b = 0 ∨ G1 e'.1 b = 0) ∧
  (∀ e ∈ P, ∀ e' ∈ P, e ≠ e' → e.1 = e'.1 → ∀ r, G2 r e.2 = 0 ∨ G2 r e'.2 = 0) ∧
  (∀ f ∈ Q, ∀ f' ∈ Q, f ≠ f' → f.1 = f'.1 → ∀ a, G1 a f.2 = 0 ∨ G1 a f'.2 = 0) ∧
  (∀ f ∈ Q, ∀ f' ∈ Q, f ≠ f' → f.2 = f'.2 → ∀ c, G2 f.1 c = 0 ∨ G2 f'.1 c = 0) ∧
  (∀ e ∈ P, ∀ f ∈ Q, G1 e.1 f.2 = 0 ∨ G2 f.1 e.2 = 0)

set_option synthInstance.maxSize 2000 in
instance (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ)
    (P : Finset (Fin n1 × Fin n2)) (Q : Finset (Fin n2 × Fin n1)) :
    Decidable (C4Local G1 G2 P Q) := by
  unfold C4Local; infer_instance

/-- The hypotheses on a frame that the check tests only when the threshold fails: minimum
degree `≥ 2`, outside endpoints of degree `≥ 3`, and no `C₄` through two cut edges. -/
def PJHyp (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ)
    (P : Finset (Fin n1 × Fin n2)) (Q : Finset (Fin n2 × Fin n1)) : Prop :=
  (∀ i, 2 ≤ rowDeg (joinMat G1 G2 P Q) i) ∧ (∀ j, 2 ≤ colDeg (joinMat G1 G2 P Q) j) ∧
  (∀ e ∈ P, 3 ≤ colDeg (joinMat G1 G2 P Q) (Fin.natAdd n1 e.2)) ∧
  (∀ f ∈ Q, 3 ≤ rowDeg (joinMat G1 G2 P Q) (Fin.natAdd n1 f.1)) ∧ C4Local G1 G2 P Q

set_option synthInstance.maxSize 2000 in
instance (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ)
    (P : Finset (Fin n1 × Fin n2)) (Q : Finset (Fin n2 × Fin n1)) :
    Decidable (PJHyp G1 G2 P Q) := by
  unfold PJHyp; infer_instance

/-- One frame passes: its permanent is below the threshold, or (only then tested) it violates a
hypothesis, or it is not exceptional, or it is isomorphic to a member by a certificate. -/
def PJFrameOK (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ)
    (certs : List (IsoCert (n1 + n2))) (d : PJData)
    (P : Finset (Fin n1 × Fin n2)) (Q : Finset (Fin n2 × Fin n1)) : Prop :=
  pjP d P Q ≤ tabGet d.thr (P.card + Q.card) (jSum d P Q) ∨ ¬PJHyp G1 G2 P Q ∨
    ¬ExcTest (n1 + n2) (pjP d P Q) (d.dp12 - jSum d P Q)
      (d.dm12 + 2 * (P.card + Q.card) - jSum d P Q) ∨
    ∃ c ∈ certs, c.G ∈ membersOfSize (n1 + n2) ∧ IsoBy (joinMat G1 G2 P Q) c.G c.σ c.τ c.tr

set_option synthInstance.maxSize 2000 in
instance (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ)
    (certs : List (IsoCert (n1 + n2))) (d : PJData)
    (P : Finset (Fin n1 × Fin n2)) (Q : Finset (Fin n2 × Fin n1)) :
    Decidable (PJFrameOK G1 G2 certs d P Q) := by
  unfold PJFrameOK; infer_instance

/-- **The coarse test**: no join of the pair can be exceptional, whatever its cut edges. -/
def PJCoarse (d : PJData) (n : ℕ) : Prop :=
  ¬ExcTest n (d.pm12 + d.M12) d.dp12 (d.dm12 + 4) ∧
    ¬ExcTest n (d.pm12 + 2 * d.M12) d.dp12 (d.dm12 + 6)

instance (d : PJData) (n : ℕ) : Decidable (PJCoarse d n) := by unfold PJCoarse; infer_instance

/-- The thresholds are not exceptional. -/
def PJThr (d : PJData) (n : ℕ) : Prop :=
  ∀ k ∈ [2, 3], ∀ j < 2 * k + 1,
    ¬ExcTest n (tabGet d.thr k j) (d.dp12 - j) (d.dm12 + 2 * k - j)

instance (d : PJData) (n : ℕ) : Decidable (PJThr d n) := by unfold PJThr; infer_instance

/-- **The fine test**: every frame with 2 or 3 cut edges and at most `nblk` outside endpoints
passes. -/
def PJFine (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ) (nblk : ℕ)
    (certs : List (IsoCert (n1 + n2))) (d : PJData) : Prop :=
  ∀ kp < 4, ∀ kq < 4, (kp + kq = 2 ∨ kp + kq = 3) →
    FAll ((univ : Finset (Fin n1 × Fin n2)).powersetCard kp) fun P =>
      FAll ((univ : Finset (Fin n2 × Fin n1)).powersetCard kq) fun Q =>
        (P.image Prod.snd).card + (Q.image Prod.fst).card ≤ nblk → PJFrameOK G1 G2 certs d P Q

set_option synthInstance.maxSize 2000 in
instance (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ) (nblk : ℕ)
    (certs : List (IsoCert (n1 + n2))) (d : PJData) : Decidable (PJFine G1 G2 nblk certs d) := by
  unfold PJFine; infer_instance

/-- **The check of a pair** `(G1, G2)`: the coarse test, or the thresholds and the fine test. -/
def PJClosed (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ) (nblk : ℕ)
    (certs : List (IsoCert (n1 + n2))) (d : PJData) : Prop :=
  PJCoarse d (n1 + n2) ∨ (PJThr d (n1 + n2) ∧ PJFine G1 G2 nblk certs d)

instance (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ) (nblk : ℕ)
    (certs : List (IsoCert (n1 + n2))) (d : PJData) : Decidable (PJClosed G1 G2 nblk certs d) := by
  unfold PJClosed; infer_instance

/-! ### Soundness of the check -/

theorem hRatio_le_of_not_exc {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ} {p Dp Dm : ℕ}
    (hp : M.permanent = p) (hDp : defPlus M = Dp) (hDm : defMinus M = Dm)
    (h : ¬ExcTest n p Dp Dm) : hRatio M ≤ cStar := by
  rw [← not_lt, cStar_lt_hRatio_iff, hp, hDp, hDm]; exact h

theorem mul_le_one_of_add_eq_two {a b : ℕ} (h : a + b = 2) : a * b ≤ 1 := by
  have ha : a ≤ 2 := by omega
  interval_cases a <;> omega

theorem mul_le_two_of_add_eq_three {a b : ℕ} (h : a + b = 3) : a * b ≤ 2 := by
  have ha : a ≤ 3 := by omega
  interval_cases a <;> omega

/-- **Soundness of the check.** Every frame of a checked pair with 2 or 3 cut edges, at most
`nblk` outside endpoints, and the hypotheses `PJHyp` has `h ≤ c*` or is isomorphic to a member. -/
theorem pj_sound {G1 : Matrix (Fin n1) (Fin n1) ℕ} {G2 : Matrix (Fin n2) (Fin n2) ℕ} {nblk : ℕ}
    {certs : List (IsoCert (n1 + n2))} (hchk : PJClosed G1 G2 nblk certs (pjData G1 G2))
    {P : Finset (Fin n1 × Fin n2)} {Q : Finset (Fin n2 × Fin n1)}
    (hk : P.card + Q.card = 2 ∨ P.card + Q.card = 3)
    (hnb : (P.image Prod.snd).card + (Q.image Prod.fst).card ≤ nblk) (hyp : PJHyp G1 G2 P Q) :
    hRatio (joinMat G1 G2 P Q) ≤ cStar ∨
      ∃ c ∈ certs, c.G ∈ membersOfSize (n1 + n2) ∧ IsoBy (joinMat G1 G2 P Q) c.G c.σ c.τ c.tr := by
  have hk3 : P.card + Q.card ≤ 3 := by omega
  have hperm := (pjP_eq G1 G2 P Q hk3).symm
  have hJ := jSum_eq G1 G2 P Q
  have hdp := defPlus_joinMat G1 G2 P Q
  have hdm := defMinus_joinMat G1 G2 P Q
  have hJle := jAll_le G1 G2 P Q
  have hd12 : (pjData G1 G2).dp12 = defPlus G1 + defPlus G2 := rfl
  have hm12 : (pjData G1 G2).dm12 = defMinus G1 + defMinus G2 := rfl
  have key : ¬ExcTest (n1 + n2) (pjP (pjData G1 G2) P Q)
      ((pjData G1 G2).dp12 - jSum (pjData G1 G2) P Q)
      ((pjData G1 G2).dm12 + 2 * (P.card + Q.card) - jSum (pjData G1 G2) P Q) →
      hRatio (joinMat G1 G2 P Q) ≤ cStar := fun h =>
    hRatio_le_of_not_exc hperm (by omega) (by omega) h
  rcases hchk with hc | ⟨hthr, hfine⟩
  · -- the coarse test
    left; apply key; intro hex
    have h1 := excTest_add (jSum (pjData G1 G2) P Q) hex
    rw [show (pjData G1 G2).dp12 - jSum (pjData G1 G2) P Q + jSum (pjData G1 G2) P Q =
        (pjData G1 G2).dp12 by omega,
      show (pjData G1 G2).dm12 + 2 * (P.card + Q.card) - jSum (pjData G1 G2) P Q +
        jSum (pjData G1 G2) P Q = (pjData G1 G2).dm12 + 2 * (P.card + Q.card) by omega] at h1
    have hpb := pjP_le G1 G2 P Q
    rcases hk with h2 | h3
    · have hm := mul_le_one_of_add_eq_two h2
      rw [h2] at h1
      refine hc.1 (excTest_mono ?_ h1)
      calc pjP (pjData G1 G2) P Q ≤ (pjData G1 G2).pm12 + P.card * Q.card * (pjData G1 G2).M12 := hpb
        _ ≤ (pjData G1 G2).pm12 + 1 * (pjData G1 G2).M12 := by gcongr
        _ = (pjData G1 G2).pm12 + (pjData G1 G2).M12 := by ring
    · have hm := mul_le_two_of_add_eq_three h3
      rw [h3] at h1
      refine hc.2 (excTest_mono ?_ h1)
      calc pjP (pjData G1 G2) P Q ≤ (pjData G1 G2).pm12 + P.card * Q.card * (pjData G1 G2).M12 := hpb
        _ ≤ (pjData G1 G2).pm12 + 2 * (pjData G1 G2).M12 := by gcongr
  · -- the fine test
    have hf := hfine P.card (by omega) Q.card (by omega) hk P
      (mem_powersetCard.mpr ⟨subset_univ _, rfl⟩) Q (mem_powersetCard.mpr ⟨subset_univ _, rfl⟩) hnb
    rcases hf with hle | hnh | hne | hcert
    · left; apply key; intro hex
      have hkl : P.card + Q.card ∈ [2, 3] := by
        rcases hk with h | h <;> rw [h] <;> simp
      exact hthr _ hkl _ (by omega) (excTest_mono hle hex)
    · exact absurd hyp hnh
    · left; exact key hne
    · right; exact hcert


/-! ### Completeness -/

theorem castAdd_ne_natAdd (a : Fin n1) (r : Fin n2) :
    (Fin.castAdd n2 a : Fin (n1 + n2)) ≠ Fin.natAdd n1 r := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem natAdd_inj' {x y : Fin n2} (h : (Fin.natAdd n1 x : Fin (n1 + n2)) = Fin.natAdd n1 y) :
    x = y := by
  ext; have := congrArg Fin.val h; simp at this; omega

/-- `C₄`-freeness of a join gives the local conditions. -/
theorem c4Local_of_isC4Free {G1 : Matrix (Fin n1) (Fin n1) ℕ} {G2 : Matrix (Fin n2) (Fin n2) ℕ}
    {P : Finset (Fin n1 × Fin n2)} {Q : Finset (Fin n2 × Fin n1)}
    (h : IsC4Free (joinMat G1 G2 P Q)) : C4Local G1 G2 P Q := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he e' he' hne h2 b
    have h1 : e.1 ≠ e'.1 := fun h1 => hne (Prod.ext h1 h2)
    have := h (Fin.castAdd n2 e.1) (Fin.castAdd n2 e'.1)
      (fun h' => h1 (Fin.castAdd_injective _ _ h')) (Fin.castAdd n2 b) (Fin.natAdd n1 e.2)
      (castAdd_ne_natAdd _ _)
    rw [h2] at this
    have he1 : (e.1, e'.2) ∈ P := by rw [← h2]; exact he
    have he2 : (e'.1, e'.2) ∈ P := he'
    simpa [he1, he2] using this
  · intro e he e' he' hne h1 r
    have h2 : e.2 ≠ e'.2 := fun h2 => hne (Prod.ext h1 h2)
    have := h (Fin.castAdd n2 e.1) (Fin.natAdd n1 r) (castAdd_ne_natAdd _ _)
      (Fin.natAdd n1 e.2) (Fin.natAdd n1 e'.2) (fun h' => h2 (natAdd_inj' h'))
    have he'' : (e.1, e'.2) ∈ P := by rw [h1]; exact he'
    simpa [he, he''] using this
  · intro f hf f' hf' hne h1 a
    have h2 : f.2 ≠ f'.2 := fun h2 => hne (Prod.ext h1 h2)
    have := h (Fin.natAdd n1 f.1) (Fin.castAdd n2 a) (fun h' => castAdd_ne_natAdd _ _ h'.symm)
      (Fin.castAdd n2 f.2) (Fin.castAdd n2 f'.2) (fun h' => h2 (Fin.castAdd_injective _ _ h'))
    have hf'' : (f.1, f'.2) ∈ Q := by rw [h1]; exact hf'
    simpa [hf, hf''] using this
  · intro f hf f' hf' hne h2 c
    have h1 : f.1 ≠ f'.1 := fun h1 => hne (Prod.ext h1 h2)
    have := h (Fin.natAdd n1 f.1) (Fin.natAdd n1 f'.1)
      (fun h' => h1 (natAdd_inj' h')) (Fin.castAdd n2 f.2) (Fin.natAdd n1 c)
      (castAdd_ne_natAdd _ _)
    have hf'' : (f'.1, f.2) ∈ Q := by rw [h2]; exact hf'
    simpa [hf, hf''] using this
  · intro e he f hf
    have := h (Fin.castAdd n2 e.1) (Fin.natAdd n1 f.1) (castAdd_ne_natAdd _ _)
      (Fin.castAdd n2 f.2) (Fin.natAdd n1 e.2) (castAdd_ne_natAdd _ _)
    simpa [he, hf] using this

/-- A permutation of each block. -/
def sumPerm (σ1 : Equiv.Perm (Fin n1)) (σ2 : Equiv.Perm (Fin n2)) : Equiv.Perm (Fin (n1 + n2)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr σ1 σ2)).trans finSumFinEquiv

@[simp] theorem sumPerm_castAdd (σ1 : Equiv.Perm (Fin n1)) (σ2 : Equiv.Perm (Fin n2)) (a : Fin n1) :
    sumPerm σ1 σ2 (Fin.castAdd n2 a) = Fin.castAdd n2 (σ1 a) := by
  simp [sumPerm]

@[simp] theorem sumPerm_natAdd (σ1 : Equiv.Perm (Fin n1)) (σ2 : Equiv.Perm (Fin n2)) (r : Fin n2) :
    sumPerm σ1 σ2 (Fin.natAdd n1 r) = Fin.natAdd n1 (σ2 r) := by
  simp [sumPerm]

/-- The cut edges of `F` from the rows of `Z` (first `n1`) to the columns of `R` (last `n2`). -/
def cutP (F : Matrix (Fin (n1 + n2)) (Fin (n1 + n2)) ℕ) : Finset (Fin n1 × Fin n2) :=
  univ.filter fun x => F (Fin.castAdd n2 x.1) (Fin.natAdd n1 x.2) ≠ 0

/-- The cut edges of `F` from the rows of `R` to the columns of `Z`. -/
def cutQ (F : Matrix (Fin (n1 + n2)) (Fin (n1 + n2)) ℕ) : Finset (Fin n2 × Fin n1) :=
  univ.filter fun x => F (Fin.natAdd n1 x.1) (Fin.castAdd n2 x.2) ≠ 0

/-- If `h(M) ≤ c*` or `M` is isomorphic to a member by a certificate, and `F` is `M` up to row and
column permutations, then `h(F) ≤ c*` or `F` is isomorphic to a member. -/
theorem closure_of_eq' {n : ℕ} {F M : Matrix (Fin n) (Fin n) ℕ} {σ τ : Equiv.Perm (Fin n)}
    {certs : List (IsoCert n)} (hFM : ∀ i j, F i j = M (σ i) (τ j))
    (h : hRatio M ≤ cStar ∨ ∃ c ∈ certs, c.G ∈ membersOfSize n ∧ IsoBy M c.G c.σ c.τ c.tr) :
    hRatio F ≤ cStar ∨ ∃ G ∈ membersOfSize n, ∃ σ' τ' : Fin n → Fin n,
      ∃ tr : Bool, IsoBy F G σ' τ' tr := by
  have hFeq : F = M.submatrix σ τ := by ext i j; exact hFM i j
  rcases h with h | ⟨c, _, hcG, hiso⟩
  · left; rw [hFeq, hRatio_submatrix]; exact h
  · right
    exact ⟨c.G, hcG, c.σ ∘ σ, c.τ ∘ τ, c.tr, hiso.1.comp σ.injective, hiso.2.1.comp τ.injective,
      fun i j => by rw [hFM]; exact hiso.2.2 _ _⟩

theorem rowDeg_of_eq {n : ℕ} {F M : Matrix (Fin n) (Fin n) ℕ} {σ τ : Equiv.Perm (Fin n)}
    (hFM : ∀ i j, F i j = M (σ i) (τ j)) (i : Fin n) : rowDeg F i = rowDeg M (σ i) := by
  unfold rowDeg; simp only [hFM]; exact Equiv.sum_comp τ (fun j => M (σ i) j)

theorem colDeg_of_eq {n : ℕ} {F M : Matrix (Fin n) (Fin n) ℕ} {σ τ : Equiv.Perm (Fin n)}
    (hFM : ∀ i j, F i j = M (σ i) (τ j)) (j : Fin n) : colDeg F j = colDeg M (τ j) := by
  unfold colDeg; simp only [hFM]; exact Equiv.sum_comp σ (fun i => M i (τ j))

/-- **Completeness of the pair frames.** Let `F` (0-1, `C₄`-free) have the member `G1` on its first
`n1` rows and columns and `G2` on its last `n2`, up to permutations of each block. Suppose it has
2 or 3 cut edges, at most `nblk` endpoints in the second block (the outside endpoints of P4\*),
each of degree `≥ 3`, and minimum degree `≥ 2`. If the pair is checked, then `h(F) ≤ c*` or `F` is
isomorphic to a member. -/
theorem pj_closure {G1 : Matrix (Fin n1) (Fin n1) ℕ} {G2 : Matrix (Fin n2) (Fin n2) ℕ} {nblk : ℕ}
    {certs : List (IsoCert (n1 + n2))} (hchk : PJClosed G1 G2 nblk certs (pjData G1 G2))
    (F : Matrix (Fin (n1 + n2)) (Fin (n1 + n2)) ℕ) (h01 : IsZeroOne F) (hC4 : IsC4Free F)
    (σ1 τ1 : Equiv.Perm (Fin n1)) (σ2 τ2 : Equiv.Perm (Fin n2))
    (hZ : ∀ i j, F (Fin.castAdd n2 i) (Fin.castAdd n2 j) = G1 (σ1 i) (τ1 j))
    (hR : ∀ i j, F (Fin.natAdd n1 i) (Fin.natAdd n1 j) = G2 (σ2 i) (τ2 j))
    (hk : (cutP F).card + (cutQ F).card = 2 ∨ (cutP F).card + (cutQ F).card = 3)
    (hnb : ((cutP F).image Prod.snd).card + ((cutQ F).image Prod.fst).card ≤ nblk)
    (hdP : ∀ x ∈ cutP F, 3 ≤ colDeg F (Fin.natAdd n1 x.2))
    (hdQ : ∀ x ∈ cutQ F, 3 ≤ rowDeg F (Fin.natAdd n1 x.1))
    (hr2 : ∀ i, 2 ≤ rowDeg F i) (hc2 : ∀ j, 2 ≤ colDeg F j) :
    hRatio F ≤ cStar ∨ ∃ G ∈ membersOfSize (n1 + n2), ∃ σ τ : Fin (n1 + n2) → Fin (n1 + n2),
      ∃ tr : Bool, IsoBy F G σ τ tr := by
  set eP : Fin n1 × Fin n2 ↪ Fin n1 × Fin n2 :=
    Function.Embedding.prodMap σ1.toEmbedding τ2.toEmbedding with heP
  set eQ : Fin n2 × Fin n1 ↪ Fin n2 × Fin n1 :=
    Function.Embedding.prodMap σ2.toEmbedding τ1.toEmbedding with heQ
  set P := (cutP F).map eP with hP
  set Q := (cutQ F).map eQ with hQ
  have hmP : ∀ a c, (σ1 a, τ2 c) ∈ P ↔ (a, c) ∈ cutP F := fun a c => by
    rw [hP, show ((σ1 a, τ2 c) : Fin n1 × Fin n2) = eP (a, c) from rfl, mem_map' eP]
  have hmQ : ∀ r b, (σ2 r, τ1 b) ∈ Q ↔ (r, b) ∈ cutQ F := fun r b => by
    rw [hQ, show ((σ2 r, τ1 b) : Fin n2 × Fin n1) = eQ (r, b) from rfl, mem_map' eQ]
  set M := joinMat G1 G2 P Q with hM
  have hFM : ∀ i j, F i j = M (sumPerm σ1 σ2 i) (sumPerm τ1 τ2 j) := by
    intro i j
    induction i using Fin.addCases with
    | left a =>
      induction j using Fin.addCases with
      | left b => rw [sumPerm_castAdd, sumPerm_castAdd, hM, joinMat_cc, hZ]
      | right c =>
        rw [sumPerm_castAdd, sumPerm_natAdd, hM, joinMat_cn]
        rw [eq_ite_of_zeroOne h01 (Fin.castAdd n2 a) (Fin.natAdd n1 c)]
        congr 1
        rw [hmP]; simp [cutP]
    | right r =>
      induction j using Fin.addCases with
      | left b =>
        rw [sumPerm_natAdd, sumPerm_castAdd, hM, joinMat_nc]
        rw [eq_ite_of_zeroOne h01 (Fin.natAdd n1 r) (Fin.castAdd n2 b)]
        congr 1
        rw [hmQ]; simp [cutQ]
      | right c => rw [sumPerm_natAdd, sumPerm_natAdd, hM, joinMat_nn, hR]
  refine closure_of_eq' hFM (pj_sound hchk ?_ ?_ ?_)
  · rw [hP, hQ, card_map, card_map]; exact hk
  · have e1 : P.image Prod.snd = ((cutP F).image Prod.snd).map τ2.toEmbedding := by
      rw [hP, map_eq_image, image_image, map_eq_image, image_image]; rfl
    have e2 : Q.image Prod.fst = ((cutQ F).image Prod.fst).map σ2.toEmbedding := by
      rw [hQ, map_eq_image, image_image, map_eq_image, image_image]; rfl
    rw [e1, e2, card_map, card_map]; exact hnb
  · have hrow : ∀ i, rowDeg M i = rowDeg F ((sumPerm σ1 σ2).symm i) := fun i => by
      rw [rowDeg_of_eq hFM, Equiv.apply_symm_apply]
    have hcol : ∀ j, colDeg M j = colDeg F ((sumPerm τ1 τ2).symm j) := fun j => by
      rw [colDeg_of_eq hFM, Equiv.apply_symm_apply]
    refine ⟨fun i => by rw [hrow]; exact hr2 _, fun j => by rw [hcol]; exact hc2 _, ?_, ?_,
      c4Local_of_isC4Free (isC4Free_of_eq hFM hC4)⟩
    · intro e he
      obtain ⟨⟨a, c⟩, hac, rfl⟩ := mem_map.mp he
      have := hdP (a, c) hac
      rw [colDeg_of_eq hFM, sumPerm_natAdd] at this
      exact this
    · intro f hf
      obtain ⟨⟨r, b⟩, hrb, rfl⟩ := mem_map.mp hf
      have := hdQ (r, b) hrb
      rw [rowDeg_of_eq hFM, sumPerm_natAdd] at this
      exact this


/-! ### Both orientations -/

theorem isC4Free_transpose {n : ℕ} {F : Matrix (Fin n) (Fin n) ℕ} (h : IsC4Free F) :
    IsC4Free Fᵀ := by
  intro i₁ i₂ hi j₁ j₂ hj
  simp only [transpose_apply]
  rcases h j₁ j₂ hj i₁ i₂ hi with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))

theorem mem_cutP_transpose (F : Matrix (Fin (n1 + n2)) (Fin (n1 + n2)) ℕ) (x : Fin n1 × Fin n2) :
    x ∈ cutP Fᵀ ↔ x.swap ∈ cutQ F := by
  simp [cutP, cutQ]

theorem mem_cutQ_transpose (F : Matrix (Fin (n1 + n2)) (Fin (n1 + n2)) ℕ) (x : Fin n2 × Fin n1) :
    x ∈ cutQ Fᵀ ↔ x.swap ∈ cutP F := by
  simp [cutP, cutQ]

theorem cutP_transpose (F : Matrix (Fin (n1 + n2)) (Fin (n1 + n2)) ℕ) :
    cutP Fᵀ = (cutQ F).image Prod.swap := by
  ext x; rw [mem_cutP_transpose, mem_image]
  exact ⟨fun h => ⟨x.swap, h, Prod.swap_swap x⟩, fun ⟨y, hy, hyx⟩ => by rw [← hyx, Prod.swap_swap]; exact hy⟩

theorem cutQ_transpose (F : Matrix (Fin (n1 + n2)) (Fin (n1 + n2)) ℕ) :
    cutQ Fᵀ = (cutP F).image Prod.swap := by
  ext x; rw [mem_cutQ_transpose, mem_image]
  exact ⟨fun h => ⟨x.swap, h, Prod.swap_swap x⟩, fun ⟨y, hy, hyx⟩ => by rw [← hyx, Prod.swap_swap]; exact hy⟩

/-- The conclusion for `Fᵀ` gives the conclusion for `F`. -/
theorem concl_of_transpose {n : ℕ} {F : Matrix (Fin n) (Fin n) ℕ}
    (h : hRatio Fᵀ ≤ cStar ∨ ∃ G ∈ membersOfSize n, ∃ σ τ : Fin n → Fin n, ∃ tr : Bool,
      IsoBy Fᵀ G σ τ tr) :
    hRatio F ≤ cStar ∨ ∃ G ∈ membersOfSize n, ∃ σ τ : Fin n → Fin n, ∃ tr : Bool,
      IsoBy F G σ τ tr := by
  rcases h with h | ⟨G, hG, σ, τ, tr, hσ, hτ, hF⟩
  · left; rwa [hRatio_transpose] at h
  · right
    refine ⟨G, hG, τ, σ, !tr, hτ, hσ, fun i j => ?_⟩
    have := hF j i
    simp only [transpose_apply] at this
    rw [this]; cases tr <;> rfl

/-- The check of a member `G1` (as the side `Z`) against every member `G2` in both orientations,
with `nblk` outside endpoints and the certificates `certs n2` for the joins with a member of
order `n2`. -/
def PJAll (G1 : Matrix (Fin n1) (Fin n1) ℕ) (nblk : ℕ)
    (certs : (m : ℕ) → List (IsoCert (n1 + m))) : Prop :=
  ∀ m < 9, ∀ G2 ∈ membersOfSize m,
    PJClosed G1 G2 nblk (certs m) (pjData G1 G2) ∧ PJClosed G1 G2ᵀ nblk (certs m) (pjData G1 G2ᵀ)

instance (G1 : Matrix (Fin n1) (Fin n1) ℕ) (nblk : ℕ) (certs : (m : ℕ) → List (IsoCert (n1 + m))) :
    Decidable (PJAll G1 nblk certs) := by
  unfold PJAll; infer_instance

/-- **The pair frames in all orientations.** `F` has the member `G1` (side `Z`, either orientation)
on its first `n1` rows and columns and the member `G2` (either orientation) on its last `n2`,
up to permutations of each block. With 2 or 3 cut edges, at most `nblk` endpoints in the second
block, each of degree `≥ 3`, and minimum degree `≥ 2`: if `G1` is checked, then `h(F) ≤ c*` or `F` is
isomorphic to a member. -/
theorem pj_closure_all {G1 : Matrix (Fin n1) (Fin n1) ℕ} {nblk : ℕ}
    {certs : (m : ℕ) → List (IsoCert (n1 + m))} (hall : PJAll G1 nblk certs)
    (G2 : Matrix (Fin n2) (Fin n2) ℕ) (hG2 : G2 ∈ membersOfSize n2)
    (F : Matrix (Fin (n1 + n2)) (Fin (n1 + n2)) ℕ) (h01 : IsZeroOne F) (hC4 : IsC4Free F)
    (σ1 τ1 : Equiv.Perm (Fin n1)) (tr1 : Bool)
    (hZ : ∀ i j, F (Fin.castAdd n2 i) (Fin.castAdd n2 j) =
      if tr1 then G1 (τ1 j) (σ1 i) else G1 (σ1 i) (τ1 j))
    (σ2 τ2 : Equiv.Perm (Fin n2)) (tr2 : Bool)
    (hR : ∀ i j, F (Fin.natAdd n1 i) (Fin.natAdd n1 j) =
      if tr2 then G2 (τ2 j) (σ2 i) else G2 (σ2 i) (τ2 j))
    (hk : (cutP F).card + (cutQ F).card = 2 ∨ (cutP F).card + (cutQ F).card = 3)
    (hnb : ((cutP F).image Prod.snd).card + ((cutQ F).image Prod.fst).card ≤ nblk)
    (hdP : ∀ x ∈ cutP F, 3 ≤ colDeg F (Fin.natAdd n1 x.2))
    (hdQ : ∀ x ∈ cutQ F, 3 ≤ rowDeg F (Fin.natAdd n1 x.1))
    (hr2 : ∀ i, 2 ≤ rowDeg F i) (hc2 : ∀ j, 2 ≤ colDeg F j) :
    hRatio F ≤ cStar ∨ ∃ G ∈ membersOfSize (n1 + n2), ∃ σ τ : Fin (n1 + n2) → Fin (n1 + n2),
      ∃ tr : Bool, IsoBy F G σ τ tr := by
  have hn2 : n2 < 9 := by
    by_contra h; push_neg at h
    obtain ⟨k, rfl⟩ : ∃ k, n2 = k + 9 := ⟨n2 - 9, by omega⟩
    simp [membersOfSize] at hG2
  have hchk := hall n2 hn2 G2 hG2
  cases tr1 with
  | false =>
    cases tr2 with
    | false =>
      exact pj_closure hchk.1 F h01 hC4 σ1 τ1 σ2 τ2 (fun i j => by simpa using hZ i j)
        (fun i j => by simpa using hR i j) hk hnb hdP hdQ hr2 hc2
    | true =>
      exact pj_closure hchk.2 F h01 hC4 σ1 τ1 σ2 τ2 (fun i j => by simpa using hZ i j)
        (fun i j => by simpa using hR i j) hk hnb hdP hdQ hr2 hc2
  | true =>
    apply concl_of_transpose
    have hk' : (cutP Fᵀ).card + (cutQ Fᵀ).card = 2 ∨ (cutP Fᵀ).card + (cutQ Fᵀ).card = 3 := by
      rw [cutP_transpose, cutQ_transpose, card_image_of_injective _ Prod.swap_injective,
        card_image_of_injective _ Prod.swap_injective]; omega
    have hnb' : ((cutP Fᵀ).image Prod.snd).card + ((cutQ Fᵀ).image Prod.fst).card ≤ nblk := by
      rw [cutP_transpose, cutQ_transpose, image_image, image_image]
      have e1 : (Prod.snd ∘ (Prod.swap : Fin n2 × Fin n1 → Fin n1 × Fin n2)) =
          (Prod.fst : Fin n2 × Fin n1 → Fin n2) := rfl
      have e2 : (Prod.fst ∘ (Prod.swap : Fin n1 × Fin n2 → Fin n2 × Fin n1)) =
          (Prod.snd : Fin n1 × Fin n2 → Fin n2) := rfl
      rw [e1, e2]; omega
    have hdP' : ∀ x ∈ cutP Fᵀ, 3 ≤ colDeg Fᵀ (Fin.natAdd n1 x.2) := fun x hx =>
      hdQ x.swap ((mem_cutP_transpose F x).mp hx)
    have hdQ' : ∀ x ∈ cutQ Fᵀ, 3 ≤ rowDeg Fᵀ (Fin.natAdd n1 x.1) := fun x hx =>
      hdP x.swap ((mem_cutQ_transpose F x).mp hx)
    have h01' : IsZeroOne Fᵀ := fun i j => h01 j i
    have hZ' : ∀ i j, Fᵀ (Fin.castAdd n2 i) (Fin.castAdd n2 j) = G1 (τ1 i) (σ1 j) := fun i j => by
      simpa using hZ j i
    cases tr2 with
    | false =>
      exact pj_closure hchk.2 Fᵀ h01' (isC4Free_transpose hC4) τ1 σ1 τ2 σ2 hZ'
        (fun i j => by simpa using hR j i) hk' hnb' hdP' hdQ' hc2 hr2
    | true =>
      exact pj_closure hchk.1 Fᵀ h01' (isC4Free_transpose hC4) τ1 σ1 τ2 σ2 hZ'
        (fun i j => by simpa using hR j i) hk' hnb' hdP' hdQ' hc2 hr2

end PairJoin

end ABW
