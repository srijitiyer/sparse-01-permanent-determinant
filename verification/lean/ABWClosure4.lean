import ABWClosure3
import ABWRulesCut

/-!
# Milestone 6: the P4\* rule for real graphs (closure file)

The gadget of `ABWClosure3` is checked here in the frame form of `ABWRulesCut`, and the checks are
connected to `cut_rule_gadget`, which gives the **P4\* rule lemma for a real graph** (`p4star_rule`).

* **Frames.** A frame is a member `G` together with `a` row endpoints and `b` column endpoints.
  The data are `T i` (the columns of `G` adjacent to row endpoint `i`), `S j` (the rows of `G`
  adjacent to column endpoint `j`), `D` (endpoint adjacencies) and the endpoint degrees. The
  frame matrix is `frameMat`, the configuration `frameCfg`.
* **The check** `CutCheck G nblk bound` quantifies over all frames with `a + b ≤ nblk`, every
  endpoint incident to a cut edge, 2 or 3 cut edges, `C₄`-free, and endpoint degrees `d` with
  `max(3, c + n) ≤ d ≤ 6`. Here `c` counts the cut edges and `n` the adjacent endpoints. The
  quantifiers are over functions, so completeness needs no canonical forms. The lower bound is
  `c + n`, not `c + n + 1` as in `cutgadget_fix.py`, since only `c + n` follows from the graph;
  this changes only `E07`'s maximum (0.8363 to 0.8474).
* **Soundness** (`frame_gadget_le`): a passed check bounds the real gadget value of every frame in
  range (`Mono` upper bounds, `pmL` = `permSub`).
* **`p4star_rule`**: let `H` (0-1, `C₄`-free) have a side `Z ≅ G` and outside endpoints `OR`,
  `OC` (the outside vertices with cut edges). Suppose there are 2 or 3 cut edges, at most `nblk`
  endpoints, and every endpoint has degree ≥ 3. If the outside pieces satisfy the induction
  hypothesis with bounds `B U ≤ mult U`, then `pm(H) ≤ bound · c* · Ψ(H)`. The proof runs
  `cut_rule_gadget`, then `Cfg.gadget_le_cap` (degrees above 6), then `push_gadget` (reindexing
  to the frame), then the check.
-/

open Finset

namespace ABW

namespace CutGadget

/-! ### `Mono` is a commutative monoid; `val` and `q` are multiplicative -/

namespace Mono

instance : One Mono := ⟨Mono.one⟩
instance : Mul Mono := ⟨Mono.mul⟩

theorem mul_def (x y : Mono) : x * y = x.mul y := rfl
theorem one_def : (1 : Mono) = Mono.one := rfl

instance : CommMonoid Mono where
  mul_assoc x y z := by
    simp only [mul_def, Mono.mul, Mono.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  one_mul x := by
    simp only [mul_def, one_def, Mono.mul, Mono.one, one_mul, zero_add]
  mul_one x := by
    simp only [mul_def, one_def, Mono.mul, Mono.one, mul_one, add_zero]
  mul_comm x y := by
    simp only [mul_def, Mono.mul, Mono.mk.injEq]; exact ⟨by ring, by ring, by ring⟩

/-- `val` as a monoid homomorphism. -/
noncomputable def valHom : Mono →* ℝ where
  toFun := Mono.val
  map_one' := val_one
  map_mul' := val_mul

/-- `q` as a monoid homomorphism. -/
def qHom : Mono →* ℚ where
  toFun := Mono.q
  map_one' := rfl
  map_mul' _ _ := rfl

theorem val_prod {α : Type*} (s : Finset α) (f : α → Mono) :
    (∏ x ∈ s, f x).val = ∏ x ∈ s, (f x).val :=
  map_prod valHom f s

theorem q_prod {α : Type*} (s : Finset α) (f : α → Mono) :
    (∏ x ∈ s, f x).q = ∏ x ∈ s, (f x).q :=
  map_prod qHom f s

theorem val_mul' (x y : Mono) : (x * y).val = x.val * y.val := val_mul x y

theorem q_mul' (x y : Mono) : (x * y).q = x.q * y.q := rfl

end Mono

/-! ### The term of a configuration as a monomial -/

open Cut

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- `fac` as a monomial. -/
def facM (used : Bool) (d cc n au : ℕ) : Mono :=
  if used then muInvPowM 1 * (psiInvM d * th0PowM (d - cc - n))
  else psiM (d - (cc + au)) * psiInvM d

theorem facM_val (used : Bool) (d cc n au : ℕ) : (facM used d cc n au).val = fac used d cc n au := by
  unfold facM fac
  split_ifs
  · rw [Mono.val_mul', Mono.val_mul', muInvPowM_val, psiInvM_val, th0PowM_val, pow_one]
  · rw [Mono.val_mul', psiM_val, psiInvM_val]

theorem facM_q (used : Bool) (d cc n au : ℕ) : 0 ≤ (facM used d cc n au).q := by
  unfold facM
  split_ifs
  · rw [Mono.q_mul', Mono.q_mul']
    exact mul_nonneg (by simp [muInvPowM]) (mul_nonneg (psiInvM_q _) (by simp [th0PowM]))
  · rw [Mono.q_mul']; exact mul_nonneg (psiM_q _) (psiInvM_q _)

/-- `mult` as a monomial. -/
def multM (c : Cfg ι κ) (U : Finset (ι × κ)) : Mono :=
  if U = ∅ then (if c.low then cStarM else 1) else hEPowM (max 1 (c.bnd U / 2))

theorem multM_val (c : Cfg ι κ) (U : Finset (ι × κ)) : (multM c U).val = c.mult U := by
  unfold multM Cfg.mult
  split_ifs
  · exact cStarM_val
  · exact Mono.val_one
  · exact hEPowM_val _

theorem multM_q (c : Cfg ι κ) (U : Finset (ι × κ)) : 0 ≤ (multM c U).q := by
  unfold multM
  split_ifs
  · simp only [cStarM, θq]; positivity
  · simp [Mono.one_def, Mono.one]
  · simp only [hEPowM, hEq]; positivity

/-- `(Ψ_Z)⁻¹` as a monomial. -/
def psiZInvM (c : Cfg ι κ) : Mono :=
  muInvPowM (c.ZR.card + c.ZC.card) *
    ((∏ z ∈ c.ZR, psiInvM (c.zdR z)) * ∏ z ∈ c.ZC, psiInvM (c.zdC z))

omit [DecidableEq ι] [DecidableEq κ] in
theorem psiZInvM_val (c : Cfg ι κ) : (psiZInvM c).val = (c.psiZ)⁻¹ := by
  unfold psiZInvM Cfg.psiZ
  rw [Mono.val_mul', Mono.val_mul', Mono.val_prod, Mono.val_prod, muInvPowM_val]
  simp only [psiInvM_val]
  rw [prod_inv_distrib, prod_inv_distrib, mul_inv, mul_inv]

omit [DecidableEq ι] [DecidableEq κ] in
theorem psiZInvM_q (c : Cfg ι κ) : 0 ≤ (psiZInvM c).q := by
  unfold psiZInvM
  rw [Mono.q_mul', Mono.q_mul', Mono.q_prod, Mono.q_prod]
  exact mul_nonneg (by simp [muInvPowM])
    (mul_nonneg (prod_nonneg fun _ _ => psiInvM_q _) (prod_nonneg fun _ _ => psiInvM_q _))

/-- The normalized term of `U` as a monomial, with `P` standing for `pm(Z - V(U))`. -/
def termM (c : Cfg ι κ) (U : Finset (ι × κ)) (P : ℕ) : Mono :=
  natM P * ((∏ i ∈ c.OR, facM (Cfg.usedR U i) (c.dR i) (c.cR i) (c.nR i) (c.auR U i)) *
    ∏ j ∈ c.OC, facM (Cfg.usedC U j) (c.dC j) (c.cC j) (c.nC j) (c.auC U j)) *
    multM c U * psiZInvM c * cStarInvM

theorem termM_val (c : Cfg ι κ) (U : Finset (ι × κ)) :
    (termM c U (c.pmZ U)).val = c.term U / (c.psiZ * cStar) := by
  unfold termM Cfg.term
  rw [Mono.val_mul', Mono.val_mul', Mono.val_mul', Mono.val_mul', Mono.val_mul', Mono.val_prod,
    Mono.val_prod, natM_val, multM_val, psiZInvM_val, cStarInvM_val]
  simp only [facM_val, Cfg.facR, Cfg.facC]
  rw [div_eq_mul_inv, mul_inv]
  ring

theorem termM_q (c : Cfg ι κ) (U : Finset (ι × κ)) (P : ℕ) : 0 ≤ (termM c U P).q := by
  unfold termM
  simp only [Mono.q_mul', Mono.q_prod]
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by simp [natM]) (mul_nonneg
    (prod_nonneg fun _ _ => facM_q _ _ _ _ _) (prod_nonneg fun _ _ => facM_q _ _ _ _ _)))
    (multM_q c U)) (psiZInvM_q c)) ?_
  simp only [cStarInvM, θq]; positivity

/-- **The gadget value is at most the sum of the monomial upper bounds** (with any function `P`
that computes `pm(Z - V(U))` on the matchings). -/
theorem gadget_le_ub (c : Cfg ι κ) (P : Finset (ι × κ) → ℕ)
    (hP : ∀ U ∈ c.matchings, P U = c.pmZ U) :
    c.gadget ≤ ((∑ U ∈ c.matchings, (termM c U (P U)).ub : ℚ) : ℝ) := by
  unfold Cfg.gadget
  rw [div_eq_mul_inv, sum_mul, Rat.cast_sum]
  refine sum_le_sum fun U hU => ?_
  rw [hP U hU, ← div_eq_mul_inv, ← termM_val]
  exact Mono.val_le_ub _ (termM_q c U _)

/-! ### Frames -/

section Frames

variable {n a b : ℕ}

/-- The frame matrix: the member `G`, `a` row endpoints (row endpoint `i` is adjacent to the
columns `z` of `G` with `T i z`), `b` column endpoints (adjacent to the rows `z` with `S j z`), and
the endpoint adjacencies `D`. -/
def frameMat (G : Matrix (Fin n) (Fin n) ℕ) (T : Fin a → Fin n → Bool)
    (S : Fin b → Fin n → Bool) (D : Fin a → Fin b → Bool) : Fin n ⊕ Fin a → Fin n ⊕ Fin b → ℕ
  | .inl r, .inl c => G r c
  | .inl r, .inr j => if S j r then 1 else 0
  | .inr i, .inl c => if T i c then 1 else 0
  | .inr i, .inr j => if D i j then 1 else 0

/-- The frame configuration with endpoint degrees `dr`, `dc`. -/
def frameCfg (G : Matrix (Fin n) (Fin n) ℕ) (T : Fin a → Fin n → Bool) (S : Fin b → Fin n → Bool)
    (D : Fin a → Fin b → Bool) (dr : Fin a → ℕ) (dc : Fin b → ℕ) :
    Cfg (Fin n ⊕ Fin a) (Fin n ⊕ Fin b) :=
  ⟨frameMat G T S D, univ.map Function.Embedding.inl, univ.map Function.Embedding.inl,
    univ.map Function.Embedding.inr, univ.map Function.Embedding.inr,
    Sum.elim (fun _ => 0) dr, Sum.elim (fun _ => 0) dc⟩

/-- The permanent by expansion along a list of rows (zero entries skipped). -/
def pmL (G : Matrix (Fin n) (Fin n) ℕ) : List (Fin n) → Finset (Fin n) → ℕ
  | [], C => if C = ∅ then 1 else 0
  | r :: rs, C => ∑ c ∈ C, if G r c = 0 then 0 else G r c * pmL G rs (C.erase c)

theorem pmL_eq (G : Matrix (Fin n) (Fin n) ℕ) :
    ∀ (rs : List (Fin n)), rs.Nodup → ∀ C : Finset (Fin n), pmL G rs C = permSub G rs.toFinset C
  | [], _, C => by
    simp only [pmL, List.toFinset_nil]
    split_ifs with h
    · rw [h, permSub_empty]
    · rw [permSub_eq_zero_of_card_ne]
      rw [card_empty]; exact fun h' => h (card_eq_zero.mp h'.symm)
  | r :: rs, hnd, C => by
    have hr : r ∉ rs.toFinset := by rw [List.mem_toFinset]; exact (List.nodup_cons.mp hnd).1
    rw [List.toFinset_cons, permSub_row G (mem_insert_self r _), erase_insert hr]
    simp only [pmL]
    refine sum_congr rfl fun c _ => ?_
    rw [pmL_eq G rs (List.nodup_cons.mp hnd).2]
    split_ifs with h
    · rw [h, zero_mul]
    · rfl

/-- `pmL` with a cardinality test first (unbalanced sides have no perfect matching). -/
def pmL' (G : Matrix (Fin n) (Fin n) ℕ) (rs : List (Fin n)) (C : Finset (Fin n)) : ℕ :=
  if rs.length = C.card then pmL G rs C else 0

theorem pmL'_eq (G : Matrix (Fin n) (Fin n) ℕ) (rs : List (Fin n)) (hrs : rs.Nodup)
    (C : Finset (Fin n)) : pmL' G rs C = permSub G rs.toFinset C := by
  unfold pmL'
  split_ifs with h
  · exact pmL_eq G rs hrs C
  · rw [permSub_eq_zero_of_card_ne]
    rwa [List.toFinset_card_of_nodup hrs]

/-- `pm(Z - V(U))` of a frame, computed by `pmL'`. -/
def pmFrame (G : Matrix (Fin n) (Fin n) ℕ) (U : Finset ((Fin n ⊕ Fin a) × (Fin n ⊕ Fin b))) : ℕ :=
  pmL' G ((List.finRange n).filter fun z => (Sum.inl z : Fin n ⊕ Fin a) ∉ U.image Prod.fst)
    (univ.filter fun z => (Sum.inl z : Fin n ⊕ Fin b) ∉ U.image Prod.snd)

theorem pmFrame_eq (G : Matrix (Fin n) (Fin n) ℕ) (T : Fin a → Fin n → Bool)
    (S : Fin b → Fin n → Bool) (D : Fin a → Fin b → Bool) (dr : Fin a → ℕ) (dc : Fin b → ℕ)
    (U : Finset ((Fin n ⊕ Fin a) × (Fin n ⊕ Fin b))) :
    pmFrame G U = (frameCfg G T S D dr dc).pmZ U := by
  have hR : (univ.map Function.Embedding.inl : Finset (Fin n ⊕ Fin a)) \ U.image Prod.fst =
      (univ.filter fun z => (Sum.inl z : Fin n ⊕ Fin a) ∉ U.image Prod.fst).map
        Function.Embedding.inl := by
    ext x
    simp only [mem_sdiff, mem_map, mem_univ, true_and, mem_filter, Function.Embedding.inl_apply]
    constructor
    · rintro ⟨⟨z, rfl⟩, hz⟩; exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, rfl⟩, hz⟩
  have hC : (univ.map Function.Embedding.inl : Finset (Fin n ⊕ Fin b)) \ U.image Prod.snd =
      (univ.filter fun z => (Sum.inl z : Fin n ⊕ Fin b) ∉ U.image Prod.snd).map
        Function.Embedding.inl := by
    ext x
    simp only [mem_sdiff, mem_map, mem_univ, true_and, mem_filter, Function.Embedding.inl_apply]
    constructor
    · rintro ⟨⟨z, rfl⟩, hz⟩; exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, rfl⟩, hz⟩
  have hX : ((List.finRange n).filter fun z => decide ((Sum.inl z : Fin n ⊕ Fin a) ∉
      U.image Prod.fst)).toFinset =
      univ.filter (fun z => (Sum.inl z : Fin n ⊕ Fin a) ∉ U.image Prod.fst) := by
    ext z; simp
  simp only [Cfg.pmZ, frameCfg]
  rw [hR, hC, permSub_map]
  unfold pmFrame
  rw [pmL'_eq G _ ((List.nodup_finRange n).filter _), hX]
  rfl

/-- `C₄`-freeness of a frame: two rows have at most one common neighbour. -/
def frameC4 (F : Fin n ⊕ Fin a → Fin n ⊕ Fin b → ℕ) : Prop :=
  ∀ x₁ x₂ : Fin n ⊕ Fin a, x₁ ≠ x₂ → (univ.filter fun y => F x₁ y ≠ 0 ∧ F x₂ y ≠ 0).card ≤ 1

instance (F : Fin n ⊕ Fin a → Fin n ⊕ Fin b → ℕ) : Decidable (frameC4 F) := by
  unfold frameC4; infer_instance

/-- The rational upper bound of the gadget value of a frame. -/
def frameUB (G : Matrix (Fin n) (Fin n) ℕ) (T : Fin a → Fin n → Bool) (S : Fin b → Fin n → Bool)
    (D : Fin a → Fin b → Bool) (dr : Fin a → ℕ) (dc : Fin b → ℕ) : ℚ :=
  ∑ U ∈ (frameCfg G T S D dr dc).matchings, (termM (frameCfg G T S D dr dc) U (pmFrame G U)).ub

/-- The degree-dependent part of a term: the endpoint factors and `mult`. -/
def termD {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (c : Cfg ι κ) (U : Finset (ι × κ)) :
    Mono :=
  ((∏ i ∈ c.OR, facM (Cfg.usedR U i) (c.dR i) (c.cR i) (c.nR i) (c.auR U i)) *
    ∏ j ∈ c.OC, facM (Cfg.usedC U j) (c.dC j) (c.cC j) (c.nC j) (c.auC U j)) * multM c U

theorem termM_eq {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (c : Cfg ι κ)
    (U : Finset (ι × κ)) (P : ℕ) : termM c U P = natM P * termD c U * (psiZInvM c * cStarInvM) := by
  unfold termM termD
  simp only [mul_assoc]

/-- The matchings of a frame with their permanents (independent of `D` and the degrees). -/
def pmData (G : Matrix (Fin n) (Fin n) ℕ) (T : Fin a → Fin n → Bool) (S : Fin b → Fin n → Bool) :
    Multiset (Finset ((Fin n ⊕ Fin a) × (Fin n ⊕ Fin b)) × ℕ) :=
  (frameCfg G T S (fun _ _ => false) (fun _ => 0) (fun _ => 0)).matchings.val.map
    fun U => (U, pmFrame G U)

/-- `(Ψ_Z c*)⁻¹` of a frame as a monomial (independent of `D` and the degrees). -/
def zData (G : Matrix (Fin n) (Fin n) ℕ) (T : Fin a → Fin n → Bool) (S : Fin b → Fin n → Bool) :
    Mono :=
  psiZInvM (frameCfg G T S (fun _ _ => false) (fun _ => 0) (fun _ => 0)) * cStarInvM

/-- The upper bound of the gadget value from precomputed data. -/
def fastUB (G : Matrix (Fin n) (Fin n) ℕ) (T : Fin a → Fin n → Bool) (S : Fin b → Fin n → Bool)
    (D : Fin a → Fin b → Bool) (dr : Fin a → ℕ) (dc : Fin b → ℕ)
    (L : Multiset (Finset ((Fin n ⊕ Fin a) × (Fin n ⊕ Fin b)) × ℕ)) (z : Mono) : ℚ :=
  (L.map fun p => (natM p.2 * termD (frameCfg G T S D dr dc) p.1 * z).ub).sum

theorem frameCfg_edges_eq (G : Matrix (Fin n) (Fin n) ℕ) (T : Fin a → Fin n → Bool)
    (S : Fin b → Fin n → Bool) (D D' : Fin a → Fin b → Bool) (dr dr' : Fin a → ℕ)
    (dc dc' : Fin b → ℕ) :
    (frameCfg G T S D dr dc).edges = (frameCfg G T S D' dr' dc').edges := by
  simp only [Cfg.edges, frameCfg]
  refine filter_congr fun e he => ?_
  simp only [cutPairs, mem_union, mem_product, mem_map, mem_univ, true_and] at he
  rcases he with ⟨⟨x, hx⟩, ⟨j, hj⟩⟩ | ⟨⟨i, hi⟩, ⟨y, hy⟩⟩
  · rw [← hx, ← hj]; rfl
  · rw [← hi, ← hy]; rfl

theorem frameCfg_psiZInvM_eq (G : Matrix (Fin n) (Fin n) ℕ) (T : Fin a → Fin n → Bool)
    (S : Fin b → Fin n → Bool) (D D' : Fin a → Fin b → Bool) (dr dr' : Fin a → ℕ)
    (dc dc' : Fin b → ℕ) :
    psiZInvM (frameCfg G T S D dr dc) = psiZInvM (frameCfg G T S D' dr' dc') := by
  have hR : ∀ z ∈ (frameCfg G T S D dr dc).ZR,
      (frameCfg G T S D dr dc).zdR z = (frameCfg G T S D' dr' dc').zdR z := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := mem_map.mp hz
    simp only [Cfg.zdR, frameCfg]
    congr 1
    · congr 1; refine filter_congr fun y hy => ?_
      obtain ⟨y', _, rfl⟩ := mem_map.mp hy; rfl
    · congr 1; refine filter_congr fun y hy => ?_
      obtain ⟨y', _, rfl⟩ := mem_map.mp hy; rfl
  have hC : ∀ z ∈ (frameCfg G T S D dr dc).ZC,
      (frameCfg G T S D dr dc).zdC z = (frameCfg G T S D' dr' dc').zdC z := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := mem_map.mp hz
    simp only [Cfg.zdC, frameCfg]
    congr 1
    · congr 1; refine filter_congr fun y hy => ?_
      obtain ⟨y', _, rfl⟩ := mem_map.mp hy; rfl
    · congr 1; refine filter_congr fun y hy => ?_
      obtain ⟨y', _, rfl⟩ := mem_map.mp hy; rfl
  unfold psiZInvM
  rw [prod_congr rfl fun z hz => congrArg psiInvM (hR z hz),
    prod_congr rfl fun z hz => congrArg psiInvM (hC z hz)]
  rfl

theorem fastUB_eq (G : Matrix (Fin n) (Fin n) ℕ) (T : Fin a → Fin n → Bool)
    (S : Fin b → Fin n → Bool) (D : Fin a → Fin b → Bool) (dr : Fin a → ℕ) (dc : Fin b → ℕ) :
    fastUB G T S D dr dc (pmData G T S) (zData G T S) = frameUB G T S D dr dc := by
  have hM : (frameCfg G T S (fun _ _ => false) (fun _ => 0) (fun _ => 0)).matchings =
      (frameCfg G T S D dr dc).matchings := by
    simp only [Cfg.matchings, frameCfg_edges_eq G T S (fun _ _ => false) D _ dr _ dc]
  unfold fastUB pmData zData frameUB
  rw [Multiset.map_map, hM, frameCfg_psiZInvM_eq G T S (fun _ _ => false) D _ dr _ dc,
    sum_eq_multiset_sum]
  congr 1
  refine Multiset.map_congr rfl fun U _ => ?_
  simp only [Function.comp, termM_eq]

end Frames

/-- The check for fixed attachment data: if there are 2 or 3 cut edges and the frame is
`C₄`-free, every pair of degree tuples in range has gadget upper bound `≤ bound`. -/
def CutCheckD {n a b : ℕ} (G : Matrix (Fin n) (Fin n) ℕ) (bound : ℚ) (T : Fin a → Fin n → Bool)
    (S : Fin b → Fin n → Bool) (L : Multiset (Finset ((Fin n ⊕ Fin a) × (Fin n ⊕ Fin b)) × ℕ))
    (z : Mono) (D : Fin a → Fin b → Bool) : Prop :=
    frameC4 (frameMat G T S D) →
    ∀ dr : Fin a → Fin 7, (∀ i, max 3 ((frameCfg G T S D (fun _ => 0) (fun _ => 0)).cR (.inr i) +
        (frameCfg G T S D (fun _ => 0) (fun _ => 0)).nR (.inr i)) ≤ dr i) →
    ∀ dc : Fin b → Fin 7, (∀ j, max 3 ((frameCfg G T S D (fun _ => 0) (fun _ => 0)).cC (.inr j) +
        (frameCfg G T S D (fun _ => 0) (fun _ => 0)).nC (.inr j)) ≤ dc j) →
      fastUB G T S D (fun i => dr i) (fun j => dc j) L z ≤ bound

instance {n a b : ℕ} (G : Matrix (Fin n) (Fin n) ℕ) (bound : ℚ) (T : Fin a → Fin n → Bool)
    (S : Fin b → Fin n → Bool) (L : Multiset (Finset ((Fin n ⊕ Fin a) × (Fin n ⊕ Fin b)) × ℕ))
    (z : Mono) (D : Fin a → Fin b → Bool) : Decidable (CutCheckD G bound T S L z D) := by
  unfold CutCheckD; infer_instance

/-- The check for fixed attachment sets, with the matchings, permanents and `Ψ_Z` precomputed. -/
def CutCheckTS {n a b : ℕ} (G : Matrix (Fin n) (Fin n) ℕ) (bound : ℚ) (T : Fin a → Fin n → Bool)
    (S : Fin b → Fin n → Bool) (L : Multiset (Finset ((Fin n ⊕ Fin a) × (Fin n ⊕ Fin b)) × ℕ))
    (z : Mono) : Prop :=
  ∀ D : Fin a → Fin b → Bool, CutCheckD G bound T S L z D

instance {n a b : ℕ} (G : Matrix (Fin n) (Fin n) ℕ) (bound : ℚ) (T : Fin a → Fin n → Bool)
    (S : Fin b → Fin n → Bool) (L : Multiset (Finset ((Fin n ⊕ Fin a) × (Fin n ⊕ Fin b)) × ℕ))
    (z : Mono) : Decidable (CutCheckTS G bound T S L z) := by
  unfold CutCheckTS; infer_instance

/-- An attachment set of 1 to 3 vertices of the member. -/
def Small {n : ℕ} (f : Fin n → Bool) : Prop := (List.finRange n).countP f ∈ [1, 2, 3]

instance {n : ℕ} (f : Fin n → Bool) : Decidable (Small f) := by unfold Small; infer_instance

theorem small_of_card {n : ℕ} (f : Fin n → Bool) (h1 : 1 ≤ (univ.filter fun z => f z).card)
    (h3 : (univ.filter fun z => f z).card ≤ 3) : Small f := by
  have : (List.finRange n).countP f = (univ.filter fun z => f z).card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
      ((List.nodup_finRange n).filter _)]
    congr 1; ext z; simp
  unfold Small; rw [this]
  interval_cases h : (univ.filter fun z => f z).card <;> simp

/-- The check for `a` row endpoints and `b` column endpoints. -/
def CutCheckAB {n : ℕ} (G : Matrix (Fin n) (Fin n) ℕ) (bound : ℚ) (a b : ℕ) : Prop :=
  ∀ T : Fin a → Fin n → Bool, (∀ i, Small (T i)) →
    ∀ S : Fin b → Fin n → Bool, (∀ j, Small (S j)) →
      ((frameCfg G T S (fun _ _ => false) (fun _ => 0) (fun _ => 0)).edges.card = 2 ∨
        (frameCfg G T S (fun _ _ => false) (fun _ => 0) (fun _ => 0)).edges.card = 3) →
        CutCheckTS G bound T S (pmData G T S) (zData G T S)

instance {n : ℕ} (G : Matrix (Fin n) (Fin n) ℕ) (bound : ℚ) (a b : ℕ) :
    Decidable (CutCheckAB G bound a b) := by
  unfold CutCheckAB; infer_instance

/-- **The check**: every frame of `G` with at most `nblk` endpoints, each incident to a cut edge,
with 2 or 3 cut edges, `C₄`-free, and endpoint degrees in `[max(3, c + n), 6]` has gadget upper
bound `≤ bound`. -/
def CutCheck {n : ℕ} (G : Matrix (Fin n) (Fin n) ℕ) (nblk : ℕ) (bound : ℚ) : Prop :=
  ∀ a, a < nblk + 1 → ∀ b, b < nblk + 1 - a → CutCheckAB G bound a b

instance {n : ℕ} (G : Matrix (Fin n) (Fin n) ℕ) (nblk : ℕ) (bound : ℚ) :
    Decidable (CutCheck G nblk bound) := by
  unfold CutCheck; infer_instance

/-- **Soundness of the check**: a passed check bounds the real gadget value of every frame in
range. -/
theorem frame_gadget_le {n : ℕ} {G : Matrix (Fin n) (Fin n) ℕ} {nblk : ℕ} {bound : ℚ}
    (h : CutCheck G nblk bound) {a b : ℕ} (hab : a + b ≤ nblk) (T : Fin a → Fin n → Bool)
    (hT : ∀ i, Small (T i)) (S : Fin b → Fin n → Bool) (hS : ∀ j, Small (S j))
    (D : Fin a → Fin b → Bool) (dr : Fin a → ℕ) (dc : Fin b → ℕ)
    (hk : (frameCfg G T S D dr dc).edges.card = 2 ∨ (frameCfg G T S D dr dc).edges.card = 3)
    (hc4 : frameC4 (frameMat G T S D))
    (hdr : ∀ i, 3 ≤ dr i ∧ (frameCfg G T S D dr dc).cR (.inr i) +
      (frameCfg G T S D dr dc).nR (.inr i) ≤ dr i ∧ dr i ≤ 6)
    (hdc : ∀ j, 3 ≤ dc j ∧ (frameCfg G T S D dr dc).cC (.inr j) +
      (frameCfg G T S D dr dc).nC (.inr j) ≤ dc j ∧ dc j ≤ 6) :
    (frameCfg G T S D dr dc).gadget ≤ bound := by
  have hc := h a (by omega) b (by omega) T hT S hS
    (by rwa [frameCfg_edges_eq G T S (fun _ _ => false) D _ dr _ dc]) D hc4 (fun i => ⟨dr i, by have := hdr i; omega⟩)
    (fun i => max_le (hdr i).1 (hdr i).2.1) (fun j => ⟨dc j, by have := hdc j; omega⟩)
    (fun j => max_le (hdc j).1 (hdc j).2.1)
  rw [fastUB_eq] at hc
  calc (frameCfg G T S D dr dc).gadget ≤ (frameUB G T S D dr dc : ℝ) :=
        gadget_le_ub _ (pmFrame G) (fun U _ => pmFrame_eq G T S D dr dc U)
    _ ≤ bound := by exact_mod_cast hc

/-! ### The P4\* rule for a real graph -/

section Rule

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The enumeration of a finset by `Fin`. -/
noncomputable def finsetEmb {α : Type*} (s : Finset α) : Fin s.card ↪ α :=
  s.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem map_finsetEmb {α : Type*} (s : Finset α) : univ.map (finsetEmb s) = s := by
  ext x
  simp only [finsetEmb, mem_map, mem_univ, true_and, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
  exact ⟨by rintro ⟨k, rfl⟩; exact (s.equivFin.symm k).2,
    fun hx => ⟨s.equivFin ⟨x, hx⟩, by simp⟩⟩

theorem finsetEmb_mem {α : Type*} (s : Finset α) (k : Fin s.card) : finsetEmb s k ∈ s :=
  (s.equivFin.symm k).2

/-- The embedding `Fin n ⊕ Fin a ↪ ι` of a side and a disjoint set of endpoints. -/
def sumEmb {α : Type*} {n a : ℕ} (z : Fin n ↪ α) (e : Fin a ↪ α)
    (h : ∀ x i, z x ≠ e i) : Fin n ⊕ Fin a ↪ α :=
  ⟨Sum.elim z e, by
    rintro (x | i) (y | j) hxy
    · exact congrArg Sum.inl (z.injective hxy)
    · exact absurd hxy (h x j)
    · exact absurd hxy.symm (h y i)
    · exact congrArg Sum.inr (e.injective hxy)⟩

/-- **The P4\* rule lemma for a real graph.** `H = (RS ∪ RT, CS ∪ CT)` is 0-1 and `C₄`-free, its
side `Z = (RS, CS)` is the member `G` (by `zr`, `zc`), and `OR`, `OC` are the outside vertices
with cut edges. Suppose there are 2 or 3 cut edges, at most `nblk` endpoints, and every endpoint
has degree `≥ 3`. If every outside piece `R - V(U)` satisfies the induction hypothesis with a
bound `B U ≤ mult U`, and `CutCheck G nblk bound` passes, then `pm(H) ≤ bound · c* · Ψ(H)`. -/
theorem p4star_rule {n : ℕ} {G : Matrix (Fin n) (Fin n) ℕ} {nblk : ℕ} {bound : ℚ}
    (hchk : CutCheck G nblk bound) (A : ι → κ → ℕ) {RS RT OR : Finset ι} {CS CT OC : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) (hOR : OR ⊆ RT) (hOC : OC ⊆ CT)
    (h01 : ∀ i ∈ RS ∪ RT, ∀ j ∈ CS ∪ CT, A i j ≤ 1)
    (hC4 : ∀ i₁ ∈ RS ∪ RT, ∀ i₂ ∈ RS ∪ RT, i₁ ≠ i₂ → ∀ j₁ ∈ CS ∪ CT, ∀ j₂ ∈ CS ∪ CT, j₁ ≠ j₂ →
      A i₁ j₁ = 0 ∨ A i₁ j₂ = 0 ∨ A i₂ j₁ = 0 ∨ A i₂ j₂ = 0)
    (zr : Fin n ↪ ι) (zc : Fin n ↪ κ) (hzr : RS = univ.map zr) (hzc : CS = univ.map zc)
    (hG : ∀ x y, A (zr x) (zc y) = G x y)
    (hORe : ∀ i ∈ RT, i ∈ OR ↔ ∃ z ∈ CS, A i z ≠ 0)
    (hOCe : ∀ j ∈ CT, j ∈ OC ↔ ∃ z ∈ RS, A z j ≠ 0)
    (hk : (realCfg A RS RT CS CT OR OC).edges.card = 2 ∨
      (realCfg A RS RT CS CT OR OC).edges.card = 3)
    (hnb : OR.card + OC.card ≤ nblk)
    (hdR : ∀ i ∈ OR, 3 ≤ rdeg A (CS ∪ CT) i) (hdC : ∀ j ∈ OC, 3 ≤ cdeg A (RS ∪ RT) j)
    (B : Finset (ι × κ) → ℝ)
    (hB : ∀ U ∈ (realCfg A RS RT CS CT OR OC).matchings,
      B U ≤ (realCfg A RS RT CS CT OR OC).mult U)
    (hIH : ∀ U ∈ (realCfg A RS RT CS CT OR OC).matchings,
      IHBound A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) (B U)) :
    IHBound A (RS ∪ RT) (CS ∪ CT) (bound * cStar) := by
  set c := realCfg A RS RT CS CT OR OC with hc
  have hRT : ∀ i ∈ RT, i ∉ OR → ∀ z ∈ CS, A i z = 0 := fun i hi hiO z hz => by
    by_contra hA; exact hiO ((hORe i hi).mpr ⟨z, hz, hA⟩)
  have hCT : ∀ j ∈ CT, j ∉ OC → ∀ z ∈ RS, A z j = 0 := fun j hj hjO z hz => by
    by_contra hA; exact hjO ((hOCe j hj).mpr ⟨z, hz, hA⟩)
  have hcutR : ∀ i ∈ OR, ∃ z ∈ CS, A i z ≠ 0 := fun i hi => (hORe i (hOR hi)).mp hi
  have hcutC : ∀ j ∈ OC, ∃ z ∈ RS, A z j ≠ 0 := fun j hj => (hOCe j (hOC hj)).mp hj
  have hk3 : c.edges.card ≤ 3 := by omega
  have h3R : ∀ i ∈ c.OR, c.cR i + c.nR i ≤ 3 := fun i hi =>
    (c.cR_add_nR_le (hR.mono_right hOR) hcutC hi).trans hk3
  have h3C : ∀ j ∈ c.OC, c.cC j + c.nC j ≤ 3 := fun j hj =>
    (c.cC_add_nC_le (hC.mono_right hOC) hcutR hj).trans hk3
  refine cut_rule_gadget A hR hC hOR hOC
    (fun e he => by
      simp only [cutPairs, mem_union, mem_product] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h01 _ (mem_union_left _ h1) _ (mem_union_right _ h2)
      · exact h01 _ (mem_union_right _ h1) _ (mem_union_left _ h2))
    hRT hCT B hB hIH ?_
  -- the frame
  set er := finsetEmb OR with her
  set ec := finsetEmb OC with hec
  have hzer : ∀ x i, zr x ≠ er i := fun x i h => by
    have h1 : zr x ∈ RS := by rw [hzr]; exact mem_map_of_mem _ (mem_univ x)
    have h2 : er i ∈ RT := hOR (finsetEmb_mem OR i)
    exact disjoint_left.mp hR h1 (h ▸ h2)
  have hzec : ∀ y j, zc y ≠ ec j := fun y j h => by
    have h1 : zc y ∈ CS := by rw [hzc]; exact mem_map_of_mem _ (mem_univ y)
    have h2 : ec j ∈ CT := hOC (finsetEmb_mem OC j)
    exact disjoint_left.mp hC h1 (h ▸ h2)
  set φ := sumEmb zr er hzer with hφ
  set χ := sumEmb zc ec hzec with hχ
  set T : Fin OR.card → Fin n → Bool := fun i z => decide (A (er i) (zc z) ≠ 0) with hT
  set S : Fin OC.card → Fin n → Bool := fun j z => decide (A (zr z) (ec j) ≠ 0) with hS
  set D : Fin OR.card → Fin OC.card → Bool := fun i j => decide (A (er i) (ec j) ≠ 0) with hD
  set dr : Fin OR.card → ℕ := fun i => min (rdeg A (CS ∪ CT) (er i)) 6 with hdr
  set dc : Fin OC.card → ℕ := fun j => min (cdeg A (RS ∪ RT) (ec j)) 6 with hdc
  set f := frameCfg G T S D dr dc with hf
  have hmemR : ∀ x, φ x ∈ RS ∪ RT := by
    rintro (x | i)
    · exact mem_union_left _ (by rw [hzr]; exact mem_map_of_mem _ (mem_univ x))
    · exact mem_union_right _ (hOR (finsetEmb_mem OR i))
  have hmemC : ∀ y, χ y ∈ CS ∪ CT := by
    rintro (y | j)
    · exact mem_union_left _ (by rw [hzc]; exact mem_map_of_mem _ (mem_univ y))
    · exact mem_union_right _ (hOC (finsetEmb_mem OC j))
  have h01' : ∀ x y, A (φ x) (χ y) ≤ 1 := fun x y => h01 _ (hmemR x) _ (hmemC y)
  have hA : ∀ x y, A (φ x) (χ y) = f.A x y := by
    rintro (x | i) (y | j)
    · exact hG x y
    · have := h01' (.inl x) (.inr j)
      change A (zr x) (ec j) = if S j x then 1 else 0
      simp only [hS, decide_eq_true_eq]
      change A (zr x) (ec j) ≤ 1 at this
      split_ifs with h <;> omega
    · have := h01' (.inr i) (.inl y)
      change A (er i) (zc y) = if T i y then 1 else 0
      simp only [hT, decide_eq_true_eq]
      change A (er i) (zc y) ≤ 1 at this
      split_ifs with h <;> omega
    · have := h01' (.inr i) (.inr j)
      change A (er i) (ec j) = if D i j then 1 else 0
      simp only [hD, decide_eq_true_eq]
      change A (er i) (ec j) ≤ 1 at this
      split_ifs with h <;> omega
  have hinl : (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin OR.card).trans φ = zr := by
    ext x; rfl
  have hinr : (Function.Embedding.inr : Fin OR.card ↪ Fin n ⊕ Fin OR.card).trans φ = er := by
    ext x; rfl
  have hinlC : (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin OC.card).trans χ = zc := by
    ext x; rfl
  have hinrC : (Function.Embedding.inr : Fin OC.card ↪ Fin n ⊕ Fin OC.card).trans χ = ec := by
    ext x; rfl
  have hcap : c.cap = f.push φ χ A c.cap.dR c.cap.dC := by
    simp only [hc, realCfg, Cfg.cap, Cfg.push, hf, frameCfg, map_map, hinl, hinr, hinlC, hinrC,
      Cfg.mk.injEq]
    exact ⟨trivial, hzr, hzc, (map_finsetEmb OR).symm, (map_finsetEmb OC).symm, trivial, trivial⟩
  have hdR' : ∀ x ∈ f.OR, c.cap.dR (φ x) = f.dR x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    rfl
  have hdC' : ∀ y ∈ f.OC, c.cap.dC (χ y) = f.dC y := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := mem_map.mp hy
    rfl
  have hpush : c.cap.gadget = f.gadget := by
    rw [hcap]; exact push_gadget hA hdR' hdC'
  -- the counts of the frame are those of `H`
  have hcR : ∀ i, f.cR (.inr i) = c.cR (er i) := fun i => by
    rw [← push_cR (φ := φ) (χ := χ) (A := A) (dR := c.cap.dR) (dC := c.cap.dC) hA, ← hcap]; rfl
  have hnR : ∀ i, f.nR (.inr i) = c.nR (er i) := fun i => by
    rw [← push_nR (φ := φ) (χ := χ) (A := A) (dR := c.cap.dR) (dC := c.cap.dC) hA, ← hcap]; rfl
  have hcC : ∀ j, f.cC (.inr j) = c.cC (ec j) := fun j => by
    rw [← push_cC (φ := φ) (χ := χ) (A := A) (dR := c.cap.dR) (dC := c.cap.dC) hA, ← hcap]; rfl
  have hnC : ∀ j, f.nC (.inr j) = c.nC (ec j) := fun j => by
    rw [← push_nC (φ := φ) (χ := χ) (A := A) (dR := c.cap.dR) (dC := c.cap.dC) hA, ← hcap]; rfl
  have hedges : f.edges.card = c.edges.card := by
    have := push_edges f φ χ A c.cap.dR c.cap.dC hA
    rw [← hcap] at this
    change c.edges = _ at this
    rw [this, card_map]
  have hTcard : ∀ i, (univ.filter fun z => T i z).card = f.cR (.inr i) := fun i => by
    change _ = ((univ.map Function.Embedding.inl).filter fun y => f.A (.inr i) y ≠ 0).card
    rw [card_filter_map']
    congr 1; ext z
    simp only [mem_filter, mem_univ, true_and]
    change _ ↔ (if T i z then 1 else 0) ≠ 0
    split_ifs with h <;> simp [h]
  have hScard : ∀ j, (univ.filter fun z => S j z).card = f.cC (.inr j) := fun j => by
    change _ = ((univ.map Function.Embedding.inl).filter fun x => f.A x (.inr j) ≠ 0).card
    rw [card_filter_map']
    congr 1; ext z
    simp only [mem_filter, mem_univ, true_and]
    change _ ↔ (if S j z then 1 else 0) ≠ 0
    split_ifs with h <;> simp [h]
  have hc4 : frameC4 (frameMat G T S D) := by
    intro x₁ x₂ hne
    rw [← not_lt]
    intro hgt
    obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ := one_lt_card.mp hgt
    simp only [mem_filter, mem_univ, true_and] at hy₁ hy₂
    have e : ∀ x y, frameMat G T S D x y = A (φ x) (χ y) := fun x y => (hA x y).symm
    rw [e, e] at hy₁ hy₂
    rcases hC4 (φ x₁) (hmemR x₁) (φ x₂) (hmemR x₂) (φ.injective.ne hne) (χ y₁) (hmemC y₁)
      (χ y₂) (hmemC y₂) (χ.injective.ne hy) with h | h | h | h
    · exact hy₁.1 h
    · exact hy₂.1 h
    · exact hy₁.2 h
    · exact hy₂.2 h
  have hfg := frame_gadget_le hchk hnb T
    (fun i => by
      have h3 := h3R (er i) (finsetEmb_mem OR i)
      obtain ⟨z, hz, hA⟩ := hcutR (er i) (finsetEmb_mem OR i)
      have h1 : 1 ≤ c.cR (er i) := card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, hA⟩⟩
      exact small_of_card _ (by rw [hTcard, hcR]; exact h1) (by rw [hTcard, hcR]; omega))
    S
    (fun j => by
      have h3 := h3C (ec j) (finsetEmb_mem OC j)
      obtain ⟨z, hz, hA⟩ := hcutC (ec j) (finsetEmb_mem OC j)
      have h1 : 1 ≤ c.cC (ec j) := card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, hA⟩⟩
      exact small_of_card _ (by rw [hScard, hcC]; exact h1) (by rw [hScard, hcC]; omega))
    D dr dc (by rw [hedges]; exact hk) hc4
    (fun i => by
      rw [hcR, hnR]
      have h3 := h3R (er i) (finsetEmb_mem OR i)
      have hd := hdR (er i) (finsetEmb_mem OR i)
      simp only [hdr]
      omega)
    (fun j => by
      rw [hcC, hnC]
      have h3 := h3C (ec j) (finsetEmb_mem OC j)
      have hd := hdC (ec j) (finsetEmb_mem OC j)
      simp only [hdc]
      omega)
  calc c.gadget ≤ c.cap.gadget := c.gadget_le_cap h3R h3C
    _ = f.gadget := hpush
    _ ≤ bound := hfg

/-- **The P4\* rule lemma, transposed orientation**: the side is `Gᵀ` (`A (zr x) (zc y) = G y x`).
It follows from `p4star_rule` for the transposed graph, since the gadget value is invariant
under transposition (`transpose_gadget`). -/
theorem p4star_rule_transpose {n : ℕ} {G : Matrix (Fin n) (Fin n) ℕ} {nblk : ℕ} {bound : ℚ}
    (hchk : CutCheck G nblk bound) (A : ι → κ → ℕ) {RS RT OR : Finset ι} {CS CT OC : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) (hOR : OR ⊆ RT) (hOC : OC ⊆ CT)
    (h01 : ∀ i ∈ RS ∪ RT, ∀ j ∈ CS ∪ CT, A i j ≤ 1)
    (hC4 : ∀ i₁ ∈ RS ∪ RT, ∀ i₂ ∈ RS ∪ RT, i₁ ≠ i₂ → ∀ j₁ ∈ CS ∪ CT, ∀ j₂ ∈ CS ∪ CT, j₁ ≠ j₂ →
      A i₁ j₁ = 0 ∨ A i₁ j₂ = 0 ∨ A i₂ j₁ = 0 ∨ A i₂ j₂ = 0)
    (zr : Fin n ↪ ι) (zc : Fin n ↪ κ) (hzr : RS = univ.map zr) (hzc : CS = univ.map zc)
    (hG : ∀ x y, A (zr x) (zc y) = G y x)
    (hORe : ∀ i ∈ RT, i ∈ OR ↔ ∃ z ∈ CS, A i z ≠ 0)
    (hOCe : ∀ j ∈ CT, j ∈ OC ↔ ∃ z ∈ RS, A z j ≠ 0)
    (hk : (realCfg A RS RT CS CT OR OC).edges.card = 2 ∨
      (realCfg A RS RT CS CT OR OC).edges.card = 3)
    (hnb : OR.card + OC.card ≤ nblk)
    (hdR : ∀ i ∈ OR, 3 ≤ rdeg A (CS ∪ CT) i) (hdC : ∀ j ∈ OC, 3 ≤ cdeg A (RS ∪ RT) j)
    (B : Finset (ι × κ) → ℝ)
    (hB : ∀ U ∈ (realCfg A RS RT CS CT OR OC).matchings,
      B U ≤ (realCfg A RS RT CS CT OR OC).mult U)
    (hIH : ∀ U ∈ (realCfg A RS RT CS CT OR OC).matchings,
      IHBound A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) (B U)) :
    IHBound A (RS ∪ RT) (CS ∪ CT) (bound * cStar) := by
  set c := realCfg A RS RT CS CT OR OC with hc
  have hct : realCfg (fun j i => A i j) CS CT RS RT OC OR = c.transpose := rfl
  have hsw : ∀ U : Finset (ι × κ), (U.map swapEmb).map swapEmb = U := fun U => by
    rw [map_map]; convert map_refl (s := U)
  have h := p4star_rule hchk (fun j i => A i j) (RS := CS) (RT := CT) (OR := OC) (CS := RS)
    (CT := RT) (OC := OR) hC hR hOC hOR (fun j hj i hi => h01 i hi j hj)
    (fun j₁ hj₁ j₂ hj₂ hj i₁ hi₁ i₂ hi₂ hi => by
      rcases hC4 i₁ hi₁ i₂ hi₂ hi j₁ hj₁ j₂ hj₂ hj with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h)))
    zc zr hzc hzr (fun x y => hG y x) hOCe hORe
    (by rw [hct, transpose_edges, card_map]; exact hk) (by omega) hdC hdR
    (fun U' => B (U'.map swapEmb))
    (by
      rw [hct, transpose_matchings]
      intro U' hU'
      obtain ⟨U, hU, rfl⟩ := mem_map.mp hU'
      simp only [Function.Embedding.coeFn_mk]
      rw [hsw, transpose_mult]
      exact hB U hU)
    (by
      rw [hct, transpose_matchings]
      intro U' hU'
      obtain ⟨U, hU, rfl⟩ := mem_map.mp hU'
      simp only [Function.Embedding.coeFn_mk]
      rw [hsw, image_fst_swap, image_snd_swap]
      exact IHBound_transpose.mpr (hIH U hU))
  rw [union_comm CS, union_comm RS] at h
  rw [union_comm CS, union_comm RS]
  exact IHBound_transpose.mp h

end Rule

end CutGadget

end ABW
