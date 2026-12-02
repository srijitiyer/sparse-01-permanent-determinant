import ABWDetStepThread

/-!
# P4\* for `|det|`, part 1: the gadget check without the `C₄` filter

**What the permanent check used.** The permanent's P4\* rule for a real graph (`p4star_rule`,
`ABWClosure4`) uses its `C₄` hypothesis not only for the induction hypothesis: it builds
`frameC4 (frameMat G T S D)`, and the check `CutCheck` runs only over `C₄`-free frames
(`CutCheckD` starts with `frameC4 … →`). So the permanent's checks do not cover the frames of a
graph with a 4-cycle through the cut edges, and cannot be reused as they are.

**The determinant check** `CutCheckZ` is `CutCheck` with the frame filter replaced:
* `ZNoCont`: no containment `N(x) ⊆ N(y)` (`|N(x)| ≥ 2`) with `x` a vertex of `Z` (its whole
  neighbourhood lies in the frame) and `y` any vertex of the frame on the same side (its frame
  neighbourhood is part of its neighbourhood). This follows from `NoContain` in the graph.
* `Cfg.nout ≠ 1`: `nout` counts the edges from the endpoints to the rest of the graph; with
  exactly one such edge it is a bridge. This follows from `¬HasBridge` in the graph.

The check still evaluates the **permanent** gadget (`pmData`, `fastUB`): the determinant gadget is
at most the permanent one (`Cfg.gadgetD_le_gadget`), and the permanent values already close.
`runs/lean_support/p4gadget_det.py` (this frame model) gives, with these filters: `C₆` `0.97416`,
`θ(3,3,3)` `0.98934` (without the bridge filter `1.00074`, attained only with `nout = 1`), every
other admitted member `≤ 0.90880`, `E16` `0.79876`; with permanent values (the gadget evaluated)
the maxima are the same. Without any filter all members except `C₆` (`1.05052`) and `θ(3,3,3)`
(`1.01724`) are `≤ 0.99280`.

* `frame_gadget_le_Z`: soundness of the check.
* `p4star_ruleD`: **the P4\* rule for `|det|` for a real graph**, with `NoContain` and `nout ≠ 1`
  in place of `C₄`-freeness.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

namespace Cut

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The number of edges from the endpoints to the rest of the graph: each endpoint's degree minus
its cut edges and its adjacent endpoints. -/
def Cfg.nout (c : Cfg ι κ) : ℕ :=
  ∑ i ∈ c.OR, (c.dR i - (c.cR i + c.nR i)) + ∑ j ∈ c.OC, (c.dC j - (c.cC j + c.nC j))

/-- Capping the endpoint degrees at 6 keeps `nout ≠ 1`: an endpoint of degree `> 6` alone has
`≥ 3` edges to the rest. -/
theorem Cfg.nout_cap_ne_one (c : Cfg ι κ) (hR : ∀ i ∈ c.OR, c.cR i + c.nR i ≤ 3)
    (hC : ∀ j ∈ c.OC, c.cC j + c.nC j ≤ 3) (h : c.nout ≠ 1) : c.cap.nout ≠ 1 := by
  have hcR : ∀ i, c.cap.cR i = c.cR i := fun _ => rfl
  have hnR : ∀ i, c.cap.nR i = c.nR i := fun _ => rfl
  have hcC : ∀ j, c.cap.cC j = c.cC j := fun _ => rfl
  have hnC : ∀ j, c.cap.nC j = c.nC j := fun _ => rfl
  by_cases hbR : ∃ i ∈ c.OR, 6 < c.dR i
  · obtain ⟨i, hi, hd⟩ := hbR
    have h1 : c.cap.dR i - (c.cap.cR i + c.cap.nR i) ≤
        ∑ i ∈ c.cap.OR, (c.cap.dR i - (c.cap.cR i + c.cap.nR i)) :=
      single_le_sum (f := fun i => c.cap.dR i - (c.cap.cR i + c.cap.nR i))
        (fun _ _ => Nat.zero_le _) hi
    have h2 : c.cap.dR i = 6 := by
      show min (c.dR i) 6 = 6; omega
    have h3 := hR i hi
    unfold Cfg.nout; rw [hcR, hnR, h2] at h1; omega
  by_cases hbC : ∃ j ∈ c.OC, 6 < c.dC j
  · obtain ⟨j, hj, hd⟩ := hbC
    have h1 : c.cap.dC j - (c.cap.cC j + c.cap.nC j) ≤
        ∑ j ∈ c.cap.OC, (c.cap.dC j - (c.cap.cC j + c.cap.nC j)) :=
      single_le_sum (f := fun j => c.cap.dC j - (c.cap.cC j + c.cap.nC j))
        (fun _ _ => Nat.zero_le _) hj
    have h2 : c.cap.dC j = 6 := by
      show min (c.dC j) 6 = 6; omega
    have h3 := hC j hj
    unfold Cfg.nout; rw [hcC, hnC, h2] at h1; omega
  push_neg at hbR hbC
  have e : c.cap.nout = c.nout := by
    unfold Cfg.nout
    congr 1
    · exact sum_congr rfl fun i hi => by
        show min (c.dR i) 6 - (c.cR i + c.nR i) = _
        rw [min_eq_left (hbR i hi)]
    · exact sum_congr rfl fun j hj => by
        show min (c.dC j) 6 - (c.cC j + c.nC j) = _
        rw [min_eq_left (hbC j hj)]
  rw [e]; exact h

section Push

variable {ι' κ' : Type*} [DecidableEq ι'] [DecidableEq κ']

/-- `nout` is invariant under injective reindexing. -/
theorem push_nout {c' : Cfg ι' κ'} {φ : ι' ↪ ι} {χ : κ' ↪ κ} {A : ι → κ → ℕ} {dR : ι → ℕ}
    {dC : κ → ℕ} (hA : ∀ x y, A (φ x) (χ y) = c'.A x y)
    (hdR : ∀ x ∈ c'.OR, dR (φ x) = c'.dR x) (hdC : ∀ y ∈ c'.OC, dC (χ y) = c'.dC y) :
    (c'.push φ χ A dR dC).nout = c'.nout := by
  unfold Cfg.nout
  simp only [Cfg.push, sum_map]
  congr 1
  · refine sum_congr rfl fun x hx => ?_
    have h1 := push_cR (c' := c') (φ := φ) (χ := χ) (A := A) (dR := dR) (dC := dC) hA x
    have h2 := push_nR (c' := c') (φ := φ) (χ := χ) (A := A) (dR := dR) (dC := dC) hA x
    simp only [Cfg.push] at h1 h2
    rw [h1, h2, hdR x hx]
  · refine sum_congr rfl fun y hy => ?_
    have h1 := push_cC (c' := c') (φ := φ) (χ := χ) (A := A) (dR := dR) (dC := dC) hA y
    have h2 := push_nC (c' := c') (φ := φ) (χ := χ) (A := A) (dR := dR) (dC := dC) hA y
    simp only [Cfg.push] at h1 h2
    rw [h1, h2, hdC y hy]

end Push

end Cut

namespace CutGadget

open Cut

/-! ### The frame filter: no containment from a vertex of `Z` -/

/-- **No containment from `Z`** in a frame: a row `x` of `Z` with at least two neighbours has its
neighbourhood in no other row's, and likewise for the columns of `Z`. -/
def ZNoCont {n a b : ℕ} (F : Fin n ⊕ Fin a → Fin n ⊕ Fin b → ℕ) : Prop :=
  (∀ x : Fin n, 2 ≤ (univ.filter fun y => F (.inl x) y ≠ 0).card →
    ∀ y : Fin n ⊕ Fin a, y ≠ .inl x → ¬ ∀ c, F (.inl x) c ≤ F y c) ∧
  (∀ x : Fin n, 2 ≤ (univ.filter fun y => F y (.inl x) ≠ 0).card →
    ∀ y : Fin n ⊕ Fin b, y ≠ .inl x → ¬ ∀ r, F r (.inl x) ≤ F r y)

instance {n a b : ℕ} (F : Fin n ⊕ Fin a → Fin n ⊕ Fin b → ℕ) : Decidable (ZNoCont F) := by
  unfold ZNoCont; infer_instance

/-! ### The check -/

/-- The determinant check for fixed attachment data: if the frame has no containment from `Z`,
every pair of degree tuples in range with `nout ≠ 1` has gadget upper bound `≤ bound`. -/
def CutCheckZD {n a b : ℕ} (G : Matrix (Fin n) (Fin n) ℕ) (bound : ℚ) (T : Fin a → Fin n → Bool)
    (S : Fin b → Fin n → Bool) (L : Multiset (Finset ((Fin n ⊕ Fin a) × (Fin n ⊕ Fin b)) × ℕ))
    (z : Mono) (D : Fin a → Fin b → Bool) : Prop :=
    ZNoCont (frameMat G T S D) →
    ∀ dr : Fin a → Fin 7, (∀ i, max 3 ((frameCfg G T S D (fun _ => 0) (fun _ => 0)).cR (.inr i) +
        (frameCfg G T S D (fun _ => 0) (fun _ => 0)).nR (.inr i)) ≤ dr i) →
    ∀ dc : Fin b → Fin 7, (∀ j, max 3 ((frameCfg G T S D (fun _ => 0) (fun _ => 0)).cC (.inr j) +
        (frameCfg G T S D (fun _ => 0) (fun _ => 0)).nC (.inr j)) ≤ dc j) →
      (frameCfg G T S D (fun i => dr i) (fun j => dc j)).nout ≠ 1 →
      fastUB G T S D (fun i => dr i) (fun j => dc j) L z ≤ bound

instance {n a b : ℕ} (G : Matrix (Fin n) (Fin n) ℕ) (bound : ℚ) (T : Fin a → Fin n → Bool)
    (S : Fin b → Fin n → Bool) (L : Multiset (Finset ((Fin n ⊕ Fin a) × (Fin n ⊕ Fin b)) × ℕ))
    (z : Mono) (D : Fin a → Fin b → Bool) : Decidable (CutCheckZD G bound T S L z D) := by
  unfold CutCheckZD; infer_instance

/-- The determinant check for fixed attachment sets. -/
def CutCheckZTS {n a b : ℕ} (G : Matrix (Fin n) (Fin n) ℕ) (bound : ℚ) (T : Fin a → Fin n → Bool)
    (S : Fin b → Fin n → Bool) (L : Multiset (Finset ((Fin n ⊕ Fin a) × (Fin n ⊕ Fin b)) × ℕ))
    (z : Mono) : Prop :=
  ∀ D : Fin a → Fin b → Bool, CutCheckZD G bound T S L z D

instance {n a b : ℕ} (G : Matrix (Fin n) (Fin n) ℕ) (bound : ℚ) (T : Fin a → Fin n → Bool)
    (S : Fin b → Fin n → Bool) (L : Multiset (Finset ((Fin n ⊕ Fin a) × (Fin n ⊕ Fin b)) × ℕ))
    (z : Mono) : Decidable (CutCheckZTS G bound T S L z) := by
  unfold CutCheckZTS; infer_instance

/-- The determinant check for `a` row endpoints and `b` column endpoints. -/
def CutCheckZAB {n : ℕ} (G : Matrix (Fin n) (Fin n) ℕ) (bound : ℚ) (a b : ℕ) : Prop :=
  ∀ T : Fin a → Fin n → Bool, (∀ i, Small (T i)) →
    ∀ S : Fin b → Fin n → Bool, (∀ j, Small (S j)) →
      ((frameCfg G T S (fun _ _ => false) (fun _ => 0) (fun _ => 0)).edges.card = 2 ∨
        (frameCfg G T S (fun _ _ => false) (fun _ => 0) (fun _ => 0)).edges.card = 3) →
        CutCheckZTS G bound T S (pmData G T S) (zData G T S)

instance {n : ℕ} (G : Matrix (Fin n) (Fin n) ℕ) (bound : ℚ) (a b : ℕ) :
    Decidable (CutCheckZAB G bound a b) := by
  unfold CutCheckZAB; infer_instance

/-- **The determinant P4\* check**: every frame of `G` with at most `nblk` endpoints, each incident
to a cut edge, with 2 or 3 cut edges, no containment from `Z`, endpoint degrees in
`[max(3, c + n), 6]` and `nout ≠ 1`, has (permanent) gadget upper bound `≤ bound`. -/
def CutCheckZ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℕ) (nblk : ℕ) (bound : ℚ) : Prop :=
  ∀ a, a < nblk + 1 → ∀ b, b < nblk + 1 - a → CutCheckZAB G bound a b

instance {n : ℕ} (G : Matrix (Fin n) (Fin n) ℕ) (nblk : ℕ) (bound : ℚ) :
    Decidable (CutCheckZ G nblk bound) := by
  unfold CutCheckZ; infer_instance

/-- **Soundness of the determinant check**: a passed check bounds the gadget value of every frame
in range. -/
theorem frame_gadget_le_Z {n : ℕ} {G : Matrix (Fin n) (Fin n) ℕ} {nblk : ℕ} {bound : ℚ}
    (h : CutCheckZ G nblk bound) {a b : ℕ} (hab : a + b ≤ nblk) (T : Fin a → Fin n → Bool)
    (hT : ∀ i, Small (T i)) (S : Fin b → Fin n → Bool) (hS : ∀ j, Small (S j))
    (D : Fin a → Fin b → Bool) (dr : Fin a → ℕ) (dc : Fin b → ℕ)
    (hk : (frameCfg G T S D dr dc).edges.card = 2 ∨ (frameCfg G T S D dr dc).edges.card = 3)
    (hzn : ZNoCont (frameMat G T S D))
    (hdr : ∀ i, 3 ≤ dr i ∧ (frameCfg G T S D dr dc).cR (.inr i) +
      (frameCfg G T S D dr dc).nR (.inr i) ≤ dr i ∧ dr i ≤ 6)
    (hdc : ∀ j, 3 ≤ dc j ∧ (frameCfg G T S D dr dc).cC (.inr j) +
      (frameCfg G T S D dr dc).nC (.inr j) ≤ dc j ∧ dc j ≤ 6)
    (hnout : (frameCfg G T S D dr dc).nout ≠ 1) :
    (frameCfg G T S D dr dc).gadget ≤ bound := by
  have hc := h a (by omega) b (by omega) T hT S hS
    (by rwa [frameCfg_edges_eq G T S (fun _ _ => false) D _ dr _ dc]) D hzn
    (fun i => ⟨dr i, by have := hdr i; omega⟩)
    (fun i => max_le (hdr i).1 (hdr i).2.1) (fun j => ⟨dc j, by have := hdc j; omega⟩)
    (fun j => max_le (hdc j).1 (hdc j).2.1) hnout
  rw [fastUB_eq] at hc
  calc (frameCfg G T S D dr dc).gadget ≤ (frameUB G T S D dr dc : ℝ) :=
        gadget_le_ub _ (pmFrame G) (fun U _ => pmFrame_eq G T S D dr dc U)
    _ ≤ bound := by exact_mod_cast hc

/-! ### The P4\* rule for `|det|` for a real graph -/

section Rule

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

/-- **The P4\* rule for `|det|` for a real graph.** As `p4star_rule`, with no containment in place
of `C₄`-freeness, and `nout ≠ 1` (no bridge from the endpoints): `H = (RS ∪ RT, CS ∪ CT)` is 0-1,
its side `Z = (RS, CS)` is the matrix `G` (by `zr`, `zc`), `OR`, `OC` are the outside vertices
with cut edges; 2 or 3 cut edges, at most `nblk` endpoints, each of degree `≥ 3`. If every outside
piece `R - V(U)` satisfies the induction hypothesis with a bound `B U ≤ mult U`, and
`CutCheckZ G nblk bound` passes, then `|det H| ≤ bound · c* · Ψ(H)`. -/
theorem p4star_ruleD {n : ℕ} {G : Matrix (Fin n) (Fin n) ℕ} {nblk : ℕ} {bound : ℚ}
    (hchk : CutCheckZ G nblk bound) (A : ι → κ → ℕ) {RS RT OR : Finset ι} {CS CT OC : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) (hOR : OR ⊆ RT) (hOC : OC ⊆ CT)
    (h01 : ∀ i ∈ RS ∪ RT, ∀ j ∈ CS ∪ CT, A i j ≤ 1)
    (hnc : NoContain A (RS ∪ RT) (CS ∪ CT))
    (zr : Fin n ↪ ι) (zc : Fin n ↪ κ) (hzr : RS = univ.map zr) (hzc : CS = univ.map zc)
    (hG : ∀ x y, A (zr x) (zc y) = G x y)
    (hORe : ∀ i ∈ RT, i ∈ OR ↔ ∃ z ∈ CS, A i z ≠ 0)
    (hOCe : ∀ j ∈ CT, j ∈ OC ↔ ∃ z ∈ RS, A z j ≠ 0)
    (hk : (realCfg A RS RT CS CT OR OC).edges.card = 2 ∨
      (realCfg A RS RT CS CT OR OC).edges.card = 3)
    (hnb : OR.card + OC.card ≤ nblk)
    (hdR : ∀ i ∈ OR, 3 ≤ rdeg A (CS ∪ CT) i) (hdC : ∀ j ∈ OC, 3 ≤ cdeg A (RS ∪ RT) j)
    (hbr : (realCfg A RS RT CS CT OR OC).nout ≠ 1)
    (B : Finset (ι × κ) → ℝ)
    (hB : ∀ U ∈ (realCfg A RS RT CS CT OR OC).matchings,
      B U ≤ (realCfg A RS RT CS CT OR OC).mult U)
    (hIH : ∀ U ∈ (realCfg A RS RT CS CT OR OC).matchings,
      IHBoundD A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) (B U)) :
    IHBoundD A (RS ∪ RT) (CS ∪ CT) (bound * cStar) := by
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
  refine Det.cut_rule_gadget A hR hC hOR hOC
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
  have hpush : c.cap.gadgetD = f.gadgetD := by
    rw [hcap]; exact push_gadgetD f φ χ A c.cap.dR c.cap.dC hA hdR' hdC'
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
  -- every column of `H` adjacent to a row of `Z` is in the frame, and conversely for rows
  have e : ∀ x y, frameMat G T S D x y = A (φ x) (χ y) := fun x y => (hA x y).symm
  have hcolsZ : ∀ x : Fin n, ∀ j ∈ CS ∪ CT, A (zr x) j ≠ 0 → ∃ y, χ y = j := by
    intro x j hj hAj
    rcases mem_union.mp hj with hjS | hjT
    · rw [hzc] at hjS
      obtain ⟨y, -, rfl⟩ := mem_map.mp hjS
      exact ⟨.inl y, rfl⟩
    · by_cases hjO : j ∈ OC
      · rw [← map_finsetEmb OC] at hjO
        obtain ⟨k, -, rfl⟩ := mem_map.mp hjO
        exact ⟨.inr k, rfl⟩
      · exact absurd (hCT j hjT hjO (zr x) (by rw [hzr]; exact mem_map_of_mem _ (mem_univ x)))
          hAj
  have hrowsZ : ∀ y : Fin n, ∀ i ∈ RS ∪ RT, A i (zc y) ≠ 0 → ∃ x, φ x = i := by
    intro y i hi hAi
    rcases mem_union.mp hi with hiS | hiT
    · rw [hzr] at hiS
      obtain ⟨x, -, rfl⟩ := mem_map.mp hiS
      exact ⟨.inl x, rfl⟩
    · by_cases hiO : i ∈ OR
      · rw [← map_finsetEmb OR] at hiO
        obtain ⟨k, -, rfl⟩ := mem_map.mp hiO
        exact ⟨.inr k, rfl⟩
      · exact absurd (hRT i hiT hiO (zc y) (by rw [hzc]; exact mem_map_of_mem _ (mem_univ y)))
          hAi
  have hzn : ZNoCont (frameMat G T S D) := by
    refine ⟨fun x hx y hyx hle => ?_, fun x hx y hyx hle => ?_⟩
    · refine hnc.1 (zr x) (hmemR (.inl x)) (φ y) (hmemR y)
        (fun h => hyx (φ.injective (h.symm.trans rfl))) ?_ fun j hj => ?_
      · -- `zr x` has at least two neighbours
        refine hx.trans ?_
        unfold rdeg
        rw [← card_map χ]
        refine card_le_card fun j hj => ?_
        obtain ⟨y', hy', rfl⟩ := mem_map.mp hj
        rw [mem_filter] at hy' ⊢
        have e' : frameMat G T S D (.inl x) y' = A (zr x) (χ y') := e (.inl x) y'
        exact ⟨hmemC y', fun h0 => hy'.2 (e'.trans h0)⟩
      · by_cases hAj : A (zr x) j = 0
        · rw [hAj]; exact Nat.zero_le _
        · obtain ⟨y', rfl⟩ := hcolsZ x j hj hAj
          have := hle y'
          rw [e, e] at this
          exact this
    · refine hnc.2 (zc x) (hmemC (.inl x)) (χ y) (hmemC y)
        (fun h => hyx (χ.injective (h.symm.trans rfl))) ?_ fun i hi => ?_
      · refine hx.trans ?_
        unfold cdeg
        rw [← card_map φ]
        refine card_le_card fun i hi => ?_
        obtain ⟨x', hx', rfl⟩ := mem_map.mp hi
        rw [mem_filter] at hx' ⊢
        have e' : frameMat G T S D x' (.inl x) = A (φ x') (zc x) := e x' (.inl x)
        exact ⟨hmemR x', fun h0 => hx'.2 (e'.trans h0)⟩
      · by_cases hAi : A i (zc x) = 0
        · rw [hAi]; exact Nat.zero_le _
        · obtain ⟨x', rfl⟩ := hrowsZ x i hi hAi
          have := hle x'
          rw [e, e] at this
          exact this
  -- `nout ≠ 1` for the frame
  have hnout : f.nout ≠ 1 := by
    have h1 := push_nout (c' := f) (φ := φ) (χ := χ) (A := A) (dR := c.cap.dR) (dC := c.cap.dC)
      hA hdR' hdC'
    rw [← hcap] at h1
    rw [← h1]
    exact c.nout_cap_ne_one h3R h3C hbr
  have hfg := frame_gadget_le_Z hchk hnb T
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
    D dr dc (by rw [hedges]; exact hk) hzn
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
    hnout
  calc c.gadgetD ≤ c.cap.gadgetD := c.gadgetD_le_cap h3R h3C
    _ = f.gadgetD := hpush
    _ ≤ f.gadget := f.gadgetD_le_gadget
    _ ≤ bound := hfg

end Rule

end CutGadget

end ABW
