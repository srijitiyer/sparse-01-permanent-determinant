import ABWRulesC

/-!
# The P4\* rule in graph terms (Milestone 6)

The gadget of `ABWClosure3` restated for an arbitrary cut configuration, so that it can be
connected to `cut_rule` for a real graph.

A **cut configuration** `Cfg` consists of a 0-1 weight matrix `A`, the exceptional side
`Z = (ZR, ZC)`, the outside endpoints `OR` (rows) and `OC` (columns), and the degrees `dR`, `dC` of
the endpoints in `H`. For a matching `U` of cut edges (`matchings`), an endpoint contributes

* `fac` (unused): `ψ(d - c - au)/ψ(d)`; it loses its `c` cut edges and its `au` edges to used
  endpoints;
* `fac` (used): `μ⁻¹ ψ(d)⁻¹ θ₀^{d - c - n}`, where `n` counts its adjacent endpoints; its other
  outside neighbours lose an edge each (`r ≤ θ₀`).

`mult U` is the bound of `R - O_U`: the class bound of `R` if `U = ∅`, otherwise
`hE^{max(1, ⌊bnd/2⌋)}`. The gadget value is `Σ_U pm(Z - V(U)) ∏ fac · mult U / (Ψ_Z c*)`, where
`Ψ_Z = μ^{|Z|} ∏_{z ∈ Z} ψ(deg_H z)`.

Main results:
* `rows_bound` and `psi_out_le`: `Ψ(R - O_U) ≤ Ψ_R^H ∏ fac`, where `Ψ_R^H` uses the degrees in `H`;
* `cut_rule_gadget`: **the P4\* rule for a real graph**. Let `H` be split into `Z` and `R`, with
  `OR`, `OC` the endpoints in `R`. Suppose the outside pieces satisfy the induction hypothesis
  with bounds `B U ≤ mult U`, and the gadget value is `≤ β`. Then `pm(H) ≤ β c* Ψ(H)`;
* `Cfg.gadget_le_cap`: endpoint degrees above 6 can be replaced by 6. A used endpoint loses
  `θ₀²` per extra degree and gains at most `hE` (`θ₀² hE < 1`); an unused one is unchanged;
* `Cfg.gadget_map`: the gadget value is invariant under injective reindexing, so it can be
  computed on a finite frame.
-/

open Finset

namespace ABW

namespace Cut

/-! ### Two facts about `ψ` -/

/-- Losing `ℓ ≤ d` edges changes `ψ` by at most `θ₀^ℓ`. -/
theorem ψ_sub_le {d ℓ : ℕ} (h : ℓ ≤ d) : ψ (d - ℓ) ≤ ψ d * θ₀ ^ ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have h1 : 1 ≤ d - ℓ := by omega
    rw [show d - (ℓ + 1) = d - ℓ - 1 by omega, ψ_pred h1, pow_succ]
    have hr := r_le_θ₀ (d - ℓ)
    have hψ := ψ_pos (d - ℓ)
    have ih' := ih (by omega)
    calc r (d - ℓ) * ψ (d - ℓ) ≤ θ₀ * (ψ d * θ₀ ^ ℓ) := mul_le_mul hr ih' hψ.le θ₀_pos.le
      _ = ψ d * (θ₀ ^ ℓ * θ₀) := by ring

/-- For `d ≥ 3`, `ψ(d)⁻¹ = θ₀^{d-3}`. -/
theorem ψ_inv_of_ge {d : ℕ} (h : 3 ≤ d) : (ψ d)⁻¹ = θ₀ ^ (d - 3) := by
  unfold ψ
  split_ifs with h'
  · have : d = 3 := by omega
    subst this; simp
  · rw [inv_inv]

/-- `ψ(d - s)/ψ(d) = θ₀^s` when `d - s ≥ 3`. -/
theorem ψ_sub_div_of_ge {d s : ℕ} (h : s + 3 ≤ d) : ψ (d - s) * (ψ d)⁻¹ = θ₀ ^ s := by
  have h1 : (ψ (d - s))⁻¹ = θ₀ ^ (d - s - 3) := ψ_inv_of_ge (by omega)
  have h2 : ψ (d - s) = (θ₀ ^ (d - s - 3))⁻¹ := by rw [← h1, inv_inv]
  rw [ψ_inv_of_ge (by omega : 3 ≤ d), h2, show d - 3 = s + (d - s - 3) by omega, pow_add]
  have := θ₀_pos
  field_simp

theorem θ₀_sq_mul_hE_le_one : θ₀ ^ 2 * hE ≤ 1 := by
  have h := θ₀_le
  have h0 := θ₀_pos
  calc θ₀ ^ 2 * hE ≤ (0.8945098943 : ℝ) ^ 2 * hE := by
        apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0.le h 2) (by norm_num [hE])
    _ ≤ 1 := by norm_num [hE]

theorem one_le_hE : 1 ≤ hE := by norm_num [hE]

/-! ### Cut configurations -/

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- A cut configuration: the matrix, the side `Z = (ZR, ZC)`, the outside endpoints `OR`, `OC`,
and the degrees `dR`, `dC` of the endpoints in `H`. -/
structure Cfg (ι κ : Type*) where
  A : ι → κ → ℕ
  ZR : Finset ι
  ZC : Finset κ
  OR : Finset ι
  OC : Finset κ
  dR : ι → ℕ
  dC : κ → ℕ

/-- The factor of an endpoint of degree `d` with `cc` cut edges, `n` adjacent endpoints and `au`
adjacent used endpoints: `μ⁻¹ ψ(d)⁻¹ θ₀^{d - cc - n}` if it is used, `ψ(d - cc - au)/ψ(d)` if not. -/
noncomputable def fac (used : Bool) (d cc n au : ℕ) : ℝ :=
  if used then μ⁻¹ * ((ψ d)⁻¹ * θ₀ ^ (d - cc - n)) else ψ (d - (cc + au)) * (ψ d)⁻¹

/-- The boundary edges of an endpoint: `d - cc - au` if used, its `cc` cut edges if not. -/
def bndPart (used : Bool) (d cc au : ℕ) : ℕ := if used then d - cc - au else cc

namespace Cfg

variable (c : Cfg ι κ)

/-- The cut edges (between `Z` and the endpoints). -/
def edges : Finset (ι × κ) := (cutPairs c.ZR c.OR c.ZC c.OC).filter fun e => c.A e.1 e.2 ≠ 0

/-- The matchings of cut edges. -/
def matchings : Finset (Finset (ι × κ)) := c.edges.powerset.filter IsMatching

/-- Cut edges of a row endpoint. -/
def cR (i : ι) : ℕ := (c.ZC.filter fun z => c.A i z ≠ 0).card
/-- Adjacent column endpoints of a row endpoint. -/
def nR (i : ι) : ℕ := (c.OC.filter fun j => c.A i j ≠ 0).card
/-- Adjacent used column endpoints of a row endpoint. -/
def auR (U : Finset (ι × κ)) (i : ι) : ℕ :=
  (c.OC.filter fun j => j ∈ U.image Prod.snd ∧ c.A i j ≠ 0).card
/-- Cut edges of a column endpoint. -/
def cC (j : κ) : ℕ := (c.ZR.filter fun z => c.A z j ≠ 0).card
/-- Adjacent row endpoints of a column endpoint. -/
def nC (j : κ) : ℕ := (c.OR.filter fun i => c.A i j ≠ 0).card
/-- Adjacent used row endpoints of a column endpoint. -/
def auC (U : Finset (ι × κ)) (j : κ) : ℕ :=
  (c.OR.filter fun i => i ∈ U.image Prod.fst ∧ c.A i j ≠ 0).card

/-- A row is used by `U`. -/
def usedR (U : Finset (ι × κ)) (i : ι) : Bool := decide (i ∈ U.image Prod.fst)
/-- A column is used by `U`. -/
def usedC (U : Finset (ι × κ)) (j : κ) : Bool := decide (j ∈ U.image Prod.snd)

/-- The factor of a row endpoint. -/
noncomputable def facR (U : Finset (ι × κ)) (i : ι) : ℝ :=
  fac (usedR U i) (c.dR i) (c.cR i) (c.nR i) (c.auR U i)
/-- The factor of a column endpoint. -/
noncomputable def facC (U : Finset (ι × κ)) (j : κ) : ℝ :=
  fac (usedC U j) (c.dC j) (c.cC j) (c.nC j) (c.auC U j)

/-- `bnd`: edges from `R - O_U` to `O_U` plus the unused endpoints' cut edges. -/
def bnd (U : Finset (ι × κ)) : ℕ :=
  ∑ i ∈ c.OR, bndPart (usedR U i) (c.dR i) (c.cR i) (c.auR U i) +
    ∑ j ∈ c.OC, bndPart (usedC U j) (c.dC j) (c.cC j) (c.auC U j)

/-- Some endpoint drops to degree `≤ 2` when all cut edges are removed. -/
def low : Prop := (∃ i ∈ c.OR, c.dR i - c.cR i ≤ 2) ∨ ∃ j ∈ c.OC, c.dC j - c.cC j ≤ 2

instance : Decidable c.low := by unfold low; infer_instance

/-- The bound of `R - O_U`. -/
noncomputable def mult (U : Finset (ι × κ)) : ℝ :=
  if U = ∅ then (if c.low then cStar else 1) else hE ^ max 1 (c.bnd U / 2)

/-- The degree in `H` of a row of `Z` (its neighbours lie in `ZC ∪ OC`). -/
def zdR (z : ι) : ℕ := (c.ZC.filter fun y => c.A z y ≠ 0).card + (c.OC.filter fun y => c.A z y ≠ 0).card
/-- The degree in `H` of a column of `Z`. -/
def zdC (z : κ) : ℕ := (c.ZR.filter fun x => c.A x z ≠ 0).card + (c.OR.filter fun x => c.A x z ≠ 0).card

/-- `Ψ_Z = μ^{|Z|} ∏_{z ∈ Z} ψ(deg_H z)`. -/
noncomputable def psiZ : ℝ :=
  μ ^ (c.ZR.card + c.ZC.card) * ((∏ z ∈ c.ZR, ψ (c.zdR z)) * ∏ z ∈ c.ZC, ψ (c.zdC z))

/-- `pm(Z - V(U))`. -/
def pmZ (U : Finset (ι × κ)) : ℕ := permSub c.A (c.ZR \ U.image Prod.fst) (c.ZC \ U.image Prod.snd)

/-- The term of `U` (not yet normalized). -/
noncomputable def term (U : Finset (ι × κ)) : ℝ :=
  (c.pmZ U : ℝ) * ((∏ i ∈ c.OR, c.facR U i) * ∏ j ∈ c.OC, c.facC U j) * c.mult U

/-- **The gadget value** `Σ_U pm(Z - V(U)) ∏ fac · mult U / (Ψ_Z c*)`. -/
noncomputable def gadget : ℝ := (∑ U ∈ c.matchings, c.term U) / (c.psiZ * cStar)

end Cfg

/-! ### The outside potential -/

/-- **The row half of the outside bound.** The rows `RT` lie outside `Z`, and `OR ⊆ RT` are the
row endpoints. The columns split into `CS` (in `Z`) and `CT` (outside), with `OC ⊆ CT` the
column endpoints. `X` and `Y` are the used rows and columns. Deleting them, the rows keep
`μ ψ(d_H)` each, times the factor of each endpoint (used or not). A non-endpoint row loses
`ℓ` edges (to used column endpoints), which costs at most `θ₀^ℓ`. -/
theorem rows_bound (A : ι → κ → ℕ) {RT OR X : Finset ι} {CS CT OC Y : Finset κ}
    (hC : Disjoint CS CT) (hOR : OR ⊆ RT) (hOC : OC ⊆ CT)
    (hRT : ∀ i ∈ RT, i ∉ OR → ∀ z ∈ CS, A i z = 0)
    (hX : ∀ i ∈ X, i ∈ RT → i ∈ OR) (hY : ∀ j ∈ Y, j ∈ CT → j ∈ OC) :
    μ ^ (RT \ X).card * ∏ i ∈ RT \ X, ψ (rdeg A (CT \ Y) i) ≤
      μ ^ RT.card * (∏ i ∈ RT, ψ (rdeg A (CS ∪ CT) i)) *
        ((∏ i ∈ OR, if i ∈ X then μ⁻¹ * (ψ (rdeg A (CS ∪ CT) i))⁻¹ else
            ψ (rdeg A (CS ∪ CT) i - ((CS.filter fun z => A i z ≠ 0).card +
              (OC.filter fun j => j ∈ Y ∧ A i j ≠ 0).card)) * (ψ (rdeg A (CS ∪ CT) i))⁻¹) *
          θ₀ ^ (∑ i ∈ RT \ OR, (OC.filter fun j => j ∈ Y ∧ A i j ≠ 0).card)) := by
  set dH : ι → ℕ := fun i => rdeg A (CS ∪ CT) i with hdHd
  set L : ι → ℕ := fun i => (OC.filter fun j => j ∈ Y ∧ A i j ≠ 0).card with hLd
  set cs : ι → ℕ := fun i => (CS.filter fun z => A i z ≠ 0).card with hcsd
  have hdeg : ∀ i, rdeg A (CT \ Y) i + L i = rdeg A CT i := by
    intro i
    have e1 : (CT \ Y).filter (fun j => A i j ≠ 0) =
        (CT.filter fun j => A i j ≠ 0).filter (fun j => ¬ j ∈ Y) := by
      ext j; simp only [mem_filter, mem_sdiff]; tauto
    have e2 : OC.filter (fun j => j ∈ Y ∧ A i j ≠ 0) =
        (CT.filter fun j => A i j ≠ 0).filter (fun j => j ∈ Y) := by
      ext j; simp only [mem_filter]; constructor
      · rintro ⟨hj, hjY, hA⟩; exact ⟨⟨hOC hj, hA⟩, hjY⟩
      · rintro ⟨⟨hj, hA⟩, hjY⟩; exact ⟨hY j hjY hj, hjY, hA⟩
    simp only [hLd, rdeg]
    rw [e1, e2, add_comm, filter_card_add_filter_neg_card_eq_card]
  have hdH : ∀ i, dH i = cs i + rdeg A CT i := fun i => rdeg_union_disj A hC i
  have hcs0 : ∀ i ∈ RT, i ∉ OR → cs i = 0 := by
    intro i hi hiO
    simp only [hcsd, card_eq_zero, filter_eq_empty_iff]
    intro z hz hA; exact hA (hRT i hi hiO z hz)
  set Ox := OR.filter (· ∈ X) with hOx
  set On := OR.filter (fun i => ¬ i ∈ X) with hOn
  set Rn := RT \ OR with hRn
  have hsplit : RT \ X = On ∪ Rn := by
    ext i; simp only [hOn, hRn, mem_sdiff, mem_union, mem_filter]
    constructor
    · rintro ⟨hi, hiX⟩
      by_cases hiO : i ∈ OR
      · exact Or.inl ⟨hiO, hiX⟩
      · exact Or.inr ⟨hi, hiO⟩
    · rintro (⟨hiO, hiX⟩ | ⟨hi, hiO⟩)
      · exact ⟨hOR hiO, hiX⟩
      · exact ⟨hi, fun hiX => hiO (hX i hiX hi)⟩
  have hdisj : Disjoint On Rn := by
    rw [disjoint_left]; intro i hi hi'
    exact (mem_sdiff.mp hi').2 (mem_filter.mp hi).1
  have hcardX : (RT \ X).card = On.card + Rn.card := by
    rw [hsplit, card_union_of_disjoint hdisj]
  have hcardRT : RT.card = Ox.card + On.card + Rn.card := by
    rw [hOx, hOn, filter_card_add_filter_neg_card_eq_card, hRn, card_sdiff hOR]
    have := card_le_card hOR; omega
  -- the products
  have hLHS : ∏ i ∈ RT \ X, ψ (rdeg A (CT \ Y) i) =
      (∏ i ∈ On, ψ (dH i - (cs i + L i))) * ∏ i ∈ Rn, ψ (dH i - L i) := by
    rw [hsplit, prod_union hdisj]
    congr 1
    · refine prod_congr rfl fun i hi => ?_
      have := hdeg i; have := hdH i
      congr 1; omega
    · refine prod_congr rfl fun i hi => ?_
      have hi' := mem_sdiff.mp hi
      have := hdeg i; have := hdH i; have := hcs0 i hi'.1 hi'.2
      congr 1; omega
  have hRTprod : ∏ i ∈ RT, ψ (dH i) =
      (∏ i ∈ Ox, ψ (dH i)) * (∏ i ∈ On, ψ (dH i)) * ∏ i ∈ Rn, ψ (dH i) := by
    rw [← prod_sdiff hOR, prod_filter_mul_prod_filter_not, hRn]; ring
  have hite : (∏ i ∈ OR, if i ∈ X then μ⁻¹ * (ψ (dH i))⁻¹ else
      ψ (dH i - (cs i + L i)) * (ψ (dH i))⁻¹) =
      (μ⁻¹ ^ Ox.card * (∏ i ∈ Ox, ψ (dH i))⁻¹) *
        ((∏ i ∈ On, ψ (dH i - (cs i + L i))) * (∏ i ∈ On, ψ (dH i))⁻¹) := by
    rw [prod_ite, prod_mul_distrib, prod_const, prod_inv_distrib, prod_mul_distrib,
      prod_inv_distrib]
  have hT : θ₀ ^ (∑ i ∈ Rn, L i) = ∏ i ∈ Rn, θ₀ ^ L i := (prod_pow_eq_pow_sum _ _ _).symm
  have hle : ∏ i ∈ Rn, ψ (dH i - L i) ≤ (∏ i ∈ Rn, ψ (dH i)) * ∏ i ∈ Rn, θ₀ ^ L i := by
    rw [← prod_mul_distrib]
    refine prod_le_prod (fun i _ => (ψ_pos _).le) fun i hi => ?_
    have hi' := mem_sdiff.mp hi
    have := hdeg i; have := hdH i
    exact ψ_sub_le (by omega)
  change μ ^ (RT \ X).card * ∏ i ∈ RT \ X, ψ (rdeg A (CT \ Y) i) ≤
      μ ^ RT.card * (∏ i ∈ RT, ψ (dH i)) *
        ((∏ i ∈ OR, if i ∈ X then μ⁻¹ * (ψ (dH i))⁻¹ else
            ψ (dH i - (cs i + L i)) * (ψ (dH i))⁻¹) * θ₀ ^ (∑ i ∈ Rn, L i))
  rw [hLHS, hRTprod, hite, hT, hcardX, hcardRT]
  have hμ := μ_pos
  have hP : 0 < ∏ i ∈ Ox, ψ (dH i) := prod_pos fun i _ => ψ_pos _
  have hQ : 0 < ∏ i ∈ On, ψ (dH i) := prod_pos fun i _ => ψ_pos _
  have hW : 0 ≤ ∏ i ∈ On, ψ (dH i - (cs i + L i)) := (prod_pos fun i _ => ψ_pos _).le
  calc μ ^ (On.card + Rn.card) * ((∏ i ∈ On, ψ (dH i - (cs i + L i))) * ∏ i ∈ Rn, ψ (dH i - L i))
      ≤ μ ^ (On.card + Rn.card) * ((∏ i ∈ On, ψ (dH i - (cs i + L i))) *
          ((∏ i ∈ Rn, ψ (dH i)) * ∏ i ∈ Rn, θ₀ ^ L i)) := by gcongr
    _ = _ := by
        rw [pow_add, pow_add, inv_pow]
        field_simp
        ring

/-- Double counting of the pairs in a relation. -/
theorem sum_card_filter_comm {α β : Type*} (s : Finset α) (t : Finset β) (r : α → β → Prop)
    [∀ a b, Decidable (r a b)] :
    ∑ b ∈ t, (s.filter fun a => r a b).card = ∑ a ∈ s, (t.filter fun b => r a b).card := by
  simp only [card_filter]
  exact sum_comm

/-- The configuration of a real cut: `Z = (RS, CS)`, endpoints `OR ⊆ RT`, `OC ⊆ CT`, and the
endpoint degrees taken in `H = (RS ∪ RT, CS ∪ CT)`. -/
def realCfg (A : ι → κ → ℕ) (RS RT : Finset ι) (CS CT : Finset κ) (OR : Finset ι)
    (OC : Finset κ) : Cfg ι κ :=
  ⟨A, RS, CS, OR, OC, rdeg A (CS ∪ CT), cdeg A (RS ∪ RT)⟩

omit [DecidableEq ι] in
/-- The endpoints' non-endpoint outside neighbours: `d_H - cut - adjacent endpoints`. -/
theorem card_out_nbrs (A : ι → κ → ℕ) {CS CT OC : Finset κ} (hC : Disjoint CS CT)
    (hOC : OC ⊆ CT) (i : ι) :
    ((CT \ OC).filter fun j => A i j ≠ 0).card =
      rdeg A (CS ∪ CT) i - (CS.filter fun z => A i z ≠ 0).card -
        (OC.filter fun j => A i j ≠ 0).card := by
  have h1 := rdeg_union_disj A hC i
  have h2 := card_filter_sdiff (fun j => A i j ≠ 0) hOC
  unfold rdeg at h1 ⊢
  omega

/-- **The outside bound** `Ψ(R - O_U) ≤ Ψ_R^H ∏ fac`, where `Ψ_R^H = μ^{|R|} ∏_{v ∈ R} ψ(deg_H v)`.
`U` uses only endpoints of `R` (`hX`, `hY`), and only endpoints have cut edges (`hRT`, `hCT`). -/
theorem psi_out_le (A : ι → κ → ℕ) {RS RT OR : Finset ι} {CS CT OC : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) (hOR : OR ⊆ RT) (hOC : OC ⊆ CT)
    (hRT : ∀ i ∈ RT, i ∉ OR → ∀ z ∈ CS, A i z = 0)
    (hCT : ∀ j ∈ CT, j ∉ OC → ∀ z ∈ RS, A z j = 0) {U : Finset (ι × κ)}
    (hX : ∀ i ∈ U.image Prod.fst, i ∈ RT → i ∈ OR)
    (hY : ∀ j ∈ U.image Prod.snd, j ∈ CT → j ∈ OC) :
    Psi A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) ≤
      μ ^ (RT.card + CT.card) * ((∏ i ∈ RT, ψ (rdeg A (CS ∪ CT) i)) *
        ∏ j ∈ CT, ψ (cdeg A (RS ∪ RT) j)) *
        ((∏ i ∈ OR, (realCfg A RS RT CS CT OR OC).facR U i) *
          ∏ j ∈ OC, (realCfg A RS RT CS CT OR OC).facC U j) := by
  set X := U.image Prod.fst with hXd
  set Y := U.image Prod.snd with hYd
  set c := realCfg A RS RT CS CT OR OC with hc
  have hrow := rows_bound A hC hOR hOC hRT hX hY
  have hcol := rows_bound (fun j i => A i j) (RT := CT) (OR := OC) (X := Y) (CS := RS) (CT := RT)
    (OC := OR) (Y := X) hR hOC hOR (fun j hj hjO z hz => hCT j hj hjO z hz) hY hX
  -- the exponents of the other side
  have hLr : ∑ i ∈ RT \ OR, (OC.filter fun j => j ∈ Y ∧ A i j ≠ 0).card =
      ∑ j ∈ OC, (if j ∈ Y then c.dC j - c.cC j - c.nC j else 0) := by
    rw [sum_card_filter_comm]
    refine sum_congr rfl fun j hj => ?_
    split_ifs with hjY
    · simp only [hjY, true_and, hc, realCfg, Cfg.cC, Cfg.nC]
      exact card_out_nbrs (fun j i => A i j) hR hOR j
    · simp [hjY]
  have hLc : ∑ j ∈ CT \ OC, (OR.filter fun i => i ∈ X ∧ A i j ≠ 0).card =
      ∑ i ∈ OR, (if i ∈ X then c.dR i - c.cR i - c.nR i else 0) := by
    rw [sum_card_filter_comm]
    refine sum_congr rfl fun i hi => ?_
    split_ifs with hiX
    · simp only [hiX, true_and, hc, realCfg, Cfg.cR, Cfg.nR]
      exact card_out_nbrs A hC hOC i
    · simp [hiX]
  have hfR : (∏ i ∈ OR, if i ∈ X then μ⁻¹ * (ψ (rdeg A (CS ∪ CT) i))⁻¹ else
      ψ (rdeg A (CS ∪ CT) i - ((CS.filter fun z => A i z ≠ 0).card +
        (OC.filter fun j => j ∈ Y ∧ A i j ≠ 0).card)) * (ψ (rdeg A (CS ∪ CT) i))⁻¹) *
      θ₀ ^ (∑ i ∈ OR, (if i ∈ X then c.dR i - c.cR i - c.nR i else 0)) =
      ∏ i ∈ OR, c.facR U i := by
    rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp only [hc, realCfg, Cfg.facR, Cfg.usedR, fac, Cfg.cR, Cfg.nR, Cfg.auR, ← hXd, ← hYd]
    by_cases hiX : i ∈ X
    · simp only [hiX, if_true, decide_true]; ring
    · simp [hiX]
  have hfC : (∏ j ∈ OC, if j ∈ Y then μ⁻¹ * (ψ (rdeg (fun j i => A i j) (RS ∪ RT) j))⁻¹ else
      ψ (rdeg (fun j i => A i j) (RS ∪ RT) j - ((RS.filter fun z => A z j ≠ 0).card +
        (OR.filter fun i => i ∈ X ∧ A i j ≠ 0).card)) *
          (ψ (rdeg (fun j i => A i j) (RS ∪ RT) j))⁻¹) *
      θ₀ ^ (∑ j ∈ OC, (if j ∈ Y then c.dC j - c.cC j - c.nC j else 0)) =
      ∏ j ∈ OC, c.facC U j := by
    rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    simp only [hc, realCfg, Cfg.facC, Cfg.usedC, fac, Cfg.cC, Cfg.nC, Cfg.auC, ← hXd, ← hYd]
    by_cases hjY : j ∈ Y
    · simp only [hjY, if_true, decide_true]; unfold rdeg cdeg; ring
    · simp [hjY]; rfl
  rw [hLr] at hrow
  rw [hLc] at hcol
  unfold Psi
  have h0r : 0 ≤ μ ^ (RT \ X).card * ∏ i ∈ RT \ X, ψ (rdeg A (CT \ Y) i) :=
    mul_nonneg (pow_nonneg μ_pos.le _) (prod_nonneg fun i _ => (ψ_pos _).le)
  have h0c : 0 ≤ μ ^ (CT \ Y).card * ∏ j ∈ CT \ Y, ψ (rdeg (fun j i => A i j) (RT \ X) j) :=
    mul_nonneg (pow_nonneg μ_pos.le _) (prod_nonneg fun i _ => (ψ_pos _).le)
  calc μ ^ ((RT \ X).card + (CT \ Y).card) *
        ((∏ i ∈ RT \ X, ψ (rdeg A (CT \ Y) i)) * ∏ j ∈ CT \ Y, ψ (cdeg A (RT \ X) j))
      = (μ ^ (RT \ X).card * ∏ i ∈ RT \ X, ψ (rdeg A (CT \ Y) i)) *
          (μ ^ (CT \ Y).card * ∏ j ∈ CT \ Y, ψ (rdeg (fun j i => A i j) (RT \ X) j)) := by
        rw [pow_add]; unfold rdeg cdeg; ring
    _ ≤ _ := mul_le_mul hrow hcol h0c (by
          have := hrow; exact h0r.trans this)
    _ = _ := by
        rw [← hfR, ← hfC, pow_add]; unfold rdeg cdeg; ring

theorem fac_nonneg (used : Bool) (d cc n au : ℕ) : 0 ≤ fac used d cc n au := by
  have := μ_pos; have := θ₀_pos; have := ψ_pos d; have := ψ_pos (d - (cc + au))
  unfold fac; split_ifs <;> positivity

theorem Cfg.mult_nonneg (c : Cfg ι κ) (U : Finset (ι × κ)) : 0 ≤ c.mult U := by
  have := cStar_pos
  unfold Cfg.mult; split_ifs <;> first | positivity | norm_num [hE]

theorem Cfg.facs_nonneg (c : Cfg ι κ) (U : Finset (ι × κ)) :
    0 ≤ (∏ i ∈ c.OR, c.facR U i) * ∏ j ∈ c.OC, c.facC U j :=
  mul_nonneg (prod_nonneg fun _ _ => fac_nonneg _ _ _ _ _)
    (prod_nonneg fun _ _ => fac_nonneg _ _ _ _ _)

omit [DecidableEq ι] [DecidableEq κ] in
theorem Cfg.psiZ_pos (c : Cfg ι κ) : 0 < c.psiZ := by
  have := μ_pos
  unfold Cfg.psiZ
  exact mul_pos (pow_pos μ_pos _) (mul_pos (prod_pos fun _ _ => ψ_pos _) (prod_pos fun _ _ => ψ_pos _))

/-- The cut edges of a real cut are those between `Z` and the endpoints. -/
theorem mem_cut_edges (A : ι → κ → ℕ) {RS RT OR : Finset ι} {CS CT OC : Finset κ}
    (hRT : ∀ i ∈ RT, i ∉ OR → ∀ z ∈ CS, A i z = 0)
    (hCT : ∀ j ∈ CT, j ∉ OC → ∀ z ∈ RS, A z j = 0) {e : ι × κ}
    (he : e ∈ cutPairs RS RT CS CT) (hA : A e.1 e.2 ≠ 0) :
    e ∈ (realCfg A RS RT CS CT OR OC).edges := by
  simp only [Cfg.edges, realCfg, mem_filter, cutPairs, mem_union, mem_product] at he ⊢
  refine ⟨?_, hA⟩
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases hj : e.2 ∈ OC
    · exact Or.inl ⟨h1, hj⟩
    · exact absurd (hCT e.2 h2 hj e.1 h1) hA
  · by_cases hi : e.1 ∈ OR
    · exact Or.inr ⟨hi, h2⟩
    · exact absurd (hRT e.1 h1 hi e.2 h2) hA

/-- **The P4\* rule for a real graph.** `H = (RS ∪ RT, CS ∪ CT)` with the side `Z = (RS, CS)`;
`OR ⊆ RT`, `OC ⊆ CT` contain every outside vertex with a cut edge. If each outside piece
`R - V(U)` (`U` a matching of cut edges) satisfies the induction hypothesis with a bound
`B U ≤ mult U`, and the gadget value is at most `β`, then `pm(H) ≤ β c* Ψ(H)`. -/
theorem cut_rule_gadget (A : ι → κ → ℕ) {RS RT OR : Finset ι} {CS CT OC : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) (hOR : OR ⊆ RT) (hOC : OC ⊆ CT)
    (h01 : ∀ e ∈ cutPairs RS RT CS CT, A e.1 e.2 ≤ 1)
    (hRT : ∀ i ∈ RT, i ∉ OR → ∀ z ∈ CS, A i z = 0)
    (hCT : ∀ j ∈ CT, j ∉ OC → ∀ z ∈ RS, A z j = 0) (B : Finset (ι × κ) → ℝ)
    (hB : ∀ U ∈ (realCfg A RS RT CS CT OR OC).matchings,
      B U ≤ (realCfg A RS RT CS CT OR OC).mult U)
    (hIH : ∀ U ∈ (realCfg A RS RT CS CT OR OC).matchings,
      IHBound A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) (B U))
    {β : ℝ} (hg : (realCfg A RS RT CS CT OR OC).gadget ≤ β) :
    IHBound A (RS ∪ RT) (CS ∪ CT) (β * cStar) := by
  set c := realCfg A RS RT CS CT OR OC with hc
  have hsub : c.edges ⊆ cutPairs RS RT CS CT := by
    intro e he
    simp only [hc, Cfg.edges, realCfg, mem_filter, cutPairs, mem_union, mem_product] at he ⊢
    rcases he.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, hOC h2⟩
    · exact Or.inr ⟨hOR h1, h2⟩
  -- 1. the cut identity over the matchings of cut edges
  have hid : permSub A (RS ∪ RT) (CS ∪ CT) =
      ∑ U ∈ c.matchings, c.pmZ U * permSub A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) := by
    rw [permSub_cut A hR hC]
    symm
    refine sum_subset_zero_on_sdiff ?_ ?_ ?_
    · intro U hU
      simp only [Cfg.matchings, mem_filter, mem_powerset] at hU ⊢
      exact ⟨hU.1.trans hsub, hU.2⟩
    · intro U hU
      simp only [Cfg.matchings, mem_sdiff, mem_filter, mem_powerset] at hU
      have : ¬ U ⊆ c.edges := fun h => hU.2 ⟨h, hU.1.2⟩
      obtain ⟨e, heU, hne⟩ := not_subset.mp this
      have hA : A e.1 e.2 = 0 := by
        by_contra hA
        exact hne (mem_cut_edges A hRT hCT (hU.1.1 heU) hA)
      rw [prod_eq_zero heU hA, zero_mul]
    · intro U hU
      have hU' : U ⊆ c.edges := (mem_powerset.mp (mem_filter.mp hU).1)
      have h1 : ∏ e ∈ U, A e.1 e.2 = 1 := prod_eq_one fun e he => by
        have := hU' he
        simp only [hc, Cfg.edges, realCfg, mem_filter] at this
        have := h01 e (hsub (hU' he)); omega
      rw [h1, one_mul]; rfl
  -- 2. `Ψ(H) = Ψ_Z Ψ_R^H`
  set PO := μ ^ (RT.card + CT.card) * ((∏ i ∈ RT, ψ (rdeg A (CS ∪ CT) i)) *
    ∏ j ∈ CT, ψ (cdeg A (RS ∪ RT) j)) with hPO
  have hPsi : Psi A (RS ∪ RT) (CS ∪ CT) = c.psiZ * PO := by
    have ezR : ∀ z ∈ RS, c.zdR z = rdeg A (CS ∪ CT) z := by
      intro z hz
      rw [rdeg_union_disj A hC]
      simp only [hc, realCfg, Cfg.zdR, rdeg]
      congr 1
      congr 1; ext j; simp only [mem_filter]; constructor
      · rintro ⟨hj, hA⟩; exact ⟨hOC hj, hA⟩
      · rintro ⟨hj, hA⟩
        by_cases hjO : j ∈ OC
        · exact ⟨hjO, hA⟩
        · exact absurd (hCT j hj hjO z hz) hA
    have ezC : ∀ z ∈ CS, c.zdC z = cdeg A (RS ∪ RT) z := by
      intro z hz
      rw [show cdeg A (RS ∪ RT) z = cdeg A RS z + cdeg A RT z from
        rdeg_union_disj (fun j i => A i j) hR z]
      simp only [hc, realCfg, Cfg.zdC, cdeg]
      congr 1
      congr 1; ext i; simp only [mem_filter]; constructor
      · rintro ⟨hi, hA⟩; exact ⟨hOR hi, hA⟩
      · rintro ⟨hi, hA⟩
        by_cases hiO : i ∈ OR
        · exact ⟨hiO, hA⟩
        · exact absurd (hRT i hi hiO z hz) hA
    simp only [hc, Cfg.psiZ, realCfg] at ezR ezC ⊢
    unfold Psi
    rw [prod_union hR, prod_union hC, card_union_of_disjoint hR, card_union_of_disjoint hC,
      prod_congr rfl (fun z hz => congrArg ψ (ezR z hz)),
      prod_congr rfl (fun z hz => congrArg ψ (ezC z hz)), hPO]
    ring
  -- 3. each term
  have hterm : ∀ U ∈ c.matchings,
      ((c.pmZ U * permSub A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) : ℕ) : ℝ) ≤
        PO * c.term U := by
    intro U hU
    have hU' : U ⊆ c.edges := mem_powerset.mp (mem_filter.mp hU).1
    have hX : ∀ i ∈ U.image Prod.fst, i ∈ RT → i ∈ OR := by
      intro i hi hiT
      obtain ⟨e, he, rfl⟩ := mem_image.mp hi
      have := hU' he
      simp only [hc, Cfg.edges, realCfg, mem_filter, cutPairs, mem_union, mem_product] at this
      rcases this.1 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd hiT (disjoint_left.mp hR h1)
      · exact h1
    have hY : ∀ j ∈ U.image Prod.snd, j ∈ CT → j ∈ OC := by
      intro j hj hjT
      obtain ⟨e, he, rfl⟩ := mem_image.mp hj
      have := hU' he
      simp only [hc, Cfg.edges, realCfg, mem_filter, cutPairs, mem_union, mem_product] at this
      rcases this.1 with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · exact absurd hjT (disjoint_left.mp hC h2)
    have hout := psi_out_le A hR hC hOR hOC hRT hCT hX hY
    have hI := hIH U hU
    unfold IHBound at hI
    have hPpos := Psi_pos A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd)
    have hF := c.facs_nonneg U
    have hM := c.mult_nonneg U
    have hPO : 0 ≤ PO := by
      rw [hPO]
      exact mul_nonneg (pow_nonneg μ_pos.le _)
        (mul_nonneg (prod_nonneg fun _ _ => (ψ_pos _).le) (prod_nonneg fun _ _ => (ψ_pos _).le))
    have hpm : (0 : ℝ) ≤ c.pmZ U := Nat.cast_nonneg _
    push_cast
    calc (c.pmZ U : ℝ) * (permSub A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) : ℕ)
        ≤ c.pmZ U * (B U * Psi A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd)) :=
          mul_le_mul_of_nonneg_left hI hpm
      _ ≤ c.pmZ U * (c.mult U * (PO * ((∏ i ∈ OR, c.facR U i) * ∏ j ∈ OC, c.facC U j))) := by
          apply mul_le_mul_of_nonneg_left _ hpm
          exact mul_le_mul (hB U hU) hout hPpos.le hM
      _ = PO * c.term U := by
          simp only [Cfg.term, hc, realCfg]; ring
  -- 4. the sum
  unfold IHBound
  rw [hid, hPsi]
  push_cast
  have hsum := sum_le_sum hterm
  push_cast at hsum
  have hg' : ∑ U ∈ c.matchings, c.term U ≤ β * (c.psiZ * cStar) := by
    have hpos : 0 < c.psiZ * cStar := mul_pos c.psiZ_pos cStar_pos
    have := hg
    unfold Cfg.gadget at this
    rwa [div_le_iff₀ hpos] at this
  have hPO0 : 0 ≤ PO := by
    rw [hPO]
    exact mul_nonneg (pow_nonneg μ_pos.le _)
      (mul_nonneg (prod_nonneg fun _ _ => (ψ_pos _).le) (prod_nonneg fun _ _ => (ψ_pos _).le))
  calc ∑ U ∈ c.matchings, (c.pmZ U : ℝ) *
        (permSub A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) : ℕ)
      ≤ ∑ U ∈ c.matchings, PO * c.term U := hsum
    _ = PO * ∑ U ∈ c.matchings, c.term U := (mul_sum _ _ _).symm
    _ ≤ PO * (β * (c.psiZ * cStar)) := mul_le_mul_of_nonneg_left hg' hPO0
    _ = β * cStar * (c.psiZ * PO) := by ring

/-! ### Endpoint degrees above 6 -/

/-- The configuration with the endpoint degrees capped at 6. -/
def Cfg.cap (c : Cfg ι κ) : Cfg ι κ :=
  { c with dR := fun i => min (c.dR i) 6, dC := fun j => min (c.dC j) 6 }

/-- A used endpoint of degree `d > 6` has `θ₀^{2(d-6)}` times the factor at degree 6; an unused one
has the same factor. -/
theorem fac_cap (used : Bool) {d cc n au : ℕ} (hn : cc + n ≤ 3) (hau : au ≤ n) :
    fac used d cc n au =
      fac used (min d 6) cc n au * θ₀ ^ (if used then 2 * (d - min d 6) else 0) := by
  by_cases hd : d ≤ 6
  · rw [min_eq_left hd, Nat.sub_self]; simp
  · push_neg at hd
    rw [min_eq_right hd.le]
    cases used
    · simp only [fac, Bool.false_eq_true, if_false, pow_zero, mul_one]
      rw [ψ_sub_div_of_ge (by omega), ψ_sub_div_of_ge (by omega)]
    · simp only [fac, if_true]
      rw [ψ_inv_of_ge (by omega), ψ_inv_of_ge (by norm_num), mul_assoc, mul_assoc, ← pow_add,
        ← pow_add, ← pow_add]
      congr 2; omega

theorem bndPart_cap (used : Bool) {d cc au : ℕ} (h : cc + au ≤ 3) :
    bndPart used d cc au = bndPart used (min d 6) cc au + (if used then d - min d 6 else 0) := by
  unfold bndPart
  cases used
  · simp only [Bool.false_eq_true, if_false, add_zero]
  · simp only [if_true]; omega

omit [DecidableEq ι] in
theorem Cfg.auR_le (c : Cfg ι κ) (U : Finset (ι × κ)) (i : ι) : c.auR U i ≤ c.nR i :=
  card_le_card (monotone_filter_right _ fun _ h => h.2)

omit [DecidableEq κ] in
theorem Cfg.auC_le (c : Cfg ι κ) (U : Finset (ι × κ)) (j : κ) : c.auC U j ≤ c.nC j :=
  card_le_card (monotone_filter_right _ fun _ h => h.2)

/-- **Capping the endpoint degrees at 6 does not decrease a term** (each endpoint has at most 3
cut edges and adjacent endpoints together). -/
theorem Cfg.term_le_cap (c : Cfg ι κ) (hR : ∀ i ∈ c.OR, c.cR i + c.nR i ≤ 3)
    (hC : ∀ j ∈ c.OC, c.cC j + c.nC j ≤ 3) (U : Finset (ι × κ)) : c.term U ≤ c.cap.term U := by
  set ER := ∑ i ∈ c.OR, (if Cfg.usedR U i then c.dR i - min (c.dR i) 6 else 0) with hER
  set EC := ∑ j ∈ c.OC, (if Cfg.usedC U j then c.dC j - min (c.dC j) 6 else 0) with hEC
  have hfR : ∏ i ∈ c.OR, c.facR U i = (∏ i ∈ c.OR, c.cap.facR U i) * θ₀ ^ (2 * ER) := by
    rw [hER, mul_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    simp only [Cfg.facR, Cfg.cap]
    rw [fac_cap _ (hR i hi) (c.auR_le U i)]
    congr 2; split_ifs <;> simp
  have hfC : ∏ j ∈ c.OC, c.facC U j = (∏ j ∈ c.OC, c.cap.facC U j) * θ₀ ^ (2 * EC) := by
    rw [hEC, mul_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    simp only [Cfg.facC, Cfg.cap]
    rw [fac_cap _ (hC j hj) (c.auC_le U j)]
    congr 2; split_ifs <;> simp
  have hbnd : c.bnd U = c.cap.bnd U + (ER + EC) := by
    have e1 : c.cap.bnd U =
        ∑ i ∈ c.OR, bndPart (Cfg.usedR U i) (min (c.dR i) 6) (c.cR i) (c.auR U i) +
          ∑ j ∈ c.OC, bndPart (Cfg.usedC U j) (min (c.dC j) 6) (c.cC j) (c.auC U j) := rfl
    rw [e1, hER, hEC]
    unfold Cfg.bnd
    rw [sum_congr rfl fun i hi => bndPart_cap (Cfg.usedR U i)
        ((Nat.add_le_add_left (c.auR_le U i) _).trans (hR i hi)),
      sum_congr rfl fun j hj => bndPart_cap (Cfg.usedC U j)
        ((Nat.add_le_add_left (c.auC_le U j) _).trans (hC j hj)),
      sum_add_distrib, sum_add_distrib]
    ring
  have hlow : c.low ↔ c.cap.low := by
    have e1 : c.cap.low ↔ ((∃ i ∈ c.OR, min (c.dR i) 6 - c.cR i ≤ 2) ∨
        ∃ j ∈ c.OC, min (c.dC j) 6 - c.cC j ≤ 2) := Iff.rfl
    rw [e1]
    unfold Cfg.low
    constructor
    · rintro (⟨i, hi, h⟩ | ⟨j, hj, h⟩)
      · exact Or.inl ⟨i, hi, by have := hR i hi; omega⟩
      · exact Or.inr ⟨j, hj, by have := hC j hj; omega⟩
    · rintro (⟨i, hi, h⟩ | ⟨j, hj, h⟩)
      · refine Or.inl ⟨i, hi, ?_⟩
        have := hR i hi
        by_cases hd : c.dR i ≤ 6
        · rwa [min_eq_left hd] at h
        · rw [min_eq_right (by omega)] at h; omega
      · refine Or.inr ⟨j, hj, ?_⟩
        have := hC j hj
        by_cases hd : c.dC j ≤ 6
        · rwa [min_eq_left hd] at h
        · rw [min_eq_right (by omega)] at h; omega
  have hmult : c.mult U ≤ c.cap.mult U * hE ^ (ER + EC) := by
    have h1 : 1 ≤ hE ^ (ER + EC) := one_le_pow₀ one_le_hE
    unfold Cfg.mult
    by_cases hU : U = ∅
    · simp only [hU, if_true]
      have : (if c.low then cStar else 1) = (if c.cap.low then cStar else 1) := by
        simp only [hlow]
      rw [this]
      have : 0 ≤ (if c.cap.low then cStar else 1) := by split_ifs <;> [exact cStar_pos.le; norm_num]
      nlinarith
    · simp only [hU, if_false]
      rw [← pow_add, hbnd]
      exact pow_le_pow_right₀ one_le_hE (by omega)
  have hpm : (0 : ℝ) ≤ c.pmZ U := Nat.cast_nonneg _
  have hF := c.cap.facs_nonneg U
  have hM := c.cap.mult_nonneg U
  have hθ : θ₀ ^ (2 * ER) * θ₀ ^ (2 * EC) * hE ^ (ER + EC) ≤ 1 := by
    rw [← pow_add, ← mul_add, pow_mul, ← mul_pow]
    exact pow_le_one₀ (mul_nonneg (pow_nonneg θ₀_pos.le 2) (by norm_num [hE]))
      θ₀_sq_mul_hE_le_one
  have hθ0 : 0 ≤ θ₀ ^ (2 * ER) * θ₀ ^ (2 * EC) := by have := θ₀_pos; positivity
  unfold Cfg.term
  rw [hfR, hfC]
  change (c.pmZ U : ℝ) * ((∏ i ∈ c.OR, c.cap.facR U i) * θ₀ ^ (2 * ER) *
      ((∏ j ∈ c.OC, c.cap.facC U j) * θ₀ ^ (2 * EC))) * c.mult U ≤
    (c.pmZ U : ℝ) * ((∏ i ∈ c.OR, c.cap.facR U i) * ∏ j ∈ c.OC, c.cap.facC U j) * c.cap.mult U
  calc (c.pmZ U : ℝ) * ((∏ i ∈ c.OR, c.cap.facR U i) * θ₀ ^ (2 * ER) *
        ((∏ j ∈ c.OC, c.cap.facC U j) * θ₀ ^ (2 * EC))) * c.mult U
      = (c.pmZ U : ℝ) * ((∏ i ∈ c.OR, c.cap.facR U i) * ∏ j ∈ c.OC, c.cap.facC U j) *
          (θ₀ ^ (2 * ER) * θ₀ ^ (2 * EC) * c.mult U) := by ring
    _ ≤ (c.pmZ U : ℝ) * ((∏ i ∈ c.OR, c.cap.facR U i) * ∏ j ∈ c.OC, c.cap.facC U j) *
          (θ₀ ^ (2 * ER) * θ₀ ^ (2 * EC) * (c.cap.mult U * hE ^ (ER + EC))) := by
        gcongr
    _ = (c.pmZ U : ℝ) * ((∏ i ∈ c.OR, c.cap.facR U i) * ∏ j ∈ c.OC, c.cap.facC U j) *
          c.cap.mult U * (θ₀ ^ (2 * ER) * θ₀ ^ (2 * EC) * hE ^ (ER + EC)) := by ring
    _ ≤ (c.pmZ U : ℝ) * ((∏ i ∈ c.OR, c.cap.facR U i) * ∏ j ∈ c.OC, c.cap.facC U j) *
          c.cap.mult U * 1 := by
        gcongr
    _ = _ := mul_one _

/-- **The gadget value does not decrease when the endpoint degrees are capped at 6.** -/
theorem Cfg.gadget_le_cap (c : Cfg ι κ) (hR : ∀ i ∈ c.OR, c.cR i + c.nR i ≤ 3)
    (hC : ∀ j ∈ c.OC, c.cC j + c.nC j ≤ 3) : c.gadget ≤ c.cap.gadget := by
  unfold Cfg.gadget
  exact div_le_div_of_nonneg_right (sum_le_sum fun U _ => c.term_le_cap hR hC U)
    (mul_pos c.psiZ_pos cStar_pos).le

/-! ### Each endpoint has at most `k` cut edges and adjacent endpoints together -/

/-- A row endpoint's cut edges and adjacent column endpoints are at most the number of cut edges
(each column endpoint has a cut edge of its own). -/
theorem Cfg.cR_add_nR_le (c : Cfg ι κ) (hdisj : Disjoint c.ZR c.OR)
    (hOC : ∀ j ∈ c.OC, ∃ z ∈ c.ZR, c.A z j ≠ 0) {i : ι} (hi : i ∈ c.OR) :
    c.cR i + c.nR i ≤ c.edges.card := by
  classical
  haveI : Nonempty ι := ⟨i⟩
  choose! g hg using hOC
  rw [Cfg.cR, Cfg.nR, ← card_disjSum]
  refine card_le_card_of_injOn (Sum.elim (fun z => (i, z)) (fun j => (g j, j))) ?_ ?_
  · intro x hx
    rcases x with z | j
    · rw [inl_mem_disjSum, mem_filter] at hx
      simp only [Sum.elim_inl, Cfg.edges, mem_filter, cutPairs, mem_union, mem_product]
      exact ⟨Or.inr ⟨hi, hx.1⟩, hx.2⟩
    · rw [inr_mem_disjSum, mem_filter] at hx
      simp only [Sum.elim_inr, Cfg.edges, mem_filter, cutPairs, mem_union, mem_product]
      exact ⟨Or.inl ⟨(hg j hx.1).1, hx.1⟩, (hg j hx.1).2⟩
  · intro x hx y hy hxy
    rw [mem_coe] at hx hy
    rcases x with z | j <;> rcases y with z' | j'
    · simp only [Sum.elim_inl, Prod.mk.injEq] at hxy; rw [hxy.2]
    · exfalso
      rw [inr_mem_disjSum, mem_filter] at hy
      simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at hxy
      exact disjoint_left.mp hdisj (hg j' hy.1).1 (by rw [← hxy.1]; exact hi)
    · exfalso
      rw [inr_mem_disjSum, mem_filter] at hx
      simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at hxy
      exact disjoint_left.mp hdisj (hg j hx.1).1 (by rw [hxy.1]; exact hi)
    · simp only [Sum.elim_inr, Prod.mk.injEq] at hxy; rw [hxy.2]

/-- The column version of `Cfg.cR_add_nR_le`. -/
theorem Cfg.cC_add_nC_le (c : Cfg ι κ) (hdisj : Disjoint c.ZC c.OC)
    (hOR : ∀ i ∈ c.OR, ∃ z ∈ c.ZC, c.A i z ≠ 0) {j : κ} (hj : j ∈ c.OC) :
    c.cC j + c.nC j ≤ c.edges.card := by
  classical
  haveI : Nonempty κ := ⟨j⟩
  choose! g hg using hOR
  rw [Cfg.cC, Cfg.nC, ← card_disjSum]
  refine card_le_card_of_injOn (Sum.elim (fun z => (z, j)) (fun i => (i, g i))) ?_ ?_
  · intro x hx
    rcases x with z | i
    · rw [inl_mem_disjSum, mem_filter] at hx
      simp only [Sum.elim_inl, Cfg.edges, mem_filter, cutPairs, mem_union, mem_product]
      exact ⟨Or.inl ⟨hx.1, hj⟩, hx.2⟩
    · rw [inr_mem_disjSum, mem_filter] at hx
      simp only [Sum.elim_inr, Cfg.edges, mem_filter, cutPairs, mem_union, mem_product]
      exact ⟨Or.inr ⟨hx.1, (hg i hx.1).1⟩, (hg i hx.1).2⟩
  · intro x hx y hy hxy
    rw [mem_coe] at hx hy
    rcases x with z | i <;> rcases y with z' | i'
    · simp only [Sum.elim_inl, Prod.mk.injEq] at hxy; rw [hxy.1]
    · exfalso
      rw [inr_mem_disjSum, mem_filter] at hy
      simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at hxy
      exact disjoint_left.mp hdisj (hg i' hy.1).1 (by rw [← hxy.2]; exact hj)
    · exfalso
      rw [inr_mem_disjSum, mem_filter] at hx
      simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at hxy
      exact disjoint_left.mp hdisj (hg i hx.1).1 (by rw [hxy.2]; exact hj)
    · simp only [Sum.elim_inr, Prod.mk.injEq] at hxy; rw [hxy.1]

/-! ### Invariance under injective reindexing -/

section Push

variable {ι' κ' : Type*} [DecidableEq ι'] [DecidableEq κ']

/-- `s ≃ s.map f`. -/
noncomputable def mapEquivFinset {α β : Type*} (s : Finset α) (f : α ↪ β) : s ≃ s.map f :=
  Equiv.ofBijective (fun x => ⟨f x, mem_map_of_mem f x.2⟩)
    ⟨fun x y h => Subtype.ext (f.injective (congrArg Subtype.val h)),
      fun y => by
        obtain ⟨x, hx, hxy⟩ := mem_map.mp y.2
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

/-- `permSub` along injections. -/
theorem permSub_map (A : ι → κ → ℕ) (φ : ι' ↪ ι) (χ : κ' ↪ κ) (R : Finset ι') (C : Finset κ') :
    permSub A (R.map φ) (C.map χ) = permSub (fun x y => A (φ x) (χ y)) R C := by
  by_cases h : R.card = C.card
  · rw [permSub_eq_permanent _ R C _ R.equivFin.symm ((finCongr h).trans C.equivFin.symm),
      permSub_eq_permanent A (R.map φ) (C.map χ) R.card
        (R.equivFin.symm.trans (mapEquivFinset R φ))
        (((finCongr h).trans C.equivFin.symm).trans (mapEquivFinset C χ))]
    rfl
  · rw [permSub_eq_zero_of_card_ne _ h, permSub_eq_zero_of_card_ne]
    rwa [card_map, card_map]

/-- A configuration pushed forward along injections `φ`, `χ` (the matrix `A` and the endpoint
degrees are given on the target). -/
def Cfg.push (c' : Cfg ι' κ') (φ : ι' ↪ ι) (χ : κ' ↪ κ) (A : ι → κ → ℕ) (dR : ι → ℕ)
    (dC : κ → ℕ) : Cfg ι κ :=
  ⟨A, c'.ZR.map φ, c'.ZC.map χ, c'.OR.map φ, c'.OC.map χ, dR, dC⟩

omit [DecidableEq ι] [DecidableEq κ] in
theorem card_filter_map' {α β : Type*} (s : Finset α) (f : α ↪ β) (p : β → Prop)
    [DecidablePred p] : ((s.map f).filter p).card = (s.filter fun a => p (f a)).card := by
  rw [filter_map, card_map]; rfl

omit [DecidableEq κ] [DecidableEq κ'] in
theorem image_fst_map (φ : ι' ↪ ι) (χ : κ' ↪ κ) (U : Finset (ι' × κ')) :
    (U.map (φ.prodMap χ)).image Prod.fst = (U.image Prod.fst).map φ := by
  ext x
  simp only [mem_image, mem_map, Function.Embedding.coe_prodMap]
  constructor
  · rintro ⟨e, ⟨e', he', rfl⟩, rfl⟩; exact ⟨e'.1, ⟨e', he', rfl⟩, rfl⟩
  · rintro ⟨a, ⟨e', he', rfl⟩, rfl⟩; exact ⟨_, ⟨e', he', rfl⟩, rfl⟩

omit [DecidableEq ι] [DecidableEq ι'] in
theorem image_snd_map (φ : ι' ↪ ι) (χ : κ' ↪ κ) (U : Finset (ι' × κ')) :
    (U.map (φ.prodMap χ)).image Prod.snd = (U.image Prod.snd).map χ := by
  ext x
  simp only [mem_image, mem_map, Function.Embedding.coe_prodMap]
  constructor
  · rintro ⟨e, ⟨e', he', rfl⟩, rfl⟩; exact ⟨e'.2, ⟨e', he', rfl⟩, rfl⟩
  · rintro ⟨a, ⟨e', he', rfl⟩, rfl⟩; exact ⟨_, ⟨e', he', rfl⟩, rfl⟩

theorem map_sdiff' {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ↪ β) (s t : Finset α) :
    s.map f \ t.map f = (s \ t).map f := by
  simp only [map_eq_image]; rw [image_sdiff _ _ f.injective]

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ'] in
theorem isMatching_map (φ : ι' ↪ ι) (χ : κ' ↪ κ) (U : Finset (ι' × κ')) :
    IsMatching (U.map (φ.prodMap χ)) ↔ IsMatching U := by
  unfold IsMatching
  simp only [mem_map, Function.Embedding.coe_prodMap, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Prod.map_fst, Prod.map_snd]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he e' he' h => ?_, fun e he e' he' h => ?_⟩
    · exact (φ.prodMap χ).injective (h1 e he e' he' (by rw [h]))
    · exact (φ.prodMap χ).injective (h2 e he e' he' (by rw [h]))
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he e' he' h => ?_, fun e he e' he' h => ?_⟩
    · rw [h1 e he e' he' (φ.injective h)]
    · rw [h2 e he e' he' (χ.injective h)]

variable (c' : Cfg ι' κ') (φ : ι' ↪ ι) (χ : κ' ↪ κ) (A : ι → κ → ℕ) (dR : ι → ℕ) (dC : κ → ℕ)

theorem push_edges (hA : ∀ x y, A (φ x) (χ y) = c'.A x y) :
    (c'.push φ χ A dR dC).edges = c'.edges.map (φ.prodMap χ) := by
  simp only [Cfg.edges, Cfg.push, cutPairs]
  rw [← prodMap_map_product, ← prodMap_map_product, ← map_union, filter_map]
  congr 1
  refine filter_congr fun e _ => ?_
  simp only [Function.comp, Function.Embedding.coe_prodMap, Prod.map_fst, Prod.map_snd, hA]

theorem push_matchings (hA : ∀ x y, A (φ x) (χ y) = c'.A x y) :
    (c'.push φ χ A dR dC).matchings =
      c'.matchings.map ⟨fun U => U.map (φ.prodMap χ), map_injective _⟩ := by
  ext U
  simp only [Cfg.matchings, mem_filter, mem_powerset, mem_map, push_edges c' φ χ A dR dC hA,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨hU, hm⟩
    obtain ⟨u, hu, rfl⟩ := subset_map_iff.mp hU
    exact ⟨u, ⟨hu, (isMatching_map φ χ u).mp hm⟩, rfl⟩
  · rintro ⟨u, ⟨hu, hm⟩, rfl⟩
    exact ⟨map_subset_map.mpr hu, (isMatching_map φ χ u).mpr hm⟩

variable {c' φ χ A dR dC}

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ'] in
theorem push_cR (hA : ∀ x y, A (φ x) (χ y) = c'.A x y) (x : ι') :
    (c'.push φ χ A dR dC).cR (φ x) = c'.cR x := by
  simp only [Cfg.cR, Cfg.push, card_filter_map', hA]

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ'] in
theorem push_nR (hA : ∀ x y, A (φ x) (χ y) = c'.A x y) (x : ι') :
    (c'.push φ χ A dR dC).nR (φ x) = c'.nR x := by
  simp only [Cfg.nR, Cfg.push, card_filter_map', hA]

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ'] in
theorem push_cC (hA : ∀ x y, A (φ x) (χ y) = c'.A x y) (y : κ') :
    (c'.push φ χ A dR dC).cC (χ y) = c'.cC y := by
  simp only [Cfg.cC, Cfg.push, card_filter_map', hA]

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ'] in
theorem push_nC (hA : ∀ x y, A (φ x) (χ y) = c'.A x y) (y : κ') :
    (c'.push φ χ A dR dC).nC (χ y) = c'.nC y := by
  simp only [Cfg.nC, Cfg.push, card_filter_map', hA]

omit [DecidableEq ι] [DecidableEq ι'] in
theorem push_auR (hA : ∀ x y, A (φ x) (χ y) = c'.A x y) (U : Finset (ι' × κ')) (x : ι') :
    (c'.push φ χ A dR dC).auR (U.map (φ.prodMap χ)) (φ x) = c'.auR U x := by
  simp only [Cfg.auR, Cfg.push, card_filter_map', hA, image_snd_map, mem_map' χ]

omit [DecidableEq κ] [DecidableEq κ'] in
theorem push_auC (hA : ∀ x y, A (φ x) (χ y) = c'.A x y) (U : Finset (ι' × κ')) (y : κ') :
    (c'.push φ χ A dR dC).auC (U.map (φ.prodMap χ)) (χ y) = c'.auC U y := by
  simp only [Cfg.auC, Cfg.push, card_filter_map', hA, image_fst_map, mem_map' φ]

omit [DecidableEq κ] [DecidableEq κ'] in
theorem push_usedR (U : Finset (ι' × κ')) (x : ι') :
    Cfg.usedR (U.map (φ.prodMap χ)) (φ x) = Cfg.usedR U x := by
  simp only [Cfg.usedR, image_fst_map, mem_map' φ]

omit [DecidableEq ι] [DecidableEq ι'] in
theorem push_usedC (U : Finset (ι' × κ')) (y : κ') :
    Cfg.usedC (U.map (φ.prodMap χ)) (χ y) = Cfg.usedC U y := by
  simp only [Cfg.usedC, image_snd_map, mem_map' χ]

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ'] in
theorem push_zdR (hA : ∀ x y, A (φ x) (χ y) = c'.A x y) (x : ι') :
    (c'.push φ χ A dR dC).zdR (φ x) = c'.zdR x := by
  simp only [Cfg.zdR, Cfg.push, card_filter_map', hA]

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ'] in
theorem push_zdC (hA : ∀ x y, A (φ x) (χ y) = c'.A x y) (y : κ') :
    (c'.push φ χ A dR dC).zdC (χ y) = c'.zdC y := by
  simp only [Cfg.zdC, Cfg.push, card_filter_map', hA]

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ'] in
theorem push_psiZ (hA : ∀ x y, A (φ x) (χ y) = c'.A x y) :
    (c'.push φ χ A dR dC).psiZ = c'.psiZ := by
  simp only [Cfg.psiZ]
  change μ ^ ((c'.ZR.map φ).card + (c'.ZC.map χ).card) *
      ((∏ z ∈ c'.ZR.map φ, ψ ((c'.push φ χ A dR dC).zdR z)) *
        ∏ z ∈ c'.ZC.map χ, ψ ((c'.push φ χ A dR dC).zdC z)) = _
  rw [card_map, card_map, prod_map, prod_map]
  simp only [push_zdR hA, push_zdC hA]

theorem push_term (hA : ∀ x y, A (φ x) (χ y) = c'.A x y)
    (hdR : ∀ x ∈ c'.OR, dR (φ x) = c'.dR x) (hdC : ∀ y ∈ c'.OC, dC (χ y) = c'.dC y)
    (U : Finset (ι' × κ')) :
    (c'.push φ χ A dR dC).term (U.map (φ.prodMap χ)) = c'.term U := by
  set c := c'.push φ χ A dR dC with hc
  have hpm : c.pmZ (U.map (φ.prodMap χ)) = c'.pmZ U := by
    simp only [Cfg.pmZ, hc, Cfg.push, image_fst_map, image_snd_map, map_sdiff', permSub_map]
    exact permSub_congr fun x _ y _ => hA x y
  have hfR : ∏ i ∈ c.OR, c.facR (U.map (φ.prodMap χ)) i = ∏ i ∈ c'.OR, c'.facR U i := by
    change ∏ i ∈ c'.OR.map φ, c.facR (U.map (φ.prodMap χ)) i = _
    rw [prod_map]
    refine prod_congr rfl fun x hx => ?_
    simp only [Cfg.facR]
    rw [push_usedR, push_cR hA, push_nR hA, push_auR hA]
    change fac _ (dR (φ x)) _ _ _ = _
    rw [hdR x hx]
  have hfC : ∏ j ∈ c.OC, c.facC (U.map (φ.prodMap χ)) j = ∏ j ∈ c'.OC, c'.facC U j := by
    change ∏ j ∈ c'.OC.map χ, c.facC (U.map (φ.prodMap χ)) j = _
    rw [prod_map]
    refine prod_congr rfl fun y hy => ?_
    simp only [Cfg.facC]
    rw [push_usedC, push_cC hA, push_nC hA, push_auC hA]
    change fac _ (dC (χ y)) _ _ _ = _
    rw [hdC y hy]
  have hlow : c.low ↔ c'.low := by
    change ((∃ i ∈ c'.OR.map φ, dR i - c.cR i ≤ 2) ∨ ∃ j ∈ c'.OC.map χ, dC j - c.cC j ≤ 2) ↔ _
    rw [hc]
    simp only [mem_map, exists_exists_and_eq_and, push_cR hA, push_cC hA, Cfg.low]
    constructor
    · rintro (⟨x, hx, h⟩ | ⟨y, hy, h⟩)
      · exact Or.inl ⟨x, hx, by rwa [hdR x hx] at h⟩
      · exact Or.inr ⟨y, hy, by rwa [hdC y hy] at h⟩
    · rintro (⟨x, hx, h⟩ | ⟨y, hy, h⟩)
      · exact Or.inl ⟨x, hx, by rwa [hdR x hx]⟩
      · exact Or.inr ⟨y, hy, by rwa [hdC y hy]⟩
  have hbnd : c.bnd (U.map (φ.prodMap χ)) = c'.bnd U := by
    change ∑ i ∈ c'.OR.map φ, _ + ∑ j ∈ c'.OC.map χ, _ = _
    rw [sum_map, sum_map]
    unfold Cfg.bnd
    congr 1
    · refine sum_congr rfl fun x hx => ?_
      rw [push_usedR, push_cR hA, push_auR hA]
      change bndPart _ (dR (φ x)) _ _ = _
      rw [hdR x hx]
    · refine sum_congr rfl fun y hy => ?_
      rw [push_usedC, push_cC hA, push_auC hA]
      change bndPart _ (dC (χ y)) _ _ = _
      rw [hdC y hy]
  have hmult : c.mult (U.map (φ.prodMap χ)) = c'.mult U := by
    unfold Cfg.mult
    rw [hbnd]
    by_cases hU : U = ∅
    · have : U.map (φ.prodMap χ) = ∅ := by rw [hU, map_empty]
      rw [if_pos this, if_pos hU]
      by_cases hl : c'.low
      · rw [if_pos (hlow.mpr hl), if_pos hl]
      · rw [if_neg (fun h => hl (hlow.mp h)), if_neg hl]
    · have : U.map (φ.prodMap χ) ≠ ∅ := fun h => hU (map_eq_empty.mp h)
      rw [if_neg this, if_neg hU]
  unfold Cfg.term
  rw [hpm, hfR, hfC, hmult]

/-- **The gadget value is invariant under injective reindexing.** -/
theorem push_gadget (hA : ∀ x y, A (φ x) (χ y) = c'.A x y)
    (hdR : ∀ x ∈ c'.OR, dR (φ x) = c'.dR x) (hdC : ∀ y ∈ c'.OC, dC (χ y) = c'.dC y) :
    (c'.push φ χ A dR dC).gadget = c'.gadget := by
  unfold Cfg.gadget
  rw [push_matchings c' φ χ A dR dC hA, sum_map, push_psiZ hA]
  congr 1
  exact sum_congr rfl fun U _ => push_term hA hdR hdC U

end Push

/-! ### Invariance under transposition -/

section Transpose

/-- The transposed configuration (rows and columns exchanged). -/
def Cfg.transpose (c : Cfg ι κ) : Cfg κ ι :=
  ⟨fun j i => c.A i j, c.ZC, c.ZR, c.OC, c.OR, c.dC, c.dR⟩

/-- The swap of a pair, as an embedding. -/
def swapEmb : ι × κ ↪ κ × ι := ⟨Prod.swap, Prod.swap_injective⟩

omit [DecidableEq ι] in
theorem image_fst_swap (U : Finset (ι × κ)) : (U.map swapEmb).image Prod.fst = U.image Prod.snd := by
  ext x; simp [swapEmb]

omit [DecidableEq κ] in
theorem image_snd_swap (U : Finset (ι × κ)) : (U.map swapEmb).image Prod.snd = U.image Prod.fst := by
  ext x; simp [swapEmb]

omit [DecidableEq ι] [DecidableEq κ] in
theorem isMatching_swap (U : Finset (ι × κ)) : IsMatching (U.map swapEmb) ↔ IsMatching U := by
  unfold IsMatching
  simp only [swapEmb, mem_map, Function.Embedding.coeFn_mk, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Prod.fst_swap, Prod.snd_swap]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun e he e' he' h => Prod.swap_injective (h2 e he e' he' h),
      fun e he e' he' h => Prod.swap_injective (h1 e he e' he' h)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun e he e' he' h => by rw [h2 e he e' he' h],
      fun e he e' he' h => by rw [h1 e he e' he' h]⟩

theorem transpose_edges (c : Cfg ι κ) : c.transpose.edges = c.edges.map swapEmb := by
  ext ⟨j, i⟩
  simp only [Cfg.edges, Cfg.transpose, cutPairs, mem_filter, mem_union, mem_product, mem_map,
    swapEmb, Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨h, hA⟩
    exact ⟨i, j, ⟨by tauto, hA⟩, rfl, rfl⟩
  · rintro ⟨i', j', ⟨h, hA⟩, rfl, rfl⟩
    exact ⟨by tauto, hA⟩

theorem transpose_matchings (c : Cfg ι κ) :
    c.transpose.matchings = c.matchings.map ⟨fun U => U.map swapEmb, map_injective _⟩ := by
  ext U
  simp only [Cfg.matchings, mem_filter, mem_powerset, mem_map, transpose_edges,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨hU, hm⟩
    obtain ⟨u, hu, rfl⟩ := subset_map_iff.mp hU
    exact ⟨u, ⟨hu, (isMatching_swap u).mp hm⟩, rfl⟩
  · rintro ⟨u, ⟨hu, hm⟩, rfl⟩
    exact ⟨map_subset_map.mpr hu, (isMatching_swap u).mpr hm⟩

theorem transpose_mult (c : Cfg ι κ) (U : Finset (ι × κ)) :
    c.transpose.mult (U.map swapEmb) = c.mult U := by
  have hbnd : c.transpose.bnd (U.map swapEmb) = c.bnd U := by
    simp only [Cfg.bnd, Cfg.transpose, Cfg.usedR, Cfg.usedC, Cfg.cR, Cfg.cC, Cfg.auR, Cfg.auC,
      image_fst_swap, image_snd_swap]
    ring
  have hlow : c.transpose.low ↔ c.low := by
    simp only [Cfg.low, Cfg.transpose, Cfg.cR, Cfg.cC]
    exact or_comm
  unfold Cfg.mult
  rw [hbnd]
  by_cases hU : U = ∅
  · have : U.map swapEmb = ∅ := by rw [hU, map_empty]
    rw [if_pos this, if_pos hU]
    by_cases hl : c.low
    · rw [if_pos (hlow.mpr hl), if_pos hl]
    · rw [if_neg (fun h => hl (hlow.mp h)), if_neg hl]
  · have : U.map swapEmb ≠ ∅ := fun h => hU (map_eq_empty.mp h)
    rw [if_neg this, if_neg hU]

theorem transpose_term (c : Cfg ι κ) (U : Finset (ι × κ)) :
    c.transpose.term (U.map swapEmb) = c.term U := by
  have hpm : c.transpose.pmZ (U.map swapEmb) = c.pmZ U := by
    simp only [Cfg.pmZ, Cfg.transpose, image_fst_swap, image_snd_swap]
    exact permSub_transpose c.A _ _
  have hfR : ∏ i ∈ c.transpose.OR, c.transpose.facR (U.map swapEmb) i =
      ∏ j ∈ c.OC, c.facC U j := by
    refine prod_congr rfl fun j _ => ?_
    simp only [Cfg.facR, Cfg.facC, Cfg.transpose, Cfg.usedR, Cfg.usedC, Cfg.cR, Cfg.cC, Cfg.nR,
      Cfg.nC, Cfg.auR, Cfg.auC, image_fst_swap, image_snd_swap]
  have hfC : ∏ j ∈ c.transpose.OC, c.transpose.facC (U.map swapEmb) j =
      ∏ i ∈ c.OR, c.facR U i := by
    refine prod_congr rfl fun i _ => ?_
    simp only [Cfg.facR, Cfg.facC, Cfg.transpose, Cfg.usedR, Cfg.usedC, Cfg.cR, Cfg.cC, Cfg.nR,
      Cfg.nC, Cfg.auR, Cfg.auC, image_fst_swap, image_snd_swap]
  unfold Cfg.term
  rw [hpm, hfR, hfC, transpose_mult, mul_comm (∏ j ∈ c.OC, c.facC U j)]

omit [DecidableEq ι] [DecidableEq κ] in
theorem transpose_psiZ (c : Cfg ι κ) : c.transpose.psiZ = c.psiZ := by
  simp only [Cfg.psiZ, Cfg.transpose, Cfg.zdR, Cfg.zdC]
  rw [add_comm c.ZC.card, mul_comm (∏ z ∈ c.ZC, _)]

/-- **The gadget value is invariant under transposition.** -/
theorem transpose_gadget (c : Cfg ι κ) : c.transpose.gadget = c.gadget := by
  unfold Cfg.gadget
  rw [transpose_matchings, sum_map, transpose_psiZ]
  congr 1
  exact sum_congr rfl fun U _ => transpose_term c U

end Transpose

end Cut

end ABW
