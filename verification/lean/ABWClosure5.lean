import ABWClosure4

/-!
# Milestone 6: the P4\* checks per member, and the rule for each member (closure file)

`native_decide` checks of `CutCheck` (frame form, `ABWClosure4`) for the 13 members admitted by
P4\* (all but `K₂ = E01` and `M₈ = E05`). Each check enumerates all frames: up to `nblk` endpoints
(3 for `C₆`, else 2), every attachment of 2 or 3 cut edges, every endpoint adjacency, endpoint
degrees in `[max(3, c + n), 6]`. Combined with `p4star_rule` (and `p4star_rule_transpose`), they
give the P4\* rule for every real graph whose side is a member, in either orientation:

* `p4star_C6`: `pm(H) ≤ 0.97416 c* Ψ(H)` (side `C₆`, at most three endpoints);
* `p4star_theta`: `≤ 0.96055 c* Ψ(H)` (side `θ(3,3,3)`, at most two endpoints);
* `p4star_others`: `≤ 0.90881 c* Ψ(H)` (every other admitted member, at most two endpoints).

The maxima agree with `runs/cutgadget_fix.py` except `E07` (0.8474 here, 0.8363 there): the
check uses the lower bound `max(3, c + n)` for endpoint degrees, since only that follows from
the graph, where the script used `c + n + 1`. Total time about 95 s, of which `E15` takes 34 s.
-/

open Finset

namespace ABW

namespace CutGadget

open Cut

/-! ### The checks (`native_decide`), cuts of 2 or 3 edges, frame form -/

/-- `C₆` (`E02`), at most three endpoints: gadget `≤ 0.97416`. -/
theorem cutCheck_E02 : CutCheck E02 3 (97416 / 100000) := by native_decide

/-- `θ(3,3,3)` (`E03`): gadget `≤ 0.96055`. -/
theorem cutCheck_E03 : CutCheck E03 2 (96055 / 100000) := by native_decide

theorem cutCheck_E04 : CutCheck E04 2 (90881 / 100000) := by native_decide
theorem cutCheck_E06 : CutCheck E06 2 (90881 / 100000) := by native_decide
theorem cutCheck_E07 : CutCheck E07 2 (90881 / 100000) := by native_decide
theorem cutCheck_E08 : CutCheck E08 2 (90881 / 100000) := by native_decide
theorem cutCheck_E09 : CutCheck E09 2 (90881 / 100000) := by native_decide
theorem cutCheck_E10 : CutCheck E10 2 (90881 / 100000) := by native_decide
theorem cutCheck_E11 : CutCheck E11 2 (90881 / 100000) := by native_decide
theorem cutCheck_E12 : CutCheck E12 2 (90881 / 100000) := by native_decide
theorem cutCheck_E13 : CutCheck E13 2 (90881 / 100000) := by native_decide
theorem cutCheck_E14 : CutCheck E14 2 (90881 / 100000) := by native_decide
theorem cutCheck_E15 : CutCheck E15 2 (90881 / 100000) := by native_decide

/-- The members other than `K₂`, `M₈` (excluded from P4\*), `C₆` and `θ(3,3,3)`, by size. -/
def p4OthersOfSize : (n : ℕ) → List (Matrix (Fin n) (Fin n) ℕ)
  | 4 => [E04]
  | 5 => [E06, E07, E08]
  | 6 => [E09, E10, E11]
  | 7 => [E12, E13, E14]
  | 8 => [E15]
  | _ => []

theorem cutCheck_others (n : ℕ) (G : Matrix (Fin n) (Fin n) ℕ) (hG : G ∈ p4OthersOfSize n) :
    CutCheck G 2 (90881 / 100000) := by
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n <;> simp only [p4OthersOfSize, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hG
    · subst hG; exact cutCheck_E04
    · rcases hG with rfl | rfl | rfl
      exacts [cutCheck_E06, cutCheck_E07, cutCheck_E08]
    · rcases hG with rfl | rfl | rfl
      exacts [cutCheck_E09, cutCheck_E10, cutCheck_E11]
    · rcases hG with rfl | rfl | rfl
      exacts [cutCheck_E12, cutCheck_E13, cutCheck_E14]
    · subst hG; exact cutCheck_E15
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    simp [p4OthersOfSize] at hG

/-! ### The rule for each member -/

section Members

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- **The structural hypotheses of P4\*** for `H = (RS ∪ RT, CS ∪ CT)`. `H` is 0-1 and
`C₄`-free, with the side `Z = (RS, CS)` enumerated by `zr`, `zc`. The endpoints `OR`, `OC` are
exactly the outside vertices with cut edges; there are 2 or 3 cut edges, and every endpoint has
degree `≥ 3`. -/
structure P4Config (A : ι → κ → ℕ) (RS RT OR : Finset ι) (CS CT OC : Finset κ) {n : ℕ}
    (zr : Fin n ↪ ι) (zc : Fin n ↪ κ) : Prop where
  hR : Disjoint RS RT
  hC : Disjoint CS CT
  hOR : OR ⊆ RT
  hOC : OC ⊆ CT
  h01 : ∀ i ∈ RS ∪ RT, ∀ j ∈ CS ∪ CT, A i j ≤ 1
  hC4 : ∀ i₁ ∈ RS ∪ RT, ∀ i₂ ∈ RS ∪ RT, i₁ ≠ i₂ → ∀ j₁ ∈ CS ∪ CT, ∀ j₂ ∈ CS ∪ CT, j₁ ≠ j₂ →
    A i₁ j₁ = 0 ∨ A i₁ j₂ = 0 ∨ A i₂ j₁ = 0 ∨ A i₂ j₂ = 0
  hzr : RS = univ.map zr
  hzc : CS = univ.map zc
  hORe : ∀ i ∈ RT, i ∈ OR ↔ ∃ z ∈ CS, A i z ≠ 0
  hOCe : ∀ j ∈ CT, j ∈ OC ↔ ∃ z ∈ RS, A z j ≠ 0
  hk : (realCfg A RS RT CS CT OR OC).edges.card = 2 ∨ (realCfg A RS RT CS CT OR OC).edges.card = 3
  hdR : ∀ i ∈ OR, 3 ≤ rdeg A (CS ∪ CT) i
  hdC : ∀ j ∈ OC, 3 ≤ cdeg A (RS ∪ RT) j

/-- **P4\* from a passed check, either orientation** (`tr`: the rows of `Z` are the columns of
`G`). -/
theorem p4star_of_check {n : ℕ} {G : Matrix (Fin n) (Fin n) ℕ} {nblk : ℕ} {bound : ℚ}
    (hchk : CutCheck G nblk bound) {A : ι → κ → ℕ} {RS RT OR : Finset ι} {CS CT OC : Finset κ}
    {zr : Fin n ↪ ι} {zc : Fin n ↪ κ} (h : P4Config A RS RT OR CS CT OC zr zc) (tr : Bool)
    (hG : ∀ x y, A (zr x) (zc y) = if tr then G y x else G x y)
    (hnb : OR.card + OC.card ≤ nblk) (B : Finset (ι × κ) → ℝ)
    (hB : ∀ U ∈ (realCfg A RS RT CS CT OR OC).matchings,
      B U ≤ (realCfg A RS RT CS CT OR OC).mult U)
    (hIH : ∀ U ∈ (realCfg A RS RT CS CT OR OC).matchings,
      IHBound A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) (B U)) :
    IHBound A (RS ∪ RT) (CS ∪ CT) (bound * cStar) := by
  cases tr
  · exact p4star_rule hchk A h.hR h.hC h.hOR h.hOC h.h01 h.hC4 zr zc h.hzr h.hzc
      (fun x y => by simpa using hG x y) h.hORe h.hOCe h.hk hnb h.hdR h.hdC B hB hIH
  · exact p4star_rule_transpose hchk A h.hR h.hC h.hOR h.hOC h.h01 h.hC4 zr zc h.hzr h.hzc
      (fun x y => by simpa using hG x y) h.hORe h.hOCe h.hk hnb h.hdR h.hdC B hB hIH

/-- **P4\*, side `C₆`** (at most three endpoints): `pm(H) ≤ 0.97416 c* Ψ(H)`. -/
theorem p4star_C6 {A : ι → κ → ℕ} {RS RT OR : Finset ι} {CS CT OC : Finset κ}
    {zr : Fin 3 ↪ ι} {zc : Fin 3 ↪ κ} (h : P4Config A RS RT OR CS CT OC zr zc) (tr : Bool)
    (hG : ∀ x y, A (zr x) (zc y) = if tr then E02 y x else E02 x y)
    (hnb : OR.card + OC.card ≤ 3) (B : Finset (ι × κ) → ℝ)
    (hB : ∀ U ∈ (realCfg A RS RT CS CT OR OC).matchings,
      B U ≤ (realCfg A RS RT CS CT OR OC).mult U)
    (hIH : ∀ U ∈ (realCfg A RS RT CS CT OR OC).matchings,
      IHBound A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) (B U)) :
    IHBound A (RS ∪ RT) (CS ∪ CT) (0.97416 * cStar) := by
  have := p4star_of_check cutCheck_E02 h tr hG hnb B hB hIH
  convert this using 2; norm_num

/-- **P4\*, side `θ(3,3,3)`** (at most two endpoints): `pm(H) ≤ 0.96055 c* Ψ(H)`. -/
theorem p4star_theta {A : ι → κ → ℕ} {RS RT OR : Finset ι} {CS CT OC : Finset κ}
    {zr : Fin 4 ↪ ι} {zc : Fin 4 ↪ κ} (h : P4Config A RS RT OR CS CT OC zr zc) (tr : Bool)
    (hG : ∀ x y, A (zr x) (zc y) = if tr then E03 y x else E03 x y)
    (hnb : OR.card + OC.card ≤ 2) (B : Finset (ι × κ) → ℝ)
    (hB : ∀ U ∈ (realCfg A RS RT CS CT OR OC).matchings,
      B U ≤ (realCfg A RS RT CS CT OR OC).mult U)
    (hIH : ∀ U ∈ (realCfg A RS RT CS CT OR OC).matchings,
      IHBound A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) (B U)) :
    IHBound A (RS ∪ RT) (CS ∪ CT) (0.96055 * cStar) := by
  have := p4star_of_check cutCheck_E03 h tr hG hnb B hB hIH
  convert this using 2; norm_num

/-- **P4\*, every other admitted member** (at most two endpoints): `pm(H) ≤ 0.90881 c* Ψ(H)`. -/
theorem p4star_others {n : ℕ} {G : Matrix (Fin n) (Fin n) ℕ} (hGm : G ∈ p4OthersOfSize n)
    {A : ι → κ → ℕ} {RS RT OR : Finset ι} {CS CT OC : Finset κ}
    {zr : Fin n ↪ ι} {zc : Fin n ↪ κ} (h : P4Config A RS RT OR CS CT OC zr zc) (tr : Bool)
    (hG : ∀ x y, A (zr x) (zc y) = if tr then G y x else G x y)
    (hnb : OR.card + OC.card ≤ 2) (B : Finset (ι × κ) → ℝ)
    (hB : ∀ U ∈ (realCfg A RS RT CS CT OR OC).matchings,
      B U ≤ (realCfg A RS RT CS CT OR OC).mult U)
    (hIH : ∀ U ∈ (realCfg A RS RT CS CT OR OC).matchings,
      IHBound A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) (B U)) :
    IHBound A (RS ∪ RT) (CS ∪ CT) (0.90881 * cStar) := by
  have := p4star_of_check (cutCheck_others n G hGm) h tr hG hnb B hB hIH
  convert this using 2; norm_num

end Members

end CutGadget

end ABW
