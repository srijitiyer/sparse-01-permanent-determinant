import ABWClosure12

/-!
# Milestone 6: joins of two members by 2–3 edges (`pairjoin`, closure file)

The checks of `ABWClosure12` for every member admitted as the side `Z` of P4\* (all but
`K₂ = E01` and `M₈ = E05`), against every member `R` in both orientations, with at most three
outside endpoints for `C₆ = E02` and two otherwise. This is the case "the other side `R` is itself
a member" of the P4\* refinement (`runs/audit_independent/pairjoin.py`), and it contains the
`C₆`-triple family (`runs/c6triple.py`: `C₆` joined to a member by three edges with three outside
endpoints).

Counts (re-simulated in Python with exactly this parameterization): 4,724,840 frames satisfy the
endpoint conditions, 4,248,846 of them have minimum degree `≥ 2`, and 1,622,624 of those are
`C₄`-free. 246 of the 390 pairs pass the coarse test without enumeration. 126 frames are
exceptional: `C₆`–`C₆` (90, isomorphic to `E10` or `E11`) and `C₆`–`θ(3,3,3)` in both roles (36,
isomorphic to `E12`). Total time of the 13 checks about 40 s.

* `pjAll_E02` … `pjAll_E15`: the checks (`native_decide`).
* `pjAll_members`: every admitted member is checked.
* **`pairjoin_closure_member`**: let `F` (0-1, `C₄`-free, minimum degree `≥ 2`) consist of an
  admitted member `G1` (side `Z`) and a member `G2` (side `R`), each in either orientation and up
  to permutations, joined by 2 or 3 edges, with at most `pjNblk n1` endpoints in `R`, each of
  degree `≥ 3`. Then `h(F) ≤ c*` or `F` is isomorphic to a member.
-/

open Matrix Finset

namespace ABW

namespace PairJoin

/-! ### Certificates (found by `networkx`; checked by the closure checks) -/

/-- The certificates for the joins of `E02` with members of order `m`. -/
def pjCerts_E02 : (m : ℕ) → List (IsoCert (3 + m)) 
  | 3 => [⟨E11, ![1, 3, 4, 0, 2, 5], ![3, 4, 1, 0, 2, 5], false⟩,
      ⟨E11, ![1, 3, 4, 2, 0, 5], ![3, 4, 1, 0, 5, 2], false⟩,
      ⟨E11, ![0, 2, 5, 4, 3, 1], ![0, 2, 5, 1, 4, 3], false⟩,
      ⟨E11, ![0, 5, 2, 4, 3, 1], ![2, 0, 5, 1, 4, 3], false⟩,
      ⟨E10, ![0, 3, 4, 1, 2, 5], ![1, 2, 5, 0, 3, 4], false⟩,
      ⟨E11, ![1, 3, 4, 0, 5, 2], ![3, 4, 1, 2, 0, 5], false⟩,
      ⟨E11, ![0, 2, 5, 4, 1, 3], ![0, 2, 5, 4, 1, 3], false⟩,
      ⟨E11, ![0, 5, 2, 4, 1, 3], ![2, 0, 5, 4, 1, 3], false⟩,
      ⟨E10, ![0, 3, 4, 2, 5, 1], ![1, 2, 5, 4, 0, 3], false⟩,
      ⟨E11, ![1, 3, 4, 2, 5, 0], ![3, 4, 1, 5, 0, 2], false⟩,
      ⟨E11, ![0, 2, 5, 1, 4, 3], ![0, 2, 5, 4, 3, 1], false⟩,
      ⟨E11, ![0, 5, 2, 1, 4, 3], ![2, 0, 5, 4, 3, 1], false⟩,
      ⟨E10, ![0, 3, 4, 5, 2, 1], ![1, 2, 5, 4, 3, 0], false⟩,
      ⟨E11, ![1, 3, 4, 5, 0, 2], ![3, 4, 1, 2, 5, 0], false⟩,
      ⟨E11, ![1, 3, 4, 5, 2, 0], ![3, 4, 1, 5, 2, 0], false⟩,
      ⟨E11, ![3, 1, 4, 0, 2, 5], ![3, 1, 4, 0, 2, 5], false⟩,
      ⟨E11, ![3, 1, 4, 2, 0, 5], ![3, 1, 4, 0, 5, 2], false⟩,
      ⟨E11, ![2, 0, 5, 4, 3, 1], ![0, 5, 2, 1, 4, 3], false⟩,
      ⟨E10, ![3, 0, 4, 1, 2, 5], ![1, 5, 2, 0, 3, 4], false⟩,
      ⟨E11, ![5, 0, 2, 4, 3, 1], ![2, 5, 0, 1, 4, 3], false⟩,
      ⟨E11, ![3, 1, 4, 0, 5, 2], ![3, 1, 4, 2, 0, 5], false⟩,
      ⟨E11, ![2, 0, 5, 4, 1, 3], ![0, 5, 2, 4, 1, 3], false⟩,
      ⟨E10, ![3, 0, 4, 2, 5, 1], ![1, 5, 2, 4, 0, 3], false⟩,
      ⟨E11, ![5, 0, 2, 4, 1, 3], ![2, 5, 0, 4, 1, 3], false⟩,
      ⟨E11, ![3, 1, 4, 2, 5, 0], ![3, 1, 4, 5, 0, 2], false⟩,
      ⟨E11, ![2, 0, 5, 1, 4, 3], ![0, 5, 2, 4, 3, 1], false⟩,
      ⟨E10, ![3, 0, 4, 5, 2, 1], ![1, 5, 2, 4, 3, 0], false⟩,
      ⟨E11, ![5, 0, 2, 1, 4, 3], ![2, 5, 0, 4, 3, 1], false⟩,
      ⟨E11, ![3, 1, 4, 5, 0, 2], ![3, 1, 4, 2, 5, 0], false⟩,
      ⟨E11, ![3, 1, 4, 5, 2, 0], ![3, 1, 4, 5, 2, 0], false⟩,
      ⟨E11, ![4, 3, 1, 0, 2, 5], ![1, 4, 3, 0, 2, 5], false⟩,
      ⟨E11, ![4, 3, 1, 2, 0, 5], ![1, 4, 3, 0, 5, 2], false⟩,
      ⟨E10, ![3, 4, 0, 1, 2, 5], ![5, 1, 2, 0, 3, 4], false⟩,
      ⟨E11, ![2, 5, 0, 4, 3, 1], ![5, 0, 2, 1, 4, 3], false⟩,
      ⟨E11, ![5, 2, 0, 4, 3, 1], ![5, 2, 0, 1, 4, 3], false⟩,
      ⟨E11, ![4, 3, 1, 0, 5, 2], ![1, 4, 3, 2, 0, 5], false⟩,
      ⟨E10, ![3, 4, 0, 2, 5, 1], ![5, 1, 2, 4, 0, 3], false⟩,
      ⟨E11, ![2, 5, 0, 4, 1, 3], ![5, 0, 2, 4, 1, 3], false⟩,
      ⟨E11, ![5, 2, 0, 4, 1, 3], ![5, 2, 0, 4, 1, 3], false⟩,
      ⟨E11, ![4, 3, 1, 2, 5, 0], ![1, 4, 3, 5, 0, 2], false⟩,
      ⟨E10, ![3, 4, 0, 5, 2, 1], ![5, 1, 2, 4, 3, 0], false⟩,
      ⟨E11, ![2, 5, 0, 1, 4, 3], ![5, 0, 2, 4, 3, 1], false⟩,
      ⟨E11, ![5, 2, 0, 1, 4, 3], ![5, 2, 0, 4, 3, 1], false⟩,
      ⟨E11, ![4, 3, 1, 5, 0, 2], ![1, 4, 3, 2, 5, 0], false⟩,
      ⟨E11, ![4, 3, 1, 5, 2, 0], ![1, 4, 3, 5, 2, 0], false⟩]
  | 4 => [⟨E12, ![1, 3, 4, 0, 6, 5, 2], ![3, 4, 1, 2, 0, 6, 5], false⟩,
      ⟨E12, ![1, 3, 4, 6, 0, 5, 2], ![3, 4, 1, 2, 6, 0, 5], false⟩,
      ⟨E12, ![1, 3, 4, 6, 5, 0, 2], ![3, 4, 1, 2, 6, 5, 0], false⟩,
      ⟨E12, ![5, 2, 6, 0, 4, 3, 1], ![5, 2, 6, 1, 0, 4, 3], false⟩,
      ⟨E12, ![5, 2, 6, 4, 0, 3, 1], ![5, 2, 6, 1, 4, 0, 3], false⟩,
      ⟨E12, ![5, 2, 6, 4, 3, 0, 1], ![5, 2, 6, 1, 4, 3, 0], false⟩,
      ⟨E12, ![6, 5, 2, 0, 4, 3, 1], ![2, 6, 5, 1, 0, 4, 3], false⟩,
      ⟨E12, ![6, 5, 2, 4, 0, 3, 1], ![2, 6, 5, 1, 4, 0, 3], false⟩,
      ⟨E12, ![6, 5, 2, 4, 3, 0, 1], ![2, 6, 5, 1, 4, 3, 0], false⟩,
      ⟨E12, ![1, 3, 4, 2, 0, 5, 6], ![3, 4, 1, 0, 5, 6, 2], false⟩,
      ⟨E12, ![1, 3, 4, 2, 5, 0, 6], ![3, 4, 1, 5, 0, 6, 2], false⟩,
      ⟨E12, ![1, 3, 4, 2, 6, 5, 0], ![3, 4, 1, 6, 5, 0, 2], false⟩,
      ⟨E12, ![3, 1, 4, 2, 0, 5, 6], ![3, 1, 4, 0, 5, 6, 2], false⟩,
      ⟨E12, ![3, 1, 4, 2, 5, 0, 6], ![3, 1, 4, 5, 0, 6, 2], false⟩,
      ⟨E12, ![3, 1, 4, 2, 6, 5, 0], ![3, 1, 4, 6, 5, 0, 2], false⟩,
      ⟨E12, ![4, 3, 1, 2, 0, 5, 6], ![1, 4, 3, 0, 5, 6, 2], false⟩,
      ⟨E12, ![4, 3, 1, 2, 5, 0, 6], ![1, 4, 3, 5, 0, 6, 2], false⟩,
      ⟨E12, ![4, 3, 1, 2, 6, 5, 0], ![1, 4, 3, 6, 5, 0, 2], false⟩]
  | _ => []

/-- The certificates for the joins of `E03` with members of order `m`. -/
def pjCerts_E03 : (m : ℕ) → List (IsoCert (4 + m)) 
  | 3 => [⟨E12, ![0, 5, 6, 2, 4, 3, 1], ![2, 0, 5, 6, 1, 4, 3], false⟩,
      ⟨E12, ![0, 5, 6, 2, 3, 1, 4], ![2, 0, 5, 6, 3, 1, 4], false⟩,
      ⟨E12, ![0, 5, 6, 2, 1, 3, 4], ![2, 0, 5, 6, 3, 4, 1], false⟩,
      ⟨E12, ![5, 0, 6, 2, 4, 3, 1], ![2, 5, 0, 6, 1, 4, 3], false⟩,
      ⟨E12, ![5, 0, 6, 2, 3, 1, 4], ![2, 5, 0, 6, 3, 1, 4], false⟩,
      ⟨E12, ![5, 0, 6, 2, 1, 3, 4], ![2, 5, 0, 6, 3, 4, 1], false⟩,
      ⟨E12, ![6, 5, 0, 2, 4, 3, 1], ![2, 6, 5, 0, 1, 4, 3], false⟩,
      ⟨E12, ![6, 5, 0, 2, 3, 1, 4], ![2, 6, 5, 0, 3, 1, 4], false⟩,
      ⟨E12, ![6, 5, 0, 2, 1, 3, 4], ![2, 6, 5, 0, 3, 4, 1], false⟩]
  | _ => []

/-! ### The checks (`native_decide`), one per admitted member, all `R` in both orientations -/

/-- `C₆` as the side `Z`, three outside endpoints. -/
theorem pjAll_E02 : PJAll E02 3 pjCerts_E02 := by native_decide

/-- `θ(3,3,3)` as the side `Z`. -/
theorem pjAll_E03 : PJAll E03 2 pjCerts_E03 := by native_decide

theorem pjAll_E04 : PJAll E04 2 (fun _ => []) := by native_decide
theorem pjAll_E06 : PJAll E06 2 (fun _ => []) := by native_decide
theorem pjAll_E07 : PJAll E07 2 (fun _ => []) := by native_decide
theorem pjAll_E08 : PJAll E08 2 (fun _ => []) := by native_decide
theorem pjAll_E09 : PJAll E09 2 (fun _ => []) := by native_decide
theorem pjAll_E10 : PJAll E10 2 (fun _ => []) := by native_decide
theorem pjAll_E11 : PJAll E11 2 (fun _ => []) := by native_decide
theorem pjAll_E12 : PJAll E12 2 (fun _ => []) := by native_decide
theorem pjAll_E13 : PJAll E13 2 (fun _ => []) := by native_decide
theorem pjAll_E14 : PJAll E14 2 (fun _ => []) := by native_decide
theorem pjAll_E15 : PJAll E15 2 (fun _ => []) := by native_decide

/-! ### The members -/

/-- The members admitted as the side `Z` of P4\*: all but `K₂` and `M₈`. -/
def pjZOfSize : (n : ℕ) → List (Matrix (Fin n) (Fin n) ℕ)
  | 3 => [E02]
  | 4 => [E03, E04]
  | 5 => [E06, E07, E08]
  | 6 => [E09, E10, E11]
  | 7 => [E12, E13, E14]
  | 8 => [E15]
  | _ => []

/-- The number of outside endpoints allowed by P4\*: three for `C₆` (the only member of order
3), two otherwise. -/
def pjNblk (n : ℕ) : ℕ := if n = 3 then 3 else 2

theorem pjAll_members (n : ℕ) (G : Matrix (Fin n) (Fin n) ℕ) (hG : G ∈ pjZOfSize n) :
    ∃ certs, PJAll G (pjNblk n) certs := by
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n <;> simp only [pjZOfSize, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hG
    · subst hG; exact ⟨_, pjAll_E02⟩
    · rcases hG with rfl | rfl
      exacts [⟨_, pjAll_E03⟩, ⟨_, pjAll_E04⟩]
    · rcases hG with rfl | rfl | rfl
      exacts [⟨_, pjAll_E06⟩, ⟨_, pjAll_E07⟩, ⟨_, pjAll_E08⟩]
    · rcases hG with rfl | rfl | rfl
      exacts [⟨_, pjAll_E09⟩, ⟨_, pjAll_E10⟩, ⟨_, pjAll_E11⟩]
    · rcases hG with rfl | rfl | rfl
      exacts [⟨_, pjAll_E12⟩, ⟨_, pjAll_E13⟩, ⟨_, pjAll_E14⟩]
    · subst hG; exact ⟨_, pjAll_E15⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    simp [pjZOfSize] at hG

/-- **The closure of `E` under joins of two members (`pairjoin`).** Let `F` (0-1, `C₄`-free,
minimum degree `≥ 2`) have an admitted member `G1` (the side `Z` of P4\*, either orientation) on
its first `n1` rows and columns and a member `G2` (either orientation) on its last `n2`, up to
permutations of each block, joined by 2 or 3 edges. Suppose at most `pjNblk n1` vertices of the
second block have cut edges, each of degree `≥ 3`. Then `h(F) ≤ c*` or `F` is isomorphic to a
member of `E`. -/
theorem pairjoin_closure_member {n1 n2 : ℕ} (G1 : Matrix (Fin n1) (Fin n1) ℕ)
    (hG1 : G1 ∈ pjZOfSize n1) (G2 : Matrix (Fin n2) (Fin n2) ℕ) (hG2 : G2 ∈ membersOfSize n2)
    (F : Matrix (Fin (n1 + n2)) (Fin (n1 + n2)) ℕ) (h01 : IsZeroOne F) (hC4 : IsC4Free F)
    (σ1 τ1 : Equiv.Perm (Fin n1)) (tr1 : Bool)
    (hZ : ∀ i j, F (Fin.castAdd n2 i) (Fin.castAdd n2 j) =
      if tr1 then G1 (τ1 j) (σ1 i) else G1 (σ1 i) (τ1 j))
    (σ2 τ2 : Equiv.Perm (Fin n2)) (tr2 : Bool)
    (hR : ∀ i j, F (Fin.natAdd n1 i) (Fin.natAdd n1 j) =
      if tr2 then G2 (τ2 j) (σ2 i) else G2 (σ2 i) (τ2 j))
    (hk : (cutP F).card + (cutQ F).card = 2 ∨ (cutP F).card + (cutQ F).card = 3)
    (hnb : ((cutP F).image Prod.snd).card + ((cutQ F).image Prod.fst).card ≤ pjNblk n1)
    (hdP : ∀ x ∈ cutP F, 3 ≤ colDeg F (Fin.natAdd n1 x.2))
    (hdQ : ∀ x ∈ cutQ F, 3 ≤ rowDeg F (Fin.natAdd n1 x.1))
    (hr2 : ∀ i, 2 ≤ rowDeg F i) (hc2 : ∀ j, 2 ≤ colDeg F j) :
    hRatio F ≤ cStar ∨ ∃ G ∈ membersOfSize (n1 + n2), ∃ σ τ : Fin (n1 + n2) → Fin (n1 + n2),
      ∃ tr : Bool, IsoBy F G σ τ tr := by
  obtain ⟨certs, hall⟩ := pjAll_members n1 G1 hG1
  exact pj_closure_all hall G2 hG2 F h01 hC4 σ1 τ1 tr1 hZ σ2 τ2 tr2 hR hk hnb hdP hdQ hr2 hc2

/-- **The `C₆`-triple family (`runs/c6triple.py`).** `C₆ = E02` (side `Z` of P4\*) joined to a
member `G2` by 2 or 3 edges with at most three outside endpoints, each of degree `≥ 3`, minimum
degree `≥ 2`: `h ≤ c*` or a member. (`c6triple.py` also enumerates joins whose outside endpoints
have degree 2; those are not P4\* configurations.) -/
theorem c6triple_closure_member {n2 : ℕ} (G2 : Matrix (Fin n2) (Fin n2) ℕ)
    (hG2 : G2 ∈ membersOfSize n2) (F : Matrix (Fin (3 + n2)) (Fin (3 + n2)) ℕ)
    (h01 : IsZeroOne F) (hC4 : IsC4Free F) (σ1 τ1 : Equiv.Perm (Fin 3)) (tr1 : Bool)
    (hZ : ∀ i j, F (Fin.castAdd n2 i) (Fin.castAdd n2 j) =
      if tr1 then E02 (τ1 j) (σ1 i) else E02 (σ1 i) (τ1 j))
    (σ2 τ2 : Equiv.Perm (Fin n2)) (tr2 : Bool)
    (hR : ∀ i j, F (Fin.natAdd 3 i) (Fin.natAdd 3 j) =
      if tr2 then G2 (τ2 j) (σ2 i) else G2 (σ2 i) (τ2 j))
    (hk : (cutP F).card + (cutQ F).card = 2 ∨ (cutP F).card + (cutQ F).card = 3)
    (hnb : ((cutP F).image Prod.snd).card + ((cutQ F).image Prod.fst).card ≤ 3)
    (hdP : ∀ x ∈ cutP F, 3 ≤ colDeg F (Fin.natAdd 3 x.2))
    (hdQ : ∀ x ∈ cutQ F, 3 ≤ rowDeg F (Fin.natAdd 3 x.1))
    (hr2 : ∀ i, 2 ≤ rowDeg F i) (hc2 : ∀ j, 2 ≤ colDeg F j) :
    hRatio F ≤ cStar ∨ ∃ G ∈ membersOfSize (3 + n2), ∃ σ τ : Fin (3 + n2) → Fin (3 + n2),
      ∃ tr : Bool, IsoBy F G σ τ tr :=
  pairjoin_closure_member E02 (by simp [pjZOfSize]) G2 hG2 F h01 hC4 σ1 τ1 tr1 hZ σ2 τ2 tr2 hR hk
    (by simpa [pjNblk] using hnb) hdP hdQ hr2 hc2

end PairJoin

/-! ### Several exceptional components on the other side (`triple.py`) -/

namespace Cut

/-- **Component counting for the outside bound of P4\*.** Let `U ≠ ∅` be a matching of cut edges,
and let `R - V(U)` consist of parts with bounds `B a ≤ hE` (exceptional or not). If every part
receives at least two of the `bnd U` boundary edges (no bridges), the product of their bounds is
at most `mult U = hE^{max(1, ⌊bnd/2⌋)}`. So the P4\* checks (`ABWClosure5`) already cover the
configurations of `runs/triple.py` (`θ(3,3,3)` cut off by two connectors from two exceptional
components): that script was needed only for the uncorrected gadget. The graph half (each part
has two boundary edges, and the boundary edges number `bnd U`) is the component count of M7. -/
theorem Cfg.prod_le_mult {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (c : Cfg ι κ)
    {U : Finset (ι × κ)} (hU : U ≠ ∅) {γ : Type*} (s : Finset γ) (B : γ → ℝ)
    (hB0 : ∀ a ∈ s, 0 ≤ B a) (hB : ∀ a ∈ s, B a ≤ hE) (hcount : 2 * s.card ≤ c.bnd U) :
    ∏ a ∈ s, B a ≤ c.mult U := by
  unfold Cfg.mult
  rw [if_neg hU]
  calc ∏ a ∈ s, B a ≤ ∏ _a ∈ s, hE := prod_le_prod hB0 hB
    _ = hE ^ s.card := prod_const _
    _ ≤ hE ^ max 1 (c.bnd U / 2) :=
        pow_le_pow_right₀ one_le_hE (le_max_of_le_right (by omega))

end Cut

end ABW
