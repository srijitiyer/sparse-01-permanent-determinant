import ABWStepLoop

/-!
# Milestone 6: bridge joins of two members (closure file)

Rule P3 with a never-used bridge `s t` whose two sides `S`, `T` are both members of `E` has
`h(H) = r(d_s) r(d_t) h(S) h(T)`, which can exceed `c*`: `C₆` and `C₆` joined at two vertices of
degree 2 give `θ² h(C₆)² = 0.9423 > c*`, the member `E09`. This file checks every such join.

* The frame `bjMat G1 G2 a c` is `joinMat G1 G2 {(a, c)} ∅` (`ABWClosure12`): the member `G1` on
  the first block, `G2` on the second, and the single edge from the row `a` of `G1` to the column
  `c` of `G2`. Its permanent is `pm(G1) pm(G2)` (`bjMat_permanent`, from `joinMat_permanent`), so
  the check needs no permanent of the join.
* `BJClosed G1 G2 certs`: every frame of minimum degree `≥ 2` passes the exact test `h ≤ c*` or is
  isomorphic to a member by one of the certificates. `bj_sound` is its soundness.
* **`bjAll`** (`native_decide`): every ordered pair of members, each in both orientations, every
  row `a` and column `c`. Counts (re-simulated in Python with exactly this parameterization):
  24,336 frames, 19,044 of minimum degree `≥ 2`, 136 exceptional: `C₆`–`C₆` (36, `E09`),
  `C₆`–`θ(3,3,3)` in either order (96: `E13` when the `θ` end is a pole, `E14` otherwise) and
  `θ(3,3,3)`–`θ(3,3,3)` at two poles (4, `E15`). Every other frame has `h ≤ 0.99315 c*`. The joins
  with `K₂` (`K₂`–`C₆`, `K₂`–`θ(3,3,3)`) have a leaf, so they are not frames of P3 (P1 first).
* **`bridge_join_member`** (real graph): `H = S ∪ T` with the single edge `s t` between the
  member parts `S` and `T`, minimum degree `≥ 2` ⇒ `pm(H) ≤ c* Ψ(H)` or `H` is a member part.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace ABW

namespace BridgeJoin

open PairJoin

/-- A member in the given orientation. -/
def orient {n : ℕ} (G : Matrix (Fin n) (Fin n) ℕ) (t : Bool) : Matrix (Fin n) (Fin n) ℕ :=
  if t then Gᵀ else G

variable {n1 n2 : ℕ}

/-- The bridge join of `G1` and `G2`: the edge from the row `a` of `G1` to the column `c` of
`G2`. -/
abbrev bjMat (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ) (a : Fin n1)
    (c : Fin n2) : Matrix (Fin (n1 + n2)) (Fin (n1 + n2)) ℕ :=
  joinMat G1 G2 {(a, c)} ∅

/-- **The permanent of a bridge join** is the product of the permanents (the bridge is never
used: both sides are balanced). -/
theorem bjMat_permanent (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ)
    (a : Fin n1) (c : Fin n2) : (bjMat G1 G2 a c).permanent = G1.permanent * G2.permanent := by
  rw [bjMat, joinMat_permanent G1 G2 _ _ (by simp)]
  simp

/-- One frame passes: it has a vertex of degree `< 2`, or it is not exceptional (with the
permanent `p`), or it is isomorphic to a member by one of the certificates. -/
def BJFrameOK (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ)
    (certs : List (IsoCert (n1 + n2))) (p : ℕ) (a : Fin n1) (c : Fin n2) : Prop :=
  (∃ i, rowDeg (bjMat G1 G2 a c) i < 2) ∨ (∃ j, colDeg (bjMat G1 G2 a c) j < 2) ∨
    ¬ExcTest (n1 + n2) p (defPlus (bjMat G1 G2 a c)) (defMinus (bjMat G1 G2 a c)) ∨
    ∃ cert ∈ certs, cert.G ∈ membersOfSize (n1 + n2) ∧
      IsoBy (bjMat G1 G2 a c) cert.G cert.σ cert.τ cert.tr

instance (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ)
    (certs : List (IsoCert (n1 + n2))) (p : ℕ) (a : Fin n1) (c : Fin n2) :
    Decidable (BJFrameOK G1 G2 certs p a c) := by
  unfold BJFrameOK; infer_instance

/-- Every frame of the pair passes, with the permanent `p`. -/
def BJClosedP (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ)
    (certs : List (IsoCert (n1 + n2))) (p : ℕ) : Prop :=
  ∀ a c, BJFrameOK G1 G2 certs p a c

instance (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ)
    (certs : List (IsoCert (n1 + n2))) (p : ℕ) : Decidable (BJClosedP G1 G2 certs p) := by
  unfold BJClosedP; infer_instance

/-- **The coarse test of a pair**: no bridge join is exceptional, even if both ends of the bridge
have degree `≥ 3` in their members (`J = 0`, the worst case: each unit of `J` lowers `h` by
`θ/θ₀`). It fails only for the pairs from `K₂`, `C₆`, `θ(3,3,3)`. -/
def BJCoarse (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ) : Prop :=
  ¬ExcTest (n1 + n2) (permRec n1 G1 * permRec n2 G2) (defPlus G1 + defPlus G2)
    (defMinus G1 + defMinus G2 + 2)

instance (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ) :
    Decidable (BJCoarse G1 G2) := by
  unfold BJCoarse; infer_instance

/-- **The check of a pair**: the coarse test, or every bridge join passes (with
`p = pm(G1) pm(G2)` computed once). -/
def BJClosed (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ)
    (certs : List (IsoCert (n1 + n2))) : Prop :=
  BJCoarse G1 G2 ∨ BJClosedP G1 G2 certs (permRec n1 G1 * permRec n2 G2)

instance (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ)
    (certs : List (IsoCert (n1 + n2))) : Decidable (BJClosed G1 G2 certs) := by
  unfold BJClosed; infer_instance

theorem bjMat_permanent_eq (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ)
    (a : Fin n1) (c : Fin n2) : (bjMat G1 G2 a c).permanent = permRec n1 G1 * permRec n2 G2 := by
  rw [bjMat_permanent, permRec_eq_permanent, permRec_eq_permanent]

/-- **Soundness of the check.** A bridge join of a checked pair with minimum degree `≥ 2` has
`h ≤ c*` or is isomorphic to a member. -/
theorem bj_sound {G1 : Matrix (Fin n1) (Fin n1) ℕ} {G2 : Matrix (Fin n2) (Fin n2) ℕ}
    {certs : List (IsoCert (n1 + n2))} (hchk : BJClosed G1 G2 certs) (a : Fin n1) (c : Fin n2)
    (hr2 : ∀ i, 2 ≤ rowDeg (bjMat G1 G2 a c) i) (hc2 : ∀ j, 2 ≤ colDeg (bjMat G1 G2 a c) j) :
    hRatio (bjMat G1 G2 a c) ≤ cStar ∨ ∃ G ∈ membersOfSize (n1 + n2),
      ∃ σ τ : Fin (n1 + n2) → Fin (n1 + n2), ∃ tr : Bool, IsoBy (bjMat G1 G2 a c) G σ τ tr := by
  rcases hchk with hco | hchk
  · -- the coarse test
    left
    refine hRatio_le_of_not_exc (bjMat_permanent_eq G1 G2 a c) rfl rfl fun hex => hco ?_
    have hdp := defPlus_joinMat G1 G2 {(a, c)} ∅
    have hdm := defMinus_joinMat G1 G2 {(a, c)} ∅
    rw [card_singleton, card_empty] at hdm
    have h1 := excTest_add (jAll G1 G2 {(a, c)} ∅) hex
    rwa [hdp, hdm] at h1
  rcases hchk a c with ⟨i, hi⟩ | ⟨j, hj⟩ | hne | ⟨cert, -, hG, hiso⟩
  · exact absurd (hr2 i) (by omega)
  · exact absurd (hc2 j) (by omega)
  · left
    exact hRatio_le_of_not_exc (bjMat_permanent_eq G1 G2 a c) rfl rfl hne
  · exact Or.inr ⟨cert.G, hG, cert.σ, cert.τ, cert.tr, hiso⟩

/-! ### Certificates (found by a backtracking search in Python; checked by `bjAll`) -/

/-- The certificates for the bridge joins of a member of order `m1` with one of order `m2`. -/
def bjCerts : (m1 m2 : ℕ) → List (IsoCert (m1 + m2))
  | 3, 3 => [⟨E09, ![0, 3, 4, 1, 2, 5], ![1, 2, 5, 0, 3, 4], false⟩,
      ⟨E09, ![0, 3, 4, 1, 5, 2], ![1, 2, 5, 3, 0, 4], false⟩,
      ⟨E09, ![0, 3, 4, 5, 1, 2], ![1, 2, 5, 3, 4, 0], false⟩,
      ⟨E09, ![3, 0, 4, 1, 2, 5], ![1, 5, 2, 0, 3, 4], false⟩,
      ⟨E09, ![3, 0, 4, 1, 5, 2], ![1, 5, 2, 3, 0, 4], false⟩,
      ⟨E09, ![3, 0, 4, 5, 1, 2], ![1, 5, 2, 3, 4, 0], false⟩,
      ⟨E09, ![3, 4, 0, 1, 2, 5], ![5, 1, 2, 0, 3, 4], false⟩,
      ⟨E09, ![3, 4, 0, 1, 5, 2], ![5, 1, 2, 3, 0, 4], false⟩,
      ⟨E09, ![3, 4, 0, 5, 1, 2], ![5, 1, 2, 3, 4, 0], false⟩]
  | 3, 4 => [⟨E13, ![0, 4, 5, 1, 2, 3, 6], ![1, 2, 6, 0, 3, 4, 5], false⟩,
      ⟨E14, ![0, 3, 4, 2, 5, 6, 1], ![1, 2, 6, 5, 0, 3, 4], true⟩,
      ⟨E14, ![0, 3, 4, 5, 2, 6, 1], ![1, 2, 6, 5, 3, 0, 4], true⟩,
      ⟨E14, ![0, 3, 4, 5, 6, 2, 1], ![1, 2, 6, 5, 3, 4, 0], true⟩,
      ⟨E13, ![4, 0, 5, 1, 2, 3, 6], ![1, 6, 2, 0, 3, 4, 5], false⟩,
      ⟨E14, ![3, 0, 4, 2, 5, 6, 1], ![1, 6, 2, 5, 0, 3, 4], true⟩,
      ⟨E14, ![3, 0, 4, 5, 2, 6, 1], ![1, 6, 2, 5, 3, 0, 4], true⟩,
      ⟨E14, ![3, 0, 4, 5, 6, 2, 1], ![1, 6, 2, 5, 3, 4, 0], true⟩,
      ⟨E13, ![4, 5, 0, 1, 2, 3, 6], ![6, 1, 2, 0, 3, 4, 5], false⟩,
      ⟨E14, ![3, 4, 0, 2, 5, 6, 1], ![6, 1, 2, 5, 0, 3, 4], true⟩,
      ⟨E14, ![3, 4, 0, 5, 2, 6, 1], ![6, 1, 2, 5, 3, 0, 4], true⟩,
      ⟨E14, ![3, 4, 0, 5, 6, 2, 1], ![6, 1, 2, 5, 3, 4, 0], true⟩,
      ⟨E14, ![0, 3, 4, 1, 2, 5, 6], ![1, 2, 6, 0, 3, 4, 5], true⟩,
      ⟨E14, ![0, 3, 4, 1, 5, 2, 6], ![1, 2, 6, 3, 0, 4, 5], true⟩,
      ⟨E14, ![0, 3, 4, 1, 5, 6, 2], ![1, 2, 6, 3, 4, 0, 5], true⟩,
      ⟨E13, ![0, 4, 5, 6, 1, 2, 3], ![1, 2, 6, 3, 4, 5, 0], false⟩,
      ⟨E14, ![3, 0, 4, 1, 2, 5, 6], ![1, 6, 2, 0, 3, 4, 5], true⟩,
      ⟨E14, ![3, 0, 4, 1, 5, 2, 6], ![1, 6, 2, 3, 0, 4, 5], true⟩,
      ⟨E14, ![3, 0, 4, 1, 5, 6, 2], ![1, 6, 2, 3, 4, 0, 5], true⟩,
      ⟨E13, ![4, 0, 5, 6, 1, 2, 3], ![1, 6, 2, 3, 4, 5, 0], false⟩,
      ⟨E14, ![3, 4, 0, 1, 2, 5, 6], ![6, 1, 2, 0, 3, 4, 5], true⟩,
      ⟨E14, ![3, 4, 0, 1, 5, 2, 6], ![6, 1, 2, 3, 0, 4, 5], true⟩,
      ⟨E14, ![3, 4, 0, 1, 5, 6, 2], ![6, 1, 2, 3, 4, 0, 5], true⟩,
      ⟨E13, ![4, 5, 0, 6, 1, 2, 3], ![6, 1, 2, 3, 4, 5, 0], false⟩]
  | 4, 3 => [⟨E14, ![0, 3, 4, 5, 1, 2, 6], ![1, 2, 5, 6, 0, 3, 4], false⟩,
      ⟨E14, ![0, 3, 4, 5, 1, 6, 2], ![1, 2, 5, 6, 3, 0, 4], false⟩,
      ⟨E14, ![0, 3, 4, 5, 6, 1, 2], ![1, 2, 5, 6, 3, 4, 0], false⟩,
      ⟨E14, ![3, 0, 4, 5, 1, 2, 6], ![1, 5, 2, 6, 0, 3, 4], false⟩,
      ⟨E14, ![3, 0, 4, 5, 1, 6, 2], ![1, 5, 2, 6, 3, 0, 4], false⟩,
      ⟨E14, ![3, 0, 4, 5, 6, 1, 2], ![1, 5, 2, 6, 3, 4, 0], false⟩,
      ⟨E14, ![3, 4, 0, 5, 1, 2, 6], ![1, 5, 6, 2, 0, 3, 4], false⟩,
      ⟨E14, ![3, 4, 0, 5, 1, 6, 2], ![1, 5, 6, 2, 3, 0, 4], false⟩,
      ⟨E14, ![3, 4, 0, 5, 6, 1, 2], ![1, 5, 6, 2, 3, 4, 0], false⟩,
      ⟨E13, ![3, 4, 5, 0, 1, 2, 6], ![6, 1, 2, 3, 0, 4, 5], true⟩,
      ⟨E13, ![3, 4, 5, 0, 1, 6, 2], ![6, 1, 2, 3, 4, 0, 5], true⟩,
      ⟨E13, ![3, 4, 5, 0, 6, 1, 2], ![6, 1, 2, 3, 4, 5, 0], true⟩,
      ⟨E13, ![0, 3, 4, 5, 1, 2, 6], ![1, 2, 3, 6, 0, 4, 5], true⟩,
      ⟨E13, ![0, 3, 4, 5, 1, 6, 2], ![1, 2, 3, 6, 4, 0, 5], true⟩,
      ⟨E13, ![0, 3, 4, 5, 6, 1, 2], ![1, 2, 3, 6, 4, 5, 0], true⟩,
      ⟨E14, ![5, 0, 3, 4, 1, 2, 6], ![2, 5, 6, 1, 0, 3, 4], false⟩,
      ⟨E14, ![5, 0, 3, 4, 1, 6, 2], ![2, 5, 6, 1, 3, 0, 4], false⟩,
      ⟨E14, ![5, 0, 3, 4, 6, 1, 2], ![2, 5, 6, 1, 3, 4, 0], false⟩,
      ⟨E14, ![5, 3, 0, 4, 1, 2, 6], ![5, 2, 6, 1, 0, 3, 4], false⟩,
      ⟨E14, ![5, 3, 0, 4, 1, 6, 2], ![5, 2, 6, 1, 3, 0, 4], false⟩,
      ⟨E14, ![5, 3, 0, 4, 6, 1, 2], ![5, 2, 6, 1, 3, 4, 0], false⟩,
      ⟨E14, ![5, 3, 4, 0, 1, 2, 6], ![5, 6, 2, 1, 0, 3, 4], false⟩,
      ⟨E14, ![5, 3, 4, 0, 1, 6, 2], ![5, 6, 2, 1, 3, 0, 4], false⟩,
      ⟨E14, ![5, 3, 4, 0, 6, 1, 2], ![5, 6, 2, 1, 3, 4, 0], false⟩]
  | 4, 4 => [⟨E15, ![4, 5, 6, 0, 1, 2, 3, 7], ![7, 1, 2, 3, 0, 4, 5, 6], false⟩,
      ⟨E15, ![4, 5, 6, 0, 7, 1, 2, 3], ![7, 1, 2, 3, 4, 5, 6, 0], false⟩,
      ⟨E15, ![0, 4, 5, 6, 1, 2, 3, 7], ![1, 2, 3, 7, 0, 4, 5, 6], false⟩,
      ⟨E15, ![0, 4, 5, 6, 7, 1, 2, 3], ![1, 2, 3, 7, 4, 5, 6, 0], false⟩]
  | _, _ => []

/-! ### The check (`native_decide`) -/

/-- The check of every ordered pair of members, each in both orientations. -/
def BJAll (certs : (m1 m2 : ℕ) → List (IsoCert (m1 + m2))) : Prop :=
  ∀ m1 < 9, ∀ G1 ∈ membersOfSize m1, ∀ t1 : Bool, ∀ m2 < 9, ∀ G2 ∈ membersOfSize m2,
    ∀ t2 : Bool, BJClosed (orient G1 t1) (orient G2 t2) (certs m1 m2)

instance (certs : (m1 m2 : ℕ) → List (IsoCert (m1 + m2))) : Decidable (BJAll certs) := by
  unfold BJAll; infer_instance

/-- **The bridge joins of two members are closed.** -/
theorem bjAll : BJAll bjCerts := by native_decide

theorem membersOfSize_lt {n : ℕ} {G : Matrix (Fin n) (Fin n) ℕ} (hG : G ∈ membersOfSize n) :
    n < 9 := by
  by_contra h; push_neg at h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
  simp [membersOfSize] at hG

/-! ### The real graph -/

section Real

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- An enumeration of a finset, as an embedding whose image is the finset. -/
def enumEmb {α : Type*} {S : Finset α} {n : ℕ} (e : Fin n ≃ S) : Fin n ↪ α :=
  ⟨fun k => (e k : α), fun a b h => e.injective (Subtype.ext h)⟩

theorem eq_map_enumEmb {α : Type*} {S : Finset α} {n : ℕ} (e : Fin n ≃ S) :
    S = univ.map (enumEmb e) := by
  ext x
  simp only [mem_map, mem_univ, true_and, enumEmb, Function.Embedding.coeFn_mk]
  constructor
  · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
  · rintro ⟨k, rfl⟩; exact (e k).2

/-- A member part, enumerated so that it is the member in some orientation. -/
theorem IsMemberPart.exists_orient {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}
    (h : IsMemberPart A R C) : ∃ (n : ℕ) (eR : Fin n ≃ R) (eC : Fin n ≃ C),
      ∃ G ∈ membersOfSize n, ∃ t : Bool, ∀ i j, A (eR i) (eC j) = orient G t i j := by
  obtain ⟨n, eR, eC, G, hG, hX⟩ := h.exists_eq
  rcases hX with hX | hX
  · exact ⟨n, eR, eC, G, hG, false, fun i j => by rw [hX]; rfl⟩
  · exact ⟨n, eR, eC, G, hG, true, fun i j => by rw [hX]; rfl⟩

/-- **Bridge joins of two members, real graph.** Let `H = (RS ∪ RT, CS ∪ CT)` have the single edge
`s t` (`s ∈ RS`, `t ∈ CT`) between `S = (RS, CS)` and `T = (RT, CT)`. If `S` and `T` are member
parts and `H` has minimum degree `≥ 2`, then `pm(H) ≤ c* Ψ(H)` or `H` is a member part. -/
theorem bridge_join_member {A : ι → κ → ℕ} {RS RT : Finset ι} {CS CT : Finset κ}
    (h01 : ZeroOneOn A (RS ∪ RT) (CS ∪ CT)) (hR : Disjoint RS RT) (hC : Disjoint CS CT)
    {s : ι} {t : κ} (hs : s ∈ RS) (ht : t ∈ CT) (hst : A s t ≠ 0)
    (h1 : ∀ i ∈ RS, ∀ j ∈ CT, (i, j) ≠ (s, t) → A i j = 0) (h2 : ∀ i ∈ RT, ∀ j ∈ CS, A i j = 0)
    (hmS : IsMemberPart A RS CS) (hmT : IsMemberPart A RT CT)
    (hr2 : ∀ i ∈ RS ∪ RT, 2 ≤ rdeg A (CS ∪ CT) i) (hc2 : ∀ j ∈ CS ∪ CT, 2 ≤ cdeg A (RS ∪ RT) j) :
    IHBound A (RS ∪ RT) (CS ∪ CT) cStar ∨ IsMemberPart A (RS ∪ RT) (CS ∪ CT) := by
  obtain ⟨n1, eRS, eCS, G1, hG1, t1, hS⟩ := IsMemberPart.exists_orient hmS
  obtain ⟨n2, eRT, eCT, G2, hG2, t2, hT⟩ := IsMemberPart.exists_orient hmT
  set eH := sumEnum (enumEmb eRS) (eq_map_enumEmb eRS) eRT hR with heH
  set eH' := sumEnum (enumEmb eCS) (eq_map_enumEmb eCS) eCT hC with heH'
  set F : Matrix (Fin (n1 + n2)) (Fin (n1 + n2)) ℕ := Matrix.of fun k l => A (eH k) (eH' l)
    with hF
  set a0 : Fin n1 := eRS.symm ⟨s, hs⟩ with ha0
  set c0 : Fin n2 := eCT.symm ⟨t, ht⟩ with hc0
  have hsa : (eRS a0 : ι) = s := by simp [ha0]
  have htc : (eCT c0 : κ) = t := by simp [hc0]
  have hFeq : F = bjMat (orient G1 t1) (orient G2 t2) a0 c0 := by
    ext k l
    induction k using Fin.addCases with
    | left x =>
      induction l using Fin.addCases with
      | left y =>
        simp only [hF, heH, heH', Matrix.of_apply, sumEnum_castAdd, joinMat_cc]
        exact hS x y
      | right y =>
        simp only [hF, heH, heH', Matrix.of_apply, sumEnum_castAdd, sumEnum_natAdd, joinMat_cn,
          mem_singleton, Prod.mk.injEq]
        show A (eRS x) (eCT y) = _
        by_cases hxy : x = a0 ∧ y = c0
        · obtain ⟨rfl, rfl⟩ := hxy
          rw [if_pos ⟨rfl, rfl⟩, hsa, htc]
          have := h01 s (mem_union_left _ hs) t (mem_union_right _ ht); omega
        · rw [if_neg hxy]
          refine h1 _ (eRS x).2 _ (eCT y).2 fun e => hxy ⟨?_, ?_⟩
          · rw [ha0]; apply eRS.injective; simp only [Equiv.apply_symm_apply]
            exact Subtype.ext (Prod.mk.inj e).1
          · rw [hc0]; apply eCT.injective; simp only [Equiv.apply_symm_apply]
            exact Subtype.ext (Prod.mk.inj e).2
    | right x =>
      induction l using Fin.addCases with
      | left y =>
        simp only [hF, heH, heH', Matrix.of_apply, sumEnum_castAdd, sumEnum_natAdd, joinMat_nc,
          not_mem_empty, if_false]
        exact h2 _ (eRT x).2 _ (eCS y).2
      | right y =>
        simp only [hF, heH, heH', Matrix.of_apply, sumEnum_natAdd, joinMat_nn]
        exact hT x y
  have hrow : ∀ k, rowDeg F k = rdeg A (CS ∪ CT) (eH k) := rowDeg_of_enum A eH eH' h01
  have hcol : ∀ l, colDeg F l = cdeg A (RS ∪ RT) (eH' l) := colDeg_of_enum A eH eH' h01
  have key := bj_sound (bjAll n1 (membersOfSize_lt hG1) G1 hG1 t1 n2 (membersOfSize_lt hG2) G2
    hG2 t2) a0 c0 (fun i => by rw [← hFeq, hrow]; exact hr2 _ (eH i).2)
    (fun j => by rw [← hFeq, hcol]; exact hc2 _ (eH' j).2)
  rw [← hFeq] at key
  exact closure_real_of h01 eH eH' key

end Real

end BridgeJoin

end ABW
