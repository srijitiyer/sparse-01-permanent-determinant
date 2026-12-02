import ABWDetCut
import ABWDetThick

/-!
# P4\* for `|det|`, part 4: joins of two members (infrastructure)

The case of P4\* where the outside `R = H - Z` is itself a member part: `H` is a join of an
admitted member `G1` (the side `Z`) and a member `G2` of `E_det` by 2 or 3 edges. The permanent
check (`ABWClosure12`, `PJClosed`) is reused with three changes:
* **the filter** is no containment (`NoContainM` of the join) in place of `C4Local`;
* **the exact fallback**: a frame whose permanent (computed exactly by the permanent's formula
  `pjP`, an upper bound for `|det|`) is exceptional may still have `h_det ≤ c*`; then `|det|` of the
  join is computed exactly (`absDetRec`);
* **certificates** are to members of `E_det`.

So the coarse test, the thresholds and the data (`pjData`, `pjP`, `jSum`, `PJCoarse`, `PJThr`) are
the permanent's. The soundness (`pj_soundD`) goes through `h_det ≤ h` (`hRatioDet_le_hRatio`).

Counts (`runs/lean_support/pairjoin_lean.py`, this parameterization): 4,251,944 frames; frames
satisfying the hypotheses (minimum degree `≥ 2`, endpoints of degree `≥ 3`, no containment) with an
exceptional permanent: 300, all with `Z = C₆` (216) or `θ(3,3,3)` (84), of order 6–8; of these 108
are exceptional for `|det|`, all isomorphic to `E11` or `E12`, and 192 have `h_det ≤ c*`.

* `pj_soundD`, `pj_closureD`, `pj_closure_allD`: the check, completeness, both orientations of the
  outside member.
* `p4star_outside_memberD`: the real-graph form (as `p4star_outside_member`), with the check as a
  hypothesis.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace ABW

namespace PairJoin

variable {n1 n2 : ℕ}

/-- `h_det ≤ c*` from the integer test with the exact `|det|`. -/
theorem hRatioDet_le_of_not_exc {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ} {p Dp Dm : ℕ}
    (hp : absDet M = p) (hDp : defPlus M = Dp) (hDm : defMinus M = Dm)
    (h : ¬ExcTest n p Dp Dm) : hRatioDet M ≤ cStar := by
  rw [← not_lt, cStar_lt_hRatioDet_iff, hp, hDp, hDm]; exact h

/-! ### The check -/

/-- The hypotheses on a frame for `|det|`, tested only when the threshold fails: minimum degree
`≥ 2`, outside endpoints of degree `≥ 3`, and no containment. -/
def PJHypD (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ)
    (P : Finset (Fin n1 × Fin n2)) (Q : Finset (Fin n2 × Fin n1)) : Prop :=
  (∀ i, 2 ≤ rowDeg (joinMat G1 G2 P Q) i) ∧ (∀ j, 2 ≤ colDeg (joinMat G1 G2 P Q) j) ∧
  (∀ e ∈ P, 3 ≤ colDeg (joinMat G1 G2 P Q) (Fin.natAdd n1 e.2)) ∧
  (∀ f ∈ Q, 3 ≤ rowDeg (joinMat G1 G2 P Q) (Fin.natAdd n1 f.1)) ∧
  NoContainM (joinMat G1 G2 P Q)

set_option synthInstance.maxSize 2000 in
instance (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ)
    (P : Finset (Fin n1 × Fin n2)) (Q : Finset (Fin n2 × Fin n1)) :
    Decidable (PJHypD G1 G2 P Q) := by
  unfold PJHypD; infer_instance

/-- One frame passes for `|det|`: its permanent is below the threshold, or (only then tested) it
violates a hypothesis, or its exact `|det|` is not exceptional, or it is isomorphic to a member of
`E_det` by a certificate. -/
def PJFrameOKD (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ)
    (certs : List (IsoCert (n1 + n2))) (d : PJData)
    (P : Finset (Fin n1 × Fin n2)) (Q : Finset (Fin n2 × Fin n1)) : Prop :=
  pjP d P Q ≤ tabGet d.thr (P.card + Q.card) (jSum d P Q) ∨ ¬PJHypD G1 G2 P Q ∨
    ¬ExcTest (n1 + n2) (absDetRec (arrMat (n1 + n2) (toArr (joinMat G1 G2 P Q))))
      (d.dp12 - jSum d P Q) (d.dm12 + 2 * (P.card + Q.card) - jSum d P Q) ∨
    ∃ c ∈ certs, c.G ∈ membersDetOfSize (n1 + n2) ∧ IsoBy (joinMat G1 G2 P Q) c.G c.σ c.τ c.tr

set_option synthInstance.maxSize 2000 in
instance (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ)
    (certs : List (IsoCert (n1 + n2))) (d : PJData)
    (P : Finset (Fin n1 × Fin n2)) (Q : Finset (Fin n2 × Fin n1)) :
    Decidable (PJFrameOKD G1 G2 certs d P Q) := by
  unfold PJFrameOKD; infer_instance

/-- **The fine test for `|det|`**: every frame with 2 or 3 cut edges and at most `nblk` outside
endpoints passes. -/
def PJFineD (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ) (nblk : ℕ)
    (certs : List (IsoCert (n1 + n2))) (d : PJData) : Prop :=
  ∀ kp < 4, ∀ kq < 4, (kp + kq = 2 ∨ kp + kq = 3) →
    FAll ((univ : Finset (Fin n1 × Fin n2)).powersetCard kp) fun P =>
      FAll ((univ : Finset (Fin n2 × Fin n1)).powersetCard kq) fun Q =>
        (P.image Prod.snd).card + (Q.image Prod.fst).card ≤ nblk → PJFrameOKD G1 G2 certs d P Q

set_option synthInstance.maxSize 2000 in
instance (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ) (nblk : ℕ)
    (certs : List (IsoCert (n1 + n2))) (d : PJData) :
    Decidable (PJFineD G1 G2 nblk certs d) := by
  unfold PJFineD; infer_instance

/-- **The check of a pair for `|det|`**: the permanent's coarse test, or its thresholds and the
determinant fine test. -/
def PJClosedD (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ) (nblk : ℕ)
    (certs : List (IsoCert (n1 + n2))) (d : PJData) : Prop :=
  PJCoarse d (n1 + n2) ∨ (PJThr d (n1 + n2) ∧ PJFineD G1 G2 nblk certs d)

instance (G1 : Matrix (Fin n1) (Fin n1) ℕ) (G2 : Matrix (Fin n2) (Fin n2) ℕ) (nblk : ℕ)
    (certs : List (IsoCert (n1 + n2))) (d : PJData) :
    Decidable (PJClosedD G1 G2 nblk certs d) := by
  unfold PJClosedD; infer_instance

/-! ### Soundness -/

/-- **Soundness of the determinant check.** Every frame of a checked pair with 2 or 3 cut edges, at
most `nblk` outside endpoints, and the hypotheses `PJHypD` has `h_det ≤ c*` or is isomorphic to a
member of `E_det`. -/
theorem pj_soundD {G1 : Matrix (Fin n1) (Fin n1) ℕ} {G2 : Matrix (Fin n2) (Fin n2) ℕ} {nblk : ℕ}
    {certs : List (IsoCert (n1 + n2))} (hchk : PJClosedD G1 G2 nblk certs (pjData G1 G2))
    {P : Finset (Fin n1 × Fin n2)} {Q : Finset (Fin n2 × Fin n1)}
    (hk : P.card + Q.card = 2 ∨ P.card + Q.card = 3)
    (hnb : (P.image Prod.snd).card + (Q.image Prod.fst).card ≤ nblk) (hyp : PJHypD G1 G2 P Q) :
    FrameConcl (joinMat G1 G2 P Q) := by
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
      hRatioDet (joinMat G1 G2 P Q) ≤ cStar := fun h =>
    (hRatioDet_le_hRatio _).trans (hRatio_le_of_not_exc hperm (by omega) (by omega) h)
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
      calc pjP (pjData G1 G2) P Q ≤
            (pjData G1 G2).pm12 + P.card * Q.card * (pjData G1 G2).M12 := hpb
        _ ≤ (pjData G1 G2).pm12 + 1 * (pjData G1 G2).M12 := by gcongr
        _ = (pjData G1 G2).pm12 + (pjData G1 G2).M12 := by ring
    · have hm := mul_le_two_of_add_eq_three h3
      rw [h3] at h1
      refine hc.2 (excTest_mono ?_ h1)
      calc pjP (pjData G1 G2) P Q ≤
            (pjData G1 G2).pm12 + P.card * Q.card * (pjData G1 G2).M12 := hpb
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
    · left
      refine hRatioDet_le_of_not_exc ?_ (by omega) (by omega) hne
      rw [arrMat_toArr, absDetRec_eq]
    · right
      obtain ⟨c, -, hcG, hiso⟩ := hcert
      exact ⟨c.G, hcG, c.σ, c.τ, c.tr, hiso⟩

/-! ### Completeness -/

/-- **Completeness of the pair frames for `|det|`.** Let `F` (0-1, no containment) have the member
`G1` on its first `n1` rows and columns and `G2` on its last `n2`, up to permutations of each block,
with 2 or 3 cut edges, at most `nblk` endpoints in the second block, each of degree `≥ 3`, and
minimum degree `≥ 2`. If the pair is checked, then `h_det(F) ≤ c*` or `F` is isomorphic to a member
of `E_det`. -/
theorem pj_closureD {G1 : Matrix (Fin n1) (Fin n1) ℕ} {G2 : Matrix (Fin n2) (Fin n2) ℕ} {nblk : ℕ}
    {certs : List (IsoCert (n1 + n2))} (hchk : PJClosedD G1 G2 nblk certs (pjData G1 G2))
    (F : Matrix (Fin (n1 + n2)) (Fin (n1 + n2)) ℕ) (h01 : IsZeroOne F) (hnc : NoContainM F)
    (σ1 τ1 : Equiv.Perm (Fin n1)) (σ2 τ2 : Equiv.Perm (Fin n2))
    (hZ : ∀ i j, F (Fin.castAdd n2 i) (Fin.castAdd n2 j) = G1 (σ1 i) (τ1 j))
    (hR : ∀ i j, F (Fin.natAdd n1 i) (Fin.natAdd n1 j) = G2 (σ2 i) (τ2 j))
    (hk : (cutP F).card + (cutQ F).card = 2 ∨ (cutP F).card + (cutQ F).card = 3)
    (hnb : ((cutP F).image Prod.snd).card + ((cutQ F).image Prod.fst).card ≤ nblk)
    (hdP : ∀ x ∈ cutP F, 3 ≤ colDeg F (Fin.natAdd n1 x.2))
    (hdQ : ∀ x ∈ cutQ F, 3 ≤ rowDeg F (Fin.natAdd n1 x.1))
    (hr2 : ∀ i, 2 ≤ rowDeg F i) (hc2 : ∀ j, 2 ≤ colDeg F j) : FrameConcl F := by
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
  refine (pj_soundD hchk ?_ ?_ ?_).of_perm (sumPerm σ1 σ2) (sumPerm τ1 τ2) hFM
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
      hnc.of_perm (sumPerm σ1 σ2) (sumPerm τ1 τ2) hFM⟩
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

/-- The check of a member `G1` (as the side `Z`, in one orientation) against every member `G2` of
`E_det` in both orientations, for `|det|`. -/
def PJAllD (G1 : Matrix (Fin n1) (Fin n1) ℕ) (nblk : ℕ)
    (certs : (m : ℕ) → List (IsoCert (n1 + m))) : Prop :=
  ∀ m < 9, ∀ G2 ∈ membersDetOfSize m,
    PJClosedD G1 G2 nblk (certs m) (pjData G1 G2) ∧
      PJClosedD G1 G2ᵀ nblk (certs m) (pjData G1 G2ᵀ)

instance (G1 : Matrix (Fin n1) (Fin n1) ℕ) (nblk : ℕ)
    (certs : (m : ℕ) → List (IsoCert (n1 + m))) : Decidable (PJAllD G1 nblk certs) := by
  unfold PJAllD; infer_instance

/-- **The pair frames for `|det|`, the outside member in either orientation.** -/
theorem pj_closure_allD {G1 : Matrix (Fin n1) (Fin n1) ℕ} {nblk : ℕ}
    {certs : (m : ℕ) → List (IsoCert (n1 + m))} (hall : PJAllD G1 nblk certs)
    (G2 : Matrix (Fin n2) (Fin n2) ℕ) (hG2 : G2 ∈ membersDetOfSize n2)
    (F : Matrix (Fin (n1 + n2)) (Fin (n1 + n2)) ℕ) (h01 : IsZeroOne F) (hnc : NoContainM F)
    (σ1 τ1 : Equiv.Perm (Fin n1))
    (hZ : ∀ i j, F (Fin.castAdd n2 i) (Fin.castAdd n2 j) = G1 (σ1 i) (τ1 j))
    (σ2 τ2 : Equiv.Perm (Fin n2)) (tr2 : Bool)
    (hR : ∀ i j, F (Fin.natAdd n1 i) (Fin.natAdd n1 j) =
      if tr2 then G2 (τ2 j) (σ2 i) else G2 (σ2 i) (τ2 j))
    (hk : (cutP F).card + (cutQ F).card = 2 ∨ (cutP F).card + (cutQ F).card = 3)
    (hnb : ((cutP F).image Prod.snd).card + ((cutQ F).image Prod.fst).card ≤ nblk)
    (hdP : ∀ x ∈ cutP F, 3 ≤ colDeg F (Fin.natAdd n1 x.2))
    (hdQ : ∀ x ∈ cutQ F, 3 ≤ rowDeg F (Fin.natAdd n1 x.1))
    (hr2 : ∀ i, 2 ≤ rowDeg F i) (hc2 : ∀ j, 2 ≤ colDeg F j) : FrameConcl F := by
  have hn2 : n2 < 9 := by
    by_contra h; push_neg at h
    obtain ⟨k, rfl⟩ : ∃ k, n2 = k + 9 := ⟨n2 - 9, by omega⟩
    simp [membersDetOfSize] at hG2
  have hchk := hall n2 hn2 G2 hG2
  cases tr2 with
  | false =>
    exact pj_closureD hchk.1 F h01 hnc σ1 τ1 σ2 τ2 hZ (fun i j => by simpa using hR i j) hk hnb
      hdP hdQ hr2 hc2
  | true =>
    exact pj_closureD hchk.2 F h01 hnc σ1 τ1 σ2 τ2 hZ (fun i j => by simpa using hR i j) hk hnb
      hdP hdQ hr2 hc2

/-! ### The real-graph form -/

section P4

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

open CutGadget Cut

/-- **P4\* for `|det|` when the other side is a member.** `H = (RS ∪ RT, CS ∪ CT)` is 0-1 without
containment; its side `Z = (RS, CS)` is the admitted member `G1` (by `zr`, `zc`); `OR`, `OC` are
the outside vertices with cut edges, 2 or 3 cut edges, at most `pjNblk n1` endpoints, each of degree
`≥ 3`; minimum degree `≥ 2`. If the other side `(RT, CT)` is a member part of `E_det` and `G1` is
checked (`PJAllD`), then `|det H| ≤ c* Ψ(H)` or `H` itself is a member part of `E_det`. -/
theorem p4star_outside_memberD {A : ι → κ → ℕ} {RS RT OR : Finset ι} {CS CT OC : Finset κ}
    {n1 : ℕ} {zr : Fin n1 ↪ ι} {zc : Fin n1 ↪ κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) (hOR : OR ⊆ RT) (hOC : OC ⊆ CT)
    (h01 : ZeroOneOn A (RS ∪ RT) (CS ∪ CT)) (hnc : NoContain A (RS ∪ RT) (CS ∪ CT))
    (hzr : RS = univ.map zr) (hzc : CS = univ.map zc)
    (hORe : ∀ i ∈ RT, i ∈ OR ↔ ∃ z ∈ CS, A i z ≠ 0)
    (hOCe : ∀ j ∈ CT, j ∈ OC ↔ ∃ z ∈ RS, A z j ≠ 0)
    (hk : (realCfg A RS RT CS CT OR OC).edges.card = 2 ∨
      (realCfg A RS RT CS CT OR OC).edges.card = 3)
    (hdR : ∀ i ∈ OR, 3 ≤ rdeg A (CS ∪ CT) i) (hdC : ∀ j ∈ OC, 3 ≤ cdeg A (RS ∪ RT) j)
    {G1 : Matrix (Fin n1) (Fin n1) ℕ} {certs : (m : ℕ) → List (IsoCert (n1 + m))}
    (hall : PJAllD G1 (pjNblk n1) certs)
    (hG : ∀ x y, A (zr x) (zc y) = G1 x y)
    (hnb : OR.card + OC.card ≤ pjNblk n1) (hm : IsMemberPartD A RT CT)
    (hr2 : ∀ i ∈ RS ∪ RT, 2 ≤ rdeg A (CS ∪ CT) i)
    (hc2 : ∀ j ∈ CS ∪ CT, 2 ≤ cdeg A (RS ∪ RT) j) :
    IHBoundD A (RS ∪ RT) (CS ∪ CT) cStar ∨ IsMemberPartD A (RS ∪ RT) (CS ∪ CT) := by
  obtain ⟨n2, eR, eC, G2, hG2, hX⟩ := hm.exists_eq
  set eH := sumEnum zr hzr eR hR with heH
  set eH' := sumEnum zc hzc eC hC with heH'
  set F : Matrix (Fin (n1 + n2)) (Fin (n1 + n2)) ℕ := Matrix.of fun k l => A (eH k) (eH' l)
    with hF
  have hmemR : ∀ k, (eH k : ι) ∈ RS ∪ RT := fun k => (eH k).2
  have hmemC : ∀ l, (eH' l : κ) ∈ CS ∪ CT := fun l => (eH' l).2
  have hzR : ∀ a, zr a ∈ RS := fun a => hzr ▸ mem_map_of_mem zr (mem_univ a)
  have hzC : ∀ a, zc a ∈ CS := fun a => hzc ▸ mem_map_of_mem zc (mem_univ a)
  have hF01 : IsZeroOne F := fun k l => h01 _ (hmemR k) _ (hmemC l)
  have hFnc : NoContainM F := noContainM_of_enum h01 hnc eH eH'
  have Fcc : ∀ a b, F (Fin.castAdd n2 a) (Fin.castAdd n2 b) = A (zr a) (zc b) := by
    intro a b; simp [hF, heH, heH']
  have Fcn : ∀ a c, F (Fin.castAdd n2 a) (Fin.natAdd n1 c) = A (zr a) (eC c) := by
    intro a c; simp [hF, heH, heH']
  have Fnc : ∀ r b, F (Fin.natAdd n1 r) (Fin.castAdd n2 b) = A (eR r) (zc b) := by
    intro r b; simp [hF, heH, heH']
  have Fnn : ∀ r c, F (Fin.natAdd n1 r) (Fin.natAdd n1 c) = A (eR r) (eC c) := by
    intro r c; simp [hF, heH, heH']
  -- the cut edges of `H` are those of `F`
  set φP : Fin n1 × Fin n2 ↪ ι × κ := ⟨fun x => (zr x.1, (eC x.2 : κ)), fun x y hxy => by
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (zr.injective hxy.1) (eC.injective (Subtype.ext hxy.2))⟩ with hφP
  set φQ : Fin n2 × Fin n1 ↪ ι × κ := ⟨fun x => ((eR x.1 : ι), zc x.2), fun x y hxy => by
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (eR.injective (Subtype.ext hxy.1)) (zc.injective hxy.2)⟩ with hφQ
  have hedges : (realCfg A RS RT CS CT OR OC).edges = (cutP F).map φP ∪ (cutQ F).map φQ := by
    ext ⟨i, j⟩
    simp only [Cfg.edges, realCfg, mem_filter, cutPairs, mem_union, mem_product, mem_map]
    constructor
    · rintro ⟨⟨hi, hj⟩ | ⟨hi, hj⟩, hA⟩
      · rw [hzr] at hi
        obtain ⟨a, -, rfl⟩ := mem_map.mp hi
        left
        refine ⟨(a, eC.symm ⟨j, hOC hj⟩), ?_, by simp [hφP]⟩
        simp only [cutP, mem_filter, mem_univ, true_and, Fcn, Equiv.apply_symm_apply]
        exact hA
      · rw [hzc] at hj
        obtain ⟨b, -, rfl⟩ := mem_map.mp hj
        right
        refine ⟨(eR.symm ⟨i, hOR hi⟩, b), ?_, by simp [hφQ]⟩
        simp only [cutQ, mem_filter, mem_univ, true_and, Fnc, Equiv.apply_symm_apply]
        exact hA
    · rintro (⟨⟨a, c⟩, hx, hxe⟩ | ⟨⟨r, b⟩, hx, hxe⟩)
      · simp only [hφP, Function.Embedding.coeFn_mk, Prod.mk.injEq] at hxe
        obtain ⟨rfl, rfl⟩ := hxe
        simp only [cutP, mem_filter, mem_univ, true_and, Fcn] at hx
        refine ⟨Or.inl ⟨hzR a, (hOCe _ (eC c).2).mpr ⟨zr a, hzR a, hx⟩⟩, hx⟩
      · simp only [hφQ, Function.Embedding.coeFn_mk, Prod.mk.injEq] at hxe
        obtain ⟨rfl, rfl⟩ := hxe
        simp only [cutQ, mem_filter, mem_univ, true_and, Fnc] at hx
        refine ⟨Or.inr ⟨(hORe _ (eR r).2).mpr ⟨zc b, hzC b, hx⟩, hzC b⟩, hx⟩
  have hdisj : Disjoint ((cutP F).map φP) ((cutQ F).map φQ) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨⟨a, c⟩, -, rfl⟩ := mem_map.mp hx
    obtain ⟨⟨r, b⟩, -, he⟩ := mem_map.mp hx'
    simp only [hφP, hφQ, Function.Embedding.coeFn_mk, Prod.mk.injEq] at he
    exact disjoint_left.mp hR (hzR a) (he.1 ▸ (eR r).2)
  have hk' : (cutP F).card + (cutQ F).card = 2 ∨ (cutP F).card + (cutQ F).card = 3 := by
    have := hk
    rwa [hedges, card_union_of_disjoint hdisj, card_map, card_map] at this
  have hOC' : ((cutP F).image Prod.snd).map ⟨fun c => (eC c : κ), fun c c' hc =>
      eC.injective (Subtype.ext hc)⟩ = OC := by
    ext j
    simp only [mem_map, mem_image, Function.Embedding.coeFn_mk, cutP, mem_filter, mem_univ,
      true_and, Prod.exists, exists_and_right, exists_eq_right, Fcn]
    constructor
    · rintro ⟨c, ⟨a, ha⟩, rfl⟩
      exact (hOCe _ (eC c).2).mpr ⟨zr a, hzR a, ha⟩
    · intro hj
      obtain ⟨z, hz, hA⟩ := (hOCe j (hOC hj)).mp hj
      rw [hzr] at hz
      obtain ⟨a, -, rfl⟩ := mem_map.mp hz
      exact ⟨eC.symm ⟨j, hOC hj⟩, ⟨a, by simpa using hA⟩, by simp⟩
  have hOR' : ((cutQ F).image Prod.fst).map ⟨fun r => (eR r : ι), fun r r' hr =>
      eR.injective (Subtype.ext hr)⟩ = OR := by
    ext i
    simp only [mem_map, mem_image, Function.Embedding.coeFn_mk, cutQ, mem_filter, mem_univ,
      true_and, Prod.exists, exists_and_right, exists_eq_right, Fnc]
    constructor
    · rintro ⟨r, ⟨b, hb⟩, rfl⟩
      exact (hORe _ (eR r).2).mpr ⟨zc b, hzC b, hb⟩
    · intro hi
      obtain ⟨z, hz, hA⟩ := (hORe i (hOR hi)).mp hi
      rw [hzc] at hz
      obtain ⟨b, -, rfl⟩ := mem_map.mp hz
      exact ⟨eR.symm ⟨i, hOR hi⟩, ⟨b, by simpa using hA⟩, by simp⟩
  have hnb' : ((cutP F).image Prod.snd).card + ((cutQ F).image Prod.fst).card ≤ pjNblk n1 := by
    have e1 := congrArg Finset.card hOC'
    have e2 := congrArg Finset.card hOR'
    rw [card_map] at e1 e2
    omega
  -- degrees
  have hrow : ∀ k, rowDeg F k = rdeg A (CS ∪ CT) (eH k) :=
    rowDeg_of_enum A eH eH' h01
  have hcol : ∀ l, colDeg F l = cdeg A (RS ∪ RT) (eH' l) :=
    colDeg_of_enum A eH eH' h01
  have hdP : ∀ x ∈ cutP F, 3 ≤ colDeg F (Fin.natAdd n1 x.2) := by
    rintro ⟨a, c⟩ hx
    simp only [cutP, mem_filter, mem_univ, true_and, Fcn] at hx
    rw [hcol, sumEnum_natAdd]
    exact hdC _ ((hOCe _ (eC c).2).mpr ⟨zr a, hzR a, hx⟩)
  have hdQ : ∀ x ∈ cutQ F, 3 ≤ rowDeg F (Fin.natAdd n1 x.1) := by
    rintro ⟨r, b⟩ hx
    simp only [cutQ, mem_filter, mem_univ, true_and, Fnc] at hx
    rw [hrow, sumEnum_natAdd]
    exact hdR _ ((hORe _ (eR r).2).mpr ⟨zc b, hzC b, hx⟩)
  have hr2' : ∀ i, 2 ≤ rowDeg F i := fun k => by rw [hrow]; exact hr2 _ (hmemR k)
  have hc2' : ∀ j, 2 ≤ colDeg F j := fun l => by rw [hcol]; exact hc2 _ (hmemC l)
  -- the pair-frame closure
  have hZ : ∀ i j, F (Fin.castAdd n2 i) (Fin.castAdd n2 j) =
      G1 ((Equiv.refl _) i) ((Equiv.refl _) j) := fun i j => by
    rw [Fcc, hG]; rfl
  have key : FrameConcl F := by
    rcases hX with hX | hX
    · exact pj_closure_allD hall G2 hG2 F hF01 hFnc (Equiv.refl _) (Equiv.refl _) hZ
        (Equiv.refl _) (Equiv.refl _) false (fun i j => by rw [Fnn, hX]; rfl) hk' hnb' hdP hdQ
        hr2' hc2'
    · exact pj_closure_allD hall G2 hG2 F hF01 hFnc (Equiv.refl _) (Equiv.refl _) hZ
        (Equiv.refl _) (Equiv.refl _) true (fun i j => by rw [Fnn, hX]; rfl) hk' hnb' hdP hdQ
        hr2' hc2'
  exact closure_real_ofD h01 eH eH' key

end P4

end PairJoin

end ABW
