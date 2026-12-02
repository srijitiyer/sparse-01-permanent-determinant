import ABWDetClosure3

/-!
# Milestone 8, fifth part: the thick lemma (member components hanging from two ends)

In the permanent proof a member component `Z` of a child, attached to the rest of the graph only
through a column `p` and a row `q`, met each of them in at most two vertices (Fact K, from
`C₄`-freeness), and with two in each class `h(Z) ≤ 1` (`split_part_le_one`). Without
`C₄`-freeness this fails: `p` may meet up to all rows of `Z`. What replaces it is **no
containment** (rule R⊆ comes first) together with three finite facts about the members of
`E_det`:

* **`h_det ≤ 1` except `K₂`, `C₆`, `θ(3,3,3)`** (`membersDet_hRatioDet_le_one`, kernel `decide`
  on the integer test `HUpper`): the other eleven members have `h_det ≤ 0.95`.
* **The thick lemma** (`thickData_E02`, `thickData_E03` and their transposes, kernel `decide`
  over all `2ⁿ · 2ⁿ` attachment patterns): a member attached through `p` (to the rows `S0`) and
  `q` (to the columns `S1`) without creating a containment pair and without a leaf satisfies
  * `C₆`: if `|S0| + |S1| ≥ 4` then `(|S0|, |S1|) = (2, 2)` or `(3, 3)`;
  * `θ(3,3,3)`: if `|S0| + |S1| ≥ 4` then `(|S0|, |S1|)` is one of
    `(1,3), (2,2), (2,3), (3,1), (3,2), (3,3), (4,4)`;
  * both: with exactly four attachment edges some vertex of degree 2 stays unattached.
  The matrix condition is `AttachOK`; `attachOK_of_noContain` transfers it from the graph.
* `K₂`, `M₈`, or an admitted member (`pjZDOfSize`: all others) with two or three attachment edges
  (a P4\* configuration, `HasP4D`).

**`memberPart_two_endsD`**, the determinant version of the permanent's `memberPart_two_ends`: a
member part hanging from `p` and `q` (both of degree `≥ 3`) in a graph without containment and
without P4\* configurations is `K₂`; or has `≥ 4` attachment edges and `h_det ≤ 1`; or is `M₈`
(`h ≤ 0.90465`) with a low attached vertex; or is **thick**: `C₆` or `θ(3,3,3)` with `≥ 4`
attachment edges, the patterns above, and (with exactly four) an unattached vertex of degree 2.

**`memberPart_two_endsD_le_K2`**, the bound behind the permanent's `comp_bound`: such a part has
`b ≤ 1.0591`, except a thick `C₆` attached as `(2,2)` or `(3,3)` (all its attached vertices then
have degree 3).

`HasP4D` (the P4\* configurations for `|det|`: an admitted member cut off by two or three edges
from at most `pjNblk` outside endpoints of degree `≥ 3`) is defined here; the rule itself is a
hypothesis of the thread step (`ABWDetStepThr`).
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace ABW

/-! ### Member data -/

/-- From the facts of a member, `h ≤ 1`. -/
theorem hRatio_le_one_of_facts {n e p Dp Dm : ℕ} {G : Matrix (Fin n) (Fin n) ℕ}
    (hf : ExcFacts G e p Dp Dm) (hu : HUpper n p Dp Dm 1 1) : hRatio G ≤ 1 := by
  have := (hRatio_le_iff_hUpper G 1 1 (by norm_num)).2
    (by rw [hf.perm, hf.dplus, hf.dminus]; exact hu)
  simpa using this

/-- The thick members: `C₆ = E02` and `θ(3,3,3) = E03`. -/
def thickOfSize : (n : ℕ) → List (Matrix (Fin n) (Fin n) ℕ)
  | 3 => [E02]
  | 4 => [E03]
  | _ => []

/-- `M₈ = E05`. -/
def m8OfSize : (n : ℕ) → List (Matrix (Fin n) (Fin n) ℕ)
  | 4 => [E05]
  | _ => []

/-- **The admitted members of `E_det` for P4\***: all members except `K₂` and `M₈`. -/
def pjZDOfSize : (n : ℕ) → List (Matrix (Fin n) (Fin n) ℕ)
  | 3 => [E02]
  | 4 => [E03]
  | 5 => [E06, E07, E08, E16]
  | 6 => [E09, E11]
  | 7 => [E12, E13, E14]
  | 8 => [E15]
  | _ => []

/-- **Every member of `E_det` other than `K₂`, `C₆` and `θ(3,3,3)` has `h_det ≤ 1`** (the largest
is `E09`, `0.9424`). -/
theorem membersDet_hRatioDet_le_one : ∀ n (G : Matrix (Fin n) (Fin n) ℕ),
    G ∈ membersDetOfSize n → G ∉ thickOfSize n → n ≠ 1 → hRatioDet G ≤ 1 := by
  intro n G hG hT hn1
  have key : ∀ {e p Dp Dm : ℕ}, ExcFacts G e p Dp Dm → HUpper n p Dp Dm 1 1 →
      hRatioDet G ≤ 1 := fun hf hu =>
    (hRatioDet_le_hRatio G).trans (hRatio_le_one_of_facts hf hu)
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n
    · simp [membersDetOfSize] at hG
    · exact absurd rfl hn1
    · simp [membersDetOfSize] at hG
    · simp only [membersDetOfSize, List.mem_singleton] at hG; subst hG
      exact absurd (by simp [thickOfSize]) hT
    · simp only [membersDetOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl
      · exact absurd (by simp [thickOfSize]) hT
      · exact key E05_facts (by decide +kernel)
    · simp only [membersDetOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl | rfl
      · exact key E06_facts (by decide +kernel)
      · exact key E07_facts (by decide +kernel)
      · exact key E08_facts (by decide +kernel)
      · exact E16_hRatioDet_le.trans (by norm_num)
    · simp only [membersDetOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl
      · exact key E09_facts (by decide +kernel)
      · exact key E11_facts (by decide +kernel)
    · simp only [membersDetOfSize, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hG
      rcases hG with rfl | rfl | rfl
      · exact key E12_facts (by decide +kernel)
      · exact key E13_facts (by decide +kernel)
      · exact key E14_facts (by decide +kernel)
    · simp only [membersDetOfSize, List.mem_singleton] at hG; subst hG
      exact key E15_facts (by decide +kernel)
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    simp [membersDetOfSize] at hG

/-- **Every member of `E_det` is `K₂`, `M₈` or admitted.** -/
theorem membersDet_split : ∀ n (G : Matrix (Fin n) (Fin n) ℕ), G ∈ membersDetOfSize n →
    n = 1 ∨ G ∈ m8OfSize n ∨ G ∈ pjZDOfSize n := by
  intro n G hG
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n <;> simp only [membersDetOfSize, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hG
    · exact Or.inl rfl
    · subst hG; exact Or.inr (Or.inr (by simp [pjZDOfSize]))
    · rcases hG with rfl | rfl
      · exact Or.inr (Or.inr (by simp [pjZDOfSize]))
      · exact Or.inr (Or.inl (by simp [m8OfSize]))
    all_goals exact Or.inr (Or.inr (by simp [pjZDOfSize, hG]))
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    simp [membersDetOfSize] at hG

/-- The thick members are members. -/
theorem thick_mem {n : ℕ} {G : Matrix (Fin n) (Fin n) ℕ} (hG : G ∈ thickOfSize n) :
    G ∈ membersDetOfSize n := by
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n <;> simp [thickOfSize] at hG <;> subst hG <;> simp [membersDetOfSize]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    simp [thickOfSize] at hG

/-! ### The thick lemma: attachment patterns of `C₆` and `θ(3,3,3)` (kernel `decide`) -/

/-- **The attachment conditions** of a member `X` hanging from an outside column `p` (adjacent to
the rows `S0`) and an outside row `q` (adjacent to the columns `S1`), in a graph of minimum degree
`≥ 2` without containment: no leaf; no two rows (columns) with nested neighbourhoods, the
attachment counted; no column whose neighbours all lie in `S0` without being adjacent to `q`
(`N(z) ⊆ N(p)`), and no row whose neighbours all lie in `S1` without being adjacent to `p`
(`N(z) ⊆ N(q)`). -/
def AttachOK {n : ℕ} (X : Matrix (Fin n) (Fin n) ℕ) (S0 S1 : Fin n → Bool) : Prop :=
  (∀ i, 2 ≤ rowDeg X i + (if S0 i then 1 else 0)) ∧
  (∀ j, 2 ≤ colDeg X j + (if S1 j then 1 else 0)) ∧
  (∀ i i', i ≠ i' → ¬ ((∀ j, X i j ≤ X i' j) ∧ (S0 i = true → S0 i' = true))) ∧
  (∀ j j', j ≠ j' → ¬ ((∀ i, X i j ≤ X i j') ∧ (S1 j = true → S1 j' = true))) ∧
  (∀ j, S1 j = false → ¬ ∀ i, X i j ≠ 0 → S0 i = true) ∧
  (∀ i, S0 i = false → ¬ ∀ j, X i j ≠ 0 → S1 j = true)

instance {n : ℕ} (X : Matrix (Fin n) (Fin n) ℕ) (S0 S1 : Fin n → Bool) :
    Decidable (AttachOK X S0 S1) := by
  unfold AttachOK; infer_instance

/-- The conclusion of the thick lemma for one pattern: the sizes are allowed (`ok`), and with
exactly four attachment edges some vertex of degree `≤ 2` is unattached. -/
def ThickConcl {n : ℕ} (X : Matrix (Fin n) (Fin n) ℕ) (ok : ℕ → ℕ → Bool)
    (S0 S1 : Fin n → Bool) : Prop :=
  ok (cntB S0) (cntB S1) = true ∧
    (cntB S0 + cntB S1 = 4 →
      (∃ i, S0 i = false ∧ rowDeg X i ≤ 2) ∨ (∃ j, S1 j = false ∧ colDeg X j ≤ 2))

instance {n : ℕ} (X : Matrix (Fin n) (Fin n) ℕ) (ok : ℕ → ℕ → Bool) (S0 S1 : Fin n → Bool) :
    Decidable (ThickConcl X ok S0 S1) := by
  unfold ThickConcl; infer_instance

/-- The thick lemma for an oriented member, over all attachment patterns (as bitmasks). -/
def ThickData {n : ℕ} (X : Matrix (Fin n) (Fin n) ℕ) (ok : ℕ → ℕ → Bool) : Prop :=
  ∀ a b : Fin (2 ^ n), AttachOK X (bitsOf a.1) (bitsOf b.1) →
    4 ≤ cntB (bitsOf (m := n) a.1) + cntB (bitsOf (m := n) b.1) →
      ThickConcl X ok (bitsOf a.1) (bitsOf b.1)

instance {n : ℕ} (X : Matrix (Fin n) (Fin n) ℕ) (ok : ℕ → ℕ → Bool) :
    Decidable (ThickData X ok) := by
  unfold ThickData; infer_instance

/-- The allowed thick patterns of `C₆`: `(2,2)` and `(3,3)`. -/
def okC6 (α β : ℕ) : Bool := α == β && (α == 2 || α == 3)

/-- The allowed thick patterns of `θ(3,3,3)`. -/
def okTheta (α β : ℕ) : Bool :=
  [(1, 3), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3), (4, 4)].contains (α, β)

/-- **The thick lemma for `C₆`** (64 patterns). -/
theorem thickData_E02 : ThickData E02 okC6 := by decide +kernel
theorem thickData_E02T : ThickData E02ᵀ okC6 := by decide +kernel

/-- **The thick lemma for `θ(3,3,3)`** (256 patterns). -/
theorem thickData_E03 : ThickData E03 okTheta := by decide +kernel
theorem thickData_E03T : ThickData E03ᵀ okTheta := by decide +kernel

theorem okC6_iff {α β : ℕ} : okC6 α β = true ↔ α = β ∧ (α = 2 ∨ α = 3) := by
  unfold okC6; simp [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]

/-- The size of a set given by a predicate. -/
theorem cntB_decide {m : ℕ} (P : Fin m → Prop) [DecidablePred P] :
    cntB (fun i => decide (P i)) = (univ.filter P).card := by
  unfold cntB
  rw [countP_finRange_eq_card]
  simp only [decide_eq_true_eq]

/-! ### `HasP4D`: P4\* configurations for `|det|` -/

section P4D

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

/-- **A P4\* configuration for `|det|`**: an admitted member part `Z = (ZR, ZC)` of `E_det`
(enumerated as `G` or `Gᵀ`), cut off by two or three edges, whose outside endpoints have degree
`≥ 3` and number at most `pjNblk` (three for `C₆`, two otherwise). -/
def HasP4D (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : Prop :=
  ∃ (ZR : Finset ι) (ZC : Finset κ) (n : ℕ) (eR : Fin n ≃ ZR) (eC : Fin n ≃ ZC)
    (G : Matrix (Fin n) (Fin n) ℕ) (tr : Bool), ZR ⊆ R ∧ ZC ⊆ C ∧ G ∈ pjZDOfSize n ∧
    (∀ x y, A (eR x) (eC y) = if tr then G y x else G x y) ∧
    ((edgeBdry A R C ZR ZC).card = 2 ∨ (edgeBdry A R C ZR ZC).card = 3) ∧
    (∀ i ∈ R, i ∉ ZR → (∃ z ∈ ZC, A i z ≠ 0) → 3 ≤ rdeg A C i) ∧
    (∀ j ∈ C, j ∉ ZC → (∃ z ∈ ZR, A z j ≠ 0) → 3 ≤ cdeg A R j) ∧
    ((R \ ZR).filter (fun i => ∃ z ∈ ZC, A i z ≠ 0)).card +
      ((C \ ZC).filter (fun j => ∃ z ∈ ZR, A z j ≠ 0)).card ≤ PairJoin.pjNblk n

end P4D

/-! ### The transfer from graphs -/

section Transfer

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℕ} {R : Finset ι}
  {C : Finset κ}

/-- The degree of a row whose neighbours lie in `ZC` or are the column `p ∉ ZC`. -/
theorem rdeg_attach {ZC : Finset κ} {p : κ} (hZC : ZC ⊆ C) (hp : p ∈ C) (hpZ : p ∉ ZC) {z : ι}
    (hz : ∀ j ∈ C, A z j ≠ 0 → j ∈ ZC ∨ j = p) :
    rdeg A C z = rdeg A ZC z + if A z p ≠ 0 then 1 else 0 := by
  unfold rdeg
  rw [← filter_card_add_filter_neg_card_eq_card (fun j => j ∈ ZC)]
  congr 1
  · congr 1
    ext j
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨_, hA⟩, hj⟩; exact ⟨hj, hA⟩
    · rintro ⟨hj, hA⟩; exact ⟨⟨hZC hj, hA⟩, hj⟩
  · split_ifs with hA
    · rw [card_eq_one]
      refine ⟨p, ?_⟩
      ext j
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨⟨hjC, hAj⟩, hjZ⟩
        rcases hz j hjC hAj with h | h
        · exact absurd h hjZ
        · exact h
      · rintro rfl; exact ⟨⟨hp, hA⟩, hpZ⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro j hj hjZ
      obtain ⟨hjC, hAj⟩ := mem_filter.mp hj
      rcases hz j hjC hAj with h | h
      · exact hjZ h
      · subst h; exact hA hAj

/-- The degree of a column whose neighbours lie in `ZR` or are the row `q ∉ ZR`. -/
theorem cdeg_attach {ZR : Finset ι} {q : ι} (hZR : ZR ⊆ R) (hq : q ∈ R) (hqZ : q ∉ ZR) {z : κ}
    (hz : ∀ i ∈ R, A i z ≠ 0 → i ∈ ZR ∨ i = q) :
    cdeg A R z = cdeg A ZR z + if A q z ≠ 0 then 1 else 0 :=
  rdeg_attach (A := fun j i => A i j) hZR hq hqZ hz

/-- **The attachment conditions hold in a graph without containment**, for any enumeration of a
part `Z` attached to the rest only through the column `p` and the row `q`. -/
theorem attachOK_of_noContain (h01 : ZeroOneOn A R C) (hnc : NoContain A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) {ZR : Finset ι} {ZC : Finset κ} (hZR : ZR ⊆ R)
    (hZC : ZC ⊆ C) {n : ℕ} (eR : Fin n ≃ ZR) (eC : Fin n ≃ ZC) {p : κ} {q : ι} (hp : p ∈ C)
    (hq : q ∈ R) (hpZ : p ∉ ZC) (hqZ : q ∉ ZR)
    (hR : ∀ z ∈ ZR, ∀ j ∈ C, A z j ≠ 0 → j ∈ ZC ∨ j = p)
    (hC : ∀ z ∈ ZC, ∀ i ∈ R, A i z ≠ 0 → i ∈ ZR ∨ i = q) :
    AttachOK (Matrix.of fun k l => A (eR k) (eC l)) (fun k => decide (A (eR k) p ≠ 0))
      (fun l => decide (A q (eC l) ≠ 0)) := by
  have h01Z : ZeroOneOn A ZR ZC := h01.mono hZR hZC
  have hrow : ∀ k, rowDeg (Matrix.of fun k l => A (eR k) (eC l)) k = rdeg A ZC (eR k) :=
    PairJoin.rowDeg_of_enum A eR eC h01Z
  have hcol : ∀ l, colDeg (Matrix.of fun k l => A (eR k) (eC l)) l = cdeg A ZR (eC l) :=
    PairJoin.colDeg_of_enum A eR eC h01Z
  have hrd : ∀ k, rdeg A C (eR k) = rdeg A ZC (eR k) + if A (eR k) p ≠ 0 then 1 else 0 :=
    fun k => rdeg_attach hZC hp hpZ (hR _ (eR k).2)
  have hcd : ∀ l, cdeg A R (eC l) = cdeg A ZR (eC l) + if A q (eC l) ≠ 0 then 1 else 0 :=
    fun l => cdeg_attach hZR hq hqZ (hC _ (eC l).2)
  have h2r : ∀ k, 2 ≤ rdeg A C (eR k) := fun k =>
    hmin (.inl (eR k)) (inl_mem_disjSum.mpr (hZR (eR k).2))
  have h2c : ∀ l, 2 ≤ cdeg A R (eC l) := fun l =>
    hmin (.inr (eC l)) (inr_mem_disjSum.mpr (hZC (eC l).2))
  have one : ∀ {i j}, i ∈ R → j ∈ C → A i j ≠ 0 → A i j = 1 := fun hi hj hA => by
    have := h01 _ hi _ hj; omega
  refine ⟨fun k => ?_, fun l => ?_, fun i i' hne ⟨hle, hS⟩ => ?_, fun j j' hne ⟨hle, hS⟩ => ?_,
    fun l hS1 hall => ?_, fun k hS0 hall => ?_⟩
  · have := h2r k
    rw [hrd k] at this
    rw [hrow k]
    by_cases hA : A (eR k) p = 0 <;> simp_all
  · have := h2c l
    rw [hcd l] at this
    rw [hcol l]
    by_cases hA : A q (eC l) = 0 <;> simp_all
  · refine hnc.1 (eR i) (hZR (eR i).2) (eR i') (hZR (eR i').2)
      (fun e => hne (eR.injective (Subtype.ext e))) (h2r i) fun j hj => ?_
    by_cases hA : A (eR i) j = 0
    · rw [hA]; exact Nat.zero_le _
    rcases hR _ (eR i).2 j hj hA with hjZ | rfl
    · have := hle (eC.symm ⟨j, hjZ⟩)
      simpa using this
    · have h1 : A (eR i') j ≠ 0 := by simpa [hA] using hS
      rw [one (hZR (eR i).2) hj hA, one (hZR (eR i').2) hj h1]
  · refine hnc.2 (eC j) (hZC (eC j).2) (eC j') (hZC (eC j').2)
      (fun e => hne (eC.injective (Subtype.ext e))) (h2c j) fun i hi => ?_
    by_cases hA : A i (eC j) = 0
    · rw [hA]; exact Nat.zero_le _
    rcases hC _ (eC j).2 i hi hA with hiZ | rfl
    · have := hle (eR.symm ⟨i, hiZ⟩)
      simpa using this
    · have h1 : A i (eC j') ≠ 0 := by simpa [hA] using hS
      rw [one hi (hZC (eC j).2) hA, one hi (hZC (eC j').2) h1]
  · refine hnc.2 (eC l) (hZC (eC l).2) p hp (fun e => hpZ (e ▸ (eC l).2)) (h2c l) fun i hi => ?_
    by_cases hA : A i (eC l) = 0
    · rw [hA]; exact Nat.zero_le _
    rcases hC _ (eC l).2 i hi hA with hiZ | rfl
    · have := hall (eR.symm ⟨i, hiZ⟩) (by simpa using hA)
      have h1 : A i p ≠ 0 := by simpa using this
      rw [one hi (hZC (eC l).2) hA, one hi hp h1]
    · exact absurd (by simpa using hS1) hA
  · refine hnc.1 (eR k) (hZR (eR k).2) q hq (fun e => hqZ (e ▸ (eR k).2)) (h2r k) fun j hj => ?_
    by_cases hA : A (eR k) j = 0
    · rw [hA]; exact Nat.zero_le _
    rcases hR _ (eR k).2 j hj hA with hjZ | rfl
    · have := hall (eC.symm ⟨j, hjZ⟩) (by simpa using hA)
      have h1 : A q j ≠ 0 := by simpa using this
      rw [one (hZR (eR k).2) hj hA, one hq hj h1]
    · exact absurd (by simpa using hS0) hA

/-- The thick members carry their pattern data. -/
theorem thickOfSize_data {n : ℕ} {G : Matrix (Fin n) (Fin n) ℕ} (hG : G ∈ thickOfSize n) :
    (n = 3 ∧ ThickData G okC6 ∧ ThickData Gᵀ okC6) ∨
      (n = 4 ∧ ThickData G okTheta ∧ ThickData Gᵀ okTheta) := by
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n <;> simp [thickOfSize] at hG
    · subst hG; exact Or.inl ⟨rfl, thickData_E02, thickData_E02T⟩
    · subst hG; exact Or.inr ⟨rfl, thickData_E03, thickData_E03T⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    simp [thickOfSize] at hG

/-- An enumeration of a member part, in the orientation `tr`. -/
theorem enum_eq_ite {ZR : Finset ι} {ZC : Finset κ} {n : ℕ} {eR : Fin n ≃ ZR} {eC : Fin n ≃ ZC}
    {G : Matrix (Fin n) (Fin n) ℕ} {tr : Bool}
    (hX : ∀ x y, A (eR x) (eC y) = if tr then G y x else G x y) :
    (Matrix.of fun k l => A (eR k) (eC l)) = if tr then Gᵀ else G := by
  ext k l; rw [Matrix.of_apply, hX]; split_ifs <;> rfl

/-- The orientation of a member part. -/
theorem exists_tr {ZR : Finset ι} {ZC : Finset κ} {n : ℕ} {eR : Fin n ≃ ZR} {eC : Fin n ≃ ZC}
    {G : Matrix (Fin n) (Fin n) ℕ}
    (hX : (∀ i j, A (eR i) (eC j) = G i j) ∨ (∀ i j, A (eR i) (eC j) = Gᵀ i j)) :
    ∃ tr : Bool, ∀ x y, A (eR x) (eC y) = if tr then G y x else G x y := by
  rcases hX with hX | hX
  · exact ⟨false, fun x y => by simp [hX]⟩
  · exact ⟨true, fun x y => by simp [hX, Matrix.transpose_apply]⟩

/-- **The thick lemma for a real graph.** A part `Z` enumerated as `G` or `Gᵀ` (with the pattern
data `ok` for both), attached to the rest only through the column `p` and the row `q`, in a graph
without containment and of minimum degree `≥ 2`, with `α + β ≥ 4` attachment edges: the pattern
`(α, β)` is allowed, and with exactly four attachment edges some vertex of `Z` of degree `≤ 2` in
`H` is not attached. -/
theorem thick_real (h01 : ZeroOneOn A R C) (hnc : NoContain A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) {ZR : Finset ι} {ZC : Finset κ} (hZR : ZR ⊆ R)
    (hZC : ZC ⊆ C) {n : ℕ} (eR : Fin n ≃ ZR) (eC : Fin n ≃ ZC) {G : Matrix (Fin n) (Fin n) ℕ}
    {tr : Bool} (hX : ∀ x y, A (eR x) (eC y) = if tr then G y x else G x y)
    {ok : ℕ → ℕ → Bool} (hD : ThickData G ok) (hDT : ThickData Gᵀ ok) {p : κ} {q : ι}
    (hp : p ∈ C) (hq : q ∈ R) (hpZ : p ∉ ZC) (hqZ : q ∉ ZR)
    (hR : ∀ z ∈ ZR, ∀ j ∈ C, A z j ≠ 0 → j ∈ ZC ∨ j = p)
    (hC : ∀ z ∈ ZC, ∀ i ∈ R, A i z ≠ 0 → i ∈ ZR ∨ i = q)
    (h4 : 4 ≤ (ZR.filter fun i => A i p ≠ 0).card + (ZC.filter fun j => A q j ≠ 0).card) :
    ok (ZR.filter fun i => A i p ≠ 0).card (ZC.filter fun j => A q j ≠ 0).card = true ∧
      ((ZR.filter fun i => A i p ≠ 0).card + (ZC.filter fun j => A q j ≠ 0).card = 4 →
        (∃ i ∈ ZR, A i p = 0 ∧ rdeg A C i ≤ 2) ∨ (∃ j ∈ ZC, A q j = 0 ∧ cdeg A R j ≤ 2)) := by
  have hAtt := attachOK_of_noContain h01 hnc hmin hZR hZC eR eC hp hq hpZ hqZ hR hC
  have h01Z : ZeroOneOn A ZR ZC := h01.mono hZR hZC
  have hc0 : cntB (fun k => decide (A (eR k) p ≠ 0)) = (ZR.filter fun i => A i p ≠ 0).card := by
    rw [cntB_decide (fun k => A (eR k) p ≠ 0)]
    exact card_filter_enum eR (fun i => A i p ≠ 0)
  have hc1 : cntB (fun l => decide (A q (eC l) ≠ 0)) = (ZC.filter fun j => A q j ≠ 0).card := by
    rw [cntB_decide (fun l => A q (eC l) ≠ 0)]
    exact card_filter_enum eC (fun j => A q j ≠ 0)
  have hData : ThickData (Matrix.of fun k l => A (eR k) (eC l)) ok := by
    rw [enum_eq_ite hX]; cases tr
    · exact hD
    · exact hDT
  obtain ⟨a, ha⟩ := exists_bitsOf (fun k => decide (A (eR k) p ≠ 0))
  obtain ⟨b, hb⟩ := exists_bitsOf (fun l => decide (A q (eC l) ≠ 0))
  have hchk := hData a b (by rw [ha, hb]; exact hAtt) (by rw [ha, hb, hc0, hc1]; exact h4)
  rw [ha, hb] at hchk
  obtain ⟨hok, hlow⟩ := hchk
  refine ⟨by rw [hc0, hc1] at hok; exact hok, fun h4' => ?_⟩
  rcases hlow (by rw [hc0, hc1]; exact h4') with ⟨i, hi0, hi2⟩ | ⟨j, hj0, hj2⟩
  · left
    have hA : A (eR i) p = 0 := by simpa using hi0
    refine ⟨eR i, (eR i).2, hA, ?_⟩
    rw [rdeg_attach hZC hp hpZ (hR _ (eR i).2), if_neg (by simpa using hA),
      ← PairJoin.rowDeg_of_enum A eR eC h01Z]
    simpa using hi2
  · right
    have hA : A q (eC j) = 0 := by simpa using hj0
    refine ⟨eC j, (eC j).2, hA, ?_⟩
    rw [cdeg_attach hZR hq hqZ (hC _ (eC j).2), if_neg (by simpa using hA),
      ← PairJoin.colDeg_of_enum A eR eC h01Z]
    simpa using hj2

/-- **The leaf of `M₈`**: an `M₈` part hanging from `p` and `q` in a graph of minimum degree `≥ 2`
has an attached vertex of degree `≤ 3` (its leaf, of degree 1 in `M₈`). -/
theorem m8_low (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) {ZR : Finset ι} {ZC : Finset κ}
    (hZR : ZR ⊆ R) (hZC : ZC ⊆ C) (eR : Fin 4 ≃ ZR) (eC : Fin 4 ≃ ZC) (tr : Bool)
    (hX : ∀ x y, A (eR x) (eC y) = if tr then E05 y x else E05 x y) {p : κ} {q : ι}
    (hR : ∀ z ∈ ZR, ∀ j ∈ C, A z j ≠ 0 → j ∈ ZC ∨ j = p)
    (hC : ∀ z ∈ ZC, ∀ i ∈ R, A i z ≠ 0 → i ∈ ZR ∨ i = q) :
    (∃ i ∈ ZR, A i p ≠ 0 ∧ rdeg A C i ≤ 3) ∨ (∃ j ∈ ZC, A q j ≠ 0 ∧ cdeg A R j ≤ 3) := by
  cases tr with
  | false =>
    right
    set j₀ : κ := (eC 2 : κ)
    have hj₀ : j₀ ∈ ZC := (eC 2).2
    have hZdeg : (ZR.filter fun i => A i j₀ ≠ 0).card = 1 := by
      rw [← card_filter_enum eR (fun i => A i j₀ ≠ 0)]
      simp only [j₀, hX, Bool.false_eq_true, if_false]
      decide
    have hsub : R.filter (fun i => A i j₀ ≠ 0) ⊆ insert q (ZR.filter fun i => A i j₀ ≠ 0) := by
      intro i hi
      obtain ⟨hiR, hA⟩ := mem_filter.mp hi
      rcases hC j₀ hj₀ i hiR hA with h' | h'
      · exact mem_insert_of_mem (mem_filter.mpr ⟨h', hA⟩)
      · rw [h']; exact mem_insert_self _ _
    have hd2 : 2 ≤ cdeg A R j₀ := hmin (.inr j₀) (inr_mem_disjSum.mpr (hZC hj₀))
    have hle := (card_le_card hsub).trans (card_insert_le _ _)
    refine ⟨j₀, hj₀, fun hA0 => ?_, by unfold cdeg; omega⟩
    have hsub' : R.filter (fun i => A i j₀ ≠ 0) ⊆ ZR.filter fun i => A i j₀ ≠ 0 := by
      intro i hi
      obtain ⟨hiR, hA⟩ := mem_filter.mp hi
      rcases hC j₀ hj₀ i hiR hA with h' | h'
      · exact mem_filter.mpr ⟨h', hA⟩
      · exact absurd (h' ▸ hA) (by simpa using hA0)
    have := card_le_card hsub'
    unfold cdeg at hd2; omega
  | true =>
    left
    set i₀ : ι := (eR 2 : ι)
    have hi₀ : i₀ ∈ ZR := (eR 2).2
    have hZdeg : (ZC.filter fun j => A i₀ j ≠ 0).card = 1 := by
      rw [← card_filter_enum eC (fun j => A i₀ j ≠ 0)]
      simp only [i₀, hX, if_true]
      decide
    have hsub : C.filter (fun j => A i₀ j ≠ 0) ⊆ insert p (ZC.filter fun j => A i₀ j ≠ 0) := by
      intro j hj
      obtain ⟨hjC, hA⟩ := mem_filter.mp hj
      rcases hR i₀ hi₀ j hjC hA with h' | h'
      · exact mem_insert_of_mem (mem_filter.mpr ⟨h', hA⟩)
      · rw [h']; exact mem_insert_self _ _
    have hd2 : 2 ≤ rdeg A C i₀ := hmin (.inl i₀) (inl_mem_disjSum.mpr (hZR hi₀))
    have hle := (card_le_card hsub).trans (card_insert_le _ _)
    refine ⟨i₀, hi₀, fun hA0 => ?_, by unfold rdeg; omega⟩
    have hsub' : C.filter (fun j => A i₀ j ≠ 0) ⊆ ZC.filter fun j => A i₀ j ≠ 0 := by
      intro j hj
      obtain ⟨hjC, hA⟩ := mem_filter.mp hj
      rcases hR i₀ hi₀ j hjC hA with h' | h'
      · exact mem_filter.mpr ⟨h', hA⟩
      · exact absurd (h' ▸ hA) (by simpa using hA0)
    have := card_le_card hsub'
    unfold rdeg at hd2; omega

/-- The outside endpoints of a part attached only through `p` and `q`: at most `q` among the rows
and at most `p` among the columns. -/
theorem endpoints_two_ends {ZR : Finset ι} {ZC : Finset κ} {p : κ} {q : ι}
    (hR : ∀ z ∈ ZR, ∀ j ∈ C, A z j ≠ 0 → j ∈ ZC ∨ j = p)
    (hC : ∀ z ∈ ZC, ∀ i ∈ R, A i z ≠ 0 → i ∈ ZR ∨ i = q) :
    ((R \ ZR).filter (fun i => ∃ z ∈ ZC, A i z ≠ 0)).card +
      ((C \ ZC).filter (fun j => ∃ z ∈ ZR, A z j ≠ 0)).card ≤ 2 := by
  have h1 : ((R \ ZR).filter (fun i => ∃ z ∈ ZC, A i z ≠ 0)).card ≤ 1 := by
    refine card_le_one.mpr fun a ha' b hb' => ?_
    obtain ⟨ha1, z, hz, hA⟩ := mem_filter.mp ha'
    obtain ⟨hb1, z', hz', hB⟩ := mem_filter.mp hb'
    rcases hC z hz a (mem_sdiff.mp ha1).1 hA with e | e
    · exact absurd e (mem_sdiff.mp ha1).2
    rcases hC z' hz' b (mem_sdiff.mp hb1).1 hB with e' | e'
    · exact absurd e' (mem_sdiff.mp hb1).2
    rw [e, e']
  have h2 : ((C \ ZC).filter (fun j => ∃ z ∈ ZR, A z j ≠ 0)).card ≤ 1 := by
    refine card_le_one.mpr fun a ha' b hb' => ?_
    obtain ⟨ha1, z, hz, hA⟩ := mem_filter.mp ha'
    obtain ⟨hb1, z', hz', hB⟩ := mem_filter.mp hb'
    rcases hR z hz a (mem_sdiff.mp ha1).1 hA with e | e
    · exact absurd e (mem_sdiff.mp ha1).2
    rcases hR z' hz' b (mem_sdiff.mp hb1).1 hB with e' | e'
    · exact absurd e' (mem_sdiff.mp hb1).2
    rw [e, e']
  omega

theorem two_le_pjNblk (n : ℕ) : 2 ≤ PairJoin.pjNblk n := by
  unfold PairJoin.pjNblk; split_ifs <;> norm_num

/-- **An admitted member part hanging from `p` and `q` by two or three edges is a P4\*
configuration** (`p`, `q` of degree `≥ 3`). -/
theorem hasP4D_two_ends {ZR : Finset ι} {ZC : Finset κ} (hZR : ZR ⊆ R) (hZC : ZC ⊆ C) {n : ℕ}
    (eR : Fin n ≃ ZR) (eC : Fin n ≃ ZC) {G : Matrix (Fin n) (Fin n) ℕ} (hG : G ∈ pjZDOfSize n)
    (tr : Bool) (hX : ∀ x y, A (eR x) (eC y) = if tr then G y x else G x y) {p : κ} {q : ι}
    (hp : p ∈ C) (hq : q ∈ R) (hpZ : p ∉ ZC) (hqZ : q ∉ ZR)
    (hR : ∀ z ∈ ZR, ∀ j ∈ C, A z j ≠ 0 → j ∈ ZC ∨ j = p)
    (hC : ∀ z ∈ ZC, ∀ i ∈ R, A i z ≠ 0 → i ∈ ZR ∨ i = q)
    (hdp : 3 ≤ cdeg A R p) (hdq : 3 ≤ rdeg A C q)
    (hk : (ZR.filter fun i => A i p ≠ 0).card + (ZC.filter fun j => A q j ≠ 0).card = 2 ∨
      (ZR.filter fun i => A i p ≠ 0).card + (ZC.filter fun j => A q j ≠ 0).card = 3) :
    HasP4D A R C := by
  have hke := edgeBdry_card_two_ends (A := A) hZR hZC hp hq hpZ hqZ hR hC
  refine ⟨ZR, ZC, n, eR, eC, G, tr, hZR, hZC, hG, hX, by rw [hke]; exact hk, ?_, ?_,
    (endpoints_two_ends hR hC).trans (two_le_pjNblk n)⟩
  · rintro i hi hiZ ⟨z, hz, hA⟩
    rcases hC z hz i hi hA with h' | h'
    · exact absurd h' hiZ
    · rw [h']; exact hdq
  · rintro j hj hjZ ⟨z, hz, hA⟩
    rcases hR z hz j hj hA with h' | h'
    · exact absurd h' hjZ
    · rw [h']; exact hdp

/-- What the thick lemma says about a thick part (`C₆` or `θ(3,3,3)` with `α + β ≥ 4` attachment
edges) hanging from `p` and `q`. -/
def ThickPart (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (ZR : Finset ι) (ZC : Finset κ)
    (p : κ) (q : ι) : Prop :=
  ((ZR.card = 3 ∧ okC6 (ZR.filter fun i => A i p ≠ 0).card
      (ZC.filter fun j => A q j ≠ 0).card = true) ∨
    (ZR.card = 4 ∧ okTheta (ZR.filter fun i => A i p ≠ 0).card
      (ZC.filter fun j => A q j ≠ 0).card = true)) ∧
  ((ZR.filter fun i => A i p ≠ 0).card + (ZC.filter fun j => A q j ≠ 0).card = 4 →
    (∃ i ∈ ZR, A i p = 0 ∧ rdeg A C i ≤ 2) ∨ (∃ j ∈ ZC, A q j = 0 ∧ cdeg A R j ≤ 2))

/-- **A member part hanging from a column `p` and a row `q`, for `|det|`** (the determinant
version of `memberPart_two_ends`). In a graph of minimum degree `≥ 2` without containment and
without P4\* configurations, a member part of `E_det` attached to the rest only through `p` and
`q` (both of degree `≥ 3`, each adjacent to it) is `K₂`; or has at least four attachment edges
and `b ≤ 1`; or is `M₈` (`b ≤ 0.90465`) with a low attached vertex; or is thick (`ThickPart`). -/
theorem memberPart_two_endsD (h01 : ZeroOneOn A R C) (hnc : NoContain A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (hnp : ¬ HasP4D A R C)
    {ZR : Finset ι} {ZC : Finset κ} (hZR : ZR ⊆ R) (hZC : ZC ⊆ C) (hm : IsMemberPartD A ZR ZC)
    {p : κ} {q : ι} (hp : p ∈ C) (hq : q ∈ R) (hpZ : p ∉ ZC) (hqZ : q ∉ ZR)
    (hR : ∀ z ∈ ZR, ∀ j ∈ C, A z j ≠ 0 → j ∈ ZC ∨ j = p)
    (hC : ∀ z ∈ ZC, ∀ i ∈ R, A i z ≠ 0 → i ∈ ZR ∨ i = q)
    (hdp : 3 ≤ cdeg A R p) (hdq : 3 ≤ rdeg A C q)
    (hα1 : 1 ≤ (ZR.filter fun i => A i p ≠ 0).card)
    (hβ1 : 1 ≤ (ZC.filter fun j => A q j ≠ 0).card) :
    (ZR.card = 1 ∧ ZC.card = 1) ∨
      (4 ≤ (ZR.filter fun i => A i p ≠ 0).card + (ZC.filter fun j => A q j ≠ 0).card ∧
        bCompD A ZR ZC ≤ 1) ∨
      (bCompD A ZR ZC ≤ 0.90465 ∧
        ((∃ i ∈ ZR, A i p ≠ 0 ∧ rdeg A C i ≤ 3) ∨ (∃ j ∈ ZC, A q j ≠ 0 ∧ cdeg A R j ≤ 3))) ∨
      (4 ≤ (ZR.filter fun i => A i p ≠ 0).card + (ZC.filter fun j => A q j ≠ 0).card ∧
        ThickPart A R C ZR ZC p q) := by
  obtain ⟨n, eR, eC, G, hG, hX0⟩ := hm.exists_eq
  obtain ⟨tr, hX⟩ := exists_tr hX0
  have h01Z : ZeroOneOn A ZR ZC := h01.mono hZR hZC
  have hcR : ZR.card = n := card_eq_of_equiv_fin eR
  have hcC : ZC.card = n := card_eq_of_equiv_fin eC
  have hαn : (ZR.filter fun i => A i p ≠ 0).card ≤ n := hcR ▸ card_filter_le _ _
  have hβn : (ZC.filter fun j => A q j ≠ 0).card ≤ n := hcC ▸ card_filter_le _ _
  have hb : bCompD A ZR ZC = hRatioDet G := by
    rw [bCompD_member_eq eR eC h01Z hm, enum_eq_ite hX]
    cases tr
    · rfl
    · exact hRatioDet_transpose G
  by_cases h4 : 4 ≤ (ZR.filter fun i => A i p ≠ 0).card + (ZC.filter fun j => A q j ≠ 0).card
  · by_cases hT : G ∈ thickOfSize n
    · refine Or.inr (Or.inr (Or.inr ⟨h4, ?_⟩))
      rcases thickOfSize_data hT with ⟨hn, hD, hDT⟩ | ⟨hn, hD, hDT⟩
      · obtain ⟨hok, hlow⟩ := thick_real h01 hnc hmin hZR hZC eR eC hX hD hDT hp hq hpZ hqZ hR
          hC h4
        exact ⟨Or.inl ⟨hcR.trans hn, hok⟩, hlow⟩
      · obtain ⟨hok, hlow⟩ := thick_real h01 hnc hmin hZR hZC eR eC hX hD hDT hp hq hpZ hqZ hR
          hC h4
        exact ⟨Or.inr ⟨hcR.trans hn, hok⟩, hlow⟩
    · refine Or.inr (Or.inl ⟨h4, ?_⟩)
      rw [hb]
      exact membersDet_hRatioDet_le_one n G hG hT (by omega)
  · rcases membersDet_split n G hG with hn1 | hm8 | hpj
    · exact Or.inl ⟨hcR.trans hn1, hcC.trans hn1⟩
    · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
      · rw [hb]
        rcases Nat.lt_or_ge n 9 with hn | hn
        · interval_cases n <;> simp [m8OfSize] at hm8
          subst hm8
          exact (hRatioDet_le_hRatio _).trans hRatio_E05_le
        · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
          simp [m8OfSize] at hm8
      · rcases Nat.lt_or_ge n 9 with hn | hn
        · interval_cases n <;> simp [m8OfSize] at hm8
          subst hm8
          exact m8_low hmin hZR hZC eR eC tr hX hR hC
        · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
          simp [m8OfSize] at hm8
    · exact absurd (hasP4D_two_ends hZR hZC eR eC hpj tr hX hp hq hpZ hqZ hR hC hdp hdq
        (by omega)) hnp

/-- **The bound of a member part hanging from two ends, for `|det|`** (the bound behind the
permanent's `comp_bound`): `b ≤ 1.0591`, except a thick `C₆` attached as `(2,2)` or `(3,3)`, all
of whose rows then have degree `≤ 3` in `H`. -/
theorem memberPart_two_endsD_le_K2 (h01 : ZeroOneOn A R C) (hnc : NoContain A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (hnp : ¬ HasP4D A R C)
    {ZR : Finset ι} {ZC : Finset κ} (hZR : ZR ⊆ R) (hZC : ZC ⊆ C) (hm : IsMemberPartD A ZR ZC)
    {p : κ} {q : ι} (hp : p ∈ C) (hq : q ∈ R) (hpZ : p ∉ ZC) (hqZ : q ∉ ZR)
    (hR : ∀ z ∈ ZR, ∀ j ∈ C, A z j ≠ 0 → j ∈ ZC ∨ j = p)
    (hC : ∀ z ∈ ZC, ∀ i ∈ R, A i z ≠ 0 → i ∈ ZR ∨ i = q)
    (hdp : 3 ≤ cdeg A R p) (hdq : 3 ≤ rdeg A C q)
    (hα1 : 1 ≤ (ZR.filter fun i => A i p ≠ 0).card)
    (hβ1 : 1 ≤ (ZC.filter fun j => A q j ≠ 0).card) :
    bCompD A ZR ZC ≤ 1.0591 ∨
      (ZR.card = 3 ∧ (ZR.filter fun i => A i p ≠ 0).card = (ZC.filter fun j => A q j ≠ 0).card ∧
        ((ZR.filter fun i => A i p ≠ 0).card = 2 ∨ (ZR.filter fun i => A i p ≠ 0).card = 3) ∧
        ∀ i ∈ ZR, rdeg A C i ≤ 3) := by
  obtain ⟨n, eR, eC, G, hG, hX0⟩ := hm.exists_eq
  obtain ⟨tr, hX⟩ := exists_tr hX0
  have h01Z : ZeroOneOn A ZR ZC := h01.mono hZR hZC
  have hcR : ZR.card = n := card_eq_of_equiv_fin eR
  have hb : bCompD A ZR ZC = hRatioDet G := by
    rw [bCompD_member_eq eR eC h01Z hm, enum_eq_ite hX]
    cases tr
    · rfl
    · exact hRatioDet_transpose G
  by_cases hn3 : n = 3
  · subst hn3
    have hG2 : G = E02 := by simpa [membersDetOfSize] using hG
    subst hG2
    by_cases h4 : 4 ≤ (ZR.filter fun i => A i p ≠ 0).card + (ZC.filter fun j => A q j ≠ 0).card
    · obtain ⟨hok, -⟩ := thick_real h01 hnc hmin hZR hZC eR eC hX thickData_E02 thickData_E02T
        hp hq hpZ hqZ hR hC h4
      obtain ⟨he, h23⟩ := okC6_iff.mp hok
      refine Or.inr ⟨hcR, he, h23, fun i hi => ?_⟩
      have hrow : rowDeg (Matrix.of fun k l => A (eR k) (eC l)) (eR.symm ⟨i, hi⟩) = 2 := by
        rw [enum_eq_ite hX]; cases tr
        · exact rowDeg_E02 _
        · exact rowDeg_E02T _
      rw [PairJoin.rowDeg_of_enum A eR eC h01Z, Equiv.apply_symm_apply] at hrow
      rw [rdeg_attach hZC hp hpZ (hR i hi)]
      simp only at hrow
      split_ifs <;> omega
    · exact absurd (hasP4D_two_ends hZR hZC eR eC (by simp [pjZDOfSize]) tr hX hp hq hpZ hqZ hR
        hC hdp hdq (by omega)) hnp
  · left
    rw [hb]
    exact membersDet_hRatioDet_le_K2 n G hG hn3

end Transfer

end ABW
