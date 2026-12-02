import ABWTheoremB

/-!
# Milestone 7: coverage of class 𝒞₁ (maximal threads)

**Coverage lemma.** Let `H` be connected, of minimum degree `≥ 2`, with a vertex of degree 2
(class `𝒞₁` after the leaf rule P1). Then `H`, or its transpose, has

* `C1Case.cycle`: `H` is a cycle (rule P2), or
* `C1Case.loop`: a loop thread at a vertex of degree `≥ 3` (rule P5), or
* `C1Case.odd` / `C1Case.even`: a thread with distinct ends of degree `≥ 3` (rule P7; P4\* and
  P6 are refinements applied first), with odd or even interior,

in exactly the formats of the rule lemmas (`LoopIn`, `OddThreadIn`, `EvenThreadIn`). This is
`c1_coverage`.

**Proof.** A longest path of degree-2 vertices (`D2Path`, `exists_max_d2Path`) cannot be extended
at either end. Its outer neighbours `p` (at the start) and `q` (at the end) are therefore off the
path with degree `≥ 3` (`D2Path.cons`, `D2Path.snoc`), unless the path closes up (`p` is the last
vertex), in which case every neighbour of a path vertex is on the path and, by connectivity, `H` is
the cycle (`D2Path.all_of_closed`). The path extended by its ends (`ExtPath`) is then cut into the
row and column sequences of the rule lemmas (`ExtPath.row`, `ExtPath.col`, …).
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

section Coverage

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The degree of a vertex of the graph on `(R, C)`. -/
def vdeg (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : ι ⊕ κ → ℕ
  | .inl i => rdeg A C i
  | .inr j => cdeg A R j

/-- The neighbours of a vertex. -/
def nbrs (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : ι ⊕ κ → Finset (ι ⊕ κ)
  | .inl i => (C.filter fun j => A i j ≠ 0).map Function.Embedding.inr
  | .inr j => (R.filter fun i => A i j ≠ 0).map Function.Embedding.inl

variable {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}

theorem card_nbrs (v : ι ⊕ κ) : (nbrs A R C v).card = vdeg A R C v := by
  cases v <;> simp [nbrs, vdeg, rdeg, cdeg]

theorem mem_nbrs {v w : ι ⊕ κ} (hv : v ∈ vset R C) : w ∈ nbrs A R C v ↔ GAdj A R C v w := by
  cases v with
  | inl i =>
    have hi : i ∈ R := inl_mem_disjSum.mp hv
    cases w with
    | inl i' => simp [nbrs, GAdj]
    | inr j => simp [nbrs, GAdj, hi]
  | inr j =>
    have hj : j ∈ C := inr_mem_disjSum.mp hv
    cases w with
    | inl i => simp [nbrs, GAdj, hj]
    | inr j' => simp [nbrs, GAdj]

theorem GAdj.ne {u v : ι ⊕ κ} (h : GAdj A R C u v) : u ≠ v := by
  rintro rfl
  cases u with
  | inl i => exact (h : False)
  | inr j => exact (h : False)

theorem GAdj.inl_left {i : ι} {v : ι ⊕ κ} (h : GAdj A R C (.inl i) v) : ∃ j, v = .inr j := by
  cases v with
  | inl i' => exact (h : False).elim
  | inr j => exact ⟨j, rfl⟩

theorem GAdj.inr_left {j : κ} {v : ι ⊕ κ} (h : GAdj A R C (.inr j) v) : ∃ i, v = .inl i := by
  cases v with
  | inl i => exact ⟨i, rfl⟩
  | inr j' => exact (h : False).elim

theorem GAdj.inl_right {i : ι} {v : ι ⊕ κ} (h : GAdj A R C v (.inl i)) : ∃ j, v = .inr j :=
  h.symm.inl_left

theorem GAdj.inr_right {j : κ} {v : ι ⊕ κ} (h : GAdj A R C v (.inr j)) : ∃ i, v = .inl i :=
  h.symm.inr_left

/-- A vertex of degree 2 has no neighbours other than two given distinct ones. -/
theorem eq_or_eq_of_vdeg_two {v a b c : ι ⊕ κ} (hv : v ∈ vset R C) (hd : vdeg A R C v = 2)
    (hab : a ≠ b) (ha : GAdj A R C v a) (hb : GAdj A R C v b) (hc : GAdj A R C v c) :
    c = a ∨ c = b := by
  have hsub : ({a, b} : Finset (ι ⊕ κ)) ⊆ nbrs A R C v := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact (mem_nbrs hv).2 ha
    · rw [mem_singleton.mp hw]; exact (mem_nbrs hv).2 hb
  have heq := eq_of_subset_of_card_le hsub (by rw [card_nbrs, hd, card_pair hab])
  have hc' := (mem_nbrs hv).2 hc
  rw [← heq] at hc'
  simpa using hc'

theorem exists_other_nbr {v : ι ⊕ κ} (hv : v ∈ vset R C) (hd : vdeg A R C v = 2) (a : ι ⊕ κ) :
    ∃ b, GAdj A R C v b ∧ b ≠ a := by
  obtain ⟨b, hb, hba⟩ := exists_mem_ne (s := nbrs A R C v) (by rw [card_nbrs, hd]; norm_num) a
  exact ⟨b, (mem_nbrs hv).1 hb, hba⟩

theorem exists_two_nbrs {v : ι ⊕ κ} (hv : v ∈ vset R C) (hd : vdeg A R C v = 2) :
    ∃ a b, a ≠ b ∧ GAdj A R C v a ∧ GAdj A R C v b := by
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp (show (nbrs A R C v).card = 2 by rw [card_nbrs, hd])
  exact ⟨a, b, hab, (mem_nbrs hv).1 (by rw [he]; simp), (mem_nbrs hv).1 (by rw [he]; simp)⟩

/-! ### Paths of degree-2 vertices -/

/-- `x 0, …, x k` is a path of distinct vertices of degree 2. -/
structure D2Path (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (x : ℕ → ι ⊕ κ) (k : ℕ) :
    Prop where
  mem : ∀ i ≤ k, x i ∈ vset R C
  deg : ∀ i ≤ k, vdeg A R C (x i) = 2
  inj : ∀ i ≤ k, ∀ j ≤ k, x i = x j → i = j
  adj : ∀ i < k, GAdj A R C (x i) (x (i + 1))

theorem D2Path.le_card {x : ℕ → ι ⊕ κ} {k : ℕ} (h : D2Path A R C x k) :
    k + 1 ≤ (vset R C).card := by
  have := card_le_card_of_injOn (s := range (k + 1)) (t := vset R C) x
    (fun i hi => h.mem i (by rw [mem_range] at hi; omega))
    (fun i hi j hj e => h.inj i (by rw [coe_range, Set.mem_Iio] at hi; omega) j
      (by rw [coe_range, Set.mem_Iio] at hj; omega) e)
  simpa using this

theorem D2Path.cons {x : ℕ → ι ⊕ κ} {K : ℕ} (h : D2Path A R C x K) {p : ι ⊕ κ}
    (hp : p ∈ vset R C) (hpd : vdeg A R C p = 2) (hadj : GAdj A R C p (x 0))
    (hnot : ∀ j ≤ K, p ≠ x j) :
    D2Path A R C (fun i => if i = 0 then p else x (i - 1)) (K + 1) where
  mem i hi := by
    by_cases h0 : i = 0
    · simp [h0, hp]
    · simp only [h0, if_false]; exact h.mem _ (by omega)
  deg i hi := by
    by_cases h0 : i = 0
    · simp [h0, hpd]
    · simp only [h0, if_false]; exact h.deg _ (by omega)
  inj i hi j hj e := by
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · omega
    · simp only [hi0, hj0, if_true, if_false] at e; exact absurd e (hnot _ (by omega))
    · simp only [hi0, hj0, if_true, if_false] at e; exact absurd e.symm (hnot _ (by omega))
    · simp only [hi0, hj0, if_false] at e; have := h.inj _ (by omega) _ (by omega) e; omega
  adj i hi := by
    by_cases h0 : i = 0
    · subst h0; simpa using hadj
    · have e : i + 1 - 1 = i - 1 + 1 := by omega
      simp only [h0, if_false, show i + 1 ≠ 0 by omega, e]
      exact h.adj _ (by omega)

theorem D2Path.snoc {x : ℕ → ι ⊕ κ} {K : ℕ} (h : D2Path A R C x K) {q : ι ⊕ κ}
    (hq : q ∈ vset R C) (hqd : vdeg A R C q = 2) (hadj : GAdj A R C (x K) q)
    (hnot : ∀ j ≤ K, q ≠ x j) :
    D2Path A R C (fun i => if i ≤ K then x i else q) (K + 1) where
  mem i hi := by
    by_cases hk : i ≤ K
    · simp only [hk, if_true]; exact h.mem i hk
    · simp only [hk, if_false]; exact hq
  deg i hi := by
    by_cases hk : i ≤ K
    · simp only [hk, if_true]; exact h.deg i hk
    · simp only [hk, if_false]; exact hqd
  inj i hi j hj e := by
    by_cases hik : i ≤ K <;> by_cases hjk : j ≤ K
    · simp only [hik, hjk, if_true] at e; exact h.inj i hik j hjk e
    · simp only [hik, hjk, if_true, if_false] at e; exact absurd e.symm (hnot i hik)
    · simp only [hik, hjk, if_true, if_false] at e; exact absurd e (hnot j hjk)
    · omega
  adj i hi := by
    by_cases hik : i + 1 ≤ K
    · simp only [hik, show i ≤ K by omega, if_true]; exact h.adj i (by omega)
    · have : i = K := by omega
      subst this
      simp only [le_refl, if_true, hik, if_false]; exact hadj

/-- A longest path of degree-2 vertices through a given degree-2 vertex's component exists. -/
theorem exists_max_d2Path {v : ι ⊕ κ} (hv : v ∈ vset R C) (hd : vdeg A R C v = 2) :
    ∃ x K, D2Path A R C x K ∧ ∀ y, ¬ D2Path A R C y (K + 1) := by
  classical
  let P : ℕ → Prop := fun k => ∃ x, D2Path A R C x k
  have h0 : P 0 := ⟨fun _ => v, ⟨fun i _ => hv, fun i _ => hd, fun i hi j hj _ => by omega,
    fun i hi => by omega⟩⟩
  obtain ⟨x, hx⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (vset R C).card) h0
  refine ⟨x, _, hx, fun y hy => ?_⟩
  by_cases hle : Nat.findGreatest P (vset R C).card + 1 ≤ (vset R C).card
  · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle ⟨y, hy⟩
  · have := hy.le_card; omega

/-- A neighbour of the first vertex other than the second is off the path or is the last vertex. -/
theorem D2Path.start_nbr {x : ℕ → ι ⊕ κ} {K : ℕ} (h : D2Path A R C x K) (hK : 1 ≤ K)
    {p : ι ⊕ κ} (hp : GAdj A R C (x 0) p) (hp1 : p ≠ x 1) :
    (∀ j ≤ K, p ≠ x j) ∨ p = x K := by
  by_cases hc : p = x K
  · exact Or.inr hc
  left
  intro j hj hpj
  subst hpj
  have hj0 : j ≠ 0 := by rintro rfl; exact hp.ne rfl
  have hj1 : j ≠ 1 := by rintro rfl; exact hp1 rfl
  have hjK : j ≠ K := by rintro rfl; exact hc rfl
  have h1 : GAdj A R C (x j) (x (j - 1)) := by
    have := h.adj (j - 1) (by omega); rw [show j - 1 + 1 = j by omega] at this; exact this.symm
  have h2 : GAdj A R C (x j) (x (j + 1)) := h.adj j (by omega)
  have hne : x (j - 1) ≠ x (j + 1) := fun e => by
    have := h.inj _ (by omega) _ (by omega) e; omega
  rcases eq_or_eq_of_vdeg_two (h.mem j hj) (h.deg j hj) hne h1 h2 hp.symm with e | e
  · have := h.inj 0 (by omega) (j - 1) (by omega) e; omega
  · have := h.inj 0 (by omega) (j + 1) (by omega) e; omega

/-- A neighbour of the last vertex other than the one before is off the path or is the first. -/
theorem D2Path.end_nbr {x : ℕ → ι ⊕ κ} {K : ℕ} (h : D2Path A R C x K) (hK : 1 ≤ K)
    {q : ι ⊕ κ} (hq : GAdj A R C (x K) q) (hq1 : q ≠ x (K - 1)) :
    (∀ j ≤ K, q ≠ x j) ∨ q = x 0 := by
  by_cases hc : q = x 0
  · exact Or.inr hc
  left
  intro j hj hqj
  subst hqj
  have hjK : j ≠ K := by rintro rfl; exact hq.ne rfl
  have hj1 : j ≠ K - 1 := by rintro rfl; exact hq1 rfl
  have hj0 : j ≠ 0 := by rintro rfl; exact hc rfl
  have h1 : GAdj A R C (x j) (x (j - 1)) := by
    have := h.adj (j - 1) (by omega); rw [show j - 1 + 1 = j by omega] at this; exact this.symm
  have h2 : GAdj A R C (x j) (x (j + 1)) := h.adj j (by omega)
  have hne : x (j - 1) ≠ x (j + 1) := fun e => by
    have := h.inj _ (by omega) _ (by omega) e; omega
  rcases eq_or_eq_of_vdeg_two (h.mem j hj) (h.deg j hj) hne h1 h2 hq.symm with e | e
  · have := h.inj K le_rfl (j - 1) (by omega) e; omega
  · have := h.inj K le_rfl (j + 1) (by omega) e; omega

/-- The whole connected graph lies on a path closed under adjacency. -/
theorem D2Path.all_of_closed {x : ℕ → ι ⊕ κ} {K : ℕ} (h : D2Path A R C x K)
    (hconn : IsConn A R C) (hcl : ∀ i ≤ K, ∀ w, GAdj A R C (x i) w → ∃ j ≤ K, w = x j) :
    ∀ w ∈ vset R C, ∃ j ≤ K, w = x j := by
  have key : ∀ w, GReach A R C (x 0) w → ∃ j ≤ K, w = x j := by
    intro w hr
    induction hr with
    | refl => exact ⟨0, Nat.zero_le _, rfl⟩
    | tail _ hadj ih =>
      obtain ⟨j, hj, e⟩ := ih
      rw [e] at hadj
      exact hcl j hj _ hadj
  exact fun w hw => key w (hconn.2 _ (h.mem 0 (Nat.zero_le _)) w hw)

/-! ### The path extended by its ends -/

/-- `z 0, …, z (K+2)`: an end, `K + 1` interior vertices of degree 2, an end. -/
structure ExtPath (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) (z : ℕ → ι ⊕ κ) (K : ℕ) :
    Prop where
  mem : ∀ i ≤ K + 2, z i ∈ vset R C
  adj : ∀ i ≤ K + 1, GAdj A R C (z i) (z (i + 1))
  deg : ∀ i, 1 ≤ i → i ≤ K + 1 → vdeg A R C (z i) = 2
  ne : ∀ i, 1 ≤ i → i ≤ K + 1 → z (i - 1) ≠ z (i + 1)
  inj : ∀ a b, 1 ≤ a → a ≤ K + 1 → 1 ≤ b → b ≤ K + 1 → z a = z b → a = b

/-- The row of a vertex (default `d` for a column). -/
def rowOf (d : ι) : ι ⊕ κ → ι := Sum.elim id (fun _ => d)

/-- The column of a vertex (default `d` for a row). -/
def colOf (d : κ) : ι ⊕ κ → κ := Sum.elim (fun _ => d) id

theorem inl_rowOf {d : ι} {v : ι ⊕ κ} {i : ι} (h : v = .inl i) :
    (Sum.inl (rowOf d v) : ι ⊕ κ) = v := by subst h; rfl

theorem inr_colOf {d : κ} {v : ι ⊕ κ} {j : κ} (h : v = .inr j) :
    (Sum.inr (colOf d v) : ι ⊕ κ) = v := by subst h; rfl

namespace ExtPath

variable {z : ℕ → ι ⊕ κ} {K : ℕ} (h : ExtPath A R C z K) {i₀ : ι} (h1 : z 1 = .inl i₀)
include h h1

/-- Odd positions are rows, even positions columns. -/
theorem parity : ∀ t, (2 * t ≤ K + 2 → ∃ j, z (2 * t) = .inr j) ∧
    (2 * t + 1 ≤ K + 2 → ∃ i, z (2 * t + 1) = .inl i) := by
  intro t
  induction t with
  | zero =>
    refine ⟨fun _ => ?_, fun _ => ⟨i₀, h1⟩⟩
    have := h.adj 0 (by omega)
    rw [h1] at this
    exact this.inl_right
  | succ t ih =>
    have hev : 2 * (t + 1) ≤ K + 2 → ∃ j, z (2 * (t + 1)) = .inr j := fun hle => by
      obtain ⟨i, hi⟩ := ih.2 (by omega)
      have := h.adj (2 * t + 1) (by omega)
      rw [hi, show 2 * t + 1 + 1 = 2 * (t + 1) by ring] at this
      exact this.inl_left
    refine ⟨hev, fun hle => ?_⟩
    obtain ⟨j, hj⟩ := hev (by omega)
    have := h.adj (2 * (t + 1)) (by omega)
    rw [hj] at this
    exact this.inr_left

/-- The row sequence: `rs t = z (2t+1)`. -/
def rs (z : ℕ → ι ⊕ κ) (i₀ : ι) (t : ℕ) : ι := rowOf i₀ (z (2 * t + 1))

theorem inl_rs {t : ℕ} (ht : 2 * t + 1 ≤ K + 2) : (Sum.inl (rs z i₀ t) : ι ⊕ κ) = z (2 * t + 1) := by
  obtain ⟨i, hi⟩ := (h.parity h1 t).2 ht
  exact inl_rowOf hi

/-- The column sequence: `cs t = z (2t)`. -/
def cs (z : ℕ → ι ⊕ κ) (j₀ : κ) (t : ℕ) : κ := colOf j₀ (z (2 * t))

theorem inr_cs (j₀ : κ) {t : ℕ} (ht : 2 * t ≤ K + 2) :
    (Sum.inr (cs z j₀ t) : ι ⊕ κ) = z (2 * t) := by
  obtain ⟨j, hj⟩ := (h.parity h1 t).1 ht
  exact inr_colOf hj

theorem mem_rs {t : ℕ} (ht : 2 * t + 1 ≤ K + 2) : rs z i₀ t ∈ R := by
  have := h.mem _ ht
  rw [← h.inl_rs h1 ht] at this
  exact inl_mem_disjSum.mp this

theorem mem_cs (j₀ : κ) {t : ℕ} (ht : 2 * t ≤ K + 2) : cs z j₀ t ∈ C := by
  have := h.mem _ ht
  rw [← h.inr_cs h1 j₀ ht] at this
  exact inr_mem_disjSum.mp this

/-- The edges along the path. -/
theorem e1 (h01 : ZeroOneOn A R C) (j₀ : κ) {t : ℕ} (ht : 2 * t ≤ K + 1) :
    A (rs z i₀ t) (cs z j₀ t) = 1 := by
  have hadj := h.adj (2 * t) ht
  rw [← h.inr_cs h1 j₀ (by omega), ← h.inl_rs h1 (by omega)] at hadj
  have := h01 _ hadj.1 _ hadj.2.1
  have := hadj.2.2
  omega

theorem e2 (h01 : ZeroOneOn A R C) (j₀ : κ) {t : ℕ} (ht : 2 * t + 1 ≤ K + 1) :
    A (rs z i₀ t) (cs z j₀ (t + 1)) = 1 := by
  have hadj := h.adj (2 * t + 1) ht
  rw [← h.inl_rs h1 (by omega), show 2 * t + 1 + 1 = 2 * (t + 1) by ring,
    ← h.inr_cs h1 j₀ (by omega)] at hadj
  have := h01 _ hadj.1 _ hadj.2.1
  have := hadj.2.2
  omega

/-- An interior row has exactly its two path neighbours. -/
theorem row (j₀ : κ) {t : ℕ} (ht : 2 * t + 1 ≤ K + 1) :
    ∀ c' ∈ C, A (rs z i₀ t) c' ≠ 0 → c' = cs z j₀ t ∨ c' = cs z j₀ (t + 1) := by
  intro c' hc' hA
  have hm := h.mem (2 * t + 1) (by omega)
  have hadj : GAdj A R C (z (2 * t + 1)) (.inr c') := by
    rw [← h.inl_rs h1 (by omega)]; exact ⟨h.mem_rs h1 (by omega), hc', hA⟩
  have ha : GAdj A R C (z (2 * t + 1)) (z (2 * t)) := (h.adj (2 * t) (by omega)).symm
  have hb : GAdj A R C (z (2 * t + 1)) (z (2 * t + 1 + 1)) := h.adj (2 * t + 1) ht
  have hne := h.ne (2 * t + 1) (by omega) ht
  rw [show 2 * t + 1 - 1 = 2 * t by omega] at hne
  rcases eq_or_eq_of_vdeg_two hm (h.deg _ (by omega) ht) hne ha hb hadj with e | e
  · left
    rw [← h.inr_cs h1 j₀ (by omega)] at e
    exact Sum.inr_injective e
  · right
    rw [show 2 * t + 1 + 1 = 2 * (t + 1) by ring, ← h.inr_cs h1 j₀ (by omega)] at e
    exact Sum.inr_injective e

/-- An interior column has exactly its two path neighbours. -/
theorem col (j₀ : κ) {t : ℕ} (h1t : 1 ≤ t) (ht : 2 * t ≤ K + 1) :
    ∀ r' ∈ R, A r' (cs z j₀ t) ≠ 0 → r' = rs z i₀ (t - 1) ∨ r' = rs z i₀ t := by
  intro r' hr' hA
  have hm := h.mem (2 * t) (by omega)
  have hadj : GAdj A R C (z (2 * t)) (.inl r') := by
    rw [← h.inr_cs h1 j₀ (by omega)]; exact ⟨hr', h.mem_cs h1 j₀ (by omega), hA⟩
  have ha : GAdj A R C (z (2 * t)) (z (2 * t - 1)) := by
    have := h.adj (2 * t - 1) (by omega)
    rw [show 2 * t - 1 + 1 = 2 * t by omega] at this; exact this.symm
  have hb : GAdj A R C (z (2 * t)) (z (2 * t + 1)) := h.adj (2 * t) ht
  have hne := h.ne (2 * t) (by omega) ht
  rcases eq_or_eq_of_vdeg_two hm (h.deg _ (by omega) ht) hne ha hb hadj with e | e
  · left
    rw [show 2 * t - 1 = 2 * (t - 1) + 1 by omega, ← h.inl_rs h1 (by omega)] at e
    exact Sum.inl_injective e
  · right
    rw [← h.inl_rs h1 (by omega)] at e
    exact Sum.inl_injective e

theorem inj_rs {a b : ℕ} (ha : 2 * a + 1 ≤ K + 1) (hb : 2 * b + 1 ≤ K + 1)
    (e : rs z i₀ a = rs z i₀ b) : a = b := by
  have e' : (Sum.inl (rs z i₀ a) : ι ⊕ κ) = Sum.inl (rs z i₀ b) := by rw [e]
  rw [h.inl_rs h1 (by omega), h.inl_rs h1 (by omega)] at e'
  have := h.inj _ _ (by omega) ha (by omega) hb e'
  omega

theorem inj_cs (j₀ : κ) {a b : ℕ} (ha1 : 1 ≤ a) (ha : 2 * a ≤ K + 1) (hb1 : 1 ≤ b)
    (hb : 2 * b ≤ K + 1) (e : cs z j₀ a = cs z j₀ b) : a = b := by
  have e' : (Sum.inr (cs z j₀ a) : ι ⊕ κ) = Sum.inr (cs z j₀ b) := by rw [e]
  rw [h.inr_cs h1 j₀ (by omega), h.inr_cs h1 j₀ (by omega)] at e'
  have := h.inj _ _ (by omega) ha (by omega) hb e'
  omega

end ExtPath

/-! ### The coverage cases -/

/-- The cases of the 𝒞₁ coverage lemma (in one orientation). -/
inductive C1Case (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ) : Prop
  /-- `H` is a cycle (rule P2). -/
  | cycle (rs : ℕ → ι) (cs : ℕ → κ) (m : ℕ) (h : LoopIn A R C rs cs m)
      (hR : R = (Ico 0 (m + 1)).image rs) (hC : C = (Ico 0 (m + 1)).image cs)
  /-- A loop thread at a vertex of degree `≥ 3` (rule P5). -/
  | loop (rs : ℕ → ι) (cs : ℕ → κ) (m : ℕ) (h : LoopIn A R C rs cs m)
      (ha : 3 ≤ cdeg A R (cs 0))
  /-- A thread with odd interior and distinct ends of degree `≥ 3` (rule P7). -/
  | odd (rs : ℕ → ι) (cs : ℕ → κ) (m : ℕ) (h : OddThreadIn A R C rs cs m)
      (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ cdeg A R (cs (m + 1)))
  /-- A thread with even interior and ends of degree `≥ 3` (rule P7). -/
  | even (rs : ℕ → ι) (cs : ℕ → κ) (m : ℕ) (h : EvenThreadIn A R C rs cs m)
      (ha : 3 ≤ cdeg A R (cs 0)) (hb : 3 ≤ rdeg A C (rs m))

/-- **The coverage lemma from a maximal path starting at a row.** -/
theorem c1case_of_path {x : ℕ → ι ⊕ κ} {K : ℕ} (h01 : ZeroOneOn A R C) (hconn : IsConn A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) (hx : D2Path A R C x K)
    (hmax : ∀ y, ¬ D2Path A R C y (K + 1)) {i₀ : ι} (hx0 : x 0 = .inl i₀) : C1Case A R C := by
  -- the ends `p` and `q`
  obtain ⟨p, q, hp, hq, hends⟩ : ∃ p q, GAdj A R C (x 0) p ∧ GAdj A R C (x K) q ∧
      ((K = 0 ∧ p ≠ q) ∨ (1 ≤ K ∧ p ≠ x 1 ∧ q ≠ x (K - 1))) := by
    rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK
      obtain ⟨a, b, hab, ha, hb⟩ := exists_two_nbrs (hx.mem 0 le_rfl) (hx.deg 0 le_rfl)
      exact ⟨a, b, ha, hb, Or.inl ⟨rfl, hab⟩⟩
    · obtain ⟨a, ha, ha1⟩ := exists_other_nbr (hx.mem 0 (by omega)) (hx.deg 0 (by omega)) (x 1)
      obtain ⟨b, hb, hb1⟩ := exists_other_nbr (hx.mem K le_rfl) (hx.deg K le_rfl) (x (K - 1))
      exact ⟨a, b, ha, hb, Or.inr ⟨hK, ha1, hb1⟩⟩
  -- the extended path
  set z : ℕ → ι ⊕ κ := fun i => if i = 0 then p else if i ≤ K + 1 then x (i - 1) else q with hz
  have z0 : z 0 = p := by simp [hz]
  have zi : ∀ i ≤ K, z (i + 1) = x i := fun i hi => by
    simp [hz, show i + 1 ≤ K + 1 by omega]
  have zK : z (K + 2) = q := by simp [hz]
  have z1 : z 1 = .inl i₀ := by rw [zi 0 (Nat.zero_le _), hx0]
  have hE : ExtPath A R C z K := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i h1 h2 => ?_, fun i h1 h2 => ?_,
      fun a b ha1 ha hb1 hb e => ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [z0]; exact hp.mem.2
      · rcases Nat.lt_or_ge i (K + 2) with hlt | hge
        · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          rw [zi i' (by omega)]; exact hx.mem i' (by omega)
        · rw [show i = K + 2 by omega, zK]; exact hq.mem.2
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [z0, zi 0 (Nat.zero_le _)]; exact hp.symm
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rcases Nat.lt_or_ge i' K with hlt | hge
        · rw [zi i' (by omega), zi (i' + 1) (by omega)]; exact hx.adj i' hlt
        · rw [show i' = K by omega, zi K le_rfl, zK]; exact hq
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [zi i' (by omega)]; exact hx.deg i' (by omega)
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [show i' + 1 - 1 = i' by omega]
      rcases hends with ⟨hK0, hpq⟩ | ⟨hK1, hp1, hq1⟩
      · subst hK0
        obtain rfl : i' = 0 := by omega
        rw [z0, zK]; exact hpq
      · rcases Nat.eq_zero_or_pos i' with rfl | hi0
        · rw [z0, zi 1 hK1]; exact hp1
        · obtain ⟨i'', rfl⟩ : ∃ i'', i' = i'' + 1 := ⟨i' - 1, by omega⟩
          rw [zi i'' (by omega)]
          rcases Nat.lt_or_ge (i'' + 2) (K + 1) with hlt | hge
          · rw [show i'' + 1 + 1 + 1 = (i'' + 2) + 1 by omega, zi (i'' + 2) (by omega)]
            intro e
            have := hx.inj _ (by omega) _ (by omega) e; omega
          · rw [show i'' + 1 + 1 + 1 = K + 2 by omega, zK, show i'' = K - 1 by omega]
            exact fun e => hq1 e.symm
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      rw [zi a' (by omega), zi b' (by omega)] at e
      have := hx.inj _ (by omega) _ (by omega) e; omega
  -- `p` and `q` are off the path or close it
  have hpoff : (∀ i, 1 ≤ i → i ≤ K + 1 → p ≠ z i) ∨ (1 ≤ K ∧ p = x K) := by
    rcases hends with ⟨rfl, hpq⟩ | ⟨hK1, hp1, hq1⟩
    · left; intro i h1 h2
      obtain rfl : i = 1 := by omega
      rw [z1, ← hx0]; exact hp.ne.symm
    · rcases hx.start_nbr hK1 hp hp1 with hoff | hc
      · left; intro i h1 h2
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [zi i' (by omega)]; exact hoff i' (by omega)
      · exact Or.inr ⟨hK1, hc⟩
  -- degrees of the ends off the path
  have hdeg_p : (∀ i, 1 ≤ i → i ≤ K + 1 → p ≠ z i) → 3 ≤ vdeg A R C p := by
    intro hoff
    have h2 := hmin p hp.mem.2
    rcases Nat.lt_or_ge (vdeg A R C p) 3 with hlt | hge
    · exact absurd (hx.cons hp.mem.2 (by omega) hp.symm fun j hj e => hoff (j + 1) (by omega)
        (by omega) (by rw [zi j hj]; exact e)) (hmax _)
    · exact hge
  have hdeg_q : (∀ i, 1 ≤ i → i ≤ K + 1 → q ≠ z i) → 3 ≤ vdeg A R C q := by
    intro hoff
    have h2 := hmin q hq.mem.2
    rcases Nat.lt_or_ge (vdeg A R C q) 3 with hlt | hge
    · exact absurd (hx.snoc hq.mem.2 (by omega) hq fun j hj e => hoff (j + 1) (by omega)
        (by omega) (by rw [zi j hj]; exact e)) (hmax _)
    · exact hge
  -- the column at position 0
  obtain ⟨j₀, hj₀⟩ := (hE.parity z1 0).1 (by omega)
  have hcs0 : (Sum.inr (ExtPath.cs z j₀ 0) : ι ⊕ κ) = p := by
    rw [hE.inr_cs z1 j₀ (by omega)]; simp [z0]
  rcases Nat.even_or_odd K with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- `K = 2m`: `q` is a column; no cycle (`p` is a column, `x K` a row)
    have hKm : K = 2 * m := by omega
    have hqcol : (Sum.inr (ExtPath.cs z j₀ (m + 1)) : ι ⊕ κ) = q := by
      rw [hE.inr_cs z1 j₀ (by omega), show 2 * (m + 1) = K + 2 by omega, zK]
    have hpoff' : ∀ i, 1 ≤ i → i ≤ K + 1 → p ≠ z i := by
      rcases hpoff with h' | ⟨_, hc⟩
      · exact h'
      · exfalso
        obtain ⟨i, hi⟩ := (hE.parity z1 m).2 (by omega)
        rw [show 2 * m + 1 = K + 1 by omega, zi K le_rfl] at hi
        rw [hc, hi] at hcs0
        exact Sum.inr_ne_inl hcs0
    have hqoff : ∀ i, 1 ≤ i → i ≤ K + 1 → q ≠ z i := by
      rcases hends with ⟨rfl, hpq⟩ | ⟨hK1, hp1, hq1⟩
      · intro i h1 h2
        obtain rfl : i = 1 := by omega
        rw [z1, ← hx0]; exact hq.ne.symm
      · rcases hx.end_nbr hK1 hq hq1 with hoff | hc
        · intro i h1 h2
          obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          rw [zi i' (by omega)]; exact hoff i' (by omega)
        · exfalso
          rw [hc, hx0] at hqcol
          exact Sum.inr_ne_inl hqcol
    have hdp := hdeg_p hpoff'
    have hdq := hdeg_q hqoff
    by_cases hpq : p = q
    · -- a loop thread
      have hm1 : 1 ≤ m := by
        rcases hends with ⟨hK0, hpq'⟩ | ⟨hK1, -, -⟩
        · exact absurd hpq hpq'
        · omega
      refine C1Case.loop (ExtPath.rs z i₀) (ExtPath.cs z j₀) m ⟨hm1, fun k hk => ?_,
        fun k hk => ?_, ?_, fun a ha b hb e => ?_, fun a ha b hb e => ?_, fun k hk => ?_,
        fun k h1 hk => ?_, fun k hk => ?_, fun k hk => ?_⟩ ?_
      · exact hE.mem_rs z1 (by omega)
      · exact hE.mem_cs z1 j₀ (by omega)
      · exact Sum.inr_injective (hqcol.trans (hpq.symm.trans hcs0.symm))
      · exact hE.inj_rs z1 (by omega) (by omega) e
      · rcases Nat.eq_zero_or_pos a with rfl | ha0 <;> rcases Nat.eq_zero_or_pos b with rfl | hb0
        · rfl
        · exfalso
          have e' : (Sum.inr (ExtPath.cs z j₀ 0) : ι ⊕ κ) = Sum.inr (ExtPath.cs z j₀ b) := by
            rw [e]
          rw [hcs0, hE.inr_cs z1 j₀ (by omega)] at e'
          exact hpoff' (2 * b) (by omega) (by omega) e'
        · exfalso
          have e' : (Sum.inr (ExtPath.cs z j₀ 0) : ι ⊕ κ) = Sum.inr (ExtPath.cs z j₀ a) := by
            rw [e]
          rw [hcs0, hE.inr_cs z1 j₀ (by omega)] at e'
          exact hpoff' (2 * a) (by omega) (by omega) e'
        · exact hE.inj_cs z1 j₀ ha0 (by omega) hb0 (by omega) e
      · exact hE.row z1 j₀ (by omega)
      · exact hE.col z1 j₀ h1 (by omega)
      · exact hE.e1 z1 h01 j₀ (by omega)
      · exact hE.e2 z1 h01 j₀ (by omega)
      · have : cdeg A R (ExtPath.cs z j₀ 0) = vdeg A R C p := by rw [← hcs0]; rfl
        omega
    · -- an odd thread
      refine C1Case.odd (ExtPath.rs z i₀) (ExtPath.cs z j₀) m ⟨fun k hk => ?_, fun k hk => ?_,
        fun a ha b hb e => ?_, fun a ha b hb e => ?_, fun k hk => ?_, fun k h1 hk => ?_,
        fun k hk => ?_, fun k hk => ?_⟩ ?_ ?_
      · exact hE.mem_rs z1 (by omega)
      · exact hE.mem_cs z1 j₀ (by omega)
      · exact hE.inj_rs z1 (by omega) (by omega) e
      · -- columns: `p`, the interior columns, `q`
        have key : ∀ c, c ≤ m + 1 → (Sum.inr (ExtPath.cs z j₀ c) : ι ⊕ κ) =
            if c = 0 then p else if c = m + 1 then q else z (2 * c) := by
          intro c hc
          split_ifs with h0 h1
          · subst h0; exact hcs0
          · subst h1; exact hqcol
          · exact hE.inr_cs z1 j₀ (by omega)
        have e' : (Sum.inr (ExtPath.cs z j₀ a) : ι ⊕ κ) = Sum.inr (ExtPath.cs z j₀ b) := by rw [e]
        rw [key a ha, key b hb] at e'
        split_ifs at e' with h₁ h₂ h₃ h₄ h₃ h₄ h₂ h₃ h₄ <;> first
          | omega
          | exact absurd e' hpq
          | exact absurd e'.symm hpq
          | exact absurd e' (hpoff' _ (by omega) (by omega))
          | exact absurd e'.symm (hpoff' _ (by omega) (by omega))
          | exact absurd e' (hqoff _ (by omega) (by omega))
          | exact absurd e'.symm (hqoff _ (by omega) (by omega))
          | (have := hE.inj _ _ (by omega) (by omega) (by omega) (by omega) e'; omega)
      · exact hE.row z1 j₀ (by omega)
      · exact hE.col z1 j₀ h1 (by omega)
      · exact hE.e1 z1 h01 j₀ (by omega)
      · exact hE.e2 z1 h01 j₀ (by omega)
      · have : cdeg A R (ExtPath.cs z j₀ 0) = vdeg A R C p := by rw [← hcs0]; rfl
        omega
      · have : cdeg A R (ExtPath.cs z j₀ (m + 1)) = vdeg A R C q := by rw [← hqcol]; rfl
        omega
  · -- `K = 2m + 1`: `q` is a row
    have hKm : K = 2 * m + 1 := hm
    rcases hpoff with hpoff' | ⟨hK1, hc⟩
    · -- an even thread with `m + 1` interior rows
      have hqrow : (Sum.inl (ExtPath.rs z i₀ (m + 1)) : ι ⊕ κ) = q := by
        rw [hE.inl_rs z1 (by omega), show 2 * (m + 1) + 1 = K + 2 by omega, zK]
      have hqoff : ∀ i, 1 ≤ i → i ≤ K + 1 → q ≠ z i := by
        rcases hends with ⟨hK0, -⟩ | ⟨hK1, hp1, hq1⟩
        · omega
        · rcases hx.end_nbr hK1 hq hq1 with hoff | hc
          · intro i h1 h2
            obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
            rw [zi i' (by omega)]; exact hoff i' (by omega)
          · -- `q = x 0` would make `p = x K` (`x 0` has neighbours `x 1` and `p` only)
            exfalso
            rcases Nat.lt_or_ge K 2 with hK2 | hK2
            · exact hq1 (by rw [hc, show K - 1 = 0 by omega])
            rcases eq_or_eq_of_vdeg_two (hx.mem 0 (by omega)) (hx.deg 0 (by omega)) hp1.symm
              (hx.adj 0 (by omega)) hp (show GAdj A R C (x 0) (x K) by rw [← hc]; exact hq.symm)
              with e | e
            · have := hx.inj K le_rfl 1 (by omega) e; omega
            · exact hpoff' (K + 1) (by omega) le_rfl (by rw [zi K le_rfl]; exact e.symm)
      have hdp := hdeg_p hpoff'
      have hdq := hdeg_q hqoff
      refine C1Case.even (ExtPath.rs z i₀) (ExtPath.cs z j₀) (m + 1) ⟨by omega, fun k hk => ?_,
        fun k hk => ?_, fun a ha b hb e => ?_, fun a ha b hb e => ?_, fun k hk => ?_,
        fun k h1 hk => ?_, fun k hk => ?_, fun k hk => ?_⟩ ?_ ?_
      · exact hE.mem_rs z1 (by omega)
      · exact hE.mem_cs z1 j₀ (by omega)
      · rcases Nat.lt_or_ge a (m + 1) with ha' | ha' <;>
          rcases Nat.lt_or_ge b (m + 1) with hb' | hb'
        · exact hE.inj_rs z1 (by omega) (by omega) e
        · exfalso
          obtain rfl : b = m + 1 := by omega
          have e' : (Sum.inl (ExtPath.rs z i₀ a) : ι ⊕ κ) = Sum.inl (ExtPath.rs z i₀ (m + 1)) := by
            rw [e]
          rw [hqrow, hE.inl_rs z1 (by omega)] at e'
          exact hqoff (2 * a + 1) (by omega) (by omega) e'.symm
        · exfalso
          obtain rfl : a = m + 1 := by omega
          have e' : (Sum.inl (ExtPath.rs z i₀ (m + 1)) : ι ⊕ κ) = Sum.inl (ExtPath.rs z i₀ b) := by
            rw [e]
          rw [hqrow, hE.inl_rs z1 (by omega)] at e'
          exact hqoff (2 * b + 1) (by omega) (by omega) e'
        · omega
      · rcases Nat.eq_zero_or_pos a with rfl | ha0 <;> rcases Nat.eq_zero_or_pos b with rfl | hb0
        · rfl
        · exfalso
          have e' : (Sum.inr (ExtPath.cs z j₀ 0) : ι ⊕ κ) = Sum.inr (ExtPath.cs z j₀ b) := by
            rw [e]
          rw [hcs0, hE.inr_cs z1 j₀ (by omega)] at e'
          exact hpoff' (2 * b) (by omega) (by omega) e'
        · exfalso
          have e' : (Sum.inr (ExtPath.cs z j₀ 0) : ι ⊕ κ) = Sum.inr (ExtPath.cs z j₀ a) := by
            rw [e]
          rw [hcs0, hE.inr_cs z1 j₀ (by omega)] at e'
          exact hpoff' (2 * a) (by omega) (by omega) e'
        · exact hE.inj_cs z1 j₀ ha0 (by omega) hb0 (by omega) e
      · exact hE.row z1 j₀ (by omega)
      · exact hE.col z1 j₀ h1 (by omega)
      · exact hE.e1 z1 h01 j₀ (by omega)
      · exact hE.e2 z1 h01 j₀ (by omega)
      · have : cdeg A R (ExtPath.cs z j₀ 0) = vdeg A R C p := by rw [← hcs0]; rfl
        omega
      · have : rdeg A C (ExtPath.rs z i₀ (m + 1)) = vdeg A R C q := by rw [← hqrow]; rfl
        omega
    · -- the cycle: `p = x K`
      have hm1 : 1 ≤ m := by
        rcases hends with ⟨hK0, -⟩ | ⟨-, hp1, -⟩
        · omega
        · rcases Nat.eq_zero_or_pos m with rfl | h'
          · exfalso; exact hp1 (by rw [hc, show K = 1 by omega])
          · exact h'
      have hpz : p = z (K + 1) := by rw [zi K le_rfl]; exact hc
      -- every neighbour of a path vertex is on the path
      have hcl : ∀ i ≤ K, ∀ w, GAdj A R C (x i) w → ∃ j ≤ K, w = x j := by
        intro i hi w hw
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · rcases eq_or_eq_of_vdeg_two (hx.mem 0 (by omega)) (hx.deg 0 (by omega))
            (a := x 1) (b := x K) (fun e => by have := hx.inj 1 (by omega) K le_rfl e; omega)
            (hx.adj 0 (by omega)) (by rw [← hc]; exact hp) hw with e | e
          · exact ⟨1, by omega, e⟩
          · exact ⟨K, le_rfl, e⟩
        · have h1 : GAdj A R C (x i) (x (i - 1)) := by
            have := hx.adj (i - 1) (by omega)
            rw [show i - 1 + 1 = i by omega] at this; exact this.symm
          rcases Nat.lt_or_ge i K with hiK | hiK
          · rcases eq_or_eq_of_vdeg_two (hx.mem i hi) (hx.deg i hi)
              (fun e => by have := hx.inj _ (by omega) _ (by omega) e; omega) h1
              (hx.adj i hiK) hw with e | e
            · exact ⟨i - 1, by omega, e⟩
            · exact ⟨i + 1, hiK, e⟩
          · obtain rfl : i = K := by omega
            have hK0 : GAdj A R C (x i) (x 0) := by rw [← hc]; exact hp.symm
            rcases eq_or_eq_of_vdeg_two (hx.mem i hi) (hx.deg i hi)
              (fun e => by have := hx.inj _ (by omega) 0 (by omega) e; omega) h1 hK0 hw with e | e
            · exact ⟨i - 1, by omega, e⟩
            · exact ⟨0, by omega, e⟩
      have hall := hx.all_of_closed hconn hcl
      refine C1Case.cycle (ExtPath.rs z i₀) (ExtPath.cs z j₀) m ⟨hm1, fun k hk => ?_,
        fun k hk => ?_, ?_, fun a ha b hb e => ?_, fun a ha b hb e => ?_, fun k hk => ?_,
        fun k h1 hk => ?_, fun k hk => ?_, fun k hk => ?_⟩ ?_ ?_
      · exact hE.mem_rs z1 (by omega)
      · exact hE.mem_cs z1 j₀ (by omega)
      · apply Sum.inr_injective
        rw [hcs0, hE.inr_cs z1 j₀ (by omega), show 2 * (m + 1) = K + 1 by omega, hpz]
      · exact hE.inj_rs z1 (by omega) (by omega) e
      · -- `cs 0 = z (K + 1)` and `cs k = z (2k)`: distinct interior positions
        have key : ∀ c, c ≤ m → (Sum.inr (ExtPath.cs z j₀ c) : ι ⊕ κ) =
            z (if c = 0 then K + 1 else 2 * c) := by
          intro c hc'
          split_ifs with h0
          · subst h0; rw [hcs0, hpz]
          · exact hE.inr_cs z1 j₀ (by omega)
        have e' : (Sum.inr (ExtPath.cs z j₀ a) : ι ⊕ κ) = Sum.inr (ExtPath.cs z j₀ b) := by rw [e]
        rw [key a ha, key b hb] at e'
        have := hE.inj _ _ (by split_ifs <;> omega) (by split_ifs <;> omega)
          (by split_ifs <;> omega) (by split_ifs <;> omega) e'
        split_ifs at this <;> omega
      · exact hE.row z1 j₀ (by omega)
      · exact hE.col z1 j₀ h1 (by omega)
      · exact hE.e1 z1 h01 j₀ (by omega)
      · exact hE.e2 z1 h01 j₀ (by omega)
      · -- the rows of `H` are the path rows
        ext r
        constructor
        · intro hr
          obtain ⟨j, hj, e⟩ := hall (.inl r) (inl_mem_disjSum.mpr hr)
          rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
          · refine mem_image.mpr ⟨t, by rw [mem_Ico]; omega, Sum.inl_injective (β := κ) ?_⟩
            rw [hE.inl_rs z1 (by omega), zi (2 * t) (by omega), e]; congr 1; omega
          · exfalso
            obtain ⟨j', hj'⟩ := (hE.parity z1 (t + 1)).1 (by omega)
            rw [show 2 * (t + 1) = j + 1 by omega, zi j hj, ← e] at hj'
            exact Sum.inl_ne_inr hj'
        · intro hr
          obtain ⟨t, ht, rfl⟩ := mem_image.mp hr
          exact hE.mem_rs z1 (by rw [mem_Ico] at ht; omega)
      · -- the columns of `H` are the path columns
        ext c
        constructor
        · intro hcC
          obtain ⟨j, hj, e⟩ := hall (.inr c) (inr_mem_disjSum.mpr hcC)
          rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
          · exfalso
            obtain ⟨i', hi'⟩ := (hE.parity z1 t).2 (by omega)
            rw [show 2 * t + 1 = j + 1 by omega, zi j hj, ← e] at hi'
            exact Sum.inr_ne_inl hi'
          · rcases Nat.lt_or_ge t m with htm | htm
            · refine mem_image.mpr ⟨t + 1, by rw [mem_Ico]; omega, Sum.inr_injective (α := ι) ?_⟩
              rw [hE.inr_cs z1 j₀ (by omega), show 2 * (t + 1) = j + 1 by omega, zi j hj, e]
            · refine mem_image.mpr ⟨0, by rw [mem_Ico]; omega, Sum.inr_injective (α := ι) ?_⟩
              rw [hcs0, hc, e]; congr 1; omega
        · intro hcC
          obtain ⟨t, ht, rfl⟩ := mem_image.mp hcC
          exact hE.mem_cs z1 j₀ (by rw [mem_Ico] at ht; omega)

/-! ### Transposition and the coverage theorem -/

theorem gAdj_swap {u v : ι ⊕ κ} :
    GAdj (fun j i => A i j) C R u.swap v.swap ↔ GAdj A R C u v := by
  cases u with
  | inl i => cases v with
    | inl i' => exact Iff.rfl
    | inr j => exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
  | inr j => cases v with
    | inl i => exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
    | inr j' => exact Iff.rfl

theorem vdeg_swap (v : ι ⊕ κ) : vdeg (fun j i => A i j) C R v.swap = vdeg A R C v := by
  cases v <;> rfl

theorem mem_vset_swap {v : ι ⊕ κ} : v.swap ∈ vset C R ↔ v ∈ vset R C := by
  cases v <;> simp [inl_mem_disjSum, inr_mem_disjSum]

theorem D2Path.swap {x : ℕ → ι ⊕ κ} {k : ℕ} (h : D2Path A R C x k) :
    D2Path (fun j i => A i j) C R (Sum.swap ∘ x) k where
  mem i hi := mem_vset_swap.2 (h.mem i hi)
  deg i hi := by rw [Function.comp_apply, vdeg_swap]; exact h.deg i hi
  inj i hi j hj e := h.inj i hi j hj (by simpa using congrArg Sum.swap e)
  adj i hi := gAdj_swap.2 (h.adj i hi)

theorem GReach.swap {u v : ι ⊕ κ} (h : GReach A R C u v) :
    GReach (fun j i => A i j) C R u.swap v.swap := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hadj ih => exact ih.tail (gAdj_swap.2 hadj)

theorem IsConn.transpose (h : IsConn A R C) : IsConn (fun j i => A i j) C R := by
  obtain ⟨⟨v, hv⟩, hr⟩ := h
  refine ⟨⟨v.swap, mem_vset_swap.2 hv⟩, fun u hu w hw => ?_⟩
  have := (hr u.swap (mem_vset_swap.1 (by rw [Sum.swap_swap]; exact hu)) w.swap
    (mem_vset_swap.1 (by rw [Sum.swap_swap]; exact hw))).swap
  rwa [Sum.swap_swap, Sum.swap_swap] at this

/-- **Coverage of `𝒞₁`.** A connected graph of minimum degree `≥ 2` with a vertex of degree 2 is a
cycle, or has a loop thread or a thread with distinct ends of degree `≥ 3`, in itself or in its
transpose. -/
theorem c1_coverage (h01 : ZeroOneOn A R C) (hconn : IsConn A R C)
    (hmin : ∀ v ∈ vset R C, 2 ≤ vdeg A R C v) {v : ι ⊕ κ} (hv : v ∈ vset R C)
    (hd : vdeg A R C v = 2) : C1Case A R C ∨ C1Case (fun j i => A i j) C R := by
  obtain ⟨x, K, hx, hmax⟩ := exists_max_d2Path hv hd
  rcases hx0 : x 0 with i₀ | j₀
  · exact Or.inl (c1case_of_path h01 hconn hmin hx hmax hx0)
  · right
    refine c1case_of_path (x := Sum.swap ∘ x) (K := K) (i₀ := j₀) h01.transpose
      hconn.transpose (fun w hw => ?_) hx.swap (fun y hy => hmax _ hy.swap) (by simp [hx0])
    have := hmin w.swap (mem_vset_swap.1 (by rw [Sum.swap_swap]; exact hw))
    rwa [← vdeg_swap, Sum.swap_swap] at this

end Coverage

end ABW
