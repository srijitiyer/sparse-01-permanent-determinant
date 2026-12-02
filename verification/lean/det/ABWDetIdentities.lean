import ABWDetSub

/-!
# Graph identities for `|det|` (Milestone 2, second part)

The permanent library's identities for threads (I3) and cut vertices (rule C1), as inequalities
for `detAbsSub`:
* `detAbsSub_row_pair`: the Laplace inequality at a row with two possible neighbours;
* `detAbsSub_rowChain`, `detAbsSub_colChain`: forced chains (equalities), as `permSub_rowChain`;
* `detAbsSub_thread_even`, `detAbsSub_thread_odd`, `EvenThreadIn.detAbsSub_le`,
  `OddThreadIn.detAbsSub_le`: **(I3)**, `|det H| ≤ |det X₁| + |det X₂|` with the children of the
  permanent identity;
* `detAbsSub_loop`: **(I4)**, `|det H| ≤ 2 |det (H - p - loop)|`;
* `CutRow.detAbsSub_le`: **the cut-vertex rule C1**,
  `|det H| ≤ |det (S + v)| |det T| + |det S| |det (T + v)|` (one term vanishes by balance);
* `detAbsSub_cut`: **(I6), the cut inequality**, the input of P4\*:
  `|det H| ≤ Σ_U w(U) |det (S - V(U))| |det (T - V(U))|` over the matchings `U` of cut pairs, with
  the summands of `permSub_cut`. Proof: induction on the number of nonzero cut pairs; the edge
  expansion `detAbsSub_le_edge` at a cut edge `e` gives the matchings without `e` (child `H - e`)
  and, through `U' ↦ insert e U'`, those with `e` (child `H - u - v`).

The thread proofs are the permanent proofs (`permSub_thread_even/odd`), with the first expansion an
inequality and the forced chains equalities.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

section DetIdentities

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- **The Laplace inequality at a row with two possible neighbours** `c₁ ≠ c₂`. -/
theorem detAbsSub_row_pair (A : ι → κ → ℕ) {R : Finset ι} {C : Finset κ} {r : ι} {c₁ c₂ : κ}
    (hr : r ∈ R) (h₁ : c₁ ∈ C) (h₂ : c₂ ∈ C) (hne : c₁ ≠ c₂)
    (h0 : ∀ c' ∈ C, c' ≠ c₁ → c' ≠ c₂ → A r c' = 0) :
    detAbsSub A R C ≤ A r c₁ * detAbsSub A (R.erase r) (C.erase c₁) +
      A r c₂ * detAbsSub A (R.erase r) (C.erase c₂) := by
  refine (detAbsSub_le_row A hr).trans (le_of_eq ?_)
  exact sum_eq_add_of_mem c₁ c₂ h₁ h₂ hne fun c' hc' hn => by rw [h0 c' hc' hn.1 hn.2, zero_mul]

/-- **Forced chain (rows)**: the rows `x 0, …, x (m-1)` are forced in turn onto `y 0, …, y (m-1)`
(as `permSub_rowChain`). -/
theorem detAbsSub_rowChain (A : ι → κ → ℕ) (x : ℕ → ι) (y : ℕ → κ) :
    ∀ (m : ℕ) (R : Finset ι) (C : Finset κ), (∀ k < m, x k ∈ R) → (∀ k < m, y k ∈ C) →
      (∀ k < m, ∀ j < m, x k = x j → k = j) → (∀ k < m, ∀ j < m, y k = y j → k = j) →
      (∀ k < m, ∀ c ∈ C, A (x k) c ≠ 0 → c = y k ∨ ∃ j < k, c = y j) →
      detAbsSub A R C = (∏ k ∈ range m, A (x k) (y k)) *
        detAbsSub A (R \ (range m).image x) (C \ (range m).image y)
  | 0, R, C, _, _, _, _, _ => by simp
  | m + 1, R, C, hx, hy, hxi, hyi, hs => by
    rw [detAbsSub_rowChain A x y m R C (fun k hk => hx k (by omega)) (fun k hk => hy k (by omega))
      (fun k hk j hj => hxi k (by omega) j (by omega))
      (fun k hk j hj => hyi k (by omega) j (by omega)) (fun k hk => hs k (by omega))]
    have hxm : x m ∈ R \ (range m).image x := by
      rw [mem_sdiff, mem_image]
      refine ⟨hx m (by omega), ?_⟩
      rintro ⟨j, hj, hjm⟩
      rw [mem_range] at hj
      have := hxi j (by omega) m (by omega) hjm
      omega
    have hym : y m ∈ C \ (range m).image y := by
      rw [mem_sdiff, mem_image]
      refine ⟨hy m (by omega), ?_⟩
      rintro ⟨j, hj, hjm⟩
      rw [mem_range] at hj
      have := hyi j (by omega) m (by omega) hjm
      omega
    have hsupp : ∀ c ∈ C \ (range m).image y, c ≠ y m → A (x m) c = 0 := by
      intro c hc hne
      by_contra hA
      rcases hs m (by omega) c (mem_sdiff.mp hc).1 hA with h | ⟨j, hj, rfl⟩
      · exact hne h
      · exact (mem_sdiff.mp hc).2 (mem_image_of_mem _ (mem_range.mpr hj))
    rw [detAbsSub_of_row_single A hxm hym hsupp, prod_range_succ, range_succ, image_insert,
      image_insert, sdiff_insert, sdiff_insert]
    ring

/-- **Forced chain (columns).** -/
theorem detAbsSub_colChain (A : ι → κ → ℕ) (x : ℕ → ι) (y : ℕ → κ) (m : ℕ) (R : Finset ι)
    (C : Finset κ) (hx : ∀ k < m, x k ∈ R) (hy : ∀ k < m, y k ∈ C)
    (hxi : ∀ k < m, ∀ j < m, x k = x j → k = j) (hyi : ∀ k < m, ∀ j < m, y k = y j → k = j)
    (hs : ∀ k < m, ∀ r ∈ R, A r (y k) ≠ 0 → r = x k ∨ ∃ j < k, r = x j) :
    detAbsSub A R C = (∏ k ∈ range m, A (x k) (y k)) *
      detAbsSub A (R \ (range m).image x) (C \ (range m).image y) := by
  rw [← detAbsSub_transpose, detAbsSub_rowChain (fun j i => A i j) y x m C R hy hx hyi hxi hs,
    detAbsSub_transpose]

/-! ### Threads (I3) -/

theorem detAbsSub_thread_even (A : ι → κ → ℕ) (r : ℕ → ι) (c : ℕ → κ) (m : ℕ) (hm : 1 ≤ m)
    (R : Finset ι) (C : Finset κ)
    (hr : ∀ k ≤ m, r k ∈ R) (hc : ∀ k ≤ m, c k ∈ C)
    (hri : ∀ k ≤ m, ∀ j ≤ m, r k = r j → k = j) (hci : ∀ k ≤ m, ∀ j ≤ m, c k = c j → k = j)
    (hrow : ∀ k < m, ∀ c' ∈ C, A (r k) c' ≠ 0 → c' = c k ∨ c' = c (k + 1))
    (hcol : ∀ k, 1 ≤ k → k ≤ m → ∀ r' ∈ R, A r' (c k) ≠ 0 → r' = r (k - 1) ∨ r' = r k)
    (he1 : ∀ k ≤ m, A (r k) (c k) = 1) (he2 : ∀ k < m, A (r k) (c (k + 1)) = 1) :
    detAbsSub A R C ≤ detAbsSub A (R \ (Ico 0 m).image r) (C \ (Ico 1 (m + 1)).image c) +
      detAbsSub A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 0 (m + 1)).image c) := by
  have hne01 : c 1 ≠ c 0 := fun h => by have := hci 1 hm 0 (by omega) h; omega
  refine (detAbsSub_row_pair A (hr 0 (by omega)) (hc 1 hm) (hc 0 (by omega)) hne01
    (fun c' hc' h1 h0 => by
      by_contra hA
      rcases hrow 0 (by omega) c' hc' hA with h | h
      · exact h0 h
      · exact h1 h)).trans (le_of_eq ?_)
  rw [he2 0 (by omega), he1 0 (by omega), one_mul, one_mul]
  congr 1
  · -- the branch through `c 1`: rows `r 1, …, r (m-1)` are forced onto `c 2, …, c m`
    rw [detAbsSub_rowChain A (fun k => r (0 + 1 + k)) (fun k => c (1 + 1 + k)) (m - 1)
      (R.erase (r 0)) (C.erase (c 1))
      (fun k hk => mem_erase.mpr ⟨fun h => by have := hri _ (by omega) 0 (by omega) h; omega,
        hr _ (by omega)⟩)
      (fun k hk => mem_erase.mpr ⟨fun h => by have := hci _ (by omega) 1 (by omega) h; omega,
        hc _ (by omega)⟩)
      (fun k hk j hj h => by have := hri _ (by omega) _ (by omega) h; omega)
      (fun k hk j hj h => by have := hci _ (by omega) _ (by omega) h; omega)
      (fun k hk c' hc' hA => by
        rcases hrow (0 + 1 + k) (by omega) c' (mem_of_mem_erase hc') hA with h | h
        · rcases Nat.eq_zero_or_pos k with hk0 | hk0
          · subst hk0; exact absurd h (mem_erase.mp hc').1
          · exact Or.inr ⟨k - 1, by omega, by rw [h]; congr 1; omega⟩
        · exact Or.inl (by rw [h]; congr 1; omega)),
      prod_eq_one fun k hk => by
        have := he2 (0 + 1 + k) (by simp at hk; omega)
        rwa [show 0 + 1 + k + 1 = 1 + 1 + k by omega] at this,
      one_mul, erase_sdiff_image_shift, erase_sdiff_image_shift,
      show 0 + 1 + (m - 1) = m by omega, show 1 + 1 + (m - 1) = m + 1 by omega]
  · -- the branch through `c 0`: columns `c 1, …, c m` are forced onto `r 1, …, r m`
    rw [detAbsSub_colChain A (fun k => r (0 + 1 + k)) (fun k => c (0 + 1 + k)) m
      (R.erase (r 0)) (C.erase (c 0))
      (fun k hk => mem_erase.mpr ⟨fun h => by have := hri _ (by omega) 0 (by omega) h; omega,
        hr _ (by omega)⟩)
      (fun k hk => mem_erase.mpr ⟨fun h => by have := hci _ (by omega) 0 (by omega) h; omega,
        hc _ (by omega)⟩)
      (fun k hk j hj h => by have := hri _ (by omega) _ (by omega) h; omega)
      (fun k hk j hj h => by have := hci _ (by omega) _ (by omega) h; omega)
      (fun k hk r' hr' hA => by
        rcases hcol (0 + 1 + k) (by omega) (by omega) r' (mem_of_mem_erase hr') hA with h | h
        · rcases Nat.eq_zero_or_pos k with hk0 | hk0
          · subst hk0; exact absurd h (mem_erase.mp hr').1
          · exact Or.inr ⟨k - 1, by omega, by rw [h]; congr 1; omega⟩
        · exact Or.inl h),
      prod_eq_one fun k hk => he1 (0 + 1 + k) (by simp at hk; omega),
      one_mul, erase_sdiff_image_shift, erase_sdiff_image_shift,
      show 0 + 1 + m = m + 1 by omega]


theorem detAbsSub_thread_odd (A : ι → κ → ℕ) (r : ℕ → ι) (c : ℕ → κ) (m : ℕ)
    (R : Finset ι) (C : Finset κ)
    (hr : ∀ k ≤ m, r k ∈ R) (hc : ∀ k ≤ m + 1, c k ∈ C)
    (hri : ∀ k ≤ m, ∀ j ≤ m, r k = r j → k = j) (h01 : c 0 ≠ c 1)
    (hci0 : ∀ k ≤ m, ∀ j ≤ m, c k = c j → k = j)
    (hci1 : ∀ k, 1 ≤ k → k ≤ m + 1 → ∀ j, 1 ≤ j → j ≤ m + 1 → c k = c j → k = j)
    (hrow : ∀ k ≤ m, ∀ c' ∈ C, A (r k) c' ≠ 0 → c' = c k ∨ c' = c (k + 1))
    (hcol : ∀ k, 1 ≤ k → k ≤ m → ∀ r' ∈ R, A r' (c k) ≠ 0 → r' = r (k - 1) ∨ r' = r k)
    (he1 : ∀ k ≤ m, A (r k) (c k) = 1) (he2 : ∀ k ≤ m, A (r k) (c (k + 1)) = 1) :
    detAbsSub A R C ≤ detAbsSub A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 0 (m + 1)).image c) +
      detAbsSub A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 1 (m + 2)).image c) := by
  refine (detAbsSub_row_pair A (hr 0 (by omega)) (hc 0 (by omega)) (hc 1 (by omega)) h01
    (fun c' hc' h0 h1 => by
      by_contra hA
      rcases hrow 0 (by omega) c' hc' hA with h | h
      · exact h0 h
      · exact h1 h)).trans (le_of_eq ?_)
  rw [he1 0 (by omega), he2 0 (by omega), one_mul, one_mul]
  congr 1
  · -- the branch through `c 0`: columns `c 1, …, c m` are forced onto `r 1, …, r m`
    rw [detAbsSub_colChain A (fun k => r (0 + 1 + k)) (fun k => c (0 + 1 + k)) m
      (R.erase (r 0)) (C.erase (c 0))
      (fun k hk => mem_erase.mpr ⟨fun h => by have := hri _ (by omega) 0 (by omega) h; omega,
        hr _ (by omega)⟩)
      (fun k hk => mem_erase.mpr ⟨fun h => by
          have := hci0 _ (by omega) 0 (by omega) h; omega, hc _ (by omega)⟩)
      (fun k hk j hj h => by have := hri _ (by omega) _ (by omega) h; omega)
      (fun k hk j hj h => by have := hci0 _ (by omega) _ (by omega) h; omega)
      (fun k hk r' hr' hA => by
        rcases hcol (0 + 1 + k) (by omega) (by omega) r' (mem_of_mem_erase hr') hA with h | h
        · rcases Nat.eq_zero_or_pos k with hk0 | hk0
          · subst hk0; exact absurd h (mem_erase.mp hr').1
          · exact Or.inr ⟨k - 1, by omega, by rw [h]; congr 1; omega⟩
        · exact Or.inl h),
      prod_eq_one fun k hk => he1 (0 + 1 + k) (by simp at hk; omega),
      one_mul, erase_sdiff_image_shift, erase_sdiff_image_shift,
      show 0 + 1 + m = m + 1 by omega]
  · -- the branch through `c 1`: rows `r 1, …, r m` are forced onto `c 2, …, c (m+1)`
    rw [detAbsSub_rowChain A (fun k => r (0 + 1 + k)) (fun k => c (1 + 1 + k)) m
      (R.erase (r 0)) (C.erase (c 1))
      (fun k hk => mem_erase.mpr ⟨fun h => by have := hri _ (by omega) 0 (by omega) h; omega,
        hr _ (by omega)⟩)
      (fun k hk => mem_erase.mpr ⟨fun h => by
          have := hci1 _ (by omega) (by omega) 1 (by omega) (by omega) h; omega,
        hc _ (by omega)⟩)
      (fun k hk j hj h => by have := hri _ (by omega) _ (by omega) h; omega)
      (fun k hk j hj h => by
        have := hci1 _ (by omega) (by omega) _ (by omega) (by omega) h; omega)
      (fun k hk c' hc' hA => by
        rcases hrow (0 + 1 + k) (by omega) c' (mem_of_mem_erase hc') hA with h | h
        · rcases Nat.eq_zero_or_pos k with hk0 | hk0
          · subst hk0; exact absurd h (mem_erase.mp hc').1
          · exact Or.inr ⟨k - 1, by omega, by rw [h]; congr 1; omega⟩
        · exact Or.inl (by rw [h]; congr 1; omega)),
      prod_eq_one fun k hk => by
        have := he2 (0 + 1 + k) (by simp at hk; omega)
        rwa [show 0 + 1 + k + 1 = 1 + 1 + k by omega] at this,
      one_mul, erase_sdiff_image_shift, erase_sdiff_image_shift,
      show 0 + 1 + m = m + 1 by omega, show 1 + 1 + m = m + 2 by omega]


/-- **(I4), loops**: a cycle `c 0 - r 0 - c 1 - ⋯ - c m - r m - c 0` through `p = c 0` whose other
vertices have degree 2 gives `|det H| ≤ 2 |det (H - p - loop)|` (as `permSub_loop`). -/
theorem detAbsSub_loop (A : ι → κ → ℕ) (r : ℕ → ι) (c : ℕ → κ) (m : ℕ) (hm : 1 ≤ m)
    (R : Finset ι) (C : Finset κ)
    (hr : ∀ k ≤ m, r k ∈ R) (hc : ∀ k ≤ m, c k ∈ C) (hloop : c (m + 1) = c 0)
    (hri : ∀ k ≤ m, ∀ j ≤ m, r k = r j → k = j) (hci : ∀ k ≤ m, ∀ j ≤ m, c k = c j → k = j)
    (hrow : ∀ k ≤ m, ∀ c' ∈ C, A (r k) c' ≠ 0 → c' = c k ∨ c' = c (k + 1))
    (hcol : ∀ k, 1 ≤ k → k ≤ m → ∀ r' ∈ R, A r' (c k) ≠ 0 → r' = r (k - 1) ∨ r' = r k)
    (he1 : ∀ k ≤ m, A (r k) (c k) = 1) (he2 : ∀ k ≤ m, A (r k) (c (k + 1)) = 1) :
    detAbsSub A R C ≤
      2 * detAbsSub A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 0 (m + 1)).image c) := by
  have hci1 : ∀ k, 1 ≤ k → k ≤ m + 1 → ∀ j, 1 ≤ j → j ≤ m + 1 → c k = c j → k = j := by
    intro k hk1 hk j hj1 hj h
    rcases Nat.lt_or_ge k (m + 1) with hk' | hk' <;> rcases Nat.lt_or_ge j (m + 1) with hj' | hj'
    · exact hci k (by omega) j (by omega) h
    · rw [show j = m + 1 by omega, hloop] at h; have := hci k (by omega) 0 (by omega) h; omega
    · rw [show k = m + 1 by omega, hloop] at h; have := hci 0 (by omega) j (by omega) h; omega
    · omega
  have himg : (Ico 1 (m + 2)).image c = (Ico 0 (m + 1)).image c := by
    ext z
    simp only [mem_image, mem_Ico]
    constructor
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      rcases Nat.lt_or_ge i (m + 1) with h | h
      · exact ⟨i, ⟨by omega, h⟩, rfl⟩
      · exact ⟨0, ⟨le_rfl, by omega⟩, by rw [show i = m + 1 by omega, hloop]⟩
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      rcases Nat.eq_zero_or_pos i with h | h
      · exact ⟨m + 1, ⟨by omega, by omega⟩, by rw [hloop, h]⟩
      · exact ⟨i, ⟨by omega, by omega⟩, rfl⟩
  refine (detAbsSub_thread_odd A r c m R C hr (fun k hk => by
      rcases Nat.lt_or_ge k (m + 1) with h | h
      · exact hc k (by omega)
      · rw [show k = m + 1 by omega, hloop]; exact hc 0 (by omega))
    hri (fun h => by have := hci 0 (by omega) 1 hm h; omega) hci hci1 hrow hcol he1 he2).trans
    (le_of_eq ?_)
  rw [himg]
  ring

/-- **(I3) for an even thread**, as `EvenThreadIn.permSub_eq`. -/
theorem EvenThreadIn.detAbsSub_le {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {r : ℕ → ι}
    {c : ℕ → κ} {m : ℕ} (h : EvenThreadIn A R C r c m) :
    detAbsSub A R C ≤ detAbsSub A (R \ (Ico 0 m).image r) (C \ (Ico 1 (m + 1)).image c) +
      detAbsSub A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 0 (m + 1)).image c) :=
  detAbsSub_thread_even A r c m h.one_le R C h.mem_r h.mem_c h.inj_r h.inj_c h.row h.col h.e1 h.e2

/-- **(I3) for an odd thread**, as `OddThreadIn.permSub_eq`. -/
theorem OddThreadIn.detAbsSub_le {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {r : ℕ → ι}
    {c : ℕ → κ} {m : ℕ} (h : OddThreadIn A R C r c m) :
    detAbsSub A R C ≤ detAbsSub A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 0 (m + 1)).image c) +
      detAbsSub A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 1 (m + 2)).image c) :=
  detAbsSub_thread_odd A r c m R C h.mem_r h.mem_c h.inj_r
    (fun e => by have := h.inj_c 0 (by omega) 1 (by omega) e; omega)
    (fun k hk j hj e => h.inj_c k (by omega) j (by omega) e)
    (fun k _ hk j _ hj e => h.inj_c k hk j hj e) h.row h.col h.e1 h.e2

/-! ### The cut-vertex rule C1 -/

/-- **The cut-vertex rule C1**: for a cut row `v` with `H - v = S ⊔ T`,
`|det H| ≤ |det (S + v)| |det T| + |det S| |det (T + v)|`. Split the row `v` into its parts on
`CS` and on `CT`; each piece has no edges between `S + v` and `T` (resp. `S` and `T + v`). By
balance one of the two terms vanishes (`detAbsSub_of_card_ne`). -/
theorem CutRow.detAbsSub_le {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {v : ι}
    {RS RT : Finset ι} {CS CT : Finset κ} (h : CutRow A R C v RS RT CS CT) :
    detAbsSub A R C ≤ detAbsSub A (insert v RS) CS * detAbsSub A RT CT +
      detAbsSub A RS CS * detAbsSub A (insert v RT) CT := by
  have hvS := h.v_not_mem_S
  have hvT := h.v_not_mem_T
  set A₁ : ι → κ → ℕ := fun i j => if i = v then (if j ∈ CS then A v j else 0) else A i j
  set A₂ : ι → κ → ℕ := fun i j => if i = v then (if j ∈ CS then 0 else A v j) else A i j
  have hsplit := detAbsZ_le_add (R := R) (C := C) (fun i j => (A i j : ℤ))
    (fun i j => (A₁ i j : ℤ)) (fun i j => (A₂ i j : ℤ)) h.hv
    (fun j _ => by by_cases hj : j ∈ CS <;> simp [A₁, A₂, hj])
    (fun i _ hi j _ => by simp [A₁, hi]) (fun i _ hi j _ => by simp [A₂, hi])
  change detAbsSub A R C ≤ detAbsSub A₁ R C + detAbsSub A₂ R C at hsplit
  have hdisjS : Disjoint (insert v RS) RT := disjoint_insert_left.mpr ⟨hvT, h.hR⟩
  have hdisjT : Disjoint RS (insert v RT) := disjoint_insert_right.mpr ⟨hvS, h.hR⟩
  have e₁ : detAbsSub A₁ R C = detAbsSub A (insert v RS) CS * detAbsSub A RT CT := by
    rw [← h.insert_union, ← h.hCU, detAbsSub_union_noedge A₁ hdisjS h.hC]
    · congr 1
      · exact detAbsSub_congr fun i _ j hj => by
          by_cases hi : i = v
          · subst hi; simp [A₁, hj]
          · simp [A₁, hi]
      · exact detAbsSub_congr fun i hi j _ => by
          have : i ≠ v := fun e => hvT (e ▸ hi)
          simp [A₁, this]
    · intro i hi j hj
      have hjS : j ∉ CS := fun e => disjoint_left.mp h.hC e hj
      rcases mem_insert.mp hi with rfl | hi'
      · simp [A₁, hjS]
      · have : i ≠ v := fun e => hvS (e ▸ hi')
        simp only [A₁, if_neg this]
        exact h.hST i hi' j hj
    · intro i hi j hj
      have : i ≠ v := fun e => hvT (e ▸ hi)
      simp only [A₁, if_neg this]
      exact h.hTS i hi j hj
  have e₂ : detAbsSub A₂ R C = detAbsSub A RS CS * detAbsSub A (insert v RT) CT := by
    have hRU : RS ∪ insert v RT = R := by
      rw [union_insert, ← Finset.insert_union, h.insert_union]
    rw [← hRU, ← h.hCU, detAbsSub_union_noedge A₂ hdisjT h.hC]
    · congr 1
      · exact detAbsSub_congr fun i hi j _ => by
          have : i ≠ v := fun e => hvS (e ▸ hi)
          simp [A₂, this]
      · exact detAbsSub_congr fun i _ j hj => by
          have hjS : j ∉ CS := fun e => disjoint_left.mp h.hC e hj
          by_cases hi : i = v
          · subst hi; simp [A₂, hjS]
          · simp [A₂, hi]
    · intro i hi j hj
      have : i ≠ v := fun e => hvS (e ▸ hi)
      simp only [A₂, if_neg this]
      exact h.hST i hi j hj
    · intro i hi j hj
      rcases mem_insert.mp hi with rfl | hi'
      · simp [A₂, hj]
      · have : i ≠ v := fun e => hvT (e ▸ hi')
        simp only [A₂, if_neg this]
        exact h.hTS i hi' j hj
  rw [e₁, e₂] at hsplit
  exact hsplit

/-! ### The cut identity (I6) -/

/-- The summand of the cut inequality for a matching `U` of cut pairs:
`w(U) · |det (S - V(U))| · |det (T - V(U))|`. -/
noncomputable def cutTermD (A : ι → κ → ℕ) (RS RT : Finset ι) (CS CT : Finset κ)
    (U : Finset (ι × κ)) : ℕ :=
  (∏ e ∈ U, A e.1 e.2) * (detAbsSub A (RS \ U.image Prod.fst) (CS \ U.image Prod.snd) *
    detAbsSub A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd))

/-- The number of nonzero cut pairs (the induction measure of the cut inequality). -/
def cutCount (A : ι → κ → ℕ) (RS RT : Finset ι) (CS CT : Finset κ) : ℕ :=
  ((cutPairs RS RT CS CT).filter fun e => A e.1 e.2 ≠ 0).card

theorem mem_cutPairs {RS RT : Finset ι} {CS CT : Finset κ} {e : ι × κ} :
    e ∈ cutPairs RS RT CS CT ↔ (e.1 ∈ RS ∧ e.2 ∈ CT) ∨ (e.1 ∈ RT ∧ e.2 ∈ CS) := by
  unfold cutPairs; rw [mem_union, mem_product, mem_product]

/-- The cut inequality with no nonzero cut pair: the `U = ∅` term. -/
theorem detAbsSub_cut_noedge (A : ι → κ → ℕ) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT)
    (h0 : ∀ e ∈ cutPairs RS RT CS CT, A e.1 e.2 = 0) :
    detAbsSub A (RS ∪ RT) (CS ∪ CT) ≤
      ∑ U ∈ (cutPairs RS RT CS CT).powerset.filter IsMatching, cutTermD A RS RT CS CT U := by
  have hm0 : (∅ : Finset (ι × κ)) ∈ (cutPairs RS RT CS CT).powerset.filter IsMatching :=
    mem_filter.mpr ⟨empty_mem_powerset _, by simp [IsMatching]⟩
  refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => Nat.zero_le _) hm0)
  rw [detAbsSub_union_noedge A hR hC (fun i hi j hj => h0 (i, j) (mem_cutPairs.mpr
    (Or.inl ⟨hi, hj⟩))) (fun i hi j hj => h0 (i, j) (mem_cutPairs.mpr (Or.inr ⟨hi, hj⟩)))]
  simp [cutTermD]

/-- A matching of cut pairs of `H - r - c` avoids the row `r` and the column `c`. -/
theorem cutPairs_erase_fst {RS RT : Finset ι} {CS CT : Finset κ} {r : ι} {c : κ} {e : ι × κ}
    (he : e ∈ cutPairs (RS.erase r) (RT.erase r) (CS.erase c) (CT.erase c)) :
    e.1 ≠ r ∧ e.2 ≠ c ∧ e ∈ cutPairs RS RT CS CT := by
  rcases mem_cutPairs.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨ne_of_mem_erase h1, ne_of_mem_erase h2,
      mem_cutPairs.mpr (Or.inl ⟨mem_of_mem_erase h1, mem_of_mem_erase h2⟩)⟩
  · exact ⟨ne_of_mem_erase h1, ne_of_mem_erase h2,
      mem_cutPairs.mpr (Or.inr ⟨mem_of_mem_erase h1, mem_of_mem_erase h2⟩)⟩

/-- **The cut inequality**, by induction on the number of nonzero cut pairs. -/
theorem detAbsSub_cut_aux : ∀ (k : ℕ) (A : ι → κ → ℕ) (RS RT : Finset ι) (CS CT : Finset κ),
    Disjoint RS RT → Disjoint CS CT → cutCount A RS RT CS CT ≤ k →
    detAbsSub A (RS ∪ RT) (CS ∪ CT) ≤
      ∑ U ∈ (cutPairs RS RT CS CT).powerset.filter IsMatching, cutTermD A RS RT CS CT U := by
  intro k
  induction k with
  | zero =>
    intro A RS RT CS CT hR hC hk
    refine detAbsSub_cut_noedge A hR hC fun e he => ?_
    by_contra hA
    have hmem : e ∈ (cutPairs RS RT CS CT).filter fun e => A e.1 e.2 ≠ 0 :=
      mem_filter.mpr ⟨he, hA⟩
    have := card_pos.mpr ⟨e, hmem⟩
    unfold cutCount at hk; omega
  | succ k ih =>
    intro A RS RT CS CT hR hC hk
    by_cases h0 : ∀ e ∈ cutPairs RS RT CS CT, A e.1 e.2 = 0
    · exact detAbsSub_cut_noedge A hR hC h0
    push_neg at h0
    obtain ⟨⟨r, c⟩, he, hA⟩ := h0
    set M := (cutPairs RS RT CS CT).powerset.filter IsMatching with hM
    set F := (cutPairs RS RT CS CT).filter fun e => A e.1 e.2 ≠ 0 with hF
    have heF : (r, c) ∈ F := mem_filter.mpr ⟨he, hA⟩
    have hFk : F.card ≤ k + 1 := hk
    have hrc := mem_cutPairs.mp he
    -- `(r, c)` lies in no diagonal block
    have hnS : ∀ i ∈ RS, ∀ j ∈ CS, ¬ (i = r ∧ j = c) := by
      rintro i hi j hj ⟨rfl, rfl⟩
      rcases hrc with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact disjoint_left.mp hC hj h2
      · exact disjoint_left.mp hR hi h1
    have hnT : ∀ i ∈ RT, ∀ j ∈ CT, ¬ (i = r ∧ j = c) := by
      rintro i hi j hj ⟨rfl, rfl⟩
      rcases hrc with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact disjoint_left.mp hR h1 hi
      · exact disjoint_left.mp hC h2 hj
    have hr : r ∈ RS ∪ RT := by
      rcases hrc with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact mem_union_left _ h1
      · exact mem_union_right _ h1
    have hc : c ∈ CS ∪ CT := by
      rcases hrc with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact mem_union_right _ h2
      · exact mem_union_left _ h2
    -- 1. expansion at the cut edge `rc`
    refine (detAbsSub_le_edge A hr hc).trans ?_
    -- 2. the first child `H - rc`: the matchings not containing `rc`
    have h₁ : detAbsSub (delEdge A r c) (RS ∪ RT) (CS ∪ CT) ≤
        ∑ U ∈ M.filter (fun U => (r, c) ∉ U), cutTermD A RS RT CS CT U := by
      have hk₁ : cutCount (delEdge A r c) RS RT CS CT ≤ k := by
        have hsub : ((cutPairs RS RT CS CT).filter fun e => delEdge A r c e.1 e.2 ≠ 0) ⊆
            F.erase (r, c) := by
          intro e he'
          obtain ⟨he1, he2⟩ := mem_filter.mp he'
          have hne : e ≠ (r, c) := by
            rintro rfl; exact he2 (by simp [delEdge])
          refine mem_erase.mpr ⟨hne, mem_filter.mpr ⟨he1, fun h => he2 ?_⟩⟩
          unfold delEdge; split_ifs <;> simp_all
        have := card_le_card hsub
        rw [card_erase_of_mem heF] at this
        unfold cutCount; omega
      refine (ih (delEdge A r c) RS RT CS CT hR hC hk₁).trans (le_of_eq ?_)
      rw [← sum_filter_add_sum_filter_not M (fun U => (r, c) ∉ U)]
      have hz : ∑ U ∈ M.filter (fun U => ¬ (r, c) ∉ U), cutTermD (delEdge A r c) RS RT CS CT U
          = 0 := by
        refine sum_eq_zero fun U hU => ?_
        have hU : (r, c) ∈ U := by simpa using (mem_filter.mp hU).2
        unfold cutTermD
        rw [prod_eq_zero hU (by simp [delEdge]), zero_mul]
      rw [hz, add_zero]
      refine sum_congr rfl fun U hU => ?_
      have hU' := (mem_filter.mp hU).2
      unfold cutTermD
      congr 1
      · refine prod_congr rfl fun e' he' => ?_
        have : ¬ (e'.1 = r ∧ e'.2 = c) := fun h => hU' (by
          have : e' = (r, c) := Prod.ext h.1 h.2
          rwa [← this])
        simp [delEdge, this]
      · congr 1
        · exact detAbsSub_congr fun i hi j hj => by
            simp [delEdge, hnS i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1]
        · exact detAbsSub_congr fun i hi j hj => by
            simp [delEdge, hnT i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1]
    -- 3. the second child `H - r - c`: the matchings containing `rc`
    have h₂ : A r c * detAbsSub A ((RS ∪ RT).erase r) ((CS ∪ CT).erase c) ≤
        ∑ U ∈ M.filter (fun U => (r, c) ∈ U), cutTermD A RS RT CS CT U := by
      set M' := (cutPairs (RS.erase r) (RT.erase r) (CS.erase c) (CT.erase c)).powerset.filter
        IsMatching with hM'
      have hk₂ : cutCount A (RS.erase r) (RT.erase r) (CS.erase c) (CT.erase c) ≤ k := by
        have hsub : ((cutPairs (RS.erase r) (RT.erase r) (CS.erase c) (CT.erase c)).filter
            fun e => A e.1 e.2 ≠ 0) ⊆ F.erase (r, c) := by
          intro e he'
          obtain ⟨he1, he2⟩ := mem_filter.mp he'
          obtain ⟨h1, -, h3⟩ := cutPairs_erase_fst he1
          exact mem_erase.mpr ⟨fun h => h1 (by rw [h]), mem_filter.mpr ⟨h3, he2⟩⟩
        have := card_le_card hsub
        rw [card_erase_of_mem heF] at this
        unfold cutCount; omega
      have hIH := ih A (RS.erase r) (RT.erase r) (CS.erase c) (CT.erase c)
        (disjoint_of_subset_left (erase_subset _ _) (disjoint_of_subset_right (erase_subset _ _) hR))
        (disjoint_of_subset_left (erase_subset _ _) (disjoint_of_subset_right (erase_subset _ _) hC))
        hk₂
      rw [erase_union_distrib, erase_union_distrib]
      refine (Nat.mul_le_mul_left _ hIH).trans ?_
      rw [mul_sum]
      -- every `U' ∈ M'` avoids `r` and `c`
      have havoid : ∀ U' ∈ M', ∀ e ∈ U', e.1 ≠ r ∧ e.2 ≠ c ∧ e ∈ cutPairs RS RT CS CT :=
        fun U' hU' e he' => cutPairs_erase_fst (mem_powerset.mp (mem_filter.mp hU').1 he')
      have hnot : ∀ U' ∈ M', (r, c) ∉ U' := fun U' hU' h => (havoid U' hU' _ h).1 rfl
      have hterm : ∀ U' ∈ M', A r c * cutTermD A (RS.erase r) (RT.erase r) (CS.erase c)
          (CT.erase c) U' = cutTermD A RS RT CS CT (insert (r, c) U') := by
        intro U' hU'
        unfold cutTermD
        rw [prod_insert (hnot U' hU'), image_insert, image_insert, sdiff_insert, sdiff_insert,
          sdiff_insert, sdiff_insert, ← erase_sdiff_comm, ← erase_sdiff_comm, ← erase_sdiff_comm,
          ← erase_sdiff_comm]
        ring
      rw [sum_congr rfl hterm, ← sum_image (g := insert (r, c)) (fun U₁ h₁ U₂ h₂ h => by
        rw [← erase_insert (hnot U₁ h₁), h, erase_insert (hnot U₂ h₂)])]
      refine sum_le_sum_of_subset fun U hU => ?_
      obtain ⟨U', hU', rfl⟩ := mem_image.mp hU
      have hU'm := (mem_filter.mp hU').2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr fun e he' => ?_, ?_, ?_⟩,
        mem_insert_self _ _⟩
      · rcases mem_insert.mp he' with rfl | he'
        · exact he
        · exact (havoid U' hU' e he').2.2
      · intro e₁ h₁ e₂ h₂ h
        rcases mem_insert.mp h₁ with rfl | h₁ <;> rcases mem_insert.mp h₂ with rfl | h₂
        · rfl
        · exact absurd h.symm (havoid U' hU' e₂ h₂).1
        · exact absurd h (havoid U' hU' e₁ h₁).1
        · exact hU'm.1 e₁ h₁ e₂ h₂ h
      · intro e₁ h₁ e₂ h₂ h
        rcases mem_insert.mp h₁ with rfl | h₁ <;> rcases mem_insert.mp h₂ with rfl | h₂
        · rfl
        · exact absurd h.symm (havoid U' hU' e₂ h₂).2.1
        · exact absurd h (havoid U' hU' e₁ h₁).2.1
        · exact hU'm.2 e₁ h₁ e₂ h₂ h
    -- 4. the two parts of the sum
    calc _ ≤ ∑ U ∈ M.filter (fun U => (r, c) ∉ U), cutTermD A RS RT CS CT U +
          ∑ U ∈ M.filter (fun U => (r, c) ∈ U), cutTermD A RS RT CS CT U := add_le_add h₁ h₂
      _ = ∑ U ∈ M, cutTermD A RS RT CS CT U := by rw [add_comm, sum_filter_add_sum_filter_not]

/-- **Identity (I6) for `|det|`, the cut inequality.** Split the rows into `RS ∪ RT` and the
columns into `CS ∪ CT` (disjoint unions); the cut pairs join `RS` to `CT` and `RT` to `CS`. Then
`|det H| ≤ Σ_U w(U) · |det (H[S] - V(U))| · |det (H[T] - V(U))|` over the matchings `U` of cut
pairs, `w(U) = ∏_{e ∈ U} A e` (the summands of `permSub_cut`). -/
theorem detAbsSub_cut (A : ι → κ → ℕ) {RS RT : Finset ι} {CS CT : Finset κ}
    (hR : Disjoint RS RT) (hC : Disjoint CS CT) :
    detAbsSub A (RS ∪ RT) (CS ∪ CT) ≤
      ∑ U ∈ (cutPairs RS RT CS CT).powerset.filter IsMatching,
        (∏ e ∈ U, A e.1 e.2) * (detAbsSub A (RS \ U.image Prod.fst) (CS \ U.image Prod.snd) *
          detAbsSub A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd)) :=
  detAbsSub_cut_aux _ A RS RT CS CT hR hC le_rfl

end DetIdentities

end ABW
