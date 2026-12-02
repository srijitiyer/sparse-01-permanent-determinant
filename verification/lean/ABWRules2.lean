import ABWRules

/-!
# Rule lemmas, second part (Milestone 5)

Every rule of the permanent proof as a lemma "identity + local factor + induction hypothesis on
the children ⟹ `pm(H) ≤ b · Ψ(H)`", in the style of `ABWRules`.

**Exceptional components.** A child's induction hypothesis is `IHBound A' R' C' B`, with `B` the
bound `b'` of the child: the product over its components of `h(Y)` for members `Y ∈ E` and of the
class bound `b(Y)` otherwise. The rule lemmas take `B` as a parameter; where a numeric hypothesis
is discharged from the Milestone-4 rows, the lemma states what it assumes about `B`:
* `B ≤ 1` or `B ≤ c*`-type bounds (`B ≤ cb (affected degrees)`): the child has **no exceptional
  component** (all component bounds `≤ 1`, and `c*` when an affected vertex drops to degree `≤ 2`);
* `B ≤ hE^m`: at most `m` components, each possibly exceptional.
The closure argument (Milestone 6) supplies these facts or replaces them by direct checks.
-/

open Finset

namespace ABW

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-! ### Combinators -/

/-- **General rule combinator.** An identity `pm(H) = Σ_c w_c pm(C_c)` (children with their own
weight matrices, e.g. after deleting an edge), the induction hypothesis for every child, and the
local factor inequality `Σ_c w_c B_c Ψ(C_c) ≤ b Ψ(H)` give `pm(H) ≤ b Ψ(H)`. -/
theorem IHBound.of_sum {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {γ : Type*} (s : Finset γ)
    (Ac : γ → ι → κ → ℕ) (Rc : γ → Finset ι) (Cc : γ → Finset κ) (w B : γ → ℝ) {b : ℝ}
    (hid : ((permSub A R C : ℕ) : ℝ) = ∑ c ∈ s, w c * permSub (Ac c) (Rc c) (Cc c))
    (hw : ∀ c ∈ s, 0 ≤ w c) (hIH : ∀ c ∈ s, IHBound (Ac c) (Rc c) (Cc c) (B c))
    (hfac : ∑ c ∈ s, w c * B c * Psi (Ac c) (Rc c) (Cc c) ≤ b * Psi A R C) :
    IHBound A R C b := by
  unfold IHBound at hIH ⊢
  rw [hid]
  calc ∑ c ∈ s, w c * ((permSub (Ac c) (Rc c) (Cc c) : ℕ) : ℝ)
      ≤ ∑ c ∈ s, w c * (B c * Psi (Ac c) (Rc c) (Cc c)) :=
        sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hIH c hc) (hw c hc)
    _ = ∑ c ∈ s, w c * B c * Psi (Ac c) (Rc c) (Cc c) := by
        refine sum_congr rfl fun c _ => by ring
    _ ≤ b * Psi A R C := hfac

/-- A rule with one child. -/
theorem IHBound.of_one {A A₁ : ι → κ → ℕ} {R R₁ : Finset ι} {C C₁ : Finset κ} {w B b : ℝ}
    (hid : ((permSub A R C : ℕ) : ℝ) = w * permSub A₁ R₁ C₁) (hw : 0 ≤ w)
    (hIH : IHBound A₁ R₁ C₁ B) (hfac : w * B * Psi A₁ R₁ C₁ ≤ b * Psi A R C) :
    IHBound A R C b := by
  unfold IHBound at hIH ⊢
  rw [hid]
  calc w * ((permSub A₁ R₁ C₁ : ℕ) : ℝ) ≤ w * (B * Psi A₁ R₁ C₁) :=
        mul_le_mul_of_nonneg_left hIH hw
    _ = w * B * Psi A₁ R₁ C₁ := by ring
    _ ≤ b * Psi A R C := hfac

/-- A rule with two children. -/
theorem IHBound.of_two {A A₁ A₂ : ι → κ → ℕ} {R R₁ R₂ : Finset ι} {C C₁ C₂ : Finset κ}
    {w₁ w₂ B₁ B₂ b : ℝ}
    (hid : ((permSub A R C : ℕ) : ℝ) = w₁ * permSub A₁ R₁ C₁ + w₂ * permSub A₂ R₂ C₂)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (h₁ : IHBound A₁ R₁ C₁ B₁) (h₂ : IHBound A₂ R₂ C₂ B₂)
    (hfac : w₁ * B₁ * Psi A₁ R₁ C₁ + w₂ * B₂ * Psi A₂ R₂ C₂ ≤ b * Psi A R C) :
    IHBound A R C b := by
  unfold IHBound at h₁ h₂ ⊢
  rw [hid]
  calc w₁ * ((permSub A₁ R₁ C₁ : ℕ) : ℝ) + w₂ * ((permSub A₂ R₂ C₂ : ℕ) : ℝ)
      ≤ w₁ * (B₁ * Psi A₁ R₁ C₁) + w₂ * (B₂ * Psi A₂ R₂ C₂) :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ hw₁) (mul_le_mul_of_nonneg_left h₂ hw₂)
    _ = w₁ * B₁ * Psi A₁ R₁ C₁ + w₂ * B₂ * Psi A₂ R₂ C₂ := by ring
    _ ≤ b * Psi A R C := hfac

theorem IHBound.mono {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {B B' : ℝ}
    (h : IHBound A R C B) (hB : B ≤ B') : IHBound A R C B' :=
  h.trans (mul_le_mul_of_nonneg_right hB (Psi_pos A R C).le)

/-- **Two-level certificates (T1/T2).** A child bounded in two ways (directly by the induction
hypothesis, and by a second rule applied inside it) is bounded by the minimum. -/
theorem IHBound.min {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} {B₁ B₂ : ℝ}
    (h₁ : IHBound A R C B₁) (h₂ : IHBound A R C B₂) : IHBound A R C (min B₁ B₂) := by
  rcases min_choice B₁ B₂ with h | h <;> rw [h]
  · exact h₁
  · exact h₂

/-! ### P5 (loops), P6 (parallel threads), P7 (threads of any length) -/

/-- **Rule P5 (loops).** For a loop `c 0 - r 0 - c 1 - ⋯ - c m - r m - c 0` at `p = c 0` (all
other vertices of degree 2, edges of weight 1), `pm(H) = 2 pm(H - p - loop)` (I4). With the
induction hypothesis for the child and `2 B Ψ(child) ≤ b Ψ(H)` (Table 2: `loop_row`), `pm(H) ≤
b Ψ(H)`. Exceptional components: carried by `B` (`loop_row` allows `B ≤ hE` when `deg p ≥ 5`). -/
theorem loop_rule (A : ι → κ → ℕ) (r : ℕ → ι) (c : ℕ → κ) (m : ℕ) (hm : 1 ≤ m)
    (R : Finset ι) (C : Finset κ) (hr : ∀ k ≤ m, r k ∈ R) (hc : ∀ k ≤ m, c k ∈ C)
    (hloop : c (m + 1) = c 0) (hri : ∀ k ≤ m, ∀ j ≤ m, r k = r j → k = j)
    (hci : ∀ k ≤ m, ∀ j ≤ m, c k = c j → k = j)
    (hrow : ∀ k ≤ m, ∀ c' ∈ C, A (r k) c' ≠ 0 → c' = c k ∨ c' = c (k + 1))
    (hcol : ∀ k, 1 ≤ k → k ≤ m → ∀ r' ∈ R, A r' (c k) ≠ 0 → r' = r (k - 1) ∨ r' = r k)
    (he1 : ∀ k ≤ m, A (r k) (c k) = 1) (he2 : ∀ k ≤ m, A (r k) (c (k + 1)) = 1) {B b : ℝ}
    (hIH : IHBound A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 0 (m + 1)).image c) B)
    (hfac : 2 * B * Psi A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 0 (m + 1)).image c) ≤
      b * Psi A R C) : IHBound A R C b :=
  IHBound.of_one (by
    rw [permSub_loop A r c m hm R C hr hc hloop hri hci hrow hcol he1 he2]; push_cast; ring)
    (by norm_num) hIH hfac

/-- **Rule P7 (threads), even length `L = 2m`.** `pm(H) = pm(H - P) + pm(H - P - p₀ - q)` (I3). -/
theorem thread_even_rule (A : ι → κ → ℕ) (r : ℕ → ι) (c : ℕ → κ) (m : ℕ)
    (R : Finset ι) (C : Finset κ) (h : EvenThreadIn A R C r c m) {B₁ B₂ b : ℝ}
    (hIH₁ : IHBound A (R \ (Ico 0 m).image r) (C \ (Ico 1 (m + 1)).image c) B₁)
    (hIH₂ : IHBound A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 0 (m + 1)).image c) B₂)
    (hfac : 1 * B₁ * Psi A (R \ (Ico 0 m).image r) (C \ (Ico 1 (m + 1)).image c) +
      1 * B₂ * Psi A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 0 (m + 1)).image c) ≤
        b * Psi A R C) : IHBound A R C b :=
  IHBound.of_two (by rw [h.permSub_eq]; push_cast; ring) (by norm_num) (by norm_num) hIH₁ hIH₂
    hfac

/-- **Rule P7 (threads), odd length `L = 2m + 1`.** `pm(H) = pm(H - P - p₀) + pm(H - P - q)`. -/
theorem thread_odd_rule (A : ι → κ → ℕ) (r : ℕ → ι) (c : ℕ → κ) (m : ℕ)
    (R : Finset ι) (C : Finset κ) (h : OddThreadIn A R C r c m) {B₁ B₂ b : ℝ}
    (hIH₁ : IHBound A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 0 (m + 1)).image c) B₁)
    (hIH₂ : IHBound A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 1 (m + 2)).image c) B₂)
    (hfac : 1 * B₁ * Psi A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 0 (m + 1)).image c) +
      1 * B₂ * Psi A (R \ (Ico 0 (m + 1)).image r) (C \ (Ico 1 (m + 2)).image c) ≤
        b * Psi A R C) : IHBound A R C b :=
  IHBound.of_two (by rw [h.permSub_eq]; push_cast; ring) (by norm_num) (by norm_num) hIH₁ hIH₂
    hfac

/-- **Rule P6 (parallel threads), `k` even threads** between `p₀` and `q`:
`pm(H) = pm(X₀) + k pm(X₁)` (I5), `X₀ = H - I`, `X₁ = X₀ - p₀ - q`. The numeric part is
`p6_noLeaf`, `p6_oneLeaf`, `p6_twoLeaf` (`k ≤ 3`) and `p6_allk` (`k ≥ 4`). -/
theorem parallel_even_rule (A : ι → κ → ℕ) (r : ℕ → ℕ → ι) (c : ℕ → ℕ → κ) (m : ℕ → ℕ)
    (p₀ : κ) (q : ι) (R : Finset ι) (C : Finset κ) (k : ℕ)
    (hT : ∀ i < k, EvenThreadIn A R C (r i) (c i) (m i)) (hp : ∀ i < k, c i 0 = p₀)
    (hq : ∀ i < k, r i (m i) = q)
    (hdr : ∀ i < k, ∀ j < k, i ≠ j → ∀ a < m i, ∀ b < m j, r i a ≠ r j b)
    (hdc : ∀ i < k, ∀ j < k, i ≠ j → ∀ a, 1 ≤ a → a ≤ m i → ∀ b, 1 ≤ b → b ≤ m j → c i a ≠ c j b)
    {B₀ B₁ b : ℝ}
    (hIH₀ : IHBound A (R \ threadRows r m k) (C \ threadCols c m k) B₀)
    (hIH₁ : IHBound A ((R \ threadRows r m k).erase q) ((C \ threadCols c m k).erase p₀) B₁)
    (hfac : 1 * B₀ * Psi A (R \ threadRows r m k) (C \ threadCols c m k) +
      (k : ℝ) * B₁ * Psi A ((R \ threadRows r m k).erase q) ((C \ threadCols c m k).erase p₀) ≤
        b * Psi A R C) : IHBound A R C b :=
  IHBound.of_two (by
      rw [permSub_parallel_even A r c m p₀ q R C k hT hp hq hdr hdc]; push_cast; ring)
    (by norm_num) (Nat.cast_nonneg k) hIH₀ hIH₁ hfac

/-- **Rule P6, two odd threads**: `pm(H) = 2 pm(H - I - p₀ - q)`. -/
theorem parallel_odd_rule (A : ι → κ → ℕ) (r r' : ℕ → ι) (c c' : ℕ → κ) (m m' : ℕ)
    (R : Finset ι) (C : Finset κ) (h : OddThreadIn A R C r c m) (h' : OddThreadIn A R C r' c' m')
    (hp : c' 0 = c 0) (hq : c' (m' + 1) = c (m + 1))
    (hdr : ∀ a ≤ m, ∀ b ≤ m', r a ≠ r' b)
    (hdc : ∀ a, 1 ≤ a → a ≤ m → ∀ b, 1 ≤ b → b ≤ m' → c a ≠ c' b) {B b : ℝ}
    (hIH : IHBound A ((R \ (Ico 0 (m + 1)).image r) \ (Ico 0 (m' + 1)).image r')
      ((C \ (Ico 0 (m + 2)).image c) \ (Ico 0 (m' + 2)).image c') B)
    (hfac : 2 * B * Psi A ((R \ (Ico 0 (m + 1)).image r) \ (Ico 0 (m' + 1)).image r')
      ((C \ (Ico 0 (m + 2)).image c) \ (Ico 0 (m' + 2)).image c') ≤ b * Psi A R C) :
    IHBound A R C b :=
  IHBound.of_one (by
      rw [permSub_parallel_odd A r r' c c' m m' R C h h' hp hq hdr hdc]; push_cast; ring)
    (by norm_num) hIH hfac

/-! ### P4* (cuts with an exceptional side) -/

/-- **Rule P4\* (cut with an exact side).** The rows and columns split into the side
`Z = (RS, CS)`, whose permanents `pm(Z - V(U))` are computed exactly, and the outside
`T = (RT, CT)`, abstract. By (I6), `pm(H) = Σ_U w(U) pm(Z - V(U)) pm(T - V(U))` over the
matchings `U` of cut pairs. If every outside piece satisfies the induction hypothesis with bound
`B U` (exceptional components of the outside pieces are carried by `B U`; P4\* in the paper allows
at most `⌊boundary/2⌋` of them, each `≤ hE`) and the weighted sum is at most `b Ψ(H)`, then
`pm(H) ≤ b Ψ(H)`. -/
theorem cut_rule (A : ι → κ → ℕ) {RS RT : Finset ι} {CS CT : Finset κ} (hR : Disjoint RS RT)
    (hC : Disjoint CS CT) (B : Finset (ι × κ) → ℝ) {b : ℝ}
    (hIH : ∀ U ∈ (cutPairs RS RT CS CT).powerset.filter IsMatching,
      IHBound A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) (B U))
    (hfac : ∑ U ∈ (cutPairs RS RT CS CT).powerset.filter IsMatching,
        ((∏ e ∈ U, A e.1 e.2 : ℕ) * (permSub A (RS \ U.image Prod.fst) (CS \ U.image Prod.snd) : ℕ)
          : ℝ) * B U * Psi A (RT \ U.image Prod.fst) (CT \ U.image Prod.snd) ≤
        b * Psi A (RS ∪ RT) (CS ∪ CT)) :
    IHBound A (RS ∪ RT) (CS ∪ CT) b := by
  refine IHBound.of_sum ((cutPairs RS RT CS CT).powerset.filter IsMatching) (fun _ => A)
    (fun U => RT \ U.image Prod.fst) (fun U => CT \ U.image Prod.snd)
    (fun U => (((∏ e ∈ U, A e.1 e.2 : ℕ) *
      (permSub A (RS \ U.image Prod.fst) (CS \ U.image Prod.snd) : ℕ) : ℕ) : ℝ)) B ?_
    (fun U _ => Nat.cast_nonneg _) hIH ?_
  · rw [permSub_cut A hR hC]
    push_cast
    refine sum_congr rfl fun U _ => by ring
  · simpa using hfac

end ABW
