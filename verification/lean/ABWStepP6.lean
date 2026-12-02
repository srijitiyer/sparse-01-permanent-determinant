import ABWStepC2

/-!
# Milestone 7: P6 — the gadget closure for a real graph

The P6 gadget frames of `ABWClosure7` (family (i), `p6_closure_member`) for a real graph:
`t ∈ {2, 3}` parallel threads `p₀ - aᵢ - bᵢ - q` of length 2 between a column `p₀` and a row `q`,
`p₀ ≁ q`, both with neighbours in the child `X₁ = H - p₀ - q - interiors`. If `X₁` is a member part,
then `pm(H) ≤ c* Ψ(H)` or `H` is a member part (`p6_closure_real`).

* `exists_enumAppend`: an enumeration of `S` by `Fin (n + k)` extending one of `S \ f(Fin k)`,
  with `f` on the last `k` indices (the `k`-fold version of `exists_enumLast`).
* The new rows are `ar a` (`a < t`: the interior row of thread `a`; `a = t`: `q`), the new columns
  `bc b` (`b = 0`: `p₀`; `b ≥ 1`: the interior column of thread `b - 1`), in the pattern `p6K t`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ABW

section Enum

/-- **An enumeration with a prescribed tail.** If `f : Fin k → S` is injective, an enumeration of
`S \ f(Fin k)` by `Fin n` extends to an enumeration of `S` by `Fin (n + k)` with `f` on the last
`k` indices. -/
theorem exists_enumAppend {α : Type*} [DecidableEq α] {S : Finset α} {n k : ℕ} (f : Fin k → α)
    (hf : Function.Injective f) (hfS : ∀ j, f j ∈ S) (e : Fin n ≃ ↥(S \ univ.image f)) :
    ∃ e' : Fin (n + k) ≃ S, (∀ i, (e' (Fin.castAdd k i) : α) = e i) ∧
      ∀ j, (e' (Fin.natAdd n j) : α) = f j := by
  have hmem : ∀ i, (e i : α) ∈ S := fun i => (mem_sdiff.mp (e i).2).1
  have hnot : ∀ i j, (e i : α) ≠ f j := fun i j h =>
    (mem_sdiff.mp (e i).2).2 (mem_image.mpr ⟨j, mem_univ _, h.symm⟩)
  let g : Fin (n + k) → S := Fin.addCases (fun i => ⟨e i, hmem i⟩) (fun j => ⟨f j, hfS j⟩)
  have hg : Function.Bijective g := by
    constructor
    · intro x y hxy
      induction x using Fin.addCases with
      | left a =>
        induction y using Fin.addCases with
        | left b =>
          simp only [g, Fin.addCases_left, Subtype.mk.injEq] at hxy
          rw [e.injective (Subtype.ext hxy)]
        | right b =>
          simp only [g, Fin.addCases_left, Fin.addCases_right, Subtype.mk.injEq] at hxy
          exact absurd hxy (hnot a b)
      | right a =>
        induction y using Fin.addCases with
        | left b =>
          simp only [g, Fin.addCases_left, Fin.addCases_right, Subtype.mk.injEq] at hxy
          exact absurd hxy.symm (hnot b a)
        | right b =>
          simp only [g, Fin.addCases_right, Subtype.mk.injEq] at hxy
          rw [hf hxy]
    · rintro ⟨x, hx⟩
      by_cases hxf : x ∈ univ.image f
      · obtain ⟨j, -, rfl⟩ := mem_image.mp hxf
        exact ⟨Fin.natAdd n j, by simp [g]⟩
      · refine ⟨Fin.castAdd k (e.symm ⟨x, mem_sdiff.mpr ⟨hx, hxf⟩⟩), ?_⟩
        simp [g]
  exact ⟨Equiv.ofBijective g hg, fun i => by simp [g], fun j => by simp [g]⟩

end Enum

section Bridge

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- **The P6 gadget closure for a real graph.** `t ∈ {2, 3}`; the new rows `ar a` and columns
`bc b` (injective) carry the pattern `p6K t` (threads `p₀ = bc 0 - ar a - bc (a + 1) - q = ar t`);
the interior vertices have no neighbours in the child `X₁ = H - ar - bc`, and `p₀`, `q` have some.
If `X₁` is a member part, then `pm(H) ≤ c* Ψ(H)` or `H` is a member part. -/
theorem p6_closure_real {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ} (h01 : ZeroOneOn A R C)
    (hC4 : C4FreeOn A R C) {t : ℕ} (ht : t = 2 ∨ t = 3) (ar : Fin (t + 1) → ι)
    (bc : Fin (t + 1) → κ) (har : Function.Injective ar) (hbc : Function.Injective bc)
    (harR : ∀ a, ar a ∈ R) (hbcC : ∀ b, bc b ∈ C)
    (hcorner : ∀ a b, A (ar a) (bc b) = if p6K t a b then 1 else 0)
    (hcol : ∀ i ∈ R \ univ.image ar, ∀ b : Fin (t + 1), (b : ℕ) ≠ 0 → A i (bc b) = 0)
    (hrow : ∀ j ∈ C \ univ.image bc, ∀ a : Fin (t + 1), (a : ℕ) ≠ t → A (ar a) j = 0)
    (hS0 : ∃ i ∈ R \ univ.image ar, A i (bc 0) ≠ 0)
    (hS1 : ∃ j ∈ C \ univ.image bc, A (ar (Fin.last t)) j ≠ 0)
    (hm : IsMemberPart A (R \ univ.image ar) (C \ univ.image bc)) :
    IHBound A R C cStar ∨ IsMemberPart A R C := by
  obtain ⟨n, eR, eC, G, hG, hX⟩ := hm.exists_eq
  obtain ⟨eR', hRc, hRn⟩ := exists_enumAppend ar har harR eR
  obtain ⟨eC', hCc, hCn⟩ := exists_enumAppend bc hbc hbcC eC
  set F : Matrix (Fin (n + (t + 1))) (Fin (n + (t + 1))) ℕ :=
    Matrix.of fun k l => A (eR' k) (eC' l) with hF
  refine closure_real_of h01 eR' eC' ?_
  have hcornerF : ∀ a b, F (Fin.natAdd n a) (Fin.natAdd n b) = if p6K t a b then 1 else 0 := by
    intro a b; simp only [hF, Matrix.of_apply, hRn, hCn]; exact hcorner a b
  have hcolF : ∀ i (b : Fin (t + 1)), (b : ℕ) ≠ 0 →
      F (Fin.castAdd (t + 1) i) (Fin.natAdd n b) = 0 := by
    intro i b hb; simp only [hF, Matrix.of_apply, hRc, hCn]; exact hcol _ (eR i).2 b hb
  have hrowF : ∀ (a : Fin (t + 1)) j, (a : ℕ) ≠ t →
      F (Fin.natAdd n a) (Fin.castAdd (t + 1) j) = 0 := by
    intro a j ha; simp only [hF, Matrix.of_apply, hRn, hCc]; exact hrow _ (eC j).2 a ha
  have hS0F : ∃ i, F (Fin.castAdd (t + 1) i) (Fin.natAdd n 0) ≠ 0 := by
    obtain ⟨i, hi, hA⟩ := hS0
    exact ⟨eR.symm ⟨i, hi⟩, by simp only [hF, Matrix.of_apply, hRc, hCn,
      Equiv.apply_symm_apply]; exact hA⟩
  have hS1F : ∃ j, F (Fin.natAdd n (Fin.last t)) (Fin.castAdd (t + 1) j) ≠ 0 := by
    obtain ⟨j, hj, hA⟩ := hS1
    exact ⟨eC.symm ⟨j, hj⟩, by simp only [hF, Matrix.of_apply, hRn, hCc,
      Equiv.apply_symm_apply]; exact hA⟩
  rcases hX with hX | hX
  · exact p6_closure_member ht G hG F (isZeroOne_of_enum h01 eR' eC')
      (isC4Free_of_enum hC4 eR' eC') hcornerF hcolF hrowF hS0F hS1F (Equiv.refl _)
      (Equiv.refl _) false (fun i j => by simp [hF, hRc, hCc, hX])
  · exact p6_closure_member ht G hG F (isZeroOne_of_enum h01 eR' eC')
      (isC4Free_of_enum hC4 eR' eC') hcornerF hcolF hrowF hS0F hS1F (Equiv.refl _)
      (Equiv.refl _) true (fun i j => by simp [hF, hRc, hCc, hX, Matrix.transpose_apply])

end Bridge

end ABW
