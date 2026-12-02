import ABWDetTheoremB

/-!
# The permanent's Theorem B, and the determinant step for `C₄`-free graphs

The permanent library proves Theorem A (`ABW.theoremA`) through a chain of reductions
`theoremA_of_steps` → … → `theoremA_of_res6`, each of the form "Theorem A from the remaining
residual steps", ending in `theoremA_of_theoremB (theoremB_of_steps …)`. It does not export
Theorem B itself. This file re-wraps the same chain one level lower, ending in Theorem B
(`theoremB : TheoremB`), **without modifying the permanent library**: every wrapper is the
permanent's `theoremA_of_*` with `theoremA_of_*` replaced by `theoremB_of_*`, and the residual steps
(`c1T1Res`, `c1P6Res`, `c2RegStep`, …) are imported as they are.

**Use for the determinant.** `|det H| ≤ pm(H)`, so Theorem B bounds `|det H|` by `b′(H) Ψ(H)` for
every `C₄`-free graph. `connStepD_of_c4`: the determinant step `ConnStepD` holds as soon as it holds
for the connected graphs **with a 4-cycle**. For a connected `C₄`-free graph `H` that is not a
member part of `E_det`:
* if `H` is not a member part of the permanent's `E`, then `|det H| ≤ pm(H) ≤ b(H) Ψ(H)`;
* if it is, it is a former member (`C₈ = E04` or `E10`: `IsMemberPart.memberPartD_or_former`),
  bounded by its class bound outright (`IsFormerMemberPart.detAbsSub_le`).

So the determinant rules (Milestones 5–8) are needed only for graphs with a 4-cycle.
-/

open Finset

namespace ABW

/-! ### Theorem B: the permanent's chain, one level lower -/

theorem theoremB_of_rest
    (hT : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1RestStep ι κ)
    (h2 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C2Step ι κ) : TheoremB :=
  theoremB_of_steps (fun ι κ _ _ => c1ThreadStep_of_rest (hT ι κ)) h2

theorem theoremB_of_noBridge
    (hT : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1NoBridgeStep ι κ)
    (h2 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C2Step ι κ) : TheoremB :=
  theoremB_of_rest (fun ι κ _ _ => c1RestStep_of_noBridge (hT ι κ)) h2

theorem theoremB_of_noCut
    (hT : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1NoCutStep ι κ)
    (h2 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C2Step ι κ) : TheoremB :=
  theoremB_of_noBridge (fun ι κ _ _ => c1NoBridgeStep_of_noCut (hT ι κ)) h2

theorem theoremB_of_noCut_noBridge
    (hT : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1NoCutStep ι κ)
    (h2 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C2NoBridgeStep ι κ) : TheoremB :=
  theoremB_of_noCut hT (fun ι κ _ _ => c2Step_of_noBridge (h2 ι κ))

theorem theoremB_of_noCut_reg
    (hT : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1NoCutStep ι κ)
    (h2 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C2RegStep ι κ) : TheoremB :=
  theoremB_of_noCut_noBridge hT (fun ι κ _ _ => c2NoBridgeStep_of_reg (h2 ι κ))

theorem theoremB_of_noCut'
    (hT : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1NoCutStep ι κ) : TheoremB :=
  theoremB_of_noCut_reg hT (fun _ _ _ _ => c2RegStep)

theorem theoremB_of_res
    (hO : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1OddRes ι κ)
    (hE : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1EvenRes ι κ) : TheoremB :=
  theoremB_of_noCut' fun ι κ _ _ =>
    c1NoCutStep_of_one (c1NoCutOne_of_res (hO ι κ) (hE ι κ)) (c1NoCutOne_of_res (hO κ ι) (hE κ ι))

theorem theoremB_of_res2
    (hO : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1OddRes ι κ)
    (hE : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1EvenRes2 ι κ) : TheoremB :=
  theoremB_of_res hO fun ι κ _ _ => c1EvenRes_of_res2 (hE ι κ)

theorem theoremB_of_res2'
    (hO : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1OddRes2 ι κ)
    (hE : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1EvenRes2 ι κ) : TheoremB :=
  theoremB_of_res2 (fun ι κ _ _ => c1OddRes_of_res2 (hO ι κ)) hE

theorem theoremB_of_res3
    (hO : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1OddRes3 ι κ)
    (hE : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1EvenRes3 ι κ) : TheoremB :=
  theoremB_of_res2' (fun ι κ _ _ => c1OddRes2_of_res3 (hO ι κ))
    (fun ι κ _ _ => c1EvenRes2_of_res3 (hE ι κ))

theorem theoremB_of_res4
    (hT1 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1T1Res ι κ)
    (hT2 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1T2Res ι κ)
    (hP6 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1P6Res ι κ) : TheoremB :=
  theoremB_of_res3 (fun ι κ _ _ => c1OddRes3_of_t1 (hT1 ι κ))
    (fun ι κ _ _ => c1EvenRes3_of_res (hT2 ι κ) (hP6 ι κ))

theorem theoremB_of_res5
    (hT1 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1T1Res ι κ)
    (hP6 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1P6Res ι κ) : TheoremB :=
  theoremB_of_res4 hT1 (fun _ _ _ _ => c1T2Res) hP6

theorem theoremB_of_res6
    (hT1 : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ], C1T1Res ι κ) : TheoremB :=
  theoremB_of_res5 hT1 (fun _ _ _ _ => c1P6Res)

/-- **Theorem B for the permanent** (paper, Theorem 2), with no hypotheses: every finite `C₄`-free
bipartite graph `H` (rows and columns in `Type`) satisfies `pm(H) ≤ b′(H) Ψ(H)`. The same proof as
`ABW.theoremA`, stopped one step earlier. -/
theorem theoremB : TheoremB :=
  theoremB_of_res6 (fun _ _ _ _ => c1T1Res)

/-- Theorem A again, through `theoremB` (a consistency check of the wrappers). -/
theorem theoremA_of_theoremB' : TheoremA := theoremA_of_theoremB theoremB

/-! ### The determinant step for `C₄`-free graphs -/

section C4Free

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

/-- **`|det| ≤ b′ Ψ` for every `C₄`-free graph**, from the permanent's Theorem B and
`|det| ≤ pm` (with the permanent's `b′`, built on `E`). -/
theorem IHBoundD_bPrime_of_c4free {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}
    (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C) : IHBoundD A R C (bPrime A R C) :=
  (theoremB ι κ A R C h01 hC4).toD

/-- **The determinant step for a connected `C₄`-free graph** that is not a member part of `E_det`:
`|det H| ≤ b(H) Ψ(H)`, with no induction hypothesis. -/
theorem IHBoundD_classBound_of_c4free {A : ι → κ → ℕ} {R : Finset ι} {C : Finset κ}
    (h01 : ZeroOneOn A R C) (hC4 : C4FreeOn A R C) (hconn : IsConn A R C)
    (hnm : ¬ IsMemberPartD A R C) : IHBoundD A R C (classBound A R C) := by
  have hB := theoremB ι κ A R C h01 hC4
  rw [bPrime_of_isConn hconn] at hB
  by_cases hm : IsMemberPart A R C
  · rcases hm.memberPartD_or_former with h | h
    · exact absurd h hnm
    · exact h.detAbsSub_le h01
  · rw [bComp_of_not_member hm] at hB
    exact hB.toD

/-- **The determinant step reduces to graphs with a 4-cycle**: `ConnStepD` holds if the step holds
for every connected non-member graph that is not `C₄`-free. -/
theorem connStepD_of_c4
    (h : ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → ¬ C4FreeOn A R C →
      IsConn A R C → ¬ IsMemberPartD A R C → IHBelowD ι κ (gsize A R C) →
        IHBoundD A R C (classBound A R C)) : ConnStepD ι κ := by
  intro A R C h01 hconn hnm IH
  by_cases hC4 : C4FreeOn A R C
  · exact IHBoundD_classBound_of_c4free h01 hC4 hconn hnm
  · exact h A R C h01 hC4 hconn hnm IH

/-- **The determinant step with both reductions**: graphs with a 4-cycle, connected, neither member
parts of `E_det` nor former members (`C₈`, `E10`). -/
theorem connStepD_of_c4_not_former
    (h : ∀ (A : ι → κ → ℕ) (R : Finset ι) (C : Finset κ), ZeroOneOn A R C → ¬ C4FreeOn A R C →
      IsConn A R C → ¬ IsMemberPartD A R C → ¬ IsFormerMemberPart A R C →
        IHBelowD ι κ (gsize A R C) → IHBoundD A R C (classBound A R C)) : ConnStepD ι κ :=
  connStepD_of_c4 fun A R C h01 hC4 hconn hnm IH => by
    by_cases hf : IsFormerMemberPart A R C
    · exact hf.detAbsSub_le h01
    · exact h A R C h01 hC4 hconn hnm hf IH

end C4Free

/-- **The determinant theorem from the step for graphs with a 4-cycle.** -/
theorem theoremDet_of_c4Step
    (h : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ] (A : ι → κ → ℕ) (R : Finset ι)
      (C : Finset κ), ZeroOneOn A R C → ¬ C4FreeOn A R C → IsConn A R C →
        ¬ IsMemberPartD A R C → ¬ IsFormerMemberPart A R C → IHBelowD ι κ (gsize A R C) →
          IHBoundD A R C (classBound A R C)) : TheoremDet :=
  theoremDet_of_connStepD fun ι κ _ _ => connStepD_of_c4_not_former (h ι κ)

/-- **The Bruhn–Rautenbach conjecture from the step for graphs with a 4-cycle.** -/
theorem brConjecture_of_c4Step
    (h : ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ] (A : ι → κ → ℕ) (R : Finset ι)
      (C : Finset κ), ZeroOneOn A R C → ¬ C4FreeOn A R C → IsConn A R C →
        ¬ IsMemberPartD A R C → ¬ IsFormerMemberPart A R C → IHBelowD ι κ (gsize A R C) →
          IHBoundD A R C (classBound A R C)) : BRConjecture :=
  brConjecture_of_theoremDet (theoremDet_of_c4Step h)

end ABW
