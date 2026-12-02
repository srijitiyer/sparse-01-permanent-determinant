# Lean formalization of the ABW permanent theorem: summary

**Status (30 Nov 2026).** Theorem A is proved in Lean 4 (toolchain `v4.19.0`, Mathlib `v4.19.0`).
The proof has no hypotheses and no `sorry`.

- 49 modules, about 29,900 lines, in this folder.
- The final theorem is `ABW.theoremA` in `ABWStepT1.lean`.
- The informal proof is in the paper, and the Python certificates are in `../perm/`.

## 1. The statement

```lean
/-- Theorem A, with no hypotheses. -/
theorem ABW.theoremA : ABW.TheoremA
```

It unfolds to the following definitions, all in `ABWDefs.lean`. The only external notion is Mathlib's permanent.

```lean
-- Mathlib: Matrix.permanent M = ∑ σ : Perm n, ∏ i, M (σ i) i

def TheoremA : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ), IsZeroOne A → IsC4Free A →
    ABWBound n (numOnes A) A.permanent

/-- `A` is a 0-1 matrix. -/
def IsZeroOne (A : Matrix (Fin n) (Fin n) ℕ) : Prop := ∀ i j, A i j ≤ 1

/-- No 2×2 all-nonzero submatrix: the bipartite graph of `A` has no 4-cycle. -/
def IsC4Free (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ →
    A i₁ j₁ = 0 ∨ A i₁ j₂ = 0 ∨ A i₂ j₁ = 0 ∨ A i₂ j₂ = 0

/-- The number of ones `e`. -/
def numOnes (A : Matrix (Fin n) (Fin n) ℕ) : ℕ := ∑ i, ∑ j, A i j

/-- `p ≤ 2^(n - e/3) · 24^((e - 2n)/7)`, raised to the 21st power (truncated subtraction:
exactly one of `2n - e`, `e - 2n` is nonzero). -/
def ABWBound (n e p : ℕ) : Prop :=
  p ^ 21 * 2 ^ (7 * e) * 24 ^ (3 * (2 * n - e)) ≤ 2 ^ (21 * n) * 24 ^ (3 * (e - 2 * n))
```

**In plain language.** Let `A` be an `n × n` matrix of zeros and ones. Suppose no two rows have ones in two common columns, so the bipartite graph of `A` has no 4-cycle. If `A` has `e` ones, then

> perm A ≤ 2^(n − e/3) · 24^((e − 2n)/7).

`ABWBound` is this inequality raised to the 21st power, with the denominators cleared, so that it is a statement about natural numbers. `abwBound_iff_real` (in `ABWDefs`) proves that the two forms are equivalent.

Two restatements are proved alongside it in `ABWStepT1.lean`:

```lean
theorem ABW.theoremA_real (n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ) (h01 : IsZeroOne A)
    (hC4 : IsC4Free A) :
    (A.permanent : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) - numOnes A / 3) * (24 : ℝ) ^ (((numOnes A : ℝ) - 2 * n) / 7)

-- Araújo–Balogh–Wang, Conjecture 2: e ≤ 3n ⇒ (perm A)^7 ≤ 24^n
theorem ABW.abwConjecture2 : ABW.ABWConjecture2
```

## 2. Building

All commands run from this folder (`lean/`).

```sh
# from this folder, with Lean v4.19.0 and Mathlib v4.19.0 (see lakefile.toml, lean-toolchain)
lake build ABWPermanent      # the whole library (49 modules)
lake build ABWStepT1         # Theorem A and everything it imports
```

**Library target.**
- The `[[lean_lib]] ABWPermanent` entry is in `lakefile.toml` (`srcDir = "."`). It lists every module in `roots`.
- The same file has the determinant library `ABWDeterminant` (`srcDir = "det"`); see `det/SUMMARY.md`.
- Neither library is a default target, so a bare `lake build` builds neither.

**Mathlib.**
- Mathlib `v4.19.0` is pinned in `lakefile.toml`.
- `lake exe cache get` fetches its prebuilt oleans; the alternative is to build Mathlib.

**Build time.**
- From scratch, the library takes about 10–12 minutes. Most of that is the `native_decide` checks: `ABWClosure8` about 110 s, `ABWClosure5` 95 s, `ABWClosure3` about 60 s, `ABWClosure7` 58 s and `ABWClosure13` 56 s.
- With everything built, `lake build ABWPermanent` finishes in seconds.
- The two newest modules take about 10 s (`ABWClosure19`) and 13 s (`ABWStepT1`).

**Checking the axioms.**

```sh
printf 'import ABWStepT1\n#print axioms ABW.theoremA\n' > /tmp/Axioms.lean
lake env lean /tmp/Axioms.lean
# 'ABW.theoremA' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
```

## 3. Axioms and trusted components

`#print axioms ABW.theoremA` reports `propext`, `Classical.choice`, `Quot.sound` and `Lean.ofReduceBool`. The same list holds for `theoremA_real` and `abwConjecture2`.

- **`propext`, `Classical.choice`, `Quot.sound`.** These are Lean's standard axioms, the classical logic Mathlib uses.
- **`Lean.ofReduceBool`.** This comes only from `native_decide`. It means trusting Lean's compiler, beyond the kernel, to evaluate certain closed Boolean checks correctly.
- **No other escape hatches.** The library contains no `sorry`, no `axiom` declarations, and no `implemented_by`, `extern` or `unsafe` code.

**Which `native_decide` checks Theorem A uses.** I walked the dependency graph of `ABW.theoremA` (20,439 declarations) and listed every declaration whose proof term uses `Lean.ofReduceBool`. There are exactly 207, in nine closure files. Each is a finite computation over the 15 members of the exceptional set `E`, in both orientations. The Python scripts in `../perm/` reproduce the frame counts.

| file | checks | what is checked |
|---|---|---|
| `ABWClosure` | `leafClosed_*` (30) | Leaf frames (rule P1): a member plus a leaf on any set of rows. Each frame is tested for C₄-freeness and for the exceptional test `h > c*` in integer form (permanent by `permRec`). Every exceptional frame has an explicit isomorphism certificate to a member. |
| `ABWClosure2` | `thread1Closed_*` (30) | One-row-one-column frames: threads of length 1, and length 2 when the child is a member. |
| `ABWClosure5` | `cutCheck_*` (13) | The P4\* cut gadget for each admitted member, with exact rational brackets for `μ` and `θ₀`. Bounds: `C₆` 0.97416, `θ(3,3,3)` 0.96055, others 0.90881. |
| `ABWClosure6` | `pathClosed_*` (30) | Path frames with four new vertices: thread children for `L = 2, 3`, and `L = 4` with adjacent ends. |
| `ABWClosure8` | `t12Closed_*` (30) | The T1/T2 grandchild frames `t12Frame`: 9,593 frames, 15 exceptional, all isomorphic to members. It also supplies the T1 frames used in `ABWStepT1`. |
| `ABWClosure9` | `e2Data_*` (30) | Deficit against `maxApart` for every member. No member is a component in the 𝒞₂ rules (E2). |
| `ABWClosure10` | `splitData_*` (30) | Every member has at most two pairwise-apart vertices per class (Fact K). With two in each class, `h ≤ 1`. |
| `ABWClosure13` | `pjAll_*` (13) | Joins of two members by 2–3 edges: P4\* when the other side is also a member. |
| `ABWClosure18` | `bjAll` (1) | Bridge joins of two members (rule P3). |

**Kernel-checked finite facts.** The member data in `ABWExceptional` (permanents, deficiencies, the exceptional test and `h ≤ hE`) and the new row-degree data in `ABWClosure19` use kernel `decide`, not `native_decide`.

**Built but not used by Theorem A.** Three closure files are in the library but outside Theorem A's dependencies:
- `ABWClosure3` (13 checks): an earlier P4\* pattern model.
- `ABWClosure7` (90 checks): P6 gadget frames. P6 was discharged without frames.
- `ABWClosure11` (30 checks): far-end splits, superseded by the connectivity of odd-thread children.

## 4. Proof architecture

**Theorem B and the induction** (`ABWTheoremB`). Theorem B says that every finite C₄-free bipartite graph satisfies `pm(H) ≤ b′(H)·Ψ(H)`. Here:
- `Ψ` is the potential `μ^|V| ∏ ψ(deg v)`;
- `b′` is the product over the components of `h(Y)` for members of `E`, and of the class bound (`c*` or `1`) otherwise.

Strong induction on `|V| + |E|` reduces Theorem B to connected non-members, and `theoremA_of_theoremB` gives Theorem A.

**The step for connected non-members** applies the rules in order, each closing either by a local numeric certificate (`ABWArith`, `ABWRules*`) or by a closure check:
- leaves and cycles (P1, P2);
- loops (P5);
- bridges (P3);
- P4\*;
- the cut-vertex rule C1;
- threads (P7) with the two-level certificates T1 and T2;
- parallel threads (P6);
- the 𝒞₂ rules (Q0–Q5).

**The chain of reductions.** Each `theoremA_of_*` reduced Theorem A to the remaining residual cases:

> `theoremA_of_steps` → … → `theoremA_of_res5` (`C1T1Res`, `C1P6Res`) → `theoremA_of_res6` (`C1T1Res` only) → **`theoremA`**.

**The last residual, T1** (`ABWStepT1`). The setting is a thread `p − x − q` whose ends have degree 3, with outer neighbours `u₀, u₁` of `p` and `w₀, w₁` of `q`, at least three of them of degree ≥ 4. Neither P6 nor any new enumeration was needed.

- **Frames.** A grandchild `H − x − p − q − w` that is itself a member part is the existing frame `t12_closure_real`.
- **One component above 1.** Suppose `w₀, w₁` have degree ≥ 4. Then every component of a grandchild has `b ≤ 1.0591`, and `b > 1` only if the component contains a `u` of degree ≤ 3:
  - either a `K₂` at a degree-2 `u`;
  - or the component of `w'`, a member containing `u`.

  This uses `memberPart_two_ends` and three row-degree facts about the members (`ABWClosure19`).
- **The two grandchildren.** At most one of the two grandchildren of that child exceeds 1, so `b′(G_{w₀}) + b′(G_{w₁}) ≤ 2.0591`:
  - two `K₂`'s close a C₄ through `q`;
  - a `K₂` together with a big main component contradicts `deg u = 2`;
  - two big main components make the other grandchild connected, hence a member part.
- **The rule `t1_rule_sum`.** It uses this sum for each child whose two inner neighbours have degree ≥ 4, and the class bound `c*` for the other child.
  - All neighbours high: 2.0591 · 6θ³θ₀⁷/μ⁶ = 0.98822 ≤ 1.
  - One low neighbour: 2.0591 θ₀⁶/μ⁴ + θ₀²c*/μ² = 0.99425 c*.

## 5. Module map

Each module imports the one before it in the chain below, as listed in `roots`. The line counts are current.

| module | lines | content |
|---|---:|---|
| `ABWDefs` | 424 | Definitions and statement: 0-1, C₄-free, `ABWBound`, `TheoremA`, the constants `μ, θ, θ₀, c*`, `Ψ`, `h`, the exceptional test. |
| `ABWIdentities` | 283 | Permanent identities: row expansion `permRec = permanent`. |
| `ABWExceptional` | 449 | The 15 members `E01`–`E15` as explicit matrices, with their facts by kernel `decide`. |
| `ABWArith` | 2371 | Local factor certificates: `ψ`, `r`, `cb`, and every numeric row of the rule tables. |
| `ABWMatchings` | 1144 | Perfect matchings on finite vertex sets (`permSub`), and thread, loop and parallel-thread identities. |
| `ABWRules`, `ABWRules2` | 624, 188 | Rule lemmas: vertex and edge rules, `IHBound`, `Psi` bookkeeping. |
| `ABWRulesNum` | 1194 | Rule lemmas with the local factors computed. |
| `ABWRulesQ` | 432 | 𝒞₂ rules: vertex expansion and edge averaging. |
| `ABWRulesC` | 529 | Bridges (P3/Q1) and cubic graphs (Q0). |
| `ABWRulesP6` | 973 | Rule P6 (parallel even threads). |
| `ABWRulesT12` | 659 | The two-level certificates T1 and T2. |
| `ABWRulesCut` | 1097 | The P4\* rule in graph terms. |
| `ABWClosure` | 368 | Closure design; leaf frames (`native_decide`). |
| `ABWClosure2` | 448 | One-row-one-column frames (`native_decide`); `b′` from components. |
| `ABWClosure3` | 625 | P4\* pattern gadget (`native_decide`; not used by Theorem A). |
| `ABWClosure4` | 725 | P4\* rule for real graphs: the frame form. |
| `ABWClosure5` | 163 | P4\* checks per member (`native_decide`). |
| `ABWClosure6` | 374 | Path frames with four new vertices (`native_decide`). |
| `ABWClosure7` | 673 | P6 gadget frames (`native_decide`; not used by Theorem A). |
| `ABWClosure8` | 394 | T1/T2 grandchild frames (`native_decide`). |
| `ABWClosure9` | 485 | (E2) and the 𝒞₂ frames (`native_decide`). |
| `ABWClosure10` | 312 | Attachment capacity and split children (`native_decide`). |
| `ABWClosure11` | 750 | Far-end splits (`native_decide`; not used by Theorem A). |
| `ABWClosure12` | 1098 | Joins of two members: the frame and its permanent. |
| `ABWClosure13` | 242 | Pair-join checks (`native_decide`). |
| `ABWClosure14` | 374 | The `M₈` gap. |
| `ABWClosure15` | 646 | T1/T2 grandchildren with an exceptional component: `t1_rule_exc`, `t2_rule_exc`. |
| `ABWClosure16` | 256 | P4\* when the other side is a member (no `native_decide`). |
| `ABWTheoremB` | 699 | Theorem B, components, `b′`, the strong induction, Theorem A from Theorem B. |
| `ABWCoverage` | 804 | Coverage of class 𝒞₁ (maximal threads). |
| `ABWStepC1` | 727 | The 𝒞₁ step: leaves (P1) and cycles (P2). |
| `ABWClosure17` | 831 | Margins for long threads, `M₈` with adjacent ends, real-graph frames (`t12_closure_real`). |
| `ABWStepLoop` | 231 | Loops (P5). |
| `ABWClosure18` | 302 | Bridge joins of two members (`native_decide`). |
| `ABWStepBridge` | 531 | Bridges (P3). |
| `ABWStepCut` | 585 | P4\* in the induction. |
| `ABWStepC2` | 490 | The 𝒞₂ step: bridges (Q1). |
| `ABWStepP6` | 117 | P6 gadget closure for a real graph. |
| `ABWStepReg` | 350 | Regular 𝒞₂ cases: Q0 cubic, 4-regular depth 3. |
| `ABWStepP7` | 822 | P7 one-level rows; clean T1 and T2. |
| `ABWStepCV` | 435 | The cut-vertex rule C1. |
| `ABWStepOdd` | 419 | Odd threads in 2-connected graphs; the definition of `C1T1Res`. |
| `ABWStepEven` | 847 | Even threads in 2-connected graphs; `memberPart_trichotomy`. |
| `ABWStepRes` | 249 | The even residual. |
| `ABWStepT2` | 619 | T2 with member components (`c1T2Res`); `memberPart_two_ends`. |
| `ABWStepP6Res` | 1237 | The P6 residual (`c1P6Res`); `theoremA_of_res6`. |
| `ABWClosure19` | 202 | Row-degree data of the members (kernel `decide`) and `memberPart_deg_bounds`. |
| `ABWStepT1` | 1098 | The T1 residual (`c1T1Res`), `t1_rule_sum`, and **`theoremA`**, `theoremA_real`, `abwConjecture2`. |

