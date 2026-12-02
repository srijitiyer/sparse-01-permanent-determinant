# Lean formalization of the determinant theorem (Bruhn–Rautenbach conjecture): summary

**Status (1 Dec 2026).** The determinant theorem and the Bruhn–Rautenbach conjecture (Araújo–Balogh–Wang, Conjecture 1) are proved in Lean 4 (toolchain `v4.19.0`, Mathlib `v4.19.0`). The proofs have no hypotheses and no `sorry`.

- 40 modules, 16,886 lines, in this folder (`lean/det/`). The library imports the permanent formalization (`lean/`, 49 modules, `ABW.theoremA`) unchanged.
- The final theorems are `ABW.theoremDet`, `ABW.brConjecture` and `ABW.brConjecture_abs` in `ABWDetFinal.lean`.
- The informal proof is in the paper (Section "Determinants"). Python scripts that mirror the Lean closure files and reproduce their counts are in `../../det/lean_support/`.

## 1. The statements

```lean
theorem ABW.theoremDet : ABW.TheoremDet
theorem ABW.brConjecture : ABW.BRConjecture
theorem ABW.brConjecture_abs : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
    IsZeroOneZ A → numOnesZ A ≤ 3 * n → |A.det| ^ 7 ≤ 24 ^ n
```

They unfold to the following definitions, in `ABWDetDefs.lean`. The only external notion is Mathlib's `Matrix.det` over `ℤ`; `numOnes` and `ABWBound` are the permanent library's (`ABWDefs`).

```lean
/-- `A` is an integer 0-1 matrix. -/
def IsZeroOneZ (A : Matrix (Fin n) (Fin n) ℤ) : Prop := ∀ i j, A i j = 0 ∨ A i j = 1

/-- The support of `A` over `ℕ`, and the number of ones `e`. -/
def supportMat (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℕ := A.map Int.natAbs
def numOnesZ (A : Matrix (Fin n) (Fin n) ℤ) : ℕ := numOnes (supportMat A)

def TheoremDet : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), IsZeroOneZ A → ABWBound n (numOnesZ A) A.det.natAbs

def BRConjecture : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), IsZeroOneZ A → numOnesZ A ≤ 3 * n →
    A.det ^ 7 ≤ 24 ^ n

-- ABWDefs (permanent library):
-- numOnes A = ∑ i, ∑ j, A i j
-- ABWBound n e p : p ^ 21 * 2 ^ (7 * e) * 24 ^ (3 * (2 * n - e)) ≤ 2 ^ (21 * n) * 24 ^ (3 * (e - 2 * n))
```

**In plain language.** Let `A` be an `n × n` matrix of zeros and ones with `e` ones. Then

> |det A| ≤ 2^(n − e/3) · 24^((e − 2n)/7),

with no condition on 4-cycles. In particular, if `e ≤ 3n`, then `det A ≤ 24^(n/7)`, and also `|det A| ≤ 24^(n/7)`.

- `ABWBound` is the first inequality raised to the 21st power with the denominators cleared, so that it is a statement about natural numbers (truncated subtraction: exactly one of `2n − e`, `e − 2n` is nonzero).
- `numOnesZ_eq_sum` and `numOnesZ_eq_card` identify `e` with the sum of the entries and with the number of entries equal to 1.
- `theoremDet_iff_real` and `brConjecture_iff_real` (`ABWDetDefs`) prove that the integer forms are equivalent to the real-exponent forms, which `ABWDetFinal` also states:

```lean
theorem ABW.theoremDet_real (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (h01 : IsZeroOneZ A) :
    |(A.det : ℝ)| ≤
      (2 : ℝ) ^ ((n : ℝ) - numOnesZ A / 3) * (24 : ℝ) ^ (((numOnesZ A : ℝ) - 2 * n) / 7)
theorem ABW.brConjecture_real (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (h01 : IsZeroOneZ A)
    (he : numOnesZ A ≤ 3 * n) : (A.det : ℝ) ≤ (24 : ℝ) ^ ((n : ℝ) / 7)
```

- `brConjecture_abs` makes plain that the signed form `BRConjecture` is not vacuous for negative determinants.

## 2. Building

All commands run from the folder `lean/` (one level up), with Lean v4.19.0 and Mathlib v4.19.0 (see `lakefile.toml`, `lean-toolchain`).

```sh
lake build ABWDeterminant     # the whole library (40 modules; builds ABWPermanent first)
lake build ABWDetFinal        # the final theorems and everything they import
```

**Library target.** The `[[lean_lib]] ABWDeterminant` entry in `lean/lakefile.toml` (`srcDir = "det"`) lists every module in `roots`. It is not a default target, so a bare `lake build` does not build it.

**Mathlib.** Mathlib `v4.19.0` is pinned in `lakefile.toml`. `lake exe cache get` fetches its prebuilt oleans; the alternative is to build Mathlib.

**Build time** (on a laptop; `../../det/lean_support/t1/det_check_times.txt`, made by `time_det_modules.sh` there).
- Checking the 40 modules one at a time (`lake env lean <file>`) takes 514.6 s, about 8.6 minutes. The permanent library comes on top (about 10–12 minutes from scratch, per its summary).
- The nine closure files take 415.8 s of that: `ABWDetClosure6` 111.2 s, `ABWDetClosure2` 59.2 s, `ABWDetClosure7` 54.9 s, `ABWDetClosure3` 54.5 s, `ABWDetClosure5` 45.5 s, `ABWDetClosure9` 41.2 s, `ABWDetClosure8` 32.6 s, `ABWDetClosure` 13.5 s, `ABWDetClosure4` 3.2 s.
- Every other module checks in under 8 s. With everything built, `lake build ABWDeterminant` finishes in seconds.

**Checking the axioms.**

```sh
printf 'import ABWDetFinal\n#print axioms ABW.theoremDet\n#print axioms ABW.brConjecture\n#print axioms ABW.brConjecture_abs\n' > /tmp/Axioms.lean
lake env lean /tmp/Axioms.lean
# 'ABW.theoremDet' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
# 'ABW.brConjecture' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
# 'ABW.brConjecture_abs' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
```

## 3. Axioms and trusted components

`#print axioms` reports `propext`, `Classical.choice`, `Quot.sound` and `Lean.ofReduceBool` for `theoremDet`, `brConjecture` and `brConjecture_abs`, and for `theoremDet_real` and `brConjecture_real`.

- **`propext`, `Classical.choice`, `Quot.sound`.** These are Lean's standard axioms, the classical logic Mathlib uses.
- **`Lean.ofReduceBool`.** This comes only from `native_decide`. It means trusting Lean's compiler, beyond the kernel, to evaluate certain closed Boolean checks correctly.
- **No other escape hatches.** The det library contains no `sorry`, no `axiom` declarations, and no `implemented_by`, `extern` or `unsafe` code. It builds without warnings.

**Which `native_decide` checks the theorems use.** `../../det/lean_support/t1/axiom_walk.lean` walks the dependency graph of `ABW.theoremDet` (39,842 declarations) and lists every declaration whose proof term uses `Lean.ofReduceBool` directly. There are exactly 343 (output: `axiom_walk.out`); the same 343 serve `brConjecture` and `brConjecture_abs`.
- **207 in the permanent library**, exactly the 207 checks behind `ABW.theoremA` (`ABWClosure`, `2`, `5`, `6`, `8`, `9`, `10`, `13`, `18`; see its summary). They enter through the permanent's Theorem B, which `ABWDetC4Free` uses for graphs without a 4-cycle.
- **136 in the det library**, every `native_decide` check in it, in the nine closure files below; no other det module uses `native_decide`.

Each det check is a finite computation over the 14 members of `E_det`, in both orientations (the P4\* checks over the 12 admitted members). The Python scripts in `../../det/lean_support/` mirror the Lean definitions and reproduce the counts.

| file | checks | what is checked | frames | time |
|---|---|---|---|---:|
| `ABWDetClosure` | `rcClosedD_*` (28) | One-row-one-column frames: threads of length 1, and length 2 with child `H − P`. | 12,596; 1,643 without containment; 49 exceptional, all members (by certificate) | 13.5 s |
| `ABWDetClosure2` | `pathClosedD_*` (26) | Path frames with `1 ≤ \|S0\|, \|S1\| ≤ 3` (`L = 2` child `X₂`; `L = 3`; `L = 4` with adjacent ends), every member but `E15`. | with `E15`: 53,350; 27,084; 26 exceptional, all members | 59.2 s |
| `ABWDetClosure3` | `pathClosedD_E15(T)` (2) | Path frames of `E15`; completeness and transfer. | (above) | 54.5 s |
| `ABWDetClosure4` | `t2ClosedD_*` (28) | T2 grandchild frames (`t12Frame`, `\|Sp\| = 1`). | 90; 10; none exceptional | 3.2 s |
| `ABWDetClosure5` | `cutCheckZ_*` (8) | The P4\* gadget `CutCheckZ` (no containment, `nout ≠ 1`), `E02, E03, E06, E07, E08, E16, E09, E11`. | bounds `C₆` 0.975, `θ` 0.99, others 0.91 | 45.5 s |
| `ABWDetClosure6` | `cutCheckZ_*` (4) | The P4\* gadget, `E12`–`E15`. | bound 0.91 | 111.2 s |
| `ABWDetClosure7` | `pjAllD_*` (12) | P4\* pair joins `PJClosedD`: the permanent's thresholds, `NoContainM`, exact `\|det\|` fallback, certificates to `E_det`. | 4,251,944; 300 with an exceptional permanent: 108 exceptional for `\|det\|` (all `E11`/`E12`), 192 with `h_det ≤ c*` | 54.9 s |
| `ABWDetClosure8` | `t1ClosedD_*` (26) | T1 grandchild frames (`t12Frame`, `\|Sp\| = 2`, HIGH3), every member but `E15`. | with `E15`: 21,813; 4,674; none exceptional (worst `0.68365 c*`) | 32.6 s |
| `ABWDetClosure9` | `t1ClosedD_E15(T)` (2) | T1 frames of `E15`. | (above) | 41.2 s |
| **total** | **136** | | | **415.8 s** |

**Kernel-checked finite facts** (kernel `decide`, not `native_decide`):
- the member data of `E_det` (`ABWDetExceptional`): `|det|` by `detRec`, the exceptional test, `h ≤ hE`, the new member `E16`;
- `C2Deg` (`ABWDetStepC2`);
- `h_det ≤ 1` except `K₂`, `C₆`, `θ(3,3,3)`, and the thick-lemma attachment patterns of `C₆` (64) and `θ(3,3,3)` (256) (`ABWDetThick`);
- the T1 member facts `h_det ≤ 0.9425` except `K₂`, `C₆`, `θ(3,3,3)`, and `h(C₆) > 1.0591` (`ABWDetStepT1`).

## 4. Proof architecture

**Theorem B for `|det|`** (`ABWDetTheoremB`). Every finite bipartite graph `H` satisfies `|det H| ≤ b′(H)·Ψ(H)`. Here `Ψ` is the permanent's potential `μ^|V| ∏ ψ(deg v)`, and `b′` is the product over the components of `h_det(Y)` for members of the exceptional set `E_det`, and of the class bound (`c*` or `1`) otherwise. Strong induction on `|V| + |E|` reduces it to connected non-members, and `theoremDet_of_theoremBDet` gives the theorem.

**`E_det`** (`ABWDetExceptional`) has 14 members: the 13 members of the permanent's `E` with `|det| = pm`, and a new member `E16` (10 vertices, a 4-cycle, `|det| = 4`, `h = 0.8898`). The former members `E04 = C₈` (`det = 0`) and `E10` (`|det| = 3`) are bounded by the class bound outright.

**The step for a connected non-member** applies, in order:
- **Graphs without a 4-cycle:** the permanent's Theorem B, exported (`ABWDetC4Free`). So the step needs only graphs with a 4-cycle.
- **R⊆** (a containment `N(x) ⊆ N(y)` with `|N(x)| ≥ 2`): exact by a row operation, factor `≤ 0.779` (`ABWDetRulesC4`). Every later rule may assume **no containment**.
- **Regular graphs** (cubic, 4-regular): the spectral lemma, with no rule (`ABWDetSpectral`).
- **𝒞₂** (minimum degree `≥ 3`): Q3–Q5, with (E2) by counting (`ABWDetStepC2`).
- **𝒞₁:** P1 (leaves), P3 (bridges), C1 (cut vertices); then threads. P2 and P5 need no rule; P4\*, P6, and P7 with the two-level certificates T1 and T2 close the rest.

**The chain of reductions.** Each `theoremDet_of_*` reduces the theorem to the remaining cases:

> `theoremDet_of_connStepD` → `theoremDet_of_c4Step` → `theoremDet_of_c4Step_not_reg` → `theoremDet_of_c1Step` → `theoremDet_of_c1Step₂` → `theoremDet_of_thrStep` → `theoremDet_of_res` (`P4StepD`, `C1T1ResD`, `C1T2ResD`, `C1P6ResD`) → `theoremDet_of_res₃` (P6) → `theoremDet_of_res₄` (T2 up to its frames) → `theoremDet_of_res₅` (T2 frames) → `theoremDet_of_res₆` (P4\*; `C1T1ResD` left) → **`theoremDet`** (T1).

**What replaces C₄-freeness.**
- **No containment** gives the permanent's `u ≁ q`, `w ≁ p` and `u ≠ w` (T1), non-adjacent ends of `L = 2` threads, and no vertex of degree 2 on a 4-cycle.
- **The thick lemma** (`ABWDetThick`) replaces Fact K (an outside vertex meets a member in at most two vertices). Every member except `K₂`, `C₆`, `θ(3,3,3)` has `h_det ≤ 1`. Under no containment, a `C₆` hanging from two ends by at least four edges has the pattern `(2,2)` or `(3,3)`, and a `θ(3,3,3)` one of seven patterns (kernel `decide` over all attachment sets); with two or three edges an admitted member is a P4\* configuration.
- **Frames without a C₄ filter.** Every frame check runs over all frames without containment (`NoContainM`), so the real-graph lemmas need no C₄ hypothesis.

**The last residual, T1** (`ABWDetStepT1`). The setting is a thread `p − x − q` whose ends have degree 3, with outer neighbours `u₀, u₁` of `p` and `w₀, w₁` of `q`, at least three of them of degree `≥ 4`.
- **Frames.** A grandchild `G_w = H − x − p − q − w` that is itself a member part is a T1 frame (`ABWDetClosure8/9`, `T1Cfg.frameD`).
- **Components.** For `|det|` a single grandchild can have two components with `b > 1`. For example, a `θ(3,3,3)` side hanging from `p` with pattern `(1,3)` has `b = 1.0508` without a low `u`. So the permanent's bound `b′(G_w) ≤ 1.0591` fails. What holds is the sum `b′(G_{w₀}) + b′(G_{w₁}) ≤ 2.07` (`T1Cfg.grand_sumD`), by a component argument:
  - a side of one grandchild lies in the main component of the other, so no `u` lies in sides of both;
  - every component has `b ≤ 1.0591`, and a component with `b > 0.9425` is `K₂`, `C₆` or `θ(3,3,3)` (every other member has `h_det ≤ 0.9425`);
  - a side with `b > 1` is `K₂` or `θ(3,3,3)` with a vertex of degree 2 in `H`, and it forces `b ≤ 0.9425` on the main component of the other grandchild;
  - a main component with `b > 1` is `θ(3,3,3)` with `w'` at its hub, so a `u` inside it has degree `≤ 3`.
- **The rule** `Det.t1_rule_sumS 2.07` (`ABWDetRulesT1S`): the certificate is `0.99345` with all four outer neighbours high, and `0.99682 c*` with one low.

## 5. Module map

Each module imports the one before it in `roots`, or an earlier one. The line counts are current.

| module | lines | content (informal rule) |
|---|---:|---|
| `ABWDetDefs` | 204 | Statements `TheoremDet`, `BRConjecture`; `\|det\| ≤ perm`; the C₄-free case from `ABW.theoremA`. |
| `ABWDetSub` | 638 | `\|det\|` of a part (`detAbsSub`): Laplace (I1), forced edges, blocks, bridges, edge averaging (I2), R⊆ (exact), row differences, Rule V. |
| `ABWDetIdentities` | 537 | Thread identities (I3), loops (I4), cut vertices (C1), the general cut inequality (I6, for P4\*). |
| `ABWDetExceptional` | 557 | `E_det`: `detRec`, the 14 members and their facts (kernel `decide`), `E16`, former members, `IsMemberPartD`. |
| `ABWDetTheoremB` | 543 | Theorem B for `\|det\|`: `IHBoundD`, `bCompD`, `bPrimeD`, the induction. |
| `ABWDetC4Free` | 173 | The permanent's Theorem B exported: graphs without a 4-cycle need no rule. |
| `ABWDetRules` | 572 | Rule lemmas P1, P3, P5, P7, P4\* for `\|det\|` (`ABW.Det.*`). |
| `ABWDetRulesQ` | 557 | 𝒞₂ rules: vertex expansion (Q4, Q5), edge averaging (Q3). |
| `ABWDetRulesT12` | 496 | The T1 and T2 certificates. |
| `ABWDetRulesC4` | 751 | R⊆, C1, the 4-cycle rule and Rule V (not used), `b′` bounds for member-free graphs. |
| `ABWDetRulesCut` | 361 | The P4\* gadget for `\|det\|`. |
| `ABWDetRulesP6` | 167 | The P6 route. |
| `ABWDetRulesExc` | 1314 | Thread rules with exceptional children; `t1_rule_exc`, `t2_rule_exc`, `t1_rule_sum`. |
| `ABWDetSpectral` | 754 | The spectral lemma: 4-regular graphs, and cubic graphs exactly (`det^7 ≤ 24^n`). |
| `ABWDetStepC2` | 576 | The 𝒞₂ step; (E2) by counting; `NoContain`. |
| `ABWDetStepLeaf` | 418 | P1 (leaves), with `E16` margins. |
| `ABWDetStepBridge` | 336 | P3 (bridges), with `E16` margins; C1 wired in. |
| `ABWDetStepThread` | 209 | 𝒞₁ coverage by threads; P2 and P5 need no rule. |
| `ABWDetClosure` | 442 | Frame infrastructure (`FrameOKD`, `NoContainM`, arrays, bitmasks); rc frames (`native_decide`). |
| `ABWDetClosure2` | 148 | Path frames, every member but `E15` (`native_decide`). |
| `ABWDetClosure3` | 205 | Path frames of `E15` (`native_decide`); completeness and transfer. |
| `ABWDetThick` | 662 | The thick lemma; `HasP4D`; `memberPart_two_endsD`, `memberPart_two_endsD_le_K2`. |
| `ABWDetStepThr` | 804 | Thread margins and frames (`L = 1, 2, 3, 4`). |
| `ABWDetStepThr2` | 814 | Odd and even threads (P7), clean T1 and T2; the residual hypotheses. |
| `ABWDetStepP6` | 376 | P6 (`c1P6ResD`). |
| `ABWDetStepT2` | 573 | T2 with member grandchildren (`c1T2ResD`). |
| `ABWDetClosure4` | 483 | T2 frames (`native_decide`); generic `t12Frame` completeness and transfer. |
| `ABWDetStepT2F` | 103 | The T2 frames in the step (`c1T2FrameD`). |
| `ABWDetCut` | 458 | The P4\* gadget check `CutCheckZ` (containment and bridge filters). |
| `ABWDetClosure5` | 34 | P4\* gadget checks, eight members (`native_decide`). |
| `ABWDetClosure6` | 51 | P4\* gadget checks, `E12`–`E15` (`native_decide`). |
| `ABWDetPJ` | 440 | P4\* pair joins (`PJClosedD`, with the exact `\|det\|` fallback). |
| `ABWDetClosure7` | 136 | Pair-join checks (`native_decide`). |
| `ABWDetStepP4` | 353 | P4\* (`p4StepD`); `theoremDet_of_res₆`. |
| `ABWDetClosure8` | 113 | T1 frames `T1ClosedD`, every member but `E15` (`native_decide`). |
| `ABWDetClosure9` | 31 | T1 frames of `E15` (`native_decide`); `t1ClosedD_members`. |
| `ABWDetRulesT1S` | 291 | `Det.t1_rule_sumS` (grandchild sum constant `S`); the rows at `S = 2.07`. |
| `ABWDetStepT1F` | 269 | T1 frame completeness and transfer; `T1Cfg.frameD`. |
| `ABWDetStepT1` | 881 | T1 (`c1T1ResD`): member facts, grandchild components, `grand_sumD`. |
| `ABWDetFinal` | 56 | **`theoremDet`**, **`brConjecture`**, **`brConjecture_abs`**, and the real forms. |

**From informal rule to module.**

| informal rule | modules |
|---|---|
| induction, `b′`, Theorem B | `ABWDetTheoremB` |
| graphs without a 4-cycle | `ABWDetDefs`, `ABWDetC4Free` |
| `E_det` and member data | `ABWDetExceptional`, `ABWDetThick`, `ABWDetStepT1` (T1 facts) |
| R⊆ | `ABWDetSub`, `ABWDetRulesC4` |
| regular graphs (spectral lemma) | `ABWDetSpectral` |
| 𝒞₂: Q3–Q5, (E2) | `ABWDetRulesQ`, `ABWDetStepC2` |
| P1 leaves | `ABWDetRules`, `ABWDetStepLeaf` |
| P2 cycles, P5 loops (no rule) | `ABWDetStepThread` |
| P3 bridges | `ABWDetSub`, `ABWDetRules`, `ABWDetStepBridge` |
| C1 cut vertices | `ABWDetIdentities`, `ABWDetRulesC4`, `ABWDetStepBridge` |
| P4\* | `ABWDetIdentities`, `ABWDetRulesCut`, `ABWDetCut`, `ABWDetClosure5`, `ABWDetClosure6`, `ABWDetPJ`, `ABWDetClosure7`, `ABWDetStepP4` |
| P7 threads and their frames | `ABWDetIdentities`, `ABWDetRules`, `ABWDetRulesExc`, `ABWDetClosure`–`ABWDetClosure3`, `ABWDetStepThr`, `ABWDetStepThr2` |
| split children (in place of Fact K) | `ABWDetThick` |
| P6 | `ABWDetRulesP6`, `ABWDetStepP6` |
| T2 | `ABWDetRulesT12`, `ABWDetRulesExc`, `ABWDetStepT2`, `ABWDetClosure4`, `ABWDetStepT2F` |
| T1 | `ABWDetRulesT12`, `ABWDetRulesT1S`, `ABWDetClosure8`, `ABWDetClosure9`, `ABWDetStepT1F`, `ABWDetStepT1` |

## 6. Differences from the written proof

The formal proof follows the paper's rules, with the containment rule applied first. It differs from the written argument in the places below. None of them changes a statement of the paper.

**Simpler routes.**
- **Graphs without a 4-cycle** are handled by the permanent's Theorem B, through `|det| ≤ perm`.
- **Regular graphs.** The spectral lemma is used only for `d = 3` and `d = 4`.
  - For `d = 3` it is the exact bound `det^7 ≤ 24^n` for cubic matrices.
  - For `d = 4` the rate is `√(288/77) = 1.93398 < 1.96790`.
  - Higher degrees go through the 𝒞₂ rules.
- **𝒞₂.** No member of `E_det` can be a component of a child of the 𝒞₂ rules (the paper's Q2–Q4; `Q3`–`Q5` in the Lean names); this is a degree count (`e2D_rows`, `e2D_vertex3`, `e2D_four`). So the 4-cycle rule, Rule V and their enumerations are not used.
- **𝒞₁.**
  - Under no containment, no vertex of degree 2 lies on a 4-cycle, so thread interiors avoid 4-cycles.
  - Cycles (P2) and loops (P5) need no rule.
  - P1 and P3 need no frames: a member child or side that contains a 4-cycle is `E16`.
- **Split children of threads of length 2.** The thick lemma replaces the enumeration of split children. It gives the attachment patterns of `C₆` and `θ(3,3,3)` under no containment, by kernel `decide`.
- **T1.** The two grandchildren of a child are bounded jointly: `b′(G_{w₀}) + b′(G_{w₁}) ≤ 2.07`. This replaces the per-grandchild bound and the enumeration of grandchildren with exceptional components in both.
- **P6** is treated exactly, with every `K₂` component counted exactly, as in the permanent formalization.
- **The containment rule** leaves at most two child components, so its factor is `0.779`.

**Points the formal proof makes explicit.**
- **Threads of length 3 with two member children.** These need the path frames, which close them. Bounding both children by `h(C₆)` would give a margin of `1.0504 > 1`.
- **A new side component in T2.** A side component of a T2 grandchild can be `θ(3,3,3)` attached by the pattern `(1,3)`, with `b = 1.0508 > 1`. The T2 rule still closes with the exceptional grandchild at `1.17`, giving `0.99435 c*`.
- **The cut rule P4\*** excludes configurations in which the outside endpoints send a single edge to the rest of the graph, since that edge is a bridge.
  - Without the exclusion, `θ(3,3,3)` reaches `1.00074`; with it, `0.98934`.
  - The gadget value of `E16` is `0.79876`.
- **Joins of two members.** 192 joins have an exceptional permanent but `h_det ≤ c*`, so the check falls back to the exact `|det|`. The 108 exceptional joins are `E11` and `E12`.
- **The two former members** satisfy the class bound directly: `C₈` has `det = 0`, and the 12-vertex member has `|det| = 3`.
