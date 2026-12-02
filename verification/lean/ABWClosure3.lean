import ABWRulesC

/-!
# Milestone 6: the P4\* cut gadget, per member and per pattern

The model of `runs/cutgadget_fix.py perm 2 refine k2` (the corrected P4\* gadget, cuts of 2 or 3
edges). `H` consists of an exceptional side `Z` (a member of `E` other than `K₂` and `M₈`) and an
outside part `R`, joined by `k ∈ {2, 3}` cut edges. A **pattern** records

* `ends`: the `Z`-end of every cut edge (a multiset of vertices of `Z`; a vertex keeps degree `≤ 6`);
* `part`: the partition of the cut edges by their outside endpoint (at most two outside endpoints,
  three when `Z = C₆`); the `Z`-ends of one block are distinct and of one colour;
* `adj`: which outside endpoints are adjacent (only endpoints of opposite colours);
* `dx`: the degrees `3 ≤ d ≤ 6` of the outside endpoints, with `d ≥ (cut edges) + (adjacent
  endpoints) + 1`;

and `H` restricted to `Z`, the endpoints and these edges is `C₄`-free (the remaining neighbours of
the endpoints are pendant in the model and lie on no `C₄`).

For a pattern, the gadget value is (`gadgetVal`, explicit form `termMono_val`)
`Σ_U pm(Z - V_Z(U)) · rfac(U) · mult(U) / (μ^{|Z|} ∏_{z ∈ Z} ψ(deg_H z) · b(H))`
over the matchings `U` of cut edges (one cut edge or none per endpoint, distinct `Z`-ends), where

* an endpoint not used by `U`, of degree `d`, losing its `c` cut edges and its edges to used adjacent
  endpoints (`ℓ` in all), contributes `ψ(d - ℓ)/ψ(d)`; a used endpoint contributes
  `μ⁻¹ ψ(d)⁻¹ θ₀^{d - c - au - an}` (its remaining outside neighbours lose an edge, `r ≤ θ₀`);
* `mult(∅)` is the class bound of `R` (`c*` if an endpoint drops to degree `≤ 2`, else 1), and
  otherwise `hE^{max(1, ⌊bnd/2⌋)}` (`bnd` = edges from `R - O_U` to `O_U` plus unused endpoints'
  cut edges: at most `⌊bnd/2⌋` components, each at worst exceptional);
* `b(H) = c*` if a vertex of `Z` has degree `≤ 2` in `H` (always the case here), else 1.

The checks use exact rational brackets for `μ` and `θ₀` (those of `ABWArith`) and are decided by
`native_decide`. `gadget_le_of_check` proves that a passed check bounds the real gadget value of
every generated pattern.

**Results** (cuts of 2 or 3 edges): `C₆ ≤ 0.97416` (`E02`, three endpoints allowed; exact maximum
0.9741565), `θ(3,3,3) ≤ 0.96055` (`E03`; 0.9605469), and every other member `≤ 0.90881` (the maximum
is `E08` with 0.9088013, printed as 0.90880 by the script; the stated "0.9088" is rounded down).

Not done here: the completeness of the pattern list for real cut configurations, and the rule
lemma connecting the gadget value to `cut_rule` through `Psi_cut`.
-/

namespace ABW

namespace CutGadget

/-! ### Monomials `q μ^a θ₀^b` and their exact rational upper bounds -/

/-- Lower and upper brackets of `μ` and `θ₀` (`μ_ge`, `μ_le`, `θ₀_ge`, `θ₀_le`). -/
def μlo : ℚ := 12548346928 / 10000000000
def μhi : ℚ := 12548346929 / 10000000000
def t0lo : ℚ := 8945098942 / 10000000000
def t0hi : ℚ := 8945098943 / 10000000000
/-- `θ = 22/25` and `hE = 1.1031` as rationals. -/
def θq : ℚ := 22 / 25
def hEq : ℚ := 11031 / 10000

/-- The monomial `q μ^a θ₀^b`. -/
structure Mono where
  q : ℚ
  a : ℤ
  b : ℤ

namespace Mono

def one : Mono := ⟨1, 0, 0⟩
def mul (x y : Mono) : Mono := ⟨x.q * y.q, x.a + y.a, x.b + y.b⟩
def prodL (l : List Mono) : Mono := l.foldr mul one

/-- An upper bound for `x^a`, `lo ≤ x ≤ hi`. -/
def zpowUB (lo hi : ℚ) (a : ℤ) : ℚ := if 0 ≤ a then hi ^ a.toNat else (lo ^ (-a).toNat)⁻¹

/-- An upper bound for the monomial (for `q ≥ 0`). -/
def ub (x : Mono) : ℚ := x.q * zpowUB μlo μhi x.a * zpowUB t0lo t0hi x.b

/-- The real value `q μ^a θ₀^b`. -/
noncomputable def val (x : Mono) : ℝ := (x.q : ℝ) * μ ^ x.a * θ₀ ^ x.b

end Mono

/-- `ψ(d)` (`θ^{3-d}` for `d ≤ 3`, `θ₀^{-(d-3)}` for `d ≥ 4`). -/
def psiM (d : ℕ) : Mono := if d ≤ 3 then ⟨θq ^ (3 - d), 0, 0⟩ else ⟨1, 0, -((d - 3 : ℕ) : ℤ)⟩
/-- `ψ(d)⁻¹`. -/
def psiInvM (d : ℕ) : Mono :=
  if d ≤ 3 then ⟨(θq ^ (3 - d))⁻¹, 0, 0⟩ else ⟨1, 0, ((d - 3 : ℕ) : ℤ)⟩
/-- `μ⁻ᵏ`. -/
def muInvPowM (k : ℕ) : Mono := ⟨1, -(k : ℤ), 0⟩
/-- `θ₀ᵉ`. -/
def th0PowM (e : ℕ) : Mono := ⟨1, 0, e⟩
/-- `c* = μ²/(3θ⁴)` and its inverse. -/
def cStarM : Mono := ⟨(3 * θq ^ 4)⁻¹, 2, 0⟩
def cStarInvM : Mono := ⟨3 * θq ^ 4, -2, 0⟩
/-- A natural number. -/
def natM (k : ℕ) : Mono := ⟨k, 0, 0⟩
/-- `hEᵐ`. -/
def hEPowM (m : ℕ) : Mono := ⟨hEq ^ m, 0, 0⟩

/-! ### Members as adjacency data -/

/-- A member `Z` with `n` rows and `n` columns: vertex `v < n` is the row `v`, vertex `n + j` the
column `j`; `nbrs v` lists the neighbours of `v`. -/
structure ZData where
  n : ℕ
  nbrs : List (List ℕ)

/-- The adjacency data of a 0-1 matrix. -/
def ZData.ofMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : ZData where
  n := n
  nbrs := (List.finRange n).map (fun i => (List.finRange n).filterMap fun j =>
      if M i j ≠ 0 then some (n + j.val) else none) ++
    (List.finRange n).map (fun j => (List.finRange n).filterMap fun i =>
      if M i j ≠ 0 then some i.val else none)

namespace ZData

variable (Z : ZData)

def nbr (v : ℕ) : List ℕ := Z.nbrs.getD v []
def adjB (v w : ℕ) : Bool := (Z.nbr v).contains w
def deg (v : ℕ) : ℕ := (Z.nbr v).length
def isRow (v : ℕ) : Bool := decide (v < Z.n)
def verts : List ℕ := List.range (2 * Z.n)

/-- The number of perfect matchings between the rows `rs` and the columns `cs` (column `j` is the
vertex `n + j`), by expansion along the first row. -/
def pmList : List ℕ → List ℕ → ℕ
  | [], [] => 1
  | [], _ :: _ => 0
  | r :: rs, cs => (cs.map fun c => if Z.adjB r (Z.n + c) then pmList rs (cs.erase c) else 0).sum

/-- `pm(Z - zu)`. -/
def pmMinus (zu : List ℕ) : ℕ :=
  Z.pmList ((List.range Z.n).filter fun i => !zu.contains i)
    ((List.range Z.n).filter fun j => !zu.contains (Z.n + j))

end ZData

/-! ### Patterns -/

/-- A cut pattern (see the module docstring). -/
structure Pat where
  ends : List ℕ
  part : List (List ℕ)
  adj : List (ℕ × ℕ)
  dx : List ℕ

/-- Multisets of size `k` from a list (`itertools.combinations_with_replacement`). -/
def multisets : List ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, k + 1 => (multisets (x :: xs) k).map (x :: ·) ++ multisets xs (k + 1)
termination_by l k => l.length + k

def modifyAt (f : List ℕ → List ℕ) : ℕ → List (List ℕ) → List (List ℕ)
  | _, [] => []
  | 0, b :: bs => f b :: bs
  | i + 1, b :: bs => b :: modifyAt f i bs

/-- Set partitions (as in the script). -/
def setPartitions : List ℕ → List (List (List ℕ))
  | [] => [[]]
  | x :: xs => (setPartitions xs).flatMap fun p =>
      ([x] :: p) :: (List.range p.length).map fun i => modifyAt (x :: ·) i p

/-- All sublists (subsets) of a list. -/
def subsetsL {α : Type*} : List α → List (List α)
  | [] => [[]]
  | x :: xs => subsetsL xs ++ (subsetsL xs).map (x :: ·)

namespace ZData

variable (Z : ZData)

def endOf (ends : List ℕ) (i : ℕ) : ℕ := ends.getD i 0

/-- The `Z`-ends of a block are distinct and of one colour. -/
def blockOk (ends : List ℕ) (blk : List ℕ) : Bool :=
  let es := blk.map (endOf ends)
  decide es.Nodup && es.all (fun e => Z.isRow e == Z.isRow (es.headD 0))

/-- The outside endpoint of a block is a row. -/
def osideRow (ends : List ℕ) (blk : List ℕ) : Bool := !(Z.isRow (endOf ends (blk.headD 0)))

/-- The pairs of blocks whose endpoints have opposite colours (they may be adjacent). -/
def blockPairs (ends : List ℕ) (part : List (List ℕ)) : List (ℕ × ℕ) :=
  (List.range part.length).flatMap fun i => (List.range part.length).filterMap fun j =>
    if i < j ∧ Z.osideRow ends (part.getD i []) ≠ Z.osideRow ends (part.getD j []) then
      some (i, j) else none

def nadj (adj : List (ℕ × ℕ)) (j : ℕ) : ℕ := (adj.filter fun e => e.1 = j ∨ e.2 = j).length

/-- Adjacency in `H` restricted to `Z` and the endpoints (endpoint `j` is the vertex `2n + j`). -/
def hadj (ends : List ℕ) (part : List (List ℕ)) (adj : List (ℕ × ℕ)) (v w : ℕ) : Bool :=
  if v < 2 * Z.n ∧ w < 2 * Z.n then Z.adjB v w
  else if v < 2 * Z.n then (part.getD (w - 2 * Z.n) []).any fun i => endOf ends i == v
  else if w < 2 * Z.n then (part.getD (v - 2 * Z.n) []).any fun i => endOf ends i == w
  else adj.contains (v - 2 * Z.n, w - 2 * Z.n) || adj.contains (w - 2 * Z.n, v - 2 * Z.n)

/-- `C₄`-freeness of that graph: two vertices have at most one common neighbour. -/
def c4free (ends : List ℕ) (part : List (List ℕ)) (adj : List (ℕ × ℕ)) : Bool :=
  let N := 2 * Z.n + part.length
  (List.range N).all fun a => (List.range a).all fun b =>
    decide (((List.range N).filter fun c => Z.hadj ends part adj a c && Z.hadj ends part adj b c).length
      ≤ 1)

/-- The degree tuples of the endpoints, `lo j ≤ dx j ≤ 6`. -/
def dxChoices (lo : List ℕ) : List (List ℕ) :=
  lo.foldr (fun l acc => (List.range' l (7 - l)).flatMap fun d => acc.map (d :: ·)) [[]]

/-- The lower bounds `max(3, c + nadj + 1)` of the endpoint degrees. -/
def dxLo (part : List (List ℕ)) (adj : List (ℕ × ℕ)) : List ℕ :=
  (List.range part.length).map fun j => max 3 ((part.getD j []).length + nadj adj j + 1)

/-- All patterns with `k ∈ {2, 3}` cut edges and at most `nblk` outside endpoints. -/
def patterns (nblk : ℕ) : List Pat :=
  [2, 3].flatMap fun k =>
    (multisets Z.verts k).flatMap fun ends =>
      if ends.all (fun z => decide (Z.deg z + ends.count z ≤ 6)) then
        (setPartitions (List.range k)).flatMap fun part =>
          if decide (part.length ≤ nblk) && part.all (Z.blockOk ends) then
            (subsetsL (Z.blockPairs ends part)).flatMap fun adj =>
              if Z.c4free ends part adj then
                (dxChoices (dxLo part adj)).map fun dx => ⟨ends, part, adj, dx⟩
              else []
          else []
      else []

/-! ### The gadget value -/

/-- The matchings `U` of cut edges: per block, `none` or one of its cut edges. -/
def choices (part : List (List ℕ)) : List (List (Option ℕ)) :=
  part.foldr (fun blk acc => (none :: blk.map some).flatMap fun o => acc.map (o :: ·)) [[]]

def usedEnds (ends : List ℕ) (U : List (Option ℕ)) : List ℕ := (U.filterMap id).map (endOf ends)

/-- `U` uses distinct `Z`-ends. -/
def validU (ends : List ℕ) (U : List (Option ℕ)) : Bool := decide (usedEnds ends U).Nodup

def isUsed (U : List (Option ℕ)) (j : ℕ) : Bool := (U.getD j none).isSome

/-- Adjacent endpoints that are used / not used. -/
def au (adj : List (ℕ × ℕ)) (U : List (Option ℕ)) (j : ℕ) : ℕ :=
  (adj.filter fun e => (e.1 = j ∧ isUsed U e.2) ∨ (e.2 = j ∧ isUsed U e.1)).length
def an (adj : List (ℕ × ℕ)) (U : List (Option ℕ)) (j : ℕ) : ℕ :=
  (adj.filter fun e => (e.1 = j ∧ !isUsed U e.2) ∨ (e.2 = j ∧ !isUsed U e.1)).length

/-- The factor of endpoint `j`. -/
def blockMono (p : Pat) (U : List (Option ℕ)) (j : ℕ) : Mono :=
  let d := p.dx.getD j 0
  let c := (p.part.getD j []).length
  if isUsed U j then
    (muInvPowM 1).mul ((psiInvM d).mul (th0PowM (d - c - au p.adj U j - an p.adj U j)))
  else (psiM (d - (c + au p.adj U j))).mul (psiInvM d)

/-- `bnd`: edges from `R - O_U` to `O_U` plus the unused endpoints' cut edges. -/
def bnd (p : Pat) (U : List (Option ℕ)) : ℕ :=
  ((List.range p.part.length).map fun j =>
    let d := p.dx.getD j 0
    let c := (p.part.getD j []).length
    if isUsed U j then d - c - au p.adj U j else c).sum

/-- The bound of `R - O_U`. -/
def multMono (p : Pat) (U : List (Option ℕ)) : Mono :=
  if U.all (fun o => o.isNone) then
    (if (List.range p.part.length).any (fun j => decide (p.dx.getD j 0 - (p.part.getD j []).length ≤ 2))
      then cStarM else Mono.one)
  else hEPowM (max 1 (bnd p U / 2))

/-- The degree of a vertex of `Z` in `H`. -/
def degH (p : Pat) (z : ℕ) : ℕ := Z.deg z + p.ends.count z

/-- `(μ^{|Z|} ∏_z ψ(deg_H z))⁻¹`. -/
def psiZInvMono (p : Pat) : Mono :=
  (muInvPowM (2 * Z.n)).mul (Mono.prodL (Z.verts.map fun z => psiInvM (Z.degH p z)))

/-- `b(H)⁻¹`. -/
def targetInvMono (p : Pat) : Mono :=
  if Z.verts.any (fun z => decide (Z.degH p z ≤ 2)) then cStarInvM else Mono.one

/-- The term of `U`. -/
def termMono (p : Pat) (U : List (Option ℕ)) : Mono :=
  (natM (Z.pmMinus (usedEnds p.ends U))).mul
    ((Mono.prodL ((List.range p.part.length).map (blockMono p U))).mul
      ((multMono p U).mul ((Z.psiZInvMono p).mul (Z.targetInvMono p))))

/-- The valid matchings of a pattern. -/
def validChoices (p : Pat) : List (List (Option ℕ)) := (choices p.part).filter (validU p.ends)

/-- The rational upper bound of the gadget value. -/
def gadgetUB (p : Pat) : ℚ := ((validChoices p).map fun U => (Z.termMono p U).ub).sum

/-- The real gadget value. -/
noncomputable def gadgetVal (p : Pat) : ℝ := ((validChoices p).map fun U => (Z.termMono p U).val).sum

/-- **The check**: every pattern has gadget upper bound `≤ bound`. -/
def check (nblk : ℕ) (bound : ℚ) : Bool := (Z.patterns nblk).all fun p => decide (Z.gadgetUB p ≤ bound)

end ZData


/-! ### Soundness: the rational bound dominates the real value -/

namespace Mono

theorem val_mul (x y : Mono) : (x.mul y).val = x.val * y.val := by
  have hμ := μ_pos.ne'; have hθ := θ₀_pos.ne'
  simp only [val, mul, Rat.cast_mul]
  rw [zpow_add₀ hμ, zpow_add₀ hθ]; ring

theorem val_one : one.val = 1 := by simp [val, one]

theorem val_prodL (l : List Mono) : (prodL l).val = (l.map val).prod := by
  induction l with
  | nil => simp [prodL, val_one]
  | cons x l ih =>
    simp only [prodL, List.foldr_cons] at ih ⊢
    rw [val_mul, ih, List.map_cons, List.prod_cons]

theorem q_mul_nonneg {x y : Mono} (hx : 0 ≤ x.q) (hy : 0 ≤ y.q) : 0 ≤ (x.mul y).q :=
  mul_nonneg hx hy

theorem q_prodL_nonneg (l : List Mono) (h : ∀ x ∈ l, 0 ≤ x.q) : 0 ≤ (prodL l).q := by
  induction l with
  | nil => simp [prodL, one]
  | cons x l ih =>
    simp only [prodL, List.foldr_cons] at ih ⊢
    exact q_mul_nonneg (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem zpowUB_le {x : ℝ} {lo hi : ℚ} (hlo : 0 < (lo : ℝ)) (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ hi)
    (a : ℤ) : x ^ a ≤ (zpowUB lo hi a : ℝ) := by
  have hx : 0 < x := hlo.trans_le h1
  unfold zpowUB
  split_ifs with ha
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    rw [zpow_natCast, Int.toNat_natCast, Rat.cast_pow]
    exact pow_le_pow_left₀ hx.le h2 n
  · push_neg at ha
    obtain ⟨n, hn⟩ : ∃ n : ℕ, a = -(n : ℤ) := ⟨(-a).toNat, by omega⟩
    subst hn
    rw [zpow_neg, zpow_natCast, neg_neg, Int.toNat_natCast, Rat.cast_inv, Rat.cast_pow]
    exact inv_anti₀ (pow_pos hlo n) (pow_le_pow_left₀ hlo.le h1 n)

theorem μlo_le : (μlo : ℝ) ≤ μ := by
  calc (μlo : ℝ) = 1.2548346928 := by norm_num [μlo]
    _ ≤ μ := μ_ge

theorem le_μhi : μ ≤ (μhi : ℝ) := by
  calc μ ≤ 1.2548346929 := μ_le
    _ = (μhi : ℝ) := by norm_num [μhi]

theorem t0lo_le : (t0lo : ℝ) ≤ θ₀ := by
  calc (t0lo : ℝ) = 0.8945098942 := by norm_num [t0lo]
    _ ≤ θ₀ := θ₀_ge

theorem le_t0hi : θ₀ ≤ (t0hi : ℝ) := by
  calc θ₀ ≤ 0.8945098943 := θ₀_le
    _ = (t0hi : ℝ) := by norm_num [t0hi]

/-- **The bracket bound**: for `q ≥ 0`, `q μ^a θ₀^b ≤ ub`. -/
theorem val_le_ub (x : Mono) (hq : 0 ≤ x.q) : x.val ≤ (x.ub : ℝ) := by
  have h1 := zpowUB_le (by norm_num [μlo]) μlo_le le_μhi x.a
  have h2 := zpowUB_le (by norm_num [t0lo]) t0lo_le le_t0hi x.b
  have hq' : (0 : ℝ) ≤ x.q := by exact_mod_cast hq
  simp only [val, ub, Rat.cast_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hq') h2 (zpow_nonneg θ₀_pos.le _)
    (mul_nonneg hq' ((zpow_nonneg μ_pos.le _).trans h1))

end Mono

/-! #### The real values of the basic monomials -/

theorem psiM_val (d : ℕ) : (psiM d).val = ψ d := by
  unfold psiM ψ Mono.val
  split_ifs with h
  · simp [θq, θ]
  · simp [zpow_neg]

theorem psiInvM_val (d : ℕ) : (psiInvM d).val = (ψ d)⁻¹ := by
  unfold psiInvM ψ Mono.val
  split_ifs with h
  · simp [θq, θ]
  · simp

theorem muInvPowM_val (k : ℕ) : (muInvPowM k).val = (μ ^ k)⁻¹ := by
  simp [muInvPowM, Mono.val, zpow_neg]

theorem th0PowM_val (e : ℕ) : (th0PowM e).val = θ₀ ^ e := by
  simp [th0PowM, Mono.val]

theorem cStarM_val : cStarM.val = cStar := by
  simp only [cStarM, Mono.val, cStar, θq, θ]
  push_cast
  rw [zpow_ofNat, zpow_zero]
  ring

theorem cStarInvM_val : cStarInvM.val = cStar⁻¹ := by
  have := μ_pos
  simp only [cStarInvM, Mono.val, cStar, θq, θ]
  push_cast
  rw [zpow_neg, zpow_ofNat, zpow_zero]
  field_simp
  ring

theorem natM_val (k : ℕ) : (natM k).val = k := by simp [natM, Mono.val]

theorem hEPowM_val (m : ℕ) : (hEPowM m).val = hE ^ m := by
  simp only [hEPowM, Mono.val, hEq, hE]
  push_cast
  rw [zpow_zero, zpow_zero]
  norm_num

theorem psiM_q (d : ℕ) : 0 ≤ (psiM d).q := by
  unfold psiM; split_ifs <;> simp only [θq] <;> positivity

theorem psiInvM_q (d : ℕ) : 0 ≤ (psiInvM d).q := by
  unfold psiInvM; split_ifs <;> simp only [θq] <;> positivity

namespace ZData

variable (Z : ZData)

/-! #### The gadget value in closed form -/

/-- The real factor of endpoint `j`: `ψ(d - ℓ)/ψ(d)` if unused, `μ⁻¹ ψ(d)⁻¹ θ₀^{d-c-au-an}` if
used. -/
noncomputable def blockReal (p : Pat) (U : List (Option ℕ)) (j : ℕ) : ℝ :=
  let d := p.dx.getD j 0
  let c := (p.part.getD j []).length
  if isUsed U j then μ⁻¹ * ((ψ d)⁻¹ * θ₀ ^ (d - c - au p.adj U j - an p.adj U j))
  else ψ (d - (c + au p.adj U j)) * (ψ d)⁻¹

/-- The real bound of `R - O_U`. -/
noncomputable def multReal (p : Pat) (U : List (Option ℕ)) : ℝ :=
  if U.all (fun o => o.isNone) then
    (if (List.range p.part.length).any (fun j => decide (p.dx.getD j 0 - (p.part.getD j []).length ≤ 2))
      then cStar else 1)
  else hE ^ (max 1 (bnd p U / 2))

/-- The class bound `b(H)` (`c*` if a vertex of `Z` has degree `≤ 2` in `H`). -/
noncomputable def targetReal (p : Pat) : ℝ :=
  if Z.verts.any (fun z => decide (Z.degH p z ≤ 2)) then cStar else 1

theorem blockMono_val (p : Pat) (U : List (Option ℕ)) (j : ℕ) :
    (blockMono p U j).val = blockReal p U j := by
  unfold blockMono blockReal
  split_ifs
  · rw [Mono.val_mul, Mono.val_mul, muInvPowM_val, psiInvM_val, th0PowM_val, pow_one]
  · rw [Mono.val_mul, psiM_val, psiInvM_val]

theorem multMono_val (p : Pat) (U : List (Option ℕ)) : (multMono p U).val = multReal p U := by
  unfold multMono multReal
  split_ifs
  · exact cStarM_val
  · exact Mono.val_one
  · exact hEPowM_val _

theorem targetInvMono_val (p : Pat) : (Z.targetInvMono p).val = (Z.targetReal p)⁻¹ := by
  unfold targetInvMono targetReal
  split_ifs
  · exact cStarInvM_val
  · rw [Mono.val_one, inv_one]

/-- **The term of `U` in closed form**: `pm(Z - V_Z(U)) ∏_j factor_j · mult(U)` divided by
`μ^{|Z|} ∏_z ψ(deg_H z) · b(H)`. -/
theorem termMono_val (p : Pat) (U : List (Option ℕ)) :
    (Z.termMono p U).val = (Z.pmMinus (usedEnds p.ends U) : ℝ) *
      ((List.range p.part.length).map (blockReal p U)).prod * multReal p U /
      (μ ^ (2 * Z.n) * (Z.verts.map fun z => ψ (Z.degH p z)).prod * Z.targetReal p) := by
  unfold termMono psiZInvMono
  rw [Mono.val_mul, Mono.val_mul, Mono.val_mul, Mono.val_mul, Mono.val_mul, natM_val,
    Mono.val_prodL, Mono.val_prodL, List.map_map, List.map_map, multMono_val,
    targetInvMono_val, muInvPowM_val]
  have e1 : (Mono.val ∘ blockMono p U) = blockReal p U := funext fun j => blockMono_val p U j
  have e2 : (Mono.val ∘ fun z => psiInvM (Z.degH p z)) = fun z => (ψ (Z.degH p z))⁻¹ :=
    funext fun z => psiInvM_val _
  have e3 : ∀ l : List ℕ, (l.map fun z => (ψ (Z.degH p z))⁻¹).prod =
      ((l.map fun z => ψ (Z.degH p z)).prod)⁻¹ := by
    intro l
    induction l with
    | nil => simp
    | cons z l ih => simp only [List.map_cons, List.prod_cons, ih, mul_inv]
  rw [e1, e2, e3, div_eq_mul_inv, mul_inv, mul_inv]
  ring

theorem termMono_q (p : Pat) (U : List (Option ℕ)) : 0 ≤ (Z.termMono p U).q := by
  have hb : ∀ j, 0 ≤ (blockMono p U j).q := fun j => by
    unfold blockMono
    split_ifs
    · exact Mono.q_mul_nonneg (by simp [muInvPowM]) (Mono.q_mul_nonneg (psiInvM_q _)
        (by simp [th0PowM]))
    · exact Mono.q_mul_nonneg (psiM_q _) (psiInvM_q _)
  have hm : 0 ≤ (multMono p U).q := by
    unfold multMono
    split_ifs
    · simp only [cStarM, θq]; positivity
    · simp [Mono.one]
    · simp only [hEPowM, hEq]; positivity
  have ht : 0 ≤ (Z.targetInvMono p).q := by
    unfold targetInvMono
    split_ifs
    · simp only [cStarInvM, θq]; positivity
    · simp [Mono.one]
  unfold termMono psiZInvMono
  refine Mono.q_mul_nonneg (by simp [natM]) (Mono.q_mul_nonneg
    (Mono.q_prodL_nonneg _ fun x hx => ?_) (Mono.q_mul_nonneg hm (Mono.q_mul_nonneg
      (Mono.q_mul_nonneg (by simp [muInvPowM]) (Mono.q_prodL_nonneg _ fun x hx => ?_)) ht)))
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact hb j
  · obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx; exact psiInvM_q _

theorem sum_val_le_ub (l : List (List (Option ℕ))) (f : List (Option ℕ) → Mono)
    (hf : ∀ U ∈ l, 0 ≤ (f U).q) :
    (l.map fun U => (f U).val).sum ≤ (((l.map fun U => (f U).ub).sum : ℚ) : ℝ) := by
  induction l with
  | nil => simp
  | cons U l ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add]
    exact add_le_add (Mono.val_le_ub _ (hf U (by simp))) (ih fun V hV => hf V (by simp [hV]))

/-- The real gadget value is at most its rational upper bound. -/
theorem gadgetVal_le_UB (p : Pat) : Z.gadgetVal p ≤ (Z.gadgetUB p : ℝ) :=
  sum_val_le_ub _ _ fun U _ => Z.termMono_q p U

/-- **Soundness of the check**: if `check nblk bound` passes, every generated pattern has real
gadget value `≤ bound`. -/
theorem gadget_le_of_check {nblk : ℕ} {bound : ℚ} (h : Z.check nblk bound = true) :
    ∀ p ∈ Z.patterns nblk, Z.gadgetVal p ≤ bound := by
  intro p hp
  have hb : Z.gadgetUB p ≤ bound := of_decide_eq_true (List.all_eq_true.mp h p hp)
  exact (Z.gadgetVal_le_UB p).trans (by exact_mod_cast hb)

end ZData


/-! ### The checks (`native_decide`), cuts of 2 or 3 edges -/

/-- `C₆` (`E02`), at most three outside endpoints: every pattern has gadget bound `≤ 0.97416`
(exact maximum 0.97415650, 5504 patterns). -/
theorem check_E02 : (ZData.ofMatrix E02).check 3 (97416 / 100000) = true := by native_decide

/-- `θ(3,3,3)` (`E03`): `≤ 0.96055` (exact maximum 0.96054690, 688 patterns). -/
theorem check_E03 : (ZData.ofMatrix E03).check 2 (96055 / 100000) = true := by native_decide

/-- `C₈` (`E04`): `≤ 0.90881` (maximum 0.79889619). -/
theorem check_E04 : (ZData.ofMatrix E04).check 2 (90881 / 100000) = true := by native_decide

/-- `θ(3,3,3,3)` (`E06`): `≤ 0.90881` (maximum 0.86409368). -/
theorem check_E06 : (ZData.ofMatrix E06).check 2 (90881 / 100000) = true := by native_decide

/-- `E07`: `≤ 0.90881` (maximum 0.83628802). -/
theorem check_E07 : (ZData.ofMatrix E07).check 2 (90881 / 100000) = true := by native_decide

/-- `E08` (degrees 4322222221): `≤ 0.90881` (maximum 0.90880127, the largest among these). -/
theorem check_E08 : (ZData.ofMatrix E08).check 2 (90881 / 100000) = true := by native_decide

/-- `E09`: `≤ 0.90881` (maximum 0.84588517). -/
theorem check_E09 : (ZData.ofMatrix E09).check 2 (90881 / 100000) = true := by native_decide

/-- `E10`: `≤ 0.90881` (maximum 0.81498772). -/
theorem check_E10 : (ZData.ofMatrix E10).check 2 (90881 / 100000) = true := by native_decide

/-- `E11`: `≤ 0.90881` (maximum 0.83748561). -/
theorem check_E11 : (ZData.ofMatrix E11).check 2 (90881 / 100000) = true := by native_decide

/-- `E12`: `≤ 0.90881` (maximum 0.83529302). -/
theorem check_E12 : (ZData.ofMatrix E12).check 2 (90881 / 100000) = true := by native_decide

/-- `E13`: `≤ 0.90881` (maximum 0.83406761). -/
theorem check_E13 : (ZData.ofMatrix E13).check 2 (90881 / 100000) = true := by native_decide

/-- `E14`: `≤ 0.90881` (maximum 0.83406761). -/
theorem check_E14 : (ZData.ofMatrix E14).check 2 (90881 / 100000) = true := by native_decide

/-- `E15`: `≤ 0.90881` (maximum 0.80764769). -/
theorem check_E15 : (ZData.ofMatrix E15).check 2 (90881 / 100000) = true := by native_decide

/-! ### The P4\* gadget bounds -/

/-- **P4\*, `Z = C₆`** (cuts of 2 or 3 edges, at most three outside endpoints): every pattern has
real gadget value `≤ 0.97416`. -/
theorem cutGadget_C6 :
    ∀ p ∈ (ZData.ofMatrix E02).patterns 3, (ZData.ofMatrix E02).gadgetVal p ≤ 0.97416 := by
  intro p hp
  have := (ZData.ofMatrix E02).gadget_le_of_check check_E02 p hp
  calc _ ≤ ((97416 / 100000 : ℚ) : ℝ) := this
    _ = 0.97416 := by norm_num

/-- **P4\*, `Z = θ(3,3,3)`** (at most two outside endpoints): gadget value `≤ 0.96055`. -/
theorem cutGadget_theta :
    ∀ p ∈ (ZData.ofMatrix E03).patterns 2, (ZData.ofMatrix E03).gadgetVal p ≤ 0.96055 := by
  intro p hp
  have := (ZData.ofMatrix E03).gadget_le_of_check check_E03 p hp
  calc _ ≤ ((96055 / 100000 : ℚ) : ℝ) := this
    _ = 0.96055 := by norm_num

/-- The members other than `K₂`, `M₈` (excluded from P4\*), `C₆` and `θ(3,3,3)`. -/
def otherMembers : List ZData :=
  [ZData.ofMatrix E04, ZData.ofMatrix E06, ZData.ofMatrix E07, ZData.ofMatrix E08,
    ZData.ofMatrix E09, ZData.ofMatrix E10, ZData.ofMatrix E11, ZData.ofMatrix E12,
    ZData.ofMatrix E13, ZData.ofMatrix E14, ZData.ofMatrix E15]

/-- **P4\*, every other member** (at most two outside endpoints): gadget value `≤ 0.90881`. -/
theorem cutGadget_others :
    ∀ Z ∈ otherMembers, ∀ p ∈ Z.patterns 2, Z.gadgetVal p ≤ 0.90881 := by
  intro Z hZ p hp
  have hc : Z.check 2 (90881 / 100000) = true := by
    simp only [otherMembers, List.mem_cons, List.not_mem_nil, or_false] at hZ
    rcases hZ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact check_E04
    · exact check_E06
    · exact check_E07
    · exact check_E08
    · exact check_E09
    · exact check_E10
    · exact check_E11
    · exact check_E12
    · exact check_E13
    · exact check_E14
    · exact check_E15
  calc _ ≤ ((90881 / 100000 : ℚ) : ℝ) := Z.gadget_le_of_check hc p hp
    _ = 0.90881 := by norm_num

end CutGadget

end ABW
