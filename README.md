# Permanents and determinants of sparse 0-1 matrices: the conjectures of Araújo–Balogh–Wang and Bruhn–Rautenbach

**Srijit Iyer** · preprint dated 1 December 2026 · paper: [`paper/main.pdf`](paper/main.pdf)

This repository contains proofs of two conjectures on sparse 0-1 matrices, both formally verified in Lean 4 with Mathlib.

## Results

- **Permanent: the conjecture of Araújo, Balogh and Wang** (Conjecture 2 in *Maximum determinant and permanent of sparse 0-1 matrices*, Linear Algebra Appl. 645 (2022), [arXiv:2011.01892](https://arxiv.org/abs/2011.01892)).
  - Every C<sub>4</sub>-free bipartite graph with *n* vertices in each class and *e* edges has at most 2<sup>n−e/3</sup>·24<sup>(e−2n)/7</sup> perfect matchings.
  - Equality holds for disjoint unions of 6-cycles and Heawood graphs.
  - In particular, a C<sub>4</sub>-free 0-1 matrix of order *n* with at most 3*n* ones has permanent at most 24<sup>n/7</sup>.
- **Determinant: a conjecture of Bruhn and Rautenbach** (*Maximal determinants of combinatorial matrices*, Linear Algebra Appl. 553 (2018), [arXiv:1711.09935](https://arxiv.org/abs/1711.09935)).
  - |det *A*| ≤ 2<sup>n−e/3</sup>·24<sup>(e−2n)/7</sup> for every 0-1 matrix *A* of order *n* with *e* ones.
  - In particular det *A* ≤ 24<sup>n/7</sup> when *A* has at most 3*n* ones.
- **4-regular case.** pm(*G*) ≤ 1.9679<sup>n</sup> for 4-regular C<sub>4</sub>-free bipartite graphs.

## Verification

- `verification/lean/` formalizes both bounds, with all of their finite checks, in Lean 4.19.0 with Mathlib v4.19.0.
- `verification/perm/`, `verification/det/` and `verification/data/` hold independent Python checks and the exceptional sets.
- See `verification/README.md`.

## Status

This is a preprint and has not been peer reviewed. An arXiv version will follow. Comments and corrections are welcome as GitHub issues.

## AI assistance

This work was developed with substantial help from an AI system (Claude, by Anthropic). The author takes responsibility for the content.

## How to cite

Srijit Iyer, *Permanents and determinants of sparse 0-1 matrices: the conjectures of Araújo–Balogh–Wang and Bruhn–Rautenbach*, preprint (2026), https://github.com/srijitiyer/sparse-01-permanent-determinant
