# Binomial Distributed Storage Allocation: Optimal-Order $\Theta(1/T)$ Threshold in Lean 4 (`arXiv:1107.1219`)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0_(Init--only)-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4817](https://img.shields.io/badge/unsolved--science-PR_%234817-brightgreen)](https://github.com/Okidoki9903/unsolved-science/pull/4817)
[![Verify Lean 4](https://github.com/sntntHb/binomial-storage-allocation-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/binomial-storage-allocation-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25076066.svg)](https://doi.org/10.5281/zenodo.25076066)

Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) first-principles resolution of the open question from Section 6 (Concluding Remarks, Bullet 3) of Noga Alon, Peter Frankl, Hao Huang, Vojtěch Rödl, Andrzej Ruciński, and Benny Sudakov, *Large matchings in uniform hypergraphs and the conjectures of Erdős and Samuels* (`arXiv:1107.1219`, *JCTA* 2012; `FORM-22041`), on the **binomial model of distributed storage allocation**.

## Main Results

1. **Exact Subset-Sum Equivalence & Minimal Spreading Attainment (`probGe_eq_subsetSum`, `minimal_spreading_attains`):** Proves `probGe p thr xs` equals the explicit sum over all $2^n$ access masks and that minimal spreading achieves recovery probability $1 - (1 - p)^T$.
2. **Full-Range Global Optimality for $T = 1$ (`minimal_spreading_optimal_T1`):** For $T = 1$, all $n \ge 1$, and all $p \in [0, 1]$, minimal spreading is globally optimal among all nonnegative allocations with budget $\le 1$.
3. **Optimal-Order $n$-Independent Global Optimality (`minimal_spreading_optimal`):** For every integer budget $T \ge 1$, every $n \ge T$ (completely independent of $n$, improving Leong–Dimakis–Ho's $O(1/n^2)$ threshold), every $p \in [0, \frac{1}{4T}]$, and **every** (symmetric or non-symmetric) nonnegative allocation with $\sum x_i \le T$:

$$
\Pr_p\left(\sum_{i \in R} x_i \ge 1\right) \le 1 - (1 - p)^T.
$$

4. **Sharp Asymptotic Converse (`minimal_spreading_fails_above_threshold`):** For every integer $T \ge 2$ and every $p \in (\frac{1}{T}, 1)$, there exists $k \ge 1$ such that the uniform allocation of weight $1/k$ on $n = kT$ nodes strictly beats $1 - (1 - p)^T$ (proved from first principles via exact binomial variance and Chebyshev's inequality), showing the $\Theta(1/T)$ scaling is sharp up to the constant factor $4$.

## Files

- [`BinomialStorage.lean`](BinomialStorage.lean) — 2,277-line standalone pure Lean 4 (`Init`-only) formalization (all 5 main theorems audited to `[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]`).
- [`verify_all.py`](verify_all.py) — portable stdlib-only exact rational verifier checking all 6 test suites.
- [`REPORT.md`](REPORT.md) — full literature audit (through Dec 2026), proof overview, and axiom audit.

## Verification

```bash
lean BinomialStorage.lean
python3 verify_all.py
```
