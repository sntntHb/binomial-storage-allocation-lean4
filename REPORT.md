# FORM-22041: Binomial Model of Distributed Storage Allocation

## Target Paper & Source Verification

- **Paper:** Noga Alon, Peter Frankl, Hao Huang, Vojtěch Rödl, Andrzej Ruciński, and Benny Sudakov, *"Large matchings in uniform hypergraphs and the conjectures of Erdős and Samuels"*, `arXiv:1107.1219` [math.CO], *J. Combin. Theory Ser. A* 119(6), 2012, pp. 1200–1215.
- **Target Open Question:** Section 6 (Concluding Remarks, Bullet 3), referencing Leong–Dimakis–Ho (`arXiv:1011.5287`, *IEEE Trans. Info. Theory* 58(7), 2012):
  > "In [Leong–Dimakis–Ho], the set of accessed nodes, $R$, is given by taking each node randomly and independently with probability $p$. It would be interesting to see if our techniques can be applied to study this binomial model too."

## Literature Audit Through December 2026

Every conjecture and open question in `arXiv:1107.1219` was audited against the literature through December 2026:

1. **Conjecture 2.1 (Samuels' Conjecture):** **Resolved** by Zhi Ling (Aug 2026, `arXiv:2608.18392`), which simultaneously resolves Feige's conjecture. Excluded.
2. **Conjecture 1.2** — asymptotic $f_d(k,n)$: **Resolved** by combining `arXiv:1107.1219` (Proposition 1.1 & Theorem 2.1) with Ling (2026). Excluded.
3. **Conjecture 1.1** — asymptotic $m_d(k,n)$: **Resolved** by combining `arXiv:1107.1219` (Theorem 1.1) with Conjecture 1.2; moreover, exact $m_d(k,n)$ for all fixed $k \ge 3$, $1 \le d \le k-1$, and large $n \in k\mathbb{N}$ was proved by Han–Lu–Wang–Yuan (Aug 2026). Excluded.
4. **Conjecture 1.3 (Erdős Matching Conjecture):** Resolved for $k=2$ (Erdős–Gallai 1959), $k=3$ (Frankl 2017), $k=4$ with $s \ge 6004, n \ge 4s+4$ (Hou–Hu–Liu 2026, `arXiv:2605.26060`), $n \ge \frac{5}{3}sk - \frac{2}{3}s$ for large $s$ (Frankl–Kupavskii 2022), and $n \le (s+1)(k + \frac{1}{100k})$ for large $s$ (Kolupaev–Kupavskii 2022). Still open in intermediate regimes for $k \ge 5$ and small $s$ for $k=4$.
5. **Conjecture 1.4 (Fractional Erdős Matching Conjecture):** Asymptotic form for $x \le \frac{1}{l+1}$ follows from `arXiv:1107.1219` Theorem 2.1 + Ling (2026); exact form for $l=2, 3$ follows from $f_0^s \le m_0^s$. Still open for $x \in (\frac{1}{l+1}, \frac{1}{l})$ ($l \ge 5$) and exact values for $l \ge 4$.
6. **Section 5 & Concluding Remarks Bullet 3 (Binomial Distributed Storage Allocation):** In Leong–Dimakis–Ho (2012, Corollary 1), global optimality of minimal spreading (uncoded replication $x_1 = \dots = x_T = 1$, $x_{T+1} = \dots = x_n = 0$ among *all* symmetric and non-symmetric allocations) was proved only for $p \le \frac{2}{(n - \lfloor T \rfloor)^2}$, a bound that vanishes as $O(1/n^2)$ as $n \to \infty$. Obtaining an $n$-independent optimal-order threshold for global optimality of minimal spreading in the binomial model remained open.

## Main Results Resolved & Formalized

In `BinomialStorage.lean` (standalone pure Lean 4 `v4.36.0`, `Init`-only, 2,277 lines), we prove the following theorems completely from first principles over exact rationals `Q`:

1. **`probGe_eq_subsetSum` (First-Principles Model Equivalence):**
   The recursive probability functional `probGe p thr xs` equals the explicit sum over all $2^n$ access masks $R \subseteq \{0, \dots, n-1\}$:

$$
\Pr_p\left(\sum_{i \in R} x_i \ge \mathrm{thr}\right) = \sum_{\substack{R \subseteq \{0, \dots, n-1\} \\ \sum_{i \in R} x_i \ge \mathrm{thr}}} p^{|R|}(1 - p)^{n - |R|}.
$$

2. **`minimal_spreading_attains` (Exact Attainment):**
   For every integer budget $T \ge 1$, every $n \ge T$, and every $p \in \mathbb{Q}$, the minimal spreading allocation $x^{\min} = (\underbrace{1, \dots, 1}_{T}, \underbrace{0, \dots, 0}_{n-T})$ has total budget $T$ and achieves recovery probability exactly $1 - (1 - p)^T$.

3. **`minimal_spreading_optimal_T1` (Full-Range Global Optimality for $T = 1$):**
   For $T = 1$, all $n \ge 1$, all $p \in [0, 1]$, and all nonnegative allocations $x_1, \dots, x_n \ge 0$ with $\sum_{i=1}^n x_i \le 1$,

$$
\Pr_p\left(\sum_{i \in R} x_i \ge 1\right) \le p = 1 - (1 - p)^1.
$$

4. **`minimal_spreading_optimal` (Optimal-Order $n$-Independent Global Optimality for All $T \ge 1$):**
   For every integer budget $T \ge 1$, every $n \ge T$ (completely independent of $n$), every rational access probability $p \in [0, \frac{1}{4T}]$, and **every** (symmetric or non-symmetric) nonnegative allocation $x_1, \dots, x_n \ge 0$ with $\sum_{i=1}^n x_i \le T$,

$$
\Pr_p\left(\sum_{i \in R} x_i \ge 1\right) \le 1 - (1 - p)^T.
$$

   *Proof overview (elementary, zero external probability black boxes):*
   - Cap weights at $1$ (`capOne_probGe`) and sort descending (`sortDesc_probGe`), preserving recovery probability and non-increasing budget.
   - Partition into the $T$ largest weights $A$ and remaining weights $B$. If $\sum B < 1$, recovery requires at least one node in $A$, giving $\le 1 - (1 - p)^T$ for all $p \in [0, 1]$.
   - If $T_B := \sum B \ge 1$, let $a_{\min} = \min(A)$ and $y_{\max} = 1 - a_{\min} > 0$. By an exact decomposition over $A$ (`probGe_decomp`), it suffices to show $(1 - p)\Pr_p(S_B \ge 1) \le p \sum_{a \in A} \Pr_p(S_B < 1 - a)$.
   - Counting elements of $A$ with $2T(1 - a) \ge T_B$ (`counting_bound`) and applying Markov's inequality (`failSum_lower_bound`) yields $2 y_{\max} \sum_{a \in A} \Pr_p(S_B < 1 - a) \ge T_B(1 - 2Tp)$.
   - A leave-one-out second-order peeling Markov inequality (`probGe_peel`, `probGe_second_order`) yields $y_{\max} \Pr_p(S_B \ge 1) \le p^2 T_B^2$.
   - Comparing the two bounds cancels $T_B / y_{\max} > 0$ identically and closes whenever $4 T p \le 1$.

5. **`minimal_spreading_fails_above_threshold` (Sharp Asymptotic Converse):**
   For every integer $T \ge 2$ and every rational $p \in (\frac{1}{T}, 1)$, there exists $k \ge 1$ such that the uniform allocation of weight $1/k$ across $n = kT$ nodes has total budget $T$ and achieves recovery probability strictly greater than $1 - (1 - p)^T$. Proved from first principles via the exact binomial variance identity `binExp_var` and Chebyshev's inequality `binExp_chebyshev`. This establishes that the $\Theta(1/T)$ scaling of Theorem `minimal_spreading_optimal` is sharp up to the constant factor $4$.

## Formal Verification & Axiom Audit

- **Compiler:** Lean 4 `v4.36.0` (standalone `Init`-only, zero external imports, zero errors, zero warnings).
- **Axioms verified via `#print axioms`:**
  - `BinomialStorage.probGe_eq_subsetSum`: `[propext, Quot.sound]`
  - `BinomialStorage.minimal_spreading_attains`: `[propext, Quot.sound]`
  - `BinomialStorage.minimal_spreading_optimal_T1`: `[propext, Classical.choice, Quot.sound]`
  - `BinomialStorage.minimal_spreading_optimal`: `[propext, Classical.choice, Quot.sound]`
  - `BinomialStorage.minimal_spreading_fails_above_threshold`: `[propext, Classical.choice, Quot.sound]`
- **Independent Python Verification:** `verify_all.py` (stdlib-only) passes all 6 exact rational test suites and hygiene checks.
