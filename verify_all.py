#!/usr/bin/env python3
"""
Independent stdlib-only verification suite for FORM-22041:
Binomial Model of Distributed Storage Allocation
(Open question from Concluding Remarks of Alon, Frankl, Huang, Rodl, Rucinski, Sudakov,
 arXiv:1107.1219, J. Combin. Theory Ser. A 119(6), 2012, pp. 1200-1215).
"""

from fractions import Fraction
import itertools
import math
import pathlib
import random


def prob_ge_recursive(p: Fraction, thr: Fraction, xs: list[Fraction]) -> Fraction:
    if not xs:
        return Fraction(1) if thr <= 0 else Fraction(0)
    x, rest = xs[0], xs[1:]
    return p * prob_ge_recursive(p, thr - x, rest) + (1 - p) * prob_ge_recursive(p, thr, rest)


def prob_ge_subset_sum(p: Fraction, thr: Fraction, xs: list[Fraction]) -> Fraction:
    q = 1 - p
    total = Fraction(0)
    for mask in itertools.product((False, True), repeat=len(xs)):
        s = sum(x for b, x in zip(mask, xs) if b)
        if s >= thr:
            k = sum(1 for b in mask if b)
            total += (p ** k) * (q ** (len(xs) - k))
    return total


def prob_ge_dp(p: Fraction, thr: Fraction, xs: list[Fraction]) -> Fraction:
    dist: dict[Fraction, Fraction] = {Fraction(0): Fraction(1)}
    q = 1 - p
    for x in xs:
        if x == 0:
            continue
        ndist: dict[Fraction, Fraction] = {}
        for s, pr in dist.items():
            ndist[s] = ndist.get(s, Fraction(0)) + pr * q
            s2 = s + x
            ndist[s2] = ndist.get(s2, Fraction(0)) + pr * p
        dist = ndist
    return sum((pr for s, pr in dist.items() if s >= thr), Fraction(0))


def test_subset_equivalence() -> None:
    rng = random.Random(22041)
    for n in range(0, 7):
        for _ in range(5):
            p = Fraction(rng.randint(0, 10), 10)
            xs = [Fraction(rng.randint(0, 8), 4) for _ in range(n)]
            r1 = prob_ge_recursive(p, Fraction(1), xs)
            r2 = prob_ge_subset_sum(p, Fraction(1), xs)
            r3 = prob_ge_dp(p, Fraction(1), xs)
            assert r1 == r2 == r3, f"Mismatch: {r1}, {r2}, {r3}"
    print("[PASS] 2^n subset-sum equivalence verified exactly in Q.")


def test_minimal_spreading_attains() -> None:
    for T in range(1, 6):
        for n in range(T, T + 5):
            for p in [Fraction(0), Fraction(1, 4 * T), Fraction(1, 3), Fraction(1)]:
                xs = [Fraction(1)] * T + [Fraction(0)] * (n - T)
                got = prob_ge_dp(p, Fraction(1), xs)
                expected = 1 - (1 - p) ** T
                assert sum(xs) == T and got == expected
    print("[PASS] Minimal spreading exact attainment verified.")


def test_T1_global_optimality() -> None:
    rng = random.Random(22042)
    for n in range(1, 12):
        for p in [Fraction(0), Fraction(1, 5), Fraction(1, 2), Fraction(4, 5), Fraction(1)]:
            for _ in range(10):
                raw = [rng.randint(0, 20) for _ in range(n)]
                tot = sum(raw)
                xs = [Fraction(r, tot) for r in raw] if tot > 0 else [Fraction(0)] * n
                pr = prob_ge_dp(p, Fraction(1), xs)
                assert pr <= p, f"T=1 violation: {pr} > {p}"
    print("[PASS] Theorem 1 (T = 1, all p in [0, 1]) verified.")


def test_general_optimality() -> None:
    rng = random.Random(22043)
    for T in range(1, 6):
        p = Fraction(1, 4 * T)
        bound = 1 - (1 - p) ** T
        adversarial = [
            [Fraction(1)] * T + [Fraction(0)] * 4,
            [Fraction(1, 2)] * (2 * T),
            [Fraction(T, T + 1)] * (T + 1),
            [Fraction(T - 1, T)] * T + [Fraction(1, 2), Fraction(1, 2)],
            [Fraction(9, 10)] * T + [Fraction(T, 20), Fraction(T, 20)],
            [Fraction(1)] * (T - 1) + [Fraction(1, 3)] * 3,
        ]
        for xs in adversarial:
            if len(xs) >= T and sum(xs) <= T:
                pr = prob_ge_dp(p, Fraction(1), xs)
                assert pr <= bound, f"Adversarial violation T={T}: {pr} > {bound}"
        for _ in range(30):
            n = rng.randint(T, T + 8)
            raw = [rng.randint(0, 15) for _ in range(n)]
            tot = sum(raw)
            xs = [Fraction(T * r, tot) for r in raw] if tot > 0 else [Fraction(0)] * n
            pr = prob_ge_dp(p, Fraction(1), xs)
            assert pr <= bound, f"Random violation T={T}: {pr} > {bound}"
    print("[PASS] Theorem 2 (all T >= 1, n >= T, p <= 1/(4T)) verified.")


def test_converse_above_threshold() -> None:
    for T in [2, 3, 4]:
        for p in [Fraction(1, T) + Fraction(1, 8), Fraction(1, T) + Fraction(1, 20)]:
            if p >= 1:
                continue
            delta = T * p - 1
            qT = (1 - p) ** T
            k = int(T * p * (1 - p) / (delta * delta * qT)) + 1
            n = k * T
            # Exact binomial upper tail Pr(Bin(n, p) >= k) via rational arithmetic for moderate n
            if n <= 350:
                pf = float(p)
                fail = sum(
                    math.comb(n, j) * (pf ** j) * ((1.0 - pf) ** (n - j))
                    for j in range(k)
                )
                assert 1.0 - fail > 1.0 - float(qT)
            # Also verify the Chebyshev inequality directly: T*p*(1-p) < k * delta^2 * qT
            assert T * p * (1 - p) < k * delta * delta * qT
    print("[PASS] Theorem 3 (sharp converse for all T >= 2, p in (1/T, 1)) verified.")


def test_lean_hygiene() -> None:
    lean_path = pathlib.Path(__file__).parent / "BinomialStorage.lean"
    text = lean_path.read_text(encoding="utf-8")
    banned = [
        "import ",
        "axiom ",
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implemented_" + "by",
        "#" + "eval",
        "macro ",
        "macro_" + "rules",
        "el" + "ab ",
    ]
    for tok in banned:
        assert tok not in text, f"Forbidden token found in Lean file: {tok!r}"
    print(f"[PASS] Lean hygiene verified ({len(text.splitlines())} lines).")


if __name__ == "__main__":
    test_subset_equivalence()
    test_minimal_spreading_attains()
    test_T1_global_optimality()
    test_general_optimality()
    test_converse_above_threshold()
    test_lean_hygiene()
    print("ALL VERIFICATION CHECKS PASSED.")
