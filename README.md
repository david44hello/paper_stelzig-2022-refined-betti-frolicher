# Stelzig's (2022) refined Betti and 3-fold problems are solved, and Frölicher non-degeneracy reaches $n-1$

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** 2.04 (Lean 4 formalization branch; preprint `v1.00`: December 7, 2026)  
**Preprint:** Zenodo Concept DOI [`10.5281/zenodo.24952303`](https://doi.org/10.5281/zenodo.24952303) (`v1.00`: [`10.5281/zenodo.24952304`](https://doi.org/10.5281/zenodo.24952304)), Hexagon `2612.00720`  
**MSC 2020:** 32Q55, 53C56, 22E25, 17B30

## Abstract

We resolve Jonas Stelzig's (2022) refined Betti problem in every complex dimension; in complex dimension three, we determine the integral universal ring of cohomological invariants and prove Stelzig's Chern–Hirzebruch–Riemann–Roch conjecture; and we attain the exact maximal Frölicher non-degeneracy ceiling $r(n) = n-1$ in every odd complex dimension $n \ge 3$ and every complex dimension $3 \le n \le 6$. Previously, universal linear relations among refined Betti numbers were open in all even dimensions $n \ge 4$, the integral threefold theory was blocked by a single missing differential $d_2^{0,1}$, and the best global lower bound on $r(n)$ lagged a factor of four behind the ceiling $n-1$.

First, in every even complex dimension $n = 2m+2 \ge 4$, we construct an explicit $3$-step integer nilmanifold $N_{2m+2}$ carrying a unique nonzero de Rham $(n-1)$-class representable simultaneously by a holomorphic and an antiholomorphic form ($b_{2m+1}^{2m+1,2m+1} = 1$). This proves $\mathrm{RB}_* = \mathrm{RB}_*^{\mathrm{form}}$ in all dimensions, answers Stelzig's question on four-dimensional nilmanifolds, and yields the corresponding integral class in $\mathcal{U}_4$. Second, on an explicit Beltrami-twisted unimodular solvmanifold $X_3$, a quadratic-norm Diophantine contraction homotopy computes the full infinite-dimensional double complex up to $E_1$-isomorphism. This realizes the missing extremal differential $d_2^{0,1} \neq 0$ (alongside $d_2^{0,2} \neq 0$), establishes $\mathcal{U}_3 = \mathcal{U}_3^{\mathrm{form}}$ over $\mathbb{Z}$, and proves Stelzig's dimension-three Chern–Hirzebruch–Riemann–Roch conjecture. Third, an explicit family of $\mathrm{SL}(2,\mathbb{Z})^k$ solvmanifolds $M_{2k+1}$ realizes both extremal page-$E_{2k}$ differentials, proving $r(n) = n-1$ for every odd $n \ge 3$ and $r(n) \ge n-2$ for every even $n \ge 8$. In low dimensions $n = 4, 5, 6$, explicit integer nilmanifolds $Y_4$, $P_5$, and $P_6$ establish $r(4) = 3$, $r(5) = 4$, and $r(6) = 5$ (via a direct weight-graded computation for $Y_4$ and an elementary Stokes-duality criterion for $P_5$ and $P_6$), lowering the minimal known dimension for $d_3^{0,3} \neq 0$ from five to the theoretical minimum four. Finally, we prove uniform all-page ambient-dimension upper bounds for edge differentials $d_r^{0,r-1} \neq 0$ — compressing Bigalke and Rollenske's $2$-step nilmanifold bound from $4r-2$ to $3r-2$ for every $r \ge 3$ — and establish five structural obstructions delineating the remaining frontier.

## Lean 4 Formalization

This branch contains the unconditional Lean `v4.35.0` / Mathlib formalization (`StelzigBetti`) of the algebraic, Diophantine, cohomological, and Fourier-mode core of all 13 numbered results in the paper (`Lemmas 2.1, 2.2, 5.1`, `Proposition 1.1`, `Theorems 1–6` and `6.1–6.3`; the paper's compact-manifold and universal-ring deductions via classical external geometric theorems lie outside Lean, as documented in [`lean/formalization.yaml`](lean/formalization.yaml)), verified with zero `sorry`, zero custom assumptions (standard `[propext, Classical.choice, Quot.sound]` only), zero `native_decide`, zero `maxHeartbeats` overrides, and zero compiler warnings. The standalone Comparator target [`lean/RegistryChallenge.lean`](lean/RegistryChallenge.lean) compares six flagship exterior-DGA and Fourier-mode theorems (including Parts (1b) and (4) of Theorem 6; Parts (1a), (2A/2B), and (3) live in `StelzigBetti.Paper.Statements`).

- [`lean/`](lean/) — Complete Lean 4 library (`StelzigBetti`), standalone 6-theorem Mathlib-only registry pair (`RegistryChallenge.lean` / `RegistrySolution.lean`), verification scripts (`scripts/check.sh`, `scripts/audit.py`, `scripts/kernel_replay.sh`), [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), [`lean/AUDIT_NOTES.md`](lean/AUDIT_NOTES.md), [`lean/AUDIT.md`](lean/AUDIT.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`lean/formalization.yaml`](lean/formalization.yaml).
- [`comparator/`](comparator/) — Full 13-theorem comparator challenge package (`Challenge.lean`, `comparator.json`, `lakefile.toml`, `README.md`).

Note: The preprint source files (`v1.00`) live on the `main` branch and at tag `v1.00` (and on Zenodo `10.5281/zenodo.24952303`); this branch contains only the Apache-2.0 formalization and repository metadata.

## Rights

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
