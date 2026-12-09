# `StelzigBetti` — Lean 4 Formalization

Machine-checked Lean `v4.35.0` formalization of the algebraic, Diophantine, and cohomological core of all 13 numbered results in:

> **Stelzig's (2022) refined Betti and 3-fold problems are solved, and Frölicher non-degeneracy reaches $n - 1$** (`v1.00`, Zenodo `10.5281/zenodo.24952303`, Hexagon `2612.00720`).

## Scope & Unconditionality

- **Algebraic, Diophantine, cohomological, and Fourier-mode core of all 13 / 13 numbered paper results proved unconditionally** (`Lemmas 2.1, 2.2, 5.1`, `Proposition 1.1`, `Theorems 1–6` and `6.1–6.3`; standalone `RegistryChallenge.lean` compares six flagship DGA and Fourier-mode theorems including Theorem 6 Parts (1b) and (4), with Parts (1a), (2A/2B), and (3) in `StelzigBetti.Paper.Statements`), with **zero** custom assumptions (only Lean's standard three foundational principles `[propext, Classical.choice, Quot.sound]`), **zero** `sorry`, **zero** `native_decide`, **zero** `maxHeartbeats` overrides (default 200k everywhere), and **zero** compiler warnings.
- **Standalone 6-theorem registry pair:** [`RegistryChallenge.lean`](RegistryChallenge.lean) (Mathlib-only, pure term-mode, zero library imports) matched verbatim by [`RegistrySolution.lean`](RegistrySolution.lean).
- **Full 13-theorem comparator pair:** [`../comparator/Challenge.lean`](../comparator/Challenge.lean) matched verbatim by [`StelzigBetti.lean`](StelzigBetti.lean) / [`StelzigBetti/Paper/Statements.lean`](StelzigBetti/Paper/Statements.lean).

## Scope of Formalization, Analytic Assembly, & Classical Literature Bridges

Every algebraic, cohomological, spectral-sequence, Diophantine, individual Fourier-mode, exterior-algebra, rank-table, Pure-Stokes, and Galois-theoretic theorem in the paper is formalized end-to-end from first principles on `BidegForm n` and `BoundedDoubleComplex n`. Two separate steps in the paper's smooth-manifold deductions lie outside Lean and are transparently documented in [`formalization.yaml`](formalization.yaml), [`WHAT_TO_READ.md`](WHAT_TO_READ.md), and [`AUDIT_NOTES.md`](AUDIT_NOTES.md):

- **Analytic Fourier-assembly step on $X_3$ (Theorem 2):** Lean proves exact $\bar{\partial}$-acyclicity for each individual nonexceptional Fourier mode and the quadratic-norm Diophantine lower bound; constructing mode contractions with sufficient bounds to assemble them on rapidly decreasing Fourier coefficients to compute the full smooth Dolbeault complex is part of the paper's analytic argument outside Lean.
- **Classical smooth-manifold geometric literature bridges** (not re-proved in Mathlib `v4.35.0`):

1. Malcev's lattice existence theorem (1949) for nilpotent Lie algebras with rational/Gaussian-integer structure constants;
2. Newlander–Nirenberg integrability (1957) connecting zero `(0, 2)`-component of `d` to a complex manifold structure;
3. Haar-averaging / direct-summand inclusion `Λ^{•,•} g* ↪ A^{•,•}(X)` (Nomizu 1954 / Hattori 1960 / Console–Fino / Angella);
4. Pointwise Hodge–Riemann bilinear relations on pluriclosed (SKT) 4-folds (used to interpret the formally proved algebraic identity of Theorem 6(1b));
5. Latorre–Ugarte–Villacampa (2023) classification of strongly non-nilpotent 8D complex nilpotent Lie algebras into Families I & II (used to interpret the formally proved spectral signatures of Theorem 6(3)).

## Build & Verification

```bash
# Full cold build + hygiene audit + kernel replay
bash scripts/check.sh

# Individual targets
lake build StelzigBetti
lake build RegistryChallenge RegistrySolution
python3 -B scripts/audit.py --markdown > AUDIT.md
```

## Rights

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
