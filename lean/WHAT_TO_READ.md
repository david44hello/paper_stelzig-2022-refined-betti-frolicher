# What to Read (`StelzigBetti`)

A concise reader's map of the Lean 4 formalization of *Stelzig's (2022) refined Betti and 3-fold problems are solved, and Frölicher non-degeneracy reaches $n - 1$* (`v1.00`).

## 1. Start Here: Frozen Statements & Comparator Interfaces

| File | Role |
|---|---|
| [`RegistryChallenge.lean`](RegistryChallenge.lean) | Standalone Mathlib-only 6-theorem challenge (pure term-mode, zero library imports) |
| [`RegistrySolution.lean`](RegistrySolution.lean) | Proved standalone solution matching `RegistryChallenge.lean` verbatim |
| [`StelzigBetti/Paper/Statements.lean`](StelzigBetti/Paper/Statements.lean) | All 13 numbered paper results mapped 1-to-1 to proved Lean theorems |
| [`../comparator/Challenge.lean`](../comparator/Challenge.lean) | Frozen 13-theorem comparator challenge |
| [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) | Paper-claim to Lean-declaration mapping with exact line numbers |
| [`formalization.yaml`](formalization.yaml) | Formalization metadata, MSC 2020 tags, and verified background DOIs |

## 2. Core Definitions (Pure Term-Mode)

- [`StelzigBetti/Defs/ExteriorAlgebra.lean`](StelzigBetti/Defs/ExteriorAlgebra.lean): Sparse complex exterior algebra `BidegForm n`, `wedge`, `conjForm`, `bidegProj`, `extDeriv`, `twistedExtDeriv`, `del`, `delBar`, `IsIntegrableDGA`, `HasGaussianIntStruct`, `IsNilpotentStep`, `IsUnimodularDGA`.
- [`StelzigBetti/Defs/DoubleComplex.lean`](StelzigBetti/Defs/DoubleComplex.lean): Abstract `BoundedDoubleComplex n`, Hodge filtration `hodgeFilt`, Frölicher nonvanishing (`FrolicherDiffNonzero`, `FrolicherDiffNonzeroForm`), retractions (`Retract`), Stokes structures (`StokesStructure`, `IsPureStokesCertificate`), corner refined Betti predicates (`HasCornerRefinedBettiOne`, `HasCornerRefinedBettiZero`), and exact `E_1`/`d_1`/`d_2`/Betti dimension predicates.
- [`StelzigBetti/Defs/Constructions.lean`](StelzigBetti/Defs/Constructions.lean): All explicit Lie DGAs, twisted base-Fourier complexes, obstruction families, and the `SL(6, ℤ)` Beltrami-chain polynomial (`dGenN`, `dGenK4`, `dGenX3`/`x3ModeDiff`, `dGenM`/`mOddModeDiff`, `dGenY4`, `dGenP5`, `dGenP6`, `dGenS`, `dGenB`, `dGenProd`, `IsTwoStep8DTypeA/B`, `IsLUVFamilyI/II`, `beltramiChainPoly`).

## 3. Proof Architecture

- **Core Algebraic Engine (`StelzigBetti/Proofs/Core/`):**
  - `ExteriorAlgebraProps.lean`: Associativity, graded commutativity, conjugation, graded Leibniz rule, `d² = 0`, `∂ + ∂̄ = d`, `∂² = ∂̄² = ∂∂̄ + ∂̄∂ = 0`, `twistedExtDeriv`, and canonical `toBoundedDoubleComplex` / `toStokesStructure`.
  - `SparseCert.lean` & `GISparseCert.lean`: Kernel-checked sparse integer (`ℤ`) and Gaussian-integer (`ℤ[i]`) exterior algebra evaluators (`ZForm`, `GIForm`) plus polymorphic rank-nullity + dual-functional linear-algebra certification (`kerIm_delBar_of_check`, `kerIm_extDeriv_of_check`, `hasRankD1_of_check`).
- **Lane 1 Proofs (`StelzigBetti/Proofs/Lane1/`):**
  - `AnalyticTools.lean` → Lemmas 2.1 & 2.2 (`lem_2_1_haar_retract`, `lem_2_2_pure_stokes`).
  - `Thm4LowDim.lean` → Theorems 6.1 (`Y_4`), 6.2 (`P_5`), 6.3 (`P_6`, Appendix A 61+41 terms), and 4.
  - `Thm1RefinedBetti.lean` → Theorem 1 (`N_{2m+4}` for every `m : ℕ`, all even `n = 2m + 4 ≥ 4`).
  - `Prop11Data.lean` + `Prop11U4Lift.lean` → Proposition 1.1 (`N_4`/`K_4`, all 108 exact `E_1`, `d_1`-rank, and Betti table entries).
- **Lane 2 Proofs (`StelzigBetti/Proofs/Lane2/`):**
  - `ExtAlgMap.lean`: Universal exterior-algebra homomorphisms (`extAlgMap`), `orderedWedge`, `wedgeList`, and DGA morphism / bidegree preservation laws shared by `Thm2Dim3X3` and `Thm3OddExtremal`.
  - `Thm2Dim3X3.lean` → Theorem 2 (`X_3` Diophantine bound, base-Fourier contraction, 48-dim `E_1`, `rk d_2^{0,1} = rk d_2^{0,2} = 1`, `d_2 = 0` on `V_{0,±2}`).
  - `Thm3OddExtremal.lean` → Lemma 5.1 & Theorem 3 (`M_{2k+3}` for every `k : ℕ`, all odd `n = 2k + 3 ≥ 3`, both extremal arrows).
  - `Thm5AllRBounds.lean` → Theorem 5 (`S_{n(r)}` for all `r ≥ 2` and 2-step `B_{t+3}` for all `r ≥ 3`).
  - `Thm6Obstructions.lean` → Theorem 6 (product vanishing via slant products, `n = 4` SKT identity, coordinate-free 2-step 8D Types A/B, LUV2023 Families I/II, and `SL(6, ℤ)` Galois obstruction).

## 4. Analytic Assembly & Classical Smooth-Manifold Literature Bridges

The formalization proves 100% of the algebraic, DGA, spectral-sequence, Diophantine, individual Fourier-mode, and Galois-theoretic statements unconditionally inside Lean `v4.35.0`. As noted in [`formalization.yaml`](formalization.yaml), passing from the formalized statements to smooth compact complex manifolds relies on two separate ingredients outside Lean: (i) on $X_3$, the paper's analytic step constructing mode contractions with sufficient bounds to assemble them on rapidly decreasing Fourier coefficients of the full smooth Dolbeault complex (beyond the verified per-mode acyclicity and Diophantine lower bound); and (ii) five standard textbook/literature geometric results (Malcev 1949 lattice existence; Newlander–Nirenberg 1957 integrability; Haar averaging / Nomizu–Hattori direct-summand inclusion; pointwise Hodge–Riemann bilinear relations on SKT 4-folds; and LUV 2023 strongly non-nilpotent 8D classification).
