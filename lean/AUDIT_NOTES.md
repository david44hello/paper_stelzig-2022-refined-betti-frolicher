# Audit Notes (`StelzigBetti`)

This document records the verification standards, design decisions, and boundary disclosures for the `StelzigBetti` Lean `v4.35.0` formalization.

## 1. Hygiene & Kernel Guarantees

- **Toolchain:** `leanprover/lean4:v4.35.0` with `mathlib4` pinned to `v4.35.0`.
- **Module & Import Hygiene:** Every Lean file carries the 4-line Apache-2.0 header and `module` on line 5; zero bare `import Mathlib` statements; all imports are targeted `Mathlib.*` modules.
- **Zero Shortcuts:** Zero `sorry` (outside the frozen challenge scaffolds `RegistryChallenge.lean` and `comparator/Challenge.lean`), zero custom foundational declarations, zero `native_decide` (all finite exterior-algebra and rank-table certificates are checked by the standard Lean kernel via `decide`), zero `maxHeartbeats` overrides (all modules compile within the default `200,000` heartbeats), and zero compiler warnings.
- **Permitted Foundational Principles:** Every exported theorem in `StelzigBetti` and `RegistrySolution` depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`, verified by `scripts/kernel_replay.sh` and `scripts/audit.py`.

## 2. Notable Proof Engineering Choices

- **Kernel-Checked Sparse Exterior Algebra (`ZForm`, `GIForm`):** Exact bitmask representations over `ℤ` and `ℤ[i]` with complete soundness bridges to `BidegForm n` verify `Y_4`, `P_5`, `P_6` (Appendix A 61+41 terms via 11-term chunked `decide` staying well below default `maxRecDepth = 512`), and all 108 exact `E_1`, `d_1`-rank, and Betti table entries of `N_4` and `K_4` using polymorphic rank-nullity + sparse dual-functional certificates (`LinearIndependent` via `giCheckDuals`, zero spanning proofs).
- **Coordinate-Free Structural Obstructions (Theorem 6):**
  - Part (1a) proves product vanishing directly on `BidegForm (k + m)` via slant products (`slantRight`/`slantLeft`) + `HasTopCornerPositivity` + finite-dimensional dual separation, without assuming abstract zigzag Künneth machinery.
  - Part (2A) proves the 2-step 8D Type (A) obstruction via the global exterior-algebra identity `ū ∧ (u ∧ E) - ᾱ ∧ (α ∧ E) + (α ∧ u) ∧ Ē = (α ∧ A) ∧ (ᾱ ∧ ū)`, requiring zero coordinate changes.
  - Part (2B) proves Type (B) via skew-Hermitian reduction and direct elimination of `(B_2, B_3)` without basis changes.
  - Part (4) proves the `SL(6, ℤ)` Galois obstruction via Gauss's lemma (`|Q.coeff 0| = 1` for monic `ℚ`-divisors of `A₁.charpoly`), `gcd` contradiction in the repeated-exponent case, and Galois norm-rigidity on `w = u^g` in the splitting field `IntermediateField.adjoin ℚ (PQ.rootSet ℂ)` in the distinct-exponent case.

## 3. Analytic Assembly & Classical Literature Bridge Disclosure

All 13 numbered paper theorems are proved 100% unconditionally in their exact algebraic / double-complex / per-mode Fourier / Diophantine / Galois formulations. Passing from these formally verified results to smooth compact complex manifolds relies on two separate ingredients outside Lean, both explicitly recorded in [`formalization.yaml`](formalization.yaml) and [`WHAT_TO_READ.md`](WHAT_TO_READ.md): (i) on $X_3$ (Theorem 2), the paper's analytic step constructing mode contractions with sufficient bounds to assemble them on rapidly decreasing Fourier coefficients of the full smooth Dolbeault complex; and (ii) standard external geometric theorems from differential and complex geometry (Malcev 1949; Newlander–Nirenberg 1957; Nomizu 1954 / Hattori 1960 / Haar averaging; Hodge–Riemann bilinear relations on SKT 4-folds; LUV 2023 strongly non-nilpotent 8D classification).
