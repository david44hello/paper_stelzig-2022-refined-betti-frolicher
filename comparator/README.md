# Comparator Challenge Package (`StelzigBetti`)

This directory holds the full 13-theorem comparator challenge specification for the Lean 4 formalization of:

> **Stelzig's (2022) refined Betti and 3-fold problems are solved, and Frölicher non-degeneracy reaches $n - 1$** (`v1.00`, Zenodo `10.5281/zenodo.24952303`, Hexagon `2612.00720`).

## Contents

- [`Challenge.lean`](Challenge.lean): Frozen statement-only challenge module declaring all 13 numbered paper results (`lem_2_1_haar_retract`, `lem_2_2_pure_stokes`, `thm_1_refined_betti_all_even`, `prop_1_1_u4_lift`, `thm_2_dim3_universal_ring`, `lem_5_1_exact_support`, `thm_3_odd_extremal_all_k`, `thm_6_1_Y4`, `thm_6_2_P5`, `thm_6_3_P6`, `thm_4_low_dim_nilmanifolds`, `thm_5_all_r_edge_bounds`, `thm_6_structural_obstructions`) against `StelzigBetti.Defs.*`.
- [`comparator.json`](comparator.json): Comparator configuration pairing `Challenge` with the proved solution module `StelzigBetti` and restricting permitted foundational principles to `[propext, Classical.choice, Quot.sound]`.
- [`lakefile.toml`](lakefile.toml): Flat-overlay Lake package manifest declaring `mathlib` (`v4.35.0`), `StelzigBetti`, and `Challenge` in a single sandboxed package directory.

## Running the 13-Theorem Comparator

To run `lake comparator` inside its bubblewrap sandbox, overlay `comparator/{Challenge.lean,comparator.json,lakefile.toml}` onto a working copy of `lean/` (which supplies `lean-toolchain`, `lake-manifest.json`, and `StelzigBetti/`) and run `lake comparator` (or `lake comparator --paranoid`) inside that overlaid copy.

## Standalone Registry Pair

The standalone, Mathlib-only 6-theorem registry challenge/solution pair (`RegistryChallenge` vs `RegistrySolution`, with zero library imports in `RegistryChallenge`) lives in [`../lean/RegistryChallenge.lean`](../lean/RegistryChallenge.lean), [`../lean/RegistrySolution.lean`](../lean/RegistrySolution.lean), and [`../lean/comparator.json`](../lean/comparator.json), and runs directly inside `lean/`.

## Rights

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
