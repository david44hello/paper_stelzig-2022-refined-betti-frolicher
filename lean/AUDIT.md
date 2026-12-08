# Kernel axiom audit

Lean reported dependencies for 13 distinct declarations in 13 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 3.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `StelzigBetti.lem_2_1_haar_retract` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `StelzigBetti.lem_2_2_pure_stokes` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `StelzigBetti.lem_5_1_exact_support` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `StelzigBetti.prop_1_1_u4_lift` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `StelzigBetti.thm_1_refined_betti_all_even` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `StelzigBetti.thm_2_dim3_universal_ring` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `StelzigBetti.thm_3_odd_extremal_all_k` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `StelzigBetti.thm_4_low_dim_nilmanifolds` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `StelzigBetti.thm_5_all_r_edge_bounds` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `StelzigBetti.thm_6_1_Y4` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `StelzigBetti.thm_6_2_P5` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `StelzigBetti.thm_6_3_P6` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `StelzigBetti.thm_6_structural_obstructions` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
