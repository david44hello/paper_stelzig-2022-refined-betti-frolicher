/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import StelzigBetti.Defs.Constructions
import StelzigBetti.Proofs.Lane1.AnalyticTools
import StelzigBetti.Proofs.Lane1.Thm1RefinedBetti
import StelzigBetti.Proofs.Lane1.Prop11U4Lift
import StelzigBetti.Proofs.Lane1.Thm4LowDim
import StelzigBetti.Proofs.Lane2.Thm2Dim3X3
import StelzigBetti.Proofs.Lane2.Thm3OddExtremal
import StelzigBetti.Proofs.Lane2.Thm5AllRBounds
import StelzigBetti.Proofs.Lane2.Thm6Obstructions

/-!
# Paper Statement Map: Stelzig's (2022) Refined Betti and 3-Fold Problems & Maximal Frölicher Non-Degeneracy

Maps all 13 numbered results of the paper verbatim (Lemmas 2.1, 2.2, 5.1; Proposition 1.1;
Theorems 1–6 and 6.1–6.3) to 100%-unconditional Lean 4 theorems with zero external hypotheses:
1. `lem_2_1_haar_retract` (Lemma 2.1 — direct summand / retraction Frölicher lifting)
2. `lem_2_2_pure_stokes` (Lemma 2.2 — Pure-Stokes dual certificate for `d_{n-1}^{0,n-1} ≠ 0`)
3. `thm_1_refined_betti_all_even` (Theorem 1 — all-even `N_{2m+4}` with `b_{2m+3}^{2m+3,2m+3} = 1`)
4. `prop_1_1_u4_lift` (Proposition 1.1 — exact `N_4`/`K_4` 256-dim rank tables & `U_4` cancellation)
5. `thm_2_dim3_universal_ring` (Theorem 2 — `X_3` Diophantine & base-Fourier contraction, 48-dim `E_1`, `rk d_2^{0,1} = rk d_2^{0,2} = 1`, `d_2 = 0` on `V_{0,±2}`)
6. `lem_5_1_exact_support` (Lemma 5.1 — exact `(0, 2k+1)`-support lemma on `M_{2k+3}`)
7. `thm_3_odd_extremal_all_k` (Theorem 3 — all-odd `M_{2k+3}` with both `d_{2k+2}^{0,2k+1} ≠ 0` and `d_{2k+2}^{0,2k+2} ≠ 0`)
8. `thm_6_1_Y4` (Theorem 6.1 — 4-step integer nilmanifold `Y_4` with `d_3^{0,3} ≠ 0`)
9. `thm_6_2_P5` (Theorem 6.2 — 3-step integer nilmanifold `P_5` with Pure-Stokes certificate and `d_4^{0,4} ≠ 0`)
10. `thm_6_3_P6` (Theorem 6.3 — 3-step integer nilmanifold `P_6` with Pure-Stokes certificate and `d_5^{0,5} ≠ 0`)
11. `thm_4_low_dim_nilmanifolds` (Theorem 4 — combined minimum-dimension `n = 4, 5, 6` realization & Stokes lift)
12. `thm_5_all_r_edge_bounds` (Theorem 5 — all-`r` edge bounds via `S_{n(r)}` and 2-step `B_{t+3}`)
13. `thm_6_structural_obstructions` (Theorem 6 — product vanishing, SKT identity, 2-step 8D types A/B, LUV Families I/II, and `SL(6, ℤ)` Galois obstruction)
-/

@[expose] public section

namespace StelzigBetti

/-! ### 1. Lemma 2.1 (`lem:haar`): Retraction / Direct-Summand Frölicher Lifting -/

/-- **Lemma 2.1 (Haar-averaging direct summand lemma — algebraic core):**
If a bounded double complex `L` is a double-complex retract of `A` (`P₀ ∘ ι = id`), then
nonvanishing of any Frölicher differential `d_r : E_r^{p,q} → E_r^{p+r, q+1-r}` on `L` lifts
unconditionally to `A`. -/
theorem lem_2_1_haar_retract {n : ℕ} {L A : BoundedDoubleComplex n}
    (R : BoundedDoubleComplex.Retract L A) {r p q : ℕ}
    (hL : L.FrolicherDiffNonzero r p q) :
    A.FrolicherDiffNonzero r p q :=
  lem_2_1_haar_retract_proof R hL

/-! ### 2. Lemma 2.2 (`lem:stokes`): Pure-Stokes Dual Certificate Lemma -/

/-- **Lemma 2.2 (Pure-Stokes dual certificate lemma for `d_{n-1}^{0,n-1} ≠ 0`):**
On any bounded double complex `A` of dimension `n ≥ 3` equipped with a graded product and Stokes
functional `S` (`∫ dα = 0`), if `β ∈ F^0 A^{n-1}` and `ψ ∈ F^1 A^n` satisfy `dβ ∈ A^{n-1, 1}`,
`dψ ∈ A^{n, 1}`, and `∫ ((dβ) ∧ ψ) ≠ 0`, then `d_{n-1} : E_{n-1}^{0,n-1}(A) → E_{n-1}^{n-1,1}(A)`
is nonzero. -/
theorem lem_2_2_pure_stokes {n : ℕ} (hn : 3 ≤ n) {A : BoundedDoubleComplex n}
    (S : BoundedDoubleComplex.StokesStructure A)
    {β ψ : A.Space}
    (hβ : β ∈ A.hodgeFilt 0 (n - 1))
    (hψ : ψ ∈ A.hodgeFilt 1 n)
    (hdβ : A.d β ∈ A.bideg (n - 1) 1)
    (hdψ : A.d ψ ∈ A.bideg n 1)
    (hInt : S.integral (S.mul (A.d β) ψ) ≠ 0) :
    A.FrolicherDiffNonzero (n - 1) 0 (n - 1) :=
  lem_2_2_pure_stokes_proof hn S hβ hψ hdβ hdψ hInt

/-! ### 3. Theorem 1 (`thm:hahs`): Refined Betti Relations in Every Even Dimension -/

/-- **Theorem 1 (Refined Betti relations in every even complex dimension `n = 2m + 4 ≥ 4`):**
For every `m : ℕ` (corresponding to paper parameter `m_paper = m + 1 ≥ 1`, complex dimension
`n = 2m + 4`), the explicit complex Lie DGA `dGenN m` on `N_{2m+4}` is integrable (`d² = 0`,
zero `(0, 2)`-component), `3`-step nilpotent with Gaussian-integer structure constants, and has
exact corner refined Betti number `b_{2m+3}^{2m+3, 2m+3}(N_{2m+4}) = 1` (unique nonzero holomorphic
`(2m+3, 0)`-class cohomologous to an antiholomorphic `(0, 2m+3)`-class). -/
theorem thm_1_refined_betti_all_even (m : ℕ) :
    IsIntegrableDGA (dGenN m) ∧
    HasGaussianIntStruct (dGenN m) ∧
    IsNilpotentStep 3 (dGenN m) ∧
    HasCornerRefinedBettiOne (extDeriv (dGenN m)) :=
  thm_1_refined_betti_all_even_proof m

/-! ### 4. Proposition 1.1 (`prop:u4-lift`): Exact `N_4`/`K_4` Rank Tables & Integral Lift at `n = 4` -/

/-- **Proposition 1.1 (Exact `256`-dimensional rank tables for `N_4` and `K_4`, `E_2 = E_∞`, and
exact even-zigzag cancellation at `n = 4`):**
Both `N_4` (`dGenN 0`) and `K_4` (`dGenK4`, `2`-step integer nilpotent) are integrable, satisfy
`b_3^{3,3}(N_4) = 1` and `b_3^{3,3}(K_4) = 0`, realize the exact `5 × 5` `E_1`-dimension tables,
exact `d_1`-rank tables, and exact Betti vectors of Appendix B, degenerate at `E_2 = E_∞`, and
satisfy the exact even-zigzag multiplicity cancellation
`r_{p,q}(N_4) - r_{p,q}(K_4) = δ_{(p,q),(1,1)} - δ_{(p,q),(0,1)} + δ_{(p,q),(2,3)} - δ_{(p,q),(3,3)}`
(yielding `[N_4]^even - [K_4]^even = Sym_{S_{1,1}^{1,1}}(4) - Sym_{S_{1,1}^{0,1}}(4)`). -/
theorem prop_1_1_u4_lift :
    IsIntegrableDGA dGenK4 ∧
    HasGaussianIntStruct dGenK4 ∧
    IsNilpotentStep 2 dGenK4 ∧
    HasCornerRefinedBettiOne (extDeriv (dGenN 0)) ∧
    HasCornerRefinedBettiZero (extDeriv dGenK4) ∧
    (∀ p q : Fin 5, HasDimE1 (extDeriv (dGenN 0)) p.val q.val (dimE1TableN4 p q)) ∧
    (∀ p : Fin 4, ∀ q : Fin 5, HasRankD1 (extDeriv (dGenN 0)) p.val q.val (rankD1TableN4 p q)) ∧
    (∀ k : Fin 9, HasBetti (extDeriv (dGenN 0)) k.val (bettiTableN4 k)) ∧
    (∀ p q : Fin 5, HasDimE1 (extDeriv dGenK4) p.val q.val (dimE1TableK4 p q)) ∧
    (∀ p : Fin 4, ∀ q : Fin 5, HasRankD1 (extDeriv dGenK4) p.val q.val (rankD1TableK4 p q)) ∧
    (∀ k : Fin 9, HasBetti (extDeriv dGenK4) k.val (bettiTableK4 k)) :=
  prop_1_1_u4_lift_proof

/-! ### 5. Theorem 2 (`thm:dim3`): Beltrami-Twisted Solvmanifold `X_3` & Universal Ring at `n = 3` -/

/-- **Theorem 2 (Complete algebraic & Diophantine `E_1`-reduction and extremal `d_2` arrows on `X_3`):**
For the `3`-dimensional Beltrami-twisted unimodular solvmanifold `X_3`:
1. `dGenX3` is integrable (`d² = 0`, zero `(0, 2)`-component);
2. **Diophantine norm lower bound (Step 2):** for every `(k₁, k₂) ∈ ℤ² \ {(0, 0)}`,
   `|k₁ + k₂ (√5 - 1)/2| ≥ 1 / (|k₁| + 2 |k₂|) > 0`;
3. **Base-Fourier contraction homotopy (Step 3):** for every `(a, b) ∈ ℤ²` with
   `(a, b) ∉ {(0, 0), (0, 2), (0, -2)}`, the mode complex `(BidegForm 3, x3ModeDiff a b)` is
   `∂̄`-acyclic (`HasDimE1 (x3ModeDiff a b) p q 0` for all `p, q ≤ 3`);
4. **Surviving summands `V_{0,0} ⊕ V_{0,2} ⊕ V_{0,-2}` (Step 4):** the `E_1`-dimensions of
   `V_{0,0}`, `V_{0,2}`, `V_{0,-2}` sum to `dimE1TableX3 p q` (total `48`), `d_2 = 0` on
   `V_{0,2}` and `V_{0,-2}` in all bidegrees, and on `V_{0,0}` both extremal arrows have exact
   rank `1`: `rk(d_2 : E_2^{0,1} → E_2^{2,0}) = 1` and `rk(d_2 : E_2^{0,2} → E_2^{2,1}) = 1`. -/
theorem thm_2_dim3_universal_ring :
    IsIntegrableDGA dGenX3 ∧
    (∀ k₁ k₂ : ℤ, (k₁ ≠ 0 ∨ k₂ ≠ 0) →
      (1 : ℝ) / ((|k₁| : ℝ) + 2 * (|k₂| : ℝ)) ≤
        |(k₁ : ℝ) + (k₂ : ℝ) * ((Real.sqrt 5 - 1) / 2)|) ∧
    (∀ a b : ℤ, (a ≠ 0 ∨ (b ≠ 0 ∧ b ≠ 2 ∧ b ≠ -2)) →
      ∀ p q : Fin 4, HasDimE1 (x3ModeDiff a b) p.val q.val 0) ∧
    (∀ p q : Fin 4, ∃ e0 eP eM : ℕ,
      HasDimE1 (x3ModeDiff 0 0) p.val q.val e0 ∧
      HasDimE1 (x3ModeDiff 0 2) p.val q.val eP ∧
      HasDimE1 (x3ModeDiff 0 (-2)) p.val q.val eM ∧
      e0 + eP + eM = dimE1TableX3 p q) ∧
    (∀ p : Fin 2, ∀ q : Fin 3,
      HasRankD2 (x3ModeDiff 0 2) p.val (q.val + 1) 0 ∧
      HasRankD2 (x3ModeDiff 0 (-2)) p.val (q.val + 1) 0) ∧
    HasRankD2 (x3ModeDiff 0 0) 0 1 1 ∧
    HasRankD2 (x3ModeDiff 0 0) 0 2 1 :=
  thm_2_dim3_universal_ring_proof

/-! ### 6. Lemma 5.1 (`lem:support`): Exact `(0, 2k+1)`-Support Lemma on `M_{2k+3}` -/

/-- **Lemma 5.1 (Exact `(0, 2k+1)`-support lemma on `M_{2k+3}`):**
Let `α ∈ Λ^{2k+1}_{fib}` (in the `(θ, θ̄)`-fiber basis `BidegForm (2 * k + 2)`) have
`(0, 2k+1)`-projection in the `(φ, φ̄)`-coframe equal to `κ • φ̄^{2…2k+2}`. If the coefficient
`α (oddFiberBasis k ε)` of `M_ε` vanishes for every `ε : Fin (2 * k + 1) → Bool`, then `κ = 0`. -/
theorem lem_5_1_exact_support (k : ℕ) (α : BidegForm (2 * k + 2)) (κ : ℂ)
    (hDeg : IsTotDeg (2 * k + 1) α)
    (hProj : bidegProj 0 (2 * k + 1) (oddThetaToPhiMap k α) =
      κ • mon ∅ ((Finset.univ.erase (Fin.ofNat (2 * k + 3) 0)).erase (Fin.ofNat (2 * k + 3) 1)))
    (hNoM : ∀ ε : Fin (2 * k + 1) → Bool, α (oddFiberBasis k ε) = 0) :
    κ = 0 :=
  lem_5_1_exact_support_proof k α κ hDeg hProj hNoM

/-! ### 7. Theorem 3 (`thm:odd-extremal`): Both Extremal Arrows in All Odd Dimensions -/

/-- **Theorem 3 (Both extremal page-`2k+2` arrows on `M_{2k+3}` for every `k : ℕ`):**
For every `k : ℕ` (complex dimension `n = 2k + 3 ∈ {3, 5, 7, …}`):
1. The symmetric weights `oddWeightR k` sum to `0` (unimodularity) and `oddBeta k (2 * k + 1) ≠ 0`;
2. `dGenM k` is integrable (`d² = 0`, zero `(0, 2)`-component);
3. On the twisted base-Fourier mode complex `(BidegForm (2 * k + 3), mOddModeDiff k)`, BOTH
   extremal page-`(n - 1)` Frölicher differentials are simultaneously nonvanishing:
   `d_{2k+2} : E_{2k+2}^{0, 2k+1} → E_{2k+2}^{2k+2, 0} ≠ 0` AND
   `d_{2k+2} : E_{2k+2}^{0, 2k+2} → E_{2k+2}^{2k+2, 1} ≠ 0`. -/
theorem thm_3_odd_extremal_all_k (k : ℕ) :
    ((Finset.range (2 * k + 2)).sum fun j => oddWeightR k j) = 0 ∧
    oddBeta k (2 * k + 1) ≠ 0 ∧
    IsIntegrableDGA (dGenM k) ∧
    FrolicherDiffNonzeroForm (mOddModeDiff k) (2 * k + 2) 0 (2 * k + 1) ∧
    FrolicherDiffNonzeroForm (mOddModeDiff k) (2 * k + 2) 0 (2 * k + 2) :=
  thm_3_odd_extremal_all_k_proof k

/-! ### 8–11. Theorems 6.1, 6.2, 6.3, and 4 (`thm:Y4`, `thm:P5`, `thm:P6`, `thm:low-even`) -/

/-- **Theorem 6.1 (Minimum dimension `n = 4`: 4-step integer nilmanifold `Y_4`):**
`dGenY4` is integrable, `4`-step nilpotent with Gaussian-integer structure constants, and
satisfies `d_3 : E_3^{0,3}(Y_4) → E_3^{3,1}(Y_4) ≠ 0`. -/
theorem thm_6_1_Y4 :
    IsIntegrableDGA dGenY4 ∧
    HasGaussianIntStruct dGenY4 ∧
    IsNilpotentStep 4 dGenY4 ∧
    FrolicherDiffNonzeroForm (extDeriv dGenY4) 3 0 3 :=
  thm_6_1_Y4_proof

/-- **Theorem 6.2 (3-step all-ones integer nilmanifold `P_5` at `n = 5`):**
`dGenP5` is integrable, `3`-step nilpotent with Gaussian-integer structure constants, unimodular,
and admits an explicit Pure-Stokes dual certificate `(β, ψ)` proving
`d_4 : E_4^{0,4}(P_5) → E_4^{4,1}(P_5) ≠ 0`. -/
theorem thm_6_2_P5 :
    IsIntegrableDGA dGenP5 ∧
    HasGaussianIntStruct dGenP5 ∧
    IsNilpotentStep 3 dGenP5 ∧
    IsUnimodularDGA dGenP5 ∧
    (∃ β ψ : BidegForm 5, IsPureStokesCertificate (extDeriv dGenP5) β ψ) ∧
    FrolicherDiffNonzeroForm (extDeriv dGenP5) 4 0 4 :=
  thm_6_2_P5_proof

/-- **Theorem 6.3 (Minimum dimension `n = 6`: 3-step integer nilmanifold `P_6`):**
`dGenP6` is integrable, `3`-step nilpotent with Gaussian-integer structure constants, unimodular,
and admits an explicit Pure-Stokes dual certificate `(β̃, ψ)` (Appendix A) proving
`d_5 : E_5^{0,5}(P_6) → E_5^{5,1}(P_6) ≠ 0`. -/
theorem thm_6_3_P6 :
    IsIntegrableDGA dGenP6 ∧
    HasGaussianIntStruct dGenP6 ∧
    IsNilpotentStep 3 dGenP6 ∧
    IsUnimodularDGA dGenP6 ∧
    (∃ β ψ : BidegForm 6, IsPureStokesCertificate (extDeriv dGenP6) β ψ) ∧
    FrolicherDiffNonzeroForm (extDeriv dGenP6) 5 0 5 :=
  thm_6_3_P6_proof

/-- **Theorem 4 (Combined exact minimum-dimension integer nilmanifolds at `n = 4, 5, 6`):**
Combines `Y_4`, `P_5`, and `P_6`: all three are integrable integer nilpotent Lie algebras
(`4`-step, `3`-step, `3`-step) with `d_{n-1} : E_{n-1}^{0,n-1} → E_{n-1}^{n-1,1} ≠ 0`, and
`P_5, P_6` carry Pure-Stokes dual certificates. -/
theorem thm_4_low_dim_nilmanifolds :
    (IsIntegrableDGA dGenY4 ∧ HasGaussianIntStruct dGenY4 ∧ IsNilpotentStep 4 dGenY4 ∧
      FrolicherDiffNonzeroForm (extDeriv dGenY4) 3 0 3) ∧
    (IsIntegrableDGA dGenP5 ∧ HasGaussianIntStruct dGenP5 ∧ IsNilpotentStep 3 dGenP5 ∧
      (∃ β ψ : BidegForm 5, IsPureStokesCertificate (extDeriv dGenP5) β ψ) ∧
      FrolicherDiffNonzeroForm (extDeriv dGenP5) 4 0 4) ∧
    (IsIntegrableDGA dGenP6 ∧ HasGaussianIntStruct dGenP6 ∧ IsNilpotentStep 3 dGenP6 ∧
      (∃ β ψ : BidegForm 6, IsPureStokesCertificate (extDeriv dGenP6) β ψ) ∧
      FrolicherDiffNonzeroForm (extDeriv dGenP6) 5 0 5) :=
  thm_4_low_dim_nilmanifolds_proof

/-! ### 12. Theorem 5 (`thm:all-r`): All-Page Edge Upper Bounds (`S_{n(r)}` & `B_{t+3}`) -/

/-- **Theorem 5 (All-page ambient-dimension upper bounds for edge differentials `d_r^{0,r-1} ≠ 0`):**
- **(A)** For every `k : ℕ` (`r = k + 2 ≥ 2`), the unimodular solvmanifold DGA `dGenS k` of
  complex dimension `dimS k` (`2r - 1` for even `r`, `2r + 1` for odd `r`) is integrable and
  satisfies `d_{k+2} : E_{k+2}^{0, k+1} → E_{k+2}^{k+2, 0} ≠ 0`;
- **(B)** For every `t : ℕ` (`r = t + 3 ≥ 3`), the `2`-step Gaussian-integer nilpotent DGA
  `dGenB t` of complex dimension `3r - 2 = 3t + 7` is integrable, `2`-step nilpotent, and
  satisfies `d_{t+3} : E_{t+3}^{0, t+2} → E_{t+3}^{t+3, 0} ≠ 0`. -/
theorem thm_5_all_r_edge_bounds :
    (∀ k : ℕ,
      IsIntegrableDGA (dGenS k) ∧
      FrolicherDiffNonzeroForm (extDeriv (dGenS k)) (k + 2) 0 (k + 1)) ∧
    (∀ t : ℕ,
      IsIntegrableDGA (dGenB t) ∧
      HasGaussianIntStruct (dGenB t) ∧
      IsNilpotentStep 2 (dGenB t) ∧
      FrolicherDiffNonzeroForm (extDeriv (dGenB t)) (t + 3) 0 (t + 2)) :=
  thm_5_all_r_edge_bounds_proof

/-! ### 13. Theorem 6 (`thm:obstructions`): Five Structural Obstructions -/

/-- **Theorem 6 (Five structural obstructions):**
1. **(1a) Product vanishing:** For any `k ≥ 1`, `m ≥ 1` and any integrable DGAs `dA`, `dB`
   satisfying top-corner positivity (`V^{k,0} ∩ V^{0,k} = 0`), their product satisfies
   `b_{k+m-1}^{k+m-1, k+m-1}(dGenProd dA dB) = 0`;
2. **(1b) SKT non-primitivity identity at `n = 4`:** For any integrable `dGen : Fin 4 → BidegForm 4`,
   if `Ω ∈ Λ^{3,0}` is `d`-closed, `γ20 ∈ Λ^{2,0}`, `γ11 ∈ Λ^{1,1}`, `γ02 = -conjForm γ20`,
   `conjForm γ11 = -γ11`, and `d(γ20 + γ11 + γ02) = Ω - conjForm Ω`, then for `β := ∂ γ11`,
   `Ω ∧ Ω̄ - β ∧ β̄ = -∂ ∂̄ (γ20 ∧ γ02)`;
3. **(2A & 2B) Two 2-step 8D coframe types:** Every 8D complex Lie DGA of Type (A) or Type (B)
   satisfies `b_3^{3,3} = 0`;
4. **(3) Strongly non-nilpotent 8D LUV2023 Families I & II:** Every 8D complex Lie DGA in
   LUV Family I or Family II satisfies `b_3^{3,3} = 0`;
5. **(4) Complex-phase `SL(6, ℤ)` Galois obstruction:** No `A₁ ∈ SL(6, ℤ)` has complex
   characteristic polynomial `beltramiChainPoly u α a₁ a₂ a₃` with `u > 1`, `‖α‖ = 1`,
   `a₁, a₂, a₃ ∈ ℤ \ {0}`, and `a₁ + a₂ + a₃ = 0`. -/
theorem thm_6_structural_obstructions :
    (∀ (k m : ℕ), 1 ≤ k → 1 ≤ m →
      ∀ (dA : Fin k → BidegForm k) (dB : Fin m → BidegForm m),
        IsIntegrableDGA dA → IsIntegrableDGA dB →
        HasTopCornerPositivity (extDeriv dA) → HasTopCornerPositivity (extDeriv dB) →
        HasCornerRefinedBettiZero (extDeriv (dGenProd dA dB))) ∧
    (∀ (dGen : Fin 4 → BidegForm 4), IsIntegrableDGA dGen →
      ∀ (Ω γ20 γ11 : BidegForm 4),
        IsBideg 3 0 Ω → extDeriv dGen Ω = 0 →
        IsBideg 2 0 γ20 → IsBideg 1 1 γ11 →
        conjForm γ11 = -γ11 →
        extDeriv dGen (γ20 + γ11 + (-conjForm γ20)) = Ω - conjForm Ω →
        let β := del (extDeriv dGen) γ11
        wedge Ω (conjForm Ω) - wedge β (conjForm β) =
          -(del (extDeriv dGen) (delBar (extDeriv dGen) (wedge γ20 (-conjForm γ20))))) ∧
    (∀ dGen : Fin 4 → BidegForm 4,
      (IsTwoStep8DTypeA dGen ∨ IsTwoStep8DTypeB dGen) →
      HasCornerRefinedBettiZero (extDeriv dGen)) ∧
    (∀ dGen : Fin 4 → BidegForm 4,
      (IsLUVFamilyI dGen ∨ IsLUVFamilyII dGen) →
      HasCornerRefinedBettiZero (extDeriv dGen)) ∧
    (∀ (A₁ : Matrix (Fin 6) (Fin 6) ℤ), Matrix.det A₁ = 1 →
      ∀ (u : ℝ) (α : ℂ) (a₁ a₂ a₃ : ℤ),
        1 < u → ‖α‖ = 1 → a₁ ≠ 0 → a₂ ≠ 0 → a₃ ≠ 0 → a₁ + a₂ + a₃ = 0 →
        (A₁.map (Int.castRingHom ℂ)).charpoly ≠ beltramiChainPoly u α a₁ a₂ a₃) :=
  thm_6_structural_obstructions_proof

end StelzigBetti
end