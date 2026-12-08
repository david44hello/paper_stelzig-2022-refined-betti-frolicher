/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import StelzigBetti.Defs.DoubleComplex

/-!
# Explicit Complex Lie DGA Constructions & Obstruction Families

Pure term-mode definitions of every explicit nilmanifold, unimodular solvmanifold, twisted
Fourier-mode complex, and obstruction family in the paper:
- `dGenN m` (`N_{2m+4}` for all `m : ℕ`, covering all even complex dimensions `n = 2m + 4 ≥ 4`, Theorem 1)
- `dGenK4` (`K_4`, 2-step 4-fold nilmanifold for Proposition 1.1)
- `dGenX3` and `x3ModeDiff a b` (`X_3` Beltrami solvmanifold and its base Fourier modes `V_{a,b}`, Theorem 2)
- `dGenM k` and `mOddModeDiff k` (`M_{2k+3}` for all `k : ℕ`, covering all odd complex dimensions `n = 2k + 3 ≥ 3`, Theorem 3 & Lemma 5.1)
- `dGenY4`, `dGenP5`, `dGenP6` (minimum-dimension integer nilmanifolds at `n = 4, 5, 6`, Theorems 4 & 6.1–6.3)
- `dGenS r` (`S_{n(r)}` unimodular solvmanifolds for all `r ≥ 2`, Theorem 5(A))
- `dGenB t` (`B_{t+3}` 2-step integer nilmanifolds of complex dimension `3(t + 3) - 2 = 3t + 7` for all `t : ℕ`, Theorem 5(B))
- `dGenProd` (product complex Lie DGA), 2-step 8D coframe types (A)/(B), LUV2023 Families I/II, and the `SL(6, ℤ)` Galois obstruction predicate (Theorem 6).
-/

@[expose] public section

namespace StelzigBetti

/-- Convenience `(2, 0)` wedge `φ^i ∧ φ^j`. -/
noncomputable def w10 {n : ℕ} (i j : Fin n) : BidegForm n :=
  wedge (gen10 i) (gen10 j)

/-- Convenience `(1, 1)` wedge `φ^i ∧ φ̄^j`. -/
noncomputable def w11 {n : ℕ} (i j : Fin n) : BidegForm n :=
  wedge (gen10 i) (gen01 j)

/-- Convenience `(0, 1) ∧ (1, 0)` wedge `φ̄^i ∧ φ^j`. -/
noncomputable def w01_10 {n : ℕ} (i j : Fin n) : BidegForm n :=
  wedge (gen01 i) (gen10 j)

/-- Golden-ratio hyperbolic eigenvalue `λ = (3 + √5) / 2` of `A = [[2, 1], [1, 1]] ∈ SL(2, ℤ)`. -/
noncomputable def goldenLambda : ℝ := (3 + Real.sqrt 5) / 2

/-- Fundamental hyperbolic period `t₀ = ln((3 + √5) / 2)`. -/
noncomputable def goldenT0 : ℝ := Real.log goldenLambda

/-! ### 1. Theorem 1: 3-Step Integer Nilmanifolds `N_{2m+4}` (`m : ℕ`, dim `2m + 4 ≥ 4`) -/

/-- Holomorphic `2`-form `Ω_m = ∑_{j=0}^{m-1} σ^j ∧ τ^j` inside `BidegForm (2 * m + 4)`. -/
noncomputable def omegaN (m : ℕ) : BidegForm (2 * m + 4) :=
  Finset.univ.sum fun j : Fin m =>
    w10 (Fin.ofNat (2 * m + 4) (3 + 2 * j.val)) (Fin.ofNat (2 * m + 4) (4 + 2 * j.val))

/-- `(1, 1)`-form `R_m = i ∑_{j=0}^{m-1} σ^j ∧ σ̄^j` inside `BidegForm (2 * m + 4)`. -/
noncomputable def formRN (m : ℕ) : BidegForm (2 * m + 4) :=
  Complex.I • Finset.univ.sum fun j : Fin m =>
    w11 (Fin.ofNat (2 * m + 4) (3 + 2 * j.val)) (Fin.ofNat (2 * m + 4) (3 + 2 * j.val))

/-- Structure equations of the `3`-step integer nilmanifold `N_{2m+4}` (`m : ℕ`, corresponding to
paper index `m_paper = m + 1 ≥ 1`, complex dimension `2m + 4`):
- `d φ^0 = d φ^1 = d σ^j = d τ^j = 0`
- `d φ^2 = φ^0 ∧ (φ^1 + φ̄^1)`
- `d φ^{2m+3} = φ^0 ∧ φ^2 + i φ^0 ∧ φ̄^0 + Ω_m + R_m`. -/
noncomputable def dGenN (m : ℕ) (i : Fin (2 * m + 4)) : BidegForm (2 * m + 4) :=
  if i.val = 2 then
    wedge (gen10 (Fin.ofNat (2 * m + 4) 0))
      (gen10 (Fin.ofNat (2 * m + 4) 1) + gen01 (Fin.ofNat (2 * m + 4) 1))
  else if i.val = 2 * m + 3 then
    w10 (Fin.ofNat (2 * m + 4) 0) (Fin.ofNat (2 * m + 4) 2) +
      Complex.I • w11 (Fin.ofNat (2 * m + 4) 0) (Fin.ofNat (2 * m + 4) 0) +
      omegaN m + formRN m
  else 0

/-! ### 2. Proposition 1.1: Companion 2-Step 4-Fold Nilmanifold `K_4` -/

/-- Structure equations of `K_4`: `d φ^0 = d φ^1 = 0`, `d φ^2 = φ^0 ∧ φ̄^1`,
`d φ^3 = φ^0 ∧ φ^1 + φ^1 ∧ φ̄^1`. -/
noncomputable def dGenK4 (i : Fin 4) : BidegForm 4 :=
  match i.val with
  | 2 => w11 (Fin.ofNat 4 0) (Fin.ofNat 4 1)
  | 3 => w10 (Fin.ofNat 4 0) (Fin.ofNat 4 1) + w11 (Fin.ofNat 4 1) (Fin.ofNat 4 1)
  | _ => 0

/-- Exact `5 × 5` `E_1`-dimension table of `N_4` (Appendix B). -/
def dimE1TableN4 : Fin 5 → Fin 5 → ℕ
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 2 | 0, 3 => 2 | 0, 4 => 1
  | 1, 0 => 2 | 1, 1 => 6 | 1, 2 => 8 | 1, 3 => 7 | 1, 4 => 3
  | 2, 0 => 3 | 2, 1 => 9 | 2, 2 => 12 | 2, 3 => 9 | 2, 4 => 3
  | 3, 0 => 3 | 3, 1 => 7 | 3, 2 => 8 | 3, 3 => 6 | 3, 4 => 2
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 2 | 4, 3 => 2 | 4, 4 => 1

/-- Exact `5 × 5` `d_1`-rank table `r_{p,q} = rk(d_1 : E_1^{p,q} → E_1^{p+1,q})` of `N_4`. -/
def rankD1TableN4 : Fin 4 → Fin 5 → ℕ
  | 0, _ => 0
  | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 2 | 1, 3 => 2 | 1, 4 => 0
  | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 2 | 2, 3 => 2 | 2, 4 => 0
  | 3, _ => 0

/-- Exact Betti vector `(b_0, …, b_8)` of `N_4`. -/
def bettiTableN4 : Fin 9 → ℕ
  | 0 => 1 | 1 => 4 | 2 => 9 | 3 => 16 | 4 => 20 | 5 => 16 | 6 => 9 | 7 => 4 | 8 => 1

/-- Exact `5 × 5` `E_1`-dimension table of `K_4` (Appendix B). -/
def dimE1TableK4 : Fin 5 → Fin 5 → ℕ
  | 0, 0 => 1 | 0, 1 => 3 | 0, 2 => 4 | 0, 3 => 3 | 0, 4 => 1
  | 1, 0 => 2 | 1, 1 => 8 | 1, 2 => 12 | 1, 3 => 8 | 1, 4 => 2
  | 2, 0 => 4 | 2, 1 => 13 | 2, 2 => 18 | 2, 3 => 13 | 2, 4 => 4
  | 3, 0 => 2 | 3, 1 => 8 | 3, 2 => 12 | 3, 3 => 8 | 3, 4 => 2
  | 4, 0 => 1 | 4, 1 => 3 | 4, 2 => 4 | 4, 3 => 3 | 4, 4 => 1

/-- Exact `5 × 5` `d_1`-rank table `r_{p,q} = rk(d_1 : E_1^{p,q} → E_1^{p+1,q})` of `K_4`. -/
def rankD1TableK4 : Fin 4 → Fin 5 → ℕ
  | 0, 1 => 1 | 0, _ => 0
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 2 | 1, 3 => 2 | 1, 4 => 0
  | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 2 | 2, 3 => 1 | 2, 4 => 0
  | 3, 3 => 1 | 3, _ => 0

/-- Exact Betti vector `(b_0, …, b_8)` of `K_4`. -/
def bettiTableK4 : Fin 9 → ℕ
  | 0 => 1 | 1 => 4 | 2 => 14 | 3 => 25 | 4 => 28 | 5 => 25 | 6 => 14 | 7 => 4 | 8 => 1

/-! ### 3. Theorem 2: Beltrami-Twisted Unimodular Solvmanifold `X_3` -/

/-- Structure equations of `X_3` (0-based: `0 = φ^1, 1 = φ^2 = dz, 2 = φ^3`):
`d φ^0 = φ^0 ∧ φ^1 + φ^1 ∧ φ̄^2`, `d φ^1 = 0`, `d φ^2 = φ̄^1 ∧ φ^2`. -/
noncomputable def dGenX3 (i : Fin 3) : BidegForm 3 :=
  match i.val with
  | 0 => w10 (Fin.ofNat 3 0) (Fin.ofNat 3 1) + w11 (Fin.ofNat 3 1) (Fin.ofNat 3 2)
  | 2 => w01_10 (Fin.ofNat 3 1) (Fin.ofNat 3 2)
  | _ => 0

/-- Base-Fourier differential on the `64`-dimensional mode subcomplex `V_{a,b}` of `X_3`
(`(a, b) ∈ ℤ²`, `i₀ = 1` corresponding to `φ^2 = dz`). -/
noncomputable def x3ModeDiff (a b : ℤ) : BidegForm 3 → BidegForm 3 :=
  twistedExtDeriv dGenX3 (Fin.ofNat 3 1)
    (((b : ℂ) / 2) + Complex.I * (((Real.pi * (a : ℝ) / goldenT0 : ℝ) : ℂ)))
    ((-(b : ℂ) / 2) + Complex.I * (((Real.pi * (a : ℝ) / goldenT0 : ℝ) : ℂ)))

/-- Exact `4 × 4` `E_1`-dimension table of `V_{0,0} ⊕ V_{0,2} ⊕ V_{0,-2}` on `X_3` (total `48`). -/
def dimE1TableX3 : Fin 4 → Fin 4 → ℕ
  | 0, 0 => 1 | 0, 1 => 3 | 0, 2 => 3 | 0, 3 => 1
  | 1, 0 => 2 | 1, 1 => 6 | 1, 2 => 6 | 1, 3 => 2
  | 2, 0 => 2 | 2, 1 => 6 | 2, 2 => 6 | 2, 3 => 2
  | 3, 0 => 1 | 3, 1 => 3 | 3, 2 => 3 | 3, 3 => 1

/-! ### 4. Theorem 3 & Lemma 5.1: All-Odd-Dimension Solvmanifolds `M_{2k+3}` (`k : ℕ`) -/

/-- Odd base integer `B_k := 2^{2(k + 1)} + 1` for `M_{2k+3}` (`k_paper = k + 1 ≥ 1`). -/
def oddBaseB (k : ℕ) : ℤ := (2 : ℤ) ^ (2 * k + 2) + 1

/-- Symmetric `2(k + 1)`-tuple of odd integer weights `r_j` (`0 ≤ j < 2k + 2`):
`(+B^k, -B^k, +B^{k-1}, -B^{k-1}, …, +1, -1)`. -/
def oddWeightR (k : ℕ) (j : ℕ) : ℤ :=
  let pairIdx := j / 2
  let mag := (oddBaseB k) ^ (k - pairIdx)
  if j % 2 = 0 then mag else -mag

/-- Recursive half-integers `α_j, β_j ∈ ℤ + 1/2` (`0 ≤ j < 2k + 2`):
`α_0 = 1/2`, `β_j = r_j - α_j`, `α_{j+1} = β_j`. -/
def oddAlpha (k : ℕ) : ℕ → ℚ
  | 0 => 1 / 2
  | j + 1 => (oddWeightR k j : ℚ) - oddAlpha k j

def oddBeta (k : ℕ) (j : ℕ) : ℚ :=
  (oddWeightR k j : ℚ) - oddAlpha k j

/-- Mode shift `m_k := -∑_{j=1}^{2k+1} α_j ∈ ℤ + 1/2` for `e(z) = e^{m_k(z - z̄)}`. -/
def oddModeShift (k : ℕ) : ℚ :=
  -(Finset.range (2 * k + 1)).sum fun j => oddAlpha k (j + 1)

/-- Expressing `θ̄^j` (and `θ^j`) in the `(φ, φ̄)`-coframe of `M_{2k+3}` (`1 ≤ j ≤ 2k + 2`)
by inverting the unitriangular relation `φ^i = θ^i + θ̄^{i+1}`, `φ^{2k+2} = θ^{2k+2}`:
descending recursion indexed by `step = (2k + 2) - j`. -/
noncomputable def oddThetaInPhi (k : ℕ) : ℕ → BidegForm (2 * k + 3) × BidegForm (2 * k + 3)
  | 0 => (gen10 (Fin.ofNat (2 * k + 3) (2 * k + 2)), gen01 (Fin.ofNat (2 * k + 3) (2 * k + 2)))
  | step + 1 =>
    let j := (2 * k + 2) - (step + 1)
    let prev := oddThetaInPhi k step
    (gen10 (Fin.ofNat (2 * k + 3) j) - prev.2, gen01 (Fin.ofNat (2 * k + 3) j) - prev.1)

/-- `θ^j` (`1 ≤ j ≤ 2k + 2`) inside `BidegForm (2 * k + 3)`. -/
noncomputable def oddTheta (k j : ℕ) : BidegForm (2 * k + 3) :=
  (oddThetaInPhi k ((2 * k + 2) - j)).1

/-- `θ̄^j` (`1 ≤ j ≤ 2k + 2`) inside `BidegForm (2 * k + 3)`. -/
noncomputable def oddThetaBar (k j : ℕ) : BidegForm (2 * k + 3) :=
  (oddThetaInPhi k ((2 * k + 2) - j)).2

/-- Structure equations of `M_{2k+3}` (`0 = φ^0 = dz`, `1 ≤ i ≤ 2k + 1` Beltrami chain,
`2k + 2 = φ^{2k+2}`):
`d φ^0 = 0`, `d φ^i = (-α_{i-1} φ^0 - β_{i-1} φ̄^0) ∧ φ^i + (α_{i-1} - β_i) φ^0 ∧ θ̄^{i+1}`,
`d φ^{2k+2} = (-α_{2k+1} φ^0 - β_{2k+1} φ̄^0) ∧ φ^{2k+2}`. -/
noncomputable def dGenM (k : ℕ) (i : Fin (2 * k + 3)) : BidegForm (2 * k + 3) :=
  if i.val = 0 then 0
  else if i.val < 2 * k + 2 then
    let a : ℂ := ((oddAlpha k (i.val - 1) : ℚ) : ℂ)
    let b : ℂ := ((oddBeta k (i.val - 1) : ℚ) : ℂ)
    let bNext : ℂ := ((oddBeta k i.val : ℚ) : ℂ)
    wedge ((-a) • gen10 (Fin.ofNat (2 * k + 3) 0) + (-b) • gen01 (Fin.ofNat (2 * k + 3) 0)) (gen10 i) +
      (a - bNext) • wedge (gen10 (Fin.ofNat (2 * k + 3) 0)) (oddThetaBar k (i.val + 1))
  else
    let a : ℂ := ((oddAlpha k (2 * k + 1) : ℚ) : ℂ)
    let b : ℂ := ((oddBeta k (2 * k + 1) : ℚ) : ℂ)
    wedge ((-a) • gen10 (Fin.ofNat (2 * k + 3) 0) + (-b) • gen01 (Fin.ofNat (2 * k + 3) 0)) (gen10 i)

/-- Twisted base-Fourier differential on the mode subcomplex `V_{0, 2m_k}` of `M_{2k+3}`. -/
noncomputable def mOddModeDiff (k : ℕ) : BidegForm (2 * k + 3) → BidegForm (2 * k + 3) :=
  twistedExtDeriv (dGenM k) (Fin.ofNat (2 * k + 3) 0)
    ((oddModeShift k : ℚ) : ℂ) (-((oddModeShift k : ℚ) : ℂ))

/-- Fiber `(θ, θ̄)`-basis monomial `M_ε = (I_ε, K_ε)` in `BidegBasis (2 * k + 2)` for
`ε : Fin (2 * k + 1) → Bool`, picking `θ^{i+1}` when `ε i = false` and `θ̄^{i+2}` when
`ε i = true` (Lemma 5.1 & Theorem 3). -/
def oddFiberBasis (k : ℕ) (ε : Fin (2 * k + 1) → Bool) : BidegBasis (2 * k + 2) :=
  ((Finset.univ.filter fun i : Fin (2 * k + 1) => ε i = false).map Fin.castSuccEmb,
   (Finset.univ.filter fun i : Fin (2 * k + 1) => ε i = true).map (Fin.succEmb (2 * k + 1)))

/-- Exact unitriangular basis-change map `(θ, θ̄) ↦ (φ, φ̄)` sending a fiber form
`α : BidegForm (2 * k + 2)` into `BidegForm (2 * k + 3)` (Lemma 5.1). -/
noncomputable def oddThetaToPhiMap (k : ℕ) (α : BidegForm (2 * k + 2)) : BidegForm (2 * k + 3) :=
  α.sum fun p c =>
    c • wedge
      (((List.finRange (2 * k + 2)).filter fun i => i ∈ p.1).foldr
        (fun i acc => wedge (oddTheta k (i.val + 1)) acc) (oneForm (2 * k + 3)))
      (((List.finRange (2 * k + 2)).filter fun j => j ∈ p.2).foldr
        (fun j acc => wedge (oddThetaBar k (j.val + 1)) acc) (oneForm (2 * k + 3)))

/-! ### 5. Theorems 4 & 6.1–6.3: Minimum-Dimension Integer Nilmanifolds `Y_4`, `P_5`, `P_6` -/

/-- Structure equations of `Y_4` (`n = 4`, 4-step integer nilmanifold, Theorem 6.1):
`d φ^0 = 0`, `d φ^1 = φ^{0 0̄}`, `d φ^2 = φ^{01} + 2 φ^{1 0̄}`,
`d φ^3 = φ^{02} + 3 φ^{2 0̄} + φ^{1 1̄} + φ^{0 2̄}`. -/
noncomputable def dGenY4 (i : Fin 4) : BidegForm 4 :=
  match i.val with
  | 1 => w11 (Fin.ofNat 4 0) (Fin.ofNat 4 0)
  | 2 => w10 (Fin.ofNat 4 0) (Fin.ofNat 4 1) + (2 : ℂ) • w11 (Fin.ofNat 4 1) (Fin.ofNat 4 0)
  | 3 => w10 (Fin.ofNat 4 0) (Fin.ofNat 4 2) + (3 : ℂ) • w11 (Fin.ofNat 4 2) (Fin.ofNat 4 0) +
           w11 (Fin.ofNat 4 1) (Fin.ofNat 4 1) + w11 (Fin.ofNat 4 0) (Fin.ofNat 4 2)
  | _ => 0

/-- Structure equations of `P_5` (`n = 5`, 3-step all-ones integer nilmanifold, Theorem 6.2):
`d φ^0 = d φ^1 = 0`, `d φ^2 = φ^{0 0̄}`, `d φ^3 = φ^{01}`,
`d φ^4 = φ^{03} + φ^{12} + φ^{1 2̄} + φ^{0 3̄} + φ^{2 1̄}`. -/
noncomputable def dGenP5 (i : Fin 5) : BidegForm 5 :=
  match i.val with
  | 2 => w11 (Fin.ofNat 5 0) (Fin.ofNat 5 0)
  | 3 => w10 (Fin.ofNat 5 0) (Fin.ofNat 5 1)
  | 4 => w10 (Fin.ofNat 5 0) (Fin.ofNat 5 3) + w10 (Fin.ofNat 5 1) (Fin.ofNat 5 2) +
           w11 (Fin.ofNat 5 1) (Fin.ofNat 5 2) + w11 (Fin.ofNat 5 0) (Fin.ofNat 5 3) +
           w11 (Fin.ofNat 5 2) (Fin.ofNat 5 1)
  | _ => 0

/-- Structure equations of `P_6` (`n = 6`, 3-step integer nilmanifold, Theorem 6.3):
`d φ^0 = d φ^1 = 0`, `d φ^2 = φ^{0 0̄}`, `d φ^3 = φ^{1 0̄}`, `d φ^4 = φ^{01}`,
`d φ^5 = φ^{03} - φ^{1 2̄} + φ^{0 3̄} + φ^{0 4̄} + φ^{2 1̄}`. -/
noncomputable def dGenP6 (i : Fin 6) : BidegForm 6 :=
  match i.val with
  | 2 => w11 (Fin.ofNat 6 0) (Fin.ofNat 6 0)
  | 3 => w11 (Fin.ofNat 6 1) (Fin.ofNat 6 0)
  | 4 => w10 (Fin.ofNat 6 0) (Fin.ofNat 6 1)
  | 5 => w10 (Fin.ofNat 6 0) (Fin.ofNat 6 3) - w11 (Fin.ofNat 6 1) (Fin.ofNat 6 2) +
           w11 (Fin.ofNat 6 0) (Fin.ofNat 6 3) + w11 (Fin.ofNat 6 0) (Fin.ofNat 6 4) +
           w11 (Fin.ofNat 6 2) (Fin.ofNat 6 1)
  | _ => 0

/-! ### 6. Theorem 5: All-Page Edge Upper Bounds (`S_{n(r)}` & 2-Step Nilmanifolds `B_{t+3}`) -/

/-- Ambient complex dimension `n(k + 2)` of the unimodular solvmanifold `S_{n(r)}`
(`r = k + 2 ≥ 2`, `k_paper = k + 1 ≥ 1`): `2r - 1 = 2k + 3` when `r` is even (`k + 1` odd),
and `2r + 1 = 2k + 5` when `r` is odd (`k + 1` even). Written as `_ + 1` for `NeZero`. -/
abbrev dimS (k : ℕ) : ℕ :=
  (if (k + 1) % 2 = 1 then 2 * (k + 1) else 2 * (k + 1) + 2) + 1

/-- Integer weight exponents `m_j` (`0 ≤ j ≤ k + 1`) for `S_{n(k + 2)}` (`k_paper = k + 1 ≥ 1`). -/
def weightS (k j : ℕ) : ℤ :=
  let M : ℤ := (2 : ℤ) ^ (k + 2)
  if j < k then M * (2 : ℤ) ^ j
  else if j = k then M * ((2 : ℤ) ^ k - 1) + 1
  else 4 * M * (2 : ℤ) ^ k

/-- Weight `a_j` (`0 ≤ j < k + 1`) for `S_{n(k + 2)}`, scaled by `t₀ = ln λ`. -/
noncomputable def weightSa (k j : ℕ) : ℝ :=
  (weightS k j : ℝ) * goldenT0

/-- Weight `b_j` (`0 ≤ j < k + 1`) for `S_{n(k + 2)}`, scaled by `t₀ = ln λ`. -/
noncomputable def weightSb (k j : ℕ) : ℝ :=
  if (k + 1) % 2 = 0 ∧ j = k then -(weightS k (k + 1) : ℝ) * goldenT0
  else (weightS k j : ℝ) * goldenT0

/-- Structure equations of `S_{n(k + 2)}` (`r = k + 2 ≥ 2`, `k_paper = k + 1`, `n = dimS k`):
- `0` = `φ^0 = dz` (`d = 0`)
- `1 + j` (`0 ≤ j < k + 1`) = `φ^{1+j}`: `d = -a_j φ^0 ∧ φ^{1+j} + (a_j + b_j) φ^0 ∧ φ̄^{2+k+j}`
- `2 + k + j` (`0 ≤ j < k + 1`) = `φ^{2+k+j}`: `d = b_j φ̄^0 ∧ φ^{2+k+j}`
- `2k + 3`, `2k + 4` (when `r` odd / `k + 1` even): balancing `c_1 = -m_k t₀`, `c_2 = -m_{k+1} t₀`. -/
noncomputable def dGenS (k : ℕ) (i : Fin (dimS k)) : BidegForm (dimS k) :=
  let kp := k + 1
  if i.val = 0 then 0
  else if i.val ≤ kp then
    let j := i.val - 1
    let aj : ℂ := (weightSa k j : ℂ)
    let bj : ℂ := (weightSb k j : ℂ)
    (-aj) • w10 (Fin.ofNat (dimS k) 0) i +
      (aj + bj) • w11 (Fin.ofNat (dimS k) 0) (Fin.ofNat (dimS k) (1 + kp + j))
  else if i.val ≤ 2 * kp then
    let j := i.val - (1 + kp)
    let bj : ℂ := (weightSb k j : ℂ)
    bj • w01_10 (Fin.ofNat (dimS k) 0) i
  else if i.val = 2 * kp + 1 then
    (((weightS k k : ℝ) * goldenT0) : ℂ) • w10 (Fin.ofNat (dimS k) 0) i
  else
    (((weightS k (k + 1) : ℝ) * goldenT0) : ℂ) • w10 (Fin.ofNat (dimS k) 0) i

/-- Structure equations of the `2`-step integer nilmanifold `B_{t+3}` (`t : ℕ`, page `r = t + 3 ≥ 3`,
complex dimension `3r - 2 = 3t + 7`):
- `0 .. t+1`: `x_j` (`d = 0`)
- `t+2 .. 2t+3`: `y_j` (`d = 0`)
- `2t+4`: `ζ_0` (`d = x_0 ∧ ȳ_0`)
- `2t+4 + s` (`1 ≤ s ≤ t+1`): `ζ_s` (`d = x_{s-1} ∧ y_s + y_{s-1} ∧ x̄_{s-1}`)
- `3t+6`: `ζ_{t+2}` (`d = x_{t+1} ∧ y_0 + y_{t+1} ∧ x̄_{t+1}`). -/
noncomputable def dGenB (t : ℕ) (i : Fin (3 * t + 7)) : BidegForm (3 * t + 7) :=
  let m := t + 2
  if i.val < 2 * m then 0
  else
    let s := i.val - 2 * m
    if s = 0 then
      w11 (Fin.ofNat (3 * t + 7) 0) (Fin.ofNat (3 * t + 7) m)
    else if s < m then
      w10 (Fin.ofNat (3 * t + 7) (s - 1)) (Fin.ofNat (3 * t + 7) (m + s)) +
        w11 (Fin.ofNat (3 * t + 7) (m + (s - 1))) (Fin.ofNat (3 * t + 7) (s - 1))
    else
      w10 (Fin.ofNat (3 * t + 7) (m - 1)) (Fin.ofNat (3 * t + 7) m) +
        w11 (Fin.ofNat (3 * t + 7) (m + (m - 1))) (Fin.ofNat (3 * t + 7) (m - 1))

/-! ### 7. Theorem 6: Structural Obstructions -/

/-- Lift a form in `BidegForm k` into the first `k` coordinates of `BidegForm (k + m)`. -/
noncomputable def embedLeft (k m : ℕ) (α : BidegForm k) : BidegForm (k + m) :=
  α.sum fun p c => c • mon (p.1.map (Fin.castAddEmb m)) (p.2.map (Fin.castAddEmb m))

/-- Lift a form in `BidegForm m` into the last `m` coordinates of `BidegForm (k + m)`. -/
noncomputable def embedRight (k m : ℕ) (β : BidegForm m) : BidegForm (k + m) :=
  β.sum fun p c => c • mon (p.1.map (Fin.natAddEmb k)) (p.2.map (Fin.natAddEmb k))

/-- Direct product complex Lie DGA `dGenProd dA dB` on `Fin (k + m)`. -/
noncomputable def dGenProd {k m : ℕ} (dA : Fin k → BidegForm k) (dB : Fin m → BidegForm m)
    (i : Fin (k + m)) : BidegForm (k + m) :=
  Fin.addCases (fun a => embedLeft k m (dA a)) (fun b => embedRight k m (dB b)) i

/-- Top-degree corner positivity (`V^{k,0} ∩ V^{0,k} = 0`): holds on every compact complex
`k`-fold (`k ≥ 1`) by Stokes' theorem (`∫ ω ∧ ω̄ = 0`). -/
def HasTopCornerPositivity {k : ℕ} (d : BidegForm k → BidegForm k) : Prop :=
  ∀ ω : BidegForm k, IsBideg k 0 ω → d ω = 0 →
    ∀ (ζ γ : BidegForm k), IsBideg 0 k ζ → d ζ = 0 → IsTotDeg (k - 1) γ → d γ = ω + ζ → ω = 0

/-- 2-step 8D coframe Type (A) (Theorem 6(2A)): `d φ^0 = d φ^1 = d φ^2 = 0` and
`d φ^3 ∈ Λ^{2,0}_{012} ⊕ Λ^{1,1}_{012}`. -/
def IsTwoStep8DTypeA (dGen : Fin 4 → BidegForm 4) : Prop :=
  IsIntegrableDGA dGen ∧
  dGen (Fin.ofNat 4 0) = 0 ∧ dGen (Fin.ofNat 4 1) = 0 ∧ dGen (Fin.ofNat 4 2) = 0 ∧
  ∀ b ∈ (dGen (Fin.ofNat 4 3)).support,
    Fin.ofNat 4 3 ∉ b.1 ∧ Fin.ofNat 4 3 ∉ b.2

/-- 2-step 8D coframe Type (B) (Theorem 6(2B)): `d φ^0 = d φ^1 = 0` and
`d φ^2, d φ^3 ∈ Λ^2(φ^0, φ^1, φ̄^0, φ̄^1)`. -/
def IsTwoStep8DTypeB (dGen : Fin 4 → BidegForm 4) : Prop :=
  IsIntegrableDGA dGen ∧
  dGen (Fin.ofNat 4 0) = 0 ∧ dGen (Fin.ofNat 4 1) = 0 ∧
  (∀ j ∈ ({Fin.ofNat 4 2, Fin.ofNat 4 3} : Finset (Fin 4)), ∀ b ∈ (dGen j).support,
    (∀ a ∈ b.1, a.val < 2) ∧ (∀ a ∈ b.2, a.val < 2))

/-- LUV2023 strongly non-nilpotent 8D Family I spectral signature (`δ = ±1`, Theorem 6(3)). -/
def IsLUVFamilyI (dGen : Fin 4 → BidegForm 4) : Prop :=
  IsIntegrableDGA dGen ∧
  ∃ δ : ℂ, (δ = 1 ∨ δ = -1) ∧
    (∀ α : BidegForm 4, IsBideg 2 0 α →
      ∃ c : ℂ, del (extDeriv dGen) α = c • mon {Fin.ofNat 4 0, Fin.ofNat 4 1, Fin.ofNat 4 3} ∅) ∧
    delBar (extDeriv dGen) (mon {Fin.ofNat 4 0, Fin.ofNat 4 1, Fin.ofNat 4 3} ∅) =
      (-Complex.I * δ) • mon {Fin.ofNat 4 0, Fin.ofNat 4 1, Fin.ofNat 4 2} {Fin.ofNat 4 0}

/-- LUV2023 strongly non-nilpotent 8D Family II spectral signature (`(ε, μ) ≠ (0, 0)`, Theorem 6(3)). -/
def IsLUVFamilyII (dGen : Fin 4 → BidegForm 4) : Prop :=
  IsIntegrableDGA dGen ∧
  ∃ ε μ b : ℂ, (ε ≠ 0 ∨ μ ≠ 0) ∧
    (∀ α : BidegForm 4, IsBideg 2 0 α →
      ∃ c₁ c₂ : ℂ, del (extDeriv dGen) α =
        c₁ • mon {Fin.ofNat 4 0, Fin.ofNat 4 1, Fin.ofNat 4 3} ∅ +
        c₂ • mon {Fin.ofNat 4 0, Fin.ofNat 4 2, Fin.ofNat 4 3} ∅) ∧
    delBar (extDeriv dGen) (mon {Fin.ofNat 4 0, Fin.ofNat 4 1, Fin.ofNat 4 3} ∅) =
      (-Complex.I) • mon {Fin.ofNat 4 0, Fin.ofNat 4 1, Fin.ofNat 4 2} {Fin.ofNat 4 0} ∧
    delBar (extDeriv dGen) (mon {Fin.ofNat 4 0, Fin.ofNat 4 2, Fin.ofNat 4 3} ∅) =
      (-ε) • mon {Fin.ofNat 4 0, Fin.ofNat 4 1, Fin.ofNat 4 3} {Fin.ofNat 4 0} +
      (Complex.I * μ) • mon {Fin.ofNat 4 0, Fin.ofNat 4 1, Fin.ofNat 4 3} {Fin.ofNat 4 3} +
      μ • mon {Fin.ofNat 4 0, Fin.ofNat 4 1, Fin.ofNat 4 2} {Fin.ofNat 4 1} +
      (Complex.I * b) • mon {Fin.ofNat 4 0, Fin.ofNat 4 1, Fin.ofNat 4 2} {Fin.ofNat 4 0}

/-- Complex-phase Beltrami-chain characteristic polynomial
`∏_{j=1}^3 (T - u^{a_j} α)(T - u^{a_j} α⁻¹) ∈ ℂ[T]` (Theorem 6(4)). -/
noncomputable def beltramiChainPoly (u : ℝ) (α : ℂ) (a₁ a₂ a₃ : ℤ) : Polynomial ℂ :=
  (Polynomial.X - Polynomial.C (((u : ℂ) ^ a₁) * α)) *
  (Polynomial.X - Polynomial.C (((u : ℂ) ^ a₁) * α⁻¹)) *
  (Polynomial.X - Polynomial.C (((u : ℂ) ^ a₂) * α)) *
  (Polynomial.X - Polynomial.C (((u : ℂ) ^ a₂) * α⁻¹)) *
  (Polynomial.X - Polynomial.C (((u : ℂ) ^ a₃) * α)) *
  (Polynomial.X - Polynomial.C (((u : ℂ) ^ a₃) * α⁻¹))

end StelzigBetti
end