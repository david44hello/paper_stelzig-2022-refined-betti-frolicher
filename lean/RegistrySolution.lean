/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import StelzigBetti.Paper.Statements

/-!
# Standalone Solution: Stelzig's (2022) Refined Betti and 3-Fold Problems & Maximal Frölicher Non-Degeneracy

Standalone solution module matching `RegistryChallenge.lean` verbatim (same definitions and
theorem types, proved unconditionally with zero external hypotheses via `StelzigBetti.Paper.Statements`)
for six flagship main theorems of the paper:
- `thm_1_refined_betti_all_even` (Theorem 1 — all even `n = 2m + 4 ≥ 4` via `N_{2m+4}`)
- `thm_2_dim3_universal_ring` (Theorem 2 — `X_3` Diophantine & base-Fourier contraction, `rk d_2^{0,1} = rk d_2^{0,2} = 1`)
- `thm_3_odd_extremal_all_k` (Theorem 3 — all odd `n = 2k + 3 ≥ 3` via `M_{2k+3}` with both extremal arrows)
- `thm_4_low_dim_nilmanifolds` (Theorem 4 — integer nilmanifolds `Y_4`, `P_5`, `P_6` with Pure-Stokes certificates)
- `thm_5_all_r_edge_bounds` (Theorem 5 — all-`r` edge bounds via `S_{n(r)}` and 2-step `B_{t+3}`)
- `thm_6_structural_obstructions` (Theorem 6 — SKT identity and `SL(6, ℤ)` Galois obstruction).
-/

@[expose] public section

namespace StelzigBettiRegistry

/-! ### Part 1: Complex Bidegree Exterior Algebras & Frölicher Spectral Sequences -/

abbrev BidegBasis (n : ℕ) : Type := Finset (Fin n) × Finset (Fin n)
abbrev BidegForm (n : ℕ) : Type := BidegBasis n →₀ ℂ

noncomputable def mon {n : ℕ} (I K : Finset (Fin n)) : BidegForm n := Finsupp.single (I, K) 1
noncomputable def gen10 {n : ℕ} (i : Fin n) : BidegForm n := mon {i} ∅
noncomputable def gen01 {n : ℕ} (i : Fin n) : BidegForm n := mon ∅ {i}

def wedgeSign {n : ℕ} (I J : Finset (Fin n)) : ℤ :=
  (-1 : ℤ) ^ ((I ×ˢ J).filter (fun p => p.2 < p.1)).card

noncomputable def wedgeBasis {n : ℕ} (I₁ K₁ I₂ K₂ : Finset (Fin n)) : BidegForm n :=
  if Disjoint I₁ I₂ ∧ Disjoint K₁ K₂ then
    Finsupp.single (I₁ ∪ I₂, K₁ ∪ K₂)
      ((wedgeSign I₁ I₂ * wedgeSign K₁ K₂ * (-1 : ℤ) ^ (K₁.card * I₂.card) : ℤ) : ℂ)
  else 0

noncomputable def wedge {n : ℕ} (α β : BidegForm n) : BidegForm n :=
  α.sum fun p c₁ => β.sum fun q c₂ => (c₁ * c₂) • wedgeBasis p.1 p.2 q.1 q.2

noncomputable def conjForm {n : ℕ} (α : BidegForm n) : BidegForm n :=
  α.sum fun p c => (starRingEnd ℂ c * (((-1 : ℤ) ^ (p.1.card * p.2.card) : ℤ) : ℂ)) • mon p.2 p.1

noncomputable def bidegProj {n : ℕ} (p q : ℕ) (α : BidegForm n) : BidegForm n :=
  α.filter fun b => b.1.card = p ∧ b.2.card = q

def IsBideg {n : ℕ} (p q : ℕ) (α : BidegForm n) : Prop := ∀ b ∈ α.support, b.1.card = p ∧ b.2.card = q
def IsTotDeg {n : ℕ} (k : ℕ) (α : BidegForm n) : Prop := ∀ b ∈ α.support, b.1.card + b.2.card = k
def InHodgeFilt {n : ℕ} (p k : ℕ) (α : BidegForm n) : Prop := ∀ b ∈ α.support, p ≤ b.1.card ∧ b.1.card + b.2.card = k
def posIn {n : ℕ} (a : Fin n) (I : Finset (Fin n)) : ℕ := (I.filter fun x => x < a).card

noncomputable def extDerivBasis {n : ℕ} (dGen : Fin n → BidegForm n) (I K : Finset (Fin n)) : BidegForm n :=
  (I.sum fun a => (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) • wedge (dGen a) (mon (I.erase a) K)) +
  (K.sum fun b => (((-1 : ℤ) ^ (I.card + posIn b K) : ℤ) : ℂ) • wedge (conjForm (dGen b)) (mon I (K.erase b)))

noncomputable def extDeriv {n : ℕ} (dGen : Fin n → BidegForm n) (α : BidegForm n) : BidegForm n :=
  α.sum fun p c => c • extDerivBasis dGen p.1 p.2

noncomputable def twistedExtDeriv {n : ℕ} (dGen : Fin n → BidegForm n) (i₀ : Fin n)
    (wDel wDelBar : ℂ) (α : BidegForm n) : BidegForm n :=
  wedge (wDel • gen10 i₀ + wDelBar • gen01 i₀) α + extDeriv dGen α

noncomputable def del {n : ℕ} (d : BidegForm n → BidegForm n) (α : BidegForm n) : BidegForm n :=
  α.sum fun p c => c • bidegProj (p.1.card + 1) p.2.card (d (mon p.1 p.2))

noncomputable def delBar {n : ℕ} (d : BidegForm n → BidegForm n) (α : BidegForm n) : BidegForm n :=
  α.sum fun p c => c • bidegProj p.1.card (p.2.card + 1) (d (mon p.1 p.2))

def IsIntegrableDGA {n : ℕ} (dGen : Fin n → BidegForm n) : Prop :=
  (∀ i : Fin n, ∀ b ∈ (dGen i).support, (b.1.card = 2 ∧ b.2.card = 0) ∨ (b.1.card = 1 ∧ b.2.card = 1)) ∧
  (∀ i : Fin n, extDeriv dGen (dGen i) = 0)

def HasGaussianIntStruct {n : ℕ} (dGen : Fin n → BidegForm n) : Prop :=
  ∀ (i : Fin n) (b : BidegBasis n), ∃ re im : ℤ, dGen i b = (re : ℂ) + (im : ℂ) * Complex.I

def IsNilpotentStep {n : ℕ} (s : ℕ) (dGen : Fin n → BidegForm n) : Prop :=
  ∃ filt : Fin n → ℕ, (∀ i : Fin n, filt i < s) ∧
    (∀ (i : Fin n) (b : BidegBasis n), b ∈ (dGen i).support →
      (∀ a ∈ b.1, filt a < filt i) ∧ (∀ a ∈ b.2, filt a < filt i))

noncomputable def topCoeff {n : ℕ} (α : BidegForm n) : ℂ := α (Finset.univ, Finset.univ)

def FrolicherDiffNonzeroForm {n : ℕ} (d : BidegForm n → BidegForm n) (r p q : ℕ) : Prop :=
  ∃ x : BidegForm n, InHodgeFilt p (p + q) x ∧ InHodgeFilt (p + r) (p + q + 1) (d x) ∧
    ∀ (η γ : BidegForm n), InHodgeFilt (p + 1) (p + q) η →
      InHodgeFilt (p + r + 1) (p + q + 1) γ → d x ≠ d η + γ

def IsCornerRefinedClass {n : ℕ} (d : BidegForm n → BidegForm n) (ω : BidegForm n) : Prop :=
  IsBideg (n - 1) 0 ω ∧ d ω = 0 ∧
  (∃ (ζ γ : BidegForm n), IsBideg 0 (n - 1) ζ ∧ d ζ = 0 ∧ IsTotDeg (n - 2) γ ∧ d γ = ω + ζ)

def HasCornerRefinedBettiOne {n : ℕ} (d : BidegForm n → BidegForm n) : Prop :=
  ∃ ω : BidegForm n, IsCornerRefinedClass d ω ∧ (∀ β : BidegForm n, IsTotDeg (n - 2) β → d β ≠ ω) ∧
    (∀ ξ : BidegForm n, IsCornerRefinedClass d ξ →
      ∃ (c : ℂ) (β : BidegForm n), IsTotDeg (n - 2) β ∧ ξ = c • ω + d β)

def IsPureStokesCertificate {n : ℕ} (d : BidegForm n → BidegForm n) (β ψ : BidegForm n) : Prop :=
  InHodgeFilt 0 (n - 1) β ∧ InHodgeFilt 1 n ψ ∧ IsBideg (n - 1) 1 (d β) ∧
  IsBideg n 1 (d ψ) ∧ topCoeff (wedge (d β) ψ) ≠ 0

def HasDimE1 {n : ℕ} (d : BidegForm n → BidegForm n) (p q e1Dim : ℕ) : Prop :=
  ∃ kDim iPrev : ℕ,
    (∃ kb : Fin kDim → BidegForm n, LinearIndependent ℂ kb ∧
      ∀ x : BidegForm n, (IsBideg p q x ∧ delBar d x = 0) ↔ x ∈ Submodule.span ℂ (Set.range kb)) ∧
    (∃ ib : Fin iPrev → BidegForm n, LinearIndependent ℂ ib ∧
      ∀ y : BidegForm n, (y = 0 ∨ (1 ≤ q ∧ ∃ x : BidegForm n, IsBideg p (q - 1) x ∧ delBar d x = y)) ↔
        y ∈ Submodule.span ℂ (Set.range ib)) ∧ kDim = iPrev + e1Dim

def HasRankD2 {n : ℕ} (d : BidegForm n → BidegForm n) (p q r : ℕ) : Prop :=
  let isB2 (y : BidegForm n) : Prop :=
    ∃ η γ : BidegForm n, InHodgeFilt (p + 1) (p + q) η ∧ InHodgeFilt (p + 3) (p + q + 1) γ ∧ y = d η + γ
  ∃ v : Fin r → BidegForm n,
    (∀ j : Fin r, InHodgeFilt p (p + q) (v j) ∧ InHodgeFilt (p + 2) (p + q + 1) (d (v j))) ∧
    (∀ c : Fin r → ℂ, isB2 (Finset.univ.sum fun j => c j • d (v j)) → c = 0) ∧
    (∀ x : BidegForm n, InHodgeFilt p (p + q) x → InHodgeFilt (p + 2) (p + q + 1) (d x) →
      ∃ c : Fin r → ℂ, isB2 (d x - Finset.univ.sum fun j => c j • d (v j)))

/-! ### Part 2: Explicit Families -/

noncomputable def w10 {n : ℕ} (i j : Fin n) : BidegForm n := wedge (gen10 i) (gen10 j)
noncomputable def w11 {n : ℕ} (i j : Fin n) : BidegForm n := wedge (gen10 i) (gen01 j)
noncomputable def w01_10 {n : ℕ} (i j : Fin n) : BidegForm n := wedge (gen01 i) (gen10 j)
noncomputable def goldenT0 : ℝ := Real.log ((3 + Real.sqrt 5) / 2)

noncomputable def dGenN (m : ℕ) (i : Fin (2 * m + 4)) : BidegForm (2 * m + 4) :=
  if i.val = 2 then wedge (gen10 (Fin.ofNat _ 0)) (gen10 (Fin.ofNat _ 1) + gen01 (Fin.ofNat _ 1))
  else if i.val = 2 * m + 3 then
    w10 (Fin.ofNat _ 0) (Fin.ofNat _ 2) + Complex.I • w11 (Fin.ofNat _ 0) (Fin.ofNat _ 0) +
      (Finset.univ.sum fun j : Fin m => w10 (Fin.ofNat _ (3 + 2 * j.val)) (Fin.ofNat _ (4 + 2 * j.val))) +
      Complex.I • (Finset.univ.sum fun j : Fin m => w11 (Fin.ofNat _ (3 + 2 * j.val)) (Fin.ofNat _ (3 + 2 * j.val)))
  else 0

noncomputable def dGenX3 (i : Fin 3) : BidegForm 3 :=
  match i.val with
  | 0 => w10 (Fin.ofNat 3 0) (Fin.ofNat 3 1) + w11 (Fin.ofNat 3 1) (Fin.ofNat 3 2)
  | 2 => w01_10 (Fin.ofNat 3 1) (Fin.ofNat 3 2)
  | _ => 0

noncomputable def x3ModeDiff (a b : ℤ) : BidegForm 3 → BidegForm 3 :=
  twistedExtDeriv dGenX3 (Fin.ofNat 3 1)
    (((b : ℂ) / 2) + Complex.I * (((Real.pi * (a : ℝ) / goldenT0 : ℝ) : ℂ)))
    ((-(b : ℂ) / 2) + Complex.I * (((Real.pi * (a : ℝ) / goldenT0 : ℝ) : ℂ)))

def dimE1TableX3 : Fin 4 → Fin 4 → ℕ
  | 0, 0 => 1 | 0, 1 => 3 | 0, 2 => 3 | 0, 3 => 1 | 1, 0 => 2 | 1, 1 => 6 | 1, 2 => 6 | 1, 3 => 2
  | 2, 0 => 2 | 2, 1 => 6 | 2, 2 => 6 | 2, 3 => 2 | 3, 0 => 1 | 3, 1 => 3 | 3, 2 => 3 | 3, 3 => 1

def oddWeightR (k j : ℕ) : ℤ :=
  let mag := ((2 : ℤ) ^ (2 * k + 2) + 1) ^ (k - j / 2); if j % 2 = 0 then mag else -mag
def oddAlpha (k : ℕ) : ℕ → ℚ | 0 => 1 / 2 | j + 1 => (oddWeightR k j : ℚ) - oddAlpha k j
def oddBeta (k j : ℕ) : ℚ := (oddWeightR k j : ℚ) - oddAlpha k j

noncomputable def oddThetaInPhi (k : ℕ) : ℕ → BidegForm (2 * k + 3) × BidegForm (2 * k + 3)
  | 0 => (gen10 (Fin.ofNat _ (2 * k + 2)), gen01 (Fin.ofNat _ (2 * k + 2)))
  | step + 1 =>
    let j := (2 * k + 2) - (step + 1); let prev := oddThetaInPhi k step
    (gen10 (Fin.ofNat _ j) - prev.2, gen01 (Fin.ofNat _ j) - prev.1)

noncomputable def dGenM (k : ℕ) (i : Fin (2 * k + 3)) : BidegForm (2 * k + 3) :=
  if i.val = 0 then 0
  else if i.val < 2 * k + 2 then
    let a : ℂ := ((oddAlpha k (i.val - 1) : ℚ) : ℂ); let b : ℂ := ((oddBeta k (i.val - 1) : ℚ) : ℂ)
    wedge ((-a) • gen10 (Fin.ofNat _ 0) + (-b) • gen01 (Fin.ofNat _ 0)) (gen10 i) +
      (a - ((oddBeta k i.val : ℚ) : ℂ)) • wedge (gen10 (Fin.ofNat _ 0)) (oddThetaInPhi k ((2 * k + 2) - (i.val + 1))).2
  else
    wedge ((-((oddAlpha k (2 * k + 1) : ℚ) : ℂ)) • gen10 (Fin.ofNat _ 0) +
      (-((oddBeta k (2 * k + 1) : ℚ) : ℂ)) • gen01 (Fin.ofNat _ 0)) (gen10 i)

noncomputable def mOddModeDiff (k : ℕ) : BidegForm (2 * k + 3) → BidegForm (2 * k + 3) :=
  let mShift : ℚ := -(Finset.range (2 * k + 1)).sum fun j => oddAlpha k (j + 1)
  twistedExtDeriv (dGenM k) (Fin.ofNat _ 0) ((mShift : ℚ) : ℂ) (-((mShift : ℚ) : ℂ))

noncomputable def dGenY4 (i : Fin 4) : BidegForm 4 := match i.val with
  | 1 => w11 (Fin.ofNat 4 0) (Fin.ofNat 4 0)
  | 2 => w10 (Fin.ofNat 4 0) (Fin.ofNat 4 1) + (2 : ℂ) • w11 (Fin.ofNat 4 1) (Fin.ofNat 4 0)
  | 3 => w10 (Fin.ofNat 4 0) (Fin.ofNat 4 2) + (3 : ℂ) • w11 (Fin.ofNat 4 2) (Fin.ofNat 4 0) +
           w11 (Fin.ofNat 4 1) (Fin.ofNat 4 1) + w11 (Fin.ofNat 4 0) (Fin.ofNat 4 2)
  | _ => 0

noncomputable def dGenP5 (i : Fin 5) : BidegForm 5 := match i.val with
  | 2 => w11 (Fin.ofNat 5 0) (Fin.ofNat 5 0)
  | 3 => w10 (Fin.ofNat 5 0) (Fin.ofNat 5 1)
  | 4 => w10 (Fin.ofNat 5 0) (Fin.ofNat 5 3) + w10 (Fin.ofNat 5 1) (Fin.ofNat 5 2) +
           w11 (Fin.ofNat 5 1) (Fin.ofNat 5 2) + w11 (Fin.ofNat 5 0) (Fin.ofNat 5 3) + w11 (Fin.ofNat 5 2) (Fin.ofNat 5 1)
  | _ => 0

noncomputable def dGenP6 (i : Fin 6) : BidegForm 6 := match i.val with
  | 2 => w11 (Fin.ofNat 6 0) (Fin.ofNat 6 0) | 3 => w11 (Fin.ofNat 6 1) (Fin.ofNat 6 0)
  | 4 => w10 (Fin.ofNat 6 0) (Fin.ofNat 6 1)
  | 5 => w10 (Fin.ofNat 6 0) (Fin.ofNat 6 3) - w11 (Fin.ofNat 6 1) (Fin.ofNat 6 2) +
           w11 (Fin.ofNat 6 0) (Fin.ofNat 6 3) + w11 (Fin.ofNat 6 0) (Fin.ofNat 6 4) + w11 (Fin.ofNat 6 2) (Fin.ofNat 6 1)
  | _ => 0

abbrev dimS (k : ℕ) : ℕ := (if (k + 1) % 2 = 1 then 2 * (k + 1) else 2 * (k + 1) + 2) + 1
def weightS (k j : ℕ) : ℤ :=
  let M : ℤ := (2 : ℤ) ^ (k + 2)
  if j < k then M * (2 : ℤ) ^ j else if j = k then M * ((2 : ℤ) ^ k - 1) + 1 else 4 * M * (2 : ℤ) ^ k

noncomputable def dGenS (k : ℕ) (i : Fin (dimS k)) : BidegForm (dimS k) :=
  let kp := k + 1
  if i.val = 0 then 0
  else if i.val ≤ kp then
    let j := i.val - 1; let aj : ℂ := (((weightS k j : ℝ) * goldenT0) : ℂ)
    let bj : ℂ := ((if kp % 2 = 0 ∧ j = k then -(weightS k kp : ℝ) * goldenT0 else (weightS k j : ℝ) * goldenT0) : ℂ)
    (-aj) • w10 (Fin.ofNat _ 0) i + (aj + bj) • w11 (Fin.ofNat _ 0) (Fin.ofNat _ (1 + kp + j))
  else if i.val ≤ 2 * kp then
    let j := i.val - (1 + kp)
    let bj : ℂ := ((if kp % 2 = 0 ∧ j = k then -(weightS k kp : ℝ) * goldenT0 else (weightS k j : ℝ) * goldenT0) : ℂ)
    bj • w01_10 (Fin.ofNat _ 0) i
  else if i.val = 2 * kp + 1 then (((weightS k k : ℝ) * goldenT0) : ℂ) • w10 (Fin.ofNat _ 0) i
  else (((weightS k kp : ℝ) * goldenT0) : ℂ) • w10 (Fin.ofNat _ 0) i

noncomputable def dGenB (t : ℕ) (i : Fin (3 * t + 7)) : BidegForm (3 * t + 7) :=
  let m := t + 2
  if i.val < 2 * m then 0
  else let s := i.val - 2 * m
    if s = 0 then w11 (Fin.ofNat _ 0) (Fin.ofNat _ m)
    else if s < m then w10 (Fin.ofNat _ (s - 1)) (Fin.ofNat _ (m + s)) + w11 (Fin.ofNat _ (m + (s - 1))) (Fin.ofNat _ (s - 1))
    else w10 (Fin.ofNat _ (m - 1)) (Fin.ofNat _ m) + w11 (Fin.ofNat _ (m + (m - 1))) (Fin.ofNat _ (m - 1))

noncomputable def beltramiChainPoly (u : ℝ) (α : ℂ) (a₁ a₂ a₃ : ℤ) : Polynomial ℂ :=
  (Polynomial.X - Polynomial.C (((u : ℂ) ^ a₁) * α)) * (Polynomial.X - Polynomial.C (((u : ℂ) ^ a₁) * α⁻¹)) *
  (Polynomial.X - Polynomial.C (((u : ℂ) ^ a₂) * α)) * (Polynomial.X - Polynomial.C (((u : ℂ) ^ a₂) * α⁻¹)) *
  (Polynomial.X - Polynomial.C (((u : ℂ) ^ a₃) * α)) * (Polynomial.X - Polynomial.C (((u : ℂ) ^ a₃) * α⁻¹))

/-! ### Part 3: Six Flagship 100%-Unconditional Main Theorems -/

theorem thm_1_refined_betti_all_even (m : ℕ) :
    IsIntegrableDGA (dGenN m) ∧ HasGaussianIntStruct (dGenN m) ∧
    IsNilpotentStep 3 (dGenN m) ∧ HasCornerRefinedBettiOne (extDeriv (dGenN m)) :=
  StelzigBetti.thm_1_refined_betti_all_even m

theorem thm_2_dim3_universal_ring :
    IsIntegrableDGA dGenX3 ∧
    (∀ k₁ k₂ : ℤ, (k₁ ≠ 0 ∨ k₂ ≠ 0) →
      (1 : ℝ) / ((|k₁| : ℝ) + 2 * (|k₂| : ℝ)) ≤ |(k₁ : ℝ) + (k₂ : ℝ) * ((Real.sqrt 5 - 1) / 2)|) ∧
    (∀ a b : ℤ, (a ≠ 0 ∨ (b ≠ 0 ∧ b ≠ 2 ∧ b ≠ -2)) → ∀ p q : Fin 4, HasDimE1 (x3ModeDiff a b) p.val q.val 0) ∧
    (∀ p q : Fin 4, ∃ e0 eP eM : ℕ, HasDimE1 (x3ModeDiff 0 0) p.val q.val e0 ∧
      HasDimE1 (x3ModeDiff 0 2) p.val q.val eP ∧ HasDimE1 (x3ModeDiff 0 (-2)) p.val q.val eM ∧
      e0 + eP + eM = dimE1TableX3 p q) ∧
    (∀ p : Fin 2, ∀ q : Fin 3, HasRankD2 (x3ModeDiff 0 2) p.val (q.val + 1) 0 ∧
      HasRankD2 (x3ModeDiff 0 (-2)) p.val (q.val + 1) 0) ∧
    HasRankD2 (x3ModeDiff 0 0) 0 1 1 ∧ HasRankD2 (x3ModeDiff 0 0) 0 2 1 :=
  StelzigBetti.thm_2_dim3_universal_ring

private lemma eq_oddAlpha (k j : ℕ) : oddAlpha k j = StelzigBetti.oddAlpha k j := by
  induction j with
  | zero => rfl
  | succ n ih => simp only [oddAlpha, StelzigBetti.oddAlpha, ih]; rfl

private lemma eq_oddBeta (k j : ℕ) : oddBeta k j = StelzigBetti.oddBeta k j := by
  simp only [oddBeta, StelzigBetti.oddBeta, eq_oddAlpha]; rfl

private lemma eq_oddThetaInPhi (k s : ℕ) : oddThetaInPhi k s = StelzigBetti.oddThetaInPhi k s := by
  induction s with
  | zero => rfl
  | succ n ih => simp only [oddThetaInPhi, StelzigBetti.oddThetaInPhi, ih]; rfl

private lemma eq_dGenM (k : ℕ) : dGenM k = StelzigBetti.dGenM k := by
  funext i
  simp only [dGenM, StelzigBetti.dGenM, StelzigBetti.oddThetaBar, eq_oddAlpha, eq_oddBeta, eq_oddThetaInPhi]
  rfl

private lemma eq_mOddModeDiff (k : ℕ) : mOddModeDiff k = StelzigBetti.mOddModeDiff k := by
  funext α
  simp only [mOddModeDiff, StelzigBetti.mOddModeDiff, StelzigBetti.oddModeShift, eq_oddAlpha, eq_dGenM]
  rfl

theorem thm_3_odd_extremal_all_k (k : ℕ) :
    ((Finset.range (2 * k + 2)).sum fun j => oddWeightR k j) = 0 ∧ oddBeta k (2 * k + 1) ≠ 0 ∧
    IsIntegrableDGA (dGenM k) ∧ FrolicherDiffNonzeroForm (mOddModeDiff k) (2 * k + 2) 0 (2 * k + 1) ∧
    FrolicherDiffNonzeroForm (mOddModeDiff k) (2 * k + 2) 0 (2 * k + 2) := by
  rw [eq_oddBeta, eq_dGenM, eq_mOddModeDiff]
  exact StelzigBetti.thm_3_odd_extremal_all_k k

theorem thm_4_low_dim_nilmanifolds :
    (IsIntegrableDGA dGenY4 ∧ HasGaussianIntStruct dGenY4 ∧ IsNilpotentStep 4 dGenY4 ∧
      FrolicherDiffNonzeroForm (extDeriv dGenY4) 3 0 3) ∧
    (IsIntegrableDGA dGenP5 ∧ HasGaussianIntStruct dGenP5 ∧ IsNilpotentStep 3 dGenP5 ∧
      (∃ β ψ : BidegForm 5, IsPureStokesCertificate (extDeriv dGenP5) β ψ) ∧
      FrolicherDiffNonzeroForm (extDeriv dGenP5) 4 0 4) ∧
    (IsIntegrableDGA dGenP6 ∧ HasGaussianIntStruct dGenP6 ∧ IsNilpotentStep 3 dGenP6 ∧
      (∃ β ψ : BidegForm 6, IsPureStokesCertificate (extDeriv dGenP6) β ψ) ∧
      FrolicherDiffNonzeroForm (extDeriv dGenP6) 5 0 5) :=
  StelzigBetti.thm_4_low_dim_nilmanifolds

private lemma eq_dGenS (k : ℕ) : dGenS k = StelzigBetti.dGenS k := by
  funext i
  simp only [dGenS, StelzigBetti.dGenS, StelzigBetti.weightSa, StelzigBetti.weightSb]
  split_ifs <;> push_cast <;> rfl

private lemma eq_dGenB (t : ℕ) : dGenB t = StelzigBetti.dGenB t := by
  funext i
  simp only [dGenB, StelzigBetti.dGenB]
  split_ifs <;> rfl

theorem thm_5_all_r_edge_bounds :
    (∀ k : ℕ, IsIntegrableDGA (dGenS k) ∧ FrolicherDiffNonzeroForm (extDeriv (dGenS k)) (k + 2) 0 (k + 1)) ∧
    (∀ t : ℕ, IsIntegrableDGA (dGenB t) ∧ HasGaussianIntStruct (dGenB t) ∧ IsNilpotentStep 2 (dGenB t) ∧
      FrolicherDiffNonzeroForm (extDeriv (dGenB t)) (t + 3) 0 (t + 2)) := by
  refine ⟨fun k => ?_, fun t => ?_⟩
  · rw [eq_dGenS]; exact StelzigBetti.thm_5_all_r_edge_bounds.1 k
  · rw [eq_dGenB]; exact StelzigBetti.thm_5_all_r_edge_bounds.2 t

theorem thm_6_structural_obstructions :
    (∀ (dGen : Fin 4 → BidegForm 4), IsIntegrableDGA dGen →
      ∀ (Ω γ20 γ11 : BidegForm 4), IsBideg 3 0 Ω → extDeriv dGen Ω = 0 →
        IsBideg 2 0 γ20 → IsBideg 1 1 γ11 → conjForm γ11 = -γ11 →
        extDeriv dGen (γ20 + γ11 + (-conjForm γ20)) = Ω - conjForm Ω →
        let β := del (extDeriv dGen) γ11
        wedge Ω (conjForm Ω) - wedge β (conjForm β) =
          -(del (extDeriv dGen) (delBar (extDeriv dGen) (wedge γ20 (-conjForm γ20))))) ∧
    (∀ (A₁ : Matrix (Fin 6) (Fin 6) ℤ), Matrix.det A₁ = 1 →
      ∀ (u : ℝ) (α : ℂ) (a₁ a₂ a₃ : ℤ),
        1 < u → ‖α‖ = 1 → a₁ ≠ 0 → a₂ ≠ 0 → a₃ ≠ 0 → a₁ + a₂ + a₃ = 0 →
        (A₁.map (Int.castRingHom ℂ)).charpoly ≠ beltramiChainPoly u α a₁ a₂ a₃) :=
  ⟨StelzigBetti.thm_6_structural_obstructions.2.1, StelzigBetti.thm_6_structural_obstructions.2.2.2.2⟩

end StelzigBettiRegistry
end