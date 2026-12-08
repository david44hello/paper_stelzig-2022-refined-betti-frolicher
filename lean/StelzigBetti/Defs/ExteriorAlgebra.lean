/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.SMul

/-!
# Complex Bidegree Exterior Algebras, Differential Graded Algebras, and Twisted Mode Complexes

Pure term-mode core definitions for the complex exterior algebra `Λ^{•,•}(ℂ^n ⊕ ℂ̄^n)`
represented sparsely via `BidegForm n := (Finset (Fin n) × Finset (Fin n)) →₀ ℂ` with basis
monomials `φ^I ∧ φ̄^K`, exact wedge product, conjugation `conj(α ∧ β) = conj(α) ∧ conj(β)`,
Lie-algebra exterior derivative `extDeriv`, base-Fourier twisted differential `twistedExtDeriv`,
integrability, Gaussian-integer structure constants, and `s`-step nilpotency.
-/

@[expose] public section

namespace StelzigBetti

/-- A basis monomial `(I, K)` representing `φ^I ∧ φ̄^K` with `I, K ⊆ Fin n` ordered increasingly. -/
abbrev BidegBasis (n : ℕ) : Type := Finset (Fin n) × Finset (Fin n)

/-- Sparse complex-valued `(p, q)`-forms on `n` holomorphic and `n` antiholomorphic generators. -/
abbrev BidegForm (n : ℕ) : Type := BidegBasis n →₀ ℂ

/-- Single basis monomial `φ^I ∧ φ̄^K`. -/
noncomputable def mon {n : ℕ} (I K : Finset (Fin n)) : BidegForm n :=
  Finsupp.single (I, K) 1

/-- Holomorphic `(1, 0)`-generator `φ^i`. -/
noncomputable def gen10 {n : ℕ} (i : Fin n) : BidegForm n := mon {i} ∅

/-- Antiholomorphic `(0, 1)`-generator `φ̄^i`. -/
noncomputable def gen01 {n : ℕ} (i : Fin n) : BidegForm n := mon ∅ {i}

/-- Scalar unit `1 ∈ Λ^{0,0}`. -/
noncomputable def oneForm (n : ℕ) : BidegForm n := mon ∅ ∅

/-- Top-degree volume form `vol_n = φ^{0…n-1} ∧ φ̄^{0…n-1} ∈ Λ^{n,n}`. -/
noncomputable def topVol (n : ℕ) : BidegForm n := mon Finset.univ Finset.univ

/-- Shuffle sign `(-1)^{#{(a, b) ∈ I × J : b < a}}` for merging two disjoint index sets. -/
def wedgeSign {n : ℕ} (I J : Finset (Fin n)) : ℤ :=
  (-1 : ℤ) ^ ((I ×ˢ J).filter (fun p => p.2 < p.1)).card

/-- Wedge product of two basis monomials `(φ^{I₁} ∧ φ̄^{K₁}) ∧ (φ^{I₂} ∧ φ̄^{K₂})`. -/
noncomputable def wedgeBasis {n : ℕ} (I₁ K₁ I₂ K₂ : Finset (Fin n)) : BidegForm n :=
  if Disjoint I₁ I₂ ∧ Disjoint K₁ K₂ then
    Finsupp.single (I₁ ∪ I₂, K₁ ∪ K₂)
      ((wedgeSign I₁ I₂ * wedgeSign K₁ K₂ * (-1 : ℤ) ^ (K₁.card * I₂.card) : ℤ) : ℂ)
  else 0

/-- Bilinear wedge product on `BidegForm n`. -/
noncomputable def wedge {n : ℕ} (α β : BidegForm n) : BidegForm n :=
  α.sum fun p c₁ => β.sum fun q c₂ => (c₁ * c₂) • wedgeBasis p.1 p.2 q.1 q.2

/-- Antilinear conjugation `α ↦ ᾱ` satisfying `conj(α ∧ β) = conj(α) ∧ conj(β)`. -/
noncomputable def conjForm {n : ℕ} (α : BidegForm n) : BidegForm n :=
  α.sum fun p c =>
    (starRingEnd ℂ c * (((-1 : ℤ) ^ (p.1.card * p.2.card) : ℤ) : ℂ)) • mon p.2 p.1

/-- Projection onto bidegree `(p, q)`. -/
noncomputable def bidegProj {n : ℕ} (p q : ℕ) (α : BidegForm n) : BidegForm n :=
  α.filter fun b => b.1.card = p ∧ b.2.card = q

/-- `α` is homogeneous of bidegree `(p, q)`. -/
def IsBideg {n : ℕ} (p q : ℕ) (α : BidegForm n) : Prop :=
  ∀ b ∈ α.support, b.1.card = p ∧ b.2.card = q

/-- `α` is homogeneous of total degree `k`. -/
def IsTotDeg {n : ℕ} (k : ℕ) (α : BidegForm n) : Prop :=
  ∀ b ∈ α.support, b.1.card + b.2.card = k

/-- `α` lies in the `p`-th Hodge filtration piece `F^p Λ^k`. -/
def InHodgeFilt {n : ℕ} (p k : ℕ) (α : BidegForm n) : Prop :=
  ∀ b ∈ α.support, p ≤ b.1.card ∧ b.1.card + b.2.card = k

/-- Position of `a` inside `I` (`#{x ∈ I : x < a}`). -/
def posIn {n : ℕ} (a : Fin n) (I : Finset (Fin n)) : ℕ :=
  (I.filter fun x => x < a).card

/-- Exterior derivative of a basis monomial `φ^I ∧ φ̄^K` induced by `d(φ^i) = dGen i`
and `d(φ̄^i) = conjForm (dGen i)` (assuming degree-`2` generator differentials). -/
noncomputable def extDerivBasis {n : ℕ} (dGen : Fin n → BidegForm n)
    (I K : Finset (Fin n)) : BidegForm n :=
  (I.sum fun a => (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) • wedge (dGen a) (mon (I.erase a) K)) +
  (K.sum fun b => (((-1 : ℤ) ^ (I.card + posIn b K) : ℤ) : ℂ) •
    wedge (conjForm (dGen b)) (mon I (K.erase b)))

/-- Exterior derivative `d : BidegForm n → BidegForm n` determined by `dGen`. -/
noncomputable def extDeriv {n : ℕ} (dGen : Fin n → BidegForm n) (α : BidegForm n) : BidegForm n :=
  α.sum fun p c => c • extDerivBasis dGen p.1 p.2

/-- Base-Fourier twisted differential `d_χ(α) = (wDel φ^{i₀} + wDelBar φ̄^{i₀}) ∧ α + d(α)`
on a mode subcomplex `ℂ · e_χ ⊗ Λ^{•,•}`. -/
noncomputable def twistedExtDeriv {n : ℕ} (dGen : Fin n → BidegForm n) (i₀ : Fin n)
    (wDel wDelBar : ℂ) (α : BidegForm n) : BidegForm n :=
  wedge (wDel • gen10 i₀ + wDelBar • gen01 i₀) α + extDeriv dGen α

/-- `(1, 0)`-part `∂` of a differential `d : BidegForm n → BidegForm n`. -/
noncomputable def del {n : ℕ} (d : BidegForm n → BidegForm n) (α : BidegForm n) : BidegForm n :=
  α.sum fun p c => c • bidegProj (p.1.card + 1) p.2.card (d (mon p.1 p.2))

/-- `(0, 1)`-part `∂̄` of a differential `d : BidegForm n → BidegForm n`. -/
noncomputable def delBar {n : ℕ} (d : BidegForm n → BidegForm n) (α : BidegForm n) : BidegForm n :=
  α.sum fun p c => c • bidegProj p.1.card (p.2.card + 1) (d (mon p.1 p.2))

/-- Integrability (`d(Λ^{1,0}) ⊆ Λ^{2,0} ⊕ Λ^{1,1}`, i.e. zero `(0, 2)`-component) and Jacobi
identity (`d² = 0` on generators) for a complex Lie exterior DGA. -/
def IsIntegrableDGA {n : ℕ} (dGen : Fin n → BidegForm n) : Prop :=
  (∀ i : Fin n, ∀ b ∈ (dGen i).support,
    (b.1.card = 2 ∧ b.2.card = 0) ∨ (b.1.card = 1 ∧ b.2.card = 1)) ∧
  (∀ i : Fin n, extDeriv dGen (dGen i) = 0)

/-- All structure constants lie in `ℤ[i]` (hence the real Lie algebra has rational/integer
structure constants in the standard real-imaginary basis, admitting a Malcev lattice when
nilpotent). -/
def HasGaussianIntStruct {n : ℕ} (dGen : Fin n → BidegForm n) : Prop :=
  ∀ (i : Fin n) (b : BidegBasis n), ∃ re im : ℤ, dGen i b = (re : ℂ) + (im : ℂ) * Complex.I

/-- `s`-step nilpotency via an ascending `J`-invariant filtration `filt : Fin n → ℕ`
with `filt i < s` and every term of `d(φ^i)` supported strictly below `filt i`. -/
def IsNilpotentStep {n : ℕ} (s : ℕ) (dGen : Fin n → BidegForm n) : Prop :=
  ∃ filt : Fin n → ℕ, (∀ i : Fin n, filt i < s) ∧
    (∀ (i : Fin n) (b : BidegBasis n), b ∈ (dGen i).support →
      (∀ a ∈ b.1, filt a < filt i) ∧ (∀ a ∈ b.2, filt a < filt i))

/-- Top-degree volume coefficient `α(Finset.univ, Finset.univ)`. -/
noncomputable def topCoeff {n : ℕ} (α : BidegForm n) : ℂ :=
  α (Finset.univ, Finset.univ)

/-- Unimodularity of a complex Lie DGA: `d(Λ^{2n-1})` has zero `topVol` coefficient. -/
def IsUnimodularDGA {n : ℕ} (dGen : Fin n → BidegForm n) : Prop :=
  ∀ α : BidegForm n, IsTotDeg (2 * n - 1) α → topCoeff (extDeriv dGen α) = 0

/-- Iterated wedge power `α^{∧ k}` (`k = 0` gives `oneForm n`). -/
noncomputable def wedgePow {n : ℕ} (α : BidegForm n) : ℕ → BidegForm n
  | 0 => oneForm n
  | k + 1 => wedge α (wedgePow α k)

end StelzigBetti
end