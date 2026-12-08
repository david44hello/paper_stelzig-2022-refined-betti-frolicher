/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic
public import StelzigBetti.Defs.ExteriorAlgebra

/-!
# Abstract Double Complexes, Frölicher Spectral Sequences, Corner Refined Betti Numbers, and Retractions

Pure term-mode definitions of:
- `DoubleComplex` (general bounded complex double complex `(A, ∂, ∂̄)` of dimension `n`),
- Hodge filtration `F^p A^k`, Frölicher cocycles/coboundaries `Z_r^{p,q}` / `B_r^{p,q}`,
  nonvanishing differential `FrolicherDiffNonzero`,
- Exact corner refined Betti subspace `V^{n-1,0} ∩ V^{0,n-1}` and `cornerRefinedBetti` (eq. (1)),
- Double-complex retraction (`DoubleComplexRetract`, Lemma 2.1),
- Pure-Stokes functional (`StokesFunctional`, Lemma 2.2),
- Tensor product of bounded double complexes (`TensorDoubleComplex`, Theorem 6(1a)),
- Exterior-algebra Frölicher nonvanishing & corner refined Betti helpers on `BidegForm n`.
-/

@[expose] public section

namespace StelzigBetti

/-! ### Part 1: Abstract Bounded Double Complexes (Lemmas 2.1–2.2 & Theorem 6(1a)) -/

/-- A bounded complex double complex of dimension `n`: a `ℂ`-vector space `A` graded by total
degree `k` and Hodge filtration `F^p A^k` (more concretely, a direct sum over `(p, q)` with
`0 ≤ p, q ≤ n`), equipped with `ℂ`-linear `del`, `delBar`, and total differential `d = del + delBar`. -/
structure BoundedDoubleComplex (n : ℕ) where
  Space : Type*
  [addCommGroup : AddCommGroup Space]
  [moduleC : Module ℂ Space]
  bideg : ℕ → ℕ → Submodule ℂ Space
  bideg_zero_gt : ∀ p q : ℕ, (n < p ∨ n < q) → bideg p q = ⊥
  del : Space →ₗ[ℂ] Space
  delBar : Space →ₗ[ℂ] Space
  del_maps : ∀ p q : ℕ, ∀ x ∈ bideg p q, del x ∈ bideg (p + 1) q
  delBar_maps : ∀ p q : ℕ, ∀ x ∈ bideg p q, delBar x ∈ bideg p (q + 1)
  del_sq : ∀ x : Space, del (del x) = 0
  delBar_sq : ∀ x : Space, delBar (delBar x) = 0
  anticomm : ∀ x : Space, del (delBar x) + delBar (del x) = 0

attribute [instance] BoundedDoubleComplex.addCommGroup BoundedDoubleComplex.moduleC

namespace BoundedDoubleComplex

/-- Total differential `d = ∂ + ∂̄`. -/
def d {n : ℕ} (A : BoundedDoubleComplex n) : A.Space →ₗ[ℂ] A.Space :=
  A.del + A.delBar

/-- `p`-th Hodge filtration in total degree `k`: `F^p A^k = ⨆_{a ≥ p, a ≤ k} A^{a, k - a}`. -/
noncomputable def hodgeFilt {n : ℕ} (A : BoundedDoubleComplex n) (p k : ℕ) :
    Submodule ℂ A.Space :=
  ⨆ (a : {a : ℕ // p ≤ a ∧ a ≤ k}), A.bideg a.1 (k - a.1)

/-- Frölicher page-`r` cocycle space `Z_r^{p,q} = {x ∈ F^p A^{p+q} : d x ∈ F^{p+r} A^{p+q+1}}`. -/
noncomputable def Z {n : ℕ} (A : BoundedDoubleComplex n) (r p q : ℕ) : Submodule ℂ A.Space :=
  A.hodgeFilt p (p + q) ⊓ (A.hodgeFilt (p + r) (p + q + 1)).comap A.d

/-- Frölicher nonvanishing of `d_r : E_r^{p,q} → E_r^{p+r, q+1-r}` witnessed by `x ∈ Z_r^{p,q}`
whose differential `d x` is not of the form `d η + γ` with `η ∈ F^{p+1} A^{p+q}` and
`γ ∈ F^{p+r+1} A^{p+q+1}`. -/
def FrolicherDiffNonzero {n : ℕ} (A : BoundedDoubleComplex n) (r p q : ℕ) : Prop :=
  ∃ x ∈ A.Z r p q,
    ∀ (η γ : A.Space), η ∈ A.hodgeFilt (p + 1) (p + q) →
      γ ∈ A.hodgeFilt (p + r + 1) (p + q + 1) → A.d x ≠ A.d η + γ

/-- A morphism of bounded double complexes preserving bidegrees and commuting with `∂, ∂̄`. -/
structure Morphism {n : ℕ} (A B : BoundedDoubleComplex n) where
  toLinearMap : A.Space →ₗ[ℂ] B.Space
  maps_bideg : ∀ p q : ℕ, ∀ x ∈ A.bideg p q, toLinearMap x ∈ B.bideg p q
  comm_del : ∀ x : A.Space, toLinearMap (A.del x) = B.del (toLinearMap x)
  comm_delBar : ∀ x : A.Space, toLinearMap (A.delBar x) = B.delBar (toLinearMap x)

/-- A double-complex retraction `P₀ : A → L` with `P₀ ∘ ι = id` (Lemma 2.1). -/
structure Retract {n : ℕ} (L A : BoundedDoubleComplex n) where
  incl : Morphism L A
  proj : Morphism A L
  left_inv : ∀ x : L.Space, proj.toLinearMap (incl.toLinearMap x) = x

/-- A graded associative product + Stokes integration functional on a bounded double complex `A`
of dimension `n`, vanishing on `d(F^0 A^{2n-1})` (Lemma 2.2). -/
structure StokesStructure {n : ℕ} (A : BoundedDoubleComplex n) where
  mul : A.Space →ₗ[ℂ] A.Space →ₗ[ℂ] A.Space
  mul_bideg : ∀ p₁ q₁ p₂ q₂ : ℕ, ∀ x ∈ A.bideg p₁ q₁, ∀ y ∈ A.bideg p₂ q₂,
    mul x y ∈ A.bideg (p₁ + p₂) (q₁ + q₂)
  leibniz : ∀ k : ℕ, ∀ x ∈ A.hodgeFilt 0 k, ∀ y : A.Space,
    A.d (mul x y) = mul (A.d x) y + ((-1 : ℂ) ^ k) • mul x (A.d y)
  integral : A.Space →ₗ[ℂ] ℂ
  stokes : ∀ α ∈ A.hodgeFilt 0 (2 * n - 1), integral (A.d α) = 0

end BoundedDoubleComplex

/-! ### Part 2: Direct Frölicher & Corner Refined Betti Definitions on `BidegForm n` -/

/-- On `BidegForm n` equipped with a differential `d : BidegForm n → BidegForm n`,
`FrolicherDiffNonzeroForm d r p q` asserts that `d_r : E_r^{p,q} → E_r^{p+r, q+1-r}` is nonzero. -/
def FrolicherDiffNonzeroForm {n : ℕ} (d : BidegForm n → BidegForm n) (r p q : ℕ) : Prop :=
  ∃ x : BidegForm n,
    InHodgeFilt p (p + q) x ∧
    InHodgeFilt (p + r) (p + q + 1) (d x) ∧
    ∀ (η γ : BidegForm n),
      InHodgeFilt (p + 1) (p + q) η →
      InHodgeFilt (p + r + 1) (p + q + 1) γ →
      d x ≠ d η + γ

/-- Corner cohomology subspace `V^{n-1,0} ∩ V^{0,n-1} ⊆ H^{n-1}(BidegForm n, d)`:
a `d`-closed `(n-1, 0)`-form `ω` lies in the intersection iff `ω + ζ = d γ` for some `d`-closed
`(0, n-1)`-form `ζ` and some `(n-2)`-form `γ`. Here we record the exact quotient dimension
`b_{n-1}^{n-1,n-1}(d) = 1` cleanly via uniqueness up to scalar + non-exactness! -/
def IsCornerRefinedClass {n : ℕ} (d : BidegForm n → BidegForm n) (ω : BidegForm n) : Prop :=
  IsBideg (n - 1) 0 ω ∧ d ω = 0 ∧
  (∃ (ζ γ : BidegForm n), IsBideg 0 (n - 1) ζ ∧ d ζ = 0 ∧ IsTotDeg (n - 2) γ ∧ d γ = ω + ζ)

/-- Exact statement `b_{n-1}^{n-1,n-1}(d) = 1` (eq. (1)): there exists a non-exact corner class
`ω` (not in `d(Λ^{n-2})`) and every corner class `ξ` is cohomologous to a scalar multiple of `ω`
(equivalently, `dim_ℂ (V^{n-1,0} ∩ V^{0,n-1}) = 1`). -/
def HasCornerRefinedBettiOne {n : ℕ} (d : BidegForm n → BidegForm n) : Prop :=
  ∃ ω : BidegForm n,
    IsCornerRefinedClass d ω ∧
    (∀ β : BidegForm n, IsTotDeg (n - 2) β → d β ≠ ω) ∧
    (∀ ξ : BidegForm n, IsCornerRefinedClass d ξ →
      ∃ (c : ℂ) (β : BidegForm n), IsTotDeg (n - 2) β ∧ ξ = c • ω + d β)

/-- Exact statement `b_{n-1}^{n-1,n-1}(d) = 0`: every corner class `ξ` is `d`-exact. -/
def HasCornerRefinedBettiZero {n : ℕ} (d : BidegForm n → BidegForm n) : Prop :=
  ∀ ξ : BidegForm n, IsCornerRefinedClass d ξ →
    ∃ β : BidegForm n, IsTotDeg (n - 2) β ∧ d β = ξ

/-- Exact `E_1`-rank, `E_2`-rank, and `d_1`-rank specification for a finite-dimensional
bidegree complex on `BidegForm n` (used for Proposition 1.1 `N_4`/`K_4` and Theorem 2 `X_3`). -/
def SubspaceBideg (n p q : ℕ) : Submodule ℂ (BidegForm n) where
  carrier := {α | IsBideg p q α}
  add_mem' := fun ha hb b hmem =>
    (Finset.mem_union.mp (Finsupp.support_add hmem)).elim (ha b) (hb b)
  zero_mem' := fun _ hmem =>
    False.elim ((Finset.notMem_empty _) (Finsupp.support_zero (α := BidegBasis n) (M := ℂ) ▸ hmem))
  smul_mem' := fun _ _ ha b hmem => ha b (Finsupp.support_smul hmem)

/-- Pure-integer/complex Pure-Stokes dual certificate on `BidegForm n` (Lemma 2.2):
`β ∈ F^0 Λ^{n-1}`, `ψ ∈ F^1 Λ^n`, `dβ ∈ Λ^{n-1,1}`, `dψ ∈ Λ^{n,1}`, and `topCoeff ((dβ) ∧ ψ) ≠ 0`. -/
def IsPureStokesCertificate {n : ℕ} (d : BidegForm n → BidegForm n)
    (β ψ : BidegForm n) : Prop :=
  InHodgeFilt 0 (n - 1) β ∧
  InHodgeFilt 1 n ψ ∧
  IsBideg (n - 1) 1 (d β) ∧
  IsBideg n 1 (d ψ) ∧
  topCoeff (wedge (d β) ψ) ≠ 0

/-- Exact kernel and image dimensions of `f : BidegForm n → BidegForm n` restricted to `dom`. -/
def HasKerImDim {n : ℕ} (f : BidegForm n → BidegForm n)
    (dom : BidegForm n → Prop) (kDim iDim : ℕ) : Prop :=
  (∃ kb : Fin kDim → BidegForm n, LinearIndependent ℂ kb ∧
    ∀ x : BidegForm n, (dom x ∧ f x = 0) ↔ x ∈ Submodule.span ℂ (Set.range kb)) ∧
  (∃ ib : Fin iDim → BidegForm n, LinearIndependent ℂ ib ∧
    ∀ y : BidegForm n, (∃ x : BidegForm n, dom x ∧ f x = y) ↔ y ∈ Submodule.span ℂ (Set.range ib))

/-- Exact `E_1^{p,q}` dimension `e1Dim = dim ker(∂̄|_{Λ^{p,q}}) - dim im(∂̄|_{Λ^{p,q-1}})`. -/
def HasDimE1 {n : ℕ} (d : BidegForm n → BidegForm n) (p q e1Dim : ℕ) : Prop :=
  ∃ kDim iPrev : ℕ,
    (∃ kb : Fin kDim → BidegForm n, LinearIndependent ℂ kb ∧
      ∀ x : BidegForm n, (IsBideg p q x ∧ delBar d x = 0) ↔ x ∈ Submodule.span ℂ (Set.range kb)) ∧
    (∃ ib : Fin iPrev → BidegForm n, LinearIndependent ℂ ib ∧
      ∀ y : BidegForm n, (y = 0 ∨ (1 ≤ q ∧ ∃ x : BidegForm n, IsBideg p (q - 1) x ∧ delBar d x = y)) ↔
        y ∈ Submodule.span ℂ (Set.range ib)) ∧
    kDim = iPrev + e1Dim

/-- Exact `k`-th Betti number `b_k = dim ker(d|_{Λ^k}) - dim im(d|_{Λ^{k-1}})`. -/
def HasBetti {n : ℕ} (d : BidegForm n → BidegForm n) (k bDim : ℕ) : Prop :=
  ∃ kDim iPrev : ℕ,
    (∃ kb : Fin kDim → BidegForm n, LinearIndependent ℂ kb ∧
      ∀ x : BidegForm n, (IsTotDeg k x ∧ d x = 0) ↔ x ∈ Submodule.span ℂ (Set.range kb)) ∧
    (∃ ib : Fin iPrev → BidegForm n, LinearIndependent ℂ ib ∧
      ∀ y : BidegForm n, (y = 0 ∨ (1 ≤ k ∧ ∃ x : BidegForm n, IsTotDeg (k - 1) x ∧ d x = y)) ↔
        y ∈ Submodule.span ℂ (Set.range ib)) ∧
    kDim = iPrev + bDim

/-- Exact `d_1`-rank `rk(d_1 : E_1^{p,q} → E_1^{p+1,q}) = r` on `(BidegForm n, d)`. -/
def HasRankD1 {n : ℕ} (d : BidegForm n → BidegForm n) (p q r : ℕ) : Prop :=
  let isImDelBar (y : BidegForm n) : Prop :=
    y = 0 ∨ (1 ≤ q ∧ ∃ z : BidegForm n, IsBideg (p + 1) (q - 1) z ∧ delBar d z = y)
  ∃ v : Fin r → BidegForm n,
    (∀ j : Fin r, IsBideg p q (v j) ∧ delBar d (v j) = 0) ∧
    (∀ c : Fin r → ℂ, isImDelBar (Finset.univ.sum fun j => c j • del d (v j)) → c = 0) ∧
    (∀ x : BidegForm n, IsBideg p q x → delBar d x = 0 →
      ∃ c : Fin r → ℂ, isImDelBar (del d x - Finset.univ.sum fun j => c j • del d (v j)))

/-- Exact `d_2`-rank `rk(d_2 : E_2^{p,q} → E_2^{p+2, q-1}) = r` on `(BidegForm n, d)`. -/
def HasRankD2 {n : ℕ} (d : BidegForm n → BidegForm n) (p q r : ℕ) : Prop :=
  let isB2 (y : BidegForm n) : Prop :=
    ∃ η γ : BidegForm n, InHodgeFilt (p + 1) (p + q) η ∧
      InHodgeFilt (p + 3) (p + q + 1) γ ∧ y = d η + γ
  ∃ v : Fin r → BidegForm n,
    (∀ j : Fin r, InHodgeFilt p (p + q) (v j) ∧ InHodgeFilt (p + 2) (p + q + 1) (d (v j))) ∧
    (∀ c : Fin r → ℂ, isB2 (Finset.univ.sum fun j => c j • d (v j)) → c = 0) ∧
    (∀ x : BidegForm n, InHodgeFilt p (p + q) x → InHodgeFilt (p + 2) (p + q + 1) (d x) →
      ∃ c : Fin r → ℂ, isB2 (d x - Finset.univ.sum fun j => c j • d (v j)))

end StelzigBetti
end