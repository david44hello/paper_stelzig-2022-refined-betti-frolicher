/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import StelzigBetti.Proofs.Core.ExteriorAlgebraProps

/-!
# Analytic & Abstract Double-Complex Tools (Lemmas 2.1 and 2.2)

Proves:
- `lem_2_1_haar_retract_proof` (Lemma 2.1): retraction / direct-summand lifting of `FrolicherDiffNonzero`;
- `lem_2_2_pure_stokes_proof` (Lemma 2.2): Pure-Stokes dual certificate for `d_{n-1}^{0,n-1} ≠ 0`;
- `frolicherDiffNonzero_of_pureStokes`: direct corollary lifting `IsPureStokesCertificate` on any
  unimodular integrable `BidegForm n` DGA to `FrolicherDiffNonzeroForm (extDeriv dGen) (n - 1) 0 (n - 1)`.
-/

@[expose] public section

namespace StelzigBetti

/-! ### Helper Lemmas on `BoundedDoubleComplex` -/

lemma BoundedDoubleComplex.Morphism.map_d {n : ℕ} {A B : BoundedDoubleComplex n}
    (f : BoundedDoubleComplex.Morphism A B) (x : A.Space) :
    f.toLinearMap (A.d x) = B.d (f.toLinearMap x) := by
  simp only [BoundedDoubleComplex.d, LinearMap.add_apply, map_add, f.comm_del, f.comm_delBar]

lemma BoundedDoubleComplex.Morphism.maps_hodgeFilt {n : ℕ} {A B : BoundedDoubleComplex n}
    (f : BoundedDoubleComplex.Morphism A B) {p k : ℕ} {x : A.Space}
    (hx : x ∈ A.hodgeFilt p k) :
    f.toLinearMap x ∈ B.hodgeFilt p k := by
  have hle : A.hodgeFilt p k ≤ (B.hodgeFilt p k).comap f.toLinearMap := by
    refine iSup_le ?_
    intro a y hy
    exact Submodule.mem_iSup_of_mem a (f.maps_bideg a.1 (k - a.1) y hy)
  exact hle hx

lemma BoundedDoubleComplex.hodgeFilt_mono {n : ℕ} (A : BoundedDoubleComplex n)
    {p₁ p₂ k : ℕ} (hp : p₁ ≤ p₂) {x : A.Space} (hx : x ∈ A.hodgeFilt p₂ k) :
    x ∈ A.hodgeFilt p₁ k := by
  have hle : A.hodgeFilt p₂ k ≤ A.hodgeFilt p₁ k := by
    refine iSup_le ?_
    intro a y hy
    exact Submodule.mem_iSup_of_mem ⟨a.1, le_trans hp a.2.1, a.2.2⟩ hy
  exact hle hx

lemma BoundedDoubleComplex.bideg_le_hodgeFilt {n : ℕ} (A : BoundedDoubleComplex n)
    {p q r : ℕ} (hr : r ≤ p) {x : A.Space} (hx : x ∈ A.bideg p q) :
    x ∈ A.hodgeFilt r (p + q) := by
  have hmem : x ∈ A.bideg p (p + q - p) := by simpa using hx
  exact Submodule.mem_iSup_of_mem ⟨p, hr, Nat.le_add_right p q⟩ hmem

lemma BoundedDoubleComplex.StokesStructure.mul_hodgeFilt_zero_of_gt {n : ℕ}
    {A : BoundedDoubleComplex n} (S : BoundedDoubleComplex.StokesStructure A)
    {p₁ k₁ p₂ k₂ : ℕ} (hgt : n < p₁ + p₂)
    {x y : A.Space} (hx : x ∈ A.hodgeFilt p₁ k₁) (hy : y ∈ A.hodgeFilt p₂ k₂) :
    S.mul x y = 0 := by
  let mulRight : A.Space →ₗ[ℂ] A.Space :=
    { toFun := fun u => S.mul u y
      map_add' := fun u₁ u₂ => by simp
      map_smul' := fun c u => by simp }
  have hle1 : A.hodgeFilt p₁ k₁ ≤ (⊥ : Submodule ℂ A.Space).comap mulRight := by
    refine iSup_le ?_
    intro a u hu
    change S.mul u y = 0
    have hle2 : A.hodgeFilt p₂ k₂ ≤ (⊥ : Submodule ℂ A.Space).comap (S.mul u) := by
      refine iSup_le ?_
      intro b v hv
      change S.mul u v = 0
      have hm := S.mul_bideg a.1 (k₁ - a.1) b.1 (k₂ - b.1) u hu v hv
      have hab : n < a.1 + b.1 := by have := a.2.1; have := b.2.1; omega
      rw [A.bideg_zero_gt (a.1 + b.1) _ (Or.inl hab)] at hm
      simpa using hm
    exact hle2 hy
  exact hle1 hx

lemma BoundedDoubleComplex.StokesStructure.mul_hodgeFilt_mem {n : ℕ}
    {A : BoundedDoubleComplex n} (S : BoundedDoubleComplex.StokesStructure A)
    {p₁ k₁ p₂ k₂ : ℕ} {x y : A.Space}
    (hx : x ∈ A.hodgeFilt p₁ k₁) (hy : y ∈ A.hodgeFilt p₂ k₂) :
    S.mul x y ∈ A.hodgeFilt (p₁ + p₂) (k₁ + k₂) := by
  let mulRight : A.Space →ₗ[ℂ] A.Space :=
    { toFun := fun u => S.mul u y
      map_add' := fun u₁ u₂ => by simp
      map_smul' := fun c u => by simp }
  have hle1 : A.hodgeFilt p₁ k₁ ≤ (A.hodgeFilt (p₁ + p₂) (k₁ + k₂)).comap mulRight := by
    refine iSup_le ?_
    intro a u hu
    change S.mul u y ∈ A.hodgeFilt (p₁ + p₂) (k₁ + k₂)
    have hle2 : A.hodgeFilt p₂ k₂ ≤
        (A.hodgeFilt (p₁ + p₂) (k₁ + k₂)).comap (S.mul u) := by
      refine iSup_le ?_
      intro b v hv
      change S.mul u v ∈ A.hodgeFilt (p₁ + p₂) (k₁ + k₂)
      have hm := S.mul_bideg a.1 (k₁ - a.1) b.1 (k₂ - b.1) u hu v hv
      have ha1 := a.2.1; have ha2 := a.2.2; have hb1 := b.2.1; have hb2 := b.2.2
      have hsub : k₁ - a.1 + (k₂ - b.1) = (k₁ + k₂) - (a.1 + b.1) := by omega
      rw [hsub] at hm
      exact Submodule.mem_iSup_of_mem ⟨a.1 + b.1, by omega, by omega⟩ hm
    exact hle2 hy
  exact hle1 hx

/-! ### Lemma 2.1 (`lem:haar`): Retraction / Direct-Summand Lifting -/

theorem lem_2_1_haar_retract_proof {n : ℕ} {L A : BoundedDoubleComplex n}
    (R : BoundedDoubleComplex.Retract L A) {r p q : ℕ}
    (hL : L.FrolicherDiffNonzero r p q) :
    A.FrolicherDiffNonzero r p q := by
  obtain ⟨x, ⟨hxF, hdxF⟩, hne⟩ := hL
  refine ⟨R.incl.toLinearMap x, ⟨R.incl.maps_hodgeFilt hxF, ?_⟩, ?_⟩
  · change A.d (R.incl.toLinearMap x) ∈ A.hodgeFilt (p + r) (p + q + 1)
    rw [← R.incl.map_d]
    exact R.incl.maps_hodgeFilt hdxF
  · intro η γ hη hγ heq
    have hproj := congrArg R.proj.toLinearMap heq
    rw [← R.incl.map_d, R.left_inv, map_add, R.proj.map_d] at hproj
    exact hne (R.proj.toLinearMap η) (R.proj.toLinearMap γ)
      (R.proj.maps_hodgeFilt hη) (R.proj.maps_hodgeFilt hγ) hproj

/-! ### Lemma 2.2 (`lem:stokes`): Pure-Stokes Dual Certificate Lemma -/

theorem lem_2_2_pure_stokes_proof {n : ℕ} (hn : 3 ≤ n) {A : BoundedDoubleComplex n}
    (S : BoundedDoubleComplex.StokesStructure A)
    {β ψ : A.Space}
    (hβ : β ∈ A.hodgeFilt 0 (n - 1))
    (hψ : ψ ∈ A.hodgeFilt 1 n)
    (hdβ : A.d β ∈ A.bideg (n - 1) 1)
    (hdψ : A.d ψ ∈ A.bideg n 1)
    (hInt : S.integral (S.mul (A.d β) ψ) ≠ 0) :
    A.FrolicherDiffNonzero (n - 1) 0 (n - 1) := by
  have hsum1 : 0 + (n - 1) = n - 1 := zero_add _
  have hsum2 : n - 1 + 1 = n := by omega
  refine ⟨β, ⟨?_, ?_⟩, ?_⟩
  · rwa [hsum1]
  · change A.d β ∈ A.hodgeFilt (0 + (n - 1)) (0 + (n - 1) + 1)
    rw [hsum1, hsum2]
    have hmem := A.bideg_le_hodgeFilt (r := n - 1) le_rfl hdβ
    rwa [hsum2] at hmem
  · intro η γ hη hγ heq
    rw [hsum1, zero_add] at hη
    rw [hsum1, hsum2] at hγ
    have hγψ : S.mul γ ψ = 0 :=
      S.mul_hodgeFilt_zero_of_gt (by omega) hγ hψ
    have hdψF : A.d ψ ∈ A.hodgeFilt n (n + 1) :=
      A.bideg_le_hodgeFilt le_rfl hdψ
    have hηdψ : S.mul η (A.d ψ) = 0 :=
      S.mul_hodgeFilt_zero_of_gt (by omega) hη hdψF
    have hη0 : η ∈ A.hodgeFilt 0 (n - 1) := A.hodgeFilt_mono (Nat.zero_le 1) hη
    have hLeib := S.leibniz (n - 1) η hη0 ψ
    rw [hηdψ, smul_zero, add_zero] at hLeib
    have hηψ : S.mul η ψ ∈ A.hodgeFilt 0 (2 * n - 1) := by
      have hm := S.mul_hodgeFilt_mem hη0 hψ
      have hdeg : n - 1 + n = 2 * n - 1 := by omega
      rw [hdeg] at hm
      exact A.hodgeFilt_mono (Nat.zero_le _) hm
    have hInt0 : S.integral (S.mul (A.d β) ψ) = 0 := by
      rw [heq, map_add, LinearMap.add_apply, hγψ, add_zero, ← hLeib, S.stokes _ hηψ]
    exact hInt hInt0

/-! ### Direct `BidegForm n` Corollary of Lemma 2.2 -/

theorem frolicherDiffNonzero_of_pureStokes {n : ℕ} (hn : 3 ≤ n)
    {dGen : Fin n → BidegForm n}
    (hInt : IsIntegrableDGA dGen) (hUni : IsUnimodularDGA dGen)
    {β ψ : BidegForm n} (hCert : IsPureStokesCertificate (extDeriv dGen) β ψ) :
    FrolicherDiffNonzeroForm (extDeriv dGen) (n - 1) 0 (n - 1) := by
  obtain ⟨hβ, hψ, hdβ, hdψ, hTop⟩ := hCert
  let A := toBoundedDoubleComplex hInt
  let S := toStokesStructure hInt hUni
  have hβA : β ∈ A.hodgeFilt 0 (n - 1) :=
    (mem_hodgeFilt_toBoundedDoubleComplex_iff hInt β).mpr hβ
  have hψA : ψ ∈ A.hodgeFilt 1 n :=
    (mem_hodgeFilt_toBoundedDoubleComplex_iff hInt ψ).mpr hψ
  have hdβA : A.d β ∈ A.bideg (n - 1) 1 := by
    rw [toBoundedDoubleComplex_d]; exact hdβ
  have hdψA : A.d ψ ∈ A.bideg n 1 := by
    rw [toBoundedDoubleComplex_d]; exact hdψ
  have hIntA : S.integral (S.mul (A.d β) ψ) ≠ 0 := by
    change topCoeff (wedge (A.d β) ψ) ≠ 0
    rw [toBoundedDoubleComplex_d]
    exact hTop
  obtain ⟨x, ⟨hxF, hdxF⟩, hne⟩ :=
    lem_2_2_pure_stokes_proof hn S hβA hψA hdβA hdψA hIntA
  refine ⟨x, (mem_hodgeFilt_toBoundedDoubleComplex_iff hInt x).mp hxF, ?_, ?_⟩
  · have hdx' : A.d x ∈ A.hodgeFilt (0 + (n - 1)) (0 + (n - 1) + 1) := hdxF
    rw [toBoundedDoubleComplex_d] at hdx'
    exact (mem_hodgeFilt_toBoundedDoubleComplex_iff hInt _).mp hdx'
  · intro η γ hη hγ heq
    have hηA : η ∈ A.hodgeFilt (0 + 1) (0 + (n - 1)) :=
      (mem_hodgeFilt_toBoundedDoubleComplex_iff hInt η).mpr hη
    have hγA : γ ∈ A.hodgeFilt (0 + (n - 1) + 1) (0 + (n - 1) + 1) :=
      (mem_hodgeFilt_toBoundedDoubleComplex_iff hInt γ).mpr hγ
    apply hne η γ hηA hγA
    rw [toBoundedDoubleComplex_d, toBoundedDoubleComplex_d]
    exact heq

end StelzigBetti
end
