/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import StelzigBetti.Proofs.Core.ExteriorAlgebraProps

/-!
# Linear-Algebra Rank Certificates and Computable Sparse `ℤ` Exterior Algebra

Provides two reusable, pure kernel-checked engines for both Lane 1 and Lane 2:
1. **Rank-nullity & pivot linear-algebra certificates:**
   - `linearIndependent_of_dual` / `linearIndependent_of_triang` (exact pivot/echelon independence);
   - `finrank_subspaceBideg` and `finrank_subspaceTotDeg` (exact finite dimensions);
   - `hasKerImDim_of_pivots`, `hasDimE1_of_kerIm`, `hasBetti_of_kerIm`, `hasRankD1_of_witnesses`
     (exact `HasDimE1`, `HasBetti`, `HasRankD1` proofs with zero spanning equations in kernel!).
2. **Computable bitmask sparse `ℤ` exterior algebra (`ZForm`):**
   - Exact normalized sparse `List (ℕ × ℕ × ℤ)` representation of integer exterior forms;
   - Computable `zWedge`, `zConj`, `zExtDeriv`, `zBidegProj`, `zTopCoeff`;
   - Soundness bridge lemmas to `BidegForm n` (`evalZForm_wedge`, `evalZForm_conj`,
     `evalZForm_extDeriv`, `evalZForm_topCoeff`), enabling instant `decide` / `rfl`
     verification of `P_5`, `P_6` (Appendix A), `Y_4`, `N_4`, `K_4`, and `X_3`.
-/

@[expose] public section

namespace StelzigBetti

/-! ### Part 1: Pivot Linear Independence & Rank-Nullity Certificate Helpers -/

lemma linearIndependent_of_dual {n m : ℕ} (v : Fin m → BidegForm n)
    (coord : Fin m → BidegBasis n)
    (hdiag : ∀ i : Fin m, v i (coord i) ≠ 0)
    (hoff : ∀ i j : Fin m, i ≠ j → v j (coord i) = 0) :
    LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have heval := congrArg (fun f : BidegForm n => f (coord i)) hc
  rw [Finsupp.finsetSum_apply, Finsupp.zero_apply] at heval
  rw [Finset.sum_eq_single i] at heval
  · simp only [Finsupp.smul_apply, smul_eq_mul] at heval
    exact (mul_eq_zero.mp heval).resolve_right (hdiag i)
  · intro j _ hji
    simp only [Finsupp.smul_apply, smul_eq_mul, hoff i j (Ne.symm hji), mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma linearIndependent_of_upper_triang {n m : ℕ} (v : Fin m → BidegForm n)
    (coord : Fin m → BidegBasis n)
    (hdiag : ∀ i : Fin m, v i (coord i) ≠ 0)
    (hzero : ∀ i j : Fin m, i.val < j.val → v j (coord i) = 0) :
    LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  suffices h : ∀ k : ℕ, ∀ i : Fin m, i.val < k → c i = 0 by
    intro i; exact h m i i.isLt
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
    · exact ih i hlt
    · have heval := congrArg (fun f : BidegForm n => f (coord i)) hc
      rw [Finsupp.finsetSum_apply, Finsupp.zero_apply] at heval
      rw [Finset.sum_eq_single i] at heval
      · simp only [Finsupp.smul_apply, smul_eq_mul] at heval
        exact (mul_eq_zero.mp heval).resolve_right (hdiag i)
      · intro j _ hji
        simp only [Finsupp.smul_apply, smul_eq_mul]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
        · rw [ih j (heq ▸ hlt), zero_mul]
        · rw [hzero i j hgt, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h

/-- Submodule of `BidegForm n` consisting of forms of total degree `k`. -/
def SubspaceTotDeg (n k : ℕ) : Submodule ℂ (BidegForm n) where
  carrier := {α | IsTotDeg k α}
  add_mem' := fun ha hb => isTotDeg_add ha hb
  zero_mem' := isTotDeg_zero
  smul_mem' := fun c _ ha => isTotDeg_smul c ha

/-- Linear equivalence between `SubspaceBideg n p q` and functions on `(p, q)`-basis elements. -/
noncomputable def subspaceBidegEquiv (n p q : ℕ) :
    SubspaceBideg n p q ≃ₗ[ℂ] ({b : BidegBasis n // b.1.card = p ∧ b.2.card = q} → ℂ) where
  toFun α b := α.1 b.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨Finset.univ.sum fun b : {b : BidegBasis n // b.1.card = p ∧ b.2.card = q} =>
      f b • mon b.1.1 b.1.2,
     isBideg_sum _ _ fun b _ => isBideg_smul _ (isBideg_mon b.2.1 b.2.2)⟩
  left_inv := by
    rintro ⟨α, hα⟩
    apply Subtype.ext
    ext b
    rw [Finsupp.finsetSum_apply]
    by_cases h : b.1.card = p ∧ b.2.card = q
    · rw [Finset.sum_eq_single ⟨b, h⟩]
      · simp [mon]
      · intro x _ hne
        have hne' : x.1 ≠ b := fun he => hne (Subtype.ext he)
        simp [mon, hne']
      · intro hx; exact absurd (Finset.mem_univ _) hx
    · have h0 : α b = 0 := by
        by_contra hne
        exact h (hα b (Finsupp.mem_support_iff.mpr hne))
      rw [h0]
      apply Finset.sum_eq_zero
      intro x _
      have hne : x.1 ≠ b := fun he => h (he ▸ x.2)
      simp [mon, hne]
  right_inv := by
    intro f
    ext ⟨b, hb⟩
    change (Finset.univ.sum fun x : {b : BidegBasis n // b.1.card = p ∧ b.2.card = q} =>
      f x • mon x.1.1 x.1.2) b = f ⟨b, hb⟩
    rw [Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single ⟨b, hb⟩]
    · simp [mon]
    · intro x _ hne
      have hne' : x.1 ≠ b := fun he => hne (Subtype.ext he)
      simp [mon, hne']
    · intro hx; exact absurd (Finset.mem_univ _) hx

/-- Linear equivalence between `SubspaceTotDeg n k` and functions on degree-`k` basis elements. -/
noncomputable def subspaceTotDegEquiv (n k : ℕ) :
    SubspaceTotDeg n k ≃ₗ[ℂ] ({b : BidegBasis n // b.1.card + b.2.card = k} → ℂ) where
  toFun α b := α.1 b.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨Finset.univ.sum fun b : {b : BidegBasis n // b.1.card + b.2.card = k} =>
      f b • mon b.1.1 b.1.2,
     isTotDeg_sum _ _ fun b _ => isTotDeg_smul _ (isTotDeg_mon b.2)⟩
  left_inv := by
    rintro ⟨α, hα⟩
    apply Subtype.ext
    ext b
    rw [Finsupp.finsetSum_apply]
    by_cases h : b.1.card + b.2.card = k
    · rw [Finset.sum_eq_single ⟨b, h⟩]
      · simp [mon]
      · intro x _ hne
        have hne' : x.1 ≠ b := fun he => hne (Subtype.ext he)
        simp [mon, hne']
      · intro hx; exact absurd (Finset.mem_univ _) hx
    · have h0 : α b = 0 := by
        by_contra hne
        exact h (hα b (Finsupp.mem_support_iff.mpr hne))
      rw [h0]
      apply Finset.sum_eq_zero
      intro x _
      have hne : x.1 ≠ b := fun he => h (he ▸ x.2)
      simp [mon, hne]
  right_inv := by
    intro f
    ext ⟨b, hb⟩
    change (Finset.univ.sum fun x : {b : BidegBasis n // b.1.card + b.2.card = k} =>
      f x • mon x.1.1 x.1.2) b = f ⟨b, hb⟩
    rw [Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single ⟨b, hb⟩]
    · simp [mon]
    · intro x _ hne
      have hne' : x.1 ≠ b := fun he => hne (Subtype.ext he)
      simp [mon, hne']
    · intro hx; exact absurd (Finset.mem_univ _) hx

instance finiteDimensional_subspaceBideg (n p q : ℕ) :
    FiniteDimensional ℂ (SubspaceBideg n p q) :=
  (subspaceBidegEquiv n p q).symm.finiteDimensional

instance finiteDimensional_subspaceTotDeg (n k : ℕ) :
    FiniteDimensional ℂ (SubspaceTotDeg n k) :=
  (subspaceTotDegEquiv n k).symm.finiteDimensional

lemma finrank_subspaceBideg (n p q : ℕ) :
    Module.finrank ℂ (SubspaceBideg n p q) =
      (Finset.univ.filter fun b : BidegBasis n => b.1.card = p ∧ b.2.card = q).card := by
  rw [(subspaceBidegEquiv n p q).finrank_eq, Module.finrank_pi, Fintype.card_subtype]

lemma finrank_subspaceTotDeg (n k : ℕ) :
    Module.finrank ℂ (SubspaceTotDeg n k) =
      (Finset.univ.filter fun b : BidegBasis n => b.1.card + b.2.card = k).card := by
  rw [(subspaceTotDegEquiv n k).finrank_eq, Module.finrank_pi, Fintype.card_subtype]

/-- Abstract rank-nullity certificate lemma (polymorphic over `K, V, W` for instant elaboration). -/
lemma hasKerImDim_of_rank_nullity_aux {K V W : Type*}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W]
    {kDim iDim D : ℕ} (f : V →ₗ[K] W)
    (hD : Module.finrank K V = D)
    (kbV : Fin kDim → V) (hkbKer : ∀ j, f (kbV j) = 0) (hkbLI : LinearIndependent K kbV)
    (preV : Fin iDim → V) (hibLI : LinearIndependent K (fun j => f (preV j)))
    (hSum : kDim + iDim = D) :
    Submodule.span K (Set.range kbV) = LinearMap.ker f ∧
    Submodule.span K (Set.range (fun j => f (preV j))) = LinearMap.range f := by
  have hRN := LinearMap.finrank_range_add_finrank_ker f
  rw [hD] at hRN
  have hSpanK_le : Submodule.span K (Set.range kbV) ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hkbKer j
  have hk_le : kDim ≤ Module.finrank K (LinearMap.ker f) := by
    have h1 := Submodule.finrank_mono hSpanK_le
    rwa [finrank_span_eq_card hkbLI, Fintype.card_fin] at h1
  let ib : Fin iDim → W := fun j => f (preV j)
  have hSpanI_le : Submodule.span K (Set.range ib) ≤ LinearMap.range f := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨preV j, rfl⟩
  have hi_le : iDim ≤ Module.finrank K (LinearMap.range f) := by
    have h1 := Submodule.finrank_mono hSpanI_le
    rwa [finrank_span_eq_card hibLI, Fintype.card_fin] at h1
  have hk_eq : Module.finrank K (Submodule.span K (Set.range kbV)) =
      Module.finrank K (LinearMap.ker f) := by
    rw [finrank_span_eq_card hkbLI, Fintype.card_fin]; omega
  have hi_eq : Module.finrank K (Submodule.span K (Set.range ib)) =
      Module.finrank K (LinearMap.range f) := by
    rw [finrank_span_eq_card hibLI, Fintype.card_fin]; omega
  exact ⟨Submodule.eq_of_le_of_finrank_eq hSpanK_le hk_eq,
    Submodule.eq_of_le_of_finrank_eq hSpanI_le hi_eq⟩

/-- **Rank-Nullity Certificate Lemma:**
To prove `HasKerImDim L (· ∈ V) kDim iDim` on a finite-dimensional subspace `V` of dimension `D`,
it suffices to exhibit `kDim` linearly independent vectors in `ker(L|_V)` and `iDim` preimages in `V`
whose images under `L` are linearly independent, with `kDim + iDim = D`. No spanning proof needed! -/
theorem hasKerImDim_of_rank_nullity {K W : Type*}
    [Field K] [AddCommGroup W] [Module K W]
    {kDim iDim D : ℕ}
    (L : W →ₗ[K] W)
    (V : Submodule K W) [FiniteDimensional K V]
    (hD : Module.finrank K V = D)
    (kb : Fin kDim → W)
    (hkbV : ∀ j, kb j ∈ V)
    (hkbKer : ∀ j, L (kb j) = 0)
    (hkbLI : LinearIndependent K kb)
    (pre : Fin iDim → W)
    (hpreV : ∀ j, pre j ∈ V)
    (hibLI : LinearIndependent K (fun j => L (pre j)))
    (hSum : kDim + iDim = D) :
    (LinearIndependent K kb ∧
      ∀ x : W, (x ∈ V ∧ L x = 0) ↔ x ∈ Submodule.span K (Set.range kb)) ∧
    (LinearIndependent K (fun j => L (pre j)) ∧
      ∀ y : W, (∃ x : W, x ∈ V ∧ L x = y) ↔
        y ∈ Submodule.span K (Set.range (fun j => L (pre j)))) := by
  let f : V →ₗ[K] W := L.comp V.subtype
  let kbV : Fin kDim → V := fun j => ⟨kb j, hkbV j⟩
  let preV : Fin iDim → V := fun j => ⟨pre j, hpreV j⟩
  have hkbV_LI : LinearIndependent K kbV := by
    have hcomp : V.subtype ∘ kbV = kb := rfl
    exact LinearIndependent.of_comp V.subtype (hcomp.symm ▸ hkbLI)
  obtain ⟨hKeq, hIeq⟩ := hasKerImDim_of_rank_nullity_aux f hD kbV hkbKer hkbV_LI preV hibLI hSum
  refine ⟨⟨hkbLI, fun x => ?_⟩, ⟨hibLI, fun y => ?_⟩⟩
  · constructor
    · rintro ⟨hxV, hLx⟩
      have hxK : (⟨x, hxV⟩ : V) ∈ LinearMap.ker f := hLx
      rw [← hKeq] at hxK
      have hmap := Submodule.apply_mem_span_image_of_mem_span V.subtype hxK
      have himg : V.subtype '' Set.range kbV = Set.range kb := by
        ext z; simp [kbV]
      rwa [himg] at hmap
    · intro hx
      have hle : Submodule.span K (Set.range kb) ≤ V ⊓ LinearMap.ker L := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact ⟨hkbV j, hkbKer j⟩
      exact hle hx
  · constructor
    · rintro ⟨x, hxV, rfl⟩
      have hyR : L x ∈ LinearMap.range f := ⟨⟨x, hxV⟩, rfl⟩
      rwa [← hIeq] at hyR
    · intro hy
      change y ∈ Submodule.span K (Set.range fun j => f (preV j)) at hy
      rw [hIeq] at hy
      obtain ⟨⟨x, hxV⟩, rfl⟩ := hy
      exact ⟨x, hxV, rfl⟩

/-- Abstract `HasRankD1` certificate lemma using finite-dimensional spanning by `v ⊕ u`
and linear independence of `(del ∘ v) ⊕ ib` (zero spanning equations needed!). -/
theorem hasRankD1_of_witnesses {n p q r kDim k₀ iPrev : ℕ}
    (d : BidegForm n → BidegForm n)
    (kb : Fin kDim → BidegForm n) (hkbLI : LinearIndependent ℂ kb)
    (hker : ∀ x : BidegForm n, (IsBideg p q x ∧ delBar d x = 0) ↔
      x ∈ Submodule.span ℂ (Set.range kb))
    (ib : Fin iPrev → BidegForm n)
    (him : ∀ y : BidegForm n,
      (y = 0 ∨ (1 ≤ q ∧ ∃ z : BidegForm n, IsBideg (p + 1) (q - 1) z ∧ delBar d z = y)) ↔
        y ∈ Submodule.span ℂ (Set.range ib))
    (v : Fin r → BidegForm n) (hv : ∀ j, IsBideg p q (v j) ∧ delBar d (v j) = 0)
    (u : Fin k₀ → BidegForm n) (hu : ∀ l, IsBideg p q (u l) ∧ delBar d (u l) = 0)
    (huIm : ∀ l, del d (u l) ∈ Submodule.span ℂ (Set.range ib))
    (hVU_LI : LinearIndependent ℂ (Sum.elim v u))
    (hVU_card : r + k₀ = kDim)
    (hVI_LI : LinearIndependent ℂ (Sum.elim (fun j => del d (v j)) ib)) :
    HasRankD1 d p q r := by
  refine ⟨v, hv, ?_, ?_⟩
  · intro c hc
    rw [him] at hc
    rw [Submodule.mem_span_range_iff_exists_fun] at hc
    obtain ⟨b, hb⟩ := hc
    have hzero : Finset.univ.sum (fun s : Fin r ⊕ Fin iPrev =>
        Sum.elim c (fun l => -b l) s • Sum.elim (fun j => del d (v j)) ib s) = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib]
      rw [hb, add_neg_cancel]
    have hcoeff := Fintype.linearIndependent_iff.mp hVI_LI _ hzero
    ext j
    exact hcoeff (Sum.inl j)
  · intro x hxB hxK
    let KSub := Submodule.span ℂ (Set.range kb)
    have hle : Submodule.span ℂ (Set.range (Sum.elim v u)) ≤ KSub := by
      rw [Submodule.span_le]
      rintro _ ⟨j | l, rfl⟩
      · exact (hker (v j)).mp (hv j)
      · exact (hker (u l)).mp (hu l)
    have hfinK : FiniteDimensional ℂ KSub :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range kb)
    have hfrEq : Module.finrank ℂ (Submodule.span ℂ (Set.range (Sum.elim v u))) =
        Module.finrank ℂ KSub := by
      rw [finrank_span_eq_card hVU_LI, finrank_span_eq_card hkbLI, Fintype.card_sum,
          Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hVU_card]
    have hEq : Submodule.span ℂ (Set.range (Sum.elim v u)) = KSub :=
      Submodule.eq_of_le_of_finrank_eq hle hfrEq
    have hxMem : x ∈ Submodule.span ℂ (Set.range (Sum.elim v u)) := by
      rw [hEq]; exact (hker x).mp ⟨hxB, hxK⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hxMem
    obtain ⟨f, hf⟩ := hxMem
    refine ⟨fun j => f (Sum.inl j), ?_⟩
    dsimp only
    rw [him]
    have hxEq : x = (Finset.univ.sum fun j : Fin r => f (Sum.inl j) • v j) +
        (Finset.univ.sum fun l : Fin k₀ => f (Sum.inr l) • u l) := by
      rw [← hf, Fintype.sum_sum_type]; simp
    have hdiff : del d x - (Finset.univ.sum fun j : Fin r => f (Sum.inl j) • del d (v j)) =
        Finset.univ.sum fun l : Fin k₀ => f (Sum.inr l) • del d (u l) := by
      rw [hxEq, del_add, del_sum, del_sum]
      have h1 : (Finset.univ.sum fun j : Fin r => del d (f (Sum.inl j) • v j)) =
          Finset.univ.sum fun j : Fin r => f (Sum.inl j) • del d (v j) := by
        apply Finset.sum_congr rfl; intro j _; exact del_smul d _ _
      have h2 : (Finset.univ.sum fun l : Fin k₀ => del d (f (Sum.inr l) • u l)) =
          Finset.univ.sum fun l : Fin k₀ => f (Sum.inr l) • del d (u l) := by
        apply Finset.sum_congr rfl; intro l _; exact del_smul d _ _
      rw [h1, h2, add_sub_cancel_left]
    rw [hdiff]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (huIm l)

/-! ### Part 2: Computable Bitmask Sparse `ℤ` Exterior Algebra (Pure Kernel Checked) -/

/-- Sparse integer exterior form: list of `(maskI, maskK, coeff)` triples. -/
abbrev ZForm : Type := List (ℕ × ℕ × ℤ)

/-- Decode a bitmask `m : ℕ` into a `Finset (Fin n)`. -/
def decodeMask (n : ℕ) (m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => m.testBit i.val

/-- Number of set bits of `m` below `n`. -/
def popMask (n : ℕ) (m : ℕ) : ℕ :=
  (List.range n).foldl (fun acc i => if m.testBit i then acc + 1 else acc) 0

/-- Number of inversions `#{(a, b) : a ∈ m₁, b ∈ m₂, b < a}` for bitmasks below `n`. -/
def invMask (n : ℕ) (m₁ m₂ : ℕ) : ℕ :=
  (List.range n).foldl (fun acc a =>
    if m₁.testBit a then
      acc + (List.range a).foldl (fun acc2 b => if m₂.testBit b then acc2 + 1 else acc2) 0
    else acc) 0

/-- Position of bit `a` inside bitmask `m` (`#{b < a : m.testBit b}`). -/
def posMask (a : ℕ) (m : ℕ) : ℕ :=
  (List.range a).foldl (fun acc b => if m.testBit b then acc + 1 else acc) 0

/-- Signed parity `(-1)^k` in `ℤ`. -/
def signPow (k : ℕ) : ℤ := if k % 2 = 0 then 1 else -1

/-- Lexicographic key comparison on `(mI, mK)`. -/
def keyLt (a b : ℕ × ℕ) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

/-- Insert a single `(mI, mK, c)` into a sorted, nonzero-coeff `ZForm`, combining duplicates. -/
def zInsert (mI mK : ℕ) (c : ℤ) : ZForm → ZForm
  | [] => if c == 0 then [] else [(mI, mK, c)]
  | (i, k, d) :: rest =>
    if mI == i && mK == k then
      let s := c + d
      if s == 0 then rest else (i, k, s) :: rest
    else if keyLt (mI, mK) (i, k) then
      if c == 0 then (i, k, d) :: rest else (mI, mK, c) :: (i, k, d) :: rest
    else
      (i, k, d) :: zInsert mI mK c rest

/-- Normalize any `ZForm` by sorting and combining duplicate monomials and dropping zeros. -/
def zNorm (f : ZForm) : ZForm :=
  f.foldr (fun t acc => zInsert t.1 t.2.1 t.2.2 acc) []

/-- Add two `ZForm`s (normalized). -/
def zAdd (f g : ZForm) : ZForm :=
  f.foldr (fun t acc => zInsert t.1 t.2.1 t.2.2 acc) (zNorm g)

/-- Scale a `ZForm` by an integer `c`. -/
def zScale (c : ℤ) (f : ZForm) : ZForm :=
  if c == 0 then [] else zNorm (f.map fun t => (t.1, t.2.1, c * t.2.2))

/-- Single `(1, 0)`-generator `φ^i` (`0 ≤ i < n`). -/
def zGen10 (i : ℕ) : ZForm := [(1 <<< i, 0, 1)]

/-- Single `(0, 1)`-generator `φ̄^i`. -/
def zGen01 (i : ℕ) : ZForm := [(0, 1 <<< i, 1)]

/-- Wedge product of two `ZForm`s on `n` complex dimensions (normalized). -/
def zWedge (n : ℕ) (f g : ZForm) : ZForm :=
  f.foldl (fun acc t₁ =>
    g.foldl (fun acc2 t₂ =>
      if (t₁.1 &&& t₂.1) == 0 && (t₁.2.1 &&& t₂.2.1) == 0 then
        let sgn := signPow (invMask n t₁.1 t₂.1 + invMask n t₁.2.1 t₂.2.1 +
          popMask n t₁.2.1 * popMask n t₂.1)
        zInsert (t₁.1 ||| t₂.1) (t₁.2.1 ||| t₂.2.1) (t₁.2.2 * t₂.2.2 * sgn) acc2
      else acc2) acc) []

/-- Complex conjugation on real/integer `ZForm`s (normalized). -/
def zConj (n : ℕ) (f : ZForm) : ZForm :=
  f.foldr (fun t acc =>
    let sgn := signPow (popMask n t.1 * popMask n t.2.1)
    zInsert t.2.1 t.1 (t.2.2 * sgn) acc) []

/-- Exterior derivative of a single basis monomial `(mI, mK)` with coeff `c`. -/
def zExtDerivTerm (n : ℕ) (dGenZ : ℕ → ZForm) (mI mK : ℕ) (c : ℤ) : ZForm :=
  let hPart := (List.range n).foldl (fun acc a =>
    if mI.testBit a then
      let sgn := signPow (posMask a mI)
      let rem := mI ^^^ (1 <<< a)
      zAdd (zWedge n (dGenZ a) [(rem, mK, c * sgn)]) acc
    else acc) []
  (List.range n).foldl (fun acc b =>
    if mK.testBit b then
      let sgn := signPow (popMask n mI + posMask b mK)
      let rem := mK ^^^ (1 <<< b)
      zAdd (zWedge n (zConj n (dGenZ b)) [(mI, rem, c * sgn)]) acc
    else acc) hPart

/-- Exterior derivative of a `ZForm` on `n` complex dimensions. -/
def zExtDeriv (n : ℕ) (dGenZ : ℕ → ZForm) (f : ZForm) : ZForm :=
  f.foldl (fun acc t => zAdd (zExtDerivTerm n dGenZ t.1 t.2.1 t.2.2) acc) []

/-- Coefficient of a specific bitmask `(mI, mK)` in a `ZForm`. -/
def zCoeff (mI mK : ℕ) (f : ZForm) : ℤ :=
  f.foldl (fun acc t => if t.1 == mI && t.2.1 == mK then acc + t.2.2 else acc) 0

/-- Top-volume coefficient `((1 <<< n) - 1, (1 <<< n) - 1)` of a `ZForm`. -/
def zTopCoeff (n : ℕ) (f : ZForm) : ℤ :=
  zCoeff ((1 <<< n) - 1) ((1 <<< n) - 1) f

/-- Evaluation map from computable `ZForm` into mathematical `BidegForm n`. -/
noncomputable def evalZForm (n : ℕ) : ZForm → BidegForm n
  | [] => 0
  | (mI, mK, c) :: rest => (c : ℂ) • mon (decodeMask n mI) (decodeMask n mK) + evalZForm n rest

/-! ### Part 3: Soundness Bridge from `ZForm` to `BidegForm n` -/

lemma evalZForm_nil (n : ℕ) : evalZForm n [] = 0 := rfl

lemma evalZForm_cons (n mI mK : ℕ) (c : ℤ) (rest : ZForm) :
    evalZForm n ((mI, mK, c) :: rest) =
      (c : ℂ) • mon (decodeMask n mI) (decodeMask n mK) + evalZForm n rest := rfl

lemma evalZForm_zInsert (n mI mK : ℕ) (c : ℤ) (f : ZForm) :
    evalZForm n (zInsert mI mK c f) =
      (c : ℂ) • mon (decodeMask n mI) (decodeMask n mK) + evalZForm n f := by
  induction f with
  | nil =>
    unfold zInsert
    by_cases hc : c = 0
    · subst hc; simp [evalZForm]
    · simp [hc, evalZForm]
  | cons t rest ih =>
    rcases t with ⟨i, k, d⟩
    unfold zInsert
    by_cases heq : mI = i ∧ mK = k
    · rcases heq with ⟨rfl, rfl⟩
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
      by_cases hs : c + d = 0
      · have hs' : (c : ℂ) + (d : ℂ) = 0 := by exact_mod_cast hs
        simp only [hs, beq_self_eq_true, ↓reduceIte, evalZForm_cons]
        rw [← add_assoc, ← add_smul, hs', zero_smul, zero_add]
      · simp only [beq_iff_eq, hs, ↓reduceIte, evalZForm_cons, Int.cast_add, add_smul, add_assoc]
    · have hbeq : (mI == i && mK == k) = false := by
        cases h1 : (mI == i) <;> cases h2 : (mK == k) <;> simp_all
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hlt hc
      · have hc0 : c = 0 := by simpa using hc
        subst hc0; simp [evalZForm_cons]
      · simp [evalZForm_cons]
      · simp only [evalZForm_cons, ih]
        abel

lemma evalZForm_zNorm (n : ℕ) (f : ZForm) : evalZForm n (zNorm f) = evalZForm n f := by
  unfold zNorm
  induction f with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨i, k, d⟩
    simp only [List.foldr_cons, evalZForm_zInsert, evalZForm_cons, ih]

lemma evalZForm_zAdd (n : ℕ) (f g : ZForm) :
    evalZForm n (zAdd f g) = evalZForm n f + evalZForm n g := by
  unfold zAdd
  induction f with
  | nil => simp [evalZForm_zNorm, evalZForm_nil]
  | cons t rest ih =>
    rcases t with ⟨i, k, d⟩
    simp only [List.foldr_cons, evalZForm_zInsert, evalZForm_cons, ih, add_assoc]

lemma signPow_eq_neg_one_pow (k : ℕ) : signPow k = (-1 : ℤ) ^ k := by
  unfold signPow
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hmod : 2 * m % 2 = 0 := by omega
    simp only [hmod, ↓reduceIte, pow_mul]; norm_num
  · have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
    simp only [hmod, ↓reduceIte, pow_add, pow_mul]; norm_num

lemma foldl_add_shift {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + f a), ih (f a), Nat.add_assoc]

lemma foldl_count_range (k : ℕ) (p : ℕ → Bool) :
    (List.range k).foldl (fun acc i => if p i then acc + 1 else acc) 0 =
      ((Finset.range k).filter fun i => p i = true).card := by
  have hgen : ∀ n init, (List.range n).foldl (fun acc i => if p i then acc + 1 else acc) init =
      init + ((Finset.range n).filter fun i => p i = true).card := by
    intro n
    induction n with
    | zero => intro init; simp
    | succ n ih =>
      intro init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih init, Finset.range_add_one, Finset.filter_insert]
      cases hp : p n
      · simp
      · have hnot : n ∉ (Finset.range n).filter (fun i => p i = true) := by
          simp
        simp [Finset.card_insert_of_notMem hnot, Nat.add_assoc]
  simpa using hgen k 0

lemma popMask_eq_card (n m : ℕ) : popMask n m = (decodeMask n m).card := by
  unfold popMask decodeMask
  rw [foldl_count_range]
  apply Finset.card_bij (fun i hi => ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.mem_filter.mp hi).2
  · intro i₁ _ i₂ _ h; exact congrArg Fin.val h
  · intro ⟨i, hi⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hmem⟩, rfl⟩

lemma posMask_eq_posIn (n m : ℕ) (a : Fin n) :
    posMask a.val m = posIn a (decodeMask n m) := by
  unfold posMask posIn decodeMask
  rw [foldl_count_range]
  apply Finset.card_bij (fun i hi => ⟨i, lt_trans (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) a.isLt⟩)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.2, Finset.mem_range.mp hi.1⟩
  · intro i₁ _ i₂ _ h; exact congrArg Fin.val h
  · intro ⟨i, hi⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmem.2, hmem.1⟩, rfl⟩

lemma invMask_eq_card (n m₁ m₂ : ℕ) :
    invMask n m₁ m₂ =
      ((decodeMask n m₁ ×ˢ decodeMask n m₂).filter (fun p => p.2 < p.1)).card := by
  unfold invMask
  have hstep : ∀ k init,
      (List.range k).foldl (fun acc a =>
        if m₁.testBit a then
          acc + (List.range a).foldl (fun acc2 b => if m₂.testBit b then acc2 + 1 else acc2) 0
        else acc) init =
      init + (Finset.range k).sum (fun a =>
        if m₁.testBit a then ((Finset.range a).filter fun b => m₂.testBit b = true).card else 0) := by
    intro k
    induction k with
    | zero => intro init; simp
    | succ k ih =>
      intro init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih init, Finset.sum_range_succ, foldl_count_range]
      split_ifs <;> omega
  rw [hstep n 0, zero_add]
  have hcard : ((decodeMask n m₁ ×ˢ decodeMask n m₂).filter (fun p => p.2 < p.1)).card =
      (decodeMask n m₁).sum (fun a : Fin n => ((decodeMask n m₂).filter (fun b : Fin n => b < a)).card) := by
    have hbi : (decodeMask n m₁ ×ˢ decodeMask n m₂).filter (fun p => p.2 < p.1) =
        (decodeMask n m₁).biUnion (fun a : Fin n =>
          ((decodeMask n m₂).filter (fun b : Fin n => b < a)).map
            ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨⟨ha, hb⟩, hlt⟩
        exact ⟨a, ha, b, ⟨hb, hlt⟩, rfl⟩
      · rintro ⟨a', ha', b', ⟨hb', hlt'⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨⟨ha', hb'⟩, hlt'⟩
    rw [hbi, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro a _
      exact Finset.card_map _
    · intro a₁ _ a₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_map] at h1 h2
      rcases h1 with ⟨_, _, he1⟩; rcases h2 with ⟨_, _, he2⟩
      exact hne ((Prod.mk.inj he1).1.trans (Prod.mk.inj he2).1.symm)
  rw [hcard]
  have hsum : (Finset.range n).sum (fun a =>
      if m₁.testBit a then ((Finset.range a).filter fun b => m₂.testBit b = true).card else 0) =
      (Finset.univ : Finset (Fin n)).sum (fun a =>
      if m₁.testBit a.val then ((decodeMask n m₂).filter (fun b : Fin n => b < a)).card else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (f := fun a =>
      if m₁.testBit a then ((Finset.range a).filter fun b => m₂.testBit b = true).card else 0)]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs
    · simpa [posIn, posMask, foldl_count_range] using posMask_eq_posIn n m₂ a
    · rfl
  rw [hsum, ← Finset.sum_filter]
  rfl

lemma testBit_eq_false_of_lt_two_pow {m k : ℕ} (h : m < 2 ^ k) : m.testBit k = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  rfl

lemma decodeMask_disjoint_iff {n m₁ m₂ : ℕ} (hm₁ : m₁ < 2 ^ n) (_hm₂ : m₂ < 2 ^ n) :
    (m₁ &&& m₂) == 0 ↔ Disjoint (decodeMask n m₁) (decodeMask n m₂) := by
  rw [beq_iff_eq, Finset.disjoint_left]
  constructor
  · intro h a ha1 ha2
    simp only [decodeMask, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
    have hbit := congrArg (fun x => x.testBit a.val) h
    simp [Nat.testBit_and, ha1, ha2] at hbit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < n
    · by_contra hne
      have h1 : m₁.testBit i = true := by cases h1 : m₁.testBit i <;> simp_all
      have h2 : m₂.testBit i = true := by cases h2 : m₂.testBit i <;> simp_all
      have ha1 : (⟨i, hi⟩ : Fin n) ∈ decodeMask n m₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      have ha2 : (⟨i, hi⟩ : Fin n) ∈ decodeMask n m₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      exact h ha1 ha2
    · have h1 : m₁.testBit i = false := testBit_eq_false_of_lt_two_pow
        (lt_of_lt_of_le hm₁ (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hi)))
      simp [h1]

lemma decodeMask_or (n m₁ m₂ : ℕ) :
    decodeMask n (m₁ ||| m₂) = decodeMask n m₁ ∪ decodeMask n m₂ := by
  ext a
  simp [decodeMask, Nat.testBit_or]

lemma decodeMask_xor_bit {n m : ℕ} {a : Fin n} (ha : m.testBit a.val = true) :
    decodeMask n (m ^^^ (1 <<< a.val)) = (decodeMask n m).erase a := by
  ext i
  simp only [decodeMask, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    Nat.testBit_xor, Nat.testBit_shiftLeft]
  have h1 : Nat.testBit 1 (i.val - a.val) = decide (i.val - a.val = 0) := by
    cases hd : i.val - a.val with
    | zero => rfl
    | succ d =>
      simp only [Nat.succ_ne_zero, decide_false]
      exact testBit_eq_false_of_lt_two_pow (by
        have : 2 ≤ 2 ^ (d + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega)
  rw [h1]
  by_cases hi : i = a
  · subst hi; simp [ha]
  · have hne : i.val ≠ a.val := Fin.val_ne_of_ne hi
    have hbit : (decide (a ≤ i) && decide (i.val - a.val = 0)) = false := by
      by_cases hle : a ≤ i
      · have hle' : a.val ≤ i.val := hle
        have hsub : i.val - a.val ≠ 0 := by omega
        simp [hle, hsub]
      · simp [hle]
    simp [hi, hbit]

/-- Bitmask validity: all masks in `f` are strictly below `2 ^ n`. -/
def zValid (n : ℕ) (f : ZForm) : Bool :=
  f.all fun t => decide (t.1 < 2 ^ n ∧ t.2.1 < 2 ^ n)

lemma zValid_iff (n : ℕ) (f : ZForm) :
    zValid n f = true ↔ ∀ t ∈ f, t.1 < 2 ^ n ∧ t.2.1 < 2 ^ n := by
  simp [zValid]

lemma decodeMask_top (n : ℕ) : decodeMask n ((1 <<< n) - 1) = Finset.univ := by
  ext i
  simp only [decodeMask, Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 : (1 <<< n) - 1 = 2 ^ n - 1 := by simp [Nat.shiftLeft_eq]
  rw [h1, Nat.testBit_two_pow_sub_one]
  simp [i.isLt]

lemma decodeMask_inj {n m₁ m₂ : ℕ} (hm₁ : m₁ < 2 ^ n) (hm₂ : m₂ < 2 ^ n)
    (heq : decodeMask n m₁ = decodeMask n m₂) : m₁ = m₂ := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have hmem := Finset.ext_iff.mp heq ⟨i, hi⟩
    simp only [decodeMask, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    cases h1 : m₁.testBit i <;> cases h2 : m₂.testBit i <;> simp_all
  · have h1 := testBit_eq_false_of_lt_two_pow
      (lt_of_lt_of_le hm₁ (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hi)))
    have h2 := testBit_eq_false_of_lt_two_pow
      (lt_of_lt_of_le hm₂ (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hi)))
    rw [h1, h2]

lemma evalZForm_apply {n mI mK : ℕ} {f : ZForm}
    (hf : zValid n f = true) (hmI : mI < 2 ^ n) (hmK : mK < 2 ^ n) :
    evalZForm n f (decodeMask n mI, decodeMask n mK) = (zCoeff mI mK f : ℂ) := by
  have hgen : ∀ (l : ZForm) (init : ℤ), zValid n l = true →
      (init : ℂ) + evalZForm n l (decodeMask n mI, decodeMask n mK) =
        ((l.foldl (fun acc t => if t.1 == mI && t.2.1 == mK then acc + t.2.2 else acc) init : ℤ) : ℂ) := by
    intro l
    induction l with
    | nil => intro init _; simp [evalZForm]
    | cons t rest ih =>
      intro init hl
      rcases t with ⟨i, k, c⟩
      rw [zValid_iff] at hl
      have ht : i < 2 ^ n ∧ k < 2 ^ n := hl (i, k, c) (List.mem_cons_self ..)
      have hrest : zValid n rest = true :=
        (zValid_iff n rest).mpr fun x hx => hl x (List.mem_cons_of_mem _ hx)
      simp only [List.foldl_cons, evalZForm_cons, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul, mon_apply]
      by_cases heq : i = mI ∧ k = mK
      · rcases heq with ⟨rfl, rfl⟩
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, mul_one]
        rw [← ih (init + c) hrest, Int.cast_add, add_assoc]
      · have hne : (decodeMask n i, decodeMask n k) ≠ (decodeMask n mI, decodeMask n mK) := by
          intro hpair
          have h1 := decodeMask_inj ht.1 hmI (congrArg Prod.fst hpair)
          have h2 := decodeMask_inj ht.2 hmK (congrArg Prod.snd hpair)
          exact heq ⟨h1, h2⟩
        have hbeq : (i == mI && k == mK) = false := by
          cases h1 : (i == mI) <;> cases h2 : (k == mK) <;> simp_all
        simp only [hne, hbeq, ↓reduceIte, Bool.false_eq_true, mul_zero, zero_add]
        exact ih init hrest
  simpa [zCoeff] using hgen f 0 hf

lemma evalZForm_topCoeff {n : ℕ} {f : ZForm} (hf : zValid n f = true) :
    topCoeff (evalZForm n f) = (zTopCoeff n f : ℂ) := by
  have hlt : (1 <<< n) - 1 < 2 ^ n := by
    rw [Nat.shiftLeft_eq, one_mul]; exact Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos
  unfold topCoeff zTopCoeff
  rw [← decodeMask_top n]
  exact evalZForm_apply hf hlt hlt

lemma evalZForm_zConj (n : ℕ) (f : ZForm) :
    evalZForm n (zConj n f) = conjForm (evalZForm n f) := by
  unfold zConj
  induction f with
  | nil => simp [evalZForm, conjForm_zero]
  | cons t rest ih =>
    rcases t with ⟨i, k, c⟩
    simp only [List.foldr_cons, evalZForm_zInsert, evalZForm_cons, ih, conjForm_add,
      conjForm_smul, conjForm_mon, map_intCast, smul_smul]
    congr 1
    rw [signPow_eq_neg_one_pow, popMask_eq_card, popMask_eq_card]
    push_cast
    rfl

lemma evalZForm_zWedge {n : ℕ} {f g : ZForm} (hf : zValid n f = true) (hg : zValid n g = true) :
    evalZForm n (zWedge n f g) = wedge (evalZForm n f) (evalZForm n g) := by
  have hinner : ∀ (t₁ : ℕ × ℕ × ℤ) (l : ZForm) (acc : ZForm),
      t₁.1 < 2 ^ n → t₁.2.1 < 2 ^ n → zValid n l = true →
      evalZForm n (l.foldl (fun acc2 t₂ =>
        if (t₁.1 &&& t₂.1) == 0 && (t₁.2.1 &&& t₂.2.1) == 0 then
          let sgn := signPow (invMask n t₁.1 t₂.1 + invMask n t₁.2.1 t₂.2.1 +
            popMask n t₁.2.1 * popMask n t₂.1)
          zInsert (t₁.1 ||| t₂.1) (t₁.2.1 ||| t₂.2.1) (t₁.2.2 * t₂.2.2 * sgn) acc2
        else acc2) acc) =
      wedge ((t₁.2.2 : ℂ) • mon (decodeMask n t₁.1) (decodeMask n t₁.2.1)) (evalZForm n l) +
        evalZForm n acc := by
    intro t₁ l
    induction l with
    | nil => intro acc _ _ _; simp [evalZForm, wedge_zero_right]
    | cons t₂ rest ih =>
      intro acc ht11 ht12 hl
      rcases t₂ with ⟨i2, k2, c2⟩
      rw [zValid_iff] at hl
      have ht2 := hl (i2, k2, c2) (List.mem_cons_self ..)
      have hrest : zValid n rest = true :=
        (zValid_iff n rest).mpr fun x hx => hl x (List.mem_cons_of_mem _ hx)
      simp only [List.foldl_cons, evalZForm_cons, wedge_add_right]
      rw [ih _ ht11 ht12 hrest]
      have hterm : evalZForm n (if (t₁.1 &&& i2) == 0 && (t₁.2.1 &&& k2) == 0 then
          let sgn := signPow (invMask n t₁.1 i2 + invMask n t₁.2.1 k2 +
            popMask n t₁.2.1 * popMask n i2)
          zInsert (t₁.1 ||| i2) (t₁.2.1 ||| k2) (t₁.2.2 * c2 * sgn) acc
        else acc) =
        wedge ((t₁.2.2 : ℂ) • mon (decodeMask n t₁.1) (decodeMask n t₁.2.1))
          ((c2 : ℂ) • mon (decodeMask n i2) (decodeMask n k2)) + evalZForm n acc := by
        rw [wedge_smul_left, wedge_smul_right, wedge_mon, wedgeBasis_eq_smul_mon]
        have hdI := decodeMask_disjoint_iff ht11 ht2.1
        have hdK := decodeMask_disjoint_iff ht12 ht2.2
        by_cases hcond : Disjoint (decodeMask n t₁.1) (decodeMask n i2) ∧
            Disjoint (decodeMask n t₁.2.1) (decodeMask n k2)
        · have hb1 : ((t₁.1 &&& i2) == 0) = true := hdI.mpr hcond.1
          have hb2 : ((t₁.2.1 &&& k2) == 0) = true := hdK.mpr hcond.2
          simp only [hb1, hb2, Bool.and_self, ↓reduceIte, hcond, and_self, evalZForm_zInsert,
            decodeMask_or, smul_smul]
          congr 1
          rw [signPow_eq_neg_one_pow, invMask_eq_card, invMask_eq_card,
              popMask_eq_card, popMask_eq_card]
          unfold wedgeSign
          rw [pow_add, pow_add]
          push_cast
          ring_nf
        · have hbf : (((t₁.1 &&& i2) == 0) && ((t₁.2.1 &&& k2) == 0)) = false := by
            cases h1 : ((t₁.1 &&& i2) == 0) <;> cases h2 : ((t₁.2.1 &&& k2) == 0)
            · rfl
            · rfl
            · rfl
            · exact absurd ⟨hdI.mp h1, hdK.mp h2⟩ hcond
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, hcond, smul_zero, zero_add]
      rw [hterm]
      abel
  have houter : ∀ (l : ZForm) (acc : ZForm), zValid n l = true →
      evalZForm n (l.foldl (fun acc t₁ =>
        g.foldl (fun acc2 t₂ =>
          if (t₁.1 &&& t₂.1) == 0 && (t₁.2.1 &&& t₂.2.1) == 0 then
            let sgn := signPow (invMask n t₁.1 t₂.1 + invMask n t₁.2.1 t₂.2.1 +
              popMask n t₁.2.1 * popMask n t₂.1)
            zInsert (t₁.1 ||| t₂.1) (t₁.2.1 ||| t₂.2.1) (t₁.2.2 * t₂.2.2 * sgn) acc2
          else acc2) acc) acc) =
      wedge (evalZForm n l) (evalZForm n g) + evalZForm n acc := by
    intro l
    induction l with
    | nil => intro acc _; simp [evalZForm, wedge_zero_left]
    | cons t₁ rest ih =>
      intro acc hl
      rcases t₁ with ⟨i1, k1, c1⟩
      rw [zValid_iff] at hl
      have ht1 := hl (i1, k1, c1) (List.mem_cons_self ..)
      have hrest : zValid n rest = true :=
        (zValid_iff n rest).mpr fun x hx => hl x (List.mem_cons_of_mem _ hx)
      simp only [List.foldl_cons, evalZForm_cons, wedge_add_left]
      rw [ih _ hrest, hinner (i1, k1, c1) g acc ht1.1 ht1.2 hg]
      abel
  simpa [zWedge, evalZForm] using houter f [] hf

lemma xor_bit_lt {n m a : ℕ} (hm : m < 2 ^ n) (ha : a < n) : m ^^^ (1 <<< a) < 2 ^ n := by
  have h1 : 1 <<< a < 2 ^ n := by
    rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by norm_num) ha
  exact Nat.xor_lt_two_pow hm h1

lemma zValid_zConj {n : ℕ} {f : ZForm} (hf : zValid n f = true) :
    zValid n (zConj n f) = true := by
  have hins : ∀ mI mK c acc, mI < 2 ^ n → mK < 2 ^ n → zValid n acc = true →
      zValid n (zInsert mI mK c acc) = true := by
    intro mI mK c acc h1 h2 hacc
    induction acc with
    | nil =>
      unfold zInsert; split_ifs <;> simp [zValid, h1, h2]
    | cons t rest ih =>
      rcases t with ⟨i, k, d⟩
      rw [zValid_iff] at hacc
      have ht := hacc (i, k, d) (List.mem_cons_self ..)
      have hrest : zValid n rest = true :=
        (zValid_iff n rest).mpr fun x hx => hacc x (List.mem_cons_of_mem _ hx)
      unfold zInsert
      by_cases heq : (mI == i && mK == k) = true
      · simp only [heq, ↓reduceIte]
        by_cases hs : ((c + d) == 0) = true
        · simp only [hs]; exact hrest
        · simp only [hs]
          rw [zValid_iff]; intro x hx; rcases List.mem_cons.mp hx with rfl | hx
          · exact ht
          · exact (zValid_iff n rest).mp hrest x hx
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : keyLt (mI, mK) (i, k) = true
        · simp only [hlt, ↓reduceIte]
          by_cases hc : (c == 0) = true
          · simp only [hc, ↓reduceIte]
            rw [zValid_iff]; intro x hx; rcases List.mem_cons.mp hx with rfl | hx
            · exact ht
            · exact (zValid_iff n rest).mp hrest x hx
          · simp only [hc]
            rw [zValid_iff]; intro x hx; rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨h1, h2⟩
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact ht
              · exact (zValid_iff n rest).mp hrest x hx
        · simp only [hlt]
          rw [zValid_iff]; intro x hx; rcases List.mem_cons.mp hx with rfl | hx
          · exact ht
          · exact (zValid_iff n _).mp (ih hrest) x hx
  unfold zConj
  induction f with
  | nil => rfl
  | cons t rest ih =>
    rw [zValid_iff] at hf
    have ht := hf t (List.mem_cons_self ..)
    have hrest : zValid n rest = true :=
      (zValid_iff n rest).mpr fun x hx => hf x (List.mem_cons_of_mem _ hx)
    simp only [List.foldr_cons]
    exact hins t.2.1 t.1 _ _ ht.2 ht.1 (ih hrest)

lemma evalZForm_zExtDerivTerm {n : ℕ} {dGenZ : ℕ → ZForm}
    (hdV : ∀ i : Fin n, zValid n (dGenZ i.val) = true)
    {mI mK : ℕ} (hmI : mI < 2 ^ n) (hmK : mK < 2 ^ n) (c : ℤ) :
    evalZForm n (zExtDerivTerm n dGenZ mI mK c) =
      (c : ℂ) • extDeriv (fun i : Fin n => evalZForm n (dGenZ i.val))
        (mon (decodeMask n mI) (decodeMask n mK)) := by
  have hpart1 : ∀ k (hk : k ≤ n) (init : ZForm),
      evalZForm n ((List.range k).foldl (fun acc a =>
        if mI.testBit a then
          let sgn := signPow (posMask a mI)
          let rem := mI ^^^ (1 <<< a)
          zAdd (zWedge n (dGenZ a) [(rem, mK, c * sgn)]) acc
        else acc) init) =
      evalZForm n init + (Finset.range k).sum (fun a =>
        if h : a < n ∧ mI.testBit a = true then
          (c : ℂ) • (((-1 : ℤ) ^ posIn ⟨a, h.1⟩ (decodeMask n mI) : ℤ) : ℂ) •
            wedge (evalZForm n (dGenZ a)) (mon ((decodeMask n mI).erase ⟨a, h.1⟩) (decodeMask n mK))
        else 0) := by
    intro k
    induction k with
    | zero => intro _ init; simp
    | succ k ih =>
      intro hk init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Finset.sum_range_succ]
      have hkn : k < n := hk
      by_cases hbit : mI.testBit k = true
      · simp only [hbit, ↓reduceIte, hkn, and_self, evalZForm_zAdd]
        rw [ih (Nat.le_of_lt hkn) init]
        have hremV : zValid n [(mI ^^^ (1 <<< k), mK, c * signPow (posMask k mI))] = true := by
          simp [zValid, xor_bit_lt hmI hkn, hmK]
        rw [evalZForm_zWedge (hdV ⟨k, hkn⟩) hremV, evalZForm_cons, evalZForm_nil, add_zero,
            decodeMask_xor_bit (a := ⟨k, hkn⟩) hbit, wedge_smul_right,
            signPow_eq_neg_one_pow, posMask_eq_posIn n mI ⟨k, hkn⟩, Int.cast_mul, ← smul_smul]
        simp only [↓reduceDIte]
        rw [add_left_comm]
        congr 1
        rw [add_comm]
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte, and_false, ↓reduceDIte, add_zero]
        exact ih (Nat.le_of_lt hkn) init
  have hpart2 : ∀ k (hk : k ≤ n) (init : ZForm),
      evalZForm n ((List.range k).foldl (fun acc b =>
        if mK.testBit b then
          let sgn := signPow (popMask n mI + posMask b mK)
          let rem := mK ^^^ (1 <<< b)
          zAdd (zWedge n (zConj n (dGenZ b)) [(mI, rem, c * sgn)]) acc
        else acc) init) =
      evalZForm n init + (Finset.range k).sum (fun b =>
        if h : b < n ∧ mK.testBit b = true then
          (c : ℂ) • (((-1 : ℤ) ^ ((decodeMask n mI).card + posIn ⟨b, h.1⟩ (decodeMask n mK)) : ℤ) : ℂ) •
            wedge (conjForm (evalZForm n (dGenZ b))) (mon (decodeMask n mI) ((decodeMask n mK).erase ⟨b, h.1⟩))
        else 0) := by
    intro k
    induction k with
    | zero => intro _ init; simp
    | succ k ih =>
      intro hk init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Finset.sum_range_succ]
      have hkn : k < n := hk
      by_cases hbit : mK.testBit k = true
      · simp only [hbit, ↓reduceIte, hkn, and_self, evalZForm_zAdd]
        rw [ih (Nat.le_of_lt hkn) init]
        have hremV : zValid n [(mI, mK ^^^ (1 <<< k), c * signPow (popMask n mI + posMask k mK))] = true := by
          simp [zValid, hmI, xor_bit_lt hmK hkn]
        rw [evalZForm_zWedge (zValid_zConj (hdV ⟨k, hkn⟩)) hremV, evalZForm_zConj,
            evalZForm_cons, evalZForm_nil, add_zero,
            decodeMask_xor_bit (a := ⟨k, hkn⟩) hbit, wedge_smul_right,
            signPow_eq_neg_one_pow, popMask_eq_card, posMask_eq_posIn n mK ⟨k, hkn⟩,
            Int.cast_mul, ← smul_smul]
        simp only [↓reduceDIte]
        rw [add_left_comm]
        congr 1
        rw [add_comm]
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte, and_false, ↓reduceDIte, add_zero]
        exact ih (Nat.le_of_lt hkn) init
  unfold zExtDerivTerm
  rw [hpart2 n le_rfl, hpart1 n le_rfl, evalZForm_nil, zero_add, extDeriv_mon]
  unfold extDerivBasis
  rw [smul_add, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range]
    conv_rhs => rw [decodeMask, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    simp only [a.isLt, true_and]
    rfl
  · rw [← Fin.sum_univ_eq_sum_range]
    conv_rhs => rw [decodeMask, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    simp only [b.isLt, true_and]
    rfl

lemma evalZForm_zExtDeriv {n : ℕ} {dGenZ : ℕ → ZForm}
    (hdV : ∀ i : Fin n, zValid n (dGenZ i.val) = true)
    {f : ZForm} (hf : zValid n f = true) :
    evalZForm n (zExtDeriv n dGenZ f) =
      extDeriv (fun i : Fin n => evalZForm n (dGenZ i.val)) (evalZForm n f) := by
  have hgen : ∀ (l acc : ZForm), zValid n l = true →
      evalZForm n (l.foldl (fun acc t => zAdd (zExtDerivTerm n dGenZ t.1 t.2.1 t.2.2) acc) acc) =
      extDeriv (fun i : Fin n => evalZForm n (dGenZ i.val)) (evalZForm n l) + evalZForm n acc := by
    intro l
    induction l with
    | nil => intro acc _; simp [evalZForm, extDeriv_zero]
    | cons t rest ih =>
      intro acc hl
      rcases t with ⟨i, k, c⟩
      rw [zValid_iff] at hl
      have ht := hl (i, k, c) (List.mem_cons_self ..)
      have hrest : zValid n rest = true :=
        (zValid_iff n rest).mpr fun x hx => hl x (List.mem_cons_of_mem _ hx)
      simp only [List.foldl_cons, evalZForm_cons, extDeriv_add, extDeriv_smul]
      rw [ih _ hrest, evalZForm_zAdd, evalZForm_zExtDerivTerm hdV ht.1 ht.2 c]
      abel
  simpa [zExtDeriv, evalZForm] using hgen f [] hf

/-- Check that a `ZForm` lies in bidegree `(p, q)`. -/
def zIsBideg (n p q : ℕ) (f : ZForm) : Bool :=
  f.all fun t => decide (popMask n t.1 = p ∧ popMask n t.2.1 = q)

/-- Check that a `ZForm` lies in Hodge filtration `InHodgeFilt p k`. -/
def zInHodgeFilt (n p k : ℕ) (f : ZForm) : Bool :=
  f.all fun t => decide (p ≤ popMask n t.1 ∧ popMask n t.1 + popMask n t.2.1 = k)

lemma isBideg_evalZForm_of_zIsBideg {n p q : ℕ} {f : ZForm} (h : zIsBideg n p q f = true) :
    IsBideg p q (evalZForm n f) := by
  induction f with
  | nil => exact isBideg_zero
  | cons t rest ih =>
    simp only [zIsBideg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases t with ⟨mI, mK, c⟩
    rw [evalZForm_cons]
    apply isBideg_add
    · apply isBideg_smul
      exact isBideg_mon (popMask_eq_card n mI ▸ h.1.1) (popMask_eq_card n mK ▸ h.1.2)
    · exact ih h.2

lemma inHodgeFilt_evalZForm_of_zInHodgeFilt {n p k : ℕ} {f : ZForm}
    (h : zInHodgeFilt n p k f = true) :
    InHodgeFilt p k (evalZForm n f) := by
  induction f with
  | nil => exact inHodgeFilt_zero
  | cons t rest ih =>
    simp only [zInHodgeFilt, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases t with ⟨mI, mK, c⟩
    rw [evalZForm_cons]
    apply inHodgeFilt_add
    · apply inHodgeFilt_smul
      have hb := isBideg_mon (I := decodeMask n mI) (K := decodeMask n mK)
        (p := (decodeMask n mI).card) (q := (decodeMask n mK).card) rfl rfl
      have hf := hb.inHodgeFilt (r := p) (popMask_eq_card n mI ▸ h.1.1)
      have htot : (decodeMask n mI).card + (decodeMask n mK).card = k := by
        rw [← popMask_eq_card, ← popMask_eq_card]; exact h.1.2
      rwa [htot] at hf
    · exact ih h.2

end StelzigBetti
end
