/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.EuclideanDomain.Basic
public import Mathlib.Algebra.EuclideanDomain.Field
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Int.GCD
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import StelzigBetti.Defs.Constructions
public import StelzigBetti.Proofs.Core.ExteriorAlgebraProps

/-!
# Theorem 6 (`thm:obstructions`): Five Structural Obstructions

Proves `thm_6_structural_obstructions_proof` unconditionally:
1. **(1a) Product vanishing:** via exact slant products `slantRight` / `slantLeft` intertwining
   `extDeriv (dGenProd dA dB)` with `extDeriv dA` / `extDeriv dB`, combined with
   `HasTopCornerPositivity` and finite-dimensional dual separation.
2. **(1b) SKT non-primitivity identity at `n = 4`:** direct double-complex Leibniz expansion of
   `∂ ∂̄ (γ20 ∧ (-conjForm γ20))`.
3. **(2A & 2B) Two `2`-step `8D` coframe types:** real/imaginary skew-Hermitian reduction plus
   pure coordinate-free exterior-algebra identities (`ub ∧ (u ∧ E) - ab ∧ (a ∧ E) + (a ∧ u) ∧ Ē =
   -(a ∧ A) ∧ (ab ∧ ub)` for Type (A), and direct `a_2/a_3` elimination for Type (B)).
4. **(3) Strongly non-nilpotent `8D` LUV2023 Families I & II:** direct evaluation of `∂̄` on
   `im(∂ : Λ^{2,0} → Λ^{3,0})`.
5. **(4) Complex-phase `SL(6, ℤ)` Galois obstruction:** Gauss's lemma (`|Q.coeff 0| = 1` for every
   monic `ℚ`-divisor of `A₁.charpoly`), `gcd` contradiction when two exponents coincide, and
   Galois automorphism norm-rigidity on `w = u^g` when all three exponents are distinct.
-/

@[expose] public section

namespace StelzigBetti

private lemma isBideg_gen10 {n : ℕ} (i : Fin n) : IsBideg 1 0 (gen10 i) :=
  isBideg_mon (I := {i}) (K := ∅) (by simp) (by simp)

private lemma isBideg_gen01 {n : ℕ} (i : Fin n) : IsBideg 0 1 (gen01 i) :=
  isBideg_mon (I := ∅) (K := {i}) (by simp) (by simp)

private lemma isTotDeg_gen10 {n : ℕ} (i : Fin n) : IsTotDeg 1 (gen10 i) :=
  isTotDeg_mon (I := {i}) (K := ∅) (by simp)

private lemma isTotDeg_gen01 {n : ℕ} (i : Fin n) : IsTotDeg 1 (gen01 i) :=
  isTotDeg_mon (I := ∅) (K := {i}) (by simp)

/-! ### Part (1a): Product Vanishing (`dGenProd dA dB`) -/

section Part1a

private def splitLeft (k m : ℕ) (S : Finset (Fin (k + m))) : Finset (Fin k) :=
  Finset.univ.filter fun a : Fin k => Fin.castAdd m a ∈ S

private def splitRight (k m : ℕ) (S : Finset (Fin (k + m))) : Finset (Fin m) :=
  Finset.univ.filter fun b : Fin m => Fin.natAdd k b ∈ S

private lemma splitLeft_map_castAdd (k m : ℕ) (I : Finset (Fin k)) :
    splitLeft k m (I.map (Fin.castAddEmb m)) = I := by
  ext a; simp [splitLeft]

private lemma splitRight_map_castAdd (k m : ℕ) (I : Finset (Fin k)) :
    splitRight k m (I.map (Fin.castAddEmb m)) = ∅ := by
  ext b
  simp only [splitRight, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Fin.castAddEmb_apply, Finset.notMem_empty, iff_false]
  rintro ⟨a, _, hab⟩
  have := congrArg Fin.val hab
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

private lemma splitLeft_map_natAdd (k m : ℕ) (J : Finset (Fin m)) :
    splitLeft k m (J.map (Fin.natAddEmb k)) = ∅ := by
  ext a
  simp only [splitLeft, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Fin.natAddEmb_apply, Finset.notMem_empty, iff_false]
  rintro ⟨b, _, hab⟩
  have := congrArg Fin.val hab
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

private lemma splitRight_map_natAdd (k m : ℕ) (J : Finset (Fin m)) :
    splitRight k m (J.map (Fin.natAddEmb k)) = J := by
  ext b; simp [splitRight]

private lemma splitLeft_union (k m : ℕ) (S T : Finset (Fin (k + m))) :
    splitLeft k m (S ∪ T) = splitLeft k m S ∪ splitLeft k m T := by
  ext a; simp [splitLeft]

private lemma splitRight_union (k m : ℕ) (S T : Finset (Fin (k + m))) :
    splitRight k m (S ∪ T) = splitRight k m S ∪ splitRight k m T := by
  ext b; simp [splitRight]

private lemma union_split_eq (k m : ℕ) (S : Finset (Fin (k + m))) :
    (splitLeft k m S).map (Fin.castAddEmb m) ∪ (splitRight k m S).map (Fin.natAddEmb k) = S := by
  ext x
  simp only [Finset.mem_union, Finset.mem_map, splitLeft, splitRight, Finset.mem_filter,
    Finset.mem_univ, true_and, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) <;> assumption
  · intro hx
    by_cases hlt : x.val < k
    · left; refine ⟨⟨x.val, hlt⟩, ?_, Fin.ext rfl⟩
      convert hx using 1; exact Fin.ext rfl
    · right; refine ⟨⟨x.val - k, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
      convert hx using 1; exact Fin.ext (by simp; omega)

private lemma disjoint_castAdd_natAdd (k m : ℕ) (I : Finset (Fin k)) (J : Finset (Fin m)) :
    Disjoint (I.map (Fin.castAddEmb m)) (J.map (Fin.natAddEmb k)) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h1
  obtain ⟨b, _, hab⟩ := Finset.mem_map.mp h2
  have := congrArg Fin.val hab
  simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at this
  omega

private lemma card_eq_splitLeft_add_splitRight (k m : ℕ) (S : Finset (Fin (k + m))) :
    S.card = (splitLeft k m S).card + (splitRight k m S).card := by
  conv_lhs => rw [← union_split_eq k m S]
  rw [Finset.card_union_of_disjoint (disjoint_castAdd_natAdd k m _ _),
      Finset.card_map, Finset.card_map]

private lemma wedgeSign_castAdd_natAdd (k m : ℕ) (I : Finset (Fin k)) (J : Finset (Fin m)) :
    wedgeSign (I.map (Fin.castAddEmb m)) (J.map (Fin.natAddEmb k)) = 1 := by
  unfold wedgeSign
  have hemp : ((I.map (Fin.castAddEmb m) ×ˢ J.map (Fin.natAddEmb k)).filter
      (fun p => p.2 < p.1)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h1
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp h2
    rw [← ha, ← hb]
    change ¬ ((Fin.natAdd k b).val < (Fin.castAdd m a).val)
    simp only [Fin.val_natAdd, Fin.val_castAdd]; omega
  rw [hemp]; simp

private lemma embedLeft_zero (k m : ℕ) : embedLeft k m 0 = 0 := by simp [embedLeft]
private lemma embedRight_zero (k m : ℕ) : embedRight k m 0 = 0 := by simp [embedRight]

private lemma embedLeft_add (k m : ℕ) (α β : BidegForm k) :
    embedLeft k m (α + β) = embedLeft k m α + embedLeft k m β := by
  unfold embedLeft; rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂; rw [add_smul]

private lemma embedRight_add (k m : ℕ) (α β : BidegForm m) :
    embedRight k m (α + β) = embedRight k m α + embedRight k m β := by
  unfold embedRight; rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂; rw [add_smul]

private lemma embedLeft_smul (k m : ℕ) (c : ℂ) (α : BidegForm k) :
    embedLeft k m (c • α) = c • embedLeft k m α := by
  unfold embedLeft; rw [Finsupp.sum_smul_index']
  · simp only [Finsupp.sum, Finset.smul_sum, smul_eq_mul]
    apply Finset.sum_congr rfl; intro p _; rw [smul_smul]
  · intro p; simp

private lemma embedRight_smul (k m : ℕ) (c : ℂ) (α : BidegForm m) :
    embedRight k m (c • α) = c • embedRight k m α := by
  unfold embedRight; rw [Finsupp.sum_smul_index']
  · simp only [Finsupp.sum, Finset.smul_sum, smul_eq_mul]
    apply Finset.sum_congr rfl; intro p _; rw [smul_smul]
  · intro p; simp

private lemma embedLeft_neg (k m : ℕ) (α : BidegForm k) :
    embedLeft k m (-α) = -embedLeft k m α := by
  rw [← neg_one_smul ℂ α, embedLeft_smul, neg_one_smul]

private lemma embedRight_neg (k m : ℕ) (α : BidegForm m) :
    embedRight k m (-α) = -embedRight k m α := by
  rw [← neg_one_smul ℂ α, embedRight_smul, neg_one_smul]

private lemma embedLeft_sub (k m : ℕ) (α β : BidegForm k) :
    embedLeft k m (α - β) = embedLeft k m α - embedLeft k m β := by
  rw [sub_eq_add_neg, embedLeft_add, embedLeft_neg, ← sub_eq_add_neg]

private lemma embedRight_sub (k m : ℕ) (α β : BidegForm m) :
    embedRight k m (α - β) = embedRight k m α - embedRight k m β := by
  rw [sub_eq_add_neg, embedRight_add, embedRight_neg, ← sub_eq_add_neg]

private lemma embedLeft_sum {ι : Type*} (k m : ℕ) (s : Finset ι) (f : ι → BidegForm k) :
    embedLeft k m (s.sum f) = s.sum fun i => embedLeft k m (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [embedLeft_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, embedLeft_add, ih]

private lemma embedRight_sum {ι : Type*} (k m : ℕ) (s : Finset ι) (f : ι → BidegForm m) :
    embedRight k m (s.sum f) = s.sum fun i => embedRight k m (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [embedRight_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, embedRight_add, ih]

private lemma embedLeft_mon (k m : ℕ) (I K : Finset (Fin k)) :
    embedLeft k m (mon I K) = mon (I.map (Fin.castAddEmb m)) (K.map (Fin.castAddEmb m)) := by
  unfold embedLeft mon; rw [Finsupp.sum_single_index (by simp)]; simp

private lemma embedRight_mon (k m : ℕ) (I K : Finset (Fin m)) :
    embedRight k m (mon I K) = mon (I.map (Fin.natAddEmb k)) (K.map (Fin.natAddEmb k)) := by
  unfold embedRight mon; rw [Finsupp.sum_single_index (by simp)]; simp

private lemma wedge_embedLeft_embedRight_mon (k m : ℕ) (IA KA : Finset (Fin k))
    (IB KB : Finset (Fin m)) :
    wedge (embedLeft k m (mon IA KA)) (embedRight k m (mon IB KB)) =
      (((-1 : ℤ) ^ (KA.card * IB.card) : ℤ) : ℂ) •
        mon (IA.map (Fin.castAddEmb m) ∪ IB.map (Fin.natAddEmb k))
            (KA.map (Fin.castAddEmb m) ∪ KB.map (Fin.natAddEmb k)) := by
  rw [embedLeft_mon, embedRight_mon, wedge_mon, wedgeBasis_eq_smul_mon]
  have h1 := disjoint_castAdd_natAdd k m IA IB
  have h2 := disjoint_castAdd_natAdd k m KA KB
  simp only [h1, h2, and_self, ↓reduceIte, wedgeSign_castAdd_natAdd, Finset.card_map, one_mul]

private lemma wedgeSign_map_orderEmb {n₁ n₂ : ℕ} (e : Fin n₁ ↪ Fin n₂)
    (he : ∀ a b : Fin n₁, e a < e b ↔ a < b) (I J : Finset (Fin n₁)) :
    wedgeSign (I.map e) (J.map e) = wedgeSign I J := by
  unfold wedgeSign
  congr 1
  symm
  apply Finset.card_bij (fun p _ => (e p.1, e p.2))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map] at hp ⊢
    exact ⟨⟨⟨p.1, hp.1.1, rfl⟩, ⟨p.2, hp.1.2, rfl⟩⟩, (he p.2 p.1).mpr hp.2⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map] at hq
    obtain ⟨⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩, hlt⟩ := hq
    rw [← hae, ← hbe] at hlt
    exact ⟨(a, b), by simp [ha, hb, (he b a).mp hlt], Prod.ext hae hbe⟩

private lemma embedLeft_wedge (k m : ℕ) (α β : BidegForm k) :
    embedLeft k m (wedge α β) = wedge (embedLeft k m α) (embedLeft k m β) := by
  conv_lhs => rw [form_eq_sum_mon α, wedge_sum_left, embedLeft_sum]
  conv_rhs => rw [form_eq_sum_mon α, embedLeft_sum, wedge_sum_left]
  apply Finset.sum_congr rfl; intro p _
  rw [wedge_smul_left, embedLeft_smul, embedLeft_smul, wedge_smul_left]; congr 1
  conv_lhs => rw [form_eq_sum_mon β, wedge_sum_right, embedLeft_sum]
  conv_rhs => rw [form_eq_sum_mon β, embedLeft_sum, wedge_sum_right]
  apply Finset.sum_congr rfl; intro q _
  rw [wedge_smul_right, embedLeft_smul, embedLeft_smul, wedge_smul_right]; congr 1
  rw [embedLeft_mon, embedLeft_mon, wedge_mon, wedge_mon, wedgeBasis_eq_smul_mon,
      wedgeBasis_eq_smul_mon]
  have hd1 : Disjoint (p.1.map (Fin.castAddEmb m)) (q.1.map (Fin.castAddEmb m)) ↔ Disjoint p.1 q.1 := by
    simp [Finset.disjoint_left]
  have hd2 : Disjoint (p.2.map (Fin.castAddEmb m)) (q.2.map (Fin.castAddEmb m)) ↔ Disjoint p.2 q.2 := by
    simp [Finset.disjoint_left]
  by_cases h : Disjoint p.1 q.1 ∧ Disjoint p.2 q.2
  · have h' : Disjoint (p.1.map (Fin.castAddEmb m)) (q.1.map (Fin.castAddEmb m)) ∧
        Disjoint (p.2.map (Fin.castAddEmb m)) (q.2.map (Fin.castAddEmb m)) := ⟨hd1.mpr h.1, hd2.mpr h.2⟩
    simp only [h, h', and_self, ↓reduceIte, embedLeft_smul, embedLeft_mon, Finset.map_union,
      Finset.card_map, wedgeSign_map_orderEmb (Fin.castAddEmb m) (fun a b => Iff.rfl)]
  · have h' : ¬ (Disjoint (p.1.map (Fin.castAddEmb m)) (q.1.map (Fin.castAddEmb m)) ∧
        Disjoint (p.2.map (Fin.castAddEmb m)) (q.2.map (Fin.castAddEmb m))) :=
      fun hc => h ⟨hd1.mp hc.1, hd2.mp hc.2⟩
    simp only [h, h', ↓reduceIte, embedLeft_zero]

private lemma embedRight_wedge (k m : ℕ) (α β : BidegForm m) :
    embedRight k m (wedge α β) = wedge (embedRight k m α) (embedRight k m β) := by
  conv_lhs => rw [form_eq_sum_mon α, wedge_sum_left, embedRight_sum]
  conv_rhs => rw [form_eq_sum_mon α, embedRight_sum, wedge_sum_left]
  apply Finset.sum_congr rfl; intro p _
  rw [wedge_smul_left, embedRight_smul, embedRight_smul, wedge_smul_left]; congr 1
  conv_lhs => rw [form_eq_sum_mon β, wedge_sum_right, embedRight_sum]
  conv_rhs => rw [form_eq_sum_mon β, embedRight_sum, wedge_sum_right]
  apply Finset.sum_congr rfl; intro q _
  rw [wedge_smul_right, embedRight_smul, embedRight_smul, wedge_smul_right]; congr 1
  rw [embedRight_mon, embedRight_mon, wedge_mon, wedge_mon, wedgeBasis_eq_smul_mon,
      wedgeBasis_eq_smul_mon]
  have hd1 : Disjoint (p.1.map (Fin.natAddEmb k)) (q.1.map (Fin.natAddEmb k)) ↔ Disjoint p.1 q.1 := by
    simp [Finset.disjoint_left]
  have hd2 : Disjoint (p.2.map (Fin.natAddEmb k)) (q.2.map (Fin.natAddEmb k)) ↔ Disjoint p.2 q.2 := by
    simp [Finset.disjoint_left]
  have hord : ∀ a b : Fin m, Fin.natAddEmb k a < Fin.natAddEmb k b ↔ a < b := by
    intro a b; change k + a.val < k + b.val ↔ a.val < b.val; omega
  by_cases h : Disjoint p.1 q.1 ∧ Disjoint p.2 q.2
  · have h' : Disjoint (p.1.map (Fin.natAddEmb k)) (q.1.map (Fin.natAddEmb k)) ∧
        Disjoint (p.2.map (Fin.natAddEmb k)) (q.2.map (Fin.natAddEmb k)) := ⟨hd1.mpr h.1, hd2.mpr h.2⟩
    simp only [h, h', and_self, ↓reduceIte, embedRight_smul, embedRight_mon, Finset.map_union,
      Finset.card_map, wedgeSign_map_orderEmb (Fin.natAddEmb k) hord]
  · have h' : ¬ (Disjoint (p.1.map (Fin.natAddEmb k)) (q.1.map (Fin.natAddEmb k)) ∧
        Disjoint (p.2.map (Fin.natAddEmb k)) (q.2.map (Fin.natAddEmb k))) :=
      fun hc => h ⟨hd1.mp hc.1, hd2.mp hc.2⟩
    simp only [h, h', ↓reduceIte, embedRight_zero]

private lemma embedLeft_conjForm (k m : ℕ) (α : BidegForm k) :
    embedLeft k m (conjForm α) = conjForm (embedLeft k m α) := by
  conv_lhs => rw [form_eq_sum_mon α, conjForm_sum, embedLeft_sum]
  conv_rhs => rw [form_eq_sum_mon α, embedLeft_sum, conjForm_sum]
  apply Finset.sum_congr rfl; intro p _
  rw [conjForm_smul, embedLeft_smul, embedLeft_smul, conjForm_smul,
      conjForm_mon, embedLeft_mon, embedLeft_smul, embedLeft_mon, conjForm_mon,
      Finset.card_map, Finset.card_map]

private lemma embedRight_conjForm (k m : ℕ) (α : BidegForm m) :
    embedRight k m (conjForm α) = conjForm (embedRight k m α) := by
  conv_lhs => rw [form_eq_sum_mon α, conjForm_sum, embedRight_sum]
  conv_rhs => rw [form_eq_sum_mon α, embedRight_sum, conjForm_sum]
  apply Finset.sum_congr rfl; intro p _
  rw [conjForm_smul, embedRight_smul, embedRight_smul, conjForm_smul,
      conjForm_mon, embedRight_mon, embedRight_smul, embedRight_mon, conjForm_mon,
      Finset.card_map, Finset.card_map]

private lemma embedLeft_isTotDeg {k m d : ℕ} {α : BidegForm k} (hα : IsTotDeg d α) :
    IsTotDeg d (embedLeft k m α) := by
  rw [form_eq_sum_mon α, embedLeft_sum]
  apply isTotDeg_sum; intro p hp
  rw [embedLeft_smul, embedLeft_mon]
  apply isTotDeg_smul
  apply isTotDeg_mon
  rw [Finset.card_map, Finset.card_map]; exact hα p hp

private lemma embedRight_isTotDeg {k m d : ℕ} {β : BidegForm m} (hβ : IsTotDeg d β) :
    IsTotDeg d (embedRight k m β) := by
  rw [form_eq_sum_mon β, embedRight_sum]
  apply isTotDeg_sum; intro p hp
  rw [embedRight_smul, embedRight_mon]
  apply isTotDeg_smul
  apply isTotDeg_mon
  rw [Finset.card_map, Finset.card_map]; exact hβ p hp

private lemma dGenProd_totDeg_two {k m : ℕ} {dA : Fin k → BidegForm k} {dB : Fin m → BidegForm m}
    (hA : IsIntegrableDGA dA) (hB : IsIntegrableDGA dB) (i : Fin (k + m)) :
    IsTotDeg 2 (dGenProd dA dB i) := by
  unfold dGenProd
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [Fin.addCases_left]
    exact embedLeft_isTotDeg (isTotDeg_two_of_isIntegrable hA a)
  · simp only [Fin.addCases_right]
    exact embedRight_isTotDeg (isTotDeg_two_of_isIntegrable hB b)

private lemma extDeriv_dGenProd_embedLeft {k m : ℕ} {dA : Fin k → BidegForm k}
    {dB : Fin m → BidegForm m} (hA : IsIntegrableDGA dA) (hB : IsIntegrableDGA dB)
    (α : BidegForm k) :
    extDeriv (dGenProd dA dB) (embedLeft k m α) = embedLeft k m (extDeriv dA α) := by
  have hDegP := dGenProd_totDeg_two hA hB
  have hDegA := isTotDeg_two_of_isIntegrable hA
  have hmon : ∀ (I K : Finset (Fin k)),
      extDeriv (dGenProd dA dB) (embedLeft k m (mon I K)) = embedLeft k m (extDeriv dA (mon I K)) := by
    classical
    intro I K
    induction I using Finset.induction with
    | empty =>
      induction K using Finset.induction with
      | empty =>
        change extDeriv (dGenProd dA dB) (embedLeft k m (oneForm k)) =
          embedLeft k m (extDeriv dA (oneForm k))
        have h1 : embedLeft k m (oneForm k) = oneForm (k + m) := by
          rw [oneForm, oneForm, embedLeft_mon, Finset.map_empty]
        rw [h1, extDeriv_one, extDeriv_one, embedLeft_zero]
      | insert b K hb ihK =>
        have hm : mon ∅ (insert b K) =
            (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) • wedge (gen01 b) (mon ∅ K) := by
          rw [wedge_gen01_mon_of_notMem hb, Finset.card_empty, zero_add, smul_smul]
          have hsq : (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) = 1 := by
            norm_cast; exact neg_one_pow_mul_self_int _
          rw [hsq, one_smul]
        rw [hm, embedLeft_smul, extDeriv_smul, extDeriv_smul, embedLeft_smul]
        congr 1
        have hg : embedLeft k m (gen01 b) = gen01 (Fin.castAdd m b) := by
          rw [gen01, embedLeft_mon, Finset.map_empty, Finset.map_singleton]; rfl
        rw [embedLeft_wedge, hg, extDeriv_wedge_gen01 hDegP, extDeriv_wedge_gen01 hDegA,
            embedLeft_sub, embedLeft_wedge, embedLeft_wedge, hg, ihK]
        simp only [dGenProd, Fin.addCases_left, ← embedLeft_conjForm]
    | insert a I ha ihI =>
      have hm : mon (insert a I) K =
          (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) • wedge (gen10 a) (mon I K) := by
        rw [wedge_gen10_mon_of_notMem ha, smul_smul]
        have hsq : (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) = 1 := by
          norm_cast; exact neg_one_pow_mul_self_int _
        rw [hsq, one_smul]
      rw [hm, embedLeft_smul, extDeriv_smul, extDeriv_smul, embedLeft_smul]
      congr 1
      have hg : embedLeft k m (gen10 a) = gen10 (Fin.castAdd m a) := by
        rw [gen10, embedLeft_mon, Finset.map_empty, Finset.map_singleton]; rfl
      rw [embedLeft_wedge, hg, extDeriv_wedge_gen10 hDegP, extDeriv_wedge_gen10 hDegA,
          embedLeft_sub, embedLeft_wedge, embedLeft_wedge, hg, ihI]
      simp [dGenProd]
  conv_lhs => rw [form_eq_sum_mon α, embedLeft_sum, extDeriv_sum]
  conv_rhs => rw [form_eq_sum_mon α, extDeriv_sum, embedLeft_sum]
  apply Finset.sum_congr rfl; intro p _
  rw [embedLeft_smul, extDeriv_smul, extDeriv_smul, embedLeft_smul, hmon]

private lemma extDeriv_dGenProd_embedRight {k m : ℕ} {dA : Fin k → BidegForm k}
    {dB : Fin m → BidegForm m} (hA : IsIntegrableDGA dA) (hB : IsIntegrableDGA dB)
    (β : BidegForm m) :
    extDeriv (dGenProd dA dB) (embedRight k m β) = embedRight k m (extDeriv dB β) := by
  have hDegP := dGenProd_totDeg_two hA hB
  have hDegB := isTotDeg_two_of_isIntegrable hB
  have hmon : ∀ (I K : Finset (Fin m)),
      extDeriv (dGenProd dA dB) (embedRight k m (mon I K)) = embedRight k m (extDeriv dB (mon I K)) := by
    classical
    intro I K
    induction I using Finset.induction with
    | empty =>
      induction K using Finset.induction with
      | empty =>
        change extDeriv (dGenProd dA dB) (embedRight k m (oneForm m)) =
          embedRight k m (extDeriv dB (oneForm m))
        have h1 : embedRight k m (oneForm m) = oneForm (k + m) := by
          rw [oneForm, oneForm, embedRight_mon, Finset.map_empty]
        rw [h1, extDeriv_one, extDeriv_one, embedRight_zero]
      | insert b K hb ihK =>
        have hm : mon ∅ (insert b K) =
            (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) • wedge (gen01 b) (mon ∅ K) := by
          rw [wedge_gen01_mon_of_notMem hb, Finset.card_empty, zero_add, smul_smul]
          have hsq : (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) = 1 := by
            norm_cast; exact neg_one_pow_mul_self_int _
          rw [hsq, one_smul]
        rw [hm, embedRight_smul, extDeriv_smul, extDeriv_smul, embedRight_smul]
        congr 1
        have hg : embedRight k m (gen01 b) = gen01 (Fin.natAdd k b) := by
          rw [gen01, embedRight_mon, Finset.map_empty, Finset.map_singleton]; rfl
        rw [embedRight_wedge, hg, extDeriv_wedge_gen01 hDegP, extDeriv_wedge_gen01 hDegB,
            embedRight_sub, embedRight_wedge, embedRight_wedge, hg, ihK]
        simp only [dGenProd, Fin.addCases_right, ← embedRight_conjForm]
    | insert a I ha ihI =>
      have hm : mon (insert a I) K =
          (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) • wedge (gen10 a) (mon I K) := by
        rw [wedge_gen10_mon_of_notMem ha, smul_smul]
        have hsq : (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) = 1 := by
          norm_cast; exact neg_one_pow_mul_self_int _
        rw [hsq, one_smul]
      rw [hm, embedRight_smul, extDeriv_smul, extDeriv_smul, embedRight_smul]
      congr 1
      have hg : embedRight k m (gen10 a) = gen10 (Fin.natAdd k a) := by
        rw [gen10, embedRight_mon, Finset.map_empty, Finset.map_singleton]; rfl
      rw [embedRight_wedge, hg, extDeriv_wedge_gen10 hDegP, extDeriv_wedge_gen10 hDegB,
          embedRight_sub, embedRight_wedge, embedRight_wedge, hg, ihI]
      simp [dGenProd]
  conv_lhs => rw [form_eq_sum_mon β, embedRight_sum, extDeriv_sum]
  conv_rhs => rw [form_eq_sum_mon β, extDeriv_sum, embedRight_sum]
  apply Finset.sum_congr rfl; intro p _
  rw [embedRight_smul, extDeriv_smul, extDeriv_smul, embedRight_smul, hmon]

/-- Slant contraction on the right factor: `u ∧ v ↦ ψ(v) • u`. -/
private noncomputable def slantRight {k m : ℕ} (ψ : BidegForm m →ₗ[ℂ] ℂ)
    (α : BidegForm (k + m)) : BidegForm k :=
  α.sum fun p c =>
    (c * (((-1 : ℤ) ^ ((splitLeft k m p.2).card * (splitRight k m p.1).card) : ℤ) : ℂ) *
      ψ (mon (splitRight k m p.1) (splitRight k m p.2))) •
      mon (splitLeft k m p.1) (splitLeft k m p.2)

/-- Slant contraction on the left factor: `u ∧ v ↦ φ(u) • v`. -/
private noncomputable def slantLeft {k m : ℕ} (φ : BidegForm k →ₗ[ℂ] ℂ)
    (α : BidegForm (k + m)) : BidegForm m :=
  α.sum fun p c =>
    (c * (((-1 : ℤ) ^ ((splitLeft k m p.2).card * (splitRight k m p.1).card) : ℤ) : ℂ) *
      φ (mon (splitLeft k m p.1) (splitLeft k m p.2))) •
      mon (splitRight k m p.1) (splitRight k m p.2)

private lemma slantRight_add {k m : ℕ} (ψ : BidegForm m →ₗ[ℂ] ℂ) (α β : BidegForm (k + m)) :
    slantRight ψ (α + β) = slantRight ψ α + slantRight ψ β := by
  unfold slantRight; rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂; rw [add_mul, add_mul, add_smul]

private lemma slantRight_smul {k m : ℕ} (ψ : BidegForm m →ₗ[ℂ] ℂ) (c : ℂ)
    (α : BidegForm (k + m)) : slantRight ψ (c • α) = c • slantRight ψ α := by
  unfold slantRight; rw [Finsupp.sum_smul_index']
  · simp only [Finsupp.sum, Finset.smul_sum, smul_eq_mul]
    apply Finset.sum_congr rfl; intro p _; rw [smul_smul]; congr 1; ring
  · intro p; simp

private lemma slantRight_sum {ι : Type*} {k m : ℕ} (ψ : BidegForm m →ₗ[ℂ] ℂ)
    (s : Finset ι) (f : ι → BidegForm (k + m)) :
    slantRight ψ (s.sum f) = s.sum fun i => slantRight ψ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [slantRight]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, slantRight_add, ih]

private lemma slantRight_mon {k m : ℕ} (ψ : BidegForm m →ₗ[ℂ] ℂ) (I K : Finset (Fin (k + m))) :
    slantRight ψ (mon I K) =
      (((((-1 : ℤ) ^ ((splitLeft k m K).card * (splitRight k m I).card) : ℤ) : ℂ) *
        ψ (mon (splitRight k m I) (splitRight k m K))) •
        mon (splitLeft k m I) (splitLeft k m K)) := by
  unfold slantRight mon; rw [Finsupp.sum_single_index (by simp)]; simp

private lemma slantRight_wedge_embed {k m : ℕ} (ψ : BidegForm m →ₗ[ℂ] ℂ)
    (u : BidegForm k) (v : BidegForm m) :
    slantRight ψ (wedge (embedLeft k m u) (embedRight k m v)) = ψ v • u := by
  conv_lhs => rw [form_eq_sum_mon u, embedLeft_sum, wedge_sum_left, slantRight_sum]
  conv_rhs => rw [form_eq_sum_mon u, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro p _
  rw [embedLeft_smul, wedge_smul_left, slantRight_smul, smul_comm]; congr 1
  conv_lhs => rw [form_eq_sum_mon v, embedRight_sum, wedge_sum_right, slantRight_sum]
  conv_rhs => rw [form_eq_sum_mon v, map_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl; intro q _
  rw [embedRight_smul, wedge_smul_right, slantRight_smul, map_smul, smul_eq_mul,
      wedge_embedLeft_embedRight_mon, slantRight_smul, slantRight_mon]
  simp only [splitLeft_union, splitRight_union, splitLeft_map_castAdd, splitRight_map_castAdd,
    splitLeft_map_natAdd, splitRight_map_natAdd, Finset.union_empty, Finset.empty_union, smul_smul]
  congr 1
  have hsq : (((-1 : ℤ) ^ (p.2.card * q.1.card) : ℤ) : ℂ) *
      (((-1 : ℤ) ^ (p.2.card * q.1.card) : ℤ) : ℂ) = 1 := by
    norm_cast; exact neg_one_pow_mul_self_int _
  calc v q * ((((-1 : ℤ) ^ (p.2.card * q.1.card) : ℤ) : ℂ) *
        ((((-1 : ℤ) ^ (p.2.card * q.1.card) : ℤ) : ℂ) * ψ (mon q.1 q.2)))
      = v q * (((((-1 : ℤ) ^ (p.2.card * q.1.card) : ℤ) : ℂ) *
          (((-1 : ℤ) ^ (p.2.card * q.1.card) : ℤ) : ℂ)) * ψ (mon q.1 q.2)) := by ring
    _ = v q * ψ (mon q.1 q.2) := by rw [hsq, one_mul]

private lemma slantLeft_add {k m : ℕ} (φ : BidegForm k →ₗ[ℂ] ℂ) (α β : BidegForm (k + m)) :
    slantLeft φ (α + β) = slantLeft φ α + slantLeft φ β := by
  unfold slantLeft; rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂; rw [add_mul, add_mul, add_smul]

private lemma slantLeft_smul {k m : ℕ} (φ : BidegForm k →ₗ[ℂ] ℂ) (c : ℂ)
    (α : BidegForm (k + m)) : slantLeft φ (c • α) = c • slantLeft φ α := by
  unfold slantLeft; rw [Finsupp.sum_smul_index']
  · simp only [Finsupp.sum, Finset.smul_sum, smul_eq_mul]
    apply Finset.sum_congr rfl; intro p _; rw [smul_smul]; congr 1; ring
  · intro p; simp

private lemma slantLeft_sum {ι : Type*} {k m : ℕ} (φ : BidegForm k →ₗ[ℂ] ℂ)
    (s : Finset ι) (f : ι → BidegForm (k + m)) :
    slantLeft φ (s.sum f) = s.sum fun i => slantLeft φ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [slantLeft]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, slantLeft_add, ih]

private lemma slantLeft_mon {k m : ℕ} (φ : BidegForm k →ₗ[ℂ] ℂ) (I K : Finset (Fin (k + m))) :
    slantLeft φ (mon I K) =
      (((((-1 : ℤ) ^ ((splitLeft k m K).card * (splitRight k m I).card) : ℤ) : ℂ) *
        φ (mon (splitLeft k m I) (splitLeft k m K))) •
        mon (splitRight k m I) (splitRight k m K)) := by
  unfold slantLeft mon; rw [Finsupp.sum_single_index (by simp)]; simp

private lemma slantLeft_wedge_embed {k m : ℕ} (φ : BidegForm k →ₗ[ℂ] ℂ)
    (u : BidegForm k) (v : BidegForm m) :
    slantLeft φ (wedge (embedLeft k m u) (embedRight k m v)) = φ u • v := by
  conv_lhs => rw [form_eq_sum_mon u, embedLeft_sum, wedge_sum_left, slantLeft_sum]
  conv_rhs => rw [form_eq_sum_mon u, map_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl; intro p _
  rw [embedLeft_smul, wedge_smul_left, slantLeft_smul, map_smul, smul_eq_mul, mul_smul]; congr 1
  conv_lhs => rw [form_eq_sum_mon v, embedRight_sum, wedge_sum_right, slantLeft_sum]
  conv_rhs => rw [form_eq_sum_mon v, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro q _
  rw [embedRight_smul, wedge_smul_right, slantLeft_smul, smul_comm]; congr 1
  rw [wedge_embedLeft_embedRight_mon, slantLeft_smul, slantLeft_mon]
  simp only [splitLeft_union, splitRight_union, splitLeft_map_castAdd, splitRight_map_castAdd,
    splitLeft_map_natAdd, splitRight_map_natAdd, Finset.union_empty, Finset.empty_union, smul_smul]
  congr 1
  have hsq : (((-1 : ℤ) ^ (p.2.card * q.1.card) : ℤ) : ℂ) *
      (((-1 : ℤ) ^ (p.2.card * q.1.card) : ℤ) : ℂ) = 1 := by
    norm_cast; exact neg_one_pow_mul_self_int _
  calc (((-1 : ℤ) ^ (p.2.card * q.1.card) : ℤ) : ℂ) *
        ((((-1 : ℤ) ^ (p.2.card * q.1.card) : ℤ) : ℂ) * φ (mon p.1 p.2))
      = ((((-1 : ℤ) ^ (p.2.card * q.1.card) : ℤ) : ℂ) *
          (((-1 : ℤ) ^ (p.2.card * q.1.card) : ℤ) : ℂ)) * φ (mon p.1 p.2) := by ring
    _ = φ (mon p.1 p.2) := by rw [hsq, one_mul]

private lemma mon_eq_wedge_split (k m : ℕ) (I K : Finset (Fin (k + m))) :
    mon I K = (((-1 : ℤ) ^ ((splitLeft k m K).card * (splitRight k m I).card) : ℤ) : ℂ) •
      wedge (embedLeft k m (mon (splitLeft k m I) (splitLeft k m K)))
            (embedRight k m (mon (splitRight k m I) (splitRight k m K))) := by
  rw [wedge_embedLeft_embedRight_mon, union_split_eq, union_split_eq, smul_smul]
  have hsq : (((-1 : ℤ) ^ ((splitLeft k m K).card * (splitRight k m I).card) : ℤ) : ℂ) *
      (((-1 : ℤ) ^ ((splitLeft k m K).card * (splitRight k m I).card) : ℤ) : ℂ) = 1 := by
    norm_cast; exact neg_one_pow_mul_self_int _
  rw [hsq, one_smul]

private lemma slantRight_extDeriv {k m : ℕ} {dA : Fin k → BidegForm k} {dB : Fin m → BidegForm m}
    (hA : IsIntegrableDGA dA) (hB : IsIntegrableDGA dB)
    (ψ : BidegForm m →ₗ[ℂ] ℂ) (hψ : ∀ v : BidegForm m, ψ (extDeriv dB v) = 0)
    (α : BidegForm (k + m)) :
    slantRight ψ (extDeriv (dGenProd dA dB) α) = extDeriv dA (slantRight ψ α) := by
  have hDegP := dGenProd_totDeg_two hA hB
  conv_lhs => rw [form_eq_sum_mon α, extDeriv_sum, slantRight_sum]
  conv_rhs => rw [form_eq_sum_mon α, slantRight_sum, extDeriv_sum]
  apply Finset.sum_congr rfl; intro p _
  rw [extDeriv_smul, slantRight_smul, slantRight_smul, extDeriv_smul]; congr 1
  conv_lhs => rw [mon_eq_wedge_split k m p.1 p.2]
  conv_rhs => rw [mon_eq_wedge_split k m p.1 p.2]
  rw [extDeriv_smul, slantRight_smul, slantRight_smul, extDeriv_smul]; congr 1
  rw [extDeriv_wedge hDegP (embedLeft_isTotDeg (isTotDeg_mon (I := splitLeft k m p.1)
        (K := splitLeft k m p.2) rfl)),
      extDeriv_dGenProd_embedLeft hA hB, extDeriv_dGenProd_embedRight hA hB,
      slantRight_add, slantRight_smul, slantRight_wedge_embed, slantRight_wedge_embed,
      slantRight_wedge_embed, hψ, zero_smul, smul_zero, add_zero, extDeriv_smul]

private lemma slantLeft_extDeriv {k m : ℕ} {dA : Fin k → BidegForm k} {dB : Fin m → BidegForm m}
    (hA : IsIntegrableDGA dA) (hB : IsIntegrableDGA dB)
    (φ : BidegForm k →ₗ[ℂ] ℂ) (hφd : ∀ u : BidegForm k, φ (extDeriv dA u) = 0)
    (hφdeg : ∀ (IA KA : Finset (Fin k)), IA.card + KA.card ≠ k - 1 → φ (mon IA KA) = 0)
    (α : BidegForm (k + m)) :
    slantLeft φ (extDeriv (dGenProd dA dB) α) =
      (((-1 : ℤ) ^ (k - 1) : ℤ) : ℂ) • extDeriv dB (slantLeft φ α) := by
  have hDegP := dGenProd_totDeg_two hA hB
  conv_lhs => rw [form_eq_sum_mon α, extDeriv_sum, slantLeft_sum]
  conv_rhs => rw [form_eq_sum_mon α, slantLeft_sum, extDeriv_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro p _
  rw [extDeriv_smul, slantLeft_smul, slantLeft_smul, extDeriv_smul, smul_comm]; congr 1
  conv_lhs => rw [mon_eq_wedge_split k m p.1 p.2]
  conv_rhs => rw [mon_eq_wedge_split k m p.1 p.2]
  rw [extDeriv_smul, slantLeft_smul, slantLeft_smul, extDeriv_smul, smul_comm]; congr 1
  rw [extDeriv_wedge hDegP (embedLeft_isTotDeg (isTotDeg_mon (I := splitLeft k m p.1)
        (K := splitLeft k m p.2) rfl)),
      extDeriv_dGenProd_embedLeft hA hB, extDeriv_dGenProd_embedRight hA hB,
      slantLeft_add, slantLeft_smul, slantLeft_wedge_embed, slantLeft_wedge_embed,
      slantLeft_wedge_embed, hφd, zero_smul, zero_add, extDeriv_smul]
  by_cases hd : (splitLeft k m p.1).card + (splitLeft k m p.2).card = k - 1
  · rw [hd, smul_comm]
  · rw [hφdeg _ _ hd, zero_smul, smul_zero, smul_zero]

private lemma exists_dual_vanishing_on_submodule {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Submodule ℂ V) {v : V} (hv : v ∉ S) :
    ∃ f : V →ₗ[ℂ] ℂ, f v = 1 ∧ ∀ x ∈ S, f x = 0 := by
  set q : V ⧸ S := S.mkQ v
  have hq0 : q ≠ 0 := by
    intro h; exact hv ((Submodule.Quotient.mk_eq_zero S).mp h)
  let i : ℂ →ₗ[ℂ] (V ⧸ S) := LinearMap.toSpanSingleton ℂ (V ⧸ S) q
  have hi : Function.Injective i := fun c₁ c₂ h =>
    smul_left_injective ℂ hq0 h
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl (LinearMap.range i)
  let projRange : (V ⧸ S) →ₗ[ℂ] LinearMap.range i := Submodule.projectionOnto (LinearMap.range i) T hT
  let iEquiv : ℂ ≃ₗ[ℂ] LinearMap.range i := LinearEquiv.ofInjective i hi
  let proj : (V ⧸ S) →ₗ[ℂ] ℂ := iEquiv.symm.toLinearMap.comp projRange
  let f : V →ₗ[ℂ] ℂ := proj.comp S.mkQ
  refine ⟨f, ?_, ?_⟩
  · change iEquiv.symm (projRange q) = 1
    have hq_eq : q = (iEquiv 1 : V ⧸ S) := by simp [iEquiv, i]
    rw [hq_eq, Submodule.projectionOnto_apply_left hT (iEquiv 1), LinearEquiv.symm_apply_apply]
  · intro x hx
    have hmk : S.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hx
    change proj (S.mkQ x) = 0
    rw [hmk, map_zero]

private lemma product_vanishing_proof (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (dA : Fin k → BidegForm k) (dB : Fin m → BidegForm m)
    (hA : IsIntegrableDGA dA) (hB : IsIntegrableDGA dB)
    (hPosA : HasTopCornerPositivity (extDeriv dA))
    (hPosB : HasTopCornerPositivity (extDeriv dB)) :
    HasCornerRefinedBettiZero (extDeriv (dGenProd dA dB)) := by
  intro ξ ⟨hξBideg, hξd, ζ, γ, hζBideg, hζd, hγDeg, hγd⟩
  have hDegP := dGenProd_totDeg_two hA hB
  -- Define `α_B` (left-top part of `ξ`) and `α_A` (right-top part of `ξ`)
  let evalTopA : BidegForm k →ₗ[ℂ] ℂ :=
    { toFun := fun u => u (Finset.univ, ∅)
      map_add' := fun u v => Finsupp.add_apply u v (Finset.univ, ∅)
      map_smul' := fun c u => Finsupp.smul_apply c u (Finset.univ, ∅) }
  let evalTopB : BidegForm m →ₗ[ℂ] ℂ :=
    { toFun := fun v => v (Finset.univ, ∅)
      map_add' := fun u v => Finsupp.add_apply u v (Finset.univ, ∅)
      map_smul' := fun c u => Finsupp.smul_apply c u (Finset.univ, ∅) }
  set αB : BidegForm m := slantLeft evalTopA ξ
  set αA : BidegForm k := slantRight evalTopB ξ
  set volA : BidegForm k := mon Finset.univ ∅
  set volB : BidegForm m := mon Finset.univ ∅
  -- Decompose `ξ = wedge (embedLeft volA) (embedRight αB) + wedge (embedLeft αA) (embedRight volB)`
  have hξ_decomp : ξ = wedge (embedLeft k m volA) (embedRight k m αB) +
      wedge (embedLeft k m αA) (embedRight k m volB) := by
    have hmon_decomp : ∀ p ∈ ξ.support,
        mon p.1 p.2 =
          wedge (embedLeft k m volA) (embedRight k m (slantLeft evalTopA (mon p.1 p.2))) +
          wedge (embedLeft k m (slantRight evalTopB (mon p.1 p.2))) (embedRight k m volB) := by
      intro p hp
      obtain ⟨hIcard, hKcard⟩ := hξBideg p hp
      have hKempty : p.2 = ∅ := Finset.card_eq_zero.mp hKcard
      rw [hKempty]
      have hKL : splitLeft k m (∅ : Finset (Fin (k + m))) = ∅ := by ext a; simp [splitLeft]
      have hKR : splitRight k m (∅ : Finset (Fin (k + m))) = ∅ := by ext b; simp [splitRight]
      have hsum := card_eq_splitLeft_add_splitRight k m p.1
      have hLle : (splitLeft k m p.1).card ≤ k := by simpa using Finset.card_le_univ (splitLeft k m p.1)
      have hRle : (splitRight k m p.1).card ≤ m := by simpa using Finset.card_le_univ (splitRight k m p.1)
      rw [slantLeft_mon, slantRight_mon, hKL, hKR]
      simp only [Finset.card_empty, zero_mul, pow_zero, Int.cast_one, one_mul, evalTopA, evalTopB,
        LinearMap.coe_mk, AddHom.coe_mk, mon_apply]
      by_cases hfullL : (splitLeft k m p.1).card = k
      · have hLu : splitLeft k m p.1 = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hfullL)
        have hRne : splitRight k m p.1 ≠ Finset.univ := by
          intro h; have := congrArg Finset.card h; simp at this; omega
        have hneR : (splitRight k m p.1, (∅ : Finset (Fin m))) ≠ (Finset.univ, ∅) :=
          fun h => hRne (congrArg Prod.fst h)
        simp only [hLu, hneR, ↓reduceIte, one_smul, zero_smul, embedLeft_zero, wedge_zero_left,
          add_zero, volA]
        rw [wedge_embedLeft_embedRight_mon]
        simp only [Finset.card_empty, zero_mul, pow_zero, Int.cast_one, one_smul, Finset.map_empty,
          Finset.empty_union, ← hLu, union_split_eq]
      · have hfullR : (splitRight k m p.1).card = m := by omega
        have hRu : splitRight k m p.1 = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hfullR)
        have hLne : splitLeft k m p.1 ≠ Finset.univ := by
          intro h; have := congrArg Finset.card h; simp at this; omega
        have hneL : (splitLeft k m p.1, (∅ : Finset (Fin k))) ≠ (Finset.univ, ∅) :=
          fun h => hLne (congrArg Prod.fst h)
        simp only [hRu, hneL, ↓reduceIte, one_smul, zero_smul, embedRight_zero, wedge_zero_right,
          zero_add, volB]
        rw [wedge_embedLeft_embedRight_mon]
        simp only [Finset.card_empty, zero_mul, pow_zero, Int.cast_one, one_smul, Finset.map_empty,
          Finset.empty_union, ← hRu, union_split_eq]
    conv_lhs => rw [form_eq_sum_mon ξ]
    dsimp only [αB, αA]
    conv_rhs =>
      rw [form_eq_sum_mon ξ, slantLeft_sum, slantRight_sum, embedRight_sum, embedLeft_sum,
          wedge_sum_right, wedge_sum_left, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p hp
    rw [slantLeft_smul, slantRight_smul, embedRight_smul, embedLeft_smul,
        wedge_smul_right, wedge_smul_left, ← smul_add, ← hmon_decomp p hp]
  have hαB_bideg : IsBideg (m - 1) 0 αB := by
    dsimp only [αB]; rw [form_eq_sum_mon ξ, slantLeft_sum]
    apply isBideg_sum; intro p hp
    obtain ⟨hIcard, hKcard⟩ := hξBideg p hp
    have hKempty : p.2 = ∅ := Finset.card_eq_zero.mp hKcard
    rw [hKempty, slantLeft_smul, slantLeft_mon]
    apply isBideg_smul
    have hKL : splitLeft k m (∅ : Finset (Fin (k + m))) = ∅ := by ext a; simp [splitLeft]
    have hKR : splitRight k m (∅ : Finset (Fin (k + m))) = ∅ := by ext b; simp [splitRight]
    rw [hKL, hKR]
    simp only [Finset.card_empty, zero_mul, pow_zero, Int.cast_one, one_mul, evalTopA,
      LinearMap.coe_mk, AddHom.coe_mk, mon_apply]
    by_cases hL : (splitLeft k m p.1, (∅ : Finset (Fin k))) = (Finset.univ, ∅)
    · simp only [hL, ↓reduceIte, one_smul]
      have hLu : splitLeft k m p.1 = Finset.univ := congrArg Prod.fst hL
      have hsum := card_eq_splitLeft_add_splitRight k m p.1
      rw [hLu, Finset.card_univ, Fintype.card_fin] at hsum
      exact isBideg_mon (by omega) rfl
    · simp only [hL, ↓reduceIte, zero_smul]; exact isBideg_zero
  have hαA_bideg : IsBideg (k - 1) 0 αA := by
    dsimp only [αA]; rw [form_eq_sum_mon ξ, slantRight_sum]
    apply isBideg_sum; intro p hp
    obtain ⟨hIcard, hKcard⟩ := hξBideg p hp
    have hKempty : p.2 = ∅ := Finset.card_eq_zero.mp hKcard
    rw [hKempty, slantRight_smul, slantRight_mon]
    apply isBideg_smul
    have hKL : splitLeft k m (∅ : Finset (Fin (k + m))) = ∅ := by ext a; simp [splitLeft]
    have hKR : splitRight k m (∅ : Finset (Fin (k + m))) = ∅ := by ext b; simp [splitRight]
    rw [hKL, hKR]
    simp only [Finset.card_empty, zero_mul, pow_zero, Int.cast_one, one_mul, evalTopB,
      LinearMap.coe_mk, AddHom.coe_mk, mon_apply]
    by_cases hR : (splitRight k m p.1, (∅ : Finset (Fin m))) = (Finset.univ, ∅)
    · simp only [hR, ↓reduceIte, one_smul]
      have hRu : splitRight k m p.1 = Finset.univ := congrArg Prod.fst hR
      have hsum := card_eq_splitLeft_add_splitRight k m p.1
      rw [hRu, Finset.card_univ, Fintype.card_fin] at hsum
      exact isBideg_mon (by omega) rfl
    · simp only [hR, ↓reduceIte, zero_smul]; exact isBideg_zero
  -- Step 1: Prove `αB = 0 ∨ extDeriv dA volA = 0` and `αA = 0 ∨ extDeriv dB volB = 0` from `d ξ = 0`
  have hd_volA : αB = 0 ∨ extDeriv dA volA = 0 := by
    by_cases hB0 : αB = 0
    · exact Or.inl hB0
    · right
      obtain ⟨pB, hpB⟩ : ∃ pB, αB pB ≠ 0 := by
        by_contra hall; push Not at hall; exact hB0 (Finsupp.ext hall)
      have hpB_mem : pB ∈ αB.support := Finsupp.mem_support_iff.mpr hpB
      obtain ⟨hpB1, hpB2⟩ := hαB_bideg pB hpB_mem
      let evB : BidegForm m →ₗ[ℂ] ℂ :=
        { toFun := fun v => v pB
          map_add' := fun u v => Finsupp.add_apply u v pB
          map_smul' := fun c u => Finsupp.smul_apply c u pB }
      have h0 : slantRight evB (extDeriv (dGenProd dA dB) ξ) = 0 := by rw [hξd]; simp [slantRight]
      rw [hξ_decomp, extDeriv_add,
          extDeriv_wedge hDegP (embedLeft_isTotDeg (isTotDeg_mon (k := k) (I := Finset.univ) (K := ∅) (by simp))),
          extDeriv_wedge hDegP (embedLeft_isTotDeg hαA_bideg.isTotDeg),
          extDeriv_dGenProd_embedLeft hA hB, extDeriv_dGenProd_embedRight hA hB,
          extDeriv_dGenProd_embedLeft hA hB, extDeriv_dGenProd_embedRight hA hB,
          slantRight_add, slantRight_add, slantRight_add, slantRight_smul, slantRight_smul,
          slantRight_wedge_embed, slantRight_wedge_embed, slantRight_wedge_embed,
          slantRight_wedge_embed] at h0
      have hev1 : evB (extDeriv dB αB) = 0 := by
        by_contra hne
        have htot := isTotDeg_extDeriv (isTotDeg_two_of_isIntegrable hB) hαB_bideg.isTotDeg
          pB (Finsupp.mem_support_iff.mpr hne)
        omega
      have hev2 : evB volB = 0 := by
        change mon (Finset.univ : Finset (Fin m)) ∅ pB = 0
        rw [mon_apply]
        have hne : (Finset.univ, (∅ : Finset (Fin m))) ≠ pB := by
          intro h; have := congrArg (fun q => q.1.card) h; simp at this; omega
        simp [hne]
      have hev3 : evB (extDeriv dB volB) = 0 := by
        by_contra hne
        have htot := isTotDeg_extDeriv (isTotDeg_two_of_isIntegrable hB)
          (isTotDeg_mon (k := m) (I := Finset.univ) (K := ∅) (by simp))
          pB (Finsupp.mem_support_iff.mpr hne)
        omega
      simp only [hev1, hev2, hev3, zero_smul, smul_zero, add_zero] at h0
      exact (smul_eq_zero.mp h0).resolve_left hpB
  have hd_volB : αA = 0 ∨ extDeriv dB volB = 0 := by
    by_cases hA0 : αA = 0
    · exact Or.inl hA0
    · right
      obtain ⟨pA, hpA⟩ : ∃ pA, αA pA ≠ 0 := by
        by_contra hall; push Not at hall; exact hA0 (Finsupp.ext hall)
      have hpA_mem : pA ∈ αA.support := Finsupp.mem_support_iff.mpr hpA
      obtain ⟨hpA1, hpA2⟩ := hαA_bideg pA hpA_mem
      let evA : BidegForm k →ₗ[ℂ] ℂ :=
        { toFun := fun u => u pA
          map_add' := fun u v => Finsupp.add_apply u v pA
          map_smul' := fun c u => Finsupp.smul_apply c u pA }
      have h0 : slantLeft evA (extDeriv (dGenProd dA dB) ξ) = 0 := by rw [hξd]; simp [slantLeft]
      rw [hξ_decomp, extDeriv_add,
          extDeriv_wedge hDegP (embedLeft_isTotDeg (isTotDeg_mon (k := k) (I := Finset.univ) (K := ∅) (by simp))),
          extDeriv_wedge hDegP (embedLeft_isTotDeg hαA_bideg.isTotDeg),
          extDeriv_dGenProd_embedLeft hA hB, extDeriv_dGenProd_embedRight hA hB,
          extDeriv_dGenProd_embedLeft hA hB, extDeriv_dGenProd_embedRight hA hB,
          slantLeft_add, slantLeft_add, slantLeft_add, slantLeft_smul, slantLeft_smul,
          slantLeft_wedge_embed, slantLeft_wedge_embed, slantLeft_wedge_embed,
          slantLeft_wedge_embed] at h0
      have hev1 : evA (extDeriv dA volA) = 0 := by
        by_contra hne
        have htot := isTotDeg_extDeriv (isTotDeg_two_of_isIntegrable hA)
          (isTotDeg_mon (k := k) (I := Finset.univ) (K := ∅) (by simp))
          pA (Finsupp.mem_support_iff.mpr hne)
        omega
      have hev2 : evA volA = 0 := by
        change mon (Finset.univ : Finset (Fin k)) ∅ pA = 0
        rw [mon_apply]
        have hne : (Finset.univ, (∅ : Finset (Fin k))) ≠ pA := by
          intro h; have := congrArg (fun q => q.1.card) h; simp at this; omega
        simp [hne]
      have hev3 : evA (extDeriv dA αA) = 0 := by
        by_contra hne
        have htot := isTotDeg_extDeriv (isTotDeg_two_of_isIntegrable hA) hαA_bideg.isTotDeg
          pA (Finsupp.mem_support_iff.mpr hne)
        omega
      change evA (extDeriv dA (mon Finset.univ ∅)) = 0 at hev1
      change evA (mon Finset.univ ∅) = 0 at hev2
      simp only [hev1, hev2, hev3, zero_smul, smul_zero, zero_add] at h0
      have hsign : (((-1 : ℤ) ^ (k - 1 + 0) : ℤ) : ℂ) ≠ 0 := by
        exact_mod_cast pow_ne_zero _ (by norm_num : (-1 : ℤ) ≠ 0)
      have h1 := (smul_eq_zero.mp h0).resolve_left hsign
      exact (smul_eq_zero.mp h1).resolve_left hpA
  -- Step 2: Prove `ξ₁ := wedge (embedLeft volA) (embedRight αB)` is `d`-exact using `hPosA`
  have hexact1 : ∃ β₁ : BidegForm (k + m), IsTotDeg (k + m - 2) β₁ ∧
      extDeriv (dGenProd dA dB) β₁ = wedge (embedLeft k m volA) (embedRight k m αB) := by
    rcases hd_volA with hB0 | hdVolA
    · exact ⟨0, isTotDeg_zero, by rw [hB0, embedRight_zero, wedge_zero_right, extDeriv_zero]⟩
    · -- Define the submodule `SB = im(dB) + span{mon | deg ≠ m - 1}`
      let dBLin : BidegForm m →ₗ[ℂ] BidegForm m :=
        { toFun := extDeriv dB
          map_add' := extDeriv_add dB
          map_smul' := extDeriv_smul dB }
      let SdegB : Submodule ℂ (BidegForm m) :=
        Submodule.span ℂ {x | ∃ (IB KB : Finset (Fin m)), IB.card + KB.card ≠ m - 1 ∧ x = mon IB KB}
      let SB : Submodule ℂ (BidegForm m) := LinearMap.range dBLin ⊔ SdegB
      have hαB_mem : αB ∈ SB := by
        by_contra hnot
        obtain ⟨ψ, hψ1, hψ0⟩ := exists_dual_vanishing_on_submodule SB hnot
        have hψdB : ∀ v, ψ (extDeriv dB v) = 0 := fun v =>
          hψ0 _ (Submodule.mem_sup_left ⟨v, rfl⟩)
        have hψdeg : ∀ (IB KB : Finset (Fin m)), IB.card + KB.card ≠ m - 1 → ψ (mon IB KB) = 0 :=
          fun IB KB hne => hψ0 _ (Submodule.mem_sup_right (Submodule.subset_span ⟨IB, KB, hne, rfl⟩))
        have hslant_γ := congrArg (slantRight ψ) hγd
        rw [slantRight_extDeriv hA hB ψ hψdB, slantRight_add] at hslant_γ
        have hslant_ξ : slantRight ψ ξ = volA := by
          rw [hξ_decomp, slantRight_add, slantRight_wedge_embed, slantRight_wedge_embed, hψ1, one_smul]
          have hv0 : ψ volB = 0 := hψdeg Finset.univ ∅ (by simp; omega)
          rw [hv0, zero_smul, add_zero]
        have hslant_ζ_bideg : IsBideg 0 k (slantRight ψ ζ) := by
          rw [form_eq_sum_mon ζ, slantRight_sum]
          apply isBideg_sum; intro p hp
          obtain ⟨hIcard, hKcard⟩ := hζBideg p hp
          have hIempty : p.1 = ∅ := Finset.card_eq_zero.mp hIcard
          rw [hIempty, slantRight_smul, slantRight_mon]
          have hIL : splitLeft k m (∅ : Finset (Fin (k + m))) = ∅ := by ext a; simp [splitLeft]
          have hIR : splitRight k m (∅ : Finset (Fin (k + m))) = ∅ := by ext b; simp [splitRight]
          rw [hIL, hIR]
          by_cases hKR : (splitRight k m p.2).card = m - 1
          · apply isBideg_smul; apply isBideg_smul
            have hsum := card_eq_splitLeft_add_splitRight k m p.2
            exact isBideg_mon rfl (by omega)
          · rw [hψdeg ∅ (splitRight k m p.2) (by simp [hKR]), mul_zero, zero_smul, smul_zero]
            exact isBideg_zero
        have hslant_ζ_d : extDeriv dA (slantRight ψ ζ) = 0 := by
          rw [← slantRight_extDeriv hA hB ψ hψdB, hζd]; simp [slantRight]
        have hslant_γ_deg : IsTotDeg (k - 1) (slantRight ψ γ) := by
          rw [form_eq_sum_mon γ, slantRight_sum]
          apply isTotDeg_sum; intro p hp
          have hptot := hγDeg p hp
          rw [slantRight_smul, slantRight_mon]
          by_cases hR : (splitRight k m p.1).card + (splitRight k m p.2).card = m - 1
          · apply isTotDeg_smul; apply isTotDeg_smul
            have h1 := card_eq_splitLeft_add_splitRight k m p.1
            have h2 := card_eq_splitLeft_add_splitRight k m p.2
            exact isTotDeg_mon (by omega)
          · rw [hψdeg _ _ hR, mul_zero, zero_smul, smul_zero]; exact isTotDeg_zero
        rw [hslant_ξ] at hslant_γ
        have hvolA0 := hPosA volA (isBideg_mon (by simp) rfl) hdVolA
          (slantRight ψ ζ) (slantRight ψ γ) hslant_ζ_bideg hslant_ζ_d hslant_γ_deg hslant_γ
        exact mon_ne_zero Finset.univ ∅ hvolA0
      -- Extract `βB` of total degree `m - 2` with `dB βB = αB`
      obtain ⟨y1, hy1, y2, hy2, hy12⟩ := Submodule.mem_sup.mp hαB_mem
      obtain ⟨xB, hxB⟩ := hy1
      let projTot : BidegForm m → BidegForm m := fun f => f.filter fun b => b.1.card + b.2.card = m - 1
      have hproj_αB : projTot αB = αB := by
        ext b; simp only [projTot, Finsupp.filter_apply]
        by_cases h : αB b = 0
        · simp [h]
        · have hm' := hαB_bideg.isTotDeg b (Finsupp.mem_support_iff.mpr h)
          simp [hm']
      have hproj_y2 : projTot y2 = 0 := by
        refine Submodule.span_induction (p := fun y _ => projTot y = 0) ?_ ?_ ?_ ?_ hy2
        · rintro _ ⟨IB, KB, hne, rfl⟩
          ext b; simp only [projTot, Finsupp.filter_apply, mon_apply, Finsupp.zero_apply]
          by_cases heq : (IB, KB) = b
          · subst heq; simp [hne]
          · simp [heq]
        · ext b; simp [projTot, Finsupp.filter_apply]
        · intro u v _ _ hu hv
          ext b
          have hu' := congrArg (fun f => f b) hu
          have hv' := congrArg (fun f => f b) hv
          simp only [projTot, Finsupp.filter_apply, Finsupp.add_apply, Finsupp.zero_apply] at hu' hv' ⊢
          by_cases h : b.1.card + b.2.card = m - 1
          · simp only [h, ↓reduceIte] at hu' hv' ⊢; rw [hu', hv', add_zero]
          · simp only [h, ↓reduceIte]
        · intro c u _ hu
          ext b
          have hu' := congrArg (fun f => f b) hu
          simp only [projTot, Finsupp.filter_apply, Finsupp.smul_apply, Finsupp.zero_apply] at hu' ⊢
          by_cases h : b.1.card + b.2.card = m - 1
          · simp only [h, ↓reduceIte] at hu' ⊢; rw [hu', smul_zero]
          · simp only [h, ↓reduceIte]
      have hproj_eq : projTot (extDeriv dB xB) = αB := by
        have h := congrArg projTot hy12
        have hadd : projTot (y1 + y2) = projTot y1 + projTot y2 := by
          ext b; simp only [projTot, Finsupp.filter_apply, Finsupp.add_apply]; split_ifs <;> simp
        rw [hadd, hproj_y2, add_zero, hproj_αB, ← hxB] at h
        exact h
      by_cases hm1 : m = 1
      · -- For `m = 1`, `m - 1 = 0`, and every `extDeriv dB xB` has degree ≥ 1, so `αB = 0`!
        have hαB0 : αB = 0 := by
          rw [← hproj_eq]
          ext b; simp only [projTot, Finsupp.filter_apply, Finsupp.zero_apply]
          split_ifs with h0
          · by_contra hne
            rw [form_eq_sum_mon xB, extDeriv_sum] at hne
            have hmem := Finsupp.mem_support_iff.mpr hne
            obtain ⟨q, _, hqm⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hmem)
            rw [extDeriv_smul] at hqm
            have htot := isTotDeg_extDeriv (isTotDeg_two_of_isIntegrable hB)
              (isTotDeg_mon (I := q.1) (K := q.2) rfl) b (Finsupp.support_smul hqm)
            omega
          · rfl
        exact ⟨0, isTotDeg_zero, by rw [hαB0, embedRight_zero, wedge_zero_right, extDeriv_zero]⟩
      · set βB : BidegForm m := xB.filter fun b => b.1.card + b.2.card = m - 2
        have hβB_deg : IsTotDeg (m - 2) βB := by
          intro b hb
          rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hb
          by_contra h; simp [h] at hb
        have hdβB : extDeriv dB βB = αB := by
          rw [← hproj_eq]
          have hsplit : xB = βB + xB.filter (fun b => ¬ (b.1.card + b.2.card = m - 2)) := by
            ext b; simp only [βB, Finsupp.add_apply, Finsupp.filter_apply]; split_ifs <;> simp
          conv_rhs => rw [hsplit, extDeriv_add]
          have hadd : projTot (extDeriv dB βB + extDeriv dB (xB.filter fun b => ¬ (b.1.card + b.2.card = m - 2))) =
              projTot (extDeriv dB βB) + projTot (extDeriv dB (xB.filter fun b => ¬ (b.1.card + b.2.card = m - 2))) := by
            ext b; simp only [projTot, Finsupp.filter_apply, Finsupp.add_apply]; split_ifs <;> simp
          rw [hadd]
          have h1 : projTot (extDeriv dB βB) = extDeriv dB βB := by
            ext b; simp only [projTot, Finsupp.filter_apply]
            by_cases h : extDeriv dB βB b = 0
            · simp [h]
            · have ht := isTotDeg_extDeriv (isTotDeg_two_of_isIntegrable hB) hβB_deg
                b (Finsupp.mem_support_iff.mpr h)
              have : b.1.card + b.2.card = m - 1 := by omega
              simp [this]
          have h2 : projTot (extDeriv dB (xB.filter fun b => ¬ (b.1.card + b.2.card = m - 2))) = 0 := by
            ext b; simp only [projTot, Finsupp.filter_apply, Finsupp.zero_apply]
            split_ifs with hdegb
            · by_contra hne
              set r := xB.filter fun b => ¬ (b.1.card + b.2.card = m - 2)
              rw [form_eq_sum_mon r, extDeriv_sum] at hne
              obtain ⟨q, hq, hqm⟩ := Finset.mem_biUnion.mp
                (Finsupp.support_finsetSum (Finsupp.mem_support_iff.mpr hne))
              rw [extDeriv_smul] at hqm
              have hqne : q.1.card + q.2.card ≠ m - 2 := by
                rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hq
                intro heq; simp [heq] at hq
              have htot := isTotDeg_extDeriv (isTotDeg_two_of_isIntegrable hB)
                (isTotDeg_mon (I := q.1) (K := q.2) rfl) b (Finsupp.support_smul hqm)
              omega
            · rfl
          rw [h1, h2, add_zero]
        refine ⟨(((-1 : ℤ) ^ k : ℤ) : ℂ) • wedge (embedLeft k m volA) (embedRight k m βB), ?_, ?_⟩
        · apply isTotDeg_smul
          have hw := isTotDeg_wedge (embedLeft_isTotDeg (k := k) (m := m)
              (isTotDeg_mon (k := k) (I := Finset.univ) (K := ∅) (by simp)))
            (embedRight_isTotDeg hβB_deg)
          rwa [show k + (m - 2) = k + m - 2 by omega] at hw
        · rw [extDeriv_smul,
              extDeriv_wedge hDegP (embedLeft_isTotDeg (isTotDeg_mon (k := k) (I := Finset.univ) (K := ∅) (by simp))),
              extDeriv_dGenProd_embedLeft hA hB, extDeriv_dGenProd_embedRight hA hB,
              hdVolA, embedLeft_zero, wedge_zero_left, zero_add, hdβB, smul_smul]
          have hsq : (((-1 : ℤ) ^ k : ℤ) : ℂ) * (((-1 : ℤ) ^ k : ℤ) : ℂ) = 1 := by
            norm_cast; exact neg_one_pow_mul_self_int _
          rw [hsq, one_smul]
  -- Step 3: Symmetrically prove `ξ₂ := wedge (embedLeft αA) (embedRight volB)` is `d`-exact using `hPosB`
  have hexact2 : ∃ β₂ : BidegForm (k + m), IsTotDeg (k + m - 2) β₂ ∧
      extDeriv (dGenProd dA dB) β₂ = wedge (embedLeft k m αA) (embedRight k m volB) := by
    rcases hd_volB with hA0 | hdVolB
    · exact ⟨0, isTotDeg_zero, by rw [hA0, embedLeft_zero, wedge_zero_left, extDeriv_zero]⟩
    · let dALin : BidegForm k →ₗ[ℂ] BidegForm k :=
        { toFun := extDeriv dA
          map_add' := extDeriv_add dA
          map_smul' := extDeriv_smul dA }
      let SdegA : Submodule ℂ (BidegForm k) :=
        Submodule.span ℂ {x | ∃ (IA KA : Finset (Fin k)), IA.card + KA.card ≠ k - 1 ∧ x = mon IA KA}
      let SA : Submodule ℂ (BidegForm k) := LinearMap.range dALin ⊔ SdegA
      have hαA_mem : αA ∈ SA := by
        by_contra hnot
        obtain ⟨φ, hφ1, hφ0⟩ := exists_dual_vanishing_on_submodule SA hnot
        have hφdA : ∀ u, φ (extDeriv dA u) = 0 := fun u =>
          hφ0 _ (Submodule.mem_sup_left ⟨u, rfl⟩)
        have hφdeg : ∀ (IA KA : Finset (Fin k)), IA.card + KA.card ≠ k - 1 → φ (mon IA KA) = 0 :=
          fun IA KA hne => hφ0 _ (Submodule.mem_sup_right (Submodule.subset_span ⟨IA, KA, hne, rfl⟩))
        have hslant_γ := congrArg (slantLeft φ) hγd
        rw [slantLeft_extDeriv hA hB φ hφdA hφdeg, slantLeft_add] at hslant_γ
        have hslant_ξ : slantLeft φ ξ = volB := by
          rw [hξ_decomp, slantLeft_add, slantLeft_wedge_embed, slantLeft_wedge_embed, hφ1, one_smul]
          have hv0 : φ volA = 0 := hφdeg Finset.univ ∅ (by simp; omega)
          rw [hv0, zero_smul, zero_add]
        have hslant_ζ_bideg : IsBideg 0 m (slantLeft φ ζ) := by
          rw [form_eq_sum_mon ζ, slantLeft_sum]
          apply isBideg_sum; intro p hp
          obtain ⟨hIcard, hKcard⟩ := hζBideg p hp
          have hIempty : p.1 = ∅ := Finset.card_eq_zero.mp hIcard
          rw [hIempty, slantLeft_smul, slantLeft_mon]
          have hIL : splitLeft k m (∅ : Finset (Fin (k + m))) = ∅ := by ext a; simp [splitLeft]
          have hIR : splitRight k m (∅ : Finset (Fin (k + m))) = ∅ := by ext b; simp [splitRight]
          rw [hIL, hIR]
          by_cases hKL : (splitLeft k m p.2).card = k - 1
          · apply isBideg_smul; apply isBideg_smul
            have hsum := card_eq_splitLeft_add_splitRight k m p.2
            exact isBideg_mon rfl (by omega)
          · rw [hφdeg ∅ (splitLeft k m p.2) (by simp [hKL]), mul_zero, zero_smul, smul_zero]
            exact isBideg_zero
        have hslant_ζ_d : extDeriv dB (slantLeft φ ζ) = 0 := by
          have h := slantLeft_extDeriv hA hB φ hφdA hφdeg ζ
          rw [hζd] at h; simp only [slantLeft, Finsupp.sum_zero_index] at h
          have hsign : (((-1 : ℤ) ^ (k - 1) : ℤ) : ℂ) ≠ 0 := by
            exact_mod_cast pow_ne_zero _ (by norm_num : (-1 : ℤ) ≠ 0)
          exact (smul_eq_zero.mp h.symm).resolve_left hsign
        have hslant_γ_deg : IsTotDeg (m - 1) ((((-1 : ℤ) ^ (k - 1) : ℤ) : ℂ) • slantLeft φ γ) := by
          apply isTotDeg_smul
          rw [form_eq_sum_mon γ, slantLeft_sum]
          apply isTotDeg_sum; intro p hp
          have hptot := hγDeg p hp
          rw [slantLeft_smul, slantLeft_mon]
          by_cases hL : (splitLeft k m p.1).card + (splitLeft k m p.2).card = k - 1
          · apply isTotDeg_smul; apply isTotDeg_smul
            have h1 := card_eq_splitLeft_add_splitRight k m p.1
            have h2 := card_eq_splitLeft_add_splitRight k m p.2
            exact isTotDeg_mon (by omega)
          · rw [hφdeg _ _ hL, mul_zero, zero_smul, smul_zero]; exact isTotDeg_zero
        rw [hslant_ξ, ← extDeriv_smul] at hslant_γ
        have hvolB0 := hPosB volB (isBideg_mon (by simp) rfl) hdVolB
          (slantLeft φ ζ) ((((-1 : ℤ) ^ (k - 1) : ℤ) : ℂ) • slantLeft φ γ)
          hslant_ζ_bideg hslant_ζ_d hslant_γ_deg hslant_γ
        exact mon_ne_zero Finset.univ ∅ hvolB0
      obtain ⟨y1, hy1, y2, hy2, hy12⟩ := Submodule.mem_sup.mp hαA_mem
      obtain ⟨xA, hxA⟩ := hy1
      let projTot : BidegForm k → BidegForm k := fun f => f.filter fun b => b.1.card + b.2.card = k - 1
      have hproj_αA : projTot αA = αA := by
        ext b; simp only [projTot, Finsupp.filter_apply]
        by_cases h : αA b = 0
        · simp [h]
        · have hk' := hαA_bideg.isTotDeg b (Finsupp.mem_support_iff.mpr h)
          simp [hk']
      have hproj_y2 : projTot y2 = 0 := by
        refine Submodule.span_induction (p := fun y _ => projTot y = 0) ?_ ?_ ?_ ?_ hy2
        · rintro _ ⟨IA, KA, hne, rfl⟩
          ext b; simp only [projTot, Finsupp.filter_apply, mon_apply, Finsupp.zero_apply]
          by_cases heq : (IA, KA) = b
          · subst heq; simp [hne]
          · simp [heq]
        · ext b; simp [projTot, Finsupp.filter_apply]
        · intro u v _ _ hu hv
          ext b
          have hu' := congrArg (fun f => f b) hu
          have hv' := congrArg (fun f => f b) hv
          simp only [projTot, Finsupp.filter_apply, Finsupp.add_apply, Finsupp.zero_apply] at hu' hv' ⊢
          by_cases h : b.1.card + b.2.card = k - 1
          · simp only [h, ↓reduceIte] at hu' hv' ⊢; rw [hu', hv', add_zero]
          · simp only [h, ↓reduceIte]
        · intro c u _ hu
          ext b
          have hu' := congrArg (fun f => f b) hu
          simp only [projTot, Finsupp.filter_apply, Finsupp.smul_apply, Finsupp.zero_apply] at hu' ⊢
          by_cases h : b.1.card + b.2.card = k - 1
          · simp only [h, ↓reduceIte] at hu' ⊢; rw [hu', smul_zero]
          · simp only [h, ↓reduceIte]
      have hproj_eq : projTot (extDeriv dA xA) = αA := by
        have h := congrArg projTot hy12
        have hadd : projTot (y1 + y2) = projTot y1 + projTot y2 := by
          ext b; simp only [projTot, Finsupp.filter_apply, Finsupp.add_apply]; split_ifs <;> simp
        rw [hadd, hproj_y2, add_zero, hproj_αA, ← hxA] at h
        exact h
      by_cases hk1 : k = 1
      · have hαA0 : αA = 0 := by
          rw [← hproj_eq]
          ext b; simp only [projTot, Finsupp.filter_apply, Finsupp.zero_apply]
          split_ifs with h0
          · by_contra hne
            rw [form_eq_sum_mon xA, extDeriv_sum] at hne
            have hmem := Finsupp.mem_support_iff.mpr hne
            obtain ⟨q, _, hqm⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hmem)
            rw [extDeriv_smul] at hqm
            have htot := isTotDeg_extDeriv (isTotDeg_two_of_isIntegrable hA)
              (isTotDeg_mon (I := q.1) (K := q.2) rfl) b (Finsupp.support_smul hqm)
            omega
          · rfl
        exact ⟨0, isTotDeg_zero, by rw [hαA0, embedLeft_zero, wedge_zero_left, extDeriv_zero]⟩
      · set βA : BidegForm k := xA.filter fun b => b.1.card + b.2.card = k - 2
        have hβA_deg : IsTotDeg (k - 2) βA := by
          intro b hb
          rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hb
          by_contra h; simp [h] at hb
        have hdβA : extDeriv dA βA = αA := by
          rw [← hproj_eq]
          have hsplit : xA = βA + xA.filter (fun b => ¬ (b.1.card + b.2.card = k - 2)) := by
            ext b; simp only [βA, Finsupp.add_apply, Finsupp.filter_apply]; split_ifs <;> simp
          conv_rhs => rw [hsplit, extDeriv_add]
          have hadd : projTot (extDeriv dA βA + extDeriv dA (xA.filter fun b => ¬ (b.1.card + b.2.card = k - 2))) =
              projTot (extDeriv dA βA) + projTot (extDeriv dA (xA.filter fun b => ¬ (b.1.card + b.2.card = k - 2))) := by
            ext b; simp only [projTot, Finsupp.filter_apply, Finsupp.add_apply]; split_ifs <;> simp
          rw [hadd]
          have h1 : projTot (extDeriv dA βA) = extDeriv dA βA := by
            ext b; simp only [projTot, Finsupp.filter_apply]
            by_cases h : extDeriv dA βA b = 0
            · simp [h]
            · have ht := isTotDeg_extDeriv (isTotDeg_two_of_isIntegrable hA) hβA_deg
                b (Finsupp.mem_support_iff.mpr h)
              have : b.1.card + b.2.card = k - 1 := by omega
              simp [this]
          have h2 : projTot (extDeriv dA (xA.filter fun b => ¬ (b.1.card + b.2.card = k - 2))) = 0 := by
            ext b; simp only [projTot, Finsupp.filter_apply, Finsupp.zero_apply]
            split_ifs with hdegb
            · by_contra hne
              set r := xA.filter fun b => ¬ (b.1.card + b.2.card = k - 2)
              rw [form_eq_sum_mon r, extDeriv_sum] at hne
              obtain ⟨q, hq, hqm⟩ := Finset.mem_biUnion.mp
                (Finsupp.support_finsetSum (Finsupp.mem_support_iff.mpr hne))
              rw [extDeriv_smul] at hqm
              have hqne : q.1.card + q.2.card ≠ k - 2 := by
                rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hq
                intro heq; simp [heq] at hq
              have htot := isTotDeg_extDeriv (isTotDeg_two_of_isIntegrable hA)
                (isTotDeg_mon (I := q.1) (K := q.2) rfl) b (Finsupp.support_smul hqm)
              omega
            · rfl
          rw [h1, h2, add_zero]
        refine ⟨wedge (embedLeft k m βA) (embedRight k m volB), ?_, ?_⟩
        · have hw := isTotDeg_wedge (embedLeft_isTotDeg hβA_deg)
            (embedRight_isTotDeg (k := k) (m := m)
              (isTotDeg_mon (k := m) (I := Finset.univ) (K := ∅) (by simp)))
          rwa [show k - 2 + m = k + m - 2 by omega] at hw
        · rw [extDeriv_wedge hDegP (embedLeft_isTotDeg hβA_deg),
              extDeriv_dGenProd_embedLeft hA hB, extDeriv_dGenProd_embedRight hA hB,
              hdVolB, embedRight_zero, wedge_zero_right, smul_zero, add_zero, hdβA]
  obtain ⟨β₁, hβ₁deg, hβ₁d⟩ := hexact1
  obtain ⟨β₂, hβ₂deg, hβ₂d⟩ := hexact2
  exact ⟨β₁ + β₂, isTotDeg_add hβ₁deg hβ₂deg, by rw [extDeriv_add, hβ₁d, hβ₂d, ← hξ_decomp]⟩

end Part1a

/-! ### Part (1b): SKT Non-Primitivity Identity at `n = 4` -/

section Part1b

private lemma skt_identity_proof (dGen : Fin 4 → BidegForm 4) (hInt : IsIntegrableDGA dGen)
    (Ω γ20 γ11 : BidegForm 4)
    (hΩ : IsBideg 3 0 Ω) (hdΩ : extDeriv dGen Ω = 0)
    (hγ20 : IsBideg 2 0 γ20) (hγ11 : IsBideg 1 1 γ11)
    (hγ11_conj : conjForm γ11 = -γ11)
    (hdγ : extDeriv dGen (γ20 + γ11 + (-conjForm γ20)) = Ω - conjForm Ω) :
    let β := del (extDeriv dGen) γ11
    wedge Ω (conjForm Ω) - wedge β (conjForm β) =
      -(del (extDeriv dGen) (delBar (extDeriv dGen) (wedge γ20 (-conjForm γ20)))) := by
  intro β
  set d := extDeriv dGen
  set γ02 : BidegForm 4 := -conjForm γ20
  have hγ02 : IsBideg 0 2 γ02 := isBideg_neg (isBideg_conjForm hγ20)
  have hcΩ : IsBideg 0 3 (conjForm Ω) := isBideg_conjForm hΩ
  have hsplit : ∀ α, del d α + delBar d α = d α := del_add_delBar_extDeriv hInt
  have hsq : ∀ α, d (d α) = 0 := extDeriv_sq_zero hInt
  -- Expand `d(γ20 + γ11 + γ02) = Ω - conjForm Ω` into bidegrees
  have hexp : del d γ20 + (delBar d γ20 + del d γ11) + (delBar d γ11 + del d γ02) + delBar d γ02 =
      Ω - conjForm Ω := by
    have h1 := hdγ
    rw [← hsplit (γ20 + γ11 + γ02), del_add, del_add, delBar_add, delBar_add] at h1
    calc del d γ20 + (delBar d γ20 + del d γ11) + (delBar d γ11 + del d γ02) + delBar d γ02
        = (del d γ20 + del d γ11 + del d γ02) + (delBar d γ20 + delBar d γ11 + delBar d γ02) := by abel
      _ = Ω - conjForm Ω := h1
  have h30 : del d γ20 = Ω := by
    have hp := congrArg (bidegProj 3 0) hexp
    simp only [bidegProj_add, bidegProj_sub] at hp
    rw [bidegProj_of_isBideg (isBideg_del d hγ20),
        bidegProj_eq_zero_of_isBideg_ne (isBideg_delBar d hγ20) (Or.inl (by omega)),
        bidegProj_eq_zero_of_isBideg_ne (isBideg_del d hγ11) (Or.inl (by omega)),
        bidegProj_eq_zero_of_isBideg_ne (isBideg_delBar d hγ11) (Or.inl (by omega)),
        bidegProj_eq_zero_of_isBideg_ne (isBideg_del d hγ02) (Or.inl (by omega)),
        bidegProj_eq_zero_of_isBideg_ne (isBideg_delBar d hγ02) (Or.inl (by omega)),
        bidegProj_of_isBideg hΩ,
        bidegProj_eq_zero_of_isBideg_ne hcΩ (Or.inl (by omega))] at hp
    simpa using hp
  have h21 : delBar d γ20 = -β := by
    have hp := congrArg (bidegProj 2 1) hexp
    simp only [bidegProj_add, bidegProj_sub] at hp
    rw [bidegProj_eq_zero_of_isBideg_ne (isBideg_del d hγ20) (Or.inl (by omega)),
        bidegProj_of_isBideg (isBideg_delBar d hγ20),
        bidegProj_of_isBideg (isBideg_del d hγ11),
        bidegProj_eq_zero_of_isBideg_ne (isBideg_delBar d hγ11) (Or.inl (by omega)),
        bidegProj_eq_zero_of_isBideg_ne (isBideg_del d hγ02) (Or.inl (by omega)),
        bidegProj_eq_zero_of_isBideg_ne (isBideg_delBar d hγ02) (Or.inl (by omega)),
        bidegProj_eq_zero_of_isBideg_ne hΩ (Or.inl (by omega)),
        bidegProj_eq_zero_of_isBideg_ne hcΩ (Or.inl (by omega))] at hp
    simp only [zero_add, add_zero, sub_self] at hp
    exact eq_neg_of_add_eq_zero_left hp
  have h12 : del d γ02 = conjForm β := by
    have hp := congrArg (bidegProj 1 2) hexp
    simp only [bidegProj_add, bidegProj_sub] at hp
    rw [bidegProj_eq_zero_of_isBideg_ne (isBideg_del d hγ20) (Or.inl (by omega)),
        bidegProj_eq_zero_of_isBideg_ne (isBideg_delBar d hγ20) (Or.inl (by omega)),
        bidegProj_eq_zero_of_isBideg_ne (isBideg_del d hγ11) (Or.inl (by omega)),
        bidegProj_of_isBideg (isBideg_delBar d hγ11),
        bidegProj_of_isBideg (isBideg_del d hγ02),
        bidegProj_eq_zero_of_isBideg_ne (isBideg_delBar d hγ02) (Or.inl (by omega)),
        bidegProj_eq_zero_of_isBideg_ne hΩ (Or.inl (by omega)),
        bidegProj_eq_zero_of_isBideg_ne hcΩ (Or.inl (by omega))] at hp
    simp only [zero_add, add_zero, sub_self] at hp
    have hdb : delBar d γ11 = -conjForm β := by
      have h1 := delBar_conjForm_extDeriv hInt γ11
      rw [hγ11_conj, delBar_neg] at h1
      exact neg_eq_iff_eq_neg.mp h1
    rw [hdb] at hp
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; simpa [add_comm] using hp)
  have h03 : delBar d γ02 = -conjForm Ω := by
    have hp := congrArg (bidegProj 0 3) hexp
    simp only [bidegProj_add, bidegProj_sub] at hp
    rw [bidegProj_eq_zero_of_isBideg_ne (isBideg_del d hγ20) (Or.inl (by omega)),
        bidegProj_eq_zero_of_isBideg_ne (isBideg_delBar d hγ20) (Or.inl (by omega)),
        bidegProj_eq_zero_of_isBideg_ne (isBideg_del d hγ11) (Or.inl (by omega)),
        bidegProj_eq_zero_of_isBideg_ne (isBideg_delBar d hγ11) (Or.inl (by omega)),
        bidegProj_eq_zero_of_isBideg_ne (isBideg_del d hγ02) (Or.inl (by omega)),
        bidegProj_of_isBideg (isBideg_delBar d hγ02),
        bidegProj_eq_zero_of_isBideg_ne hΩ (Or.inl (by omega)),
        bidegProj_of_isBideg hcΩ] at hp
    simpa using hp
  have hdel_cΩ : del d (conjForm Ω) = 0 := by
    rw [del_conjForm_extDeriv hInt]
    have hdbΩ : delBar d Ω = 0 := by
      have h1 := hdΩ
      rw [← hsplit Ω] at h1
      have hp := congrArg (bidegProj 3 1) h1
      rw [bidegProj_add, bidegProj_zero,
          bidegProj_eq_zero_of_isBideg_ne (isBideg_del d hΩ) (Or.inl (by omega)),
          bidegProj_of_isBideg (isBideg_delBar d hΩ), zero_add] at hp
      exact hp
    rw [hdbΩ, conjForm_zero]
  have hdel_β : del d β = 0 := del_sq_zero_of_split hsplit hsq γ11
  have hβ_bideg : IsBideg 2 1 β := isBideg_del d hγ11
  -- Direct Leibniz computation of `∂ ∂̄ (γ20 ∧ γ02)`
  have hcalc : del d (delBar d (wedge γ20 γ02)) =
      wedge β (conjForm β) - wedge Ω (conjForm Ω) := by
    rw [delBar_wedge_extDeriv hInt hγ20 hγ02, h21, h03]
    simp only [add_zero, show (-1 : ℤ) ^ 2 = 1 by norm_num, Int.cast_one, one_smul]
    rw [del_add, del_wedge_extDeriv hInt (isBideg_neg hβ_bideg) hγ02,
        del_wedge_extDeriv hInt hγ20 (isBideg_neg hcΩ),
        del_neg, hdel_β, neg_zero, wedge_zero_left, zero_add, h12, h30,
        del_neg, hdel_cΩ, neg_zero, wedge_zero_right, smul_zero, add_zero,
        wedge_neg_left, wedge_neg_right]
    simp only [show (-1 : ℤ) ^ (2 + 1) = -1 by norm_num, Int.cast_neg, Int.cast_one,
      neg_one_smul, neg_neg, sub_eq_add_neg]
  rw [hcalc]
  abel

end Part1b

/-! ### Part (2A & 2B): Two 2-Step 8D Coframe Types (`IsTwoStep8DTypeA`, `IsTwoStep8DTypeB`) -/

section Part2AB

/-- Real/imaginary skew-Hermitian reduction at `n = 4`: if every skew-Hermitian corner class
(`∂ γ20 = ξ`, `∂̄ γ20 + ∂ γ11 = 0`, `conjForm γ11 = -γ11`) is `d`-exact, then
`HasCornerRefinedBettiZero (extDeriv dGen)` holds. -/
private lemma cornerRefinedBettiZero_of_skewHermitian4 {dGen : Fin 4 → BidegForm 4}
    (hInt : IsIntegrableDGA dGen)
    (hSkew : ∀ (ξ γ20 γ11 : BidegForm 4),
      IsBideg 3 0 ξ → extDeriv dGen ξ = 0 →
      IsBideg 2 0 γ20 → IsBideg 1 1 γ11 →
      conjForm γ11 = -γ11 →
      del (extDeriv dGen) γ20 = ξ →
      delBar (extDeriv dGen) γ20 + del (extDeriv dGen) γ11 = 0 →
      ∃ β : BidegForm 4, IsTotDeg 2 β ∧ extDeriv dGen β = ξ) :
    HasCornerRefinedBettiZero (extDeriv dGen) := by
  intro ξ ⟨hξBideg, hξd, ζ, γ, hζBideg, hζd, hγDeg, hγd⟩
  have hDeg := isTotDeg_two_of_isIntegrable hInt
  have hsplit := del_add_delBar_extDeriv hInt
  have hrun : ∀ (ξ' γ' : BidegForm 4),
      IsBideg 3 0 ξ' → extDeriv dGen ξ' = 0 →
      IsTotDeg 2 γ' → conjForm γ' = -γ' →
      extDeriv dGen γ' = ξ' - conjForm ξ' →
      ∃ β : BidegForm 4, IsTotDeg 2 β ∧ extDeriv dGen β = ξ' := by
    intro ξ' γ' hξ' hξ'd hγ'Deg hγ'Conj hγ'd
    set γ20 := bidegProj 2 0 γ'
    set γ11 := bidegProj 1 1 γ'
    set γ02 := bidegProj 0 2 γ'
    have hγ'decomp : γ' = γ20 + γ11 + γ02 := by
      have h1 := eq_sum_bidegProj_of_inHodgeFilt (inHodgeFilt_zero_iff.mpr hγ'Deg)
      have hIcc : Finset.Icc 0 2 = {0, 1, 2} := by decide
      rw [hIcc] at h1
      simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton] at h1
      rw [h1]; dsimp only [γ20, γ11, γ02]; abel
    have hγ11_conj : conjForm γ11 = -γ11 := by
      dsimp only [γ11]
      rw [← bidegProj_conjForm, hγ'Conj, bidegProj_neg]
    have hγ20_b : IsBideg 2 0 γ20 := isBideg_bidegProj γ'
    have hγ11_b : IsBideg 1 1 γ11 := isBideg_bidegProj γ'
    have hγ02_b : IsBideg 0 2 γ02 := isBideg_bidegProj γ'
    have hcξ' : IsBideg 0 3 (conjForm ξ') := isBideg_conjForm hξ'
    have hexp : del (extDeriv dGen) γ20 + (delBar (extDeriv dGen) γ20 + del (extDeriv dGen) γ11) +
        (delBar (extDeriv dGen) γ11 + del (extDeriv dGen) γ02) + delBar (extDeriv dGen) γ02 =
        ξ' - conjForm ξ' := by
      have h1 := hγ'd
      rw [hγ'decomp, ← hsplit (γ20 + γ11 + γ02), del_add, del_add, delBar_add, delBar_add] at h1
      calc del (extDeriv dGen) γ20 + (delBar (extDeriv dGen) γ20 + del (extDeriv dGen) γ11) +
            (delBar (extDeriv dGen) γ11 + del (extDeriv dGen) γ02) + delBar (extDeriv dGen) γ02
          = (del (extDeriv dGen) γ20 + del (extDeriv dGen) γ11 + del (extDeriv dGen) γ02) +
            (delBar (extDeriv dGen) γ20 + delBar (extDeriv dGen) γ11 + delBar (extDeriv dGen) γ02) := by abel
        _ = ξ' - conjForm ξ' := h1
    have h30 : del (extDeriv dGen) γ20 = ξ' := by
      have hp := congrArg (bidegProj 3 0) hexp
      simp only [bidegProj_add, bidegProj_sub] at hp
      rw [bidegProj_of_isBideg (isBideg_del _ hγ20_b),
          bidegProj_eq_zero_of_isBideg_ne (isBideg_delBar _ hγ20_b) (Or.inl (by omega)),
          bidegProj_eq_zero_of_isBideg_ne (isBideg_del _ hγ11_b) (Or.inl (by omega)),
          bidegProj_eq_zero_of_isBideg_ne (isBideg_delBar _ hγ11_b) (Or.inl (by omega)),
          bidegProj_eq_zero_of_isBideg_ne (isBideg_del _ hγ02_b) (Or.inl (by omega)),
          bidegProj_eq_zero_of_isBideg_ne (isBideg_delBar _ hγ02_b) (Or.inl (by omega)),
          bidegProj_of_isBideg hξ',
          bidegProj_eq_zero_of_isBideg_ne hcξ' (Or.inl (by omega))] at hp
      simpa using hp
    have h21 : delBar (extDeriv dGen) γ20 + del (extDeriv dGen) γ11 = 0 := by
      have hp := congrArg (bidegProj 2 1) hexp
      simp only [bidegProj_add, bidegProj_sub] at hp
      rw [bidegProj_eq_zero_of_isBideg_ne (isBideg_del _ hγ20_b) (Or.inl (by omega)),
          bidegProj_of_isBideg (isBideg_delBar _ hγ20_b),
          bidegProj_of_isBideg (isBideg_del _ hγ11_b),
          bidegProj_eq_zero_of_isBideg_ne (isBideg_delBar _ hγ11_b) (Or.inl (by omega)),
          bidegProj_eq_zero_of_isBideg_ne (isBideg_del _ hγ02_b) (Or.inl (by omega)),
          bidegProj_eq_zero_of_isBideg_ne (isBideg_delBar _ hγ02_b) (Or.inl (by omega)),
          bidegProj_eq_zero_of_isBideg_ne hξ' (Or.inl (by omega)),
          bidegProj_eq_zero_of_isBideg_ne hcξ' (Or.inl (by omega))] at hp
      simpa using hp
    exact hSkew ξ' γ20 γ11 hξ' hξ'd hγ20_b hγ11_b hγ11_conj h30 h21
  have h1 := hrun (ξ - conjForm ζ) (γ - conjForm γ)
    (isBideg_sub hξBideg (isBideg_conjForm hζBideg))
    (by rw [extDeriv_sub, hξd, extDeriv_conjForm hDeg, hζd, conjForm_zero, sub_self])
    (isTotDeg_sub hγDeg (isTotDeg_conjForm hγDeg))
    (by rw [conjForm_sub, conjForm_invol]; abel)
    (by rw [extDeriv_sub, extDeriv_conjForm hDeg, hγd, conjForm_add, conjForm_sub, conjForm_invol]; abel)
  have h2 := hrun (Complex.I • (ξ + conjForm ζ)) (Complex.I • (γ + conjForm γ))
    (isBideg_smul _ (isBideg_add hξBideg (isBideg_conjForm hζBideg)))
    (by rw [extDeriv_smul, extDeriv_add, hξd, extDeriv_conjForm hDeg, hζd, conjForm_zero, add_zero, smul_zero])
    (isTotDeg_smul _ (isTotDeg_add hγDeg (isTotDeg_conjForm hγDeg)))
    (by rw [conjForm_smul, conjForm_add, conjForm_invol, Complex.conj_I, neg_smul, add_comm])
    (by
      rw [extDeriv_smul, extDeriv_add, extDeriv_conjForm hDeg, hγd, conjForm_add,
          conjForm_smul, conjForm_add, conjForm_invol, Complex.conj_I, neg_smul, sub_neg_eq_add,
          ← smul_add]
      congr 1; abel)
  obtain ⟨β₁, hβ₁deg, hβ₁d⟩ := h1
  obtain ⟨β₂, hβ₂deg, hβ₂d⟩ := h2
  refine ⟨((2 : ℂ)⁻¹) • β₁ - (Complex.I * (2 : ℂ)⁻¹) • β₂,
    isTotDeg_sub (isTotDeg_smul _ hβ₁deg) (isTotDeg_smul _ hβ₂deg), ?_⟩
  rw [extDeriv_sub, extDeriv_smul, extDeriv_smul, hβ₁d, hβ₂d, smul_smul]
  have hI2 : Complex.I * (2 : ℂ)⁻¹ * Complex.I = -(2 : ℂ)⁻¹ := by
    calc Complex.I * (2 : ℂ)⁻¹ * Complex.I = (Complex.I * Complex.I) * (2 : ℂ)⁻¹ := by ring
      _ = (-1) * (2 : ℂ)⁻¹ := by rw [Complex.I_mul_I]
      _ = -(2 : ℂ)⁻¹ := by ring
  rw [hI2, neg_smul, sub_neg_eq_add, smul_sub, smul_add]
  have h2inv : (2 : ℂ)⁻¹ • ξ + (2 : ℂ)⁻¹ • ξ = ξ := by
    rw [← add_smul]; norm_num
  calc (2 : ℂ)⁻¹ • ξ - (2 : ℂ)⁻¹ • conjForm ζ + ((2 : ℂ)⁻¹ • ξ + (2 : ℂ)⁻¹ • conjForm ζ)
      = ((2 : ℂ)⁻¹ • ξ + (2 : ℂ)⁻¹ • ξ) + ((2 : ℂ)⁻¹ • conjForm ζ - (2 : ℂ)⁻¹ • conjForm ζ) := by abel
    _ = ξ := by rw [h2inv, sub_self, add_zero]

/-- Coordinate-free Type (A) vanishing identity:
`ū ∧ (u ∧ E) - ᾱ ∧ (α ∧ E) + (α ∧ u) ∧ Ē = (α ∧ A) ∧ (ᾱ ∧ ū)`
for `E := A ∧ ū - α ∧ B - u ∧ B̄`. -/
private lemma typeA_wedge_identity {n : ℕ} {α u A B : BidegForm n}
    (hα : IsBideg 1 0 α) (hu : IsBideg 1 0 u) (hA : IsBideg 2 0 A) (hB : IsBideg 1 1 B) :
    let E : BidegForm n := wedge A (conjForm u) - wedge α B - wedge u (conjForm B)
    wedge (conjForm u) (wedge u E) - wedge (conjForm α) (wedge α E) +
      wedge (wedge α u) (conjForm E) =
      wedge (wedge α A) (wedge (conjForm α) (conjForm u)) := by
  intro E
  have hαd : IsTotDeg 1 α := hα.isTotDeg
  have hud : IsTotDeg 1 u := hu.isTotDeg
  have hαbd : IsTotDeg 1 (conjForm α) := isTotDeg_conjForm hαd
  have hubd : IsTotDeg 1 (conjForm u) := isTotDeg_conjForm hud
  have hAd : IsTotDeg 2 A := hA.isTotDeg
  have hAbd : IsTotDeg 2 (conjForm A) := isTotDeg_conjForm hAd
  have hBd : IsTotDeg 2 B := hB.isTotDeg
  have hBbd : IsTotDeg 2 (conjForm B) := isTotDeg_conjForm hBd
  have hα2 : wedge α α = 0 := wedge_self_of_odd hαd ⟨0, rfl⟩
  have hu2 : wedge u u = 0 := wedge_self_of_odd hud ⟨0, rfl⟩
  have hub2 : wedge (conjForm u) (conjForm u) = 0 := wedge_self_of_odd hubd ⟨0, rfl⟩
  have hcomm11 : ∀ {x y : BidegForm n}, IsTotDeg 1 x → IsTotDeg 1 y → wedge x y = -wedge y x := by
    intro x y hx hy
    rw [wedge_graded_comm hx hy]; simp
  have hcomm12 : ∀ {x y : BidegForm n}, IsTotDeg 1 x → IsTotDeg 2 y → wedge x y = wedge y x := by
    intro x y hx hy
    rw [wedge_graded_comm hx hy]; simp
  have hcomm21 : ∀ {x y : BidegForm n}, IsTotDeg 2 x → IsTotDeg 1 y → wedge x y = wedge y x := by
    intro x y hx hy
    rw [wedge_graded_comm hx hy]; simp
  have hcomm31 : ∀ {x y : BidegForm n}, IsTotDeg 3 x → IsTotDeg 1 y → wedge x y = -wedge y x := by
    intro x y hx hy
    rw [wedge_graded_comm hx hy]; simp
  have hcomm13 : ∀ {x y : BidegForm n}, IsTotDeg 1 x → IsTotDeg 3 y → wedge x y = -wedge y x := by
    intro x y hx hy
    rw [wedge_graded_comm hx hy]; simp
  -- Term 1: `ū ∧ (u ∧ E) = (α ∧ u) ∧ (ū ∧ B)`
  have hT1 : wedge (conjForm u) (wedge u E) = wedge (wedge α u) (wedge (conjForm u) B) := by
    dsimp only [E]
    rw [wedge_sub_right, wedge_sub_right, wedge_sub_right, wedge_sub_right]
    have h1a : wedge (conjForm u) (wedge u (wedge A (conjForm u))) = 0 := by
      rw [← wedge_assoc u A, hcomm31 (isTotDeg_wedge hud hAd) hubd, wedge_neg_right,
          ← wedge_assoc (conjForm u) (conjForm u), hub2, wedge_zero_left, neg_zero]
    have h1c : wedge (conjForm u) (wedge u (wedge u (conjForm B))) = 0 := by
      rw [← wedge_assoc u u, hu2, wedge_zero_left, wedge_zero_right]
    have h1b : wedge (conjForm u) (wedge u (wedge α B)) = -(wedge (wedge α u) (wedge (conjForm u) B)) := by
      rw [← wedge_assoc u α, hcomm11 hud hαd, wedge_neg_left, wedge_neg_right,
          ← wedge_assoc (conjForm u), hcomm12 hubd (isTotDeg_wedge hαd hud), wedge_assoc]
    rw [h1a, h1c, h1b, sub_zero, zero_sub, neg_neg]
  -- Term 2: `-(ᾱ ∧ (α ∧ E)) = ((α ∧ A) ∧ (ᾱ ∧ ū)) + (α ∧ u) ∧ (ᾱ ∧ B̄)`
  have hT2 : -(wedge (conjForm α) (wedge α E)) =
      wedge (wedge α A) (wedge (conjForm α) (conjForm u)) +
        wedge (wedge α u) (wedge (conjForm α) (conjForm B)) := by
    dsimp only [E]
    rw [wedge_sub_right, wedge_sub_right, wedge_sub_right, wedge_sub_right]
    have h2b : wedge (conjForm α) (wedge α (wedge α B)) = 0 := by
      rw [← wedge_assoc α α, hα2, wedge_zero_left, wedge_zero_right]
    have h2a : wedge (conjForm α) (wedge α (wedge A (conjForm u))) =
        -(wedge (wedge α A) (wedge (conjForm α) (conjForm u))) := by
      rw [← wedge_assoc α A, ← wedge_assoc (conjForm α),
          hcomm13 hαbd (isTotDeg_wedge hαd hAd), wedge_neg_left, wedge_assoc]
    have h2c : wedge (conjForm α) (wedge α (wedge u (conjForm B))) =
        wedge (wedge α u) (wedge (conjForm α) (conjForm B)) := by
      rw [← wedge_assoc α u, ← wedge_assoc (conjForm α),
          hcomm12 hαbd (isTotDeg_wedge hαd hud), wedge_assoc]
    rw [h2a, h2b, h2c, sub_zero]
    abel
  -- Term 3: `(α ∧ u) ∧ Ē = -((α ∧ u) ∧ (ᾱ ∧ B̄)) - (α ∧ u) ∧ (ū ∧ B)`
  have hT3 : wedge (wedge α u) (conjForm E) =
      -(wedge (wedge α u) (wedge (conjForm α) (conjForm B))) -
        wedge (wedge α u) (wedge (conjForm u) B) := by
    dsimp only [E]
    rw [conjForm_sub, conjForm_sub, conjForm_wedge, conjForm_wedge, conjForm_wedge,
        conjForm_invol, conjForm_invol, wedge_sub_right, wedge_sub_right]
    have h3a : wedge (wedge α u) (wedge (conjForm A) u) = 0 := by
      rw [hcomm21 hAbd hud, ← wedge_assoc, wedge_assoc α u u, hu2, wedge_zero_right, wedge_zero_left]
    rw [h3a, zero_sub]
  rw [hT1, sub_eq_add_neg, hT2, hT3]
  abel

private lemma twoStep8D_typeA_proof (dGen : Fin 4 → BidegForm 4)
    (hA : IsTwoStep8DTypeA dGen) :
    HasCornerRefinedBettiZero (extDeriv dGen) := by
  obtain ⟨hInt, hd0, hd1, hd2, hd3supp⟩ := hA
  apply cornerRefinedBettiZero_of_skewHermitian4 hInt
  intro ξ γ20 γ11 hξ hξd hγ20 hγ11 hγ11c hdel20 h21
  have hDeg := isTotDeg_two_of_isIntegrable hInt
  set i3 : Fin 4 := Fin.ofNat 4 3
  have hd_lt3 : ∀ a : Fin 4, a ≠ i3 → dGen a = 0 := by
    intro a ha
    have hval : a.val < 3 := by
      have : a.val ≠ 3 := fun h => ha (Fin.ext h)
      omega
    match a with
    | ⟨0, _⟩ => exact hd0
    | ⟨1, _⟩ => exact hd1
    | ⟨2, _⟩ => exact hd2
    | ⟨3, _⟩ => exact absurd rfl ha
  have hfree_extDeriv : ∀ f : BidegForm 4,
      (∀ b ∈ f.support, i3 ∉ b.1 ∧ i3 ∉ b.2) → extDeriv dGen f = 0 := by
    intro f hf
    rw [form_eq_sum_mon f, extDeriv_sum]
    apply Finset.sum_eq_zero; intro p hp
    rw [extDeriv_smul, extDeriv_mon]
    suffices h : extDerivBasis dGen p.1 p.2 = 0 by rw [h, smul_zero]
    obtain ⟨h1, h2⟩ := hf p hp
    unfold extDerivBasis
    have hs1 : (p.1.sum fun a => (((-1 : ℤ) ^ posIn a p.1 : ℤ) : ℂ) •
        wedge (dGen a) (mon (p.1.erase a) p.2)) = 0 := by
      apply Finset.sum_eq_zero; intro a ha
      rw [hd_lt3 a (fun heq => h1 (heq ▸ ha)), wedge_zero_left, smul_zero]
    have hs2 : (p.2.sum fun b => (((-1 : ℤ) ^ (p.1.card + posIn b p.2) : ℤ) : ℂ) •
        wedge (conjForm (dGen b)) (mon p.1 (p.2.erase b))) = 0 := by
      apply Finset.sum_eq_zero; intro b hb
      rw [hd_lt3 b (fun heq => h2 (heq ▸ hb)), conjForm_zero, wedge_zero_left, smul_zero]
    rw [hs1, hs2, add_zero]
  have hfree_del : ∀ f : BidegForm 4,
      (∀ b ∈ f.support, i3 ∉ b.1 ∧ i3 ∉ b.2) → del (extDeriv dGen) f = 0 := by
    intro f hf
    rw [form_eq_sum_mon f, del_sum]
    apply Finset.sum_eq_zero; intro p hp
    rw [del_smul, del_mon,
        hfree_extDeriv (mon p.1 p.2) (fun b hb => by
          rw [support_mon, Finset.mem_singleton] at hb; subst hb; exact hf p hp),
        bidegProj_zero, smul_zero]
  have hfree_delBar : ∀ f : BidegForm 4,
      (∀ b ∈ f.support, i3 ∉ b.1 ∧ i3 ∉ b.2) → delBar (extDeriv dGen) f = 0 := by
    intro f hf
    rw [form_eq_sum_mon f, delBar_sum]
    apply Finset.sum_eq_zero; intro p hp
    rw [delBar_smul, delBar_mon,
        hfree_extDeriv (mon p.1 p.2) (fun b hb => by
          rw [support_mon, Finset.mem_singleton] at hb; subst hb; exact hf p hp),
        bidegProj_zero, smul_zero]
  set A0 : BidegForm 4 := bidegProj 2 0 (dGen i3)
  set B0 : BidegForm 4 := bidegProj 1 1 (dGen i3)
  have hA0_b : IsBideg 2 0 A0 := isBideg_bidegProj _
  have hB0_b : IsBideg 1 1 B0 := isBideg_bidegProj _
  have hd3_eq : dGen i3 = A0 + B0 := by
    ext b; rw [Finsupp.add_apply, bidegProj_apply, bidegProj_apply]
    by_cases h0 : dGen i3 b = 0
    · simp [h0]
    · rcases hInt.1 i3 b (Finsupp.mem_support_iff.mpr h0) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hdel_i3 : del (extDeriv dGen) (gen10 i3) = A0 := by
    rw [gen10, del_mon, ← gen10, extDeriv_gen10]; rfl
  have hdelBar_i3 : delBar (extDeriv dGen) (gen10 i3) = B0 := by
    rw [gen10, delBar_mon, ← gen10, extDeriv_gen10]; rfl
  have hdel_i3bar : del (extDeriv dGen) (gen01 i3) = conjForm B0 := by
    rw [← conjForm_gen10, del_conjForm_extDeriv hInt, hdelBar_i3]
  have hA0_free : ∀ b ∈ A0.support, i3 ∉ b.1 ∧ i3 ∉ b.2 := fun b hb =>
    hd3supp b (Finsupp.mem_support_iff.mpr (by
      intro h0; have := Finsupp.mem_support_iff.mp hb; simp [A0, bidegProj_apply, h0] at this))
  have hB0_free : ∀ b ∈ B0.support, i3 ∉ b.1 ∧ i3 ∉ b.2 := fun b hb =>
    hd3supp b (Finsupp.mem_support_iff.mpr (by
      intro h0; have := Finsupp.mem_support_iff.mp hb; simp [B0, bidegProj_apply, h0] at this))
  -- Decompose `γ20 = wedge α (gen10 i3) + β0`
  set α : BidegForm 4 := (Finset.univ.filter fun a : Fin 4 => a ≠ i3).sum fun a =>
    γ20 ({a, i3}, ∅) • gen10 a
  have hα_b : IsBideg 1 0 α := isBideg_sum _ _ fun a _ =>
    isBideg_smul _ (isBideg_mon (by simp) (by simp))
  have hα_free : ∀ b ∈ α.support, i3 ∉ b.1 ∧ i3 ∉ b.2 := by
    intro b hb
    obtain ⟨a, ha, ham⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb)
    have ham' := Finsupp.support_smul ham
    rw [gen10, support_mon, Finset.mem_singleton] at ham'; subst ham'
    have hne : a ≠ i3 := (Finset.mem_filter.mp ha).2
    simp [hne.symm]
  set β0 : BidegForm 4 := γ20 - wedge α (gen10 i3)
  have hβ0_free : ∀ b ∈ β0.support, i3 ∉ b.1 ∧ i3 ∉ b.2 := by
    intro b hb
    have hne0 := Finsupp.mem_support_iff.mp hb
    dsimp only [β0] at hne0
    rw [Finsupp.sub_apply] at hne0
    have hwedge_eval : ∀ p : BidegBasis 4,
        wedge α (gen10 i3) p = if p.2 = ∅ ∧ p.1.card = 2 ∧ i3 ∈ p.1 then γ20 p else 0 := by
      intro p
      dsimp only [α]
      rw [wedge_sum_left, Finsupp.finsetSum_apply]
      have hterm : ∀ a ∈ Finset.univ.filter (fun a : Fin 4 => a ≠ i3),
          (wedge (γ20 ({a, i3}, ∅) • gen10 a) (gen10 i3)) p =
            if ({a, i3}, (∅ : Finset (Fin 4))) = p then γ20 ({a, i3}, ∅) else 0 := by
        intro a ha
        have hne : a ≠ i3 := (Finset.mem_filter.mp ha).2
        have hlt : a < i3 := by
          change a.val < 3; have : a.val ≠ 3 := fun h => hne (Fin.ext h); omega
        have hw : wedge (gen10 a) (gen10 i3) = mon {a, i3} ∅ := by
          change wedge (gen10 a) (mon {i3} ∅) = mon {a, i3} ∅
          rw [wedge_gen10_mon_of_notMem (by simp [hne])]
          have hpos : posIn a ({i3} : Finset (Fin 4)) = 0 := by
            unfold posIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x hx; rw [Finset.mem_singleton] at hx; subst hx; exact not_lt.mpr (le_of_lt hlt)
          simp [hpos]
        rw [wedge_smul_left, hw, Finsupp.smul_apply, mon_apply]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm]
      by_cases hp : p.2 = ∅ ∧ p.1.card = 2 ∧ i3 ∈ p.1
      · obtain ⟨hp2, hp1c, hpi3⟩ := hp
        have hcard1 : (p.1.erase i3).card = 1 := by rw [Finset.card_erase_of_mem hpi3, hp1c]
        obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hcard1
        have ha₀_ne : a₀ ≠ i3 := by
          intro heq
          have : i3 ∈ p.1.erase i3 := by rw [ha₀, heq]; exact Finset.mem_singleton_self _
          exact Finset.notMem_erase i3 p.1 this
        have hp_eq : p = ({a₀, i3}, ∅) := by
          apply Prod.ext
          · have h1 := Finset.insert_erase hpi3
            rw [ha₀] at h1; rw [← h1, Finset.pair_comm]
          · exact hp2
        rw [ite_eq_left ⟨hp2, hp1c, hpi3⟩, Finset.sum_eq_single a₀]
        · rw [ite_eq_left hp_eq.symm, hp_eq]
        · intro a ha hne
          have hne_pair : ({a, i3}, (∅ : Finset (Fin 4))) ≠ p := by
            intro h
            have h1 := congrArg (fun q => q.1.erase i3) h
            rw [hp_eq] at h1
            have ha1 : ({a, i3} : Finset (Fin 4)).erase i3 = {a} := by
              ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              have hane : a ≠ i3 := (Finset.mem_filter.mp ha).2
              constructor
              · rintro ⟨hx, rfl | rfl⟩; exact rfl; exact absurd rfl hx
              · rintro rfl; exact ⟨hane, Or.inl rfl⟩
            have ha2 : ({a₀, i3} : Finset (Fin 4)).erase i3 = {a₀} := by
              ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hx, rfl | rfl⟩; exact rfl; exact absurd rfl hx
              · rintro rfl; exact ⟨ha₀_ne, Or.inl rfl⟩
            rw [ha1, ha2] at h1
            exact hne (Finset.singleton_injective h1)
          rw [ite_eq_right hne_pair]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀_ne⟩) h
      · rw [ite_eq_right hp]
        apply Finset.sum_eq_zero; intro a ha
        have hne_pair : ({a, i3}, (∅ : Finset (Fin 4))) ≠ p := by
          intro h; subst h; apply hp
          have hane : a ≠ i3 := (Finset.mem_filter.mp ha).2
          exact ⟨rfl, Finset.card_pair hane, by simp⟩
        rw [ite_eq_right hne_pair]
    rw [hwedge_eval b] at hne0
    by_cases hb20 : b ∈ γ20.support
    · obtain ⟨hb1c, hb2c⟩ := hγ20 b hb20
      have hb2e : b.2 = ∅ := Finset.card_eq_zero.mp hb2c
      refine ⟨fun hi3 => ?_, by rw [hb2e]; simp⟩
      rw [ite_eq_left ⟨hb2e, hb1c, hi3⟩, sub_self] at hne0
      exact hne0 rfl
    · have hb0 : γ20 b = 0 := Finsupp.notMem_support_iff.mp hb20
      rw [hb0] at hne0; split_ifs at hne0 <;> simp at hne0
  have hγ20_eq : γ20 = wedge α (gen10 i3) + β0 := by dsimp only [β0]; abel
  -- Decompose `γ11 = c • mon {i3} {i3} + wedge (gen10 i3) (conjForm u) + wedge u (gen01 i3) + σ0`
  set c : ℂ := γ11 ({i3}, {i3})
  set u : BidegForm 4 := (Finset.univ.filter fun a : Fin 4 => a ≠ i3).sum fun a =>
    γ11 ({a}, {i3}) • gen10 a
  have hu_b : IsBideg 1 0 u := isBideg_sum _ _ fun a _ =>
    isBideg_smul _ (isBideg_mon (by simp) (by simp))
  have hu_free : ∀ b ∈ u.support, i3 ∉ b.1 ∧ i3 ∉ b.2 := by
    intro b hb
    obtain ⟨a, ha, ham⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb)
    have ham' := Finsupp.support_smul ham
    rw [gen10, support_mon, Finset.mem_singleton] at ham'; subst ham'
    simp [((Finset.mem_filter.mp ha).2).symm]
  set σ0 : BidegForm 4 := γ11 - (c • mon {i3} {i3} + wedge (gen10 i3) (conjForm u) + wedge u (gen01 i3))
  have hσ0_free : ∀ b ∈ σ0.support, i3 ∉ b.1 ∧ i3 ∉ b.2 := by
    intro b hb
    have hne0 := Finsupp.mem_support_iff.mp hb
    dsimp only [σ0] at hne0
    have hγ11_i3a : ∀ a : Fin 4, γ11 ({i3}, {a}) = starRingEnd ℂ (γ11 ({a}, {i3})) := by
      intro a
      have hc1 := congrArg (fun f => f ({i3}, {a})) hγ11c
      rw [Finsupp.neg_apply, conjForm, Finsupp.sum, Finsupp.finsetSum_apply] at hc1
      have hterm : ∀ p : BidegBasis 4,
          ((starRingEnd ℂ (γ11 p) * (((-1 : ℤ) ^ (p.1.card * p.2.card) : ℤ) : ℂ)) • mon p.2 p.1) ({i3}, {a}) =
            if p = ({a}, {i3}) then -starRingEnd ℂ (γ11 ({a}, {i3})) else 0 := by
        intro p
        rw [Finsupp.smul_apply, mon_apply]
        by_cases hp : p = ({a}, {i3})
        · subst hp; simp
        · have hne' : (p.2, p.1) ≠ ({i3}, {a}) := fun h =>
            hp (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          rw [ite_eq_right hp, ite_eq_right hne', smul_zero]
      have hsum : (γ11.support.sum fun p =>
          ((starRingEnd ℂ (γ11 p) * (((-1 : ℤ) ^ (p.1.card * p.2.card) : ℤ) : ℂ)) • mon p.2 p.1) ({i3}, {a})) =
          -starRingEnd ℂ (γ11 ({a}, {i3})) := by
        simp_rw [hterm]
        rw [Finset.sum_ite_eq']
        by_cases hm : ({a}, {i3}) ∈ γ11.support
        · rw [ite_eq_left hm]
        · rw [ite_eq_right hm, Finsupp.notMem_support_iff.mp hm, map_zero, neg_zero]
      rw [hsum] at hc1
      exact neg_inj.mp hc1.symm
    have hwu1 : wedge u (gen01 i3) = (Finset.univ.filter fun a : Fin 4 => a ≠ i3).sum fun a =>
        γ11 ({a}, {i3}) • mon {a} {i3} := by
      dsimp only [u]; rw [wedge_sum_left]
      apply Finset.sum_congr rfl; intro a _
      rw [wedge_smul_left]; congr 1
      rw [gen10, gen01, wedge_mon, wedgeBasis_eq_smul_mon]
      simp [wedgeSign_empty_left, wedgeSign_empty_right]
    have hwu2 : wedge (gen10 i3) (conjForm u) = (Finset.univ.filter fun a : Fin 4 => a ≠ i3).sum fun a =>
        γ11 ({i3}, {a}) • mon {i3} {a} := by
      dsimp only [u]; rw [conjForm_sum, wedge_sum_right]
      apply Finset.sum_congr rfl; intro a _
      rw [conjForm_smul, conjForm_gen10, wedge_smul_right, hγ11_i3a a]; congr 1
      rw [gen10, gen01, wedge_mon, wedgeBasis_eq_smul_mon]
      simp [wedgeSign_empty_left, wedgeSign_empty_right]
    rw [hwu1, hwu2] at hne0
    by_cases hb11 : b ∈ γ11.support
    · obtain ⟨hb1c, hb2c⟩ := hγ11 b hb11
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hb1c
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hb2c
      have hb_eq : b = ({a}, {d}) := Prod.ext ha hd
      rw [hb_eq] at hne0 ⊢
      refine ⟨fun ha3 => ?_, fun hd3 => ?_⟩
      · have hae : a = i3 := (Finset.mem_singleton.mp ha3).symm
        subst hae
        by_cases hde : d = i3
        · subst hde
          simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, mon_apply,
            Finsupp.finsetSum_apply] at hne0
          have hs1 : ((Finset.univ.filter fun x : Fin 4 => x ≠ i3).sum fun x =>
              γ11 ({i3}, {x}) • (if (({i3}, {x}) : BidegBasis 4) = ({i3}, {i3}) then (1 : ℂ) else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro x hx
            have hne : (({i3}, {x}) : BidegBasis 4) ≠ ({i3}, {i3}) := fun h =>
              (Finset.mem_filter.mp hx).2 (Finset.singleton_injective (Prod.mk.inj h).2)
            simp [hne]
          have hs2 : ((Finset.univ.filter fun x : Fin 4 => x ≠ i3).sum fun x =>
              γ11 ({x}, {i3}) • (if (({x}, {i3}) : BidegBasis 4) = ({i3}, {i3}) then (1 : ℂ) else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro x hx
            have hne : (({x}, {i3}) : BidegBasis 4) ≠ ({i3}, {i3}) := fun h =>
              (Finset.mem_filter.mp hx).2 (Finset.singleton_injective (Prod.mk.inj h).1)
            simp [hne]
          rw [hs1, hs2] at hne0
          simp [c] at hne0
        · simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, mon_apply,
            Finsupp.finsetSum_apply] at hne0
          have hne3 : (({i3}, {i3}) : BidegBasis 4) ≠ ({i3}, {d}) := fun h =>
            hde (Finset.singleton_injective (Prod.mk.inj h).2).symm
          have hs1 : ((Finset.univ.filter fun x : Fin 4 => x ≠ i3).sum fun x =>
              γ11 ({i3}, {x}) • (if (({i3}, {x}) : BidegBasis 4) = ({i3}, {d}) then (1 : ℂ) else 0)) = γ11 ({i3}, {d}) := by
            rw [Finset.sum_eq_single d]
            · simp
            · intro x _ hxd
              have hne : (({i3}, {x}) : BidegBasis 4) ≠ ({i3}, {d}) := fun h =>
                hxd (Finset.singleton_injective (Prod.mk.inj h).2)
              simp [hne]
            · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hde⟩) h
          have hs2 : ((Finset.univ.filter fun x : Fin 4 => x ≠ i3).sum fun x =>
              γ11 ({x}, {i3}) • (if (({x}, {i3}) : BidegBasis 4) = ({i3}, {d}) then (1 : ℂ) else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro x hx
            have hne : (({x}, {i3}) : BidegBasis 4) ≠ ({i3}, {d}) := fun h =>
              (Finset.mem_filter.mp hx).2 (Finset.singleton_injective (Prod.mk.inj h).1)
            simp [hne]
          rw [hs1, hs2] at hne0
          simp [hne3] at hne0
      · have hde : d = i3 := (Finset.mem_singleton.mp hd3).symm
        subst hde
        by_cases hae : a = i3
        · subst hae
          simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, mon_apply,
            Finsupp.finsetSum_apply] at hne0
          have hs1 : ((Finset.univ.filter fun x : Fin 4 => x ≠ i3).sum fun x =>
              γ11 ({i3}, {x}) • (if (({i3}, {x}) : BidegBasis 4) = ({i3}, {i3}) then (1 : ℂ) else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro x hx
            have hne : (({i3}, {x}) : BidegBasis 4) ≠ ({i3}, {i3}) := fun h =>
              (Finset.mem_filter.mp hx).2 (Finset.singleton_injective (Prod.mk.inj h).2)
            simp [hne]
          have hs2 : ((Finset.univ.filter fun x : Fin 4 => x ≠ i3).sum fun x =>
              γ11 ({x}, {i3}) • (if (({x}, {i3}) : BidegBasis 4) = ({i3}, {i3}) then (1 : ℂ) else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro x hx
            have hne : (({x}, {i3}) : BidegBasis 4) ≠ ({i3}, {i3}) := fun h =>
              (Finset.mem_filter.mp hx).2 (Finset.singleton_injective (Prod.mk.inj h).1)
            simp [hne]
          rw [hs1, hs2] at hne0
          simp [c] at hne0
        · simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, mon_apply,
            Finsupp.finsetSum_apply] at hne0
          have hne3 : (({i3}, {i3}) : BidegBasis 4) ≠ ({a}, {i3}) := fun h =>
            hae (Finset.singleton_injective (Prod.mk.inj h).1).symm
          have hs1 : ((Finset.univ.filter fun x : Fin 4 => x ≠ i3).sum fun x =>
              γ11 ({i3}, {x}) • (if (({i3}, {x}) : BidegBasis 4) = ({a}, {i3}) then (1 : ℂ) else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro x hx
            have hne : (({i3}, {x}) : BidegBasis 4) ≠ ({a}, {i3}) := fun h =>
              hae (Finset.singleton_injective (Prod.mk.inj h).1).symm
            simp [hne]
          have hs2 : ((Finset.univ.filter fun x : Fin 4 => x ≠ i3).sum fun x =>
              γ11 ({x}, {i3}) • (if (({x}, {i3}) : BidegBasis 4) = ({a}, {i3}) then (1 : ℂ) else 0)) = γ11 ({a}, {i3}) := by
            rw [Finset.sum_eq_single a]
            · simp
            · intro x _ hxa
              have hne : (({x}, {i3}) : BidegBasis 4) ≠ ({a}, {i3}) := fun h =>
                hxa (Finset.singleton_injective (Prod.mk.inj h).1)
              simp [hne]
            · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hae⟩) h
          rw [hs1, hs2] at hne0
          simp [hne3] at hne0
    · have hb0 : γ11 b = 0 := Finsupp.notMem_support_iff.mp hb11
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, mon_apply,
        Finsupp.finsetSum_apply, hb0, zero_sub, smul_eq_mul, mul_ite, mul_one, mul_zero] at hne0
      have h0c : (if (({i3}, {i3}) : BidegBasis 4) = b then c else 0) = 0 := by
        by_cases h : (({i3}, {i3}) : BidegBasis 4) = b
        · subst h; simp [c, hb0]
        · simp [h]
      have h01 : ((Finset.univ.filter fun x : Fin 4 => x ≠ i3).sum fun x =>
          if (({i3}, {x}) : BidegBasis 4) = b then γ11 ({i3}, {x}) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x _
        by_cases h : (({i3}, {x}) : BidegBasis 4) = b
        · subst h; simp [hb0]
        · simp [h]
      have h02 : ((Finset.univ.filter fun x : Fin 4 => x ≠ i3).sum fun x =>
          if (({x}, {i3}) : BidegBasis 4) = b then γ11 ({x}, {i3}) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x _
        by_cases h : (({x}, {i3}) : BidegBasis 4) = b
        · subst h; simp [hb0]
        · simp [h]
      rw [h0c, h01, h02] at hne0
      simp at hne0
  have hγ11_eq : γ11 = c • mon {i3} {i3} + wedge (gen10 i3) (conjForm u) + wedge u (gen01 i3) + σ0 := by
    dsimp only [σ0]; abel
  -- Compute `del γ20`, `delBar γ20`, and `del γ11`
  have hξ_eq : ξ = -(wedge α A0) := by
    rw [← hdel20, hγ20_eq, del_add, hfree_del β0 hβ0_free, add_zero,
        del_wedge_extDeriv hInt hα_b (isBideg_gen10 i3),
        hfree_del α hα_free, wedge_zero_left, zero_add, hdel_i3]
    simp
  have hdelBar20 : delBar (extDeriv dGen) γ20 = -(wedge α B0) := by
    rw [hγ20_eq, delBar_add, hfree_delBar β0 hβ0_free, add_zero,
        delBar_wedge_extDeriv hInt hα_b (isBideg_gen10 i3),
        hfree_delBar α hα_free, wedge_zero_left, zero_add, hdelBar_i3]
    simp
  have hdel11 : del (extDeriv dGen) γ11 =
      c • (wedge A0 (gen01 i3) - wedge (gen10 i3) (conjForm B0)) +
      wedge A0 (conjForm u) - wedge u (conjForm B0) := by
    have hm33 : mon {i3} {i3} = wedge (gen10 i3) (gen01 i3) := by
      rw [gen10, gen01, wedge_mon, wedgeBasis_eq_smul_mon]
      simp [wedgeSign_empty_left, wedgeSign_empty_right]
    have hcu_free : ∀ b ∈ (conjForm u).support, i3 ∉ b.1 ∧ i3 ∉ b.2 := by
      intro b hb
      rw [form_eq_sum_mon u, conjForm_sum] at hb
      obtain ⟨p, hp, hpm⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb)
      rw [conjForm_smul, conjForm_mon, smul_smul] at hpm
      have hpm' := Finsupp.support_smul hpm
      rw [support_mon, Finset.mem_singleton] at hpm'; subst hpm'
      exact (hu_free p hp).symm
    rw [hγ11_eq, del_add, del_add, del_add, hfree_del σ0 hσ0_free, add_zero, del_smul, hm33,
        del_wedge_extDeriv hInt (isBideg_gen10 i3) (isBideg_gen01 i3),
        del_wedge_extDeriv hInt (isBideg_gen10 i3) (isBideg_conjForm hu_b),
        del_wedge_extDeriv hInt hu_b (isBideg_gen01 i3),
        hdel_i3, hdel_i3bar, hfree_del (conjForm u) hcu_free, hfree_del u hu_free,
        wedge_zero_right, wedge_zero_left, smul_zero, add_zero, zero_add]
    simp [sub_eq_add_neg]
  by_cases hξ0 : ξ = 0
  · exact ⟨0, isTotDeg_zero, by rw [hξ0, extDeriv_zero]⟩
  · -- First show `c = 0` by checking the `i3 ∈ K` component of `h21`
    have hA0_ne : A0 ≠ 0 := by
      intro h0; rw [h0, wedge_zero_right, neg_zero] at hξ_eq; exact hξ0 hξ_eq
    have hc0 : c = 0 := by
      obtain ⟨pA, hpA⟩ : ∃ pA, A0 pA ≠ 0 := by
        by_contra hall; push Not at hall; exact hA0_ne (Finsupp.ext hall)
      have hpA_mem : pA ∈ A0.support := Finsupp.mem_support_iff.mpr hpA
      obtain ⟨hpA1c, hpA2c⟩ := hA0_b pA hpA_mem
      have hpA2e : pA.2 = ∅ := Finset.card_eq_zero.mp hpA2c
      obtain ⟨hpAi3, _⟩ := hA0_free pA hpA_mem
      have hcoeff := congrArg (fun f => f (pA.1, {i3})) h21
      rw [hdelBar20, hdel11, Finsupp.zero_apply] at hcoeff
      have hfree_zero : ∀ f : BidegForm 4, (∀ b ∈ f.support, i3 ∉ b.1 ∧ i3 ∉ b.2) → f (pA.1, {i3}) = 0 := by
        intro f hf; by_contra hne
        exact (hf _ (Finsupp.mem_support_iff.mpr hne)).2 (Finset.mem_singleton_self i3)
      have hw_free : ∀ {x y : BidegForm 4},
          (∀ b ∈ x.support, i3 ∉ b.1 ∧ i3 ∉ b.2) → (∀ b ∈ y.support, i3 ∉ b.1 ∧ i3 ∉ b.2) →
          ∀ b ∈ (wedge x y).support, i3 ∉ b.1 ∧ i3 ∉ b.2 := by
        intro x y hx hy b hb
        unfold wedge at hb
        obtain ⟨px, hpx, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb)
        obtain ⟨py, hpy, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1)
        have h3 := Finsupp.support_smul h2
        rw [wedgeBasis_eq_smul_mon] at h3
        split_ifs at h3 with hd
        · have h4 := Finsupp.support_smul h3
          rw [support_mon, Finset.mem_singleton] at h4; subst h4
          exact ⟨by simp [(hx px hpx).1, (hy py hpy).1], by simp [(hx px hpx).2, (hy py hpy).2]⟩
        · simp at h3
      have hconj_free : ∀ {x : BidegForm 4},
          (∀ b ∈ x.support, i3 ∉ b.1 ∧ i3 ∉ b.2) → ∀ b ∈ (conjForm x).support, i3 ∉ b.1 ∧ i3 ∉ b.2 := by
        intro x hx b hb
        rw [form_eq_sum_mon x, conjForm_sum] at hb
        obtain ⟨px, hpx, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb)
        rw [conjForm_smul, conjForm_mon, smul_smul] at h1
        have h2 := Finsupp.support_smul h1
        rw [support_mon, Finset.mem_singleton] at h2; subst h2
        exact (hx px hpx).symm
      have hi3_conjB0 : wedge (gen10 i3) (conjForm B0) (pA.1, {i3}) = 0 := by
        by_contra hne
        have hmem := Finsupp.mem_support_iff.mpr hne
        unfold wedge at hmem
        obtain ⟨px, hpx, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hmem)
        obtain ⟨py, _, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1)
        rw [gen10, support_mon, Finset.mem_singleton] at hpx; subst hpx
        have h3 := Finsupp.support_smul h2
        rw [wedgeBasis_eq_smul_mon] at h3
        split_ifs at h3 with hd
        · have h4 := Finsupp.support_smul h3
          rw [support_mon, Finset.mem_singleton] at h4
          have hI : {i3} ∪ py.1 = pA.1 := (congrArg Prod.fst h4).symm
          exact hpAi3 (hI ▸ Finset.mem_union_left _ (Finset.mem_singleton_self i3))
        · simp at h3
      have hA0_g01 : wedge A0 (gen01 i3) (pA.1, {i3}) = A0 pA := by
        conv_lhs => rw [form_eq_sum_mon A0, wedge_sum_left, Finsupp.finsetSum_apply]
        have ht : ∀ p ∈ A0.support, (wedge (A0 p • mon p.1 p.2) (gen01 i3)) (pA.1, {i3}) =
            if p = pA then A0 pA else 0 := by
          intro p hp
          obtain ⟨hp1, hp2⟩ := hA0_b p hp
          have hp2e : p.2 = ∅ := Finset.card_eq_zero.mp hp2
          rw [hp2e, wedge_smul_left, gen01, wedge_mon, wedgeBasis_eq_smul_mon]
          simp only [Finset.disjoint_empty_right, Finset.disjoint_empty_left, and_self, ↓reduceIte,
            wedgeSign_empty_right, wedgeSign_empty_left, Finset.card_empty, zero_mul, pow_zero,
            mul_one, Int.cast_one, one_smul, Finset.union_empty, Finset.empty_union,
            Finsupp.smul_apply, mon_apply, smul_eq_mul]
          by_cases heq : p = pA
          · subst heq; simp
          · have hne' : (p.1, ({i3} : Finset (Fin 4))) ≠ (pA.1, {i3}) := fun h =>
              heq (Prod.ext (Prod.mk.inj h).1 (by rw [hp2e, hpA2e]))
            simp [heq, hne']
        rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq', ite_eq_left hpA_mem]
      simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.smul_apply,
        smul_eq_mul, hfree_zero _ (hw_free hα_free hB0_free),
        hfree_zero _ (hw_free hA0_free (hconj_free hu_free)),
        hfree_zero _ (hw_free hu_free (hconj_free hB0_free)),
        hi3_conjB0, hA0_g01, neg_zero, zero_add, sub_zero, add_zero] at hcoeff
      exact (mul_eq_zero.mp hcoeff).resolve_right hpA
    -- Now `E := A0 ∧ ū - α ∧ B0 - u ∧ B̄0 = 0`!
    have hE0 : wedge A0 (conjForm u) - wedge α B0 - wedge u (conjForm B0) = 0 := by
      rw [hdelBar20, hdel11, hc0, zero_smul, zero_add] at h21
      calc wedge A0 (conjForm u) - wedge α B0 - wedge u (conjForm B0)
          = -(wedge α B0) + (wedge A0 (conjForm u) - wedge u (conjForm B0)) := by abel
        _ = 0 := h21
    -- Apply the coordinate-free identity!
    have hid := typeA_wedge_identity hα_b hu_b hA0_b hB0_b
    dsimp only at hid
    rw [hE0, wedge_zero_right, wedge_zero_right, wedge_zero_right, wedge_zero_right,
        conjForm_zero, wedge_zero_right, sub_self, add_zero] at hid
    -- `ξ ∧ conjForm (α ∧ u) = 0`
    have hξ_free : ∀ b ∈ ξ.support, i3 ∉ b.1 ∧ i3 ∉ b.2 := by
      rw [hξ_eq]
      intro b hb
      rw [Finsupp.support_neg] at hb
      unfold wedge at hb
      obtain ⟨px, hpx, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb)
      obtain ⟨py, hpy, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1)
      have h3 := Finsupp.support_smul h2
      rw [wedgeBasis_eq_smul_mon] at h3
      split_ifs at h3 with hd
      · have h4 := Finsupp.support_smul h3
        rw [support_mon, Finset.mem_singleton] at h4; subst h4
        exact ⟨by simp [(hα_free px hpx).1, (hA0_free py hpy).1],
               by simp [(hα_free px hpx).2, (hA0_free py hpy).2]⟩
      · simp at h3
    set s012 : Finset (Fin 4) := Finset.univ.erase i3
    have hξ_eq_smul : ξ = ξ (s012, ∅) • mon s012 ∅ := by
      ext b
      rw [Finsupp.smul_apply, mon_apply]
      by_cases hb : b = (s012, ∅)
      · subst hb; simp
      · rw [ite_eq_right (Ne.symm hb), smul_zero]
        by_contra hne
        have hmem := Finsupp.mem_support_iff.mpr hne
        obtain ⟨hb1c, hb2c⟩ := hξ b hmem
        have hb2e : b.2 = ∅ := Finset.card_eq_zero.mp hb2c
        have hbi3 : i3 ∉ b.1 := (hξ_free b hmem).1
        have hsub : b.1 ⊆ s012 := fun x hx =>
          Finset.mem_erase.mpr ⟨fun heq => hbi3 (heq ▸ hx), Finset.mem_univ x⟩
        have hb1eq : b.1 = s012 := Finset.eq_of_subset_of_card_le hsub (by simp [s012, hb1c])
        exact hb (Prod.ext hb1eq hb2e)
    have hξc_ne : ξ (s012, ∅) ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hξ_eq_smul; exact hξ0 hξ_eq_smul
    have hwedge_top_inj : ∀ f : BidegForm 4,
        (∀ b ∈ f.support, b.1 = ∅) → wedge (mon s012 ∅) f = 0 → f = 0 := by
      intro f hf hw0
      ext b
      by_contra hne
      have hmem := Finsupp.mem_support_iff.mpr hne
      have hb1 : b.1 = ∅ := hf b hmem
      have hcoeff := congrArg (fun g => g (s012, b.2)) hw0
      rw [Finsupp.zero_apply, form_eq_sum_mon f, wedge_sum_right, Finsupp.finsetSum_apply] at hcoeff
      have ht : ∀ p ∈ f.support, (wedge (mon s012 ∅) (f p • mon p.1 p.2)) (s012, b.2) =
          if p = b then f b else 0 := by
        intro p hp
        have hp1 : p.1 = ∅ := hf p hp
        rw [hp1, wedge_smul_right, wedge_mon, wedgeBasis_eq_smul_mon]
        simp only [Finset.disjoint_empty_right, Finset.disjoint_empty_left, and_self, ↓reduceIte,
          wedgeSign_empty_right, wedgeSign_empty_left, Finset.card_empty, zero_mul, pow_zero,
          mul_one, Int.cast_one, one_smul, Finset.union_empty, Finset.empty_union,
          Finsupp.smul_apply, mon_apply, smul_eq_mul]
        by_cases heq : p = b
        · subst heq; simp
        · have hne' : (s012, p.2) ≠ (s012, b.2) := fun h =>
            heq (Prod.ext (by rw [hp1, hb1]) (Prod.mk.inj h).2)
          simp [heq, hne']
      rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq', ite_eq_left hmem] at hcoeff
      exact hne hcoeff
    -- Step 1: `wedge α u = 0`
    have hαu0 : wedge α u = 0 := by
      have hw1 : wedge ξ (wedge (conjForm α) (conjForm u)) = 0 := by
        rw [hξ_eq, wedge_neg_left, ← hid, neg_zero]
      rw [hξ_eq_smul, wedge_smul_left] at hw1
      have hw2 : wedge (mon s012 ∅) (wedge (conjForm α) (conjForm u)) = 0 :=
        (smul_eq_zero.mp hw1).resolve_left hξc_ne
      have hw3 : wedge (conjForm α) (conjForm u) = 0 :=
        hwedge_top_inj _ (fun b hb => Finset.card_eq_zero.mp
          ((isBideg_wedge (isBideg_conjForm hα_b) (isBideg_conjForm hu_b)) b hb).1) hw2
      rw [← conjForm_wedge] at hw3
      have := congrArg conjForm hw3
      rwa [conjForm_invol, conjForm_zero] at this
    -- Step 2: `u = 0` from `α ∧ E = 0`
    have hu0 : u = 0 := by
      have hαE : wedge α (wedge A0 (conjForm u) - wedge α B0 - wedge u (conjForm B0)) = 0 := by
        rw [hE0, wedge_zero_right]
      rw [wedge_sub_right, wedge_sub_right, ← wedge_assoc α A0, ← wedge_assoc α α,
          ← wedge_assoc α u, wedge_self_of_odd hα_b.isTotDeg ⟨0, rfl⟩, hαu0,
          wedge_zero_left, wedge_zero_left, sub_zero, sub_zero] at hαE
      have hξu : wedge ξ (conjForm u) = 0 := by rw [hξ_eq, wedge_neg_left, hαE, neg_zero]
      rw [hξ_eq_smul, wedge_smul_left] at hξu
      have hcu0 : conjForm u = 0 :=
        hwedge_top_inj _ (fun b hb => Finset.card_eq_zero.mp ((isBideg_conjForm hu_b) b hb).1)
          ((smul_eq_zero.mp hξu).resolve_left hξc_ne)
      have := congrArg conjForm hcu0
      rwa [conjForm_invol, conjForm_zero] at this
    -- Step 3: `α ∧ B0 = 0`, hence `d(α ∧ φ^3) = ξ`!
    have hαB0 : wedge α B0 = 0 := by
      rw [hu0, conjForm_zero, wedge_zero_right, wedge_zero_left, zero_sub, sub_zero, neg_eq_zero] at hE0
      exact hE0
    refine ⟨wedge α (gen10 i3), ?_, ?_⟩
    · exact isTotDeg_wedge hα_b.isTotDeg (isTotDeg_gen10 i3)
    · rw [extDeriv_wedge hDeg hα_b.isTotDeg, hfree_extDeriv α hα_free, wedge_zero_left, zero_add,
          extDeriv_gen10, hd3_eq, wedge_add_right, hαB0, add_zero, hξ_eq]
      simp

private lemma twoStep8D_typeB_proof (dGen : Fin 4 → BidegForm 4)
    (hB : IsTwoStep8DTypeB dGen) :
    HasCornerRefinedBettiZero (extDeriv dGen) := by
  obtain ⟨hInt, hd0, hd1, hd23supp⟩ := hB
  apply cornerRefinedBettiZero_of_skewHermitian4 hInt
  intro ξ γ20 γ11 hξ hξd hγ20 hγ11 hγ11c hdel20 h21
  have hDeg := isTotDeg_two_of_isIntegrable hInt
  set i0 : Fin 4 := Fin.ofNat 4 0
  set i1 : Fin 4 := Fin.ofNat 4 1
  set i2 : Fin 4 := Fin.ofNat 4 2
  set i3 : Fin 4 := Fin.ofNat 4 3
  -- Split `dGen i2 = a2 • mon {i0, i1} ∅ + B2` and `dGen i3 = a3 • mon {i0, i1} ∅ + B3`
  set a2 : ℂ := dGen i2 ({i0, i1}, ∅)
  set a3 : ℂ := dGen i3 ({i0, i1}, ∅)
  set B2 : BidegForm 4 := bidegProj 1 1 (dGen i2)
  set B3 : BidegForm 4 := bidegProj 1 1 (dGen i3)
  have hB2_b : IsBideg 1 1 B2 := isBideg_bidegProj _
  have hB3_b : IsBideg 1 1 B3 := isBideg_bidegProj _
  have h23_lt2 : ∀ j : Fin 4, j = i2 ∨ j = i3 → ∀ b ∈ (dGen j).support,
      (∀ x ∈ b.1, x.val < 2) ∧ (∀ x ∈ b.2, x.val < 2) := by
    intro j hj b hb
    apply hd23supp j (by rcases hj with rfl | rfl <;> simp [i2, i3]) b hb
  have h20_eq : ∀ j : Fin 4, j = i2 ∨ j = i3 →
      bidegProj 2 0 (dGen j) = dGen j ({i0, i1}, ∅) • mon {i0, i1} ∅ := by
    intro j hj
    ext b; rw [bidegProj_apply, Finsupp.smul_apply, mon_apply]
    by_cases h : b = ({i0, i1}, ∅)
    · subst h
      have hc2 : ({i0, i1} : Finset (Fin 4)).card = 2 := by decide
      simp [hc2]
    · rw [ite_eq_right (Ne.symm h), smul_zero]
      split_ifs with hbc
      · by_contra hne
        have hmem := Finsupp.mem_support_iff.mpr hne
        obtain ⟨h1, _⟩ := h23_lt2 j hj b hmem
        have hb2e : b.2 = ∅ := Finset.card_eq_zero.mp hbc.2
        have hsub : b.1 ⊆ {i0, i1} := by
          intro x hx; have hx2 := h1 x hx
          simp only [Finset.mem_insert, Finset.mem_singleton]
          match x with
          | ⟨0, _⟩ => exact Or.inl rfl
          | ⟨1, _⟩ => exact Or.inr rfl
          | ⟨2, _⟩ => simp at hx2
          | ⟨3, _⟩ => simp at hx2
        have hc2 : ({i0, i1} : Finset (Fin 4)).card = 2 := by decide
        have hb1eq : b.1 = {i0, i1} := Finset.eq_of_subset_of_card_le hsub (by rw [hc2, hbc.1])
        exact h (Prod.ext hb1eq hb2e)
      · rfl
  have hd2_eq : dGen i2 = a2 • mon {i0, i1} ∅ + B2 := by
    rw [← h20_eq i2 (Or.inl rfl)]
    ext b; rw [Finsupp.add_apply, bidegProj_apply, bidegProj_apply]
    by_cases h0 : dGen i2 b = 0
    · simp [h0]
    · rcases hInt.1 i2 b (Finsupp.mem_support_iff.mpr h0) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hd3_eq : dGen i3 = a3 • mon {i0, i1} ∅ + B3 := by
    rw [← h20_eq i3 (Or.inr rfl)]
    ext b; rw [Finsupp.add_apply, bidegProj_apply, bidegProj_apply]
    by_cases h0 : dGen i3 b = 0
    · simp [h0]
    · rcases hInt.1 i3 b (Finsupp.mem_support_iff.mpr h0) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hB_lt2 : ∀ (j : Fin 4), j = i2 ∨ j = i3 → ∀ b ∈ (bidegProj 1 1 (dGen j)).support,
      (∀ x ∈ b.1, x.val < 2) ∧ (∀ x ∈ b.2, x.val < 2) := fun j hj b hb =>
    h23_lt2 j hj b (Finsupp.mem_support_iff.mpr (by
      intro h0; have := Finsupp.mem_support_iff.mp hb; simp [bidegProj_apply, h0] at this))
  have hdel_mon20 : ∀ (a b : Fin 4), a < b →
      del (extDeriv dGen) (mon {a, b} ∅) =
        if a = i2 ∧ b = i3 then a2 • mon {i0, i1, i3} ∅ - a3 • mon {i0, i1, i2} ∅ else 0 := by
    intro a b hab
    have hwa : mon {a, b} ∅ = wedge (gen10 a) (gen10 b) := by
      change mon {a, b} ∅ = wedge (gen10 a) (mon {b} ∅)
      rw [wedge_gen10_mon_of_notMem (by simp [ne_of_lt hab])]
      have hp : posIn a ({b} : Finset (Fin 4)) = 0 := by
        unfold posIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx; rw [Finset.mem_singleton] at hx; subst hx; exact not_lt.mpr (le_of_lt hab)
      simp [hp]
    have hdel_g : ∀ x : Fin 4, del (extDeriv dGen) (gen10 x) =
        if x = i2 then a2 • mon {i0, i1} ∅ else if x = i3 then a3 • mon {i0, i1} ∅ else 0 := by
      intro x
      rw [gen10, del_mon, ← gen10, extDeriv_gen10]
      simp only [Finset.card_singleton, Finset.card_empty]
      match x with
      | ⟨0, _⟩ =>
        rw [show (⟨0, by omega⟩ : Fin 4) = i0 from rfl, hd0, bidegProj_zero]
        simp [show i0 ≠ i2 by decide, show i0 ≠ i3 by decide]
      | ⟨1, _⟩ =>
        rw [show (⟨1, by omega⟩ : Fin 4) = i1 from rfl, hd1, bidegProj_zero]
        simp [show i1 ≠ i2 by decide, show i1 ≠ i3 by decide]
      | ⟨2, _⟩ => simpa [i2, a2] using h20_eq i2 (Or.inl rfl)
      | ⟨3, _⟩ => simpa [i2, i3, a3] using h20_eq i3 (Or.inr rfl)
    rw [hwa, del_wedge_extDeriv hInt (isBideg_gen10 a) (isBideg_gen10 b),
        hdel_g a, hdel_g b]
    have hw_zero_lt2 : ∀ (x : Fin 4), x = i0 ∨ x = i1 → wedge (gen10 x) (mon {i0, i1} ∅) = 0 := by
      intro x hx
      rw [gen10, wedge_mon, wedgeBasis_eq_smul_mon]
      have hnd : ¬ Disjoint ({x} : Finset (Fin 4)) {i0, i1} := by
        rcases hx with rfl | rfl <;> decide
      exact ite_eq_right fun h => hnd h.1
    by_cases h23e : a = i2 ∧ b = i3
    · rcases h23e with ⟨rfl, rfl⟩
      simp only [show i3 ≠ i2 by decide, ↓reduceIte, and_self, wedge_smul_left, wedge_smul_right,
        show (-1 : ℤ) ^ (1 + 0) = -1 by norm_num, Int.cast_neg, Int.cast_one, neg_one_smul]
      have hw1 : wedge (mon {i0, i1} ∅) (gen10 i3) = mon {i0, i1, i3} ∅ := by
        rw [gen10, wedge_mon, wedgeBasis_eq_smul_mon]
        have h1 : Disjoint ({i0, i1} : Finset (Fin 4)) {i3} := by decide
        have ws1 : wedgeSign ({i0, i1} : Finset (Fin 4)) {i3} = 1 := by decide
        have hu1 : ({i0, i1} : Finset (Fin 4)) ∪ {i3} = {i0, i1, i3} := by decide
        rw [ite_eq_left ⟨h1, Finset.disjoint_empty_left _⟩]
        simp [ws1, hu1, wedgeSign_empty_left]
      have hw2 : wedge (gen10 i2) (mon {i0, i1} ∅) = mon {i0, i1, i2} ∅ := by
        rw [gen10, wedge_mon, wedgeBasis_eq_smul_mon]
        have h2 : Disjoint ({i2} : Finset (Fin 4)) {i0, i1} := by decide
        have ws2 : wedgeSign ({i2} : Finset (Fin 4)) {i0, i1} = 1 := by decide
        have hu2 : ({i2} : Finset (Fin 4)) ∪ {i0, i1} = {i0, i1, i2} := by decide
        rw [ite_eq_left ⟨h2, Finset.disjoint_empty_left _⟩]
        simp [ws2, hu2, wedgeSign_empty_left]
      rw [hw1, hw2, sub_eq_add_neg]
    · rw [ite_eq_right h23e]
      have ha_lt2 : a = i0 ∨ a = i1 := by
        have hav : a.val < 2 := by
          by_contra hge; push Not at hge
          have hbv : b.val < 4 := b.isLt
          have hlt : a.val < b.val := hab
          have ha2 : a = i2 := Fin.ext (by simp [i2]; omega)
          have hb3 : b = i3 := Fin.ext (by simp [i3]; omega)
          exact h23e ⟨ha2, hb3⟩
        match a with
        | ⟨0, _⟩ => exact Or.inl rfl
        | ⟨1, _⟩ => exact Or.inr rfl
        | ⟨2, _⟩ => simp at hav
        | ⟨3, _⟩ => simp at hav
      have ha2 : a ≠ i2 := by rcases ha_lt2 with rfl | rfl <;> decide
      have ha3 : a ≠ i3 := by rcases ha_lt2 with rfl | rfl <;> decide
      rw [ite_eq_right ha2, ite_eq_right ha3, wedge_zero_left, zero_add]
      have hw_r : wedge (gen10 a)
          (if b = i2 then a2 • mon {i0, i1} ∅ else if b = i3 then a3 • mon {i0, i1} ∅ else 0) = 0 := by
        split_ifs
        · rw [wedge_smul_right, hw_zero_lt2 a ha_lt2, smul_zero]
        · rw [wedge_smul_right, hw_zero_lt2 a ha_lt2, smul_zero]
        · exact wedge_zero_right _
      rw [hw_r, smul_zero]
  set lam : ℂ := γ20 ({i2, i3}, ∅)
  have hξ_eq : ξ = lam • (a2 • mon {i0, i1, i3} ∅ - a3 • mon {i0, i1, i2} ∅) := by
    rw [← hdel20, form_eq_sum_mon γ20, del_sum]
    have ht : ∀ p ∈ γ20.support, del (extDeriv dGen) (γ20 p • mon p.1 p.2) =
        if p = ({i2, i3}, ∅) then lam • (a2 • mon {i0, i1, i3} ∅ - a3 • mon {i0, i1, i2} ∅) else 0 := by
      intro p hp
      obtain ⟨hp1c, hp2c⟩ := hγ20 p hp
      have hp2e : p.2 = ∅ := Finset.card_eq_zero.mp hp2c
      obtain ⟨a, b, hab, hp1eq⟩ := Finset.card_eq_two.mp hp1c
      rw [del_smul, hp2e]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · rw [hp1eq, hdel_mon20 a b hlt]
        by_cases h23 : a = i2 ∧ b = i3
        · rcases h23 with ⟨rfl, rfl⟩
          have hp_eq : p = ({i2, i3}, ∅) := Prod.ext hp1eq hp2e
          rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left hp_eq, hp_eq]
        · have hp_ne : p ≠ ({i2, i3}, ∅) := by
            intro h
            have h1 : ({a, b} : Finset (Fin 4)) = {i2, i3} := by
              simpa [hp1eq] using congrArg Prod.fst h
            have ha_in : a ∈ ({i2, i3} : Finset (Fin 4)) := by rw [← h1]; simp
            have hb_in : b ∈ ({i2, i3} : Finset (Fin 4)) := by rw [← h1]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
            rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl
            · exact lt_irrefl _ hlt
            · exact h23 ⟨rfl, rfl⟩
            · exact absurd hlt (by decide : ¬ (i3 < i2))
            · exact lt_irrefl _ hlt
          rw [ite_eq_right h23, ite_eq_right hp_ne, smul_zero]
      · rw [hp1eq, Finset.pair_comm, hdel_mon20 b a hgt]
        by_cases h23 : b = i2 ∧ a = i3
        · rcases h23 with ⟨rfl, rfl⟩
          have hp_eq : p = ({i2, i3}, ∅) := Prod.ext (by rw [hp1eq, Finset.pair_comm]) hp2e
          rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left hp_eq, hp_eq]
        · have hp_ne : p ≠ ({i2, i3}, ∅) := by
            intro h
            have h1 : ({a, b} : Finset (Fin 4)) = {i2, i3} := by
              simpa [hp1eq] using congrArg Prod.fst h
            have ha_in : a ∈ ({i2, i3} : Finset (Fin 4)) := by rw [← h1]; simp
            have hb_in : b ∈ ({i2, i3} : Finset (Fin 4)) := by rw [← h1]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
            rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl
            · exact lt_irrefl _ hgt
            · exact absurd hgt (by decide : ¬ (i3 < i2))
            · exact h23 ⟨rfl, rfl⟩
            · exact lt_irrefl _ hgt
          rw [ite_eq_right h23, ite_eq_right hp_ne, smul_zero]
    rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq']
    by_cases hm : ({i2, i3}, (∅ : Finset (Fin 4))) ∈ γ20.support
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm]
      have hlam0 : lam = 0 := Finsupp.notMem_support_iff.mp hm
      rw [hlam0, zero_smul]
  by_cases htriv : lam = 0 ∨ (a2 = 0 ∧ a3 = 0)
  · refine ⟨0, isTotDeg_zero, ?_⟩
    rw [extDeriv_zero, hξ_eq]
    rcases htriv with h | ⟨h2, h3⟩
    · simp [h]
    · simp [h2, h3]
  · push Not at htriv
    obtain ⟨hlam, ha23⟩ := htriv
    -- Extract the 4 Hermitian entries `c22, c23, c32, c33` of `γ11`
    set c22 : ℂ := γ11 ({i2}, {i2})
    set c23 : ℂ := γ11 ({i2}, {i3})
    set c32 : ℂ := γ11 ({i3}, {i2})
    set c33 : ℂ := γ11 ({i3}, {i3})
    have hγ11_herm : ∀ x y : Fin 4, γ11 ({x}, {y}) = starRingEnd ℂ (γ11 ({y}, {x})) := by
      intro x y
      have hc1 := congrArg (fun f => f ({x}, {y})) hγ11c
      rw [Finsupp.neg_apply, conjForm, Finsupp.sum, Finsupp.finsetSum_apply] at hc1
      have ht : ∀ p : BidegBasis 4,
          ((starRingEnd ℂ (γ11 p) * (((-1 : ℤ) ^ (p.1.card * p.2.card) : ℤ) : ℂ)) • mon p.2 p.1) ({x}, {y}) =
            if p = ({y}, {x}) then -starRingEnd ℂ (γ11 ({y}, {x})) else 0 := by
        intro p; rw [Finsupp.smul_apply, mon_apply]
        by_cases hp : p = ({y}, {x})
        · subst hp; simp
        · have hne' : (p.2, p.1) ≠ ({x}, {y}) := fun h =>
            hp (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          rw [ite_eq_right hp, ite_eq_right hne', smul_zero]
      have hs : (γ11.support.sum fun p =>
          ((starRingEnd ℂ (γ11 p) * (((-1 : ℤ) ^ (p.1.card * p.2.card) : ℤ) : ℂ)) • mon p.2 p.1) ({x}, {y})) =
          -starRingEnd ℂ (γ11 ({y}, {x})) := by
        simp_rw [ht]; rw [Finset.sum_ite_eq']
        by_cases hm : ({y}, {x}) ∈ γ11.support
        · rw [ite_eq_left hm]
        · rw [ite_eq_right hm, Finsupp.notMem_support_iff.mp hm, map_zero, neg_zero]
      rw [hs] at hc1; exact neg_inj.mp hc1.symm
    have hc22_conj : starRingEnd ℂ c22 = c22 := (hγ11_herm i2 i2).symm
    have hc33_conj : starRingEnd ℂ c33 = c33 := (hγ11_herm i3 i3).symm
    have hc23_conj : starRingEnd ℂ c23 = c32 := (hγ11_herm i3 i2).symm
    have hc32_conj : starRingEnd ℂ c32 = c23 := (hγ11_herm i2 i3).symm
    -- Helper: compute `del (mon {x} {y})`
    have hdel_mon11 : ∀ (x y : Fin 4),
        del (extDeriv dGen) (mon {x} {y}) =
          (if x = i2 then a2 • mon {i0, i1} {y} else if x = i3 then a3 • mon {i0, i1} {y} else 0) -
          wedge (gen10 x) (if y = i2 then conjForm B2 else if y = i3 then conjForm B3 else 0) := by
      intro x y
      have hm : mon {x} {y} = wedge (gen10 x) (gen01 y) := by
        rw [gen10, gen01, wedge_mon, wedgeBasis_eq_smul_mon]
        simp [wedgeSign_empty_left, wedgeSign_empty_right]
      have hdel_g10 : ∀ z : Fin 4, del (extDeriv dGen) (gen10 z) =
          if z = i2 then a2 • mon {i0, i1} ∅ else if z = i3 then a3 • mon {i0, i1} ∅ else 0 := by
        intro z; rw [gen10, del_mon, ← gen10, extDeriv_gen10]
        simp only [Finset.card_singleton, Finset.card_empty]
        match z with
        | ⟨0, _⟩ =>
          rw [show (⟨0, by omega⟩ : Fin 4) = i0 from rfl, hd0, bidegProj_zero]
          simp [show i0 ≠ i2 by decide, show i0 ≠ i3 by decide]
        | ⟨1, _⟩ =>
          rw [show (⟨1, by omega⟩ : Fin 4) = i1 from rfl, hd1, bidegProj_zero]
          simp [show i1 ≠ i2 by decide, show i1 ≠ i3 by decide]
        | ⟨2, _⟩ => simpa [i2, a2] using h20_eq i2 (Or.inl rfl)
        | ⟨3, _⟩ => simpa [i2, i3, a3] using h20_eq i3 (Or.inr rfl)
      have hdel_g01 : ∀ z : Fin 4, del (extDeriv dGen) (gen01 z) =
          if z = i2 then conjForm B2 else if z = i3 then conjForm B3 else 0 := by
        intro z; rw [← conjForm_gen10, del_conjForm_extDeriv hInt, gen10, delBar_mon,
          ← gen10, extDeriv_gen10]
        simp only [Finset.card_singleton, Finset.card_empty]
        match z with
        | ⟨0, _⟩ =>
          rw [show (⟨0, by omega⟩ : Fin 4) = i0 from rfl, hd0, bidegProj_zero, conjForm_zero]
          simp [show i0 ≠ i2 by decide, show i0 ≠ i3 by decide]
        | ⟨1, _⟩ =>
          rw [show (⟨1, by omega⟩ : Fin 4) = i1 from rfl, hd1, bidegProj_zero, conjForm_zero]
          simp [show i1 ≠ i2 by decide, show i1 ≠ i3 by decide]
        | ⟨2, _⟩ => simp [i2, B2]
        | ⟨3, _⟩ => simp [i2, i3, B3]
      have hw01 : wedge (mon {i0, i1} ∅) (gen01 y) = mon {i0, i1} {y} := by
        rw [gen01, wedge_mon, wedgeBasis_eq_smul_mon]
        simp [wedgeSign_empty_left, wedgeSign_empty_right]
      rw [hm, del_wedge_extDeriv hInt (isBideg_gen10 x) (isBideg_gen01 y),
          hdel_g10 x, hdel_g01 y]
      simp only [add_zero, show (-1 : ℤ) ^ 1 = -1 by norm_num, Int.cast_neg, Int.cast_one,
        neg_one_smul, sub_eq_add_neg]
      congr 1
      split_ifs <;> simp [wedge_smul_left, wedge_zero_left, hw01]
    -- Helper: `delBar (mon {a, b} ∅)` only has `i2`/`i3` in `I` when `{a, b} = {i2, i3}`!
    have hdelBar_g10 : ∀ z : Fin 4, delBar (extDeriv dGen) (gen10 z) =
        if z = i2 then B2 else if z = i3 then B3 else 0 := by
      intro z; rw [gen10, delBar_mon, ← gen10, extDeriv_gen10]
      simp only [Finset.card_singleton, Finset.card_empty]
      match z with
      | ⟨0, _⟩ =>
        rw [show (⟨0, by omega⟩ : Fin 4) = i0 from rfl, hd0, bidegProj_zero]
        simp [show i0 ≠ i2 by decide, show i0 ≠ i3 by decide]
      | ⟨1, _⟩ =>
        rw [show (⟨1, by omega⟩ : Fin 4) = i1 from rfl, hd1, bidegProj_zero]
        simp [show i1 ≠ i2 by decide, show i1 ≠ i3 by decide]
      | ⟨2, _⟩ => simp [i2, B2]
      | ⟨3, _⟩ => simp [i2, i3, B3]
    have hconjB_lt2 : ∀ (j : Fin 4), j = i2 ∨ j = i3 → ∀ b ∈ (conjForm (bidegProj 1 1 (dGen j))).support,
        (∀ x ∈ b.1, x.val < 2) ∧ (∀ x ∈ b.2, x.val < 2) := by
      intro j hj b hb
      rw [form_eq_sum_mon (bidegProj 1 1 (dGen j)), conjForm_sum] at hb
      obtain ⟨p, hp, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb)
      rw [conjForm_smul, conjForm_mon, smul_smul] at h1
      have h2 := Finsupp.support_smul h1
      rw [support_mon, Finset.mem_singleton] at h2; subst h2
      exact (hB_lt2 j hj p hp).symm
    -- Equation A: Evaluate `h21` at `({i0, i1}, {y})` for `y ∈ {i2, i3}`!
    have hEqA : ∀ y : Fin 4, y = i2 ∨ y = i3 → γ11 ({i2}, {y}) * a2 + γ11 ({i3}, {y}) * a3 = 0 := by
      intro y hy
      have hyge : 2 ≤ y.val := by rcases hy with rfl | rfl <;> decide
      have hcoeff := congrArg (fun f => f ({i0, i1}, {y})) h21
      rw [Finsupp.add_apply, Finsupp.zero_apply] at hcoeff
      have h1 : delBar (extDeriv dGen) γ20 ({i0, i1}, {y}) = 0 := by
        rw [form_eq_sum_mon γ20, delBar_sum, Finsupp.finsetSum_apply]
        apply Finset.sum_eq_zero; intro p hp
        obtain ⟨hp1c, hp2c⟩ := hγ20 p hp
        have hp2e : p.2 = ∅ := Finset.card_eq_zero.mp hp2c
        obtain ⟨a, b, hab, hp1eq⟩ := Finset.card_eq_two.mp hp1c
        rw [delBar_smul, Finsupp.smul_apply, smul_eq_mul]
        suffices hz : delBar (extDeriv dGen) (mon p.1 p.2) ({i0, i1}, {y}) = 0 by rw [hz, mul_zero]
        have hwa : mon p.1 p.2 = wedge (gen10 a) (gen10 b) ∨ mon p.1 p.2 = -(wedge (gen10 a) (gen10 b)) := by
          rw [hp1eq, hp2e]
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · left; change mon {a, b} ∅ = wedge (gen10 a) (mon {b} ∅)
            rw [wedge_gen10_mon_of_notMem (by simp [ne_of_lt hlt])]
            have hpos : posIn a ({b} : Finset (Fin 4)) = 0 := by
              unfold posIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro x hx; rw [Finset.mem_singleton] at hx; subst hx; exact not_lt.mpr (le_of_lt hlt)
            simp [hpos]
          · right; rw [Finset.pair_comm]
            have h1' : mon {b, a} ∅ = wedge (gen10 b) (gen10 a) := by
              change mon {b, a} ∅ = wedge (gen10 b) (mon {a} ∅)
              rw [wedge_gen10_mon_of_notMem (by simp [ne_of_lt hgt])]
              have hpos : posIn b ({a} : Finset (Fin 4)) = 0 := by
                unfold posIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro x hx; rw [Finset.mem_singleton] at hx; subst hx; exact not_lt.mpr (le_of_lt hgt)
              simp [hpos]
            rw [h1', wedge_graded_comm (isTotDeg_gen10 b) (isTotDeg_gen10 a)]; simp
        have hdb_z : ∀ x z : Fin 4, wedge (delBar (extDeriv dGen) (gen10 x)) (gen10 z) ({i0, i1}, {y}) = 0 := by
          intro x z; rw [hdelBar_g10 x]
          by_contra hne
          have hmem := Finsupp.mem_support_iff.mpr hne
          unfold wedge at hmem
          obtain ⟨px, hpx, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hmem)
          obtain ⟨pz, hpz, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1)
          rw [gen10, support_mon, Finset.mem_singleton] at hpz; subst hpz
          have h3 := Finsupp.support_smul h2
          rw [wedgeBasis_eq_smul_mon] at h3
          split_ifs at h3 with hd
          · have h4 := Finsupp.support_smul h3
            rw [support_mon, Finset.mem_singleton] at h4
            have hK : px.2 ∪ ∅ = {y} := (congrArg Prod.snd h4).symm
            have hy_in : y ∈ px.2 := by rw [Finset.union_empty] at hK; rw [hK]; exact Finset.mem_singleton_self y
            have hlt2 : y.val < 2 := by
              split_ifs at hpx with hx2 hx3
              · exact (hB_lt2 i2 (Or.inl rfl) px hpx).2 y hy_in
              · exact (hB_lt2 i3 (Or.inr rfl) px hpx).2 y hy_in
              · simp at hpx
            omega
          · simp at h3
        have hdb_z2 : ∀ x z : Fin 4, wedge (gen10 x) (delBar (extDeriv dGen) (gen10 z)) ({i0, i1}, {y}) = 0 := by
          intro x z; rw [hdelBar_g10 z]
          by_contra hne
          have hmem := Finsupp.mem_support_iff.mpr hne
          unfold wedge at hmem
          obtain ⟨px, hpx, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hmem)
          obtain ⟨pz, hpz, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1)
          rw [gen10, support_mon, Finset.mem_singleton] at hpx; subst hpx
          have h3 := Finsupp.support_smul h2
          rw [wedgeBasis_eq_smul_mon] at h3
          split_ifs at h3 with hd
          · have h4 := Finsupp.support_smul h3
            rw [support_mon, Finset.mem_singleton] at h4
            have hK : ∅ ∪ pz.2 = {y} := (congrArg Prod.snd h4).symm
            have hy_in : y ∈ pz.2 := by rw [Finset.empty_union] at hK; rw [hK]; exact Finset.mem_singleton_self y
            have hlt2 : y.val < 2 := by
              split_ifs at hpz with hz2 hz3
              · exact (hB_lt2 i2 (Or.inl rfl) pz hpz).2 y hy_in
              · exact (hB_lt2 i3 (Or.inr rfl) pz hpz).2 y hy_in
              · simp at hpz
            omega
          · simp at h3
        rcases hwa with h | h <;>
        · rw [h]
          try rw [delBar_neg, Finsupp.neg_apply, neg_eq_zero]
          rw [delBar_wedge_extDeriv hInt (isBideg_gen10 a) (isBideg_gen10 b),
            Finsupp.add_apply, Finsupp.smul_apply, hdb_z, hdb_z2, smul_zero, add_zero]
      have h2 : del (extDeriv dGen) γ11 ({i0, i1}, {y}) = γ11 ({i2}, {y}) * a2 + γ11 ({i3}, {y}) * a3 := by
        conv_lhs => rw [form_eq_sum_mon γ11, del_sum, Finsupp.finsetSum_apply]
        have ht : ∀ p ∈ γ11.support, (del (extDeriv dGen) (γ11 p • mon p.1 p.2)) ({i0, i1}, {y}) =
            (if p = ({i2}, {y}) then γ11 ({i2}, {y}) * a2 else 0) +
            (if p = ({i3}, {y}) then γ11 ({i3}, {y}) * a3 else 0) := by
          intro p hp
          obtain ⟨hp1c, hp2c⟩ := hγ11 p hp
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hp1c
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hp2c
          have hpeq : p = ({x}, {z}) := Prod.ext hx hz
          rw [del_smul, Finsupp.smul_apply, smul_eq_mul, hx, hz, hdel_mon11 x z, Finsupp.sub_apply]
          have hw_zero : wedge (gen10 x) (if z = i2 then conjForm B2 else if z = i3 then conjForm B3 else 0)
              ({i0, i1}, {y}) = 0 := by
            by_contra hne
            have hmem := Finsupp.mem_support_iff.mpr hne
            unfold wedge at hmem
            obtain ⟨px, hpx, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hmem)
            obtain ⟨pz, hpz, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1)
            rw [gen10, support_mon, Finset.mem_singleton] at hpx; subst hpx
            have h3 := Finsupp.support_smul h2
            rw [wedgeBasis_eq_smul_mon] at h3
            split_ifs at h3 with hd
            · have h4 := Finsupp.support_smul h3
              rw [support_mon, Finset.mem_singleton] at h4
              have hK : ∅ ∪ pz.2 = {y} := (congrArg Prod.snd h4).symm
              have hy_in : y ∈ pz.2 := by rw [Finset.empty_union] at hK; rw [hK]; exact Finset.mem_singleton_self y
              have hlt2 : y.val < 2 := by
                split_ifs at hpz with hz2 hz3
                · exact (hconjB_lt2 i2 (Or.inl rfl) pz hpz).2 y hy_in
                · exact (hconjB_lt2 i3 (Or.inr rfl) pz hpz).2 y hy_in
                · simp at hpz
              omega
            · simp at h3
          rw [hw_zero, sub_zero, hpeq]
          by_cases hx2 : x = i2
          · subst hx2
            have hne23 : (({i2}, {z}) : BidegBasis 4) ≠ ({i3}, {y}) := fun h =>
              (by decide : i2 ≠ i3) (Finset.singleton_injective (Prod.mk.inj h).1)
            rw [ite_eq_left rfl, ite_eq_right hne23, add_zero, Finsupp.smul_apply, mon_apply]
            by_cases hzy : z = y
            · subst hzy; simp
            · have hne1 : (({i0, i1}, {z}) : BidegBasis 4) ≠ ({i0, i1}, {y}) := fun h =>
                hzy (Finset.singleton_injective (Prod.mk.inj h).2)
              have hne2 : (({i2}, {z}) : BidegBasis 4) ≠ ({i2}, {y}) := fun h =>
                hzy (Finset.singleton_injective (Prod.mk.inj h).2)
              simp [hne1, hne2]
          · by_cases hx3 : x = i3
            · subst hx3
              have hne32 : (({i3}, {z}) : BidegBasis 4) ≠ ({i2}, {y}) := fun h =>
                (by decide : i3 ≠ i2) (Finset.singleton_injective (Prod.mk.inj h).1)
              rw [ite_eq_right hx2, ite_eq_left rfl, ite_eq_right hne32, zero_add, Finsupp.smul_apply, mon_apply]
              by_cases hzy : z = y
              · subst hzy; simp
              · have hne1 : (({i0, i1}, {z}) : BidegBasis 4) ≠ ({i0, i1}, {y}) := fun h =>
                  hzy (Finset.singleton_injective (Prod.mk.inj h).2)
                have hne2 : (({i3}, {z}) : BidegBasis 4) ≠ ({i3}, {y}) := fun h =>
                  hzy (Finset.singleton_injective (Prod.mk.inj h).2)
                simp [hne1, hne2]
            · have hne1 : (({x}, {z}) : BidegBasis 4) ≠ ({i2}, {y}) := fun h =>
                hx2 (Finset.singleton_injective (Prod.mk.inj h).1)
              have hne2 : (({x}, {z}) : BidegBasis 4) ≠ ({i3}, {y}) := fun h =>
                hx3 (Finset.singleton_injective (Prod.mk.inj h).1)
              rw [ite_eq_right hx2, ite_eq_right hx3, ite_eq_right hne1, ite_eq_right hne2]
              simp
        rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        congr 1
        · by_cases hm : ({i2}, {y}) ∈ γ11.support
          · rw [ite_eq_left hm]
          · rw [ite_eq_right hm, Finsupp.notMem_support_iff.mp hm, zero_mul]
        · by_cases hm : ({i3}, {y}) ∈ γ11.support
          · rw [ite_eq_left hm]
          · rw [ite_eq_right hm, Finsupp.notMem_support_iff.mp hm, zero_mul]
      rw [h1, h2, zero_add] at hcoeff
      exact hcoeff
    have hA2 : c22 * a2 + c32 * a3 = 0 := hEqA i2 (Or.inl rfl)
    have hA3 : c23 * a2 + c33 * a3 = 0 := hEqA i3 (Or.inr rfl)
    -- Equation B: Evaluate `h21` at `({r, j}, {s})` for `r, s < 2` and `j ∈ {i2, i3}`!
    have hEqB : ∀ (j : Fin 4), j = i2 ∨ j = i3 →
        (if j = i2 then -(lam • B3) else lam • B2) -
          (γ11 ({j}, {i2}) • conjForm B2 + γ11 ({j}, {i3}) • conjForm B3) = 0 := by
      intro j hj
      have hjge : 2 ≤ j.val := by rcases hj with rfl | rfl <;> decide
      ext b
      rw [Finsupp.zero_apply]
      by_cases hb11 : b.1.card = 1 ∧ b.2.card = 1 ∧ (∀ x ∈ b.1, x.val < 2) ∧ (∀ x ∈ b.2, x.val < 2)
      · obtain ⟨hb1c, hb2c, hb1lt, hb2lt⟩ := hb11
        obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hb1c
        obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hb2c
        have hrlt : r.val < 2 := hb1lt r (hr ▸ Finset.mem_singleton_self r)
        have hslt : s.val < 2 := hb2lt s (hs ▸ Finset.mem_singleton_self s)
        have hbeq : b = ({r}, {s}) := Prod.ext hr hs
        rw [hbeq]
        have hlt_rj : r < j := by change r.val < j.val; omega
        have hcoeff := congrArg (fun f => f ({r, j}, {s})) h21
        rw [Finsupp.add_apply, Finsupp.zero_apply] at hcoeff
        -- Helper: `wedge (gen10 j) f ({r, j}, {s}) = - f ({r}, {s})` for `f` supported on `< 2`!
        have hw_j_left : ∀ (f : BidegForm 4), IsBideg 1 1 f →
            (∀ q ∈ f.support, (∀ x ∈ q.1, x.val < 2) ∧ (∀ x ∈ q.2, x.val < 2)) →
            wedge (gen10 j) f ({r, j}, {s}) = -f ({r}, {s}) := by
          intro f hf hflt
          conv_lhs => rw [form_eq_sum_mon f, wedge_sum_right, Finsupp.finsetSum_apply]
          have ht : ∀ q ∈ f.support, (wedge (gen10 j) (f q • mon q.1 q.2)) ({r, j}, {s}) =
              if q = ({r}, {s}) then -f ({r}, {s}) else 0 := by
            intro q hq
            obtain ⟨hq1c, hq2c⟩ := hf q hq
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hq1c
            obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hq2c
            have hxlt : x.val < 2 := (hflt q hq).1 x (hx ▸ Finset.mem_singleton_self x)
            have hlt_xj : x < j := by change x.val < j.val; omega
            rw [wedge_smul_right, hx, hy, wedge_gen10_mon_of_notMem (by simp [ne_of_gt hlt_xj])]
            have hpos : posIn j ({x} : Finset (Fin 4)) = 1 := by
              unfold posIn; have : ({x} : Finset (Fin 4)).filter (· < j) = {x} := by simp [hlt_xj]
              rw [this]; simp
            rw [hpos, Finset.pair_comm, Finsupp.smul_apply, Finsupp.smul_apply, mon_apply]
            have hqeq : q = ({x}, {y}) := Prod.ext hx hy
            rw [hqeq]
            by_cases hxy : (({x}, {y}) : BidegBasis 4) = ({r}, {s})
            · have hxr : x = r := Finset.singleton_injective (Prod.mk.inj hxy).1
              have hys : y = s := Finset.singleton_injective (Prod.mk.inj hxy).2
              subst hxr; subst hys; simp
            · have hne' : (({x, j}, {y}) : BidegBasis 4) ≠ ({r, j}, {s}) := by
                intro h; apply hxy
                have h1 := congrArg (fun S => S.erase j) (Prod.mk.inj h).1
                have h2 := (Prod.mk.inj h).2
                have he1 : ({x, j} : Finset (Fin 4)).erase j = {x} := by
                  ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨hz, rfl | rfl⟩; exact rfl; exact absurd rfl hz
                  · rintro rfl; exact ⟨ne_of_lt hlt_xj, Or.inl rfl⟩
                have he2 : ({r, j} : Finset (Fin 4)).erase j = {r} := by
                  ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨hz, rfl | rfl⟩; exact rfl; exact absurd rfl hz
                  · rintro rfl; exact ⟨ne_of_lt hlt_rj, Or.inl rfl⟩
                rw [he1, he2] at h1
                exact Prod.ext h1 h2
              simp [hxy, hne']
          rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq']
          by_cases hm : ({r}, {s}) ∈ f.support
          · rw [ite_eq_left hm]
          · rw [ite_eq_right hm, Finsupp.notMem_support_iff.mp hm, neg_zero]
        -- Compute `delBar γ20 ({r, j}, {s})`
        have h1 : delBar (extDeriv dGen) γ20 ({r, j}, {s}) =
            if j = i2 then lam * B3 ({r}, {s}) else -(lam * B2 ({r}, {s})) := by
          rw [form_eq_sum_mon γ20, delBar_sum, Finsupp.finsetSum_apply]
          have ht : ∀ p ∈ γ20.support, (delBar (extDeriv dGen) (γ20 p • mon p.1 p.2)) ({r, j}, {s}) =
              if p = ({i2, i3}, ∅) then
                (if j = i2 then lam * B3 ({r}, {s}) else -(lam * B2 ({r}, {s})))
              else 0 := by
            intro p hp
            obtain ⟨hp1c, hp2c⟩ := hγ20 p hp
            have hp2e : p.2 = ∅ := Finset.card_eq_zero.mp hp2c
            obtain ⟨a, d, had, hp1eq⟩ := Finset.card_eq_two.mp hp1c
            rw [delBar_smul, Finsupp.smul_apply, smul_eq_mul]
            by_cases hp23 : p = ({i2, i3}, ∅)
            · rw [ite_eq_left hp23, hp23]
              have hm23 : mon {i2, i3} ∅ = wedge (gen10 i2) (gen10 i3) := by
                change mon {i2, i3} ∅ = wedge (gen10 i2) (mon {i3} ∅)
                rw [wedge_gen10_mon_of_notMem (by decide)]
                have hp0 : posIn i2 ({i3} : Finset (Fin 4)) = 0 := by decide
                simp [hp0]
              rw [hm23, delBar_wedge_extDeriv hInt (isBideg_gen10 i2) (isBideg_gen10 i3),
                  hdelBar_g10 i2, hdelBar_g10 i3]
              simp only [show i3 ≠ i2 by decide, ↓reduceIte, add_zero,
                show (-1 : ℤ) ^ 1 = -1 by norm_num, Int.cast_neg, Int.cast_one, neg_one_smul,
                Finsupp.add_apply, Finsupp.neg_apply]
              have hw_comm : wedge B2 (gen10 i3) = wedge (gen10 i3) B2 := by
                rw [wedge_graded_comm hB2_b.isTotDeg (isTotDeg_gen10 i3)]
                simp
              rw [hw_comm]
              rcases hj with rfl | rfl
              · simp only [↓reduceIte]
                have h30 : wedge (gen10 i3) B2 ({r, i2}, {s}) = 0 := by
                  by_contra hne
                  have hmem := Finsupp.mem_support_iff.mpr hne
                  unfold wedge at hmem
                  obtain ⟨px, hpx, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hmem)
                  obtain ⟨py, _, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1)
                  rw [gen10, support_mon, Finset.mem_singleton] at hpx; subst hpx
                  have h3 := Finsupp.support_smul h2
                  rw [wedgeBasis_eq_smul_mon] at h3
                  split_ifs at h3 with hd
                  · have h4 := Finsupp.support_smul h3
                    rw [support_mon, Finset.mem_singleton] at h4
                    have hI : ({i3} : Finset (Fin 4)) ∪ py.1 = {r, i2} := (Prod.mk.inj h4).1.symm
                    have hi3_in : i3 ∈ ({r, i2} : Finset (Fin 4)) := by rw [← hI]; simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hi3_in
                    rcases hi3_in with heq | heq
                    · have := congrArg Fin.val heq; simp [i3] at this; omega
                    · exact (by decide : i3 ≠ i2) heq
                  · simp at h3
                rw [h30, zero_add, hw_j_left B3 hB3_b (hB_lt2 i3 (Or.inr rfl)), neg_neg]
              · simp only [show i3 ≠ i2 by decide, ↓reduceIte]
                have h20 : wedge (gen10 i2) B3 ({r, i3}, {s}) = 0 := by
                  by_contra hne
                  have hmem := Finsupp.mem_support_iff.mpr hne
                  unfold wedge at hmem
                  obtain ⟨px, hpx, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hmem)
                  obtain ⟨py, _, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1)
                  rw [gen10, support_mon, Finset.mem_singleton] at hpx; subst hpx
                  have h3 := Finsupp.support_smul h2
                  rw [wedgeBasis_eq_smul_mon] at h3
                  split_ifs at h3 with hd
                  · have h4 := Finsupp.support_smul h3
                    rw [support_mon, Finset.mem_singleton] at h4
                    have hI : ({i2} : Finset (Fin 4)) ∪ py.1 = {r, i3} := (Prod.mk.inj h4).1.symm
                    have hi2_in : i2 ∈ ({r, i3} : Finset (Fin 4)) := by rw [← hI]; simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hi2_in
                    rcases hi2_in with heq | heq
                    · have := congrArg Fin.val heq; simp [i2] at this; omega
                    · exact (by decide : i2 ≠ i3) heq
                  · simp at h3
                rw [h20, neg_zero, add_zero, hw_j_left B2 hB2_b (hB_lt2 i2 (Or.inl rfl)), mul_neg]
            · rw [ite_eq_right hp23]
              suffices hz : delBar (extDeriv dGen) (mon p.1 p.2) ({r, j}, {s}) = 0 by rw [hz, mul_zero]
              -- Since `p ≠ ({i2, i3}, ∅)`, at least one of `a, d` has `< 2`, so every term of `delBar (mon p.1 p.2)` has `I ⊆ {0, 1}`!
              have hnot23 : a.val < 2 ∨ d.val < 2 := by
                by_contra hboth; push Not at hboth
                apply hp23; apply Prod.ext _ hp2e
                rw [hp1eq]
                fin_cases a <;> fin_cases d <;> dsimp only at had hboth ⊢
                all_goals first | (exfalso; simp at hboth; done) | (exact absurd rfl had) | decide
              have hw_lt2 : ∀ (x z : Fin 4), z.val < 2 →
                  wedge (delBar (extDeriv dGen) (gen10 x)) (gen10 z) ({r, j}, {s}) = 0 := by
                intro x z hzlt; rw [hdelBar_g10 x]
                by_contra hne
                have hmem := Finsupp.mem_support_iff.mpr hne
                unfold wedge at hmem
                obtain ⟨px, hpx, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hmem)
                obtain ⟨pz, hpz, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1)
                rw [gen10, support_mon, Finset.mem_singleton] at hpz; subst hpz
                have h3 := Finsupp.support_smul h2
                rw [wedgeBasis_eq_smul_mon] at h3
                split_ifs at h3 with hd
                · have h4 := Finsupp.support_smul h3
                  rw [support_mon, Finset.mem_singleton] at h4
                  have hI : px.1 ∪ {z} = {r, j} := (congrArg Prod.fst h4).symm
                  have hj_in : j ∈ px.1 ∪ {z} := hI ▸ by simp
                  rcases Finset.mem_union.mp hj_in with hjx | hjz
                  · have hlt2 : j.val < 2 := by
                      split_ifs at hpx with hx2 hx3
                      · exact (hB_lt2 i2 (Or.inl rfl) px hpx).1 j hjx
                      · exact (hB_lt2 i3 (Or.inr rfl) px hpx).1 j hjx
                      · simp at hpx
                    omega
                  · rw [Finset.mem_singleton] at hjz; subst hjz; omega
                · simp at h3
              have hwa : mon p.1 p.2 = wedge (gen10 a) (gen10 d) ∨ mon p.1 p.2 = -(wedge (gen10 a) (gen10 d)) := by
                rw [hp1eq, hp2e]
                rcases lt_or_gt_of_ne had with hlt | hgt
                · left; change mon {a, d} ∅ = wedge (gen10 a) (mon {d} ∅)
                  rw [wedge_gen10_mon_of_notMem (by simp [ne_of_lt hlt])]
                  have hpos : posIn a ({d} : Finset (Fin 4)) = 0 := by
                    unfold posIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                    intro x hx; rw [Finset.mem_singleton] at hx; subst hx; exact not_lt.mpr (le_of_lt hlt)
                  simp [hpos]
                · right; rw [Finset.pair_comm]
                  have h1' : mon {d, a} ∅ = wedge (gen10 d) (gen10 a) := by
                    change mon {d, a} ∅ = wedge (gen10 d) (mon {a} ∅)
                    rw [wedge_gen10_mon_of_notMem (by simp [ne_of_lt hgt])]
                    have hpos : posIn d ({a} : Finset (Fin 4)) = 0 := by
                      unfold posIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                      intro x hx; rw [Finset.mem_singleton] at hx; subst hx; exact not_lt.mpr (le_of_lt hgt)
                    simp [hpos]
                  rw [h1', wedge_graded_comm (isTotDeg_gen10 d) (isTotDeg_gen10 a)]; simp
              rcases hwa with h | h <;>
              · rw [h]
                try rw [delBar_neg, Finsupp.neg_apply, neg_eq_zero]
                rw [delBar_wedge_extDeriv hInt (isBideg_gen10 a) (isBideg_gen10 d),
                  Finsupp.add_apply, Finsupp.smul_apply]
                rcases hnot23 with halt | hdlt
                · have hda0 : delBar (extDeriv dGen) (gen10 a) = 0 := by
                    rw [hdelBar_g10 a]
                    have ha2 : a ≠ i2 := fun h => by subst h; simp [i2] at halt
                    have ha3 : a ≠ i3 := fun h => by subst h; simp [i3] at halt
                    simp [ha2, ha3]
                  have hcomm : wedge (gen10 a) (delBar (extDeriv dGen) (gen10 d)) =
                      wedge (delBar (extDeriv dGen) (gen10 d)) (gen10 a) := by
                    rw [wedge_graded_comm (isTotDeg_gen10 a) (isBideg_delBar _ (isBideg_gen10 d)).isTotDeg]
                    simp
                  rw [hda0, wedge_zero_left, hcomm, hw_lt2 d a halt]; simp
                · have hdd0 : delBar (extDeriv dGen) (gen10 d) = 0 := by
                    rw [hdelBar_g10 d]
                    have hd2' : d ≠ i2 := fun h => by subst h; simp [i2] at hdlt
                    have hd3' : d ≠ i3 := fun h => by subst h; simp [i3] at hdlt
                    simp [hd2', hd3']
                  rw [hdd0, wedge_zero_right, hw_lt2 a d hdlt]; simp
          rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq']
          by_cases hm : ({i2, i3}, (∅ : Finset (Fin 4))) ∈ γ20.support
          · rw [ite_eq_left hm]
          · rw [ite_eq_right hm]
            have hlam0 : lam = 0 := Finsupp.notMem_support_iff.mp hm
            split_ifs <;> simp [hlam0]
        -- Compute `del γ11 ({r, j}, {s})`
        have h2 : del (extDeriv dGen) γ11 ({r, j}, {s}) =
            γ11 ({j}, {i2}) * conjForm B2 ({r}, {s}) + γ11 ({j}, {i3}) * conjForm B3 ({r}, {s}) := by
          conv_lhs => rw [form_eq_sum_mon γ11, del_sum, Finsupp.finsetSum_apply]
          have ht : ∀ p ∈ γ11.support, (del (extDeriv dGen) (γ11 p • mon p.1 p.2)) ({r, j}, {s}) =
              (if p = ({j}, {i2}) then γ11 ({j}, {i2}) * conjForm B2 ({r}, {s}) else 0) +
              (if p = ({j}, {i3}) then γ11 ({j}, {i3}) * conjForm B3 ({r}, {s}) else 0) := by
            intro p hp
            obtain ⟨hp1c, hp2c⟩ := hγ11 p hp
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hp1c
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hp2c
            have hpeq : p = ({x}, {z}) := Prod.ext hx hz
            rw [del_smul, Finsupp.smul_apply, smul_eq_mul, hx, hz, hdel_mon11 x z, Finsupp.sub_apply]
            have hfirst0 : (if x = i2 then a2 • mon {i0, i1} {z} else if x = i3 then a3 • mon {i0, i1} {z} else 0)
                ({r, j}, {s}) = 0 := by
              have hne_I : ({i0, i1} : Finset (Fin 4)) ≠ {r, j} := by
                intro h
                have hj_in : j ∈ ({i0, i1} : Finset (Fin 4)) := h ▸ by simp
                rcases Finset.mem_insert.mp hj_in with rfl | h1'
                · simp [i0] at hjge
                · rw [Finset.mem_singleton] at h1'; subst h1'; simp [i1] at hjge
              have hne_p : ({i0, i1}, ({z} : Finset (Fin 4))) ≠ ({r, j}, {s}) :=
                fun h => hne_I (congrArg Prod.fst h)
              split_ifs <;> simp [mon_apply, hne_p]
            rw [hfirst0, zero_sub, mul_neg, hpeq]
            by_cases hxj : x = j
            · subst hxj
              by_cases hz2 : z = i2
              · subst hz2
                have hne23 : (({x}, {i2}) : BidegBasis 4) ≠ ({x}, {i3}) := fun h =>
                  (by decide : i2 ≠ i3) (Finset.singleton_injective (Prod.mk.inj h).2)
                rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne23, add_zero,
                    hw_j_left (conjForm B2) (isBideg_conjForm hB2_b) (hconjB_lt2 i2 (Or.inl rfl)),
                    mul_neg, neg_neg]
              · by_cases hz3 : z = i3
                · subst hz3
                  have hne32 : (({x}, {i3}) : BidegBasis 4) ≠ ({x}, {i2}) := fun h =>
                    (by decide : i3 ≠ i2) (Finset.singleton_injective (Prod.mk.inj h).2)
                  rw [ite_eq_right hz2, ite_eq_left rfl, ite_eq_right hne32, ite_eq_left rfl,
                      zero_add, hw_j_left (conjForm B3) (isBideg_conjForm hB3_b) (hconjB_lt2 i3 (Or.inr rfl)),
                      mul_neg, neg_neg]
                · have hne2 : (({x}, {z}) : BidegBasis 4) ≠ ({x}, {i2}) := fun h =>
                    hz2 (Finset.singleton_injective (Prod.mk.inj h).2)
                  have hne3 : (({x}, {z}) : BidegBasis 4) ≠ ({x}, {i3}) := fun h =>
                    hz3 (Finset.singleton_injective (Prod.mk.inj h).2)
                  rw [ite_eq_right hz2, ite_eq_right hz3, ite_eq_right hne2, ite_eq_right hne3,
                      wedge_zero_right]; simp
            · have hne2 : (({x}, {z}) : BidegBasis 4) ≠ ({j}, {i2}) := fun h =>
                hxj (Finset.singleton_injective (Prod.mk.inj h).1)
              have hne3 : (({x}, {z}) : BidegBasis 4) ≠ ({j}, {i3}) := fun h =>
                hxj (Finset.singleton_injective (Prod.mk.inj h).1)
              rw [ite_eq_right hne2, ite_eq_right hne3, add_zero]
              suffices hw0 : wedge (gen10 x) (if z = i2 then conjForm B2 else if z = i3 then conjForm B3 else 0)
                  ({r, j}, {s}) = 0 by rw [hw0, mul_zero, neg_zero]
              by_contra hne
              have hmem := Finsupp.mem_support_iff.mpr hne
              unfold wedge at hmem
              obtain ⟨px, hpx, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hmem)
              obtain ⟨pz, hpz, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1)
              rw [gen10, support_mon, Finset.mem_singleton] at hpx; subst hpx
              have h3 := Finsupp.support_smul h2
              rw [wedgeBasis_eq_smul_mon] at h3
              split_ifs at h3 with hd
              · have h4 := Finsupp.support_smul h3
                rw [support_mon, Finset.mem_singleton] at h4
                have hI : ({x} : Finset (Fin 4)) ∪ pz.1 = {r, j} := (Prod.mk.inj h4).1.symm
                have hj_in : j ∈ {x} ∪ pz.1 := hI ▸ by simp
                rcases Finset.mem_union.mp hj_in with hjx | hjz
                · exact hxj (Finset.mem_singleton.mp hjx).symm
                · have hlt2 : j.val < 2 := by
                    split_ifs at hpz with hz2 hz3
                    · exact (hconjB_lt2 i2 (Or.inl rfl) pz hpz).1 j hjz
                    · exact (hconjB_lt2 i3 (Or.inr rfl) pz hpz).1 j hjz
                    · simp at hpz
                  omega
              · simp at h3
          rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
          congr 1
          · by_cases hm : ({j}, {i2}) ∈ γ11.support
            · rw [ite_eq_left hm]
            · rw [ite_eq_right hm, Finsupp.notMem_support_iff.mp hm, zero_mul]
          · by_cases hm : ({j}, {i3}) ∈ γ11.support
            · rw [ite_eq_left hm]
            · rw [ite_eq_right hm, Finsupp.notMem_support_iff.mp hm, zero_mul]
        rw [h1, h2] at hcoeff
        simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        split_ifs at hcoeff ⊢ <;> simp only [Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul] <;>
          linear_combination -hcoeff
      · -- Outside `(1, 1)` with `< 2`, every term in `B2, B3, conjForm B2, conjForm B3` vanishes!
        have hzero_f : ∀ f : BidegForm 4, IsBideg 1 1 f →
            (∀ q ∈ f.support, (∀ x ∈ q.1, x.val < 2) ∧ (∀ x ∈ q.2, x.val < 2)) → f b = 0 := by
          intro f hf hflt; by_contra hne
          have hmem := Finsupp.mem_support_iff.mpr hne
          exact hb11 ⟨(hf b hmem).1, (hf b hmem).2, (hflt b hmem).1, (hflt b hmem).2⟩
        simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          hzero_f (conjForm B2) (isBideg_conjForm hB2_b) (hconjB_lt2 i2 (Or.inl rfl)),
          hzero_f (conjForm B3) (isBideg_conjForm hB3_b) (hconjB_lt2 i3 (Or.inr rfl)),
          mul_zero, add_zero, sub_zero]
        split_ifs
        · simp [hzero_f B3 hB3_b (hB_lt2 i3 (Or.inr rfl))]
        · simp [hzero_f B2 hB2_b (hB_lt2 i2 (Or.inl rfl))]
    have hEqB2 : -(lam • B3) - (c22 • conjForm B2 + c23 • conjForm B3) = 0 := by
      simpa [c22, c23] using hEqB i2 (Or.inl rfl)
    have hEqB3 : lam • B2 - (c32 • conjForm B2 + c33 • conjForm B3) = 0 := by
      simpa [i2, i3, c32, c33] using hEqB i3 (Or.inr rfl)
    -- Eliminate `conjForm B2, conjForm B3` via `a2 • hEqB2 + a3 • hEqB3 = 0` ⇒ `a3 • B2 = a2 • B3`!
    have hlinB : a3 • B2 = a2 • B3 := by
      have hcomb : a2 • (-(lam • B3) - (c22 • conjForm B2 + c23 • conjForm B3)) +
          a3 • (lam • B2 - (c32 • conjForm B2 + c33 • conjForm B3)) = 0 := by
        rw [hEqB2, hEqB3, smul_zero, smul_zero, add_zero]
      have hrearr : a2 • (-(lam • B3) - (c22 • conjForm B2 + c23 • conjForm B3)) +
          a3 • (lam • B2 - (c32 • conjForm B2 + c33 • conjForm B3)) =
          lam • (a3 • B2 - a2 • B3) -
          (c22 * a2 + c32 * a3) • conjForm B2 - (c23 * a2 + c33 * a3) • conjForm B3 := by
        simp only [smul_sub, smul_add, smul_neg, smul_smul]
        have h1 : (c22 * a2 + c32 * a3) • conjForm B2 = (a2 * c22) • conjForm B2 + (a3 * c32) • conjForm B2 := by
          rw [add_smul]; congr 1 <;> ring_nf
        have h2 : (c23 * a2 + c33 * a3) • conjForm B3 = (a2 * c23) • conjForm B3 + (a3 * c33) • conjForm B3 := by
          rw [add_smul]; congr 1 <;> ring_nf
        have h3 : (lam * a3) • B2 = (a3 * lam) • B2 := by rw [mul_comm]
        have h4 : (lam * a2) • B3 = (a2 * lam) • B3 := by rw [mul_comm]
        rw [h1, h2, h3, h4]; abel
      rw [hrearr, hA2, hA3, zero_smul, zero_smul, sub_zero, sub_zero] at hcomb
      exact sub_eq_zero.mp ((smul_eq_zero.mp hcomb).resolve_left hlam)
    -- Deduce `B2 = 0 ∧ B3 = 0`!
    have hB23_zero : B2 = 0 ∧ B3 = 0 := by
      by_cases ha2 : a2 ≠ 0
      · have hB3_eq : B3 = (a3 * a2⁻¹) • B2 := by
          have := congrArg (fun f => a2⁻¹ • f) hlinB
          rw [smul_smul, smul_smul, inv_mul_cancel₀ ha2, one_smul, mul_comm] at this
          exact this.symm
        have hB2_zero : B2 = 0 := by
          have h1 := hEqB3
          rw [hB3_eq, conjForm_smul, smul_smul, ← add_smul] at h1
          have hcoeff0 : c32 + c33 * starRingEnd ℂ (a3 * a2⁻¹) = 0 := by
            have hconj := congrArg (starRingEnd ℂ) hA3
            rw [map_add, map_mul, map_mul, map_zero, hc23_conj, hc33_conj] at hconj
            have ha2c : starRingEnd ℂ a2 ≠ 0 := by intro h; exact ha2 ((map_eq_zero _).mp h)
            have hmul : (c32 + c33 * starRingEnd ℂ (a3 * a2⁻¹)) * starRingEnd ℂ a2 = 0 := by
              rw [map_mul, map_inv₀, add_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ ha2c, mul_one]
              exact hconj
            exact (mul_eq_zero.mp hmul).resolve_right ha2c
          rw [hcoeff0, zero_smul, sub_zero] at h1
          exact (smul_eq_zero.mp h1).resolve_left hlam
        exact ⟨hB2_zero, by rw [hB3_eq, hB2_zero, smul_zero]⟩
      · have ha3 : a3 ≠ 0 := ha23 (not_not.mp ha2)
        have hB2_eq : B2 = (a2 * a3⁻¹) • B3 := by
          have := congrArg (fun f => a3⁻¹ • f) hlinB
          rw [smul_smul, smul_smul, inv_mul_cancel₀ ha3, one_smul, mul_comm] at this
          exact this
        have hB3_zero : B3 = 0 := by
          have h1 := hEqB2
          rw [hB2_eq, conjForm_smul, smul_smul, ← add_smul] at h1
          have hcoeff0 : c22 * starRingEnd ℂ (a2 * a3⁻¹) + c23 = 0 := by
            have hconj := congrArg (starRingEnd ℂ) hA2
            rw [map_add, map_mul, map_mul, map_zero, hc22_conj, hc32_conj] at hconj
            have ha3c : starRingEnd ℂ a3 ≠ 0 := by intro h; exact ha3 ((map_eq_zero _).mp h)
            have hmul : (c22 * starRingEnd ℂ (a2 * a3⁻¹) + c23) * starRingEnd ℂ a3 = 0 := by
              rw [map_mul, map_inv₀, add_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ ha3c, mul_one]
              exact hconj
            exact (mul_eq_zero.mp hmul).resolve_right ha3c
          rw [hcoeff0, zero_smul, sub_zero, neg_eq_zero] at h1
          exact (smul_eq_zero.mp h1).resolve_left hlam
        exact ⟨by rw [hB2_eq, hB3_zero, smul_zero], hB3_zero⟩
    -- Therefore `d(lam • mon {i2, i3} ∅) = ξ`!
    refine ⟨lam • mon {i2, i3} ∅, isTotDeg_smul _ (isTotDeg_mon (by decide)), ?_⟩
    rw [extDeriv_smul, ← del_add_delBar_extDeriv hInt, hdel_mon20 i2 i3 (by decide)]
    have hdb23 : delBar (extDeriv dGen) (mon {i2, i3} ∅) = 0 := by
      have hm23 : mon {i2, i3} ∅ = wedge (gen10 i2) (gen10 i3) := by
        change mon {i2, i3} ∅ = wedge (gen10 i2) (mon {i3} ∅)
        rw [wedge_gen10_mon_of_notMem (by decide)]
        have hp0 : posIn i2 ({i3} : Finset (Fin 4)) = 0 := by decide
        simp [hp0]
      rw [hm23, delBar_wedge_extDeriv hInt (isBideg_gen10 i2) (isBideg_gen10 i3),
          hdelBar_g10 i2, hdelBar_g10 i3]
      simp [i2, i3, hB23_zero.1, hB23_zero.2, wedge_zero_left, wedge_zero_right]
    rw [hdb23, add_zero, hξ_eq]; simp

end Part2AB

/-! ### Part (3): Strongly Non-Nilpotent 8D LUV2023 Families I & II -/

section Part3

private lemma luv_families_proof (dGen : Fin 4 → BidegForm 4)
    (hLUV : IsLUVFamilyI dGen ∨ IsLUVFamilyII dGen) :
    HasCornerRefinedBettiZero (extDeriv dGen) := by
  have hInt : IsIntegrableDGA dGen := hLUV.elim (fun h => h.1) (fun h => h.1)
  have hsplit := del_add_delBar_extDeriv hInt
  intro ξ ⟨hξBideg, hξd, ζ, γ, hζBideg, _, hγDeg, hγd⟩
  -- Extract `γ20 := bidegProj 2 0 γ` with `del d γ20 = ξ` and `delBar d ξ = 0`
  set γ20 := bidegProj 2 0 γ
  set γ11 := bidegProj 1 1 γ
  set γ02 := bidegProj 0 2 γ
  have hγdecomp : γ = γ20 + γ11 + γ02 := by
    have h1 := eq_sum_bidegProj_of_inHodgeFilt (inHodgeFilt_zero_iff.mpr hγDeg)
    have hIcc : Finset.Icc 0 2 = {0, 1, 2} := by decide
    rw [hIcc] at h1
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton] at h1
    rw [h1]; dsimp only [γ20, γ11, γ02]; abel
  have hdel20 : del (extDeriv dGen) γ20 = ξ := by
    have h1 := hγd
    rw [hγdecomp, ← hsplit (γ20 + γ11 + γ02), del_add, del_add, delBar_add, delBar_add] at h1
    have hp := congrArg (bidegProj 3 0) h1
    simp only [bidegProj_add] at hp
    rw [bidegProj_of_isBideg (isBideg_del _ (isBideg_bidegProj γ)),
        bidegProj_eq_zero_of_isBideg_ne (isBideg_del _ (isBideg_bidegProj (p := 1) (q := 1) γ)) (Or.inl (by omega)),
        bidegProj_eq_zero_of_isBideg_ne (isBideg_del _ (isBideg_bidegProj (p := 0) (q := 2) γ)) (Or.inl (by omega)),
        bidegProj_eq_zero_of_isBideg_ne (isBideg_delBar _ (isBideg_bidegProj (p := 2) (q := 0) γ)) (Or.inl (by omega)),
        bidegProj_eq_zero_of_isBideg_ne (isBideg_delBar _ (isBideg_bidegProj (p := 1) (q := 1) γ)) (Or.inl (by omega)),
        bidegProj_eq_zero_of_isBideg_ne (isBideg_delBar _ (isBideg_bidegProj (p := 0) (q := 2) γ)) (Or.inl (by omega)),
        bidegProj_of_isBideg hξBideg,
        bidegProj_eq_zero_of_isBideg_ne hζBideg (Or.inl (by omega))] at hp
    simpa using hp
  have hdelBarξ : delBar (extDeriv dGen) ξ = 0 := by
    have h1 := hξd
    rw [← hsplit ξ] at h1
    have hp := congrArg (bidegProj 3 1) h1
    rw [bidegProj_add, bidegProj_zero,
        bidegProj_eq_zero_of_isBideg_ne (isBideg_del _ hξBideg) (Or.inl (by omega)),
        bidegProj_of_isBideg (isBideg_delBar _ hξBideg), zero_add] at hp
    exact hp
  rcases hLUV with ⟨_, δ, hδ, him, hdb⟩ | ⟨_, ε, μ, b, hεμ, him, hdb1, hdb2⟩
  · obtain ⟨c, hc⟩ := him γ20 (isBideg_bidegProj γ)
    rw [hdel20] at hc
    rw [hc, delBar_smul, hdb, smul_smul] at hdelBarξ
    have hcoeff := congrArg (fun f => f ({Fin.ofNat 4 0, Fin.ofNat 4 1, Fin.ofNat 4 2}, {Fin.ofNat 4 0})) hdelBarξ
    rw [Finsupp.smul_apply, mon_apply_self, smul_eq_mul, mul_one, Finsupp.zero_apply] at hcoeff
    have hne : -Complex.I * δ ≠ 0 := by
      apply mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      rcases hδ with rfl | rfl <;> norm_num
    have hc0 : c = 0 := (mul_eq_zero.mp hcoeff).resolve_right hne
    exact ⟨0, isTotDeg_zero, by rw [extDeriv_zero, hc, hc0, zero_smul]⟩
  · obtain ⟨c₁, c₂, hc⟩ := him γ20 (isBideg_bidegProj γ)
    rw [hdel20] at hc
    rw [hc, delBar_add, delBar_smul, delBar_smul, hdb1, hdb2] at hdelBarξ
    have hne1 : (({Fin.ofNat 4 0, Fin.ofNat 4 1, Fin.ofNat 4 2} : Finset (Fin 4)), ({Fin.ofNat 4 0} : Finset (Fin 4))) ≠
        ({Fin.ofNat 4 0, Fin.ofNat 4 1, Fin.ofNat 4 3}, {Fin.ofNat 4 0}) := by decide
    have hne2 : (({Fin.ofNat 4 0, Fin.ofNat 4 1, Fin.ofNat 4 3} : Finset (Fin 4)), ({Fin.ofNat 4 3} : Finset (Fin 4))) ≠
        ({Fin.ofNat 4 0, Fin.ofNat 4 1, Fin.ofNat 4 3}, {Fin.ofNat 4 0}) := by decide
    have hne3 : (({Fin.ofNat 4 0, Fin.ofNat 4 1, Fin.ofNat 4 2} : Finset (Fin 4)), ({Fin.ofNat 4 1} : Finset (Fin 4))) ≠
        ({Fin.ofNat 4 0, Fin.ofNat 4 1, Fin.ofNat 4 3}, {Fin.ofNat 4 0}) := by decide
    have hne4 : (({Fin.ofNat 4 0, Fin.ofNat 4 1, Fin.ofNat 4 2} : Finset (Fin 4)), ({Fin.ofNat 4 0} : Finset (Fin 4))) ≠
        ({Fin.ofNat 4 0, Fin.ofNat 4 1, Fin.ofNat 4 2}, {Fin.ofNat 4 1}) := by decide
    have hne5 : (({Fin.ofNat 4 0, Fin.ofNat 4 1, Fin.ofNat 4 3} : Finset (Fin 4)), ({Fin.ofNat 4 0} : Finset (Fin 4))) ≠
        ({Fin.ofNat 4 0, Fin.ofNat 4 1, Fin.ofNat 4 2}, {Fin.ofNat 4 1}) := by decide
    have hne6 : (({Fin.ofNat 4 0, Fin.ofNat 4 1, Fin.ofNat 4 3} : Finset (Fin 4)), ({Fin.ofNat 4 3} : Finset (Fin 4))) ≠
        ({Fin.ofNat 4 0, Fin.ofNat 4 1, Fin.ofNat 4 2}, {Fin.ofNat 4 1}) := by decide
    have hc2_0 : c₂ = 0 := by
      rcases hεμ with hε | hμ
      · have hco := congrArg (fun f => f ({Fin.ofNat 4 0, Fin.ofNat 4 1, Fin.ofNat 4 3}, {Fin.ofNat 4 0})) hdelBarξ
        simp only [Finsupp.add_apply, Finsupp.smul_apply, mon_apply, Finsupp.zero_apply,
          hne1, hne2, hne3, ↓reduceIte, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero] at hco
        exact (mul_eq_zero.mp hco).resolve_right (neg_ne_zero.mpr hε)
      · have hco := congrArg (fun f => f ({Fin.ofNat 4 0, Fin.ofNat 4 1, Fin.ofNat 4 2}, {Fin.ofNat 4 1})) hdelBarξ
        simp only [Finsupp.add_apply, Finsupp.smul_apply, mon_apply, Finsupp.zero_apply,
          hne4, hne5, hne6, ↓reduceIte, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero] at hco
        exact (mul_eq_zero.mp hco).resolve_right hμ
    rw [hc2_0, zero_smul, add_zero] at hdelBarξ hc
    have hco := congrArg (fun f => f ({Fin.ofNat 4 0, Fin.ofNat 4 1, Fin.ofNat 4 2}, {Fin.ofNat 4 0})) hdelBarξ
    simp only [Finsupp.smul_apply, mon_apply_self, smul_eq_mul, mul_one, Finsupp.zero_apply] at hco
    have hc1_0 : c₁ = 0 := (mul_eq_zero.mp hco).resolve_right (neg_ne_zero.mpr Complex.I_ne_zero)
    exact ⟨0, isTotDeg_zero, by rw [extDeriv_zero, hc, hc1_0, zero_smul]⟩

end Part3

/-! ### Part (4): Complex-Phase `SL(6, ℤ)` Galois Obstruction -/

section Part4

open Polynomial

private lemma monic_dvd_int_coeff_zero_abs_eq_one {P : ℤ[X]} (hP : P.Monic)
    (hP0 : |P.coeff 0| = 1) {Q : ℚ[X]} (hQ : Q.Monic) (hdvd : Q ∣ P.map (algebraMap ℤ ℚ)) :
    |Q.coeff 0| = 1 := by
  obtain ⟨R_Q, hRQ⟩ := hdvd
  have hRQ_monic : R_Q.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hRQ
    rw [Polynomial.leadingCoeff_mul, hQ.leadingCoeff, one_mul,
        Polynomial.leadingCoeff_map_of_injective Int.cast_injective, hP.leadingCoeff] at hlc
    exact hlc.symm
  obtain ⟨Q', hQ'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hP ⟨R_Q, hRQ⟩
  rw [hQ.leadingCoeff, C_1, mul_one] at hQ'
  obtain ⟨R', hR'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hP ⟨Q, by rw [hRQ, mul_comm]⟩
  rw [hRQ_monic.leadingCoeff, C_1, mul_one] at hR'
  have hR : P = Q' * R' := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
    rw [Polynomial.map_mul, hQ', hR', hRQ]
  have h0 : P.coeff 0 = Q'.coeff 0 * R'.coeff 0 := by rw [hR, Polynomial.mul_coeff_zero]
  have habs : |Q'.coeff 0| * |R'.coeff 0| = 1 := by rw [← abs_mul, ← h0, hP0]
  have hQ'0 : |Q'.coeff 0| = 1 := Int.eq_one_of_mul_eq_one_right (abs_nonneg _) habs
  have hQ0 : Q.coeff 0 = (Q'.coeff 0 : ℚ) := by
    rw [← hQ', Polynomial.coeff_map]; rfl
  rw [hQ0]
  exact_mod_cast hQ'0

private lemma norm_coeff_zero_eq_prod_roots {Q : ℂ[X]} (hQ : Q.Monic) :
    ‖Q.coeff 0‖ = (Q.roots.map fun r : ℂ => ‖r‖).prod := by
  have hsp : Q.Splits := IsAlgClosed.splits Q
  have hprod := hsp.eq_prod_roots
  rw [hQ.leadingCoeff, C_1, one_mul] at hprod
  have heval := congrArg (Polynomial.eval 0) hprod
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_multiset_prod] at heval
  have hmap : (Q.roots.map fun a => Polynomial.X - Polynomial.C a).map (Polynomial.eval 0) =
      Q.roots.map fun a => -a := by
    rw [Multiset.map_map]; congr 1; ext a; simp
  rw [hmap] at heval
  rw [heval]
  have haux : ∀ (s : Multiset ℂ), ‖(s.map fun a => -a).prod‖ = (s.map fun r => ‖r‖).prod := by
    intro s
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
          norm_mul, norm_neg, ih]
  exact haux Q.roots

private lemma isCoprime_X_sub_C_left_of_eval_ne_zero {r : ℂ} {f : ℂ[X]} (hf : f.eval r ≠ 0) :
    IsCoprime (Polynomial.X - Polynomial.C r) f := by
  have hdiv := Polynomial.X_sub_C_mul_divByMonic_eq_sub_modByMonic f r
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hdiv
  refine ⟨-Polynomial.C (f.eval r)⁻¹ * (f /ₘ (Polynomial.X - Polynomial.C r)),
          Polynomial.C (f.eval r)⁻¹, ?_⟩
  have h1 : f - (Polynomial.X - Polynomial.C r) * (f /ₘ (Polynomial.X - Polynomial.C r)) =
      Polynomial.C (f.eval r) := by
    linear_combination -hdiv
  calc (-Polynomial.C (f.eval r)⁻¹ * (f /ₘ (Polynomial.X - Polynomial.C r))) *
          (Polynomial.X - Polynomial.C r) +
        Polynomial.C (f.eval r)⁻¹ * f
      = Polynomial.C (f.eval r)⁻¹ *
          (f - (Polynomial.X - Polynomial.C r) * (f /ₘ (Polynomial.X - Polynomial.C r))) := by ring
    _ = Polynomial.C (f.eval r)⁻¹ * Polynomial.C (f.eval r) := by rw [h1]
    _ = Polynomial.C ((f.eval r)⁻¹ * f.eval r) := by rw [← Polynomial.C_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hf, Polynomial.C_1]

private lemma beltramiChainPoly_roots (u : ℝ) (α : ℂ) (a₁ a₂ a₃ : ℤ) :
    (beltramiChainPoly u α a₁ a₂ a₃).roots =
      {((u : ℂ) ^ a₁) * α, ((u : ℂ) ^ a₁) * α⁻¹,
       ((u : ℂ) ^ a₂) * α, ((u : ℂ) ^ a₂) * α⁻¹,
       ((u : ℂ) ^ a₃) * α, ((u : ℂ) ^ a₃) * α⁻¹} := by
  unfold beltramiChainPoly
  have hne : ∀ z : ℂ, (Polynomial.X - Polynomial.C z) ≠ 0 := Polynomial.X_sub_C_ne_zero
  repeat rw [Polynomial.roots_mul (mul_ne_zero _ _)]
  all_goals try exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hne _) (hne _)) (hne _)) (hne _)) (hne _)
  all_goals try exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hne _) (hne _)) (hne _)) (hne _)
  all_goals try exact mul_ne_zero (mul_ne_zero (hne _) (hne _)) (hne _)
  all_goals try exact mul_ne_zero (hne _) (hne _)
  all_goals try exact hne _
  simp only [Polynomial.roots_X_sub_C]
  rfl

private lemma beltramiChainPoly_monic (u : ℝ) (α : ℂ) (a₁ a₂ a₃ : ℤ) :
    (beltramiChainPoly u α a₁ a₂ a₃).Monic := by
  unfold beltramiChainPoly
  exact ((((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)).mul
    (Polynomial.monic_X_sub_C _)).mul (Polynomial.monic_X_sub_C _)).mul
    (Polynomial.monic_X_sub_C _) |>.mul (Polynomial.monic_X_sub_C _)

private lemma beltramiChainPoly_perm12 (u : ℝ) (α : ℂ) (a₁ a₂ a₃ : ℤ) :
    beltramiChainPoly u α a₁ a₂ a₃ = beltramiChainPoly u α a₂ a₁ a₃ := by
  unfold beltramiChainPoly; ring

private lemma beltramiChainPoly_perm23 (u : ℝ) (α : ℂ) (a₁ a₂ a₃ : ℤ) :
    beltramiChainPoly u α a₁ a₂ a₃ = beltramiChainPoly u α a₁ a₃ a₂ := by
  unfold beltramiChainPoly; ring

private lemma norm_u_zpow_mul_alpha {u : ℝ} (hu : 1 < u) {α : ℂ} (hα : ‖α‖ = 1) (a : ℤ) :
    ‖((u : ℂ) ^ a) * α‖ = u ^ a ∧ ‖((u : ℂ) ^ a) * α⁻¹‖ = u ^ a := by
  have hu0 : 0 < u := by linarith
  have h1 : ‖(u : ℂ) ^ a‖ = u ^ a := by
    rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu0)]
  constructor
  · rw [norm_mul, h1, hα, mul_one]
  · rw [norm_mul, h1, norm_inv, hα, inv_one, mul_one]

/-- Case 1 (`a₂ = a₃`, `a₁ = -2 * a₂`, `a₂ ≠ 0`): ruled out via `gcd` + Gauss's lemma. -/
private lemma sl6_case1 {P : ℤ[X]} (hP : P.Monic) (hP0 : |P.coeff 0| = 1)
    {u : ℝ} (hu : 1 < u) {α : ℂ} (hα : ‖α‖ = 1) {a : ℤ} (ha : a ≠ 0)
    (hmap : P.map (Int.castRingHom ℂ) = beltramiChainPoly u α (-2 * a) a a) : False := by
  set PQ : ℚ[X] := P.map (algebraMap ℤ ℚ)
  have hPQ_monic : PQ.Monic := hP.map _
  have hPQ_map : PQ.map (algebraMap ℚ ℂ) = beltramiChainPoly u α (-2 * a) a a := by
    dsimp only [PQ]; rw [Polynomial.map_map]; exact hmap
  set v : ℝ := u ^ a
  have hv_pos : 0 < v := zpow_pos (by linarith) a
  have hv_ne1 : v ≠ 1 := by
    intro h
    have : a = 0 := (zpow_right_injective₀ (by linarith : (0 : ℝ) < u) (ne_of_gt hu)) (by simpa [v] using h)
    exact ha this
  have hα_ne0 : α ≠ 0 := by intro h; rw [h, norm_zero] at hα; norm_num at hα
  have hv2_ne : (u : ℂ) ^ (-2 * a) ≠ (u : ℂ) ^ a := by
    intro heq
    have hn := congrArg norm heq
    rw [norm_zpow, norm_zpow, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hn
    have : (-2 * a : ℤ) = a := (zpow_right_injective₀ (by linarith) (ne_of_gt hu)) hn
    omega
  have hα_root_ne : ∀ s t : ℤ, s = 1 ∨ s = -1 → t = 1 ∨ t = -1 →
      ((u : ℂ) ^ (-2 * a)) * α ^ s ≠ ((u : ℂ) ^ a) * α ^ t := by
    intro s t hs ht heq
    have hn := congrArg norm heq
    have hns : ‖α ^ s‖ = 1 := by rw [norm_zpow, hα, one_zpow]
    have hnt : ‖α ^ t‖ = 1 := by rw [norm_zpow, hα, one_zpow]
    rw [norm_mul, norm_mul, hns, hnt, mul_one, mul_one, norm_zpow, norm_zpow,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hn
    have : (-2 * a : ℤ) = a := (zpow_right_injective₀ (by linarith) (ne_of_gt hu)) hn
    omega
  -- Helper: any monic `G : ℚ[X]` dividing `PQ` with `G.map ℂ = (X - v α)(X - v α⁻¹)` gives contradiction!
  have hcontra : ∀ (G : ℚ[X]), G.Monic → G ∣ PQ →
      G.map (algebraMap ℚ ℂ) =
        (Polynomial.X - Polynomial.C (((u : ℂ) ^ a) * α)) *
        (Polynomial.X - Polynomial.C (((u : ℂ) ^ a) * α⁻¹)) → False := by
    intro G hGm hGdvd hGmap
    have hG0 : |G.coeff 0| = 1 := monic_dvd_int_coeff_zero_abs_eq_one hP hP0 hGm hGdvd
    have hG0C : ‖(G.map (algebraMap ℚ ℂ)).coeff 0‖ = 1 := by
      rw [Polynomial.coeff_map]
      change ‖((G.coeff 0 : ℚ) : ℂ)‖ = 1
      rw [Complex.norm_ratCast]; exact_mod_cast hG0
    rw [hGmap] at hG0C
    have hc0 : ((Polynomial.X - Polynomial.C (((u : ℂ) ^ a) * α)) *
        (Polynomial.X - Polynomial.C (((u : ℂ) ^ a) * α⁻¹))).coeff 0 = ((u : ℂ) ^ a) ^ 2 := by
      rw [Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_sub,
          Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, Polynomial.coeff_C_zero,
          zero_sub, zero_sub, neg_mul_neg]
      calc (((u : ℂ) ^ a) * α) * (((u : ℂ) ^ a) * α⁻¹)
          = (((u : ℂ) ^ a) * ((u : ℂ) ^ a)) * (α * α⁻¹) := by ring
        _ = ((u : ℂ) ^ a) ^ 2 := by rw [mul_inv_cancel₀ hα_ne0, mul_one, sq]
    rw [hc0, norm_pow, norm_zpow, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hG0C
    have hvsq : v ^ 2 = 1 := hG0C
    have : (v - 1) * (v + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact hv_ne1 (sub_eq_zero.mp h)
    · linarith
  -- Use EuclideanDomain `gcd` over `ℚ[X]` (which commutes with `algebraMap ℚ ℂ` up to units!)
  have hgcd_map : ∀ (f g : ℚ[X]),
      Associated ((EuclideanDomain.gcd f g).map (algebraMap ℚ ℂ))
        (EuclideanDomain.gcd (f.map (algebraMap ℚ ℂ)) (g.map (algebraMap ℚ ℂ))) := by
    intro f g
    apply associated_of_dvd_dvd
    · exact EuclideanDomain.dvd_gcd (Polynomial.map_dvd _ (EuclideanDomain.gcd_dvd_left f g))
        (Polynomial.map_dvd _ (EuclideanDomain.gcd_dvd_right f g))
    · have hxy := EuclideanDomain.gcd_eq_gcd_ab f g
      have hxyC := congrArg (Polynomial.map (algebraMap ℚ ℂ)) hxy
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul] at hxyC
      rw [hxyC]
      exact dvd_add (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right _ _) _)
  have hassoc_monic : ∀ {f g : ℂ[X]}, f.Monic → g.Monic → Associated f g → f = g := by
    intro f g hf hg ⟨u', hu'⟩
    have hlc := congrArg Polynomial.leadingCoeff hu'
    rw [Polynomial.leadingCoeff_mul, hf.leadingCoeff, hg.leadingCoeff, one_mul] at hlc
    have hu1 : (u' : ℂ[X]) = 1 := by
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit u'.isUnit
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hlc ⊢
      rw [Polynomial.leadingCoeff_C] at hlc
      rw [hlc, C_1]
    rw [← hu', hu1, mul_one]
  by_cases hαpm : α = 1 ∨ α = -1
  · -- Subcase 1b: `α = ±1`, `P_C = (X - r₁)² (X - r₂)⁴`, take `gcd(PQ', PQ'')`!
    set r1 : ℂ := ((u : ℂ) ^ (-2 * a)) * α
    set r2 : ℂ := ((u : ℂ) ^ a) * α
    have hαinv : α⁻¹ = α := by rcases hαpm with rfl | rfl <;> simp
    have hPC_eq : PQ.map (algebraMap ℚ ℂ) =
        (Polynomial.X - Polynomial.C r1) ^ 2 * (Polynomial.X - Polynomial.C r2) ^ 4 := by
      rw [hPQ_map]; unfold beltramiChainPoly; rw [hαinv]; dsimp only [r1, r2]; ring
    have hr12 : r1 ≠ r2 := by
      intro h; apply hv2_ne
      exact mul_right_cancel₀ hα_ne0 h
    set gQ : ℚ[X] := EuclideanDomain.gcd (Polynomial.derivative PQ)
      (Polynomial.derivative (Polynomial.derivative PQ))
    have hgQ_ne : gQ ≠ 0 := by
      intro h0
      have h1 := EuclideanDomain.gcd_dvd_left (Polynomial.derivative PQ)
        (Polynomial.derivative (Polynomial.derivative PQ))
      have hC := hgcd_map (Polynomial.derivative PQ) (Polynomial.derivative (Polynomial.derivative PQ))
      change Associated (gQ.map (algebraMap ℚ ℂ)) _ at hC
      rw [h0, Polynomial.map_zero] at hC
      have hzero : EuclideanDomain.gcd ((Polynomial.derivative PQ).map (algebraMap ℚ ℂ))
          ((Polynomial.derivative (Polynomial.derivative PQ)).map (algebraMap ℚ ℂ)) = 0 := by
        obtain ⟨u', hu'⟩ := hC
        rw [zero_mul] at hu'; exact hu'.symm
      rw [← Polynomial.derivative_map, ← Polynomial.derivative_map, ← Polynomial.derivative_map] at hzero
      have hmul_ne : (Polynomial.derivative (PQ.map (algebraMap ℚ ℂ))) ≠ 0 := by
        rw [hPC_eq]
        have hd1' : Polynomial.derivative ((Polynomial.X - Polynomial.C r1) ^ 2 *
            (Polynomial.X - Polynomial.C r2) ^ 4) =
            (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) ^ 3 *
              (Polynomial.C 6 * Polynomial.X - Polynomial.C (2 * r2 + 4 * r1)) := by
          simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
            Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one, Nat.cast_ofNat,
            map_add, map_mul, map_ofNat]
          ring
        rw [hd1']
        have hlin_ne : Polynomial.C (6 : ℂ) * Polynomial.X - Polynomial.C (2 * r2 + 4 * r1) ≠ 0 := by
          intro h
          have hc1 := congrArg (fun f => Polynomial.coeff f 1) h
          simp at hc1
        exact mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero r1)
          (pow_ne_zero 3 (Polynomial.X_sub_C_ne_zero r2))) hlin_ne
      exact hmul_ne (EuclideanDomain.gcd_eq_zero_iff.mp hzero).1
    set G : ℚ[X] := gQ * Polynomial.C gQ.leadingCoeff⁻¹
    have hGm : G.Monic := by
      dsimp only [G]; rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hgQ_ne)]
    have hGmap : G.map (algebraMap ℚ ℂ) = (Polynomial.X - Polynomial.C r2) ^ 2 := by
      have hassoc1 : Associated (G.map (algebraMap ℚ ℂ)) (gQ.map (algebraMap ℚ ℂ)) := by
        dsimp only [G]; rw [Polynomial.map_mul, Polynomial.map_C]
        exact (associated_mul_unit_right _ _
          (Polynomial.isUnit_C.mpr (Ne.isUnit (by simp [Polynomial.leadingCoeff_ne_zero.mpr hgQ_ne])))).symm
      have hassoc2 := hgcd_map (Polynomial.derivative PQ) (Polynomial.derivative (Polynomial.derivative PQ))
      have hd1 : Polynomial.derivative (PQ.map (algebraMap ℚ ℂ)) =
          (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) ^ 3 *
            (Polynomial.C 6 * Polynomial.X - Polynomial.C (2 * r2 + 4 * r1)) := by
        rw [hPC_eq]
        simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one, Nat.cast_ofNat,
          map_add, map_mul, map_ofNat]
        ring
      have hd2 : Polynomial.derivative (Polynomial.derivative (PQ.map (algebraMap ℚ ℂ))) =
          (Polynomial.X - Polynomial.C r2) ^ 2 *
            (Polynomial.C 30 * Polynomial.X ^ 2 - Polynomial.C (20 * r2 + 40 * r1) * Polynomial.X +
              Polynomial.C (2 * r2 ^ 2 + 16 * r1 * r2 + 12 * r1 ^ 2)) := by
        rw [hd1]
        simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.derivative_ofNat,
          sub_zero, mul_one, mul_zero, zero_mul, add_zero, zero_add, Nat.cast_ofNat,
          map_add, map_mul, map_pow, map_ofNat]
        ring
      have hcop : IsCoprime ((Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) *
          (Polynomial.C 6 * Polynomial.X - Polynomial.C (2 * r2 + 4 * r1)))
          (Polynomial.C 30 * Polynomial.X ^ 2 - Polynomial.C (20 * r2 + 40 * r1) * Polynomial.X +
            Polynomial.C (2 * r2 ^ 2 + 16 * r1 * r2 + 12 * r1 ^ 2)) := by
        apply IsCoprime.mul_left
        · apply IsCoprime.mul_left
          · apply isCoprime_X_sub_C_left_of_eval_ne_zero
            simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_C, Polynomial.eval_X]
            have hval : 30 * r1 ^ 2 - (20 * r2 + 40 * r1) * r1 +
                (2 * r2 ^ 2 + 16 * r1 * r2 + 12 * r1 ^ 2) = 2 * (r1 - r2) ^ 2 := by ring
            rw [hval]
            exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (sub_ne_zero.mpr hr12))
          · apply isCoprime_X_sub_C_left_of_eval_ne_zero
            simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_C, Polynomial.eval_X]
            have hval : 30 * r2 ^ 2 - (20 * r2 + 40 * r1) * r2 +
                (2 * r2 ^ 2 + 16 * r1 * r2 + 12 * r1 ^ 2) = 12 * (r2 - r1) ^ 2 := by ring
            rw [hval]
            exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (sub_ne_zero.mpr hr12.symm))
        · have hlin : Polynomial.C (6 : ℂ) * Polynomial.X - Polynomial.C (2 * r2 + 4 * r1) =
              Polynomial.C 6 * (Polynomial.X - Polynomial.C ((r2 + 2 * r1) / 3)) := by
            simp only [mul_sub, ← C_mul]; congr 2; ring
          rw [hlin]
          apply IsCoprime.mul_left
          · exact ⟨Polynomial.C (6 : ℂ)⁻¹, 0, by rw [zero_mul, add_zero, ← Polynomial.C_mul]; norm_num⟩
          · apply isCoprime_X_sub_C_left_of_eval_ne_zero
            simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_C, Polynomial.eval_X]
            have hval : 30 * ((r2 + 2 * r1) / 3) ^ 2 - (20 * r2 + 40 * r1) * ((r2 + 2 * r1) / 3) +
                (2 * r2 ^ 2 + 16 * r1 * r2 + 12 * r1 ^ 2) = (-4 / 3) * (r1 - r2) ^ 2 := by ring
            rw [hval]
            exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (sub_ne_zero.mpr hr12))
      have hgcd_eq : Associated (EuclideanDomain.gcd
          ((Polynomial.derivative PQ).map (algebraMap ℚ ℂ))
          ((Polynomial.derivative (Polynomial.derivative PQ)).map (algebraMap ℚ ℂ)))
          ((Polynomial.X - Polynomial.C r2) ^ 2) := by
        rw [← Polynomial.derivative_map, ← Polynomial.derivative_map, ← Polynomial.derivative_map, hd2, hd1]
        have hfac : (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) ^ 3 *
            (Polynomial.C 6 * Polynomial.X - Polynomial.C (2 * r2 + 4 * r1)) =
            (Polynomial.X - Polynomial.C r2) ^ 2 *
              ((Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) *
                (Polynomial.C 6 * Polynomial.X - Polynomial.C (2 * r2 + 4 * r1))) := by ring
        rw [hfac]
        apply associated_of_dvd_dvd
        · obtain ⟨x, y, hxy⟩ := hcop
          have hmul : (Polynomial.X - Polynomial.C r2) ^ 2 * 1 =
              x * ((Polynomial.X - Polynomial.C r2) ^ 2 *
                ((Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) *
                  (Polynomial.C 6 * Polynomial.X - Polynomial.C (2 * r2 + 4 * r1)))) +
              y * ((Polynomial.X - Polynomial.C r2) ^ 2 *
                (Polynomial.C 30 * Polynomial.X ^ 2 - Polynomial.C (20 * r2 + 40 * r1) * Polynomial.X +
                  Polynomial.C (2 * r2 ^ 2 + 16 * r1 * r2 + 12 * r1 ^ 2))) := by
            calc (Polynomial.X - Polynomial.C r2) ^ 2 * 1
                = (Polynomial.X - Polynomial.C r2) ^ 2 *
                    (x * ((Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) *
                      (Polynomial.C 6 * Polynomial.X - Polynomial.C (2 * r2 + 4 * r1))) +
                     y * (Polynomial.C 30 * Polynomial.X ^ 2 - Polynomial.C (20 * r2 + 40 * r1) * Polynomial.X +
                      Polynomial.C (2 * r2 ^ 2 + 16 * r1 * r2 + 12 * r1 ^ 2))) := by rw [hxy]
              _ = _ := by ring
          rw [mul_one] at hmul
          conv_rhs => rw [hmul]
          exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _)
            (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _)
        · exact EuclideanDomain.dvd_gcd (dvd_mul_right _ _) (dvd_mul_right _ _)
      exact hassoc_monic (hGm.map _) ((Polynomial.monic_X_sub_C r2).pow 2)
        (hassoc1.trans (hassoc2.trans hgcd_eq))
    have hGdvd : G ∣ PQ := by
      have hdivC : G.map (algebraMap ℚ ℂ) ∣ PQ.map (algebraMap ℚ ℂ) := by
        rw [hGmap, hPC_eq]
        exact ⟨(Polynomial.X - Polynomial.C r1) ^ 2 * (Polynomial.X - Polynomial.C r2) ^ 2, by ring⟩
      have hrem : (PQ % G).map (algebraMap ℚ ℂ) = 0 := by
        rw [Polynomial.map_mod, EuclideanDomain.mod_eq_zero.mpr hdivC]
      have hrem0 : PQ % G = 0 := (Polynomial.map_injective _ (RingHom.injective (algebraMap ℚ ℂ)))
        (by simpa using hrem)
      exact EuclideanDomain.mod_eq_zero.mp hrem0
    exact hcontra G hGm hGdvd (by rw [hGmap, hαinv, sq])
  · -- Subcase 1a: `α ≠ ±1`, so `α ≠ α⁻¹`, and `gcd(PQ, PQ')` is `(X - v α)(X - v α⁻¹)`!
    push Not at hαpm
    have hα_ne_inv : α ≠ α⁻¹ := by
      intro h
      have hsq : α ^ 2 = 1 := by
        calc α ^ 2 = α * α := sq α
          _ = α * α⁻¹ := by rw [← h]
          _ = 1 := mul_inv_cancel₀ hα_ne0
      rcases sq_eq_one_iff.mp hsq with rfl | rfl
      · exact hαpm.1 rfl
      · exact hαpm.2 rfl
    set r1 : ℂ := ((u : ℂ) ^ (-2 * a)) * α
    set r2 : ℂ := ((u : ℂ) ^ (-2 * a)) * α⁻¹
    set r3 : ℂ := ((u : ℂ) ^ a) * α
    set r4 : ℂ := ((u : ℂ) ^ a) * α⁻¹
    have hPC_eq : PQ.map (algebraMap ℚ ℂ) =
        (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) *
        (Polynomial.X - Polynomial.C r3) ^ 2 * (Polynomial.X - Polynomial.C r4) ^ 2 := by
      rw [hPQ_map]; unfold beltramiChainPoly; dsimp only [r1, r2, r3, r4]; ring
    set gQ : ℚ[X] := EuclideanDomain.gcd PQ (Polynomial.derivative PQ)
    have hgQ_ne : gQ ≠ 0 := by
      intro h0
      exact hPQ_monic.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    set G : ℚ[X] := gQ * Polynomial.C gQ.leadingCoeff⁻¹
    have hGm : G.Monic := by
      dsimp only [G]; rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hgQ_ne)]
    have hGdvd : G ∣ PQ := by
      have h1 : gQ ∣ PQ := EuclideanDomain.gcd_dvd_left _ _
      exact (associated_mul_unit_right gQ _ (Polynomial.isUnit_C.mpr
        (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hgQ_ne)).isUnit)).dvd_iff_dvd_left.mp h1
    have hGmap : G.map (algebraMap ℚ ℂ) =
        (Polynomial.X - Polynomial.C r3) * (Polynomial.X - Polynomial.C r4) := by
      have hassoc1 : Associated (G.map (algebraMap ℚ ℂ)) (gQ.map (algebraMap ℚ ℂ)) := by
        dsimp only [G]; rw [Polynomial.map_mul, Polynomial.map_C]
        exact (associated_mul_unit_right _ _
          (Polynomial.isUnit_C.mpr (Ne.isUnit (by simp [Polynomial.leadingCoeff_ne_zero.mpr hgQ_ne])))).symm
      have hassoc2 := hgcd_map PQ (Polynomial.derivative PQ)
      set A_C : ℂ[X] := (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2)
      set B_C : ℂ[X] := (Polynomial.X - Polynomial.C r3) * (Polynomial.X - Polynomial.C r4)
      have hPQ_AB : PQ.map (algebraMap ℚ ℂ) = A_C * B_C ^ 2 := by
        rw [hPC_eq]; dsimp only [A_C, B_C]; ring
      have hdPQ_AB : Polynomial.derivative (PQ.map (algebraMap ℚ ℂ)) =
          B_C * (Polynomial.derivative A_C * B_C + A_C * (2 * Polynomial.derivative B_C)) := by
        rw [hPQ_AB, Polynomial.derivative_mul, Polynomial.derivative_pow]
        simp only [Nat.cast_ofNat, map_ofNat]; ring
      have hr12 : r1 ≠ r2 := fun h => hα_ne_inv (mul_left_cancel₀ (zpow_ne_zero _ (by exact_mod_cast ne_of_gt (by linarith : (0 : ℝ) < u))) h)
      have hr34 : r3 ≠ r4 := fun h => hα_ne_inv (mul_left_cancel₀ (zpow_ne_zero _ (by exact_mod_cast ne_of_gt (by linarith : (0 : ℝ) < u))) h)
      have hr13 : r1 ≠ r3 := by simpa [r1, r3] using hα_root_ne 1 1 (Or.inl rfl) (Or.inl rfl)
      have hr14 : r1 ≠ r4 := by simpa [r1, r4] using hα_root_ne 1 (-1) (Or.inl rfl) (Or.inr rfl)
      have hr23 : r2 ≠ r3 := by simpa [r2, r3] using hα_root_ne (-1) 1 (Or.inr rfl) (Or.inl rfl)
      have hr24 : r2 ≠ r4 := by simpa [r2, r4] using hα_root_ne (-1) (-1) (Or.inr rfl) (Or.inr rfl)
      have hcop : IsCoprime (A_C * B_C) (Polynomial.derivative A_C * B_C + A_C * (2 * Polynomial.derivative B_C)) := by
        have hne_eval : ∀ r : ℂ, r ∈ ({r1, r2, r3, r4} : Finset ℂ) →
            Polynomial.eval r (Polynomial.derivative A_C * B_C + A_C * (2 * Polynomial.derivative B_C)) ≠ 0 := by
          intro r hr
          have hdA : Polynomial.derivative A_C = (Polynomial.X - Polynomial.C r2) + (Polynomial.X - Polynomial.C r1) := by
            dsimp only [A_C]; rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, Polynomial.derivative_X_sub_C]; ring
          have hdB : Polynomial.derivative B_C = (Polynomial.X - Polynomial.C r4) + (Polynomial.X - Polynomial.C r3) := by
            dsimp only [B_C]; rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, Polynomial.derivative_X_sub_C]; ring
          rw [hdA, hdB]; dsimp only [A_C, B_C]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
              Polynomial.eval_C, Polynomial.eval_ofNat]
            have hval : (r1 - r2 + (r1 - r1)) * ((r1 - r3) * (r1 - r4)) +
                (r1 - r1) * (r1 - r2) * (2 * (r1 - r4 + (r1 - r3))) =
                (r1 - r2) * (r1 - r3) * (r1 - r4) := by ring
            rw [hval]
            exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hr12) (sub_ne_zero.mpr hr13)) (sub_ne_zero.mpr hr14)
          · simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
              Polynomial.eval_C, Polynomial.eval_ofNat]
            have hval : (r2 - r2 + (r2 - r1)) * ((r2 - r3) * (r2 - r4)) +
                (r2 - r1) * (r2 - r2) * (2 * (r2 - r4 + (r2 - r3))) =
                (r2 - r1) * (r2 - r3) * (r2 - r4) := by ring
            rw [hval]
            exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hr12.symm) (sub_ne_zero.mpr hr23)) (sub_ne_zero.mpr hr24)
          · simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
              Polynomial.eval_C, Polynomial.eval_ofNat]
            have hval : (r3 - r2 + (r3 - r1)) * ((r3 - r3) * (r3 - r4)) +
                (r3 - r1) * (r3 - r2) * (2 * (r3 - r4 + (r3 - r3))) =
                2 * (r3 - r1) * (r3 - r2) * (r3 - r4) := by ring
            rw [hval]
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hr13.symm))
              (sub_ne_zero.mpr hr23.symm)) (sub_ne_zero.mpr hr34)
          · simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
              Polynomial.eval_C, Polynomial.eval_ofNat]
            have hval : (r4 - r2 + (r4 - r1)) * ((r4 - r3) * (r4 - r4)) +
                (r4 - r1) * (r4 - r2) * (2 * (r4 - r4 + (r4 - r3))) =
                2 * (r4 - r1) * (r4 - r2) * (r4 - r3) := by ring
            rw [hval]
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hr14.symm))
              (sub_ne_zero.mpr hr24.symm)) (sub_ne_zero.mpr hr34.symm)
        dsimp only [A_C, B_C]
        apply IsCoprime.mul_left
        · apply IsCoprime.mul_left
          · exact isCoprime_X_sub_C_left_of_eval_ne_zero (hne_eval r1 (by simp))
          · exact isCoprime_X_sub_C_left_of_eval_ne_zero (hne_eval r2 (by simp))
        · apply IsCoprime.mul_left
          · exact isCoprime_X_sub_C_left_of_eval_ne_zero (hne_eval r3 (by simp))
          · exact isCoprime_X_sub_C_left_of_eval_ne_zero (hne_eval r4 (by simp))
      have hgcd_eq : Associated (EuclideanDomain.gcd (PQ.map (algebraMap ℚ ℂ))
          ((Polynomial.derivative PQ).map (algebraMap ℚ ℂ))) B_C := by
        rw [← Polynomial.derivative_map, hdPQ_AB, hPQ_AB]
        rw [show A_C * B_C ^ 2 = B_C * (A_C * B_C) by ring]
        apply associated_of_dvd_dvd
        · obtain ⟨x, y, hxy⟩ := hcop
          have hmul : B_C = x * (B_C * (A_C * B_C)) +
              y * (B_C * (Polynomial.derivative A_C * B_C + A_C * (2 * Polynomial.derivative B_C))) := by
            calc B_C = B_C * 1 := (mul_one B_C).symm
              _ = B_C * (x * (A_C * B_C) +
                    y * (Polynomial.derivative A_C * B_C + A_C * (2 * Polynomial.derivative B_C))) := by rw [hxy]
              _ = _ := by ring
          conv_rhs => rw [hmul]
          exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _)
            (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _)
        · exact EuclideanDomain.dvd_gcd (dvd_mul_right _ _) (dvd_mul_right _ _)
      exact hassoc_monic (hGm.map _) ((Polynomial.monic_X_sub_C r3).mul (Polynomial.monic_X_sub_C r4))
        (hassoc1.trans (hassoc2.trans hgcd_eq))
    exact hcontra G hGm hGdvd hGmap

private lemma triple_strict_order {a b c x y z : ℝ} (hab : a < b) (hbc : b < c)
    (hx : x = c ∨ x = b ∨ x = a) (hy : y = c ∨ y = b ∨ y = a) (hz : z = c ∨ z = b ∨ z = a)
    (hxy : x < y) (hyz : y < z) : x = a ∧ y = b ∧ z = c := by
  have hy_ne_a : y ≠ a := by rintro rfl; rcases hx with rfl | rfl | rfl <;> linarith
  have hy_ne_c : y ≠ c := by rintro rfl; rcases hz with rfl | rfl | rfl <;> linarith
  have hyb : y = b := by rcases hy with h | h | h; exact absurd h hy_ne_c; exact h; exact absurd h hy_ne_a
  have hxa : x = a := by subst hyb; rcases hx with rfl | rfl | rfl <;> first | rfl | linarith
  have hzc : z = c := by subst hyb; rcases hz with rfl | rfl | rfl <;> first | rfl | linarith
  exact ⟨hxa, hyb, hzc⟩

private lemma sl6_case2_galois_norm {PQ : ℚ[X]} (hPQ_monic : PQ.Monic)
    {u : ℝ} (hu : 1 < u) {α : ℂ} (hα : ‖α‖ = 1) {p q : ℤ} (hp : 0 < p) (hpq : p < q)
    (hroots : (PQ.map (algebraMap ℚ ℂ)).roots =
      {((u : ℂ) ^ (p + q)) * α, ((u : ℂ) ^ (p + q)) * α⁻¹,
       ((u : ℂ) ^ (-p)) * α, ((u : ℂ) ^ (-p)) * α⁻¹,
       ((u : ℂ) ^ (-q)) * α, ((u : ℂ) ^ (-q)) * α⁻¹})
    {K : IntermediateField ℚ ℂ}
    {z₁ z₂ z₃ wK : K} {g d₁ d₂ : ℕ} {d₁Z d₂Z : ℤ}
    (hz₁_val : (z₁ : ℂ) = ((u : ℂ) ^ (p + q)) * α)
    (hz₂_val : (z₂ : ℂ) = ((u : ℂ) ^ (-p)) * α)
    (hz₃_val : (z₃ : ℂ) = ((u : ℂ) ^ (-q)) * α)
    (hwK_val : (wK : ℂ) = (u : ℂ) ^ (g : ℤ))
    (hd₁_eq : (d₁ : ℤ) = d₁Z) (hd₂_eq : (d₂ : ℤ) = d₂Z)
    (hd₁Z : q - p = (g : ℤ) * d₁Z) (hd₂Z : p + 2 * q = (g : ℤ) * d₂Z)
    (hd₁_posN : 0 < d₁) (hd₂_gtN : d₁ < d₂)
    (hwK_pow1 : z₂ / z₃ = wK ^ d₁) (hwK_pow2 : z₁ / z₃ = wK ^ d₂)
    (hz1R : z₁ ∈ PQ.rootSet K) (hz2R : z₂ ∈ PQ.rootSet K) (hz3R : z₃ ∈ PQ.rootSet K)
    (σ : K ≃ₐ[ℚ] K) :
    ‖(σ z₁ : ℂ)‖ = u ^ (p + q) := by
  have hu0 : (0 : ℝ) < u := by linarith
  have huC0 : (u : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hu0
  have hα0 : α ≠ 0 := by intro h; rw [h, norm_zero] at hα; norm_num at hα
  set ζ₁ : ℂ := ((u : ℂ) ^ (p + q)) * α
  set ζ₂ : ℂ := ((u : ℂ) ^ (-p)) * α
  set ζ₃ : ℂ := ((u : ℂ) ^ (-q)) * α
  set ζ₁' : ℂ := ((u : ℂ) ^ (p + q)) * α⁻¹
  set ζ₂' : ℂ := ((u : ℂ) ^ (-p)) * α⁻¹
  set ζ₃' : ℂ := ((u : ℂ) ^ (-q)) * α⁻¹
  have hmem_root : ∀ x : K, x ∈ PQ.rootSet K →
      (σ x : ℂ) = ζ₁ ∨ (σ x : ℂ) = ζ₁' ∨ (σ x : ℂ) = ζ₂ ∨
      (σ x : ℂ) = ζ₂' ∨ (σ x : ℂ) = ζ₃ ∨ (σ x : ℂ) = ζ₃' := by
    intro x hx
    have hσx : σ x ∈ PQ.rootSet K := by
      rw [Polynomial.mem_rootSet_of_ne hPQ_monic.ne_zero] at hx ⊢
      change Polynomial.aeval (σ.toAlgHom x) PQ = 0
      rw [Polynomial.aeval_algHom_apply, hx, map_zero]
    have hmemC : (σ x : ℂ) ∈ (PQ.map (algebraMap ℚ ℂ)).roots := by
      rw [Polynomial.mem_roots (hPQ_monic.map _).ne_zero]
      rw [Polynomial.mem_rootSet_of_ne hPQ_monic.ne_zero] at hσx
      have h1 := congrArg (algebraMap K ℂ) hσx
      rw [map_zero, ← Polynomial.aeval_algebraMap_apply, ← Polynomial.eval_map_algebraMap] at h1
      exact Polynomial.IsRoot.def.mpr h1
    rw [hroots] at hmemC
    simpa [Multiset.mem_cons, Multiset.mem_singleton, or_assoc] using hmemC
  have hroot_norm : ∀ x : K, x ∈ PQ.rootSet K →
      ‖(σ x : ℂ)‖ = u ^ (p + q) ∨ ‖(σ x : ℂ)‖ = u ^ (-p) ∨ ‖(σ x : ℂ)‖ = u ^ (-q) := by
    intro x hx
    rcases hmem_root x hx with h | h | h | h | h | h <;> rw [h]
    · exact Or.inl (norm_u_zpow_mul_alpha hu hα (p + q)).1
    · exact Or.inl (norm_u_zpow_mul_alpha hu hα (p + q)).2
    · exact Or.inr (Or.inl (norm_u_zpow_mul_alpha hu hα (-p)).1)
    · exact Or.inr (Or.inl (norm_u_zpow_mul_alpha hu hα (-p)).2)
    · exact Or.inr (Or.inr (norm_u_zpow_mul_alpha hu hα (-q)).1)
    · exact Or.inr (Or.inr (norm_u_zpow_mul_alpha hu hα (-q)).2)
  have hm1 := hmem_root z₁ hz1R
  have hm2 := hmem_root z₂ hz2R
  have hm3 := hmem_root z₃ hz3R
  have hn1 := hroot_norm z₁ hz1R
  have hn2 := hroot_norm z₂ hz2R
  have hn3 := hroot_norm z₃ hz3R
  have hz₃_ne0 : z₃ ≠ 0 := by
    intro h
    have h0 : ζ₃ = 0 := by rw [← hz₃_val, h]; rfl
    exact mul_ne_zero (zpow_ne_zero _ huC0) hα0 h0
  have hσz3_ne0 : (σ z₃ : ℂ) ≠ 0 := by
    intro h; exact hz₃_ne0 (σ.injective (Subtype.ext (by simpa using h)))
  have hn3_pos : 0 < ‖(σ z₃ : ℂ)‖ := norm_pos_iff.mpr hσz3_ne0
  set t : ℝ := ‖(σ wK : ℂ)‖
  have hσw_ne0 : (σ wK : ℂ) ≠ 0 := by
    intro h
    have hw0 : wK = 0 := σ.injective (Subtype.ext (by simpa using h))
    have : (u : ℂ) ^ (g : ℤ) = 0 := by rw [← hwK_val, hw0]; rfl
    exact zpow_ne_zero _ huC0 this
  have ht_pos : 0 < t := norm_pos_iff.mpr hσw_ne0
  have hrel1 : ‖(σ z₂ : ℂ)‖ = t ^ d₁ * ‖(σ z₃ : ℂ)‖ := by
    have h := congrArg (fun x : K => ‖(σ x : ℂ)‖) hwK_pow1
    simp only [map_div₀, map_pow, IntermediateField.coe_div, SubmonoidClass.coe_pow,
      norm_div, norm_pow] at h
    exact (div_eq_iff (ne_of_gt hn3_pos)).mp h
  have hrel2 : ‖(σ z₁ : ℂ)‖ = t ^ d₂ * ‖(σ z₃ : ℂ)‖ := by
    have h := congrArg (fun x : K => ‖(σ x : ℂ)‖) hwK_pow2
    simp only [map_div₀, map_pow, IntermediateField.coe_div, SubmonoidClass.coe_pow,
      norm_div, norm_pow] at h
    exact (div_eq_iff (ne_of_gt hn3_pos)).mp h
  have hu_lt1 : u ^ (-q) < u ^ (-p) := zpow_lt_zpow_right₀ hu (by omega)
  have hu_lt2 : u ^ (-p) < u ^ (p + q) := zpow_lt_zpow_right₀ hu (by omega)
  rcases lt_trichotomy t 1 with htlt | hteq | htgt
  · -- Case `t < 1`
    have hpow_lt : t ^ d₂ < t ^ d₁ := pow_lt_pow_right_of_lt_one₀ ht_pos htlt hd₂_gtN
    have hpow1_lt : t ^ d₁ < 1 := pow_lt_one₀ (le_of_lt ht_pos) htlt (by omega)
    have h12 : ‖(σ z₁ : ℂ)‖ < ‖(σ z₂ : ℂ)‖ := by rw [hrel1, hrel2]; nlinarith
    have h23 : ‖(σ z₂ : ℂ)‖ < ‖(σ z₃ : ℂ)‖ := by rw [hrel1]; nlinarith
    obtain ⟨hval1, hval2, hval3⟩ := triple_strict_order hu_lt1 hu_lt2 hn1 hn2 hn3 h12 h23
    have ht_d2 : t ^ d₂ = (u ^ (-(g : ℤ))) ^ d₂ := by
      rw [hval1, hval3] at hrel2
      have h1 : t ^ d₂ = u ^ (-q) / u ^ (p + q) := by
        field_simp [ne_of_gt (zpow_pos hu0 (p + q))] at hrel2 ⊢; linarith
      rw [h1, ← zpow_sub₀ (ne_of_gt hu0), ← zpow_natCast, ← zpow_mul, hd₂_eq]
      congr 1; linarith [hd₂Z]
    have ht_eq : t = u ^ (-(g : ℤ)) :=
      (pow_left_inj₀ (le_of_lt ht_pos) (le_of_lt (zpow_pos hu0 _)) (by omega)).mp ht_d2
    rw [hval2, hval3, ht_eq, ← zpow_natCast, ← zpow_mul, hd₁_eq, ← zpow_add₀ (ne_of_gt hu0)] at hrel1
    have hexp := zpow_right_injective₀ hu0 (ne_of_gt hu) hrel1
    linarith [hd₁Z]
  · -- Case `t = 1`
    have h12 : ‖(σ z₁ : ℂ)‖ = ‖(σ z₂ : ℂ)‖ := by rw [hrel1, hrel2, hteq, one_pow, one_pow]
    have h23 : ‖(σ z₂ : ℂ)‖ = ‖(σ z₃ : ℂ)‖ := by rw [hrel1, hteq, one_pow, one_mul]
    have hne12 : (σ z₁ : ℂ) ≠ (σ z₂ : ℂ) := fun h => by
      have : z₁ = z₂ := σ.injective (Subtype.ext h)
      have hn := congrArg (fun x : K => ‖(x : ℂ)‖) this
      rw [hz₁_val, hz₂_val, (norm_u_zpow_mul_alpha hu hα (p + q)).1,
          (norm_u_zpow_mul_alpha hu hα (-p)).1] at hn
      linarith
    have hne13 : (σ z₁ : ℂ) ≠ (σ z₃ : ℂ) := fun h => by
      have : z₁ = z₃ := σ.injective (Subtype.ext h)
      have hn := congrArg (fun x : K => ‖(x : ℂ)‖) this
      rw [hz₁_val, hz₃_val, (norm_u_zpow_mul_alpha hu hα (p + q)).1,
          (norm_u_zpow_mul_alpha hu hα (-q)).1] at hn
      linarith
    have hne23 : (σ z₂ : ℂ) ≠ (σ z₃ : ℂ) := fun h => by
      have : z₂ = z₃ := σ.injective (Subtype.ext h)
      have hn := congrArg (fun x : K => ‖(x : ℂ)‖) this
      rw [hz₂_val, hz₃_val, (norm_u_zpow_mul_alpha hu hα (-p)).1,
          (norm_u_zpow_mul_alpha hu hα (-q)).1] at hn
      linarith
    have hpair : ∀ (x : ℂ), (x = ζ₁ ∨ x = ζ₁' ∨ x = ζ₂ ∨ x = ζ₂' ∨ x = ζ₃ ∨ x = ζ₃') →
        (‖x‖ = u ^ (p + q) → x = ζ₁ ∨ x = ζ₁') ∧
        (‖x‖ = u ^ (-p) → x = ζ₂ ∨ x = ζ₂') ∧
        (‖x‖ = u ^ (-q) → x = ζ₃ ∨ x = ζ₃') := by
      intro x hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨fun _ => Or.inl rfl, fun h => by rw [(norm_u_zpow_mul_alpha hu hα _).1] at h; linarith,
          fun h => by rw [(norm_u_zpow_mul_alpha hu hα _).1] at h; linarith⟩
      · exact ⟨fun _ => Or.inr rfl, fun h => by rw [(norm_u_zpow_mul_alpha hu hα _).2] at h; linarith,
          fun h => by rw [(norm_u_zpow_mul_alpha hu hα _).2] at h; linarith⟩
      · exact ⟨fun h => by rw [(norm_u_zpow_mul_alpha hu hα _).1] at h; linarith, fun _ => Or.inl rfl,
          fun h => by rw [(norm_u_zpow_mul_alpha hu hα _).1] at h; linarith⟩
      · exact ⟨fun h => by rw [(norm_u_zpow_mul_alpha hu hα _).2] at h; linarith, fun _ => Or.inr rfl,
          fun h => by rw [(norm_u_zpow_mul_alpha hu hα _).2] at h; linarith⟩
      · exact ⟨fun h => by rw [(norm_u_zpow_mul_alpha hu hα _).1] at h; linarith,
          fun h => by rw [(norm_u_zpow_mul_alpha hu hα _).1] at h; linarith, fun _ => Or.inl rfl⟩
      · exact ⟨fun h => by rw [(norm_u_zpow_mul_alpha hu hα _).2] at h; linarith,
          fun h => by rw [(norm_u_zpow_mul_alpha hu hα _).2] at h; linarith, fun _ => Or.inr rfl⟩
    have hpigeon : ∀ {a b : ℂ}, ((σ z₁ : ℂ) = a ∨ (σ z₁ : ℂ) = b) →
        ((σ z₂ : ℂ) = a ∨ (σ z₂ : ℂ) = b) → ((σ z₃ : ℂ) = a ∨ (σ z₃ : ℂ) = b) → False := by
      intro a b p1 p2 p3
      rcases p1 with h | h <;> rcases p2 with h' | h' <;> rcases p3 with h'' | h'' <;>
        first | exact hne12 (h.trans h'.symm) | exact hne13 (h.trans h''.symm) | exact hne23 (h'.trans h''.symm)
    rcases hn1 with h1 | h1 | h1
    · exact absurd (hpigeon ((hpair _ hm1).1 h1) ((hpair _ hm2).1 (h12.symm.trans h1))
        ((hpair _ hm3).1 (h23.symm.trans (h12.symm.trans h1)))) id
    · exact absurd (hpigeon ((hpair _ hm1).2.1 h1) ((hpair _ hm2).2.1 (h12.symm.trans h1))
        ((hpair _ hm3).2.1 (h23.symm.trans (h12.symm.trans h1)))) id
    · exact absurd (hpigeon ((hpair _ hm1).2.2 h1) ((hpair _ hm2).2.2 (h12.symm.trans h1))
        ((hpair _ hm3).2.2 (h23.symm.trans (h12.symm.trans h1)))) id
  · -- Case `t > 1`
    have hpow_gt : t ^ d₁ < t ^ d₂ := pow_lt_pow_right₀ htgt hd₂_gtN
    have hpow1_gt : 1 < t ^ d₁ := one_lt_pow₀ htgt (by omega)
    have h32 : ‖(σ z₃ : ℂ)‖ < ‖(σ z₂ : ℂ)‖ := by rw [hrel1]; nlinarith
    have h21 : ‖(σ z₂ : ℂ)‖ < ‖(σ z₁ : ℂ)‖ := by rw [hrel1, hrel2]; nlinarith
    exact (triple_strict_order hu_lt1 hu_lt2 hn3 hn2 hn1 h32 h21).2.2

/-- Case 2 (`a₁ = p + q`, `a₂ = -p`, `a₃ = -q` with `0 < p < q`): ruled out by Galois norm rigidity
on the splitting field `K = ℚ(roots)` inside `ℂ` and Gauss's lemma on `minpoly ℚ (u^{p+q} α)`. -/
private lemma sl6_case2 {P : ℤ[X]} (hP : P.Monic) (hP0 : |P.coeff 0| = 1)
    {u : ℝ} (hu : 1 < u) {α : ℂ} (hα : ‖α‖ = 1) {p q : ℤ} (hp : 0 < p) (hpq : p < q)
    (hmap : P.map (Int.castRingHom ℂ) = beltramiChainPoly u α (p + q) (-p) (-q)) : False := by
  set PQ : ℚ[X] := P.map (algebraMap ℤ ℚ)
  have hPQ_monic : PQ.Monic := hP.map _
  have hPQ_map : PQ.map (algebraMap ℚ ℂ) = beltramiChainPoly u α (p + q) (-p) (-q) := by
    dsimp only [PQ]; rw [Polynomial.map_map]; exact hmap
  have hu0 : (0 : ℝ) < u := by linarith
  have huC0 : (u : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hu0
  have hα0 : α ≠ 0 := by intro h; rw [h, norm_zero] at hα; norm_num at hα
  set ζ₁ : ℂ := ((u : ℂ) ^ (p + q)) * α
  set ζ₂ : ℂ := ((u : ℂ) ^ (-p)) * α
  set ζ₃ : ℂ := ((u : ℂ) ^ (-q)) * α
  set ζ₁' : ℂ := ((u : ℂ) ^ (p + q)) * α⁻¹
  set ζ₂' : ℂ := ((u : ℂ) ^ (-p)) * α⁻¹
  set ζ₃' : ℂ := ((u : ℂ) ^ (-q)) * α⁻¹
  have hroots : (PQ.map (algebraMap ℚ ℂ)).roots = {ζ₁, ζ₁', ζ₂, ζ₂', ζ₃, ζ₃'} := by
    rw [hPQ_map]; exact beltramiChainPoly_roots u α (p + q) (-p) (-q)
  -- Build the splitting field `K := IntermediateField.adjoin ℚ (PQ.rootSet ℂ)` inside `ℂ`
  set K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (PQ.rootSet ℂ)
  have hK_split : PQ.IsSplittingField ℚ K :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have hK_norm : Normal ℚ K := Normal.of_isSplittingField PQ
  have hmem_rootSet : ∀ r ∈ ({ζ₁, ζ₁', ζ₂, ζ₂', ζ₃, ζ₃'} : Multiset ℂ), r ∈ PQ.rootSet ℂ := by
    intro r hr
    rw [Polynomial.mem_rootSet_of_ne hPQ_monic.ne_zero, ← Polynomial.eval_map_algebraMap]
    exact Polynomial.IsRoot.def.mp ((Polynomial.mem_roots (hPQ_monic.map _).ne_zero).mp
      (hroots ▸ hr))
  have hζ₁K : ζ₁ ∈ K := IntermediateField.subset_adjoin ℚ _ (hmem_rootSet ζ₁ (by simp))
  have hζ₂K : ζ₂ ∈ K := IntermediateField.subset_adjoin ℚ _ (hmem_rootSet ζ₂ (by simp))
  have hζ₃K : ζ₃ ∈ K := IntermediateField.subset_adjoin ℚ _ (hmem_rootSet ζ₃ (by simp))
  set z₁ : K := ⟨ζ₁, hζ₁K⟩
  set z₂ : K := ⟨ζ₂, hζ₂K⟩
  set z₃ : K := ⟨ζ₃, hζ₃K⟩
  -- Express `w = u ^ g ∈ K` where `g = Int.gcd (q - p) (p + 2 * q) ≥ 1`
  set g : ℕ := Int.gcd (q - p) (p + 2 * q)
  have hg_pos : 0 < g := by
    dsimp only [g]
    exact Int.gcd_pos_of_ne_zero_left _ (by omega)
  have hdvd1 : (g : ℤ) ∣ (q - p) := Int.gcd_dvd_left _ _
  have hdvd2 : (g : ℤ) ∣ (p + 2 * q) := Int.gcd_dvd_right _ _
  obtain ⟨d₁Z, hd₁Z⟩ := hdvd1
  obtain ⟨d₂Z, hd₂Z⟩ := hdvd2
  have hd₁_pos : 0 < d₁Z := by nlinarith
  have hd₂_gt : d₁Z < d₂Z := by nlinarith
  set d₁ : ℕ := d₁Z.toNat
  set d₂ : ℕ := d₂Z.toNat
  have hd₁_eq : (d₁ : ℤ) = d₁Z := Int.toNat_of_nonneg (by omega)
  have hd₂_eq : (d₂ : ℤ) = d₂Z := Int.toNat_of_nonneg (by omega)
  have hd₁_posN : 0 < d₁ := by omega
  have hd₂_gtN : d₁ < d₂ := by omega
  have hrat1 : ((z₂ / z₃ : K) : ℂ) = (u : ℂ) ^ (q - p) := by
    change ζ₂ / ζ₃ = (u : ℂ) ^ (q - p)
    dsimp only [ζ₂, ζ₃]
    rw [mul_div_mul_right _ _ hα0, ← zpow_sub₀ huC0]
    congr 1; ring
  have hrat2 : ((z₁ / z₃ : K) : ℂ) = (u : ℂ) ^ (p + 2 * q) := by
    change ζ₁ / ζ₃ = (u : ℂ) ^ (p + 2 * q)
    dsimp only [ζ₁, ζ₃]
    rw [mul_div_mul_right _ _ hα0, ← zpow_sub₀ huC0]
    congr 1; ring
  have hbez : (g : ℤ) = (q - p) * Int.gcdA (q - p) (p + 2 * q) +
      (p + 2 * q) * Int.gcdB (q - p) (p + 2 * q) := Int.gcd_eq_gcd_ab (q - p) (p + 2 * q)
  set wK : K := (z₂ / z₃) ^ Int.gcdA (q - p) (p + 2 * q) *
    (z₁ / z₃) ^ Int.gcdB (q - p) (p + 2 * q)
  have hwK_val : (wK : ℂ) = (u : ℂ) ^ (g : ℤ) := by
    let incl : K →+* ℂ := K.val.toRingHom
    have hmul : incl wK = incl (z₂ / z₃) ^ Int.gcdA (q - p) (p + 2 * q) *
        incl (z₁ / z₃) ^ Int.gcdB (q - p) (p + 2 * q) := by
      simp only [wK, map_mul, map_zpow₀]
    change incl wK = _
    rw [hmul]
    change ((z₂ / z₃ : K) : ℂ) ^ _ * ((z₁ / z₃ : K) : ℂ) ^ _ = _
    rw [hrat1, hrat2, ← zpow_mul, ← zpow_mul, ← zpow_add₀ huC0, ← hbez]
  have hwK_pow1 : z₂ / z₃ = wK ^ d₁ := by
    apply Subtype.ext
    rw [hrat1, SubmonoidClass.coe_pow, hwK_val, ← zpow_natCast, ← zpow_mul, hd₁_eq, ← hd₁Z]
  have hwK_pow2 : z₁ / z₃ = wK ^ d₂ := by
    apply Subtype.ext
    rw [hrat2, SubmonoidClass.coe_pow, hwK_val, ← zpow_natCast, ← zpow_mul, hd₂_eq, ← hd₂Z]
  have hz_in_rootSet : ∀ (z : K), (z : ℂ) ∈ PQ.rootSet ℂ → z ∈ PQ.rootSet K := by
    intro z hz
    rw [Polynomial.mem_rootSet_of_ne hPQ_monic.ne_zero] at hz ⊢
    apply (RingHom.injective (algebraMap K ℂ))
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply]; exact hz
  have hz1R : z₁ ∈ PQ.rootSet K := hz_in_rootSet z₁ (hmem_rootSet ζ₁ (by simp))
  have hz2R : z₂ ∈ PQ.rootSet K := hz_in_rootSet z₂ (hmem_rootSet ζ₂ (by simp))
  have hz3R : z₃ ∈ PQ.rootSet K := hz_in_rootSet z₃ (hmem_rootSet ζ₃ (by simp))
  have hgalois_norm : ∀ σ : K ≃ₐ[ℚ] K, ‖(σ z₁ : ℂ)‖ = u ^ (p + q) := fun σ =>
    sl6_case2_galois_norm hPQ_monic hu hα hp hpq hroots rfl rfl rfl hwK_val
      hd₁_eq hd₂_eq hd₁Z hd₂Z hd₁_posN hd₂_gtN hwK_pow1 hwK_pow2 hz1R hz2R hz3R σ
  -- Now apply Gauss's lemma to `Q := minpoly ℚ z₁`!
  set Q : ℚ[X] := minpoly ℚ z₁
  have hz₁_int : IsIntegral ℚ z₁ := by
    refine ⟨PQ, hPQ_monic, ?_⟩
    exact (Polynomial.mem_rootSet_of_ne hPQ_monic.ne_zero).mp hz1R
  have hQ_monic : Q.Monic := minpoly.monic hz₁_int
  have hQ_dvd : Q ∣ PQ := minpoly.dvd ℚ z₁ ((Polynomial.mem_rootSet_of_ne hPQ_monic.ne_zero).mp hz1R)
  have hQ0 : |Q.coeff 0| = 1 := monic_dvd_int_coeff_zero_abs_eq_one hP hP0 hQ_monic hQ_dvd
  have hQ0C : ‖(Q.map (algebraMap ℚ ℂ)).coeff 0‖ = 1 := by
    rw [Polynomial.coeff_map]
    change ‖((Q.coeff 0 : ℚ) : ℂ)‖ = 1
    rw [Complex.norm_ratCast]; exact_mod_cast hQ0
  rw [norm_coeff_zero_eq_prod_roots (hQ_monic.map _)] at hQ0C
  -- Every complex root `r` of `Q.map ℂ` lies in `K` and equals `σ z₁` for some `σ : K ≃ₐ[ℚ] K`, so `‖r‖ = u^{p+q} > 1`!
  have hall_gt1 : ∀ r ∈ (Q.map (algebraMap ℚ ℂ)).roots, 1 < ‖r‖ := by
    intro r hr
    have hr_PQ : r ∈ (PQ.map (algebraMap ℚ ℂ)).roots :=
      Multiset.mem_of_le (Polynomial.roots.le_of_dvd (hPQ_monic.map _).ne_zero
        (Polynomial.map_dvd (algebraMap ℚ ℂ) hQ_dvd)) hr
    have hrK : r ∈ K := IntermediateField.subset_adjoin ℚ _
      ((Polynomial.mem_rootSet_of_ne hPQ_monic.ne_zero).mpr (by
        rw [← Polynomial.eval_map_algebraMap]
        exact Polynomial.IsRoot.def.mp ((Polynomial.mem_roots (hPQ_monic.map _).ne_zero).mp hr_PQ)))
    set y : K := ⟨r, hrK⟩
    have hy_root : Polynomial.aeval y (minpoly ℚ z₁) = 0 := by
      apply (RingHom.injective (algebraMap K ℂ))
      rw [map_zero, ← Polynomial.aeval_algebraMap_apply, ← Polynomial.eval_map_algebraMap]
      exact Polynomial.IsRoot.def.mp ((Polynomial.mem_roots (hQ_monic.map _).ne_zero).mp hr)
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (K := ℚ) (L := K) hz₁_int.isAlgebraic hy_root
    have hnr : ‖r‖ = ‖(σ z₁ : ℂ)‖ := by rw [hσ]
    rw [hnr, hgalois_norm σ]
    exact one_lt_zpow₀ hu (by omega)
  have hroots_nonempty : (Q.map (algebraMap ℚ ℂ)).roots ≠ 0 := by
    intro h0
    have hdeg := (IsAlgClosed.splits (Q.map (algebraMap ℚ ℂ))).natDegree_eq_card_roots
    rw [h0, Multiset.card_zero, Polynomial.natDegree_map_eq_of_injective (RingHom.injective _)] at hdeg
    have hpos : 0 < Q.natDegree := minpoly.natDegree_pos hz₁_int
    omega
  have hprod_gt1 : 1 < ((Q.map (algebraMap ℚ ℂ)).roots.map fun r : ℂ => ‖r‖).prod := by
    have haux : ∀ (s : Multiset ℂ), s ≠ 0 → (∀ r ∈ s, 1 < ‖r‖) → 1 < (s.map fun r => ‖r‖).prod := by
      intro s
      induction s using Multiset.induction with
      | empty => intro h; exact absurd rfl h
      | cons a s ih =>
        intro _ hall
        rw [Multiset.map_cons, Multiset.prod_cons]
        have ha1 : 1 < ‖a‖ := hall a (Multiset.mem_cons_self a s)
        by_cases hs : s = 0
        · subst hs; simpa using ha1
        · have hs1 : 1 < (s.map fun r => ‖r‖).prod :=
            ih hs fun r hr => hall r (Multiset.mem_cons_of_mem hr)
          nlinarith
    exact haux _ hroots_nonempty hall_gt1
  linarith

private lemma sl6_galois_obstruction_proof (A₁ : Matrix (Fin 6) (Fin 6) ℤ) (hdet : Matrix.det A₁ = 1)
    (u : ℝ) (α : ℂ) (a₁ a₂ a₃ : ℤ)
    (hu : 1 < u) (hα : ‖α‖ = 1) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    (hsum : a₁ + a₂ + a₃ = 0) :
    (A₁.map (Int.castRingHom ℂ)).charpoly ≠ beltramiChainPoly u α a₁ a₂ a₃ := by
  intro heq
  set P : ℤ[X] := A₁.charpoly
  have hP : P.Monic := Matrix.charpoly_monic A₁
  have hPdeg : P.natDegree = 6 := by
    rw [Matrix.charpoly_natDegree_eq_dim A₁, Fintype.card_fin]
  have hP0_eq : P.coeff 0 = 1 := by
    have h0 : P.coeff 0 = (-1 : ℤ) ^ 6 * Matrix.det A₁ := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpoly]
      simp [Matrix.det_neg, Fintype.card_fin]
    rw [h0, hdet]; norm_num
  have hP0 : |P.coeff 0| = 1 := by rw [hP0_eq]; norm_num
  have hPmap : P.map (Int.castRingHom ℂ) = beltramiChainPoly u α a₁ a₂ a₃ := by
    rw [← Matrix.charpoly_map A₁ (Int.castRingHom ℂ)]; exact heq
  -- Helper: reciprocal polynomial `P.reverse` flips signs `(a₁, a₂, a₃) ↦ (-a₁, -a₂, -a₃)`
  have hrev : ∀ (b₁ b₂ b₃ : ℤ),
      P.map (Int.castRingHom ℂ) = beltramiChainPoly u α b₁ b₂ b₃ →
      b₁ + b₂ + b₃ = 0 →
      P.reverse.Monic ∧ |P.reverse.coeff 0| = 1 ∧
      P.reverse.map (Int.castRingHom ℂ) = beltramiChainPoly u α (-b₁) (-b₂) (-b₃) := by
    intro b₁ b₂ b₃ hbm hbsum
    have hntd : P.natTrailingDegree = 0 :=
      Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by rw [hP0_eq]; norm_num))
    have hrevM : P.reverse.Monic := by
      rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff, hntd, hP0_eq]
    have hrev0 : |P.reverse.coeff 0| = 1 := by
      rw [Polynomial.coeff_zero_reverse, hP.leadingCoeff]; norm_num
    refine ⟨hrevM, hrev0, ?_⟩
    have hmap_rev : P.reverse.map (Int.castRingHom ℂ) = (P.map (Int.castRingHom ℂ)).reverse := by
      apply Polynomial.ext; intro n
      rw [Polynomial.coeff_map, Polynomial.coeff_reverse, Polynomial.coeff_reverse,
          Polynomial.coeff_map,
          Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    rw [hmap_rev, hbm]
    -- Reverse of `∏_{i=1}^6 (X - r_i)` when `∏ r_i = 1` equals `∏ (X - r_i⁻¹)`!
    have hα0 : α ≠ 0 := by intro h; rw [h, norm_zero] at hα; norm_num at hα
    have huC0 : (u : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (by linarith : (0 : ℝ) < u)
    have hprod1 : (((u : ℂ) ^ b₁) * α) * (((u : ℂ) ^ b₁) * α⁻¹) *
        (((u : ℂ) ^ b₂) * α) * (((u : ℂ) ^ b₂) * α⁻¹) *
        (((u : ℂ) ^ b₃) * α) * (((u : ℂ) ^ b₃) * α⁻¹) = 1 := by
      have h1 : (((u : ℂ) ^ b₁) * α) * (((u : ℂ) ^ b₁) * α⁻¹) = (u : ℂ) ^ (2 * b₁) := by
        rw [show (2 * b₁ : ℤ) = b₁ + b₁ by ring, zpow_add₀ huC0]
        calc ((u : ℂ) ^ b₁ * α) * ((u : ℂ) ^ b₁ * α⁻¹)
            = ((u : ℂ) ^ b₁ * (u : ℂ) ^ b₁) * (α * α⁻¹) := by ring
          _ = (u : ℂ) ^ b₁ * (u : ℂ) ^ b₁ := by rw [mul_inv_cancel₀ hα0, mul_one]
      have h2 : (((u : ℂ) ^ b₂) * α) * (((u : ℂ) ^ b₂) * α⁻¹) = (u : ℂ) ^ (2 * b₂) := by
        rw [show (2 * b₂ : ℤ) = b₂ + b₂ by ring, zpow_add₀ huC0]
        calc ((u : ℂ) ^ b₂ * α) * ((u : ℂ) ^ b₂ * α⁻¹)
            = ((u : ℂ) ^ b₂ * (u : ℂ) ^ b₂) * (α * α⁻¹) := by ring
          _ = (u : ℂ) ^ b₂ * (u : ℂ) ^ b₂ := by rw [mul_inv_cancel₀ hα0, mul_one]
      have h3 : (((u : ℂ) ^ b₃) * α) * (((u : ℂ) ^ b₃) * α⁻¹) = (u : ℂ) ^ (2 * b₃) := by
        rw [show (2 * b₃ : ℤ) = b₃ + b₃ by ring, zpow_add₀ huC0]
        calc ((u : ℂ) ^ b₃ * α) * ((u : ℂ) ^ b₃ * α⁻¹)
            = ((u : ℂ) ^ b₃ * (u : ℂ) ^ b₃) * (α * α⁻¹) := by ring
          _ = (u : ℂ) ^ b₃ * (u : ℂ) ^ b₃ := by rw [mul_inv_cancel₀ hα0, mul_one]
      calc (((u : ℂ) ^ b₁) * α) * (((u : ℂ) ^ b₁) * α⁻¹) *
            (((u : ℂ) ^ b₂) * α) * (((u : ℂ) ^ b₂) * α⁻¹) *
            (((u : ℂ) ^ b₃) * α) * (((u : ℂ) ^ b₃) * α⁻¹)
          = ((((u : ℂ) ^ b₁) * α) * (((u : ℂ) ^ b₁) * α⁻¹)) *
            ((((u : ℂ) ^ b₂) * α) * (((u : ℂ) ^ b₂) * α⁻¹)) *
            ((((u : ℂ) ^ b₃) * α) * (((u : ℂ) ^ b₃) * α⁻¹)) := by ring
        _ = (u : ℂ) ^ (2 * b₁) * (u : ℂ) ^ (2 * b₂) * (u : ℂ) ^ (2 * b₃) := by rw [h1, h2, h3]
        _ = (u : ℂ) ^ (2 * b₁ + 2 * b₂ + 2 * b₃) := by rw [← zpow_add₀ huC0, ← zpow_add₀ huC0]
        _ = (u : ℂ) ^ (0 : ℤ) := by congr 1; omega
        _ = 1 := zpow_zero _
    have hrev_lin : ∀ r : ℂ, r ≠ 0 →
        (Polynomial.X - Polynomial.C r).reverse = Polynomial.C (-r) * (Polynomial.X - Polynomial.C r⁻¹) := by
      intro r hr
      apply Polynomial.ext; intro n
      rcases n with _ | _ | n
      · simp [Polynomial.coeff_reverse, mul_inv_cancel₀ hr]
      · simp [Polynomial.coeff_reverse]
      · simp [Polynomial.coeff_reverse, Polynomial.revAt,
          show ¬ (n + 1 + 1 ≤ 1) by omega, Polynomial.coeff_X_of_ne_one (by omega : n + 1 + 1 ≠ 1)]
    unfold beltramiChainPoly
    have hne_fac : ∀ (b : ℤ), ((u : ℂ) ^ b) * α ≠ 0 ∧ ((u : ℂ) ^ b) * α⁻¹ ≠ 0 := fun b =>
      ⟨mul_ne_zero (zpow_ne_zero b huC0) hα0, mul_ne_zero (zpow_ne_zero b huC0) (inv_ne_zero hα0)⟩
    have hrev_mul : ∀ (f g : ℂ[X]), (f * g).reverse = f.reverse * g.reverse := Polynomial.reverse_mul_of_domain
    rw [hrev_mul, hrev_mul, hrev_mul, hrev_mul, hrev_mul,
        hrev_lin _ (hne_fac b₁).1, hrev_lin _ (hne_fac b₁).2,
        hrev_lin _ (hne_fac b₂).1, hrev_lin _ (hne_fac b₂).2,
        hrev_lin _ (hne_fac b₃).1, hrev_lin _ (hne_fac b₃).2]
    have hinv : ∀ b : ℤ, (((u : ℂ) ^ b) * α)⁻¹ = ((u : ℂ) ^ (-b)) * α⁻¹ ∧
        (((u : ℂ) ^ b) * α⁻¹)⁻¹ = ((u : ℂ) ^ (-b)) * α := fun b => by
      constructor
      · rw [mul_inv, zpow_neg]
      · rw [mul_inv, inv_inv, zpow_neg]
    rw [(hinv b₁).1, (hinv b₁).2, (hinv b₂).1, (hinv b₂).2, (hinv b₃).1, (hinv b₃).2]
    have hC1 : Polynomial.C (-((u : ℂ) ^ b₁ * α)) * Polynomial.C (-((u : ℂ) ^ b₁ * α⁻¹)) *
        Polynomial.C (-((u : ℂ) ^ b₂ * α)) * Polynomial.C (-((u : ℂ) ^ b₂ * α⁻¹)) *
        Polynomial.C (-((u : ℂ) ^ b₃ * α)) * Polynomial.C (-((u : ℂ) ^ b₃ * α⁻¹)) = 1 := by
      simp only [← Polynomial.C_mul]
      have : -((u : ℂ) ^ b₁ * α) * -((u : ℂ) ^ b₁ * α⁻¹) * -((u : ℂ) ^ b₂ * α) *
          -((u : ℂ) ^ b₂ * α⁻¹) * -((u : ℂ) ^ b₃ * α) * -((u : ℂ) ^ b₃ * α⁻¹) = 1 := by
        calc _ = (((u : ℂ) ^ b₁) * α) * (((u : ℂ) ^ b₁) * α⁻¹) *
            (((u : ℂ) ^ b₂) * α) * (((u : ℂ) ^ b₂) * α⁻¹) *
            (((u : ℂ) ^ b₃) * α) * (((u : ℂ) ^ b₃) * α⁻¹) := by ring
          _ = 1 := hprod1
      rw [this, Polynomial.C_1]
    calc _ = (Polynomial.C (-((u : ℂ) ^ b₁ * α)) * Polynomial.C (-((u : ℂ) ^ b₁ * α⁻¹)) *
          Polynomial.C (-((u : ℂ) ^ b₂ * α)) * Polynomial.C (-((u : ℂ) ^ b₂ * α⁻¹)) *
          Polynomial.C (-((u : ℂ) ^ b₃ * α)) * Polynomial.C (-((u : ℂ) ^ b₃ * α⁻¹))) *
          ((Polynomial.X - Polynomial.C ((u : ℂ) ^ (-b₁) * α)) *
           (Polynomial.X - Polynomial.C ((u : ℂ) ^ (-b₁) * α⁻¹)) *
           (Polynomial.X - Polynomial.C ((u : ℂ) ^ (-b₂) * α)) *
           (Polynomial.X - Polynomial.C ((u : ℂ) ^ (-b₂) * α⁻¹)) *
           (Polynomial.X - Polynomial.C ((u : ℂ) ^ (-b₃) * α)) *
           (Polynomial.X - Polynomial.C ((u : ℂ) ^ (-b₃) * α⁻¹))) := by ring
      _ = _ := by rw [hC1, one_mul]
  -- Dispatch Case 1 (two equal) vs Case 2 (all distinct)
  by_cases h12 : a₁ = a₂
  · subst h12
    have h3 : a₃ = -2 * a₁ := by omega
    rw [h3, beltramiChainPoly_perm23, beltramiChainPoly_perm12] at hPmap
    exact sl6_case1 hP hP0 hu hα ha₁ hPmap
  · by_cases h13 : a₁ = a₃
    · subst h13
      have h2 : a₂ = -2 * a₁ := by omega
      rw [h2, beltramiChainPoly_perm12] at hPmap
      exact sl6_case1 hP hP0 hu hα ha₁ hPmap
    · by_cases h23 : a₂ = a₃
      · subst h23
        have h1 : a₁ = -2 * a₂ := by omega
        rw [h1] at hPmap
        exact sl6_case1 hP hP0 hu hα ha₂ hPmap
      · -- All 3 exponents are pairwise distinct; sort to `x₁ > x₂ > x₃` with `x₁ + x₂ + x₃ = 0`!
        have hsort : ∃ x₁ x₂ x₃ : ℤ, x₃ < x₂ ∧ x₂ < x₁ ∧ x₁ + x₂ + x₃ = 0 ∧
            x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 ∧
            P.map (Int.castRingHom ℂ) = beltramiChainPoly u α x₁ x₂ x₃ := by
          rcases lt_or_gt_of_ne h12 with h12' | h12' <;>
          rcases lt_or_gt_of_ne h13 with h13' | h13' <;>
          rcases lt_or_gt_of_ne h23 with h23' | h23'
          · exact ⟨a₃, a₂, a₁, h12', h23', by omega, ha₃, ha₂, ha₁, by
              rw [hPmap, beltramiChainPoly_perm12, beltramiChainPoly_perm23, beltramiChainPoly_perm12]⟩
          · exact ⟨a₂, a₃, a₁, h13', h23', by omega, ha₂, ha₃, ha₁, by
              rw [hPmap, beltramiChainPoly_perm12, beltramiChainPoly_perm23]⟩
          · omega
          · exact ⟨a₂, a₁, a₃, h13', h12', by omega, ha₂, ha₁, ha₃, by
              rw [hPmap, beltramiChainPoly_perm12]⟩
          · exact ⟨a₃, a₁, a₂, h12', h13', by omega, ha₃, ha₁, ha₂, by
              rw [hPmap, beltramiChainPoly_perm23, beltramiChainPoly_perm12]⟩
          · omega
          · exact ⟨a₁, a₃, a₂, h23', h13', by omega, ha₁, ha₃, ha₂, by
              rw [hPmap, beltramiChainPoly_perm23]⟩
          · exact ⟨a₁, a₂, a₃, h23', h12', by omega, ha₁, ha₂, ha₃, hPmap⟩
        obtain ⟨x₁, x₂, x₃, h32, h21, hxs, hx1, hx2, hx3, hxm⟩ := hsort
        by_cases hx2neg : x₂ < 0
        · exact sl6_case2 hP hP0 hu hα (p := -x₂) (q := -x₃) (by omega) (by omega)
            (by simpa [show -x₂ + -x₃ = x₁ by omega] using hxm)
        · -- `x₂ > 0`, so flip signs with `P.reverse`!
          obtain ⟨hrm, hr0, hrmap⟩ := hrev x₁ x₂ x₃ hxm hxs
          rw [beltramiChainPoly_perm12, beltramiChainPoly_perm23, beltramiChainPoly_perm12] at hrmap
          exact sl6_case2 hrm hr0 hu hα (p := x₂) (q := x₁) (by omega) (by omega)
            (by simpa [show x₂ + x₁ = -x₃ by omega] using hrmap)

end Part4

/-! ### Main Theorem 6 (`thm:obstructions`) -/

/-- **Theorem 6 (`thm:obstructions`):** Complete unconditional proof of all five structural
obstructions (product vanishing, `n = 4` SKT non-primitivity identity, 2-step 8D coframe types A/B,
strongly non-nilpotent 8D LUV2023 Families I & II, and the `SL(6, ℤ)` Galois obstruction). -/
theorem thm_6_structural_obstructions_proof :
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
  ⟨product_vanishing_proof,
   skt_identity_proof,
   fun dGen h => h.elim (twoStep8D_typeA_proof dGen) (twoStep8D_typeB_proof dGen),
   luv_families_proof,
   sl6_galois_obstruction_proof⟩

end StelzigBetti
end
