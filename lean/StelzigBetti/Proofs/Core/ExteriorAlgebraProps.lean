/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Finset.Erase
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import StelzigBetti.Defs.DoubleComplex

/-!
# Core Algebraic Properties of `BidegForm n`, Wedge Product, Conjugation, `d`, `∂`, `∂̄`

Proves the foundational exterior-algebra and double-complex identities on `BidegForm n`:
- Monomial, support, bidegree, total-degree, Hodge-filtration, and `bidegProj` algebra;
- Bilinearity, associativity, unit laws, and graded commutativity of `wedge`;
- Antilinearity, involution, and multiplicativity of `conjForm`;
- Graded Leibniz rule for `extDeriv`, `conjForm`-equivariance, and `d² = 0` from `IsIntegrableDGA`;
- `del + delBar = d`, `∂² = ∂̄² = ∂∂̄ + ∂̄∂ = 0`, graded Leibniz and conjugation laws for `∂, ∂̄`;
- Twisted base-Fourier differential `twistedExtDeriv` properties when `dGen i₀ = 0`;
- Canonical `BoundedDoubleComplex n` and `StokesStructure` bridge for `BidegForm n`.
-/

@[expose] public section

namespace StelzigBetti

/-! ### Part 1: Monomials, Bidegrees, Total Degrees, Hodge Filtration, and `bidegProj` -/

lemma mon_apply {n : ℕ} (I K : Finset (Fin n)) (b : BidegBasis n) :
    mon I K b = if (I, K) = b then 1 else 0 := by
  simp [mon, Finsupp.single_apply]

lemma mon_apply_self {n : ℕ} (I K : Finset (Fin n)) :
    mon I K (I, K) = 1 := by
  simp [mon]

lemma mon_ne_zero {n : ℕ} (I K : Finset (Fin n)) :
    mon I K ≠ 0 := by
  intro h
  have := congrArg (fun f => f (I, K)) h
  simp [mon] at this

lemma support_mon {n : ℕ} (I K : Finset (Fin n)) :
    (mon I K).support = {(I, K)} := by
  simp [mon]

lemma isBideg_zero {n p q : ℕ} : IsBideg p q (0 : BidegForm n) := by
  intro b hb
  simp at hb

lemma isBideg_mon {n p q : ℕ} {I K : Finset (Fin n)} (hI : I.card = p) (hK : K.card = q) :
    IsBideg p q (mon I K) := by
  intro b hb
  rw [support_mon, Finset.mem_singleton] at hb
  subst hb
  exact ⟨hI, hK⟩

lemma isBideg_add {n p q : ℕ} {α β : BidegForm n}
    (hα : IsBideg p q α) (hβ : IsBideg p q β) : IsBideg p q (α + β) := by
  intro b hb
  rcases Finset.mem_union.mp (Finsupp.support_add hb) with h | h
  · exact hα b h
  · exact hβ b h

lemma isBideg_neg {n p q : ℕ} {α : BidegForm n} (hα : IsBideg p q α) :
    IsBideg p q (-α) := by
  intro b hb
  rw [Finsupp.support_neg] at hb
  exact hα b hb

lemma isBideg_sub {n p q : ℕ} {α β : BidegForm n}
    (hα : IsBideg p q α) (hβ : IsBideg p q β) : IsBideg p q (α - β) := by
  rw [sub_eq_add_neg]
  exact isBideg_add hα (isBideg_neg hβ)

lemma isBideg_smul {n p q : ℕ} (c : ℂ) {α : BidegForm n} (hα : IsBideg p q α) :
    IsBideg p q (c • α) := by
  intro b hb
  exact hα b (Finsupp.support_smul hb)

lemma isBideg_sum {n p q : ℕ} {ι : Type*} (s : Finset ι) (f : ι → BidegForm n)
    (hf : ∀ i ∈ s, IsBideg p q (f i)) : IsBideg p q (s.sum f) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isBideg_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isBideg_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isBideg_finsupp_sum {n p q : ℕ} {ι M : Type*} [Zero M] (α : ι →₀ M)
    (f : ι → M → BidegForm n) (hf : ∀ i ∈ α.support, IsBideg p q (f i (α i))) :
    IsBideg p q (α.sum f) :=
  isBideg_sum α.support (fun i => f i (α i)) hf

lemma isTotDeg_zero {n k : ℕ} : IsTotDeg k (0 : BidegForm n) := by
  intro b hb; simp at hb

lemma isTotDeg_mon {n k : ℕ} {I K : Finset (Fin n)} (h : I.card + K.card = k) :
    IsTotDeg k (mon I K) := by
  intro b hb
  rw [support_mon, Finset.mem_singleton] at hb
  subst hb; exact h

lemma isTotDeg_add {n k : ℕ} {α β : BidegForm n}
    (hα : IsTotDeg k α) (hβ : IsTotDeg k β) : IsTotDeg k (α + β) := by
  intro b hb
  rcases Finset.mem_union.mp (Finsupp.support_add hb) with h | h
  · exact hα b h
  · exact hβ b h

lemma isTotDeg_neg {n k : ℕ} {α : BidegForm n} (hα : IsTotDeg k α) :
    IsTotDeg k (-α) := by
  intro b hb; rw [Finsupp.support_neg] at hb; exact hα b hb

lemma isTotDeg_sub {n k : ℕ} {α β : BidegForm n}
    (hα : IsTotDeg k α) (hβ : IsTotDeg k β) : IsTotDeg k (α - β) := by
  rw [sub_eq_add_neg]; exact isTotDeg_add hα (isTotDeg_neg hβ)

lemma isTotDeg_smul {n k : ℕ} (c : ℂ) {α : BidegForm n} (hα : IsTotDeg k α) :
    IsTotDeg k (c • α) := by
  intro b hb; exact hα b (Finsupp.support_smul hb)

lemma isTotDeg_sum {n k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → BidegForm n)
    (hf : ∀ i ∈ s, IsTotDeg k (f i)) : IsTotDeg k (s.sum f) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isTotDeg_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isTotDeg_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma IsBideg.isTotDeg {n p q : ℕ} {α : BidegForm n} (h : IsBideg p q α) :
    IsTotDeg (p + q) α := by
  intro b hb
  obtain ⟨hp, hq⟩ := h b hb
  omega

lemma inHodgeFilt_zero {n p k : ℕ} : InHodgeFilt p k (0 : BidegForm n) := by
  intro b hb; simp at hb

lemma inHodgeFilt_add {n p k : ℕ} {α β : BidegForm n}
    (hα : InHodgeFilt p k α) (hβ : InHodgeFilt p k β) : InHodgeFilt p k (α + β) := by
  intro b hb
  rcases Finset.mem_union.mp (Finsupp.support_add hb) with h | h
  · exact hα b h
  · exact hβ b h

lemma inHodgeFilt_neg {n p k : ℕ} {α : BidegForm n} (hα : InHodgeFilt p k α) :
    InHodgeFilt p k (-α) := by
  intro b hb; rw [Finsupp.support_neg] at hb; exact hα b hb

lemma inHodgeFilt_sub {n p k : ℕ} {α β : BidegForm n}
    (hα : InHodgeFilt p k α) (hβ : InHodgeFilt p k β) : InHodgeFilt p k (α - β) := by
  rw [sub_eq_add_neg]; exact inHodgeFilt_add hα (inHodgeFilt_neg hβ)

lemma inHodgeFilt_smul {n p k : ℕ} (c : ℂ) {α : BidegForm n} (hα : InHodgeFilt p k α) :
    InHodgeFilt p k (c • α) := by
  intro b hb; exact hα b (Finsupp.support_smul hb)

lemma inHodgeFilt_sum {n p k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → BidegForm n)
    (hf : ∀ i ∈ s, InHodgeFilt p k (f i)) : InHodgeFilt p k (s.sum f) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using inHodgeFilt_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inHodgeFilt_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma InHodgeFilt.mono {n p₁ p₂ k : ℕ} {α : BidegForm n}
    (hp : p₁ ≤ p₂) (hα : InHodgeFilt p₂ k α) : InHodgeFilt p₁ k α := by
  intro b hb
  obtain ⟨h1, h2⟩ := hα b hb
  exact ⟨le_trans hp h1, h2⟩

lemma InHodgeFilt.isTotDeg {n p k : ℕ} {α : BidegForm n} (hα : InHodgeFilt p k α) :
    IsTotDeg k α := fun b hb => (hα b hb).2

lemma IsBideg.inHodgeFilt {n p q r : ℕ} {α : BidegForm n}
    (hr : r ≤ p) (hα : IsBideg p q α) : InHodgeFilt r (p + q) α := by
  intro b hb
  obtain ⟨hp, hq⟩ := hα b hb
  exact ⟨hp ▸ hr, by omega⟩

lemma inHodgeFilt_zero_iff {n k : ℕ} {α : BidegForm n} :
    InHodgeFilt 0 k α ↔ IsTotDeg k α := by
  constructor
  · exact InHodgeFilt.isTotDeg
  · intro h b hb; exact ⟨Nat.zero_le _, h b hb⟩

lemma bidegProj_apply {n p q : ℕ} (α : BidegForm n) (b : BidegBasis n) :
    bidegProj p q α b = if b.1.card = p ∧ b.2.card = q then α b else 0 := by
  simp [bidegProj, Finsupp.filter_apply]

lemma bidegProj_zero {n p q : ℕ} : bidegProj p q (0 : BidegForm n) = 0 := by
  ext b; simp [bidegProj_apply]

lemma bidegProj_add {n p q : ℕ} (α β : BidegForm n) :
    bidegProj p q (α + β) = bidegProj p q α + bidegProj p q β := by
  ext b; simp only [bidegProj_apply, Finsupp.add_apply]; split_ifs <;> simp

lemma bidegProj_neg {n p q : ℕ} (α : BidegForm n) :
    bidegProj p q (-α) = -bidegProj p q α := by
  ext b; simp only [bidegProj_apply, Finsupp.neg_apply]; split_ifs <;> simp

lemma bidegProj_sub {n p q : ℕ} (α β : BidegForm n) :
    bidegProj p q (α - β) = bidegProj p q α - bidegProj p q β := by
  ext b; simp only [bidegProj_apply, Finsupp.sub_apply]; split_ifs <;> simp

lemma bidegProj_smul {n p q : ℕ} (c : ℂ) (α : BidegForm n) :
    bidegProj p q (c • α) = c • bidegProj p q α := by
  ext b; simp only [bidegProj_apply, Finsupp.smul_apply]; split_ifs <;> simp

lemma bidegProj_sum {n p q : ℕ} {ι : Type*} (s : Finset ι) (f : ι → BidegForm n) :
    bidegProj p q (s.sum f) = s.sum (fun i => bidegProj p q (f i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [bidegProj_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, bidegProj_add, ih]

lemma bidegProj_mon {n p q : ℕ} (I K : Finset (Fin n)) :
    bidegProj p q (mon I K) = if I.card = p ∧ K.card = q then mon I K else 0 := by
  ext b
  simp only [bidegProj_apply, mon_apply]
  by_cases h : I.card = p ∧ K.card = q <;> by_cases hb : (I, K) = b
  · subst hb; simp [h, mon_apply_self]
  · simp [h, hb, mon_apply]
  · subst hb; simp [h]
  · simp [h, hb]

lemma isBideg_bidegProj {n p q : ℕ} (α : BidegForm n) :
    IsBideg p q (bidegProj p q α) := by
  intro b hb
  rw [Finsupp.mem_support_iff, bidegProj_apply] at hb
  by_contra h
  simp [h] at hb

lemma bidegProj_of_isBideg {n p q : ℕ} {α : BidegForm n} (h : IsBideg p q α) :
    bidegProj p q α = α := by
  ext b
  rw [bidegProj_apply]
  by_cases hb : α b = 0
  · simp [hb]
  · have hmem : b ∈ α.support := Finsupp.mem_support_iff.mpr hb
    simp [h b hmem]

lemma bidegProj_eq_zero_of_isBideg_ne {n p₁ q₁ p₂ q₂ : ℕ} {α : BidegForm n}
    (h : IsBideg p₁ q₁ α) (hne : p₁ ≠ p₂ ∨ q₁ ≠ q₂) :
    bidegProj p₂ q₂ α = 0 := by
  ext b
  rw [bidegProj_apply, Finsupp.zero_apply]
  by_cases hb : α b = 0
  · simp [hb]
  · have hmem : b ∈ α.support := Finsupp.mem_support_iff.mpr hb
    obtain ⟨hp, hq⟩ := h b hmem
    have hnot : ¬ (b.1.card = p₂ ∧ b.2.card = q₂) := by
      rintro ⟨h1, h2⟩; rcases hne with hne | hne <;> omega
    simp [hnot]

lemma eq_sum_bidegProj {n : ℕ} (α : BidegForm n) :
    α = (Finset.range (n + 1)).sum fun p => (Finset.range (n + 1)).sum fun q => bidegProj p q α := by
  ext b
  rw [Finsupp.finsetSum_apply]
  have hp : b.1.card ∈ Finset.range (n + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ b.1))
  have hq : b.2.card ∈ Finset.range (n + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ b.2))
  trans (Finset.range (n + 1)).sum fun p =>
    (Finset.range (n + 1)).sum fun q => bidegProj p q α b
  · symm
    rw [Finset.sum_eq_single b.1.card]
    · rw [Finset.sum_eq_single b.2.card]
      · simp [bidegProj_apply]
      · intro q _ hne; simp [bidegProj_apply, Ne.symm hne]
      · intro h; exact absurd hq h
    · intro p _ hne
      apply Finset.sum_eq_zero
      intro q _
      simp [bidegProj_apply, Ne.symm hne]
    · intro h; exact absurd hp h
  · congr 1; ext p; rw [Finsupp.finsetSum_apply]

lemma eq_sum_bidegProj_of_inHodgeFilt {n p₀ k : ℕ} {α : BidegForm n}
    (hα : InHodgeFilt p₀ k α) :
    α = (Finset.Icc p₀ k).sum fun p => bidegProj p (k - p) α := by
  ext b
  rw [Finsupp.finsetSum_apply]
  by_cases hb : α b = 0
  · rw [hb]
    symm
    apply Finset.sum_eq_zero
    intro p _
    simp [bidegProj_apply, hb]
  · have hmem : b ∈ α.support := Finsupp.mem_support_iff.mpr hb
    obtain ⟨hp, htot⟩ := hα b hmem
    have hIn : b.1.card ∈ Finset.Icc p₀ k := Finset.mem_Icc.mpr ⟨hp, by omega⟩
    symm
    rw [Finset.sum_eq_single b.1.card]
    · have hq : b.2.card = k - b.1.card := by omega
      simp [bidegProj_apply, hq]
    · intro p _ hne
      simp [bidegProj_apply, Ne.symm hne]
    · intro h; exact absurd hIn h

lemma form_eq_sum_mon {n : ℕ} (α : BidegForm n) :
    α = α.support.sum fun p => α p • mon p.1 p.2 := by
  ext b
  rw [Finsupp.finsetSum_apply]
  by_cases hb : b ∈ α.support
  · rw [Finset.sum_eq_single b]
    · simp [mon]
    · intro x _ hne; simp [mon, hne]
    · intro h; exact absurd hb h
  · rw [Finsupp.notMem_support_iff.mp hb]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    have hne : x ≠ b := fun h => hb (h ▸ hx)
    simp [mon, hne]

/-! ### Part 2: `wedgeSign` Identities and Wedge Product Algebra -/

lemma neg_one_pow_add_int (a b : ℕ) :
    (-1 : ℤ) ^ (a + b) = (-1 : ℤ) ^ a * (-1 : ℤ) ^ b := pow_add (-1) a b

lemma neg_one_pow_mul_self_int (a : ℕ) :
    (-1 : ℤ) ^ a * (-1 : ℤ) ^ a = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

lemma wedgeSign_empty_left {n : ℕ} (J : Finset (Fin n)) : wedgeSign ∅ J = 1 := by
  simp [wedgeSign]

lemma wedgeSign_empty_right {n : ℕ} (I : Finset (Fin n)) : wedgeSign I ∅ = 1 := by
  simp [wedgeSign]

lemma wedgeSign_sq {n : ℕ} (I J : Finset (Fin n)) :
    wedgeSign I J * wedgeSign I J = 1 :=
  neg_one_pow_mul_self_int _

lemma wedgeSign_comm {n : ℕ} {I J : Finset (Fin n)} (hdisj : Disjoint I J) :
    wedgeSign I J * wedgeSign J I = (-1 : ℤ) ^ (I.card * J.card) := by
  unfold wedgeSign
  rw [← pow_add]
  congr 1
  have hswap : ((J ×ˢ I).filter (fun p => p.2 < p.1)).card =
      ((I ×ˢ J).filter (fun p => p.1 < p.2)).card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      ext <;> simp_all
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨(p.2, p.1), by simp [hp.1.1, hp.1.2, hp.2], rfl⟩
  rw [hswap]
  have hpart : ((I ×ˢ J).filter (fun p => p.2 < p.1)).card +
      ((I ×ˢ J).filter (fun p => p.1 < p.2)).card = (I ×ˢ J).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro ⟨hp1, hp2⟩
        have hne : p.1 ≠ p.2 := fun heq => Finset.disjoint_left.mp hdisj hp1 (heq ▸ hp2)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr ⟨⟨hp1, hp2⟩, hlt⟩
        · exact Or.inl ⟨⟨hp1, hp2⟩, hgt⟩
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      exact lt_asymm hp1.2 hp2.2
  rw [hpart, Finset.card_product]

lemma wedgeSign_union_left {n : ℕ} {I₁ I₂ J : Finset (Fin n)} (hdisj : Disjoint I₁ I₂) :
    wedgeSign (I₁ ∪ I₂) J = wedgeSign I₁ J * wedgeSign I₂ J := by
  unfold wedgeSign
  rw [← pow_add]
  congr 1
  have hdisjP : Disjoint ((I₁ ×ˢ J).filter (fun p => p.2 < p.1))
      ((I₂ ×ˢ J).filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_product] at hp1 hp2
    exact Finset.disjoint_left.mp hdisj hp1.1.1 hp2.1.1
  rw [← Finset.card_union_of_disjoint hdisjP]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]
  tauto

lemma wedgeSign_union_right {n : ℕ} {I J₁ J₂ : Finset (Fin n)} (hdisj : Disjoint J₁ J₂) :
    wedgeSign I (J₁ ∪ J₂) = wedgeSign I J₁ * wedgeSign I J₂ := by
  unfold wedgeSign
  rw [← pow_add]
  congr 1
  have hdisjP : Disjoint ((I ×ˢ J₁).filter (fun p => p.2 < p.1))
      ((I ×ˢ J₂).filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_product] at hp1 hp2
    exact Finset.disjoint_left.mp hdisj hp1.1.2 hp2.1.2
  rw [← Finset.card_union_of_disjoint hdisjP]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]
  tauto

lemma wedgeSign_singleton_left {n : ℕ} (a : Fin n) (I : Finset (Fin n)) :
    wedgeSign {a} I = (-1 : ℤ) ^ posIn a I := by
  unfold wedgeSign posIn
  congr 1
  apply Finset.card_bij (fun p _ => p.2)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp ⊢
    exact ⟨hp.1.2, hp.1.1 ▸ hp.2⟩
  · intro p₁ hp1 p₂ hp2 h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp1 hp2
    exact Prod.ext (by rw [hp1.1.1, hp2.1.1]) h
  · intro b hb
    simp only [Finset.mem_filter] at hb
    exact ⟨(a, b), by simp [hb.1, hb.2], rfl⟩

lemma wedge_zero_left {n : ℕ} (β : BidegForm n) : wedge 0 β = 0 := by
  simp [wedge]

lemma wedge_zero_right {n : ℕ} (α : BidegForm n) : wedge α 0 = 0 := by
  simp [wedge]

lemma wedge_add_left {n : ℕ} (α₁ α₂ β : BidegForm n) :
    wedge (α₁ + α₂) β = wedge α₁ β + wedge α₂ β := by
  unfold wedge
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂
    simp only [Finsupp.sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    rw [add_mul, add_smul]

lemma wedge_add_right {n : ℕ} (α β₁ β₂ : BidegForm n) :
    wedge α (β₁ + β₂) = wedge α β₁ + wedge α β₂ := by
  unfold wedge
  simp only [Finsupp.sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  change (β₁ + β₂).sum (fun q c₂ => (α p * c₂) • wedgeBasis p.1 p.2 q.1 q.2) =
    β₁.sum (fun q c₂ => (α p * c₂) • wedgeBasis p.1 p.2 q.1 q.2) +
    β₂.sum (fun q c₂ => (α p * c₂) • wedgeBasis p.1 p.2 q.1 q.2)
  rw [Finsupp.sum_add_index']
  · intro q; simp
  · intro q c₁ c₂; rw [mul_add, add_smul]

lemma wedge_smul_left {n : ℕ} (c : ℂ) (α β : BidegForm n) :
    wedge (c • α) β = c • wedge α β := by
  unfold wedge
  rw [Finsupp.sum_smul_index']
  · simp only [Finsupp.sum, Finset.smul_sum, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    rw [mul_assoc, smul_smul]
  · intro p; simp

lemma wedge_smul_right {n : ℕ} (c : ℂ) (α β : BidegForm n) :
    wedge α (c • β) = c • wedge α β := by
  unfold wedge
  rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finsupp.sum_smul_index']
  · simp only [Finsupp.sum, Finset.smul_sum, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro q _
    rw [mul_left_comm, smul_smul]
  · intro q; simp

lemma wedge_neg_left {n : ℕ} (α β : BidegForm n) : wedge (-α) β = -wedge α β := by
  rw [← neg_one_smul ℂ α, wedge_smul_left, neg_one_smul]

lemma wedge_neg_right {n : ℕ} (α β : BidegForm n) : wedge α (-β) = -wedge α β := by
  rw [← neg_one_smul ℂ β, wedge_smul_right, neg_one_smul]

lemma wedge_sub_left {n : ℕ} (α₁ α₂ β : BidegForm n) :
    wedge (α₁ - α₂) β = wedge α₁ β - wedge α₂ β := by
  rw [sub_eq_add_neg, wedge_add_left, wedge_neg_left, ← sub_eq_add_neg]

lemma wedge_sub_right {n : ℕ} (α β₁ β₂ : BidegForm n) :
    wedge α (β₁ - β₂) = wedge α β₁ - wedge α β₂ := by
  rw [sub_eq_add_neg, wedge_add_right, wedge_neg_right, ← sub_eq_add_neg]

lemma wedge_sum_left {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → BidegForm n) (β : BidegForm n) :
    wedge (s.sum f) β = s.sum fun i => wedge (f i) β := by
  classical
  induction s using Finset.induction with
  | empty => simp [wedge_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, wedge_add_left, ih]

lemma wedge_sum_right {n : ℕ} {ι : Type*} (α : BidegForm n) (s : Finset ι) (f : ι → BidegForm n) :
    wedge α (s.sum f) = s.sum fun i => wedge α (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [wedge_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, wedge_add_right, ih]

lemma wedge_mon {n : ℕ} (I₁ K₁ I₂ K₂ : Finset (Fin n)) :
    wedge (mon I₁ K₁) (mon I₂ K₂) = wedgeBasis I₁ K₁ I₂ K₂ := by
  unfold wedge mon
  rw [Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum_single_index (by simp)]
  simp

lemma wedgeBasis_eq_smul_mon {n : ℕ} (I₁ K₁ I₂ K₂ : Finset (Fin n)) :
    wedgeBasis I₁ K₁ I₂ K₂ =
      if Disjoint I₁ I₂ ∧ Disjoint K₁ K₂ then
        ((wedgeSign I₁ I₂ * wedgeSign K₁ K₂ * (-1 : ℤ) ^ (K₁.card * I₂.card) : ℤ) : ℂ) •
          mon (I₁ ∪ I₂) (K₁ ∪ K₂)
      else 0 := by
  unfold wedgeBasis mon
  split_ifs <;> simp [Finsupp.smul_single]

lemma wedge_one_left {n : ℕ} (α : BidegForm n) : wedge (oneForm n) α = α := by
  conv_lhs => rw [form_eq_sum_mon α, wedge_sum_right]
  conv_rhs => rw [form_eq_sum_mon α]
  apply Finset.sum_congr rfl
  intro p _
  rw [wedge_smul_right, oneForm, wedge_mon, wedgeBasis_eq_smul_mon]
  simp [wedgeSign_empty_left]

lemma wedge_one_right {n : ℕ} (α : BidegForm n) : wedge α (oneForm n) = α := by
  conv_lhs => rw [form_eq_sum_mon α, wedge_sum_left]
  conv_rhs => rw [form_eq_sum_mon α]
  apply Finset.sum_congr rfl
  intro p _
  rw [wedge_smul_left, oneForm, wedge_mon, wedgeBasis_eq_smul_mon]
  simp [wedgeSign_empty_right]

lemma wedge_gen10_mon_of_notMem {n : ℕ} {a : Fin n} {I K : Finset (Fin n)} (ha : a ∉ I) :
    wedge (gen10 a) (mon I K) = (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) • mon (insert a I) K := by
  rw [gen10, wedge_mon, wedgeBasis_eq_smul_mon]
  have hdisj : Disjoint ({a} : Finset (Fin n)) I := Finset.disjoint_singleton_left.mpr ha
  simp only [hdisj, Finset.disjoint_empty_left, and_self, ↓reduceIte,
    wedgeSign_singleton_left, wedgeSign_empty_left, Finset.card_empty, zero_mul, pow_zero,
    mul_one, Finset.singleton_union, Finset.empty_union]

lemma wedge_gen10_mon_of_mem {n : ℕ} {a : Fin n} {I K : Finset (Fin n)} (ha : a ∈ I) :
    wedge (gen10 a) (mon I K) = 0 := by
  rw [gen10, wedge_mon, wedgeBasis_eq_smul_mon]
  have hnd : ¬ Disjoint ({a} : Finset (Fin n)) I := by
    rw [Finset.disjoint_singleton_left]; exact not_not.mpr ha
  simp only [hnd, false_and, ↓reduceIte]

lemma wedge_gen01_mon_of_notMem {n : ℕ} {b : Fin n} {I K : Finset (Fin n)} (hb : b ∉ K) :
    wedge (gen01 b) (mon I K) = (((-1 : ℤ) ^ (I.card + posIn b K) : ℤ) : ℂ) • mon I (insert b K) := by
  rw [gen01, wedge_mon, wedgeBasis_eq_smul_mon]
  have hdisj : Disjoint ({b} : Finset (Fin n)) K := Finset.disjoint_singleton_left.mpr hb
  have hcard : ({b} : Finset (Fin n)).card * I.card = I.card := by simp
  simp only [Finset.disjoint_empty_left, hdisj, and_self, ↓reduceIte,
    wedgeSign_empty_left, wedgeSign_singleton_left, hcard, one_mul,
    Finset.empty_union, Finset.singleton_union]
  congr 1
  norm_cast
  rw [mul_comm, ← pow_add]

lemma wedge_gen01_mon_of_mem {n : ℕ} {b : Fin n} {I K : Finset (Fin n)} (hb : b ∈ K) :
    wedge (gen01 b) (mon I K) = 0 := by
  rw [gen01, wedge_mon, wedgeBasis_eq_smul_mon]
  have hnd : ¬ Disjoint ({b} : Finset (Fin n)) K := by
    rw [Finset.disjoint_singleton_left]; exact not_not.mpr hb
  simp only [hnd, and_false, ↓reduceIte]

lemma wedge_assoc_mon {n : ℕ} (I₁ K₁ I₂ K₂ I₃ K₃ : Finset (Fin n)) :
    wedge (wedge (mon I₁ K₁) (mon I₂ K₂)) (mon I₃ K₃) =
      wedge (mon I₁ K₁) (wedge (mon I₂ K₂) (mon I₃ K₃)) := by
  simp only [wedge_mon, wedgeBasis_eq_smul_mon]
  by_cases h12I : Disjoint I₁ I₂
  · by_cases h12K : Disjoint K₁ K₂
    · by_cases h13I : Disjoint I₁ I₃
      · by_cases h23I : Disjoint I₂ I₃
        · by_cases h13K : Disjoint K₁ K₃
          · by_cases h23K : Disjoint K₂ K₃
            · have h12_3I : Disjoint (I₁ ∪ I₂) I₃ := Finset.disjoint_union_left.mpr ⟨h13I, h23I⟩
              have h12_3K : Disjoint (K₁ ∪ K₂) K₃ := Finset.disjoint_union_left.mpr ⟨h13K, h23K⟩
              have h1_23I : Disjoint I₁ (I₂ ∪ I₃) := Finset.disjoint_union_right.mpr ⟨h12I, h13I⟩
              have h1_23K : Disjoint K₁ (K₂ ∪ K₃) := Finset.disjoint_union_right.mpr ⟨h12K, h13K⟩
              simp only [h12I, h12K, h23I, h23K, h12_3I, h12_3K, h1_23I, h1_23K, and_self,
                ↓reduceIte, wedge_smul_left, wedge_smul_right, wedge_mon, wedgeBasis_eq_smul_mon,
                smul_smul, Finset.union_assoc]
              congr 1
              norm_cast
              rw [wedgeSign_union_left h12I, wedgeSign_union_left h12K,
                  wedgeSign_union_right h23I, wedgeSign_union_right h23K,
                  Finset.card_union_of_disjoint h12K, Finset.card_union_of_disjoint h23I,
                  add_mul, mul_add, pow_add, pow_add]
              ring
            · have h12_3K : ¬ Disjoint (K₁ ∪ K₂) K₃ := fun h => h23K (Finset.disjoint_union_left.mp h).2
              simp [h12I, h12K, h23K, h12_3K, wedge_smul_left, wedge_zero_right, wedge_mon, wedgeBasis_eq_smul_mon]
          · have h12_3K : ¬ Disjoint (K₁ ∪ K₂) K₃ := fun h => h13K (Finset.disjoint_union_left.mp h).1
            have h1_23K : ¬ Disjoint K₁ (K₂ ∪ K₃) := fun h => h13K (Finset.disjoint_union_right.mp h).2
            simp only [h12I, h12K, h12_3K, and_self, and_false, ↓reduceIte,
              wedge_smul_left, wedge_mon, wedgeBasis_eq_smul_mon, smul_zero]
            split_ifs <;> simp [wedge_zero_right, wedge_smul_right, wedge_mon, wedgeBasis_eq_smul_mon, h1_23K]
        · have h12_3I : ¬ Disjoint (I₁ ∪ I₂) I₃ := fun h => h23I (Finset.disjoint_union_left.mp h).2
          simp [h12I, h12K, h23I, h12_3I, wedge_smul_left, wedge_zero_right, wedge_mon, wedgeBasis_eq_smul_mon]
      · have h12_3I : ¬ Disjoint (I₁ ∪ I₂) I₃ := fun h => h13I (Finset.disjoint_union_left.mp h).1
        have h1_23I : ¬ Disjoint I₁ (I₂ ∪ I₃) := fun h => h13I (Finset.disjoint_union_right.mp h).2
        simp only [h12I, h12K, h12_3I, and_self, false_and, ↓reduceIte,
          wedge_smul_left, wedge_mon, wedgeBasis_eq_smul_mon, smul_zero]
        split_ifs <;> simp [wedge_zero_right, wedge_smul_right, wedge_mon, wedgeBasis_eq_smul_mon, h1_23I]
    · have h1_23K : ¬ Disjoint K₁ (K₂ ∪ K₃) := fun h => h12K (Finset.disjoint_union_right.mp h).1
      simp only [h12K, and_false, ↓reduceIte, wedge_zero_left]
      split_ifs <;> simp [wedge_zero_right, wedge_smul_right, wedge_mon, wedgeBasis_eq_smul_mon, h1_23K]
  · have h1_23I : ¬ Disjoint I₁ (I₂ ∪ I₃) := fun h => h12I (Finset.disjoint_union_right.mp h).1
    simp only [h12I, false_and, ↓reduceIte, wedge_zero_left]
    split_ifs <;> simp [wedge_zero_right, wedge_smul_right, wedge_mon, wedgeBasis_eq_smul_mon, h1_23I]

lemma wedge_assoc {n : ℕ} (α β γ : BidegForm n) :
    wedge (wedge α β) γ = wedge α (wedge β γ) := by
  conv_lhs => rw [form_eq_sum_mon α, wedge_sum_left, wedge_sum_left]
  conv_rhs => rw [form_eq_sum_mon α, wedge_sum_left]
  apply Finset.sum_congr rfl; intro p _
  rw [wedge_smul_left, wedge_smul_left, wedge_smul_left]; congr 1
  conv_lhs => rw [form_eq_sum_mon β, wedge_sum_right, wedge_sum_left]
  conv_rhs => rw [form_eq_sum_mon β, wedge_sum_left, wedge_sum_right]
  apply Finset.sum_congr rfl; intro q _
  rw [wedge_smul_right, wedge_smul_left, wedge_smul_left, wedge_smul_right]; congr 1
  conv_lhs => rw [form_eq_sum_mon γ, wedge_sum_right]
  conv_rhs => rw [form_eq_sum_mon γ, wedge_sum_right, wedge_sum_right]
  apply Finset.sum_congr rfl; intro r _
  rw [wedge_smul_right, wedge_smul_right, wedge_smul_right]; congr 1
  exact wedge_assoc_mon p.1 p.2 q.1 q.2 r.1 r.2

lemma wedge_comm_mon {n : ℕ} (I₁ K₁ I₂ K₂ : Finset (Fin n)) :
    wedge (mon I₁ K₁) (mon I₂ K₂) =
      (((-1 : ℤ) ^ ((I₁.card + K₁.card) * (I₂.card + K₂.card)) : ℤ) : ℂ) •
        wedge (mon I₂ K₂) (mon I₁ K₁) := by
  simp only [wedge_mon, wedgeBasis_eq_smul_mon]
  by_cases hI : Disjoint I₁ I₂
  · by_cases hK : Disjoint K₁ K₂
    · simp only [hI, hK, hI.symm, hK.symm, and_self, ↓reduceIte, smul_smul,
        Finset.union_comm I₂ I₁, Finset.union_comm K₂ K₁]
      congr 1
      norm_cast
      have h1 := wedgeSign_comm hI
      have h2 := wedgeSign_comm hK
      have hIeq : wedgeSign I₁ I₂ = (-1 : ℤ) ^ (I₁.card * I₂.card) * wedgeSign I₂ I₁ := by
        calc wedgeSign I₁ I₂ = wedgeSign I₁ I₂ * (wedgeSign I₂ I₁ * wedgeSign I₂ I₁) := by
              rw [wedgeSign_sq, mul_one]
          _ = (wedgeSign I₁ I₂ * wedgeSign I₂ I₁) * wedgeSign I₂ I₁ := by ring
          _ = (-1 : ℤ) ^ (I₁.card * I₂.card) * wedgeSign I₂ I₁ := by rw [h1]
      have hKeq : wedgeSign K₁ K₂ = (-1 : ℤ) ^ (K₁.card * K₂.card) * wedgeSign K₂ K₁ := by
        calc wedgeSign K₁ K₂ = wedgeSign K₁ K₂ * (wedgeSign K₂ K₁ * wedgeSign K₂ K₁) := by
              rw [wedgeSign_sq, mul_one]
          _ = (wedgeSign K₁ K₂ * wedgeSign K₂ K₁) * wedgeSign K₂ K₁ := by ring
          _ = (-1 : ℤ) ^ (K₁.card * K₂.card) * wedgeSign K₂ K₁ := by rw [h2]
      rw [hIeq, hKeq]
      have hexp : (I₁.card + K₁.card) * (I₂.card + K₂.card) + K₂.card * I₁.card =
          I₁.card * I₂.card + K₁.card * K₂.card + K₁.card * I₂.card + 2 * (I₁.card * K₂.card) := by
        ring
      have hpow : (-1 : ℤ) ^ ((I₁.card + K₁.card) * (I₂.card + K₂.card)) *
          (-1 : ℤ) ^ (K₂.card * I₁.card) =
          (-1 : ℤ) ^ (I₁.card * I₂.card) * (-1 : ℤ) ^ (K₁.card * K₂.card) *
          (-1 : ℤ) ^ (K₁.card * I₂.card) := by
        rw [← pow_add, hexp, pow_add, pow_add, pow_add, pow_mul]
        norm_num
      calc ((-1 : ℤ) ^ (I₁.card * I₂.card) * wedgeSign I₂ I₁) *
            ((-1 : ℤ) ^ (K₁.card * K₂.card) * wedgeSign K₂ K₁) *
            (-1 : ℤ) ^ (K₁.card * I₂.card)
          = ((-1 : ℤ) ^ (I₁.card * I₂.card) * (-1 : ℤ) ^ (K₁.card * K₂.card) *
              (-1 : ℤ) ^ (K₁.card * I₂.card)) * (wedgeSign I₂ I₁ * wedgeSign K₂ K₁) := by ring
        _ = ((-1 : ℤ) ^ ((I₁.card + K₁.card) * (I₂.card + K₂.card)) *
              (-1 : ℤ) ^ (K₂.card * I₁.card)) * (wedgeSign I₂ I₁ * wedgeSign K₂ K₁) := by
            rw [← hpow]
        _ = (-1 : ℤ) ^ ((I₁.card + K₁.card) * (I₂.card + K₂.card)) *
            (wedgeSign I₂ I₁ * wedgeSign K₂ K₁ * (-1 : ℤ) ^ (K₂.card * I₁.card)) := by ring
    · have hK' : ¬ Disjoint K₂ K₁ := fun h => hK h.symm
      simp [hK, hK']
  · have hI' : ¬ Disjoint I₂ I₁ := fun h => hI h.symm
    simp [hI, hI']

lemma wedge_graded_comm {n k₁ k₂ : ℕ} {α β : BidegForm n}
    (hα : IsTotDeg k₁ α) (hβ : IsTotDeg k₂ β) :
    wedge α β = (((-1 : ℤ) ^ (k₁ * k₂) : ℤ) : ℂ) • wedge β α := by
  conv_lhs => rw [form_eq_sum_mon α, wedge_sum_left]
  conv_rhs => rw [form_eq_sum_mon α, wedge_sum_right, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hpdeg : p.1.card + p.2.card = k₁ := hα p hp
  rw [wedge_smul_left, wedge_smul_right, smul_comm]; congr 1
  conv_lhs => rw [form_eq_sum_mon β, wedge_sum_right]
  conv_rhs => rw [form_eq_sum_mon β, wedge_sum_left, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hqdeg : q.1.card + q.2.card = k₂ := hβ q hq
  rw [wedge_smul_right, wedge_smul_left, smul_comm]; congr 1
  rw [wedge_comm_mon, hpdeg, hqdeg]

lemma wedge_self_of_odd {n k : ℕ} {α : BidegForm n} (hα : IsTotDeg k α) (hodd : Odd k) :
    wedge α α = 0 := by
  have h := wedge_graded_comm hα hα
  have hpow : ((-1 : ℤ) ^ (k * k) : ℤ) = -1 := Odd.neg_one_pow (hodd.mul hodd)
  rw [hpow] at h
  simp only [Int.cast_neg, Int.cast_one, neg_one_smul] at h
  have h2 : (2 : ℂ) • wedge α α = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

lemma isBideg_wedgeBasis {n : ℕ} (I₁ K₁ I₂ K₂ : Finset (Fin n)) :
    IsBideg (I₁.card + I₂.card) (K₁.card + K₂.card) (wedgeBasis I₁ K₁ I₂ K₂) := by
  rw [wedgeBasis_eq_smul_mon]
  split_ifs with h
  · exact isBideg_smul _ (isBideg_mon (Finset.card_union_of_disjoint h.1)
      (Finset.card_union_of_disjoint h.2))
  · exact isBideg_zero

lemma isBideg_wedge {n p₁ q₁ p₂ q₂ : ℕ} {α β : BidegForm n}
    (hα : IsBideg p₁ q₁ α) (hβ : IsBideg p₂ q₂ β) :
    IsBideg (p₁ + p₂) (q₁ + q₂) (wedge α β) := by
  unfold wedge
  apply isBideg_finsupp_sum
  intro p hp
  apply isBideg_finsupp_sum
  intro q hq
  obtain ⟨hp1, hq1⟩ := hα p hp
  obtain ⟨hp2, hq2⟩ := hβ q hq
  apply isBideg_smul
  rw [← hp1, ← hp2, ← hq1, ← hq2]
  exact isBideg_wedgeBasis p.1 p.2 q.1 q.2

lemma isTotDeg_wedge {n k₁ k₂ : ℕ} {α β : BidegForm n}
    (hα : IsTotDeg k₁ α) (hβ : IsTotDeg k₂ β) :
    IsTotDeg (k₁ + k₂) (wedge α β) := by
  unfold wedge
  apply isTotDeg_sum
  intro p hp
  apply isTotDeg_sum
  intro q hq
  have hp1 := hα p hp
  have hq1 := hβ q hq
  apply isTotDeg_smul
  have hb := (isBideg_wedgeBasis p.1 p.2 q.1 q.2).isTotDeg
  have hsum : p.1.card + q.1.card + (p.2.card + q.2.card) = k₁ + k₂ := by omega
  rwa [hsum] at hb

lemma inHodgeFilt_wedge {n p₁ k₁ p₂ k₂ : ℕ} {α β : BidegForm n}
    (hα : InHodgeFilt p₁ k₁ α) (hβ : InHodgeFilt p₂ k₂ β) :
    InHodgeFilt (p₁ + p₂) (k₁ + k₂) (wedge α β) := by
  unfold wedge
  apply inHodgeFilt_sum
  intro p hp
  apply inHodgeFilt_sum
  intro q hq
  obtain ⟨hp1, ht1⟩ := hα p hp
  obtain ⟨hp2, ht2⟩ := hβ q hq
  apply inHodgeFilt_smul
  have hb := (isBideg_wedgeBasis p.1 p.2 q.1 q.2).inHodgeFilt (r := p₁ + p₂) (by omega)
  have hsum : p.1.card + q.1.card + (p.2.card + q.2.card) = k₁ + k₂ := by omega
  rwa [hsum] at hb

/-! ### Part 3: Conjugation `conjForm` -/

lemma conjForm_zero {n : ℕ} : conjForm (0 : BidegForm n) = 0 := by
  simp [conjForm]

lemma conjForm_add {n : ℕ} (α β : BidegForm n) :
    conjForm (α + β) = conjForm α + conjForm β := by
  unfold conjForm
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂; rw [map_add, add_mul, add_smul]

lemma conjForm_smul {n : ℕ} (c : ℂ) (α : BidegForm n) :
    conjForm (c • α) = (starRingEnd ℂ c) • conjForm α := by
  unfold conjForm
  rw [Finsupp.sum_smul_index']
  · simp only [Finsupp.sum, Finset.smul_sum, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [map_mul, mul_assoc, smul_smul]
  · intro p; simp

lemma conjForm_neg {n : ℕ} (α : BidegForm n) : conjForm (-α) = -conjForm α := by
  rw [← neg_one_smul ℂ α, conjForm_smul, map_neg, map_one, neg_one_smul]

lemma conjForm_sub {n : ℕ} (α β : BidegForm n) :
    conjForm (α - β) = conjForm α - conjForm β := by
  rw [sub_eq_add_neg, conjForm_add, conjForm_neg, ← sub_eq_add_neg]

lemma conjForm_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → BidegForm n) :
    conjForm (s.sum f) = s.sum fun i => conjForm (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [conjForm_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, conjForm_add, ih]

lemma conjForm_mon {n : ℕ} (I K : Finset (Fin n)) :
    conjForm (mon I K) = (((-1 : ℤ) ^ (I.card * K.card) : ℤ) : ℂ) • mon K I := by
  unfold conjForm mon
  rw [Finsupp.sum_single_index (by simp)]
  simp

lemma conjForm_gen10 {n : ℕ} (i : Fin n) : conjForm (gen10 i) = gen01 i := by
  simp [gen10, gen01, conjForm_mon]

lemma conjForm_gen01 {n : ℕ} (i : Fin n) : conjForm (gen01 i) = gen10 i := by
  simp [gen10, gen01, conjForm_mon]

lemma conjForm_one {n : ℕ} : conjForm (oneForm n) = oneForm n := by
  simp [oneForm, conjForm_mon]

lemma conjForm_invol {n : ℕ} (α : BidegForm n) : conjForm (conjForm α) = α := by
  conv_lhs => rw [form_eq_sum_mon α, conjForm_sum, conjForm_sum]
  conv_rhs => rw [form_eq_sum_mon α]
  apply Finset.sum_congr rfl
  intro p _
  rw [conjForm_smul, conjForm_mon, conjForm_smul, conjForm_smul, conjForm_mon]
  simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_intCast, smul_smul]
  rw [mul_comm p.2.card p.1.card]
  have hsq : (((-1 : ℤ) ^ (p.1.card * p.2.card) : ℤ) : ℂ) *
      (((-1 : ℤ) ^ (p.1.card * p.2.card) : ℤ) : ℂ) = 1 := by
    norm_cast; exact neg_one_pow_mul_self_int _
  rw [hsq, mul_one]

lemma conjForm_wedge_mon {n : ℕ} (I₁ K₁ I₂ K₂ : Finset (Fin n)) :
    conjForm (wedge (mon I₁ K₁) (mon I₂ K₂)) =
      wedge (conjForm (mon I₁ K₁)) (conjForm (mon I₂ K₂)) := by
  rw [conjForm_mon, conjForm_mon, wedge_smul_left, wedge_smul_right,
      wedge_mon, wedge_mon, wedgeBasis_eq_smul_mon, wedgeBasis_eq_smul_mon]
  by_cases hI : Disjoint I₁ I₂
  · by_cases hK : Disjoint K₁ K₂
    · simp only [hI, hK, and_self, ↓reduceIte, conjForm_smul, conjForm_mon, map_intCast,
        smul_smul]
      congr 1
      norm_cast
      rw [Finset.card_union_of_disjoint hI, Finset.card_union_of_disjoint hK]
      have hexp : K₁.card * I₂.card + (I₁.card + I₂.card) * (K₁.card + K₂.card) =
          I₁.card * K₁.card + I₂.card * K₂.card + I₁.card * K₂.card + 2 * (K₁.card * I₂.card) := by
        ring
      have hpow : (-1 : ℤ) ^ (K₁.card * I₂.card) *
          (-1 : ℤ) ^ ((I₁.card + I₂.card) * (K₁.card + K₂.card)) =
          (-1 : ℤ) ^ (I₁.card * K₁.card) * (-1 : ℤ) ^ (I₂.card * K₂.card) *
          (-1 : ℤ) ^ (I₁.card * K₂.card) := by
        rw [← pow_add, hexp, pow_add, pow_add, pow_add, pow_mul]; norm_num
      calc wedgeSign I₁ I₂ * wedgeSign K₁ K₂ * (-1 : ℤ) ^ (K₁.card * I₂.card) *
            (-1 : ℤ) ^ ((I₁.card + I₂.card) * (K₁.card + K₂.card))
          = (wedgeSign I₁ I₂ * wedgeSign K₁ K₂) *
            ((-1 : ℤ) ^ (K₁.card * I₂.card) *
              (-1 : ℤ) ^ ((I₁.card + I₂.card) * (K₁.card + K₂.card))) := by ring
        _ = (wedgeSign I₁ I₂ * wedgeSign K₁ K₂) *
            ((-1 : ℤ) ^ (I₁.card * K₁.card) * (-1 : ℤ) ^ (I₂.card * K₂.card) *
              (-1 : ℤ) ^ (I₁.card * K₂.card)) := by rw [hpow]
        _ = (-1 : ℤ) ^ (I₁.card * K₁.card) *
            ((-1 : ℤ) ^ (I₂.card * K₂.card) *
              (wedgeSign K₁ K₂ * wedgeSign I₁ I₂ * (-1 : ℤ) ^ (I₁.card * K₂.card))) := by ring
    · simp [hK, conjForm_zero]
  · simp [hI, conjForm_zero]

lemma conjForm_wedge {n : ℕ} (α β : BidegForm n) :
    conjForm (wedge α β) = wedge (conjForm α) (conjForm β) := by
  conv_lhs => rw [form_eq_sum_mon α, wedge_sum_left, conjForm_sum]
  conv_rhs => rw [form_eq_sum_mon α, conjForm_sum, wedge_sum_left]
  apply Finset.sum_congr rfl; intro p _
  rw [wedge_smul_left, conjForm_smul, conjForm_smul, wedge_smul_left]; congr 1
  conv_lhs => rw [form_eq_sum_mon β, wedge_sum_right, conjForm_sum]
  conv_rhs => rw [form_eq_sum_mon β, conjForm_sum, wedge_sum_right]
  apply Finset.sum_congr rfl; intro q _
  rw [wedge_smul_right, conjForm_smul, conjForm_smul, wedge_smul_right]; congr 1
  exact conjForm_wedge_mon p.1 p.2 q.1 q.2

lemma isBideg_conjForm {n p q : ℕ} {α : BidegForm n} (hα : IsBideg p q α) :
    IsBideg q p (conjForm α) := by
  rw [form_eq_sum_mon α, conjForm_sum]
  apply isBideg_sum
  intro b hb
  obtain ⟨hp, hq⟩ := hα b hb
  rw [conjForm_smul, conjForm_mon, smul_smul]
  exact isBideg_smul _ (isBideg_mon hq hp)

lemma isTotDeg_conjForm {n k : ℕ} {α : BidegForm n} (hα : IsTotDeg k α) :
    IsTotDeg k (conjForm α) := by
  rw [form_eq_sum_mon α, conjForm_sum]
  apply isTotDeg_sum
  intro b hb
  rw [conjForm_smul, conjForm_mon, smul_smul]
  exact isTotDeg_smul _ (isTotDeg_mon (by have := hα b hb; omega))

lemma bidegProj_conjForm {n p q : ℕ} (α : BidegForm n) :
    bidegProj p q (conjForm α) = conjForm (bidegProj q p α) := by
  rw [form_eq_sum_mon α, conjForm_sum, bidegProj_sum, bidegProj_sum, conjForm_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [conjForm_smul, conjForm_mon, bidegProj_smul, bidegProj_smul, bidegProj_mon,
      bidegProj_smul, bidegProj_mon]
  by_cases h : b.1.card = q ∧ b.2.card = p
  · simp [h, conjForm_smul, conjForm_mon]
  · have h' : ¬ (b.2.card = p ∧ b.1.card = q) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
    simp [h, h', conjForm_zero]

/-! ### Part 4: Exterior Derivative `extDeriv`, Graded Leibniz Rule, and `d² = 0` -/

lemma extDeriv_zero {n : ℕ} (dGen : Fin n → BidegForm n) : extDeriv dGen 0 = 0 := by
  simp [extDeriv]

lemma extDeriv_add {n : ℕ} (dGen : Fin n → BidegForm n) (α β : BidegForm n) :
    extDeriv dGen (α + β) = extDeriv dGen α + extDeriv dGen β := by
  unfold extDeriv
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂; rw [add_smul]

lemma extDeriv_smul {n : ℕ} (dGen : Fin n → BidegForm n) (c : ℂ) (α : BidegForm n) :
    extDeriv dGen (c • α) = c • extDeriv dGen α := by
  unfold extDeriv
  rw [Finsupp.sum_smul_index']
  · simp only [Finsupp.sum, Finset.smul_sum, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro p _; rw [smul_smul]
  · intro p; simp

lemma extDeriv_neg {n : ℕ} (dGen : Fin n → BidegForm n) (α : BidegForm n) :
    extDeriv dGen (-α) = -extDeriv dGen α := by
  rw [← neg_one_smul ℂ α, extDeriv_smul, neg_one_smul]

lemma extDeriv_sub {n : ℕ} (dGen : Fin n → BidegForm n) (α β : BidegForm n) :
    extDeriv dGen (α - β) = extDeriv dGen α - extDeriv dGen β := by
  rw [sub_eq_add_neg, extDeriv_add, extDeriv_neg, ← sub_eq_add_neg]

lemma extDeriv_sum {n : ℕ} {ι : Type*} (dGen : Fin n → BidegForm n)
    (s : Finset ι) (f : ι → BidegForm n) :
    extDeriv dGen (s.sum f) = s.sum fun i => extDeriv dGen (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [extDeriv_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, extDeriv_add, ih]

lemma extDeriv_mon {n : ℕ} (dGen : Fin n → BidegForm n) (I K : Finset (Fin n)) :
    extDeriv dGen (mon I K) = extDerivBasis dGen I K := by
  unfold extDeriv mon
  rw [Finsupp.sum_single_index (by simp)]
  simp

lemma extDeriv_one {n : ℕ} (dGen : Fin n → BidegForm n) :
    extDeriv dGen (oneForm n) = 0 := by
  simp [oneForm, extDeriv_mon, extDerivBasis]

lemma extDeriv_gen10 {n : ℕ} (dGen : Fin n → BidegForm n) (i : Fin n) :
    extDeriv dGen (gen10 i) = dGen i := by
  simp only [gen10, extDeriv_mon, extDerivBasis, Finset.sum_singleton, Finset.erase_singleton,
    Finset.sum_empty, add_zero]
  have hp : posIn i {i} = 0 := by
    simp [posIn]
  rw [hp, pow_zero, Int.cast_one, one_smul]
  change wedge (dGen i) (oneForm n) = dGen i
  exact wedge_one_right _

lemma extDeriv_gen01 {n : ℕ} (dGen : Fin n → BidegForm n) (i : Fin n) :
    extDeriv dGen (gen01 i) = conjForm (dGen i) := by
  simp only [gen01, extDeriv_mon, extDerivBasis, Finset.sum_empty, zero_add, Finset.sum_singleton,
    Finset.card_empty, Finset.erase_singleton]
  have hp : posIn i {i} = 0 := by
    simp [posIn]
  rw [hp, pow_zero, Int.cast_one, one_smul]
  change wedge (conjForm (dGen i)) (oneForm n) = conjForm (dGen i)
  exact wedge_one_right _

lemma isTotDeg_two_of_isIntegrable {n : ℕ} {dGen : Fin n → BidegForm n}
    (hInt : IsIntegrableDGA dGen) (i : Fin n) : IsTotDeg 2 (dGen i) := by
  intro b hb
  rcases hInt.1 i b hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

lemma posIn_insert_of_ne {n : ℕ} {a x : Fin n} {I : Finset (Fin n)} (ha : a ∉ I) (hx : x ∈ I) :
    posIn x (insert a I) + posIn a I = posIn x I + posIn a (I.erase x) + 1 := by
  have hne : x ≠ a := fun h => ha (h ▸ hx)
  unfold posIn
  have h1 : (insert a I).filter (· < x) =
      if a < x then insert a (I.filter (· < x)) else I.filter (· < x) := by
    rw [Finset.filter_insert]
  have h2 : (I.erase x).filter (· < a) = (I.filter (· < a)).erase x := by
    ext y; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  rw [h1, h2]
  rcases lt_or_gt_of_ne hne with hxa | hax
  · have hnot : ¬ a < x := not_lt_of_gt hxa
    have hmem : x ∈ I.filter (· < a) := Finset.mem_filter.mpr ⟨hx, hxa⟩
    have hpos : 1 ≤ (I.filter (· < a)).card := Finset.card_pos.mpr ⟨x, hmem⟩
    simp only [hnot, ↓reduceIte, Finset.card_erase_of_mem hmem]
    omega
  · have hnotmem : a ∉ I.filter (· < x) := fun h => ha (Finset.mem_filter.mp h).1
    have hnotmem2 : x ∉ I.filter (· < a) := fun h => not_lt_of_gt hax (Finset.mem_filter.mp h).2
    simp only [hax, ↓reduceIte, Finset.card_insert_of_notMem hnotmem, Finset.erase_eq_of_notMem hnotmem2]
    omega

lemma posIn_erase_self {n : ℕ} (a : Fin n) (I : Finset (Fin n)) :
    posIn a (I.erase a) = posIn a I := by
  unfold posIn
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hx⟩, hlt⟩; exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩; exact ⟨⟨ne_of_lt hlt, hx⟩, hlt⟩

lemma posIn_insert_self {n : ℕ} (a : Fin n) (I : Finset (Fin n)) :
    posIn a (insert a I) = posIn a I := by
  unfold posIn
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hlt⟩
    · exact absurd hlt (lt_irrefl _)
    · exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩; exact ⟨Or.inr hx, hlt⟩

lemma wedge_comm_two_left {n : ℕ} {α β : BidegForm n} (hα : IsTotDeg 2 α) :
    wedge α β = wedge β α := by
  conv_lhs => rw [form_eq_sum_mon β, wedge_sum_right]
  conv_rhs => rw [form_eq_sum_mon β, wedge_sum_left]
  apply Finset.sum_congr rfl
  intro p _
  rw [wedge_smul_right, wedge_smul_left]; congr 1
  rw [wedge_graded_comm hα (isTotDeg_mon rfl)]
  have hpow : ((-1 : ℤ) ^ (2 * (p.1.card + p.2.card)) : ℤ) = 1 := by
    rw [pow_mul]; norm_num
  rw [hpow]; simp

lemma wedge_gen10_wedge_two {n : ℕ} {α β : BidegForm n} (hα : IsTotDeg 2 α) (a : Fin n) :
    wedge (gen10 a) (wedge α β) = wedge α (wedge (gen10 a) β) := by
  rw [← wedge_assoc, ← wedge_comm_two_left hα, wedge_assoc]

lemma wedge_gen01_wedge_two {n : ℕ} {α β : BidegForm n} (hα : IsTotDeg 2 α) (b : Fin n) :
    wedge (gen01 b) (wedge α β) = wedge α (wedge (gen01 b) β) := by
  rw [← wedge_assoc, ← wedge_comm_two_left hα, wedge_assoc]

lemma neg_one_pow_succ_int (k : ℕ) : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by
  rw [pow_succ]; ring

lemma extDeriv_wedge_gen10_mon {n : ℕ} {dGen : Fin n → BidegForm n}
    (hDeg : ∀ i : Fin n, IsTotDeg 2 (dGen i)) (a : Fin n) (I K : Finset (Fin n)) :
    extDeriv dGen (wedge (gen10 a) (mon I K)) =
      wedge (dGen a) (mon I K) - wedge (gen10 a) (extDeriv dGen (mon I K)) := by
  by_cases ha : a ∉ I
  · rw [wedge_gen10_mon_of_notMem ha, extDeriv_smul, extDeriv_mon, extDeriv_mon]
    unfold extDerivBasis
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.card_insert_of_notMem ha,
        posIn_insert_self, smul_add, smul_add, smul_smul,
        wedge_add_right, wedge_sum_right, wedge_sum_right]
    have hsq : (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) = 1 := by
      norm_cast; exact neg_one_pow_mul_self_int _
    rw [hsq, one_smul]
    have hI : (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) •
        (I.sum fun x => (((-1 : ℤ) ^ posIn x (insert a I) : ℤ) : ℂ) •
          wedge (dGen x) (mon ((insert a I).erase x) K)) =
        -(I.sum fun x => wedge (gen10 a) ((((-1 : ℤ) ^ posIn x I : ℤ) : ℂ) •
          wedge (dGen x) (mon (I.erase x) K))) := by
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      have hxa : x ≠ a := fun h => ha (h ▸ hx)
      have hae : a ∉ I.erase x := fun h => ha (Finset.mem_of_mem_erase h)
      have herase : (insert a I).erase x = insert a (I.erase x) := by
        ext y; simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hyx, rfl | hyI⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, hyI⟩
        · rintro (rfl | ⟨hyx, hyI⟩)
          · exact ⟨Ne.symm hxa, Or.inl rfl⟩
          · exact ⟨hyx, Or.inr hyI⟩
      rw [herase, wedge_smul_right, wedge_gen10_wedge_two (hDeg x),
          wedge_gen10_mon_of_notMem hae, wedge_smul_right, smul_smul, smul_smul,
          ← neg_smul]
      refine congrArg (· • _) ?_
      norm_cast
      rw [← pow_add, ← pow_add, add_comm (posIn a I), posIn_insert_of_ne ha hx]
      exact neg_one_pow_succ_int _
    have hK : (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) •
        (K.sum fun b => (((-1 : ℤ) ^ (I.card + 1 + posIn b K) : ℤ) : ℂ) •
          wedge (conjForm (dGen b)) (mon (insert a I) (K.erase b))) =
        -(K.sum fun b => wedge (gen10 a) ((((-1 : ℤ) ^ (I.card + posIn b K) : ℤ) : ℂ) •
          wedge (conjForm (dGen b)) (mon I (K.erase b)))) := by
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro b _
      rw [wedge_smul_right, wedge_gen10_wedge_two (isTotDeg_conjForm (hDeg b)),
          wedge_gen10_mon_of_notMem ha, wedge_smul_right, smul_smul, smul_smul, ← neg_smul]
      refine congrArg (· • _) ?_
      norm_cast
      rw [← pow_add, ← pow_add]
      have hexp : posIn a I + (I.card + 1 + posIn b K) = (I.card + posIn b K + posIn a I) + 1 := by
        omega
      rw [hexp]
      exact neg_one_pow_succ_int _
    rw [hI, hK]
    abel
  · push Not at ha
    rw [wedge_gen10_mon_of_mem ha, extDeriv_zero, extDeriv_mon]
    unfold extDerivBasis
    rw [wedge_add_right, wedge_sum_right, wedge_sum_right]
    have hK : (K.sum fun b => wedge (gen10 a) ((((-1 : ℤ) ^ (I.card + posIn b K) : ℤ) : ℂ) •
        wedge (conjForm (dGen b)) (mon I (K.erase b)))) = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      rw [wedge_smul_right, wedge_gen10_wedge_two (isTotDeg_conjForm (hDeg b)),
          wedge_gen10_mon_of_mem ha, wedge_zero_right, smul_zero]
    have hI : (I.sum fun x => wedge (gen10 a) ((((-1 : ℤ) ^ posIn x I : ℤ) : ℂ) •
        wedge (dGen x) (mon (I.erase x) K))) = wedge (dGen a) (mon I K) := by
      rw [Finset.sum_eq_single a]
      · have hae : a ∉ I.erase a := Finset.notMem_erase a I
        rw [wedge_smul_right, wedge_gen10_wedge_two (hDeg a),
            wedge_gen10_mon_of_notMem hae, Finset.insert_erase ha, posIn_erase_self,
            wedge_smul_right, smul_smul]
        have hsq : (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) = 1 := by
          norm_cast; exact neg_one_pow_mul_self_int _
        rw [hsq, one_smul]
      · intro x _ hxa
        have hmem : a ∈ I.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxa, ha⟩
        rw [wedge_smul_right, wedge_gen10_wedge_two (hDeg x),
            wedge_gen10_mon_of_mem hmem, wedge_zero_right, smul_zero]
      · intro h; exact absurd ha h
    rw [hI, hK, add_zero, sub_self]

lemma extDeriv_wedge_gen01_mon {n : ℕ} {dGen : Fin n → BidegForm n}
    (hDeg : ∀ i : Fin n, IsTotDeg 2 (dGen i)) (b : Fin n) (I K : Finset (Fin n)) :
    extDeriv dGen (wedge (gen01 b) (mon I K)) =
      wedge (conjForm (dGen b)) (mon I K) - wedge (gen01 b) (extDeriv dGen (mon I K)) := by
  by_cases hb : b ∉ K
  · rw [wedge_gen01_mon_of_notMem hb, extDeriv_smul, extDeriv_mon, extDeriv_mon]
    unfold extDerivBasis
    rw [Finset.sum_insert hb, Finset.erase_insert hb, posIn_insert_self,
        smul_add, smul_add, smul_smul, wedge_add_right, wedge_sum_right, wedge_sum_right]
    have hsq : (((-1 : ℤ) ^ (I.card + posIn b K) : ℤ) : ℂ) *
        (((-1 : ℤ) ^ (I.card + posIn b K) : ℤ) : ℂ) = 1 := by
      norm_cast; exact neg_one_pow_mul_self_int _
    rw [hsq, one_smul]
    have hI : (((-1 : ℤ) ^ (I.card + posIn b K) : ℤ) : ℂ) •
        (I.sum fun a => (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) •
          wedge (dGen a) (mon (I.erase a) (insert b K))) =
        -(I.sum fun a => wedge (gen01 b) ((((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) •
          wedge (dGen a) (mon (I.erase a) K))) := by
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      rw [wedge_smul_right, wedge_gen01_wedge_two (hDeg a),
          wedge_gen01_mon_of_notMem hb, wedge_smul_right, smul_smul, smul_smul, ← neg_smul]
      refine congrArg (· • _) ?_
      norm_cast
      rw [← pow_add, ← pow_add, Finset.card_erase_of_mem ha]
      have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨a, ha⟩
      have hexp : I.card + posIn b K + posIn a I = (posIn a I + (I.card - 1 + posIn b K)) + 1 := by
        omega
      rw [hexp]
      exact neg_one_pow_succ_int _
    have hK : (((-1 : ℤ) ^ (I.card + posIn b K) : ℤ) : ℂ) •
        (K.sum fun y => (((-1 : ℤ) ^ (I.card + posIn y (insert b K)) : ℤ) : ℂ) •
          wedge (conjForm (dGen y)) (mon I ((insert b K).erase y))) =
        -(K.sum fun y => wedge (gen01 b) ((((-1 : ℤ) ^ (I.card + posIn y K) : ℤ) : ℂ) •
          wedge (conjForm (dGen y)) (mon I (K.erase y)))) := by
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro y hy
      have hyb : y ≠ b := fun h => hb (h ▸ hy)
      have hbe : b ∉ K.erase y := fun h => hb (Finset.mem_of_mem_erase h)
      have herase : (insert b K).erase y = insert b (K.erase y) := by
        ext z; simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hzy, rfl | hzK⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hzy, hzK⟩
        · rintro (rfl | ⟨hzy, hzK⟩)
          · exact ⟨Ne.symm hyb, Or.inl rfl⟩
          · exact ⟨hzy, Or.inr hzK⟩
      rw [herase, wedge_smul_right, wedge_gen01_wedge_two (isTotDeg_conjForm (hDeg y)),
          wedge_gen01_mon_of_notMem hbe, wedge_smul_right, smul_smul, smul_smul, ← neg_smul]
      refine congrArg (· • _) ?_
      norm_cast
      rw [← pow_add, ← pow_add]
      have hpos := posIn_insert_of_ne hb hy
      have hexp : I.card + posIn b K + (I.card + posIn y (insert b K)) =
          (I.card + posIn y K + (I.card + posIn b (K.erase y))) + 1 := by omega
      rw [hexp]
      exact neg_one_pow_succ_int _
    rw [hI, hK]
    abel
  · push Not at hb
    rw [wedge_gen01_mon_of_mem hb, extDeriv_zero, extDeriv_mon]
    unfold extDerivBasis
    rw [wedge_add_right, wedge_sum_right, wedge_sum_right]
    have hI : (I.sum fun a => wedge (gen01 b) ((((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) •
        wedge (dGen a) (mon (I.erase a) K))) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      rw [wedge_smul_right, wedge_gen01_wedge_two (hDeg a),
          wedge_gen01_mon_of_mem hb, wedge_zero_right, smul_zero]
    have hK : (K.sum fun y => wedge (gen01 b) ((((-1 : ℤ) ^ (I.card + posIn y K) : ℤ) : ℂ) •
        wedge (conjForm (dGen y)) (mon I (K.erase y)))) = wedge (conjForm (dGen b)) (mon I K) := by
      rw [Finset.sum_eq_single b]
      · have hbe : b ∉ K.erase b := Finset.notMem_erase b K
        rw [wedge_smul_right, wedge_gen01_wedge_two (isTotDeg_conjForm (hDeg b)),
            wedge_gen01_mon_of_notMem hbe, Finset.insert_erase hb, posIn_erase_self,
            wedge_smul_right, smul_smul]
        have hsq : (((-1 : ℤ) ^ (I.card + posIn b K) : ℤ) : ℂ) *
            (((-1 : ℤ) ^ (I.card + posIn b K) : ℤ) : ℂ) = 1 := by
          norm_cast; exact neg_one_pow_mul_self_int _
        rw [hsq, one_smul]
      · intro y _ hyb
        have hmem : b ∈ K.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyb, hb⟩
        rw [wedge_smul_right, wedge_gen01_wedge_two (isTotDeg_conjForm (hDeg y)),
            wedge_gen01_mon_of_mem hmem, wedge_zero_right, smul_zero]
      · intro h; exact absurd hb h
    rw [hI, hK, zero_add, sub_self]

lemma extDeriv_wedge_gen10 {n : ℕ} {dGen : Fin n → BidegForm n}
    (hDeg : ∀ i : Fin n, IsTotDeg 2 (dGen i)) (a : Fin n) (β : BidegForm n) :
    extDeriv dGen (wedge (gen10 a) β) =
      wedge (dGen a) β - wedge (gen10 a) (extDeriv dGen β) := by
  conv_lhs => rw [form_eq_sum_mon β, wedge_sum_right, extDeriv_sum]
  conv_rhs => rw [form_eq_sum_mon β, wedge_sum_right, extDeriv_sum, wedge_sum_right,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [wedge_smul_right, extDeriv_smul, wedge_smul_right, extDeriv_smul, wedge_smul_right,
      ← smul_sub, extDeriv_wedge_gen10_mon hDeg]

lemma extDeriv_wedge_gen01 {n : ℕ} {dGen : Fin n → BidegForm n}
    (hDeg : ∀ i : Fin n, IsTotDeg 2 (dGen i)) (b : Fin n) (β : BidegForm n) :
    extDeriv dGen (wedge (gen01 b) β) =
      wedge (conjForm (dGen b)) β - wedge (gen01 b) (extDeriv dGen β) := by
  conv_lhs => rw [form_eq_sum_mon β, wedge_sum_right, extDeriv_sum]
  conv_rhs => rw [form_eq_sum_mon β, wedge_sum_right, extDeriv_sum, wedge_sum_right,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [wedge_smul_right, extDeriv_smul, wedge_smul_right, extDeriv_smul, wedge_smul_right,
      ← smul_sub, extDeriv_wedge_gen01_mon hDeg]

lemma extDeriv_wedge_mon {n : ℕ} {dGen : Fin n → BidegForm n}
    (hDeg : ∀ i : Fin n, IsTotDeg 2 (dGen i)) (I K : Finset (Fin n)) (β : BidegForm n) :
    extDeriv dGen (wedge (mon I K) β) =
      wedge (extDeriv dGen (mon I K)) β +
        (((-1 : ℤ) ^ (I.card + K.card) : ℤ) : ℂ) • wedge (mon I K) (extDeriv dGen β) := by
  classical
  induction I using Finset.induction generalizing β with
  | empty =>
    induction K using Finset.induction generalizing β with
    | empty =>
      change extDeriv dGen (wedge (oneForm n) β) =
        wedge (extDeriv dGen (oneForm n)) β + (((-1 : ℤ) ^ (0 + 0) : ℤ) : ℂ) •
          wedge (oneForm n) (extDeriv dGen β)
      simp [wedge_one_left, extDeriv_one, wedge_zero_left]
    | insert b K hb ihK =>
      have hmon : mon ∅ (insert b K) =
          (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) • wedge (gen01 b) (mon ∅ K) := by
        rw [wedge_gen01_mon_of_notMem hb, Finset.card_empty, zero_add, smul_smul]
        have hsq : (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) = 1 := by
          norm_cast; exact neg_one_pow_mul_self_int _
        rw [hsq, one_smul]
      rw [hmon, wedge_smul_left, extDeriv_smul, extDeriv_smul, wedge_smul_left, wedge_smul_left,
          smul_comm (((-1 : ℤ) ^ (Finset.card ∅ + (insert b K).card) : ℤ) : ℂ), ← smul_add]
      congr 1
      rw [wedge_assoc, extDeriv_wedge_gen01 hDeg, ihK β, extDeriv_wedge_gen01 hDeg,
          wedge_sub_left, wedge_assoc, wedge_assoc, wedge_add_right, wedge_smul_right,
          wedge_assoc, Finset.card_insert_of_notMem hb]
      simp only [Finset.card_empty, zero_add, pow_succ, Int.cast_mul, Int.cast_neg, Int.cast_one]
      rw [mul_neg, mul_one, neg_smul]
      abel
  | insert a I ha ihI =>
    have hmon : mon (insert a I) K =
        (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) • wedge (gen10 a) (mon I K) := by
      rw [wedge_gen10_mon_of_notMem ha, smul_smul]
      have hsq : (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) = 1 := by
        norm_cast; exact neg_one_pow_mul_self_int _
      rw [hsq, one_smul]
    rw [hmon, wedge_smul_left, extDeriv_smul, extDeriv_smul, wedge_smul_left, wedge_smul_left,
        smul_comm (((-1 : ℤ) ^ ((insert a I).card + K.card) : ℤ) : ℂ), ← smul_add]
    congr 1
    rw [wedge_assoc, extDeriv_wedge_gen10 hDeg, ihI β, extDeriv_wedge_gen10 hDeg,
        wedge_sub_left, wedge_assoc, wedge_assoc, wedge_add_right, wedge_smul_right,
        wedge_assoc, Finset.card_insert_of_notMem ha]
    have hexp : I.card + 1 + K.card = (I.card + K.card) + 1 := by omega
    rw [hexp, pow_succ, Int.cast_mul, Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_smul]
    abel

/-- Graded Leibniz rule for `extDeriv dGen` on `BidegForm n`. -/
lemma extDeriv_wedge {n k : ℕ} {dGen : Fin n → BidegForm n}
    (hDeg : ∀ i : Fin n, IsTotDeg 2 (dGen i)) {α : BidegForm n} (hα : IsTotDeg k α)
    (β : BidegForm n) :
    extDeriv dGen (wedge α β) =
      wedge (extDeriv dGen α) β + (((-1 : ℤ) ^ k : ℤ) : ℂ) • wedge α (extDeriv dGen β) := by
  conv_lhs => rw [form_eq_sum_mon α, wedge_sum_left, extDeriv_sum]
  conv_rhs => rw [form_eq_sum_mon α, extDeriv_sum, wedge_sum_left, wedge_sum_left,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hpk : p.1.card + p.2.card = k := hα p hp
  rw [wedge_smul_left, extDeriv_smul, extDeriv_smul, wedge_smul_left, wedge_smul_left,
      smul_comm (((-1 : ℤ) ^ k : ℤ) : ℂ), ← smul_add]
  congr 1
  rw [extDeriv_wedge_mon hDeg, hpk]

lemma extDeriv_conjForm_mon {n : ℕ} {dGen : Fin n → BidegForm n}
    (hDeg : ∀ i : Fin n, IsTotDeg 2 (dGen i)) (I K : Finset (Fin n)) :
    extDeriv dGen (conjForm (mon I K)) = conjForm (extDeriv dGen (mon I K)) := by
  classical
  induction I using Finset.induction with
  | empty =>
    induction K using Finset.induction with
    | empty =>
      change extDeriv dGen (conjForm (oneForm n)) = conjForm (extDeriv dGen (oneForm n))
      simp [conjForm_one, extDeriv_one, conjForm_zero]
    | insert b K hb ihK =>
      have hmon : mon ∅ (insert b K) =
          (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) • wedge (gen01 b) (mon ∅ K) := by
        rw [wedge_gen01_mon_of_notMem hb, Finset.card_empty, zero_add, smul_smul]
        have hsq : (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) = 1 := by
          norm_cast; exact neg_one_pow_mul_self_int _
        rw [hsq, one_smul]
      rw [hmon, conjForm_smul, extDeriv_smul, extDeriv_smul, conjForm_smul, map_intCast]
      congr 1
      rw [conjForm_wedge, conjForm_gen01, extDeriv_wedge_gen10 hDeg, extDeriv_wedge_gen01 hDeg,
          conjForm_sub, conjForm_wedge, conjForm_wedge, conjForm_invol, conjForm_gen01, ihK]
  | insert a I ha ihI =>
    have hmon : mon (insert a I) K =
        (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) • wedge (gen10 a) (mon I K) := by
      rw [wedge_gen10_mon_of_notMem ha, smul_smul]
      have hsq : (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) = 1 := by
        norm_cast; exact neg_one_pow_mul_self_int _
      rw [hsq, one_smul]
    rw [hmon, conjForm_smul, extDeriv_smul, extDeriv_smul, conjForm_smul, map_intCast]
    congr 1
    rw [conjForm_wedge, conjForm_gen10, extDeriv_wedge_gen01 hDeg, extDeriv_wedge_gen10 hDeg,
        conjForm_sub, conjForm_wedge, conjForm_wedge, conjForm_gen10, ihI]

/-- Reality (`d(ᾱ) = (dα)̄`) of `extDeriv dGen`. -/
lemma extDeriv_conjForm {n : ℕ} {dGen : Fin n → BidegForm n}
    (hDeg : ∀ i : Fin n, IsTotDeg 2 (dGen i)) (α : BidegForm n) :
    extDeriv dGen (conjForm α) = conjForm (extDeriv dGen α) := by
  conv_lhs => rw [form_eq_sum_mon α, conjForm_sum, extDeriv_sum]
  conv_rhs => rw [form_eq_sum_mon α, extDeriv_sum, conjForm_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [conjForm_smul, extDeriv_smul, extDeriv_smul, conjForm_smul, extDeriv_conjForm_mon hDeg]

lemma isTotDeg_extDeriv {n k : ℕ} {dGen : Fin n → BidegForm n}
    (hDeg : ∀ i : Fin n, IsTotDeg 2 (dGen i)) {α : BidegForm n} (hα : IsTotDeg k α) :
    IsTotDeg (k + 1) (extDeriv dGen α) := by
  rw [form_eq_sum_mon α, extDeriv_sum]
  apply isTotDeg_sum
  intro p hp
  have hpk : p.1.card + p.2.card = k := hα p hp
  rw [extDeriv_smul, extDeriv_mon]
  apply isTotDeg_smul
  unfold extDerivBasis
  apply isTotDeg_add
  · apply isTotDeg_sum
    intro a ha
    apply isTotDeg_smul
    have h1 := isTotDeg_wedge (hDeg a) (isTotDeg_mon (I := p.1.erase a) (K := p.2) rfl)
    have hpos : 1 ≤ p.1.card := Finset.card_pos.mpr ⟨a, ha⟩
    have hdeg : 2 + ((p.1.erase a).card + p.2.card) = k + 1 := by
      rw [Finset.card_erase_of_mem ha]; omega
    rwa [hdeg] at h1
  · apply isTotDeg_sum
    intro b hb
    apply isTotDeg_smul
    have h1 := isTotDeg_wedge (isTotDeg_conjForm (hDeg b))
      (isTotDeg_mon (I := p.1) (K := p.2.erase b) rfl)
    have hpos : 1 ≤ p.2.card := Finset.card_pos.mpr ⟨b, hb⟩
    have hdeg : 2 + (p.1.card + (p.2.erase b).card) = k + 1 := by
      rw [Finset.card_erase_of_mem hb]; omega
    rwa [hdeg] at h1

lemma extDeriv_sq_mon_of_isIntegrable {n : ℕ} {dGen : Fin n → BidegForm n}
    (hInt : IsIntegrableDGA dGen) (I K : Finset (Fin n)) :
    extDeriv dGen (extDeriv dGen (mon I K)) = 0 := by
  classical
  have hDeg := isTotDeg_two_of_isIntegrable hInt
  induction I using Finset.induction with
  | empty =>
    induction K using Finset.induction with
    | empty =>
      change extDeriv dGen (extDeriv dGen (oneForm n)) = 0
      simp [extDeriv_one, extDeriv_zero]
    | insert b K hb ihK =>
      have hmon : mon ∅ (insert b K) =
          (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) • wedge (gen01 b) (mon ∅ K) := by
        rw [wedge_gen01_mon_of_notMem hb, Finset.card_empty, zero_add, smul_smul]
        have hsq : (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) = 1 := by
          norm_cast; exact neg_one_pow_mul_self_int _
        rw [hsq, one_smul]
      rw [hmon, extDeriv_smul, extDeriv_smul]
      suffices h : extDeriv dGen (extDeriv dGen (wedge (gen01 b) (mon ∅ K))) = 0 by
        rw [h, smul_zero]
      rw [extDeriv_wedge_gen01 hDeg, extDeriv_sub,
          extDeriv_wedge hDeg (isTotDeg_conjForm (hDeg b)),
          extDeriv_wedge_gen01 hDeg, ihK, wedge_zero_right, sub_zero,
          extDeriv_conjForm hDeg, hInt.2 b, conjForm_zero, wedge_zero_left, zero_add]
      simp
  | insert a I ha ihI =>
    have hmon : mon (insert a I) K =
        (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) • wedge (gen10 a) (mon I K) := by
      rw [wedge_gen10_mon_of_notMem ha, smul_smul]
      have hsq : (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) = 1 := by
        norm_cast; exact neg_one_pow_mul_self_int _
      rw [hsq, one_smul]
    rw [hmon, extDeriv_smul, extDeriv_smul]
    suffices h : extDeriv dGen (extDeriv dGen (wedge (gen10 a) (mon I K))) = 0 by
      rw [h, smul_zero]
    rw [extDeriv_wedge_gen10 hDeg, extDeriv_sub,
        extDeriv_wedge hDeg (hDeg a),
        extDeriv_wedge_gen10 hDeg, ihI, wedge_zero_right, sub_zero,
        hInt.2 a, wedge_zero_left, zero_add]
    simp

/-- `d² = 0` on all of `BidegForm n` for every integrable complex Lie DGA. -/
lemma extDeriv_sq_zero {n : ℕ} {dGen : Fin n → BidegForm n}
    (hInt : IsIntegrableDGA dGen) (α : BidegForm n) :
    extDeriv dGen (extDeriv dGen α) = 0 := by
  rw [form_eq_sum_mon α, extDeriv_sum, extDeriv_sum]
  apply Finset.sum_eq_zero
  intro p _
  rw [extDeriv_smul, extDeriv_smul, extDeriv_sq_mon_of_isIntegrable hInt, smul_zero]

/-! ### Part 5: Bidegree Splitting `d = ∂ + ∂̄`, `∂² = ∂̄² = ∂∂̄ + ∂̄∂ = 0`, and Twisted Mode Complex -/

lemma del_zero {n : ℕ} (d : BidegForm n → BidegForm n) : del d 0 = 0 := by
  simp [del]

lemma delBar_zero {n : ℕ} (d : BidegForm n → BidegForm n) : delBar d 0 = 0 := by
  simp [delBar]

lemma del_add {n : ℕ} (d : BidegForm n → BidegForm n) (α β : BidegForm n) :
    del d (α + β) = del d α + del d β := by
  unfold del
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂; rw [add_smul]

lemma delBar_add {n : ℕ} (d : BidegForm n → BidegForm n) (α β : BidegForm n) :
    delBar d (α + β) = delBar d α + delBar d β := by
  unfold delBar
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂; rw [add_smul]

lemma del_smul {n : ℕ} (d : BidegForm n → BidegForm n) (c : ℂ) (α : BidegForm n) :
    del d (c • α) = c • del d α := by
  unfold del
  rw [Finsupp.sum_smul_index']
  · simp only [Finsupp.sum, Finset.smul_sum, smul_eq_mul]
    apply Finset.sum_congr rfl; intro p _; rw [smul_smul]
  · intro p; simp

lemma delBar_smul {n : ℕ} (d : BidegForm n → BidegForm n) (c : ℂ) (α : BidegForm n) :
    delBar d (c • α) = c • delBar d α := by
  unfold delBar
  rw [Finsupp.sum_smul_index']
  · simp only [Finsupp.sum, Finset.smul_sum, smul_eq_mul]
    apply Finset.sum_congr rfl; intro p _; rw [smul_smul]
  · intro p; simp

lemma del_neg {n : ℕ} (d : BidegForm n → BidegForm n) (α : BidegForm n) :
    del d (-α) = -del d α := by
  rw [← neg_one_smul ℂ α, del_smul, neg_one_smul]

lemma delBar_neg {n : ℕ} (d : BidegForm n → BidegForm n) (α : BidegForm n) :
    delBar d (-α) = -delBar d α := by
  rw [← neg_one_smul ℂ α, delBar_smul, neg_one_smul]

lemma del_sub {n : ℕ} (d : BidegForm n → BidegForm n) (α β : BidegForm n) :
    del d (α - β) = del d α - del d β := by
  rw [sub_eq_add_neg, del_add, del_neg, ← sub_eq_add_neg]

lemma delBar_sub {n : ℕ} (d : BidegForm n → BidegForm n) (α β : BidegForm n) :
    delBar d (α - β) = delBar d α - delBar d β := by
  rw [sub_eq_add_neg, delBar_add, delBar_neg, ← sub_eq_add_neg]

lemma del_sum {n : ℕ} {ι : Type*} (d : BidegForm n → BidegForm n)
    (s : Finset ι) (f : ι → BidegForm n) :
    del d (s.sum f) = s.sum fun i => del d (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [del_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, del_add, ih]

lemma delBar_sum {n : ℕ} {ι : Type*} (d : BidegForm n → BidegForm n)
    (s : Finset ι) (f : ι → BidegForm n) :
    delBar d (s.sum f) = s.sum fun i => delBar d (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [delBar_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, delBar_add, ih]

lemma del_mon {n : ℕ} (d : BidegForm n → BidegForm n) (I K : Finset (Fin n)) :
    del d (mon I K) = bidegProj (I.card + 1) K.card (d (mon I K)) := by
  unfold del mon
  rw [Finsupp.sum_single_index (by simp)]
  simp

lemma delBar_mon {n : ℕ} (d : BidegForm n → BidegForm n) (I K : Finset (Fin n)) :
    delBar d (mon I K) = bidegProj I.card (K.card + 1) (d (mon I K)) := by
  unfold delBar mon
  rw [Finsupp.sum_single_index (by simp)]
  simp

lemma isBideg_del {n p q : ℕ} (d : BidegForm n → BidegForm n) {α : BidegForm n}
    (hα : IsBideg p q α) : IsBideg (p + 1) q (del d α) := by
  unfold del
  apply isBideg_finsupp_sum
  intro b hb
  obtain ⟨hp, hq⟩ := hα b hb
  rw [hp, hq]
  exact isBideg_smul _ (isBideg_bidegProj _)

lemma isBideg_delBar {n p q : ℕ} (d : BidegForm n → BidegForm n) {α : BidegForm n}
    (hα : IsBideg p q α) : IsBideg p (q + 1) (delBar d α) := by
  unfold delBar
  apply isBideg_finsupp_sum
  intro b hb
  obtain ⟨hp, hq⟩ := hα b hb
  rw [hp, hq]
  exact isBideg_smul _ (isBideg_bidegProj _)

lemma del_eq_bidegProj_of_isBideg {n p q : ℕ} {d : BidegForm n → BidegForm n}
    (hadd : ∀ α β, d (α + β) = d α + d β) (hsmul : ∀ (c : ℂ) (α : BidegForm n), d (c • α) = c • d α)
    (hzero : d 0 = 0) {α : BidegForm n} (hα : IsBideg p q α) :
    del d α = bidegProj (p + 1) q (d α) := by
  have hsum : ∀ (s : Finset (BidegBasis n)) (f : BidegBasis n → BidegForm n),
      d (s.sum f) = s.sum fun i => d (f i) := by
    intro s f; classical
    induction s using Finset.induction with
    | empty => simpa using hzero
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  conv_lhs => rw [form_eq_sum_mon α, del_sum]
  conv_rhs => rw [form_eq_sum_mon α, hsum, bidegProj_sum]
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨hp, hq⟩ := hα b hb
  rw [del_smul, del_mon, hsmul, bidegProj_smul, hp, hq]

lemma delBar_eq_bidegProj_of_isBideg {n p q : ℕ} {d : BidegForm n → BidegForm n}
    (hadd : ∀ α β, d (α + β) = d α + d β) (hsmul : ∀ (c : ℂ) (α : BidegForm n), d (c • α) = c • d α)
    (hzero : d 0 = 0) {α : BidegForm n} (hα : IsBideg p q α) :
    delBar d α = bidegProj p (q + 1) (d α) := by
  have hsum : ∀ (s : Finset (BidegBasis n)) (f : BidegBasis n → BidegForm n),
      d (s.sum f) = s.sum fun i => d (f i) := by
    intro s f; classical
    induction s using Finset.induction with
    | empty => simpa using hzero
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  conv_lhs => rw [form_eq_sum_mon α, delBar_sum]
  conv_rhs => rw [form_eq_sum_mon α, hsum, bidegProj_sum]
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨hp, hq⟩ := hα b hb
  rw [delBar_smul, delBar_mon, hsmul, bidegProj_smul, hp, hq]

lemma extDeriv_mon_bideg_support {n : ℕ} {dGen : Fin n → BidegForm n}
    (hInt : IsIntegrableDGA dGen) (I K : Finset (Fin n)) (b : BidegBasis n)
    (hb : b ∈ (extDeriv dGen (mon I K)).support) :
    (b.1.card = I.card + 1 ∧ b.2.card = K.card) ∨
    (b.1.card = I.card ∧ b.2.card = K.card + 1) := by
  rw [extDeriv_mon] at hb
  unfold extDerivBasis at hb
  rcases Finset.mem_union.mp (Finsupp.support_add hb) with h1 | h2
  · obtain ⟨a, ha, hmem⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1)
    have hmem' := Finsupp.support_smul hmem
    unfold wedge at hmem'
    obtain ⟨p, hp, hmem2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hmem')
    obtain ⟨q, hq, hmem3⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hmem2)
    have hmem4 := Finsupp.support_smul hmem3
    rw [support_mon, Finset.mem_singleton] at hq; subst hq
    have hbw := isBideg_wedgeBasis p.1 p.2 (I.erase a) K b hmem4
    have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨a, ha⟩
    have her : (I.erase a).card = I.card - 1 := Finset.card_erase_of_mem ha
    rcases hInt.1 a p hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · left; omega
    · right; omega
  · obtain ⟨c, hc, hmem⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h2)
    have hmem' := Finsupp.support_smul hmem
    unfold wedge at hmem'
    obtain ⟨p, hp, hmem2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hmem')
    obtain ⟨q, hq, hmem3⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hmem2)
    have hmem4 := Finsupp.support_smul hmem3
    rw [support_mon, Finset.mem_singleton] at hq; subst hq
    have hbw := isBideg_wedgeBasis p.1 p.2 I (K.erase c) b hmem4
    have hpos : 1 ≤ K.card := Finset.card_pos.mpr ⟨c, hc⟩
    have her : (K.erase c).card = K.card - 1 := Finset.card_erase_of_mem hc
    have hcp : (p.1.card = 0 ∧ p.2.card = 2) ∨ (p.1.card = 1 ∧ p.2.card = 1) := by
      rw [form_eq_sum_mon (dGen c), conjForm_sum] at hp
      obtain ⟨r, hr, hrm⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hp)
      rw [conjForm_smul, conjForm_mon, smul_smul] at hrm
      have hrm' := Finsupp.support_smul hrm
      rw [support_mon, Finset.mem_singleton] at hrm'; subst hrm'
      rcases hInt.1 c r hr with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
      · left; exact ⟨hr2, hr1⟩
      · right; exact ⟨hr2, hr1⟩
    rcases hcp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · right; omega
    · left; omega

lemma del_add_delBar_extDeriv {n : ℕ} {dGen : Fin n → BidegForm n}
    (hInt : IsIntegrableDGA dGen) (α : BidegForm n) :
    del (extDeriv dGen) α + delBar (extDeriv dGen) α = extDeriv dGen α := by
  conv_lhs => rw [form_eq_sum_mon α, del_sum, delBar_sum, ← Finset.sum_add_distrib]
  conv_rhs => rw [form_eq_sum_mon α, extDeriv_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [del_smul, delBar_smul, extDeriv_smul, ← smul_add, del_mon, delBar_mon]
  congr 1
  ext b
  rw [Finsupp.add_apply, bidegProj_apply, bidegProj_apply]
  by_cases h0 : extDeriv dGen (mon p.1 p.2) b = 0
  · simp [h0]
  · have hb : b ∈ (extDeriv dGen (mon p.1 p.2)).support := Finsupp.mem_support_iff.mpr h0
    rcases extDeriv_mon_bideg_support hInt p.1 p.2 b hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · simp [h1, h2]

lemma del_sq_zero_of_split {n : ℕ} {d : BidegForm n → BidegForm n}
    (hsplit : ∀ α, del d α + delBar d α = d α) (hsq : ∀ α, d (d α) = 0) (α : BidegForm n) :
    del d (del d α) = 0 := by
  rw [form_eq_sum_mon α, del_sum, del_sum]
  apply Finset.sum_eq_zero
  intro p _
  rw [del_smul, del_smul]
  suffices h : del d (del d (mon p.1 p.2)) = 0 by rw [h, smul_zero]
  have h1 : d (d (mon p.1 p.2)) = 0 := hsq _
  rw [← hsplit (d (mon p.1 p.2)), ← hsplit (mon p.1 p.2), del_add, delBar_add] at h1
  have hproj := congrArg (bidegProj (p.1.card + 2) p.2.card) h1
  rw [bidegProj_zero, bidegProj_add, bidegProj_add, bidegProj_add] at hproj
  have hb0 : IsBideg p.1.card p.2.card (mon p.1 p.2) := isBideg_mon rfl rfl
  have hdd := isBideg_del d (isBideg_del d hb0)
  have hddb := isBideg_del d (isBideg_delBar d hb0)
  have hdbd := isBideg_delBar d (isBideg_del d hb0)
  have hdbdb := isBideg_delBar d (isBideg_delBar d hb0)
  rw [bidegProj_of_isBideg hdd,
      bidegProj_eq_zero_of_isBideg_ne hddb (Or.inl (by omega)),
      bidegProj_eq_zero_of_isBideg_ne hdbd (Or.inl (by omega)),
      bidegProj_eq_zero_of_isBideg_ne hdbdb (Or.inl (by omega))] at hproj
  simpa using hproj

lemma delBar_sq_zero_of_split {n : ℕ} {d : BidegForm n → BidegForm n}
    (hsplit : ∀ α, del d α + delBar d α = d α) (hsq : ∀ α, d (d α) = 0) (α : BidegForm n) :
    delBar d (delBar d α) = 0 := by
  rw [form_eq_sum_mon α, delBar_sum, delBar_sum]
  apply Finset.sum_eq_zero
  intro p _
  rw [delBar_smul, delBar_smul]
  suffices h : delBar d (delBar d (mon p.1 p.2)) = 0 by rw [h, smul_zero]
  have h1 : d (d (mon p.1 p.2)) = 0 := hsq _
  rw [← hsplit (d (mon p.1 p.2)), ← hsplit (mon p.1 p.2), del_add, delBar_add] at h1
  have hproj := congrArg (bidegProj p.1.card (p.2.card + 2)) h1
  rw [bidegProj_zero, bidegProj_add, bidegProj_add, bidegProj_add] at hproj
  have hb0 : IsBideg p.1.card p.2.card (mon p.1 p.2) := isBideg_mon rfl rfl
  have hdd := isBideg_del d (isBideg_del d hb0)
  have hddb := isBideg_del d (isBideg_delBar d hb0)
  have hdbd := isBideg_delBar d (isBideg_del d hb0)
  have hdbdb := isBideg_delBar d (isBideg_delBar d hb0)
  rw [bidegProj_eq_zero_of_isBideg_ne hdd (Or.inl (by omega)),
      bidegProj_eq_zero_of_isBideg_ne hddb (Or.inl (by omega)),
      bidegProj_eq_zero_of_isBideg_ne hdbd (Or.inl (by omega)),
      bidegProj_of_isBideg hdbdb] at hproj
  simpa using hproj

lemma del_delBar_anticomm_of_split {n : ℕ} {d : BidegForm n → BidegForm n}
    (hsplit : ∀ α, del d α + delBar d α = d α) (hsq : ∀ α, d (d α) = 0) (α : BidegForm n) :
    del d (delBar d α) + delBar d (del d α) = 0 := by
  have h1 := hsq α
  rw [← hsplit (d α), ← hsplit α, del_add, delBar_add,
      del_sq_zero_of_split hsplit hsq α, delBar_sq_zero_of_split hsplit hsq α] at h1
  simpa [add_comm] using h1

lemma del_conjForm_extDeriv {n : ℕ} {dGen : Fin n → BidegForm n}
    (hInt : IsIntegrableDGA dGen) (α : BidegForm n) :
    del (extDeriv dGen) (conjForm α) = conjForm (delBar (extDeriv dGen) α) := by
  have hDeg := isTotDeg_two_of_isIntegrable hInt
  conv_lhs => rw [form_eq_sum_mon α, conjForm_sum, del_sum]
  conv_rhs => rw [form_eq_sum_mon α, delBar_sum, conjForm_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [conjForm_smul, del_smul, delBar_smul, conjForm_smul]
  congr 1
  rw [conjForm_mon, del_smul, del_mon, delBar_mon,
      ← bidegProj_conjForm, ← extDeriv_conjForm hDeg, conjForm_mon, extDeriv_smul,
      bidegProj_smul]

lemma delBar_conjForm_extDeriv {n : ℕ} {dGen : Fin n → BidegForm n}
    (hInt : IsIntegrableDGA dGen) (α : BidegForm n) :
    delBar (extDeriv dGen) (conjForm α) = conjForm (del (extDeriv dGen) α) := by
  have h := congrArg conjForm (del_conjForm_extDeriv hInt (conjForm α))
  rw [conjForm_invol, conjForm_invol] at h
  exact h.symm

lemma del_wedge_extDeriv {n p₁ q₁ p₂ q₂ : ℕ} {dGen : Fin n → BidegForm n}
    (hInt : IsIntegrableDGA dGen) {α β : BidegForm n}
    (hα : IsBideg p₁ q₁ α) (hβ : IsBideg p₂ q₂ β) :
    del (extDeriv dGen) (wedge α β) =
      wedge (del (extDeriv dGen) α) β +
        (((-1 : ℤ) ^ (p₁ + q₁) : ℤ) : ℂ) • wedge α (del (extDeriv dGen) β) := by
  have hDeg := isTotDeg_two_of_isIntegrable hInt
  have hL := extDeriv_wedge hDeg hα.isTotDeg β
  rw [← del_add_delBar_extDeriv hInt (wedge α β),
      ← del_add_delBar_extDeriv hInt α,
      ← del_add_delBar_extDeriv hInt β,
      wedge_add_left, wedge_add_right, smul_add] at hL
  have hproj := congrArg (bidegProj (p₁ + p₂ + 1) (q₁ + q₂)) hL
  simp only [bidegProj_add, bidegProj_smul] at hproj
  have h1 : IsBideg (p₁ + p₂ + 1) (q₁ + q₂) (del (extDeriv dGen) (wedge α β)) :=
    isBideg_del _ (isBideg_wedge hα hβ)
  have h2 : IsBideg (p₁ + p₂) (q₁ + q₂ + 1) (delBar (extDeriv dGen) (wedge α β)) :=
    isBideg_delBar _ (isBideg_wedge hα hβ)
  have h3 : IsBideg (p₁ + p₂ + 1) (q₁ + q₂) (wedge (del (extDeriv dGen) α) β) := by
    have := isBideg_wedge (isBideg_del (extDeriv dGen) hα) hβ
    rwa [show p₁ + 1 + p₂ = p₁ + p₂ + 1 by omega] at this
  have h4 : IsBideg (p₁ + p₂) (q₁ + q₂ + 1) (wedge (delBar (extDeriv dGen) α) β) := by
    have := isBideg_wedge (isBideg_delBar (extDeriv dGen) hα) hβ
    rwa [show q₁ + 1 + q₂ = q₁ + q₂ + 1 by omega] at this
  have h5 : IsBideg (p₁ + p₂ + 1) (q₁ + q₂) (wedge α (del (extDeriv dGen) β)) := by
    have := isBideg_wedge hα (isBideg_del (extDeriv dGen) hβ)
    rwa [show p₁ + (p₂ + 1) = p₁ + p₂ + 1 by omega] at this
  have h6 : IsBideg (p₁ + p₂) (q₁ + q₂ + 1) (wedge α (delBar (extDeriv dGen) β)) := by
    have := isBideg_wedge hα (isBideg_delBar (extDeriv dGen) hβ)
    rwa [show q₁ + (q₂ + 1) = q₁ + q₂ + 1 by omega] at this
  rw [bidegProj_of_isBideg h1, bidegProj_eq_zero_of_isBideg_ne h2 (Or.inl (by omega)),
      bidegProj_of_isBideg h3, bidegProj_eq_zero_of_isBideg_ne h4 (Or.inl (by omega)),
      bidegProj_of_isBideg h5, bidegProj_eq_zero_of_isBideg_ne h6 (Or.inl (by omega))] at hproj
  simpa using hproj

lemma delBar_wedge_extDeriv {n p₁ q₁ p₂ q₂ : ℕ} {dGen : Fin n → BidegForm n}
    (hInt : IsIntegrableDGA dGen) {α β : BidegForm n}
    (hα : IsBideg p₁ q₁ α) (hβ : IsBideg p₂ q₂ β) :
    delBar (extDeriv dGen) (wedge α β) =
      wedge (delBar (extDeriv dGen) α) β +
        (((-1 : ℤ) ^ (p₁ + q₁) : ℤ) : ℂ) • wedge α (delBar (extDeriv dGen) β) := by
  have hDeg := isTotDeg_two_of_isIntegrable hInt
  have hL := extDeriv_wedge hDeg hα.isTotDeg β
  rw [← del_add_delBar_extDeriv hInt (wedge α β),
      ← del_add_delBar_extDeriv hInt α,
      ← del_add_delBar_extDeriv hInt β,
      wedge_add_left, wedge_add_right, smul_add] at hL
  have hproj := congrArg (bidegProj (p₁ + p₂) (q₁ + q₂ + 1)) hL
  simp only [bidegProj_add, bidegProj_smul] at hproj
  have h1 : IsBideg (p₁ + p₂ + 1) (q₁ + q₂) (del (extDeriv dGen) (wedge α β)) :=
    isBideg_del _ (isBideg_wedge hα hβ)
  have h2 : IsBideg (p₁ + p₂) (q₁ + q₂ + 1) (delBar (extDeriv dGen) (wedge α β)) :=
    isBideg_delBar _ (isBideg_wedge hα hβ)
  have h3 : IsBideg (p₁ + p₂ + 1) (q₁ + q₂) (wedge (del (extDeriv dGen) α) β) := by
    have := isBideg_wedge (isBideg_del (extDeriv dGen) hα) hβ
    rwa [show p₁ + 1 + p₂ = p₁ + p₂ + 1 by omega] at this
  have h4 : IsBideg (p₁ + p₂) (q₁ + q₂ + 1) (wedge (delBar (extDeriv dGen) α) β) := by
    have := isBideg_wedge (isBideg_delBar (extDeriv dGen) hα) hβ
    rwa [show q₁ + 1 + q₂ = q₁ + q₂ + 1 by omega] at this
  have h5 : IsBideg (p₁ + p₂ + 1) (q₁ + q₂) (wedge α (del (extDeriv dGen) β)) := by
    have := isBideg_wedge hα (isBideg_del (extDeriv dGen) hβ)
    rwa [show p₁ + (p₂ + 1) = p₁ + p₂ + 1 by omega] at this
  have h6 : IsBideg (p₁ + p₂) (q₁ + q₂ + 1) (wedge α (delBar (extDeriv dGen) β)) := by
    have := isBideg_wedge hα (isBideg_delBar (extDeriv dGen) hβ)
    rwa [show q₁ + (q₂ + 1) = q₁ + q₂ + 1 by omega] at this
  rw [bidegProj_eq_zero_of_isBideg_ne h1 (Or.inl (by omega)), bidegProj_of_isBideg h2,
      bidegProj_eq_zero_of_isBideg_ne h3 (Or.inl (by omega)), bidegProj_of_isBideg h4,
      bidegProj_eq_zero_of_isBideg_ne h5 (Or.inl (by omega)), bidegProj_of_isBideg h6] at hproj
  simpa using hproj

/-! ### Part 6: Twisted Base-Fourier Mode Complex (`twistedExtDeriv`) -/

lemma twistedExtDeriv_zero {n : ℕ} (dGen : Fin n → BidegForm n) (i₀ : Fin n)
    (wDel wDelBar : ℂ) : twistedExtDeriv dGen i₀ wDel wDelBar 0 = 0 := by
  simp [twistedExtDeriv, wedge_zero_right, extDeriv_zero]

lemma twistedExtDeriv_add {n : ℕ} (dGen : Fin n → BidegForm n) (i₀ : Fin n)
    (wDel wDelBar : ℂ) (α β : BidegForm n) :
    twistedExtDeriv dGen i₀ wDel wDelBar (α + β) =
      twistedExtDeriv dGen i₀ wDel wDelBar α + twistedExtDeriv dGen i₀ wDel wDelBar β := by
  simp only [twistedExtDeriv, wedge_add_right, extDeriv_add]
  abel

lemma twistedExtDeriv_smul {n : ℕ} (dGen : Fin n → BidegForm n) (i₀ : Fin n)
    (wDel wDelBar c : ℂ) (α : BidegForm n) :
    twistedExtDeriv dGen i₀ wDel wDelBar (c • α) =
      c • twistedExtDeriv dGen i₀ wDel wDelBar α := by
  simp only [twistedExtDeriv, wedge_smul_right, extDeriv_smul, smul_add]

lemma twistedExtDeriv_neg {n : ℕ} (dGen : Fin n → BidegForm n) (i₀ : Fin n)
    (wDel wDelBar : ℂ) (α : BidegForm n) :
    twistedExtDeriv dGen i₀ wDel wDelBar (-α) = -twistedExtDeriv dGen i₀ wDel wDelBar α := by
  rw [← neg_one_smul ℂ α, twistedExtDeriv_smul, neg_one_smul]

lemma twistedExtDeriv_sub {n : ℕ} (dGen : Fin n → BidegForm n) (i₀ : Fin n)
    (wDel wDelBar : ℂ) (α β : BidegForm n) :
    twistedExtDeriv dGen i₀ wDel wDelBar (α - β) =
      twistedExtDeriv dGen i₀ wDel wDelBar α - twistedExtDeriv dGen i₀ wDel wDelBar β := by
  rw [sub_eq_add_neg, twistedExtDeriv_add, twistedExtDeriv_neg, ← sub_eq_add_neg]

lemma twistedExtDeriv_sq_zero {n : ℕ} {dGen : Fin n → BidegForm n} {i₀ : Fin n}
    (hInt : IsIntegrableDGA dGen) (hi₀ : dGen i₀ = 0) (wDel wDelBar : ℂ) (α : BidegForm n) :
    twistedExtDeriv dGen i₀ wDel wDelBar (twistedExtDeriv dGen i₀ wDel wDelBar α) = 0 := by
  have hDeg := isTotDeg_two_of_isIntegrable hInt
  set ω : BidegForm n := wDel • gen10 i₀ + wDelBar • gen01 i₀
  have hωDeg : IsTotDeg 1 ω := by
    apply isTotDeg_add
    · exact isTotDeg_smul _ (isTotDeg_mon (I := {i₀}) (K := ∅) (by simp))
    · exact isTotDeg_smul _ (isTotDeg_mon (I := ∅) (K := {i₀}) (by simp))
  have hdω : extDeriv dGen ω = 0 := by
    simp only [ω, extDeriv_add, extDeriv_smul, extDeriv_gen10, extDeriv_gen01, hi₀,
      conjForm_zero, smul_zero, add_zero]
  have hω2 : wedge ω ω = 0 := wedge_self_of_odd hωDeg ⟨0, rfl⟩
  change wedge ω (wedge ω α + extDeriv dGen α) + extDeriv dGen (wedge ω α + extDeriv dGen α) = 0
  rw [wedge_add_right, extDeriv_add, extDeriv_sq_zero hInt, ← wedge_assoc, hω2,
      wedge_zero_left, zero_add, add_zero, extDeriv_wedge hDeg hωDeg α, hdω,
      wedge_zero_left, zero_add]
  simp

lemma del_twistedExtDeriv {n : ℕ} {dGen : Fin n → BidegForm n}
    (i₀ : Fin n) (wDel wDelBar : ℂ) (α : BidegForm n) :
    del (twistedExtDeriv dGen i₀ wDel wDelBar) α =
      wDel • wedge (gen10 i₀) α + del (extDeriv dGen) α := by
  conv_lhs => rw [form_eq_sum_mon α, del_sum]
  conv_rhs => rw [form_eq_sum_mon α, wedge_sum_right, Finset.smul_sum, del_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [del_smul, del_mon, wedge_smul_right, smul_comm wDel, del_smul, del_mon, ← smul_add]
  congr 1
  simp only [twistedExtDeriv, wedge_add_left, wedge_smul_left, bidegProj_add, bidegProj_smul]
  have h10 : IsBideg (p.1.card + 1) p.2.card (wedge (gen10 i₀) (mon p.1 p.2)) := by
    have := isBideg_wedge (isBideg_mon (p := 1) (q := 0) (I := {i₀}) (K := ∅) (by simp) (by simp))
      (isBideg_mon (I := p.1) (K := p.2) rfl rfl)
    rwa [show 1 + p.1.card = p.1.card + 1 by omega, zero_add] at this
  have h01 : IsBideg p.1.card (p.2.card + 1) (wedge (gen01 i₀) (mon p.1 p.2)) := by
    have := isBideg_wedge (isBideg_mon (p := 0) (q := 1) (I := ∅) (K := {i₀}) (by simp) (by simp))
      (isBideg_mon (I := p.1) (K := p.2) rfl rfl)
    rwa [zero_add, show 1 + p.2.card = p.2.card + 1 by omega] at this
  rw [bidegProj_of_isBideg h10, bidegProj_eq_zero_of_isBideg_ne h01 (Or.inl (by omega)),
      smul_zero, add_zero]

lemma delBar_twistedExtDeriv {n : ℕ} {dGen : Fin n → BidegForm n}
    (i₀ : Fin n) (wDel wDelBar : ℂ) (α : BidegForm n) :
    delBar (twistedExtDeriv dGen i₀ wDel wDelBar) α =
      wDelBar • wedge (gen01 i₀) α + delBar (extDeriv dGen) α := by
  conv_lhs => rw [form_eq_sum_mon α, delBar_sum]
  conv_rhs => rw [form_eq_sum_mon α, wedge_sum_right, Finset.smul_sum, delBar_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [delBar_smul, delBar_mon, wedge_smul_right, smul_comm wDelBar, delBar_smul, delBar_mon, ← smul_add]
  congr 1
  simp only [twistedExtDeriv, wedge_add_left, wedge_smul_left, bidegProj_add, bidegProj_smul]
  have h10 : IsBideg (p.1.card + 1) p.2.card (wedge (gen10 i₀) (mon p.1 p.2)) := by
    have := isBideg_wedge (isBideg_mon (p := 1) (q := 0) (I := {i₀}) (K := ∅) (by simp) (by simp))
      (isBideg_mon (I := p.1) (K := p.2) rfl rfl)
    rwa [show 1 + p.1.card = p.1.card + 1 by omega, zero_add] at this
  have h01 : IsBideg p.1.card (p.2.card + 1) (wedge (gen01 i₀) (mon p.1 p.2)) := by
    have := isBideg_wedge (isBideg_mon (p := 0) (q := 1) (I := ∅) (K := {i₀}) (by simp) (by simp))
      (isBideg_mon (I := p.1) (K := p.2) rfl rfl)
    rwa [zero_add, show 1 + p.2.card = p.2.card + 1 by omega] at this
  rw [bidegProj_eq_zero_of_isBideg_ne h10 (Or.inl (by omega)), bidegProj_of_isBideg h01,
      smul_zero, zero_add]

lemma del_add_delBar_twistedExtDeriv {n : ℕ} {dGen : Fin n → BidegForm n}
    (hInt : IsIntegrableDGA dGen) (i₀ : Fin n) (wDel wDelBar : ℂ) (α : BidegForm n) :
    del (twistedExtDeriv dGen i₀ wDel wDelBar) α +
      delBar (twistedExtDeriv dGen i₀ wDel wDelBar) α =
    twistedExtDeriv dGen i₀ wDel wDelBar α := by
  rw [del_twistedExtDeriv, delBar_twistedExtDeriv]
  have hsplit := del_add_delBar_extDeriv hInt α
  simp only [twistedExtDeriv, wedge_add_left, wedge_smul_left]
  calc wDel • wedge (gen10 i₀) α + del (extDeriv dGen) α +
        (wDelBar • wedge (gen01 i₀) α + delBar (extDeriv dGen) α)
      = (wDel • wedge (gen10 i₀) α + wDelBar • wedge (gen01 i₀) α) +
        (del (extDeriv dGen) α + delBar (extDeriv dGen) α) := by abel
    _ = (wDel • wedge (gen10 i₀) α + wDelBar • wedge (gen01 i₀) α) + extDeriv dGen α := by
        rw [hsplit]

/-! ### Part 7: Canonical `BoundedDoubleComplex` and `StokesStructure` on `BidegForm n` -/

/-- Canonical `BoundedDoubleComplex n` associated to any integrable complex Lie DGA `dGen`. -/
noncomputable abbrev toBoundedDoubleComplex {n : ℕ} {dGen : Fin n → BidegForm n}
    (hInt : IsIntegrableDGA dGen) : BoundedDoubleComplex n where
  Space := BidegForm n
  bideg := SubspaceBideg n
  bideg_zero_gt := by
    intro p q hgt
    rw [Submodule.eq_bot_iff]
    intro α hα
    ext b
    by_contra hne
    have hmem : b ∈ α.support := Finsupp.mem_support_iff.mpr hne
    obtain ⟨hp, hq⟩ := hα b hmem
    have hb1 : b.1.card ≤ n := by simpa using Finset.card_le_univ b.1
    have hb2 : b.2.card ≤ n := by simpa using Finset.card_le_univ b.2
    omega
  del :=
    { toFun := del (extDeriv dGen)
      map_add' := del_add _
      map_smul' := fun c α => by simpa using del_smul (extDeriv dGen) c α }
  delBar :=
    { toFun := delBar (extDeriv dGen)
      map_add' := delBar_add _
      map_smul' := fun c α => by simpa using delBar_smul (extDeriv dGen) c α }
  del_maps := fun _ _ _ hα => isBideg_del _ hα
  delBar_maps := fun _ _ _ hα => isBideg_delBar _ hα
  del_sq := del_sq_zero_of_split (del_add_delBar_extDeriv hInt) (extDeriv_sq_zero hInt)
  delBar_sq := delBar_sq_zero_of_split (del_add_delBar_extDeriv hInt) (extDeriv_sq_zero hInt)
  anticomm := del_delBar_anticomm_of_split (del_add_delBar_extDeriv hInt) (extDeriv_sq_zero hInt)

lemma toBoundedDoubleComplex_d {n : ℕ} {dGen : Fin n → BidegForm n}
    (hInt : IsIntegrableDGA dGen) (α : BidegForm n) :
    (toBoundedDoubleComplex hInt).d α = extDeriv dGen α :=
  del_add_delBar_extDeriv hInt α

/-- Submodule of `BidegForm n` consisting of forms in `InHodgeFilt p k`. -/
def SubspaceHodgeFilt (n p k : ℕ) : Submodule ℂ (BidegForm n) where
  carrier := {α | InHodgeFilt p k α}
  add_mem' := fun ha hb => inHodgeFilt_add ha hb
  zero_mem' := inHodgeFilt_zero
  smul_mem' := fun c _ ha => inHodgeFilt_smul c ha

lemma mem_hodgeFilt_toBoundedDoubleComplex_iff {n p k : ℕ} {dGen : Fin n → BidegForm n}
    (hInt : IsIntegrableDGA dGen) (α : BidegForm n) :
    α ∈ (toBoundedDoubleComplex hInt).hodgeFilt p k ↔ InHodgeFilt p k α := by
  have hle : (toBoundedDoubleComplex hInt).hodgeFilt p k ≤ SubspaceHodgeFilt n p k := by
    refine iSup_le ?_
    rintro ⟨a, ha1, ha2⟩ x hx
    have hxb : IsBideg a (k - a) x := hx
    have hf := hxb.inHodgeFilt ha1
    have hsum : a + (k - a) = k := by omega
    rwa [hsum] at hf
  constructor
  · intro h; exact hle h
  · intro hα
    rw [eq_sum_bidegProj_of_inHodgeFilt hα]
    apply Submodule.sum_mem
    intro a ha
    have ha' := Finset.mem_Icc.mp ha
    exact Submodule.mem_iSup_of_mem ⟨a, ha'⟩ (isBideg_bidegProj α)

/-- Canonical `StokesStructure` on `toBoundedDoubleComplex hInt` for any unimodular integrable DGA. -/
noncomputable def toStokesStructure {n : ℕ} {dGen : Fin n → BidegForm n}
    (hInt : IsIntegrableDGA dGen) (hUni : IsUnimodularDGA dGen) :
    BoundedDoubleComplex.StokesStructure (toBoundedDoubleComplex hInt) where
  mul :=
    { toFun := fun (α : BidegForm n) =>
        { toFun := fun (β : BidegForm n) => wedge α β
          map_add' := fun β₁ β₂ => wedge_add_right α β₁ β₂
          map_smul' := fun c β => wedge_smul_right c α β }
      map_add' := fun α₁ α₂ => LinearMap.ext fun β => wedge_add_left α₁ α₂ β
      map_smul' := fun c α => LinearMap.ext fun β => wedge_smul_left c α β }
  mul_bideg := fun _ _ _ _ _ hx _ hy => isBideg_wedge hx hy
  leibniz := fun k (x : BidegForm n) hx (y : BidegForm n) => by
    have hx' : IsTotDeg k x := ((mem_hodgeFilt_toBoundedDoubleComplex_iff hInt x).mp hx).isTotDeg
    change (toBoundedDoubleComplex hInt).d (wedge x y) =
      wedge ((toBoundedDoubleComplex hInt).d x) y +
        ((-1 : ℂ) ^ k) • wedge x ((toBoundedDoubleComplex hInt).d y)
    rw [toBoundedDoubleComplex_d, toBoundedDoubleComplex_d, toBoundedDoubleComplex_d]
    have hL := extDeriv_wedge (isTotDeg_two_of_isIntegrable hInt) hx' y
    simpa using hL
  integral :=
    { toFun := fun (α : BidegForm n) => topCoeff α
      map_add' := fun (α β : BidegForm n) => Finsupp.add_apply α β (Finset.univ, Finset.univ)
      map_smul' := fun c (α : BidegForm n) => Finsupp.smul_apply c α (Finset.univ, Finset.univ) }
  stokes := fun (α : BidegForm n) hα => by
    have hα' : IsTotDeg (2 * n - 1) α :=
      ((mem_hodgeFilt_toBoundedDoubleComplex_iff hInt α).mp hα).isTotDeg
    change topCoeff ((toBoundedDoubleComplex hInt).d α) = 0
    rw [toBoundedDoubleComplex_d]
    exact hUni α hα'

end StelzigBetti
end

