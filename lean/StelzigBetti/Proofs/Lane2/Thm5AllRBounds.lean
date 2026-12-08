/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import StelzigBetti.Defs.Constructions
public import StelzigBetti.Proofs.Core.ExteriorAlgebraProps

/-!
# Theorem 5 (`thm:all-r`): All-Page Edge Upper Bounds (`S_{n(r)}` & 2-Step `B_{t+3}`)

Proves `thm_5_all_r_edge_bounds_proof` unconditionally:
- **Part (A):** For every `k : ℕ` (`r = k + 2 ≥ 2`), `dGenS k` on `S_{n(r)}` is integrable and
  satisfies `d_{k+2} : E_{k+2}^{0, k+1} → E_{k+2}^{k+2, 0} ≠ 0`, via the diagonal `θ`-basis
  differential `dGenSTheta k`, the exact unitriangular shear automorphism `shearS`/`shearSInv`,
  and the elementary weight-sum nonvanishing `Δ_S ≠ 0` and `C_k > 0`.
- **Part (B):** For every `t : ℕ` (`r = t + 3 ≥ 3`), `dGenB t` on `B_{t+3}` (complex dimension
  `3t + 7 = 3r - 2`) is integrable, `2`-step nilpotent with Gaussian-integer structure constants,
  and satisfies `d_{t+3} : E_{t+3}^{0, t+2} → E_{t+3}^{t+3, 0} ≠ 0`, via the exact telescoping
  staircase `β_0, …, β_{t+2}` and forward coefficient induction on `η_0, …, η_{t+2}`.
-/

@[expose] public section

namespace StelzigBetti

/-! ### Shared Helpers for `w10`, `w11`, `w01_10` and Top-Edge `InHodgeFilt` -/

private lemma isBideg_w10 {n : ℕ} (i j : Fin n) : IsBideg 2 0 (w10 i j) := by
  unfold w10 gen10
  have h := isBideg_wedge (p₁ := 1) (q₁ := 0) (p₂ := 1) (q₂ := 0)
    (isBideg_mon (I := {i}) (K := ∅) (by simp) (by simp))
    (isBideg_mon (I := {j}) (K := ∅) (by simp) (by simp))
  simpa using h

private lemma isBideg_w11 {n : ℕ} (i j : Fin n) : IsBideg 1 1 (w11 i j) := by
  unfold w11 gen10 gen01
  have h := isBideg_wedge (p₁ := 1) (q₁ := 0) (p₂ := 0) (q₂ := 1)
    (isBideg_mon (I := {i}) (K := ∅) (by simp) (by simp))
    (isBideg_mon (I := ∅) (K := {j}) (by simp) (by simp))
  simpa using h

private lemma isBideg_w01_10 {n : ℕ} (i j : Fin n) : IsBideg 1 1 (w01_10 i j) := by
  unfold w01_10 gen01 gen10
  have h := isBideg_wedge (p₁ := 0) (q₁ := 1) (p₂ := 1) (q₂ := 0)
    (isBideg_mon (I := ∅) (K := {i}) (by simp) (by simp))
    (isBideg_mon (I := {j}) (K := ∅) (by simp) (by simp))
  simpa using h

private lemma inHodgeFilt_gt_eq_zero {n p k : ℕ} (hgt : k < p) {γ : BidegForm n}
    (hγ : InHodgeFilt p k γ) : γ = 0 := by
  ext b
  by_contra hne
  have hb : b ∈ γ.support := Finsupp.mem_support_iff.mpr hne
  obtain ⟨hp, htot⟩ := hγ b hb
  omega

private lemma support_w10_subset {n : ℕ} (i j : Fin n) (b : BidegBasis n)
    (hb : b ∈ (w10 i j).support) : b.1 = {i, j} ∧ b.2 = ∅ := by
  unfold w10 gen10 at hb
  rw [wedge_mon, wedgeBasis_eq_smul_mon] at hb
  split_ifs at hb with h
  · have h' := Finsupp.support_smul hb
    rw [support_mon, Finset.mem_singleton] at h'
    subst h'
    simp [Finset.singleton_union]
  · simp at hb

private lemma support_w11_subset {n : ℕ} (i j : Fin n) (b : BidegBasis n)
    (hb : b ∈ (w11 i j).support) : b.1 = {i} ∧ b.2 = {j} := by
  unfold w11 gen10 gen01 at hb
  rw [wedge_mon, wedgeBasis_eq_smul_mon] at hb
  split_ifs at hb with h
  · have h' := Finsupp.support_smul hb
    rw [support_mon, Finset.mem_singleton] at h'
    subst h'
    simp
  · simp at hb

private lemma w10_eq_mon_of_lt {n : ℕ} {i j : Fin n} (hlt : i < j) :
    w10 i j = mon {i, j} ∅ := by
  unfold w10
  have hni : i ∉ ({j} : Finset (Fin n)) := by simp [ne_of_lt hlt]
  change wedge (gen10 i) (mon {j} ∅) = mon {i, j} ∅
  rw [wedge_gen10_mon_of_notMem hni]
  have hpos : posIn i ({j} : Finset (Fin n)) = 0 := by
    unfold posIn
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact not_lt.mpr (le_of_lt hlt)
  simp [hpos]

private lemma w11_eq_mon {n : ℕ} (i j : Fin n) :
    w11 i j = mon {i} {j} := by
  unfold w11 gen10 gen01
  rw [wedge_mon, wedgeBasis_eq_smul_mon]
  simp [wedgeSign_empty_left, wedgeSign_empty_right]

/-! ### Part (A): All-Page Unimodular Solvmanifolds `S_{n(r)}` (`dGenS k`) -/

section PartA

private lemma goldenT0_pos : 0 < goldenT0 := by
  unfold goldenT0 goldenLambda
  apply Real.log_pos
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private lemma goldenT0_ne_zero : (goldenT0 : ℂ) ≠ 0 := by
  exact_mod_cast ne_of_gt goldenT0_pos

private def weightSaInt (k j : ℕ) : ℤ := weightS k j

private def weightSbInt (k j : ℕ) : ℤ :=
  if (k + 1) % 2 = 0 ∧ j = k then -weightS k (k + 1) else weightS k j

private lemma weightSa_eq (k j : ℕ) :
    weightSa k j = (weightSaInt k j : ℝ) * goldenT0 := rfl

private lemma weightSb_eq (k j : ℕ) :
    weightSb k j = (weightSbInt k j : ℝ) * goldenT0 := by
  unfold weightSb weightSbInt
  split_ifs <;> simp

private def deltaInt (k : ℕ) (S : Finset (Fin (k + 1))) : ℤ :=
  Finset.univ.sum fun j : Fin (k + 1) =>
    if j ∈ S then weightSbInt k j.val else -weightSaInt k j.val

private noncomputable def deltaReal (k : ℕ) (S : Finset (Fin (k + 1))) : ℝ :=
  (deltaInt k S : ℝ) * goldenT0

private lemma sum_two_pow_lt (k : ℕ) :
    ((Finset.range k).sum fun j => (2 : ℤ) ^ j) = (2 : ℤ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma deltaInt_sum_lt (k : ℕ) (S : Finset (Fin (k + 1))) :
    let M : ℤ := (2 : ℤ) ^ (k + 2)
    let A : ℤ := ((Finset.univ.filter fun j : Fin (k + 1) => j.val < k ∧ j ∈ S).sum
      fun j => (2 : ℤ) ^ j.val)
    (Finset.univ.filter fun j : Fin (k + 1) => j.val < k).sum
        (fun j : Fin (k + 1) => if j ∈ S then weightSbInt k j.val else -weightSaInt k j.val) =
      M * (2 * A - ((2 : ℤ) ^ k - 1)) := by
  intro M A
  have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j.val < k),
      (if j ∈ S then weightSbInt k j.val else -weightSaInt k j.val) =
        (if j ∈ S then 2 * (M * (2 : ℤ) ^ j.val) else 0) - M * (2 : ℤ) ^ j.val := by
    intro j hj
    have hlt : j.val < k := (Finset.mem_filter.mp hj).2
    have hne : j.val ≠ k := ne_of_lt hlt
    have ha : weightSaInt k j.val = M * (2 : ℤ) ^ j.val := by
      simp [weightSaInt, weightS, hlt, M]
    have hb : weightSbInt k j.val = M * (2 : ℤ) ^ j.val := by
      simp [weightSbInt, hne, weightS, hlt, M]
    by_cases hmem : j ∈ S
    · rw [ite_eq_left hmem, ite_eq_left hmem, hb]; ring
    · rw [ite_eq_right hmem, ite_eq_right hmem, ha]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have h1 : ((Finset.univ.filter fun j : Fin (k + 1) => j.val < k).sum
      fun j => if j ∈ S then 2 * (M * (2 : ℤ) ^ j.val) else 0) = M * (2 * A) := by
    rw [← Finset.sum_filter, Finset.filter_filter]
    have : (Finset.univ.filter fun j : Fin (k + 1) => j.val < k ∧ j ∈ S).sum
        (fun j => 2 * (M * (2 : ℤ) ^ j.val)) =
        (2 * M) * (Finset.univ.filter fun j : Fin (k + 1) => j.val < k ∧ j ∈ S).sum
          (fun j => (2 : ℤ) ^ j.val) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [this]; dsimp only [A]; ring
  have h2 : ((Finset.univ.filter fun j : Fin (k + 1) => j.val < k).sum
      fun j => M * (2 : ℤ) ^ j.val) = M * ((2 : ℤ) ^ k - 1) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [← sum_two_pow_lt k]
    apply Finset.sum_bij (fun (j : Fin (k + 1)) _ => j.val)
    · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro a _ b _ hab; exact Fin.ext hab
    · intro m hm
      have hmlt : m < k := Finset.mem_range.mp hm
      exact ⟨⟨m, by omega⟩, by simp [hmlt], rfl⟩
    · intro j _; rfl
  rw [h1, h2]; ring

private lemma deltaInt_split_last (k : ℕ) (S : Finset (Fin (k + 1))) :
    deltaInt k S =
      ((Finset.univ.filter fun j : Fin (k + 1) => j.val < k).sum
        fun j : Fin (k + 1) => if j ∈ S then weightSbInt k j.val else -weightSaInt k j.val) +
      (if (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∈ S then weightSbInt k k else -weightSaInt k k) := by
  unfold deltaInt
  have huniv : (Finset.univ : Finset (Fin (k + 1))) =
      insert ⟨k, Nat.lt_succ_self k⟩ (Finset.univ.filter fun j : Fin (k + 1) => j.val < k) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    by_cases h : j.val = k
    · left; exact Fin.ext h
    · right; omega
  have hnotmem : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∉
      Finset.univ.filter (fun j : Fin (k + 1) => j.val < k) := by simp
  conv_lhs => rw [huniv, Finset.sum_insert hnotmem]
  ring

private lemma subset_A_bounds (k : ℕ) (S : Finset (Fin (k + 1))) :
    let A : ℤ := ((Finset.univ.filter fun j : Fin (k + 1) => j.val < k ∧ j ∈ S).sum
      fun j => (2 : ℤ) ^ j.val)
    0 ≤ A ∧ A ≤ (2 : ℤ) ^ k - 1 ∧
    ((∃ j : Fin (k + 1), j.val < k ∧ j ∈ S) → 1 ≤ A) ∧
    ((∃ j : Fin (k + 1), j.val < k ∧ j ∉ S) → A ≤ (2 : ℤ) ^ k - 2) := by
  intro A
  have hnonneg : ∀ j : Fin (k + 1), (0 : ℤ) ≤ (2 : ℤ) ^ j.val := fun j => by positivity
  have hge1 : ∀ j : Fin (k + 1), (1 : ℤ) ≤ (2 : ℤ) ^ j.val := fun j =>
    one_le_pow₀ (by norm_num)
  have hsub : (Finset.univ.filter fun j : Fin (k + 1) => j.val < k ∧ j ∈ S) ⊆
      (Finset.univ.filter fun j : Fin (k + 1) => j.val < k) := by
    intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.1
  have htot : ((Finset.univ.filter fun j : Fin (k + 1) => j.val < k).sum
      fun j => (2 : ℤ) ^ j.val) = (2 : ℤ) ^ k - 1 := by
    rw [← sum_two_pow_lt k]
    apply Finset.sum_bij (fun (j : Fin (k + 1)) _ => j.val)
    · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro a _ b _ hab; exact Fin.ext hab
    · intro m hm
      have hmlt : m < k := Finset.mem_range.mp hm
      exact ⟨⟨m, by omega⟩, by simp [hmlt], rfl⟩
    · intro j _; rfl
  refine ⟨Finset.sum_nonneg fun j _ => hnonneg j, ?_, ?_, ?_⟩
  · rw [← htot]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hnonneg j
  · rintro ⟨j₀, hjlt, hjS⟩
    have hmem : j₀ ∈ Finset.univ.filter (fun j : Fin (k + 1) => j.val < k ∧ j ∈ S) := by
      simp [hjlt, hjS]
    have hle := Finset.single_le_sum (f := fun j : Fin (k + 1) => (2 : ℤ) ^ j.val)
      (fun j _ => hnonneg j) hmem
    linarith [hge1 j₀]
  · rintro ⟨j₀, hjlt, hjS⟩
    have hmem : j₀ ∈ (Finset.univ.filter fun j : Fin (k + 1) => j.val < k) \
        (Finset.univ.filter fun j : Fin (k + 1) => j.val < k ∧ j ∈ S) := by
      simp [hjlt, hjS]
    have hsum_sdiff := Finset.sum_sdiff hsub (f := fun j : Fin (k + 1) => (2 : ℤ) ^ j.val)
    rw [htot] at hsum_sdiff
    have hle := Finset.single_le_sum (f := fun j : Fin (k + 1) => (2 : ℤ) ^ j.val)
      (fun j _ => hnonneg j) hmem
    linarith [hge1 j₀]

private lemma deltaInt_last_S0 (k : ℕ) (hodd : (k + 1) % 2 = 1) :
    deltaInt k ({⟨k, Nat.lt_succ_self k⟩} : Finset (Fin (k + 1))) = 1 := by
  rw [deltaInt_split_last, deltaInt_sum_lt]
  have hA : ((Finset.univ.filter fun j : Fin (k + 1) =>
      j.val < k ∧ j ∈ ({⟨k, Nat.lt_succ_self k⟩} : Finset (Fin (k + 1)))).sum
      fun j => (2 : ℤ) ^ j.val) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and] at hj
    have := congrArg Fin.val hj.2
    dsimp only at this
    omega
  rw [hA]
  have hmem : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∈
      ({⟨k, Nat.lt_succ_self k⟩} : Finset (Fin (k + 1))) := Finset.mem_singleton_self _
  have hb : weightSbInt k k = (2 : ℤ) ^ (k + 2) * ((2 : ℤ) ^ k - 1) + 1 := by
    simp [weightSbInt, hodd, weightS]
  rw [ite_eq_left hmem, hb]
  ring

private lemma deltaInt_S1 (k : ℕ) :
    deltaInt k (Finset.univ.erase ⟨k, Nat.lt_succ_self k⟩) = -1 := by
  rw [deltaInt_split_last, deltaInt_sum_lt]
  have hA : ((Finset.univ.filter fun j : Fin (k + 1) =>
      j.val < k ∧ j ∈ Finset.univ.erase (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))).sum
      fun j => (2 : ℤ) ^ j.val) = (2 : ℤ) ^ k - 1 := by
    rw [← sum_two_pow_lt k]
    apply Finset.sum_bij (fun (j : Fin (k + 1)) _ => j.val)
    · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2.1
    · intro a _ b _ hab; exact Fin.ext hab
    · intro m hm
      have hmlt : m < k := Finset.mem_range.mp hm
      refine ⟨⟨m, by omega⟩, ?_, rfl⟩
      simp [hmlt, Fin.ext_iff, ne_of_lt hmlt]
    · intro j _; rfl
  rw [hA]
  have hnmem : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∉
      Finset.univ.erase (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) := Finset.notMem_erase _ _
  have ha : weightSaInt k k = (2 : ℤ) ^ (k + 2) * ((2 : ℤ) ^ k - 1) + 1 := by
    simp [weightSaInt, weightS]
  rw [ite_eq_right hnmem, ha]
  ring

private lemma deltaInt_large_odd (k : ℕ) (hodd : (k + 1) % 2 = 1) (S : Finset (Fin (k + 1)))
    (h0 : S ≠ {⟨k, Nat.lt_succ_self k⟩})
    (h1 : S ≠ Finset.univ.erase ⟨k, Nat.lt_succ_self k⟩) :
    (2 : ℤ) ^ (k + 3) + 1 ≤ |deltaInt k S| := by
  rw [deltaInt_split_last, deltaInt_sum_lt]
  set M : ℤ := (2 : ℤ) ^ (k + 2)
  set A : ℤ := ((Finset.univ.filter fun j : Fin (k + 1) => j.val < k ∧ j ∈ S).sum
    fun j => (2 : ℤ) ^ j.val)
  obtain ⟨hA0, hAmax, hApos, hAlt⟩ := subset_A_bounds k S
  have h2M : 2 * M = (2 : ℤ) ^ (k + 3) := by
    dsimp only [M]; rw [pow_succ]; ring
  have hMpos : 0 < M := by positivity
  by_cases hk : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∈ S
  · have hex : ∃ j : Fin (k + 1), j.val < k ∧ j ∈ S := by
      by_contra hall
      push Not at hall
      apply h0; ext j
      simp only [Finset.mem_singleton]
      constructor
      · intro hjS
        by_contra hne
        have hlt : j.val < k := by
          have : j.val ≠ k := fun heq => hne (Fin.ext heq)
          omega
        exact hall j hlt hjS
      · rintro rfl; exact hk
    have hA1 : 1 ≤ A := hApos hex
    have hb : weightSbInt k k = M * ((2 : ℤ) ^ k - 1) + 1 := by
      simp [weightSbInt, hodd, weightS, M]
    rw [ite_eq_left hk, hb]
    have hval : M * (2 * A - ((2 : ℤ) ^ k - 1)) + (M * ((2 : ℤ) ^ k - 1) + 1) =
        2 * M * A + 1 := by ring
    rw [hval, abs_of_nonneg (by nlinarith)]
    nlinarith
  · have hex : ∃ j : Fin (k + 1), j.val < k ∧ j ∉ S := by
      by_contra hall
      push Not at hall
      apply h1; ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hjS heq; subst heq; exact hk hjS
      · intro hne
        have hlt : j.val < k := by
          have : j.val ≠ k := fun heq => hne (Fin.ext heq)
          omega
        exact hall j hlt
    have hA2 : A ≤ (2 : ℤ) ^ k - 2 := hAlt hex
    have ha : weightSaInt k k = M * ((2 : ℤ) ^ k - 1) + 1 := by
      simp [weightSaInt, weightS, M]
    rw [ite_eq_right hk, ha]
    have hval : M * (2 * A - ((2 : ℤ) ^ k - 1)) + -(M * ((2 : ℤ) ^ k - 1) + 1) =
        -(2 * M * (((2 : ℤ) ^ k - 1) - A) + 1) := by ring
    rw [hval, abs_neg, abs_of_nonneg (by nlinarith)]
    nlinarith

private lemma deltaInt_large_even (k : ℕ) (heven : (k + 1) % 2 = 0) (S : Finset (Fin (k + 1)))
    (h1 : S ≠ Finset.univ.erase ⟨k, Nat.lt_succ_self k⟩) :
    (2 : ℤ) ^ (k + 3) + 1 ≤ |deltaInt k S| := by
  rw [deltaInt_split_last, deltaInt_sum_lt]
  set M : ℤ := (2 : ℤ) ^ (k + 2)
  set A : ℤ := ((Finset.univ.filter fun j : Fin (k + 1) => j.val < k ∧ j ∈ S).sum
    fun j => (2 : ℤ) ^ j.val)
  obtain ⟨hA0, hAmax, _, hAlt⟩ := subset_A_bounds k S
  have h2M : 2 * M = (2 : ℤ) ^ (k + 3) := by
    dsimp only [M]; rw [pow_succ]; ring
  have hMpos : 0 < M := by positivity
  have h2kpos : (1 : ℤ) ≤ (2 : ℤ) ^ k := one_le_pow₀ (by norm_num)
  by_cases hk : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∈ S
  · have hb : weightSbInt k k = -(4 * M * (2 : ℤ) ^ k) := by
      simp [weightSbInt, heven, weightS, M]
    rw [ite_eq_left hk, hb]
    have hle : M * (2 * A - ((2 : ℤ) ^ k - 1)) + -(4 * M * (2 : ℤ) ^ k) ≤ -(2 * M + 1) := by
      have h1' : 2 * A - ((2 : ℤ) ^ k - 1) ≤ (2 : ℤ) ^ k - 1 := by linarith
      have h2' : M * (2 * A - ((2 : ℤ) ^ k - 1)) ≤ M * ((2 : ℤ) ^ k - 1) :=
        mul_le_mul_of_nonneg_left h1' (le_of_lt hMpos)
      have hMge : 4 ≤ M := by
        dsimp only [M]
        have : (2 : ℤ) ^ 2 ≤ (2 : ℤ) ^ (k + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      nlinarith
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hex : ∃ j : Fin (k + 1), j.val < k ∧ j ∉ S := by
      by_contra hall
      push Not at hall
      apply h1; ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hjS heq; subst heq; exact hk hjS
      · intro hne
        have hlt : j.val < k := by
          have : j.val ≠ k := fun heq => hne (Fin.ext heq)
          omega
        exact hall j hlt
    have hA2 : A ≤ (2 : ℤ) ^ k - 2 := hAlt hex
    have ha : weightSaInt k k = M * ((2 : ℤ) ^ k - 1) + 1 := by
      simp [weightSaInt, weightS, M]
    rw [ite_eq_right hk, ha]
    have hval : M * (2 * A - ((2 : ℤ) ^ k - 1)) + -(M * ((2 : ℤ) ^ k - 1) + 1) =
        -(2 * M * (((2 : ℤ) ^ k - 1) - A) + 1) := by ring
    rw [hval, abs_neg, abs_of_nonneg (by nlinarith)]
    nlinarith

private lemma deltaInt_ne_zero (k : ℕ) (S : Finset (Fin (k + 1))) : deltaInt k S ≠ 0 := by
  by_cases hodd : (k + 1) % 2 = 1
  · by_cases h0 : S = {⟨k, Nat.lt_succ_self k⟩}
    · rw [h0, deltaInt_last_S0 k hodd]; norm_num
    · by_cases h1 : S = Finset.univ.erase ⟨k, Nat.lt_succ_self k⟩
      · rw [h1, deltaInt_S1 k]; norm_num
      · have h := deltaInt_large_odd k hodd S h0 h1
        have hpos : (0 : ℤ) < (2 : ℤ) ^ (k + 3) + 1 := by positivity
        intro hz; rw [hz, abs_zero] at h; linarith
  · have heven : (k + 1) % 2 = 0 := by omega
    by_cases h1 : S = Finset.univ.erase ⟨k, Nat.lt_succ_self k⟩
    · rw [h1, deltaInt_S1 k]; norm_num
    · have h := deltaInt_large_even k heven S h1
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (k + 3) + 1 := by positivity
      intro hz; rw [hz, abs_zero] at h; linarith

private lemma deltaReal_ne_zero (k : ℕ) (S : Finset (Fin (k + 1))) :
    (deltaReal k S : ℂ) ≠ 0 := by
  unfold deltaReal
  rw [Complex.ofReal_mul]
  apply mul_ne_zero
  · exact_mod_cast deltaInt_ne_zero k S
  · exact goldenT0_ne_zero

private noncomputable def cSumInt (k : ℕ) : ℝ :=
  Finset.univ.sum fun S : Finset (Fin (k + 1)) =>
    ((-1 : ℝ) ^ (k + 1 - S.card)) / (deltaInt k S : ℝ)

private lemma cSumInt_pos (k : ℕ) : 0 < cSumInt k := by
  unfold cSumInt
  set S0 : Finset (Fin (k + 1)) := {⟨k, Nat.lt_succ_self k⟩}
  set S1 : Finset (Fin (k + 1)) := Finset.univ.erase ⟨k, Nat.lt_succ_self k⟩
  have hS1_card : S1.card = k := by simp [S1]
  have hS1_term : ((-1 : ℝ) ^ (k + 1 - S1.card)) / (deltaInt k S1 : ℝ) = 1 := by
    rw [hS1_card, deltaInt_S1 k]
    have hsub : k + 1 - k = 1 := by omega
    rw [hsub]
    norm_num
  have hbound_rest : ∀ (T : Finset (Finset (Fin (k + 1)))),
      (∀ S ∈ T, (2 : ℤ) ^ (k + 3) + 1 ≤ |deltaInt k S|) →
      |(T.sum fun S => ((-1 : ℝ) ^ (k + 1 - S.card)) / (deltaInt k S : ℝ))| ≤ 1 / 4 := by
    intro T hT
    have hle1 : |(T.sum fun S => ((-1 : ℝ) ^ (k + 1 - S.card)) / (deltaInt k S : ℝ))| ≤
        T.sum fun S => |((-1 : ℝ) ^ (k + 1 - S.card)) / (deltaInt k S : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    have hle2 : (T.sum fun S => |((-1 : ℝ) ^ (k + 1 - S.card)) / (deltaInt k S : ℝ)|) ≤
        T.sum fun _ => (1 : ℝ) / ((2 : ℝ) ^ (k + 3)) := by
      apply Finset.sum_le_sum
      intro S hS
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow]
      have hd : ((2 : ℝ) ^ (k + 3)) ≤ |(deltaInt k S : ℝ)| := by
        have h' := hT S hS
        have h'' : ((2 : ℝ) ^ (k + 3)) < |(deltaInt k S : ℝ)| := by
          exact_mod_cast (by linarith : (2 : ℤ) ^ (k + 3) < |deltaInt k S|)
        linarith
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (k + 3) := by positivity
      exact one_div_le_one_div_of_le hpos2 hd
    have hcard : (T.card : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      have h1 : T.card ≤ Fintype.card (Finset (Fin (k + 1))) := Finset.card_le_univ T
      rw [Fintype.card_finset, Fintype.card_fin] at h1
      exact_mod_cast h1
    have h3 : (T.sum fun _ => (1 : ℝ) / ((2 : ℝ) ^ (k + 3))) =
        (T.card : ℝ) / ((2 : ℝ) ^ (k + 3)) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have h4 : (T.card : ℝ) / ((2 : ℝ) ^ (k + 3)) ≤ 1 / 4 := by
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (k + 3) := by positivity
      rw [div_le_iff₀ hpos2]
      have hpow : (2 : ℝ) ^ (k + 3) = 4 * (2 : ℝ) ^ (k + 1) := by
        rw [show k + 3 = (k + 1) + 2 by omega, pow_add]; ring
      linarith
    linarith
  by_cases hodd : (k + 1) % 2 = 1
  · have hne01 : S0 ≠ S1 := by
      intro heq
      have : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∈ S1 := heq ▸ Finset.mem_singleton_self _
      exact Finset.notMem_erase _ _ this
    have hS0_term : ((-1 : ℝ) ^ (k + 1 - S0.card)) / (deltaInt k S0 : ℝ) = 1 := by
      have hcard0 : S0.card = 1 := Finset.card_singleton _
      rw [hcard0, deltaInt_last_S0 k hodd]
      have hev : Even (k + 1 - 1) := by rw [Nat.even_iff]; omega
      rw [Even.neg_one_pow hev]; norm_num
    set T := (Finset.univ.erase S0).erase S1
    have hdecomp : (Finset.univ.sum fun S : Finset (Fin (k + 1)) =>
        ((-1 : ℝ) ^ (k + 1 - S.card)) / (deltaInt k S : ℝ)) =
        1 + 1 + (T.sum fun S => ((-1 : ℝ) ^ (k + 1 - S.card)) / (deltaInt k S : ℝ)) := by
      have h1' := Finset.add_sum_erase Finset.univ
        (fun S : Finset (Fin (k + 1)) => ((-1 : ℝ) ^ (k + 1 - S.card)) / (deltaInt k S : ℝ))
        (Finset.mem_univ S0)
      have hS1mem : S1 ∈ Finset.univ.erase S0 :=
        Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ S1⟩
      have h2' := Finset.add_sum_erase (Finset.univ.erase S0)
        (fun S : Finset (Fin (k + 1)) => ((-1 : ℝ) ^ (k + 1 - S.card)) / (deltaInt k S : ℝ))
        hS1mem
      rw [← h1', ← h2', hS0_term, hS1_term]; ring
    rw [hdecomp]
    have hrest := hbound_rest T fun S hS => by
      have hS' := Finset.mem_erase.mp hS
      have hS'' := Finset.mem_erase.mp hS'.2
      exact deltaInt_large_odd k hodd S hS''.1 hS'.1
    linarith [(abs_le.mp hrest).1]
  · have heven : (k + 1) % 2 = 0 := by omega
    set T := Finset.univ.erase S1
    have hdecomp : (Finset.univ.sum fun S : Finset (Fin (k + 1)) =>
        ((-1 : ℝ) ^ (k + 1 - S.card)) / (deltaInt k S : ℝ)) =
        1 + (T.sum fun S => ((-1 : ℝ) ^ (k + 1 - S.card)) / (deltaInt k S : ℝ)) := by
      have h1' := Finset.add_sum_erase Finset.univ
        (fun S : Finset (Fin (k + 1)) => ((-1 : ℝ) ^ (k + 1 - S.card)) / (deltaInt k S : ℝ))
        (Finset.mem_univ S1)
      rw [← h1', hS1_term]
    rw [hdecomp]
    have hrest := hbound_rest T fun S hS =>
      deltaInt_large_even k heven S (Finset.mem_erase.mp hS).1
    linarith [(abs_le.mp hrest).1]

/-! #### Integrability of `dGenS k` and the Diagonal `θ`-Basis DGA `dGenSTheta k` -/

private lemma idx_dimS_lt (k : ℕ) : 2 * (k + 1) < dimS k := by
  unfold dimS
  split_ifs <;> omega

private lemma dGenS_bideg (k : ℕ) (i : Fin (dimS k)) (b : BidegBasis (dimS k))
    (hb : b ∈ (dGenS k i).support) :
    (b.1.card = 2 ∧ b.2.card = 0) ∨ (b.1.card = 1 ∧ b.2.card = 1) := by
  unfold dGenS at hb
  dsimp only at hb
  split_ifs at hb with h0 h1 h2 h3
  · simp at hb
  · rcases Finset.mem_union.mp (Finsupp.support_add hb) with h | h
    · left; exact isBideg_w10 _ _ b (Finsupp.support_smul h)
    · right; exact isBideg_w11 _ _ b (Finsupp.support_smul h)
  · right; exact isBideg_w01_10 _ _ b (Finsupp.support_smul hb)
  · left; exact isBideg_w10 _ _ b (Finsupp.support_smul hb)
  · left; exact isBideg_w10 _ _ b (Finsupp.support_smul hb)

private lemma dGenS_totDeg_two (k : ℕ) (i : Fin (dimS k)) : IsTotDeg 2 (dGenS k i) := by
  intro b hb
  rcases dGenS_bideg k i b hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private lemma dGenS_zero (k : ℕ) : dGenS k (Fin.ofNat (dimS k) 0) = 0 := by
  unfold dGenS; simp

private lemma isIntegrableDGA_dGenS (k : ℕ) : IsIntegrableDGA (dGenS k) := by
  refine ⟨dGenS_bideg k, fun i => ?_⟩
  have hDeg := dGenS_totDeg_two k
  have h0_zero : dGenS k (Fin.ofNat (dimS k) 0) = 0 := dGenS_zero k
  have hg10_sq : wedge (gen10 (Fin.ofNat (dimS k) 0)) (gen10 (Fin.ofNat (dimS k) 0)) = 0 :=
    wedge_self_of_odd (isTotDeg_mon (k := 1) (I := {Fin.ofNat (dimS k) 0}) (K := ∅) (by simp)) ⟨0, rfl⟩
  have hg01_sq : wedge (gen01 (Fin.ofNat (dimS k) 0)) (gen01 (Fin.ofNat (dimS k) 0)) = 0 :=
    wedge_self_of_odd (isTotDeg_mon (k := 1) (I := ∅) (K := {Fin.ofNat (dimS k) 0}) (by simp)) ⟨0, rfl⟩
  have hbar_second : ∀ j : ℕ, j < k + 1 →
      extDeriv (dGenS k) (gen01 (Fin.ofNat (dimS k) (1 + (k + 1) + j))) =
        ((weightSb k j : ℂ)) • w11 (Fin.ofNat (dimS k) 0)
          (Fin.ofNat (dimS k) (1 + (k + 1) + j)) := by
    intro j hj
    have hlt : 1 + (k + 1) + j < dimS k := by
      have := idx_dimS_lt k; omega
    have hval : (Fin.ofNat (dimS k) (1 + (k + 1) + j)).val = 1 + (k + 1) + j :=
      Nat.mod_eq_of_lt hlt
    rw [extDeriv_gen01]
    unfold dGenS
    simp only [hval]
    have hne0 : 1 + (k + 1) + j ≠ 0 := by omega
    have hgt1 : ¬ (1 + (k + 1) + j ≤ k + 1) := by omega
    have hle2 : 1 + (k + 1) + j ≤ 2 * (k + 1) := by omega
    rw [ite_eq_right hne0, ite_eq_right hgt1, ite_eq_left hle2]
    have hsub : 1 + (k + 1) + j - (1 + (k + 1)) = j := by omega
    rw [hsub, conjForm_smul, Complex.conj_ofReal]
    congr 1
    rw [w01_10, conjForm_wedge, conjForm_gen01, conjForm_gen10, w11]
  conv_lhs => arg 2; unfold dGenS
  dsimp only
  by_cases h0 : i.val = 0
  · rw [ite_eq_left h0]; exact extDeriv_zero _
  · rw [ite_eq_right h0]
    by_cases h1 : i.val ≤ k + 1
    · rw [ite_eq_left h1, extDeriv_add, extDeriv_smul, extDeriv_smul]
      have hpart1 : extDeriv (dGenS k) (w10 (Fin.ofNat (dimS k) 0) i) = 0 := by
        unfold w10
        rw [extDeriv_wedge_gen10 hDeg, h0_zero, wedge_zero_left, zero_sub, extDeriv_gen10]
        unfold dGenS
        simp only [h0, h1, ↓reduceIte, w10, w11, wedge_add_right, wedge_smul_right,
          ← wedge_assoc, hg10_sq, wedge_zero_left, smul_zero, add_zero, neg_zero]
      have hpart2 : extDeriv (dGenS k) (w11 (Fin.ofNat (dimS k) 0)
          (Fin.ofNat (dimS k) (1 + (k + 1) + (i.val - 1)))) = 0 := by
        unfold w11
        rw [extDeriv_wedge_gen10 hDeg, h0_zero, wedge_zero_left, zero_sub,
            hbar_second (i.val - 1) (by omega), w11, wedge_smul_right, ← wedge_assoc, hg10_sq,
            wedge_zero_left, smul_zero, neg_zero]
      rw [hpart1, hpart2, smul_zero, smul_zero, add_zero]
    · rw [ite_eq_right h1]
      by_cases h2 : i.val ≤ 2 * (k + 1)
      · rw [ite_eq_left h2, extDeriv_smul]
        suffices h : extDeriv (dGenS k) (w01_10 (Fin.ofNat (dimS k) 0) i) = 0 by rw [h, smul_zero]
        unfold w01_10
        rw [extDeriv_wedge_gen01 hDeg, h0_zero, conjForm_zero, wedge_zero_left, zero_sub,
            extDeriv_gen10]
        unfold dGenS
        simp only [h0, h1, h2, ↓reduceIte, w01_10, wedge_smul_right, ← wedge_assoc, hg01_sq,
          wedge_zero_left, smul_zero, neg_zero]
      · rw [ite_eq_right h2]
        by_cases h3 : i.val = 2 * (k + 1) + 1
        · simp only [h3, ↓reduceIte, extDeriv_smul]
          suffices h : extDeriv (dGenS k) (w10 (Fin.ofNat (dimS k) 0) i) = 0 by rw [h, smul_zero]
          unfold w10
          rw [extDeriv_wedge_gen10 hDeg, h0_zero, wedge_zero_left, zero_sub, extDeriv_gen10]
          unfold dGenS; dsimp only
          rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
          simp only [w10, wedge_smul_right, ← wedge_assoc, hg10_sq, wedge_zero_left, smul_zero,
            neg_zero]
        · simp only [h3, ↓reduceIte, extDeriv_smul]
          suffices h : extDeriv (dGenS k) (w10 (Fin.ofNat (dimS k) 0) i) = 0 by rw [h, smul_zero]
          unfold w10
          rw [extDeriv_wedge_gen10 hDeg, h0_zero, wedge_zero_left, zero_sub, extDeriv_gen10]
          unfold dGenS; dsimp only
          rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
          simp only [w10, wedge_smul_right, ← wedge_assoc, hg10_sq, wedge_zero_left, smul_zero,
            neg_zero]

/-- Diagonal `θ`-basis differential `dGenSTheta k` corresponding to `dGenS k` under the shear
`φ^{1+j} = θ^{1+j} + θ̄^{1+kp+j}`. -/
private noncomputable def dGenSTheta (k : ℕ) (i : Fin (dimS k)) : BidegForm (dimS k) :=
  let kp := k + 1
  if i.val = 0 then 0
  else if i.val ≤ kp then
    let j := i.val - 1
    (-(weightSa k j : ℂ)) • w10 (Fin.ofNat (dimS k) 0) i
  else if i.val ≤ 2 * kp then
    let j := i.val - (1 + kp)
    ((weightSb k j : ℂ)) • w01_10 (Fin.ofNat (dimS k) 0) i
  else if i.val = 2 * kp + 1 then
    (((weightS k k : ℝ) * goldenT0) : ℂ) • w10 (Fin.ofNat (dimS k) 0) i
  else
    (((weightS k (k + 1) : ℝ) * goldenT0) : ℂ) • w10 (Fin.ofNat (dimS k) 0) i

private noncomputable def thetaWeightP (k : ℕ) (i : Fin (dimS k)) : ℝ :=
  let kp := k + 1
  if i.val = 0 then 0
  else if i.val ≤ kp then -weightSa k (i.val - 1)
  else if i.val ≤ 2 * kp then 0
  else if i.val = 2 * kp + 1 then (weightS k k : ℝ) * goldenT0
  else (weightS k (k + 1) : ℝ) * goldenT0

private noncomputable def thetaWeightQ (k : ℕ) (i : Fin (dimS k)) : ℝ :=
  let kp := k + 1
  if i.val = 0 then 0
  else if i.val ≤ kp then 0
  else if i.val ≤ 2 * kp then weightSb k (i.val - (1 + kp))
  else 0

private lemma dGenSTheta_eq_weights (k : ℕ) (i : Fin (dimS k)) :
    dGenSTheta k i =
      (thetaWeightP k i : ℂ) • w10 (Fin.ofNat (dimS k) 0) i +
      (thetaWeightQ k i : ℂ) • w01_10 (Fin.ofNat (dimS k) 0) i := by
  unfold dGenSTheta thetaWeightP thetaWeightQ
  dsimp only
  split_ifs <;> simp

private lemma conjForm_dGenSTheta_eq_weights (k : ℕ) (i : Fin (dimS k)) :
    conjForm (dGenSTheta k i) =
      (thetaWeightQ k i : ℂ) • wedge (gen10 (Fin.ofNat (dimS k) 0)) (gen01 i) +
      (thetaWeightP k i : ℂ) • wedge (gen01 (Fin.ofNat (dimS k) 0)) (gen01 i) := by
  rw [dGenSTheta_eq_weights, conjForm_add, conjForm_smul, conjForm_smul,
      Complex.conj_ofReal, Complex.conj_ofReal, w10, w01_10,
      conjForm_wedge, conjForm_wedge, conjForm_gen10, conjForm_gen10, conjForm_gen01, add_comm]

private lemma dGenSTheta_totDeg_two (k : ℕ) (i : Fin (dimS k)) : IsTotDeg 2 (dGenSTheta k i) := by
  rw [dGenSTheta_eq_weights]
  exact isTotDeg_add (isTotDeg_smul _ (isBideg_w10 _ _).isTotDeg)
    (isTotDeg_smul _ (isBideg_w01_10 _ _).isTotDeg)

private lemma extDeriv_dGenSTheta_mon (k : ℕ) (I K : Finset (Fin (dimS k))) :
    extDeriv (dGenSTheta k) (mon I K) =
      (((I.sum (thetaWeightP k) + K.sum (thetaWeightQ k)) : ℝ) : ℂ) •
        wedge (gen10 (Fin.ofNat (dimS k) 0)) (mon I K) +
      (((I.sum (thetaWeightQ k) + K.sum (thetaWeightP k)) : ℝ) : ℂ) •
        wedge (gen01 (Fin.ofNat (dimS k) 0)) (mon I K) := by
  classical
  have hDeg := dGenSTheta_totDeg_two k
  have hcomm10 : ∀ (a : Fin (dimS k)) (α : BidegForm (dimS k)),
      wedge (gen10 a) (wedge (gen10 (Fin.ofNat (dimS k) 0)) α) =
        -(wedge (gen10 (Fin.ofNat (dimS k) 0)) (wedge (gen10 a) α)) := by
    intro a α
    rw [← wedge_assoc, ← wedge_assoc]
    have h : wedge (gen10 a) (gen10 (Fin.ofNat (dimS k) 0)) =
        (((-1 : ℤ) ^ (1 * 1) : ℤ) : ℂ) • wedge (gen10 (Fin.ofNat (dimS k) 0)) (gen10 a) :=
      wedge_graded_comm (isTotDeg_mon (k := 1) (I := {a}) (K := ∅) (by simp))
        (isTotDeg_mon (k := 1) (I := {Fin.ofNat (dimS k) 0}) (K := ∅) (by simp))
    rw [h]; simp [wedge_neg_left]
  have hcomm10_01 : ∀ (a : Fin (dimS k)) (α : BidegForm (dimS k)),
      wedge (gen10 a) (wedge (gen01 (Fin.ofNat (dimS k) 0)) α) =
        -(wedge (gen01 (Fin.ofNat (dimS k) 0)) (wedge (gen10 a) α)) := by
    intro a α
    rw [← wedge_assoc, ← wedge_assoc]
    have h : wedge (gen10 a) (gen01 (Fin.ofNat (dimS k) 0)) =
        (((-1 : ℤ) ^ (1 * 1) : ℤ) : ℂ) • wedge (gen01 (Fin.ofNat (dimS k) 0)) (gen10 a) :=
      wedge_graded_comm (isTotDeg_mon (k := 1) (I := {a}) (K := ∅) (by simp))
        (isTotDeg_mon (k := 1) (I := ∅) (K := {Fin.ofNat (dimS k) 0}) (by simp))
    rw [h]; simp [wedge_neg_left]
  have hcomm01_10 : ∀ (b : Fin (dimS k)) (α : BidegForm (dimS k)),
      wedge (gen01 b) (wedge (gen10 (Fin.ofNat (dimS k) 0)) α) =
        -(wedge (gen10 (Fin.ofNat (dimS k) 0)) (wedge (gen01 b) α)) := by
    intro b α
    rw [← wedge_assoc, ← wedge_assoc]
    have h : wedge (gen01 b) (gen10 (Fin.ofNat (dimS k) 0)) =
        (((-1 : ℤ) ^ (1 * 1) : ℤ) : ℂ) • wedge (gen10 (Fin.ofNat (dimS k) 0)) (gen01 b) :=
      wedge_graded_comm (isTotDeg_mon (k := 1) (I := ∅) (K := {b}) (by simp))
        (isTotDeg_mon (k := 1) (I := {Fin.ofNat (dimS k) 0}) (K := ∅) (by simp))
    rw [h]; simp [wedge_neg_left]
  have hcomm01_01 : ∀ (b : Fin (dimS k)) (α : BidegForm (dimS k)),
      wedge (gen01 b) (wedge (gen01 (Fin.ofNat (dimS k) 0)) α) =
        -(wedge (gen01 (Fin.ofNat (dimS k) 0)) (wedge (gen01 b) α)) := by
    intro b α
    rw [← wedge_assoc, ← wedge_assoc]
    have h : wedge (gen01 b) (gen01 (Fin.ofNat (dimS k) 0)) =
        (((-1 : ℤ) ^ (1 * 1) : ℤ) : ℂ) • wedge (gen01 (Fin.ofNat (dimS k) 0)) (gen01 b) :=
      wedge_graded_comm (isTotDeg_mon (k := 1) (I := ∅) (K := {b}) (by simp))
        (isTotDeg_mon (k := 1) (I := ∅) (K := {Fin.ofNat (dimS k) 0}) (by simp))
    rw [h]; simp [wedge_neg_left]
  induction I using Finset.induction with
  | empty =>
    induction K using Finset.induction with
    | empty =>
      change extDeriv (dGenSTheta k) (oneForm (dimS k)) = _
      simp [extDeriv_one]
    | insert b K hb ihK =>
      have hmon : mon ∅ (insert b K) =
          (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) • wedge (gen01 b) (mon ∅ K) := by
        rw [wedge_gen01_mon_of_notMem hb, Finset.card_empty, zero_add, smul_smul]
        have hsq : (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) = 1 := by
          norm_cast; exact neg_one_pow_mul_self_int _
        rw [hsq, one_smul]
      rw [hmon, extDeriv_smul, wedge_smul_right, wedge_smul_right,
          smul_comm _ (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ),
          smul_comm _ (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ), ← smul_add]
      congr 1
      rw [extDeriv_wedge_gen01 hDeg, conjForm_dGenSTheta_eq_weights, ihK,
          wedge_add_left, wedge_smul_left, wedge_smul_left, wedge_assoc, wedge_assoc,
          wedge_add_right, wedge_smul_right, wedge_smul_right,
          hcomm01_10, hcomm01_01, smul_neg, smul_neg,
          Finset.sum_insert hb, Finset.sum_insert hb]
      simp only [Finset.sum_empty, zero_add, Complex.ofReal_add, add_smul]
      abel
  | insert a I ha ihI =>
    have hmon : mon (insert a I) K =
        (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) • wedge (gen10 a) (mon I K) := by
      rw [wedge_gen10_mon_of_notMem ha, smul_smul]
      have hsq : (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) = 1 := by
        norm_cast; exact neg_one_pow_mul_self_int _
      rw [hsq, one_smul]
    rw [hmon, extDeriv_smul, wedge_smul_right, wedge_smul_right,
        smul_comm _ (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ),
        smul_comm _ (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ), ← smul_add]
    congr 1
    rw [extDeriv_wedge_gen10 hDeg, dGenSTheta_eq_weights, ihI, w10, w01_10,
        wedge_add_left, wedge_smul_left, wedge_smul_left, wedge_assoc, wedge_assoc,
        wedge_add_right, wedge_smul_right, wedge_smul_right,
        hcomm10, hcomm10_01, smul_neg, smul_neg,
        Finset.sum_insert ha, Finset.sum_insert ha]
    simp only [Complex.ofReal_add, add_smul]
    abel

private lemma extDeriv_dGenSTheta_apply_insert_zero (k : ℕ) (γ : BidegForm (dimS k))
    (I K : Finset (Fin (dimS k)))
    (hI0 : Fin.ofNat (dimS k) 0 ∉ I) (hK0 : Fin.ofNat (dimS k) 0 ∉ K) :
    extDeriv (dGenSTheta k) γ (insert (Fin.ofNat (dimS k) 0) I, K) =
      (((I.sum (thetaWeightP k) + K.sum (thetaWeightQ k)) : ℝ) : ℂ) * γ (I, K) := by
  have hpos0 : ∀ S : Finset (Fin (dimS k)), posIn (Fin.ofNat (dimS k) 0) S = 0 := by
    intro S
    unfold posIn
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    change ¬ (x.val < 0)
    omega
  conv_lhs => rw [form_eq_sum_mon γ, extDeriv_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ p : BidegBasis (dimS k),
      (γ p • extDeriv (dGenSTheta k) (mon p.1 p.2)) (insert (Fin.ofNat (dimS k) 0) I, K) =
        if p = (I, K) then
          (((I.sum (thetaWeightP k) + K.sum (thetaWeightQ k)) : ℝ) : ℂ) * γ (I, K)
        else 0 := by
    intro p
    rw [Finsupp.smul_apply, smul_eq_mul, extDeriv_dGenSTheta_mon,
        Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    have h2zero : wedge (gen01 (Fin.ofNat (dimS k) 0)) (mon p.1 p.2)
        (insert (Fin.ofNat (dimS k) 0) I, K) = 0 := by
      by_cases hp : Fin.ofNat (dimS k) 0 ∈ p.2
      · rw [wedge_gen01_mon_of_mem hp]; simp
      · rw [wedge_gen01_mon_of_notMem hp, Finsupp.smul_apply, mon_apply]
        have hne : (p.1, insert (Fin.ofNat (dimS k) 0) p.2) ≠
            (insert (Fin.ofNat (dimS k) 0) I, K) := by
          intro heq
          have h2 : insert (Fin.ofNat (dimS k) 0) p.2 = K := congrArg Prod.snd heq
          exact hK0 (h2 ▸ Finset.mem_insert_self _ _)
        rw [ite_eq_right hne, smul_zero]
    rw [h2zero, mul_zero, add_zero]
    by_cases hp : Fin.ofNat (dimS k) 0 ∈ p.1
    · rw [wedge_gen10_mon_of_mem hp]
      have hne : p ≠ (I, K) := fun heq => by subst heq; exact hI0 hp
      simp [hne]
    · rw [wedge_gen10_mon_of_notMem hp, hpos0, Finsupp.smul_apply, mon_apply]
      simp only [pow_zero, Int.cast_one, smul_eq_mul, one_mul]
      by_cases heq : p = (I, K)
      · subst heq; simp [mul_comm]
      · have hne : (insert (Fin.ofNat (dimS k) 0) p.1, p.2) ≠
            (insert (Fin.ofNat (dimS k) 0) I, K) := by
          intro h
          apply heq
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          have h1' : p.1 = I := by
            have := congrArg (fun s => s.erase (Fin.ofNat (dimS k) 0)) h1
            rwa [Finset.erase_insert hp, Finset.erase_insert hI0] at this
          exact Prod.ext h1' h2
        simp only [heq, hne, ↓reduceIte, mul_zero]
  simp_rw [extDeriv_smul, hterm]
  by_cases hmem : (I, K) ∈ γ.support
  · rw [Finset.sum_ite_eq' γ.support (I, K)]; simp only [hmem, ↓reduceIte]
  · rw [Finset.sum_ite_eq' γ.support (I, K)]; simp only [hmem, ↓reduceIte]
    rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]

/-! #### Exact Unitriangular Algebra Homomorphism `shearS` / `shearSInv` -/

private noncomputable def algHomFromGen {n : ℕ} (f : Fin n → BidegForm n) (α : BidegForm n) :
    BidegForm n :=
  α.sum fun p c =>
    c • wedge
      (((List.finRange n).filter fun i => i ∈ p.1).foldr (fun i acc => wedge (f i) acc) (oneForm n))
      (((List.finRange n).filter fun j => j ∈ p.2).foldr
        (fun j acc => wedge (conjForm (f j)) acc) (oneForm n))

private lemma algHomFromGen_zero {n : ℕ} (f : Fin n → BidegForm n) :
    algHomFromGen f 0 = 0 := by simp [algHomFromGen]

private lemma algHomFromGen_add {n : ℕ} (f : Fin n → BidegForm n) (α β : BidegForm n) :
    algHomFromGen f (α + β) = algHomFromGen f α + algHomFromGen f β := by
  unfold algHomFromGen
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂; rw [add_smul]

private lemma algHomFromGen_smul {n : ℕ} (f : Fin n → BidegForm n) (c : ℂ) (α : BidegForm n) :
    algHomFromGen f (c • α) = c • algHomFromGen f α := by
  unfold algHomFromGen
  rw [Finsupp.sum_smul_index']
  · simp only [Finsupp.sum, Finset.smul_sum, smul_eq_mul]
    apply Finset.sum_congr rfl; intro p _; rw [smul_smul]
  · intro p; simp

private lemma algHomFromGen_neg {n : ℕ} (f : Fin n → BidegForm n) (α : BidegForm n) :
    algHomFromGen f (-α) = -algHomFromGen f α := by
  rw [← neg_one_smul ℂ α, algHomFromGen_smul, neg_one_smul]

private lemma algHomFromGen_sub {n : ℕ} (f : Fin n → BidegForm n) (α β : BidegForm n) :
    algHomFromGen f (α - β) = algHomFromGen f α - algHomFromGen f β := by
  rw [sub_eq_add_neg, algHomFromGen_add, algHomFromGen_neg, ← sub_eq_add_neg]

private lemma algHomFromGen_sum {n : ℕ} {ι : Type*} (f : Fin n → BidegForm n)
    (s : Finset ι) (g : ι → BidegForm n) :
    algHomFromGen f (s.sum g) = s.sum fun i => algHomFromGen f (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [algHomFromGen_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, algHomFromGen_add, ih]

private lemma algHomFromGen_mon {n : ℕ} (f : Fin n → BidegForm n) (I K : Finset (Fin n)) :
    algHomFromGen f (mon I K) =
      wedge
        (((List.finRange n).filter fun i => i ∈ I).foldr (fun i acc => wedge (f i) acc) (oneForm n))
        (((List.finRange n).filter fun j => j ∈ K).foldr
          (fun j acc => wedge (conjForm (f j)) acc) (oneForm n)) := by
  unfold algHomFromGen mon
  rw [Finsupp.sum_single_index (by simp)]
  simp

private lemma filter_finRange_singleton {n : ℕ} (a : Fin n) :
    (List.finRange n).filter (fun i => i ∈ ({a} : Finset (Fin n))) = [a] := by
  have hnd : ((List.finRange n).filter (fun i => i ∈ ({a} : Finset (Fin n)))).Nodup :=
    (List.nodup_finRange n).filter _
  have hmem : ∀ x, x ∈ (List.finRange n).filter (fun i => i ∈ ({a} : Finset (Fin n))) ↔ x = a := by
    intro x; simp [List.mem_finRange]
  cases h : (List.finRange n).filter (fun i => i ∈ ({a} : Finset (Fin n))) with
  | nil =>
    have := (hmem a).mpr rfl
    rw [h] at this; simp at this
  | cons x xs =>
    have hx : x = a := (hmem x).mp (by rw [h]; simp)
    subst hx
    rw [h, List.nodup_cons] at hnd
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hy : y = x := (hmem y).mp (by rw [h]; simp)
      subst hy
      exact absurd (by simp) hnd.1

private lemma algHomFromGen_one {n : ℕ} (f : Fin n → BidegForm n) :
    algHomFromGen f (oneForm n) = oneForm n := by
  conv_lhs => rw [oneForm, algHomFromGen_mon]
  simp [wedge_one_left]

private lemma list_eq_of_pairwise_lt {α : Type*} [LinearOrder α] :
    ∀ {L₁ L₂ : List α}, L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) →
      (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).mpr List.mem_cons_self) (by simp)
  | x :: _, [], _, _, h => absurd ((h x).mp List.mem_cons_self) (by simp)
  | x :: xs, y :: ys, h1, h2, h => by
    rw [List.pairwise_cons] at h1 h2
    have hxy : x = y := by
      have hx : x ∈ y :: ys := (h x).mp List.mem_cons_self
      have hy : y ∈ x :: xs := (h y).mpr List.mem_cons_self
      rcases List.mem_cons.mp hx with rfl | hxys
      · rfl
      · rcases List.mem_cons.mp hy with rfl | hyxs
        · rfl
        · exact absurd (lt_trans (h2.1 x hxys) (h1.1 y hyxs)) (lt_irrefl _)
    subst hxy
    congr 1
    apply list_eq_of_pairwise_lt h1.2 h2.2
    intro z
    constructor
    · intro hz
      have hne : z ≠ x := ne_of_gt (h1.1 z hz)
      exact (List.mem_cons.mp ((h z).mp (List.mem_cons_of_mem x hz))).resolve_left hne
    · intro hz
      have hne : z ≠ x := ne_of_gt (h2.1 z hz)
      exact (List.mem_cons.mp ((h z).mpr (List.mem_cons_of_mem x hz))).resolve_left hne

private lemma algHomFromGen_gen10 {n : ℕ} (f : Fin n → BidegForm n) (a : Fin n) :
    algHomFromGen f (gen10 a) = f a := by
  rw [gen10, algHomFromGen_mon, filter_finRange_singleton]
  simp [wedge_one_right]

private lemma algHomFromGen_gen01 {n : ℕ} (f : Fin n → BidegForm n) (b : Fin n) :
    algHomFromGen f (gen01 b) = conjForm (f b) := by
  rw [gen01, algHomFromGen_mon, filter_finRange_singleton]
  simp [wedge_one_left, wedge_one_right]

private lemma foldr_wedge_isTotDeg {n : ℕ} (g : Fin n → BidegForm n)
    (hg : ∀ i, IsTotDeg 1 (g i)) (L : List (Fin n)) :
    IsTotDeg L.length (L.foldr (fun i acc => wedge (g i) acc) (oneForm n)) := by
  induction L with
  | nil => exact isTotDeg_mon (I := ∅) (K := ∅) rfl
  | cons a L ih =>
    simpa [Nat.add_comm] using isTotDeg_wedge (hg a) ih

private lemma foldr_wedge_insert {n : ℕ} (g : Fin n → BidegForm n)
    (hg : ∀ i, IsTotDeg 1 (g i)) (a : Fin n) (L : List (Fin n))
    (hsort : L.Pairwise (· < ·)) (hnot : a ∉ L) :
    ∀ (L' : List (Fin n)), L'.Pairwise (· < ·) →
      (∀ x, x ∈ L' ↔ x = a ∨ x ∈ L) →
      L'.foldr (fun i acc => wedge (g i) acc) (oneForm n) =
        (((-1 : ℤ) ^ (L.filter (fun x => decide (x < a))).length : ℤ) : ℂ) •
          wedge (g a) (L.foldr (fun i acc => wedge (g i) acc) (oneForm n)) := by
  induction L with
  | nil =>
    intro L' hsort' hmem
    have hL' : L' = [a] := by
      cases L' with
      | nil => exact absurd ((hmem a).mpr (Or.inl rfl)) (by simp)
      | cons x xs =>
        have hx : x = a := by
          rcases (hmem x).mp (by simp) with rfl | h
          · rfl
          · simp at h
        subst x
        cases xs with
        | nil => rfl
        | cons y ys =>
          have hy : y = a := by
            rcases (hmem y).mp (by simp) with rfl | h
            · rfl
            · simp at h
          subst y
          rw [List.pairwise_cons] at hsort'
          exact absurd (hsort'.1 a (by simp)) (lt_irrefl _)
    subst hL'; simp
  | cons b L ih =>
    intro L' hsort' hmem
    rw [List.pairwise_cons] at hsort
    have hab : a ≠ b := fun h => hnot (h ▸ List.mem_cons_self)
    have hnotL : a ∉ L := fun h => hnot (List.mem_cons_of_mem b h)
    cases L' with
    | nil => exact absurd ((hmem a).mpr (Or.inl rfl)) (by simp)
    | cons x xs =>
      rw [List.pairwise_cons] at hsort'
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hx : x = a := by
          rcases (hmem x).mp (by simp) with rfl | hx'
          · rfl
          · have ha_mem : a ∈ x :: xs := (hmem a).mpr (Or.inl rfl)
            rcases List.mem_cons.mp ha_mem with rfl | haxs
            · rfl
            · have hxa : x < a := hsort'.1 a haxs
              rcases List.mem_cons.mp hx' with rfl | hxL
              · exact absurd (lt_trans hlt hxa) (lt_irrefl _)
              · exact absurd (lt_trans hlt (lt_trans (hsort.1 x hxL) hxa)) (lt_irrefl _)
        subst x
        have hxs : xs = b :: L := by
          apply list_eq_of_pairwise_lt hsort'.2 (List.pairwise_cons.mpr hsort)
          intro y
          constructor
          · intro hy
            have hyne : y ≠ a := ne_of_gt (hsort'.1 y hy)
            exact ((hmem y).mp (List.mem_cons_of_mem a hy)).resolve_left hyne
          · intro hy
            have hyne : y ≠ a := fun h => by
              subst h
              rcases List.mem_cons.mp hy with rfl | hyL
              · exact hab rfl
              · exact hnotL hyL
            exact (List.mem_cons.mp ((hmem y).mpr (Or.inr hy))).resolve_left hyne
        subst hxs
        have hfilt : ((b :: L).filter (fun y => decide (y < a))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro y hy
          simp only [decide_eq_true_eq, not_lt]
          rcases List.mem_cons.mp hy with rfl | hyL
          · exact le_of_lt hlt
          · exact le_of_lt (lt_trans hlt (hsort.1 y hyL))
        rw [hfilt]; simp
      · have hx : x = b := by
          have hb_mem : b ∈ x :: xs := (hmem b).mpr (Or.inr List.mem_cons_self)
          rcases List.mem_cons.mp hb_mem with rfl | hbxs
          · rfl
          · have hxb : x < b := hsort'.1 b hbxs
            rcases (hmem x).mp (by simp) with rfl | hx'
            · exact absurd (lt_trans hgt hxb) (lt_irrefl _)
            · rcases List.mem_cons.mp hx' with rfl | hxL
              · exact absurd hxb (lt_irrefl _)
              · exact absurd (lt_trans (hsort.1 x hxL) hxb) (lt_irrefl _)
        subst x
        have hmem_xs : ∀ y, y ∈ xs ↔ y = a ∨ y ∈ L := by
          intro y
          constructor
          · intro hy
            have hyne : y ≠ b := ne_of_gt (hsort'.1 y hy)
            rcases (hmem y).mp (List.mem_cons_of_mem b hy) with rfl | hy'
            · exact Or.inl rfl
            · exact Or.inr ((List.mem_cons.mp hy').resolve_left hyne)
          · rintro (rfl | hyL)
            · exact (List.mem_cons.mp ((hmem y).mpr (Or.inl rfl))).resolve_left hab
            · have hyne : y ≠ b := ne_of_gt (hsort.1 y hyL)
              exact (List.mem_cons.mp ((hmem y).mpr (Or.inr (List.mem_cons_of_mem b hyL)))).resolve_left hyne
        have hrec := ih hsort.2 hnotL xs hsort'.2 hmem_xs
        simp only [List.foldr_cons, hrec, wedge_smul_right]
        have hcomm : wedge (g b) (wedge (g a) (L.foldr (fun i acc => wedge (g i) acc) (oneForm n))) =
            -(wedge (g a) (wedge (g b) (L.foldr (fun i acc => wedge (g i) acc) (oneForm n)))) := by
          rw [← wedge_assoc, ← wedge_assoc]
          have h := wedge_graded_comm (hg b) (hg a)
          rw [h]; simp [wedge_neg_left]
        rw [hcomm, smul_neg]
        have hfilt : ((b :: L).filter (fun y => decide (y < a))).length =
            (L.filter (fun y => decide (y < a))).length + 1 := by
          simp [hgt]
        rw [hfilt, pow_succ, Int.cast_mul, Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_smul]

private lemma filter_finRange_length_lt {n : ℕ} (a : Fin n) (I : Finset (Fin n)) :
    (((List.finRange n).filter fun i => i ∈ I).filter fun x => decide (x < a)).length =
      posIn a I := by
  unfold posIn
  have h1 : (((List.finRange n).filter fun i => i ∈ I).filter fun x => decide (x < a)) =
      (List.finRange n).filter (fun x => decide (x ∈ I.filter (fun y => y < a))) := by
    rw [List.filter_filter]
    congr 1; ext x; simp [and_comm]
  rw [h1]
  have hnd : ((List.finRange n).filter fun x => decide (x ∈ I.filter (fun y => y < a))).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x
  simp

private lemma algHomFromGen_wedge_gen10_mon {n : ℕ} (f : Fin n → BidegForm n)
    (hf : ∀ i, IsTotDeg 1 (f i)) (a : Fin n) (I K : Finset (Fin n)) :
    algHomFromGen f (wedge (gen10 a) (mon I K)) =
      wedge (f a) (algHomFromGen f (mon I K)) := by
  by_cases ha : a ∈ I
  · rw [wedge_gen10_mon_of_mem ha, algHomFromGen_zero, algHomFromGen_mon]
    have hL := foldr_wedge_insert f hf a
      ((List.finRange n).filter fun i => i ∈ I.erase a)
      ((List.pairwise_lt_finRange n).filter _) (by simp)
      ((List.finRange n).filter fun i => i ∈ I)
      ((List.pairwise_lt_finRange n).filter _)
      (fun x => by
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_erase]
        by_cases hx : x = a
        · subst hx; simp [ha]
        · simp [hx])
    rw [hL, wedge_smul_left, wedge_smul_right, ← wedge_assoc, ← wedge_assoc,
        wedge_self_of_odd (hf a) ⟨0, rfl⟩, wedge_zero_left, wedge_zero_left, smul_zero]
  · rw [wedge_gen10_mon_of_notMem ha, algHomFromGen_smul, algHomFromGen_mon, algHomFromGen_mon]
    have hL := foldr_wedge_insert f hf a
      ((List.finRange n).filter fun i => i ∈ I)
      ((List.pairwise_lt_finRange n).filter _) (by simp [ha])
      ((List.finRange n).filter fun i => i ∈ insert a I)
      ((List.pairwise_lt_finRange n).filter _)
      (fun x => by simp [List.mem_finRange])
    rw [hL, filter_finRange_length_lt, wedge_smul_left, smul_smul, wedge_assoc]
    have hsq : (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) = 1 := by
      norm_cast; exact neg_one_pow_mul_self_int _
    rw [hsq, one_smul]

private lemma algHomFromGen_wedge_gen01_mon {n : ℕ} (f : Fin n → BidegForm n)
    (hf : ∀ i, IsTotDeg 1 (f i)) (b : Fin n) (I K : Finset (Fin n)) :
    algHomFromGen f (wedge (gen01 b) (mon I K)) =
      wedge (conjForm (f b)) (algHomFromGen f (mon I K)) := by
  have hcf : ∀ i, IsTotDeg 1 (conjForm (f i)) := fun i => isTotDeg_conjForm (hf i)
  have hlenI : ((List.finRange n).filter fun i => i ∈ I).length = I.card := by
    have hnd : ((List.finRange n).filter fun i => i ∈ I).Nodup := (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext x; simp
  have hdegI : IsTotDeg I.card
      (((List.finRange n).filter fun i => i ∈ I).foldr (fun i acc => wedge (f i) acc) (oneForm n)) := by
    rw [← hlenI]; exact foldr_wedge_isTotDeg f hf _
  by_cases hb : b ∈ K
  · rw [wedge_gen01_mon_of_mem hb, algHomFromGen_zero, algHomFromGen_mon]
    have hL := foldr_wedge_insert (fun j => conjForm (f j)) hcf b
      ((List.finRange n).filter fun j => j ∈ K.erase b)
      ((List.pairwise_lt_finRange n).filter _) (by simp)
      ((List.finRange n).filter fun j => j ∈ K)
      ((List.pairwise_lt_finRange n).filter _)
      (fun x => by
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_erase]
        by_cases hx : x = b
        · subst hx; simp [hb]
        · simp [hx])
    rw [hL, wedge_smul_right, wedge_smul_right, ← wedge_assoc,
        wedge_graded_comm (hcf b) hdegI, wedge_smul_left, wedge_assoc, ← wedge_assoc (conjForm (f b)),
        wedge_self_of_odd (hcf b) ⟨0, rfl⟩, wedge_zero_left, wedge_zero_right, smul_zero, smul_zero]
  · rw [wedge_gen01_mon_of_notMem hb, algHomFromGen_smul, algHomFromGen_mon, algHomFromGen_mon]
    have hL := foldr_wedge_insert (fun j => conjForm (f j)) hcf b
      ((List.finRange n).filter fun j => j ∈ K)
      ((List.pairwise_lt_finRange n).filter _) (by simp [hb])
      ((List.finRange n).filter fun j => j ∈ insert b K)
      ((List.pairwise_lt_finRange n).filter _)
      (fun x => by simp [List.mem_finRange])
    rw [hL, filter_finRange_length_lt, wedge_smul_right, smul_smul,
        ← wedge_assoc, wedge_graded_comm hdegI (hcf b), wedge_smul_left, smul_smul, wedge_assoc]
    have hsq : (((-1 : ℤ) ^ (I.card + posIn b K) : ℤ) : ℂ) *
        (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) * (((-1 : ℤ) ^ (I.card * 1) : ℤ) : ℂ) = 1 := by
      norm_cast
      rw [mul_one, pow_add]
      calc (-1 : ℤ) ^ I.card * (-1 : ℤ) ^ posIn b K * (-1 : ℤ) ^ posIn b K * (-1 : ℤ) ^ I.card
          = ((-1 : ℤ) ^ I.card * (-1 : ℤ) ^ I.card) *
              ((-1 : ℤ) ^ posIn b K * (-1 : ℤ) ^ posIn b K) := by ring
        _ = 1 * 1 := by rw [neg_one_pow_mul_self_int, neg_one_pow_mul_self_int]
        _ = 1 := by ring
    rw [hsq, one_smul]

private lemma algHomFromGen_wedge {n : ℕ} (f : Fin n → BidegForm n)
    (hf : ∀ i, IsTotDeg 1 (f i)) (α β : BidegForm n) :
    algHomFromGen f (wedge α β) = wedge (algHomFromGen f α) (algHomFromGen f β) := by
  have hgen10 : ∀ a γ, algHomFromGen f (wedge (gen10 a) γ) = wedge (f a) (algHomFromGen f γ) := by
    intro a γ
    conv_lhs => rw [form_eq_sum_mon γ, wedge_sum_right, algHomFromGen_sum]
    conv_rhs => rw [form_eq_sum_mon γ, algHomFromGen_sum, wedge_sum_right]
    apply Finset.sum_congr rfl; intro p _
    rw [wedge_smul_right, algHomFromGen_smul, algHomFromGen_smul, wedge_smul_right,
        algHomFromGen_wedge_gen10_mon f hf]
  have hgen01 : ∀ b γ, algHomFromGen f (wedge (gen01 b) γ) =
      wedge (conjForm (f b)) (algHomFromGen f γ) := by
    intro b γ
    conv_lhs => rw [form_eq_sum_mon γ, wedge_sum_right, algHomFromGen_sum]
    conv_rhs => rw [form_eq_sum_mon γ, algHomFromGen_sum, wedge_sum_right]
    apply Finset.sum_congr rfl; intro p _
    rw [wedge_smul_right, algHomFromGen_smul, algHomFromGen_smul, wedge_smul_right,
        algHomFromGen_wedge_gen01_mon f hf]
  have hmon : ∀ (I K : Finset (Fin n)) (γ : BidegForm n),
      algHomFromGen f (wedge (mon I K) γ) = wedge (algHomFromGen f (mon I K)) (algHomFromGen f γ) := by
    classical
    intro I K γ
    induction I using Finset.induction with
    | empty =>
      induction K using Finset.induction with
      | empty =>
        change algHomFromGen f (wedge (oneForm n) γ) =
          wedge (algHomFromGen f (oneForm n)) (algHomFromGen f γ)
        rw [wedge_one_left, algHomFromGen_one, wedge_one_left]
      | insert b K hb ihK =>
        have hm : mon ∅ (insert b K) =
            (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) • wedge (gen01 b) (mon ∅ K) := by
          rw [wedge_gen01_mon_of_notMem hb, Finset.card_empty, zero_add, smul_smul]
          have hsq : (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) = 1 := by
            norm_cast; exact neg_one_pow_mul_self_int _
          rw [hsq, one_smul]
        rw [hm, wedge_smul_left, algHomFromGen_smul, algHomFromGen_smul, wedge_smul_left]
        congr 1
        rw [wedge_assoc, hgen01, ihK, hgen01, wedge_assoc]
    | insert a I ha ihI =>
      have hm : mon (insert a I) K =
          (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) • wedge (gen10 a) (mon I K) := by
        rw [wedge_gen10_mon_of_notMem ha, smul_smul]
        have hsq : (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) = 1 := by
          norm_cast; exact neg_one_pow_mul_self_int _
        rw [hsq, one_smul]
      rw [hm, wedge_smul_left, algHomFromGen_smul, algHomFromGen_smul, wedge_smul_left]
      congr 1
      rw [wedge_assoc, hgen10, ihI, hgen10, wedge_assoc]
  conv_lhs => rw [form_eq_sum_mon α, wedge_sum_left, algHomFromGen_sum]
  conv_rhs => rw [form_eq_sum_mon α, algHomFromGen_sum, wedge_sum_left]
  apply Finset.sum_congr rfl; intro p _
  rw [wedge_smul_left, algHomFromGen_smul, algHomFromGen_smul, wedge_smul_left, hmon]

private lemma algHomFromGen_conjForm {n : ℕ} (f : Fin n → BidegForm n)
    (hf : ∀ i, IsTotDeg 1 (f i)) (α : BidegForm n) :
    algHomFromGen f (conjForm α) = conjForm (algHomFromGen f α) := by
  have hmon : ∀ (I K : Finset (Fin n)),
      algHomFromGen f (conjForm (mon I K)) = conjForm (algHomFromGen f (mon I K)) := by
    classical
    intro I K
    induction I using Finset.induction with
    | empty =>
      induction K using Finset.induction with
      | empty =>
        change algHomFromGen f (conjForm (oneForm n)) = conjForm (algHomFromGen f (oneForm n))
        rw [conjForm_one, algHomFromGen_one, conjForm_one]
      | insert b K hb ihK =>
        have hm : mon ∅ (insert b K) =
            (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) • wedge (gen01 b) (mon ∅ K) := by
          rw [wedge_gen01_mon_of_notMem hb, Finset.card_empty, zero_add, smul_smul]
          have hsq : (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) = 1 := by
            norm_cast; exact neg_one_pow_mul_self_int _
          rw [hsq, one_smul]
        rw [hm, conjForm_smul, algHomFromGen_smul, algHomFromGen_smul, conjForm_smul, map_intCast]
        congr 1
        rw [conjForm_wedge, conjForm_gen01, algHomFromGen_wedge f hf, algHomFromGen_wedge f hf,
            algHomFromGen_gen10, algHomFromGen_gen01, conjForm_wedge, conjForm_invol, ihK]
    | insert a I ha ihI =>
      have hm : mon (insert a I) K =
          (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) • wedge (gen10 a) (mon I K) := by
        rw [wedge_gen10_mon_of_notMem ha, smul_smul]
        have hsq : (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) = 1 := by
          norm_cast; exact neg_one_pow_mul_self_int _
        rw [hsq, one_smul]
      rw [hm, conjForm_smul, algHomFromGen_smul, algHomFromGen_smul, conjForm_smul, map_intCast]
      congr 1
      rw [conjForm_wedge, conjForm_gen10, algHomFromGen_wedge f hf, algHomFromGen_wedge f hf,
          algHomFromGen_gen10, algHomFromGen_gen01, conjForm_wedge, ihI]
  conv_lhs => rw [form_eq_sum_mon α, conjForm_sum, algHomFromGen_sum]
  conv_rhs => rw [form_eq_sum_mon α, algHomFromGen_sum, conjForm_sum]
  apply Finset.sum_congr rfl; intro p _
  rw [conjForm_smul, algHomFromGen_smul, algHomFromGen_smul, conjForm_smul, hmon]

private lemma algHomFromGen_isTotDeg {n m : ℕ} (f : Fin n → BidegForm n)
    (hf : ∀ i, IsTotDeg 1 (f i)) {α : BidegForm n} (hα : IsTotDeg m α) :
    IsTotDeg m (algHomFromGen f α) := by
  rw [form_eq_sum_mon α, algHomFromGen_sum]
  apply isTotDeg_sum
  intro p hp
  have hpm : p.1.card + p.2.card = m := hα p hp
  rw [algHomFromGen_smul, algHomFromGen_mon]
  apply isTotDeg_smul
  have hlen1 : ((List.finRange n).filter fun i => i ∈ p.1).length = p.1.card := by
    have hnd := (List.nodup_finRange n).filter (fun i => i ∈ p.1)
    rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext x; simp
  have hlen2 : ((List.finRange n).filter fun j => j ∈ p.2).length = p.2.card := by
    have hnd := (List.nodup_finRange n).filter (fun j => j ∈ p.2)
    rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext x; simp
  have h1 := foldr_wedge_isTotDeg f hf ((List.finRange n).filter fun i => i ∈ p.1)
  have h2 := foldr_wedge_isTotDeg (fun j => conjForm (f j)) (fun j => isTotDeg_conjForm (hf j))
    ((List.finRange n).filter fun j => j ∈ p.2)
  rw [hlen1] at h1; rw [hlen2] at h2
  have hw := isTotDeg_wedge h1 h2
  rwa [hpm] at hw

private lemma algHomFromGen_comp_eq_id {n : ℕ} (f g : Fin n → BidegForm n)
    (hf : ∀ i, IsTotDeg 1 (f i)) (hg : ∀ i, IsTotDeg 1 (g i))
    (hfg : ∀ i, algHomFromGen f (g i) = gen10 i) (α : BidegForm n) :
    algHomFromGen f (algHomFromGen g α) = α := by
  have hmon : ∀ (I K : Finset (Fin n)), algHomFromGen f (algHomFromGen g (mon I K)) = mon I K := by
    classical
    intro I K
    induction I using Finset.induction with
    | empty =>
      induction K using Finset.induction with
      | empty =>
        change algHomFromGen f (algHomFromGen g (oneForm n)) = oneForm n
        rw [algHomFromGen_one, algHomFromGen_one]
      | insert b K hb ihK =>
        have hm : mon ∅ (insert b K) =
            (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) • wedge (gen01 b) (mon ∅ K) := by
          rw [wedge_gen01_mon_of_notMem hb, Finset.card_empty, zero_add, smul_smul]
          have hsq : (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) = 1 := by
            norm_cast; exact neg_one_pow_mul_self_int _
          rw [hsq, one_smul]
        rw [hm, algHomFromGen_smul, algHomFromGen_smul]
        congr 1
        rw [algHomFromGen_wedge g hg, algHomFromGen_wedge f hf,
            algHomFromGen_gen01, algHomFromGen_conjForm f hf, hfg, conjForm_gen10, ihK]
    | insert a I ha ihI =>
      have hm : mon (insert a I) K =
          (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) • wedge (gen10 a) (mon I K) := by
        rw [wedge_gen10_mon_of_notMem ha, smul_smul]
        have hsq : (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) = 1 := by
          norm_cast; exact neg_one_pow_mul_self_int _
        rw [hsq, one_smul]
      rw [hm, algHomFromGen_smul, algHomFromGen_smul]
      congr 1
      rw [algHomFromGen_wedge g hg, algHomFromGen_wedge f hf,
          algHomFromGen_gen10, hfg, ihI]
  conv_lhs => rw [form_eq_sum_mon α, algHomFromGen_sum, algHomFromGen_sum]
  conv_rhs => rw [form_eq_sum_mon α]
  apply Finset.sum_congr rfl; intro p _
  rw [algHomFromGen_smul, algHomFromGen_smul, hmon]

private lemma extDeriv_algHomFromGen {n : ℕ} {d₁ d₂ : Fin n → BidegForm n}
    (hd₁ : ∀ i, IsTotDeg 2 (d₁ i)) (hd₂ : ∀ i, IsTotDeg 2 (d₂ i))
    (f : Fin n → BidegForm n) (hf : ∀ i, IsTotDeg 1 (f i))
    (hcomm : ∀ i, extDeriv d₂ (f i) = algHomFromGen f (d₁ i)) (α : BidegForm n) :
    extDeriv d₂ (algHomFromGen f α) = algHomFromGen f (extDeriv d₁ α) := by
  have hmon : ∀ (I K : Finset (Fin n)),
      extDeriv d₂ (algHomFromGen f (mon I K)) = algHomFromGen f (extDeriv d₁ (mon I K)) := by
    classical
    intro I K
    induction I using Finset.induction with
    | empty =>
      induction K using Finset.induction with
      | empty =>
        change extDeriv d₂ (algHomFromGen f (oneForm n)) =
          algHomFromGen f (extDeriv d₁ (oneForm n))
        rw [algHomFromGen_one, extDeriv_one, extDeriv_one, algHomFromGen_zero]
      | insert b K hb ihK =>
        have hm : mon ∅ (insert b K) =
            (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) • wedge (gen01 b) (mon ∅ K) := by
          rw [wedge_gen01_mon_of_notMem hb, Finset.card_empty, zero_add, smul_smul]
          have hsq : (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) = 1 := by
            norm_cast; exact neg_one_pow_mul_self_int _
          rw [hsq, one_smul]
        rw [hm, algHomFromGen_smul, extDeriv_smul, extDeriv_smul, algHomFromGen_smul]
        congr 1
        rw [algHomFromGen_wedge f hf, algHomFromGen_gen01,
            extDeriv_wedge hd₂ (isTotDeg_conjForm (hf b)),
            extDeriv_wedge_gen01 hd₁, algHomFromGen_sub,
            algHomFromGen_wedge f hf, algHomFromGen_wedge f hf, algHomFromGen_gen01,
            extDeriv_conjForm hd₂, hcomm b, ← algHomFromGen_conjForm f hf, ihK]
        simp [sub_eq_add_neg]
    | insert a I ha ihI =>
      have hm : mon (insert a I) K =
          (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) • wedge (gen10 a) (mon I K) := by
        rw [wedge_gen10_mon_of_notMem ha, smul_smul]
        have hsq : (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) = 1 := by
          norm_cast; exact neg_one_pow_mul_self_int _
        rw [hsq, one_smul]
      rw [hm, algHomFromGen_smul, extDeriv_smul, extDeriv_smul, algHomFromGen_smul]
      congr 1
      rw [algHomFromGen_wedge f hf, algHomFromGen_gen10,
          extDeriv_wedge hd₂ (hf a),
          extDeriv_wedge_gen10 hd₁, algHomFromGen_sub,
          algHomFromGen_wedge f hf, algHomFromGen_wedge f hf, algHomFromGen_gen10,
          hcomm a, ihI]
      simp [sub_eq_add_neg]
  conv_lhs => rw [form_eq_sum_mon α, algHomFromGen_sum, extDeriv_sum]
  conv_rhs => rw [form_eq_sum_mon α, extDeriv_sum, algHomFromGen_sum]
  apply Finset.sum_congr rfl; intro p _
  rw [algHomFromGen_smul, extDeriv_smul, extDeriv_smul, algHomFromGen_smul, hmon]

private noncomputable def shearGenS (k : ℕ) (i : Fin (dimS k)) : BidegForm (dimS k) :=
  if 1 ≤ i.val ∧ i.val ≤ k + 1 then
    gen10 i - gen01 (Fin.ofNat (dimS k) (1 + (k + 1) + (i.val - 1)))
  else gen10 i

private noncomputable def shearInvGenS (k : ℕ) (i : Fin (dimS k)) : BidegForm (dimS k) :=
  if 1 ≤ i.val ∧ i.val ≤ k + 1 then
    gen10 i + gen01 (Fin.ofNat (dimS k) (1 + (k + 1) + (i.val - 1)))
  else gen10 i

private lemma shearGenS_isTotDeg (k : ℕ) (i : Fin (dimS k)) : IsTotDeg 1 (shearGenS k i) := by
  unfold shearGenS
  by_cases h : 1 ≤ i.val ∧ i.val ≤ k + 1
  · rw [ite_eq_left h]
    exact isTotDeg_sub (isTotDeg_mon (k := 1) (I := {i}) (K := ∅) (by simp))
      (isTotDeg_mon (k := 1) (I := ∅) (K := {_}) (by simp))
  · rw [ite_eq_right h]
    exact isTotDeg_mon (k := 1) (I := {i}) (K := ∅) (by simp)

private lemma shearInvGenS_isTotDeg (k : ℕ) (i : Fin (dimS k)) : IsTotDeg 1 (shearInvGenS k i) := by
  unfold shearInvGenS
  by_cases h : 1 ≤ i.val ∧ i.val ≤ k + 1
  · rw [ite_eq_left h]
    exact isTotDeg_add (isTotDeg_mon (k := 1) (I := {i}) (K := ∅) (by simp))
      (isTotDeg_mon (k := 1) (I := ∅) (K := {_}) (by simp))
  · rw [ite_eq_right h]
    exact isTotDeg_mon (k := 1) (I := {i}) (K := ∅) (by simp)

private lemma shearS_inv_comp (k : ℕ) (α : BidegForm (dimS k)) :
    algHomFromGen (shearGenS k) (algHomFromGen (shearInvGenS k) α) = α := by
  apply algHomFromGen_comp_eq_id _ _ (shearGenS_isTotDeg k) (shearInvGenS_isTotDeg k)
  intro i
  unfold shearInvGenS
  by_cases h : 1 ≤ i.val ∧ i.val ≤ k + 1
  · simp only [h, and_self, ↓reduceIte, algHomFromGen_add, algHomFromGen_gen10, algHomFromGen_gen01]
    have hlt : 1 + (k + 1) + (i.val - 1) < dimS k := by have := idx_dimS_lt k; omega
    have hval : (Fin.ofNat (dimS k) (1 + (k + 1) + (i.val - 1))).val =
        1 + (k + 1) + (i.val - 1) := Nat.mod_eq_of_lt hlt
    have hnot : ¬ (1 ≤ (Fin.ofNat (dimS k) (1 + (k + 1) + (i.val - 1))).val ∧
        (Fin.ofNat (dimS k) (1 + (k + 1) + (i.val - 1))).val ≤ k + 1) := by omega
    have hs1 : shearGenS k i = gen10 i - gen01 (Fin.ofNat (dimS k) (1 + (k + 1) + (i.val - 1))) := by
      unfold shearGenS; simp only [h, and_self, ↓reduceIte]
    have hs2 : shearGenS k (Fin.ofNat (dimS k) (1 + (k + 1) + (i.val - 1))) =
        gen10 (Fin.ofNat (dimS k) (1 + (k + 1) + (i.val - 1))) := by
      unfold shearGenS; simp only [hnot, ↓reduceIte]
    rw [hs1, hs2, conjForm_gen10]
    abel
  · simp only [h, ↓reduceIte, algHomFromGen_gen10]; unfold shearGenS; simp only [h, ↓reduceIte]

private lemma extDeriv_shearS (k : ℕ) (α : BidegForm (dimS k)) :
    extDeriv (dGenS k) (algHomFromGen (shearGenS k) α) =
      algHomFromGen (shearGenS k) (extDeriv (dGenSTheta k) α) := by
  apply extDeriv_algHomFromGen (dGenSTheta_totDeg_two k) (dGenS_totDeg_two k)
    (shearGenS k) (shearGenS_isTotDeg k)
  intro i
  have hf := shearGenS_isTotDeg k
  have h0_eq : shearGenS k (Fin.ofNat (dimS k) 0) = gen10 (Fin.ofNat (dimS k) 0) := by
    simp [shearGenS]
  conv_lhs => arg 2; unfold shearGenS
  conv_rhs => arg 2; unfold dGenSTheta
  dsimp only
  by_cases h0 : i.val = 0
  · have hnot : ¬ (1 ≤ i.val ∧ i.val ≤ k + 1) := by omega
    rw [ite_eq_right hnot, ite_eq_left h0, extDeriv_gen10, algHomFromGen_zero]
    unfold dGenS; simp [h0]
  · by_cases h1 : i.val ≤ k + 1
    · have hin : 1 ≤ i.val ∧ i.val ≤ k + 1 := ⟨by omega, h1⟩
      rw [ite_eq_left hin, ite_eq_right h0, ite_eq_left h1, extDeriv_sub, extDeriv_gen10, extDeriv_gen01]
      set j := i.val - 1
      set i' := Fin.ofNat (dimS k) (1 + (k + 1) + j)
      have hlt : 1 + (k + 1) + j < dimS k := by have := idx_dimS_lt k; omega
      have hval' : i'.val = 1 + (k + 1) + j := Nat.mod_eq_of_lt hlt
      have hd1 : dGenS k i = (-(weightSa k j : ℂ)) • w10 (Fin.ofNat (dimS k) 0) i +
          ((weightSa k j : ℂ) + (weightSb k j : ℂ)) • w11 (Fin.ofNat (dimS k) 0) i' := by
        unfold dGenS; simp [h0, h1, j, i']
      have hd2 : conjForm (dGenS k i') = ((weightSb k j : ℂ)) • w11 (Fin.ofNat (dimS k) 0) i' := by
        have hne0' : i'.val ≠ 0 := by omega
        have hgt1' : ¬ (i'.val ≤ k + 1) := by omega
        have hle2' : i'.val ≤ 2 * (k + 1) := by omega
        have hsub' : i'.val - (1 + (k + 1)) = j := by omega
        unfold dGenS
        simp only [hne0', hgt1', hle2', hsub', ↓reduceIte, conjForm_smul, Complex.conj_ofReal]
        congr 1
        rw [w01_10, conjForm_wedge, conjForm_gen01, conjForm_gen10, w11]
      rw [hd1, hd2, algHomFromGen_smul, w10, w11, algHomFromGen_wedge _ hf,
          algHomFromGen_gen10, algHomFromGen_gen10, h0_eq]
      have hsi : shearGenS k i = gen10 i - gen01 i' := by
        unfold shearGenS; simp only [hin, and_self, ↓reduceIte, i', j]
      rw [hsi, wedge_sub_right, add_smul, smul_sub, neg_smul, neg_smul]
      abel
    · have hnot : ¬ (1 ≤ i.val ∧ i.val ≤ k + 1) := by omega
      rw [ite_eq_right hnot, ite_eq_right h0, ite_eq_right h1, extDeriv_gen10]
      by_cases h2 : i.val ≤ 2 * (k + 1)
      · rw [ite_eq_left h2, algHomFromGen_smul, w01_10, algHomFromGen_wedge _ hf,
            algHomFromGen_gen01, algHomFromGen_gen10, h0_eq, conjForm_gen10]
        have hsi : shearGenS k i = gen10 i := by unfold shearGenS; simp only [hnot, ↓reduceIte]
        rw [hsi]; unfold dGenS; dsimp only
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]; rfl
      · rw [ite_eq_right h2]
        by_cases h3 : i.val = 2 * (k + 1) + 1
        · rw [ite_eq_left h3, algHomFromGen_smul, w10, algHomFromGen_wedge _ hf,
              algHomFromGen_gen10, algHomFromGen_gen10, h0_eq]
          have hsi : shearGenS k i = gen10 i := by unfold shearGenS; simp only [hnot, ↓reduceIte]
          rw [hsi]; unfold dGenS; dsimp only
          rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]; rfl
        · rw [ite_eq_right h3, algHomFromGen_smul, w10, algHomFromGen_wedge _ hf,
              algHomFromGen_gen10, algHomFromGen_gen10, h0_eq]
          have hsi : shearGenS k i = gen10 i := by unfold shearGenS; simp only [hnot, ↓reduceIte]
          rw [hsi]; unfold dGenS; dsimp only
          rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; rfl

private lemma extDeriv_shearSInv (k : ℕ) (α : BidegForm (dimS k)) :
    extDeriv (dGenSTheta k) (algHomFromGen (shearInvGenS k) α) =
      algHomFromGen (shearInvGenS k) (extDeriv (dGenS k) α) := by
  have h1 := extDeriv_shearS k (algHomFromGen (shearInvGenS k) α)
  rw [shearS_inv_comp] at h1
  have h2 := congrArg (algHomFromGen (shearInvGenS k)) h1
  have hinv : ∀ β, algHomFromGen (shearInvGenS k) (algHomFromGen (shearGenS k) β) = β := by
    intro β
    apply algHomFromGen_comp_eq_id _ _ (shearInvGenS_isTotDeg k) (shearGenS_isTotDeg k)
    intro i
    unfold shearGenS
    by_cases h : 1 ≤ i.val ∧ i.val ≤ k + 1
    · simp only [h, and_self, ↓reduceIte, algHomFromGen_sub, algHomFromGen_gen10, algHomFromGen_gen01]
      have hlt : 1 + (k + 1) + (i.val - 1) < dimS k := by have := idx_dimS_lt k; omega
      have hval : (Fin.ofNat (dimS k) (1 + (k + 1) + (i.val - 1))).val =
          1 + (k + 1) + (i.val - 1) := Nat.mod_eq_of_lt hlt
      have hnot : ¬ (1 ≤ (Fin.ofNat (dimS k) (1 + (k + 1) + (i.val - 1))).val ∧
          (Fin.ofNat (dimS k) (1 + (k + 1) + (i.val - 1))).val ≤ k + 1) := by omega
      have hs1 : shearInvGenS k i = gen10 i + gen01 (Fin.ofNat (dimS k) (1 + (k + 1) + (i.val - 1))) := by
        unfold shearInvGenS; simp only [h, and_self, ↓reduceIte]
      have hs2 : shearInvGenS k (Fin.ofNat (dimS k) (1 + (k + 1) + (i.val - 1))) =
          gen10 (Fin.ofNat (dimS k) (1 + (k + 1) + (i.val - 1))) := by
        unfold shearInvGenS; simp only [hnot, ↓reduceIte]
      rw [hs1, hs2, conjForm_gen10]
      abel
    · simp only [h, ↓reduceIte, algHomFromGen_gen10]; unfold shearInvGenS; simp only [h, ↓reduceIte]
  rw [hinv] at h2
  exact h2.symm

/-! #### Witness `xS k` via Ordered `tauSTheta k S` and Coefficient Extraction at `(∅, targetK k)` -/

private def thetaBasisS (k : ℕ) (S : Finset (Fin (k + 1))) : BidegBasis (dimS k) :=
  ((Finset.univ.filter fun j : Fin (k + 1) => j ∉ S).image
      (fun j => Fin.ofNat (dimS k) (1 + j.val)),
   (Finset.univ.filter fun j : Fin (k + 1) => j ∈ S).image
      (fun j => Fin.ofNat (dimS k) (1 + (k + 1) + j.val)))

private def targetK (k : ℕ) : Finset (Fin (dimS k)) :=
  Finset.univ.image fun j : Fin (k + 1) => Fin.ofNat (dimS k) (1 + (k + 1) + j.val)

private def baseI (k : ℕ) : Finset (Fin (dimS k)) :=
  Finset.univ.image fun j : Fin (k + 1) => Fin.ofNat (dimS k) (1 + j.val)

private lemma thetaBasisS_not_zero (k : ℕ) (S : Finset (Fin (k + 1))) :
    Fin.ofNat (dimS k) 0 ∉ (thetaBasisS k S).1 ∧ Fin.ofNat (dimS k) 0 ∉ (thetaBasisS k S).2 := by
  unfold thetaBasisS
  constructor
  · intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have hlt : 1 + j.val < dimS k := by have := idx_dimS_lt k; omega
    have := congrArg Fin.val hj
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hlt, Nat.zero_mod] at this
    omega
  · intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have hlt : 1 + (k + 1) + j.val < dimS k := by have := idx_dimS_lt k; omega
    have := congrArg Fin.val hj
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hlt, Nat.zero_mod] at this
    omega

private lemma thetaBasisS_weightP (k : ℕ) (S : Finset (Fin (k + 1))) :
    (thetaBasisS k S).1.sum (thetaWeightP k) + (thetaBasisS k S).2.sum (thetaWeightQ k) =
      deltaReal k S := by
  have hinj1 : Function.Injective (fun j : Fin (k + 1) => Fin.ofNat (dimS k) (1 + j.val)) := by
    intro a b hab
    have ha : 1 + a.val < dimS k := by have := idx_dimS_lt k; omega
    have hb : 1 + b.val < dimS k := by have := idx_dimS_lt k; omega
    have := congrArg Fin.val hab
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact Fin.ext (by omega)
  have hinj2 : Function.Injective
      (fun j : Fin (k + 1) => Fin.ofNat (dimS k) (1 + (k + 1) + j.val)) := by
    intro a b hab
    have ha : 1 + (k + 1) + a.val < dimS k := by have := idx_dimS_lt k; omega
    have hb : 1 + (k + 1) + b.val < dimS k := by have := idx_dimS_lt k; omega
    have := congrArg Fin.val hab
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact Fin.ext (by omega)
  unfold thetaBasisS deltaReal deltaInt
  rw [Finset.sum_image (fun a _ b _ h => hinj1 h),
      Finset.sum_image (fun a _ b _ h => hinj2 h)]
  have h1 : ∀ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j ∉ S),
      thetaWeightP k (Fin.ofNat (dimS k) (1 + j.val)) =
        ((-weightSaInt k j.val : ℤ) : ℝ) * goldenT0 := by
    intro j _
    have hlt : 1 + j.val < dimS k := by have := idx_dimS_lt k; omega
    have hval : (Fin.ofNat (dimS k) (1 + j.val)).val = 1 + j.val := Nat.mod_eq_of_lt hlt
    unfold thetaWeightP
    simp only [hval, show 1 + j.val ≠ 0 by omega, show 1 + j.val ≤ k + 1 by omega, ↓reduceIte,
      show 1 + j.val - 1 = j.val by omega, weightSa_eq]
    push_cast; ring
  have h2 : ∀ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j ∈ S),
      thetaWeightQ k (Fin.ofNat (dimS k) (1 + (k + 1) + j.val)) =
        ((weightSbInt k j.val : ℤ) : ℝ) * goldenT0 := by
    intro j _
    have hlt : 1 + (k + 1) + j.val < dimS k := by have := idx_dimS_lt k; omega
    have hval : (Fin.ofNat (dimS k) (1 + (k + 1) + j.val)).val = 1 + (k + 1) + j.val :=
      Nat.mod_eq_of_lt hlt
    unfold thetaWeightQ
    simp only [hval, show 1 + (k + 1) + j.val ≠ 0 by omega,
      show ¬ (1 + (k + 1) + j.val ≤ k + 1) by omega,
      show 1 + (k + 1) + j.val ≤ 2 * (k + 1) by omega, ↓reduceIte,
      show 1 + (k + 1) + j.val - (1 + (k + 1)) = j.val by omega, weightSb_eq]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  rw [Int.cast_sum, Finset.sum_mul, add_comm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (k + 1) => j ∈ S)]
  congr 1
  · apply Finset.sum_congr rfl; intro j hj
    rw [ite_eq_left (Finset.mem_filter.mp hj).2]
  · apply Finset.sum_congr rfl; intro j hj
    rw [ite_eq_right (Finset.mem_filter.mp hj).2]

/-- Ordered fiber monomial `∏_{j=0}^k (if j ∈ S then θ̄^{1+kp+j} else θ^{1+j})`. -/
private noncomputable def tauSTheta (k : ℕ) (S : Finset (Fin (k + 1))) : BidegForm (dimS k) :=
  (List.finRange (k + 1)).foldr
    (fun j acc =>
      wedge (if j ∈ S then gen01 (Fin.ofNat (dimS k) (1 + (k + 1) + j.val))
             else gen10 (Fin.ofNat (dimS k) (1 + j.val))) acc)
    (oneForm (dimS k))

private lemma tauSTheta_isTotDeg (k : ℕ) (S : Finset (Fin (k + 1))) :
    IsTotDeg (k + 1) (tauSTheta k S) := by
  unfold tauSTheta
  have h1 : ∀ j : Fin (k + 1), IsTotDeg 1
      (if j ∈ S then gen01 (Fin.ofNat (dimS k) (1 + (k + 1) + j.val))
       else gen10 (Fin.ofNat (dimS k) (1 + j.val))) := by
    intro j
    by_cases hj : j ∈ S
    · rw [ite_eq_left hj]; exact isTotDeg_mon (k := 1) (I := ∅) (K := {_}) (by simp)
    · rw [ite_eq_right hj]; exact isTotDeg_mon (k := 1) (I := {_}) (K := ∅) (by simp)
  have hfold : ∀ (L : List (Fin (k + 1))),
      IsTotDeg L.length (L.foldr (fun j acc =>
        wedge (if j ∈ S then gen01 (Fin.ofNat (dimS k) (1 + (k + 1) + j.val))
               else gen10 (Fin.ofNat (dimS k) (1 + j.val))) acc) (oneForm (dimS k))) := by
    intro L
    induction L with
    | nil => exact isTotDeg_mon (I := ∅) (K := ∅) rfl
    | cons a L ih => simpa [Nat.add_comm] using isTotDeg_wedge (h1 a) ih
  simpa [List.length_finRange] using hfold (List.finRange (k + 1))

private lemma extDeriv_dGenSTheta_tauSTheta (k : ℕ) (S : Finset (Fin (k + 1))) :
    extDeriv (dGenSTheta k) (tauSTheta k S) =
      (deltaReal k S : ℂ) • wedge (gen10 (Fin.ofNat (dimS k) 0)) (tauSTheta k S) := by
  have hDeg := dGenSTheta_totDeg_two k
  have hfactor : ∀ j : Fin (k + 1),
      let u := if j ∈ S then gen01 (Fin.ofNat (dimS k) (1 + (k + 1) + j.val))
               else gen10 (Fin.ofNat (dimS k) (1 + j.val))
      let w : ℝ := (if j ∈ S then weightSbInt k j.val else -weightSaInt k j.val : ℤ) * goldenT0
      IsTotDeg 1 u ∧ extDeriv (dGenSTheta k) u = (w : ℂ) • wedge (gen10 (Fin.ofNat (dimS k) 0)) u := by
    intro j u w
    refine ⟨?_, ?_⟩
    · dsimp only [u]
      by_cases hj : j ∈ S
      · rw [ite_eq_left hj]; exact isTotDeg_mon (k := 1) (I := ∅) (K := {_}) (by simp)
      · rw [ite_eq_right hj]; exact isTotDeg_mon (k := 1) (I := {_}) (K := ∅) (by simp)
    · dsimp only [u, w]
      by_cases hj : j ∈ S
      · rw [ite_eq_left hj, ite_eq_left hj, extDeriv_gen01, conjForm_dGenSTheta_eq_weights]
        have hlt : 1 + (k + 1) + j.val < dimS k := by have := idx_dimS_lt k; omega
        have hval : (Fin.ofNat (dimS k) (1 + (k + 1) + j.val)).val = 1 + (k + 1) + j.val :=
          Nat.mod_eq_of_lt hlt
        have hp : thetaWeightP k (Fin.ofNat (dimS k) (1 + (k + 1) + j.val)) = 0 := by
          unfold thetaWeightP
          simp only [hval, show 1 + (k + 1) + j.val ≠ 0 by omega,
            show ¬ (1 + (k + 1) + j.val ≤ k + 1) by omega,
            show 1 + (k + 1) + j.val ≤ 2 * (k + 1) by omega, ↓reduceIte]
        have hq : thetaWeightQ k (Fin.ofNat (dimS k) (1 + (k + 1) + j.val)) =
            (weightSbInt k j.val : ℝ) * goldenT0 := by
          unfold thetaWeightQ
          simp only [hval, show 1 + (k + 1) + j.val ≠ 0 by omega,
            show ¬ (1 + (k + 1) + j.val ≤ k + 1) by omega,
            show 1 + (k + 1) + j.val ≤ 2 * (k + 1) by omega,
            show 1 + (k + 1) + j.val - (1 + (k + 1)) = j.val by omega, ↓reduceIte, weightSb_eq]
        rw [hp, hq]; simp
      · rw [ite_eq_right hj, ite_eq_right hj, extDeriv_gen10, dGenSTheta_eq_weights]
        have hlt : 1 + j.val < dimS k := by have := idx_dimS_lt k; omega
        have hval : (Fin.ofNat (dimS k) (1 + j.val)).val = 1 + j.val := Nat.mod_eq_of_lt hlt
        have hp : thetaWeightP k (Fin.ofNat (dimS k) (1 + j.val)) =
            ((-weightSaInt k j.val : ℤ) : ℝ) * goldenT0 := by
          unfold thetaWeightP
          simp only [hval, show 1 + j.val ≠ 0 by omega, show 1 + j.val ≤ k + 1 by omega,
            show 1 + j.val - 1 = j.val by omega, ↓reduceIte, weightSa_eq]
          push_cast; ring
        have hq : thetaWeightQ k (Fin.ofNat (dimS k) (1 + j.val)) = 0 := by
          unfold thetaWeightQ
          simp only [hval, show 1 + j.val ≠ 0 by omega, show 1 + j.val ≤ k + 1 by omega, ↓reduceIte]
        rw [hp, hq, w10]; simp
  have hfold : ∀ (L : List (Fin (k + 1))),
      extDeriv (dGenSTheta k) (L.foldr (fun j acc =>
        wedge (if j ∈ S then gen01 (Fin.ofNat (dimS k) (1 + (k + 1) + j.val))
               else gen10 (Fin.ofNat (dimS k) (1 + j.val))) acc) (oneForm (dimS k))) =
      ((L.map fun j => ((if j ∈ S then weightSbInt k j.val else -weightSaInt k j.val : ℤ) : ℝ) *
        goldenT0).sum : ℂ) •
        wedge (gen10 (Fin.ofNat (dimS k) 0)) (L.foldr (fun j acc =>
          wedge (if j ∈ S then gen01 (Fin.ofNat (dimS k) (1 + (k + 1) + j.val))
                 else gen10 (Fin.ofNat (dimS k) (1 + j.val))) acc) (oneForm (dimS k))) := by
    intro L
    induction L with
    | nil => simp [extDeriv_one]
    | cons j L ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons, Complex.ofReal_add]
      obtain ⟨huDeg, hdu⟩ := hfactor j
      rw [extDeriv_wedge hDeg huDeg, hdu, ih, wedge_smul_left, wedge_smul_right,
          wedge_assoc, smul_comm (((-1 : ℤ) ^ 1 : ℤ) : ℂ)]
      have hcomm : ∀ (acc : BidegForm (dimS k)),
          wedge (if j ∈ S then gen01 (Fin.ofNat (dimS k) (1 + (k + 1) + j.val))
                 else gen10 (Fin.ofNat (dimS k) (1 + j.val)))
            (wedge (gen10 (Fin.ofNat (dimS k) 0)) acc) =
          -(wedge (gen10 (Fin.ofNat (dimS k) 0))
            (wedge (if j ∈ S then gen01 (Fin.ofNat (dimS k) (1 + (k + 1) + j.val))
                    else gen10 (Fin.ofNat (dimS k) (1 + j.val))) acc)) := by
        intro acc
        rw [← wedge_assoc, ← wedge_assoc]
        have hc : wedge (if j ∈ S then gen01 (Fin.ofNat (dimS k) (1 + (k + 1) + j.val))
                else gen10 (Fin.ofNat (dimS k) (1 + j.val)))
              (gen10 (Fin.ofNat (dimS k) 0)) =
            (((-1 : ℤ) ^ (1 * 1) : ℤ) : ℂ) •
              wedge (gen10 (Fin.ofNat (dimS k) 0))
                (if j ∈ S then gen01 (Fin.ofNat (dimS k) (1 + (k + 1) + j.val))
                 else gen10 (Fin.ofNat (dimS k) (1 + j.val))) :=
          wedge_graded_comm huDeg
            (isTotDeg_mon (k := 1) (I := {Fin.ofNat (dimS k) 0}) (K := ∅) (by simp))
        rw [hc]; simp [wedge_neg_left]
      rw [hcomm]; simp [add_smul]
  unfold tauSTheta
  rw [hfold]
  congr 2
  unfold deltaReal deltaInt
  rw [Int.cast_sum, Finset.sum_mul]
  have hperm : ∀ {α : Type} [DecidableEq α] (L : List α) (f : α → ℝ), L.Nodup →
      (L.map f).sum = L.toFinset.sum f := by
    intro α _ L f hnd
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (by simpa using hnd.1), ih hnd.2]
  have huniv_eq : (List.finRange (k + 1)).toFinset = (Finset.univ : Finset (Fin (k + 1))) := by
    ext x; simp
  rw [← huniv_eq]
  exact hperm (List.finRange (k + 1))
    (fun (j : Fin (k + 1)) =>
      ((if j ∈ S then weightSbInt k j.val else -weightSaInt k j.val : ℤ) : ℝ) * goldenT0)
    (List.nodup_finRange (k + 1))

private lemma foldr_sum_powerset_gen {n : ℕ} {α : Type*} [DecidableEq α]
    (u v : α → BidegForm n) :
    ∀ (L : List α), L.Nodup →
      L.foldr (fun j acc => wedge (u j + v j) acc) (oneForm n) =
        L.toFinset.powerset.sum fun S =>
          L.foldr (fun j acc => wedge (if j ∈ S then v j else u j) acc) (oneForm n)
  | [], _ => by simp
  | a :: L, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.foldr_cons, List.toFinset_cons]
    have ha : a ∉ L.toFinset := by simpa using hnd.1
    rw [foldr_sum_powerset_gen u v L hnd.2, wedge_add_left, wedge_sum_right, wedge_sum_right,
        Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (fun S₁ hS₁ S₂ hS₂ h => by
        have := congrArg (fun T => T.erase a) h
        have h1 : a ∉ S₁ := fun hm => ha (Finset.mem_powerset.mp hS₁ hm)
        have h2 : a ∉ S₂ := fun hm => ha (Finset.mem_powerset.mp hS₂ hm)
        rwa [Finset.erase_insert h1, Finset.erase_insert h2] at this)]
      refine congrArg₂ (· + ·) ?_ ?_
      · apply Finset.sum_congr rfl; intro S hS
        have haS : a ∉ S := fun hm => ha (Finset.mem_powerset.mp hS hm)
        simp only [haS, ↓reduceIte]
      · apply Finset.sum_congr rfl; intro S _
        simp only [Finset.mem_insert_self, ↓reduceIte]
        congr 1
        have hcongr : ∀ j ∈ L, (j ∈ insert a S) ↔ (j ∈ S) := by
          intro j hj
          have hjne : j ≠ a := fun h => hnd.1 (h ▸ hj)
          simp [hjne]
        have hfold_congr : ∀ (L' : List α), (∀ j ∈ L', (j ∈ insert a S) ↔ (j ∈ S)) →
            L'.foldr (fun j acc => wedge (if j ∈ S then v j else u j) acc) (oneForm n) =
              L'.foldr (fun j acc => wedge (if j ∈ insert a S then v j else u j) acc) (oneForm n) := by
          intro L' hc
          induction L' with
          | nil => rfl
          | cons b L'' ih' =>
            simp only [List.foldr_cons]
            rw [if_congr (hc b List.mem_cons_self).symm rfl rfl,
                ih' (fun j hj => hc j (List.mem_cons_of_mem b hj))]
        exact hfold_congr L hcongr
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      obtain ⟨S', _, rfl⟩ := Finset.mem_image.mp hS2
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a S'))

private lemma sum_tauSTheta_eq (k : ℕ) :
    (Finset.univ.sum fun S : Finset (Fin (k + 1)) => tauSTheta k S) =
      algHomFromGen (shearInvGenS k) (mon (baseI k) ∅) := by
  have h1 := foldr_sum_powerset_gen
    (fun j : Fin (k + 1) => gen10 (Fin.ofNat (dimS k) (1 + j.val)))
    (fun j : Fin (k + 1) => gen01 (Fin.ofNat (dimS k) (1 + (k + 1) + j.val)))
    (List.finRange (k + 1)) (List.nodup_finRange (k + 1))
  have hpow : (List.finRange (k + 1)).toFinset.powerset = (Finset.univ : Finset (Finset (Fin (k + 1)))) := by
    ext S; simp
  rw [hpow] at h1
  unfold tauSTheta
  rw [← h1, algHomFromGen_mon]
  have hKempty : ((List.finRange (dimS k)).filter fun j => j ∈ (∅ : Finset (Fin (dimS k)))) = [] := by
    simp
  rw [hKempty, List.foldr_nil, wedge_one_right]
  have hlist : ((List.finRange (dimS k)).filter fun i => i ∈ baseI k) =
      (List.finRange (k + 1)).map (fun j => Fin.ofNat (dimS k) (1 + j.val)) := by
    apply list_eq_of_pairwise_lt ((List.pairwise_lt_finRange _).filter _)
    · rw [List.pairwise_map]
      refine (List.pairwise_lt_finRange (k + 1)).imp ?_
      intro a b hab
      have ha : 1 + a.val < dimS k := by have := idx_dimS_lt k; omega
      have hb : 1 + b.val < dimS k := by have := idx_dimS_lt k; omega
      change (Fin.ofNat (dimS k) (1 + a.val)).val < (Fin.ofNat (dimS k) (1 + b.val)).val
      simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
      have : a.val < b.val := hab
      omega
    · intro x
      simp [baseI]
  rw [hlist, List.foldr_map]
  have hfn : (fun (j : Fin (k + 1)) (acc : BidegForm (dimS k)) =>
      wedge (gen10 (Fin.ofNat (dimS k) (1 + j.val)) +
             gen01 (Fin.ofNat (dimS k) (1 + (k + 1) + j.val))) acc) =
      (fun (j : Fin (k + 1)) (acc : BidegForm (dimS k)) =>
        wedge (shearInvGenS k (Fin.ofNat (dimS k) (1 + j.val))) acc) := by
    funext j acc
    have hjlt : 1 + j.val < dimS k := by have := idx_dimS_lt k; omega
    have hjval : (Fin.ofNat (dimS k) (1 + j.val)).val = 1 + j.val := Nat.mod_eq_of_lt hjlt
    have hin : 1 ≤ (Fin.ofNat (dimS k) (1 + j.val)).val ∧
        (Fin.ofNat (dimS k) (1 + j.val)).val ≤ k + 1 := by omega
    unfold shearInvGenS
    rw [ite_eq_left hin, hjval, show 1 + j.val - 1 = j.val by omega]
  rw [hfn]

private lemma bidegProj_0_wedge {n d₁ d₂ : ℕ} {α β : BidegForm n}
    (hα : IsTotDeg d₁ α) (hβ : IsTotDeg d₂ β) :
    bidegProj 0 (d₁ + d₂) (wedge α β) =
      wedge (bidegProj 0 d₁ α) (bidegProj 0 d₂ β) := by
  conv_lhs => rw [form_eq_sum_mon α, wedge_sum_left, bidegProj_sum]
  conv_rhs => rw [form_eq_sum_mon α, bidegProj_sum, wedge_sum_left]
  apply Finset.sum_congr rfl; intro p hp
  have hpd1 := hα p hp
  rw [wedge_smul_left, bidegProj_smul, bidegProj_smul, wedge_smul_left]; congr 1
  conv_lhs => rw [form_eq_sum_mon β, wedge_sum_right, bidegProj_sum]
  conv_rhs => rw [form_eq_sum_mon β, bidegProj_sum, wedge_sum_right]
  apply Finset.sum_congr rfl; intro q hq
  have hqd2 := hβ q hq
  rw [wedge_smul_right, bidegProj_smul, bidegProj_smul, wedge_smul_right]; congr 1
  rw [bidegProj_mon, bidegProj_mon]
  by_cases hp0 : p.1.card = 0
  · have hpq : p.2.card = d₁ := by omega
    rw [ite_eq_left ⟨hp0, hpq⟩]
    by_cases hq0 : q.1.card = 0
    · have hqq : q.2.card = d₂ := by omega
      rw [ite_eq_left ⟨hq0, hqq⟩, bidegProj_of_isBideg]
      have hw := isBideg_wedge (isBideg_mon hp0 hpq) (isBideg_mon hq0 hqq)
      simpa using hw
    · rw [ite_eq_right (by omega), wedge_zero_right, bidegProj_eq_zero_of_isBideg_ne
          (isBideg_wedge (isBideg_mon rfl rfl) (isBideg_mon rfl rfl)) (Or.inl (by omega))]
  · rw [ite_eq_right (by omega), wedge_zero_left, bidegProj_eq_zero_of_isBideg_ne
        (isBideg_wedge (isBideg_mon rfl rfl) (isBideg_mon rfl rfl)) (Or.inl (by omega))]

private lemma bidegProj_0_foldr {n : ℕ} {ι : Type*} (g : ι → BidegForm n)
    (hg : ∀ i, IsTotDeg 1 (g i)) (L : List ι) :
    bidegProj 0 L.length (L.foldr (fun i acc => wedge (g i) acc) (oneForm n)) =
      L.foldr (fun i acc => wedge (bidegProj 0 1 (g i)) acc) (oneForm n) := by
  induction L with
  | nil =>
    change bidegProj 0 0 (oneForm n) = oneForm n
    exact bidegProj_of_isBideg (isBideg_mon rfl rfl)
  | cons a L ih =>
    have hdegL : IsTotDeg L.length (L.foldr (fun i acc => wedge (g i) acc) (oneForm n)) := by
      clear ih
      induction L with
      | nil => exact isTotDeg_mon (I := ∅) (K := ∅) rfl
      | cons b L' ih' => simpa [Nat.add_comm] using isTotDeg_wedge (hg b) ih'
    simp only [List.length_cons, List.foldr_cons]
    rw [show L.length + 1 = 1 + L.length by omega, bidegProj_0_wedge (hg a) hdegL, ih]

private lemma bidegProj_0_shearGenS (k : ℕ) (i : Fin (dimS k)) :
    bidegProj 0 1 (shearGenS k i) =
      if 1 ≤ i.val ∧ i.val ≤ k + 1 then
        -(gen01 (Fin.ofNat (dimS k) (1 + (k + 1) + (i.val - 1))))
      else 0 := by
  unfold shearGenS
  by_cases h : 1 ≤ i.val ∧ i.val ≤ k + 1
  · rw [ite_eq_left h, ite_eq_left h, bidegProj_sub]
    have h1 : bidegProj 0 1 (gen10 i) = 0 :=
      bidegProj_eq_zero_of_isBideg_ne
        (isBideg_mon (p := 1) (q := 0) (I := {i}) (K := ∅) (by simp) (by simp)) (Or.inl (by omega))
    have h2 : bidegProj 0 1 (gen01 (Fin.ofNat (dimS k) (1 + (k + 1) + (i.val - 1)))) =
        gen01 (Fin.ofNat (dimS k) (1 + (k + 1) + (i.val - 1))) :=
      bidegProj_of_isBideg (isBideg_mon (p := 0) (q := 1) (I := ∅) (K := {_}) (by simp) (by simp))
    rw [h1, h2, zero_sub]
  · rw [ite_eq_right h, ite_eq_right h]
    exact bidegProj_eq_zero_of_isBideg_ne
      (isBideg_mon (p := 1) (q := 0) (I := {i}) (K := ∅) (by simp) (by simp)) (Or.inl (by omega))

private lemma bidegProj_0_conj_shearGenS (k : ℕ) (j : Fin (dimS k)) :
    bidegProj 0 1 (conjForm (shearGenS k j)) = gen01 j := by
  unfold shearGenS
  by_cases h : 1 ≤ j.val ∧ j.val ≤ k + 1
  · rw [ite_eq_left h, conjForm_sub, conjForm_gen10, conjForm_gen01, bidegProj_sub]
    have h1 : bidegProj 0 1 (gen01 j) = gen01 j :=
      bidegProj_of_isBideg (isBideg_mon (p := 0) (q := 1) (I := ∅) (K := {j}) (by simp) (by simp))
    have h2 : bidegProj 0 1 (gen10 (Fin.ofNat (dimS k) (1 + (k + 1) + (j.val - 1)))) = 0 :=
      bidegProj_eq_zero_of_isBideg_ne
        (isBideg_mon (p := 1) (q := 0) (I := {_}) (K := ∅) (by simp) (by simp)) (Or.inl (by omega))
    rw [h1, h2, sub_zero]
  · rw [ite_eq_right h, conjForm_gen10]
    exact bidegProj_of_isBideg
      (isBideg_mon (p := 0) (q := 1) (I := ∅) (K := {j}) (by simp) (by simp))

private lemma shearS_tauSTheta_targetCoeff (k : ℕ) (S : Finset (Fin (k + 1))) :
    algHomFromGen (shearGenS k) (tauSTheta k S) (∅, targetK k) =
      (((-1 : ℤ) ^ (k + 1 - S.card) : ℤ) : ℂ) := by
  have htargetCard : (targetK k).card = k + 1 := by
    unfold targetK
    rw [Finset.card_image_of_injective _ (fun a b hab => by
      have ha : 1 + (k + 1) + a.val < dimS k := by have := idx_dimS_lt k; omega
      have hb : 1 + (k + 1) + b.val < dimS k := by have := idx_dimS_lt k; omega
      have := congrArg Fin.val hab
      simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      exact Fin.ext (by omega)), Finset.card_univ, Fintype.card_fin]
  have hproj_eq : algHomFromGen (shearGenS k) (tauSTheta k S) (∅, targetK k) =
      bidegProj 0 (k + 1) (algHomFromGen (shearGenS k) (tauSTheta k S)) (∅, targetK k) := by
    rw [bidegProj_apply]; simp [htargetCard]
  rw [hproj_eq]
  have hhom_fold : ∀ (L : List (Fin (k + 1))),
      algHomFromGen (shearGenS k) (L.foldr (fun j acc =>
        wedge (if j ∈ S then gen01 (Fin.ofNat (dimS k) (1 + (k + 1) + j.val))
               else gen10 (Fin.ofNat (dimS k) (1 + j.val))) acc) (oneForm (dimS k))) =
      L.foldr (fun j acc =>
        wedge (if j ∈ S then conjForm (shearGenS k (Fin.ofNat (dimS k) (1 + (k + 1) + j.val)))
               else shearGenS k (Fin.ofNat (dimS k) (1 + j.val))) acc) (oneForm (dimS k)) := by
    intro L
    induction L with
    | nil => exact algHomFromGen_one _
    | cons j L ih =>
      simp only [List.foldr_cons]
      rw [algHomFromGen_wedge _ (shearGenS_isTotDeg k), ih]
      congr 1
      by_cases hj : j ∈ S
      · rw [ite_eq_left hj, ite_eq_left hj]; exact algHomFromGen_gen01 _ _
      · rw [ite_eq_right hj, ite_eq_right hj]; exact algHomFromGen_gen10 _ _
  unfold tauSTheta
  rw [hhom_fold]
  have hbp := bidegProj_0_foldr
    (fun j : Fin (k + 1) =>
      if j ∈ S then conjForm (shearGenS k (Fin.ofNat (dimS k) (1 + (k + 1) + j.val)))
      else shearGenS k (Fin.ofNat (dimS k) (1 + j.val)))
    (fun j => by
      by_cases hj : j ∈ S
      · simp only [hj, ↓reduceIte]; exact isTotDeg_conjForm (shearGenS_isTotDeg k _)
      · simp only [hj, ↓reduceIte]; exact shearGenS_isTotDeg k _)
    (List.finRange (k + 1))
  rw [List.length_finRange] at hbp
  rw [hbp]
  have hstep : ∀ (L : List (Fin (k + 1))), L.Pairwise (· < ·) →
      L.foldr (fun j acc =>
        wedge (bidegProj 0 1 (if j ∈ S then conjForm (shearGenS k (Fin.ofNat (dimS k) (1 + (k + 1) + j.val)))
                              else shearGenS k (Fin.ofNat (dimS k) (1 + j.val)))) acc) (oneForm (dimS k)) =
      (((-1 : ℤ) ^ (L.filter fun j => decide (j ∉ S)).length : ℤ) : ℂ) •
        mon ∅ (L.toFinset.image fun j => Fin.ofNat (dimS k) (1 + (k + 1) + j.val)) := by
    intro L hsort
    induction L with
    | nil => simp [oneForm]
    | cons a L ih =>
      rw [List.pairwise_cons] at hsort
      simp only [List.foldr_cons, List.toFinset_cons, Finset.image_insert, ih hsort.2]
      set fa := Fin.ofNat (dimS k) (1 + (k + 1) + a.val)
      have hfa_lt : 1 + (k + 1) + a.val < dimS k := by have := idx_dimS_lt k; omega
      have hfa_val : fa.val = 1 + (k + 1) + a.val := Nat.mod_eq_of_lt hfa_lt
      have hfa_lt_all : ∀ x ∈ L.toFinset.image (fun b : Fin (k + 1) => Fin.ofNat (dimS k) (1 + (k + 1) + b.val)),
          fa < x := by
        intro x hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
        have hbL : b ∈ L := List.mem_toFinset.mp hb
        have hab : a < b := hsort.1 b hbL
        have hfb_lt : 1 + (k + 1) + b.val < dimS k := by have := idx_dimS_lt k; omega
        change fa.val < (Fin.ofNat (dimS k) (1 + (k + 1) + b.val)).val
        rw [hfa_val, Fin.val_ofNat, Nat.mod_eq_of_lt hfb_lt]
        have : a.val < b.val := hab
        omega
      have hnot : fa ∉ L.toFinset.image (fun b : Fin (k + 1) => Fin.ofNat (dimS k) (1 + (k + 1) + b.val)) :=
        fun h => lt_irrefl fa (hfa_lt_all fa h)
      have hpos : posIn fa (L.toFinset.image (fun b : Fin (k + 1) => Fin.ofNat (dimS k) (1 + (k + 1) + b.val))) = 0 := by
        unfold posIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx; exact not_lt.mpr (le_of_lt (hfa_lt_all x hx))
      by_cases ha : a ∈ S
      · rw [ite_eq_left ha, bidegProj_0_conj_shearGenS, wedge_smul_right, wedge_gen01_mon_of_notMem hnot,
            Finset.card_empty, zero_add, hpos, pow_zero, Int.cast_one, one_smul]
        simp [ha]
      · rw [ite_eq_right ha, bidegProj_0_shearGenS]
        have ha1_lt : 1 + a.val < dimS k := by have := idx_dimS_lt k; omega
        have ha1_val : (Fin.ofNat (dimS k) (1 + a.val)).val = 1 + a.val := Nat.mod_eq_of_lt ha1_lt
        have hin : 1 ≤ (Fin.ofNat (dimS k) (1 + a.val)).val ∧
            (Fin.ofNat (dimS k) (1 + a.val)).val ≤ k + 1 := by omega
        rw [ite_eq_left hin]
        have hsub : 1 + (k + 1) + ((Fin.ofNat (dimS k) (1 + a.val)).val - 1) = 1 + (k + 1) + a.val := by
          omega
        rw [hsub, wedge_neg_left, wedge_smul_right, wedge_gen01_mon_of_notMem hnot,
            Finset.card_empty, zero_add, hpos, pow_zero, Int.cast_one, one_smul]
        simp only [List.filter_cons, ha, not_false_eq_true, decide_true, ↓reduceIte, List.length_cons,
          pow_succ, Int.cast_neg, mul_neg, mul_one, neg_smul]
  rw [hstep _ (List.pairwise_lt_finRange (k + 1))]
  have himg : (List.finRange (k + 1)).toFinset.image
      (fun j : Fin (k + 1) => Fin.ofNat (dimS k) (1 + (k + 1) + j.val)) = targetK k := by
    unfold targetK; congr 1; ext x; simp
  have hflt : ((List.finRange (k + 1)).filter fun j => decide (j ∉ S)).length = k + 1 - S.card := by
    have hnd := (List.nodup_finRange (k + 1)).filter (fun j => decide (j ∉ S))
    rw [← List.toFinset_card_of_nodup hnd]
    have hset : ((List.finRange (k + 1)).filter fun j => decide (j ∉ S)).toFinset = Sᶜ := by
      ext j; simp
    rw [hset, Finset.card_compl, Fintype.card_fin]
  rw [himg, hflt, Finsupp.smul_apply, mon_apply_self, smul_eq_mul, mul_one]

private lemma shearS_mon_targetCoeff_zero_of_ne (k : ℕ) (I K : Finset (Fin (dimS k)))
    (hne : ∀ S : Finset (Fin (k + 1)), (I, K) ≠ thetaBasisS k S) :
    algHomFromGen (shearGenS k) (mon I K) (∅, targetK k) = 0 := by
  have htargetCard : (targetK k).card = k + 1 := by
    unfold targetK
    rw [Finset.card_image_of_injective _ (fun a b hab => by
      have ha : 1 + (k + 1) + a.val < dimS k := by have := idx_dimS_lt k; omega
      have hb : 1 + (k + 1) + b.val < dimS k := by have := idx_dimS_lt k; omega
      have := congrArg Fin.val hab
      simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      exact Fin.ext (by omega)), Finset.card_univ, Fintype.card_fin]
  by_cases hdeg : I.card + K.card = k + 1
  · have hproj_eq : algHomFromGen (shearGenS k) (mon I K) (∅, targetK k) =
        bidegProj 0 (k + 1) (algHomFromGen (shearGenS k) (mon I K)) (∅, targetK k) := by
      rw [bidegProj_apply]; simp [htargetCard]
    rw [hproj_eq, algHomFromGen_mon]
    have hlenI : ((List.finRange (dimS k)).filter fun i => i ∈ I).length = I.card := by
      have hnd := (List.nodup_finRange (dimS k)).filter (fun i => i ∈ I)
      rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext x; simp
    have hlenK : ((List.finRange (dimS k)).filter fun j => j ∈ K).length = K.card := by
      have hnd := (List.nodup_finRange (dimS k)).filter (fun j => j ∈ K)
      rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext x; simp
    rw [← hdeg, ← hlenI, ← hlenK,
        bidegProj_0_wedge (foldr_wedge_isTotDeg _ (shearGenS_isTotDeg k) _)
          (foldr_wedge_isTotDeg _ (fun j => isTotDeg_conjForm (shearGenS_isTotDeg k j)) _),
        bidegProj_0_foldr _ (shearGenS_isTotDeg k),
        bidegProj_0_foldr _ (fun j => isTotDeg_conjForm (shearGenS_isTotDeg k j))]
    simp_rw [bidegProj_0_shearGenS, bidegProj_0_conj_shearGenS]
    by_cases hIrange : ∀ a ∈ I, 1 ≤ a.val ∧ a.val ≤ k + 1
    · -- Compute both `foldr`s as scalar multiples of `mon ∅ I'` and `mon ∅ K`
      have hfoldK : ∀ (L : List (Fin (dimS k))),
          ∃ c : ℂ, L.foldr (fun j acc => wedge (gen01 j) acc) (oneForm (dimS k)) =
            c • mon ∅ L.toFinset := by
        intro L
        induction L with
        | nil => exact ⟨1, by simp [oneForm]⟩
        | cons a L ih =>
          obtain ⟨c, hc⟩ := ih
          simp only [List.foldr_cons, List.toFinset_cons, hc, wedge_smul_right]
          by_cases ha : a ∈ L.toFinset
          · rw [wedge_gen01_mon_of_mem ha, smul_zero]; exact ⟨0, by simp⟩
          · rw [wedge_gen01_mon_of_notMem ha, smul_smul]; exact ⟨_, rfl⟩
      have hfoldI : ∀ (L : List (Fin (dimS k))), (∀ a ∈ L, 1 ≤ a.val ∧ a.val ≤ k + 1) →
          ∃ c : ℂ, L.foldr (fun i acc => wedge (if 1 ≤ i.val ∧ i.val ≤ k + 1 then
              -(gen01 (Fin.ofNat (dimS k) (1 + (k + 1) + (i.val - 1)))) else 0) acc)
              (oneForm (dimS k)) =
            c • mon ∅ (L.toFinset.image fun a => Fin.ofNat (dimS k) (1 + (k + 1) + (a.val - 1))) := by
        intro L hL
        induction L with
        | nil => exact ⟨1, by simp [oneForm]⟩
        | cons a L ih =>
          have ha := hL a List.mem_cons_self
          obtain ⟨c, hc⟩ := ih fun x hx => hL x (List.mem_cons_of_mem a hx)
          simp only [List.foldr_cons, List.toFinset_cons, Finset.image_insert, ha, and_self,
            ↓reduceIte, hc, wedge_neg_left, wedge_smul_right]
          by_cases hmem : Fin.ofNat (dimS k) (1 + (k + 1) + (a.val - 1)) ∈
              L.toFinset.image (fun b : Fin (dimS k) => Fin.ofNat (dimS k) (1 + (k + 1) + (b.val - 1)))
          · refine ⟨0, ?_⟩
            rw [wedge_gen01_mon_of_mem hmem, neg_zero, smul_zero, zero_smul]
          · refine ⟨-(c * (((-1 : ℤ) ^ (0 + posIn (Fin.ofNat (dimS k) (1 + (k + 1) + (a.val - 1)))
              (L.toFinset.image (fun b : Fin (dimS k) => Fin.ofNat (dimS k) (1 + (k + 1) + (b.val - 1))))) : ℤ) : ℂ)), ?_⟩
            rw [wedge_gen01_mon_of_notMem hmem, smul_neg, smul_smul, ← neg_smul]; rfl
      obtain ⟨cI, hcI⟩ := hfoldI ((List.finRange (dimS k)).filter fun i => i ∈ I) (fun a ha => by
        have haI : a ∈ I := by simpa using ha
        exact hIrange a haI)
      obtain ⟨cK, hcK⟩ := hfoldK ((List.finRange (dimS k)).filter fun j => j ∈ K)
      have hIeq : ((List.finRange (dimS k)).filter fun i => i ∈ I).toFinset = I := by
        ext x; simp
      have hKeq : ((List.finRange (dimS k)).filter fun j => j ∈ K).toFinset = K := by
        ext x; simp
      rw [hcI, hcK, hIeq, hKeq, wedge_smul_left, wedge_smul_right, wedge_mon, wedgeBasis_eq_smul_mon]
      by_cases hdisj : Disjoint (∅ : Finset (Fin (dimS k))) ∅ ∧
          Disjoint (I.image fun a => Fin.ofNat (dimS k) (1 + (k + 1) + (a.val - 1))) K
      · rw [ite_eq_left hdisj]
        simp only [Finsupp.smul_apply, mon_apply, smul_eq_mul, Finset.empty_union]
        suffices hun : I.image (fun a => Fin.ofNat (dimS k) (1 + (k + 1) + (a.val - 1))) ∪ K ≠ targetK k by
          have hne' : ((∅ : Finset (Fin (dimS k))),
              I.image (fun a => Fin.ofNat (dimS k) (1 + (k + 1) + (a.val - 1))) ∪ K) ≠
              ((∅ : Finset (Fin (dimS k))), targetK k) := fun h => hun (congrArg Prod.snd h)
          rw [ite_eq_right hne']; ring
        intro hun
        -- Construct `S : Finset (Fin (k + 1))` from `K` and derive `(I, K) = thetaBasisS k S`!
        set S : Finset (Fin (k + 1)) :=
          Finset.univ.filter fun j : Fin (k + 1) =>
            Fin.ofNat (dimS k) (1 + (k + 1) + j.val) ∈ K
        apply hne S
        have hI'_sub : ∀ j : Fin (k + 1),
            Fin.ofNat (dimS k) (1 + (k + 1) + j.val) ∈
              I.image (fun a => Fin.ofNat (dimS k) (1 + (k + 1) + (a.val - 1))) ↔
              Fin.ofNat (dimS k) (1 + j.val) ∈ I := by
          intro j
          constructor
          · intro hmem
            obtain ⟨a, haI, haeq⟩ := Finset.mem_image.mp hmem
            have har := hIrange a haI
            have hlt1 : 1 + (k + 1) + (a.val - 1) < dimS k := by have := idx_dimS_lt k; omega
            have hlt2 : 1 + (k + 1) + j.val < dimS k := by have := idx_dimS_lt k; omega
            have hval := congrArg Fin.val haeq
            simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
            have hlt3 : 1 + j.val < dimS k := by have := idx_dimS_lt k; omega
            have ha_eq : a = Fin.ofNat (dimS k) (1 + j.val) := by
              apply Fin.ext; rw [Fin.val_ofNat, Nat.mod_eq_of_lt hlt3]; omega
            exact ha_eq ▸ haI
          · intro hmem
            refine Finset.mem_image.mpr ⟨Fin.ofNat (dimS k) (1 + j.val), hmem, ?_⟩
            have hlt3 : 1 + j.val < dimS k := by have := idx_dimS_lt k; omega
            have hval3 : (Fin.ofNat (dimS k) (1 + j.val)).val = 1 + j.val := Nat.mod_eq_of_lt hlt3
            rw [hval3, show 1 + j.val - 1 = j.val by omega]
        have hK_sub : K ⊆ targetK k := by
          intro x hx; rw [← hun]; exact Finset.mem_union_right _ hx
        have hIeqS : I = (thetaBasisS k S).1 := by
          ext a
          simp only [thetaBasisS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S]
          constructor
          · intro haI
            have har := hIrange a haI
            set j : Fin (k + 1) := ⟨a.val - 1, by omega⟩
            have ha_eq : Fin.ofNat (dimS k) (1 + j.val) = a := by
              apply Fin.ext
              have hlt : 1 + j.val < dimS k := by have := idx_dimS_lt k; omega
              rw [Fin.val_ofNat, Nat.mod_eq_of_lt hlt]; dsimp only [j]; omega
            refine ⟨j, ?_, ha_eq⟩
            intro hKmem
            have hImem : Fin.ofNat (dimS k) (1 + (k + 1) + j.val) ∈
                I.image (fun x => Fin.ofNat (dimS k) (1 + (k + 1) + (x.val - 1))) :=
              (hI'_sub j).mpr (ha_eq.symm ▸ haI)
            exact Finset.disjoint_left.mp hdisj.2 hImem hKmem
          · rintro ⟨j, hjnotK, rfl⟩
            have hmemT : Fin.ofNat (dimS k) (1 + (k + 1) + j.val) ∈ targetK k :=
              Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
            rw [← hun, Finset.mem_union] at hmemT
            exact (hI'_sub j).mp (hmemT.resolve_right hjnotK)
        have hKeqS : K = (thetaBasisS k S).2 := by
          ext b
          simp only [thetaBasisS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S]
          constructor
          · intro hbK
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hK_sub hbK)
            exact ⟨j, hbK, rfl⟩
          · rintro ⟨j, hjK, rfl⟩; exact hjK
        exact Prod.ext hIeqS hKeqS
      · rw [ite_eq_right hdisj]; simp
    · push Not at hIrange
      obtain ⟨a₀, ha₀I, ha₀bad⟩ := hIrange
      have hzero : ∀ (L : List (Fin (dimS k))), a₀ ∈ L →
          L.foldr (fun i acc => wedge (if 1 ≤ i.val ∧ i.val ≤ k + 1 then
              -(gen01 (Fin.ofNat (dimS k) (1 + (k + 1) + (i.val - 1)))) else 0) acc)
              (oneForm (dimS k)) = 0 := by
        intro L hmem
        induction L with
        | nil => simp at hmem
        | cons x L ih =>
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp hmem with rfl | hxL
          · have hnot : ¬ (1 ≤ a₀.val ∧ a₀.val ≤ k + 1) := fun h => by
              have := ha₀bad h.1; omega
            rw [ite_eq_right hnot, wedge_zero_left]
          · rw [ih hxL, wedge_zero_right]
      have ha₀L : a₀ ∈ (List.finRange (dimS k)).filter fun i => i ∈ I := by
        simp [List.mem_finRange, ha₀I]
      rw [hzero _ ha₀L, wedge_zero_left]; simp
  · have htot := algHomFromGen_isTotDeg (shearGenS k) (shearGenS_isTotDeg k)
      (isTotDeg_mon (I := I) (K := K) rfl)
    by_contra hne0
    have hmem : (∅, targetK k) ∈ (algHomFromGen (shearGenS k) (mon I K)).support :=
      Finsupp.mem_support_iff.mpr hne0
    have := htot _ hmem
    simp only [Finset.card_empty, zero_add, htargetCard] at this
    exact hdeg this.symm

private lemma frolicher_dGenS (k : ℕ) :
    FrolicherDiffNonzeroForm (extDeriv (dGenS k)) (k + 2) 0 (k + 1) := by
  set xTheta : BidegForm (dimS k) :=
    Finset.univ.sum fun S : Finset (Fin (k + 1)) =>
      ((deltaReal k S : ℂ)⁻¹) • tauSTheta k S
  set xS : BidegForm (dimS k) := algHomFromGen (shearGenS k) xTheta
  have hxTheta_deg : IsTotDeg (k + 1) xTheta :=
    isTotDeg_sum _ _ fun S _ => isTotDeg_smul _ (tauSTheta_isTotDeg k S)
  have hxS_filt : InHodgeFilt 0 (0 + (k + 1)) xS := by
    rw [zero_add, inHodgeFilt_zero_iff]
    exact algHomFromGen_isTotDeg _ (shearGenS_isTotDeg k) hxTheta_deg
  have hdxTheta : extDeriv (dGenSTheta k) xTheta =
      wedge (gen10 (Fin.ofNat (dimS k) 0)) (algHomFromGen (shearInvGenS k) (mon (baseI k) ∅)) := by
    dsimp only [xTheta]
    rw [extDeriv_sum]
    calc (Finset.univ.sum fun S : Finset (Fin (k + 1)) =>
            extDeriv (dGenSTheta k) (((deltaReal k S : ℂ)⁻¹) • tauSTheta k S))
        = Finset.univ.sum fun S : Finset (Fin (k + 1)) =>
            wedge (gen10 (Fin.ofNat (dimS k) 0)) (tauSTheta k S) := by
          apply Finset.sum_congr rfl; intro S _
          rw [extDeriv_smul, extDeriv_dGenSTheta_tauSTheta, smul_smul,
              inv_mul_cancel₀ (deltaReal_ne_zero k S), one_smul]
      _ = wedge (gen10 (Fin.ofNat (dimS k) 0))
            (Finset.univ.sum fun S : Finset (Fin (k + 1)) => tauSTheta k S) := by
          rw [← wedge_sum_right]
      _ = wedge (gen10 (Fin.ofNat (dimS k) 0))
            (algHomFromGen (shearInvGenS k) (mon (baseI k) ∅)) := by
          rw [sum_tauSTheta_eq]
  have hdxS : extDeriv (dGenS k) xS =
      wedge (gen10 (Fin.ofNat (dimS k) 0)) (mon (baseI k) ∅) := by
    dsimp only [xS]
    rw [extDeriv_shearS, hdxTheta, algHomFromGen_wedge _ (shearGenS_isTotDeg k),
        algHomFromGen_gen10, shearS_inv_comp]
    simp [shearGenS]
  have hdxS_bideg : IsBideg (k + 2) 0 (extDeriv (dGenS k) xS) := by
    rw [hdxS]
    have hcardI : (baseI k).card = k + 1 := by
      unfold baseI
      rw [Finset.card_image_of_injective _ (fun a b hab => by
        have ha : 1 + a.val < dimS k := by have := idx_dimS_lt k; omega
        have hb : 1 + b.val < dimS k := by have := idx_dimS_lt k; omega
        have := congrArg Fin.val hab
        simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
        exact Fin.ext (by omega)), Finset.card_univ, Fintype.card_fin]
    have hw := isBideg_wedge (isBideg_mon (p := 1) (q := 0) (I := {Fin.ofNat (dimS k) 0}) (K := ∅)
        (by simp) (by simp))
      (isBideg_mon (I := baseI k) (K := ∅) hcardI rfl)
    rwa [show 1 + (k + 1) = k + 2 by omega, zero_add] at hw
  have hdxS_filt : InHodgeFilt (0 + (k + 2)) (0 + (k + 1) + 1) (extDeriv (dGenS k) xS) := by
    simpa [zero_add] using hdxS_bideg.inHodgeFilt (r := k + 2) le_rfl
  refine ⟨xS, hxS_filt, hdxS_filt, fun η γ hη hγ heq => ?_⟩
  have hγ0 : γ = 0 := inHodgeFilt_gt_eq_zero (by omega) hγ
  rw [hγ0, add_zero] at heq
  set γθ : BidegForm (dimS k) := algHomFromGen (shearInvGenS k) (xS - η)
  have hdγθ : extDeriv (dGenSTheta k) γθ = 0 := by
    dsimp only [γθ]
    rw [extDeriv_shearSInv, extDeriv_sub, heq, sub_self, algHomFromGen_zero]
  have hγθ_zero : ∀ S : Finset (Fin (k + 1)), γθ (thetaBasisS k S) = 0 := by
    intro S
    obtain ⟨hI0, hK0⟩ := thetaBasisS_not_zero k S
    have hcoeff := congrArg (fun f => f (insert (Fin.ofNat (dimS k) 0) (thetaBasisS k S).1,
      (thetaBasisS k S).2)) hdγθ
    rw [extDeriv_dGenSTheta_apply_insert_zero k γθ _ _ hI0 hK0, thetaBasisS_weightP,
        Finsupp.zero_apply] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_left (deltaReal_ne_zero k S)
  have htarget_zero : (xS - η) (∅, targetK k) = 0 := by
    have hinv : xS - η = algHomFromGen (shearGenS k) γθ := (shearS_inv_comp k (xS - η)).symm
    rw [hinv, form_eq_sum_mon γθ, algHomFromGen_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro p _
    rw [algHomFromGen_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hEx : ∃ S : Finset (Fin (k + 1)), p = thetaBasisS k S
    · obtain ⟨S, rfl⟩ := hEx
      rw [hγθ_zero S, zero_mul]
    · push Not at hEx
      rw [shearS_mon_targetCoeff_zero_of_ne k p.1 p.2 hEx, mul_zero]
  have hη_zero : η (∅, targetK k) = 0 := by
    by_contra hne0
    have hmem : (∅, targetK k) ∈ η.support := Finsupp.mem_support_iff.mpr hne0
    have hp := (hη _ hmem).1
    simp at hp
  have hxS_val : xS (∅, targetK k) = ((cSumInt k / goldenT0 : ℝ) : ℂ) := by
    dsimp only [xS, xTheta]
    rw [algHomFromGen_sum, Finsupp.finsetSum_apply]
    unfold cSumInt
    rw [div_eq_mul_inv, Finset.sum_mul, Complex.ofReal_sum]
    apply Finset.sum_congr rfl; intro S _
    rw [algHomFromGen_smul, Finsupp.smul_apply, smul_eq_mul, shearS_tauSTheta_targetCoeff]
    unfold deltaReal
    push_cast
    ring
  rw [Finsupp.sub_apply, hη_zero, sub_zero, hxS_val] at htarget_zero
  have hpos : (0 : ℝ) < cSumInt k / goldenT0 := div_pos (cSumInt_pos k) goldenT0_pos
  have hne : ((cSumInt k / goldenT0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
  exact hne htarget_zero

end PartA

/-! ### Part (B): 2-Step Integer Nilmanifolds `B_{t+3}` (`dGenB t`, dim `3t + 7`) -/

section PartB

private lemma dGenB_bideg (t : ℕ) (i : Fin (3 * t + 7)) (b : BidegBasis (3 * t + 7))
    (hb : b ∈ (dGenB t i).support) :
    (b.1.card = 2 ∧ b.2.card = 0) ∨ (b.1.card = 1 ∧ b.2.card = 1) := by
  unfold dGenB at hb
  dsimp only at hb
  split_ifs at hb with h1 h2 h3
  · simp at hb
  · right; exact isBideg_w11 _ _ b hb
  · rcases Finset.mem_union.mp (Finsupp.support_add hb) with h | h
    · left; exact isBideg_w10 _ _ b h
    · right; exact isBideg_w11 _ _ b h
  · rcases Finset.mem_union.mp (Finsupp.support_add hb) with h | h
    · left; exact isBideg_w10 _ _ b h
    · right; exact isBideg_w11 _ _ b h

private lemma dGenB_totDeg_two (t : ℕ) (i : Fin (3 * t + 7)) : IsTotDeg 2 (dGenB t i) := by
  intro b hb
  rcases dGenB_bideg t i b hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private lemma dGenB_support_lt (t : ℕ) (i : Fin (3 * t + 7)) (b : BidegBasis (3 * t + 7))
    (hb : b ∈ (dGenB t i).support) :
    (∀ a ∈ b.1, a.val < 2 * (t + 2)) ∧ (∀ a ∈ b.2, a.val < 2 * (t + 2)) := by
  have hof : ∀ k : ℕ, k < 2 * (t + 2) → (Fin.ofNat (3 * t + 7) k).val < 2 * (t + 2) := by
    intro k hk
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hk
  unfold dGenB at hb
  dsimp only at hb
  split_ifs at hb with h1 h2 h3
  · simp at hb
  · obtain ⟨hb1, hb2⟩ := support_w11_subset _ _ b hb
    rw [hb1, hb2]; simp only [Finset.mem_singleton, forall_eq]
    exact ⟨hof 0 (by omega), hof (t + 2) (by omega)⟩
  · rcases Finset.mem_union.mp (Finsupp.support_add hb) with h | h
    · obtain ⟨hb1, hb2⟩ := support_w10_subset _ _ b h
      rw [hb1, hb2]
      refine ⟨fun a ha => ?_, fun a ha => by simp at ha⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hof (i.val - 2 * (t + 2) - 1) (by omega)
      · exact hof (t + 2 + (i.val - 2 * (t + 2))) (by omega)
    · obtain ⟨hb1, hb2⟩ := support_w11_subset _ _ b h
      rw [hb1, hb2]; simp only [Finset.mem_singleton, forall_eq]
      exact ⟨hof (t + 2 + (i.val - 2 * (t + 2) - 1)) (by omega),
        hof (i.val - 2 * (t + 2) - 1) (by omega)⟩
  · rcases Finset.mem_union.mp (Finsupp.support_add hb) with h | h
    · obtain ⟨hb1, hb2⟩ := support_w10_subset _ _ b h
      rw [hb1, hb2]
      refine ⟨fun a ha => ?_, fun a ha => by simp at ha⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hof (t + 2 - 1) (by omega)
      · exact hof (t + 2) (by omega)
    · obtain ⟨hb1, hb2⟩ := support_w11_subset _ _ b h
      rw [hb1, hb2]; simp only [Finset.mem_singleton, forall_eq]
      exact ⟨hof (t + 2 + (t + 2 - 1)) (by omega), hof (t + 2 - 1) (by omega)⟩

private lemma isIntegrableDGA_dGenB (t : ℕ) : IsIntegrableDGA (dGenB t) := by
  refine ⟨dGenB_bideg t, fun i => ?_⟩
  rw [form_eq_sum_mon (dGenB t i), extDeriv_sum]
  apply Finset.sum_eq_zero
  intro p hp
  rw [extDeriv_smul, extDeriv_mon]
  suffices h : extDerivBasis (dGenB t) p.1 p.2 = 0 by rw [h, smul_zero]
  obtain ⟨hp1, hp2⟩ := dGenB_support_lt t i p hp
  unfold extDerivBasis
  have h1 : (p.1.sum fun a => (((-1 : ℤ) ^ posIn a p.1 : ℤ) : ℂ) •
      wedge (dGenB t a) (mon (p.1.erase a) p.2)) = 0 := by
    apply Finset.sum_eq_zero; intro a ha
    have ha0 : dGenB t a = 0 := by unfold dGenB; simp [hp1 a ha]
    rw [ha0, wedge_zero_left, smul_zero]
  have h2 : (p.2.sum fun b => (((-1 : ℤ) ^ (p.1.card + posIn b p.2) : ℤ) : ℂ) •
      wedge (conjForm (dGenB t b)) (mon p.1 (p.2.erase b))) = 0 := by
    apply Finset.sum_eq_zero; intro b hb
    have hb0 : dGenB t b = 0 := by unfold dGenB; simp [hp2 b hb]
    rw [hb0, conjForm_zero, wedge_zero_left, smul_zero]
  rw [h1, h2, add_zero]

private lemma hasGaussianIntStruct_dGenB (t : ℕ) : HasGaussianIntStruct (dGenB t) := by
  have hw10 : ∀ a b : Fin (3 * t + 7), ∀ p : BidegBasis (3 * t + 7),
      ∃ re im : ℤ, w10 a b p = (re : ℂ) + (im : ℂ) * Complex.I := by
    intro a b p
    unfold w10 gen10
    rw [wedge_mon, wedgeBasis_eq_smul_mon]
    split_ifs
    · rw [Finsupp.smul_apply, mon_apply]
      split_ifs
      · exact ⟨wedgeSign {a} {b} * wedgeSign (∅ : Finset (Fin (3 * t + 7))) ∅ *
          (-1 : ℤ) ^ ((∅ : Finset (Fin (3 * t + 7))).card * ({b} : Finset (Fin (3 * t + 7))).card),
          0, by simp⟩
      · exact ⟨0, 0, by simp⟩
    · exact ⟨0, 0, by simp⟩
  have hw11 : ∀ a b : Fin (3 * t + 7), ∀ p : BidegBasis (3 * t + 7),
      ∃ re im : ℤ, w11 a b p = (re : ℂ) + (im : ℂ) * Complex.I := by
    intro a b p
    rw [w11_eq_mon, mon_apply]
    split_ifs
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 0, by simp⟩
  intro i p
  unfold dGenB; dsimp only
  split_ifs
  · exact ⟨0, 0, by simp⟩
  · exact hw11 _ _ p
  · obtain ⟨r1, i1, h1⟩ := hw10 _ _ p
    obtain ⟨r2, i2, h2⟩ := hw11 _ _ p
    exact ⟨r1 + r2, i1 + i2, by rw [Finsupp.add_apply, h1, h2]; push_cast; ring⟩
  · obtain ⟨r1, i1, h1⟩ := hw10 _ _ p
    obtain ⟨r2, i2, h2⟩ := hw11 _ _ p
    exact ⟨r1 + r2, i1 + i2, by rw [Finsupp.add_apply, h1, h2]; push_cast; ring⟩

private lemma isNilpotentStep_dGenB (t : ℕ) : IsNilpotentStep 2 (dGenB t) := by
  refine ⟨fun i => if i.val < 2 * (t + 2) then 0 else 1, fun i => by
    by_cases h : i.val < 2 * (t + 2) <;> simp [h], ?_⟩
  intro i b hb
  have hge : ¬ (i.val < 2 * (t + 2)) := by
    intro hlt
    have : dGenB t i = 0 := by unfold dGenB; simp [hlt]
    rw [this] at hb; simp at hb
  obtain ⟨hb1, hb2⟩ := dGenB_support_lt t i b hb
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · simp [hb1 a ha, hge]
  · simp [hb2 a ha, hge]

/-! #### Explicit Telescoping Staircase `β_0, …, β_{t+2}` and Coefficient Extraction on `η_0, …, η_{t+2}` -/

private def idxX (t j : ℕ) : Fin (3 * t + 7) := Fin.ofNat (3 * t + 7) j
private def idxY (t j : ℕ) : Fin (3 * t + 7) := Fin.ofNat (3 * t + 7) (t + 2 + j)
private def idxZ (t s : ℕ) : Fin (3 * t + 7) := Fin.ofNat (3 * t + 7) (2 * (t + 2) + s)

private lemma idxX_val {t j : ℕ} (hj : j < t + 2) : (idxX t j).val = j :=
  Nat.mod_eq_of_lt (by omega)

private lemma idxY_val {t j : ℕ} (hj : j < t + 2) : (idxY t j).val = t + 2 + j :=
  Nat.mod_eq_of_lt (by omega)

private lemma idxZ_val {t s : ℕ} (hs : s ≤ t + 2) : (idxZ t s).val = 2 * (t + 2) + s :=
  Nat.mod_eq_of_lt (by omega)

private def setXlt (t s : ℕ) : Finset (Fin (3 * t + 7)) :=
  (Finset.range s).image (idxX t)

private def setXge (t s : ℕ) : Finset (Fin (3 * t + 7)) :=
  (Finset.Ico s (t + 2)).image (idxX t)

private lemma setXlt_card {t s : ℕ} (hs : s ≤ t + 2) : (setXlt t s).card = s := by
  unfold setXlt
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  have ha' : a < t + 2 := lt_of_lt_of_le (Finset.mem_range.mp ha) hs
  have hb' : b < t + 2 := lt_of_lt_of_le (Finset.mem_range.mp hb) hs
  have := congrArg Fin.val hab
  rw [idxX_val ha', idxX_val hb'] at this
  exact this

private lemma setXge_card {t s : ℕ} (_hs : s ≤ t + 2) : (setXge t s).card = t + 2 - s := by
  unfold setXge
  rw [Finset.card_image_of_injOn, Nat.card_Ico]
  intro a ha b hb hab
  have ha' : a < t + 2 := (Finset.mem_Ico.mp ha).2
  have hb' : b < t + 2 := (Finset.mem_Ico.mp hb).2
  have := congrArg Fin.val hab
  rw [idxX_val ha', idxX_val hb'] at this
  exact this

private lemma mem_setXlt_iff {t s : ℕ} (hs : s ≤ t + 2) (a : Fin (3 * t + 7)) :
    a ∈ setXlt t s ↔ a.val < s := by
  unfold setXlt
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [idxX_val (by omega)]; exact hj
  · intro ha
    refine ⟨a.val, ha, ?_⟩
    apply Fin.ext; exact idxX_val (by omega)

private lemma mem_setXge_iff {t s : ℕ} (_hs : s ≤ t + 2) (a : Fin (3 * t + 7)) :
    a ∈ setXge t s ↔ s ≤ a.val ∧ a.val < t + 2 := by
  unfold setXge
  simp only [Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
    rw [idxX_val hj2]; exact ⟨hj1, hj2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨a.val, ⟨h1, h2⟩, ?_⟩
    apply Fin.ext; exact idxX_val h2

private def betaBasisB (t s : ℕ) : BidegBasis (3 * t + 7) :=
  if s = 0 then (∅, insert (idxZ t 0) (setXge t 1))
  else (insert (idxZ t s) (setXlt t (s - 1)), setXge t s)

private def etaBasisB (t s : ℕ) : BidegBasis (3 * t + 7) :=
  if s < t + 2 then (insert (idxY t s) (setXlt t s), setXge t s)
  else (insert (idxY t 0) (setXlt t (t + 2)), ∅)

private noncomputable def betaFormB (t s : ℕ) : BidegForm (3 * t + 7) :=
  mon (betaBasisB t s).1 (betaBasisB t s).2

private noncomputable def etaFormB (t s : ℕ) : BidegForm (3 * t + 7) :=
  mon (etaBasisB t s).1 (etaBasisB t s).2

private lemma betaFormB_isTotDeg {t s : ℕ} (hs : s ≤ t + 2) :
    IsTotDeg (t + 2) (betaFormB t s) := by
  unfold betaFormB betaBasisB
  split_ifs with hs0
  · apply isTotDeg_mon
    have hnot : idxZ t 0 ∉ setXge t 1 := by
      rw [mem_setXge_iff (by omega), idxZ_val (by omega)]; omega
    rw [Finset.card_empty, zero_add, Finset.card_insert_of_notMem hnot, setXge_card (by omega)]
    omega
  · apply isTotDeg_mon
    have hnot : idxZ t s ∉ setXlt t (s - 1) := by
      rw [mem_setXlt_iff (by omega), idxZ_val hs]; omega
    rw [Finset.card_insert_of_notMem hnot, setXlt_card (by omega), setXge_card hs]
    omega

private lemma etaFormB_top_isBideg (t : ℕ) :
    IsBideg (t + 3) 0 (etaFormB t (t + 2)) := by
  unfold etaFormB etaBasisB
  simp only [lt_irrefl, ↓reduceIte]
  apply isBideg_mon
  · have hnot : idxY t 0 ∉ setXlt t (t + 2) := by
      rw [mem_setXlt_iff le_rfl, idxY_val (by omega)]; omega
    rw [Finset.card_insert_of_notMem hnot, setXlt_card le_rfl]
  · rfl

private lemma extDeriv_betaFormB_zero (t : ℕ) :
    extDeriv (dGenB t) (betaFormB t 0) =
      (((-1 : ℤ) ^ (t + 2) : ℤ) : ℂ) • etaFormB t 0 := by
  unfold betaFormB betaBasisB etaFormB etaBasisB
  simp only [↓reduceIte, show (0 : ℕ) < t + 2 by omega]
  rw [extDeriv_mon]
  unfold extDerivBasis
  simp only [Finset.sum_empty, Finset.card_empty, zero_add]
  have hnot : idxZ t 0 ∉ setXge t 1 := by
    rw [mem_setXge_iff (by omega), idxZ_val (by omega)]; omega
  rw [Finset.sum_insert hnot]
  have hrest : ((setXge t 1).sum fun b => (((-1 : ℤ) ^ posIn b (insert (idxZ t 0) (setXge t 1)) : ℤ) : ℂ) •
      wedge (conjForm (dGenB t b)) (mon ∅ ((insert (idxZ t 0) (setXge t 1)).erase b))) = 0 := by
    apply Finset.sum_eq_zero; intro b hb
    have hlt : b.val < 2 * (t + 2) := by
      have := (mem_setXge_iff (by omega) b).mp hb; omega
    have hb0 : dGenB t b = 0 := by unfold dGenB; simp [hlt]
    rw [hb0, conjForm_zero, wedge_zero_left, smul_zero]
  rw [hrest, add_zero, Finset.erase_insert hnot]
  have hpos : posIn (idxZ t 0) (insert (idxZ t 0) (setXge t 1)) = t + 1 := by
    unfold posIn
    have hfilt : (insert (idxZ t 0) (setXge t 1)).filter (fun x => x < idxZ t 0) = setXge t 1 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hlt⟩
        · exact absurd hlt (lt_irrefl _)
        · exact hx
      · intro hx
        refine ⟨Or.inr hx, ?_⟩
        have hx' := (mem_setXge_iff (by omega) x).mp hx
        change x.val < (idxZ t 0).val
        rw [idxZ_val (by omega)]; omega
    rw [hfilt, setXge_card (by omega)]; omega
  have hdZ0 : conjForm (dGenB t (idxZ t 0)) = -(mon {idxY t 0} {idxX t 0}) := by
    have hval : (idxZ t 0).val = 2 * (t + 2) := idxZ_val (by omega)
    have hd : dGenB t (idxZ t 0) = w11 (idxX t 0) (idxY t 0) := by
      unfold dGenB idxX idxY; simp [hval]
    rw [hd, w11_eq_mon, conjForm_mon]
    simp
  rw [hpos, hdZ0, wedge_neg_left, wedge_mon, wedgeBasis_eq_smul_mon]
  have hdisj : Disjoint ({idxX t 0} : Finset (Fin (3 * t + 7))) (setXge t 1) := by
    rw [Finset.disjoint_singleton_left, mem_setXge_iff (by omega), idxX_val (by omega)]; omega
  have hws : wedgeSign ({idxX t 0} : Finset (Fin (3 * t + 7))) (setXge t 1) = 1 := by
    rw [wedgeSign_singleton_left]
    have hp0 : posIn (idxX t 0) (setXge t 1) = 0 := by
      unfold posIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      have hx' := (mem_setXge_iff (by omega) x).mp hx
      change ¬ (x.val < (idxX t 0).val)
      rw [idxX_val (by omega)]; omega
    rw [hp0]; simp
  have hun : {idxX t 0} ∪ setXge t 1 = setXge t 0 := by
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, mem_setXge_iff (by omega : 1 ≤ t + 2),
      mem_setXge_iff (by omega : 0 ≤ t + 2)]
    constructor
    · rintro (rfl | ⟨h1, h2⟩)
      · rw [idxX_val (by omega)]; omega
      · omega
    · rintro ⟨_, h2⟩
      by_cases hx0 : x.val = 0
      · left; apply Fin.ext; rw [idxX_val (by omega)]; exact hx0
      · right; omega
  have hset0 : setXlt t 0 = ∅ := by unfold setXlt; simp
  simp only [Finset.disjoint_empty_right, hdisj, and_self, ↓reduceIte, wedgeSign_empty_right,
    hws, Finset.card_empty, mul_zero, pow_zero, mul_one, Int.cast_one, one_smul,
    Finset.union_empty, hun, hset0]
  rw [smul_neg, ← neg_smul]
  have hpow : -(((-1 : ℤ) ^ (t + 1) : ℤ) : ℂ) = (((-1 : ℤ) ^ (t + 2) : ℤ) : ℂ) := by
    conv_rhs => rw [show t + 2 = (t + 1) + 1 by omega, pow_succ, Int.cast_mul, Int.cast_neg, Int.cast_one]
    ring
  rw [hpow]; rfl

private lemma extDeriv_betaFormB_pos {t s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ t + 2) :
    extDeriv (dGenB t) (betaFormB t s) =
      (((-1 : ℤ) ^ (s - 1) : ℤ) : ℂ) • etaFormB t (s - 1) +
      (((-1 : ℤ) ^ (s - 1) : ℤ) : ℂ) • etaFormB t s := by
  unfold betaFormB betaBasisB
  have hs0 : s ≠ 0 := by omega
  rw [ite_eq_right hs0, extDeriv_mon]
  unfold extDerivBasis
  have hKzero : ((setXge t s).sum fun b =>
      (((-1 : ℤ) ^ ((insert (idxZ t s) (setXlt t (s - 1))).card + posIn b (setXge t s)) : ℤ) : ℂ) •
        wedge (conjForm (dGenB t b)) (mon (insert (idxZ t s) (setXlt t (s - 1))) ((setXge t s).erase b))) = 0 := by
    apply Finset.sum_eq_zero; intro b hb
    have hlt : b.val < 2 * (t + 2) := by
      have := (mem_setXge_iff hs2 b).mp hb; omega
    have hb0 : dGenB t b = 0 := by unfold dGenB; simp [hlt]
    rw [hb0, conjForm_zero, wedge_zero_left, smul_zero]
  rw [hKzero, add_zero]
  have hnot : idxZ t s ∉ setXlt t (s - 1) := by
    rw [mem_setXlt_iff (by omega), idxZ_val hs2]; omega
  rw [Finset.sum_insert hnot]
  have hIrest : ((setXlt t (s - 1)).sum fun a =>
      (((-1 : ℤ) ^ posIn a (insert (idxZ t s) (setXlt t (s - 1))) : ℤ) : ℂ) •
        wedge (dGenB t a) (mon ((insert (idxZ t s) (setXlt t (s - 1))).erase a) (setXge t s))) = 0 := by
    apply Finset.sum_eq_zero; intro a ha
    have hlt : a.val < 2 * (t + 2) := by
      have := (mem_setXlt_iff (by omega) a).mp ha; omega
    have ha0 : dGenB t a = 0 := by unfold dGenB; simp [hlt]
    rw [ha0, wedge_zero_left, smul_zero]
  rw [hIrest, add_zero, Finset.erase_insert hnot]
  have hpos : posIn (idxZ t s) (insert (idxZ t s) (setXlt t (s - 1))) = s - 1 := by
    unfold posIn
    have hfilt : (insert (idxZ t s) (setXlt t (s - 1))).filter (fun x => x < idxZ t s) =
        setXlt t (s - 1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hlt⟩
        · exact absurd hlt (lt_irrefl _)
        · exact hx
      · intro hx
        refine ⟨Or.inr hx, ?_⟩
        have hx' := (mem_setXlt_iff (by omega) x).mp hx
        change x.val < (idxZ t s).val
        rw [idxZ_val hs2]; omega
    rw [hfilt, setXlt_card (by omega)]
  rw [hpos]
  -- Evaluate the `(1, 1)` part `w11 (idxY t (s - 1)) (idxX t (s - 1))`
  have hpart11 : wedge (w11 (idxY t (s - 1)) (idxX t (s - 1))) (mon (setXlt t (s - 1)) (setXge t s)) =
      etaFormB t (s - 1) := by
    rw [w11_eq_mon, wedge_mon, wedgeBasis_eq_smul_mon]
    have hdisjI : Disjoint ({idxY t (s - 1)} : Finset (Fin (3 * t + 7))) (setXlt t (s - 1)) := by
      rw [Finset.disjoint_singleton_left, mem_setXlt_iff (by omega), idxY_val (by omega)]; omega
    have hdisjK : Disjoint ({idxX t (s - 1)} : Finset (Fin (3 * t + 7))) (setXge t s) := by
      rw [Finset.disjoint_singleton_left, mem_setXge_iff hs2, idxX_val (by omega)]; omega
    have hwsI : wedgeSign ({idxY t (s - 1)} : Finset (Fin (3 * t + 7))) (setXlt t (s - 1)) =
        (-1 : ℤ) ^ (s - 1) := by
      rw [wedgeSign_singleton_left]
      have hfilt : (setXlt t (s - 1)).filter (fun x => x < idxY t (s - 1)) = setXlt t (s - 1) := by
        ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hx
        have hx' := (mem_setXlt_iff (by omega) x).mp hx
        change x.val < (idxY t (s - 1)).val
        rw [idxY_val (by omega)]; omega
      unfold posIn; rw [hfilt, setXlt_card (by omega)]
    have hwsK : wedgeSign ({idxX t (s - 1)} : Finset (Fin (3 * t + 7))) (setXge t s) = 1 := by
      rw [wedgeSign_singleton_left]
      have hp0 : posIn (idxX t (s - 1)) (setXge t s) = 0 := by
        unfold posIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx
        have hx' := (mem_setXge_iff hs2 x).mp hx
        change ¬ (x.val < (idxX t (s - 1)).val)
        rw [idxX_val (by omega)]; omega
      rw [hp0]; simp
    have hunK : {idxX t (s - 1)} ∪ setXge t s = setXge t (s - 1) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_singleton, mem_setXge_iff hs2,
        mem_setXge_iff (by omega : s - 1 ≤ t + 2)]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · rw [idxX_val (by omega)]; omega
        · omega
      · rintro ⟨h1, h2⟩
        by_cases hx : x.val = s - 1
        · left; apply Fin.ext; rw [idxX_val (by omega)]; exact hx
        · right; omega
    simp only [hdisjI, hdisjK, and_self, ↓reduceIte, hwsI, hwsK, Finset.card_singleton, one_mul,
      setXlt_card (by omega : s - 1 ≤ t + 2), mul_one, neg_one_pow_mul_self_int, Int.cast_one,
      one_smul, Finset.singleton_union, hunK]
    unfold etaFormB etaBasisB
    simp [show s - 1 < t + 2 by omega]
  -- Evaluate the `(2, 0)` part `w10 (idxX t (s - 1)) (idxY t yIdx)`
  have hpart20 : ∀ (yIdx : ℕ), yIdx < t + 2 →
      wedge (w10 (idxX t (s - 1)) (idxY t yIdx)) (mon (setXlt t (s - 1)) (setXge t s)) =
        mon (insert (idxY t yIdx) (setXlt t s)) (setXge t s) := by
    intro yIdx hyIdx
    have hltXY : idxX t (s - 1) < idxY t yIdx := by
      change (idxX t (s - 1)).val < (idxY t yIdx).val
      rw [idxX_val (by omega), idxY_val hyIdx]; omega
    rw [w10_eq_mon_of_lt hltXY, wedge_mon, wedgeBasis_eq_smul_mon]
    have hdisjX : idxX t (s - 1) ∉ setXlt t (s - 1) := by
      rw [mem_setXlt_iff (by omega), idxX_val (by omega)]; omega
    have hdisjY : idxY t yIdx ∉ setXlt t (s - 1) := by
      rw [mem_setXlt_iff (by omega), idxY_val hyIdx]; omega
    have hdisjI : Disjoint ({idxX t (s - 1), idxY t yIdx} : Finset (Fin (3 * t + 7))) (setXlt t (s - 1)) := by
      rw [Finset.disjoint_left]
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hdisjX
      · exact hdisjY
    have hwsI : wedgeSign ({idxX t (s - 1), idxY t yIdx} : Finset (Fin (3 * t + 7))) (setXlt t (s - 1)) = 1 := by
      have hdisjPair : Disjoint ({idxX t (s - 1)} : Finset (Fin (3 * t + 7))) {idxY t yIdx} := by
        rw [Finset.disjoint_singleton]; exact ne_of_lt hltXY
      have heqPair : ({idxX t (s - 1), idxY t yIdx} : Finset (Fin (3 * t + 7))) =
          {idxX t (s - 1)} ∪ {idxY t yIdx} := by simp
      rw [heqPair, wedgeSign_union_left hdisjPair, wedgeSign_singleton_left, wedgeSign_singleton_left]
      have hposX : posIn (idxX t (s - 1)) (setXlt t (s - 1)) = s - 1 := by
        unfold posIn
        have hfilt : (setXlt t (s - 1)).filter (fun x => x < idxX t (s - 1)) = setXlt t (s - 1) := by
          ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hx; have hx' := (mem_setXlt_iff (by omega) x).mp hx
          change x.val < (idxX t (s - 1)).val; rw [idxX_val (by omega)]; exact hx'
        rw [hfilt, setXlt_card (by omega)]
      have hposY : posIn (idxY t yIdx) (setXlt t (s - 1)) = s - 1 := by
        unfold posIn
        have hfilt : (setXlt t (s - 1)).filter (fun x => x < idxY t yIdx) = setXlt t (s - 1) := by
          ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hx; have hx' := (mem_setXlt_iff (by omega) x).mp hx
          change x.val < (idxY t yIdx).val; rw [idxY_val hyIdx]; omega
        rw [hfilt, setXlt_card (by omega)]
      rw [hposX, hposY, neg_one_pow_mul_self_int]
    have hunI : {idxX t (s - 1), idxY t yIdx} ∪ setXlt t (s - 1) = insert (idxY t yIdx) (setXlt t s) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        mem_setXlt_iff (by omega : s - 1 ≤ t + 2), mem_setXlt_iff hs2]
      constructor
      · rintro ((rfl | rfl) | hx)
        · right; rw [idxX_val (by omega)]; omega
        · left; rfl
        · right; omega
      · rintro (rfl | hx)
        · left; right; rfl
        · by_cases hxs : x.val = s - 1
          · left; left; apply Fin.ext; rw [idxX_val (by omega)]; exact hxs
          · right; omega
    simp only [hdisjI, Finset.disjoint_empty_left, and_self, ↓reduceIte, hwsI,
      wedgeSign_empty_left, Finset.card_empty, zero_mul, pow_zero, mul_one, Int.cast_one,
      one_smul, hunI, Finset.empty_union]
  -- Split `s < t + 2` vs `s = t + 2`
  have hvalZ : (idxZ t s).val = 2 * (t + 2) + s := idxZ_val hs2
  by_cases hslt : s < t + 2
  · have hdZs : dGenB t (idxZ t s) =
        w10 (idxX t (s - 1)) (idxY t s) + w11 (idxY t (s - 1)) (idxX t (s - 1)) := by
      unfold dGenB idxX idxY
      simp [hvalZ, show ¬ (2 * (t + 2) + s < 2 * (t + 2)) by omega,
        show 2 * (t + 2) + s - 2 * (t + 2) = s by omega, hs0, hslt]
    rw [hdZs, wedge_add_left, hpart20 s hslt, hpart11, smul_add]
    have heta : mon (insert (idxY t s) (setXlt t s)) (setXge t s) = etaFormB t s := by
      unfold etaFormB etaBasisB; simp [hslt]
    rw [heta]; abel
  · have hseq : s = t + 2 := by omega
    subst hseq
    have hdZm : dGenB t (idxZ t (t + 2)) =
        w10 (idxX t (t + 2 - 1)) (idxY t 0) + w11 (idxY t (t + 2 - 1)) (idxX t (t + 2 - 1)) := by
      unfold dGenB idxX idxY
      simp [hvalZ, show ¬ (2 * (t + 2) + (t + 2) < 2 * (t + 2)) by omega,
        show 2 * (t + 2) + (t + 2) - 2 * (t + 2) = t + 2 by omega]
    have hsetEmpty : setXge t (t + 2) = ∅ := by unfold setXge; simp
    rw [hdZm, wedge_add_left, hpart20 0 (by omega), hpart11, hsetEmpty, smul_add]
    have heta : mon (insert (idxY t 0) (setXlt t (t + 2))) ∅ = etaFormB t (t + 2) := by
      unfold etaFormB etaBasisB; simp
    rw [heta]; abel

private lemma extDeriv_dGenB_mon_etaBasis_eq_zero {t s : ℕ} (hs : s ≤ t + 2)
    (I K : Finset (Fin (3 * t + 7)))
    (h1 : (I, K) ≠ betaBasisB t s)
    (h2 : s < t + 2 → (I, K) ≠ betaBasisB t (s + 1)) :
    extDeriv (dGenB t) (mon I K) (etaBasisB t s) = 0 := by
  have hK_lt_m : ∀ b ∈ (etaBasisB t s).2, b.val < t + 2 := by
    intro b hb
    unfold etaBasisB at hb
    split_ifs at hb
    · exact ((mem_setXge_iff hs b).mp hb).2
    · simp at hb
  have hI_lt_2m : ∀ a ∈ (etaBasisB t s).1, a.val < 2 * (t + 2) := by
    intro a ha
    unfold etaBasisB at ha
    split_ifs at ha with hslt
    · simp only [Finset.mem_insert] at ha
      rcases ha with rfl | ha'
      · rw [idxY_val hslt]; omega
      · have := (mem_setXlt_iff hs a).mp ha'; omega
    · simp only [Finset.mem_insert] at ha
      rcases ha with rfl | ha'
      · rw [idxY_val (by omega)]; omega
      · have := (mem_setXlt_iff le_rfl a).mp ha'; omega
  have hI_unique_y : ∀ j < t + 2, idxY t j ∈ (etaBasisB t s).1 ↔
      (if s < t + 2 then j = s else j = 0) := by
    intro j hj
    unfold etaBasisB
    split_ifs with hslt
    · simp only [Finset.mem_insert]
      constructor
      · rintro (heq | hmem)
        · have := congrArg Fin.val heq; rw [idxY_val hj, idxY_val hslt] at this; omega
        · have := (mem_setXlt_iff hs (idxY t j)).mp hmem; rw [idxY_val hj] at this; omega
      · rintro rfl; left; rfl
    · simp only [Finset.mem_insert]
      constructor
      · rintro (heq | hmem)
        · have := congrArg Fin.val heq; rw [idxY_val hj, idxY_val (by omega)] at this; omega
        · have := (mem_setXlt_iff le_rfl (idxY t j)).mp hmem; rw [idxY_val hj] at this; omega
      · rintro rfl; left; rfl
  have hK_eq_ge : (etaBasisB t s).2 = setXge t s := by
    unfold etaBasisB
    split_ifs with hslt
    · rfl
    · have hseq : s = t + 2 := by omega
      subst hseq; unfold setXge; simp
  have hI_erase_y : (etaBasisB t s).1.erase (idxY t (if s < t + 2 then s else 0)) = setXlt t s := by
    unfold etaBasisB
    split_ifs with hslt
    · have hnot : idxY t s ∉ setXlt t s := by
        rw [mem_setXlt_iff hs, idxY_val hslt]; omega
      exact Finset.erase_insert hnot
    · have hseq : s = t + 2 := by omega
      subst hseq
      have hnot : idxY t 0 ∉ setXlt t (t + 2) := by
        rw [mem_setXlt_iff le_rfl, idxY_val (by omega)]; omega
      exact Finset.erase_insert hnot
  -- Helper: if `wedge (mon I₁ K₁) (mon I₂ K₂) (etaBasisB t s) ≠ 0` then `I₁ ∪ I₂ = eta.1`, `K₁ ∪ K₂ = eta.2`, and disjoint
  have hwedge_ne : ∀ {I₁ K₁ I₂ K₂ : Finset (Fin (3 * t + 7))},
      wedge (mon I₁ K₁) (mon I₂ K₂) (etaBasisB t s) ≠ 0 →
      Disjoint I₁ I₂ ∧ Disjoint K₁ K₂ ∧ I₁ ∪ I₂ = (etaBasisB t s).1 ∧ K₁ ∪ K₂ = (etaBasisB t s).2 := by
    intro I₁ K₁ I₂ K₂ hne
    rw [wedge_mon, wedgeBasis_eq_smul_mon] at hne
    split_ifs at hne with hdisj
    · rw [Finsupp.smul_apply, mon_apply] at hne
      split_ifs at hne with heq
      · exact ⟨hdisj.1, hdisj.2, congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      · simp at hne
    · simp at hne
  rw [extDeriv_mon]
  unfold extDerivBasis
  rw [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  have hsum1 : (I.sum fun a =>
      (((((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) • wedge (dGenB t a) (mon (I.erase a) K)) (etaBasisB t s))) = 0 := by
    apply Finset.sum_eq_zero; intro a haI
    rw [Finsupp.smul_apply, smul_eq_mul]
    suffices hw : wedge (dGenB t a) (mon (I.erase a) K) (etaBasisB t s) = 0 by rw [hw, mul_zero]
    by_contra hne
    by_cases halt : a.val < 2 * (t + 2)
    · have : dGenB t a = 0 := by unfold dGenB; simp [halt]
      rw [this, wedge_zero_left] at hne; exact hne rfl
    · set u := a.val - 2 * (t + 2)
      have hu_le : u ≤ t + 2 := by omega
      have ha_eq : a = idxZ t u := by apply Fin.ext; rw [idxZ_val hu_le]; omega
      by_cases hu0 : u = 0
      · have hd : dGenB t a = mon {idxX t 0} {idxY t 0} := by
          unfold dGenB; simp [halt, u, hu0, w11_eq_mon, idxX, idxY]
        rw [hd] at hne
        obtain ⟨_, _, _, hKun⟩ := hwedge_ne hne
        have hyK : idxY t 0 ∈ (etaBasisB t s).2 := hKun ▸ Finset.mem_union_left K (Finset.mem_singleton_self _)
        have := hK_lt_m _ hyK; rw [idxY_val (by omega)] at this; omega
      · have hd_split : dGenB t a =
            mon {idxX t (u - 1), idxY t (if u < t + 2 then u else 0)} ∅ +
            mon {idxY t (u - 1)} {idxX t (u - 1)} := by
          have hltXY : idxX t (u - 1) < idxY t (if u < t + 2 then u else 0) := by
            change (idxX t (u - 1)).val < (idxY t (if u < t + 2 then u else 0)).val
            rw [idxX_val (by omega), idxY_val (by split_ifs <;> omega)]; omega
          rw [← w10_eq_mon_of_lt hltXY, ← w11_eq_mon]
          unfold dGenB idxX idxY
          by_cases hult : u < t + 2
          · simp [halt, u, hu0, hult]
          · have hueq : u = t + 2 := by omega
            simp [halt, u, hueq]
        rw [hd_split, wedge_add_left, Finsupp.add_apply] at hne
        have hcases : wedge (mon {idxX t (u - 1), idxY t (if u < t + 2 then u else 0)} ∅)
            (mon (I.erase a) K) (etaBasisB t s) ≠ 0 ∨
            wedge (mon {idxY t (u - 1)} {idxX t (u - 1)})
              (mon (I.erase a) K) (etaBasisB t s) ≠ 0 := by
          by_contra hboth; push Not at hboth; exact hne (by rw [hboth.1, hboth.2, add_zero])
        rcases hcases with hc1 | hc2
        · -- Subcase 1: `(2, 0)` term hits `etaBasisB t s`, forcing `u = s` and `(I, K) = betaBasisB t s`
          obtain ⟨hdisjI, _, hIun, hKun⟩ := hwedge_ne hc1
          rw [Finset.empty_union, hK_eq_ge] at hKun
          have hy_mem : idxY t (if u < t + 2 then u else 0) ∈ (etaBasisB t s).1 :=
            hIun ▸ Finset.mem_union_left _ (by simp)
          have hy_eq := (hI_unique_y (if u < t + 2 then u else 0) (by split_ifs <;> omega)).mp hy_mem
          have hx_mem : idxX t (u - 1) ∈ (etaBasisB t s).1 :=
            hIun ▸ Finset.mem_union_left _ (by simp)
          have hus : u = s := by
            by_cases hult : u < t + 2
            · rw [ite_eq_left hult] at hy_eq
              by_cases hslt : s < t + 2
              · rw [ite_eq_left hslt] at hy_eq; exact hy_eq
              · rw [ite_eq_right hslt] at hy_eq; omega
            · have hueq : u = t + 2 := by omega
              rw [ite_eq_right hult] at hy_eq
              by_cases hslt : s < t + 2
              · rw [ite_eq_left hslt] at hy_eq
                -- `s = 0` contradicts `idxX t (t + 1) ∈ (etaBasisB t 0).1`!
                subst hy_eq
                unfold etaBasisB at hx_mem
                simp only [show (0 : ℕ) < t + 2 by omega, ↓reduceIte, Finset.mem_insert] at hx_mem
                rcases hx_mem with heq | hmem
                · have := congrArg Fin.val heq
                  rw [idxX_val (by omega), idxY_val (by omega)] at this; omega
                · have := (mem_setXlt_iff (by omega) _).mp hmem
                  rw [idxX_val (by omega)] at this; omega
              · omega
          subst hus
          apply h1
          have hIeq : I = insert (idxZ t u) (setXlt t (u - 1)) := by
            have her : I.erase a = setXlt t (u - 1) := by
              ext x
              constructor
              · intro hx
                have hx_in : x ∈ (etaBasisB t u).1 := hIun ▸ Finset.mem_union_right _ hx
                have hx_neY : x ≠ idxY t (if u < t + 2 then u else 0) :=
                  fun heq => Finset.disjoint_left.mp hdisjI (by simp) (heq ▸ hx)
                have hx_neX : x ≠ idxX t (u - 1) :=
                  fun heq => Finset.disjoint_left.mp hdisjI (by simp) (heq ▸ hx)
                have hx_lt : x ∈ setXlt t u := by
                  rw [← hI_erase_y]; exact Finset.mem_erase.mpr ⟨hx_neY, hx_in⟩
                rw [mem_setXlt_iff hs] at hx_lt
                rw [mem_setXlt_iff (by omega)]
                have hxval_ne : x.val ≠ u - 1 := fun heq => hx_neX (by
                  apply Fin.ext; rw [idxX_val (by omega)]; exact heq)
                omega
              · intro hx
                have hx_lt : x ∈ setXlt t u := by
                  rw [mem_setXlt_iff hs]; have := (mem_setXlt_iff (by omega) x).mp hx; omega
                have hx_in : x ∈ (etaBasisB t u).1 :=
                  Finset.mem_of_mem_erase (hI_erase_y.symm ▸ hx_lt)
                rw [← hIun, Finset.mem_union] at hx_in
                rcases hx_in with hxy | hxI
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
                  have := (mem_setXlt_iff (by omega) x).mp hx
                  rcases hxy with rfl | rfl
                  · rw [idxX_val (by omega)] at this; omega
                  · rw [idxY_val (by split_ifs <;> omega)] at this; omega
                · exact hxI
            rw [← Finset.insert_erase haI, her, ha_eq]
          exact Prod.ext (by simp [betaBasisB, hu0, hIeq]) (by simp [betaBasisB, hu0, hKun])
        · -- Subcase 2: `(1, 1)` term hits `etaBasisB t s`, forcing `u = s + 1` and `(I, K) = betaBasisB t (s + 1)`
          obtain ⟨hdisjI, hdisjK, hIun, hKun⟩ := hwedge_ne hc2
          rw [hK_eq_ge] at hKun
          have hy_mem : idxY t (u - 1) ∈ (etaBasisB t s).1 :=
            hIun ▸ Finset.mem_union_left _ (Finset.mem_singleton_self _)
          have hx_mem : idxX t (u - 1) ∈ setXge t s :=
            hKun ▸ Finset.mem_union_left _ (Finset.mem_singleton_self _)
          have hx_ge : s ≤ u - 1 := by
            have := (mem_setXge_iff hs _).mp hx_mem; rw [idxX_val (by omega)] at this; exact this.1
          have hslt : s < t + 2 := by omega
          have hy_eq := (hI_unique_y (u - 1) (by omega)).mp hy_mem
          rw [ite_eq_left hslt] at hy_eq
          have hus : u = s + 1 := by omega
          apply h2 hslt
          have hIeq : I = insert (idxZ t (s + 1)) (setXlt t s) := by
            have her : I.erase a = setXlt t s := by
              have h1' := congrArg (fun S => S.erase (idxY t (u - 1))) hIun
              rw [Finset.singleton_union,
                  Finset.erase_insert (Finset.disjoint_singleton_left.mp hdisjI)] at h1'
              rw [h1', show u - 1 = s by omega, ← hI_erase_y, ite_eq_left hslt]
            rw [← Finset.insert_erase haI, her, ha_eq, hus]
          have hKeq : K = setXge t (s + 1) := by
            have h1' := congrArg (fun S => S.erase (idxX t (u - 1))) hKun
            rw [Finset.singleton_union,
                Finset.erase_insert (Finset.disjoint_singleton_left.mp hdisjK)] at h1'
            rw [h1', show u - 1 = s by omega]
            ext x
            simp only [Finset.mem_erase, mem_setXge_iff hs, mem_setXge_iff (by omega : s + 1 ≤ t + 2)]
            constructor
            · rintro ⟨hneX, h1', h2'⟩
              have hne_val : x.val ≠ s := fun heq => hneX (by
                apply Fin.ext; rw [idxX_val (by omega)]; exact heq)
              omega
            · rintro ⟨h1', h2'⟩
              refine ⟨fun heq => ?_, by omega, h2'⟩
              have := congrArg Fin.val heq; rw [idxX_val (by omega)] at this; omega
          exact Prod.ext (by simp [betaBasisB, hIeq]) (by simp [betaBasisB, hKeq])
  have hsum2 : (K.sum fun b =>
      (((((-1 : ℤ) ^ (I.card + posIn b K) : ℤ) : ℂ) •
        wedge (conjForm (dGenB t b)) (mon I (K.erase b))) (etaBasisB t s))) = 0 := by
    apply Finset.sum_eq_zero; intro b hbK
    rw [Finsupp.smul_apply, smul_eq_mul]
    suffices hw : wedge (conjForm (dGenB t b)) (mon I (K.erase b)) (etaBasisB t s) = 0 by
      rw [hw, mul_zero]
    by_contra hne
    by_cases hblt : b.val < 2 * (t + 2)
    · have : dGenB t b = 0 := by unfold dGenB; simp [hblt]
      rw [this, conjForm_zero, wedge_zero_left] at hne; exact hne rfl
    · set u := b.val - 2 * (t + 2)
      have hu_le : u ≤ t + 2 := by omega
      have hb_eq : b = idxZ t u := by apply Fin.ext; rw [idxZ_val hu_le]; omega
      by_cases hu0 : u = 0
      · have hd : conjForm (dGenB t b) = -(mon {idxY t 0} {idxX t 0}) := by
          have : dGenB t b = w11 (idxX t 0) (idxY t 0) := by
            unfold dGenB idxX idxY; simp [hblt, u, hu0]
          rw [this, w11_eq_mon, conjForm_mon]; simp
        rw [hd, wedge_neg_left, Finsupp.neg_apply, neg_eq_zero] at hne
        obtain ⟨hdisjI, hdisjK, hIun, hKun⟩ := hwedge_ne hne
        rw [hK_eq_ge] at hKun
        have hx_mem : idxX t 0 ∈ setXge t s :=
          hKun ▸ Finset.mem_union_left _ (Finset.mem_singleton_self _)
        have hs0 : s = 0 := by
          have := (mem_setXge_iff hs _).mp hx_mem; rw [idxX_val (by omega)] at this; omega
        subst hs0
        apply h1
        have hIeq : I = ∅ := by
          have h1' := congrArg (fun S => S.erase (idxY t 0)) hIun
          rw [Finset.singleton_union, Finset.erase_insert (Finset.disjoint_singleton_left.mp hdisjI)] at h1'
          have h0 : (etaBasisB t 0).1.erase (idxY t 0) = setXlt t 0 := by simpa using hI_erase_y
          rw [h1', h0]; unfold setXlt; simp
        have hKeq : K = insert (idxZ t 0) (setXge t 1) := by
          have h1' := congrArg (fun S => S.erase (idxX t 0)) hKun
          rw [Finset.singleton_union, Finset.erase_insert (Finset.disjoint_singleton_left.mp hdisjK)] at h1'
          have her : K.erase b = setXge t 1 := by
            rw [h1']; ext x
            simp only [Finset.mem_erase, mem_setXge_iff (by omega : 0 ≤ t + 2),
              mem_setXge_iff (by omega : 1 ≤ t + 2)]
            constructor
            · rintro ⟨hneX, _, h2'⟩
              have : x.val ≠ 0 := fun heq => hneX (by apply Fin.ext; rw [idxX_val (by omega)]; exact heq)
              omega
            · rintro ⟨h1', h2'⟩
              refine ⟨fun heq => ?_, by omega, h2'⟩
              have := congrArg Fin.val heq; rw [idxX_val (by omega)] at this; omega
          rw [← Finset.insert_erase hbK, her, hb_eq, hu0]
        exact Prod.ext (by simp [betaBasisB, hIeq]) (by simp [betaBasisB, hKeq])
      · -- `u ≥ 1`: every term of `conjForm (dGenB t b)` puts a `y`-index into `K`, impossible!
        have hltXY : idxX t (u - 1) < idxY t (if u < t + 2 then u else 0) := by
          change (idxX t (u - 1)).val < (idxY t (if u < t + 2 then u else 0)).val
          rw [idxX_val (by omega), idxY_val (by split_ifs <;> omega)]; omega
        have hd_conj : conjForm (dGenB t b) =
            mon ∅ {idxX t (u - 1), idxY t (if u < t + 2 then u else 0)} +
            -(mon {idxX t (u - 1)} {idxY t (u - 1)}) := by
          have hd : dGenB t b =
              mon {idxX t (u - 1), idxY t (if u < t + 2 then u else 0)} ∅ +
              mon {idxY t (u - 1)} {idxX t (u - 1)} := by
            rw [← w10_eq_mon_of_lt hltXY, ← w11_eq_mon]
            unfold dGenB idxX idxY
            by_cases hult : u < t + 2
            · simp [hblt, u, hu0, hult]
            · have hueq : u = t + 2 := by omega
              simp [hblt, u, hueq]
          rw [hd, conjForm_add, conjForm_mon, conjForm_mon]
          simp
        rw [hd_conj, wedge_add_left, wedge_neg_left, Finsupp.add_apply, Finsupp.neg_apply] at hne
        have h1z : wedge (mon ∅ {idxX t (u - 1), idxY t (if u < t + 2 then u else 0)})
            (mon I (K.erase b)) (etaBasisB t s) = 0 := by
          by_contra hc
          obtain ⟨_, _, _, hKun⟩ := hwedge_ne hc
          have hyK : idxY t (if u < t + 2 then u else 0) ∈ (etaBasisB t s).2 :=
            hKun ▸ Finset.mem_union_left _ (by simp)
          have := hK_lt_m _ hyK; rw [idxY_val (by split_ifs <;> omega)] at this; omega
        have h2z : wedge (mon {idxX t (u - 1)} {idxY t (u - 1)})
            (mon I (K.erase b)) (etaBasisB t s) = 0 := by
          by_contra hc
          obtain ⟨_, _, _, hKun⟩ := hwedge_ne hc
          have hyK : idxY t (u - 1) ∈ (etaBasisB t s).2 :=
            hKun ▸ Finset.mem_union_left _ (Finset.mem_singleton_self _)
          have := hK_lt_m _ hyK; rw [idxY_val (by omega)] at this; omega
        rw [h1z, h2z] at hne; simp at hne
  rw [hsum1, hsum2, add_zero]

private lemma extDeriv_dGenB_apply_etaBasis_lt {t s : ℕ} (hs : s < t + 2)
    (η : BidegForm (3 * t + 7)) :
    extDeriv (dGenB t) η (etaBasisB t s) =
      (if s = 0 then (((-1 : ℤ) ^ (t + 2) : ℤ) : ℂ) else (((-1 : ℤ) ^ (s - 1) : ℤ) : ℂ)) *
        η (betaBasisB t s) +
      (((-1 : ℤ) ^ s : ℤ) : ℂ) * η (betaBasisB t (s + 1)) := by
  have hne_bb : betaBasisB t s ≠ betaBasisB t (s + 1) := by
    intro h
    have h1 := congrArg (fun p => p.1.card) h
    have hcs : (betaBasisB t s).1.card = s := by
      unfold betaBasisB
      split_ifs with hs0
      · subst hs0; simp
      · have hnot : idxZ t s ∉ setXlt t (s - 1) := by
          rw [mem_setXlt_iff (by omega), idxZ_val (by omega)]; omega
        rw [Finset.card_insert_of_notMem hnot, setXlt_card (by omega)]; omega
    have hcs1 : (betaBasisB t (s + 1)).1.card = s + 1 := by
      unfold betaBasisB
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hnot : idxZ t (s + 1) ∉ setXlt t s := by
        rw [mem_setXlt_iff (by omega), idxZ_val (by omega)]; omega
      rw [Finset.card_insert_of_notMem hnot, setXlt_card (by omega)]
    omega
  have hne_eta : ∀ a b : ℕ, a ≤ t + 2 → b ≤ t + 2 → a ≠ b → etaBasisB t a ≠ etaBasisB t b := by
    intro a b ha hb hab heq
    have hcard := congrArg (fun p => p.2.card) heq
    have hca : (etaBasisB t a).2.card = t + 2 - a := by
      unfold etaBasisB; split_ifs with h
      · exact setXge_card ha
      · simp; omega
    have hcb : (etaBasisB t b).2.card = t + 2 - b := by
      unfold etaBasisB; split_ifs with h
      · exact setXge_card hb
      · simp; omega
    omega
  have hval_s : extDeriv (dGenB t) (betaFormB t s) (etaBasisB t s) =
      if s = 0 then (((-1 : ℤ) ^ (t + 2) : ℤ) : ℂ) else (((-1 : ℤ) ^ (s - 1) : ℤ) : ℂ) := by
    by_cases hs0 : s = 0
    · subst hs0
      rw [ite_eq_left rfl, extDeriv_betaFormB_zero, etaFormB, Finsupp.smul_apply, mon_apply_self,
          smul_eq_mul, mul_one]
    · rw [ite_eq_right hs0, extDeriv_betaFormB_pos (by omega) (by omega), Finsupp.add_apply,
          Finsupp.smul_apply, Finsupp.smul_apply, etaFormB, etaFormB, mon_apply_self, mon_apply,
          ite_eq_right (hne_eta (s - 1) s (by omega) (by omega) (by omega))]
      simp
  have hval_s1 : extDeriv (dGenB t) (betaFormB t (s + 1)) (etaBasisB t s) =
      (((-1 : ℤ) ^ s : ℤ) : ℂ) := by
    rw [extDeriv_betaFormB_pos (by omega) (by omega), Nat.add_sub_cancel, Finsupp.add_apply,
        Finsupp.smul_apply, Finsupp.smul_apply, etaFormB, etaFormB, mon_apply_self, mon_apply,
        ite_eq_right (hne_eta (s + 1) s (by omega) (by omega) (by omega))]
    simp
  conv_lhs => rw [form_eq_sum_mon η, extDeriv_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ p : BidegBasis (3 * t + 7),
      (η p • extDeriv (dGenB t) (mon p.1 p.2)) (etaBasisB t s) =
        (if p = betaBasisB t s then
          (if s = 0 then (((-1 : ℤ) ^ (t + 2) : ℤ) : ℂ) else (((-1 : ℤ) ^ (s - 1) : ℤ) : ℂ)) *
            η (betaBasisB t s) else 0) +
        (if p = betaBasisB t (s + 1) then
          (((-1 : ℤ) ^ s : ℤ) : ℂ) * η (betaBasisB t (s + 1)) else 0) := by
    intro p
    rw [Finsupp.smul_apply, smul_eq_mul]
    by_cases hp1 : p = betaBasisB t s
    · subst hp1
      rw [ite_eq_left rfl, ite_eq_right hne_bb, add_zero]
      change η (betaBasisB t s) * extDeriv (dGenB t) (betaFormB t s) (etaBasisB t s) = _
      rw [hval_s, mul_comm]
    · by_cases hp2 : p = betaBasisB t (s + 1)
      · subst hp2
        rw [ite_eq_right hp1, ite_eq_left rfl, zero_add]
        change η (betaBasisB t (s + 1)) * extDeriv (dGenB t) (betaFormB t (s + 1)) (etaBasisB t s) = _
        rw [hval_s1, mul_comm]
      · rw [ite_eq_right hp1, ite_eq_right hp2, add_zero,
            extDeriv_dGenB_mon_etaBasis_eq_zero (by omega) p.1 p.2 hp1 (fun _ => hp2), mul_zero]
  simp_rw [extDeriv_smul, hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  congr 1
  · by_cases hm : betaBasisB t s ∈ η.support
    · simp only [hm, ↓reduceIte]
    · simp only [hm, ↓reduceIte]; rw [Finsupp.notMem_support_iff.mp hm, mul_zero]
  · by_cases hm : betaBasisB t (s + 1) ∈ η.support
    · simp only [hm, ↓reduceIte]
    · simp only [hm, ↓reduceIte]; rw [Finsupp.notMem_support_iff.mp hm, mul_zero]

private lemma extDeriv_dGenB_apply_etaBasis_top (t : ℕ) (η : BidegForm (3 * t + 7)) :
    extDeriv (dGenB t) η (etaBasisB t (t + 2)) =
      (((-1 : ℤ) ^ (t + 1) : ℤ) : ℂ) * η (betaBasisB t (t + 2)) := by
  have hval : extDeriv (dGenB t) (betaFormB t (t + 2)) (etaBasisB t (t + 2)) =
      (((-1 : ℤ) ^ (t + 1) : ℤ) : ℂ) := by
    rw [extDeriv_betaFormB_pos (by omega) le_rfl, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.smul_apply, etaFormB, etaFormB, mon_apply_self, mon_apply]
    have hne : etaBasisB t (t + 1) ≠ etaBasisB t (t + 2) := by
      intro h
      have := congrArg (fun p => p.2.card) h
      have h1 : (etaBasisB t (t + 1)).2.card = 1 := by
        unfold etaBasisB; simp only [show t + 1 < t + 2 by omega, ↓reduceIte]
        rw [setXge_card (by omega)]; omega
      have h2 : (etaBasisB t (t + 2)).2.card = 0 := by unfold etaBasisB; simp
      omega
    rw [show t + 2 - 1 = t + 1 by omega]
    simp only [Prod.mk.eta, hne, ↓reduceIte, smul_eq_mul, mul_zero, mul_one, zero_add]
  conv_lhs => rw [form_eq_sum_mon η, extDeriv_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ p : BidegBasis (3 * t + 7),
      (η p • extDeriv (dGenB t) (mon p.1 p.2)) (etaBasisB t (t + 2)) =
        if p = betaBasisB t (t + 2) then
          (((-1 : ℤ) ^ (t + 1) : ℤ) : ℂ) * η (betaBasisB t (t + 2))
        else 0 := by
    intro p
    rw [Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p = betaBasisB t (t + 2)
    · subst hp
      simp only [↓reduceIte]
      change η (betaBasisB t (t + 2)) * extDeriv (dGenB t) (betaFormB t (t + 2)) (etaBasisB t (t + 2)) = _
      rw [hval, mul_comm]
    · simp only [hp, ↓reduceIte]
      rw [extDeriv_dGenB_mon_etaBasis_eq_zero le_rfl p.1 p.2 hp (fun h => absurd h (lt_irrefl _)),
          mul_zero]
  simp_rw [extDeriv_smul, hterm]
  rw [Finset.sum_ite_eq']
  by_cases hm : betaBasisB t (t + 2) ∈ η.support
  · simp only [hm, ↓reduceIte]
  · simp only [hm, ↓reduceIte]; rw [Finsupp.notMem_support_iff.mp hm, mul_zero]

private lemma frolicher_dGenB (t : ℕ) :
    FrolicherDiffNonzeroForm (extDeriv (dGenB t)) (t + 3) 0 (t + 2) := by
  set xB : BidegForm (3 * t + 7) :=
    (((-1 : ℤ) ^ (t + 2) : ℤ) : ℂ) • betaFormB t 0 -
      (Finset.Icc 1 (t + 2)).sum fun s => betaFormB t s
  have hxB_filt : InHodgeFilt 0 (0 + (t + 2)) xB := by
    rw [zero_add, inHodgeFilt_zero_iff]
    exact isTotDeg_sub (isTotDeg_smul _ (betaFormB_isTotDeg (by omega)))
      (isTotDeg_sum _ _ fun s hs => betaFormB_isTotDeg (Finset.mem_Icc.mp hs).2)
  have hdxB : extDeriv (dGenB t) xB =
      (((-1 : ℤ) ^ (t + 2) : ℤ) : ℂ) • etaFormB t (t + 2) := by
    have htele : ∀ n : ℕ, n ≤ t + 2 →
        (((-1 : ℤ) ^ (t + 2) : ℤ) : ℂ) • extDeriv (dGenB t) (betaFormB t 0) -
          ((Finset.Icc 1 n).sum fun s => extDeriv (dGenB t) (betaFormB t s)) =
        (((-1 : ℤ) ^ n : ℤ) : ℂ) • etaFormB t n := by
      intro n
      induction n with
      | zero =>
        intro _
        rw [extDeriv_betaFormB_zero, smul_smul]
        have hsq : (((-1 : ℤ) ^ (t + 2) : ℤ) : ℂ) * (((-1 : ℤ) ^ (t + 2) : ℤ) : ℂ) = 1 := by
          norm_cast; exact neg_one_pow_mul_self_int _
        rw [hsq, one_smul]
        have hemp : Finset.Icc 1 0 = ∅ := by decide
        rw [hemp, Finset.sum_empty, sub_zero]; simp
      | succ k ih =>
        intro hk
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
        rw [hIcc, Finset.sum_insert hnot, add_comm (extDeriv (dGenB t) (betaFormB t (k + 1))),
            sub_add_eq_sub_sub, ih (by omega),
            extDeriv_betaFormB_pos (by omega) hk, Nat.add_sub_cancel]
        have hpow : (((-1 : ℤ) ^ (k + 1) : ℤ) : ℂ) = -(((-1 : ℤ) ^ k : ℤ) : ℂ) := by
          rw [pow_succ]; norm_num
        rw [hpow, neg_smul]
        abel
    dsimp only [xB]
    rw [extDeriv_sub, extDeriv_smul, extDeriv_sum]
    exact htele (t + 2) le_rfl
  have hdxB_filt : InHodgeFilt (0 + (t + 3)) (0 + (t + 2) + 1) (extDeriv (dGenB t) xB) := by
    rw [hdxB]
    simpa [zero_add] using (isBideg_smul _ (etaFormB_top_isBideg t)).inHodgeFilt (r := t + 3) le_rfl
  refine ⟨xB, hxB_filt, hdxB_filt, fun η γ hη hγ heq => ?_⟩
  have hγ0 : γ = 0 := inHodgeFilt_gt_eq_zero (by omega) hγ
  rw [hγ0, add_zero, hdxB] at heq
  have hη0 : η (betaBasisB t 0) = 0 := by
    by_contra hne
    have hmem : betaBasisB t 0 ∈ η.support := Finsupp.mem_support_iff.mpr hne
    have hp := (hη _ hmem).1
    simp [betaBasisB] at hp
  have hη_zero : ∀ s : ℕ, s ≤ t + 2 → η (betaBasisB t s) = 0 := by
    intro s
    induction s with
    | zero => intro _; exact hη0
    | succ k ih =>
      intro hk
      have hlt : k < t + 2 := by omega
      have hne_eta : etaBasisB t (t + 2) ≠ etaBasisB t k := by
        intro h
        have hcard := congrArg (fun p => p.2.card) h
        have h1 : (etaBasisB t (t + 2)).2.card = 0 := by unfold etaBasisB; simp
        have h2 : (etaBasisB t k).2.card = t + 2 - k := by
          unfold etaBasisB; rw [ite_eq_left hlt, setXge_card (by omega)]
        omega
      have hcoeff := congrArg (fun f => f (etaBasisB t k)) heq
      rw [extDeriv_dGenB_apply_etaBasis_lt hlt η, ih (by omega), mul_zero, zero_add,
          etaFormB, Finsupp.smul_apply, mon_apply, ite_eq_right hne_eta, smul_zero] at hcoeff
      have hsign_ne : (((-1 : ℤ) ^ k : ℤ) : ℂ) ≠ 0 := by
        exact_mod_cast (pow_ne_zero k (by norm_num : (-1 : ℤ) ≠ 0))
      exact (mul_eq_zero.mp hcoeff.symm).resolve_left hsign_ne
  have htop := congrArg (fun f => f (etaBasisB t (t + 2))) heq
  rw [extDeriv_dGenB_apply_etaBasis_top t η, hη_zero (t + 2) le_rfl, mul_zero,
      etaFormB, Finsupp.smul_apply, mon_apply_self, smul_eq_mul, mul_one] at htop
  have hsign_ne : (((-1 : ℤ) ^ (t + 2) : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero (t + 2) (by norm_num : (-1 : ℤ) ≠ 0))
  exact hsign_ne htop

end PartB

/-! ### Main Theorem 5 (`thm:all-r`) -/

/-- **Theorem 5 (`thm:all-r`):** Complete unconditional proof of both all-page edge bounds
`S_{n(r)}` (`r = k + 2 ≥ 2`) and `2`-step integer nilmanifolds `B_{t+3}` (`r = t + 3 ≥ 3`). -/
theorem thm_5_all_r_edge_bounds_proof :
    (∀ k : ℕ,
      IsIntegrableDGA (dGenS k) ∧
      FrolicherDiffNonzeroForm (extDeriv (dGenS k)) (k + 2) 0 (k + 1)) ∧
    (∀ t : ℕ,
      IsIntegrableDGA (dGenB t) ∧
      HasGaussianIntStruct (dGenB t) ∧
      IsNilpotentStep 2 (dGenB t) ∧
      FrolicherDiffNonzeroForm (extDeriv (dGenB t)) (t + 3) 0 (t + 2)) :=
  ⟨fun k => ⟨isIntegrableDGA_dGenS k, frolicher_dGenS k⟩,
   fun t => ⟨isIntegrableDGA_dGenB t, hasGaussianIntStruct_dGenB t,
     isNilpotentStep_dGenB t, frolicher_dGenB t⟩⟩

end StelzigBetti
end
