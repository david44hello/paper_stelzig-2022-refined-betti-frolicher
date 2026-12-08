/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import StelzigBetti.Defs.Constructions
public import StelzigBetti.Proofs.Core.ExteriorAlgebraProps
public import StelzigBetti.Proofs.Lane2.ExtAlgMap

/-!
# Theorem 2 (`thm:dim3-universal-ring`): Beltrami-Twisted Solvmanifold `X_3`

Proves `thm_2_dim3_universal_ring_proof`, matching `StelzigBetti.thm_2_dim3_universal_ring`
in `StelzigBetti/Paper/Statements.lean`:
1. `IsIntegrableDGA dGenX3`;
2. Diophantine norm lower bound `1 / (|k₁| + 2|k₂|) ≤ |k₁ + k₂ (√5 - 1)/2|` for `(k₁, k₂) ≠ (0, 0)`;
3. Base-Fourier contraction homotopy: `HasDimE1 (x3ModeDiff a b) p q 0` for all
   `(a, b) ∉ {(0, 0), (0, 2), (0, -2)}` and `p, q : Fin 4`;
4. Surviving summands `V_{0,0} ⊕ V_{0,2} ⊕ V_{0,-2}`: exact `E_1`-dimensions summing to
   `dimE1TableX3 p q` (total `48`);
5. `HasRankD2 (x3ModeDiff 0 2) p (q + 1) 0` and `HasRankD2 (x3ModeDiff 0 (-2)) p (q + 1) 0`
   for all `p : Fin 2, q : Fin 3`;
6. `HasRankD2 (x3ModeDiff 0 0) 0 1 1` and `HasRankD2 (x3ModeDiff 0 0) 0 2 1`.
-/

@[expose] public section

namespace StelzigBetti

private abbrev x0 : Fin 3 := 0
private abbrev x1 : Fin 3 := 1
private abbrev x2 : Fin 3 := 2

/-! ### Part 1: Integrability of `dGenX3` -/

private lemma dGenX3_0 : dGenX3 x0 = mon {x0, x1} ∅ + mon {x1} {x2} := by
  unfold dGenX3; dsimp only [w10, w11, x0, x1, x2]
  have h1 : wedge (gen10 (0 : Fin 3)) (gen10 (1 : Fin 3)) = mon {0, 1} ∅ := by
    rw [show gen10 (1 : Fin 3) = mon {1} ∅ from rfl, wedge_gen10_mon_of_notMem (by decide)]
    have hp : posIn (0 : Fin 3) {1} = 0 := by decide
    simp [hp]
  have h2 : wedge (gen10 (1 : Fin 3)) (gen01 (2 : Fin 3)) = mon {1} {2} := by
    rw [gen10, gen01, wedge_mon, wedgeBasis_eq_smul_mon]
    simp [wedgeSign_empty_left, wedgeSign_empty_right]
  change wedge (gen10 (0 : Fin 3)) (gen10 (1 : Fin 3)) +
      wedge (gen10 (1 : Fin 3)) (gen01 (2 : Fin 3)) = _
  rw [h1, h2]

private lemma dGenX3_1 : dGenX3 x1 = 0 := by
  unfold dGenX3; rfl

private lemma dGenX3_2 : dGenX3 x2 = -mon {x2} {x1} := by
  unfold dGenX3; dsimp only [w01_10, x1, x2]
  change wedge (gen01 (1 : Fin 3)) (gen10 (2 : Fin 3)) = -mon {2} {1}
  rw [show gen10 (2 : Fin 3) = mon {2} ∅ from rfl, wedge_gen01_mon_of_notMem (by decide)]
  have hp : posIn (1 : Fin 3) ∅ = 0 := by decide
  simp [hp]

private lemma dGenX3_isIntegrable : IsIntegrableDGA dGenX3 := by
  have hw10_self : ∀ i : Fin 3, wedge (gen10 i) (gen10 i) = 0 := fun i =>
    wedge_gen10_mon_of_mem (Finset.mem_singleton_self i)
  have hw01_self : ∀ i : Fin 3, wedge (gen01 i) (gen01 i) = 0 := fun i =>
    wedge_gen01_mon_of_mem (Finset.mem_singleton_self i)
  constructor
  · intro i b hb
    fin_cases i <;> dsimp only at hb
    · rw [show (⟨0, by decide⟩ : Fin 3) = x0 from rfl, dGenX3_0] at hb
      rcases Finset.mem_union.mp (Finsupp.support_add hb) with h | h <;>
        (rw [support_mon, Finset.mem_singleton] at h; subst h)
      · left; exact ⟨by decide, rfl⟩
      · right; exact ⟨rfl, rfl⟩
    · rw [show (⟨1, by decide⟩ : Fin 3) = x1 from rfl, dGenX3_1] at hb; simp at hb
    · rw [show (⟨2, by decide⟩ : Fin 3) = x2 from rfl, dGenX3_2] at hb
      rw [Finsupp.support_neg, support_mon, Finset.mem_singleton] at hb; subst hb
      right; exact ⟨rfl, rfl⟩
  · intro i
    have hd0 : extDeriv dGenX3 (gen10 x0) = mon {x0, x1} ∅ + mon {x1} {x2} :=
      (extDeriv_gen10 dGenX3 x0).trans dGenX3_0
    have hd1 : extDeriv dGenX3 (gen10 x1) = 0 := (extDeriv_gen10 dGenX3 x1).trans dGenX3_1
    have hd2 : extDeriv dGenX3 (gen10 x2) = -mon {x2} {x1} :=
      (extDeriv_gen10 dGenX3 x2).trans dGenX3_2
    have hd1b : extDeriv dGenX3 (gen01 x1) = 0 := by
      rw [extDeriv_gen01, dGenX3_1, conjForm_zero]
    have hd2b : extDeriv dGenX3 (gen01 x2) = mon {x1} {x2} := by
      rw [extDeriv_gen01, dGenX3_2, conjForm_neg, conjForm_mon]; simp
    have hdeg : ∀ j : Fin 3, IsTotDeg 2 (dGenX3 j) := by
      intro j; fin_cases j <;> dsimp only
      · rw [show (⟨0, by decide⟩ : Fin 3) = x0 from rfl, dGenX3_0]
        exact isTotDeg_add (isTotDeg_mon (by decide)) (isTotDeg_mon (by decide))
      · rw [show (⟨1, by decide⟩ : Fin 3) = x1 from rfl, dGenX3_1]; exact isTotDeg_zero
      · rw [show (⟨2, by decide⟩ : Fin 3) = x2 from rfl, dGenX3_2]
        exact isTotDeg_neg (isTotDeg_mon (by decide))
    fin_cases i <;> dsimp only
    · rw [show (⟨0, by decide⟩ : Fin 3) = x0 from rfl, dGenX3_0, extDeriv_add]
      have h1 : mon {x0, x1} ∅ = wedge (gen10 x0) (gen10 x1) := by
        rw [show gen10 x1 = mon {x1} ∅ from rfl, wedge_gen10_mon_of_notMem (by decide)]
        have hp : posIn x0 {x1} = 0 := by decide
        simp [hp]
      have h2 : mon {x1} {x2} = wedge (gen10 x1) (gen01 x2) := by
        rw [gen10, gen01, wedge_mon, wedgeBasis_eq_smul_mon]
        simp [wedgeSign_empty_left, wedgeSign_empty_right]
      rw [h1, h2, extDeriv_wedge hdeg (isTotDeg_gen10 x0), extDeriv_wedge hdeg (isTotDeg_gen10 x1),
          hd0, hd1, hd2b, wedge_zero_left, wedge_zero_right, smul_zero, add_zero, zero_add,
          wedge_add_left]
      have hw1 : wedge (mon {x0, x1} ∅) (gen10 x1) = 0 := by
        rw [h1, wedge_assoc, hw10_self x1, wedge_zero_right]
      have hw2 : wedge (mon {x1} {x2}) (gen10 x1) = 0 := by
        rw [h2, wedge_assoc, wedge_graded_comm (isTotDeg_gen01 x2) (isTotDeg_gen10 x1),
            wedge_smul_right, ← wedge_assoc, hw10_self x1, wedge_zero_left, smul_zero]
      have hw3 : wedge (gen10 x1) (mon {x1} {x2}) = 0 :=
        wedge_gen10_mon_of_mem (Finset.mem_singleton_self x1)
      rw [hw1, hw2, hw3, add_zero, smul_zero, add_zero]
    · rw [show (⟨1, by decide⟩ : Fin 3) = x1 from rfl, dGenX3_1, extDeriv_zero]
    · rw [show (⟨2, by decide⟩ : Fin 3) = x2 from rfl, dGenX3_2, extDeriv_neg]
      have h3 : mon {x2} {x1} = wedge (gen10 x2) (gen01 x1) := by
        rw [gen10, gen01, wedge_mon, wedgeBasis_eq_smul_mon]
        simp [wedgeSign_empty_left, wedgeSign_empty_right]
      rw [h3, extDeriv_wedge hdeg (isTotDeg_gen10 x2), hd2, hd1b, wedge_zero_right, smul_zero,
          add_zero, wedge_neg_left, h3, wedge_assoc, hw01_self x1, wedge_zero_right,
          neg_zero, neg_zero]

/-! ### Part 2: Diophantine Norm Lower Bound -/

private lemma nat_sq_ne_five_mul_sq : ∀ b a : ℕ, 0 < b → a ^ 2 ≠ 5 * b ^ 2 := by
  have hdiv5 : ∀ n : ℕ, (n ^ 2) % 5 = 0 → n % 5 = 0 := by
    intro n hmod
    have hsq : ((n % 5) * (n % 5)) % 5 = 0 := by
      rw [← Nat.mul_mod, ← sq]; exact hmod
    have hlt : n % 5 < 5 := Nat.mod_lt n (by decide)
    have h5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases h5 with h | h | h | h | h <;> simp [h] at hsq ⊢
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a hb heq
    have ha5 : a % 5 = 0 := hdiv5 a (by omega)
    obtain ⟨a', ha'⟩ : ∃ a', a = 5 * a' := ⟨a / 5, by omega⟩
    have heq2 : 5 * a' ^ 2 = b ^ 2 := by nlinarith
    have hb5 : b % 5 = 0 := hdiv5 b (by omega)
    obtain ⟨b', hb'⟩ : ∃ b', b = 5 * b' := ⟨b / 5, by omega⟩
    exact ih b' (by omega) a' (by omega) (by nlinarith)

private lemma diophantine_golden_bound (k₁ k₂ : ℤ) (hne : k₁ ≠ 0 ∨ k₂ ≠ 0) :
    (1 : ℝ) / ((|k₁| : ℝ) + 2 * (|k₂| : ℝ)) ≤
      |(k₁ : ℝ) + (k₂ : ℝ) * ((Real.sqrt 5 - 1) / 2)| := by
  have hnorm_nz : k₁ ^ 2 - k₁ * k₂ - k₂ ^ 2 ≠ 0 := by
    intro h0
    by_cases hk2 : k₂ = 0
    · subst hk2; simp at h0; exact hne.elim (fun h => h h0) (fun h => h rfl)
    · have hsq : (2 * k₁ - k₂) ^ 2 = 5 * k₂ ^ 2 := by linarith
      have hnat : (2 * k₁ - k₂).natAbs ^ 2 = 5 * k₂.natAbs ^ 2 := by
        zify; rw [sq_abs, sq_abs]; exact hsq
      exact nat_sq_ne_five_mul_sq k₂.natAbs (2 * k₁ - k₂).natAbs (Int.natAbs_pos.mpr hk2) hnat
  have hnorm_ge : (1 : ℝ) ≤ |((k₁ ^ 2 - k₁ * k₂ - k₂ ^ 2 : ℤ) : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |k₁ ^ 2 - k₁ * k₂ - k₂ ^ 2| := Int.one_le_abs hnorm_nz
    exact_mod_cast h1
  have hprod : ((k₁ : ℝ) + (k₂ : ℝ) * ((Real.sqrt 5 - 1) / 2)) *
      ((k₁ : ℝ) - (k₂ : ℝ) * ((Real.sqrt 5 + 1) / 2)) =
      ((k₁ ^ 2 - k₁ * k₂ - k₂ ^ 2 : ℤ) : ℝ) := by
    push_cast
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hconj_le : |(k₁ : ℝ) - (k₂ : ℝ) * ((Real.sqrt 5 + 1) / 2)| ≤
      (|(k₁ : ℝ)| + 2 * |(k₂ : ℝ)|) := by
    have hsqrt5 : Real.sqrt 5 ≤ 3 := by
      have : Real.sqrt 5 ≤ Real.sqrt 9 := Real.sqrt_le_sqrt (by norm_num)
      have h9 : Real.sqrt 9 = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hphi_pos : 0 ≤ (Real.sqrt 5 + 1) / 2 := by
      have := Real.sqrt_nonneg 5; linarith
    have hphi_le : (Real.sqrt 5 + 1) / 2 ≤ 2 := by linarith
    calc |(k₁ : ℝ) - (k₂ : ℝ) * ((Real.sqrt 5 + 1) / 2)|
        ≤ |(k₁ : ℝ)| + |(k₂ : ℝ) * ((Real.sqrt 5 + 1) / 2)| := abs_sub _ _
      _ = |(k₁ : ℝ)| + |(k₂ : ℝ)| * ((Real.sqrt 5 + 1) / 2) := by
          rw [abs_mul, abs_of_nonneg hphi_pos]
      _ ≤ |(k₁ : ℝ)| + |(k₂ : ℝ)| * 2 := by
          have := abs_nonneg (k₂ : ℝ); nlinarith
      _ = |(k₁ : ℝ)| + 2 * |(k₂ : ℝ)| := by ring
  have hden_pos : (0 : ℝ) < (|k₁| : ℝ) + 2 * (|k₂| : ℝ) := by
    have h1 : (0 : ℝ) ≤ (|k₁| : ℝ) := by exact_mod_cast abs_nonneg k₁
    have h2 : (0 : ℝ) ≤ (|k₂| : ℝ) := by exact_mod_cast abs_nonneg k₂
    rcases hne with h | h
    · have : (1 : ℝ) ≤ (|k₁| : ℝ) := by exact_mod_cast Int.one_le_abs h
      linarith
    · have : (1 : ℝ) ≤ (|k₂| : ℝ) := by exact_mod_cast Int.one_le_abs h
      linarith
  have hcast_abs : (|k₁| : ℝ) + 2 * (|k₂| : ℝ) = |(k₁ : ℝ)| + 2 * |(k₂ : ℝ)| := rfl
  rw [div_le_iff₀ hden_pos]
  calc (1 : ℝ) ≤ |((k₁ ^ 2 - k₁ * k₂ - k₂ ^ 2 : ℤ) : ℝ)| := hnorm_ge
    _ = |(k₁ : ℝ) + (k₂ : ℝ) * ((Real.sqrt 5 - 1) / 2)| *
        |(k₁ : ℝ) - (k₂ : ℝ) * ((Real.sqrt 5 + 1) / 2)| := by rw [← hprod, abs_mul]
    _ ≤ |(k₁ : ℝ) + (k₂ : ℝ) * ((Real.sqrt 5 - 1) / 2)| * (|(k₁ : ℝ)| + 2 * |(k₂ : ℝ)|) := by
        exact mul_le_mul_of_nonneg_left hconj_le (abs_nonneg _)
    _ = |(k₁ : ℝ) + (k₂ : ℝ) * ((Real.sqrt 5 - 1) / 2)| * ((|k₁| : ℝ) + 2 * (|k₂| : ℝ)) := by
        rw [hcast_abs]

/-! ### Part 3: Bar-Weight Decomposition & Universal Contracting Homotopy on `X_3` -/

private def wBarX3 (I K : Finset (Fin 3)) : ℤ :=
  (if x2 ∈ I then 1 else 0) - (if x0 ∈ K then 1 else 0)

private noncomputable def c1X3 (a b : ℤ) : ℂ :=
  ((b : ℂ) / 2) + Complex.I * (((Real.pi * (a : ℝ) / goldenT0 : ℝ) : ℂ))

private noncomputable def c2X3 (a b : ℤ) : ℂ :=
  (-(b : ℂ) / 2) + Complex.I * (((Real.pi * (a : ℝ) / goldenT0 : ℝ) : ℂ))

private noncomputable def lambdaX3 (a b w : ℤ) : ℂ :=
  (w : ℂ) + c2X3 a b

private lemma wBarX3_values (I K : Finset (Fin 3)) :
    wBarX3 I K = -1 ∨ wBarX3 I K = 0 ∨ wBarX3 I K = 1 := by
  unfold wBarX3; split_ifs <;> omega

private lemma lambdaX3_ne_zero_of_ne (a b w : ℤ) (_hw : w = -1 ∨ w = 0 ∨ w = 1)
    (hne : a ≠ 0 ∨ 2 * w ≠ b) : lambdaX3 a b w ≠ 0 := by
  intro h0
  unfold lambdaX3 c2X3 at h0
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.intCast_re, Complex.intCast_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im,
    zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add] at hre him
  rcases hne with ha | hb
  · have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have ht0 : (0 : ℝ) < goldenT0 := by
      unfold goldenT0 goldenLambda
      apply Real.log_pos
      have h5 : (1 : ℝ) < Real.sqrt 5 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have ha' : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
    have hnz : Real.pi * (a : ℝ) / goldenT0 ≠ 0 :=
      div_ne_zero (mul_ne_zero (ne_of_gt hpi) ha') (ne_of_gt ht0)
    simp only [neg_zero, zero_div, zero_add] at him
    exact hnz him
  · have h2 : ((2 * w : ℤ) : ℝ) = (b : ℝ) := by push_cast; linarith
    exact hb (Int.cast_injective h2)

private lemma x3ModeDiff_eq (a b : ℤ) (α : BidegForm 3) :
    x3ModeDiff a b α = extDeriv dGenX3 α + c1X3 a b • wedge (gen10 x1) α +
      c2X3 a b • wedge (gen01 x1) α := by
  unfold x3ModeDiff twistedExtDeriv c1X3 c2X3
  rw [show Fin.ofNat 3 1 = x1 from rfl, wedge_add_left, wedge_smul_left, wedge_smul_left]
  abel

/-- Action of `x3ModeDiff a b` splits into `del` and `delBar` on every form. -/
private lemma x3ModeDiff_isLinear (a b : ℤ) :
    (∀ α β, x3ModeDiff a b (α + β) = x3ModeDiff a b α + x3ModeDiff a b β) ∧
    (∀ (c : ℂ) α, x3ModeDiff a b (c • α) = c • x3ModeDiff a b α) ∧
    (x3ModeDiff a b 0 = 0) :=
  ⟨fun α β => twistedExtDeriv_add _ _ _ _ α β,
   fun c α => twistedExtDeriv_smul _ _ _ _ c α,
   twistedExtDeriv_zero _ _ _ _⟩

private lemma x3ModeDiff_split (a b : ℤ) (α : BidegForm 3) :
    del (x3ModeDiff a b) α + delBar (x3ModeDiff a b) α = x3ModeDiff a b α := by
  have h1 : ∀ (I K : Finset (Fin 3)),
      del (x3ModeDiff a b) (mon I K) + delBar (x3ModeDiff a b) (mon I K) =
        x3ModeDiff a b (mon I K) := by
    intro I K
    rw [del_mon, delBar_mon]
    have hsplit_ext := del_add_delBar_extDeriv dGenX3_isIntegrable (mon I K)
    rw [del_mon, delBar_mon] at hsplit_ext
    have htw := x3ModeDiff_eq a b (mon I K)
    rw [htw, bidegProj_add, bidegProj_add, bidegProj_add, bidegProj_add,
        bidegProj_smul, bidegProj_smul, bidegProj_smul, bidegProj_smul]
    have hb1 : IsBideg (I.card + 1) K.card (wedge (gen10 x1) (mon I K)) := by
      have h := isBideg_wedge (isBideg_gen10 x1) (isBideg_mon (I := I) (K := K) rfl rfl)
      simpa [Nat.add_comm] using h
    have hb2 : IsBideg I.card (K.card + 1) (wedge (gen01 x1) (mon I K)) := by
      have h := isBideg_wedge (isBideg_gen01 x1) (isBideg_mon (I := I) (K := K) rfl rfl)
      simpa [Nat.add_comm] using h
    rw [bidegProj_of_isBideg hb1,
        bidegProj_eq_zero_of_isBideg_ne hb2 (Or.inl (by omega)),
        bidegProj_eq_zero_of_isBideg_ne hb1 (Or.inl (by omega)),
        bidegProj_of_isBideg hb2]
    simp only [smul_zero, add_zero]
    calc (bidegProj (I.card + 1) K.card (extDeriv dGenX3 (mon I K)) +
            c1X3 a b • wedge (gen10 x1) (mon I K)) +
          (bidegProj I.card (K.card + 1) (extDeriv dGenX3 (mon I K)) +
            c2X3 a b • wedge (gen01 x1) (mon I K))
        = (bidegProj (I.card + 1) K.card (extDeriv dGenX3 (mon I K)) +
            bidegProj I.card (K.card + 1) (extDeriv dGenX3 (mon I K))) +
            c1X3 a b • wedge (gen10 x1) (mon I K) +
            c2X3 a b • wedge (gen01 x1) (mon I K) := by abel
      _ = _ := by rw [hsplit_ext]
  conv_lhs => rw [form_eq_sum_mon α, del_sum, delBar_sum]
  conv_rhs => rw [form_eq_sum_mon α]
  have hsum : ∀ (s : Finset (BidegBasis 3)) (f : BidegBasis 3 → BidegForm 3),
      x3ModeDiff a b (s.sum f) = s.sum fun p => x3ModeDiff a b (f p) := by
    intro s f; classical
    induction s using Finset.induction with
    | empty => simp [(x3ModeDiff_isLinear a b).2.2]
    | insert p s hp ih =>
      rw [Finset.sum_insert hp, Finset.sum_insert hp, (x3ModeDiff_isLinear a b).1, ih]
  rw [hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro p _
  rw [del_smul, delBar_smul, ← smul_add, h1, (x3ModeDiff_isLinear a b).2.1]

/-- `delBar''(mon I K)`: the pure `(0,1)` Beltrami shift `φ^0 ↦ φ^1 ∧ φ̄^2`. -/
private noncomputable def delBarPPMon (I K : Finset (Fin 3)) : BidegForm 3 :=
  if x0 ∈ I ∧ x1 ∉ I ∧ x2 ∉ K then
    (((-1 : ℤ) ^ ((I.erase x0).card + K.card) : ℤ) : ℂ) • mon (insert x1 (I.erase x0)) (insert x2 K)
  else 0

private noncomputable def delBarPP (α : BidegForm 3) : BidegForm 3 :=
  α.support.sum fun p => α p • delBarPPMon p.1 p.2

/-- Exact formula for `delBar (x3ModeDiff a b) (mon I K)` on ALL 64 basis monomials! -/
private lemma delBar_x3ModeDiff_mon (a b : ℤ) (I K : Finset (Fin 3)) :
    delBar (x3ModeDiff a b) (mon I K) =
      lambdaX3 a b (wBarX3 I K) • wedge (gen01 x1) (mon I K) + delBarPPMon I K := by
  have htw : delBar (x3ModeDiff a b) (mon I K) =
      delBar (extDeriv dGenX3) (mon I K) + c2X3 a b • wedge (gen01 x1) (mon I K) := by
    rw [delBar_mon, delBar_mon]
    have htw' := x3ModeDiff_eq a b (mon I K)
    rw [htw', bidegProj_add, bidegProj_add, bidegProj_smul, bidegProj_smul]
    have hb1 : IsBideg (I.card + 1) K.card (wedge (gen10 x1) (mon I K)) := by
      have h := isBideg_wedge (isBideg_gen10 x1) (isBideg_mon (I := I) (K := K) rfl rfl)
      simpa [Nat.add_comm] using h
    have hb2 : IsBideg I.card (K.card + 1) (wedge (gen01 x1) (mon I K)) := by
      have h := isBideg_wedge (isBideg_gen01 x1) (isBideg_mon (I := I) (K := K) rfl rfl)
      simpa [Nat.add_comm] using h
    rw [bidegProj_eq_zero_of_isBideg_ne hb1 (Or.inl (by omega)), smul_zero, add_zero,
        bidegProj_of_isBideg hb2]
  rw [htw]
  have hExt : delBar (extDeriv dGenX3) (mon I K) =
      (wBarX3 I K : ℂ) • wedge (gen01 x1) (mon I K) + delBarPPMon I K := by
    rw [delBar_mon, extDeriv_mon, extDerivBasis, bidegProj_add, bidegProj_sum, bidegProj_sum]
    have hIterm : ∀ u ∈ I,
        bidegProj I.card (K.card + 1)
          ((((-1 : ℤ) ^ posIn u I : ℤ) : ℂ) • wedge (dGenX3 u) (mon (I.erase u) K)) =
        (if u = x0 then delBarPPMon I K
         else if u = x2 then wedge (gen01 x1) (mon I K) else 0) := by
      intro u hu
      rw [bidegProj_smul]
      fin_cases u <;> dsimp only at hu
      · change x0 ∈ I at hu
        change (((-1 : ℤ) ^ posIn x0 I : ℤ) : ℂ) •
          bidegProj I.card (K.card + 1) (wedge (dGenX3 x0) (mon (I.erase x0) K)) = delBarPPMon I K
        rw [dGenX3_0, wedge_add_left, bidegProj_add]
        have h20z : bidegProj I.card (K.card + 1) (wedge (mon {x0, x1} ∅) (mon (I.erase x0) K)) = 0 := by
          apply bidegProj_eq_zero_of_isBideg_ne
            (isBideg_wedge (isBideg_mon (I := {x0, x1}) (K := ∅) (p := 2) (q := 0) (by decide) rfl)
              (isBideg_mon (I := I.erase x0) (K := K) rfl rfl))
          right; omega
        have h11 : bidegProj I.card (K.card + 1) (wedge (mon {x1} {x2}) (mon (I.erase x0) K)) =
            wedge (mon {x1} {x2}) (mon (I.erase x0) K) := by
          apply bidegProj_of_isBideg
          have h := isBideg_wedge (isBideg_mon (I := {x1}) (K := {x2}) (Finset.card_singleton _) (Finset.card_singleton _))
            (isBideg_mon (I := I.erase x0) (K := K) rfl rfl)
          have hcard : 1 + (I.erase x0).card = I.card := by
            have h1 := Finset.card_erase_of_mem hu
            have hpos : 1 ≤ I.card := Finset.one_le_card.mpr ⟨x0, hu⟩; omega
          rwa [hcard, Nat.add_comm 1 K.card] at h
        have hp0 : posIn x0 I = 0 := by
          unfold posIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro y _; simp [x0]
        rw [h20z, zero_add, h11, hp0, pow_zero, Int.cast_one, one_smul]
        have hmon12 : mon {x1} {x2} = wedge (gen10 x1) (gen01 x2) := by
          rw [gen10, gen01, wedge_mon, wedgeBasis_eq_smul_mon]
          simp [wedgeSign_empty_left, wedgeSign_empty_right]
        rw [hmon12, wedge_assoc]
        unfold delBarPPMon
        by_cases h2K : x2 ∈ K
        · rw [wedge_gen01_mon_of_mem h2K, wedge_zero_right]
          simp [h2K]
        · rw [wedge_gen01_mon_of_notMem h2K, wedge_smul_right]
          by_cases h1I : x1 ∈ I
          · have h1er : x1 ∈ I.erase x0 := Finset.mem_erase.mpr ⟨by decide, h1I⟩
            rw [wedge_gen10_mon_of_mem h1er, smul_zero]; simp [h1I]
          · have h1er : x1 ∉ I.erase x0 := fun h => h1I (Finset.mem_of_mem_erase h)
            rw [wedge_gen10_mon_of_notMem h1er, smul_smul]
            have hp1 : posIn x1 (I.erase x0) = 0 := by
              unfold posIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro y hy; simp only [Finset.mem_erase] at hy
              fin_cases y <;> simp_all [x0, x1]
            have hp2 : posIn x2 K = K.card := by
              unfold posIn; rw [Finset.filter_eq_self.mpr]; intro y hy
              have hne : y ≠ x2 := fun h => h2K (h ▸ hy)
              fin_cases y <;> simp_all [x2]
            rw [hp1, hp2, pow_zero, Int.cast_one, mul_one]
            simp [hu, h1I, h2K]
      · -- `u = x1`: `dGenX3 x1 = 0`
        change (((-1 : ℤ) ^ posIn x1 I : ℤ) : ℂ) •
          bidegProj I.card (K.card + 1) (wedge (dGenX3 x1) (mon (I.erase x1) K)) =
          if x1 = x0 then delBarPPMon I K else if x1 = x2 then wedge (gen01 x1) (mon I K) else 0
        rw [dGenX3_1, wedge_zero_left, bidegProj_zero, smul_zero]; simp [x0, x1, x2]
      · change x2 ∈ I at hu
        change (((-1 : ℤ) ^ posIn x2 I : ℤ) : ℂ) •
          bidegProj I.card (K.card + 1) (wedge (dGenX3 x2) (mon (I.erase x2) K)) =
          if x2 = x0 then delBarPPMon I K else if x2 = x2 then wedge (gen01 x1) (mon I K) else 0
        simp only [show x2 ≠ x0 by decide, ↓reduceIte]
        have hd2w : dGenX3 x2 = wedge (gen01 x1) (gen10 x2) := rfl
        rw [hd2w]
        have hb : bidegProj I.card (K.card + 1) (wedge (wedge (gen01 x1) (gen10 x2)) (mon (I.erase x2) K)) =
            wedge (wedge (gen01 x1) (gen10 x2)) (mon (I.erase x2) K) := by
          apply bidegProj_of_isBideg
          have h := isBideg_wedge (isBideg_wedge (isBideg_gen01 x1) (isBideg_gen10 x2))
            (isBideg_mon (I := I.erase x2) (K := K) rfl rfl)
          have hcard : 1 + (I.erase x2).card = I.card := by
            have h1 := Finset.card_erase_of_mem hu
            have hpos : 1 ≤ I.card := Finset.one_le_card.mpr ⟨x2, hu⟩; omega
          simpa [hcard, Nat.add_comm 1 K.card] using h
        rw [hb, wedge_assoc, wedge_gen10_mon_of_notMem (Finset.notMem_erase x2 I),
            posIn_erase_self, Finset.insert_erase hu, wedge_smul_right, smul_smul]
        have hsq : (((-1 : ℤ) ^ posIn x2 I : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn x2 I : ℤ) : ℂ) = 1 := by
          norm_cast; exact neg_one_pow_mul_self_int _
        rw [hsq, one_smul]
    have hKterm : ∀ v ∈ K,
        bidegProj I.card (K.card + 1)
          ((((-1 : ℤ) ^ (I.card + posIn v K) : ℤ) : ℂ) • wedge (conjForm (dGenX3 v)) (mon I (K.erase v))) =
        (if v = x0 then -wedge (gen01 x1) (mon I K) else 0) := by
      intro v hv
      rw [bidegProj_smul]
      fin_cases v <;> dsimp only at hv
      · change x0 ∈ K at hv
        change (((-1 : ℤ) ^ (I.card + posIn x0 K) : ℤ) : ℂ) •
          bidegProj I.card (K.card + 1) (wedge (conjForm (dGenX3 x0)) (mon I (K.erase x0))) =
          -wedge (gen01 x1) (mon I K)
        rw [dGenX3_0, conjForm_add, wedge_add_left, bidegProj_add]
        have h11z : bidegProj I.card (K.card + 1)
            (wedge (conjForm (mon {x1} {x2})) (mon I (K.erase x0))) = 0 := by
          apply bidegProj_eq_zero_of_isBideg_ne
            (isBideg_wedge (isBideg_conjForm (isBideg_mon (I := {x1}) (K := {x2})
              (Finset.card_singleton _) (Finset.card_singleton _)))
              (isBideg_mon (I := I) (K := K.erase x0) rfl rfl))
          left; omega
        have h02 : conjForm (mon {x0, x1} ∅) = -wedge (gen01 x1) (gen01 x0) := by
          have hm : mon {x0, x1} ∅ = wedge (gen10 x0) (gen10 x1) := by
            rw [show gen10 x1 = mon {x1} ∅ from rfl, wedge_gen10_mon_of_notMem (by decide)]
            have hp : posIn x0 {x1} = 0 := by decide
            simp [hp]
          rw [hm, conjForm_wedge, conjForm_gen10, conjForm_gen10,
              wedge_graded_comm (isTotDeg_gen01 x0) (isTotDeg_gen01 x1)]; simp
        rw [h11z, add_zero, h02, wedge_neg_left, bidegProj_neg]
        have hb : bidegProj I.card (K.card + 1)
            (wedge (wedge (gen01 x1) (gen01 x0)) (mon I (K.erase x0))) =
            wedge (wedge (gen01 x1) (gen01 x0)) (mon I (K.erase x0)) := by
          apply bidegProj_of_isBideg
          have h := isBideg_wedge (isBideg_wedge (isBideg_gen01 x1) (isBideg_gen01 x0))
            (isBideg_mon (I := I) (K := K.erase x0) rfl rfl)
          have hcard : 2 + (K.erase x0).card = K.card + 1 := by
            have h1 := Finset.card_erase_of_mem hv
            have hpos : 1 ≤ K.card := Finset.one_le_card.mpr ⟨x0, hv⟩; omega
          simpa [hcard] using h
        rw [hb, smul_neg, wedge_assoc,
            wedge_gen01_mon_of_notMem (Finset.notMem_erase x0 K), posIn_erase_self,
            Finset.insert_erase hv, wedge_smul_right, smul_smul]
        have hsq : (((-1 : ℤ) ^ (I.card + posIn x0 K) : ℤ) : ℂ) *
            (((-1 : ℤ) ^ (I.card + posIn x0 K) : ℤ) : ℂ) = 1 := by
          norm_cast; exact neg_one_pow_mul_self_int _
        rw [hsq, one_smul]
      · -- `v = x1`: `dGenX3 x1 = 0`
        change (((-1 : ℤ) ^ (I.card + posIn x1 K) : ℤ) : ℂ) •
          bidegProj I.card (K.card + 1) (wedge (conjForm (dGenX3 x1)) (mon I (K.erase x1))) =
          if x1 = x0 then -wedge (gen01 x1) (mon I K) else 0
        rw [dGenX3_1, conjForm_zero, wedge_zero_left, bidegProj_zero, smul_zero]; simp [x0, x1]
      · -- `v = x2`: `conjForm (dGenX3 x2) = mon {1} {2}`, pure `(1, 1)` so `bidegProj I.card _` is `0`!
        change (((-1 : ℤ) ^ (I.card + posIn x2 K) : ℤ) : ℂ) •
          bidegProj I.card (K.card + 1) (wedge (conjForm (dGenX3 x2)) (mon I (K.erase x2))) =
          if x2 = x0 then -wedge (gen01 x1) (mon I K) else 0
        have h0 : bidegProj I.card (K.card + 1)
            (wedge (conjForm (dGenX3 x2)) (mon I (K.erase x2))) = 0 := by
          rw [dGenX3_2, conjForm_neg, wedge_neg_left, bidegProj_neg, neg_eq_zero]
          apply bidegProj_eq_zero_of_isBideg_ne
            (isBideg_wedge (isBideg_conjForm (isBideg_mon (I := {x2}) (K := {x1})
              (Finset.card_singleton _) (Finset.card_singleton _)))
              (isBideg_mon (I := I) (K := K.erase x2) rfl rfl))
          left; omega
        rw [h0, smul_zero]; simp [x0, x2]
    rw [Finset.sum_congr rfl hIterm, Finset.sum_congr rfl hKterm]
    have hsumI : (I.sum fun u => if u = x0 then delBarPPMon I K
        else if u = x2 then wedge (gen01 x1) (mon I K) else 0) =
        (if x0 ∈ I then delBarPPMon I K else 0) +
        (if x2 ∈ I then wedge (gen01 x1) (mon I K) else 0) := by
      have hsplit : ∀ u ∈ I, (if u = x0 then delBarPPMon I K
          else if u = x2 then wedge (gen01 x1) (mon I K) else 0) =
          (if u = x0 then delBarPPMon I K else 0) +
          (if u = x2 then wedge (gen01 x1) (mon I K) else 0) := fun u _ => by
        by_cases h0 : u = x0
        · subst h0; simp [x0, x2]
        · simp [h0]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    have hsumK : (K.sum fun v => if v = x0 then -wedge (gen01 x1) (mon I K) else 0) =
        if x0 ∈ K then -wedge (gen01 x1) (mon I K) else 0 := by
      rw [Finset.sum_ite_eq']
    have hpp_if : (if x0 ∈ I then delBarPPMon I K else 0) = delBarPPMon I K := by
      unfold delBarPPMon; split_ifs <;> simp_all
    rw [hsumI, hsumK, hpp_if]
    unfold wBarX3; split_ifs <;> simp <;> abel
  rw [hExt, lambdaX3, add_smul]; abel

/-- Surviving monomial predicate for `b ∈ {0, 2, -2}`:
`2 * wBarX3 I K = b` AND NOT in the `delBarPP`-cancelled pair `(1, 0, 0) ↔ (0, 1, 1)`. -/
private def isSurvivingX3 (b : ℤ) (p : BidegBasis 3) : Prop :=
  2 * wBarX3 p.1 p.2 = b ∧
  ¬ (x0 ∈ p.1 ∧ x1 ∉ p.1 ∧ x2 ∉ p.2) ∧
  ¬ (x0 ∉ p.1 ∧ x1 ∈ p.1 ∧ x2 ∈ p.2)

private instance (b : ℤ) (p : BidegBasis 3) : Decidable (isSurvivingX3 b p) := by
  unfold isSurvivingX3; infer_instance

private def survivingSetX3 (b : ℤ) (p q : ℕ) : Finset (BidegBasis 3) :=
  Finset.univ.filter fun m => m.1.card = p ∧ m.2.card = q ∧ isSurvivingX3 b m

/-- Universal contracting homotopy `homotopyX3 a b` and projection `projX3 a b` on `BidegForm 3`:
- If `2 * wBarX3 I K ≠ b ∨ a ≠ 0`, `homotopyX3` strips `gen01 x1` and divides by `lambdaX3 a b w`;
- If `a = 0 ∧ 2 * wBarX3 I K = b`, `homotopyX3` inverts `delBarPP` on `(0, 1, 1) → (1, 0, 0)` and
  `projX3` projects onto `isSurvivingX3 b`! -/
private noncomputable def homotopyX3Mon (a b : ℤ) (I K : Finset (Fin 3)) : BidegForm 3 :=
  if a ≠ 0 ∨ 2 * wBarX3 I K ≠ b then
    if x1 ∈ K then
      (((((-1 : ℤ) ^ (I.card + posIn x1 K) : ℤ) : ℂ) / lambdaX3 a b (wBarX3 I K))) •
        mon I (K.erase x1)
    else 0
  else
    if x0 ∉ I ∧ x1 ∈ I ∧ x2 ∈ K then
      (((-1 : ℤ) ^ ((I.erase x1).card + (K.erase x2).card) : ℤ) : ℂ) •
        mon (insert x0 (I.erase x1)) (K.erase x2)
    else 0

private noncomputable def homotopyX3 (a b : ℤ) (α : BidegForm 3) : BidegForm 3 :=
  α.support.sum fun p => α p • homotopyX3Mon a b p.1 p.2

private noncomputable def projX3Mon (a b : ℤ) (I K : Finset (Fin 3)) : BidegForm 3 :=
  if a = 0 ∧ isSurvivingX3 b (I, K) then mon I K else 0

private noncomputable def projX3 (a b : ℤ) (α : BidegForm 3) : BidegForm 3 :=
  α.support.sum fun p => α p • projX3Mon a b p.1 p.2

private lemma homotopyX3_mon (a b : ℤ) (I K : Finset (Fin 3)) :
    homotopyX3 a b (mon I K) = homotopyX3Mon a b I K := by
  unfold homotopyX3; rw [support_mon, Finset.sum_singleton, mon_apply_self, one_smul]

private lemma projX3_mon (a b : ℤ) (I K : Finset (Fin 3)) :
    projX3 a b (mon I K) = projX3Mon a b I K := by
  unfold projX3; rw [support_mon, Finset.sum_singleton, mon_apply_self, one_smul]

private lemma homotopyX3_add (a b : ℤ) (α β : BidegForm 3) :
    homotopyX3 a b (α + β) = homotopyX3 a b α + homotopyX3 a b β := by
  unfold homotopyX3
  have hsub1 : α.support ⊆ (α.support ∪ β.support) := Finset.subset_union_left
  have hsub2 : β.support ⊆ (α.support ∪ β.support) := Finset.subset_union_right
  have hsub12 : (α + β).support ⊆ (α.support ∪ β.support) := Finsupp.support_add
  rw [Finset.sum_subset hsub12 (fun p _ hp => by rw [Finsupp.notMem_support_iff.mp hp, zero_smul]),
      Finset.sum_subset hsub1 (fun p _ hp => by rw [Finsupp.notMem_support_iff.mp hp, zero_smul]),
      Finset.sum_subset hsub2 (fun p _ hp => by rw [Finsupp.notMem_support_iff.mp hp, zero_smul]),
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro p _; rw [Finsupp.add_apply, add_smul]

private lemma homotopyX3_smul (a b : ℤ) (c : ℂ) (α : BidegForm 3) :
    homotopyX3 a b (c • α) = c • homotopyX3 a b α := by
  unfold homotopyX3
  rw [Finset.smul_sum, Finset.sum_subset Finsupp.support_smul (fun p _ hp => by
    rw [Finsupp.notMem_support_iff.mp hp, zero_smul])]
  apply Finset.sum_congr rfl; intro p _; rw [Finsupp.smul_apply, smul_eq_mul, smul_smul]

private lemma homotopyX3_zero (a b : ℤ) : homotopyX3 a b 0 = 0 := by
  unfold homotopyX3; simp

private lemma projX3_add (a b : ℤ) (α β : BidegForm 3) :
    projX3 a b (α + β) = projX3 a b α + projX3 a b β := by
  unfold projX3
  have hsub1 : α.support ⊆ (α.support ∪ β.support) := Finset.subset_union_left
  have hsub2 : β.support ⊆ (α.support ∪ β.support) := Finset.subset_union_right
  have hsub12 : (α + β).support ⊆ (α.support ∪ β.support) := Finsupp.support_add
  rw [Finset.sum_subset hsub12 (fun p _ hp => by rw [Finsupp.notMem_support_iff.mp hp, zero_smul]),
      Finset.sum_subset hsub1 (fun p _ hp => by rw [Finsupp.notMem_support_iff.mp hp, zero_smul]),
      Finset.sum_subset hsub2 (fun p _ hp => by rw [Finsupp.notMem_support_iff.mp hp, zero_smul]),
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro p _; rw [Finsupp.add_apply, add_smul]

private lemma projX3_smul (a b : ℤ) (c : ℂ) (α : BidegForm 3) :
    projX3 a b (c • α) = c • projX3 a b α := by
  unfold projX3
  rw [Finset.smul_sum, Finset.sum_subset Finsupp.support_smul (fun p _ hp => by
    rw [Finsupp.notMem_support_iff.mp hp, zero_smul])]
  apply Finset.sum_congr rfl; intro p _; rw [Finsupp.smul_apply, smul_eq_mul, smul_smul]

private lemma projX3_zero (a b : ℤ) : projX3 a b 0 = 0 := by
  unfold projX3; simp

private lemma isBideg_homotopyX3 (a b : ℤ) {p q : ℕ} (_hq : 1 ≤ q) {α : BidegForm 3}
    (hα : IsBideg p q α) : IsBideg p (q - 1) (homotopyX3 a b α) := by
  unfold homotopyX3
  apply isBideg_sum; intro m hm
  obtain ⟨hp', hq'⟩ := hα m hm
  apply isBideg_smul; unfold homotopyX3Mon
  split_ifs with hne h1 h012
  · apply isBideg_smul; apply isBideg_mon hp'
    rw [Finset.card_erase_of_mem h1, hq']
  · exact isBideg_zero
  · apply isBideg_smul; apply isBideg_mon
    · rw [Finset.card_insert_of_notMem (fun h => h012.1 (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem h012.2.1, hp']
      have hpos : 1 ≤ m.1.card := Finset.one_le_card.mpr ⟨x1, h012.2.1⟩; omega
    · rw [Finset.card_erase_of_mem h012.2.2, hq']
  · exact isBideg_zero

private lemma isBideg_projX3 (a b : ℤ) {p q : ℕ} {α : BidegForm 3}
    (hα : IsBideg p q α) : IsBideg p q (projX3 a b α) := by
  unfold projX3
  apply isBideg_sum; intro m hm
  obtain ⟨hp', hq'⟩ := hα m hm
  apply isBideg_smul; unfold projX3Mon
  split_ifs
  · exact isBideg_mon hp' hq'
  · exact isBideg_zero

/-- Helper: `wBarX3` is invariant under `insert x1` / `erase x1` in `K` and under `delBarPP`! -/
private lemma wBarX3_erase_x1 (I K : Finset (Fin 3)) : wBarX3 I (K.erase x1) = wBarX3 I K := by
  unfold wBarX3; simp [show x0 ≠ x1 by decide]

private lemma wBarX3_insert_x1 (I K : Finset (Fin 3)) : wBarX3 I (insert x1 K) = wBarX3 I K := by
  unfold wBarX3; simp [show x0 ≠ x1 by decide]

private lemma wBarX3_delBarPP (I K : Finset (Fin 3)) :
    wBarX3 (insert x1 (I.erase x0)) (insert x2 K) = wBarX3 I K := by
  unfold wBarX3; simp [show x2 ≠ x1 by decide, show x2 ≠ x0 by decide, show x0 ≠ x2 by decide]

private lemma wBarX3_invPP (I K : Finset (Fin 3)) :
    wBarX3 (insert x0 (I.erase x1)) (K.erase x2) = wBarX3 I K := by
  unfold wBarX3; simp [show x2 ≠ x0 by decide, show x2 ≠ x1 by decide, show x0 ≠ x2 by decide]

/-- **Master Homotopy Identity:** on ALL of `BidegForm 3` and for ALL `(a, b) ∈ ℤ²`:
`∂̄_{a,b} (H α) + H (∂̄_{a,b} α) = α - P α`, `∂̄_{a,b} (P α) = 0`, `P (∂̄_{a,b} α) = 0`! -/
private lemma x3_homotopy_identities (a b : ℤ) :
    (∀ α : BidegForm 3, delBar (x3ModeDiff a b) (homotopyX3 a b α) +
      homotopyX3 a b (delBar (x3ModeDiff a b) α) = α - projX3 a b α) ∧
    (∀ α : BidegForm 3, delBar (x3ModeDiff a b) (projX3 a b α) = 0) ∧
    (∀ α : BidegForm 3, projX3 a b (delBar (x3ModeDiff a b) α) = 0) := by
  have h1_mon : ∀ (I K : Finset (Fin 3)),
      delBar (x3ModeDiff a b) (homotopyX3 a b (mon I K)) +
        homotopyX3 a b (delBar (x3ModeDiff a b) (mon I K)) =
      mon I K - projX3 a b (mon I K) := by
    intro I K
    rw [homotopyX3_mon, projX3_mon, delBar_x3ModeDiff_mon, homotopyX3_add, homotopyX3_smul]
    by_cases hne : a ≠ 0 ∨ 2 * wBarX3 I K ≠ b
    · have hlam : lambdaX3 a b (wBarX3 I K) ≠ 0 :=
        lambdaX3_ne_zero_of_ne a b (wBarX3 I K) (wBarX3_values I K) hne
      have hpz : projX3Mon a b I K = 0 := by
        unfold projX3Mon isSurvivingX3
        split_ifs with h
        · exact absurd h.1 (hne.resolve_right (fun h2 => h2 h.2.1))
        · rfl
      rw [hpz, sub_zero]
      unfold homotopyX3Mon
      simp only [hne, ↓reduceIte]
      by_cases h1K : x1 ∈ K
      · simp only [h1K, ↓reduceIte, delBar_smul, delBar_x3ModeDiff_mon, wBarX3_erase_x1,
          wedge_gen01_mon_of_mem h1K, homotopyX3_zero, smul_zero, zero_add]
        -- Term 1: `delBar (K(mon I K))`
        have hterm1 : (((((-1 : ℤ) ^ (I.card + posIn x1 K) : ℤ) : ℂ) / lambdaX3 a b (wBarX3 I K))) •
            (lambdaX3 a b (wBarX3 I K) • wedge (gen01 x1) (mon I (K.erase x1))) = mon I K := by
          rw [wedge_gen01_mon_of_notMem (Finset.notMem_erase x1 K), posIn_erase_self,
              Finset.insert_erase h1K, smul_smul, smul_smul]
          have hcalc : (((-1 : ℤ) ^ (I.card + posIn x1 K) : ℤ) : ℂ) / lambdaX3 a b (wBarX3 I K) *
              lambdaX3 a b (wBarX3 I K) * (((-1 : ℤ) ^ (I.card + posIn x1 K) : ℤ) : ℂ) = 1 := by
            rw [div_mul_cancel₀ _ hlam]; norm_cast; exact neg_one_pow_mul_self_int _
          rw [hcalc, one_smul]
        rw [smul_add, hterm1]
        -- Cancel `((s/λ) • delBarPPMon I (K.erase x1)) + homotopyX3 a b (delBarPPMon I K) = 0`!
        suffices hcancel : (((((-1 : ℤ) ^ (I.card + posIn x1 K) : ℤ) : ℂ) / lambdaX3 a b (wBarX3 I K))) •
            delBarPPMon I (K.erase x1) + homotopyX3 a b (delBarPPMon I K) = 0 by
          rw [add_assoc, hcancel, add_zero]
        unfold delBarPPMon
        have h2er : x2 ∈ K.erase x1 ↔ x2 ∈ K := by simp [show x2 ≠ x1 by decide]
        by_cases hcond : x0 ∈ I ∧ x1 ∉ I ∧ x2 ∉ K
        · have hcond' : x0 ∈ I ∧ x1 ∉ I ∧ x2 ∉ K.erase x1 := ⟨hcond.1, hcond.2.1, mt h2er.mp hcond.2.2⟩
          rw [ite_eq_left hcond', ite_eq_left hcond, homotopyX3_smul, homotopyX3_mon]
          unfold homotopyX3Mon
          rw [wBarX3_delBarPP]
          have h1ins : x1 ∈ insert x2 K := Finset.mem_insert_of_mem h1K
          rw [ite_eq_left hne, ite_eq_left h1ins, smul_smul, smul_smul]
          have hKer : (insert x2 K).erase x1 = insert x2 (K.erase x1) := by
            ext y; simp only [Finset.mem_erase, Finset.mem_insert]; constructor
            · rintro ⟨h1, rfl | hy⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨h1, hy⟩
            · rintro (rfl | ⟨h1, hy⟩)
              · exact ⟨by decide, Or.inl rfl⟩
              · exact ⟨h1, Or.inr hy⟩
          rw [hKer, ← add_smul]
          have hIcard : (insert x1 (I.erase x0)).card = I.card := by
            rw [Finset.card_insert_of_notMem (fun h => hcond.2.1 (Finset.mem_of_mem_erase h)),
                Finset.card_erase_of_mem hcond.1]
            have hpos : 1 ≤ I.card := Finset.one_le_card.mpr ⟨x0, hcond.1⟩; omega
          have hKcard : (K.erase x1).card + 1 = K.card := by
            rw [Finset.card_erase_of_mem h1K]
            have hpos : 1 ≤ K.card := Finset.one_le_card.mpr ⟨x1, h1K⟩; omega
          have hpos_ins : posIn x1 (insert x2 K) = posIn x1 K := by
            unfold posIn; congr 1; ext y
            simp only [Finset.mem_filter, Finset.mem_insert]; constructor
            · rintro ⟨rfl | hy, hlt⟩
              · exact absurd hlt (by decide)
              · exact ⟨hy, hlt⟩
            · rintro ⟨hy, hlt⟩; exact ⟨Or.inr hy, hlt⟩
          rw [hIcard, hpos_ins]
          have hpow : (((-1 : ℤ) ^ ((I.erase x0).card + (K.erase x1).card) : ℤ) : ℂ) +
              (((-1 : ℤ) ^ ((I.erase x0).card + K.card) : ℤ) : ℂ) = 0 := by
            rw [← hKcard, ← add_assoc, pow_succ]; push_cast; ring
          have hzero : (((-1 : ℤ) ^ (I.card + posIn x1 K) : ℤ) : ℂ) / lambdaX3 a b (wBarX3 I K) *
              (((-1 : ℤ) ^ ((I.erase x0).card + (K.erase x1).card) : ℤ) : ℂ) +
              (((-1 : ℤ) ^ ((I.erase x0).card + K.card) : ℤ) : ℂ) *
                ((((-1 : ℤ) ^ (I.card + posIn x1 K) : ℤ) : ℂ) / lambdaX3 a b (wBarX3 I K)) = 0 := by
            linear_combination ((((-1 : ℤ) ^ (I.card + posIn x1 K) : ℤ) : ℂ) / lambdaX3 a b (wBarX3 I K)) * hpow
          rw [hzero, zero_smul]
        · have hcond' : ¬ (x0 ∈ I ∧ x1 ∉ I ∧ x2 ∉ K.erase x1) :=
            fun h => hcond ⟨h.1, h.2.1, mt h2er.mpr h.2.2⟩
          simp only [hcond, hcond', ↓reduceIte, smul_zero, homotopyX3_zero, add_zero]
      · -- `x1 ∉ K`: `K(mon I K) = 0`, `K(delBarPPMon I K) = 0`, `K(λ • gen01 x1 ∧ mon I K) = mon I K`!
        simp only [h1K, ↓reduceIte, delBar_zero, zero_add]
        have hpp0 : homotopyX3 a b (delBarPPMon I K) = 0 := by
          unfold delBarPPMon; split_ifs with hcond
          · rw [homotopyX3_smul, homotopyX3_mon]; unfold homotopyX3Mon
            have hne' : a ≠ 0 ∨ 2 * wBarX3 (insert x1 (I.erase x0)) (insert x2 K) ≠ b := by
              rwa [wBarX3_delBarPP]
            have h1n : x1 ∉ insert x2 K := by simp [show x1 ≠ x2 by decide, h1K]
            simp [hne', h1n]
          · exact homotopyX3_zero a b
        rw [hpp0, add_zero, wedge_gen01_mon_of_notMem h1K, homotopyX3_smul, homotopyX3_mon]
        simp only [homotopyX3Mon, wBarX3_insert_x1, hne, Finset.mem_insert_self, posIn_insert_self,
          Finset.erase_insert h1K, ↓reduceIte, smul_smul]
        have hcalc : lambdaX3 a b (wBarX3 I K) * (((-1 : ℤ) ^ (I.card + posIn x1 K) : ℤ) : ℂ) *
              ((((-1 : ℤ) ^ (I.card + posIn x1 K) : ℤ) : ℂ) / lambdaX3 a b (wBarX3 I K)) = 1 := by
          have hsq : (((-1 : ℤ) ^ (I.card + posIn x1 K) : ℤ) : ℂ) *
              (((-1 : ℤ) ^ (I.card + posIn x1 K) : ℤ) : ℂ) = 1 := by
            norm_cast; exact neg_one_pow_mul_self_int _
          rw [mul_assoc, mul_div_assoc', hsq, mul_one_div_cancel hlam]
        rw [← mul_assoc, hcalc, one_smul]
    · -- Critical weight `a = 0 ∧ 2 * wBarX3 I K = b`: `lambdaX3 = 0`!
      push Not at hne
      obtain ⟨ha0, hbEq⟩ := hne
      have hlam0 : lambdaX3 a b (wBarX3 I K) = 0 := by
        unfold lambdaX3 c2X3; subst ha0
        have hbC : (b : ℂ) = 2 * (wBarX3 I K : ℂ) := by exact_mod_cast hbEq.symm
        rw [hbC]; simp; ring
      rw [hlam0, zero_smul, zero_add]
      have hnot_ne : ¬ (a ≠ 0 ∨ 2 * wBarX3 I K ≠ b) := by simp [ha0, hbEq]
      unfold homotopyX3Mon projX3Mon isSurvivingX3 delBarPPMon
      rw [ite_eq_right hnot_ne]
      dsimp only
      by_cases h100 : x0 ∈ I ∧ x1 ∉ I ∧ x2 ∉ K
      · have h011 : ¬ (x0 ∉ I ∧ x1 ∈ I ∧ x2 ∈ K) := fun h => h.1 h100.1
        have hnot_surv : ¬ (a = 0 ∧ 2 * wBarX3 I K = b ∧ ¬(x0 ∈ I ∧ x1 ∉ I ∧ x2 ∉ K) ∧ ¬(x0 ∉ I ∧ x1 ∈ I ∧ x2 ∈ K)) :=
          fun h => h.2.2.1 h100
        rw [ite_eq_right h011, ite_eq_left h100, ite_eq_right hnot_surv,
            delBar_zero, zero_add, sub_zero, homotopyX3_smul, homotopyX3_mon]
        unfold homotopyX3Mon
        rw [wBarX3_delBarPP, ite_eq_right hnot_ne]
        have h011' : x0 ∉ insert x1 (I.erase x0) ∧ x1 ∈ insert x1 (I.erase x0) ∧ x2 ∈ insert x2 K :=
          ⟨by simp [show x0 ≠ x1 by decide], Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
        rw [ite_eq_left h011', smul_smul,
            Finset.erase_insert (show x1 ∉ I.erase x0 from fun h => h100.2.1 (Finset.mem_of_mem_erase h)),
            Finset.erase_insert h100.2.2, Finset.insert_erase h100.1]
        have hsq : (((-1 : ℤ) ^ ((I.erase x0).card + K.card) : ℤ) : ℂ) *
            (((-1 : ℤ) ^ ((I.erase x0).card + K.card) : ℤ) : ℂ) = 1 := by
          norm_cast; exact neg_one_pow_mul_self_int _
        rw [hsq, one_smul]
      · by_cases h011 : x0 ∉ I ∧ x1 ∈ I ∧ x2 ∈ K
        · have hnot_surv : ¬ (a = 0 ∧ 2 * wBarX3 I K = b ∧ ¬(x0 ∈ I ∧ x1 ∉ I ∧ x2 ∉ K) ∧ ¬(x0 ∉ I ∧ x1 ∈ I ∧ x2 ∈ K)) :=
            fun h => h.2.2.2 h011
          rw [ite_eq_left h011, ite_eq_right h100, ite_eq_right hnot_surv,
              homotopyX3_zero, add_zero, sub_zero, delBar_smul, delBar_x3ModeDiff_mon,
              wBarX3_invPP, hlam0, zero_smul, zero_add]
          unfold delBarPPMon
          have h100' : x0 ∈ insert x0 (I.erase x1) ∧ x1 ∉ insert x0 (I.erase x1) ∧ x2 ∉ K.erase x2 :=
            ⟨Finset.mem_insert_self _ _, by simp [show x1 ≠ x0 by decide], Finset.notMem_erase _ _⟩
          rw [ite_eq_left h100', smul_smul,
              Finset.erase_insert (show x0 ∉ I.erase x1 from fun h => h011.1 (Finset.mem_of_mem_erase h)),
              Finset.insert_erase h011.2.1, Finset.insert_erase h011.2.2]
          have hsq : (((-1 : ℤ) ^ ((I.erase x1).card + (K.erase x2).card) : ℤ) : ℂ) *
              (((-1 : ℤ) ^ ((I.erase x1).card + (K.erase x2).card) : ℤ) : ℂ) = 1 := by
            norm_cast; exact neg_one_pow_mul_self_int _
          rw [hsq, one_smul]
        · have hsurv : a = 0 ∧ 2 * wBarX3 I K = b ∧ ¬(x0 ∈ I ∧ x1 ∉ I ∧ x2 ∉ K) ∧ ¬(x0 ∉ I ∧ x1 ∈ I ∧ x2 ∈ K) :=
            ⟨ha0, hbEq, h100, h011⟩
          rw [ite_eq_right h011, ite_eq_right h100, ite_eq_left hsurv,
              delBar_zero, homotopyX3_zero, add_zero, sub_self]
  have h2_mon : ∀ (I K : Finset (Fin 3)), delBar (x3ModeDiff a b) (projX3 a b (mon I K)) = 0 := by
    intro I K; rw [projX3_mon]; unfold projX3Mon isSurvivingX3
    split_ifs with h
    · obtain ⟨ha0, hbEq, h100, _⟩ := h
      rw [delBar_x3ModeDiff_mon]
      have hlam0 : lambdaX3 a b (wBarX3 I K) = 0 := by
        unfold lambdaX3 c2X3; subst ha0
        have hbC : (b : ℂ) = 2 * (wBarX3 I K : ℂ) := by exact_mod_cast hbEq.symm
        rw [hbC]; simp; ring
      rw [hlam0, zero_smul, zero_add]; unfold delBarPPMon; simp [h100]
    · exact delBar_zero _
  have h3_mon : ∀ (I K : Finset (Fin 3)), projX3 a b (delBar (x3ModeDiff a b) (mon I K)) = 0 := by
    intro I K
    rw [delBar_x3ModeDiff_mon, projX3_add, projX3_smul]
    have h1 : lambdaX3 a b (wBarX3 I K) • projX3 a b (wedge (gen01 x1) (mon I K)) = 0 := by
      by_cases h1K : x1 ∈ K
      · rw [wedge_gen01_mon_of_mem h1K, projX3_zero, smul_zero]
      · rw [wedge_gen01_mon_of_notMem h1K, projX3_smul, projX3_mon]; unfold projX3Mon isSurvivingX3
        split_ifs with h
        · obtain ⟨ha0, hbEq, _, _⟩ := h
          rw [wBarX3_insert_x1] at hbEq
          have hlam0 : lambdaX3 a b (wBarX3 I K) = 0 := by
            unfold lambdaX3 c2X3; subst ha0
            have hbC : (b : ℂ) = 2 * (wBarX3 I K : ℂ) := by exact_mod_cast hbEq.symm
            rw [hbC]; simp; ring
          rw [hlam0, zero_smul]
        · simp
    have h2 : projX3 a b (delBarPPMon I K) = 0 := by
      unfold delBarPPMon; split_ifs with hcond
      · rw [projX3_smul, projX3_mon]; unfold projX3Mon isSurvivingX3
        have h011 : x0 ∉ insert x1 (I.erase x0) ∧ x1 ∈ insert x1 (I.erase x0) ∧ x2 ∈ insert x2 K :=
          ⟨by simp [show x0 ≠ x1 by decide], Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
        simp [h011]
      · exact projX3_zero a b
    rw [h1, h2, add_zero]
  have hH_sum : ∀ (s : Finset (BidegBasis 3)) (f : BidegBasis 3 → BidegForm 3),
      homotopyX3 a b (s.sum f) = s.sum fun p => homotopyX3 a b (f p) := by
    intro s f; classical
    induction s using Finset.induction with
    | empty => simp [homotopyX3_zero]
    | insert p s hp ih => rw [Finset.sum_insert hp, Finset.sum_insert hp, homotopyX3_add, ih]
  have hP_sum : ∀ (s : Finset (BidegBasis 3)) (f : BidegBasis 3 → BidegForm 3),
      projX3 a b (s.sum f) = s.sum fun p => projX3 a b (f p) := by
    intro s f; classical
    induction s using Finset.induction with
    | empty => simp [projX3_zero]
    | insert p s hp ih => rw [Finset.sum_insert hp, Finset.sum_insert hp, projX3_add, ih]
  refine ⟨fun α => ?_, fun α => ?_, fun α => ?_⟩
  · conv_lhs => rw [form_eq_sum_mon α, hH_sum, delBar_sum, delBar_sum, hH_sum]
    conv_rhs => rw [form_eq_sum_mon α, hP_sum, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p _
    rw [homotopyX3_smul, delBar_smul, delBar_smul, homotopyX3_smul, projX3_smul,
        ← smul_add, h1_mon, smul_sub]
  · rw [form_eq_sum_mon α, hP_sum, delBar_sum]
    exact Finset.sum_eq_zero fun p _ => by rw [projX3_smul, delBar_smul, h2_mon, smul_zero]
  · rw [form_eq_sum_mon α, delBar_sum, hP_sum]
    exact Finset.sum_eq_zero fun p _ => by rw [delBar_smul, projX3_smul, h3_mon, smul_zero]

/-! ### Part 4: `HasDimE1` from the Universal Contracting Homotopy -/

private def imSubX3 (a b : ℤ) (p q : ℕ) : Submodule ℂ (BidegForm 3) where
  carrier := {y | y = 0 ∨ (1 ≤ q ∧ ∃ x : BidegForm 3, IsBideg p (q - 1) x ∧ delBar (x3ModeDiff a b) x = y)}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro y₁ y₂ (rfl | ⟨hq, x₁, hx₁, rfl⟩) (rfl | ⟨hq2, x₂, hx₂, rfl⟩)
    · exact Or.inl (add_zero 0)
    · exact Or.inr ⟨hq2, x₂, hx₂, (zero_add _).symm⟩
    · exact Or.inr ⟨hq, x₁, hx₁, (add_zero _).symm⟩
    · exact Or.inr ⟨hq, x₁ + x₂, isBideg_add hx₁ hx₂, delBar_add _ _ _⟩
  smul_mem' := by
    rintro c y (rfl | ⟨hq, x, hx, rfl⟩)
    · exact Or.inl (smul_zero c)
    · exact Or.inr ⟨hq, c • x, isBideg_smul c hx, delBar_smul _ c x⟩

private lemma hasDimE1_from_homotopy (a b : ℤ) (p q : ℕ) :
    HasDimE1 (x3ModeDiff a b) p q (if a = 0 then (survivingSetX3 b p q).card else 0) := by
  have : FiniteDimensional ℂ (BidegForm 3) :=
    Module.Finite.of_basis (Finsupp.basisSingleOne (R := ℂ) (ι := BidegBasis 3))
  obtain ⟨hHP, hdelBarP, hPdelBar⟩ := x3_homotopy_identities a b
  let imSub := imSubX3 a b p q
  have : FiniteDimensional ℂ imSub := FiniteDimensional.finiteDimensional_submodule imSub
  let B := Module.Basis.ofVectorSpace ℂ imSub
  have : Finite (Module.Basis.ofVectorSpaceIndex ℂ imSub) := Module.Finite.finite_basis B
  let : Fintype (Module.Basis.ofVectorSpaceIndex ℂ imSub) := Fintype.ofFinite _
  let iPrev := Fintype.card (Module.Basis.ofVectorSpaceIndex ℂ imSub)
  let ib_sub := B.reindex (Fintype.equivFin (Module.Basis.ofVectorSpaceIndex ℂ imSub))
  let ib : Fin iPrev → BidegForm 3 := fun j => (ib_sub j).1
  have hib_li : LinearIndependent ℂ ib := by
    have h1 := ib_sub.linearIndependent
    exact h1.map' imSub.subtype (Submodule.ker_subtype imSub)
  have hib_span : ∀ y : BidegForm 3,
      (y = 0 ∨ (1 ≤ q ∧ ∃ x : BidegForm 3, IsBideg p (q - 1) x ∧ delBar (x3ModeDiff a b) x = y)) ↔
      y ∈ Submodule.span ℂ (Set.range ib) := by
    intro y
    have hmem : y ∈ imSub ↔ y ∈ Submodule.span ℂ (Set.range ib) := by
      have hspan_sub : Submodule.span ℂ (Set.range ib) = imSub := by
        have h1 : Set.range ib = imSub.subtype '' Set.range ib_sub :=
          Set.range_comp imSub.subtype ib_sub
        rw [h1, ← Submodule.map_span, ib_sub.span_eq, Submodule.map_top, Submodule.range_subtype]
      rw [hspan_sub]
    exact hmem
  -- Surviving basis vectors `sb : Fin e1Dim → BidegForm 3`
  let S : Finset (BidegBasis 3) := if a = 0 then survivingSetX3 b p q else ∅
  have hScard : S.card = (if a = 0 then (survivingSetX3 b p q).card else 0) := by
    dsimp only [S]; split_ifs <;> simp
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let sb : Fin S.card → BidegForm 3 := fun j => mon (eS j).1.1 (eS j).1.2
  -- Combined basis `kb : Fin (iPrev + S.card) → BidegForm 3`!
  let kb : Fin (iPrev + S.card) → BidegForm 3 := Fin.append ib sb
  have hP_proj_span : ∀ x : BidegForm 3, IsBideg p q x →
      projX3 a b x ∈ Submodule.span ℂ (Set.range sb) := by
    intro x hx
    unfold projX3
    apply Submodule.sum_mem; intro m hm
    apply Submodule.smul_mem
    unfold projX3Mon
    split_ifs with hcond
    · obtain ⟨hp', hq'⟩ := hx m hm
      have hmS : m ∈ S := by
        simp only [S, hcond.1, ↓reduceIte, survivingSetX3, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨hp', hq', hcond.2⟩
      apply Submodule.subset_span
      refine ⟨eS.symm ⟨m, hmS⟩, ?_⟩
      simp [sb]
    · exact Submodule.zero_mem _
  have hsb_fixed : ∀ j : Fin S.card, projX3 a b (sb j) = sb j := by
    intro j
    have hmS := (eS j).2
    have hcond : a = 0 ∧ isSurvivingX3 b (eS j).1 := by
      dsimp only [S] at hmS
      split_ifs at hmS with ha0
      · simp only [survivingSetX3, Finset.mem_filter, Finset.mem_univ, true_and] at hmS
        exact ⟨ha0, hmS.2.2⟩
      · simp at hmS
    simp only [sb, projX3_mon, projX3Mon, hcond, and_self, ↓reduceIte]
  have hkb_li : LinearIndependent ℂ kb := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : (Finset.univ.sum fun j : Fin iPrev => c (Fin.castAdd S.card j) • ib j) +
        (Finset.univ.sum fun j : Fin S.card => c (Fin.natAdd iPrev j) • sb j) = 0 := by
      have h1 := Fin.sum_univ_add (fun i : Fin (iPrev + S.card) => c i • kb i)
      simpa [kb, Fin.append_left, Fin.append_right] using h1.symm.trans hc
    have hP_ib : ∀ j : Fin iPrev, projX3 a b (ib j) = 0 := by
      intro j
      rcases (ib_sub j).2 with h0 | ⟨_, x, _, hx⟩
      · rw [show ib j = 0 from h0, projX3_zero]
      · rw [show ib j = (ib_sub j).1 from rfl, ← hx, hPdelBar]
    have hP_sum : ∀ {m : ℕ} (s : Finset (Fin m)) (f : Fin m → BidegForm 3),
        projX3 a b (s.sum f) = s.sum fun j => projX3 a b (f j) := by
      intro m s f
      induction s using Finset.induction with
      | empty => exact projX3_zero a b
      | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, projX3_add, ih]
    -- Apply `projX3 a b` to `hsplit`: kills `ib`, fixes `sb`!
    have hP0 := congrArg (projX3 a b) hsplit
    rw [projX3_zero, projX3_add, hP_sum, hP_sum] at hP0
    simp_rw [projX3_smul, hP_ib, hsb_fixed, smul_zero, Finset.sum_const_zero, zero_add] at hP0
    have hsb_zero : ∀ j : Fin S.card, c (Fin.natAdd iPrev j) = 0 := by
      intro j
      have hpt := congrArg (fun f : BidegForm 3 => f (eS j).1) hP0
      rw [Finsupp.zero_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single j] at hpt
      · simpa [sb, mon_apply] using hpt
      · intro j' _ hne
        rw [Finsupp.smul_apply, mon_apply]
        have hne' : (eS j').1 ≠ (eS j).1 := fun h => hne (eS.injective (Subtype.ext h))
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ j) h
    have hib_eq0 : (Finset.univ.sum fun j : Fin iPrev => c (Fin.castAdd S.card j) • ib j) = 0 := by
      have h2 : (Finset.univ.sum fun j : Fin S.card => c (Fin.natAdd iPrev j) • sb j) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hsb_zero j, zero_smul]
      rw [h2, add_zero] at hsplit; exact hsplit
    have hib_zero : ∀ j : Fin iPrev, c (Fin.castAdd S.card j) = 0 :=
      Fintype.linearIndependent_iff.mp hib_li _ hib_eq0
    intro k
    refine Fin.addCases (fun j => hib_zero j) (fun j => hsb_zero j) k
  have hkb_span : ∀ x : BidegForm 3, (IsBideg p q x ∧ delBar (x3ModeDiff a b) x = 0) ↔
      x ∈ Submodule.span ℂ (Set.range kb) := by
    have hrange : Set.range kb = Set.range ib ∪ Set.range sb := by
      ext y; simp only [Set.mem_range, Set.mem_union]; constructor
      · rintro ⟨k, rfl⟩
        exact Fin.addCases (fun j => Or.inl ⟨j, by simp [kb]⟩) (fun j => Or.inr ⟨j, by simp [kb]⟩) k
      · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
        · exact ⟨Fin.castAdd S.card j, by simp [kb]⟩
        · exact ⟨Fin.natAdd iPrev j, by simp [kb]⟩
    intro x; rw [hrange, Submodule.span_union]; constructor
    · rintro ⟨hxB, hxClosed⟩
      have hdecomp : x = delBar (x3ModeDiff a b) (homotopyX3 a b x) + projX3 a b x := by
        have h := hHP x; rw [hxClosed, homotopyX3_zero, add_zero] at h
        exact eq_add_of_sub_eq h.symm
      rw [hdecomp]
      apply Submodule.add_mem_sup
      · rw [← hib_span]
        by_cases hq0 : q = 0
        · left; subst hq0
          have hHz : homotopyX3 a b x = 0 := by
            unfold homotopyX3; apply Finset.sum_eq_zero; intro m hm
            have hK0 : m.2 = ∅ := Finset.card_eq_zero.mp (hxB m hm).2
            rw [hK0]; unfold homotopyX3Mon; simp
          rw [hHz, delBar_zero]
        · right; exact ⟨by omega, homotopyX3 a b x, isBideg_homotopyX3 a b (by omega) hxB, rfl⟩
      · exact hP_proj_span x hxB
    · intro hxMem
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hxMem
      have hu_prop : IsBideg p q u ∧ delBar (x3ModeDiff a b) u = 0 := by
        rcases (hib_span u).mpr hu with rfl | ⟨hq1, z, hz, rfl⟩
        · exact ⟨isBideg_zero, delBar_zero _⟩
        · have hb : IsBideg p q (delBar (x3ModeDiff a b) z) := by
            have := isBideg_delBar (x3ModeDiff a b) hz
            rwa [show q - 1 + 1 = q by omega] at this
          refine ⟨hb, ?_⟩
          -- `delBar (delBar z) = 0`: apply `hHP` to `delBar z`? Wait: `delBar² = 0` directly from `x3ModeDiff_sq_zero` or `delBar_x3ModeDiff_mon`!
          have hdb_sq : ∀ w : BidegForm 3, delBar (x3ModeDiff a b) (delBar (x3ModeDiff a b) w) = 0 := by
            have hmon : ∀ I K : Finset (Fin 3),
                delBar (x3ModeDiff a b) (delBar (x3ModeDiff a b) (mon I K)) = 0 := by
              intro I K
              rw [delBar_x3ModeDiff_mon, delBar_add, delBar_smul]
              have h1 : delBar (x3ModeDiff a b) (wedge (gen01 x1) (mon I K)) =
                  -wedge (gen01 x1) (delBarPPMon I K) := by
                by_cases h1K : x1 ∈ K
                · rw [wedge_gen01_mon_of_mem h1K, delBar_zero]
                  unfold delBarPPMon; split_ifs
                  · rw [wedge_smul_right, wedge_gen01_mon_of_mem (Finset.mem_insert_of_mem h1K),
                        smul_zero, neg_zero]
                  · rw [wedge_zero_right, neg_zero]
                · rw [wedge_gen01_mon_of_notMem h1K, delBar_smul, delBar_x3ModeDiff_mon,
                      wBarX3_insert_x1, wedge_gen01_mon_of_mem (Finset.mem_insert_self x1 K),
                      smul_zero, zero_add]
                  unfold delBarPPMon
                  have h2ins : x2 ∈ insert x1 K ↔ x2 ∈ K := by simp [show x2 ≠ x1 by decide]
                  by_cases hcond : x0 ∈ I ∧ x1 ∉ I ∧ x2 ∉ K
                  · have hcond' : x0 ∈ I ∧ x1 ∉ I ∧ x2 ∉ insert x1 K :=
                      ⟨hcond.1, hcond.2.1, mt h2ins.mp hcond.2.2⟩
                    rw [ite_eq_left hcond', ite_eq_left hcond, wedge_smul_right,
                        wedge_gen01_mon_of_notMem (show x1 ∉ insert x2 K by simp [show x1 ≠ x2 by decide, h1K]),
                        smul_smul, smul_smul, Finset.card_insert_of_notMem h1K, Finset.insert_comm x1 x2 K]
                    have hIcard : (insert x1 (I.erase x0)).card = I.card := by
                      rw [Finset.card_insert_of_notMem (fun h => hcond.2.1 (Finset.mem_of_mem_erase h)),
                          Finset.card_erase_of_mem hcond.1]
                      have hpos : 1 ≤ I.card := Finset.one_le_card.mpr ⟨x0, hcond.1⟩; omega
                    have hpos_ins : posIn x1 (insert x2 K) = posIn x1 K := by
                      unfold posIn; congr 1; ext y
                      simp only [Finset.mem_filter, Finset.mem_insert]; constructor
                      · rintro ⟨rfl | hy, hlt⟩; · exact absurd hlt (by decide)
                        · exact ⟨hy, hlt⟩
                      · rintro ⟨hy, hlt⟩; exact ⟨Or.inr hy, hlt⟩
                    rw [hIcard, hpos_ins, ← neg_smul]
                    congr 1
                    have hpow1 : (((-1 : ℤ) ^ ((I.erase x0).card + (K.card + 1)) : ℤ) : ℂ) =
                        -(((((-1 : ℤ) ^ ((I.erase x0).card + K.card) : ℤ) : ℂ))) := by
                      rw [← add_assoc, pow_succ]; push_cast; ring
                    rw [hpow1]; ring
                  · have hcond' : ¬ (x0 ∈ I ∧ x1 ∉ I ∧ x2 ∉ insert x1 K) :=
                      fun h => hcond ⟨h.1, h.2.1, mt h2ins.mpr h.2.2⟩
                    rw [ite_eq_right hcond', ite_eq_right hcond, smul_zero, wedge_zero_right, neg_zero]
              have h2 : delBar (x3ModeDiff a b) (delBarPPMon I K) =
                  lambdaX3 a b (wBarX3 I K) • wedge (gen01 x1) (delBarPPMon I K) := by
                unfold delBarPPMon; split_ifs with hcond
                · rw [delBar_smul, delBar_x3ModeDiff_mon, wBarX3_delBarPP, wedge_smul_right,
                      smul_comm]
                  have hpp0 : delBarPPMon (insert x1 (I.erase x0)) (insert x2 K) = 0 := by
                    unfold delBarPPMon; simp [show x0 ∉ insert x1 (I.erase x0) by simp [show x0 ≠ x1 by decide]]
                  rw [hpp0, add_zero]
                · rw [delBar_zero, wedge_zero_right, smul_zero]
              rw [h1, h2, smul_neg, neg_add_cancel]
            intro w; rw [form_eq_sum_mon w, delBar_sum, delBar_sum]
            exact Finset.sum_eq_zero fun m _ => by rw [delBar_smul, delBar_smul, hmon, smul_zero]
          exact hdb_sq z
      have hv_prop : IsBideg p q v ∧ delBar (x3ModeDiff a b) v = 0 := by
        refine Submodule.span_induction ?_ ⟨isBideg_zero, delBar_zero _⟩ ?_ ?_ hv
        · rintro _ ⟨j, rfl⟩
          have hmS := (eS j).2
          have hcond : a = 0 ∧ (eS j).1.1.card = p ∧ (eS j).1.2.card = q := by
            dsimp only [S] at hmS; split_ifs at hmS with ha0
            · simp only [survivingSetX3, Finset.mem_filter, Finset.mem_univ, true_and] at hmS
              exact ⟨ha0, hmS.1, hmS.2.1⟩
            · simp at hmS
          refine ⟨isBideg_mon hcond.2.1 hcond.2.2, ?_⟩
          rw [← hsb_fixed j, hdelBarP]
        · rintro x₁ x₂ _ _ ⟨h1, h2⟩ ⟨h3, h4⟩
          exact ⟨isBideg_add h1 h3, by rw [delBar_add, h2, h4, add_zero]⟩
        · rintro c x₁ _ ⟨h1, h2⟩
          exact ⟨isBideg_smul c h1, by rw [delBar_smul, h2, smul_zero]⟩
      exact ⟨isBideg_add hu_prop.1 hv_prop.1, by rw [delBar_add, hu_prop.2, hv_prop.2, add_zero]⟩
  exact ⟨iPrev + S.card, iPrev, ⟨kb, hkb_li, hkb_span⟩, ⟨ib, hib_li, hib_span⟩, by rw [hScard]⟩

private lemma survivingSetX3_sum_table (p q : Fin 4) :
    (survivingSetX3 0 p.val q.val).card +
    (survivingSetX3 2 p.val q.val).card +
    (survivingSetX3 (-2) p.val q.val).card = dimE1TableX3 p q := by
  fin_cases p <;> fin_cases q <;> decide

/-! ### Part 5: `d_2 = 0` on `V_{0,2}` and `V_{0,-2}`, and `rk(d_2) = 1` on `V_{0,0}` -/

private lemma x3ModeDiff_sq_zero (a b : ℤ) (α : BidegForm 3) :
    x3ModeDiff a b (x3ModeDiff a b α) = 0 := by
  have hw10_self : wedge (gen10 x1) (gen10 x1) = 0 :=
    wedge_gen10_mon_of_mem (Finset.mem_singleton_self x1)
  have hw01_self : wedge (gen01 x1) (gen01 x1) = 0 :=
    wedge_gen01_mon_of_mem (Finset.mem_singleton_self x1)
  have htw : ∀ β : BidegForm 3,
      x3ModeDiff a b β = extDeriv dGenX3 β +
        wedge (c1X3 a b • gen10 x1 + c2X3 a b • gen01 x1) β := fun β => by
    rw [x3ModeDiff_eq, wedge_add_left, wedge_smul_left, wedge_smul_left, add_assoc]
  have hchi_deg : IsTotDeg 1 (c1X3 a b • gen10 x1 + c2X3 a b • gen01 x1) :=
    isTotDeg_add (isTotDeg_smul _ (isTotDeg_gen10 x1)) (isTotDeg_smul _ (isTotDeg_gen01 x1))
  have hdchi : extDeriv dGenX3 (c1X3 a b • gen10 x1 + c2X3 a b • gen01 x1) = 0 := by
    rw [extDeriv_add, extDeriv_smul, extDeriv_smul, extDeriv_gen10, extDeriv_gen01,
        dGenX3_1, conjForm_zero, smul_zero, smul_zero, add_zero]
  have hchi2 : wedge (c1X3 a b • gen10 x1 + c2X3 a b • gen01 x1)
      (c1X3 a b • gen10 x1 + c2X3 a b • gen01 x1) = 0 := by
    simp only [wedge_add_left, wedge_add_right, wedge_smul_left, wedge_smul_right,
      hw10_self, hw01_self, smul_zero, zero_add, add_zero]
    rw [wedge_graded_comm (isTotDeg_gen01 x1) (isTotDeg_gen10 x1)]
    simp only [Nat.reduceMul, pow_one, Int.cast_neg, Int.cast_one, neg_one_smul, smul_neg, smul_smul]
    rw [mul_comm (c2X3 a b) (c1X3 a b), neg_add_cancel]
  rw [htw, htw, extDeriv_add, extDeriv_sq_zero dGenX3_isIntegrable, zero_add,
      extDeriv_wedge (isTotDeg_two_of_isIntegrable dGenX3_isIntegrable) hchi_deg,
      hdchi, wedge_zero_left, zero_add, wedge_add_right, ← wedge_assoc, hchi2,
      wedge_zero_left, add_zero]
  simp

private lemma del_delBar_anti_x3 (a b : ℤ) (α : BidegForm 3) :
    del (x3ModeDiff a b) (del (x3ModeDiff a b) α) = 0 ∧
    del (x3ModeDiff a b) (delBar (x3ModeDiff a b) α) +
      delBar (x3ModeDiff a b) (del (x3ModeDiff a b) α) = 0 ∧
    delBar (x3ModeDiff a b) (delBar (x3ModeDiff a b) α) = 0 := by
  have hmon : ∀ (I K : Finset (Fin 3)),
      del (x3ModeDiff a b) (del (x3ModeDiff a b) (mon I K)) = 0 ∧
      del (x3ModeDiff a b) (delBar (x3ModeDiff a b) (mon I K)) +
        delBar (x3ModeDiff a b) (del (x3ModeDiff a b) (mon I K)) = 0 ∧
      delBar (x3ModeDiff a b) (delBar (x3ModeDiff a b) (mon I K)) = 0 := by
    intro I K
    let d := x3ModeDiff a b
    have hsq : del d (del d (mon I K)) + (delBar d (del d (mon I K)) + del d (delBar d (mon I K))) +
        delBar d (delBar d (mon I K)) = 0 := by
      have h := x3ModeDiff_sq_zero a b (mon I K)
      rw [← x3ModeDiff_split a b (mon I K), (x3ModeDiff_isLinear a b).1,
          ← x3ModeDiff_split a b (del d (mon I K)), ← x3ModeDiff_split a b (delBar d (mon I K))] at h
      calc _ = (del d (del d (mon I K)) + delBar d (del d (mon I K))) +
            (del d (delBar d (mon I K)) + delBar d (delBar d (mon I K))) := by abel
        _ = 0 := h
    have hb1 : IsBideg (I.card + 2) K.card (del d (del d (mon I K))) := by
      have := isBideg_del d (isBideg_del d (isBideg_mon (I := I) (K := K) rfl rfl))
      rwa [Nat.add_assoc] at this
    have hb2a : IsBideg (I.card + 1) (K.card + 1) (delBar d (del d (mon I K))) :=
      isBideg_delBar d (isBideg_del d (isBideg_mon (I := I) (K := K) rfl rfl))
    have hb2b : IsBideg (I.card + 1) (K.card + 1) (del d (delBar d (mon I K))) :=
      isBideg_del d (isBideg_delBar d (isBideg_mon (I := I) (K := K) rfl rfl))
    have hb3 : IsBideg I.card (K.card + 2) (delBar d (delBar d (mon I K))) := by
      have := isBideg_delBar d (isBideg_delBar d (isBideg_mon (I := I) (K := K) rfl rfl))
      rwa [Nat.add_assoc] at this
    refine ⟨?_, ?_, ?_⟩
    · have hp := congrArg (bidegProj (I.card + 2) K.card) hsq
      simp only [bidegProj_add, bidegProj_zero] at hp
      rw [bidegProj_of_isBideg hb1,
          bidegProj_eq_zero_of_isBideg_ne hb2a (Or.inl (by omega)),
          bidegProj_eq_zero_of_isBideg_ne hb2b (Or.inl (by omega)),
          bidegProj_eq_zero_of_isBideg_ne hb3 (Or.inl (by omega))] at hp
      simpa using hp
    · have hp := congrArg (bidegProj (I.card + 1) (K.card + 1)) hsq
      simp only [bidegProj_add, bidegProj_zero] at hp
      rw [bidegProj_eq_zero_of_isBideg_ne hb1 (Or.inl (by omega)),
          bidegProj_of_isBideg hb2a, bidegProj_of_isBideg hb2b,
          bidegProj_eq_zero_of_isBideg_ne hb3 (Or.inl (by omega))] at hp
      simpa [add_comm] using hp
    · have hp := congrArg (bidegProj I.card (K.card + 2)) hsq
      simp only [bidegProj_add, bidegProj_zero] at hp
      rw [bidegProj_eq_zero_of_isBideg_ne hb1 (Or.inl (by omega)),
          bidegProj_eq_zero_of_isBideg_ne hb2a (Or.inl (by omega)),
          bidegProj_eq_zero_of_isBideg_ne hb2b (Or.inl (by omega)),
          bidegProj_of_isBideg hb3] at hp
      simpa using hp
  refine ⟨?_, ?_, ?_⟩
  · rw [form_eq_sum_mon α, del_sum, del_sum]
    exact Finset.sum_eq_zero fun p _ => by rw [del_smul, del_smul, (hmon p.1 p.2).1, smul_zero]
  · rw [form_eq_sum_mon α, delBar_sum, del_sum, del_sum, delBar_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun p _ => by
      rw [delBar_smul, del_smul, del_smul, delBar_smul, ← smul_add, (hmon p.1 p.2).2.1, smul_zero]
  · rw [form_eq_sum_mon α, delBar_sum, delBar_sum]
    exact Finset.sum_eq_zero fun p _ => by rw [delBar_smul, delBar_smul, (hmon p.1 p.2).2.2, smul_zero]

/-- Exact formula for `del (x3ModeDiff 0 b) (mon I K)`! -/
private noncomputable def delPPMon (I K : Finset (Fin 3)) : BidegForm 3 :=
  if x0 ∈ K ∧ x1 ∉ K ∧ x2 ∉ I then
    (((-1 : ℤ) ^ (posIn x2 I + posIn x1 (K.erase x0) + 1) : ℤ) : ℂ) •
      mon (insert x2 I) (insert x1 (K.erase x0))
  else 0

private def wHolX3 (I K : Finset (Fin 3)) : ℤ :=
  (if x2 ∈ K then 1 else 0) - (if x0 ∈ I then 1 else 0)

private lemma del_x3ModeDiff_zero_mon (b : ℤ) (I K : Finset (Fin 3)) :
    del (x3ModeDiff 0 b) (mon I K) =
      ((wHolX3 I K : ℂ) + (b : ℂ) / 2) • wedge (gen10 x1) (mon I K) + delPPMon I K := by
  have hc1 : c1X3 0 b = (b : ℂ) / 2 := by unfold c1X3; simp
  have htw : del (x3ModeDiff 0 b) (mon I K) =
      del (extDeriv dGenX3) (mon I K) + ((b : ℂ) / 2) • wedge (gen10 x1) (mon I K) := by
    rw [del_mon, del_mon]
    have htw' : x3ModeDiff 0 b (mon I K) =
        extDeriv dGenX3 (mon I K) + ((b : ℂ) / 2) • wedge (gen10 x1) (mon I K) +
        c2X3 0 b • wedge (gen01 x1) (mon I K) := by rw [x3ModeDiff_eq, hc1]
    rw [htw', bidegProj_add, bidegProj_add, bidegProj_smul, bidegProj_smul]
    have hb1 : IsBideg (I.card + 1) K.card (wedge (gen10 x1) (mon I K)) := by
      have h := isBideg_wedge (isBideg_gen10 x1) (isBideg_mon (I := I) (K := K) rfl rfl)
      simpa [Nat.add_comm] using h
    have hb2 : IsBideg I.card (K.card + 1) (wedge (gen01 x1) (mon I K)) := by
      have h := isBideg_wedge (isBideg_gen01 x1) (isBideg_mon (I := I) (K := K) rfl rfl)
      simpa [Nat.add_comm] using h
    rw [bidegProj_of_isBideg hb1,
        bidegProj_eq_zero_of_isBideg_ne hb2 (Or.inl (by omega)), smul_zero, add_zero]
  rw [htw]
  have hExt : del (extDeriv dGenX3) (mon I K) =
      (wHolX3 I K : ℂ) • wedge (gen10 x1) (mon I K) + delPPMon I K := by
    rw [del_mon, extDeriv_mon, extDerivBasis, bidegProj_add, bidegProj_sum, bidegProj_sum]
    have hIterm : ∀ u ∈ I,
        bidegProj (I.card + 1) K.card
          ((((-1 : ℤ) ^ posIn u I : ℤ) : ℂ) • wedge (dGenX3 u) (mon (I.erase u) K)) =
        (if u = x0 then -wedge (gen10 x1) (mon I K) else 0) := by
      intro u hu; rw [bidegProj_smul]; fin_cases u <;> dsimp only at hu
      · change x0 ∈ I at hu
        change (((-1 : ℤ) ^ posIn x0 I : ℤ) : ℂ) •
          bidegProj (I.card + 1) K.card (wedge (dGenX3 x0) (mon (I.erase x0) K)) =
          -wedge (gen10 x1) (mon I K)
        rw [dGenX3_0, wedge_add_left, bidegProj_add]
        have h11z : bidegProj (I.card + 1) K.card (wedge (mon {x1} {x2}) (mon (I.erase x0) K)) = 0 := by
          apply bidegProj_eq_zero_of_isBideg_ne
            (isBideg_wedge (isBideg_mon (I := {x1}) (K := {x2})
              (Finset.card_singleton _) (Finset.card_singleton _))
              (isBideg_mon (I := I.erase x0) (K := K) rfl rfl))
          right; omega
        have h20 : mon {x0, x1} ∅ = -wedge (gen10 x1) (gen10 x0) := by
          have hm : mon {x0, x1} ∅ = wedge (gen10 x0) (gen10 x1) := by
            rw [show gen10 x1 = mon {x1} ∅ from rfl, wedge_gen10_mon_of_notMem (by decide)]
            have hp : posIn x0 {x1} = 0 := by decide
            simp [hp]
          rw [hm, wedge_graded_comm (isTotDeg_gen10 x0) (isTotDeg_gen10 x1)]; simp
        rw [h11z, add_zero, h20, wedge_neg_left, bidegProj_neg]
        have hb : bidegProj (I.card + 1) K.card
            (wedge (wedge (gen10 x1) (gen10 x0)) (mon (I.erase x0) K)) =
            wedge (wedge (gen10 x1) (gen10 x0)) (mon (I.erase x0) K) := by
          apply bidegProj_of_isBideg
          have h := isBideg_wedge (isBideg_wedge (isBideg_gen10 x1) (isBideg_gen10 x0))
            (isBideg_mon (I := I.erase x0) (K := K) rfl rfl)
          have hcard : 2 + (I.erase x0).card = I.card + 1 := by
            have h1 := Finset.card_erase_of_mem hu
            have hpos : 1 ≤ I.card := Finset.one_le_card.mpr ⟨x0, hu⟩; omega
          simpa [hcard] using h
        rw [hb, smul_neg, wedge_assoc,
            wedge_gen10_mon_of_notMem (Finset.notMem_erase x0 I), posIn_erase_self,
            Finset.insert_erase hu, wedge_smul_right, smul_smul]
        have hsq : (((-1 : ℤ) ^ posIn x0 I : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn x0 I : ℤ) : ℂ) = 1 := by
          norm_cast; exact neg_one_pow_mul_self_int _
        rw [hsq, one_smul]
      · change (((-1 : ℤ) ^ posIn x1 I : ℤ) : ℂ) •
          bidegProj (I.card + 1) K.card (wedge (dGenX3 x1) (mon (I.erase x1) K)) =
          if x1 = x0 then -wedge (gen10 x1) (mon I K) else 0
        rw [dGenX3_1, wedge_zero_left, bidegProj_zero, smul_zero]; simp [x0, x1]
      · change (((-1 : ℤ) ^ posIn x2 I : ℤ) : ℂ) •
          bidegProj (I.card + 1) K.card (wedge (dGenX3 x2) (mon (I.erase x2) K)) =
          if x2 = x0 then -wedge (gen10 x1) (mon I K) else 0
        have h0 : bidegProj (I.card + 1) K.card (wedge (dGenX3 x2) (mon (I.erase x2) K)) = 0 := by
          rw [dGenX3_2, wedge_neg_left, bidegProj_neg, neg_eq_zero]
          apply bidegProj_eq_zero_of_isBideg_ne
            (isBideg_wedge (isBideg_mon (I := {x2}) (K := {x1})
              (Finset.card_singleton _) (Finset.card_singleton _))
              (isBideg_mon (I := I.erase x2) (K := K) rfl rfl))
          right; omega
        rw [h0, smul_zero]; simp [x0, x2]
    have hKterm : ∀ v ∈ K,
        bidegProj (I.card + 1) K.card
          ((((-1 : ℤ) ^ (I.card + posIn v K) : ℤ) : ℂ) • wedge (conjForm (dGenX3 v)) (mon I (K.erase v))) =
        (if v = x0 then delPPMon I K else if v = x2 then wedge (gen10 x1) (mon I K) else 0) := by
      intro v hv; rw [bidegProj_smul]; fin_cases v <;> dsimp only at hv
      · change x0 ∈ K at hv
        change (((-1 : ℤ) ^ (I.card + posIn x0 K) : ℤ) : ℂ) •
          bidegProj (I.card + 1) K.card (wedge (conjForm (dGenX3 x0)) (mon I (K.erase x0))) =
          delPPMon I K
        rw [dGenX3_0, conjForm_add, wedge_add_left, bidegProj_add]
        have h02z : bidegProj (I.card + 1) K.card
            (wedge (conjForm (mon {x0, x1} ∅)) (mon I (K.erase x0))) = 0 := by
          apply bidegProj_eq_zero_of_isBideg_ne
            (isBideg_wedge (isBideg_conjForm (isBideg_mon (I := {x0, x1}) (K := ∅) (p := 2) (q := 0) (by decide) rfl))
              (isBideg_mon (I := I) (K := K.erase x0) rfl rfl))
          left; omega
        have h11 : bidegProj (I.card + 1) K.card
            (wedge (conjForm (mon {x1} {x2})) (mon I (K.erase x0))) =
            wedge (conjForm (mon {x1} {x2})) (mon I (K.erase x0)) := by
          apply bidegProj_of_isBideg
          have h := isBideg_wedge (isBideg_conjForm (isBideg_mon (I := {x1}) (K := {x2})
              (Finset.card_singleton _) (Finset.card_singleton _)))
            (isBideg_mon (I := I) (K := K.erase x0) rfl rfl)
          have hcard : 1 + (K.erase x0).card = K.card := by
            have h1 := Finset.card_erase_of_mem hv
            have hpos : 1 ≤ K.card := Finset.one_le_card.mpr ⟨x0, hv⟩; omega
          simpa [hcard, Nat.add_comm 1 I.card] using h
        have hcw : conjForm (mon {x1} {x2}) = wedge (gen01 x1) (gen10 x2) := by
          have hm : mon {x1} {x2} = wedge (gen10 x1) (gen01 x2) := by
            rw [gen10, gen01, wedge_mon, wedgeBasis_eq_smul_mon]
            simp [wedgeSign_empty_left, wedgeSign_empty_right]
          rw [hm, conjForm_wedge, conjForm_gen10, conjForm_gen01]
        have hp0 : posIn x0 K = 0 := by
          unfold posIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro y _; simp [x0]
        rw [h02z, zero_add, h11, hcw, hp0, add_zero, wedge_assoc]
        unfold delPPMon
        by_cases h2I : x2 ∈ I
        · rw [wedge_gen10_mon_of_mem h2I, wedge_zero_right, smul_zero]; simp [h2I]
        · rw [wedge_gen10_mon_of_notMem h2I, wedge_smul_right]
          by_cases h1K : x1 ∈ K
          · have h1er : x1 ∈ K.erase x0 := Finset.mem_erase.mpr ⟨by decide, h1K⟩
            rw [wedge_gen01_mon_of_mem h1er, smul_zero, smul_zero]; simp [h1K]
          · have h1er : x1 ∉ K.erase x0 := fun h => h1K (Finset.mem_of_mem_erase h)
            rw [wedge_gen01_mon_of_notMem h1er, smul_smul, smul_smul,
                Finset.card_insert_of_notMem h2I]
            simp only [hv, h1K, h2I, not_false_eq_true, and_self, ↓reduceIte]
            congr 1
            have h1 : (((-1 : ℤ) ^ I.card : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn x2 I : ℤ) : ℂ) *
                (((-1 : ℤ) ^ (I.card + 1 + posIn x1 (K.erase x0)) : ℤ) : ℂ) =
                (((-1 : ℤ) ^ (posIn x2 I + posIn x1 (K.erase x0) + 1) : ℤ) : ℂ) := by
              norm_cast
              rw [← pow_add, ← pow_add]
              have hpar : I.card + posIn x2 I + (I.card + 1 + posIn x1 (K.erase x0)) =
                  2 * I.card + (posIn x2 I + posIn x1 (K.erase x0) + 1) := by omega
              rw [hpar, pow_add, pow_mul]; norm_num
            exact h1
      · change (((-1 : ℤ) ^ (I.card + posIn x1 K) : ℤ) : ℂ) •
          bidegProj (I.card + 1) K.card (wedge (conjForm (dGenX3 x1)) (mon I (K.erase x1))) =
          if x1 = x0 then delPPMon I K else if x1 = x2 then wedge (gen10 x1) (mon I K) else 0
        rw [dGenX3_1, conjForm_zero, wedge_zero_left, bidegProj_zero, smul_zero]; simp [x0, x1, x2]
      · change x2 ∈ K at hv
        change (((-1 : ℤ) ^ (I.card + posIn x2 K) : ℤ) : ℂ) •
          bidegProj (I.card + 1) K.card (wedge (conjForm (dGenX3 x2)) (mon I (K.erase x2))) =
          if x2 = x0 then delPPMon I K else if x2 = x2 then wedge (gen10 x1) (mon I K) else 0
        simp only [show x2 ≠ x0 by decide, ↓reduceIte]
        have hcw : conjForm (dGenX3 x2) = wedge (gen10 x1) (gen01 x2) := by
          rw [dGenX3_2, conjForm_neg, conjForm_mon]; simp [gen10, gen01, wedge_mon, wedgeBasis_eq_smul_mon,
            wedgeSign_empty_left, wedgeSign_empty_right]
        rw [hcw]
        have hb : bidegProj (I.card + 1) K.card
            (wedge (wedge (gen10 x1) (gen01 x2)) (mon I (K.erase x2))) =
            wedge (wedge (gen10 x1) (gen01 x2)) (mon I (K.erase x2)) := by
          apply bidegProj_of_isBideg
          have h := isBideg_wedge (isBideg_wedge (isBideg_gen10 x1) (isBideg_gen01 x2))
            (isBideg_mon (I := I) (K := K.erase x2) rfl rfl)
          have hcard : 1 + (K.erase x2).card = K.card := by
            have h1 := Finset.card_erase_of_mem hv
            have hpos : 1 ≤ K.card := Finset.one_le_card.mpr ⟨x2, hv⟩; omega
          simpa [hcard, Nat.add_comm 1 I.card] using h
        rw [hb, wedge_assoc,
            wedge_gen01_mon_of_notMem (Finset.notMem_erase x2 K), posIn_erase_self,
            Finset.insert_erase hv, wedge_smul_right, smul_smul]
        have hsq : (((-1 : ℤ) ^ (I.card + posIn x2 K) : ℤ) : ℂ) *
            (((-1 : ℤ) ^ (I.card + posIn x2 K) : ℤ) : ℂ) = 1 := by
          norm_cast; exact neg_one_pow_mul_self_int _
        rw [hsq, one_smul]
    rw [Finset.sum_congr rfl hIterm, Finset.sum_congr rfl hKterm]
    have hsumI : (I.sum fun u => if u = x0 then -wedge (gen10 x1) (mon I K) else 0) =
        if x0 ∈ I then -wedge (gen10 x1) (mon I K) else 0 := Finset.sum_ite_eq' _ _ _
    have hsumK : (K.sum fun v => if v = x0 then delPPMon I K
        else if v = x2 then wedge (gen10 x1) (mon I K) else 0) =
        (if x0 ∈ K then delPPMon I K else 0) +
        (if x2 ∈ K then wedge (gen10 x1) (mon I K) else 0) := by
      have hsplit : ∀ v ∈ K, (if v = x0 then delPPMon I K
          else if v = x2 then wedge (gen10 x1) (mon I K) else 0) =
          (if v = x0 then delPPMon I K else 0) +
          (if v = x2 then wedge (gen10 x1) (mon I K) else 0) := fun v _ => by
        by_cases h0 : v = x0
        · subst h0; simp [x0, x2]
        · simp [h0]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    have hpp_if : (if x0 ∈ K then delPPMon I K else 0) = delPPMon I K := by
      unfold delPPMon; split_ifs <;> simp_all
    rw [hsumI, hsumK, hpp_if]
    unfold wHolX3; split_ifs <;> simp [add_comm, add_left_comm]
  rw [hExt, add_smul]; abel

/-- Master `d_2 = 0` lemma from the contracting homotopy `homotopyX3 0 b` and `projX3 0 b`! -/
private lemma hasRankD2_zero_of_key (b : ℤ) (p q : ℕ) (hq : 1 ≤ q)
    (hkey : ∀ α : BidegForm 3,
      projX3 0 b (del (x3ModeDiff 0 b) (projX3 0 b α)) = 0 →
      del (x3ModeDiff 0 b) (homotopyX3 0 b (del (x3ModeDiff 0 b) (projX3 0 b α))) = 0) :
    HasRankD2 (x3ModeDiff 0 b) p q 0 := by
  obtain ⟨hHP, hdelBarP, hPdelBar⟩ := x3_homotopy_identities 0 b
  refine ⟨Fin.elim0, fun j => j.elim0, fun c _ => funext fun j => j.elim0, ?_⟩
  intro x hx hdx
  refine ⟨Fin.elim0, ?_⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  let xp := bidegProj p q x
  let xp1 := bidegProj (p + 1) (q - 1) x
  let xp2 := if 2 ≤ q then bidegProj (p + 2) (q - 2) x else 0
  have hxp_b : IsBideg p q xp := isBideg_bidegProj x
  have hxp1_b : IsBideg (p + 1) (q - 1) xp1 := isBideg_bidegProj x
  have hxp2_b : IsBideg (p + 2) (q - 2) xp2 := by
    dsimp only [xp2]; split_ifs
    · exact isBideg_bidegProj x
    · exact isBideg_zero
  -- Extract the `(p, q+1)`, `(p+1, q)`, and `(p+2, q-1)` equations from `d x ∈ F^{p+2}_{p+q+1}`!
  have hdx_proj : ∀ r s : ℕ, r + s = p + q + 1 →
      bidegProj r s (x3ModeDiff 0 b x) =
        (if p + 1 ≤ r then del (x3ModeDiff 0 b) (bidegProj (r - 1) s x) else 0) +
        (if p ≤ r ∧ 1 ≤ s then delBar (x3ModeDiff 0 b) (bidegProj r (s - 1) x) else 0) := by
    intro r s hrs
    have hxsum := eq_sum_bidegProj_of_inHodgeFilt hx
    have hdsum : ∀ (t : Finset ℕ) (f : ℕ → BidegForm 3),
        x3ModeDiff 0 b (t.sum f) = t.sum fun i => x3ModeDiff 0 b (f i) := by
      intro t f; classical
      induction t using Finset.induction with
      | empty => exact (x3ModeDiff_isLinear 0 b).2.2
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, (x3ModeDiff_isLinear 0 b).1, ih]
    conv_lhs => rw [hxsum, hdsum, bidegProj_sum]
    have hterm : ∀ i ∈ Finset.Icc p (p + q),
        bidegProj r s (x3ModeDiff 0 b (bidegProj i (p + q - i) x)) =
        (if i + 1 = r ∧ p + q - i = s then del (x3ModeDiff 0 b) (bidegProj i (p + q - i) x) else 0) +
        (if i = r ∧ p + q - i + 1 = s then delBar (x3ModeDiff 0 b) (bidegProj i (p + q - i) x) else 0) := by
      intro i _
      rw [← x3ModeDiff_split 0 b (bidegProj i (p + q - i) x), bidegProj_add]
      congr 1
      · by_cases h : i + 1 = r ∧ p + q - i = s
        · simp only [h, and_self, ↓reduceIte]
          rw [← h.1, ← h.2, bidegProj_of_isBideg (isBideg_del (x3ModeDiff 0 b) (isBideg_bidegProj x))]
        · simp only [h, ↓reduceIte]
          apply bidegProj_eq_zero_of_isBideg_ne (isBideg_del (x3ModeDiff 0 b) (isBideg_bidegProj x))
          by_contra hnot; push Not at hnot; exact h hnot
      · by_cases h : i = r ∧ p + q - i + 1 = s
        · rw [← h.1, ← h.2, bidegProj_of_isBideg (isBideg_delBar (x3ModeDiff 0 b) (isBideg_bidegProj x))]
          simp
        · simp only [h, ↓reduceIte]
          apply bidegProj_eq_zero_of_isBideg_ne (isBideg_delBar (x3ModeDiff 0 b) (isBideg_bidegProj x))
          by_contra hnot; push Not at hnot; exact h hnot
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    · by_cases hr : p + 1 ≤ r
      · simp only [hr, ↓reduceIte]
        by_cases hle : r - 1 ≤ p + q
        · rw [Finset.sum_eq_single (r - 1)]
          · have h1 : r - 1 + 1 = r := by omega
            have h2 : p + q - (r - 1) = s := by omega
            simp only [h1, h2, and_self, ↓reduceIte]
          · intro i _ hne; simp only [show ¬ (i + 1 = r ∧ p + q - i = s) by rintro ⟨h1, _⟩; omega, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hle⟩) h
        · have hz1 : ((Finset.Icc p (p + q)).sum fun i =>
              if i + 1 = r ∧ p + q - i = s then del (x3ModeDiff 0 b) (bidegProj i (p + q - i) x) else 0) = 0 :=
            Finset.sum_eq_zero fun i hi => by
              have := Finset.mem_Icc.mp hi
              simp only [show ¬ (i + 1 = r ∧ p + q - i = s) by rintro ⟨h1, _⟩; omega, ↓reduceIte]
          have hz2 : bidegProj (r - 1) s x = 0 := by
            ext m; rw [bidegProj_apply, Finsupp.zero_apply]; split_ifs with hm
            · by_contra hnz; have := (hx m (Finsupp.mem_support_iff.mpr hnz)).2; omega
            · rfl
          rw [hz1, hz2, del_zero]
      · simp only [hr, ↓reduceIte]
        exact Finset.sum_eq_zero fun i hi => by
          have := Finset.mem_Icc.mp hi
          simp only [show ¬ (i + 1 = r ∧ p + q - i = s) by rintro ⟨h1, _⟩; omega, ↓reduceIte]
    · by_cases hrs2 : p ≤ r ∧ 1 ≤ s
      · simp only [hrs2, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single r]
        · have h2 : p + q - r = s - 1 := by omega
          have h3 : s - 1 + 1 = s := by omega
          simp only [h2, h3, and_self, ↓reduceIte]
        · intro i _ hne; simp only [show ¬ (i = r ∧ p + q - i + 1 = s) by rintro ⟨h1, _⟩; exact hne h1, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_Icc.mpr ⟨hrs2.1, by omega⟩) h
      · simp only [hrs2, ↓reduceIte]
        exact Finset.sum_eq_zero fun i hi => by
          have := Finset.mem_Icc.mp hi
          simp only [show ¬ (i = r ∧ p + q - i + 1 = s) by rintro ⟨rfl, h2⟩; exact hrs2 ⟨this.1, by omega⟩, ↓reduceIte]
  have hdx_zero_of_lt : ∀ r s : ℕ, r < p + 2 → bidegProj r s (x3ModeDiff 0 b x) = 0 := by
    intro r s hr; ext m; rw [bidegProj_apply, Finsupp.zero_apply]; split_ifs with hm
    · by_contra hnz; have := (hdx m (Finsupp.mem_support_iff.mpr hnz)).1; omega
    · rfl
  have hdb_xp : delBar (x3ModeDiff 0 b) xp = 0 := by
    have h1 := hdx_proj p (q + 1) (by omega)
    rw [hdx_zero_of_lt p (q + 1) (by omega)] at h1
    simpa [xp] using h1.symm
  have hmix : del (x3ModeDiff 0 b) xp + delBar (x3ModeDiff 0 b) xp1 = 0 := by
    have h1 := hdx_proj (p + 1) q (by omega)
    rw [hdx_zero_of_lt (p + 1) q (by omega)] at h1
    simpa [xp, xp1, hq] using h1.symm
  have htop : bidegProj (p + 2) (q - 1) (x3ModeDiff 0 b x) =
      del (x3ModeDiff 0 b) xp1 + delBar (x3ModeDiff 0 b) xp2 := by
    have h1 := hdx_proj (p + 2) (q - 1) (by omega)
    dsimp only [xp1, xp2]
    by_cases hq2 : 2 ≤ q
    · have hq1' : 1 ≤ q - 1 := by omega
      simpa [hq2, hq1', show p + 2 - 1 = p + 1 by omega, show q - 1 - 1 = q - 2 by omega] using h1
    · have hq1 : q = 1 := by omega
      subst hq1; simp [delBar_zero] at h1 ⊢; exact h1
  -- Homotopy reduction:
  let u := homotopyX3 0 b xp
  have hxp_eq : xp = projX3 0 b xp + delBar (x3ModeDiff 0 b) u := by
    have h := hHP xp; rw [hdb_xp, homotopyX3_zero, add_zero] at h
    calc xp = (xp - projX3 0 b xp) + projX3 0 b xp := by abel
      _ = projX3 0 b xp + delBar (x3ModeDiff 0 b) u := by rw [← h, add_comm]
  have hmix' : del (x3ModeDiff 0 b) (projX3 0 b xp) +
      delBar (x3ModeDiff 0 b) (xp1 - del (x3ModeDiff 0 b) u) = 0 := by
    have hanti := (del_delBar_anti_x3 0 b u).2.1
    rw [delBar_sub]
    have h1 : del (x3ModeDiff 0 b) (projX3 0 b xp) + del (x3ModeDiff 0 b) (delBar (x3ModeDiff 0 b) u) +
        delBar (x3ModeDiff 0 b) xp1 = 0 := by
      rw [← del_add, ← hxp_eq]; exact hmix
    calc del (x3ModeDiff 0 b) (projX3 0 b xp) +
          (delBar (x3ModeDiff 0 b) xp1 - delBar (x3ModeDiff 0 b) (del (x3ModeDiff 0 b) u))
        = (del (x3ModeDiff 0 b) (projX3 0 b xp) + del (x3ModeDiff 0 b) (delBar (x3ModeDiff 0 b) u) +
            delBar (x3ModeDiff 0 b) xp1) -
          (del (x3ModeDiff 0 b) (delBar (x3ModeDiff 0 b) u) +
            delBar (x3ModeDiff 0 b) (del (x3ModeDiff 0 b) u)) := by abel
      _ = 0 := by rw [h1, hanti, sub_zero]
  have hP_del_Pxp : projX3 0 b (del (x3ModeDiff 0 b) (projX3 0 b xp)) = 0 := by
    have h := congrArg (projX3 0 b) hmix'
    rw [projX3_zero, projX3_add, hPdelBar, add_zero] at h; exact h
  have hdel_Pxp_exact : delBar (x3ModeDiff 0 b) (homotopyX3 0 b (del (x3ModeDiff 0 b) (projX3 0 b xp))) =
      del (x3ModeDiff 0 b) (projX3 0 b xp) := by
    have h := hHP (del (x3ModeDiff 0 b) (projX3 0 b xp))
    have hdb : delBar (x3ModeDiff 0 b) (del (x3ModeDiff 0 b) (projX3 0 b xp)) = 0 := by
      have hanti := (del_delBar_anti_x3 0 b (projX3 0 b xp)).2.1
      rw [hdelBarP, del_zero, zero_add] at hanti; exact hanti
    rw [hdb, homotopyX3_zero, add_zero, hP_del_Pxp, sub_zero] at h; exact h
  let y := xp1 - del (x3ModeDiff 0 b) u + homotopyX3 0 b (del (x3ModeDiff 0 b) (projX3 0 b xp))
  have hy_b : IsBideg (p + 1) (q - 1) y := by
    have hu_b : IsBideg p (q - 1) u := isBideg_homotopyX3 0 b hq hxp_b
    have hPxp_b : IsBideg p q (projX3 0 b xp) := isBideg_projX3 0 b hxp_b
    exact isBideg_add (isBideg_sub hxp1_b (isBideg_del (x3ModeDiff 0 b) hu_b))
      (isBideg_homotopyX3 0 b hq (isBideg_del (x3ModeDiff 0 b) hPxp_b))
  have hdb_y : delBar (x3ModeDiff 0 b) y = 0 := by
    dsimp only [y]; rw [delBar_add, hdel_Pxp_exact]
    calc delBar (x3ModeDiff 0 b) (xp1 - del (x3ModeDiff 0 b) u) + del (x3ModeDiff 0 b) (projX3 0 b xp)
        = del (x3ModeDiff 0 b) (projX3 0 b xp) + delBar (x3ModeDiff 0 b) (xp1 - del (x3ModeDiff 0 b) u) := by abel
      _ = 0 := hmix'
  have hdel_y : del (x3ModeDiff 0 b) y = del (x3ModeDiff 0 b) xp1 := by
    dsimp only [y]
    rw [del_add, del_sub, (del_delBar_anti_x3 0 b u).1, sub_zero, hkey xp hP_del_Pxp, add_zero]
  -- Witness `η := P y - del (H y) + xp2 ∈ F^{p+1}_{p+q}`!
  let w := if 2 ≤ q then -del (x3ModeDiff 0 b) (homotopyX3 0 b y) + xp2 else 0
  have hw_b : IsBideg (p + 2) (q - 2) w := by
    dsimp only [w]; split_ifs with hq2
    · have hHy : IsBideg (p + 1) (q - 2) (homotopyX3 0 b y) := by
        have := isBideg_homotopyX3 0 b (by omega) hy_b
        rwa [show q - 1 - 1 = q - 2 by omega] at this
      exact isBideg_add (isBideg_neg (isBideg_del (x3ModeDiff 0 b) hHy)) hxp2_b
    · exact isBideg_zero
  let η : BidegForm 3 := projX3 0 b y + w
  have hη_filt : InHodgeFilt (p + 1) (p + q) η := by
    have hPy_b : IsBideg (p + 1) (q - 1) (projX3 0 b y) := isBideg_projX3 0 b hy_b
    have h1 : InHodgeFilt (p + 1) (p + q) (projX3 0 b y) := by
      have := hPy_b.inHodgeFilt le_rfl
      rwa [show p + 1 + (q - 1) = p + q by omega] at this
    have h2 : InHodgeFilt (p + 1) (p + q) w := by
      by_cases hq2 : 2 ≤ q
      · have := hw_b.inHodgeFilt (show p + 1 ≤ p + 2 by omega)
        rwa [show p + 2 + (q - 2) = p + q by omega] at this
      · have hw0 : w = 0 := by simp [w, hq2]
        rw [hw0]; exact inHodgeFilt_zero
    exact inHodgeFilt_add h1 h2
  have hdη_eq : x3ModeDiff 0 b η = del (x3ModeDiff 0 b) (projX3 0 b y) +
      delBar (x3ModeDiff 0 b) w + del (x3ModeDiff 0 b) w := by
    dsimp only [η]
    rw [(x3ModeDiff_isLinear 0 b).1, ← x3ModeDiff_split 0 b (projX3 0 b y),
        ← x3ModeDiff_split 0 b w, hdelBarP, add_zero]
    abel
  have hdb_w_eq : del (x3ModeDiff 0 b) (projX3 0 b y) + delBar (x3ModeDiff 0 b) w =
      del (x3ModeDiff 0 b) xp1 + delBar (x3ModeDiff 0 b) xp2 := by
    have hy_eq : y = projX3 0 b y + delBar (x3ModeDiff 0 b) (homotopyX3 0 b y) := by
      have h := hHP y; rw [hdb_y, homotopyX3_zero, add_zero] at h
      calc y = (y - projX3 0 b y) + projX3 0 b y := by abel
        _ = projX3 0 b y + delBar (x3ModeDiff 0 b) (homotopyX3 0 b y) := by rw [← h, add_comm]
    by_cases hq2 : 2 ≤ q
    · dsimp only [w]; simp only [hq2, ↓reduceIte, delBar_add, delBar_neg]
      have hanti := (del_delBar_anti_x3 0 b (homotopyX3 0 b y)).2.1
      rw [← hdel_y]; conv_rhs => rw [hy_eq, del_add]
      calc del (x3ModeDiff 0 b) (projX3 0 b y) +
            (-delBar (x3ModeDiff 0 b) (del (x3ModeDiff 0 b) (homotopyX3 0 b y)) + delBar (x3ModeDiff 0 b) xp2)
          = del (x3ModeDiff 0 b) (projX3 0 b y) + del (x3ModeDiff 0 b) (delBar (x3ModeDiff 0 b) (homotopyX3 0 b y)) +
            delBar (x3ModeDiff 0 b) xp2 -
            (del (x3ModeDiff 0 b) (delBar (x3ModeDiff 0 b) (homotopyX3 0 b y)) +
              delBar (x3ModeDiff 0 b) (del (x3ModeDiff 0 b) (homotopyX3 0 b y))) := by abel
        _ = del (x3ModeDiff 0 b) (projX3 0 b y) +
            del (x3ModeDiff 0 b) (delBar (x3ModeDiff 0 b) (homotopyX3 0 b y)) +
            delBar (x3ModeDiff 0 b) xp2 := by rw [hanti, sub_zero]
    · have hHy0 : homotopyX3 0 b y = 0 := by
        unfold homotopyX3; apply Finset.sum_eq_zero; intro m hm
        have hK0 : m.2 = ∅ := Finset.card_eq_zero.mp (by have := (hy_b m hm).2; omega)
        have h1n : x1 ∉ m.2 := by rw [hK0]; exact Finset.notMem_empty _
        have h2n : x2 ∉ m.2 := by rw [hK0]; exact Finset.notMem_empty _
        simp only [homotopyX3Mon, h1n, h2n, and_false, ↓reduceIte, ite_self, smul_zero]
      dsimp only [w, xp2]; simp only [hq2, ↓reduceIte, delBar_zero, add_zero]
      rw [← hdel_y]; conv_rhs => rw [hy_eq, hHy0, delBar_zero, add_zero]
  refine ⟨η, x3ModeDiff 0 b x - x3ModeDiff 0 b η, hη_filt, ?_, by abel⟩
  have htot : IsTotDeg (p + q + 1) (x3ModeDiff 0 b x - x3ModeDiff 0 b η) := by
    have h1 := hdx.isTotDeg
    have h2 : IsTotDeg (p + q + 1) (x3ModeDiff 0 b η) := by
      rw [hdη_eq]
      have hb1 : IsTotDeg (p + q + 1) (del (x3ModeDiff 0 b) (projX3 0 b y)) := by
        have := (isBideg_del (x3ModeDiff 0 b) (isBideg_projX3 0 b hy_b)).isTotDeg
        rwa [show p + 1 + 1 + (q - 1) = p + q + 1 by omega] at this
      have hb2 : IsTotDeg (p + q + 1) (delBar (x3ModeDiff 0 b) w) := by
        by_cases hq2 : 2 ≤ q
        · have := (isBideg_delBar (x3ModeDiff 0 b) hw_b).isTotDeg
          rwa [show p + 2 + (q - 2 + 1) = p + q + 1 by omega] at this
        · have hw0 : w = 0 := by simp [w, hq2]
          rw [hw0, delBar_zero]; exact isTotDeg_zero
      have hb3 : IsTotDeg (p + q + 1) (del (x3ModeDiff 0 b) w) := by
        by_cases hq2 : 2 ≤ q
        · have := (isBideg_del (x3ModeDiff 0 b) hw_b).isTotDeg
          rwa [show p + 2 + 1 + (q - 2) = p + q + 1 by omega] at this
        · have hw0 : w = 0 := by simp [w, hq2]
          rw [hw0, del_zero]; exact isTotDeg_zero
      exact isTotDeg_add (isTotDeg_add hb1 hb2) hb3
    exact isTotDeg_sub h1 h2
  intro m hm
  have hmtot := htot m hm
  refine ⟨?_, hmtot⟩
  by_contra hlt; push Not at hlt
  have hproj : bidegProj m.1.card m.2.card (x3ModeDiff 0 b x - x3ModeDiff 0 b η) m ≠ 0 := by
    rcases m with ⟨I, K⟩; rw [bidegProj_apply]; simp only [and_self, ↓reduceIte]
    exact Finsupp.mem_support_iff.mp hm
  have hzero : bidegProj m.1.card m.2.card (x3ModeDiff 0 b x - x3ModeDiff 0 b η) = 0 := by
    rw [bidegProj_sub]
    have hdw_b : ∀ r s, r < p + 3 → bidegProj r s (del (x3ModeDiff 0 b) w) = 0 := fun r s hr => by
      by_cases hq2 : 2 ≤ q
      · exact bidegProj_eq_zero_of_isBideg_ne (isBideg_del (x3ModeDiff 0 b) hw_b) (Or.inl (by omega))
      · have hw0 : w = 0 := by simp [w, hq2]
        rw [hw0, del_zero, bidegProj_zero]
    have hPyw_b : IsBideg (p + 2) (q - 1) (del (x3ModeDiff 0 b) (projX3 0 b y) + delBar (x3ModeDiff 0 b) w) := by
      rw [hdb_w_eq]
      refine isBideg_add (isBideg_del (x3ModeDiff 0 b) hxp1_b) ?_
      dsimp only [xp2]; split_ifs with hq2
      · have := isBideg_delBar (x3ModeDiff 0 b) (isBideg_bidegProj (p := p + 2) (q := q - 2) x)
        rwa [show q - 2 + 1 = q - 1 by omega] at this
      · rw [delBar_zero]; exact isBideg_zero
    by_cases hm2 : m.1.card = p + 2
    · have hm2' : m.2.card = q - 1 := by omega
      rw [hm2, hm2', htop, hdη_eq, bidegProj_add, bidegProj_of_isBideg hPyw_b,
          hdw_b (p + 2) (q - 1) (by omega), add_zero, hdb_w_eq, sub_self]
    · have hmlt : m.1.card < p + 2 := by omega
      rw [hdx_zero_of_lt _ _ hmlt, hdη_eq, bidegProj_add,
          bidegProj_eq_zero_of_isBideg_ne hPyw_b (Or.inl (by omega)),
          hdw_b _ _ (by omega), add_zero, sub_self]
  rw [hzero, Finsupp.zero_apply] at hproj; exact hproj rfl

private lemma hasRankD2_V02 (p : Fin 2) (q : Fin 3) :
    HasRankD2 (x3ModeDiff 0 2) p.val (q.val + 1) 0 := by
  apply hasRankD2_zero_of_key 2 p.val (q.val + 1) (by omega)
  intro α _
  have hmon : ∀ m : BidegBasis 3,
      del (x3ModeDiff 0 2) (homotopyX3 0 2 (del (x3ModeDiff 0 2) (projX3Mon 0 2 m.1 m.2))) = 0 := by
    intro m; unfold projX3Mon; split_ifs with hm
    · obtain ⟨_, hsurv⟩ := hm
      obtain ⟨hw, h100, h011⟩ := hsurv
      dsimp only at hw
      have hw1 : wBarX3 m.1 m.2 = 1 := by omega
      have h2I : x2 ∈ m.1 := by unfold wBarX3 at hw1; split_ifs at hw1 <;> omega
      have h0K : x0 ∉ m.2 := by unfold wBarX3 at hw1; split_ifs at hw1 <;> omega
      rw [del_x3ModeDiff_zero_mon]
      have hpp0 : delPPMon m.1 m.2 = 0 := by unfold delPPMon; simp [h0K]
      rw [hpp0, add_zero, homotopyX3_smul, del_smul]
      by_cases h1I : x1 ∈ m.1
      · rw [wedge_gen10_mon_of_mem h1I, homotopyX3_zero, del_zero, smul_zero]
      · rw [wedge_gen10_mon_of_notMem h1I, homotopyX3_smul, homotopyX3_mon, del_smul]
        unfold homotopyX3Mon
        have hw_ins : wBarX3 (insert x1 m.1) m.2 = 1 := by
          unfold wBarX3 at hw1 ⊢; simp [show x2 ≠ x1 by decide, h2I, h0K]
        have hnot_ne : ¬ ((0 : ℤ) ≠ 0 ∨ 2 * wBarX3 (insert x1 m.1) m.2 ≠ 2) := by
          rw [hw_ins]; decide
        simp only [hnot_ne, ↓reduceIte]
        by_cases h012 : x0 ∉ insert x1 m.1 ∧ x1 ∈ insert x1 m.1 ∧ x2 ∈ m.2
        · rw [ite_eq_left h012, del_smul, del_x3ModeDiff_zero_mon]
          have h2m : x2 ∉ m.2.erase x2 := Finset.notMem_erase _ _
          have hwhol : wHolX3 (insert x0 ((insert x1 m.1).erase x1)) (m.2.erase x2) = -1 := by
            unfold wHolX3; simp [h2m]
          have h0Ker : x0 ∉ m.2.erase x2 := fun h => h0K (Finset.mem_of_mem_erase h)
          have hpp' : delPPMon (insert x0 ((insert x1 m.1).erase x1)) (m.2.erase x2) = 0 := by
            unfold delPPMon; simp [h0Ker]
          rw [hwhol, hpp']
          simp only [show ((-1 : ℤ) : ℂ) + ((2 : ℤ) : ℂ) / 2 = 0 by norm_num,
            zero_smul, add_zero, smul_zero]
        · rw [ite_eq_right h012, del_zero, smul_zero, smul_zero]
    · rw [del_zero, homotopyX3_zero, del_zero]
  unfold projX3
  have hH_sum : ∀ (s : Finset (BidegBasis 3)) (f : BidegBasis 3 → BidegForm 3),
      homotopyX3 0 2 (s.sum f) = s.sum fun m => homotopyX3 0 2 (f m) := by
    intro s f; classical
    induction s using Finset.induction with
    | empty => simp [homotopyX3_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, homotopyX3_add, ih]
  rw [del_sum, hH_sum, del_sum]
  exact Finset.sum_eq_zero fun m _ => by rw [del_smul, homotopyX3_smul, del_smul, hmon m, smul_zero]

private lemma hasRankD2_V0m2 (p : Fin 2) (q : Fin 3) :
    HasRankD2 (x3ModeDiff 0 (-2)) p.val (q.val + 1) 0 := by
  apply hasRankD2_zero_of_key (-2) p.val (q.val + 1) (by omega)
  intro α hPdelP
  have hP_sum : ∀ (s : Finset (BidegBasis 3)) (f : BidegBasis 3 → BidegForm 3),
      projX3 0 (-2) (s.sum f) = s.sum fun m => projX3 0 (-2) (f m) := by
    intro s f; classical
    induction s using Finset.induction with
    | empty => simp [projX3_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, projX3_add, ih]
  have hH_sum : ∀ (s : Finset (BidegBasis 3)) (f : BidegBasis 3 → BidegForm 3),
      homotopyX3 0 (-2) (s.sum f) = s.sum fun m => homotopyX3 0 (-2) (f m) := by
    intro s f; classical
    induction s using Finset.induction with
    | empty => simp [homotopyX3_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, homotopyX3_add, ih]
  -- Step 1: `P(del(P α)) = 0` kills `α m` on surviving `m` with `x1 ∉ m.1 ∧ (x0 ∈ m.1 ↔ x2 ∈ m.2)`!
  have hkill : ∀ m ∈ α.support, isSurvivingX3 (-2) m → x1 ∉ m.1 → (x0 ∈ m.1 ↔ x2 ∈ m.2) → False := by
    intro m hm hsurv h1m hiff
    have hpt := congrArg (fun f : BidegForm 3 => f (insert x1 m.1, m.2)) hPdelP
    rw [Finsupp.zero_apply] at hpt
    have hP_exp : projX3 0 (-2) α = α.support.sum fun m' => α m' • projX3Mon 0 (-2) m'.1 m'.2 := rfl
    rw [hP_exp, del_sum, hP_sum, Finsupp.finsetSum_apply] at hpt
    have hterm : ∀ m' ∈ α.support,
        (projX3 0 (-2) (del (x3ModeDiff 0 (-2)) (α m' • projX3Mon 0 (-2) m'.1 m'.2)))
          (insert x1 m.1, m.2) =
        if m' = m then α m * (-(((((-1 : ℤ) ^ posIn x1 m.1 : ℤ) : ℂ)))) else 0 := by
      intro m' _
      rw [del_smul, projX3_smul, Finsupp.smul_apply, smul_eq_mul]
      unfold projX3Mon
      by_cases hs' : isSurvivingX3 (-2) m'
      · simp only [hs', true_and, ↓reduceIte, del_x3ModeDiff_zero_mon, projX3_add, projX3_smul]
        have hpp_z : projX3 0 (-2) (delPPMon m'.1 m'.2) = 0 := by
          unfold delPPMon; split_ifs with hc
          · rw [projX3_smul, projX3_mon]; unfold projX3Mon isSurvivingX3
            have hw : wBarX3 (insert x2 m'.1) (insert x1 (m'.2.erase x0)) = 1 := by
              unfold wBarX3; simp [show x0 ≠ x1 by decide]
            simp [hw]
          · exact projX3_zero 0 (-2)
        rw [hpp_z, add_zero, Finsupp.smul_apply, smul_eq_mul]
        by_cases h1m' : x1 ∈ m'.1
        · rw [wedge_gen10_mon_of_mem h1m', projX3_zero, Finsupp.zero_apply, mul_zero, mul_zero]
          have hne : m' ≠ m := fun h => h1m (h ▸ h1m')
          simp [hne]
        · rw [wedge_gen10_mon_of_notMem h1m', projX3_smul, projX3_mon, Finsupp.smul_apply, smul_eq_mul]
          unfold projX3Mon
          by_cases hEq : m' = m
          · subst m'
            have hsurv_ins : isSurvivingX3 (-2) (insert x1 m.1, m.2) := by
              obtain ⟨hw, _, _⟩ := hsurv
              refine ⟨by unfold wBarX3 at hw ⊢; simp [show x2 ≠ x1 by decide] at *; exact hw,
                fun h => h.2.1 (Finset.mem_insert_self _ _), fun h => ?_⟩
              have h0n : x0 ∉ m.1 := fun h0 => h.1 (Finset.mem_insert_of_mem h0)
              exact h0n (hiff.mpr h.2.2)
            simp only [hsurv_ins, true_and, ↓reduceIte, mon_apply_self, mul_one]
            have hwh : wHolX3 m.1 m.2 = 0 := by
              unfold wHolX3
              by_cases h0 : x0 ∈ m.1
              · simp [h0, hiff.mp h0]
              · simp [h0, mt hiff.mpr h0]
            rw [hwh]; norm_num
          · have hne_ins : ¬ (insert x1 m'.1, m'.2) = (insert x1 m.1, m.2) := fun h => hEq (by
              have h2 := (Prod.mk.inj h).2
              have h1 := congrArg (fun X => X.erase x1) (Prod.mk.inj h).1
              rw [Finset.erase_insert h1m', Finset.erase_insert h1m] at h1
              exact Prod.ext h1 h2)
            split_ifs
            · simp [mon_apply, hne_ins]
            · simp
      · simp only [hs', and_false, ↓reduceIte, del_zero, projX3_zero, Finsupp.zero_apply, mul_zero]
        have hne : m' ≠ m := fun h => hs' (h ▸ hsurv)
        simp [hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' α.support m] at hpt
    simp only [hm, ↓reduceIte] at hpt
    have hunit : -(((((-1 : ℤ) ^ posIn x1 m.1 : ℤ) : ℂ))) ≠ 0 := by
      have h1 : (-1 : ℤ) ^ posIn x1 m.1 ≠ 0 := pow_ne_zero _ (by decide)
      exact neg_ne_zero.mpr (by exact_mod_cast h1)
    exact Finsupp.mem_support_iff.mp hm ((mul_eq_zero.mp hpt).resolve_right hunit)
  -- Step 2: on every remaining `m ∈ α.support`, `del (H (del (P m))) = 0`!
  unfold projX3
  rw [del_sum, hH_sum, del_sum]
  apply Finset.sum_eq_zero; intro m hm
  rw [del_smul, homotopyX3_smul, del_smul]
  suffices h0 : del (x3ModeDiff 0 (-2)) (homotopyX3 0 (-2)
      (del (x3ModeDiff 0 (-2)) (projX3Mon 0 (-2) m.1 m.2))) = 0 by
    rw [h0, smul_zero]
  unfold projX3Mon; split_ifs with hcond
  · obtain ⟨_, hsurv⟩ := hcond
    rw [del_x3ModeDiff_zero_mon]
    have hfirst0 : ((wHolX3 m.1 m.2 : ℂ) + ((-2 : ℤ) : ℂ) / 2) • wedge (gen10 x1) (mon m.1 m.2) = 0 := by
      by_cases h1m : x1 ∈ m.1
      · rw [wedge_gen10_mon_of_mem h1m, smul_zero]
      · have hnotiff : ¬ (x0 ∈ m.1 ↔ x2 ∈ m.2) := fun h => hkill m hm hsurv h1m h
        have h100 := hsurv.2.1
        have h0n : x0 ∉ m.1 := by
          intro h0; have h2n : x2 ∉ m.2 := fun h2 => hnotiff ⟨fun _ => h2, fun _ => h0⟩
          exact h100 ⟨h0, h1m, h2n⟩
        have h2m : x2 ∈ m.2 := by
          by_contra h2n; exact hnotiff ⟨fun h => absurd h h0n, fun h => absurd h h2n⟩
        have hwh : wHolX3 m.1 m.2 = 1 := by unfold wHolX3; simp [h0n, h2m]
        rw [hwh]; norm_num
    rw [hfirst0, zero_add]
    unfold delPPMon; split_ifs with hpp
    · rw [homotopyX3_smul, homotopyX3_mon, del_smul]
      unfold homotopyX3Mon
      have hw : wBarX3 (insert x2 m.1) (insert x1 (m.2.erase x0)) = 1 := by
        unfold wBarX3; simp [show x0 ≠ x1 by decide]
      have hne : (0 : ℤ) ≠ 0 ∨ 2 * wBarX3 (insert x2 m.1) (insert x1 (m.2.erase x0)) ≠ -2 := by
        rw [hw]; decide
      simp only [hne, Finset.mem_insert_self, Finset.erase_insert (show x1 ∉ m.2.erase x0 from
        fun h => hpp.2.1 (Finset.mem_of_mem_erase h)), ↓reduceIte, del_smul, del_x3ModeDiff_zero_mon]
      have hpp2 : delPPMon (insert x2 m.1) (m.2.erase x0) = 0 := by
        unfold delPPMon; simp [Finset.notMem_erase x0 m.2]
      rw [hpp2, add_zero]
      by_cases h1m : x1 ∈ m.1
      · rw [wedge_gen10_mon_of_mem (Finset.mem_insert_of_mem h1m), smul_zero, smul_zero, smul_zero]
      · have hnotiff : ¬ (x0 ∈ m.1 ↔ x2 ∈ m.2) := fun h => hkill m hm hsurv h1m h
        have h100 := hsurv.2.1
        have h0n : x0 ∉ m.1 := by
          intro h0; have h2n : x2 ∉ m.2 := fun h2 => hnotiff ⟨fun _ => h2, fun _ => h0⟩
          exact h100 ⟨h0, h1m, h2n⟩
        have h2m : x2 ∈ m.2 := by
          by_contra h2n; exact hnotiff ⟨fun h => absurd h h0n, fun h => absurd h h2n⟩
        have hwh : wHolX3 (insert x2 m.1) (m.2.erase x0) = 1 := by
          unfold wHolX3
          simp [show x0 ≠ x2 by decide, show x2 ≠ x0 by decide, h0n, h2m]
        rw [hwh]; norm_num
    · rw [homotopyX3_zero, del_zero]
  · rw [del_zero, homotopyX3_zero, del_zero]

private lemma x3ModeDiff_zero_eq_extDeriv (α : BidegForm 3) :
    x3ModeDiff 0 0 α = extDeriv dGenX3 α := by
  unfold x3ModeDiff twistedExtDeriv; simp [wedge_zero_left]

private lemma hasRankD2_V00_01 : HasRankD2 (x3ModeDiff 0 0) 0 1 1 := by
  let v0 : BidegForm 3 := gen10 x0 - gen01 x2
  have hv0_filt : InHodgeFilt 0 (0 + 1) v0 := by
    rw [zero_add, inHodgeFilt_zero_iff]
    exact isTotDeg_sub (isTotDeg_gen10 x0) (isTotDeg_gen01 x2)
  have hdv0 : x3ModeDiff 0 0 v0 = mon {x0, x1} ∅ := by
    rw [x3ModeDiff_zero_eq_extDeriv]; dsimp only [v0]
    rw [extDeriv_sub, extDeriv_gen10, extDeriv_gen01, dGenX3_0, dGenX3_2, conjForm_neg, conjForm_mon]
    simp
  have hdv0_filt : InHodgeFilt 2 (0 + 1 + 1) (x3ModeDiff 0 0 v0) := by
    rw [hdv0]; simpa using (isBideg_mon (I := {x0, x1}) (K := ∅) (p := 2) (q := 0) (by decide) rfl).inHodgeFilt le_rfl
  refine ⟨fun _ => v0, fun _ => ⟨hv0_filt, hdv0_filt⟩, ?_, ?_⟩
  · intro c ⟨η, γ, hη, hγ, hEq⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hdv0,
      x3ModeDiff_zero_eq_extDeriv] at hEq
    have hγ0 : γ = 0 := by
      ext b; rw [Finsupp.zero_apply]; by_contra hnz
      obtain ⟨hp, htot⟩ := hγ b (Finsupp.mem_support_iff.mpr hnz); omega
    rw [hγ0, add_zero] at hEq
    have hη_exp : η = η ({x0}, ∅) • gen10 x0 + η ({x1}, ∅) • gen10 x1 + η ({x2}, ∅) • gen10 x2 := by
      ext ⟨I, K⟩
      by_cases hmem : (I, K) ∈ η.support
      · obtain ⟨hp, htot⟩ := hη (I, K) hmem
        dsimp only at hp htot
        have hI1 : I.card = 1 := by omega
        have hK0 : K = ∅ := Finset.card_eq_zero.mp (by omega)
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hI1; subst hK0
        fin_cases a <;> simp [x0, x1, x2, gen10, Finsupp.add_apply, Finsupp.smul_apply, mon_apply]
      · have h0 := Finsupp.notMem_support_iff.mp hmem
        rw [h0]; simp only [Finsupp.add_apply, Finsupp.smul_apply, gen10, mon_apply, smul_eq_mul]
        have hz : ∀ a : Fin 3, η ({a}, ∅) * (if ({a}, ∅) = (I, K) then 1 else 0) = 0 := fun a => by
          split_ifs with h; · rw [h, h0, zero_mul]
          · ring
        rw [hz, hz, hz]; ring
    rw [hη_exp, extDeriv_add, extDeriv_add, extDeriv_smul, extDeriv_smul, extDeriv_smul,
        extDeriv_gen10, extDeriv_gen10, extDeriv_gen10, dGenX3_0, dGenX3_1, dGenX3_2] at hEq
    have h1 := congrArg (fun f : BidegForm 3 => f ({x1}, {x2})) hEq
    have h2 := congrArg (fun f : BidegForm 3 => f ({x0, x1}, ∅)) hEq
    simp [x0, x1, x2, mon_apply] at h1 h2
    ext j; fin_cases j; change c 0 = 0; linear_combination h2 - h1
  · intro x hx hdx
    have hdx_eq : x3ModeDiff 0 0 x = (x3ModeDiff 0 0 x) ({x0, x1}, ∅) • mon {x0, x1} ∅ := by
      have h20 : ∀ (y : BidegForm 3), IsTotDeg 1 y →
          bidegProj 2 0 (extDeriv dGenX3 y) = y ({x0}, ∅) • mon {x0, x1} ∅ := by
        intro y hy
        have hy_exp : y = y ({x0}, ∅) • gen10 x0 + y ({x1}, ∅) • gen10 x1 + y ({x2}, ∅) • gen10 x2 +
            y (∅, {x0}) • gen01 x0 + y (∅, {x1}) • gen01 x1 + y (∅, {x2}) • gen01 x2 := by
          ext ⟨I, K⟩
          by_cases hmem : (I, K) ∈ y.support
          · have htot := hy (I, K) hmem
            dsimp only at htot
            by_cases hI : I.card = 1
            · have hK : K = ∅ := Finset.card_eq_zero.mp (by omega)
              obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hI; subst hK
              fin_cases a <;> simp [x0, x1, x2, gen10, gen01, Finsupp.add_apply, Finsupp.smul_apply, mon_apply]
            · have hI0 : I = ∅ := Finset.card_eq_zero.mp (by omega)
              have hK1 : K.card = 1 := by omega
              obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hK1; subst hI0
              fin_cases b <;> simp [x0, x1, x2, gen10, gen01, Finsupp.add_apply, Finsupp.smul_apply, mon_apply]
          · have h0 := Finsupp.notMem_support_iff.mp hmem
            rw [h0]; simp only [Finsupp.add_apply, Finsupp.smul_apply, gen10, gen01, mon_apply, smul_eq_mul]
            have hz1 : ∀ a : Fin 3, y ({a}, ∅) * (if ({a}, ∅) = (I, K) then 1 else 0) = 0 := fun a => by
              split_ifs with h; · rw [h, h0, zero_mul]
              · ring
            have hz2 : ∀ b : Fin 3, y (∅, {b}) * (if (∅, {b}) = (I, K) then 1 else 0) = 0 := fun b => by
              split_ifs with h; · rw [h, h0, zero_mul]
              · ring
            rw [hz1, hz1, hz1, hz2, hz2, hz2]; ring
        conv_lhs => rw [hy_exp]
        simp only [extDeriv_add, extDeriv_smul, extDeriv_gen10, extDeriv_gen01,
          dGenX3_0, dGenX3_1, dGenX3_2, conjForm_add, conjForm_neg, conjForm_zero, conjForm_mon,
          bidegProj_add, bidegProj_smul, bidegProj_neg, bidegProj_zero, bidegProj_mon]
        simp [x0, x1, x2]
      have hdx_b : IsBideg 2 0 (x3ModeDiff 0 0 x) := fun b hb => by
        obtain ⟨hp, htot⟩ := hdx b hb; exact ⟨by omega, by omega⟩
      have h1 := h20 x (by simpa using hx.isTotDeg)
      rw [← x3ModeDiff_zero_eq_extDeriv, bidegProj_of_isBideg hdx_b] at h1
      have h2 := congrArg (fun f : BidegForm 3 => f ({x0, x1}, ∅)) h1
      simp [mon_apply] at h2; rw [h2]; exact h1
    refine ⟨fun _ => (x3ModeDiff 0 0 x) ({x0, x1}, ∅), 0, 0,
      inHodgeFilt_zero, inHodgeFilt_zero, ?_⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hdv0,
      (x3ModeDiff_isLinear 0 0).2.2, add_zero]
    conv_lhs => arg 1; rw [hdx_eq]
    rw [sub_self]

private lemma hasRankD2_V00_02 : HasRankD2 (x3ModeDiff 0 0) 0 2 1 := by
  let v1 : BidegForm 3 := wedge (gen10 x0 - gen01 x2) (gen01 x1)
  have hv1_filt : InHodgeFilt 0 (0 + 2) v1 := by
    rw [zero_add, inHodgeFilt_zero_iff]
    exact isTotDeg_wedge (isTotDeg_sub (isTotDeg_gen10 x0) (isTotDeg_gen01 x2)) (isTotDeg_gen01 x1)
  have hdv1 : x3ModeDiff 0 0 v1 = mon {x0, x1} {x1} := by
    rw [x3ModeDiff_zero_eq_extDeriv]; dsimp only [v1]
    rw [extDeriv_wedge (isTotDeg_two_of_isIntegrable dGenX3_isIntegrable)
        (isTotDeg_sub (isTotDeg_gen10 x0) (isTotDeg_gen01 x2))]
    have hd1 : extDeriv dGenX3 (gen01 x1) = 0 := by rw [extDeriv_gen01, dGenX3_1, conjForm_zero]
    have hd0 : extDeriv dGenX3 (gen10 x0 - gen01 x2) = mon {x0, x1} ∅ := by
      rw [extDeriv_sub, extDeriv_gen10, extDeriv_gen01, dGenX3_0, dGenX3_2, conjForm_neg, conjForm_mon]
      simp
    rw [hd1, hd0, wedge_zero_right, smul_zero, add_zero, gen01, wedge_mon, wedgeBasis_eq_smul_mon]
    simp [wedgeSign_empty_left, wedgeSign_empty_right]
  have hdv1_filt : InHodgeFilt 2 (0 + 2 + 1) (x3ModeDiff 0 0 v1) := by
    rw [hdv1]; exact (isBideg_mon (I := {x0, x1}) (K := {x1}) (by decide) rfl).inHodgeFilt le_rfl
  refine ⟨fun _ => v1, fun _ => ⟨hv1_filt, hdv1_filt⟩, ?_, ?_⟩
  · -- Nonvanishing: `c • mon {0, 1} {1} = d η + γ` (`η ∈ F^1_2`, `γ ∈ Λ^{3,0}`) forces `c = 0`!
    intro c ⟨η, γ, hη, hγ, hEq⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hdv1] at hEq
    set η20 := bidegProj 2 0 η
    set η11 := bidegProj 1 1 η
    have hη_split : η = η20 + η11 := by
      have h := eq_sum_bidegProj_of_inHodgeFilt (by simpa using hη)
      have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hIcc, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton] at h
      simpa [η20, η11, add_comm] using h
    have hγ_b : IsBideg 3 0 γ := fun b hb => by
      obtain ⟨hp, htot⟩ := hγ b hb; exact ⟨by omega, by omega⟩
    have h21 : delBar (x3ModeDiff 0 0) η20 + del (x3ModeDiff 0 0) η11 = c 0 • mon {x0, x1} {x1} := by
      have hp := congrArg (bidegProj 2 1) hEq
      rw [hη_split, (x3ModeDiff_isLinear 0 0).1, ← x3ModeDiff_split 0 0 η20,
          ← x3ModeDiff_split 0 0 η11, bidegProj_add, bidegProj_add, bidegProj_add, bidegProj_add,
          bidegProj_smul, bidegProj_mon] at hp
      rw [bidegProj_eq_zero_of_isBideg_ne (isBideg_del _ (isBideg_bidegProj η)) (Or.inl (by omega)),
          bidegProj_of_isBideg (isBideg_delBar _ (isBideg_bidegProj η)),
          bidegProj_of_isBideg (isBideg_del _ (isBideg_bidegProj η)),
          bidegProj_eq_zero_of_isBideg_ne (isBideg_delBar _ (isBideg_bidegProj η)) (Or.inl (by omega)),
          bidegProj_eq_zero_of_isBideg_ne hγ_b (Or.inl (by omega))] at hp
      simpa using hp.symm
    have h12 : delBar (x3ModeDiff 0 0) η11 = 0 := by
      have hp := congrArg (bidegProj 1 2) hEq
      rw [hη_split, (x3ModeDiff_isLinear 0 0).1, ← x3ModeDiff_split 0 0 η20,
          ← x3ModeDiff_split 0 0 η11, bidegProj_add, bidegProj_add, bidegProj_add, bidegProj_add,
          bidegProj_smul, bidegProj_mon] at hp
      rw [bidegProj_eq_zero_of_isBideg_ne (isBideg_del _ (isBideg_bidegProj η)) (Or.inl (by omega)),
          bidegProj_eq_zero_of_isBideg_ne (isBideg_delBar _ (isBideg_bidegProj η)) (Or.inl (by omega)),
          bidegProj_eq_zero_of_isBideg_ne (isBideg_del _ (isBideg_bidegProj η)) (Or.inl (by omega)),
          bidegProj_of_isBideg (isBideg_delBar _ (isBideg_bidegProj η)),
          bidegProj_eq_zero_of_isBideg_ne hγ_b (Or.inl (by omega))] at hp
      simpa using hp.symm
    have hη20_at : (delBar (x3ModeDiff 0 0) η20) ({x0, x1}, {x1}) = 0 := by
      rw [form_eq_sum_mon η20, delBar_sum, Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero; intro m hm
      rw [delBar_smul, delBar_x3ModeDiff_mon, Finsupp.smul_apply]
      have hdb : (lambdaX3 0 0 (wBarX3 m.1 m.2) • wedge (gen01 x1) (mon m.1 m.2) + delBarPPMon m.1 m.2)
          ({x0, x1}, {x1}) = 0 := by
        rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        have h1 : lambdaX3 0 0 (wBarX3 m.1 m.2) * (wedge (gen01 x1) (mon m.1 m.2)) ({x0, x1}, {x1}) = 0 := by
          by_cases h1K : x1 ∈ m.2
          · rw [wedge_gen01_mon_of_mem h1K, Finsupp.zero_apply, mul_zero]
          · rw [wedge_gen01_mon_of_notMem h1K, Finsupp.smul_apply, mon_apply]
            split_ifs with hEq'
            · have hI : m.1 = {x0, x1} := (Prod.mk.inj hEq').1
              have hK : m.2 = ∅ := by
                have h := congrArg (fun X => X.erase x1) (Prod.mk.inj hEq').2
                rw [Finset.erase_insert h1K] at h; simpa using h
              have hw : wBarX3 m.1 m.2 = 0 := by rw [hI, hK]; decide
              unfold lambdaX3 c2X3; rw [hw]; simp
            · simp
        have h2 : (delBarPPMon m.1 m.2) ({x0, x1}, {x1}) = 0 := by
          unfold delBarPPMon; split_ifs
          · rw [Finsupp.smul_apply, mon_apply]
            have hne : ¬ (insert x1 (m.1.erase x0), insert x2 m.2) = ({x0, x1}, {x1}) := fun h => by
              have : x2 ∈ ({x1} : Finset (Fin 3)) := (Prod.mk.inj h).2 ▸ Finset.mem_insert_self x2 m.2
              simp [x1, x2] at this
            simp [hne]
          · rfl
        rw [h1, h2, add_zero]
      rw [hdb, smul_zero]
    have hη11_del : (del (x3ModeDiff 0 0) η11) ({x0, x1}, {x1}) = η11 ({x0}, {x1}) := by
      conv_lhs => rw [form_eq_sum_mon η11, del_sum, Finsupp.finsetSum_apply]
      have hterm : ∀ m ∈ η11.support,
          (del (x3ModeDiff 0 0) (η11 m • mon m.1 m.2)) ({x0, x1}, {x1}) =
          if m = ({x0}, {x1}) then η11 ({x0}, {x1}) else 0 := by
        intro m hm
        obtain ⟨hI1, hK1⟩ := isBideg_bidegProj (p := 1) (q := 1) η m hm
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hI1
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hK1
        have hmEq : m = ({a}, {b}) := Prod.ext ha hb; rw [hmEq]
        rw [del_smul, del_x3ModeDiff_zero_mon, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.smul_apply]
        fin_cases a <;> fin_cases b <;>
          simp [x0, x1, x2, wHolX3, delPPMon, wedge_gen10_mon_of_mem, wedge_gen10_mon_of_notMem,
            posIn, mon_apply,
            show ({x1, x2} : Finset (Fin 3)) ≠ {x0, x1} by decide,
            show ({x2, x1} : Finset (Fin 3)) ≠ {x0, x1} by decide,
            show ({x2, x0} : Finset (Fin 3)) ≠ {x0, x1} by decide,
            show ({x1, x0} : Finset (Fin 3)) = {x0, x1} by decide,
            show ({x ∈ ({0} : Finset (Fin 3)) | x = 0}).card = 1 by decide]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hmem : ({x0}, {x1}) ∈ η11.support
      · simp [hmem]
      · simp [hmem, Finsupp.notMem_support_iff.mp hmem]
    have hη11_delBar : (delBar (x3ModeDiff 0 0) η11) ({x1}, {x1, x2}) = -η11 ({x0}, {x1}) := by
      conv_lhs => rw [form_eq_sum_mon η11, delBar_sum, Finsupp.finsetSum_apply]
      have hterm : ∀ m ∈ η11.support,
          (delBar (x3ModeDiff 0 0) (η11 m • mon m.1 m.2)) ({x1}, {x1, x2}) =
          if m = ({x0}, {x1}) then -η11 ({x0}, {x1}) else 0 := by
        intro m hm
        obtain ⟨hI1, hK1⟩ := isBideg_bidegProj (p := 1) (q := 1) η m hm
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hI1
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hK1
        have hmEq : m = ({a}, {b}) := Prod.ext ha hb; rw [hmEq]
        rw [delBar_smul, delBar_x3ModeDiff_mon, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.smul_apply]
        fin_cases a <;> fin_cases b <;>
          simp [x0, x1, x2, wBarX3, lambdaX3, c2X3, delBarPPMon, wedge_gen01_mon_of_mem,
            wedge_gen01_mon_of_notMem, posIn, mon_apply,
            show ({x2, x0} : Finset (Fin 3)) ≠ {x1, x2} by decide,
            show ({x1, x0} : Finset (Fin 3)) ≠ {x1, x2} by decide,
            show ({x2, x1} : Finset (Fin 3)) = {x1, x2} by decide]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hmem : ({x0}, {x1}) ∈ η11.support
      · simp [hmem]
      · simp [hmem, Finsupp.notMem_support_iff.mp hmem]
    have hc1 := congrArg (fun f : BidegForm 3 => f ({x0, x1}, {x1})) h21
    rw [Finsupp.add_apply, hη20_at, zero_add, hη11_del, Finsupp.smul_apply, mon_apply_self,
        smul_eq_mul, mul_one] at hc1
    have hc2 := congrArg (fun f : BidegForm 3 => f ({x1}, {x1, x2})) h12
    rw [hη11_delBar, Finsupp.zero_apply] at hc2
    ext j; fin_cases j; change c 0 = 0; linear_combination -hc1 - hc2
  · intro x hx hdx
    let d := x3ModeDiff 0 0
    let z := bidegProj 2 1 (d x)
    have hz_b : IsBideg 2 1 z := isBideg_bidegProj _
    have hdb_z : delBar d z = 0 := by
      have hsq := x3ModeDiff_sq_zero 0 0 x
      have hdx_sum : x3ModeDiff 0 0 x = bidegProj 3 0 (x3ModeDiff 0 0 x) + z := by
        have h := eq_sum_bidegProj_of_inHodgeFilt hdx
        have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
        rw [hIcc, Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton] at h
        simpa [z, d, add_comm] using h
      have hp := congrArg (bidegProj 2 2) hsq
      rw [hdx_sum, (x3ModeDiff_isLinear 0 0).1, ← x3ModeDiff_split 0 0 (bidegProj 3 0 (x3ModeDiff 0 0 x)),
          ← x3ModeDiff_split 0 0 z, bidegProj_add, bidegProj_add, bidegProj_add, bidegProj_zero] at hp
      rw [bidegProj_eq_zero_of_isBideg_ne (isBideg_del (x3ModeDiff 0 0) (isBideg_bidegProj _)) (Or.inl (by omega)),
          bidegProj_eq_zero_of_isBideg_ne (isBideg_delBar (x3ModeDiff 0 0) (isBideg_bidegProj _)) (Or.inl (by omega)),
          bidegProj_eq_zero_of_isBideg_ne (isBideg_del (x3ModeDiff 0 0) hz_b) (Or.inl (by omega)),
          bidegProj_of_isBideg (isBideg_delBar (x3ModeDiff 0 0) hz_b)] at hp
      simpa [d] using hp
    -- `(d x) ({1, 2}, {0}) = 0` identically for ANY `x` of total degree 2!
    have h120_zero : z ({x1, x2}, {x0}) = 0 := by
      rw [show z = bidegProj 2 1 (d x) from rfl, bidegProj_apply]
      simp only [show ({x1, x2} : Finset (Fin 3)).card = 2 by decide, Finset.card_singleton,
        and_self, ↓reduceIte]
      rw [show d x = extDeriv dGenX3 x from x3ModeDiff_zero_eq_extDeriv x,
          form_eq_sum_mon x, extDeriv_sum, Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero; intro m _
      rw [extDeriv_smul, Finsupp.smul_apply]
      suffices h0 : (extDeriv dGenX3 (mon m.1 m.2)) ({x1, x2}, {x0}) = 0 by rw [h0, smul_zero]
      rw [← x3ModeDiff_zero_eq_extDeriv, ← x3ModeDiff_split 0 0 (mon m.1 m.2), Finsupp.add_apply,
          del_x3ModeDiff_zero_mon, delBar_x3ModeDiff_mon]
      have h1 : (((wHolX3 m.1 m.2 : ℂ) + ((0 : ℤ) : ℂ) / 2) • wedge (gen10 x1) (mon m.1 m.2) +
          delPPMon m.1 m.2) ({x1, x2}, {x0}) = 0 := by
        rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        have ha : ((wHolX3 m.1 m.2 : ℂ) + ((0 : ℤ) : ℂ) / 2) *
            (wedge (gen10 x1) (mon m.1 m.2)) ({x1, x2}, {x0}) = 0 := by
          by_cases h1I : x1 ∈ m.1
          · rw [wedge_gen10_mon_of_mem h1I, Finsupp.zero_apply, mul_zero]
          · rw [wedge_gen10_mon_of_notMem h1I, Finsupp.smul_apply, mon_apply]
            split_ifs with hEq
            · have h2m : m.1 = {x2} := by
                have h := congrArg (fun X => X.erase x1) (Prod.mk.inj hEq).1
                rw [Finset.erase_insert h1I] at h
                have he : ({x1, x2} : Finset (Fin 3)).erase x1 = {x2} := by decide
                rwa [he] at h
              have h0m : m.2 = {x0} := (Prod.mk.inj hEq).2
              have hwh : wHolX3 m.1 m.2 = 0 := by rw [h2m, h0m]; decide
              rw [hwh]; simp
            · simp
        have hb : delPPMon m.1 m.2 ({x1, x2}, {x0}) = 0 := by
          unfold delPPMon; split_ifs
          · rw [Finsupp.smul_apply, mon_apply]
            have hne : ¬ (insert x2 m.1, insert x1 (m.2.erase x0)) = ({x1, x2}, {x0}) := fun h => by
              have : x1 ∈ ({x0} : Finset (Fin 3)) := (Prod.mk.inj h).2 ▸ Finset.mem_insert_self x1 _
              simp [x0, x1] at this
            simp [hne]
          · rfl
        rw [ha, hb, add_zero]
      have h2 : (lambdaX3 0 0 (wBarX3 m.1 m.2) • wedge (gen01 x1) (mon m.1 m.2) +
          delBarPPMon m.1 m.2) ({x1, x2}, {x0}) = 0 := by
        rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        have ha : lambdaX3 0 0 (wBarX3 m.1 m.2) * (wedge (gen01 x1) (mon m.1 m.2)) ({x1, x2}, {x0}) = 0 := by
          by_cases h1K : x1 ∈ m.2
          · rw [wedge_gen01_mon_of_mem h1K, Finsupp.zero_apply, mul_zero]
          · rw [wedge_gen01_mon_of_notMem h1K, Finsupp.smul_apply, mon_apply]
            have hne : ¬ (m.1, insert x1 m.2) = ({x1, x2}, {x0}) := fun h => by
              have : x1 ∈ ({x0} : Finset (Fin 3)) := (Prod.mk.inj h).2 ▸ Finset.mem_insert_self x1 _
              simp [x0, x1] at this
            simp [hne]
        have hb : delBarPPMon m.1 m.2 ({x1, x2}, {x0}) = 0 := by
          unfold delBarPPMon; split_ifs
          · rw [Finsupp.smul_apply, mon_apply]
            have hne : ¬ (insert x1 (m.1.erase x0), insert x2 m.2) = ({x1, x2}, {x0}) := fun h => by
              have : x2 ∈ ({x0} : Finset (Fin 3)) := (Prod.mk.inj h).2 ▸ Finset.mem_insert_self x2 _
              simp [x0, x2] at this
            simp [hne]
          · rfl
        rw [ha, hb, add_zero]
      rw [h1, h2, add_zero]
    -- `(d x) ({0, 1}, {2}) = 0` identically for ANY `x` as well!
    have h012_zero : z ({x0, x1}, {x2}) = 0 := by
      rw [show z = bidegProj 2 1 (d x) from rfl, bidegProj_apply]
      simp only [show ({x0, x1} : Finset (Fin 3)).card = 2 by decide, Finset.card_singleton,
        and_self, ↓reduceIte]
      rw [show d x = extDeriv dGenX3 x from x3ModeDiff_zero_eq_extDeriv x,
          form_eq_sum_mon x, extDeriv_sum, Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero; intro m _
      rw [extDeriv_smul, Finsupp.smul_apply]
      suffices h0 : (extDeriv dGenX3 (mon m.1 m.2)) ({x0, x1}, {x2}) = 0 by rw [h0, smul_zero]
      rw [← x3ModeDiff_zero_eq_extDeriv, ← x3ModeDiff_split 0 0 (mon m.1 m.2), Finsupp.add_apply,
          del_x3ModeDiff_zero_mon, delBar_x3ModeDiff_mon]
      have h1 : (((wHolX3 m.1 m.2 : ℂ) + ((0 : ℤ) : ℂ) / 2) • wedge (gen10 x1) (mon m.1 m.2) +
          delPPMon m.1 m.2) ({x0, x1}, {x2}) = 0 := by
        rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        have ha : ((wHolX3 m.1 m.2 : ℂ) + ((0 : ℤ) : ℂ) / 2) *
            (wedge (gen10 x1) (mon m.1 m.2)) ({x0, x1}, {x2}) = 0 := by
          by_cases h1I : x1 ∈ m.1
          · rw [wedge_gen10_mon_of_mem h1I, Finsupp.zero_apply, mul_zero]
          · rw [wedge_gen10_mon_of_notMem h1I, Finsupp.smul_apply, mon_apply]
            split_ifs with hEq
            · have h0m : m.1 = {x0} := by
                have h := congrArg (fun X => X.erase x1) (Prod.mk.inj hEq).1
                rw [Finset.erase_insert h1I] at h
                have he : ({x0, x1} : Finset (Fin 3)).erase x1 = {x0} := by decide
                rwa [he] at h
              have h2m : m.2 = {x2} := (Prod.mk.inj hEq).2
              have hwh : wHolX3 m.1 m.2 = 0 := by rw [h0m, h2m]; decide
              rw [hwh]; simp
            · simp
        have hb : delPPMon m.1 m.2 ({x0, x1}, {x2}) = 0 := by
          unfold delPPMon; split_ifs
          · rw [Finsupp.smul_apply, mon_apply]
            have hne : ¬ (insert x2 m.1, insert x1 (m.2.erase x0)) = ({x0, x1}, {x2}) := fun h => by
              have : x1 ∈ ({x2} : Finset (Fin 3)) := (Prod.mk.inj h).2 ▸ Finset.mem_insert_self x1 _
              simp [x1, x2] at this
            simp [hne]
          · rfl
        rw [ha, hb, add_zero]
      have h2 : (lambdaX3 0 0 (wBarX3 m.1 m.2) • wedge (gen01 x1) (mon m.1 m.2) +
          delBarPPMon m.1 m.2) ({x0, x1}, {x2}) = 0 := by
        rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        have ha : lambdaX3 0 0 (wBarX3 m.1 m.2) * (wedge (gen01 x1) (mon m.1 m.2)) ({x0, x1}, {x2}) = 0 := by
          by_cases h1K : x1 ∈ m.2
          · rw [wedge_gen01_mon_of_mem h1K, Finsupp.zero_apply, mul_zero]
          · rw [wedge_gen01_mon_of_notMem h1K, Finsupp.smul_apply, mon_apply]
            have hne : ¬ (m.1, insert x1 m.2) = ({x0, x1}, {x2}) := fun h => by
              have : x1 ∈ ({x2} : Finset (Fin 3)) := (Prod.mk.inj h).2 ▸ Finset.mem_insert_self x1 _
              simp [x1, x2] at this
            simp [hne]
        have hb : delBarPPMon m.1 m.2 ({x0, x1}, {x2}) = 0 := by
          unfold delBarPPMon; split_ifs
          · rw [Finsupp.smul_apply, mon_apply]
            have hne : ¬ (insert x1 (m.1.erase x0), insert x2 m.2) = ({x0, x1}, {x2}) := fun h => by
              have : x0 ∈ insert x1 (m.1.erase x0) := (Prod.mk.inj h).1.symm ▸ Finset.mem_insert_self x0 _
              simp [x0, x1] at this
            simp [hne]
          · rfl
        rw [ha, hb, add_zero]
      rw [h1, h2, add_zero]
    -- Expand `projX3 0 0 z = z ({x0, x1}, {x1}) • mon {x0, x1} {x1}`!
    have hPz_exp : projX3 0 0 z = z ({x0, x1}, {x1}) • mon {x0, x1} {x1} := by
      have hall : ∀ m : BidegBasis 3, m.1.card = 2 → m.2.card = 1 → isSurvivingX3 0 m →
          m = ({x0, x1}, {x1}) ∨ m = ({x0, x1}, {x2}) ∨ m = ({x1, x2}, {x0}) := by decide
      ext m
      unfold projX3; rw [Finsupp.finsetSum_apply, Finsupp.smul_apply]
      by_cases hmem : m ∈ z.support
      · obtain ⟨hI2, hK1⟩ := hz_b m hmem
        rw [Finset.sum_eq_single m]
        · unfold projX3Mon
          by_cases hs : isSurvivingX3 0 m
          · simp only [hs, true_and, ↓reduceIte, Finsupp.smul_apply, smul_eq_mul]
            rcases hall m hI2 hK1 hs with rfl | rfl | rfl
            · simp [mon_apply]
            · rw [h012_zero]; simp [mon_apply, show ({x1} : Finset (Fin 3)) ≠ {x2} by decide]
            · rw [h120_zero]; simp [mon_apply, show ({x0, x1} : Finset (Fin 3)) ≠ {x1, x2} by decide]
          · simp only [hs, and_false, ↓reduceIte, smul_zero, Finsupp.zero_apply]
            have hne1 : ({x0, x1}, {x1}) ≠ m := fun h => hs (h ▸ (by decide : isSurvivingX3 0 ({x0, x1}, {x1})))
            simp [mon_apply, hne1]
        · intro m' _ hne; unfold projX3Mon; split_ifs
          · rw [Finsupp.smul_apply, mon_apply]; simp [hne]
          · simp
        · intro h; exact absurd hmem h
      · have h0 := Finsupp.notMem_support_iff.mp hmem
        have hl : (z.support.sum fun m' => (z m' • projX3Mon 0 0 m'.1 m'.2) m) = 0 :=
          Finset.sum_eq_zero fun m' hm' => by
            unfold projX3Mon; split_ifs
            · rw [Finsupp.smul_apply, mon_apply]
              have hne : m' ≠ m := fun h => hmem (h ▸ hm')
              simp [hne]
            · simp
        rw [hl, mon_apply]; split_ifs with h
        · rw [h, h0]; simp
        · simp
    let η : BidegForm 3 := homotopyX3 0 0 z
    have hη_b : IsBideg 2 0 η := isBideg_homotopyX3 0 0 (by omega) hz_b
    have hη_filt : InHodgeFilt (0 + 1) (0 + 2) η := by
      simpa using hη_b.inHodgeFilt (show 1 ≤ 2 by omega)
    have hdb_η : delBar d η = z - z ({x0, x1}, {x1}) • mon {x0, x1} {x1} := by
      have h := (x3_homotopy_identities 0 0).1 z
      rw [hdb_z, homotopyX3_zero, add_zero, hPz_exp] at h; exact h
    have hdx_sum : d x = bidegProj 3 0 (d x) + z := by
      have h := eq_sum_bidegProj_of_inHodgeFilt hdx
      have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
      rw [hIcc, Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton] at h
      simpa [z, add_comm] using h
    refine ⟨fun _ => z ({x0, x1}, {x1}), η, bidegProj 3 0 (d x) - del d η, hη_filt, ?_, ?_⟩
    · have h1 : IsBideg 3 0 (bidegProj 3 0 (d x)) := isBideg_bidegProj _
      have h2 : IsBideg 3 0 (del d η) := isBideg_del d hη_b
      simpa using (isBideg_sub h1 h2).inHodgeFilt le_rfl
    · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hdv1]
      dsimp only [d] at hdb_η hdx_sum ⊢
      conv_lhs => arg 1; rw [hdx_sum]
      conv_rhs => arg 1; rw [← x3ModeDiff_split 0 0 η, hdb_η]
      abel

/-! ### Part 6: Master Assembly of `thm_2_dim3_universal_ring_proof` -/

/-- **Theorem 2 (`thm:dim3-universal-ring`):** Full verification of the `3`-dimensional
Beltrami-twisted solvmanifold `X_3`. -/
theorem thm_2_dim3_universal_ring_proof :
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
    HasRankD2 (x3ModeDiff 0 0) 0 2 1 := by
  refine ⟨dGenX3_isIntegrable, diophantine_golden_bound, ?_, ?_, ?_, hasRankD2_V00_01, hasRankD2_V00_02⟩
  · intro a b hab p q
    have h := hasDimE1_from_homotopy a b p.val q.val
    have hzero : (if a = 0 then (survivingSetX3 b p.val q.val).card else 0) = 0 := by
      split_ifs with ha0
      · rcases hab with ha | ⟨hb0, hb2, hbm2⟩
        · exact absurd ha0 ha
        · unfold survivingSetX3; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro m _ ⟨_, _, hsurv⟩
          have hw := wBarX3_values m.1 m.2
          have hbEq := hsurv.1
          omega
      · rfl
    rwa [hzero] at h
  · intro p q
    refine ⟨(survivingSetX3 0 p.val q.val).card, (survivingSetX3 2 p.val q.val).card,
      (survivingSetX3 (-2) p.val q.val).card, ?_, ?_, ?_, survivingSetX3_sum_table p q⟩
    · simpa using hasDimE1_from_homotopy 0 0 p.val q.val
    · simpa using hasDimE1_from_homotopy 0 2 p.val q.val
    · simpa using hasDimE1_from_homotopy 0 (-2) p.val q.val
  · intro p q
    exact ⟨hasRankD2_V02 p q, hasRankD2_V0m2 p q⟩

end StelzigBetti
end
