/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import StelzigBetti.Defs.Constructions
public import StelzigBetti.Proofs.Core.SparseCert
public import StelzigBetti.Proofs.Lane1.AnalyticTools

/-!
# Low-Dimensional Integer Nilmanifolds `Y_4`, `P_5`, `P_6` (Theorems 6.1, 6.2, 6.3, and 4)

Proves:
- General lemma `isUnimodularDGA_of_isNilpotentStep`: every `s`-step nilpotent complex Lie DGA
  is unimodular (`topCoeff (d α) = 0` for all `(2n - 1)`-forms `α`);
- General `ZForm` certificate bridge for integrability, Gaussian-integer structure constants,
  and Pure-Stokes certificates (`isPureStokesCertificate_of_zForm`);
- `thm_6_1_Y4_proof` (Theorem 6.1: 4-step integer nilmanifold `Y_4`, `d_3^{0,3} ≠ 0`);
- `thm_6_2_P5_proof` (Theorem 6.2: 3-step integer nilmanifold `P_5`, Pure-Stokes & `d_4^{0,4} ≠ 0`);
- `thm_6_3_P6_proof` (Theorem 6.3: 3-step integer nilmanifold `P_6`, Appendix A 61+41-term
  Pure-Stokes & `d_5^{0,5} ≠ 0`);
- `thm_4_low_dim_nilmanifolds_proof` (Theorem 4 combined).
-/

@[expose] public section

namespace StelzigBetti

/-! ### Part 1: Every Nilpotent Lie DGA Is Unimodular -/

lemma topCoeff_wedgeBasis_eq_zero_of_not_compl {n : ℕ} {I₁ K₁ I₂ K₂ : Finset (Fin n)}
    (h : ¬ (Disjoint I₁ I₂ ∧ Disjoint K₁ K₂ ∧ I₁ ∪ I₂ = Finset.univ ∧ K₁ ∪ K₂ = Finset.univ)) :
    topCoeff (wedgeBasis I₁ K₁ I₂ K₂) = 0 := by
  unfold topCoeff wedgeBasis
  split_ifs with hdisj
  · rw [Finsupp.single_apply]
    have hne : (I₁ ∪ I₂, K₁ ∪ K₂) ≠ (Finset.univ, Finset.univ) := by
      intro heq
      exact h ⟨hdisj.1, hdisj.2, congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    simp [hne]
  · simp

lemma topCoeff_wedge_mon_eq_zero_of_notMem {n : ℕ} {α : BidegForm n} {I K : Finset (Fin n)}
    (h : ∀ p ∈ α.support, ¬ (Disjoint p.1 I ∧ Disjoint p.2 K ∧
      p.1 ∪ I = Finset.univ ∧ p.2 ∪ K = Finset.univ)) :
    topCoeff (wedge α (mon I K)) = 0 := by
  rw [form_eq_sum_mon α, wedge_sum_left]
  unfold topCoeff
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro p hp
  rw [wedge_smul_left, wedge_mon, Finsupp.smul_apply, smul_eq_mul]
  have hz : topCoeff (wedgeBasis p.1 p.2 I K) = 0 :=
    topCoeff_wedgeBasis_eq_zero_of_not_compl (h p hp)
  unfold topCoeff at hz
  rw [hz, mul_zero]

/-- Any `s`-step nilpotent complex Lie exterior DGA is unimodular. -/
theorem isUnimodularDGA_of_isNilpotentStep {n s : ℕ} {dGen : Fin n → BidegForm n}
    (hNil : IsNilpotentStep s dGen) : IsUnimodularDGA dGen := by
  obtain ⟨filt, _, hfilt⟩ := hNil
  intro α hα
  rw [form_eq_sum_mon α, extDeriv_sum]
  unfold topCoeff
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro p hp
  rw [extDeriv_smul, extDeriv_mon, Finsupp.smul_apply, smul_eq_mul]
  suffices h0 : topCoeff (extDerivBasis dGen p.1 p.2) = 0 by
    unfold topCoeff at h0; rw [h0, mul_zero]
  unfold extDerivBasis topCoeff
  rw [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  have h1 : (p.1.sum fun a => (((-1 : ℤ) ^ posIn a p.1 : ℤ) : ℂ) •
      wedge (dGen a) (mon (p.1.erase a) p.2)) (Finset.univ, Finset.univ) = 0 := by
    rw [Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro a ha
    rw [Finsupp.smul_apply, smul_eq_mul]
    have hz : topCoeff (wedge (dGen a) (mon (p.1.erase a) p.2)) = 0 := by
      apply topCoeff_wedge_mon_eq_zero_of_notMem
      intro q hq ⟨_, _, hunI, _⟩
      have haU : a ∈ q.1 ∪ p.1.erase a := hunI.symm ▸ Finset.mem_univ a
      rcases Finset.mem_union.mp haU with haq | hae
      · exact Nat.lt_irrefl (filt a) ((hfilt a q hq).1 a haq)
      · exact (Finset.notMem_erase a p.1) hae
    unfold topCoeff at hz
    rw [hz, mul_zero]
  have h2 : (p.2.sum fun b => (((-1 : ℤ) ^ (p.1.card + posIn b p.2) : ℤ) : ℂ) •
      wedge (conjForm (dGen b)) (mon p.1 (p.2.erase b))) (Finset.univ, Finset.univ) = 0 := by
    rw [Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro b hb
    rw [Finsupp.smul_apply, smul_eq_mul]
    have hz : topCoeff (wedge (conjForm (dGen b)) (mon p.1 (p.2.erase b))) = 0 := by
      apply topCoeff_wedge_mon_eq_zero_of_notMem
      intro q hq ⟨_, _, _, hunK⟩
      have hbU : b ∈ q.2 ∪ p.2.erase b := hunK.symm ▸ Finset.mem_univ b
      rcases Finset.mem_union.mp hbU with hbq | hbe
      · -- `q ∈ (conjForm (dGen b)).support` implies `(q.2, q.1) ∈ (dGen b).support`
        rw [form_eq_sum_mon (dGen b), conjForm_sum] at hq
        obtain ⟨r, hr, hrm⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hq)
        rw [conjForm_smul, conjForm_mon, smul_smul] at hrm
        have hrm' := Finsupp.support_smul hrm
        rw [support_mon, Finset.mem_singleton] at hrm'
        have hbr : b ∈ r.1 := by rw [← (Prod.mk.inj hrm').2]; exact hbq
        exact Nat.lt_irrefl (filt b) ((hfilt b r hr).1 b hbr)
      · exact (Finset.notMem_erase b p.2) hbe
    unfold topCoeff at hz
    rw [hz, mul_zero]
  rw [← Finsupp.finsetSum_apply, ← Finsupp.finsetSum_apply, h1, h2, add_zero]

/-! ### Part 2: `ZForm` Bridges for Integrability, Gaussian-Int Struct, and Pure-Stokes -/

lemma evalZForm_coeff_int (n : ℕ) (f : ZForm) (b : BidegBasis n) :
    ∃ z : ℤ, evalZForm n f b = (z : ℂ) := by
  induction f with
  | nil => exact ⟨0, by simp [evalZForm]⟩
  | cons t rest ih =>
    rcases t with ⟨mI, mK, c⟩
    obtain ⟨z, hz⟩ := ih
    rw [evalZForm_cons, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, mon_apply, hz]
    by_cases h : (decodeMask n mI, decodeMask n mK) = b
    · exact ⟨c + z, by simp [h]⟩
    · exact ⟨z, by simp [h]⟩

lemma hasGaussianIntStruct_of_zForm {n : ℕ} {dGen : Fin n → BidegForm n} (dGenZ : ℕ → ZForm)
    (heq : ∀ i : Fin n, dGen i = evalZForm n (dGenZ i.val)) :
    HasGaussianIntStruct dGen := by
  intro i b
  rw [heq i]
  obtain ⟨z, hz⟩ := evalZForm_coeff_int n (dGenZ i.val) b
  exact ⟨z, 0, by simp [hz]⟩

/-- Boolean check that every term in `f` has bidegree `(2, 0)` or `(1, 1)`. -/
def zIsIntGen (n : ℕ) (f : ZForm) : Bool :=
  f.all fun t => decide ((popMask n t.1 = 2 ∧ popMask n t.2.1 = 0) ∨
    (popMask n t.1 = 1 ∧ popMask n t.2.1 = 1))

lemma isIntGen_evalZForm {n : ℕ} {f : ZForm} (h : zIsIntGen n f = true) :
    ∀ b ∈ (evalZForm n f).support,
      (b.1.card = 2 ∧ b.2.card = 0) ∨ (b.1.card = 1 ∧ b.2.card = 1) := by
  induction f with
  | nil => intro b hb; simp [evalZForm] at hb
  | cons t rest ih =>
    rcases t with ⟨mI, mK, c⟩
    simp only [zIsIntGen, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    intro b hb
    rw [evalZForm_cons] at hb
    rcases Finset.mem_union.mp (Finsupp.support_add hb) with h1 | h2
    · have h1' := Finsupp.support_smul h1
      rw [support_mon, Finset.mem_singleton] at h1'
      subst h1'
      simpa [popMask_eq_card] using h.1
    · exact ih h.2 b h2

lemma isIntegrableDGA_of_zForm {n : ℕ} {dGen : Fin n → BidegForm n} (dGenZ : ℕ → ZForm)
    (heq : ∀ i : Fin n, dGen i = evalZForm n (dGenZ i.val))
    (hdV : ∀ i : Fin n, zValid n (dGenZ i.val) = true)
    (hBideg : ∀ i : Fin n, zIsIntGen n (dGenZ i.val) = true)
    (hSq : ∀ i : Fin n, zExtDeriv n dGenZ (dGenZ i.val) = []) :
    IsIntegrableDGA dGen := by
  have hfun : dGen = fun i : Fin n => evalZForm n (dGenZ i.val) := funext heq
  rw [hfun]
  constructor
  · intro i; exact isIntGen_evalZForm (hBideg i)
  · intro i
    rw [← evalZForm_zExtDeriv hdV (hdV i), hSq i]
    rfl

lemma isPureStokesCertificate_of_zForm {n : ℕ} {dGen : Fin n → BidegForm n} (dGenZ : ℕ → ZForm)
    (heq : ∀ i : Fin n, dGen i = evalZForm n (dGenZ i.val))
    (hdV : ∀ i : Fin n, zValid n (dGenZ i.val) = true)
    (betaZ psiZ : ZForm)
    (hβV : zValid n betaZ = true)
    (hψV : zValid n psiZ = true)
    (hβF : zInHodgeFilt n 0 (n - 1) betaZ = true)
    (hψF : zInHodgeFilt n 1 n psiZ = true)
    (hdβV : zValid n (zExtDeriv n dGenZ betaZ) = true)
    (hdβB : zIsBideg n (n - 1) 1 (zExtDeriv n dGenZ betaZ) = true)
    (hdψB : zIsBideg n n 1 (zExtDeriv n dGenZ psiZ) = true)
    (hWedgeV : zValid n (zWedge n (zExtDeriv n dGenZ betaZ) psiZ) = true)
    (hTop : zTopCoeff n (zWedge n (zExtDeriv n dGenZ betaZ) psiZ) ≠ 0) :
    IsPureStokesCertificate (extDeriv dGen) (evalZForm n betaZ) (evalZForm n psiZ) := by
  have hfun : dGen = fun i : Fin n => evalZForm n (dGenZ i.val) := funext heq
  rw [hfun]
  refine ⟨inHodgeFilt_evalZForm_of_zInHodgeFilt hβF,
    inHodgeFilt_evalZForm_of_zInHodgeFilt hψF, ?_, ?_, ?_⟩
  · rw [← evalZForm_zExtDeriv hdV hβV]
    exact isBideg_evalZForm_of_zIsBideg hdβB
  · rw [← evalZForm_zExtDeriv hdV hψV]
    exact isBideg_evalZForm_of_zIsBideg hdψB
  · rw [← evalZForm_zExtDeriv hdV hβV, ← evalZForm_zWedge hdβV hψV, evalZForm_topCoeff hWedgeV]
    exact_mod_cast hTop

/-- Check `IsNilpotentStep s` from a filtration `filt : Fin n → ℕ` on a `ZForm` DGA. -/
def zIsNilpGen (n : ℕ) (filt : ℕ → ℕ) (i : ℕ) (f : ZForm) : Bool :=
  f.all fun t =>
    (List.range n).all fun a =>
      (!t.1.testBit a || decide (filt a < filt i)) &&
      (!t.2.1.testBit a || decide (filt a < filt i))

lemma isNilpotentStep_of_zForm {n s : ℕ} {dGen : Fin n → BidegForm n} (dGenZ : ℕ → ZForm)
    (heq : ∀ i : Fin n, dGen i = evalZForm n (dGenZ i.val))
    (filt : ℕ → ℕ)
    (hlt : ∀ i : Fin n, filt i.val < s)
    (hGen : ∀ i : Fin n, zIsNilpGen n filt i.val (dGenZ i.val) = true) :
    IsNilpotentStep s dGen := by
  refine ⟨fun i => filt i.val, hlt, ?_⟩
  intro i b hb
  rw [heq i] at hb
  have hrec : ∀ f : ZForm, zIsNilpGen n filt i.val f = true →
      b ∈ (evalZForm n f).support →
      (∀ a ∈ b.1, filt a.val < filt i.val) ∧ (∀ a ∈ b.2, filt a.val < filt i.val) := by
    intro f
    induction f with
    | nil => intro _ hmem; simp [evalZForm] at hmem
    | cons t rest ih =>
      rcases t with ⟨mI, mK, c⟩
      intro hf hmem
      simp only [zIsNilpGen, List.all_cons, Bool.and_eq_true] at hf
      rw [evalZForm_cons] at hmem
      rcases Finset.mem_union.mp (Finsupp.support_add hmem) with h1 | h2
      · have h1' := Finsupp.support_smul h1
        rw [support_mon, Finset.mem_singleton] at h1'
        subst h1'
        have hall := List.all_eq_true.mp hf.1
        constructor
        · intro a ha
          simp only [decodeMask, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          have hcond := hall a.val (List.mem_range.mpr a.isLt)
          simp only [ha, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hcond
          exact hcond.1
        · intro a ha
          simp only [decodeMask, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          have hcond := hall a.val (List.mem_range.mpr a.isLt)
          simp only [ha, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hcond
          exact hcond.2
      · exact ih hf.2 h2
  exact hrec (dGenZ i.val) (hGen i) hb

/-! ### Part 3: Concrete Helpers for Matching `dGen` with `evalZForm` -/

lemma w10_eq_mon {n : ℕ} {i j : Fin n} (hij : i < j) :
    w10 i j = mon {i, j} ∅ := by
  unfold w10 gen10
  rw [wedge_mon, wedgeBasis_eq_smul_mon]
  have hne : i ≠ j := ne_of_lt hij
  have hdisj : Disjoint ({i} : Finset (Fin n)) {j} := Finset.disjoint_singleton.mpr hne
  have hsign : wedgeSign ({i} : Finset (Fin n)) {j} = 1 := by
    rw [wedgeSign_singleton_left]
    have hp : posIn i ({j} : Finset (Fin n)) = 0 := by
      unfold posIn
      simp [le_of_lt hij]
    simp [hp]
  simp only [hdisj, Finset.disjoint_empty_left, and_self, ↓reduceIte, hsign,
    wedgeSign_empty_left, Finset.card_empty, zero_mul, pow_zero, mul_one, Int.cast_one,
    one_smul, Finset.singleton_union, Finset.empty_union]

lemma w11_eq_mon {n : ℕ} (i j : Fin n) :
    w11 i j = mon {i} {j} := by
  unfold w11 gen10 gen01
  rw [wedge_mon, wedgeBasis_eq_smul_mon]
  simp [wedgeSign_empty_left, wedgeSign_empty_right]

/-! ### Part 4: Theorem 6.1 (`Y_4`, `n = 4`, 4-step integer nilmanifold) -/

/-- `ZForm` representation of `dGenY4` (`n = 4`). -/
def dGenY4Z : ℕ → ZForm
  | 1 => [(1, 1, 1)]
  | 2 => [(3, 0, 1), (2, 1, 2)]
  | 3 => [(5, 0, 1), (4, 1, 3), (2, 2, 1), (1, 4, 1)]
  | _ => []

/-- Scaled pure-integer witness `β` (`10 · β_paper`) for `Y_4`. -/
def betaY4Z : ZForm :=
  [(0, 14, 10), (2, 12, 4), (4, 10, -1), (8, 6, 3), (8, 9, -6),
   (12, 2, 6), (10, 4, 6), (6, 8, 22), (9, 8, -9)]

/-- Pure-integer Pure-Stokes dual witness `ψ ∈ F^1 Λ^4` for `Y_4`. -/
def psiY4Z : ZForm :=
  [(2, 14, -7), (4, 13, -15), (5, 12, -6), (6, 10, -5), (8, 11, 7),
   (9, 10, 12), (10, 6, -9), (10, 9, 4), (11, 8, -3), (14, 2, 12)]

lemma dGenY4_eq_evalZForm (i : Fin 4) : dGenY4 i = evalZForm 4 (dGenY4Z i.val) := by
  fin_cases i
  · rfl
  · simp only [dGenY4, dGenY4Z, evalZForm, w11_eq_mon, Int.cast_one, one_smul, add_zero]
    have h1 : decodeMask 4 1 = {Fin.ofNat 4 0} := by decide
    rw [h1]
  · simp only [dGenY4, dGenY4Z, evalZForm, w10_eq_mon (by decide : Fin.ofNat 4 0 < Fin.ofNat 4 1),
      w11_eq_mon, Int.cast_one, one_smul, Int.cast_ofNat, add_zero]
    have h3 : decodeMask 4 3 = {Fin.ofNat 4 0, Fin.ofNat 4 1} := by decide
    have h0 : decodeMask 4 0 = ∅ := by decide
    have h2 : decodeMask 4 2 = {Fin.ofNat 4 1} := by decide
    have h1 : decodeMask 4 1 = {Fin.ofNat 4 0} := by decide
    rw [h3, h0, h2, h1]
  · simp only [dGenY4, dGenY4Z, evalZForm, w10_eq_mon (by decide : Fin.ofNat 4 0 < Fin.ofNat 4 2),
      w11_eq_mon, Int.cast_one, one_smul, Int.cast_ofNat, add_zero]
    have h1 : decodeMask 4 5 = {Fin.ofNat 4 0, Fin.ofNat 4 2} := by decide
    have h2 : decodeMask 4 0 = ∅ := by decide
    have h3 : decodeMask 4 4 = {Fin.ofNat 4 2} := by decide
    have h4 : decodeMask 4 1 = {Fin.ofNat 4 0} := by decide
    have h5 : decodeMask 4 2 = {Fin.ofNat 4 1} := by decide
    rw [h1, h2, h3, h4, h5]
    abel

theorem thm_6_1_Y4_proof :
    IsIntegrableDGA dGenY4 ∧
    HasGaussianIntStruct dGenY4 ∧
    IsNilpotentStep 4 dGenY4 ∧
    FrolicherDiffNonzeroForm (extDeriv dGenY4) 3 0 3 := by
  have hdV : ∀ i : Fin 4, zValid 4 (dGenY4Z i.val) = true := by decide
  have hInt : IsIntegrableDGA dGenY4 :=
    isIntegrableDGA_of_zForm dGenY4Z dGenY4_eq_evalZForm hdV (by decide) (by decide)
  have hGauss : HasGaussianIntStruct dGenY4 :=
    hasGaussianIntStruct_of_zForm dGenY4Z dGenY4_eq_evalZForm
  have hNil : IsNilpotentStep 4 dGenY4 :=
    isNilpotentStep_of_zForm dGenY4Z dGenY4_eq_evalZForm (fun k => k) (by decide) (by decide)
  have hUni : IsUnimodularDGA dGenY4 := isUnimodularDGA_of_isNilpotentStep hNil
  have hCert : IsPureStokesCertificate (extDeriv dGenY4) (evalZForm 4 betaY4Z) (evalZForm 4 psiY4Z) :=
    isPureStokesCertificate_of_zForm dGenY4Z dGenY4_eq_evalZForm hdV betaY4Z psiY4Z
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  exact ⟨hInt, hGauss, hNil, frolicherDiffNonzero_of_pureStokes (by omega) hInt hUni hCert⟩

/-! ### Part 5: Theorem 6.2 (`P_5`, `n = 5`, 3-step integer nilmanifold) -/

/-- `ZForm` representation of `dGenP5` (`n = 5`). -/
def dGenP5Z : ℕ → ZForm
  | 2 => [(1, 1, 1)]
  | 3 => [(3, 0, 1)]
  | 4 => [(9, 0, 1), (6, 0, 1), (2, 4, 1), (1, 8, 1), (4, 2, 1)]
  | _ => []

/-- Explicit 9-term pure-integer witness `β ∈ Λ^4` for `P_5` (Theorem 6.2). -/
def betaP5Z : ZForm :=
  [(0, 30, 1), (4, 26, -1), (8, 22, 1), (16, 14, -1),
   (20, 10, -2), (17, 18, -1), (12, 18, 1), (24, 6, 1), (28, 2, -2)]

/-- Explicit 12-term pure-integer Pure-Stokes dual `ψ_min ∈ F^1 Λ^5` for `P_5` (Theorem 6.2). -/
def psiP5Z : ZForm :=
  [(8, 29, 2), (20, 14, -2), (18, 21, -1), (17, 22, -2), (12, 25, 2), (6, 28, -1),
   (28, 6, 2), (28, 9, 4), (22, 17, -1), (21, 18, -2), (14, 20, -1), (23, 16, 4)]

lemma dGenP5_eq_evalZForm (i : Fin 5) : dGenP5 i = evalZForm 5 (dGenP5Z i.val) := by
  fin_cases i
  · rfl
  · rfl
  · simp only [dGenP5, dGenP5Z, evalZForm, w11_eq_mon, Int.cast_one, one_smul, add_zero]
    have h1 : decodeMask 5 1 = {Fin.ofNat 5 0} := by decide
    rw [h1]
  · simp only [dGenP5, dGenP5Z, evalZForm, w10_eq_mon (by decide : Fin.ofNat 5 0 < Fin.ofNat 5 1),
      Int.cast_one, one_smul, add_zero]
    have h3 : decodeMask 5 3 = {Fin.ofNat 5 0, Fin.ofNat 5 1} := by decide
    have h0 : decodeMask 5 0 = ∅ := by decide
    rw [h3, h0]
  · simp only [dGenP5, dGenP5Z, evalZForm,
      w10_eq_mon (by decide : Fin.ofNat 5 0 < Fin.ofNat 5 3),
      w10_eq_mon (by decide : Fin.ofNat 5 1 < Fin.ofNat 5 2),
      w11_eq_mon, Int.cast_one, one_smul, add_zero]
    have h9 : decodeMask 5 9 = {Fin.ofNat 5 0, Fin.ofNat 5 3} := by decide
    have h6 : decodeMask 5 6 = {Fin.ofNat 5 1, Fin.ofNat 5 2} := by decide
    have h0 : decodeMask 5 0 = ∅ := by decide
    have h1 : decodeMask 5 1 = {Fin.ofNat 5 0} := by decide
    have h2 : decodeMask 5 2 = {Fin.ofNat 5 1} := by decide
    have h4 : decodeMask 5 4 = {Fin.ofNat 5 2} := by decide
    have h8 : decodeMask 5 8 = {Fin.ofNat 5 3} := by decide
    rw [h9, h6, h0, h1, h2, h4, h8]
    abel

theorem thm_6_2_P5_proof :
    IsIntegrableDGA dGenP5 ∧
    HasGaussianIntStruct dGenP5 ∧
    IsNilpotentStep 3 dGenP5 ∧
    IsUnimodularDGA dGenP5 ∧
    (∃ β ψ : BidegForm 5, IsPureStokesCertificate (extDeriv dGenP5) β ψ) ∧
    FrolicherDiffNonzeroForm (extDeriv dGenP5) 4 0 4 := by
  have hdV : ∀ i : Fin 5, zValid 5 (dGenP5Z i.val) = true := by decide
  have hInt : IsIntegrableDGA dGenP5 :=
    isIntegrableDGA_of_zForm dGenP5Z dGenP5_eq_evalZForm hdV (by decide) (by decide)
  have hGauss : HasGaussianIntStruct dGenP5 :=
    hasGaussianIntStruct_of_zForm dGenP5Z dGenP5_eq_evalZForm
  have hNil : IsNilpotentStep 3 dGenP5 :=
    isNilpotentStep_of_zForm dGenP5Z dGenP5_eq_evalZForm
      (fun k => if k ≤ 1 then 0 else if k ≤ 3 then 1 else 2) (by decide) (by decide)
  have hUni : IsUnimodularDGA dGenP5 := isUnimodularDGA_of_isNilpotentStep hNil
  have hCert : IsPureStokesCertificate (extDeriv dGenP5) (evalZForm 5 betaP5Z) (evalZForm 5 psiP5Z) :=
    isPureStokesCertificate_of_zForm dGenP5Z dGenP5_eq_evalZForm hdV betaP5Z psiP5Z
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  exact ⟨hInt, hGauss, hNil, hUni, ⟨_, _, hCert⟩,
    frolicherDiffNonzero_of_pureStokes (by omega) hInt hUni hCert⟩

/-! ### Part 6: Theorem 6.3 (`P_6`, `n = 6`, 3-step integer nilmanifold, Appendix A) -/

/-- `ZForm` representation of `dGenP6` (`n = 6`). -/
def dGenP6Z : ℕ → ZForm
  | 2 => [(1, 1, 1)]
  | 3 => [(2, 1, 1)]
  | 4 => [(3, 0, 1)]
  | 5 => [(9, 0, 1), (2, 4, -1), (1, 8, 1), (1, 16, 1), (4, 2, 1)]
  | _ => []

/-- Explicit 61-term pure-integer witness `β̃ ∈ Λ^5` for `P_6` (Appendix A). -/
def betaP6Z : ZForm :=
  [(0, 62, 3),
   (32, 30, -1), (32, 43, 8), (8, 46, 4), (16, 46, 5), (32, 51, 3), (8, 54, 3),
   (16, 54, 3), (8, 57, 4), (16, 57, 2), (4, 58, 2), (2, 60, -4),
   (40, 14, 2), (48, 14, 5), (40, 22, 3), (48, 22, 5), (48, 25, 4), (34, 28, -6),
   (48, 35, -5), (24, 38, -1), (24, 41, -6), (34, 41, -2), (12, 42, 4), (33, 42, 5),
   (18, 44, 10), (24, 49, -6), (34, 49, -2), (12, 50, 2), (20, 50, -4), (33, 50, -1),
   (18, 52, 6), (6, 56, 2), (9, 56, 8),
   (56, 6, 5), (56, 9, 4), (42, 12, 4), (50, 12, -10), (44, 18, -2), (50, 20, -10),
   (38, 24, 2), (41, 24, -6), (42, 33, 2), (28, 34, -2), (41, 34, 1), (49, 34, 10),
   (26, 36, 8), (14, 40, 2), (22, 40, -6), (25, 40, 4), (14, 48, 2), (22, 48, 2),
   (25, 48, 8), (35, 48, -2),
   (58, 4, 10), (46, 8, 4), (57, 8, 4), (46, 16, 2), (57, 16, 8), (30, 32, 8),
   (43, 32, 4), (51, 32, -6)]

/-- Explicit 41-term pure-integer Pure-Stokes dual `ψ ∈ F^1 Λ^6` for `P_6` (Appendix A). -/
def psiP6Z : ZForm :=
  [(32, 47, -1), (8, 61, 1), (16, 61, 1), (4, 62, 1),
   (40, 39, 1), (48, 39, 1), (36, 43, 1), (24, 45, 1), (34, 45, 2), (12, 46, -2),
   (20, 46, -2), (33, 46, 4), (24, 53, -2), (12, 57, 4), (6, 60, 1), (17, 60, -1),
   (52, 14, -1), (56, 21, -2), (44, 25, 2), (28, 28, 1), (44, 35, 2), (42, 37, 1),
   (38, 38, -1), (41, 38, -4), (49, 38, -5), (49, 41, 6), (37, 42, 1), (14, 44, 2),
   (25, 44, 6), (28, 49, -1), (41, 49, 2), (14, 52, 1), (13, 56, -1), (21, 56, -4),
   (60, 6, -1), (60, 9, -2), (57, 12, -6), (53, 24, 4), (46, 33, -2), (45, 34, 1),
   (47, 32, -2)]

lemma dGenP6_eq_evalZForm (i : Fin 6) : dGenP6 i = evalZForm 6 (dGenP6Z i.val) := by
  fin_cases i
  · rfl
  · rfl
  · simp only [dGenP6, dGenP6Z, evalZForm, w11_eq_mon, Int.cast_one, one_smul, add_zero]
    have h1 : decodeMask 6 1 = {Fin.ofNat 6 0} := by decide
    rw [h1]
  · simp only [dGenP6, dGenP6Z, evalZForm, w11_eq_mon, Int.cast_one, one_smul, add_zero]
    have h1 : decodeMask 6 1 = {Fin.ofNat 6 0} := by decide
    have h2 : decodeMask 6 2 = {Fin.ofNat 6 1} := by decide
    rw [h1, h2]
  · simp only [dGenP6, dGenP6Z, evalZForm, w10_eq_mon (by decide : Fin.ofNat 6 0 < Fin.ofNat 6 1),
      Int.cast_one, one_smul, add_zero]
    have h3 : decodeMask 6 3 = {Fin.ofNat 6 0, Fin.ofNat 6 1} := by decide
    have h0 : decodeMask 6 0 = ∅ := by decide
    rw [h3, h0]
  · simp only [dGenP6, dGenP6Z, evalZForm,
      w10_eq_mon (by decide : Fin.ofNat 6 0 < Fin.ofNat 6 3),
      w11_eq_mon, Int.cast_one, one_smul, Int.cast_neg, neg_one_smul, add_zero]
    have h9 : decodeMask 6 9 = {Fin.ofNat 6 0, Fin.ofNat 6 3} := by decide
    have h0 : decodeMask 6 0 = ∅ := by decide
    have h1 : decodeMask 6 1 = {Fin.ofNat 6 0} := by decide
    have h2 : decodeMask 6 2 = {Fin.ofNat 6 1} := by decide
    have h4 : decodeMask 6 4 = {Fin.ofNat 6 2} := by decide
    have h8 : decodeMask 6 8 = {Fin.ofNat 6 3} := by decide
    have h16 : decodeMask 6 16 = {Fin.ofNat 6 4} := by decide
    rw [h9, h0, h1, h2, h4, h8, h16]
    abel

lemma evalZForm_append (n : ℕ) (f g : ZForm) :
    evalZForm n (f ++ g) = evalZForm n f + evalZForm n g := by
  induction f with
  | nil => simp [evalZForm]
  | cons t rest ih =>
    rcases t with ⟨mI, mK, c⟩
    simp only [List.cons_append, evalZForm_cons, ih, add_assoc]

/-- Chunked 11-term slices of `betaP6Z` and `psiP6Z` (keeping kernel recursion depth tiny). -/
def betaP6_0 : ZForm := betaP6Z.take 11
def betaP6_1 : ZForm := (betaP6Z.drop 11).take 11
def betaP6_2 : ZForm := (betaP6Z.drop 22).take 11
def betaP6_3 : ZForm := (betaP6Z.drop 33).take 11
def betaP6_4 : ZForm := (betaP6Z.drop 44).take 11
def betaP6_5 : ZForm := betaP6Z.drop 55

def dBetaP6_0 : ZForm := [(2, 47, -4), (3, 46, 5), (3, 54, 3), (3, 57, 2), (6, 30, -2), (9, 30, -1), (9, 43, 12), (9, 51, 2), (10, 29, -4), (12, 27, 2), (17, 43, 5), (17, 51, 1), (18, 29, -2), (24, 15, 1), (33, 27, -1), (34, 15, 8), (34, 23, 3)]
def dBetaP6_1 : ZForm := [(2, 47, 4), (3, 54, -4), (3, 57, 2), (6, 30, 2), (6, 43, -2), (9, 30, 1), (10, 29, 4), (11, 28, -6), (11, 38, 1), (11, 41, 4), (17, 43, -5), (17, 51, -5), (18, 29, 8), (18, 39, 6), (20, 27, -4), (24, 15, -1), (25, 14, -5), (25, 22, -5), (25, 25, -4), (25, 35, 10), (26, 13, -6), (28, 11, 6), (34, 15, -8), (34, 23, -3), (35, 14, 5), (35, 22, -1), (35, 25, 10), (35, 35, -3), (38, 11, -2), (41, 11, 2), (41, 19, 3), (49, 11, 5), (49, 19, 1), (50, 7, 5)]
def dBetaP6_2 : ZForm := [(3, 46, -5), (3, 54, 1), (3, 57, -4), (6, 43, 2), (7, 50, 2), (9, 43, -12), (9, 51, -2), (11, 28, 8), (11, 49, 4), (12, 27, -2), (13, 26, -8), (14, 14, 4), (14, 22, 2), (14, 25, -2), (17, 51, 4), (18, 29, -6), (18, 39, -6), (19, 38, 10), (19, 41, -10), (19, 49, -6), (20, 27, 4), (22, 14, -10), (22, 22, -10), (22, 25, -2), (25, 25, -8), (26, 13, 10), (28, 11, -4), (33, 27, 1), (35, 14, -5), (35, 22, 1), (38, 19, -2), (41, 11, 5), (41, 19, -1), (49, 11, 5), (49, 19, -1)]
def dBetaP6_3 : ZForm := [(11, 28, -2), (11, 38, -1), (11, 41, -2), (11, 49, -2), (13, 26, 8), (14, 14, -4), (14, 22, -2), (14, 35, 2), (15, 24, 2), (15, 34, -2), (22, 14, 10), (22, 22, 10), (22, 35, 2), (25, 14, 5), (25, 22, 5), (25, 25, 4), (25, 35, -2), (26, 13, 4), (27, 12, 10), (27, 20, 10), (28, 11, -2), (30, 6, 2), (35, 25, -8), (35, 35, 1), (38, 11, 2), (38, 19, 2), (39, 18, -2), (41, 11, -7), (41, 19, -2), (43, 9, -8), (46, 3, -2), (50, 7, -5), (51, 6, -10), (51, 9, 10), (51, 17, 10), (57, 3, 2)]
def dBetaP6_4 : ZForm := [(7, 50, -2), (11, 41, -2), (11, 49, -2), (14, 25, 2), (14, 35, -2), (15, 24, -4), (15, 34, -2), (19, 38, -10), (19, 41, 10), (19, 49, 6), (22, 25, 2), (22, 35, -2), (23, 34, 6), (25, 25, 8), (25, 35, -8), (26, 13, -8), (27, 12, -14), (27, 20, -18), (27, 33, -8), (29, 10, 4), (29, 18, 8), (30, 6, -2), (30, 9, -8), (35, 25, -2), (35, 35, 2), (39, 18, 2), (43, 9, 4), (43, 17, -2), (47, 2, -4), (49, 11, -10), (51, 6, 10), (51, 17, -2), (57, 3, -10), (59, 1, -10)]
def dBetaP6_5 : ZForm := [(15, 24, 2), (15, 34, 4), (23, 34, -6), (27, 12, 4), (27, 20, 8), (27, 33, 8), (29, 10, -4), (29, 18, -8), (30, 9, 8), (43, 9, 4), (43, 17, 2), (46, 3, 2), (47, 2, 4), (51, 9, -10), (51, 17, -8), (55, 2, -6), (57, 3, 8), (59, 1, 10)]

def psiP6_0 : ZForm := psiP6Z.take 11
def psiP6_1 : ZForm := (psiP6Z.drop 11).take 11
def psiP6_2 : ZForm := (psiP6Z.drop 22).take 11
def psiP6_3 : ZForm := psiP6Z.drop 33

def dPsiP6_0 : ZForm := [(3, 61, -1), (6, 47, -1), (7, 46, 2), (11, 45, 1), (13, 43, -1), (17, 47, 1), (21, 43, -2), (28, 15, 1), (35, 39, 3), (38, 15, -1)]
def dPsiP6_1 : ZForm := [(3, 61, 1), (6, 47, 1), (7, 54, 1), (7, 57, -1), (11, 45, 1), (11, 53, 3), (13, 43, 2), (13, 51, -2), (14, 29, -1), (14, 39, -1), (15, 28, 1), (17, 47, -1), (28, 15, -1), (29, 14, 1), (29, 22, 1), (29, 25, -1), (39, 14, 1), (41, 15, -4), (43, 21, 2), (45, 19, -2), (46, 7, -1), (49, 15, -5), (53, 11, -1)]
def dPsiP6_2 : ZForm := [(7, 46, -2), (7, 54, -1), (7, 57, 1), (11, 45, -2), (11, 53, -3), (13, 43, -1), (13, 51, 2), (14, 29, 1), (14, 39, 1), (15, 28, -1), (15, 38, 1), (15, 41, -2), (15, 49, -2), (21, 43, 6), (29, 14, -6), (29, 25, -1), (30, 13, 2), (35, 39, -3), (38, 15, 1), (39, 14, -1), (39, 35, -1), (41, 15, 4), (43, 21, -2), (45, 11, -1), (45, 19, 2), (46, 7, 1), (49, 15, 5), (51, 13, -6), (53, 11, 5), (54, 7, 1), (57, 7, -1)]
def dPsiP6_3 : ZForm := [(15, 38, -1), (15, 41, 2), (15, 49, 2), (21, 43, -4), (29, 14, 5), (29, 22, -1), (29, 25, 2), (30, 13, -2), (39, 35, 1), (45, 11, 1), (51, 13, 6), (53, 11, -4), (54, 7, -1), (57, 7, 1), (63, 1, 2)]

theorem thm_6_3_P6_proof :
    IsIntegrableDGA dGenP6 ∧
    HasGaussianIntStruct dGenP6 ∧
    IsNilpotentStep 3 dGenP6 ∧
    IsUnimodularDGA dGenP6 ∧
    (∃ β ψ : BidegForm 6, IsPureStokesCertificate (extDeriv dGenP6) β ψ) ∧
    FrolicherDiffNonzeroForm (extDeriv dGenP6) 5 0 5 := by
  have hdV : ∀ i : Fin 6, zValid 6 (dGenP6Z i.val) = true := by decide
  have hInt : IsIntegrableDGA dGenP6 :=
    isIntegrableDGA_of_zForm dGenP6Z dGenP6_eq_evalZForm hdV (by decide) (by decide)
  have hGauss : HasGaussianIntStruct dGenP6 :=
    hasGaussianIntStruct_of_zForm dGenP6Z dGenP6_eq_evalZForm
  have hNil : IsNilpotentStep 3 dGenP6 :=
    isNilpotentStep_of_zForm dGenP6Z dGenP6_eq_evalZForm
      (fun k => if k ≤ 1 then 0 else if k ≤ 4 then 1 else 2) (by decide) (by decide)
  have hUni : IsUnimodularDGA dGenP6 := isUnimodularDGA_of_isNilpotentStep hNil
  have hfun : dGenP6 = fun i : Fin 6 => evalZForm 6 (dGenP6Z i.val) := funext dGenP6_eq_evalZForm
  -- Verify `d β̃ = [(55, 2, -6)]` chunk-by-chunk (11 terms per `decide`, default recDepth!):
  have hβSplit : betaP6Z = betaP6_0 ++ betaP6_1 ++ betaP6_2 ++ betaP6_3 ++ betaP6_4 ++ betaP6_5 := by decide
  have hdb0 : zExtDeriv 6 dGenP6Z betaP6_0 = dBetaP6_0 := by decide
  have hdb1 : zExtDeriv 6 dGenP6Z betaP6_1 = dBetaP6_1 := by decide
  have hdb2 : zExtDeriv 6 dGenP6Z betaP6_2 = dBetaP6_2 := by decide
  have hdb3 : zExtDeriv 6 dGenP6Z betaP6_3 = dBetaP6_3 := by decide
  have hdb4 : zExtDeriv 6 dGenP6Z betaP6_4 = dBetaP6_4 := by decide
  have hdb5 : zExtDeriv 6 dGenP6Z betaP6_5 = dBetaP6_5 := by decide
  have hdbSum : zAdd (zAdd (zAdd dBetaP6_0 dBetaP6_1) dBetaP6_2)
      (zAdd (zAdd dBetaP6_3 dBetaP6_4) dBetaP6_5) = [(55, 2, -6)] := by decide
  have hdBetaEq : extDeriv dGenP6 (evalZForm 6 betaP6Z) = evalZForm 6 [(55, 2, -6)] := by
    rw [hfun, hβSplit]
    simp only [evalZForm_append, extDeriv_add]
    rw [← evalZForm_zExtDeriv hdV (by decide : zValid 6 betaP6_0 = true), hdb0,
        ← evalZForm_zExtDeriv hdV (by decide : zValid 6 betaP6_1 = true), hdb1,
        ← evalZForm_zExtDeriv hdV (by decide : zValid 6 betaP6_2 = true), hdb2,
        ← evalZForm_zExtDeriv hdV (by decide : zValid 6 betaP6_3 = true), hdb3,
        ← evalZForm_zExtDeriv hdV (by decide : zValid 6 betaP6_4 = true), hdb4,
        ← evalZForm_zExtDeriv hdV (by decide : zValid 6 betaP6_5 = true), hdb5,
        ← hdbSum]
    simp only [evalZForm_zAdd]
    abel
  -- Verify `d ψ = [(63, 1, 2)]` chunk-by-chunk:
  have hψSplit : psiP6Z = psiP6_0 ++ psiP6_1 ++ psiP6_2 ++ psiP6_3 := by decide
  have hdp0 : zExtDeriv 6 dGenP6Z psiP6_0 = dPsiP6_0 := by decide
  have hdp1 : zExtDeriv 6 dGenP6Z psiP6_1 = dPsiP6_1 := by decide
  have hdp2 : zExtDeriv 6 dGenP6Z psiP6_2 = dPsiP6_2 := by decide
  have hdp3 : zExtDeriv 6 dGenP6Z psiP6_3 = dPsiP6_3 := by decide
  have hdpSum : zAdd (zAdd dPsiP6_0 dPsiP6_1) (zAdd dPsiP6_2 dPsiP6_3) = [(63, 1, 2)] := by decide
  have hdPsiEq : extDeriv dGenP6 (evalZForm 6 psiP6Z) = evalZForm 6 [(63, 1, 2)] := by
    rw [hfun, hψSplit]
    simp only [evalZForm_append, extDeriv_add]
    rw [← evalZForm_zExtDeriv hdV (by decide : zValid 6 psiP6_0 = true), hdp0,
        ← evalZForm_zExtDeriv hdV (by decide : zValid 6 psiP6_1 = true), hdp1,
        ← evalZForm_zExtDeriv hdV (by decide : zValid 6 psiP6_2 = true), hdp2,
        ← evalZForm_zExtDeriv hdV (by decide : zValid 6 psiP6_3 = true), hdp3,
        ← hdpSum]
    simp only [evalZForm_zAdd]
    abel
  have hCert : IsPureStokesCertificate (extDeriv dGenP6) (evalZForm 6 betaP6Z) (evalZForm 6 psiP6Z) := by
    refine ⟨inHodgeFilt_evalZForm_of_zInHodgeFilt (by decide),
      inHodgeFilt_evalZForm_of_zInHodgeFilt (by decide), ?_, ?_, ?_⟩
    · rw [hdBetaEq]; exact isBideg_evalZForm_of_zIsBideg (by decide)
    · rw [hdPsiEq]; exact isBideg_evalZForm_of_zIsBideg (by decide)
    · rw [hdBetaEq, ← evalZForm_zWedge (by decide) (by decide), evalZForm_topCoeff (by decide)]
      have hne : zTopCoeff 6 (zWedge 6 [(55, 2, -6)] psiP6Z) ≠ 0 := by decide
      exact_mod_cast hne
  exact ⟨hInt, hGauss, hNil, hUni, ⟨_, _, hCert⟩,
    frolicherDiffNonzero_of_pureStokes (by omega) hInt hUni hCert⟩

/-! ### Part 7: Theorem 4 Combined (`Y_4`, `P_5`, `P_6`) -/

theorem thm_4_low_dim_nilmanifolds_proof :
    (IsIntegrableDGA dGenY4 ∧ HasGaussianIntStruct dGenY4 ∧ IsNilpotentStep 4 dGenY4 ∧
      FrolicherDiffNonzeroForm (extDeriv dGenY4) 3 0 3) ∧
    (IsIntegrableDGA dGenP5 ∧ HasGaussianIntStruct dGenP5 ∧ IsNilpotentStep 3 dGenP5 ∧
      (∃ β ψ : BidegForm 5, IsPureStokesCertificate (extDeriv dGenP5) β ψ) ∧
      FrolicherDiffNonzeroForm (extDeriv dGenP5) 4 0 4) ∧
    (IsIntegrableDGA dGenP6 ∧ HasGaussianIntStruct dGenP6 ∧ IsNilpotentStep 3 dGenP6 ∧
      (∃ β ψ : BidegForm 6, IsPureStokesCertificate (extDeriv dGenP6) β ψ) ∧
      FrolicherDiffNonzeroForm (extDeriv dGenP6) 5 0 5) := by
  obtain ⟨h51, h52, h53, _, h55, h56⟩ := thm_6_2_P5_proof
  obtain ⟨h61, h62, h63, _, h65, h66⟩ := thm_6_3_P6_proof
  exact ⟨thm_6_1_Y4_proof, ⟨h51, h52, h53, h55, h56⟩, ⟨h61, h62, h63, h65, h66⟩⟩

end StelzigBetti
end
