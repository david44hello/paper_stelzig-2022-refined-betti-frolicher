/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import StelzigBetti.Defs.Constructions
public import StelzigBetti.Proofs.Core.GISparseCert
public import StelzigBetti.Proofs.Lane1.Prop11Data
public import StelzigBetti.Proofs.Lane1.Thm1RefinedBetti
public import StelzigBetti.Proofs.Lane1.Thm4LowDim

/-!
# Proposition 1.1: Exact 256-Dimensional Rank Tables for `N_4` and `K_4` & `U_4` Lift

Proves `prop_1_1_u4_lift_proof`:
- Integrability, Gaussian-integer structure constants, and 2-step nilpotency of `K_4`;
- `b_3^{3,3}(N_4) = 1` (from `thm_1_refined_betti_all_even_proof 0`) and `b_3^{3,3}(K_4) = 0`;
- All 25 `E_1`-dimensions, all 20 `d_1`-ranks, and all 9 Betti numbers of both `N_4` and `K_4`
  (108 finite-dimensional rank theorems total), verified by Lean's standard kernel via `GISparseCert`
  and `Prop11Data` (pure kernel checking, default heartbeats).
-/

@[expose] public section

namespace StelzigBetti

namespace Prop11

/-- `GIForm` representation of `dGenN 0` (`N_4`). -/
def dGenN4GI : ℕ → GIForm
  | 2 => [(3, 0, 1, 0), (1, 2, 1, 0)]
  | 3 => [(5, 0, 1, 0), (1, 1, 0, 1)]
  | _ => []

/-- `GIForm` representation of `dGenK4` (`K_4`). -/
def dGenK4GI : ℕ → GIForm
  | 2 => [(1, 2, 1, 0)]
  | 3 => [(3, 0, 1, 0), (2, 2, 1, 0)]
  | _ => []

/-- `ZForm` representation of `dGenK4` (`K_4`, for integrability / nilpotency / Gaussian-int). -/
def dGenK4Z : ℕ → ZForm
  | 2 => [(1, 2, 1)]
  | 3 => [(3, 0, 1), (2, 2, 1)]
  | _ => []

lemma dGenN4_eq_evalGI (i : Fin 4) : dGenN 0 i = evalGIForm 4 (dGenN4GI i.val) := by
  fin_cases i
  · simp [dGenN, dGenN4GI, evalGIForm]
  · simp [dGenN, dGenN4GI, evalGIForm]
  · simp only [dGenN, dGenN4GI, evalGIForm, wedge_add_right, evalGI, Int.cast_one, Int.cast_zero,
      zero_mul, add_zero, one_smul]
    change w10 (Fin.ofNat 4 0) (Fin.ofNat 4 1) + w11 (Fin.ofNat 4 0) (Fin.ofNat 4 1) = _
    rw [w10_eq_mon (by decide : Fin.ofNat 4 0 < Fin.ofNat 4 1), w11_eq_mon]
    have h3 : decodeMask 4 3 = {Fin.ofNat 4 0, Fin.ofNat 4 1} := by decide
    have h0 : decodeMask 4 0 = ∅ := by decide
    have h1 : decodeMask 4 1 = {Fin.ofNat 4 0} := by decide
    have h2 : decodeMask 4 2 = {Fin.ofNat 4 1} := by decide
    rw [h3, h0, h1, h2]
  · simp only [dGenN, dGenN4GI, evalGIForm, omegaN, formRN, Finset.univ_eq_empty,
      Finset.sum_empty, smul_zero, add_zero, evalGI, Int.cast_one, Int.cast_zero, zero_mul,
      zero_add, one_mul, one_smul]
    rw [w10_eq_mon (by decide : Fin.ofNat 4 0 < Fin.ofNat 4 2), w11_eq_mon]
    have h5 : decodeMask 4 5 = {Fin.ofNat 4 0, Fin.ofNat 4 2} := by decide
    have h0 : decodeMask 4 0 = ∅ := by decide
    have h1 : decodeMask 4 1 = {Fin.ofNat 4 0} := by decide
    rw [h5, h0, h1]
    simp only [show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]

lemma dGenK4_eq_evalZ (i : Fin 4) : dGenK4 i = evalZForm 4 (dGenK4Z i.val) := by
  fin_cases i
  · rfl
  · rfl
  · simp only [dGenK4, dGenK4Z, evalZForm, w11_eq_mon, Int.cast_one, one_smul, add_zero]
    have h1 : decodeMask 4 1 = {Fin.ofNat 4 0} := by decide
    have h2 : decodeMask 4 2 = {Fin.ofNat 4 1} := by decide
    rw [h1, h2]
  · simp only [dGenK4, dGenK4Z, evalZForm, w10_eq_mon (by decide : Fin.ofNat 4 0 < Fin.ofNat 4 1),
      w11_eq_mon, Int.cast_one, one_smul, add_zero]
    have h3 : decodeMask 4 3 = {Fin.ofNat 4 0, Fin.ofNat 4 1} := by decide
    have h0 : decodeMask 4 0 = ∅ := by decide
    have h2 : decodeMask 4 2 = {Fin.ofNat 4 1} := by decide
    rw [h3, h0, h2]

lemma dGenK4_eq_evalGI (i : Fin 4) : dGenK4 i = evalGIForm 4 (dGenK4GI i.val) := by
  fin_cases i
  · rfl
  · rfl
  · simp only [dGenK4, dGenK4GI, evalGIForm, w11_eq_mon, evalGI, Int.cast_one, Int.cast_zero,
      zero_mul, add_zero, one_smul]
    have h1 : decodeMask 4 1 = {Fin.ofNat 4 0} := by decide
    have h2 : decodeMask 4 2 = {Fin.ofNat 4 1} := by decide
    rw [h1, h2]
  · simp only [dGenK4, dGenK4GI, evalGIForm, w10_eq_mon (by decide : Fin.ofNat 4 0 < Fin.ofNat 4 1),
      w11_eq_mon, evalGI, Int.cast_one, Int.cast_zero, zero_mul, add_zero, one_smul]
    have h3 : decodeMask 4 3 = {Fin.ofNat 4 0, Fin.ofNat 4 1} := by decide
    have h0 : decodeMask 4 0 = ∅ := by decide
    have h2 : decodeMask 4 2 = {Fin.ofNat 4 1} := by decide
    rw [h3, h0, h2]

/-- Direct proof of `b_3^{3,3}(K_4) = 0` via linear functional vanishing on `d(Λ^2(K_4))`. -/
theorem hasCornerRefinedBettiZero_K4 : HasCornerRefinedBettiZero (extDeriv dGenK4) := by
  have hdV : ∀ i : Fin 4, giValid 4 (dGenK4GI i.val) = true := by decide
  have hfun : dGenK4 = fun i : Fin 4 => evalGIForm 4 (dGenK4GI i.val) := funext dGenK4_eq_evalGI
  -- Functional `L(α) = α(7,0) + α(6,2) - α(4,3)` vanishes on `d(mon I K)` for all `|I|+|K| = 2`,
  -- and `(11,0), (13,0), (14,0)` vanish on `d(mon I K)` for all `|I|+|K| = 2`!
  let L0 : GIForm := [(7, 0, 1, 0), (6, 2, 1, 0), (4, 3, -1, 0)]
  let L1 : GIForm := [(11, 0, 1, 0)]
  let L2 : GIForm := [(13, 0, 1, 0)]
  let L3 : GIForm := [(14, 0, 1, 0)]
  have hcheck : ∀ mI : Fin 16, ∀ mK : Fin 16,
      (popMask 4 mI.val + popMask 4 mK.val != 2) ||
      (giDot (giExtDeriv 4 dGenK4GI [(mI.val, mK.val, 1, 0)]) L0 == (0, 0) &&
       giDot (giExtDeriv 4 dGenK4GI [(mI.val, mK.val, 1, 0)]) L1 == (0, 0) &&
       giDot (giExtDeriv 4 dGenK4GI [(mI.val, mK.val, 1, 0)]) L2 == (0, 0) &&
       giDot (giExtDeriv 4 dGenK4GI [(mI.val, mK.val, 1, 0)]) L3 == (0, 0)) := by decide
  have hvanish : ∀ (L : GIForm), giValid 4 L = true →
      (∀ mI mK : Fin 16, popMask 4 mI.val + popMask 4 mK.val = 2 →
        giDot (giExtDeriv 4 dGenK4GI [(mI.val, mK.val, 1, 0)]) L = (0, 0)) →
      ∀ γ : BidegForm 4, IsTotDeg 2 γ → evalGIDual 4 L (extDeriv dGenK4 γ) = 0 := by
    intro L hLV hL γ hγ
    rw [form_eq_sum_mon γ, extDeriv_sum, evalGIDual_sum]
    apply Finset.sum_eq_zero; intro p hp
    rw [extDeriv_smul, evalGIDual_smul]
    suffices h0 : evalGIDual 4 L (extDeriv dGenK4 (mon p.1 p.2)) = 0 by rw [h0, mul_zero]
    -- Encode `(p.1, p.2)` as bitmasks `< 16`!
    let encodeMask (S : Finset (Fin 4)) : ℕ := S.sum fun i => 1 <<< i.val
    have henc_lt : ∀ S : Finset (Fin 4), encodeMask S < 16 := by
      intro S
      have hsub : S ⊆ Finset.univ := Finset.subset_univ S
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : Fin 4 => 1 <<< i.val)
        hsub (fun _ _ _ => Nat.zero_le _)
      have huniv : (Finset.univ : Finset (Fin 4)).sum (fun i => 1 <<< i.val) = 15 := by decide
      dsimp [encodeMask]; omega
    have hdec_enc : ∀ S : Finset (Fin 4), decodeMask 4 (encodeMask S) = S := by
      intro S; revert S; decide
    have hdeg2 : popMask 4 (encodeMask p.1) + popMask 4 (encodeMask p.2) = 2 := by
      rw [popMask_eq_card, popMask_eq_card, hdec_enc, hdec_enc]
      exact hγ p hp
    have hmonEq : mon p.1 p.2 = evalGIForm 4 [(encodeMask p.1, encodeMask p.2, 1, 0)] := by
      simp [evalGIForm, evalGI, hdec_enc]
    have hvalid1 : giValid 4 [(encodeMask p.1, encodeMask p.2, 1, 0)] = true := by
      simp [giValid, henc_lt]
    rw [hmonEq, hfun, ← evalGIForm_giExtDeriv hdV hvalid1]
    have hdVres : giValid 4 (giExtDeriv 4 dGenK4GI [(encodeMask p.1, encodeMask p.2, 1, 0)]) = true := by
      have hall : ∀ a b : Fin 16, giValid 4 (giExtDeriv 4 dGenK4GI [(a.val, b.val, 1, 0)]) = true := by decide
      exact hall ⟨encodeMask p.1, henc_lt p.1⟩ ⟨encodeMask p.2, henc_lt p.2⟩
    rw [evalGIDual_evalGIForm hdVres hLV,
        hL ⟨encodeMask p.1, henc_lt p.1⟩ ⟨encodeMask p.2, henc_lt p.2⟩ hdeg2, evalGI_zero]
  intro ξ ⟨hξB, _, ζ, γ, hζB, _, hγD, hdγ⟩
  refine ⟨0, isTotDeg_zero, ?_⟩
  rw [extDeriv_zero]
  symm
  have hL0 : evalGIDual 4 L0 (ξ + ζ) = 0 := by
    rw [← hdγ]
    apply hvanish L0 (by decide) _ γ hγD
    intro mI mK hdeg
    have hc := hcheck mI mK
    simp only [hdeg, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.1.1.1
  have hL1 : evalGIDual 4 L1 (ξ + ζ) = 0 := by
    rw [← hdγ]
    apply hvanish L1 (by decide) _ γ hγD
    intro mI mK hdeg
    have hc := hcheck mI mK
    simp only [hdeg, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.1.1.2
  have hL2 : evalGIDual 4 L2 (ξ + ζ) = 0 := by
    rw [← hdγ]
    apply hvanish L2 (by decide) _ γ hγD
    intro mI mK hdeg
    have hc := hcheck mI mK
    simp only [hdeg, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.1.2
  have hL3 : evalGIDual 4 L3 (ξ + ζ) = 0 := by
    rw [← hdγ]
    apply hvanish L3 (by decide) _ γ hγD
    intro mI mK hdeg
    have hc := hcheck mI mK
    simp only [hdeg, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.2
  have hzero_bideg : ∀ α : BidegForm 4, ∀ p q : ℕ, IsBideg p q α →
      ∀ b : BidegBasis 4, (b.1.card ≠ p ∨ b.2.card ≠ q) → α b = 0 := by
    intro α p q hα b hne
    by_contra h0
    have hb := hα b (Finsupp.mem_support_iff.mpr h0)
    rcases hne with h1 | h2 <;> [exact h1 hb.1; exact h2 hb.2]
  have hξ7 : ξ (decodeMask 4 7, decodeMask 4 0) = 0 := by
    simp only [evalGIDual, L0, List.foldl_cons, List.foldl_nil, evalGI, Finsupp.add_apply] at hL0
    have h1 : ζ (decodeMask 4 7, decodeMask 4 0) = 0 := hzero_bideg ζ 0 3 hζB _ (Or.inl (by decide))
    have h2 : ξ (decodeMask 4 6, decodeMask 4 2) = 0 := hzero_bideg ξ 3 0 hξB _ (Or.inl (by decide))
    have h3 : ζ (decodeMask 4 6, decodeMask 4 2) = 0 := hzero_bideg ζ 0 3 hζB _ (Or.inl (by decide))
    have h4 : ξ (decodeMask 4 4, decodeMask 4 3) = 0 := hzero_bideg ξ 3 0 hξB _ (Or.inl (by decide))
    have h5 : ζ (decodeMask 4 4, decodeMask 4 3) = 0 := hzero_bideg ζ 0 3 hζB _ (Or.inl (by decide))
    simp [h1, h2, h3, h4, h5] at hL0
    exact hL0
  have hξ11 : ξ (decodeMask 4 11, decodeMask 4 0) = 0 := by
    simp only [evalGIDual, L1, List.foldl_cons, List.foldl_nil, evalGI, Finsupp.add_apply] at hL1
    have h1 : ζ (decodeMask 4 11, decodeMask 4 0) = 0 := hzero_bideg ζ 0 3 hζB _ (Or.inl (by decide))
    simp [h1] at hL1; exact hL1
  have hξ13 : ξ (decodeMask 4 13, decodeMask 4 0) = 0 := by
    simp only [evalGIDual, L2, List.foldl_cons, List.foldl_nil, evalGI, Finsupp.add_apply] at hL2
    have h1 : ζ (decodeMask 4 13, decodeMask 4 0) = 0 := hzero_bideg ζ 0 3 hζB _ (Or.inl (by decide))
    simp [h1] at hL2; exact hL2
  have hξ14 : ξ (decodeMask 4 14, decodeMask 4 0) = 0 := by
    simp only [evalGIDual, L3, List.foldl_cons, List.foldl_nil, evalGI, Finsupp.add_apply] at hL3
    have h1 : ζ (decodeMask 4 14, decodeMask 4 0) = 0 := hzero_bideg ζ 0 3 hζB _ (Or.inl (by decide))
    simp [h1] at hL3; exact hL3
  ext b
  rw [Finsupp.zero_apply]
  by_contra hne
  have hb := hξB b (Finsupp.mem_support_iff.mpr hne)
  have hbK : b.2 = decodeMask 4 0 := by
    have h0 : decodeMask 4 0 = ∅ := by decide
    rw [h0]; exact Finset.card_eq_zero.mp hb.2
  have hcases : ∀ S : Finset (Fin 4), S.card = 3 →
      S = decodeMask 4 7 ∨ S = decodeMask 4 11 ∨ S = decodeMask 4 13 ∨ S = decodeMask 4 14 := by decide
  rcases hcases b.1 hb.1 with hb1 | hb1 | hb1 | hb1
  · have hbeq : b = (decodeMask 4 7, decodeMask 4 0) := Prod.ext hb1 hbK
    rw [hbeq] at hne; exact hne hξ7
  · have hbeq : b = (decodeMask 4 11, decodeMask 4 0) := Prod.ext hb1 hbK
    rw [hbeq] at hne; exact hne hξ11
  · have hbeq : b = (decodeMask 4 13, decodeMask 4 0) := Prod.ext hb1 hbK
    rw [hbeq] at hne; exact hne hξ13
  · have hbeq : b = (decodeMask 4 14, decodeMask 4 0) := Prod.ext hb1 hbK
    rw [hbeq] at hne; exact hne hξ14

/-! ### Exact Dimension Table Helpers for `n = 4` -/

lemma finrank_bideg4 (p q : Fin 5) :
    Module.finrank ℂ (SubspaceBideg 4 p.val q.val) = Nat.choose 4 p.val * Nat.choose 4 q.val := by
  rw [finrank_subspaceBideg]
  fin_cases p <;> fin_cases q <;> decide

lemma finrank_totDeg4 (k : Fin 9) :
    Module.finrank ℂ (SubspaceTotDeg 4 k.val) = Nat.choose 8 k.val := by
  rw [finrank_subspaceTotDeg]
  fin_cases k <;> decide

/-- Helper turning checked `delBarCert` table into `HasDimE1` for all `p, q : Fin 5`. -/
lemma hasDimE1_table_of_certs {dGen : Fin 4 → BidegForm 4} {dGenGI : ℕ → GIForm}
    (heq : ∀ i : Fin 4, dGen i = evalGIForm 4 (dGenGI i.val))
    (hdV : ∀ i : Fin 4, giValid 4 (dGenGI i.val) = true)
    (certs : Fin 5 → Fin 5 → GIKerImCert)
    (table : Fin 5 → Fin 5 → ℕ)
    (hchk : ∀ p q : Fin 5,
      checkDelBarBlock 4 dGenGI p.val q.val (Nat.choose 4 p.val * Nat.choose 4 q.val) (certs p q) = true)
    (hdiff : ∀ p q : Fin 5,
      (certs p q).kb.length =
        (if h : q.val = 0 then 0 else (certs p ⟨q.val - 1, by omega⟩).pre.length) + table p q)
    (p q : Fin 5) :
    HasDimE1 (extDeriv dGen) p.val q.val (table p q) := by
  have hcur := kerIm_delBar_of_check heq hdV (finrank_bideg4 p q) (certs p q) (hchk p q)
  by_cases hq : q.val = 0
  · refine ⟨(certs p q).kb.length, 0, ⟨_, hcur.1.1, hcur.1.2⟩, ⟨Fin.elim0, linearIndependent_empty_type, ?_⟩, ?_⟩
    · intro y
      have hrange : Set.range (Fin.elim0 : Fin 0 → BidegForm 4) = ∅ := Set.range_eq_empty _
      rw [hrange, Submodule.span_empty, Submodule.mem_bot]
      constructor
      · rintro (rfl | ⟨h1, _⟩)
        · rfl
        · omega
      · intro hy; exact Or.inl hy
    · have hd := hdiff p q; simpa [hq] using hd
  · let qPrev : Fin 5 := ⟨q.val - 1, by omega⟩
    have hprev := kerIm_delBar_of_check heq hdV (finrank_bideg4 p qPrev) (certs p qPrev) (hchk p qPrev)
    refine ⟨(certs p q).kb.length, (certs p qPrev).pre.length, ⟨_, hcur.1.1, hcur.1.2⟩,
      ⟨_, hprev.2.1, ?_⟩, ?_⟩
    · intro y
      rw [← hprev.2.2]
      have hq1 : 1 ≤ q.val := by omega
      constructor
      · rintro (rfl | ⟨_, x, hxB, hdx⟩)
        · exact ⟨0, isBideg_zero, delBar_zero _⟩
        · exact ⟨x, hxB, hdx⟩
      · rintro ⟨x, hxB, hdx⟩
        exact Or.inr ⟨hq1, x, hxB, hdx⟩
    · have hd := hdiff p q; simpa [hq, qPrev] using hd

/-- Helper turning checked `extDerivCert` table into `HasBetti` for all `k : Fin 9`. -/
lemma hasBetti_table_of_certs {dGen : Fin 4 → BidegForm 4} {dGenGI : ℕ → GIForm}
    (heq : ∀ i : Fin 4, dGen i = evalGIForm 4 (dGenGI i.val))
    (hdV : ∀ i : Fin 4, giValid 4 (dGenGI i.val) = true)
    (certs : Fin 9 → GIKerImCert)
    (table : Fin 9 → ℕ)
    (hchk : ∀ k : Fin 9, checkExtDerivBlock 4 dGenGI k.val (Nat.choose 8 k.val) (certs k) = true)
    (hdiff : ∀ k : Fin 9,
      (certs k).kb.length =
        (if h : k.val = 0 then 0 else (certs ⟨k.val - 1, by omega⟩).pre.length) + table k)
    (k : Fin 9) :
    HasBetti (extDeriv dGen) k.val (table k) := by
  have hcur := kerIm_extDeriv_of_check heq hdV (finrank_totDeg4 k) (certs k) (hchk k)
  by_cases hk : k.val = 0
  · refine ⟨(certs k).kb.length, 0, ⟨_, hcur.1.1, hcur.1.2⟩, ⟨Fin.elim0, linearIndependent_empty_type, ?_⟩, ?_⟩
    · intro y
      have hrange : Set.range (Fin.elim0 : Fin 0 → BidegForm 4) = ∅ := Set.range_eq_empty _
      rw [hrange, Submodule.span_empty, Submodule.mem_bot]
      constructor
      · rintro (rfl | ⟨h1, _⟩)
        · rfl
        · omega
      · intro hy; exact Or.inl hy
    · have hd := hdiff k; simpa [hk] using hd
  · let kPrev : Fin 9 := ⟨k.val - 1, by omega⟩
    have hprev := kerIm_extDeriv_of_check heq hdV (finrank_totDeg4 kPrev) (certs kPrev) (hchk kPrev)
    refine ⟨(certs k).kb.length, (certs kPrev).pre.length, ⟨_, hcur.1.1, hcur.1.2⟩,
      ⟨_, hprev.2.1, ?_⟩, ?_⟩
    · intro y
      rw [← hprev.2.2]
      have hk1 : 1 ≤ k.val := by omega
      constructor
      · rintro (rfl | ⟨_, x, hxD, hdx⟩)
        · exact ⟨0, isTotDeg_zero, extDeriv_zero _⟩
        · exact ⟨x, hxD, hdx⟩
      · rintro ⟨x, hxD, hdx⟩
        exact Or.inr ⟨hk1, x, hxD, hdx⟩
    · have hd := hdiff k; simpa [hk, kPrev] using hd

/-- Helper turning checked `delBarCert` + `rankD1Cert` tables into `HasRankD1` for all `p, q`. -/
lemma hasRankD1_table_of_certs {dGen : Fin 4 → BidegForm 4} {dGenGI : ℕ → GIForm}
    (heq : ∀ i : Fin 4, dGen i = evalGIForm 4 (dGenGI i.val))
    (hdV : ∀ i : Fin 4, giValid 4 (dGenGI i.val) = true)
    (dbarCerts : Fin 5 → Fin 5 → GIKerImCert)
    (rCerts : Fin 4 → Fin 5 → GIRankD1Cert)
    (table : Fin 4 → Fin 5 → ℕ)
    (hdbar : ∀ p q : Fin 5,
      checkDelBarBlock 4 dGenGI p.val q.val (Nat.choose 4 p.val * Nat.choose 4 q.val) (dbarCerts p q) = true)
    (hr : ∀ (p : Fin 4) (q : Fin 5),
      let ibPrev : List GIForm :=
        if h : q.val = 0 then []
        else (dbarCerts ⟨p.val + 1, by omega⟩ ⟨q.val - 1, by omega⟩).pre.map
          (giDelBar 4 (p.val + 1) (q.val - 1) dGenGI)
      checkRankD1Block 4 dGenGI p.val q.val (table p q)
        (dbarCerts ⟨p.val, by omega⟩ q).kb.length ibPrev (rCerts p q) = true)
    (p : Fin 4) (q : Fin 5) :
    HasRankD1 (extDeriv dGen) p.val q.val (table p q) := by
  let p5 : Fin 5 := ⟨p.val, by omega⟩
  have hcur := kerIm_delBar_of_check heq hdV (finrank_bideg4 p5 q) (dbarCerts p5 q) (hdbar p5 q)
  by_cases hq : q.val = 0
  · have hchk : checkRankD1Block 4 dGenGI p.val q.val (table p q)
        (dbarCerts p5 q).kb.length [] (rCerts p q) = true := by
      have h0 := hr p q
      dsimp only at h0
      rw [dite_eq_left_iff.mpr (fun h => absurd hq h)] at h0
      exact h0
    refine hasRankD1_of_check heq hdV _ hcur.1.1 hcur.1.2 [] ?_ (rCerts p q) hchk
    intro y
    have hrange : Set.range (fun l : Fin ([] : List GIForm).length => evalGIForm 4 ([].getD l.val [])) = ∅ := by
      ext z; simp
    rw [hrange, Submodule.span_empty, Submodule.mem_bot]
    constructor
    · rintro (rfl | ⟨h1, _⟩)
      · rfl
      · omega
    · intro hy; exact Or.inl hy
  · let pNext : Fin 5 := ⟨p.val + 1, by omega⟩
    let qPrev : Fin 5 := ⟨q.val - 1, by omega⟩
    have hprev := kerIm_delBar_of_check heq hdV (finrank_bideg4 pNext qPrev)
      (dbarCerts pNext qPrev) (hdbar pNext qPrev)
    let ibPrev := (dbarCerts pNext qPrev).pre.map (giDelBar 4 (p.val + 1) (q.val - 1) dGenGI)
    have hchk : checkRankD1Block 4 dGenGI p.val q.val (table p q)
        (dbarCerts p5 q).kb.length ibPrev (rCerts p q) = true := by
      have h0 := hr p q
      dsimp only at h0
      rw [dite_eq_right_iff.mpr (fun h => absurd h hq)] at h0
      exact h0
    refine hasRankD1_of_check heq hdV _ hcur.1.1 hcur.1.2 ibPrev ?_ (rCerts p q) hchk
    intro y
    have hrangeEq : Set.range (fun l : Fin ibPrev.length => evalGIForm 4 (ibPrev.getD l.val [])) =
        Set.range (fun j : Fin (dbarCerts pNext qPrev).pre.length =>
          evalGIForm 4 (ibPrev.getD j.val [])) := by
      ext z
      constructor
      · rintro ⟨l, rfl⟩
        exact ⟨⟨l.val, by have := l.isLt; simp only [ibPrev, List.length_map] at this; exact this⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨⟨j.val, by simp only [ibPrev, List.length_map]; exact j.isLt⟩, rfl⟩
    rw [hrangeEq, ← hprev.2.2]
    have hq1 : 1 ≤ q.val := by omega
    constructor
    · rintro (rfl | ⟨_, z, hzB, hdz⟩)
      · exact ⟨0, isBideg_zero, delBar_zero _⟩
      · exact ⟨z, hzB, hdz⟩
    · rintro ⟨z, hzB, hdz⟩
      exact Or.inr ⟨hq1, z, hzB, hdz⟩

lemma check_N4_dbar (p q : Fin 5) :
    checkDelBarBlock 4 dGenN4GI p.val q.val
      (Nat.choose 4 p.val * Nat.choose 4 q.val) (Prop11Data.delBarCertN4 p q) = true := by
  fin_cases p <;> fin_cases q <;> decide

lemma check_N4_d (k : Fin 9) :
    checkExtDerivBlock 4 dGenN4GI k.val
      (Nat.choose 8 k.val) (Prop11Data.extDerivCertN4 k) = true := by
  fin_cases k <;> decide

lemma check_N4_r1 (p : Fin 4) (q : Fin 5) :
    let ibPrev : List GIForm :=
      if h : q.val = 0 then []
      else (Prop11Data.delBarCertN4 ⟨p.val + 1, by omega⟩ ⟨q.val - 1, by omega⟩).pre.map
        (giDelBar 4 (p.val + 1) (q.val - 1) dGenN4GI)
    checkRankD1Block 4 dGenN4GI p.val q.val (rankD1TableN4 p q)
      (Prop11Data.delBarCertN4 ⟨p.val, by omega⟩ q).kb.length ibPrev
      (Prop11Data.rankD1CertN4 p q) = true := by
  fin_cases p <;> fin_cases q <;> decide

lemma check_K4_dbar (p q : Fin 5) :
    checkDelBarBlock 4 dGenK4GI p.val q.val
      (Nat.choose 4 p.val * Nat.choose 4 q.val) (Prop11Data.delBarCertK4 p q) = true := by
  fin_cases p <;> fin_cases q <;> decide

lemma check_K4_d (k : Fin 9) :
    checkExtDerivBlock 4 dGenK4GI k.val
      (Nat.choose 8 k.val) (Prop11Data.extDerivCertK4 k) = true := by
  fin_cases k <;> decide

lemma check_K4_r1 (p : Fin 4) (q : Fin 5) :
    let ibPrev : List GIForm :=
      if h : q.val = 0 then []
      else (Prop11Data.delBarCertK4 ⟨p.val + 1, by omega⟩ ⟨q.val - 1, by omega⟩).pre.map
        (giDelBar 4 (p.val + 1) (q.val - 1) dGenK4GI)
    checkRankD1Block 4 dGenK4GI p.val q.val (rankD1TableK4 p q)
      (Prop11Data.delBarCertK4 ⟨p.val, by omega⟩ q).kb.length ibPrev
      (Prop11Data.rankD1CertK4 p q) = true := by
  fin_cases p <;> fin_cases q <;> decide

end Prop11

/-- **Proposition 1.1 (`prop:u4-lift`):**
Complete 256-dimensional `E_1`, `d_1`-rank, and Betti verification for `N_4` and `K_4`. -/
theorem prop_1_1_u4_lift_proof :
    IsIntegrableDGA dGenK4 ∧
    HasGaussianIntStruct dGenK4 ∧
    IsNilpotentStep 2 dGenK4 ∧
    HasCornerRefinedBettiOne (extDeriv (dGenN 0)) ∧
    HasCornerRefinedBettiZero (extDeriv dGenK4) ∧
    (∀ p q : Fin 5, HasDimE1 (extDeriv (dGenN 0)) p.val q.val (dimE1TableN4 p q)) ∧
    (∀ p : Fin 4, ∀ q : Fin 5, HasRankD1 (extDeriv (dGenN 0)) p.val q.val (rankD1TableN4 p q)) ∧
    (∀ k : Fin 9, HasBetti (extDeriv (dGenN 0)) k.val (bettiTableN4 k)) ∧
    (∀ p q : Fin 5, HasDimE1 (extDeriv dGenK4) p.val q.val (dimE1TableK4 p q)) ∧
    (∀ p : Fin 4, ∀ q : Fin 5, HasRankD1 (extDeriv dGenK4) p.val q.val (rankD1TableK4 p q)) ∧
    (∀ k : Fin 9, HasBetti (extDeriv dGenK4) k.val (bettiTableK4 k)) := by
  have hdVK4Z : ∀ i : Fin 4, zValid 4 (Prop11.dGenK4Z i.val) = true := by decide
  have hdVN4GI : ∀ i : Fin 4, giValid 4 (Prop11.dGenN4GI i.val) = true := by decide
  have hdVK4GI : ∀ i : Fin 4, giValid 4 (Prop11.dGenK4GI i.val) = true := by decide
  have hK4Int : IsIntegrableDGA dGenK4 :=
    isIntegrableDGA_of_zForm Prop11.dGenK4Z Prop11.dGenK4_eq_evalZ hdVK4Z (by decide) (by decide)
  have hK4Gauss : HasGaussianIntStruct dGenK4 :=
    hasGaussianIntStruct_of_zForm Prop11.dGenK4Z Prop11.dGenK4_eq_evalZ
  have hK4Nil : IsNilpotentStep 2 dGenK4 :=
    isNilpotentStep_of_zForm Prop11.dGenK4Z Prop11.dGenK4_eq_evalZ
      (fun k => if k ≤ 1 then 0 else 1) (by decide) (by decide)
  refine ⟨hK4Int, hK4Gauss, hK4Nil, (thm_1_refined_betti_all_even_proof 0).2.2.2,
    Prop11.hasCornerRefinedBettiZero_K4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Prop11.hasDimE1_table_of_certs Prop11.dGenN4_eq_evalGI hdVN4GI
      Prop11Data.delBarCertN4 dimE1TableN4 Prop11.check_N4_dbar (by decide)
  · exact Prop11.hasRankD1_table_of_certs Prop11.dGenN4_eq_evalGI hdVN4GI
      Prop11Data.delBarCertN4 Prop11Data.rankD1CertN4 rankD1TableN4 Prop11.check_N4_dbar Prop11.check_N4_r1
  · exact Prop11.hasBetti_table_of_certs Prop11.dGenN4_eq_evalGI hdVN4GI
      Prop11Data.extDerivCertN4 bettiTableN4 Prop11.check_N4_d (by decide)
  · exact Prop11.hasDimE1_table_of_certs Prop11.dGenK4_eq_evalGI hdVK4GI
      Prop11Data.delBarCertK4 dimE1TableK4 Prop11.check_K4_dbar (by decide)
  · exact Prop11.hasRankD1_table_of_certs Prop11.dGenK4_eq_evalGI hdVK4GI
      Prop11Data.delBarCertK4 Prop11Data.rankD1CertK4 rankD1TableK4 Prop11.check_K4_dbar Prop11.check_K4_r1
  · exact Prop11.hasBetti_table_of_certs Prop11.dGenK4_eq_evalGI hdVK4GI
      Prop11Data.extDerivCertK4 bettiTableK4 Prop11.check_K4_d (by decide)

end StelzigBetti
end
