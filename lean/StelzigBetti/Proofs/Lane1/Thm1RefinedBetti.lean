/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import StelzigBetti.Defs.Constructions
public import StelzigBetti.Proofs.Core.ExteriorAlgebraProps

/-!
# Theorem 1: Refined Betti Relations in Every Even Complex Dimension `n = 2m + 4 ≥ 4`

Proves `thm_1_refined_betti_all_even_proof`: for every `m : ℕ` (corresponding to paper index
`m_paper = m + 1 ≥ 1`, complex dimension `n = 2m + 4`), the explicit complex Lie DGA `dGenN m`
on `N_{2m+4}` satisfies:
1. `IsIntegrableDGA (dGenN m)`
2. `HasGaussianIntStruct (dGenN m)`
3. `IsNilpotentStep 3 (dGenN m)`
4. `HasCornerRefinedBettiOne (extDeriv (dGenN m))` (exact corner refined Betti number
   `b_{2m+3}^{2m+3, 2m+3} = 1`), via:
   - Exact telescoping coboundary `d γ = ω + conjForm ω` (Step 2);
   - Direct contraction `ι_V` + zero-differential homomorphism `Ψ` proving `[ω] ≠ 0` (Step 3);
   - Exact `φ^{2m+3}`-coefficient extraction proving uniqueness `dim = 1` (Step 4).
-/

@[expose] public section

namespace StelzigBetti

namespace Thm1

/-! ### Part 1: Canonical Generator Indices & Basic Properties of `N_{2m+4}` -/

def idx0 (m : ℕ) : Fin (2 * m + 4) := Fin.ofNat (2 * m + 4) 0
def idx1 (m : ℕ) : Fin (2 * m + 4) := Fin.ofNat (2 * m + 4) 1
def idx2 (m : ℕ) : Fin (2 * m + 4) := Fin.ofNat (2 * m + 4) 2
def idxSig (m : ℕ) (j : Fin m) : Fin (2 * m + 4) := Fin.ofNat (2 * m + 4) (3 + 2 * j.val)
def idxTau (m : ℕ) (j : Fin m) : Fin (2 * m + 4) := Fin.ofNat (2 * m + 4) (4 + 2 * j.val)
def idxLast (m : ℕ) : Fin (2 * m + 4) := Fin.ofNat (2 * m + 4) (2 * m + 3)

lemma val_idx0 (m : ℕ) : (idx0 m).val = 0 := by simp [idx0]
lemma val_idx1 (m : ℕ) : (idx1 m).val = 1 := by simp [idx1, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 4)]
lemma val_idx2 (m : ℕ) : (idx2 m).val = 2 := by simp [idx2, Nat.mod_eq_of_lt (by omega : 2 < 2 * m + 4)]
lemma val_idxSig (m : ℕ) (j : Fin m) : (idxSig m j).val = 3 + 2 * j.val := by
  simp [idxSig, Nat.mod_eq_of_lt (by omega : 3 + 2 * j.val < 2 * m + 4)]
lemma val_idxTau (m : ℕ) (j : Fin m) : (idxTau m j).val = 4 + 2 * j.val := by
  simp [idxTau, Nat.mod_eq_of_lt (by omega : 4 + 2 * j.val < 2 * m + 4)]
lemma val_idxLast (m : ℕ) : (idxLast m).val = 2 * m + 3 := by
  simp [idxLast]

lemma isBideg_gen10 {n : ℕ} (i : Fin n) : IsBideg 1 0 (gen10 i) :=
  isBideg_mon (by simp) (by simp)

lemma isBideg_gen01 {n : ℕ} (i : Fin n) : IsBideg 0 1 (gen01 i) :=
  isBideg_mon (by simp) (by simp)

lemma isTotDeg_gen10 {n : ℕ} (i : Fin n) : IsTotDeg 1 (gen10 i) :=
  (isBideg_gen10 i).isTotDeg

lemma isTotDeg_gen01 {n : ℕ} (i : Fin n) : IsTotDeg 1 (gen01 i) :=
  (isBideg_gen01 i).isTotDeg

lemma isBideg_w10 {n : ℕ} (i j : Fin n) : IsBideg 2 0 (w10 i j) := by
  unfold w10; exact isBideg_wedge (isBideg_gen10 i) (isBideg_gen10 j)

lemma isBideg_w11 {n : ℕ} (i j : Fin n) : IsBideg 1 1 (w11 i j) := by
  unfold w11; exact isBideg_wedge (isBideg_gen10 i) (isBideg_gen01 j)

lemma wedge_gen10_self {n : ℕ} (i : Fin n) : wedge (gen10 i) (gen10 i) = 0 :=
  wedge_self_of_odd (isTotDeg_gen10 i) ⟨0, rfl⟩

lemma wedge_gen01_self {n : ℕ} (i : Fin n) : wedge (gen01 i) (gen01 i) = 0 :=
  wedge_self_of_odd (isTotDeg_gen01 i) ⟨0, rfl⟩

lemma wedge_gen10_gen10_comm {n : ℕ} (i j : Fin n) :
    wedge (gen10 i) (gen10 j) = -wedge (gen10 j) (gen10 i) := by
  have h := wedge_graded_comm (isTotDeg_gen10 i) (isTotDeg_gen10 j)
  simpa using h

lemma wedge_gen01_gen01_comm {n : ℕ} (i j : Fin n) :
    wedge (gen01 i) (gen01 j) = -wedge (gen01 j) (gen01 i) := by
  have h := wedge_graded_comm (isTotDeg_gen01 i) (isTotDeg_gen01 j)
  simpa using h

lemma wedge_gen10_gen01_comm {n : ℕ} (i j : Fin n) :
    wedge (gen10 i) (gen01 j) = -wedge (gen01 j) (gen10 i) := by
  have h := wedge_graded_comm (isTotDeg_gen10 i) (isTotDeg_gen01 j)
  simpa using h

lemma wedge_gen01_gen10_comm {n : ℕ} (i j : Fin n) :
    wedge (gen01 i) (gen10 j) = -wedge (gen10 j) (gen01 i) := by
  have h := wedge_graded_comm (isTotDeg_gen01 i) (isTotDeg_gen10 j)
  simpa using h

lemma isBideg_omegaN (m : ℕ) : IsBideg 2 0 (omegaN m) :=
  isBideg_sum _ _ fun _ _ => isBideg_w10 _ _

lemma isBideg_formRN (m : ℕ) : IsBideg 1 1 (formRN m) :=
  isBideg_smul _ (isBideg_sum _ _ fun _ _ => isBideg_w11 _ _)

lemma isTotDeg_omegaN (m : ℕ) : IsTotDeg 2 (omegaN m) := (isBideg_omegaN m).isTotDeg
lemma isTotDeg_formRN (m : ℕ) : IsTotDeg 2 (formRN m) := (isBideg_formRN m).isTotDeg

lemma omegaN_eq (m : ℕ) :
    omegaN m = Finset.univ.sum fun j : Fin m => w10 (idxSig m j) (idxTau m j) := rfl

lemma formRN_eq (m : ℕ) :
    formRN m = Complex.I • Finset.univ.sum fun j : Fin m => w11 (idxSig m j) (idxSig m j) := rfl

lemma dGenN_eq_zero_of_ne (m : ℕ) {i : Fin (2 * m + 4)}
    (h2 : i.val ≠ 2) (hL : i.val ≠ 2 * m + 3) : dGenN m i = 0 := by
  unfold dGenN; simp [h2, hL]

lemma dGenN_idx0 (m : ℕ) : dGenN m (idx0 m) = 0 :=
  dGenN_eq_zero_of_ne m (by rw [val_idx0]; omega) (by rw [val_idx0]; omega)

lemma dGenN_idx1 (m : ℕ) : dGenN m (idx1 m) = 0 :=
  dGenN_eq_zero_of_ne m (by rw [val_idx1]; omega) (by rw [val_idx1]; omega)

lemma dGenN_idxSig (m : ℕ) (j : Fin m) : dGenN m (idxSig m j) = 0 :=
  dGenN_eq_zero_of_ne m (by rw [val_idxSig]; omega) (by rw [val_idxSig]; omega)

lemma dGenN_idxTau (m : ℕ) (j : Fin m) : dGenN m (idxTau m j) = 0 :=
  dGenN_eq_zero_of_ne m (by rw [val_idxTau]; omega) (by rw [val_idxTau]; omega)

lemma dGenN_idx2 (m : ℕ) :
    dGenN m (idx2 m) = wedge (gen10 (idx0 m)) (gen10 (idx1 m) + gen01 (idx1 m)) := by
  unfold dGenN; simp [val_idx2]; rfl

lemma dGenN_idxLast (m : ℕ) :
    dGenN m (idxLast m) = w10 (idx0 m) (idx2 m) + Complex.I • w11 (idx0 m) (idx0 m) +
      omegaN m + formRN m := by
  unfold dGenN
  simp [val_idxLast]; rfl

lemma isTotDeg_two_dGenN (m : ℕ) (i : Fin (2 * m + 4)) : IsTotDeg 2 (dGenN m i) := by
  unfold dGenN
  split_ifs
  · rw [wedge_add_right]
    exact isTotDeg_add (isBideg_w10 _ _).isTotDeg (isBideg_w11 _ _).isTotDeg
  · exact isTotDeg_add (isTotDeg_add (isTotDeg_add (isBideg_w10 _ _).isTotDeg
      (isTotDeg_smul _ (isBideg_w11 _ _).isTotDeg)) (isTotDeg_omegaN m)) (isTotDeg_formRN m)
  · exact isTotDeg_zero

lemma extDeriv_omegaN (m : ℕ) : extDeriv (dGenN m) (omegaN m) = 0 := by
  rw [omegaN_eq, extDeriv_sum]
  apply Finset.sum_eq_zero
  intro j _
  unfold w10
  rw [extDeriv_wedge (isTotDeg_two_dGenN m) (isTotDeg_gen10 _),
      extDeriv_gen10, extDeriv_gen10, dGenN_idxSig, dGenN_idxTau]
  simp [wedge_zero_left, wedge_zero_right]

lemma extDeriv_formRN (m : ℕ) : extDeriv (dGenN m) (formRN m) = 0 := by
  rw [formRN_eq, extDeriv_smul, extDeriv_sum]
  suffices h : (Finset.univ.sum fun j : Fin m =>
      extDeriv (dGenN m) (w11 (idxSig m j) (idxSig m j))) = 0 by
    rw [h, smul_zero]
  apply Finset.sum_eq_zero
  intro j _
  unfold w11
  rw [extDeriv_wedge (isTotDeg_two_dGenN m) (isTotDeg_gen10 _),
      extDeriv_gen10, extDeriv_gen01, dGenN_idxSig]
  simp [conjForm_zero, wedge_zero_left, wedge_zero_right]

/-! ### Step 1: Integrability, Gaussian-Integer Structure Constants, and 3-Step Nilpotency -/

theorem isIntegrableDGA_dGenN (m : ℕ) : IsIntegrableDGA (dGenN m) := by
  constructor
  · intro i b hb
    unfold dGenN at hb
    split_ifs at hb with h2 hL
    · rw [wedge_add_right] at hb
      rcases Finset.mem_union.mp (Finsupp.support_add hb) with h | h
      · left; exact isBideg_w10 _ _ b h
      · right; exact isBideg_w11 _ _ b h
    · rcases Finset.mem_union.mp (Finsupp.support_add hb) with h1 | hR
      · rcases Finset.mem_union.mp (Finsupp.support_add h1) with h2 | hOm
        · rcases Finset.mem_union.mp (Finsupp.support_add h2) with h10 | h11
          · left; exact isBideg_w10 _ _ b h10
          · right; exact isBideg_smul _ (isBideg_w11 _ _) b h11
        · left; exact isBideg_omegaN m b hOm
      · right; exact isBideg_formRN m b hR
    · simp at hb
  · intro i
    have hDeg := isTotDeg_two_dGenN m
    by_cases h2 : i.val = 2
    · have hi : i = idx2 m := Fin.ext (by rw [val_idx2]; exact h2)
      subst hi
      rw [dGenN_idx2, extDeriv_wedge hDeg (isTotDeg_gen10 _), extDeriv_gen10, dGenN_idx0,
          wedge_zero_left, zero_add, extDeriv_add, extDeriv_gen10, extDeriv_gen01,
          dGenN_idx1, conjForm_zero, add_zero, wedge_zero_right, smul_zero]
    · by_cases hL : i.val = 2 * m + 3
      · have hi : i = idxLast m := Fin.ext (by rw [val_idxLast]; exact hL)
        subst hi
        rw [dGenN_idxLast, extDeriv_add, extDeriv_add, extDeriv_add,
            extDeriv_omegaN, extDeriv_formRN, add_zero, add_zero, extDeriv_smul]
        have hw11 : extDeriv (dGenN m) (w11 (idx0 m) (idx0 m)) = 0 := by
          unfold w11
          rw [extDeriv_wedge hDeg (isTotDeg_gen10 _), extDeriv_gen10, extDeriv_gen01,
              dGenN_idx0, conjForm_zero, wedge_zero_left, wedge_zero_right, smul_zero, add_zero]
        have hw10 : extDeriv (dGenN m) (w10 (idx0 m) (idx2 m)) = 0 := by
          unfold w10
          rw [extDeriv_wedge hDeg (isTotDeg_gen10 _), extDeriv_gen10, dGenN_idx0,
              wedge_zero_left, zero_add, extDeriv_gen10, dGenN_idx2, ← wedge_assoc,
              wedge_gen10_self, wedge_zero_left, smul_zero]
        rw [hw10, hw11, smul_zero, add_zero]
      · rw [dGenN_eq_zero_of_ne m h2 hL, extDeriv_zero]

lemma gaussianInt_zero : ∃ re im : ℤ, (0 : ℂ) = (re : ℂ) + (im : ℂ) * Complex.I :=
  ⟨0, 0, by simp⟩

lemma gaussianInt_add {z₁ z₂ : ℂ}
    (h1 : ∃ r i : ℤ, z₁ = (r : ℂ) + (i : ℂ) * Complex.I)
    (h2 : ∃ r i : ℤ, z₂ = (r : ℂ) + (i : ℂ) * Complex.I) :
    ∃ r i : ℤ, z₁ + z₂ = (r : ℂ) + (i : ℂ) * Complex.I := by
  rcases h1 with ⟨r1, i1, rfl⟩; rcases h2 with ⟨r2, i2, rfl⟩
  exact ⟨r1 + r2, i1 + i2, by push_cast; ring⟩

lemma gaussianInt_I_mul {z : ℂ}
    (h : ∃ r i : ℤ, z = (r : ℂ) + (i : ℂ) * Complex.I) :
    ∃ r i : ℤ, Complex.I * z = (r : ℂ) + (i : ℂ) * Complex.I := by
  rcases h with ⟨r, i, rfl⟩
  exact ⟨-i, r, by push_cast; linear_combination (i : ℂ) * Complex.I_sq⟩

lemma gaussianInt_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ x ∈ s, ∃ r i : ℤ, f x = (r : ℂ) + (i : ℂ) * Complex.I) :
    ∃ r i : ℤ, s.sum f = (r : ℂ) + (i : ℂ) * Complex.I := by
  classical
  induction s using Finset.induction with
  | empty => simpa using gaussianInt_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact gaussianInt_add (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma gaussianInt_wedgeBasis {n : ℕ} (I₁ K₁ I₂ K₂ : Finset (Fin n)) (b : BidegBasis n) :
    ∃ r i : ℤ, wedgeBasis I₁ K₁ I₂ K₂ b = (r : ℂ) + (i : ℂ) * Complex.I := by
  unfold wedgeBasis
  split_ifs
  · rw [Finsupp.single_apply]
    split_ifs
    · exact ⟨wedgeSign I₁ I₂ * wedgeSign K₁ K₂ * (-1 : ℤ) ^ (K₁.card * I₂.card), 0, by simp⟩
    · exact gaussianInt_zero
  · exact gaussianInt_zero

theorem hasGaussianIntStruct_dGenN (m : ℕ) : HasGaussianIntStruct (dGenN m) := by
  intro i b
  unfold dGenN
  split_ifs
  · rw [wedge_add_right, Finsupp.add_apply]
    exact gaussianInt_add
      (by simpa [gen10, wedge_mon] using
        gaussianInt_wedgeBasis ({Fin.ofNat (2 * m + 4) 0}) ∅ ({Fin.ofNat (2 * m + 4) 1}) ∅ b)
      (by simpa [gen10, gen01, wedge_mon] using
        gaussianInt_wedgeBasis ({Fin.ofNat (2 * m + 4) 0}) ∅ ∅ ({Fin.ofNat (2 * m + 4) 1}) b)
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, omegaN, formRN,
      Finsupp.finsetSum_apply]
    apply gaussianInt_add
    · apply gaussianInt_add
      · apply gaussianInt_add
        · simpa [w10, gen10, wedge_mon] using gaussianInt_wedgeBasis _ _ _ _ b
        · apply gaussianInt_I_mul
          simpa [w11, gen10, gen01, wedge_mon] using gaussianInt_wedgeBasis _ _ _ _ b
      · apply gaussianInt_sum
        intro j _
        simpa [w10, gen10, wedge_mon] using gaussianInt_wedgeBasis _ _ _ _ b
    · apply gaussianInt_I_mul
      apply gaussianInt_sum
      intro j _
      simpa [w11, gen10, gen01, wedge_mon] using gaussianInt_wedgeBasis _ _ _ _ b
  · exact gaussianInt_zero

lemma support_w10_subset {n : ℕ} (i j : Fin n) {b : BidegBasis n} (hb : b ∈ (w10 i j).support) :
    (∀ a ∈ b.1, a = i ∨ a = j) ∧ b.2 = ∅ := by
  unfold w10 gen10 at hb
  rw [wedge_mon, wedgeBasis_eq_smul_mon] at hb
  split_ifs at hb with h
  · have hb' := Finsupp.support_smul hb
    rw [support_mon, Finset.mem_singleton] at hb'
    subst hb'
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.union_empty]
    exact ⟨fun a ha => ha, trivial⟩
  · simp at hb

lemma support_w11_subset {n : ℕ} (i j : Fin n) {b : BidegBasis n} (hb : b ∈ (w11 i j).support) :
    (∀ a ∈ b.1, a = i) ∧ (∀ a ∈ b.2, a = j) := by
  unfold w11 gen10 gen01 at hb
  rw [wedge_mon, wedgeBasis_eq_smul_mon] at hb
  split_ifs at hb with h
  · have hb' := Finsupp.support_smul hb
    rw [support_mon, Finset.mem_singleton] at hb'
    subst hb'
    simp
  · simp at hb

theorem isNilpotentStep_dGenN (m : ℕ) : IsNilpotentStep 3 (dGenN m) := by
  let filt : Fin (2 * m + 4) → ℕ := fun i =>
    if i.val = 2 then 1 else if i.val = 2 * m + 3 then 2 else 0
  refine ⟨filt, ?_, ?_⟩
  · intro i; dsimp [filt]; split_ifs <;> omega
  · intro i b hb
    unfold dGenN at hb
    split_ifs at hb with h2 hL
    · have hfi : filt i = 1 := by simp [filt, h2]
      rw [hfi, wedge_add_right] at *
      rcases Finset.mem_union.mp (Finsupp.support_add hb) with h | h
      · obtain ⟨h1, h2'⟩ := support_w10_subset _ _ h
        refine ⟨fun a ha => ?_, fun a ha => by rw [h2'] at ha; simp at ha⟩
        rcases h1 a ha with rfl | rfl
        · change filt (idx0 m) < 1; simp [filt, val_idx0]
        · change filt (idx1 m) < 1; simp [filt, val_idx1]
      · obtain ⟨h1, h2'⟩ := support_w11_subset _ _ h
        refine ⟨fun a ha => ?_, fun a ha => ?_⟩
        · rw [h1 a ha]; change filt (idx0 m) < 1; simp [filt, val_idx0]
        · rw [h2' a ha]; change filt (idx1 m) < 1; simp [filt, val_idx1]
    · have hfi : filt i = 2 := by simp [filt, hL]
      rw [hfi]
      have hlt2 : ∀ x : Fin (2 * m + 4), x.val ≠ 2 * m + 3 → filt x < 2 := by
        intro x hx; dsimp [filt]; split_ifs <;> omega
      rcases Finset.mem_union.mp (Finsupp.support_add hb) with h1 | hR
      · rcases Finset.mem_union.mp (Finsupp.support_add h1) with h2' | hOm
        · rcases Finset.mem_union.mp (Finsupp.support_add h2') with h10 | h11
          · obtain ⟨ha1, ha2⟩ := support_w10_subset _ _ h10
            refine ⟨fun a ha => ?_, fun a ha => by rw [ha2] at ha; simp at ha⟩
            rcases ha1 a ha with rfl | rfl
            · exact hlt2 (idx0 m) (by rw [val_idx0]; omega)
            · exact hlt2 (idx2 m) (by rw [val_idx2]; omega)
          · obtain ⟨ha1, ha2⟩ := support_w11_subset _ _ (Finsupp.support_smul h11)
            refine ⟨fun a ha => ?_, fun a ha => ?_⟩
            · rw [ha1 a ha]; exact hlt2 (idx0 m) (by rw [val_idx0]; omega)
            · rw [ha2 a ha]; exact hlt2 (idx0 m) (by rw [val_idx0]; omega)
        · rw [omegaN_eq] at hOm
          obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hOm)
          obtain ⟨ha1, ha2⟩ := support_w10_subset _ _ hj
          refine ⟨fun a ha => ?_, fun a ha => by rw [ha2] at ha; simp at ha⟩
          rcases ha1 a ha with rfl | rfl
          · exact hlt2 (idxSig m j) (by rw [val_idxSig]; omega)
          · exact hlt2 (idxTau m j) (by rw [val_idxTau]; omega)
      · rw [formRN_eq] at hR
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum (Finsupp.support_smul hR))
        obtain ⟨ha1, ha2⟩ := support_w11_subset _ _ hj
        refine ⟨fun a ha => ?_, fun a ha => ?_⟩
        · rw [ha1 a ha]; exact hlt2 (idxSig m j) (by rw [val_idxSig]; omega)
        · rw [ha2 a ha]; exact hlt2 (idxSig m j) (by rw [val_idxSig]; omega)
    · simp at hb

/-! ### Step 2: Exact Telescoping Coboundary `d γ = ω + conjForm ω` -/

lemma isBideg_wedgePow {n p q : ℕ} {α : BidegForm n} (hα : IsBideg p q α) (k : ℕ) :
    IsBideg (k * p) (k * q) (wedgePow α k) := by
  induction k with
  | zero => simpa [wedgePow, oneForm] using isBideg_mon (I := ∅) (K := ∅) rfl rfl
  | succ k ih =>
    have h := isBideg_wedge hα ih
    have hp : p + k * p = (k + 1) * p := by ring
    have hq : q + k * q = (k + 1) * q := by ring
    rwa [hp, hq] at h

lemma isTotDeg_wedgePow_two {n : ℕ} {α : BidegForm n} (hα : IsTotDeg 2 α) (k : ℕ) :
    IsTotDeg (2 * k) (wedgePow α k) := by
  induction k with
  | zero => simpa [wedgePow, oneForm] using isTotDeg_mon (I := ∅) (K := ∅) rfl
  | succ k ih =>
    have h := isTotDeg_wedge hα ih
    have hd : 2 + 2 * k = 2 * (k + 1) := by omega
    rwa [hd] at h

lemma wedge_comm_even_left {n k : ℕ} {α β : BidegForm n} (hα : IsTotDeg (2 * k) α) :
    wedge α β = wedge β α := by
  conv_lhs => rw [form_eq_sum_mon β, wedge_sum_right]
  conv_rhs => rw [form_eq_sum_mon β, wedge_sum_left]
  apply Finset.sum_congr rfl
  intro p _
  rw [wedge_smul_right, wedge_smul_left]; congr 1
  rw [wedge_graded_comm hα (isTotDeg_mon rfl)]
  have hpow : ((-1 : ℤ) ^ (2 * k * (p.1.card + p.2.card)) : ℤ) = 1 := by
    rw [mul_assoc, pow_mul]; norm_num
  rw [hpow]; simp

lemma extDeriv_wedgePow_zero {n : ℕ} {dGen : Fin n → BidegForm n}
    (hDeg : ∀ i, IsTotDeg 2 (dGen i)) {α : BidegForm n} (hα : IsTotDeg 2 α)
    (hd : extDeriv dGen α = 0) (k : ℕ) :
    extDeriv dGen (wedgePow α k) = 0 := by
  induction k with
  | zero => exact extDeriv_one dGen
  | succ k ih =>
    rw [wedgePow, extDeriv_wedge hDeg hα, hd, ih, wedge_zero_left, wedge_zero_right, smul_zero, add_zero]

lemma conjForm_wedgePow {n : ℕ} (α : BidegForm n) (k : ℕ) :
    conjForm (wedgePow α k) = wedgePow (conjForm α) k := by
  induction k with
  | zero => exact conjForm_one
  | succ k ih => rw [wedgePow, wedgePow, conjForm_wedge, ih]

lemma conjForm_I_w11_self {n : ℕ} (a : Fin n) :
    conjForm (Complex.I • w11 a a) = Complex.I • w11 a a := by
  unfold w11
  rw [conjForm_smul, conjForm_wedge, conjForm_gen10, conjForm_gen01,
      Complex.conj_I, wedge_gen01_gen10_comm, neg_smul, smul_neg, neg_neg]

lemma conjForm_formRN (m : ℕ) : conjForm (formRN m) = formRN m := by
  rw [formRN_eq, conjForm_smul, conjForm_sum, Complex.conj_I, neg_smul, ← smul_neg,
      ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold w11
  rw [conjForm_wedge, conjForm_gen10, conjForm_gen01, wedge_gen01_gen10_comm, neg_neg]

/-- Every term `(I, K)` in `wedgePow (omegaN m) k` has `K = ∅` and `I` is a union of `k`
distinct pairs `{sig j, tau j}`, hence `I ⊆ S_pair m` (of size `2*m`). -/
def pairSetN (m : ℕ) : Finset (Fin (2 * m + 4)) :=
  Finset.univ.filter fun a => 3 ≤ a.val ∧ a.val < 2 * m + 3

lemma card_pairSetN (m : ℕ) : (pairSetN m).card = 2 * m := by
  unfold pairSetN
  have hbij : (Finset.univ.filter fun a : Fin (2 * m + 4) => 3 ≤ a.val ∧ a.val < 2 * m + 3).card =
      (Finset.range (2 * m)).card := by
    apply Finset.card_bij (fun a _ => a.val - 3)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact Finset.mem_range.mpr (by omega)
    · intro a₁ ha1 a₂ ha2 h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
      exact Fin.ext (by omega)
    · intro x hx
      rw [Finset.mem_range] at hx
      refine ⟨⟨x + 3, by omega⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  rw [hbij, Finset.card_range]

lemma support_wedgePow_omegaN_subset (m k : ℕ) {b : BidegBasis (2 * m + 4)}
    (hb : b ∈ (wedgePow (omegaN m) k).support) :
    b.1 ⊆ pairSetN m ∧ b.1.card = 2 * k ∧ b.2 = ∅ := by
  induction k generalizing b with
  | zero =>
    rw [wedgePow, oneForm, support_mon, Finset.mem_singleton] at hb
    subst hb; simp
  | succ k ih =>
    rw [wedgePow] at hb
    unfold wedge at hb
    obtain ⟨p, hp, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb)
    obtain ⟨q, hq, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1)
    have h3 := Finsupp.support_smul h2
    rw [wedgeBasis_eq_smul_mon] at h3
    split_ifs at h3 with hdisj
    · have h4 := Finsupp.support_smul h3
      rw [support_mon, Finset.mem_singleton] at h4
      subst h4
      obtain ⟨hqSub, hqCard, hqK⟩ := ih hq
      rw [omegaN_eq] at hp
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hp)
      obtain ⟨hp1, hp2⟩ := support_w10_subset _ _ hj
      have hpCard : p.1.card = 2 := (isBideg_w10 _ _ p hj).1
      have hpSub : p.1 ⊆ pairSetN m := by
        intro a ha
        simp only [pairSetN, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hp1 a ha with rfl | rfl
        · rw [val_idxSig]; omega
        · rw [val_idxTau]; omega
      refine ⟨Finset.union_subset hpSub hqSub, ?_, by simp [hp2, hqK]⟩
      rw [Finset.card_union_of_disjoint hdisj.1, hpCard, hqCard]; omega
    · simp at h3

lemma wedgePow_omegaN_succ_m (m : ℕ) : wedgePow (omegaN m) (m + 1) = 0 := by
  ext b
  rw [Finsupp.zero_apply]
  by_contra hne
  obtain ⟨hSub, hCard, _⟩ := support_wedgePow_omegaN_subset m (m + 1) (Finsupp.mem_support_iff.mpr hne)
  have hle := Finset.card_le_card hSub
  rw [card_pairSetN, hCard] at hle
  omega

lemma wedgePow_omegaN_m_wedge_formRN (m : ℕ) :
    wedge (wedgePow (omegaN m) m) (formRN m) = 0 := by
  ext b
  rw [Finsupp.zero_apply]
  by_contra hne
  have hb := Finsupp.mem_support_iff.mpr hne
  unfold wedge at hb
  obtain ⟨p, hp, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb)
  obtain ⟨q, hq, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1)
  have h3 := Finsupp.support_smul h2
  rw [wedgeBasis_eq_smul_mon] at h3
  split_ifs at h3 with hdisj
  · obtain ⟨hpSub, hpCard, _⟩ := support_wedgePow_omegaN_subset m m hp
    have hpEq : p.1 = pairSetN m :=
      Finset.eq_of_subset_of_card_le hpSub (by rw [card_pairSetN, hpCard])
    rw [formRN_eq] at hq
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum (Finsupp.support_smul hq))
    obtain ⟨hq1, _⟩ := support_w11_subset _ _ hj
    have hqCard : q.1.card = 1 := (isBideg_w11 _ _ q hj).1
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < q.1.card)
    have haEq : a = idxSig m j := hq1 a ha
    have haIn : a ∈ pairSetN m := by
      rw [haEq]; simp only [pairSetN, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [val_idxSig]; omega
    exact Finset.disjoint_left.mp hdisj.1 (hpEq ▸ haIn) ha
  · simp at h3

/-- Corner holomorphic `(2m+3, 0)`-form `ω = φ^0 ∧ φ^1 ∧ φ^2 ∧ Ω^m` on `N_{2m+4}`. -/
noncomputable def omegaCornerN (m : ℕ) : BidegForm (2 * m + 4) :=
  wedge (gen10 (idx0 m)) (wedge (gen10 (idx1 m)) (wedge (gen10 (idx2 m)) (wedgePow (omegaN m) m)))

lemma isBideg_omegaCornerN (m : ℕ) : IsBideg (2 * m + 3) 0 (omegaCornerN m) := by
  unfold omegaCornerN
  have h1 := isBideg_wedge (isBideg_gen10 (idx2 m)) (isBideg_wedgePow (isBideg_omegaN m) m)
  have h2 := isBideg_wedge (isBideg_gen10 (idx1 m)) h1
  have h3 := isBideg_wedge (isBideg_gen10 (idx0 m)) h2
  have hp : 1 + (1 + (1 + m * 2)) = 2 * m + 3 := by omega
  have hq : 0 + (0 + (0 + m * 0)) = 0 := by omega
  rwa [hp, hq] at h3

lemma extDeriv_omegaCornerN (m : ℕ) : extDeriv (dGenN m) (omegaCornerN m) = 0 := by
  have hDeg := isTotDeg_two_dGenN m
  unfold omegaCornerN
  rw [extDeriv_wedge hDeg (isTotDeg_gen10 _), extDeriv_gen10, dGenN_idx0, wedge_zero_left, zero_add]
  rw [extDeriv_wedge hDeg (isTotDeg_gen10 _), extDeriv_gen10, dGenN_idx1, wedge_zero_left, zero_add]
  rw [extDeriv_wedge hDeg (isTotDeg_gen10 _), extDeriv_gen10, dGenN_idx2,
      extDeriv_wedgePow_zero hDeg (isTotDeg_omegaN m) (extDeriv_omegaN m),
      wedge_zero_right, smul_zero, add_zero]
  -- Now we have `φ^0 ∧ φ^1 ∧ (φ^0 ∧ (φ^1 + φ̄^1)) ∧ Ω^m = 0` since `φ^0 ∧ φ^0 = 0`!
  have hmid : wedge (gen10 (idx0 m)) (wedge (gen10 (idx1 m)) (gen10 (idx0 m))) = 0 := by
    rw [wedge_gen10_gen10_comm (idx1 m) (idx0 m), wedge_neg_right,
        ← wedge_assoc, wedge_gen10_self, wedge_zero_left, neg_zero]
  rw [wedge_smul_right]
  suffices h0 : wedge (gen10 (idx0 m)) (wedge (gen10 (idx1 m))
      (wedge (wedge (gen10 (idx0 m)) (gen10 (idx1 m) + gen01 (idx1 m))) (wedgePow (omegaN m) m))) = 0 by
    rw [h0, smul_zero, smul_zero]
  rw [← wedge_assoc (gen10 (idx0 m)), ← wedge_assoc (wedge (gen10 (idx0 m)) (gen10 (idx1 m))),
      ← wedge_assoc (wedge (gen10 (idx0 m)) (gen10 (idx1 m))),
      show wedge (wedge (gen10 (idx0 m)) (gen10 (idx1 m))) (gen10 (idx0 m)) = 0 by
        rw [wedge_assoc, hmid],
      wedge_zero_left, wedge_zero_left]

/-- Explicit telescoping `(2m+2)`-form `γ` on `N_{2m+4}` with `d γ = ω + conjForm ω`. -/
noncomputable def gammaBridgeN (m : ℕ) : BidegForm (2 * m + 4) :=
  let γ1 := wedge (gen10 (idx1 m)) (wedge (wedgePow (omegaN m) m) (gen10 (idxLast m)))
  let γ2 := conjForm γ1
  let γ3 := Complex.I • (Finset.range m).sum fun k =>
    (((-1 : ℤ) ^ k : ℤ) : ℂ) •
      wedge (gen10 (idx0 m)) (wedge (gen10 (idx1 m)) (wedge (gen01 (idx0 m))
        (wedge (gen10 (idxLast m))
          (wedge (wedgePow (omegaN m) (m - 1 - k)) (wedgePow (formRN m) k)))))
  let γ4 := Complex.I • (Finset.range m).sum fun k =>
    (((-1 : ℤ) ^ k : ℤ) : ℂ) •
      wedge (gen10 (idx0 m)) (wedge (gen01 (idx1 m)) (wedge (gen01 (idx0 m))
        (wedge (gen01 (idxLast m))
          (wedge (wedgePow (conjForm (omegaN m)) (m - 1 - k)) (wedgePow (formRN m) k)))))
  let γ5 := (((-1 : ℤ) ^ (m + 1) : ℤ) : ℂ) •
    (Complex.I • wedge (gen10 (idx0 m)) (wedge (gen01 (idx2 m)) (wedgePow (formRN m) m)))
  γ1 + γ2 + γ3 + γ4 + γ5

lemma isTotDeg_gammaBridgeN (m : ℕ) : IsTotDeg (2 * m + 2) (gammaBridgeN m) := by
  unfold gammaBridgeN
  have hγ1 : IsTotDeg (2 * m + 2)
      (wedge (gen10 (idx1 m)) (wedge (wedgePow (omegaN m) m) (gen10 (idxLast m)))) := by
    have h := isTotDeg_wedge (isTotDeg_gen10 (idx1 m))
      (isTotDeg_wedge (isTotDeg_wedgePow_two (isTotDeg_omegaN m) m) (isTotDeg_gen10 (idxLast m)))
    rwa [show 1 + (2 * m + 1) = 2 * m + 2 by omega] at h
  have hγ2 := isTotDeg_conjForm hγ1
  have hγ3 : IsTotDeg (2 * m + 2)
      (Complex.I • (Finset.range m).sum fun k =>
        (((-1 : ℤ) ^ k : ℤ) : ℂ) •
          wedge (gen10 (idx0 m)) (wedge (gen10 (idx1 m)) (wedge (gen01 (idx0 m))
            (wedge (gen10 (idxLast m))
              (wedge (wedgePow (omegaN m) (m - 1 - k)) (wedgePow (formRN m) k)))))) := by
    apply isTotDeg_smul; apply isTotDeg_sum; intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    apply isTotDeg_smul
    have h := isTotDeg_wedge (isTotDeg_gen10 (idx0 m))
      (isTotDeg_wedge (isTotDeg_gen10 (idx1 m))
        (isTotDeg_wedge (isTotDeg_gen01 (idx0 m))
          (isTotDeg_wedge (isTotDeg_gen10 (idxLast m))
            (isTotDeg_wedge (isTotDeg_wedgePow_two (isTotDeg_omegaN m) (m - 1 - k))
              (isTotDeg_wedgePow_two (isTotDeg_formRN m) k)))))
    rwa [show 1 + (1 + (1 + (1 + (2 * (m - 1 - k) + 2 * k)))) = 2 * m + 2 by omega] at h
  have hγ4 : IsTotDeg (2 * m + 2)
      (Complex.I • (Finset.range m).sum fun k =>
        (((-1 : ℤ) ^ k : ℤ) : ℂ) •
          wedge (gen10 (idx0 m)) (wedge (gen01 (idx1 m)) (wedge (gen01 (idx0 m))
            (wedge (gen01 (idxLast m))
              (wedge (wedgePow (conjForm (omegaN m)) (m - 1 - k)) (wedgePow (formRN m) k)))))) := by
    apply isTotDeg_smul; apply isTotDeg_sum; intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    apply isTotDeg_smul
    have h := isTotDeg_wedge (isTotDeg_gen10 (idx0 m))
      (isTotDeg_wedge (isTotDeg_gen01 (idx1 m))
        (isTotDeg_wedge (isTotDeg_gen01 (idx0 m))
          (isTotDeg_wedge (isTotDeg_gen01 (idxLast m))
            (isTotDeg_wedge (isTotDeg_wedgePow_two (isTotDeg_conjForm (isTotDeg_omegaN m)) (m - 1 - k))
              (isTotDeg_wedgePow_two (isTotDeg_formRN m) k)))))
    rwa [show 1 + (1 + (1 + (1 + (2 * (m - 1 - k) + 2 * k)))) = 2 * m + 2 by omega] at h
  have hγ5 : IsTotDeg (2 * m + 2)
      ((((-1 : ℤ) ^ (m + 1) : ℤ) : ℂ) •
        (Complex.I • wedge (gen10 (idx0 m)) (wedge (gen01 (idx2 m)) (wedgePow (formRN m) m)))) := by
    apply isTotDeg_smul; apply isTotDeg_smul
    have h := isTotDeg_wedge (isTotDeg_gen10 (idx0 m))
      (isTotDeg_wedge (isTotDeg_gen01 (idx2 m)) (isTotDeg_wedgePow_two (isTotDeg_formRN m) m))
    rwa [show 1 + (1 + 2 * m) = 2 * m + 2 by omega] at h
  exact isTotDeg_add (isTotDeg_add (isTotDeg_add (isTotDeg_add hγ1 hγ2) hγ3) hγ4) hγ5

lemma extDeriv_gammaBridgeN (m : ℕ) :
    extDeriv (dGenN m) (gammaBridgeN m) = omegaCornerN m + conjForm (omegaCornerN m) := by
  have hDeg := isTotDeg_two_dGenN m
  have hdOm := extDeriv_omegaN m
  have hdOmBar : extDeriv (dGenN m) (conjForm (omegaN m)) = 0 := by
    rw [extDeriv_conjForm hDeg, hdOm, conjForm_zero]
  have hdR := extDeriv_formRN m
  have hOmDeg := isTotDeg_omegaN m
  have hOmBarDeg := isTotDeg_conjForm hOmDeg
  have hRDeg := isTotDeg_formRN m
  -- Item 1: d γ1
  set γ1 := wedge (gen10 (idx1 m)) (wedge (wedgePow (omegaN m) m) (gen10 (idxLast m)))
  have hd1 : extDeriv (dGenN m) γ1 =
      omegaCornerN m + Complex.I •
        wedge (gen10 (idx0 m)) (wedge (gen10 (idx1 m)) (wedge (gen01 (idx0 m)) (wedgePow (omegaN m) m))) := by
    have hpre : IsTotDeg (2 * m + 1) (wedge (gen10 (idx1 m)) (wedgePow (omegaN m) m)) := by
      have h := isTotDeg_wedge (isTotDeg_gen10 (idx1 m)) (isTotDeg_wedgePow_two hOmDeg m)
      rwa [show 1 + 2 * m = 2 * m + 1 by omega] at h
    have hdpre : extDeriv (dGenN m) (wedge (gen10 (idx1 m)) (wedgePow (omegaN m) m)) = 0 := by
      rw [extDeriv_wedge hDeg (isTotDeg_gen10 _), extDeriv_gen10, dGenN_idx1,
          extDeriv_wedgePow_zero hDeg hOmDeg hdOm, wedge_zero_left, wedge_zero_right, smul_zero, add_zero]
    have hγ1eq : γ1 = wedge (wedge (gen10 (idx1 m)) (wedgePow (omegaN m) m)) (gen10 (idxLast m)) :=
      (wedge_assoc _ _ _).symm
    rw [hγ1eq, extDeriv_wedge hDeg hpre, hdpre, wedge_zero_left, zero_add, extDeriv_gen10,
        dGenN_idxLast]
    have hpow : (((-1 : ℤ) ^ (2 * m + 1) : ℤ) : ℂ) = -1 := by
      norm_cast; rw [pow_add, pow_mul]; norm_num
    rw [hpow, neg_one_smul, wedge_assoc, wedge_add_right, wedge_add_right, wedge_add_right,
        wedge_comm_even_left (isTotDeg_wedgePow_two hOmDeg m) (β := omegaN m),
        show wedge (omegaN m) (wedgePow (omegaN m) m) = wedgePow (omegaN m) (m + 1) from rfl,
        wedgePow_omegaN_succ_m, wedgePow_omegaN_m_wedge_formRN, wedge_zero_right,
        add_zero, add_zero, wedge_add_right, wedge_smul_right, wedge_add_right,
        wedge_smul_right, neg_add]
    congr 1
    · rw [wedge_comm_even_left (isTotDeg_wedgePow_two hOmDeg m), ← wedge_assoc]
      unfold w10 omegaCornerN
      rw [← wedge_assoc (gen10 (idx1 m)) (gen10 (idx0 m)),
          wedge_gen10_gen10_comm (idx1 m) (idx0 m), wedge_neg_left, wedge_neg_left, neg_neg,
          wedge_assoc, wedge_assoc]
    · rw [wedge_comm_even_left (isTotDeg_wedgePow_two hOmDeg m)]
      unfold w11
      rw [← smul_neg, ← wedge_assoc, ← wedge_assoc (gen10 (idx1 m)) (gen10 (idx0 m)),
          wedge_gen10_gen10_comm (idx1 m) (idx0 m), wedge_neg_left, wedge_neg_left, neg_neg,
          wedge_assoc, wedge_assoc]
  -- Item 2: d (conjForm γ1)
  have hd2 : extDeriv (dGenN m) (conjForm γ1) =
      conjForm (omegaCornerN m) + Complex.I •
        wedge (gen10 (idx0 m)) (wedge (gen01 (idx1 m)) (wedge (gen01 (idx0 m)) (wedgePow (conjForm (omegaN m)) m))) := by
    rw [extDeriv_conjForm hDeg, hd1, conjForm_add, conjForm_smul, Complex.conj_I,
        conjForm_wedge, conjForm_wedge, conjForm_wedge, conjForm_gen10, conjForm_gen10,
        conjForm_gen01, conjForm_wedgePow]
    congr 1
    -- `(-I) • (φ̄^0 ∧ (φ̄^1 ∧ (φ^0 ∧ Ω̄^m))) = I • (φ^0 ∧ (φ̄^1 ∧ (φ̄^0 ∧ Ω̄^m)))`
    rw [← wedge_assoc (gen01 (idx1 m)), wedge_gen01_gen10_comm (idx1 m) (idx0 m),
        wedge_neg_left, wedge_neg_right, ← wedge_assoc (gen01 (idx0 m)),
        ← wedge_assoc (gen01 (idx0 m)) (gen10 (idx0 m)),
        wedge_gen01_gen10_comm (idx0 m) (idx0 m), wedge_neg_left, wedge_neg_left, neg_neg,
        wedge_assoc (gen10 (idx0 m)), wedge_gen01_gen01_comm (idx0 m) (idx1 m),
        wedge_neg_right, wedge_neg_left, smul_neg, neg_smul, neg_neg, wedge_assoc, wedge_assoc]
  -- Helper: telescoping sum for Items 3 & 4
  have hTele : ∀ (A B : BidegForm (2 * m + 4)), IsTotDeg 2 A → IsTotDeg 2 B →
      (Finset.range m).sum (fun k =>
        (((-1 : ℤ) ^ k : ℤ) : ℂ) •
          (wedge (wedgePow A (m - k)) (wedgePow B k) +
            wedge (wedgePow A (m - 1 - k)) (wedgePow B (k + 1)))) =
      wedgePow A m - (((-1 : ℤ) ^ m : ℤ) : ℂ) • wedgePow B m := by
    intro A B _ _
    have hterm : ∀ k ∈ Finset.range m,
        (((-1 : ℤ) ^ k : ℤ) : ℂ) •
          (wedge (wedgePow A (m - k)) (wedgePow B k) +
            wedge (wedgePow A (m - 1 - k)) (wedgePow B (k + 1))) =
        (((-1 : ℤ) ^ k : ℤ) : ℂ) • wedge (wedgePow A (m - k)) (wedgePow B k) -
        (((-1 : ℤ) ^ (k + 1) : ℤ) : ℂ) • wedge (wedgePow A (m - (k + 1))) (wedgePow B (k + 1)) := by
      intro k hk
      have hkm : k < m := Finset.mem_range.mp hk
      rw [smul_add, sub_eq_add_neg, show m - (k + 1) = m - 1 - k by omega]
      congr 1
      rw [← neg_smul]
      refine congrArg (· • _) ?_
      norm_cast
      change (-1 : ℤ) ^ k = -((-1 : ℤ) ^ (k + 1))
      rw [neg_one_pow_succ_int, neg_neg]
    rw [Finset.sum_congr rfl hterm]
    have hsub := Finset.sum_range_sub'
      (fun k => (((-1 : ℤ) ^ k : ℤ) : ℂ) • wedge (wedgePow A (m - k)) (wedgePow B k)) m
    simpa [wedgePow, wedge_one_right, wedge_one_left] using hsub
  -- Item 3: d γ3
  set γ3 := Complex.I • (Finset.range m).sum fun k =>
    (((-1 : ℤ) ^ k : ℤ) : ℂ) •
      wedge (gen10 (idx0 m)) (wedge (gen10 (idx1 m)) (wedge (gen01 (idx0 m))
        (wedge (gen10 (idxLast m))
          (wedge (wedgePow (omegaN m) (m - 1 - k)) (wedgePow (formRN m) k)))))
  have hd3 : extDeriv (dGenN m) γ3 =
      -(Complex.I • wedge (gen10 (idx0 m)) (wedge (gen10 (idx1 m)) (wedge (gen01 (idx0 m)) (wedgePow (omegaN m) m)))) +
      (((-1 : ℤ) ^ m : ℤ) : ℂ) • (Complex.I •
        wedge (gen10 (idx0 m)) (wedge (gen10 (idx1 m)) (wedge (gen01 (idx0 m)) (wedgePow (formRN m) m)))) := by
    have hP3 : IsTotDeg 3 (wedge (gen10 (idx0 m)) (wedge (gen10 (idx1 m)) (gen01 (idx0 m)))) :=
      isTotDeg_wedge (isTotDeg_gen10 _) (isTotDeg_wedge (isTotDeg_gen10 _) (isTotDeg_gen01 _))
    have hdP3 : extDeriv (dGenN m) (wedge (gen10 (idx0 m)) (wedge (gen10 (idx1 m)) (gen01 (idx0 m)))) = 0 := by
      rw [extDeriv_wedge hDeg (isTotDeg_gen10 _), extDeriv_gen10, dGenN_idx0, wedge_zero_left, zero_add,
          extDeriv_wedge hDeg (isTotDeg_gen10 _), extDeriv_gen10, dGenN_idx1, wedge_zero_left, zero_add,
          extDeriv_gen01, dGenN_idx0, conjForm_zero, wedge_zero_right, smul_zero, wedge_zero_right, smul_zero]
    have hkill : wedge (wedge (gen10 (idx0 m)) (wedge (gen10 (idx1 m)) (gen01 (idx0 m))))
        (dGenN m (idxLast m)) =
        wedge (wedge (gen10 (idx0 m)) (wedge (gen10 (idx1 m)) (gen01 (idx0 m))))
          (omegaN m + formRN m) := by
      rw [dGenN_idxLast, wedge_add_right, wedge_add_right, wedge_add_right, wedge_add_right]
      have hk1 : wedge (wedge (gen10 (idx0 m)) (wedge (gen10 (idx1 m)) (gen01 (idx0 m))))
          (w10 (idx0 m) (idx2 m)) = 0 := by
        rw [← wedge_comm_two_left (isBideg_w10 (idx0 m) (idx2 m)).isTotDeg]
        unfold w10
        rw [wedge_assoc, ← wedge_assoc (gen10 (idx2 m)),
            wedge_gen10_gen10_comm (idx2 m) (idx0 m), wedge_neg_left, wedge_neg_right,
            ← wedge_assoc (gen10 (idx0 m)), ← wedge_assoc (gen10 (idx0 m)),
            wedge_gen10_self, wedge_zero_left, wedge_zero_left, neg_zero]
      have hk2 : wedge (wedge (gen10 (idx0 m)) (wedge (gen10 (idx1 m)) (gen01 (idx0 m))))
          (Complex.I • w11 (idx0 m) (idx0 m)) = 0 := by
        rw [wedge_smul_right, ← wedge_comm_two_left (isBideg_w11 (idx0 m) (idx0 m)).isTotDeg]
        unfold w11
        rw [wedge_assoc, ← wedge_assoc (gen01 (idx0 m)),
            wedge_gen01_gen10_comm (idx0 m) (idx0 m),
            wedge_neg_left, wedge_neg_right, ← wedge_assoc (gen10 (idx0 m)),
            ← wedge_assoc (gen10 (idx0 m)), wedge_gen10_self,
            wedge_zero_left, wedge_zero_left, neg_zero, smul_zero]
      rw [hk1, hk2, add_zero, zero_add]
    dsimp only [γ3]
    rw [extDeriv_smul, extDeriv_sum]
    have hsum : (Finset.range m).sum (fun k =>
        extDeriv (dGenN m) ((((-1 : ℤ) ^ k : ℤ) : ℂ) •
          wedge (gen10 (idx0 m)) (wedge (gen10 (idx1 m)) (wedge (gen01 (idx0 m))
            (wedge (gen10 (idxLast m))
              (wedge (wedgePow (omegaN m) (m - 1 - k)) (wedgePow (formRN m) k))))))) =
      -(wedge (gen10 (idx0 m)) (wedge (gen10 (idx1 m)) (wedge (gen01 (idx0 m))
        ((Finset.range m).sum fun k => (((-1 : ℤ) ^ k : ℤ) : ℂ) •
          (wedge (wedgePow (omegaN m) (m - k)) (wedgePow (formRN m) k) +
            wedge (wedgePow (omegaN m) (m - 1 - k)) (wedgePow (formRN m) (k + 1))))))) := by
      rw [wedge_sum_right, wedge_sum_right, wedge_sum_right, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hkm : k < m := Finset.mem_range.mp hk
      rw [extDeriv_smul, wedge_smul_right, wedge_smul_right, wedge_smul_right, ← smul_neg]
      congr 1
      have hreassoc : wedge (gen10 (idx0 m)) (wedge (gen10 (idx1 m)) (wedge (gen01 (idx0 m))
          (wedge (gen10 (idxLast m)) (wedge (wedgePow (omegaN m) (m - 1 - k)) (wedgePow (formRN m) k))))) =
        wedge (wedge (gen10 (idx0 m)) (wedge (gen10 (idx1 m)) (gen01 (idx0 m))))
          (wedge (gen10 (idxLast m)) (wedge (wedgePow (omegaN m) (m - 1 - k)) (wedgePow (formRN m) k))) := by
        simp only [wedge_assoc]
      rw [hreassoc, extDeriv_wedge hDeg hP3, hdP3, wedge_zero_left, zero_add]
      have hpow3 : (((-1 : ℤ) ^ 3 : ℤ) : ℂ) = -1 := by norm_num
      rw [hpow3, neg_one_smul, extDeriv_wedge hDeg (isTotDeg_gen10 _), extDeriv_gen10,
          extDeriv_wedge hDeg (isTotDeg_wedgePow_two hOmDeg _),
          extDeriv_wedgePow_zero hDeg hOmDeg hdOm, extDeriv_wedgePow_zero hDeg hRDeg hdR,
          wedge_zero_left, wedge_zero_right, smul_zero, add_zero, wedge_zero_right,
          smul_zero, add_zero, ← wedge_assoc, hkill, wedge_add_right, wedge_add_left]
      congr 1
      simp only [wedge_assoc]
      rw [← wedge_add_right, ← wedge_add_right, ← wedge_add_right]
      congr 3
      rw [← wedge_assoc, show wedge (omegaN m) (wedgePow (omegaN m) (m - 1 - k)) =
          wedgePow (omegaN m) (m - k) by
            rw [show m - k = (m - 1 - k) + 1 by omega]; rfl]
      congr 1
      rw [← wedge_assoc (formRN m), ← wedge_comm_even_left (isTotDeg_wedgePow_two hOmDeg (m - 1 - k)),
          wedge_assoc, show wedge (formRN m) (wedgePow (formRN m) k) = wedgePow (formRN m) (k + 1) from rfl]
    rw [hsum, hTele _ _ hOmDeg hRDeg, wedge_sub_right, wedge_sub_right, wedge_sub_right,
        wedge_smul_right, wedge_smul_right, wedge_smul_right, neg_sub, smul_sub, smul_comm Complex.I]
    abel
  -- Item 4: d γ4
  set γ4 := Complex.I • (Finset.range m).sum fun k =>
    (((-1 : ℤ) ^ k : ℤ) : ℂ) •
      wedge (gen10 (idx0 m)) (wedge (gen01 (idx1 m)) (wedge (gen01 (idx0 m))
        (wedge (gen01 (idxLast m))
          (wedge (wedgePow (conjForm (omegaN m)) (m - 1 - k)) (wedgePow (formRN m) k)))))
  have hd4 : extDeriv (dGenN m) γ4 =
      -(Complex.I • wedge (gen10 (idx0 m)) (wedge (gen01 (idx1 m)) (wedge (gen01 (idx0 m)) (wedgePow (conjForm (omegaN m)) m)))) +
      (((-1 : ℤ) ^ m : ℤ) : ℂ) • (Complex.I •
        wedge (gen10 (idx0 m)) (wedge (gen01 (idx1 m)) (wedge (gen01 (idx0 m)) (wedgePow (formRN m) m)))) := by
    have hP4 : IsTotDeg 3 (wedge (gen10 (idx0 m)) (wedge (gen01 (idx1 m)) (gen01 (idx0 m)))) :=
      isTotDeg_wedge (isTotDeg_gen10 _) (isTotDeg_wedge (isTotDeg_gen01 _) (isTotDeg_gen01 _))
    have hdP4 : extDeriv (dGenN m) (wedge (gen10 (idx0 m)) (wedge (gen01 (idx1 m)) (gen01 (idx0 m)))) = 0 := by
      rw [extDeriv_wedge hDeg (isTotDeg_gen10 _), extDeriv_gen10, dGenN_idx0, wedge_zero_left, zero_add,
          extDeriv_wedge hDeg (isTotDeg_gen01 _), extDeriv_gen01, dGenN_idx1, conjForm_zero,
          wedge_zero_left, zero_add, extDeriv_gen01, dGenN_idx0, conjForm_zero,
          wedge_zero_right, smul_zero, wedge_zero_right, smul_zero]
    have hdLastBar : extDeriv (dGenN m) (gen01 (idxLast m)) =
        wedge (gen01 (idx0 m)) (gen01 (idx2 m)) + Complex.I • w11 (idx0 m) (idx0 m) +
        conjForm (omegaN m) + formRN m := by
      rw [extDeriv_gen01, dGenN_idxLast, conjForm_add, conjForm_add, conjForm_add,
          conjForm_formRN, conjForm_I_w11_self]
      unfold w10
      rw [conjForm_wedge, conjForm_gen10, conjForm_gen10]
    have hkill : wedge (wedge (gen10 (idx0 m)) (wedge (gen01 (idx1 m)) (gen01 (idx0 m))))
        (extDeriv (dGenN m) (gen01 (idxLast m))) =
        wedge (wedge (gen10 (idx0 m)) (wedge (gen01 (idx1 m)) (gen01 (idx0 m))))
          (conjForm (omegaN m) + formRN m) := by
      rw [hdLastBar, wedge_add_right, wedge_add_right, wedge_add_right, wedge_add_right]
      have hk1 : wedge (wedge (gen10 (idx0 m)) (wedge (gen01 (idx1 m)) (gen01 (idx0 m))))
          (wedge (gen01 (idx0 m)) (gen01 (idx2 m))) = 0 := by
        rw [wedge_assoc, wedge_assoc, ← wedge_assoc (gen01 (idx0 m)) (gen01 (idx0 m)),
            wedge_gen01_self, wedge_zero_left, wedge_zero_right, wedge_zero_right]
      have hk2 : wedge (wedge (gen10 (idx0 m)) (wedge (gen01 (idx1 m)) (gen01 (idx0 m))))
          (Complex.I • w11 (idx0 m) (idx0 m)) = 0 := by
        rw [wedge_smul_right, ← wedge_comm_two_left (isBideg_w11 (idx0 m) (idx0 m)).isTotDeg]
        unfold w11
        rw [wedge_assoc, ← wedge_assoc (gen01 (idx0 m)),
            wedge_gen01_gen10_comm (idx0 m) (idx0 m),
            wedge_neg_left, wedge_neg_right, ← wedge_assoc (gen10 (idx0 m)),
            ← wedge_assoc (gen10 (idx0 m)), wedge_gen10_self,
            wedge_zero_left, wedge_zero_left, neg_zero, smul_zero]
      rw [hk1, hk2, add_zero, zero_add]
    dsimp only [γ4]
    rw [extDeriv_smul, extDeriv_sum]
    have hsum : (Finset.range m).sum (fun k =>
        extDeriv (dGenN m) ((((-1 : ℤ) ^ k : ℤ) : ℂ) •
          wedge (gen10 (idx0 m)) (wedge (gen01 (idx1 m)) (wedge (gen01 (idx0 m))
            (wedge (gen01 (idxLast m))
              (wedge (wedgePow (conjForm (omegaN m)) (m - 1 - k)) (wedgePow (formRN m) k))))))) =
      -(wedge (gen10 (idx0 m)) (wedge (gen01 (idx1 m)) (wedge (gen01 (idx0 m))
        ((Finset.range m).sum fun k => (((-1 : ℤ) ^ k : ℤ) : ℂ) •
          (wedge (wedgePow (conjForm (omegaN m)) (m - k)) (wedgePow (formRN m) k) +
            wedge (wedgePow (conjForm (omegaN m)) (m - 1 - k)) (wedgePow (formRN m) (k + 1))))))) := by
      rw [wedge_sum_right, wedge_sum_right, wedge_sum_right, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hkm : k < m := Finset.mem_range.mp hk
      rw [extDeriv_smul, wedge_smul_right, wedge_smul_right, wedge_smul_right, ← smul_neg]
      congr 1
      have hreassoc : wedge (gen10 (idx0 m)) (wedge (gen01 (idx1 m)) (wedge (gen01 (idx0 m))
          (wedge (gen01 (idxLast m)) (wedge (wedgePow (conjForm (omegaN m)) (m - 1 - k)) (wedgePow (formRN m) k))))) =
        wedge (wedge (gen10 (idx0 m)) (wedge (gen01 (idx1 m)) (gen01 (idx0 m))))
          (wedge (gen01 (idxLast m)) (wedge (wedgePow (conjForm (omegaN m)) (m - 1 - k)) (wedgePow (formRN m) k))) := by
        simp only [wedge_assoc]
      rw [hreassoc, extDeriv_wedge hDeg hP4, hdP4, wedge_zero_left, zero_add]
      have hpow3 : (((-1 : ℤ) ^ 3 : ℤ) : ℂ) = -1 := by norm_num
      rw [hpow3, neg_one_smul, extDeriv_wedge hDeg (isTotDeg_gen01 _),
          extDeriv_wedge hDeg (isTotDeg_wedgePow_two hOmBarDeg _),
          extDeriv_wedgePow_zero hDeg hOmBarDeg hdOmBar, extDeriv_wedgePow_zero hDeg hRDeg hdR,
          wedge_zero_left, wedge_zero_right, smul_zero, add_zero, wedge_zero_right,
          smul_zero, add_zero, ← wedge_assoc, hkill, wedge_add_right, wedge_add_left]
      congr 1
      simp only [wedge_assoc]
      rw [← wedge_add_right, ← wedge_add_right, ← wedge_add_right]
      congr 3
      rw [← wedge_assoc, show wedge (conjForm (omegaN m)) (wedgePow (conjForm (omegaN m)) (m - 1 - k)) =
          wedgePow (conjForm (omegaN m)) (m - k) by
            rw [show m - k = (m - 1 - k) + 1 by omega]; rfl]
      congr 1
      rw [← wedge_assoc (formRN m), ← wedge_comm_even_left (isTotDeg_wedgePow_two hOmBarDeg (m - 1 - k)),
          wedge_assoc, show wedge (formRN m) (wedgePow (formRN m) k) = wedgePow (formRN m) (k + 1) from rfl]
    rw [hsum, hTele _ _ hOmBarDeg hRDeg, wedge_sub_right, wedge_sub_right, wedge_sub_right,
        wedge_smul_right, wedge_smul_right, wedge_smul_right, neg_sub, smul_sub, smul_comm Complex.I]
    abel
  -- Item 5: d γ5
  set γ5 := (((-1 : ℤ) ^ (m + 1) : ℤ) : ℂ) •
    (Complex.I • wedge (gen10 (idx0 m)) (wedge (gen01 (idx2 m)) (wedgePow (formRN m) m)))
  have hd5 : extDeriv (dGenN m) γ5 =
      -((((-1 : ℤ) ^ m : ℤ) : ℂ) • (Complex.I •
        wedge (gen10 (idx0 m)) (wedge (gen10 (idx1 m)) (wedge (gen01 (idx0 m)) (wedgePow (formRN m) m))))) -
      (((-1 : ℤ) ^ m : ℤ) : ℂ) • (Complex.I •
        wedge (gen10 (idx0 m)) (wedge (gen01 (idx1 m)) (wedge (gen01 (idx0 m)) (wedgePow (formRN m) m)))) := by
    dsimp only [γ5]
    rw [extDeriv_smul, extDeriv_smul,
        extDeriv_wedge hDeg (isTotDeg_gen10 _), extDeriv_gen10, dGenN_idx0, wedge_zero_left, zero_add,
        extDeriv_wedge hDeg (isTotDeg_gen01 _), extDeriv_gen01, dGenN_idx2,
        extDeriv_wedgePow_zero hDeg hRDeg hdR, wedge_zero_right, smul_zero, add_zero,
        conjForm_wedge, conjForm_gen10, conjForm_add, conjForm_gen10, conjForm_gen01]
    have hpow1 : (((-1 : ℤ) ^ 1 : ℤ) : ℂ) = -1 := by norm_num
    rw [hpow1, neg_one_smul, wedge_add_right, wedge_add_left, wedge_add_right,
        wedge_gen01_gen10_comm (idx0 m) (idx1 m),
        wedge_gen01_gen01_comm (idx0 m) (idx1 m), wedge_neg_left, wedge_neg_left,
        wedge_neg_right, wedge_neg_right, ← neg_add, neg_neg, smul_add, smul_add]
    have hsucc : (((-1 : ℤ) ^ (m + 1) : ℤ) : ℂ) = -(((-1 : ℤ) ^ m : ℤ) : ℂ) := by
      norm_cast; exact neg_one_pow_succ_int m
    rw [hsucc, neg_smul, neg_smul, wedge_assoc, wedge_assoc]
    abel
  -- Combine all 5 items!
  change extDeriv (dGenN m) (γ1 + conjForm γ1 + γ3 + γ4 + γ5) = omegaCornerN m + conjForm (omegaCornerN m)
  rw [extDeriv_add, extDeriv_add, extDeriv_add, extDeriv_add, hd1, hd2, hd3, hd4, hd5]
  abel

/-! ### Step 3: Non-Exactness (`[ω] ≠ 0`) via Contraction `ι_V` and Map `Ψ` -/

/-- Contraction `ι_V` along the central vector `V` dual to `v = i(φ^1 - φ̄^1)`:
`ι_V(φ^1) = -i/2`, `ι_V(φ̄^1) = i/2`, all other generators `0`. -/
noncomputable def contractV (m : ℕ) (α : BidegForm (2 * m + 4)) : BidegForm (2 * m + 4) :=
  α.sum fun p c =>
    c • ((if idx1 m ∈ p.1 then
            ((-Complex.I / 2) * (((-1 : ℤ) ^ posIn (idx1 m) p.1 : ℤ) : ℂ)) •
              mon (p.1.erase (idx1 m)) p.2
          else 0) +
         (if idx1 m ∈ p.2 then
            ((Complex.I / 2) * (((-1 : ℤ) ^ (p.1.card + posIn (idx1 m) p.2) : ℤ) : ℂ)) •
              mon p.1 (p.2.erase (idx1 m))
          else 0))

lemma contractV_zero (m : ℕ) : contractV m 0 = 0 := by simp [contractV]

lemma contractV_add (m : ℕ) (α β : BidegForm (2 * m + 4)) :
    contractV m (α + β) = contractV m α + contractV m β := by
  unfold contractV
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂; rw [add_smul]

lemma contractV_smul (m : ℕ) (c : ℂ) (α : BidegForm (2 * m + 4)) :
    contractV m (c • α) = c • contractV m α := by
  unfold contractV
  rw [Finsupp.sum_smul_index']
  · simp only [Finsupp.sum, Finset.smul_sum, smul_eq_mul]
    apply Finset.sum_congr rfl; intro p _; rw [smul_smul]
  · intro p; simp

lemma contractV_neg (m : ℕ) (α : BidegForm (2 * m + 4)) :
    contractV m (-α) = -contractV m α := by
  rw [← neg_one_smul ℂ α, contractV_smul, neg_one_smul]

lemma contractV_sub (m : ℕ) (α β : BidegForm (2 * m + 4)) :
    contractV m (α - β) = contractV m α - contractV m β := by
  rw [sub_eq_add_neg, contractV_add, contractV_neg, ← sub_eq_add_neg]

lemma contractV_sum {ι : Type*} (m : ℕ) (s : Finset ι) (f : ι → BidegForm (2 * m + 4)) :
    contractV m (s.sum f) = s.sum fun i => contractV m (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [contractV_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, contractV_add, ih]

lemma contractV_mon (m : ℕ) (I K : Finset (Fin (2 * m + 4))) :
    contractV m (mon I K) =
      (if idx1 m ∈ I then
          ((-Complex.I / 2) * (((-1 : ℤ) ^ posIn (idx1 m) I : ℤ) : ℂ)) • mon (I.erase (idx1 m)) K
        else 0) +
      (if idx1 m ∈ K then
          ((Complex.I / 2) * (((-1 : ℤ) ^ (I.card + posIn (idx1 m) K) : ℤ) : ℂ)) • mon I (K.erase (idx1 m))
        else 0) := by
  unfold contractV mon
  rw [Finsupp.sum_single_index (by simp)]
  simp

lemma contractV_one (m : ℕ) : contractV m (oneForm (2 * m + 4)) = 0 := by
  simp [oneForm, contractV_mon]

lemma contractV_gen10 (m : ℕ) (a : Fin (2 * m + 4)) :
    contractV m (gen10 a) = if a = idx1 m then (-Complex.I / 2) • oneForm (2 * m + 4) else 0 := by
  rw [gen10, contractV_mon]
  by_cases h : a = idx1 m
  · subst h
    have hp : posIn (idx1 m) {idx1 m} = 0 := by simp [posIn]
    simp [hp, oneForm]
  · have hne : idx1 m ≠ a := Ne.symm h
    simp [h, hne]

lemma contractV_gen01 (m : ℕ) (b : Fin (2 * m + 4)) :
    contractV m (gen01 b) = if b = idx1 m then (Complex.I / 2) • oneForm (2 * m + 4) else 0 := by
  rw [gen01, contractV_mon]
  by_cases h : b = idx1 m
  · subst h
    have hp : posIn (idx1 m) {idx1 m} = 0 := by simp [posIn]
    simp [hp, oneForm]
  · have hne : idx1 m ≠ b := Ne.symm h
    simp [h, hne]

lemma contractV_wedge_gen10_mon (m : ℕ) (a : Fin (2 * m + 4)) (I K : Finset (Fin (2 * m + 4))) :
    contractV m (wedge (gen10 a) (mon I K)) =
      wedge (contractV m (gen10 a)) (mon I K) - wedge (gen10 a) (contractV m (mon I K)) := by
  by_cases ha : a ∉ I
  · rw [wedge_gen10_mon_of_notMem ha, contractV_smul, contractV_mon, contractV_mon, contractV_gen10]
    by_cases ha1 : a = idx1 m
    · subst ha1
      have hmem : idx1 m ∈ insert (idx1 m) I := Finset.mem_insert_self _ _
      simp only [hmem, ha, ↓reduceIte, Finset.erase_insert ha, posIn_insert_self,
        Finset.card_insert_of_notMem ha, wedge_smul_left, wedge_one_left, zero_add, smul_add]
      rw [smul_smul]
      have hsq : (((-1 : ℤ) ^ posIn (idx1 m) I : ℤ) : ℂ) *
          ((-Complex.I / 2) * (((-1 : ℤ) ^ posIn (idx1 m) I : ℤ) : ℂ)) = -Complex.I / 2 := by
        have h1 : (((-1 : ℤ) ^ posIn (idx1 m) I : ℤ) : ℂ) *
            (((-1 : ℤ) ^ posIn (idx1 m) I : ℤ) : ℂ) = 1 := by
          norm_cast; exact neg_one_pow_mul_self_int _
        linear_combination (-Complex.I / 2) * h1
      rw [hsq]
      by_cases hK : idx1 m ∈ K
      · simp only [hK, ↓reduceIte, wedge_smul_right, wedge_gen10_mon_of_notMem ha, smul_smul]
        rw [sub_eq_add_neg, add_right_inj, ← neg_smul]
        refine congrArg (· • _) ?_
        have hpow : (((-1 : ℤ) ^ (I.card + 1 + posIn (idx1 m) K) : ℤ) : ℂ) =
            -(((-1 : ℤ) ^ (I.card + posIn (idx1 m) K) : ℤ) : ℂ) := by
          norm_cast
          rw [show I.card + 1 + posIn (idx1 m) K = (I.card + posIn (idx1 m) K) + 1 by omega]
          exact neg_one_pow_succ_int _
        rw [hpow]; ring
      · simp [hK, wedge_zero_right]
    · have hne : idx1 m ≠ a := Ne.symm ha1
      simp only [ha1, ↓reduceIte, Finset.mem_insert, hne, false_or, Finset.card_insert_of_notMem ha,
        wedge_zero_left, zero_sub, smul_add, wedge_add_right, neg_add]
      congr 1
      · by_cases hI : idx1 m ∈ I
        · have hae : a ∉ I.erase (idx1 m) := fun h => ha (Finset.mem_of_mem_erase h)
          have her : (insert a I).erase (idx1 m) = insert a (I.erase (idx1 m)) := by
            ext y; simp only [Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨hy1, rfl | hyI⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hy1, hyI⟩
            · rintro (rfl | ⟨hy1, hyI⟩)
              · exact ⟨ha1, Or.inl rfl⟩
              · exact ⟨hy1, Or.inr hyI⟩
          simp only [hI, ↓reduceIte, her, wedge_smul_right, wedge_gen10_mon_of_notMem hae,
            smul_smul, ← neg_smul]
          refine congrArg (· • _) ?_
          have hp := posIn_insert_of_ne ha hI
          have hpow : (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn (idx1 m) (insert a I) : ℤ) : ℂ) =
              -((((-1 : ℤ) ^ posIn (idx1 m) I : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn a (I.erase (idx1 m)) : ℤ) : ℂ)) := by
            norm_cast
            rw [← pow_add, ← pow_add, add_comm (posIn a I), hp]
            exact neg_one_pow_succ_int _
          linear_combination (-Complex.I / 2) * hpow
        · simp [hI, wedge_zero_right]
      · by_cases hK : idx1 m ∈ K
        · simp only [hK, ↓reduceIte, wedge_smul_right, wedge_gen10_mon_of_notMem ha, smul_smul, ← neg_smul]
          refine congrArg (· • _) ?_
          have hpow : (((-1 : ℤ) ^ (I.card + 1 + posIn (idx1 m) K) : ℤ) : ℂ) =
              -(((-1 : ℤ) ^ (I.card + posIn (idx1 m) K) : ℤ) : ℂ) := by
            norm_cast
            rw [show I.card + 1 + posIn (idx1 m) K = (I.card + posIn (idx1 m) K) + 1 by omega]
            exact neg_one_pow_succ_int _
          rw [hpow]; ring
        · simp [hK, wedge_zero_right]
  · push Not at ha
    rw [wedge_gen10_mon_of_mem ha, contractV_zero, contractV_gen10, contractV_mon, wedge_add_right]
    by_cases ha1 : a = idx1 m
    · subst ha1
      have hae : idx1 m ∉ I.erase (idx1 m) := Finset.notMem_erase _ _
      simp only [ha, ↓reduceIte, wedge_smul_left, wedge_one_left, wedge_smul_right,
        wedge_gen10_mon_of_notMem hae, Finset.insert_erase ha, posIn_erase_self, smul_smul]
      have hK : wedge (gen10 (idx1 m)) (if idx1 m ∈ K then
          ((Complex.I / 2) * (((-1 : ℤ) ^ (I.card + posIn (idx1 m) K) : ℤ) : ℂ)) •
            mon I (K.erase (idx1 m)) else 0) = 0 := by
        split_ifs <;> simp [wedge_smul_right, wedge_gen10_mon_of_mem ha, wedge_zero_right]
      rw [hK, add_zero]
      have hsq : ((-Complex.I / 2) * (((-1 : ℤ) ^ posIn (idx1 m) I : ℤ) : ℂ)) *
          (((-1 : ℤ) ^ posIn (idx1 m) I : ℤ) : ℂ) = -Complex.I / 2 := by
        have h1 : (((-1 : ℤ) ^ posIn (idx1 m) I : ℤ) : ℂ) *
            (((-1 : ℤ) ^ posIn (idx1 m) I : ℤ) : ℂ) = 1 := by
          norm_cast; exact neg_one_pow_mul_self_int _
        linear_combination (-Complex.I / 2) * h1
      rw [hsq, sub_self]
    · simp only [ha1, ↓reduceIte, wedge_zero_left, zero_sub]
      have h1 : wedge (gen10 a) (if idx1 m ∈ I then
          ((-Complex.I / 2) * (((-1 : ℤ) ^ posIn (idx1 m) I : ℤ) : ℂ)) •
            mon (I.erase (idx1 m)) K else 0) = 0 := by
        split_ifs
        · have hae : a ∈ I.erase (idx1 m) := Finset.mem_erase.mpr ⟨ha1, ha⟩
          rw [wedge_smul_right, wedge_gen10_mon_of_mem hae, smul_zero]
        · exact wedge_zero_right _
      have h2 : wedge (gen10 a) (if idx1 m ∈ K then
          ((Complex.I / 2) * (((-1 : ℤ) ^ (I.card + posIn (idx1 m) K) : ℤ) : ℂ)) •
            mon I (K.erase (idx1 m)) else 0) = 0 := by
        split_ifs
        · rw [wedge_smul_right, wedge_gen10_mon_of_mem ha, smul_zero]
        · exact wedge_zero_right _
      rw [h1, h2, add_zero, neg_zero]

lemma contractV_wedge_gen01_mon (m : ℕ) (b : Fin (2 * m + 4)) (I K : Finset (Fin (2 * m + 4))) :
    contractV m (wedge (gen01 b) (mon I K)) =
      wedge (contractV m (gen01 b)) (mon I K) - wedge (gen01 b) (contractV m (mon I K)) := by
  by_cases hb : b ∉ K
  · rw [wedge_gen01_mon_of_notMem hb, contractV_smul, contractV_mon, contractV_mon, contractV_gen01]
    by_cases hb1 : b = idx1 m
    · subst hb1
      have hmem : idx1 m ∈ insert (idx1 m) K := Finset.mem_insert_self _ _
      simp only [hmem, hb, ↓reduceIte, Finset.erase_insert hb, posIn_insert_self,
        wedge_smul_left, wedge_one_left, add_zero, smul_add]
      have hsq : (((-1 : ℤ) ^ (I.card + posIn (idx1 m) K) : ℤ) : ℂ) *
          ((Complex.I / 2) * (((-1 : ℤ) ^ (I.card + posIn (idx1 m) K) : ℤ) : ℂ)) = Complex.I / 2 := by
        have h1 : (((-1 : ℤ) ^ (I.card + posIn (idx1 m) K) : ℤ) : ℂ) *
            (((-1 : ℤ) ^ (I.card + posIn (idx1 m) K) : ℤ) : ℂ) = 1 := by
          norm_cast; exact neg_one_pow_mul_self_int _
        linear_combination (Complex.I / 2) * h1
      rw [smul_smul, hsq, sub_eq_add_neg]
      by_cases hI : idx1 m ∈ I
      · simp only [hI, ↓reduceIte, wedge_smul_right, wedge_gen01_mon_of_notMem hb, smul_smul, ← neg_smul]
        rw [add_comm ((Complex.I / 2) • mon I K)]
        congr 1
        refine congrArg (· • _) ?_
        have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨idx1 m, hI⟩
        have hpow : (((-1 : ℤ) ^ (I.card + posIn (idx1 m) K) : ℤ) : ℂ) =
            -(((-1 : ℤ) ^ ((I.erase (idx1 m)).card + posIn (idx1 m) K) : ℤ) : ℂ) := by
          norm_cast
          rw [Finset.card_erase_of_mem hI,
              show I.card + posIn (idx1 m) K = (I.card - 1 + posIn (idx1 m) K) + 1 by omega]
          exact neg_one_pow_succ_int _
        rw [hpow]; ring
      · simp [hI, wedge_zero_right]
    · have hne : idx1 m ≠ b := Ne.symm hb1
      simp only [hb1, ↓reduceIte, Finset.mem_insert, hne, false_or, wedge_zero_left, zero_sub,
        smul_add, wedge_add_right, neg_add]
      congr 1
      · by_cases hI : idx1 m ∈ I
        · simp only [hI, ↓reduceIte, wedge_smul_right, wedge_gen01_mon_of_notMem hb, smul_smul, ← neg_smul]
          refine congrArg (· • _) ?_
          have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨idx1 m, hI⟩
          have hpow : (((-1 : ℤ) ^ (I.card + posIn b K) : ℤ) : ℂ) =
              -(((-1 : ℤ) ^ ((I.erase (idx1 m)).card + posIn b K) : ℤ) : ℂ) := by
            norm_cast
            rw [Finset.card_erase_of_mem hI,
                show I.card + posIn b K = (I.card - 1 + posIn b K) + 1 by omega]
            exact neg_one_pow_succ_int _
          rw [hpow]; ring
        · simp [hI, wedge_zero_right]
      · by_cases hK : idx1 m ∈ K
        · have hbe : b ∉ K.erase (idx1 m) := fun h => hb (Finset.mem_of_mem_erase h)
          have her : (insert b K).erase (idx1 m) = insert b (K.erase (idx1 m)) := by
            ext y; simp only [Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨hy1, rfl | hyK⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hy1, hyK⟩
            · rintro (rfl | ⟨hy1, hyK⟩)
              · exact ⟨hb1, Or.inl rfl⟩
              · exact ⟨hy1, Or.inr hyK⟩
          simp only [hK, ↓reduceIte, her, wedge_smul_right, wedge_gen01_mon_of_notMem hbe,
            smul_smul, ← neg_smul]
          refine congrArg (· • _) ?_
          have hp := posIn_insert_of_ne hb hK
          have hpow : (((-1 : ℤ) ^ (I.card + posIn b K) : ℤ) : ℂ) *
              (((-1 : ℤ) ^ (I.card + posIn (idx1 m) (insert b K)) : ℤ) : ℂ) =
              -((((-1 : ℤ) ^ (I.card + posIn (idx1 m) K) : ℤ) : ℂ) *
                (((-1 : ℤ) ^ (I.card + posIn b (K.erase (idx1 m))) : ℤ) : ℂ)) := by
            norm_cast
            rw [← pow_add, ← pow_add,
                show I.card + posIn b K + (I.card + posIn (idx1 m) (insert b K)) =
                  (I.card + posIn (idx1 m) K + (I.card + posIn b (K.erase (idx1 m)))) + 1 by omega]
            exact neg_one_pow_succ_int _
          linear_combination (Complex.I / 2) * hpow
        · simp [hK, wedge_zero_right]
  · push Not at hb
    rw [wedge_gen01_mon_of_mem hb, contractV_zero, contractV_gen01, contractV_mon, wedge_add_right]
    by_cases hb1 : b = idx1 m
    · subst hb1
      have hbe : idx1 m ∉ K.erase (idx1 m) := Finset.notMem_erase _ _
      simp only [hb, ↓reduceIte, wedge_smul_left, wedge_one_left, wedge_smul_right,
        wedge_gen01_mon_of_notMem hbe, Finset.insert_erase hb, posIn_erase_self, smul_smul]
      have hI : wedge (gen01 (idx1 m)) (if idx1 m ∈ I then
          ((-Complex.I / 2) * (((-1 : ℤ) ^ posIn (idx1 m) I : ℤ) : ℂ)) •
            mon (I.erase (idx1 m)) K else 0) = 0 := by
        split_ifs <;> simp [wedge_smul_right, wedge_gen01_mon_of_mem hb, wedge_zero_right]
      rw [hI, zero_add]
      have hsq : ((Complex.I / 2) * (((-1 : ℤ) ^ (I.card + posIn (idx1 m) K) : ℤ) : ℂ)) *
          (((-1 : ℤ) ^ (I.card + posIn (idx1 m) K) : ℤ) : ℂ) = Complex.I / 2 := by
        have h1 : (((-1 : ℤ) ^ (I.card + posIn (idx1 m) K) : ℤ) : ℂ) *
            (((-1 : ℤ) ^ (I.card + posIn (idx1 m) K) : ℤ) : ℂ) = 1 := by
          norm_cast; exact neg_one_pow_mul_self_int _
        linear_combination (Complex.I / 2) * h1
      rw [hsq, sub_self]
    · simp only [hb1, ↓reduceIte, wedge_zero_left, zero_sub]
      have h1 : wedge (gen01 b) (if idx1 m ∈ I then
          ((-Complex.I / 2) * (((-1 : ℤ) ^ posIn (idx1 m) I : ℤ) : ℂ)) •
            mon (I.erase (idx1 m)) K else 0) = 0 := by
        split_ifs
        · rw [wedge_smul_right, wedge_gen01_mon_of_mem hb, smul_zero]
        · exact wedge_zero_right _
      have h2 : wedge (gen01 b) (if idx1 m ∈ K then
          ((Complex.I / 2) * (((-1 : ℤ) ^ (I.card + posIn (idx1 m) K) : ℤ) : ℂ)) •
            mon I (K.erase (idx1 m)) else 0) = 0 := by
        split_ifs
        · have hbe : b ∈ K.erase (idx1 m) := Finset.mem_erase.mpr ⟨hb1, hb⟩
          rw [wedge_smul_right, wedge_gen01_mon_of_mem hbe, smul_zero]
        · exact wedge_zero_right _
      rw [h1, h2, add_zero, neg_zero]

lemma contractV_wedge_gen10 (m : ℕ) (a : Fin (2 * m + 4)) (β : BidegForm (2 * m + 4)) :
    contractV m (wedge (gen10 a) β) =
      wedge (contractV m (gen10 a)) β - wedge (gen10 a) (contractV m β) := by
  conv_lhs => rw [form_eq_sum_mon β, wedge_sum_right, contractV_sum]
  conv_rhs => rw [form_eq_sum_mon β, wedge_sum_right, contractV_sum, wedge_sum_right, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro p _
  rw [wedge_smul_right, contractV_smul, wedge_smul_right, contractV_smul, wedge_smul_right,
      ← smul_sub, contractV_wedge_gen10_mon]

lemma contractV_wedge_gen01 (m : ℕ) (b : Fin (2 * m + 4)) (β : BidegForm (2 * m + 4)) :
    contractV m (wedge (gen01 b) β) =
      wedge (contractV m (gen01 b)) β - wedge (gen01 b) (contractV m β) := by
  conv_lhs => rw [form_eq_sum_mon β, wedge_sum_right, contractV_sum]
  conv_rhs => rw [form_eq_sum_mon β, wedge_sum_right, contractV_sum, wedge_sum_right, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro p _
  rw [wedge_smul_right, contractV_smul, wedge_smul_right, contractV_smul, wedge_smul_right,
      ← smul_sub, contractV_wedge_gen01_mon]

lemma contractV_wedge_mon (m : ℕ) (I K : Finset (Fin (2 * m + 4))) (β : BidegForm (2 * m + 4)) :
    contractV m (wedge (mon I K) β) =
      wedge (contractV m (mon I K)) β +
        (((-1 : ℤ) ^ (I.card + K.card) : ℤ) : ℂ) • wedge (mon I K) (contractV m β) := by
  classical
  induction I using Finset.induction generalizing β with
  | empty =>
    induction K using Finset.induction generalizing β with
    | empty =>
      change contractV m (wedge (oneForm _) β) =
        wedge (contractV m (oneForm _)) β + (((-1 : ℤ) ^ (0 + 0) : ℤ) : ℂ) •
          wedge (oneForm _) (contractV m β)
      simp [wedge_one_left, contractV_one, wedge_zero_left]
    | insert b K hb ihK =>
      have hmon : mon ∅ (insert b K) =
          (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) • wedge (gen01 b) (mon ∅ K) := by
        rw [wedge_gen01_mon_of_notMem hb, Finset.card_empty, zero_add, smul_smul]
        have hsq : (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) = 1 := by
          norm_cast; exact neg_one_pow_mul_self_int _
        rw [hsq, one_smul]
      rw [hmon, wedge_smul_left, contractV_smul, contractV_smul, wedge_smul_left, wedge_smul_left,
          smul_comm (((-1 : ℤ) ^ (Finset.card ∅ + (insert b K).card) : ℤ) : ℂ), ← smul_add]
      congr 1
      rw [wedge_assoc, contractV_wedge_gen01, ihK β, contractV_wedge_gen01,
          wedge_sub_left, wedge_assoc, wedge_assoc, wedge_add_right, wedge_smul_right,
          wedge_assoc, Finset.card_insert_of_notMem hb]
      simp only [Finset.card_empty, zero_add, pow_succ, Int.cast_mul, Int.cast_neg, Int.cast_one]
      rw [mul_neg, mul_one, neg_smul]; abel
  | insert a I ha ihI =>
    have hmon : mon (insert a I) K =
        (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) • wedge (gen10 a) (mon I K) := by
      rw [wedge_gen10_mon_of_notMem ha, smul_smul]
      have hsq : (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) = 1 := by
        norm_cast; exact neg_one_pow_mul_self_int _
      rw [hsq, one_smul]
    rw [hmon, wedge_smul_left, contractV_smul, contractV_smul, wedge_smul_left, wedge_smul_left,
        smul_comm (((-1 : ℤ) ^ ((insert a I).card + K.card) : ℤ) : ℂ), ← smul_add]
    congr 1
    rw [wedge_assoc, contractV_wedge_gen10, ihI β, contractV_wedge_gen10,
        wedge_sub_left, wedge_assoc, wedge_assoc, wedge_add_right, wedge_smul_right,
        wedge_assoc, Finset.card_insert_of_notMem ha]
    have hexp : I.card + 1 + K.card = (I.card + K.card) + 1 := by omega
    rw [hexp, pow_succ, Int.cast_mul, Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_smul]; abel

lemma contractV_wedge {m k : ℕ} {α : BidegForm (2 * m + 4)} (hα : IsTotDeg k α)
    (β : BidegForm (2 * m + 4)) :
    contractV m (wedge α β) =
      wedge (contractV m α) β + (((-1 : ℤ) ^ k : ℤ) : ℂ) • wedge α (contractV m β) := by
  conv_lhs => rw [form_eq_sum_mon α, wedge_sum_left, contractV_sum]
  conv_rhs => rw [form_eq_sum_mon α, contractV_sum, wedge_sum_left, wedge_sum_left,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro p hp
  rw [wedge_smul_left, contractV_smul, contractV_smul, wedge_smul_left, wedge_smul_left,
      smul_comm (((-1 : ℤ) ^ k : ℤ) : ℂ), ← smul_add, contractV_wedge_mon, hα p hp]

lemma contractV_dGenN (m : ℕ) (i : Fin (2 * m + 4)) : contractV m (dGenN m i) = 0 := by
  by_cases h2 : i.val = 2
  · have hi : i = idx2 m := Fin.ext (by rw [val_idx2]; exact h2)
    subst hi
    rw [dGenN_idx2, contractV_wedge_gen10, contractV_gen10, contractV_add, contractV_gen10,
        contractV_gen01]
    have h01 : idx0 m ≠ idx1 m := by intro h; have := congrArg Fin.val h; rw [val_idx0, val_idx1] at this; omega
    simp only [h01, ↓reduceIte, wedge_zero_left, zero_sub, ← add_smul]
    have hsum : -Complex.I / 2 + Complex.I / 2 = 0 := by ring
    rw [hsum, zero_smul, wedge_zero_right, neg_zero]
  · by_cases hL : i.val = 2 * m + 3
    · have hi : i = idxLast m := Fin.ext (by rw [val_idxLast]; exact hL)
      subst hi
      rw [dGenN_idxLast, contractV_add, contractV_add, contractV_add, contractV_smul]
      have hne01 : idx0 m ≠ idx1 m := by intro h; have := congrArg Fin.val h; rw [val_idx0, val_idx1] at this; omega
      have hne21 : idx2 m ≠ idx1 m := by intro h; have := congrArg Fin.val h; rw [val_idx2, val_idx1] at this; omega
      have hw10 : contractV m (w10 (idx0 m) (idx2 m)) = 0 := by
        unfold w10; rw [contractV_wedge_gen10, contractV_gen10, contractV_gen10]; simp [hne01, hne21, wedge_zero_left, wedge_zero_right]
      have hw11 : contractV m (w11 (idx0 m) (idx0 m)) = 0 := by
        unfold w11; rw [contractV_wedge_gen10, contractV_gen10, contractV_gen01]; simp [hne01, wedge_zero_left, wedge_zero_right]
      have hOm : contractV m (omegaN m) = 0 := by
        rw [omegaN_eq, contractV_sum]; apply Finset.sum_eq_zero; intro j _
        have hs : idxSig m j ≠ idx1 m := by intro h; have := congrArg Fin.val h; rw [val_idxSig, val_idx1] at this; omega
        have ht : idxTau m j ≠ idx1 m := by intro h; have := congrArg Fin.val h; rw [val_idxTau, val_idx1] at this; omega
        unfold w10; rw [contractV_wedge_gen10, contractV_gen10, contractV_gen10]; simp [hs, ht, wedge_zero_left, wedge_zero_right]
      have hR : contractV m (formRN m) = 0 := by
        rw [formRN_eq, contractV_smul, contractV_sum]
        suffices h : (Finset.univ.sum fun j : Fin m => contractV m (w11 (idxSig m j) (idxSig m j))) = 0 by rw [h, smul_zero]
        apply Finset.sum_eq_zero; intro j _
        have hs : idxSig m j ≠ idx1 m := by intro h; have := congrArg Fin.val h; rw [val_idxSig, val_idx1] at this; omega
        unfold w11; rw [contractV_wedge_gen10, contractV_gen10, contractV_gen01]; simp [hs, wedge_zero_left, wedge_zero_right]
      rw [hw10, hw11, hOm, hR]; simp
    · rw [dGenN_eq_zero_of_ne m h2 hL, contractV_zero]

lemma contractV_conjForm_dGenN (m : ℕ) (i : Fin (2 * m + 4)) :
    contractV m (conjForm (dGenN m i)) = 0 := by
  by_cases h2 : i.val = 2
  · have hi : i = idx2 m := Fin.ext (by rw [val_idx2]; exact h2)
    subst hi
    rw [dGenN_idx2, conjForm_wedge, conjForm_gen10, conjForm_add, conjForm_gen10, conjForm_gen01,
        contractV_wedge_gen01, contractV_gen01, contractV_add, contractV_gen01, contractV_gen10]
    have h01 : idx0 m ≠ idx1 m := by intro h; have := congrArg Fin.val h; rw [val_idx0, val_idx1] at this; omega
    simp only [h01, ↓reduceIte, wedge_zero_left, zero_sub, ← add_smul]
    have hsum : Complex.I / 2 + -Complex.I / 2 = 0 := by ring
    rw [hsum, zero_smul, wedge_zero_right, neg_zero]
  · by_cases hL : i.val = 2 * m + 3
    · have hi : i = idxLast m := Fin.ext (by rw [val_idxLast]; exact hL)
      subst hi
      rw [dGenN_idxLast, conjForm_add, conjForm_add, conjForm_add, conjForm_formRN,
          conjForm_I_w11_self, contractV_add, contractV_add, contractV_add]
      have hne01 : idx0 m ≠ idx1 m := by intro h; have := congrArg Fin.val h; rw [val_idx0, val_idx1] at this; omega
      have hne21 : idx2 m ≠ idx1 m := by intro h; have := congrArg Fin.val h; rw [val_idx2, val_idx1] at this; omega
      have hw10 : contractV m (conjForm (w10 (idx0 m) (idx2 m))) = 0 := by
        unfold w10; rw [conjForm_wedge, conjForm_gen10, conjForm_gen10, contractV_wedge_gen01,
          contractV_gen01, contractV_gen01]; simp [hne01, hne21, wedge_zero_left, wedge_zero_right]
      have hw11 : contractV m (Complex.I • w11 (idx0 m) (idx0 m)) = 0 := by
        unfold w11; rw [contractV_smul, contractV_wedge_gen10, contractV_gen10, contractV_gen01]
        simp [hne01, wedge_zero_left, wedge_zero_right]
      have hOm : contractV m (conjForm (omegaN m)) = 0 := by
        rw [omegaN_eq, conjForm_sum, contractV_sum]; apply Finset.sum_eq_zero; intro j _
        have hs : idxSig m j ≠ idx1 m := by intro h; have := congrArg Fin.val h; rw [val_idxSig, val_idx1] at this; omega
        have ht : idxTau m j ≠ idx1 m := by intro h; have := congrArg Fin.val h; rw [val_idxTau, val_idx1] at this; omega
        unfold w10; rw [conjForm_wedge, conjForm_gen10, conjForm_gen10, contractV_wedge_gen01,
          contractV_gen01, contractV_gen01]; simp [hs, ht, wedge_zero_left, wedge_zero_right]
      have hR : contractV m (formRN m) = 0 := by
        rw [formRN_eq, contractV_smul, contractV_sum]
        suffices h : (Finset.univ.sum fun j : Fin m => contractV m (w11 (idxSig m j) (idxSig m j))) = 0 by rw [h, smul_zero]
        apply Finset.sum_eq_zero; intro j _
        have hs : idxSig m j ≠ idx1 m := by intro h; have := congrArg Fin.val h; rw [val_idxSig, val_idx1] at this; omega
        unfold w11; rw [contractV_wedge_gen10, contractV_gen10, contractV_gen01]; simp [hs, wedge_zero_left, wedge_zero_right]
      rw [hw10, hw11, hOm, hR]; simp
    · rw [dGenN_eq_zero_of_ne m h2 hL, conjForm_zero, contractV_zero]

/-- Cartan magic formula for the central vector `V`: `ι_V ∘ d = - d ∘ ι_V`. -/
lemma contractV_extDeriv_anticomm (m : ℕ) (α : BidegForm (2 * m + 4)) :
    contractV m (extDeriv (dGenN m) α) = -extDeriv (dGenN m) (contractV m α) := by
  have hDeg := isTotDeg_two_dGenN m
  have hmon : ∀ (I K : Finset (Fin (2 * m + 4))),
      contractV m (extDeriv (dGenN m) (mon I K)) = -extDeriv (dGenN m) (contractV m (mon I K)) := by
    intro I K
    classical
    induction I using Finset.induction with
    | empty =>
      induction K using Finset.induction with
      | empty =>
        change contractV m (extDeriv (dGenN m) (oneForm _)) = -extDeriv (dGenN m) (contractV m (oneForm _))
        simp [extDeriv_one, contractV_one, contractV_zero, extDeriv_zero]
      | insert b K hb ihK =>
        have hmon : mon ∅ (insert b K) =
            (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) • wedge (gen01 b) (mon ∅ K) := by
          rw [wedge_gen01_mon_of_notMem hb, Finset.card_empty, zero_add, smul_smul]
          have hsq : (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) = 1 := by
            norm_cast; exact neg_one_pow_mul_self_int _
          rw [hsq, one_smul]
        rw [hmon, extDeriv_smul, contractV_smul, contractV_smul, extDeriv_smul, ← smul_neg]
        congr 1
        rw [extDeriv_wedge_gen01 hDeg, contractV_sub,
            contractV_wedge (isTotDeg_conjForm (hDeg b)), contractV_conjForm_dGenN,
            wedge_zero_left, zero_add, contractV_wedge_gen01, ihK,
            contractV_wedge_gen01, extDeriv_sub, extDeriv_wedge_gen01 hDeg]
        have hdcb : extDeriv (dGenN m) (contractV m (gen01 b)) = 0 := by
          rw [contractV_gen01]; split_ifs <;> simp [extDeriv_smul, extDeriv_one, extDeriv_zero]
        have hdegcb : IsTotDeg 0 (contractV m (gen01 b)) := by
          rw [contractV_gen01]; split_ifs
          · exact isTotDeg_smul _ (isTotDeg_mon (I := ∅) (K := ∅) rfl)
          · exact isTotDeg_zero
        rw [extDeriv_wedge hDeg hdegcb, hdcb, wedge_zero_left, zero_add]
        simp only [pow_zero, Int.cast_one, one_smul, pow_two, neg_mul, one_mul, neg_neg,
          wedge_neg_right, sub_neg_eq_add]
        abel
    | insert a I ha ihI =>
      have hmon : mon (insert a I) K =
          (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) • wedge (gen10 a) (mon I K) := by
        rw [wedge_gen10_mon_of_notMem ha, smul_smul]
        have hsq : (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) = 1 := by
          norm_cast; exact neg_one_pow_mul_self_int _
        rw [hsq, one_smul]
      rw [hmon, extDeriv_smul, contractV_smul, contractV_smul, extDeriv_smul, ← smul_neg]
      congr 1
      rw [extDeriv_wedge_gen10 hDeg, contractV_sub,
          contractV_wedge (hDeg a), contractV_dGenN,
          wedge_zero_left, zero_add, contractV_wedge_gen10, ihI,
          contractV_wedge_gen10, extDeriv_sub, extDeriv_wedge_gen10 hDeg]
      have hdca : extDeriv (dGenN m) (contractV m (gen10 a)) = 0 := by
        rw [contractV_gen10]; split_ifs <;> simp [extDeriv_smul, extDeriv_one, extDeriv_zero]
      have hdegca : IsTotDeg 0 (contractV m (gen10 a)) := by
        rw [contractV_gen10]; split_ifs
        · exact isTotDeg_smul _ (isTotDeg_mon (I := ∅) (K := ∅) rfl)
        · exact isTotDeg_zero
      rw [extDeriv_wedge hDeg hdegca, hdca, wedge_zero_left, zero_add]
      simp only [pow_zero, Int.cast_one, one_smul, pow_two, neg_mul, one_mul, neg_neg,
        wedge_neg_right, sub_neg_eq_add]
      abel
  rw [form_eq_sum_mon α, extDeriv_sum, contractV_sum, contractV_sum, extDeriv_sum,
      ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro p _
  rw [extDeriv_smul, contractV_smul, contractV_smul, extDeriv_smul, hmon, smul_neg]

/-- Zero-differential algebra homomorphism `Ψ` annihilating `d(BidegForm (2*m+4))`:
`Ψ(φ^0) = φ^0`, `Ψ(φ^2) = -i φ̄^0`, `Ψ(σ^j) = σ^j`, `Ψ(τ^j) = -i σ̄^j`, `Ψ(φ^1) = Ψ(φ^{2m+3}) = 0`
(and conjugates by `Ψ(φ̄^a) = conjForm (Ψ(φ^a))`). -/
noncomputable def psiGen10 (m : ℕ) (a : Fin (2 * m + 4)) : BidegForm (2 * m + 4) :=
  if a.val = 0 then gen10 (idx0 m)
  else if a.val = 2 then (-Complex.I) • gen01 (idx0 m)
  else if 3 ≤ a.val ∧ a.val < 2 * m + 3 then
    if a.val % 2 = 1 then gen10 a
    else (-Complex.I) • gen01 (Fin.ofNat (2 * m + 4) (a.val - 1))
  else 0

noncomputable def psiHom (m : ℕ) (α : BidegForm (2 * m + 4)) : BidegForm (2 * m + 4) :=
  α.sum fun p c =>
    c • wedge
      (((List.finRange (2 * m + 4)).filter fun a => a ∈ p.1).foldr
        (fun a acc => wedge (psiGen10 m a) acc) (oneForm (2 * m + 4)))
      (((List.finRange (2 * m + 4)).filter fun b => b ∈ p.2).foldr
        (fun b acc => wedge (conjForm (psiGen10 m b)) acc) (oneForm (2 * m + 4)))

lemma isTotDeg_psiGen10 (m : ℕ) (a : Fin (2 * m + 4)) : IsTotDeg 1 (psiGen10 m a) := by
  unfold psiGen10
  split_ifs
  · exact isTotDeg_gen10 _
  · exact isTotDeg_smul _ (isTotDeg_gen01 _)
  · exact isTotDeg_gen10 _
  · exact isTotDeg_smul _ (isTotDeg_gen01 _)
  · exact isTotDeg_zero

lemma psiHom_zero (m : ℕ) : psiHom m 0 = 0 := by simp [psiHom]

lemma psiHom_add (m : ℕ) (α β : BidegForm (2 * m + 4)) :
    psiHom m (α + β) = psiHom m α + psiHom m β := by
  unfold psiHom
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂; rw [add_smul]

lemma psiHom_smul (m : ℕ) (c : ℂ) (α : BidegForm (2 * m + 4)) :
    psiHom m (c • α) = c • psiHom m α := by
  unfold psiHom
  rw [Finsupp.sum_smul_index']
  · simp only [Finsupp.sum, Finset.smul_sum, smul_eq_mul]
    apply Finset.sum_congr rfl; intro p _; rw [smul_smul]
  · intro p; simp

lemma psiHom_sum {ι : Type*} (m : ℕ) (s : Finset ι) (f : ι → BidegForm (2 * m + 4)) :
    psiHom m (s.sum f) = s.sum fun i => psiHom m (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [psiHom_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, psiHom_add, ih]

/-- Ordered foldr of odd-degree forms along a strictly increasing list of `Fin n`:
inserting an element `a ∉ l` multiplies by `(-1)^{#{x ∈ l : x < a}}`! -/
lemma foldr_wedge_insert {n : ℕ} (g : Fin n → BidegForm n) (hg : ∀ a, IsTotDeg 1 (g a))
    (l : List (Fin n)) (hsort : l.Pairwise (· < ·)) (a : Fin n) (ha : a ∉ l) :
    ((l.filter (· < a)) ++ [a] ++ (l.filter (a < ·))).foldr (fun x acc => wedge (g x) acc) (oneForm n) =
      (((-1 : ℤ) ^ (l.filter (· < a)).length : ℤ) : ℂ) •
        wedge (g a) (l.foldr (fun x acc => wedge (g x) acc) (oneForm n)) := by
  induction l with
  | nil => simp [wedge_one_right]
  | cons x rest ih =>
    have hsort' := List.pairwise_cons.mp hsort
    have hax : a ≠ x := fun h => ha (h ▸ List.mem_cons_self ..)
    have harest : a ∉ rest := fun h => ha (List.mem_cons_of_mem _ h)
    rcases lt_or_gt_of_ne hax with hlt | hgt
    · have hfx : decide (x < a) = false := decide_eq_false (not_lt_of_gt hlt)
      have hfl : rest.filter (· < a) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        have hxy : x < y := hsort'.1 y hy
        simp [not_lt_of_gt (lt_trans hlt hxy)]
      have hfr : rest.filter (a < ·) = rest := by
        rw [List.filter_eq_self]
        intro y hy
        exact decide_eq_true (lt_trans hlt (hsort'.1 y hy))
      simp [hfx, decide_eq_true hlt, hfl, hfr]
    · have hfx : decide (a < x) = false := decide_eq_false (not_lt_of_gt hgt)
      simp only [List.filter_cons, decide_eq_true hgt, ↓reduceIte, hfx, Bool.false_eq_true,
        List.cons_append, List.foldr_cons, List.length_cons]
      have hih := ih hsort'.2 harest
      rw [List.append_assoc] at hih ⊢
      rw [hih, wedge_smul_right, ← wedge_assoc,
          wedge_graded_comm (hg x) (hg a), wedge_smul_left, wedge_assoc, smul_smul]
      refine congrArg (· • _) ?_
      norm_cast
      rw [mul_one, pow_one, mul_comm, ← pow_succ']

lemma list_finRange_filter_insert {n : ℕ} (I : Finset (Fin n)) (a : Fin n) (ha : a ∉ I) :
    (List.finRange n).filter (fun x => x ∈ insert a I) =
      ((List.finRange n).filter (fun x => x ∈ I)).filter (· < a) ++ [a] ++
      ((List.finRange n).filter (fun x => x ∈ I)).filter (a < ·) := by
  have h1 : ∀ l : List (Fin n), l.Pairwise (· < ·) → a ∈ l →
      l.filter (fun x => x ∈ insert a I) =
        (l.filter (fun x => x ∈ I)).filter (· < a) ++ [a] ++
        (l.filter (fun x => x ∈ I)).filter (a < ·) := by
    intro l
    induction l with
    | nil => intro _ hm; simp at hm
    | cons x rest ih =>
      intro hs hm
      have hs' := List.pairwise_cons.mp hs
      rcases List.mem_cons.mp hm with hax | hm'
      · subst hax
        have hnot : ∀ y ∈ rest, ¬ y < a := fun y hy => not_lt_of_gt (hs'.1 y hy)
        have hlt : ∀ y ∈ rest, a < y := hs'.1
        have hfl : (rest.filter (fun y => y ∈ I)).filter (· < a) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          simp [hnot y (List.mem_of_mem_filter hy)]
        have hfr : (rest.filter (fun y => y ∈ I)).filter (a < ·) = rest.filter (fun y => y ∈ I) := by
          rw [List.filter_eq_self]
          intro y hy
          exact decide_eq_true (hlt y (List.mem_of_mem_filter hy))
        have hrestEq : rest.filter (fun y => y ∈ insert a I) = rest.filter (fun y => y ∈ I) := by
          apply List.filter_congr
          intro y hy
          have hne : y ≠ a := ne_of_gt (hlt y hy)
          simp [hne]
        have haIn : decide (a ∈ insert a I) = true := decide_eq_true (Finset.mem_insert_self a I)
        have haNot : decide (a ∈ I) = false := decide_eq_false ha
        simp only [List.filter_cons, haIn, haNot, Bool.false_eq_true, ↓reduceIte,
            hfl, hfr, hrestEq, List.nil_append, List.singleton_append]
      · have hxa : x < a := hs'.1 a hm'
        have hne : x ≠ a := ne_of_lt hxa
        have hna : ¬ a < x := not_lt_of_gt hxa
        by_cases hxI : x ∈ I
        · have hx1 : decide (x ∈ insert a I) = true := decide_eq_true (Finset.mem_insert_of_mem hxI)
          have hx2 : decide (x ∈ I) = true := decide_eq_true hxI
          simp only [List.filter_cons, hx1, hx2, decide_eq_true hxa, decide_eq_false hna,
              Bool.false_eq_true, ↓reduceIte, List.cons_append, ih hs'.2 hm']
        · have hx1 : decide (x ∈ insert a I) = false := decide_eq_false (by simp [hne, hxI])
          have hx2 : decide (x ∈ I) = false := decide_eq_false hxI
          simp only [List.filter_cons, hx1, hx2, Bool.false_eq_true, ↓reduceIte, ih hs'.2 hm']
  exact h1 (List.finRange n) (List.pairwise_lt_finRange n) (List.mem_finRange a)

lemma length_finRange_filter_lt {n : ℕ} (I : Finset (Fin n)) (a : Fin n) :
    (((List.finRange n).filter (fun x => x ∈ I)).filter (· < a)).length = posIn a I := by
  rw [List.filter_filter]
  have hnodup : ((List.finRange n).filter (fun x => decide (x < a) && decide (x ∈ I))).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  unfold posIn
  congr 1
  ext x
  simp [and_comm]

lemma length_finRange_filter_mem {n : ℕ} (I : Finset (Fin n)) :
    ((List.finRange n).filter (fun x => x ∈ I)).length = I.card := by
  have hnodup : ((List.finRange n).filter (fun x => decide (x ∈ I))).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext x
  simp

lemma isTotDeg_foldr_one {n : ℕ} (g : Fin n → BidegForm n) (hg : ∀ a, IsTotDeg 1 (g a))
    (l : List (Fin n)) :
    IsTotDeg l.length (l.foldr (fun x acc => wedge (g x) acc) (oneForm n)) := by
  induction l with
  | nil => simpa [oneForm] using isTotDeg_mon (I := ∅) (K := ∅) rfl
  | cons x rest ih =>
    simp only [List.foldr_cons, List.length_cons]
    have h := isTotDeg_wedge (hg x) ih
    rwa [add_comm] at h

lemma psiHom_mon (m : ℕ) (I K : Finset (Fin (2 * m + 4))) :
    psiHom m (mon I K) =
      wedge
        (((List.finRange (2 * m + 4)).filter fun a => a ∈ I).foldr
          (fun a acc => wedge (psiGen10 m a) acc) (oneForm (2 * m + 4)))
        (((List.finRange (2 * m + 4)).filter fun b => b ∈ K).foldr
          (fun b acc => wedge (conjForm (psiGen10 m b)) acc) (oneForm (2 * m + 4))) := by
  unfold psiHom mon
  rw [Finsupp.sum_single_index (by simp)]
  simp

lemma psiHom_one (m : ℕ) : psiHom m (oneForm (2 * m + 4)) = oneForm (2 * m + 4) := by
  have hnil : (List.finRange (2 * m + 4)).filter (fun a => a ∈ (∅ : Finset _)) = [] := by simp
  rw [oneForm, psiHom_mon, hnil, List.foldr_nil]
  exact wedge_one_left _

lemma psiHom_wedge_gen10_mon (m : ℕ) (a : Fin (2 * m + 4)) (I K : Finset (Fin (2 * m + 4))) :
    psiHom m (wedge (gen10 a) (mon I K)) = wedge (psiGen10 m a) (psiHom m (mon I K)) := by
  by_cases ha : a ∉ I
  · rw [wedge_gen10_mon_of_notMem ha, psiHom_smul, psiHom_mon, psiHom_mon,
        list_finRange_filter_insert I a ha,
        foldr_wedge_insert (psiGen10 m) (isTotDeg_psiGen10 m) _
          ((List.pairwise_lt_finRange _).filter _) a (by simp [ha]),
        length_finRange_filter_lt, wedge_smul_left, smul_smul, wedge_assoc]
    have hsq : (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) = 1 := by
      norm_cast; exact neg_one_pow_mul_self_int _
    rw [hsq, one_smul]
  · push Not at ha
    rw [wedge_gen10_mon_of_mem ha, psiHom_zero, psiHom_mon]
    have hmem : a ∉ I.erase a := Finset.notMem_erase a I
    have hIeq : I = insert a (I.erase a) := (Finset.insert_erase ha).symm
    conv_rhs => rw [hIeq, list_finRange_filter_insert (I.erase a) a hmem,
      foldr_wedge_insert (psiGen10 m) (isTotDeg_psiGen10 m) _
        ((List.pairwise_lt_finRange _).filter _) a (by simp)]
    rw [wedge_smul_left, wedge_smul_right, ← wedge_assoc, ← wedge_assoc,
        wedge_self_of_odd (isTotDeg_psiGen10 m a) ⟨0, rfl⟩, wedge_zero_left, wedge_zero_left,
        smul_zero]

lemma psiHom_wedge_gen01_mon (m : ℕ) (b : Fin (2 * m + 4)) (I K : Finset (Fin (2 * m + 4))) :
    psiHom m (wedge (gen01 b) (mon I K)) = wedge (conjForm (psiGen10 m b)) (psiHom m (mon I K)) := by
  have hdegI : IsTotDeg I.card
      (((List.finRange (2 * m + 4)).filter fun a => a ∈ I).foldr
        (fun a acc => wedge (psiGen10 m a) acc) (oneForm (2 * m + 4))) := by
    have h := isTotDeg_foldr_one (psiGen10 m) (isTotDeg_psiGen10 m)
      ((List.finRange (2 * m + 4)).filter fun a => a ∈ I)
    rwa [length_finRange_filter_mem] at h
  by_cases hb : b ∉ K
  · rw [wedge_gen01_mon_of_notMem hb, psiHom_smul, psiHom_mon, psiHom_mon,
        list_finRange_filter_insert K b hb,
        foldr_wedge_insert (fun x => conjForm (psiGen10 m x))
          (fun x => isTotDeg_conjForm (isTotDeg_psiGen10 m x)) _
          ((List.pairwise_lt_finRange _).filter _) b (by simp [hb]),
        length_finRange_filter_lt, wedge_smul_right, smul_smul, ← wedge_assoc,
        wedge_graded_comm hdegI (isTotDeg_conjForm (isTotDeg_psiGen10 m b)),
        wedge_smul_left, smul_smul, wedge_assoc]
    have hsq : (((-1 : ℤ) ^ (I.card + posIn b K) : ℤ) : ℂ) *
        (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) * (((-1 : ℤ) ^ (I.card * 1) : ℤ) : ℂ) = 1 := by
      norm_cast
      rw [mul_one, ← pow_add, ← pow_add,
          show I.card + posIn b K + posIn b K + I.card = 2 * (I.card + posIn b K) by omega,
          pow_mul]
      norm_num
    rw [hsq, one_smul]
  · push Not at hb
    rw [wedge_gen01_mon_of_mem hb, psiHom_zero, psiHom_mon]
    have hmem : b ∉ K.erase b := Finset.notMem_erase b K
    have hKeq : K = insert b (K.erase b) := (Finset.insert_erase hb).symm
    conv_rhs => rw [hKeq, list_finRange_filter_insert (K.erase b) b hmem,
      foldr_wedge_insert (fun x => conjForm (psiGen10 m x))
        (fun x => isTotDeg_conjForm (isTotDeg_psiGen10 m x)) _
        ((List.pairwise_lt_finRange _).filter _) b (by simp)]
    rw [wedge_smul_right, wedge_smul_right, ← wedge_assoc,
        wedge_graded_comm (isTotDeg_conjForm (isTotDeg_psiGen10 m b)) hdegI,
        wedge_smul_left, wedge_assoc, ← wedge_assoc (conjForm (psiGen10 m b)),
        wedge_self_of_odd (isTotDeg_conjForm (isTotDeg_psiGen10 m b)) ⟨0, rfl⟩,
        wedge_zero_left, wedge_zero_right, smul_zero, smul_zero]

lemma psiHom_wedge_gen10 (m : ℕ) (a : Fin (2 * m + 4)) (β : BidegForm (2 * m + 4)) :
    psiHom m (wedge (gen10 a) β) = wedge (psiGen10 m a) (psiHom m β) := by
  conv_lhs => rw [form_eq_sum_mon β, wedge_sum_right, psiHom_sum]
  conv_rhs => rw [form_eq_sum_mon β, psiHom_sum, wedge_sum_right]
  apply Finset.sum_congr rfl; intro p _
  rw [wedge_smul_right, psiHom_smul, psiHom_smul, wedge_smul_right, psiHom_wedge_gen10_mon]

lemma psiHom_wedge_gen01 (m : ℕ) (b : Fin (2 * m + 4)) (β : BidegForm (2 * m + 4)) :
    psiHom m (wedge (gen01 b) β) = wedge (conjForm (psiGen10 m b)) (psiHom m β) := by
  conv_lhs => rw [form_eq_sum_mon β, wedge_sum_right, psiHom_sum]
  conv_rhs => rw [form_eq_sum_mon β, psiHom_sum, wedge_sum_right]
  apply Finset.sum_congr rfl; intro p _
  rw [wedge_smul_right, psiHom_smul, psiHom_smul, wedge_smul_right, psiHom_wedge_gen01_mon]

lemma psiHom_wedge (m : ℕ) (α β : BidegForm (2 * m + 4)) :
    psiHom m (wedge α β) = wedge (psiHom m α) (psiHom m β) := by
  have hmon : ∀ I K : Finset (Fin (2 * m + 4)),
      psiHom m (wedge (mon I K) β) = wedge (psiHom m (mon I K)) (psiHom m β) := by
    intro I K
    classical
    induction I using Finset.induction with
    | empty =>
      induction K using Finset.induction with
      | empty =>
        change psiHom m (wedge (oneForm _) β) = wedge (psiHom m (oneForm _)) (psiHom m β)
        simp [wedge_one_left, psiHom_one]
      | insert b K hb ihK =>
        have hm : mon ∅ (insert b K) = (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) • wedge (gen01 b) (mon ∅ K) := by
          rw [wedge_gen01_mon_of_notMem hb, Finset.card_empty, zero_add, smul_smul]
          have hsq : (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) = 1 := by
            norm_cast; exact neg_one_pow_mul_self_int _
          rw [hsq, one_smul]
        rw [hm, wedge_smul_left, psiHom_smul, psiHom_smul, wedge_smul_left]
        congr 1
        rw [wedge_assoc, psiHom_wedge_gen01, ihK, psiHom_wedge_gen01, wedge_assoc]
    | insert a I ha ihI =>
      have hm : mon (insert a I) K = (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) • wedge (gen10 a) (mon I K) := by
        rw [wedge_gen10_mon_of_notMem ha, smul_smul]
        have hsq : (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) = 1 := by
          norm_cast; exact neg_one_pow_mul_self_int _
        rw [hsq, one_smul]
      rw [hm, wedge_smul_left, psiHom_smul, psiHom_smul, wedge_smul_left]
      congr 1
      rw [wedge_assoc, psiHom_wedge_gen10, ihI, psiHom_wedge_gen10, wedge_assoc]
  conv_lhs => rw [form_eq_sum_mon α, wedge_sum_left, psiHom_sum]
  conv_rhs => rw [form_eq_sum_mon α, psiHom_sum, wedge_sum_left]
  apply Finset.sum_congr rfl; intro p _
  rw [wedge_smul_left, psiHom_smul, psiHom_smul, wedge_smul_left, hmon]

lemma psiHom_gen10 (m : ℕ) (a : Fin (2 * m + 4)) : psiHom m (gen10 a) = psiGen10 m a := by
  have h := psiHom_wedge_gen10 m a (oneForm (2 * m + 4))
  simpa [wedge_one_right, psiHom_one] using h

lemma psiHom_gen01 (m : ℕ) (b : Fin (2 * m + 4)) : psiHom m (gen01 b) = conjForm (psiGen10 m b) := by
  have h := psiHom_wedge_gen01 m b (oneForm (2 * m + 4))
  simpa [wedge_one_right, psiHom_one] using h

lemma psiHom_dGenN (m : ℕ) (i : Fin (2 * m + 4)) : psiHom m (dGenN m i) = 0 := by
  by_cases h2 : i.val = 2
  · have hi : i = idx2 m := Fin.ext (by rw [val_idx2]; exact h2)
    subst hi
    rw [dGenN_idx2, psiHom_wedge, psiHom_add, psiHom_gen10, psiHom_gen10, psiHom_gen01]
    have hp1 : psiGen10 m (idx1 m) = 0 := by
      unfold psiGen10; simp [val_idx1]
    rw [hp1, conjForm_zero, add_zero, wedge_zero_right]
  · by_cases hL : i.val = 2 * m + 3
    · have hi : i = idxLast m := Fin.ext (by rw [val_idxLast]; exact hL)
      subst hi
      rw [dGenN_idxLast, psiHom_add, psiHom_add, psiHom_add, psiHom_smul]
      have h02 : psiHom m (w10 (idx0 m) (idx2 m)) + Complex.I • psiHom m (w11 (idx0 m) (idx0 m)) = 0 := by
        unfold w10 w11
        rw [psiHom_wedge, psiHom_wedge, psiHom_gen10, psiHom_gen10, psiHom_gen01]
        have hp0 : psiGen10 m (idx0 m) = gen10 (idx0 m) := by unfold psiGen10; simp [val_idx0]
        have hp2 : psiGen10 m (idx2 m) = (-Complex.I) • gen01 (idx0 m) := by unfold psiGen10; simp [val_idx2]
        rw [hp0, hp2, conjForm_gen10, wedge_smul_right, neg_smul, neg_add_cancel]
      have hOmR : psiHom m (omegaN m) + psiHom m (formRN m) = 0 := by
        rw [omegaN_eq, formRN_eq, psiHom_sum, psiHom_smul, psiHom_sum, Finset.smul_sum,
            ← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero; intro j _
        unfold w10 w11
        rw [psiHom_wedge, psiHom_wedge, psiHom_gen10, psiHom_gen10, psiHom_gen01]
        have hps : psiGen10 m (idxSig m j) = gen10 (idxSig m j) := by
          unfold psiGen10
          have hv := val_idxSig m j
          have hne0 : (idxSig m j).val ≠ 0 := by omega
          have hne2 : (idxSig m j).val ≠ 2 := by omega
          have hlt : 3 ≤ (idxSig m j).val ∧ (idxSig m j).val < 2 * m + 3 := by omega
          have hodd : (idxSig m j).val % 2 = 1 := by omega
          simp [hne0, hne2, hlt, hodd]
        have hpt : psiGen10 m (idxTau m j) = (-Complex.I) • gen01 (idxSig m j) := by
          unfold psiGen10
          have hv := val_idxTau m j
          have hne0 : (idxTau m j).val ≠ 0 := by omega
          have hne2 : (idxTau m j).val ≠ 2 := by omega
          have hlt : 3 ≤ (idxTau m j).val ∧ (idxTau m j).val < 2 * m + 3 := by omega
          have heven : (idxTau m j).val % 2 ≠ 1 := by omega
          have heq : Fin.ofNat (2 * m + 4) ((idxTau m j).val - 1) = idxSig m j := by
            apply Fin.ext; rw [val_idxSig]
            simp [hv, Nat.mod_eq_of_lt (by omega : 3 + 2 * j.val < 2 * m + 4)]
          simp only [hne0, hne2, hlt, and_self, heven, ↓reduceIte]
          rw [heq]
        rw [hps, hpt, conjForm_gen10, wedge_smul_right, neg_smul, neg_add_cancel]
      rw [add_assoc, hOmR, add_zero, h02]
    · rw [dGenN_eq_zero_of_ne m h2 hL, psiHom_zero]

lemma psiHom_conjForm (m : ℕ) (α : BidegForm (2 * m + 4)) :
    psiHom m (conjForm α) = conjForm (psiHom m α) := by
  have hmon : ∀ I K : Finset (Fin (2 * m + 4)),
      psiHom m (conjForm (mon I K)) = conjForm (psiHom m (mon I K)) := by
    intro I K
    classical
    induction I using Finset.induction with
    | empty =>
      induction K using Finset.induction with
      | empty =>
        change psiHom m (conjForm (oneForm _)) = conjForm (psiHom m (oneForm _))
        simp [conjForm_one, psiHom_one]
      | insert b K hb ihK =>
        have hm : mon ∅ (insert b K) = (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) • wedge (gen01 b) (mon ∅ K) := by
          rw [wedge_gen01_mon_of_notMem hb, Finset.card_empty, zero_add, smul_smul]
          have hsq : (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) = 1 := by
            norm_cast; exact neg_one_pow_mul_self_int _
          rw [hsq, one_smul]
        rw [hm, conjForm_smul, psiHom_smul, psiHom_smul, conjForm_smul, map_intCast]
        congr 1
        rw [conjForm_wedge, conjForm_gen01, psiHom_wedge_gen10, psiHom_wedge_gen01,
            conjForm_wedge, conjForm_invol, ihK]
    | insert a I ha ihI =>
      have hm : mon (insert a I) K = (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) • wedge (gen10 a) (mon I K) := by
        rw [wedge_gen10_mon_of_notMem ha, smul_smul]
        have hsq : (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) = 1 := by
          norm_cast; exact neg_one_pow_mul_self_int _
        rw [hsq, one_smul]
      rw [hm, conjForm_smul, psiHom_smul, psiHom_smul, conjForm_smul, map_intCast]
      congr 1
      rw [conjForm_wedge, conjForm_gen10, psiHom_wedge_gen01, psiHom_wedge_gen10,
          conjForm_wedge, ihI]
  conv_lhs => rw [form_eq_sum_mon α, conjForm_sum, psiHom_sum]
  conv_rhs => rw [form_eq_sum_mon α, psiHom_sum, conjForm_sum]
  apply Finset.sum_congr rfl; intro p _
  rw [conjForm_smul, psiHom_smul, psiHom_smul, conjForm_smul, hmon]

/-- `Ψ ∘ d = 0` on all of `BidegForm (2 * m + 4)`. -/
lemma psiHom_extDeriv (m : ℕ) (α : BidegForm (2 * m + 4)) :
    psiHom m (extDeriv (dGenN m) α) = 0 := by
  rw [form_eq_sum_mon α, extDeriv_sum, psiHom_sum]
  apply Finset.sum_eq_zero; intro p _
  rw [extDeriv_smul, psiHom_smul, extDeriv_mon]
  unfold extDerivBasis
  rw [psiHom_add, psiHom_sum, psiHom_sum]
  have h1 : (p.1.sum fun a => psiHom m ((((-1 : ℤ) ^ posIn a p.1 : ℤ) : ℂ) •
      wedge (dGenN m a) (mon (p.1.erase a) p.2))) = 0 := by
    apply Finset.sum_eq_zero; intro a _
    rw [psiHom_smul, psiHom_wedge, psiHom_dGenN, wedge_zero_left, smul_zero]
  have h2 : (p.2.sum fun b => psiHom m ((((-1 : ℤ) ^ (p.1.card + posIn b p.2) : ℤ) : ℂ) •
      wedge (conjForm (dGenN m b)) (mon p.1 (p.2.erase b)))) = 0 := by
    apply Finset.sum_eq_zero; intro b _
    rw [psiHom_smul, psiHom_wedge, psiHom_conjForm, psiHom_dGenN, conjForm_zero,
        wedge_zero_left, smul_zero]
  rw [h1, h2, add_zero, smul_zero]

/-- Explicit nonzero evaluation of `Ψ(ι_V(ω))` proving `[ω] ≠ 0`. -/
lemma omegaCornerN_not_exact (m : ℕ) (β : BidegForm (2 * m + 4)) :
    extDeriv (dGenN m) β ≠ omegaCornerN m := by
  intro heq
  have h0 : psiHom m (contractV m (omegaCornerN m)) = 0 := by
    rw [← heq, contractV_extDeriv_anticomm, ← neg_one_smul ℂ, psiHom_smul, psiHom_extDeriv, smul_zero]
  -- Compute `Ψ(ι_V(ω))` explicitly:
  have hOmV : contractV m (wedgePow (omegaN m) m) = 0 := by
    have h0' : contractV m (omegaN m) = 0 := by
      rw [omegaN_eq, contractV_sum]; apply Finset.sum_eq_zero; intro j _
      have hs : idxSig m j ≠ idx1 m := by intro h; have := congrArg Fin.val h; rw [val_idxSig, val_idx1] at this; omega
      have ht : idxTau m j ≠ idx1 m := by intro h; have := congrArg Fin.val h; rw [val_idxTau, val_idx1] at this; omega
      unfold w10; rw [contractV_wedge_gen10, contractV_gen10, contractV_gen10]; simp [hs, ht, wedge_zero_left, wedge_zero_right]
    have hrec : ∀ k, contractV m (wedgePow (omegaN m) k) = 0 := by
      intro k; induction k with
      | zero => exact contractV_one m
      | succ k ih =>
        rw [wedgePow, contractV_wedge (isTotDeg_omegaN m), h0', ih, wedge_zero_left, wedge_zero_right, smul_zero, add_zero]
    exact hrec m
  have hne01 : idx0 m ≠ idx1 m := by intro h; have := congrArg Fin.val h; rw [val_idx0, val_idx1] at this; omega
  have hne21 : idx2 m ≠ idx1 m := by intro h; have := congrArg Fin.val h; rw [val_idx2, val_idx1] at this; omega
  have hι : contractV m (omegaCornerN m) =
      (Complex.I / 2) • wedge (gen10 (idx0 m)) (wedge (gen10 (idx2 m)) (wedgePow (omegaN m) m)) := by
    unfold omegaCornerN
    rw [contractV_wedge_gen10, contractV_gen10, ite_eq_right_iff.mpr (fun h => absurd h hne01),
        wedge_zero_left, zero_sub,
        contractV_wedge_gen10, contractV_gen10, ite_eq_left_iff.mpr (fun h => absurd rfl h),
        wedge_smul_left, wedge_one_left,
        contractV_wedge_gen10, contractV_gen10, ite_eq_right_iff.mpr (fun h => absurd h hne21),
        wedge_zero_left, zero_sub,
        hOmV, wedge_zero_right, neg_zero, wedge_zero_right, sub_zero, wedge_smul_right,
        ← neg_smul, show -(-Complex.I / 2) = Complex.I / 2 by ring]
  rw [hι, psiHom_smul, psiHom_wedge, psiHom_wedge, psiHom_gen10, psiHom_gen10] at h0
  have hp0 : psiGen10 m (idx0 m) = gen10 (idx0 m) := by unfold psiGen10; simp [val_idx0]
  have hp2 : psiGen10 m (idx2 m) = (-Complex.I) • gen01 (idx0 m) := by unfold psiGen10; simp [val_idx2]
  rw [hp0, hp2, wedge_smul_left, wedge_smul_right, smul_smul] at h0
  have hpsiOm : psiHom m (omegaN m) = (-Complex.I) • Finset.univ.sum fun j : Fin m =>
      w11 (idxSig m j) (idxSig m j) := by
    rw [omegaN_eq, psiHom_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro j _
    unfold w10 w11
    rw [psiHom_wedge, psiHom_gen10, psiHom_gen10]
    have hps : psiGen10 m (idxSig m j) = gen10 (idxSig m j) := by
      unfold psiGen10; have hv := val_idxSig m j
      simp [show (idxSig m j).val ≠ 0 by omega, show (idxSig m j).val ≠ 2 by omega,
        show 3 ≤ (idxSig m j).val ∧ (idxSig m j).val < 2 * m + 3 by omega,
        show (idxSig m j).val % 2 = 1 by omega]
    have hpt : psiGen10 m (idxTau m j) = (-Complex.I) • gen01 (idxSig m j) := by
      unfold psiGen10; have hv := val_idxTau m j
      have hne0 : (idxTau m j).val ≠ 0 := by omega
      have hne2 : (idxTau m j).val ≠ 2 := by omega
      have hlt : 3 ≤ (idxTau m j).val ∧ (idxTau m j).val < 2 * m + 3 := by omega
      have heven : (idxTau m j).val % 2 ≠ 1 := by omega
      have heq : Fin.ofNat (2 * m + 4) ((idxTau m j).val - 1) = idxSig m j := by
        apply Fin.ext; rw [val_idxSig]; simp [hv, Nat.mod_eq_of_lt (by omega : 3 + 2 * j.val < 2 * m + 4)]
      simp only [hne0, hne2, hlt, and_self, heven, ↓reduceIte]
      rw [heq]
    rw [hps, hpt, wedge_smul_right]
  have hpsiPow : ∀ k, psiHom m (wedgePow (omegaN m) k) = wedgePow (psiHom m (omegaN m)) k := by
    intro k; induction k with
    | zero => exact psiHom_one m
    | succ k ih => rw [wedgePow, wedgePow, psiHom_wedge, ih]
  rw [hpsiPow m, hpsiOm] at h0
  -- Evaluate `(∑ j, w11 (σ^j) (σ^j))^m` = `m! • mon S S` where `S = {σ^0, ..., σ^{m-1}}`!
  have hpowScale : ∀ (c : ℂ) (α : BidegForm (2 * m + 4)) (k : ℕ),
      wedgePow (c • α) k = (c ^ k) • wedgePow α k := by
    intro c α k; induction k with
    | zero => simp [wedgePow]
    | succ k ih => rw [wedgePow, wedgePow, ih, wedge_smul_left, wedge_smul_right, smul_smul, pow_succ']
  rw [hpowScale, wedge_smul_right, wedge_smul_right, smul_smul] at h0
  -- Let `S_k = Finset.univ.image (fun j : Fin k => idxSig m ⟨j.val, ...⟩)`:
  -- Prove for any finite set `T : Finset (Fin (2 * m + 4))`,
  -- `wedgePow (T.sum fun a => w11 a a) T.card = (T.card.factorial : ℂ) • ((-1)^(...) • mon T T)`!
  have hSumPow : ∀ (T : Finset (Fin (2 * m + 4))),
      ∃ sgn : ℤ, (sgn = 1 ∨ sgn = -1) ∧
        wedgePow (T.sum fun a => w11 a a) T.card = ((T.card.factorial : ℂ) * (sgn : ℂ)) • mon T T := by
    intro T
    classical
    induction T using Finset.induction with
    | empty =>
      refine ⟨1, Or.inl rfl, ?_⟩
      simp [wedgePow, oneForm]
    | insert a S ha ih =>
      obtain ⟨sgn, hsgn, hS⟩ := ih
      -- Expand `(w11 a a + ∑_{x ∈ S} w11 x x)^{|S|+1}` using `w11 a a ∧ w11 a a = 0` and `(∑_{x ∈ S} w11 x x)^{|S|+1} = 0`!
      set A := w11 a a
      set B := S.sum fun x => w11 x x
      have hA2 : wedge A A = 0 := by
        unfold A w11
        rw [wedge_assoc, ← wedge_assoc (gen01 a),
            wedge_gen01_gen10_comm a a,
            wedge_neg_left, wedge_neg_right, ← wedge_assoc (gen10 a),
            ← wedge_assoc (gen10 a), wedge_gen10_self,
            wedge_zero_left, wedge_zero_left, neg_zero]
      have hAdeg : IsTotDeg 2 A := (isBideg_w11 a a).isTotDeg
      have hAB : wedge A B = wedge B A := wedge_comm_two_left hAdeg
      have hbinom : ∀ r : ℕ, wedgePow (A + B) (r + 1) =
          wedgePow B (r + 1) + ((r + 1 : ℕ) : ℂ) • wedge A (wedgePow B r) := by
        intro r; induction r with
        | zero => simp [wedgePow, wedge_one_right, add_comm]
        | succ r ihr =>
          rw [wedgePow, ihr, wedge_add_left, wedge_add_right, wedge_add_right,
              wedge_smul_right, wedge_smul_right, ← wedge_assoc A A, hA2, wedge_zero_left,
              smul_zero, add_zero, ← wedge_assoc B A, ← hAB, wedge_assoc A B,
              show wedge B (wedgePow B (r + 1)) = wedgePow B (r + 2) from rfl,
              show wedge B (wedgePow B r) = wedgePow B (r + 1) from rfl,
              show r + 1 + 1 = r + 2 by omega]
          push_cast
          rw [add_smul, one_smul, add_smul, show (2 : ℂ) • wedge A (wedgePow B (r + 1)) =
            wedge A (wedgePow B (r + 1)) + wedge A (wedgePow B (r + 1)) by rw [two_smul]]
          abel
      have hBkill : wedgePow B (S.card + 1) = 0 := by
        rw [wedgePow, hS, wedge_smul_right]
        suffices hz : wedge B (mon S S) = 0 by rw [hz, smul_zero]
        unfold B
        rw [wedge_sum_left]
        apply Finset.sum_eq_zero; intro x hx
        unfold w11
        rw [wedge_assoc, wedge_gen01_mon_of_mem hx, wedge_zero_right]
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, hbinom S.card, hBkill,
          zero_add, hS, wedge_smul_right]
      have hAw : wedge A (mon S S) = (((-1 : ℤ) ^ (S.card + posIn a S + posIn a S) : ℤ) : ℂ) •
          mon (insert a S) (insert a S) := by
        unfold A w11
        rw [wedge_assoc, wedge_gen01_mon_of_notMem ha, wedge_smul_right,
            wedge_gen10_mon_of_notMem ha, smul_smul]
        refine congrArg (· • _) ?_
        norm_cast; rw [← pow_add]
      rw [hAw, smul_smul, smul_smul]
      refine ⟨sgn * (-1 : ℤ) ^ (S.card + posIn a S + posIn a S), ?_, ?_⟩
      · rcases Nat.even_or_odd' (S.card + posIn a S + posIn a S) with ⟨t, ht | ht⟩
        · rw [ht, pow_mul]; norm_num; exact hsgn
        · rw [ht, pow_add, pow_mul]; norm_num; rcases hsgn with rfl | rfl <;> simp
      · refine congrArg (· • _) ?_
        rw [Nat.factorial_succ]
        push_cast
        ring
  let sigSet : Finset (Fin (2 * m + 4)) := Finset.univ.image (idxSig m)
  have hsigInj : Function.Injective (idxSig m) := by
    intro j₁ j₂ h
    have hv := congrArg Fin.val h
    rw [val_idxSig, val_idxSig] at hv
    exact Fin.ext (by omega)
  have hsigCard : sigSet.card = m := by
    rw [Finset.card_image_of_injective _ hsigInj, Finset.card_fin]
  have hsigSum : (Finset.univ.sum fun j : Fin m => w11 (idxSig m j) (idxSig m j)) =
      sigSet.sum fun a => w11 a a := by
    rw [Finset.sum_image (fun x _ y _ h => hsigInj h)]
  have hpowSig : wedgePow (Finset.univ.sum fun j : Fin m => w11 (idxSig m j) (idxSig m j)) m =
      wedgePow (sigSet.sum fun a => w11 a a) sigSet.card := by
    rw [hsigSum, hsigCard]
  rw [hpowSig] at h0
  obtain ⟨sgn, hsgn, hpowEq⟩ := hSumPow sigSet
  rw [hpowEq, wedge_smul_right, wedge_smul_right, smul_smul] at h0
  have h0NotMem : idx0 m ∉ sigSet := by
    simp only [sigSet, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j h
    have hv := congrArg Fin.val h
    rw [val_idxSig, val_idx0] at hv; omega
  rw [wedge_gen01_mon_of_notMem h0NotMem, wedge_smul_right,
      wedge_gen10_mon_of_notMem h0NotMem, smul_smul, smul_smul] at h0
  have hmonNe : mon (insert (idx0 m) sigSet) (insert (idx0 m) sigSet) ≠ 0 := mon_ne_zero _ _
  have hcoeff0 := (smul_eq_zero.mp h0).resolve_right hmonNe
  have hc1 : Complex.I / 2 ≠ 0 := by
    intro h
    have := congrArg (· * 2) h
    simp [Complex.I_ne_zero] at this
  have hc2 : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have hc3 : (-Complex.I : ℂ) ^ m ≠ 0 := pow_ne_zero m hc2
  have hc4 : (sigSet.card.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc5 : (sgn : ℂ) ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
  have hc6 : (((-1 : ℤ) ^ (sigSet.card + posIn (idx0 m) sigSet) : ℤ) : ℂ) ≠ 0 := by
    norm_cast; exact pow_ne_zero _ (by norm_num)
  have hc7 : (((-1 : ℤ) ^ posIn (idx0 m) sigSet : ℤ) : ℂ) ≠ 0 := by
    norm_cast; exact pow_ne_zero _ (by norm_num)
  have hprod : (Complex.I / 2 * -Complex.I * (-Complex.I) ^ m *
      ((sigSet.card.factorial : ℂ) * (sgn : ℂ)) *
      (((-1 : ℤ) ^ (sigSet.card + posIn (idx0 m) sigSet) : ℤ) : ℂ) *
      (((-1 : ℤ) ^ posIn (idx0 m) sigSet : ℤ) : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hc1 hc2) hc3) (mul_ne_zero hc4 hc5)) hc6) hc7
  exact hprod (by linear_combination hcoeff0)

/-! ### Step 4: Exact Uniqueness (`b_{2m+3}^{2m+3, 2m+3}(N_{2m+4}) = 1`) -/

/-- Support decomposition of a wedge product. -/
lemma support_wedge_mem {n : ℕ} {α β : BidegForm n} {b : BidegBasis n}
    (hb : b ∈ (wedge α β).support) :
    ∃ p ∈ α.support, ∃ q ∈ β.support,
      Disjoint p.1 q.1 ∧ Disjoint p.2 q.2 ∧ b = (p.1 ∪ q.1, p.2 ∪ q.2) := by
  unfold wedge at hb
  obtain ⟨p, hp, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb)
  obtain ⟨q, hq, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1)
  have h3 := Finsupp.support_smul h2
  rw [wedgeBasis_eq_smul_mon] at h3
  split_ifs at h3 with hdisj
  · have h4 := Finsupp.support_smul h3
    rw [support_mon, Finset.mem_singleton] at h4
    exact ⟨p, hp, q, hq, hdisj.1, hdisj.2, h4⟩
  · simp at h3

/-- Exact uniqueness: every `d`-closed `(2m+3, 0)`-form `ξ` with `ξ + ζ = d γ`
(`ζ ∈ Λ^{0, 2m+3}`) is a scalar multiple of `omegaCornerN m`. -/
lemma corner_unique_N (m : ℕ) (ξ : BidegForm (2 * m + 4))
    (hξ : IsCornerRefinedClass (extDeriv (dGenN m)) ξ) :
    ∃ (c : ℂ) (β : BidegForm (2 * m + 4)),
      IsTotDeg (2 * m + 2) β ∧ ξ = c • omegaCornerN m + extDeriv (dGenN m) β := by
  obtain ⟨hξB, _, ζ, γ, hζB, _, hγD, hdγ⟩ := hξ
  have hOmTop : ∃ cOm : ℂ, cOm ≠ 0 ∧
      omegaCornerN m = cOm • mon (Finset.univ.erase (idxLast m)) ∅ := by
    have hne : omegaCornerN m ≠ 0 := fun h0 =>
      omegaCornerN_not_exact m 0 (by rw [extDeriv_zero, h0])
    have hsupp : ∀ b ∈ (omegaCornerN m).support, b = (Finset.univ.erase (idxLast m), ∅) := by
      intro b hb
      have hbB := isBideg_omegaCornerN m b hb
      have hbK : b.2 = ∅ := Finset.card_eq_zero.mp hbB.2
      have hnotL : idxLast m ∉ b.1 := by
        unfold omegaCornerN at hb
        obtain ⟨p0, hp0, q0, hq0, _, _, hb0⟩ := support_wedge_mem hb
        rw [gen10, support_mon, Finset.mem_singleton] at hp0; subst hp0
        obtain ⟨p1, hp1, q1, hq1, _, _, hq0eq⟩ := support_wedge_mem hq0
        rw [gen10, support_mon, Finset.mem_singleton] at hp1; subst hp1
        obtain ⟨p2, hp2, q2, hq2, _, _, hq1eq⟩ := support_wedge_mem hq1
        rw [gen10, support_mon, Finset.mem_singleton] at hp2; subst hp2
        rw [hb0, hq0eq, hq1eq]
        simp only [Finset.mem_union, Finset.mem_singleton]
        rintro (h0 | h1 | h2 | hOm)
        · have hv := congrArg Fin.val h0; rw [val_idxLast, val_idx0] at hv; omega
        · have hv := congrArg Fin.val h1; rw [val_idxLast, val_idx1] at hv; omega
        · have hv := congrArg Fin.val h2; rw [val_idxLast, val_idx2] at hv; omega
        · obtain ⟨hsub, _, _⟩ := support_wedgePow_omegaN_subset m m hq2
          have hmemP := hsub hOm
          simp only [pairSetN, Finset.mem_filter, Finset.mem_univ, true_and, val_idxLast] at hmemP
          omega
      have hsub : b.1 ⊆ Finset.univ.erase (idxLast m) := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun h => hnotL (h ▸ hx), Finset.mem_univ x⟩
      have hcard : (Finset.univ.erase (idxLast m)).card = 2 * m + 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
      have hb1 : b.1 = Finset.univ.erase (idxLast m) :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hbB.1])
      exact Prod.ext hb1 hbK
    refine ⟨omegaCornerN m (Finset.univ.erase (idxLast m), ∅), ?_, ?_⟩
    · intro h0
      apply hne
      ext b
      by_cases hb : b ∈ (omegaCornerN m).support
      · rw [hsupp b hb]; exact h0
      · exact Finsupp.notMem_support_iff.mp hb
    · ext b
      by_cases hb : b = (Finset.univ.erase (idxLast m), ∅)
      · subst hb; simp [mon]
      · have hnot : b ∉ (omegaCornerN m).support := fun hm => hb (hsupp b hm)
        rw [Finsupp.notMem_support_iff.mp hnot]
        simp [mon, Ne.symm hb]
  obtain ⟨cOm, hcOm, hOmEq⟩ := hOmTop
  -- Now show every `(I, ∅)` with `I.card = 2m+3` and `idxLast m ∈ I` has `ξ (I, ∅) = 0`!
  suffices hvanish : ∀ (a : Fin (2 * m + 4)), a ≠ idxLast m →
      ξ (Finset.univ.erase a, ∅) = 0 by
    refine ⟨ξ (Finset.univ.erase (idxLast m), ∅) / cOm, 0, isTotDeg_zero, ?_⟩
    rw [extDeriv_zero, add_zero, hOmEq, smul_smul, div_mul_cancel₀ _ hcOm]
    ext b
    by_cases hb : b = (Finset.univ.erase (idxLast m), ∅)
    · subst hb; simp [mon]
    · simp only [Finsupp.smul_apply, smul_eq_mul, mon_apply, Ne.symm hb, ↓reduceIte, mul_zero]
      by_contra hne
      have hmem : b ∈ ξ.support := Finsupp.mem_support_iff.mpr hne
      obtain ⟨hb1, hb2⟩ := hξB b hmem
      have hbK : b.2 = ∅ := Finset.card_eq_zero.mp hb2
      have hcompl : (Finset.univ \ b.1).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hb1]; omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcompl
      have hb1Eq : b.1 = Finset.univ.erase a := by
        ext x
        have hx : x ∈ Finset.univ \ b.1 ↔ x = a := by rw [ha, Finset.mem_singleton]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase] at hx ⊢
        tauto
      have haNe : a ≠ idxLast m := by
        intro heq; subst heq; exact hb (Prod.ext hb1Eq hbK)
      have hbEq : b = (Finset.univ.erase a, ∅) := Prod.ext hb1Eq hbK
      rw [hbEq] at hne
      exact hne (hvanish a haNe)
  -- Proof of `hvanish`: inspect `(extDeriv (dGenN m) γ) b` at `b = (univ.erase a, ∅)` and at
  -- `b' = ((univ.erase (idx1 m)).erase (idx2 m), {idx1 m})`!
  -- Key observation: `d(mon I K) (univ.erase a, ∅)` (for `a ≠ idxLast m`, so `idxLast m ∈ univ.erase a`):
  -- Because NO `dGenN m i` contains `idxLast m`, the ONLY way `extDerivBasis (dGenN m) I K` can
  -- produce a monomial `(J, ∅)` containing `idxLast m` is from a term `(I, ∅)` that ALREADY contains
  -- `idxLast m`, differentiating `idx2 m ∈ I` via `w10 (idx0 m) (idx1 m)`!
  -- Wait: check that!
  -- For ANY `I, K` with `|I| + |K| = 2m + 2`:
  -- (A) `extDerivBasis (dGenN m) I K (univ.erase a, ∅) = 0` for EVERY `a ∉ {idx2 m, idxLast m}`!
  -- Let's verify (A) for ANY `I, K`:
  have hd_last_zero : ∀ (I K : Finset (Fin (2 * m + 4))) (a : Fin (2 * m + 4)),
      a ≠ idxLast m → a ≠ idx2 m →
      extDeriv (dGenN m) (mon I K) (Finset.univ.erase a, ∅) = 0 := by
    intro I K a haL ha2
    by_contra hne
    have hmem : (Finset.univ.erase a, ∅) ∈ (extDeriv (dGenN m) (mon I K)).support :=
      Finsupp.mem_support_iff.mpr hne
    rw [extDeriv_mon] at hmem
    unfold extDerivBasis at hmem
    rcases Finset.mem_union.mp (Finsupp.support_add hmem) with h1 | h2
    · obtain ⟨x, hxI, hxm⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1)
      have hxm' := Finsupp.support_smul hxm
      unfold wedge at hxm'
      obtain ⟨p, hp, hm1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hxm')
      obtain ⟨q, hq, hm2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hm1)
      have hm3 := Finsupp.support_smul hm2
      rw [support_mon, Finset.mem_singleton] at hq; subst hq
      rw [wedgeBasis_eq_smul_mon] at hm3
      split_ifs at hm3 with hdisj
      · have hm4 := Finsupp.support_smul hm3
        rw [support_mon, Finset.mem_singleton] at hm4
        have hIeq : p.1 ∪ I.erase x = Finset.univ.erase a := (Prod.mk.inj hm4).1.symm
        have hKeq : p.2 ∪ K = ∅ := (Prod.mk.inj hm4).2.symm
        have hpK : p.2 = ∅ := Finset.union_eq_empty.mp hKeq |>.1
        -- `p ∈ (dGenN m x).support` with `p.2 = ∅`, so `x = idx2 m` or `x = idxLast m`!
        by_cases hx2 : x.val = 2
        · have hxEq : x = idx2 m := Fin.ext (by rw [val_idx2]; exact hx2)
          subst hxEq
          rw [dGenN_idx2, wedge_add_right] at hp
          rcases Finset.mem_union.mp (Finsupp.support_add hp) with hw10 | hw11
          · obtain ⟨hp1, _⟩ := support_w10_subset _ _ hw10
            have h2in : idx2 m ∈ p.1 ∪ I.erase (idx2 m) := hIeq.symm ▸ Finset.mem_erase.mpr ⟨ha2.symm, Finset.mem_univ _⟩
            rcases Finset.mem_union.mp h2in with h2p | h2e
            · rcases hp1 (idx2 m) h2p with h | h
              · have hv := congrArg Fin.val h; rw [val_idx2, val_idx0] at hv; omega
              · have hv := congrArg Fin.val h; rw [val_idx2, val_idx1] at hv; omega
            · exact (Finset.notMem_erase _ _) h2e
          · obtain ⟨_, hp2⟩ := support_w11_subset _ _ hw11
            have hc : p.2.card = 1 := (isBideg_w11 _ _ p hw11).2
            rw [hpK] at hc; simp at hc
        · by_cases hxL : x.val = 2 * m + 3
          · have hxEq : x = idxLast m := Fin.ext (by rw [val_idxLast]; exact hxL)
            subst hxEq
            have hLin : idxLast m ∈ p.1 ∪ I.erase (idxLast m) :=
              hIeq.symm ▸ Finset.mem_erase.mpr ⟨haL.symm, Finset.mem_univ _⟩
            rcases Finset.mem_union.mp hLin with hLp | hLe
            · -- `idxLast m` is NEVER in `(dGenN m (idxLast m)).support` by 3-step nilpotency!
              obtain ⟨filt, _, hfilt⟩ := isNilpotentStep_dGenN m
              exact Nat.lt_irrefl _ ((hfilt (idxLast m) p hp).1 (idxLast m) hLp)
            · exact (Finset.notMem_erase _ _) hLe
          · rw [dGenN_eq_zero_of_ne m hx2 hxL] at hp; simp at hp
      · simp at hm3
    · obtain ⟨y, hyK, hym⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h2)
      have hym' := Finsupp.support_smul hym
      unfold wedge at hym'
      obtain ⟨p, hp, hm1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hym')
      obtain ⟨q, hq, hm2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hm1)
      have hm3 := Finsupp.support_smul hm2
      rw [support_mon, Finset.mem_singleton] at hq; subst hq
      rw [wedgeBasis_eq_smul_mon] at hm3
      split_ifs at hm3 with hdisj
      · have hm4 := Finsupp.support_smul hm3
        rw [support_mon, Finset.mem_singleton] at hm4
        have hKeq : p.2 ∪ K.erase y = ∅ := (Prod.mk.inj hm4).2.symm
        have hpK : p.2 = ∅ := (Finset.union_eq_empty.mp hKeq).1
        rw [form_eq_sum_mon (dGenN m y), conjForm_sum] at hp
        obtain ⟨r, hr, hrm⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hp)
        rw [conjForm_smul, conjForm_mon, smul_smul] at hrm
        have hrm' := Finsupp.support_smul hrm
        rw [support_mon, Finset.mem_singleton] at hrm'
        have hr1 : r.1 = ∅ := by rw [← (Prod.mk.inj hrm').2]; exact hpK
        rcases (isIntegrableDGA_dGenN m).1 y r hr with ⟨hc1, _⟩ | ⟨hc1, _⟩ <;> simp [hr1] at hc1
      · simp at hm3
  -- Now prove `hvanish a haL`!
  intro a haL
  by_cases ha2 : a = idx2 m
  · subst ha2
    -- This is the `a = idx2 m` case: compare `(d γ)` at `(univ.erase (idx2 m), ∅)` and at
    -- `((univ.erase (idx1 m)).erase (idx2 m), {idx1 m})`!
    let I3 : Finset (Fin (2 * m + 4)) := (Finset.univ.erase (idx0 m)).erase (idx1 m)
    -- Step 4.1: `(d γ) (univ.erase (idx2 m), ∅) = ± γ (I3, ∅)`!
    -- Step 4.2: `(d γ) ((univ.erase (idx1 m)).erase (idx2 m), {idx1 m}) = ± γ (I3, ∅)`!
    -- And `ξ + ζ` vanishes at `((univ.erase (idx1 m)).erase (idx2 m), {idx1 m})` (bidegree `(2m+2, 1)`!)
    -- so `γ (I3, ∅) = 0`, hence `ξ (univ.erase (idx2 m), ∅) = 0`!
    let bTarget1 : BidegBasis (2 * m + 4) := (Finset.univ.erase (idx2 m), ∅)
    let bTarget2 : BidegBasis (2 * m + 4) := ((Finset.univ.erase (idx1 m)).erase (idx2 m), {idx1 m})
    -- Show ONLY `(I3, ∅)` in `γ.support` contributes to `bTarget1` AND to `bTarget2`!
    have hOnly1 : ∀ (I K : Finset (Fin (2 * m + 4))), (I, K) ≠ (I3, ∅) →
        extDeriv (dGenN m) (mon I K) bTarget1 = 0 := by
      intro I K hneIK
      by_contra hne
      have hmem : bTarget1 ∈ (extDeriv (dGenN m) (mon I K)).support := Finsupp.mem_support_iff.mpr hne
      rw [extDeriv_mon] at hmem; unfold extDerivBasis at hmem
      rcases Finset.mem_union.mp (Finsupp.support_add hmem) with h1 | h2
      · obtain ⟨x, hxI, hxm⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1)
        have hxm' := Finsupp.support_smul hxm; unfold wedge at hxm'
        obtain ⟨p, hp, hm1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hxm')
        obtain ⟨q, hq, hm2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hm1)
        have hm3 := Finsupp.support_smul hm2
        rw [support_mon, Finset.mem_singleton] at hq; subst hq
        rw [wedgeBasis_eq_smul_mon] at hm3
        split_ifs at hm3 with hdisj
        · have hm4 := Finsupp.support_smul hm3
          rw [support_mon, Finset.mem_singleton] at hm4
          have hIeq : p.1 ∪ I.erase x = Finset.univ.erase (idx2 m) := (Prod.mk.inj hm4).1.symm
          have hKeq : p.2 ∪ K = ∅ := (Prod.mk.inj hm4).2.symm
          have hK0 : K = ∅ := (Finset.union_eq_empty.mp hKeq).2
          have hpK : p.2 = ∅ := (Finset.union_eq_empty.mp hKeq).1
          by_cases hx2 : x.val = 2
          · have hxEq : x = idx2 m := Fin.ext (by rw [val_idx2]; exact hx2)
            subst hxEq
            rw [dGenN_idx2, wedge_add_right] at hp
            rcases Finset.mem_union.mp (Finsupp.support_add hp) with hw10 | hw11
            · obtain ⟨hp1, _⟩ := support_w10_subset _ _ hw10
              have hp1Eq : p.1 = {idx0 m, idx1 m} := by
                have hc : p.1.card = 2 := (isBideg_w10 _ _ p hw10).1
                have hsub : p.1 ⊆ {idx0 m, idx1 m} := fun z hz => by
                  rcases hp1 z hz with rfl | rfl <;> simp
                have hc2 : ({idx0 m, idx1 m} : Finset (Fin (2 * m + 4))).card = 2 := by
                  rw [Finset.card_pair]; intro h; have hv := congrArg Fin.val h; rw [val_idx0, val_idx1] at hv; omega
                exact Finset.eq_of_subset_of_card_le hsub (by rw [hc2, hc])
              -- Since `p.1 ∪ I.erase (idx2 m) = univ.erase (idx2 m)` and disjoint, `I.erase (idx2 m) = I3.erase (idx2 m)`, so `I = I3`!
              have hIeq3 : I = I3 := by
                ext z
                by_cases hz2 : z = idx2 m
                · subst hz2
                  have h2I3 : idx2 m ∈ I3 := by
                    simp only [I3, Finset.mem_erase, Finset.mem_univ, and_true]
                    constructor <;> (intro h; have hv := congrArg Fin.val h; simp [val_idx0, val_idx1, val_idx2] at hv)
                  simp [hxI, h2I3]
                · by_cases hz0 : z = idx0 m
                  · subst hz0
                    have hznot : idx0 m ∉ I.erase (idx2 m) := Finset.disjoint_left.mp hdisj.1 (by rw [hp1Eq]; simp)
                    have hznotI : idx0 m ∉ I := fun h => hznot (Finset.mem_erase.mpr ⟨hz2, h⟩)
                    simp [hznotI, I3]
                  · by_cases hz1 : z = idx1 m
                    · subst hz1
                      have hznot : idx1 m ∉ I.erase (idx2 m) := Finset.disjoint_left.mp hdisj.1 (by rw [hp1Eq]; simp)
                      have hznotI : idx1 m ∉ I := fun h => hznot (Finset.mem_erase.mpr ⟨hz2, h⟩)
                      simp [hznotI, I3]
                    · have hzU : z ∈ p.1 ∪ I.erase (idx2 m) := hIeq.symm ▸ Finset.mem_erase.mpr ⟨hz2, Finset.mem_univ z⟩
                      have hzp : z ∉ p.1 := by rw [hp1Eq]; simp [hz0, hz1]
                      have hzI : z ∈ I := Finset.mem_of_mem_erase ((Finset.mem_union.mp hzU).resolve_left hzp)
                      simp [hzI, I3, hz0, hz1]
              exact hneIK (Prod.ext hIeq3 hK0)
            · have hc : p.2.card = 1 := (isBideg_w11 _ _ p hw11).2
              rw [hpK] at hc; simp at hc
          · by_cases hxL : x.val = 2 * m + 3
            · have hxEq : x = idxLast m := Fin.ext (by rw [val_idxLast]; exact hxL)
              subst hxEq
              have hLin : idxLast m ∈ p.1 ∪ I.erase (idxLast m) :=
                hIeq.symm ▸ Finset.mem_erase.mpr ⟨haL.symm, Finset.mem_univ _⟩
              rcases Finset.mem_union.mp hLin with hLp | hLe
              · obtain ⟨filt, _, hfilt⟩ := isNilpotentStep_dGenN m
                exact Nat.lt_irrefl _ ((hfilt (idxLast m) p hp).1 (idxLast m) hLp)
              · exact (Finset.notMem_erase _ _) hLe
            · rw [dGenN_eq_zero_of_ne m hx2 hxL] at hp; simp at hp
        · simp at hm3
      · obtain ⟨y, _, hym⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h2)
        have hym' := Finsupp.support_smul hym; unfold wedge at hym'
        obtain ⟨p, hp, hm1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hym')
        obtain ⟨q, hq, hm2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hm1)
        have hm3 := Finsupp.support_smul hm2
        rw [support_mon, Finset.mem_singleton] at hq; subst hq
        rw [wedgeBasis_eq_smul_mon] at hm3
        split_ifs at hm3 with hdisj
        · have hm4 := Finsupp.support_smul hm3
          rw [support_mon, Finset.mem_singleton] at hm4
          have hpK : p.2 = ∅ := (Finset.union_eq_empty.mp (Prod.mk.inj hm4).2.symm).1
          rw [form_eq_sum_mon (dGenN m y), conjForm_sum] at hp
          obtain ⟨r, hr, hrm⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hp)
          rw [conjForm_smul, conjForm_mon, smul_smul] at hrm
          have hrm' := Finsupp.support_smul hrm
          rw [support_mon, Finset.mem_singleton] at hrm'
          have hr1 : r.1 = ∅ := by rw [← (Prod.mk.inj hrm').2]; exact hpK
          rcases (isIntegrableDGA_dGenN m).1 y r hr with ⟨hc1, _⟩ | ⟨hc1, _⟩ <;> simp [hr1] at hc1
        · simp at hm3
    have hOnly2 : ∀ (I K : Finset (Fin (2 * m + 4))), (I, K) ≠ (I3, ∅) →
        extDeriv (dGenN m) (mon I K) bTarget2 = 0 := by
      intro I K hneIK
      by_contra hne
      have hmem : bTarget2 ∈ (extDeriv (dGenN m) (mon I K)).support := Finsupp.mem_support_iff.mpr hne
      rw [extDeriv_mon] at hmem; unfold extDerivBasis at hmem
      rcases Finset.mem_union.mp (Finsupp.support_add hmem) with h1 | h2
      · obtain ⟨x, hxI, hxm⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1)
        have hxm' := Finsupp.support_smul hxm; unfold wedge at hxm'
        obtain ⟨p, hp, hm1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hxm')
        obtain ⟨q, hq, hm2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hm1)
        have hm3 := Finsupp.support_smul hm2
        rw [support_mon, Finset.mem_singleton] at hq; subst hq
        rw [wedgeBasis_eq_smul_mon] at hm3
        split_ifs at hm3 with hdisj
        · have hm4 := Finsupp.support_smul hm3
          rw [support_mon, Finset.mem_singleton] at hm4
          have hIeq : p.1 ∪ I.erase x = (Finset.univ.erase (idx1 m)).erase (idx2 m) := (Prod.mk.inj hm4).1.symm
          have hKeq : p.2 ∪ K = {idx1 m} := (Prod.mk.inj hm4).2.symm
          by_cases hx2 : x.val = 2
          · have hxEq : x = idx2 m := Fin.ext (by rw [val_idx2]; exact hx2)
            subst hxEq
            rw [dGenN_idx2, wedge_add_right] at hp
            rcases Finset.mem_union.mp (Finsupp.support_add hp) with hw10 | hw11
            · have h1in : idx1 m ∈ p.1 := by
                rw [gen10, gen10, wedge_mon, wedgeBasis_eq_smul_mon] at hw10
                split_ifs at hw10
                · have hw' := Finsupp.support_smul hw10
                  rw [support_mon, Finset.mem_singleton] at hw'
                  rw [hw']; simp
                · simp at hw10
              have h1t : idx1 m ∈ (Finset.univ.erase (idx1 m)).erase (idx2 m) :=
                hIeq ▸ Finset.mem_union_left _ h1in
              exact (Finset.notMem_erase (idx1 m) Finset.univ) (Finset.mem_of_mem_erase h1t)
            · -- `p = ({idx0}, {idx1})`, so `K = ∅` and `I = I3`!
              obtain ⟨hp1, hp2⟩ := support_w11_subset _ _ hw11
              have hp1Eq : p.1 = {idx0 m} := by
                have hc : p.1.card = 1 := (isBideg_w11 _ _ p hw11).1
                have hsub : p.1 ⊆ {idx0 m} := fun z hz => Finset.mem_singleton.mpr (hp1 z hz)
                exact Finset.eq_of_subset_of_card_le hsub (by simp [hc])
              have hp2Eq : p.2 = {idx1 m} := by
                have hc : p.2.card = 1 := (isBideg_w11 _ _ p hw11).2
                have hsub : p.2 ⊆ {idx1 m} := fun z hz => Finset.mem_singleton.mpr (hp2 z hz)
                exact Finset.eq_of_subset_of_card_le hsub (by simp [hc])
              have hK0 : K = ∅ := by
                ext z; simp only [Finset.notMem_empty, iff_false]
                intro hzK
                have hzU : z ∈ p.2 ∪ K := Finset.mem_union_right _ hzK
                rw [hKeq, Finset.mem_singleton] at hzU
                subst hzU
                exact Finset.disjoint_left.mp hdisj.2 (by rw [hp2Eq]; simp) hzK
              have hIeq3 : I = I3 := by
                ext z
                by_cases hz2 : z = idx2 m
                · subst hz2
                  have h2I3 : idx2 m ∈ I3 := by
                    simp only [I3, Finset.mem_erase, Finset.mem_univ, and_true]
                    constructor <;> (intro h; have hv := congrArg Fin.val h; simp [val_idx0, val_idx1, val_idx2] at hv)
                  simp [hxI, h2I3]
                · by_cases hz0 : z = idx0 m
                  · subst hz0
                    have hznot : idx0 m ∉ I.erase (idx2 m) := Finset.disjoint_left.mp hdisj.1 (by rw [hp1Eq]; simp)
                    have hznotI : idx0 m ∉ I := fun h => hznot (Finset.mem_erase.mpr ⟨hz2, h⟩)
                    simp [hznotI, I3]
                  · by_cases hz1 : z = idx1 m
                    · subst hz1
                      have hznotI : idx1 m ∉ I := fun h =>
                        (Finset.notMem_erase (idx1 m) Finset.univ) (Finset.mem_of_mem_erase
                          (hIeq ▸ Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hz2, h⟩)))
                      simp [hznotI, I3]
                    · have hzU : z ∈ p.1 ∪ I.erase (idx2 m) := hIeq.symm ▸
                        Finset.mem_erase.mpr ⟨hz2, Finset.mem_erase.mpr ⟨hz1, Finset.mem_univ z⟩⟩
                      have hzp : z ∉ p.1 := by rw [hp1Eq]; simp [hz0]
                      have hzI : z ∈ I := Finset.mem_of_mem_erase ((Finset.mem_union.mp hzU).resolve_left hzp)
                      simp [hzI, I3, hz0, hz1]
              exact hneIK (Prod.ext hIeq3 hK0)
          · by_cases hxL : x.val = 2 * m + 3
            · have hxEq : x = idxLast m := Fin.ext (by rw [val_idxLast]; exact hxL)
              subst hxEq
              have hLin : idxLast m ∈ p.1 ∪ I.erase (idxLast m) := hIeq.symm ▸
                Finset.mem_erase.mpr ⟨haL.symm, Finset.mem_erase.mpr
                  ⟨by intro h; have hv := congrArg Fin.val h; rw [val_idxLast, val_idx1] at hv; omega,
                   Finset.mem_univ _⟩⟩
              rcases Finset.mem_union.mp hLin with hLp | hLe
              · obtain ⟨filt, _, hfilt⟩ := isNilpotentStep_dGenN m
                exact Nat.lt_irrefl _ ((hfilt (idxLast m) p hp).1 (idxLast m) hLp)
              · exact (Finset.notMem_erase _ _) hLe
            · rw [dGenN_eq_zero_of_ne m hx2 hxL] at hp; simp at hp
        · simp at hm3
      · -- Antiholomorphic differentiation: `y ∈ K`, `p ∈ (conjForm (dGenN m y)).support`, `p.2 ∪ K.erase y = {idx1 m}`!
        obtain ⟨y, hyK, hym⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h2)
        have hym' := Finsupp.support_smul hym; unfold wedge at hym'
        obtain ⟨p, hp, hm1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hym')
        obtain ⟨q, hq, hm2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hm1)
        have hm3 := Finsupp.support_smul hm2
        rw [support_mon, Finset.mem_singleton] at hq; subst hq
        rw [wedgeBasis_eq_smul_mon] at hm3
        split_ifs at hm3 with hdisj
        · have hm4 := Finsupp.support_smul hm3
          rw [support_mon, Finset.mem_singleton] at hm4
          have hKeq : p.2 ∪ K.erase y = {idx1 m} := (Prod.mk.inj hm4).2.symm
          rw [form_eq_sum_mon (dGenN m y), conjForm_sum] at hp
          obtain ⟨r, hr, hrm⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hp)
          rw [conjForm_smul, conjForm_mon, smul_smul] at hrm
          have hrm' := Finsupp.support_smul hrm
          rw [support_mon, Finset.mem_singleton] at hrm'
          have hp2sub : p.2 ⊆ {idx1 m} := by rw [← hKeq]; exact Finset.subset_union_left
          have hr1sub : r.1 ⊆ {idx1 m} := by rw [← (Prod.mk.inj hrm').2]; exact hp2sub
          -- Check `r ∈ (dGenN m y).support` cannot have `r.1 ⊆ {idx1 m}`!
          have hrNot : ¬ r.1 ⊆ {idx1 m} := by
            unfold dGenN at hr
            split_ifs at hr with hy2 hyL
            · rw [wedge_add_right] at hr
              rcases Finset.mem_union.mp (Finsupp.support_add hr) with h10 | h11
              · have hc : r.1.card = 2 := (isBideg_w10 _ _ r h10).1
                intro hsub; have := Finset.card_le_card hsub; simp [hc] at this
              · obtain ⟨h1, _⟩ := support_w11_subset _ _ h11
                have hc : r.1.card = 1 := (isBideg_w11 _ _ r h11).1
                obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < r.1.card)
                intro hsub
                have hz1 : z = idx1 m := Finset.mem_singleton.mp (hsub hz)
                have hz0 : z = idx0 m := h1 z hz
                have hv := congrArg Fin.val (hz0.symm.trans hz1); rw [val_idx0, val_idx1] at hv; omega
            · rcases Finset.mem_union.mp (Finsupp.support_add hr) with hr1 | hR
              · rcases Finset.mem_union.mp (Finsupp.support_add hr1) with hr2 | hOm
                · rcases Finset.mem_union.mp (Finsupp.support_add hr2) with h10 | h11
                  · have hc : r.1.card = 2 := (isBideg_w10 _ _ r h10).1
                    intro hsub; have := Finset.card_le_card hsub; simp [hc] at this
                  · obtain ⟨h1, _⟩ := support_w11_subset _ _ (Finsupp.support_smul h11)
                    have hc : r.1.card = 1 := (isBideg_w11 _ _ r (Finsupp.support_smul h11)).1
                    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < r.1.card)
                    intro hsub
                    have hz1 : z = idx1 m := Finset.mem_singleton.mp (hsub hz)
                    have hz0 : z = idx0 m := h1 z hz
                    have hv := congrArg Fin.val (hz0.symm.trans hz1); rw [val_idx0, val_idx1] at hv; omega
                · have hc : r.1.card = 2 := (isBideg_omegaN m r hOm).1
                  intro hsub; have := Finset.card_le_card hsub; simp [hc] at this
              · unfold formRN at hR
                obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum (Finsupp.support_smul hR))
                obtain ⟨h1, _⟩ := support_w11_subset _ _ hj
                have hc : r.1.card = 1 := (isBideg_w11 _ _ r hj).1
                obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < r.1.card)
                intro hsub
                have hz1 : z = idx1 m := Finset.mem_singleton.mp (hsub hz)
                have hzs : z = idxSig m j := h1 z hz
                have hv := congrArg Fin.val (hzs.symm.trans hz1); rw [val_idxSig, val_idx1] at hv; omega
            · simp at hr
          exact hrNot hr1sub
        · simp at hm3
    -- Now compute `(extDeriv (dGenN m) (mon I3 ∅)) bTarget2 ≠ 0`!
    have hcoeff2_ne : extDeriv (dGenN m) (mon I3 ∅) bTarget2 ≠ 0 := by
      have h2I3 : idx2 m ∈ I3 := by
        simp only [I3, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor <;> (intro h; have hv := congrArg Fin.val h; simp [val_idx0, val_idx1, val_idx2] at hv)
      rw [extDeriv_mon]
      unfold extDerivBasis
      rw [Finset.sum_empty, add_zero, Finsupp.finsetSum_apply, Finset.sum_eq_single (idx2 m)]
      · rw [Finsupp.smul_apply, smul_eq_mul, dGenN_idx2, wedge_add_right, wedge_add_left,
            Finsupp.add_apply]
        have h10_0 : wedge (w10 (idx0 m) (idx1 m)) (mon (I3.erase (idx2 m)) ∅) bTarget2 = 0 := by
          have hb := isBideg_wedge (isBideg_w10 (idx0 m) (idx1 m))
            (isBideg_mon (I := I3.erase (idx2 m)) (K := ∅) rfl rfl)
          by_contra hne
          have hq := (hb bTarget2 (Finsupp.mem_support_iff.mpr hne)).2
          simp [bTarget2] at hq
        change (((-1 : ℤ) ^ posIn (idx2 m) I3 : ℤ) : ℂ) *
          (wedge (w10 (idx0 m) (idx1 m)) (mon (I3.erase (idx2 m)) ∅) bTarget2 +
           wedge (w11 (idx0 m) (idx1 m)) (mon (I3.erase (idx2 m)) ∅) bTarget2) ≠ 0
        rw [h10_0, zero_add]
        have h11_eq : wedge (w11 (idx0 m) (idx1 m)) (mon (I3.erase (idx2 m)) ∅) =
            wedgeBasis {idx0 m} {idx1 m} (I3.erase (idx2 m)) ∅ := by
          have hw : w11 (idx0 m) (idx1 m) = mon {idx0 m} {idx1 m} := by
            unfold w11 gen10 gen01; rw [wedge_mon, wedgeBasis_eq_smul_mon]
            simp [wedgeSign_empty_left, wedgeSign_empty_right]
          rw [hw, wedge_mon]
        rw [h11_eq]
        unfold wedgeBasis
        have hdisj : Disjoint ({idx0 m} : Finset (Fin (2 * m + 4))) (I3.erase (idx2 m)) := by
          rw [Finset.disjoint_singleton_left]
          intro h; exact (Finset.notMem_erase (idx0 m) _) (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
        have hun : {idx0 m} ∪ I3.erase (idx2 m) = (Finset.univ.erase (idx1 m)).erase (idx2 m) := by
          ext z; simp only [I3, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true]
          by_cases hz0 : z = idx0 m
          · subst hz0
            have h01 : idx0 m ≠ idx1 m := by intro h; have hv := congrArg Fin.val h; rw [val_idx0, val_idx1] at hv; omega
            have h02 : idx0 m ≠ idx2 m := by intro h; have hv := congrArg Fin.val h; rw [val_idx0, val_idx2] at hv; omega
            simp [h01, h02]
          · simp [hz0]
        simp only [hdisj, Finset.disjoint_empty_right, and_self, ↓reduceIte, hun, Finset.union_empty,
          bTarget2, Finsupp.single_eq_same]
        apply mul_ne_zero
        · norm_cast; exact pow_ne_zero _ (by norm_num)
        · norm_cast
          unfold wedgeSign
          exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
            (pow_ne_zero _ (by norm_num))
      · intro x hxI hxne
        rw [Finsupp.smul_apply, smul_eq_mul]
        by_cases hxL : x.val = 2 * m + 3
        · have hxEq : x = idxLast m := Fin.ext (by rw [val_idxLast]; exact hxL)
          subst hxEq
          suffices hz : wedge (dGenN m (idxLast m)) (mon (I3.erase (idxLast m)) ∅) bTarget2 = 0 by
            rw [hz, mul_zero]
          by_contra hne
          have hb := Finsupp.mem_support_iff.mpr hne
          unfold wedge at hb
          obtain ⟨p, hp, hm1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb)
          obtain ⟨q, hq, hm2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hm1)
          have hm3 := Finsupp.support_smul hm2
          rw [support_mon, Finset.mem_singleton] at hq; subst hq
          rw [wedgeBasis_eq_smul_mon] at hm3
          split_ifs at hm3
          · have hm4 := Finsupp.support_smul hm3
            rw [support_mon, Finset.mem_singleton] at hm4
            have hIeq : p.1 ∪ I3.erase (idxLast m) = (Finset.univ.erase (idx1 m)).erase (idx2 m) :=
              (Prod.mk.inj hm4).1.symm
            have hLin : idxLast m ∈ p.1 ∪ I3.erase (idxLast m) := hIeq.symm ▸
              Finset.mem_erase.mpr ⟨haL.symm, Finset.mem_erase.mpr
                ⟨by intro h; have hv := congrArg Fin.val h; rw [val_idxLast, val_idx1] at hv; omega,
                 Finset.mem_univ _⟩⟩
            rcases Finset.mem_union.mp hLin with hLp | hLe
            · obtain ⟨filt, _, hfilt⟩ := isNilpotentStep_dGenN m
              exact Nat.lt_irrefl _ ((hfilt (idxLast m) p hp).1 (idxLast m) hLp)
            · exact (Finset.notMem_erase _ _) hLe
          · simp at hm3
        · have hx2 : x.val ≠ 2 := fun h => hxne (Fin.ext (by rw [val_idx2]; exact h))
          rw [dGenN_eq_zero_of_ne m hx2 hxL, wedge_zero_left, Finsupp.zero_apply, mul_zero]
      · intro h; exact absurd h2I3 h
    -- Evaluate `d γ = ξ + ζ` at `bTarget2` (where `ξ` and `ζ` both vanish!):
    have hγI3_zero : γ (I3, ∅) = 0 := by
      have heval2 := congrArg (fun f : BidegForm (2 * m + 4) => f bTarget2) hdγ
      have hξ2 : ξ bTarget2 = 0 := by
        by_contra hne
        have hq := (hξB bTarget2 (Finsupp.mem_support_iff.mpr hne)).2
        simp [bTarget2] at hq
      have hζ2 : ζ bTarget2 = 0 := by
        by_contra hne
        have hp := (hζB bTarget2 (Finsupp.mem_support_iff.mpr hne)).1
        have hc : ((Finset.univ.erase (idx1 m)).erase (idx2 m)).card = 2 * m + 2 := by
          have h2in : idx2 m ∈ Finset.univ.erase (idx1 m) := Finset.mem_erase.mpr
            ⟨by intro h; have hv := congrArg Fin.val h; rw [val_idx2, val_idx1] at hv; omega, Finset.mem_univ _⟩
          rw [Finset.card_erase_of_mem h2in, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
        simp [bTarget2, hc] at hp
      rw [Finsupp.add_apply, hξ2, hζ2, add_zero] at heval2
      conv_lhs at heval2 => rw [form_eq_sum_mon γ, extDeriv_sum, Finsupp.finsetSum_apply]
      have hsum2 : (γ.support.sum fun p => extDeriv (dGenN m) (γ p • mon p.1 p.2) bTarget2) =
          γ (I3, ∅) * extDeriv (dGenN m) (mon I3 ∅) bTarget2 := by
        by_cases hmem : (I3, ∅) ∈ γ.support
        · rw [Finset.sum_eq_single (I3, ∅)]
          · rw [extDeriv_smul, Finsupp.smul_apply, smul_eq_mul]
          · intro p _ hpne; rw [extDeriv_smul, Finsupp.smul_apply, smul_eq_mul, hOnly2 p.1 p.2 hpne, mul_zero]
          · intro h; exact absurd hmem h
        · rw [Finsupp.notMem_support_iff.mp hmem, zero_mul]
          apply Finset.sum_eq_zero; intro p hp
          have hpne : p ≠ (I3, ∅) := fun h => hmem (h ▸ hp)
          rw [extDeriv_smul, Finsupp.smul_apply, smul_eq_mul, hOnly2 p.1 p.2 hpne, mul_zero]
      rw [hsum2] at heval2
      exact (mul_eq_zero.mp heval2).resolve_right hcoeff2_ne
    -- Finally evaluate `d γ = ξ + ζ` at `bTarget1`!
    have heval1 := congrArg (fun f : BidegForm (2 * m + 4) => f bTarget1) hdγ
    have hζ1 : ζ bTarget1 = 0 := by
      by_contra hne
      have hq := (hζB bTarget1 (Finsupp.mem_support_iff.mpr hne)).2
      simp [bTarget1] at hq
    rw [Finsupp.add_apply, hζ1, add_zero] at heval1
    rw [← heval1]
    conv_lhs => rw [form_eq_sum_mon γ, extDeriv_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero; intro p _
    by_cases hp : p = (I3, ∅)
    · subst hp; rw [hγI3_zero, zero_smul, extDeriv_zero, Finsupp.zero_apply]
    · rw [extDeriv_smul, Finsupp.smul_apply, smul_eq_mul, hOnly1 p.1 p.2 hp, mul_zero]
  · -- `a ≠ idx2 m` and `a ≠ idxLast m`: immediate from `hd_last_zero`!
    have heval := congrArg (fun f : BidegForm (2 * m + 4) => f (Finset.univ.erase a, ∅)) hdγ
    have hζ0 : ζ (Finset.univ.erase a, ∅) = 0 := by
      by_contra hne
      have hq := (hζB _ (Finsupp.mem_support_iff.mpr hne)).2
      simp at hq
    rw [Finsupp.add_apply, hζ0, add_zero] at heval
    rw [← heval]
    conv_lhs => rw [form_eq_sum_mon γ, extDeriv_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero; intro p _
    rw [extDeriv_smul, Finsupp.smul_apply, smul_eq_mul, hd_last_zero p.1 p.2 a haL ha2, mul_zero]

end Thm1

/-- **Theorem 1 (All even complex dimensions `n = 2m + 4 ≥ 4`):**
`N_{2m+4}` is integrable, Gaussian-integer, `3`-step nilpotent, and satisfies
`b_{2m+3}^{2m+3, 2m+3}(N_{2m+4}) = 1`. -/
theorem thm_1_refined_betti_all_even_proof (m : ℕ) :
    IsIntegrableDGA (dGenN m) ∧
    HasGaussianIntStruct (dGenN m) ∧
    IsNilpotentStep 3 (dGenN m) ∧
    HasCornerRefinedBettiOne (extDeriv (dGenN m)) := by
  refine ⟨Thm1.isIntegrableDGA_dGenN m, Thm1.hasGaussianIntStruct_dGenN m,
    Thm1.isNilpotentStep_dGenN m, ?_⟩
  refine ⟨Thm1.omegaCornerN m, ?_, ?_, Thm1.corner_unique_N m⟩
  · refine ⟨Thm1.isBideg_omegaCornerN m, Thm1.extDeriv_omegaCornerN m,
      conjForm (Thm1.omegaCornerN m), Thm1.gammaBridgeN m,
      isBideg_conjForm (Thm1.isBideg_omegaCornerN m), ?_,
      Thm1.isTotDeg_gammaBridgeN m, Thm1.extDeriv_gammaBridgeN m⟩
    rw [extDeriv_conjForm (Thm1.isTotDeg_two_dGenN m), Thm1.extDeriv_omegaCornerN m, conjForm_zero]
  · intro β _
    exact Thm1.omegaCornerN_not_exact m β

end StelzigBetti
end
