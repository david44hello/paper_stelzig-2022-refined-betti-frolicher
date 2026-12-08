/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import StelzigBetti.Defs.Constructions
public import StelzigBetti.Proofs.Core.ExteriorAlgebraProps
public import StelzigBetti.Proofs.Lane2.ExtAlgMap

/-!
# Lemma 5.1 & Theorem 3: Maximal Frölicher Non-Degeneracy in All Odd Dimensions (`M_{2k+3}`)

Proves both mapped declarations unconditionally for every `k : ℕ`:
- `lem_5_1_exact_support_proof` (Lemma 5.1 — exact `(0, 2k+1)`-support lemma on `M_{2k+3}`)
- `thm_3_odd_extremal_all_k_proof` (Theorem 3 — unimodularity, `oddBeta k (2k+1) ≠ 0`,
  integrability of `dGenM k`, and simultaneous nonvanishing of both extremal page-`2k+2` arrows
  `d_{2k+2}^{0, 2k+1} ≠ 0` and `d_{2k+2}^{0, 2k+2} ≠ 0` on `mOddModeDiff k`).
-/

@[expose] public section

namespace StelzigBetti

/-! ### Part 1: Recursion Identities for `oddTheta` / `oddThetaBar` and Proof of Lemma 5.1 -/

private lemma oddThetaInPhi_top (k : ℕ) :
    oddTheta k (2 * k + 2) = gen10 (Fin.ofNat (2 * k + 3) (2 * k + 2)) ∧
    oddThetaBar k (2 * k + 2) = gen01 (Fin.ofNat (2 * k + 3) (2 * k + 2)) := by
  simp [oddTheta, oddThetaBar, oddThetaInPhi]

private lemma oddThetaInPhi_step (k j : ℕ) (hj : j < 2 * k + 2) :
    oddTheta k j = gen10 (Fin.ofNat (2 * k + 3) j) - oddThetaBar k (j + 1) ∧
    oddThetaBar k j = gen01 (Fin.ofNat (2 * k + 3) j) - oddTheta k (j + 1) := by
  unfold oddTheta oddThetaBar
  have hsub : 2 * k + 2 - j = (2 * k + 2 - (j + 1)) + 1 := by omega
  rw [hsub]
  simp only [oddThetaInPhi]
  have hj' : 2 * k + 2 - (2 * k + 2 - (j + 1) + 1) = j := by omega
  rw [hj']
  exact ⟨rfl, rfl⟩

private lemma oddThetaBar_eq_conjForm (k j : ℕ) :
    oddThetaBar k j = conjForm (oddTheta k j) := by
  unfold oddTheta oddThetaBar
  suffices h : ∀ step : ℕ, (oddThetaInPhi k step).2 = conjForm (oddThetaInPhi k step).1 from h _
  intro step
  induction step with
  | zero => simp [oddThetaInPhi, conjForm_gen10]
  | succ step ih =>
    simp only [oddThetaInPhi, conjForm_sub, conjForm_gen10, ih, conjForm_invol]

private lemma isTotDeg_one_oddTheta (k j : ℕ) : IsTotDeg 1 (oddTheta k j) := by
  unfold oddTheta
  suffices h : ∀ step : ℕ, IsTotDeg 1 (oddThetaInPhi k step).1 ∧ IsTotDeg 1 (oddThetaInPhi k step).2 from (h _).1
  intro step
  induction step with
  | zero => exact ⟨isTotDeg_mon (by simp), isTotDeg_mon (by simp)⟩
  | succ step ih =>
    exact ⟨isTotDeg_sub (isTotDeg_mon (by simp)) ih.2,
      isTotDeg_sub (isTotDeg_mon (by simp)) ih.1⟩

private lemma isTotDeg_one_oddThetaBar (k j : ℕ) : IsTotDeg 1 (oddThetaBar k j) := by
  rw [oddThetaBar_eq_conjForm]; exact isTotDeg_conjForm (isTotDeg_one_oddTheta k j)

private lemma bidegProj01_oddTheta_top (k : ℕ) :
    bidegProj 0 1 (oddTheta k (2 * k + 2)) = 0 := by
  rw [(oddThetaInPhi_top k).1, gen10, bidegProj_mon]; simp

private lemma bidegProj01_oddTheta_step (k j : ℕ) (hj : j < 2 * k + 2) :
    bidegProj 0 1 (oddTheta k j) = -bidegProj 0 1 (oddThetaBar k (j + 1)) := by
  rw [(oddThetaInPhi_step k j hj).1, bidegProj_sub, gen10, bidegProj_mon]; simp

private lemma bidegProj01_oddThetaBar_step (k j : ℕ) (hj : j < 2 * k + 2) :
    bidegProj 0 1 (oddThetaBar k j) =
      gen01 (Fin.ofNat (2 * k + 3) j) - bidegProj 0 1 (oddTheta k (j + 1)) := by
  rw [(oddThetaInPhi_step k j hj).2, bidegProj_sub, gen01, bidegProj_mon]; simp

/-- Exact support bound for `bidegProj 0 1 (oddThetaBar k j)` via strong induction on `2k + 2 - j`. -/
private lemma bidegProj01_oddThetaBar_support (k : ℕ) (j : ℕ) (hj : j ≤ 2 * k + 2) :
    (∀ b ∈ (bidegProj 0 1 (oddThetaBar k j)).support,
      b.1 = ∅ ∧ ∃ r : Fin (2 * k + 3), b.2 = {r} ∧ j ≤ r.val) ∧
    (∀ b ∈ (bidegProj 0 1 (oddThetaBar k j) - gen01 (Fin.ofNat (2 * k + 3) j)).support,
      b.1 = ∅ ∧ ∃ r : Fin (2 * k + 3), b.2 = {r} ∧ j + 2 ≤ r.val) := by
  suffices h : ∀ d : ℕ, ∀ j : ℕ, 2 * k + 2 - j = d → j ≤ 2 * k + 2 →
      (∀ b ∈ (bidegProj 0 1 (oddThetaBar k j)).support,
        b.1 = ∅ ∧ ∃ r : Fin (2 * k + 3), b.2 = {r} ∧ j ≤ r.val) ∧
      (∀ b ∈ (bidegProj 0 1 (oddThetaBar k j) - gen01 (Fin.ofNat (2 * k + 3) j)).support,
        b.1 = ∅ ∧ ∃ r : Fin (2 * k + 3), b.2 = {r} ∧ j + 2 ≤ r.val) from h (2 * k + 2 - j) j rfl hj
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro j hd hj
    rcases d with _ | _ | d
    · have hjeq : j = 2 * k + 2 := by omega
      subst hjeq
      simp only [(oddThetaInPhi_top k).2, gen01, bidegProj_mon, Finset.card_empty,
        Finset.card_singleton, and_self, ↓reduceIte, sub_self, Finsupp.support_zero,
        Finset.notMem_empty, false_implies, implies_true, and_true]
      intro b hb; rw [support_mon, Finset.mem_singleton] at hb; subst hb
      refine ⟨rfl, Fin.ofNat (2 * k + 3) (2 * k + 2), rfl, ?_⟩
      simp
    · have hjeq : j = 2 * k + 1 := by omega
      subst hjeq
      rw [bidegProj01_oddThetaBar_step k (2 * k + 1) (by omega),
          show 2 * k + 1 + 1 = 2 * k + 2 by omega, bidegProj01_oddTheta_top, sub_zero, sub_self]
      constructor
      · intro b hb; rw [gen01, support_mon, Finset.mem_singleton] at hb; subst hb
        refine ⟨rfl, Fin.ofNat (2 * k + 3) (2 * k + 1), rfl, ?_⟩
        simp [Nat.mod_eq_of_lt (show 2 * k + 1 < 2 * k + 3 by omega)]
      · intro b hb; simp at hb
    · rw [bidegProj01_oddThetaBar_step k j (by omega),
          bidegProj01_oddTheta_step k (j + 1) (by omega), sub_neg_eq_add]
      have hrec := (ih d (by omega) (j + 2) (by omega) (by omega)).1
      constructor
      · intro b hb
        rcases Finset.mem_union.mp (Finsupp.support_add hb) with h1 | h2
        · rw [gen01, support_mon, Finset.mem_singleton] at h1; subst h1
          refine ⟨rfl, Fin.ofNat (2 * k + 3) j, rfl, ?_⟩
          simp [Nat.mod_eq_of_lt (show j < 2 * k + 3 by omega)]
        · obtain ⟨hI, r, hK, hr⟩ := hrec b h2
          exact ⟨hI, r, hK, by omega⟩
      · rw [add_sub_cancel_left]
        exact hrec

private lemma bidegProj_zero_wedge {n d₁ d₂ : ℕ} {α β : BidegForm n}
    (hα : IsTotDeg d₁ α) (hβ : IsTotDeg d₂ β) :
    bidegProj 0 (d₁ + d₂) (wedge α β) = wedge (bidegProj 0 d₁ α) (bidegProj 0 d₂ β) := by
  conv_lhs => rw [form_eq_sum_mon α, wedge_sum_left, bidegProj_sum]
  conv_rhs => rw [form_eq_sum_mon α, bidegProj_sum, wedge_sum_left]
  apply Finset.sum_congr rfl; intro r hr
  rw [wedge_smul_left, bidegProj_smul, bidegProj_smul, wedge_smul_left]; congr 1
  conv_lhs => rw [form_eq_sum_mon β, wedge_sum_right, bidegProj_sum]
  conv_rhs => rw [form_eq_sum_mon β, bidegProj_sum, wedge_sum_right]
  apply Finset.sum_congr rfl; intro s hs
  rw [wedge_smul_right, bidegProj_smul, bidegProj_smul, wedge_smul_right]; congr 1
  rw [bidegProj_mon, bidegProj_mon, wedge_mon, wedgeBasis_eq_smul_mon]
  have hr' := hα r hr; have hs' := hβ s hs
  by_cases hr0 : r.1.card = 0
  · by_cases hs0 : s.1.card = 0
    · simp only [hr0, show r.2.card = d₁ by omega, hs0, show s.2.card = d₂ by omega,
        and_self, ↓reduceIte, wedge_mon, wedgeBasis_eq_smul_mon]
      split_ifs with hdisj
      · rw [bidegProj_smul, bidegProj_mon, ite_eq_left]
        exact ⟨by rw [Finset.card_union_of_disjoint hdisj.1]; omega,
          by rw [Finset.card_union_of_disjoint hdisj.2]; omega⟩
      · exact bidegProj_zero
    · simp only [hs0, false_and, ↓reduceIte, wedge_zero_right]
      split_ifs with hdisj
      · rw [bidegProj_smul, bidegProj_mon, ite_eq_right]
        · exact smul_zero _
        · rintro ⟨hu, _⟩; rw [Finset.card_union_of_disjoint hdisj.1] at hu; omega
      · exact bidegProj_zero
  · simp only [hr0, false_and, ↓reduceIte, wedge_zero_left]
    split_ifs with hdisj
    · rw [bidegProj_smul, bidegProj_mon, ite_eq_right]
      · exact smul_zero _
      · rintro ⟨hu, _⟩; rw [Finset.card_union_of_disjoint hdisj.1] at hu; omega
    · exact bidegProj_zero

private lemma bidegProj_zero_wedgeList {n : ℕ} (l : List (BidegForm n))
    (hl : ∀ x ∈ l, IsTotDeg 1 x) :
    bidegProj 0 l.length (wedgeList l) = wedgeList (l.map (bidegProj 0 1)) := by
  induction l with
  | nil => simp [wedgeList, oneForm, bidegProj_mon]
  | cons a ls ih =>
    rw [List.map_cons, List.length_cons, wedgeList_cons, wedgeList_cons, Nat.add_comm,
        bidegProj_zero_wedge (hl a List.mem_cons_self)
          (isTotDeg_wedgeList ls fun x hx => hl x (List.mem_cons_of_mem a hx)),
        ih fun x hx => hl x (List.mem_cons_of_mem a hx)]

private lemma oddThetaToPhiMap_mon (k : ℕ) (I K : Finset (Fin (2 * k + 2))) :
    oddThetaToPhiMap k (mon I K) =
      wedge
        (wedgeList (((List.finRange (2 * k + 2)).filter fun i => i ∈ I).map fun i => oddTheta k (i.val + 1)))
        (wedgeList (((List.finRange (2 * k + 2)).filter fun j => j ∈ K).map fun j => oddThetaBar k (j.val + 1))) := by
  unfold oddThetaToPhiMap mon wedgeList
  rw [Finsupp.sum_single_index (by simp)]
  simp only [one_smul, List.foldr_map]

private lemma oddThetaToPhiMap_sum (k : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → BidegForm (2 * k + 2)) :
    oddThetaToPhiMap k (s.sum f) = s.sum fun i => oddThetaToPhiMap k (f i) := by
  have hadd : ∀ α β : BidegForm (2 * k + 2),
      oddThetaToPhiMap k (α + β) = oddThetaToPhiMap k α + oddThetaToPhiMap k β := by
    intro α β; unfold oddThetaToPhiMap
    rw [Finsupp.sum_add_index']
    · intro p; simp
    · intro p c₁ c₂; rw [add_smul]
  classical
  induction s using Finset.induction with
  | empty => simp [oddThetaToPhiMap]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]

private lemma succEmb_apply {n : ℕ} (i : Fin n) : Fin.succEmb n i = i.succ := rfl

private lemma oddThetaToPhiMap_zero (k : ℕ) : oddThetaToPhiMap k 0 = 0 := by
  simp [oddThetaToPhiMap]

private lemma oddThetaToPhiMap_smul (k : ℕ) (c : ℂ) (α : BidegForm (2 * k + 2)) :
    oddThetaToPhiMap k (c • α) = c • oddThetaToPhiMap k α := by
  unfold oddThetaToPhiMap
  rw [Finsupp.sum_smul_index']
  · rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro p _; rw [smul_eq_mul, smul_smul]
  · intro p; simp

/-- **Lemma 5.1 (Exact `(0, 2k+1)`-support lemma on `M_{2k+3}`):** -/
theorem lem_5_1_exact_support_proof (k : ℕ) (α : BidegForm (2 * k + 2)) (κ : ℂ)
    (hDeg : IsTotDeg (2 * k + 1) α)
    (hProj : bidegProj 0 (2 * k + 1) (oddThetaToPhiMap k α) =
      κ • mon ∅ ((Finset.univ.erase (Fin.ofNat (2 * k + 3) 0)).erase (Fin.ofNat (2 * k + 3) 1)))
    (hNoM : ∀ ε : Fin (2 * k + 1) → Bool, α (oddFiberBasis k ε) = 0) :
    κ = 0 := by
  set f1 : Fin (2 * k + 3) := Fin.ofNat (2 * k + 3) 1
  set f0_fib : Fin (2 * k + 2) := ⟨0, by omega⟩
  -- For any monomial `(I, K)` in `α.support`:
  -- (A) If `f0_fib ∉ K`: its `(0, 2k+1)`-projection under `oddThetaToPhiMap k` is `0`!
  -- (B) If `f0_fib ∈ K`: its `(0, 2k+1)`-projection is `wedge (bidegProj 0 1 (oddThetaBar k 1)) γ_p`
  --     where `γ_p` has `f1 ∉ b.2` for all `b ∈ γ_p.support`!
  have hlen_filter : ∀ (I : Finset (Fin (2 * k + 2))),
      ((List.finRange (2 * k + 2)).filter fun i => i ∈ I).length = I.card := by
    intro I
    have hnd := (List.nodup_finRange (2 * k + 2)).filter (fun i => i ∈ I)
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext x; simp
  have hproj_mon : ∀ (I K : Finset (Fin (2 * k + 2))), I.card + K.card = 2 * k + 1 →
      bidegProj 0 (2 * k + 1) (oddThetaToPhiMap k (mon I K)) =
      wedge
        (wedgeList (((List.finRange (2 * k + 2)).filter fun i => i ∈ I).map fun i =>
          bidegProj 0 1 (oddTheta k (i.val + 1))))
        (wedgeList (((List.finRange (2 * k + 2)).filter fun j => j ∈ K).map fun j =>
          bidegProj 0 1 (oddThetaBar k (j.val + 1)))) := by
    intro I K hcard
    rw [oddThetaToPhiMap_mon, ← hcard]
    have h1 : IsTotDeg I.card (wedgeList (((List.finRange (2 * k + 2)).filter fun i => i ∈ I).map
        fun i => oddTheta k (i.val + 1))) := by
      have h := isTotDeg_wedgeList (((List.finRange (2 * k + 2)).filter fun i => i ∈ I).map
          fun i => oddTheta k (i.val + 1)) (by
        intro y hy; rcases List.mem_map.mp hy with ⟨i, _, rfl⟩; exact isTotDeg_one_oddTheta k _)
      simpa [List.length_map, hlen_filter] using h
    have h2 : IsTotDeg K.card (wedgeList (((List.finRange (2 * k + 2)).filter fun j => j ∈ K).map
        fun j => oddThetaBar k (j.val + 1))) := by
      have h := isTotDeg_wedgeList (((List.finRange (2 * k + 2)).filter fun j => j ∈ K).map
          fun j => oddThetaBar k (j.val + 1)) (by
        intro y hy; rcases List.mem_map.mp hy with ⟨j, _, rfl⟩; exact isTotDeg_one_oddThetaBar k _)
      simpa [List.length_map, hlen_filter] using h
    rw [bidegProj_zero_wedge h1 h2]
    congr 1
    · rw [← hlen_filter I, ← List.length_map (f := fun i : Fin (2 * k + 2) => oddTheta k (i.val + 1)),
          bidegProj_zero_wedgeList _ (by
            intro y hy; rcases List.mem_map.mp hy with ⟨i, _, rfl⟩; exact isTotDeg_one_oddTheta k _),
          List.map_map]; rfl
    · rw [← hlen_filter K, ← List.length_map (f := fun j : Fin (2 * k + 2) => oddThetaBar k (j.val + 1)),
          bidegProj_zero_wedgeList _ (by
            intro y hy; rcases List.mem_map.mp hy with ⟨j, _, rfl⟩; exact isTotDeg_one_oddThetaBar k _),
          List.map_map]; rfl
  -- Part (A): any `p ∈ α.support` with `f0_fib ∉ p.2` has `bidegProj 0 (2k+1) (oddThetaToPhiMap k (mon p.1 p.2)) = 0`!
  have hpartA : ∀ p ∈ α.support, f0_fib ∉ p.2 →
      bidegProj 0 (2 * k + 1) (oddThetaToPhiMap k (mon p.1 p.2)) = 0 := by
    intro p hp h0not
    have hdeg := hDeg p hp
    rw [hproj_mon p.1 p.2 hdeg]
    -- Case 1: `Fin.last (2*k+1) ∈ p.1` -> `bidegProj 0 1 (oddTheta k (2k+2)) = 0`
    by_cases hlast : Fin.last (2 * k + 1) ∈ p.1
    · have hzero : wedgeList (((List.finRange (2 * k + 2)).filter fun i => i ∈ p.1).map fun i =>
          bidegProj 0 1 (oddTheta k (i.val + 1))) = 0 := by
        have hwl0 : ∀ l : List (Fin (2 * k + 2)), Fin.last (2 * k + 1) ∈ l →
            wedgeList (l.map fun i => bidegProj 0 1 (oddTheta k (i.val + 1))) = 0 := by
          intro l; induction l with
          | nil => intro h; simp at h
          | cons a ls ih =>
            intro hmem; rw [List.map_cons, wedgeList_cons]
            rcases List.mem_cons.mp hmem with rfl | hls
            · simp [Fin.val_last, bidegProj01_oddTheta_top, wedge_zero_left]
            · rw [ih hls, wedge_zero_right]
        exact hwl0 _ (List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hlast]⟩)
      rw [hzero, wedge_zero_left]
    -- Case 2: some `i : Fin (2*k+1)` has BOTH `i.castSucc ∈ p.1` AND `i.succ ∈ p.2`
    by_cases hdup : ∃ i : Fin (2 * k + 1), i.castSucc ∈ p.1 ∧ i.succ ∈ p.2
    · obtain ⟨i, hi1, hi2⟩ := hdup
      -- Factor out `bidegProj 0 1 (oddTheta k (i.val + 1))` from the left list and `bidegProj 0 1 (oddThetaBar k (i.val + 2))` from the right list!
      have hpull : ∀ (l : List (BidegForm (2 * k + 3))) (a : BidegForm (2 * k + 3)),
          (∀ x ∈ l, IsTotDeg 1 x) → a ∈ l →
          ∃ rest : BidegForm (2 * k + 3), wedgeList l = wedge a rest := by
        intro l a
        induction l with
        | nil => intro _ h; simp at h
        | cons x xs ih =>
          intro hl hmem
          rcases List.mem_cons.mp hmem with rfl | hxs
          · exact ⟨wedgeList xs, rfl⟩
          · obtain ⟨rest, hrest⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem x hy)) hxs
            rw [wedgeList_cons, hrest, ← wedge_assoc,
                wedge_graded_comm (hl x List.mem_cons_self) (hl a (List.mem_cons_of_mem x hxs)),
                wedge_smul_left, wedge_assoc]
            exact ⟨(((-1 : ℤ) ^ (1 * 1) : ℤ) : ℂ) • wedge x rest, by rw [wedge_smul_right]⟩
      have h1mem : bidegProj 0 1 (oddTheta k (i.val + 1)) ∈
          ((List.finRange (2 * k + 2)).filter fun x => x ∈ p.1).map
            (fun x => bidegProj 0 1 (oddTheta k (x.val + 1))) :=
        List.mem_map.mpr ⟨i.castSucc, List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hi1]⟩, rfl⟩
      have h2mem : bidegProj 0 1 (oddThetaBar k (i.val + 2)) ∈
          ((List.finRange (2 * k + 2)).filter fun x => x ∈ p.2).map
            (fun x => bidegProj 0 1 (oddThetaBar k (x.val + 1))) :=
        List.mem_map.mpr ⟨i.succ, List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hi2]⟩, rfl⟩
      have hl1_deg : ∀ x ∈ ((List.finRange (2 * k + 2)).filter fun x => x ∈ p.1).map
          (fun x => bidegProj 0 1 (oddTheta k (x.val + 1))), IsTotDeg 1 x := by
        intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
        exact (isBideg_bidegProj (p := 0) (q := 1) _).isTotDeg
      have hl2_deg : ∀ x ∈ ((List.finRange (2 * k + 2)).filter fun x => x ∈ p.2).map
          (fun x => bidegProj 0 1 (oddThetaBar k (x.val + 1))), IsTotDeg 1 x := by
        intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
        exact (isBideg_bidegProj (p := 0) (q := 1) _).isTotDeg
      obtain ⟨r₁, hr₁⟩ := hpull _ _ hl1_deg h1mem
      obtain ⟨r₂, hr₂⟩ := hpull _ _ hl2_deg h2mem
      rw [hr₁, hr₂, bidegProj01_oddTheta_step k (i.val + 1) (by omega)]
      set u := bidegProj 0 1 (oddThetaBar k (i.val + 2))
      have hu1 : IsTotDeg 1 u := (isBideg_bidegProj (p := 0) (q := 1) _).isTotDeg
      have hu2 : wedge u u = 0 := wedge_self_of_odd hu1 ⟨0, rfl⟩
      rw [wedge_neg_left, wedge_neg_left, wedge_assoc, ← wedge_assoc r₁ u r₂]
      conv_lhs =>
        rw [form_eq_sum_mon r₁, wedge_sum_left, wedge_sum_left, wedge_sum_right]
      have hzero : (r₁.support.sum fun q => wedge u (wedge (wedge (r₁ q • mon q.1 q.2) u) r₂)) = 0 := by
        apply Finset.sum_eq_zero; intro q _
        rw [wedge_smul_left, wedge_smul_left, wedge_smul_right,
            wedge_graded_comm (isTotDeg_mon (I := q.1) (K := q.2) rfl) hu1,
            wedge_smul_left, wedge_smul_right,
            wedge_assoc u (mon q.1 q.2) r₂, ← wedge_assoc u u, hu2,
            wedge_zero_left, smul_zero, smul_zero]
      rw [hzero, neg_zero]
    -- Case 3: Neither `hlast` nor `hdup` -> `p = oddFiberBasis k ε`, contradicting `hNoM`!
    · exfalso
      push Not at hdup
      let ε : Fin (2 * k + 1) → Bool := fun i => decide (i.succ ∈ p.2)
      -- Show `p.1` and `p.2` partition `Fin (2*k+1)` via `ε`, so `p = oddFiberBasis k ε`!
      have hsub1 : p.1 ⊆ (Finset.univ.filter fun i : Fin (2 * k + 1) => ε i = false).map Fin.castSuccEmb := by
        intro a ha
        have hlt : a.val < 2 * k + 1 := by
          have : a ≠ Fin.last (2 * k + 1) := fun h => hlast (h ▸ ha)
          have hne : a.val ≠ 2 * k + 1 := fun h => this (Fin.ext h)
          omega
        let i : Fin (2 * k + 1) := ⟨a.val, hlt⟩
        have hi : i.castSucc = a := Fin.ext rfl
        refine Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi⟩
        have hnot2 : i.succ ∉ p.2 := hdup i (hi.symm ▸ ha)
        simp [ε, hnot2]
      have hsub2 : p.2 ⊆ (Finset.univ.filter fun i : Fin (2 * k + 1) => ε i = true).map (Fin.succEmb (2 * k + 1)) := by
        intro b hb
        have hpos : 0 < b.val := by
          have : b ≠ f0_fib := fun h => h0not (h ▸ hb)
          have hne : b.val ≠ 0 := fun h => this (Fin.ext h)
          omega
        let i : Fin (2 * k + 1) := ⟨b.val - 1, by omega⟩
        have hi : i.succ = b := Fin.ext (by simp [i]; omega)
        refine Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi⟩
        simp [ε, hi.symm ▸ hb]
      have hsum_card :
          ((Finset.univ.filter fun i : Fin (2 * k + 1) => ε i = false).map Fin.castSuccEmb).card +
          ((Finset.univ.filter fun i : Fin (2 * k + 1) => ε i = true).map (Fin.succEmb (2 * k + 1))).card =
          2 * k + 1 := by
        rw [Finset.card_map, Finset.card_map, ← Finset.card_union_of_disjoint (by
          rw [Finset.disjoint_left]; intro x h1 h2
          simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2)]
        have hunion : (Finset.univ.filter fun i : Fin (2 * k + 1) => ε i = false) ∪
            (Finset.univ.filter fun i : Fin (2 * k + 1) => ε i = true) = Finset.univ := by
          ext i; simp
        rw [hunion]; simp
      have hc1 : p.1.card ≤ ((Finset.univ.filter fun i : Fin (2 * k + 1) => ε i = false).map Fin.castSuccEmb).card :=
        Finset.card_le_card hsub1
      have hc2 : p.2.card ≤ ((Finset.univ.filter fun i : Fin (2 * k + 1) => ε i = true).map (Fin.succEmb (2 * k + 1))).card :=
        Finset.card_le_card hsub2
      have heq1 : p.1 = (Finset.univ.filter fun i : Fin (2 * k + 1) => ε i = false).map Fin.castSuccEmb :=
        Finset.eq_of_subset_of_card_le hsub1 (by omega)
      have heq2 : p.2 = (Finset.univ.filter fun i : Fin (2 * k + 1) => ε i = true).map (Fin.succEmb (2 * k + 1)) :=
        Finset.eq_of_subset_of_card_le hsub2 (by omega)
      have hpEq : p = oddFiberBasis k ε := Prod.ext heq1 heq2
      exact Finsupp.mem_support_iff.mp hp (hpEq ▸ hNoM ε)
  -- Part (B): every `p ∈ α.support` with `f0_fib ∈ p.2` factors as `wedge (bidegProj 0 1 (oddThetaBar k 1)) γ_p`
  -- where every term of `γ_p` has `b.1 = ∅` and `f1 ∉ b.2`!
  have hpartB : ∃ γ : BidegForm (2 * k + 3),
      (∀ b ∈ γ.support, f1 ∉ b.2) ∧
      bidegProj 0 (2 * k + 1) (oddThetaToPhiMap k α) =
        wedge (bidegProj 0 1 (oddThetaBar k 1)) γ := by
    have hmonB : ∀ p ∈ α.support, f0_fib ∈ p.2 →
        ∃ γp : BidegForm (2 * k + 3), (∀ b ∈ γp.support, f1 ∉ b.2) ∧
          bidegProj 0 (2 * k + 1) (oddThetaToPhiMap k (mon p.1 p.2)) =
            wedge (bidegProj 0 1 (oddThetaBar k 1)) γp := by
      intro p hp h0mem
      rw [hproj_mon p.1 p.2 (hDeg p hp)]
      -- Since `f0_fib = 0` is the head of `(List.finRange (2k+2)).filter (· ∈ p.2)`, split it off directly!
      have hhead : ((List.finRange (2 * k + 2)).filter fun j => j ∈ p.2) =
          f0_fib :: ((List.finRange (2 * k + 2)).filter fun j => j ∈ p.2.erase f0_fib) := by
        have hfr : List.finRange (2 * k + 2) = f0_fib :: (List.finRange (2 * k + 1)).map Fin.succ := by
          rw [List.finRange_succ]; rfl
        rw [hfr, List.filter_cons_of_pos (by simp [h0mem]),
            List.filter_cons_of_neg (by simp)]
        congr 1; apply List.filter_congr
        intro x hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
        have hne : y.succ ≠ f0_fib := fun h => by have := congrArg Fin.val h; simp [f0_fib] at this
        simp [Finset.mem_erase, hne]
      rw [hhead, List.map_cons, wedgeList_cons]
      set L1 := wedgeList (((List.finRange (2 * k + 2)).filter fun i => i ∈ p.1).map fun i =>
          bidegProj 0 1 (oddTheta k (i.val + 1)))
      set L2 := wedgeList (((List.finRange (2 * k + 2)).filter fun j => j ∈ p.2.erase f0_fib).map fun j =>
          bidegProj 0 1 (oddThetaBar k (j.val + 1)))
      have hL1_deg : IsTotDeg p.1.card L1 := by
        have h := isTotDeg_wedgeList (((List.finRange (2 * k + 2)).filter fun i => i ∈ p.1).map fun i =>
            bidegProj 0 1 (oddTheta k (i.val + 1))) (by
          intro y hy; rcases List.mem_map.mp hy with ⟨i, _, rfl⟩
          exact (isBideg_bidegProj (p := 0) (q := 1) _).isTotDeg)
        simpa [L1, List.length_map, hlen_filter] using h
      have hcomm : wedge L1 (wedge (bidegProj 0 1 (oddThetaBar k 1)) L2) =
          wedge (bidegProj 0 1 (oddThetaBar k 1))
            ((((-1 : ℤ) ^ p.1.card : ℤ) : ℂ) • wedge L1 L2) := by
        rw [← wedge_assoc, wedge_graded_comm hL1_deg (isBideg_bidegProj (p := 0) (q := 1) _).isTotDeg,
            wedge_smul_left, wedge_assoc, wedge_smul_right]; simp
      refine ⟨(((-1 : ℤ) ^ p.1.card : ℤ) : ℂ) • wedge L1 L2, ?_, hcomm⟩
      -- Every generator in `L1` (via `oddTheta k (i+1)`) and `L2` (via `oddThetaBar k (j+1)` for `j ≥ 1`)
      -- has `(0, 1)`-support strictly in `{r : r.val ≥ 2}`, hence avoids `f1` (`val = 1`)!
      have hno1_wedge : ∀ (x y : BidegForm (2 * k + 3)),
          (∀ b ∈ x.support, f1 ∉ b.2) → (∀ b ∈ y.support, f1 ∉ b.2) →
          ∀ b ∈ (wedge x y).support, f1 ∉ b.2 := by
        intro x y hx hy b hb
        unfold wedge at hb
        obtain ⟨u, hu, hb2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb)
        obtain ⟨v, hv, hb3⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb2)
        have hb4 := Finsupp.support_smul hb3
        rw [wedgeBasis_eq_smul_mon] at hb4
        split_ifs at hb4 with hdisj
        · have hb5 := Finsupp.support_smul hb4
          rw [support_mon, Finset.mem_singleton] at hb5; subst hb5
          simp [hx u hu, hy v hv]
        · simp at hb4
      have hno1_wl : ∀ l : List (BidegForm (2 * k + 3)),
          (∀ x ∈ l, ∀ b ∈ x.support, f1 ∉ b.2) → ∀ b ∈ (wedgeList l).support, f1 ∉ b.2 := by
        intro l; induction l with
        | nil => intro _ b hb; rw [wedgeList_nil, oneForm, support_mon, Finset.mem_singleton] at hb; subst hb; simp
        | cons a ls ih =>
          intro hl; exact hno1_wedge a (wedgeList ls) (hl a List.mem_cons_self)
            (ih fun x hx => hl x (List.mem_cons_of_mem a hx))
      intro b hb
      apply hno1_wedge L1 L2
      · apply hno1_wl; intro x hx
        rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
        by_cases hlt : i.val + 1 < 2 * k + 2
        · rw [bidegProj01_oddTheta_step k (i.val + 1) hlt]
          intro c hc; rw [Finsupp.support_neg] at hc
          obtain ⟨_, r, hK, hr⟩ := (bidegProj01_oddThetaBar_support k (i.val + 2) (by omega)).1 c hc
          rw [hK, Finset.mem_singleton]; intro heq
          have := congrArg Fin.val heq; simp [f1, Nat.mod_eq_of_lt (show 1 < 2 * k + 3 by omega)] at this
          omega
        · have heq : i.val + 1 = 2 * k + 2 := by omega
          rw [heq, bidegProj01_oddTheta_top]; intro c hc; simp at hc
      · apply hno1_wl; intro x hx
        rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
        have hj' : j ≠ f0_fib := (Finset.mem_erase.mp (by simpa using (List.mem_filter.mp hj).2)).1
        have hjpos : 1 ≤ j.val := by
          have : j.val ≠ 0 := fun h => hj' (Fin.ext h); omega
        intro c hc
        obtain ⟨_, r, hK, hr⟩ := (bidegProj01_oddThetaBar_support k (j.val + 1) (by omega)).1 c hc
        rw [hK, Finset.mem_singleton]; intro heq
        have := congrArg Fin.val heq; simp [f1, Nat.mod_eq_of_lt (show 1 < 2 * k + 3 by omega)] at this
        omega
      · exact Finsupp.support_smul hb
    -- Sum over `p ∈ α.support` with `f0_fib ∈ p.2`
    classical
    let γ : BidegForm (2 * k + 3) :=
      α.support.sum fun p =>
        if h : p ∈ α.support ∧ f0_fib ∈ p.2 then α p • Classical.choose (hmonB p h.1 h.2) else 0
    refine ⟨γ, ?_, ?_⟩
    · intro b hb
      obtain ⟨p, _, hpm⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb)
      split_ifs at hpm with h
      · exact (Classical.choose_spec (hmonB p h.1 h.2)).1 b (Finsupp.support_smul hpm)
      · simp at hpm
    · conv_lhs => rw [form_eq_sum_mon α, oddThetaToPhiMap_sum, bidegProj_sum]
      rw [wedge_sum_right]
      apply Finset.sum_congr rfl; intro p hp
      rw [oddThetaToPhiMap_smul, bidegProj_smul]
      by_cases h0 : f0_fib ∈ p.2
      · split_ifs with h
        · rw [wedge_smul_right]
          conv_lhs => rw [(Classical.choose_spec (hmonB p h.1 h.2)).2]
        · exact absurd ⟨hp, h0⟩ h
      · split_ifs with h
        · exact absurd h.2 h0
        · rw [wedge_zero_right, hpartA p hp h0, smul_zero]
  -- Now conclude `κ = 0` by extracting the `f1`-divisible part of `hProj`!
  obtain ⟨γ, hγ_no1, hγ_eq⟩ := hpartB
  rw [hγ_eq] at hProj
  set rest := bidegProj 0 1 (oddThetaBar k 1) - gen01 f1
  have hbar1 : bidegProj 0 1 (oddThetaBar k 1) = gen01 f1 + rest := by simp [rest]
  have hrest_no1 : ∀ b ∈ rest.support, f1 ∉ b.2 := by
    intro b hb
    obtain ⟨_, r, hK, hr⟩ := (bidegProj01_oddThetaBar_support k 1 (by omega)).2 b hb
    rw [hK, Finset.mem_singleton]; intro heq
    have := congrArg Fin.val heq; simp [f1, Nat.mod_eq_of_lt (show 1 < 2 * k + 3 by omega)] at this
    omega
  have hrest_γ_no1 : ∀ b ∈ (wedge rest γ).support, f1 ∉ b.2 := by
    intro b hb; unfold wedge at hb
    obtain ⟨u, hu, hb2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb)
    obtain ⟨v, hv, hb3⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb2)
    have hb4 := Finsupp.support_smul hb3; rw [wedgeBasis_eq_smul_mon] at hb4
    split_ifs at hb4 with hdisj
    · have hb5 := Finsupp.support_smul hb4; rw [support_mon, Finset.mem_singleton] at hb5; subst hb5
      simp [hrest_no1 u hu, hγ_no1 v hv]
    · simp at hb4
  rw [hbar1, wedge_add_left] at hProj
  -- Prove `γ = 0`: for every `p ∈ γ.support`, evaluate `hProj` at `(p.1, insert f1 p.2)`!
  have hγ0 : γ = 0 := by
    ext p; rw [Finsupp.zero_apply]; by_contra hnz
    have hp : p ∈ γ.support := Finsupp.mem_support_iff.mpr hnz
    have hf1_not : f1 ∉ p.2 := hγ_no1 p hp
    have hpt := congrArg (fun x : BidegForm (2 * k + 3) => x (p.1, insert f1 p.2)) hProj
    rw [Finsupp.add_apply, Finsupp.smul_apply, mon_apply] at hpt
    -- RHS vanishes since `f1 ∈ insert f1 p.2` while `f1 ∉ (univ.erase 0).erase 1`!
    have hRHS0 : (∅, (Finset.univ.erase (Fin.ofNat (2 * k + 3) 0)).erase f1) ≠ (p.1, insert f1 p.2) := by
      intro hEq
      have h1 : f1 ∈ (Finset.univ.erase (Fin.ofNat (2 * k + 3) 0)).erase f1 :=
        (Prod.mk.inj hEq).2.symm ▸ Finset.mem_insert_self f1 p.2
      exact (Finset.mem_erase.mp h1).1 rfl
    rw [ite_eq_right hRHS0, smul_zero] at hpt
    -- `wedge rest γ` vanishes at `(p.1, insert f1 p.2)` since `f1 ∈ insert f1 p.2`
    have hrg0 : (wedge rest γ) (p.1, insert f1 p.2) = 0 := by
      by_contra h; exact hrest_γ_no1 _ (Finsupp.mem_support_iff.mpr h) (Finset.mem_insert_self f1 p.2)
    rw [hrg0, add_zero] at hpt
    -- `wedge (gen01 f1) γ` at `(p.1, insert f1 p.2)` is `± γ p`!
    rw [form_eq_sum_mon γ, wedge_sum_right, Finsupp.finsetSum_apply] at hpt
    rw [Finset.sum_eq_single p] at hpt
    · rw [wedge_smul_right, wedge_gen01_mon_of_notMem hf1_not, smul_smul, Finsupp.smul_apply,
          mon_apply_self, smul_eq_mul, mul_one] at hpt
      have hsign : (((-1 : ℤ) ^ (p.1.card + posIn f1 p.2) : ℤ) : ℂ) ≠ 0 := by
        have : (-1 : ℤ) ^ (p.1.card + posIn f1 p.2) ≠ 0 := pow_ne_zero _ (by decide)
        exact_mod_cast this
      exact hnz ((mul_eq_zero.mp hpt).resolve_right hsign)
    · intro q hq hqp
      rw [wedge_smul_right, wedge_gen01_mon_of_notMem (hγ_no1 q hq), smul_smul,
          Finsupp.smul_apply, mon_apply, ite_eq_right]
      · simp
      · intro hEq; apply hqp
        have h1 : q.1 = p.1 := (Prod.mk.inj hEq).1
        have h2 : q.2 = p.2 := by
          have := congrArg (fun X => X.erase f1) (Prod.mk.inj hEq).2
          simpa [Finset.erase_insert (hγ_no1 q hq), Finset.erase_insert hf1_not] using this
        exact Prod.ext h1 h2
    · intro h; exact absurd hp h
  rw [hγ0, wedge_zero_right, wedge_zero_right, add_zero] at hProj
  have hpt := congrArg (fun x : BidegForm (2 * k + 3) =>
    x (∅, (Finset.univ.erase (Fin.ofNat (2 * k + 3) 0)).erase f1)) hProj
  simp only [Finsupp.zero_apply, Finsupp.smul_apply, mon_apply_self, smul_eq_mul, mul_one] at hpt
  exact hpt.symm

/-! ### Part 2: Weights, Odd Denominators `D(ε)`, `C > 1`, and Integrability of `dGenM k` -/

private lemma oddWeightR_pair_sum (k t : ℕ) :
    oddWeightR k (2 * t) + oddWeightR k (2 * t + 1) = 0 := by
  unfold oddWeightR
  have h1 : (2 * t) / 2 = t := by omega
  have h2 : (2 * t + 1) / 2 = t := by omega
  have h3 : (2 * t) % 2 = 0 := by omega
  simp [h1, h2, h3]

private lemma oddWeightR_sum_zero (k : ℕ) :
    ((Finset.range (2 * k + 2)).sum fun j => oddWeightR k j) = 0 := by
  suffices h : ∀ m : ℕ, ((Finset.range (2 * m)).sum fun j => oddWeightR k j) = 0 by
    simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using h (k + 1)
  intro m; induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, zero_add, oddWeightR_pair_sum]

private lemma oddAlpha_half_int (k j : ℕ) :
    ∃ z : ℤ, oddAlpha k j = (z : ℚ) + 1 / 2 := by
  induction j with
  | zero => exact ⟨0, by simp [oddAlpha]⟩
  | succ j ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨oddWeightR k j - z - 1, ?_⟩
    simp only [oddAlpha, hz]; push_cast; ring

private lemma oddBeta_eq_oddAlpha_succ (k j : ℕ) :
    oddBeta k j = oddAlpha k (j + 1) := rfl

private lemma oddBeta_ne_zero (k j : ℕ) : oddBeta k j ≠ 0 := by
  rw [oddBeta_eq_oddAlpha_succ]
  obtain ⟨z, hz⟩ := oddAlpha_half_int k (j + 1)
  rw [hz]; intro h
  have h2 : ((2 * z + 1 : ℤ) : ℚ) = 0 := by push_cast; linarith
  have h3 : (2 * z + 1 : ℤ) = 0 := by exact_mod_cast h2
  omega

private lemma oddAlpha_add_oddBeta (k j : ℕ) :
    oddAlpha k j + oddBeta k j = (oddWeightR k j : ℚ) := by
  unfold oddBeta; ring

private lemma oddAlpha_sub_oddBeta_succ (k j : ℕ) :
    oddAlpha k j - oddBeta k (j + 1) = ((oddWeightR k j - oddWeightR k (j + 1) : ℤ) : ℚ) := by
  have h1 := oddAlpha_add_oddBeta k j
  have h2 := oddAlpha_add_oddBeta k (j + 1)
  have h3 : oddAlpha k (j + 1) = oddBeta k j := rfl
  push_cast; linarith

private lemma oddModeShift_sub_sum_alpha (k : ℕ) :
    oddModeShift k - (Finset.range (2 * k + 1)).sum (fun j => oddAlpha k j) = -1 := by
  unfold oddModeShift
  have hpair : (Finset.range (2 * k + 1)).sum (fun j => oddAlpha k (j + 1) + oddAlpha k j) =
      (Finset.range (2 * k + 1)).sum (fun j => (oddWeightR k j : ℚ)) := by
    apply Finset.sum_congr rfl; intro j _
    rw [← oddBeta_eq_oddAlpha_succ, add_comm, oddAlpha_add_oddBeta]
  have hsum : (Finset.range (2 * k + 1)).sum (fun j => (oddWeightR k j : ℚ)) = 1 := by
    have h0 := oddWeightR_sum_zero k
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Finset.sum_range_succ] at h0
    have hlast : oddWeightR k (2 * k + 1) = -1 := by
      unfold oddWeightR
      have h1 : (2 * k + 1) / 2 = k := by omega
      simp [h1]
    have htot : (Finset.range (2 * k + 1)).sum (fun j => oddWeightR k j) = 1 := by linarith
    have hcast : ((Finset.range (2 * k + 1)).sum (fun j => oddWeightR k j) : ℚ) = 1 := by
      exact_mod_cast htot
    simpa using hcast
  rw [Finset.sum_add_distrib] at hpair
  linarith

/-- Integer denominator `D(ε) = -1 + ∑_{i=0}^{2k} (if ε i then r_i - r_{i+1} else 0)`. -/
private def oddDenomZ (k : ℕ) (ε : Fin (2 * k + 1) → Bool) : ℤ :=
  -1 + Finset.univ.sum fun i : Fin (2 * k + 1) =>
    if ε i then oddWeightR k i.val - oddWeightR k (i.val + 1) else 0

private lemma oddBaseB_odd (k : ℕ) : oddBaseB k % 2 = 1 := by
  unfold oddBaseB
  have h2 : (2 : ℤ) ^ (2 * k + 2) % 2 = 0 := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]; omega
  omega

private lemma oddWeightR_odd (k j : ℕ) : oddWeightR k j % 2 = 1 ∨ oddWeightR k j % 2 = -1 := by
  unfold oddWeightR
  have hpow : ∀ n : ℕ, (oddBaseB k) ^ n % 2 = 1 := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Int.mul_emod, ih, oddBaseB_odd]; norm_num
  split_ifs
  · left; exact hpow _
  · have h := hpow (k - j / 2)
    have : (-(oddBaseB k) ^ (k - j / 2)) % 2 = 1 := by omega
    left; exact this

private lemma oddStep_even (k j : ℕ) : (oddWeightR k j - oddWeightR k (j + 1)) % 2 = 0 := by
  rcases oddWeightR_odd k j with h1 | h1 <;> rcases oddWeightR_odd k (j + 1) with h2 | h2 <;> omega

private lemma oddDenomZ_ne_zero (k : ℕ) (ε : Fin (2 * k + 1) → Bool) : oddDenomZ k ε ≠ 0 := by
  have hsum_even : (Finset.univ.sum fun i : Fin (2 * k + 1) =>
      if ε i then oddWeightR k i.val - oddWeightR k (i.val + 1) else 0) % 2 = 0 := by
    suffices h : ∀ s : Finset (Fin (2 * k + 1)),
        (s.sum fun i => if ε i then oddWeightR k i.val - oddWeightR k (i.val + 1) else 0) % 2 = 0 from
      h Finset.univ
    intro s; classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Int.add_emod, ih]
      split_ifs
      · rw [oddStep_even]; simp
      · simp
  unfold oddDenomZ; omega

/-- Quantitative bound `C = ∑_ε (-(-1)^|ε|) / D(ε) > 1` for EVERY `k : ℕ`! -/
private lemma oddC_gt_one (k : ℕ) :
    (1 : ℝ) < Finset.univ.sum fun ε : Fin (2 * k + 1) → Bool =>
      ((-((-1 : ℤ) ^ (Finset.univ.filter fun i => ε i = true).card) : ℤ) : ℝ) /
        (oddDenomZ k ε : ℝ) := by
  let ε₀ : Fin (2 * k + 1) → Bool := fun _ => false
  let ε₁ : Fin (2 * k + 1) → Bool := fun i => decide (i = Fin.last (2 * k))
  have hε₀_ne_ε₁ : ε₀ ≠ ε₁ := by
    intro h
    have := congrFun h (Fin.last (2 * k))
    simp [ε₀, ε₁] at this
  have hD0 : oddDenomZ k ε₀ = -1 := by simp [oddDenomZ, ε₀]
  have hD1 : oddDenomZ k ε₁ = 1 := by
    unfold oddDenomZ
    rw [Finset.sum_eq_single (Fin.last (2 * k))]
    · simp only [ε₁, decide_true, ↓reduceIte, Fin.val_last]
      unfold oddWeightR
      have h1 : (2 * k) / 2 = k := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      have h3 : (2 * k) % 2 = 0 := by omega
      simp [h1, h2, h3]
    · intro i _ hne; simp [ε₁, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hterm0 : ((-((-1 : ℤ) ^ (Finset.univ.filter fun i => ε₀ i = true).card) : ℤ) : ℝ) /
      (oddDenomZ k ε₀ : ℝ) = 1 := by
    have hemp : (Finset.univ.filter fun i : Fin (2 * k + 1) => ε₀ i = true) = ∅ := by
      ext i; simp [ε₀]
    rw [hemp, Finset.card_empty, hD0]; norm_num
  have hterm1 : ((-((-1 : ℤ) ^ (Finset.univ.filter fun i => ε₁ i = true).card) : ℤ) : ℝ) /
      (oddDenomZ k ε₁ : ℝ) = 1 := by
    have hsing : (Finset.univ.filter fun i : Fin (2 * k + 1) => ε₁ i = true) = {Fin.last (2 * k)} := by
      ext i; simp [ε₁]
    rw [hsing, Finset.card_singleton, hD1]; norm_num
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ε₀)]
  have hε₁_mem : ε₁ ∈ Finset.univ.erase ε₀ := Finset.mem_erase.mpr ⟨hε₀_ne_ε₁.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hε₁_mem, hterm0, hterm1]
  set T := (Finset.univ.erase ε₀).erase ε₁
  by_cases hk0 : k = 0
  · subst hk0
    have hTemp : T = ∅ := by
      ext ε; simp only [T, Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false]
      intro ⟨h1, h0⟩
      rcases Bool.eq_false_or_eq_true (ε 0) with ht | hf
      · apply h1; funext i; fin_cases i; simpa [ε₁] using ht
      · apply h0; funext i; fin_cases i; simpa [ε₀] using hf
    rw [hTemp, Finset.sum_empty]; norm_num
  -- Case `k ≥ 1`: `B = 2^(2k+2) + 1 ≥ 17`, every `ε ∈ T` has `|oddDenomZ k ε| ≥ B / 2` (specifically `2 * |D(ε)| ≥ B`)!
  have hk1 : 1 ≤ k := by omega
  set B : ℤ := oddBaseB k
  have hB17 : 17 ≤ B := by
    unfold B oddBaseB
    have hpow : (16 : ℤ) ≤ (2 : ℤ) ^ (2 * k + 2) := by
      calc (16 : ℤ) = (2 : ℤ) ^ 4 := by norm_num
        _ ≤ (2 : ℤ) ^ (2 * k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by linarith : (0 : ℤ) < B)
  -- Key lower bound: for every `ε ∈ T`, `B ≤ 2 * |oddDenomZ k ε|`!
  have htail_denom : ∀ ε ∈ T, B ≤ 2 * |oddDenomZ k ε| := by
    intro ε hεT
    have hne1 : ε ≠ ε₁ := (Finset.mem_erase.mp hεT).1
    have hne0 : ε ≠ ε₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hεT).2).1
    -- Some pair `t < k` has `ε (2*t) = true ∨ ε (2*t+1) = true`
    have hex_pair : ∃ t : ℕ, ∃ ht : t < k, (ε ⟨2 * t, by omega⟩ = true ∨ ε ⟨2 * t + 1, by omega⟩ = true) := by
      by_contra hall; push Not at hall
      have hlt : ∀ i : Fin (2 * k + 1), i.val < 2 * k → ε i = false := by
        intro i hi
        have h1 := hall (i.val / 2) (by omega)
        rcases Nat.mod_two_eq_zero_or_one i.val with he | ho
        · have heq : (⟨2 * (i.val / 2), by omega⟩ : Fin (2 * k + 1)) = i := Fin.ext (by simp; omega)
          have hne := h1.1; rw [heq] at hne; exact Bool.eq_false_iff.mpr hne
        · have heq : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin (2 * k + 1)) = i := Fin.ext (by simp; omega)
          have hne := h1.2; rw [heq] at hne; exact Bool.eq_false_iff.mpr hne
      rcases Bool.eq_false_or_eq_true (ε (Fin.last (2 * k))) with ht | hf
      · apply hne1; funext i
        have hilt := i.isLt
        by_cases hi : i.val < 2 * k
        · rw [hlt i hi]; simp [ε₁, show i ≠ Fin.last (2 * k) from fun h => by rw [h] at hi; simp at hi]
        · have hEq : i = Fin.last (2 * k) := Fin.ext (by simp; omega)
          rw [hEq, ht]; simp [ε₁]
      · apply hne0; funext i
        have hilt := i.isLt
        by_cases hi : i.val < 2 * k
        · exact hlt i hi
        · have hEq : i = Fin.last (2 * k) := Fin.ext (by simp; omega)
          rw [hEq]; exact hf
    -- Pick the SMALLEST such `t₀ < k` (largest scale `a = k - t₀ ≥ 1`)
    classical
    let P : Finset ℕ := (Finset.range k).filter fun t =>
      ∃ h : t < k, ε ⟨2 * t, by omega⟩ = true ∨ ε ⟨2 * t + 1, by omega⟩ = true
    have hPne : P.Nonempty := by
      obtain ⟨t, ht, h⟩ := hex_pair
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ht, h⟩⟩
    set t₀ := P.min' hPne
    have ht₀_mem := Finset.mem_filter.mp (P.min'_mem hPne)
    have ht₀_lt : t₀ < k := Finset.mem_range.mp ht₀_mem.1
    have ht₀_true : ε ⟨2 * t₀, by omega⟩ = true ∨ ε ⟨2 * t₀ + 1, by omega⟩ = true := ht₀_mem.2.2
    have hbefore : ∀ i : Fin (2 * k + 1), i.val < 2 * t₀ → ε i = false := by
      intro i hi
      have hdiv : i.val / 2 < t₀ := by omega
      have hnotP : i.val / 2 ∉ P := fun h => by have := Finset.min'_le P _ h; omega
      have hnot : ¬ (ε ⟨2 * (i.val / 2), by omega⟩ = true ∨ ε ⟨2 * (i.val / 2) + 1, by omega⟩ = true) := by
        intro hor; apply hnotP
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hor⟩
      rcases Nat.mod_two_eq_zero_or_one i.val with he | ho
      · have heq : (⟨2 * (i.val / 2), by have := i.isLt; omega⟩ : Fin (2 * k + 1)) = i := Fin.ext (by simp; omega)
        exact Bool.eq_false_iff.mpr (fun h => hnot (Or.inl (heq.symm ▸ h)))
      · have heq : (⟨2 * (i.val / 2) + 1, by have := i.isLt; omega⟩ : Fin (2 * k + 1)) = i := Fin.ext (by simp; omega)
        exact Bool.eq_false_iff.mpr (fun h => hnot (Or.inr (heq.symm ▸ h)))
    -- Compute step sizes at `2*t₀` (`+2 B^a`) and `2*t₀+1` (`-(B^a + B^(a-1))`)
    set a := k - t₀
    have ha1 : 1 ≤ a := by omega
    have hstep_even : ∀ t : ℕ, t ≤ k →
        oddWeightR k (2 * t) - oddWeightR k (2 * t + 1) = 2 * B ^ (k - t) := by
      intro t _; unfold oddWeightR B
      have h1 : (2 * t) / 2 = t := by omega
      have h2 : (2 * t + 1) / 2 = t := by omega
      have h3 : (2 * t) % 2 = 0 := by omega
      simp [h1, h2, h3]; ring
    have hstep_odd : ∀ t : ℕ, t < k →
        oddWeightR k (2 * t + 1) - oddWeightR k (2 * t + 2) = -(B ^ (k - t) + B ^ (k - (t + 1))) := by
      intro t _; unfold oddWeightR B
      have h1 : (2 * t + 1) / 2 = t := by omega
      have h2 : (2 * t + 2) / 2 = t + 1 := by omega
      have h4 : (2 * t + 2) % 2 = 0 := by omega
      simp [h1, h2, h4]; ring
    -- Split `oddDenomZ k ε = main + tail`, where `|main| ≥ B^a - B^(a-1)` and `|tail| ≤ 5 * B^(a-1)`!
    let iA : Fin (2 * k + 1) := ⟨2 * t₀, by omega⟩
    let iB : Fin (2 * k + 1) := ⟨2 * t₀ + 1, by omega⟩
    set main : ℤ :=
      (if ε iA then oddWeightR k iA.val - oddWeightR k (iA.val + 1) else 0) +
      (if ε iB then oddWeightR k iB.val - oddWeightR k (iB.val + 1) else 0)
    set tail : ℤ := -1 + ((Finset.univ.filter fun i : Fin (2 * k + 1) => 2 * t₀ + 2 ≤ i.val).sum fun i =>
      if ε i then oddWeightR k i.val - oddWeightR k (i.val + 1) else 0)
    have hdecomp : oddDenomZ k ε = main + tail := by
      unfold oddDenomZ main tail
      have hsplit : (Finset.univ.sum fun i : Fin (2 * k + 1) =>
          if ε i then oddWeightR k i.val - oddWeightR k (i.val + 1) else 0) =
          (if ε iA then oddWeightR k iA.val - oddWeightR k (iA.val + 1) else 0) +
          (if ε iB then oddWeightR k iB.val - oddWeightR k (iB.val + 1) else 0) +
          ((Finset.univ.filter fun i : Fin (2 * k + 1) => 2 * t₀ + 2 ≤ i.val).sum fun i =>
            if ε i then oddWeightR k i.val - oddWeightR k (i.val + 1) else 0) := by
        have hpart : (Finset.univ : Finset (Fin (2 * k + 1))) =
            (Finset.univ.filter fun i : Fin (2 * k + 1) => i.val < 2 * t₀) ∪
            ({iA, iB} ∪ Finset.univ.filter fun i : Fin (2 * k + 1) => 2 * t₀ + 2 ≤ i.val) := by
          ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
            Finset.mem_insert, Finset.mem_singleton, true_and, true_iff, iA, iB, Fin.ext_iff]
          omega
        have hd1 : Disjoint (Finset.univ.filter fun i : Fin (2 * k + 1) => i.val < 2 * t₀)
            ({iA, iB} ∪ Finset.univ.filter fun i : Fin (2 * k + 1) => 2 * t₀ + 2 ≤ i.val) := by
          rw [Finset.disjoint_left]; intro i hi1 hi2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton, iA, iB, Fin.ext_iff] at hi1 hi2
          omega
        have hd2 : Disjoint ({iA, iB} : Finset (Fin (2 * k + 1)))
            (Finset.univ.filter fun i : Fin (2 * k + 1) => 2 * t₀ + 2 ≤ i.val) := by
          rw [Finset.disjoint_left]; intro i hi1 hi2
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
            Finset.mem_univ, true_and, iA, iB, Fin.ext_iff] at hi1 hi2
          omega
        have hbef0 : ((Finset.univ.filter fun i : Fin (2 * k + 1) => i.val < 2 * t₀).sum fun i =>
            if ε i then oddWeightR k i.val - oddWeightR k (i.val + 1) else 0) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            rw [hbefore i (Finset.mem_filter.mp hi).2]; simp
        conv_lhs => rw [hpart]
        rw [Finset.sum_union hd1, hbef0, zero_add, Finset.sum_union hd2,
            Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp [iA, iB] at this)]
      linarith
    have hmain_lb : B ^ a - B ^ (a - 1) ≤ |main| := by
      have hA_val : oddWeightR k iA.val - oddWeightR k (iA.val + 1) = 2 * B ^ a := hstep_even t₀ (by omega)
      have hB_val : oddWeightR k iB.val - oddWeightR k (iB.val + 1) = -(B ^ a + B ^ (a - 1)) := by
        simpa [a, show k - (t₀ + 1) = a - 1 by omega] using hstep_odd t₀ ht₀_lt
      have hBa_pos : (0 : ℤ) < B ^ (a - 1) := pow_pos (by linarith) _
      have hBa_eq : B ^ a = B * B ^ (a - 1) := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ, mul_comm]
      have hBa_pos' : (0 : ℤ) < B ^ a := by nlinarith
      unfold main; rw [hA_val, hB_val]
      rcases Bool.eq_false_or_eq_true (ε iA) with hAt | hAf <;>
        rcases Bool.eq_false_or_eq_true (ε iB) with hBt | hBf
      · simp only [hAt, hBt, ↓reduceIte]
        rw [abs_of_nonneg (by nlinarith)]; nlinarith
      · simp only [hAt, hBf, Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [abs_of_nonneg (by nlinarith)]; nlinarith
      · simp only [hAf, hBt, Bool.false_eq_true, ↓reduceIte, zero_add, abs_neg]
        rw [abs_of_nonneg (by nlinarith)]; nlinarith
      · exfalso; dsimp only [iA, iB] at hAf hBf
        rcases ht₀_true with h | h
        · rw [h] at hAf; exact Bool.noConfusion hAf
        · rw [h] at hBf; exact Bool.noConfusion hBf
    have htail_ub : |tail| ≤ 5 * B ^ (a - 1) := by
      have hsum_abs : ∀ m : ℕ, m ≤ k →
          1 + ((Finset.univ.filter fun i : Fin (2 * k + 1) => 2 * (k - m) ≤ i.val).sum fun i =>
            |oddWeightR k i.val - oddWeightR k (i.val + 1)|) ≤ 5 * B ^ m := by
        intro m; induction m with
        | zero =>
          intro _
          have hfil : (Finset.univ.filter fun i : Fin (2 * k + 1) => 2 * (k - 0) ≤ i.val) = {Fin.last (2 * k)} := by
            ext i; simp only [Nat.sub_zero, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, Fin.ext_iff, Fin.val_last]; omega
          rw [hfil, Finset.sum_singleton, Fin.val_last, hstep_even k le_rfl]
          simp
        | succ m ih =>
          intro hm
          let jA : Fin (2 * k + 1) := ⟨2 * (k - (m + 1)), by omega⟩
          let jB : Fin (2 * k + 1) := ⟨2 * (k - (m + 1)) + 1, by omega⟩
          have hpart : (Finset.univ.filter fun i : Fin (2 * k + 1) => 2 * (k - (m + 1)) ≤ i.val) =
              {jA, jB} ∪ (Finset.univ.filter fun i : Fin (2 * k + 1) => 2 * (k - m) ≤ i.val) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_insert, Finset.mem_singleton, jA, jB, Fin.ext_iff]; omega
          have hdisj : Disjoint ({jA, jB} : Finset (Fin (2 * k + 1)))
              (Finset.univ.filter fun i : Fin (2 * k + 1) => 2 * (k - m) ≤ i.val) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
              Finset.mem_univ, true_and, jA, jB, Fin.ext_iff] at h1 h2; omega
          rw [hpart, Finset.sum_union hdisj,
              Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp [jA, jB] at this)]
          have hA' : |oddWeightR k jA.val - oddWeightR k (jA.val + 1)| = 2 * B ^ (m + 1) := by
            have := hstep_even (k - (m + 1)) (by omega)
            rw [show k - (k - (m + 1)) = m + 1 by omega] at this
            rw [show jA.val = 2 * (k - (m + 1)) from rfl, this, abs_of_nonneg (by positivity)]
          have hB' : |oddWeightR k jB.val - oddWeightR k (jB.val + 1)| = B ^ (m + 1) + B ^ m := by
            have := hstep_odd (k - (m + 1)) (by omega)
            rw [show k - (k - (m + 1)) = m + 1 by omega, show k - (k - (m + 1) + 1) = m by omega] at this
            rw [show jB.val = 2 * (k - (m + 1)) + 1 from rfl, this, abs_neg, abs_of_nonneg (by positivity)]
          have hih := ih (by omega)
          have hBm_pos : (0 : ℤ) < B ^ m := pow_pos (by linarith) m
          have hBsucc : B ^ (m + 1) = B * B ^ m := by rw [pow_succ, mul_comm]
          nlinarith
      have htri : |tail| ≤ 1 + ((Finset.univ.filter fun i : Fin (2 * k + 1) => 2 * t₀ + 2 ≤ i.val).sum fun i =>
          |oddWeightR k i.val - oddWeightR k (i.val + 1)|) := by
        let S_tail : Finset (Fin (2 * k + 1)) := Finset.univ.filter fun i => 2 * t₀ + 2 ≤ i.val
        let f_tail : Fin (2 * k + 1) → ℤ := fun i =>
          if ε i then oddWeightR k i.val - oddWeightR k (i.val + 1) else 0
        have htail_eq : tail = -1 + S_tail.sum f_tail := rfl
        rw [htail_eq]
        calc |-1 + S_tail.sum f_tail| ≤ |(-1 : ℤ)| + |S_tail.sum f_tail| := abs_add_le _ _
          _ ≤ 1 + S_tail.sum (fun i => |f_tail i|) := by
              rw [show |(-1 : ℤ)| = 1 by decide]
              exact add_le_add le_rfl (Finset.abs_sum_le_sum_abs f_tail S_tail)
          _ ≤ 1 + S_tail.sum (fun i => |oddWeightR k i.val - oddWeightR k (i.val + 1)|) := by
              apply add_le_add le_rfl; apply Finset.sum_le_sum; intro i _
              dsimp only [f_tail]; split_ifs <;> simp
      have hkm : 2 * (k - (a - 1)) = 2 * t₀ + 2 := by omega
      have hbd := hsum_abs (a - 1) (by omega)
      rw [hkm] at hbd
      exact le_trans htri hbd
    have hBa_eq : B ^ a = B * B ^ (a - 1) := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ, mul_comm]
    have hBa1_ge : (1 : ℤ) ≤ B ^ (a - 1) := one_le_pow₀ (by linarith)
    have hrev : |main| - |tail| ≤ |main + tail| := by
      have h1 := abs_add_le (main + tail) (-tail)
      rw [add_neg_cancel_right, abs_neg] at h1; linarith
    rw [hdecomp]
    nlinarith
  -- Sum the tail bound: `|∑_{ε ∈ T} ± 1 / D(ε)| ≤ T.card * (2 / B) < 1`!
  have htail_sum : -(T.sum fun ε : Fin (2 * k + 1) → Bool =>
      ((-((-1 : ℤ) ^ (Finset.univ.filter fun i => ε i = true).card) : ℤ) : ℝ) /
        (oddDenomZ k ε : ℝ)) ≤ (T.card : ℝ) * (2 / (B : ℝ)) := by
    rw [← Finset.sum_neg_distrib, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum; intro ε hεT
    have habs : (B : ℝ) / 2 ≤ |(oddDenomZ k ε : ℝ)| := by
      have h : (B : ℝ) ≤ 2 * |(oddDenomZ k ε : ℝ)| := by exact_mod_cast htail_denom ε hεT
      linarith
    have hnum : |((-((-1 : ℤ) ^ (Finset.univ.filter fun i => ε i = true).card) : ℤ) : ℝ)| = 1 := by
      rw [← Int.cast_abs, abs_neg, abs_neg_one_pow]; simp
    have hbd : |((-((-1 : ℤ) ^ (Finset.univ.filter fun i => ε i = true).card) : ℤ) : ℝ) /
        (oddDenomZ k ε : ℝ)| ≤ 2 / (B : ℝ) := by
      rw [abs_div, hnum, one_div]
      have hinv := inv_anti₀ (by linarith : (0 : ℝ) < (B : ℝ) / 2) habs
      rwa [inv_div] at hinv
    exact le_trans (neg_le_abs _) hbd
  have hcard_lt : (T.card : ℝ) * 2 < (B : ℝ) := by
    have h1 : T.card ≤ (Finset.univ : Finset (Fin (2 * k + 1) → Bool)).card := Finset.card_le_univ T
    have h2 : (Finset.univ : Finset (Fin (2 * k + 1) → Bool)).card = 2 ^ (2 * k + 1) := by
      simp
    have h3 : (T.card : ℤ) * 2 ≤ (2 : ℤ) ^ (2 * k + 2) := by
      have h1' : (T.card : ℤ) ≤ (2 : ℤ) ^ (2 * k + 1) := by exact_mod_cast (h2 ▸ h1)
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]; linarith
    have h4 : (T.card : ℤ) * 2 < B := by unfold B oddBaseB; linarith
    exact_mod_cast h4
  have hfrac_lt : (T.card : ℝ) * (2 / (B : ℝ)) < 1 := by
    rw [mul_div_assoc', div_lt_one hB_pos]; exact hcard_lt
  linarith

/-! ### Part 3: Diagonal `(θ, θ̄)` Automorphism, Integrability of `dGenM k`, and Both Extremal Arrows -/

private noncomputable def thetaGen10M (k : ℕ) (i : Fin (2 * k + 3)) : BidegForm (2 * k + 3) :=
  if i.val = 0 then gen10 i else oddTheta k i.val

private noncomputable def phiToThetaGen10M (k : ℕ) (i : Fin (2 * k + 3)) : BidegForm (2 * k + 3) :=
  if i.val = 0 then gen10 i
  else if i.val < 2 * k + 2 then gen10 i + gen01 (Fin.ofNat (2 * k + 3) (i.val + 1))
  else gen10 i

private noncomputable def dGenThetaM (k : ℕ) (i : Fin (2 * k + 3)) : BidegForm (2 * k + 3) :=
  if i.val = 0 then 0
  else
    let a : ℂ := ((oddAlpha k (i.val - 1) : ℚ) : ℂ)
    let b : ℂ := ((oddBeta k (i.val - 1) : ℚ) : ℂ)
    wedge ((-a) • gen10 (Fin.ofNat (2 * k + 3) 0) + (-b) • gen01 (Fin.ofNat (2 * k + 3) 0)) (gen10 i)

private lemma isTotDeg_one_thetaGen10M (k : ℕ) (i : Fin (2 * k + 3)) :
    IsTotDeg 1 (thetaGen10M k i) := by
  unfold thetaGen10M; split_ifs
  · exact isTotDeg_gen10 i
  · exact isTotDeg_one_oddTheta k i.val

private lemma isTotDeg_one_phiToThetaGen10M (k : ℕ) (i : Fin (2 * k + 3)) :
    IsTotDeg 1 (phiToThetaGen10M k i) := by
  unfold phiToThetaGen10M; split_ifs
  · exact isTotDeg_gen10 i
  · exact isTotDeg_add (isTotDeg_gen10 i) (isTotDeg_gen01 _)
  · exact isTotDeg_gen10 i

private lemma isTotDeg_two_dGenThetaM (k : ℕ) (i : Fin (2 * k + 3)) :
    IsTotDeg 2 (dGenThetaM k i) := by
  unfold dGenThetaM; split_ifs
  · exact isTotDeg_zero
  · exact isTotDeg_wedge
      (isTotDeg_add (isTotDeg_smul _ (isTotDeg_gen10 _)) (isTotDeg_smul _ (isTotDeg_gen01 _)))
      (isTotDeg_gen10 i)

private lemma isTotDeg_two_dGenM (k : ℕ) (i : Fin (2 * k + 3)) : IsTotDeg 2 (dGenM k i) := by
  unfold dGenM; split_ifs
  · exact isTotDeg_zero
  · exact isTotDeg_add
      (isTotDeg_wedge
        (isTotDeg_add (isTotDeg_smul _ (isTotDeg_gen10 _)) (isTotDeg_smul _ (isTotDeg_gen01 _)))
        (isTotDeg_gen10 i))
      (isTotDeg_smul _ (isTotDeg_wedge (isTotDeg_gen10 _) (isTotDeg_one_oddThetaBar k _)))
  · exact isTotDeg_wedge
      (isTotDeg_add (isTotDeg_smul _ (isTotDeg_gen10 _)) (isTotDeg_smul _ (isTotDeg_gen01 _)))
      (isTotDeg_gen10 i)

private lemma extAlgMap_theta_phi_M (k : ℕ) (α : BidegForm (2 * k + 3)) :
    extAlgMap (thetaGen10M k) (extAlgMap (phiToThetaGen10M k) α) = α := by
  rw [extAlgMap_comp (isTotDeg_one_thetaGen10M k)]
  have hgen : (fun i => extAlgMap (thetaGen10M k) (phiToThetaGen10M k i)) = gen10 := by
    ext i : 1
    unfold phiToThetaGen10M
    split_ifs with h0 hlt
    · rw [extAlgMap_gen10]; unfold thetaGen10M; rw [ite_eq_left h0]
    · rw [extAlgMap_add, extAlgMap_gen10, extAlgMap_gen01]
      set y : Fin (2 * k + 3) := Fin.ofNat (2 * k + 3) (i.val + 1)
      have hyv : y.val = i.val + 1 := by
        simp only [y, Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hti : thetaGen10M k i = oddTheta k i.val := by unfold thetaGen10M; rw [ite_eq_right h0]
      have hty : thetaGen10M k y = oddTheta k (i.val + 1) := by
        unfold thetaGen10M; rw [ite_eq_right (by omega), hyv]
      rw [hti, hty, ← oddThetaBar_eq_conjForm, (oddThetaInPhi_step k i.val hlt).1, sub_add_cancel]
      have hi_eq : Fin.ofNat (2 * k + 3) i.val = i :=
        Fin.ext (by simp only [Fin.val_ofNat]; exact Nat.mod_eq_of_lt i.isLt)
      rw [hi_eq]
    · rw [extAlgMap_gen10]
      have hieq : i.val = 2 * k + 2 := by omega
      have hti : thetaGen10M k i = oddTheta k (2 * k + 2) := by
        unfold thetaGen10M; rw [ite_eq_right h0, hieq]
      rw [hti, (oddThetaInPhi_top k).1]
      congr 1; apply Fin.ext; simp only [Fin.val_ofNat, hieq]; exact Nat.mod_eq_of_lt (by omega)
  rw [hgen, extAlgMap_id]

private lemma extAlgMap_phi_theta_M (k : ℕ) (α : BidegForm (2 * k + 3)) :
    extAlgMap (phiToThetaGen10M k) (extAlgMap (thetaGen10M k) α) = α := by
  rw [extAlgMap_comp (isTotDeg_one_phiToThetaGen10M k)]
  have hgen : (fun i => extAlgMap (phiToThetaGen10M k) (thetaGen10M k i)) = gen10 := by
    ext i : 1
    -- Prove by descending induction on `step = (2 * k + 2) - j` for `1 ≤ j ≤ 2 * k + 2`
    have hind : ∀ step : ℕ, step ≤ 2 * k + 1 →
        extAlgMap (phiToThetaGen10M k) (oddTheta k (2 * k + 2 - step)) =
          gen10 (Fin.ofNat (2 * k + 3) (2 * k + 2 - step)) := by
      intro step; induction step with
      | zero =>
        intro _
        rw [Nat.sub_zero, (oddThetaInPhi_top k).1, extAlgMap_gen10]
        unfold phiToThetaGen10M
        have hv : (Fin.ofNat (2 * k + 3) (2 * k + 2)).val = 2 * k + 2 := by
          simp only [Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      | succ step ih =>
        intro hstep
        set j := 2 * k + 2 - (step + 1)
        have hjlt : j < 2 * k + 2 := by omega
        have hj1 : j + 1 = 2 * k + 2 - step := by omega
        rw [(oddThetaInPhi_step k j hjlt).1, extAlgMap_sub, extAlgMap_gen10,
            oddThetaBar_eq_conjForm, extAlgMap_conjForm (isTotDeg_one_phiToThetaGen10M k),
            hj1, ih (by omega), conjForm_gen10, ← hj1]
        unfold phiToThetaGen10M
        have hv : (Fin.ofNat (2 * k + 3) j).val = j := by
          simp only [Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        rw [ite_eq_right (by omega), ite_eq_left (by omega), hv, add_sub_cancel_right]
    by_cases hi0 : i.val = 0
    · have hti : thetaGen10M k i = gen10 i := by unfold thetaGen10M; rw [ite_eq_left hi0]
      rw [hti, extAlgMap_gen10]; unfold phiToThetaGen10M; rw [ite_eq_left hi0]
    · have hti : thetaGen10M k i = oddTheta k i.val := by unfold thetaGen10M; rw [ite_eq_right hi0]
      rw [hti]
      have h := hind (2 * k + 2 - i.val) (by omega)
      rw [show 2 * k + 2 - (2 * k + 2 - i.val) = i.val by omega] at h
      rw [h]
      congr 1; apply Fin.ext; simp only [Fin.val_ofNat]; exact Nat.mod_eq_of_lt i.isLt
  rw [hgen, extAlgMap_id]

private lemma extDeriv_extAlgMap_phiToThetaM (k : ℕ) (α : BidegForm (2 * k + 3)) :
    extDeriv (dGenThetaM k) (extAlgMap (phiToThetaGen10M k) α) =
      extAlgMap (phiToThetaGen10M k) (extDeriv (dGenM k) α) := by
  apply extDeriv_extAlgMap (isTotDeg_two_dGenM k) (isTotDeg_two_dGenThetaM k)
    (isTotDeg_one_phiToThetaGen10M k)
  intro i
  have hp0 : phiToThetaGen10M k (Fin.ofNat (2 * k + 3) 0) = gen10 (Fin.ofNat (2 * k + 3) 0) := by
    unfold phiToThetaGen10M; simp
  have hodd_phi : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * k + 2 →
      extAlgMap (phiToThetaGen10M k) (oddThetaBar k j) = gen01 (Fin.ofNat (2 * k + 3) j) := by
    intro j hj1 hj2
    rw [oddThetaBar_eq_conjForm, extAlgMap_conjForm (isTotDeg_one_phiToThetaGen10M k)]
    have h1 : extAlgMap (phiToThetaGen10M k) (thetaGen10M k ⟨j, by omega⟩) = gen10 ⟨j, by omega⟩ := by
      have := extAlgMap_phi_theta_M k (gen10 ⟨j, by omega⟩)
      rwa [extAlgMap_gen10] at this
    have ht : thetaGen10M k ⟨j, by omega⟩ = oddTheta k j := by unfold thetaGen10M; simp [show j ≠ 0 by omega]
    rw [ht] at h1; rw [h1, conjForm_gen10]
    congr 1; apply Fin.ext; simp only [Fin.val_ofNat]; exact (Nat.mod_eq_of_lt (by omega)).symm
  by_cases hi0 : i.val = 0
  · have hp : phiToThetaGen10M k i = gen10 i := by unfold phiToThetaGen10M; rw [ite_eq_left hi0]
    have hd1 : dGenM k i = 0 := by unfold dGenM; rw [ite_eq_left hi0]
    have hd2 : dGenThetaM k i = 0 := by unfold dGenThetaM; rw [ite_eq_left hi0]
    rw [hp, hd1, extDeriv_gen10, hd2, extAlgMap_zero]
  · by_cases hilt : i.val < 2 * k + 2
    · set y : Fin (2 * k + 3) := Fin.ofNat (2 * k + 3) (i.val + 1)
      have hyv : y.val = i.val + 1 := by simp only [y, Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hp : phiToThetaGen10M k i = gen10 i + gen01 y := by
        unfold phiToThetaGen10M; rw [ite_eq_right hi0, ite_eq_left hilt]
      have hdM : dGenM k i =
          wedge ((-((oddAlpha k (i.val - 1) : ℚ) : ℂ)) • gen10 (Fin.ofNat (2 * k + 3) 0) +
                 (-((oddBeta k (i.val - 1) : ℚ) : ℂ)) • gen01 (Fin.ofNat (2 * k + 3) 0)) (gen10 i) +
          (((oddAlpha k (i.val - 1) : ℚ) : ℂ) - ((oddBeta k i.val : ℚ) : ℂ)) •
            wedge (gen10 (Fin.ofNat (2 * k + 3) 0)) (oddThetaBar k (i.val + 1)) := by
        unfold dGenM; rw [ite_eq_right hi0, ite_eq_left hilt]
      have hdTi : dGenThetaM k i =
          wedge ((-((oddAlpha k (i.val - 1) : ℚ) : ℂ)) • gen10 (Fin.ofNat (2 * k + 3) 0) +
                 (-((oddBeta k (i.val - 1) : ℚ) : ℂ)) • gen01 (Fin.ofNat (2 * k + 3) 0)) (gen10 i) := by
        unfold dGenThetaM; rw [ite_eq_right hi0]
      have hdTy : dGenThetaM k y =
          wedge ((-((oddAlpha k i.val : ℚ) : ℂ)) • gen10 (Fin.ofNat (2 * k + 3) 0) +
                 (-((oddBeta k i.val : ℚ) : ℂ)) • gen01 (Fin.ofNat (2 * k + 3) 0)) (gen10 y) := by
        unfold dGenThetaM; rw [ite_eq_right (by omega), show y.val - 1 = i.val by omega]
      rw [hp, hdM, extDeriv_add, extDeriv_gen10, extDeriv_gen01, hdTi, hdTy,
          extAlgMap_add, extAlgMap_smul,
          extAlgMap_wedge (isTotDeg_one_phiToThetaGen10M k),
          extAlgMap_wedge (isTotDeg_one_phiToThetaGen10M k),
          extAlgMap_add, extAlgMap_smul, extAlgMap_smul,
          extAlgMap_gen10, extAlgMap_gen01, hp0, conjForm_gen10, extAlgMap_gen10, hp,
          hodd_phi (i.val + 1) (by omega) (by omega)]
      rw [conjForm_wedge, conjForm_add, conjForm_smul, conjForm_smul,
          conjForm_gen10, conjForm_gen01, conjForm_gen10, map_neg, map_neg]
      have hconjQ : ∀ q : ℚ, starRingEnd ℂ (q : ℂ) = (q : ℂ) := fun q => by
        rw [← Complex.ofReal_ratCast, Complex.conj_ofReal]
      rw [hconjQ, hconjQ]
      have hba : oddAlpha k i.val = oddBeta k (i.val - 1) := by
        rw [oddBeta_eq_oddAlpha_succ, show i.val - 1 + 1 = i.val by omega]
      rw [hba]
      dsimp only [y]
      simp only [wedge_add_left, wedge_add_right, wedge_smul_left, sub_smul]
      simp only [neg_smul]
      abel
    · have hieq : i.val = 2 * k + 2 := by omega
      have hp : phiToThetaGen10M k i = gen10 i := by
        unfold phiToThetaGen10M; rw [ite_eq_right hi0, ite_eq_right hilt]
      have hdM : dGenM k i =
          wedge ((-((oddAlpha k (2 * k + 1) : ℚ) : ℂ)) • gen10 (Fin.ofNat (2 * k + 3) 0) +
                 (-((oddBeta k (2 * k + 1) : ℚ) : ℂ)) • gen01 (Fin.ofNat (2 * k + 3) 0)) (gen10 i) := by
        unfold dGenM; rw [ite_eq_right hi0, ite_eq_right hilt]
      have hdTi : dGenThetaM k i =
          wedge ((-((oddAlpha k (2 * k + 1) : ℚ) : ℂ)) • gen10 (Fin.ofNat (2 * k + 3) 0) +
                 (-((oddBeta k (2 * k + 1) : ℚ) : ℂ)) • gen01 (Fin.ofNat (2 * k + 3) 0)) (gen10 i) := by
        unfold dGenThetaM; rw [ite_eq_right hi0, show i.val - 1 = 2 * k + 1 by omega]
      rw [hp, hdM, extDeriv_gen10, hdTi, extAlgMap_wedge (isTotDeg_one_phiToThetaGen10M k),
          extAlgMap_add, extAlgMap_smul, extAlgMap_smul,
          extAlgMap_gen10, extAlgMap_gen01, hp0, conjForm_gen10, extAlgMap_gen10, hp]

private lemma extDeriv_extAlgMap_thetaM (k : ℕ) (α : BidegForm (2 * k + 3)) :
    extDeriv (dGenM k) (extAlgMap (thetaGen10M k) α) =
      extAlgMap (thetaGen10M k) (extDeriv (dGenThetaM k) α) := by
  have h := congrArg (extAlgMap (thetaGen10M k))
    (extDeriv_extAlgMap_phiToThetaM k (extAlgMap (thetaGen10M k) α))
  rw [extAlgMap_phi_theta_M, extAlgMap_theta_phi_M] at h
  exact h.symm

private lemma dGenM_isIntegrable (k : ℕ) : IsIntegrableDGA (dGenM k) := by
  -- First check `extDeriv (dGenThetaM k) (dGenThetaM k i) = 0` (immediate since `ω_i ∧ ω_i = 0`!)
  have hdT_sq : ∀ i : Fin (2 * k + 3), extDeriv (dGenThetaM k) (dGenThetaM k i) = 0 := by
    intro i
    by_cases hi0 : i.val = 0
    · have h0 : dGenThetaM k i = 0 := by unfold dGenThetaM; rw [ite_eq_left hi0]
      rw [h0, extDeriv_zero]
    · set ω : BidegForm (2 * k + 3) :=
        (-((oddAlpha k (i.val - 1) : ℚ) : ℂ)) • gen10 (Fin.ofNat (2 * k + 3) 0) +
        (-((oddBeta k (i.val - 1) : ℚ) : ℂ)) • gen01 (Fin.ofNat (2 * k + 3) 0)
      have hω1 : IsTotDeg 1 ω :=
        isTotDeg_add (isTotDeg_smul _ (isTotDeg_gen10 _)) (isTotDeg_smul _ (isTotDeg_gen01 _))
      have hd0 : dGenThetaM k (Fin.ofNat (2 * k + 3) 0) = 0 := by
        unfold dGenThetaM; simp
      have hdω : extDeriv (dGenThetaM k) ω = 0 := by
        simp only [ω, extDeriv_add, extDeriv_smul, extDeriv_gen10, extDeriv_gen01, hd0,
          conjForm_zero, smul_zero, add_zero]
      have hdi : dGenThetaM k i = wedge ω (gen10 i) := by unfold dGenThetaM; rw [ite_eq_right hi0]
      rw [hdi, extDeriv_wedge (isTotDeg_two_dGenThetaM k) hω1, hdω, wedge_zero_left, zero_add,
          extDeriv_gen10, hdi, ← wedge_assoc, wedge_self_of_odd hω1 ⟨0, rfl⟩,
          wedge_zero_left, smul_zero]
  have hdT_Int : IsIntegrableDGA (dGenThetaM k) := by
    refine ⟨?_, hdT_sq⟩
    intro i b hb; unfold dGenThetaM at hb; split_ifs at hb
    · simp at hb
    · rw [wedge_add_left, wedge_smul_left, wedge_smul_left] at hb
      rcases Finset.mem_union.mp (Finsupp.support_add hb) with h1 | h2
      · left; exact isBideg_wedge (isBideg_gen10 _) (isBideg_gen10 i) b (Finsupp.support_smul h1)
      · right; have h := isBideg_wedge (isBideg_gen01 (Fin.ofNat (2 * k + 3) 0)) (isBideg_gen10 i) b (Finsupp.support_smul h2)
        simpa using h
  constructor
  · intro i b hb
    unfold dGenM at hb; split_ifs at hb
    · simp at hb
    · rcases Finset.mem_union.mp (Finsupp.support_add hb) with h1 | h2
      · rw [wedge_add_left, wedge_smul_left, wedge_smul_left] at h1
        rcases Finset.mem_union.mp (Finsupp.support_add h1) with h1a | h1b
        · left; exact isBideg_wedge (isBideg_gen10 _) (isBideg_gen10 i) b (Finsupp.support_smul h1a)
        · right; have h := isBideg_wedge (isBideg_gen01 (Fin.ofNat (2 * k + 3) 0)) (isBideg_gen10 i) b (Finsupp.support_smul h1b)
          simpa using h
      · have h2' := Finsupp.support_smul h2
        have htot : b.1.card + b.2.card = 2 :=
          isTotDeg_wedge (isTotDeg_gen10 _) (isTotDeg_one_oddThetaBar k _) b h2'
        have hge1 : 1 ≤ b.1.card := by
          have := inHodgeFilt_wedge ((isBideg_gen10 (Fin.ofNat (2 * k + 3) 0)).inHodgeFilt le_rfl)
            (inHodgeFilt_zero_iff.mpr (isTotDeg_one_oddThetaBar k (i.val + 1))) b h2'
          exact this.1
        by_cases hb1 : b.1.card = 2
        · left; omega
        · right; omega
    · rw [wedge_add_left, wedge_smul_left, wedge_smul_left] at hb
      rcases Finset.mem_union.mp (Finsupp.support_add hb) with h1 | h2
      · left; exact isBideg_wedge (isBideg_gen10 _) (isBideg_gen10 i) b (Finsupp.support_smul h1)
      · right; have h := isBideg_wedge (isBideg_gen01 (Fin.ofNat (2 * k + 3) 0)) (isBideg_gen10 i) b (Finsupp.support_smul h2)
        simpa using h
  · intro i
    have h1 : extDeriv (dGenM k) (dGenM k i) =
        extAlgMap (thetaGen10M k) (extDeriv (dGenThetaM k)
          (extDeriv (dGenThetaM k) (extAlgMap (phiToThetaGen10M k) (gen10 i)))) := by
      rw [extDeriv_extAlgMap_phiToThetaM, extDeriv_extAlgMap_phiToThetaM, extAlgMap_theta_phi_M,
          extDeriv_gen10]
    rw [h1, extDeriv_sq_zero hdT_Int, extAlgMap_zero]

/-- Diagonal twisted mode differential on `(θ, θ̄)`: `d_θ^{mode} = (m_k φ^0 - m_k φ̄^0) ∧ - + d_θ`. -/
private noncomputable def mOddThetaDiff (k : ℕ) : BidegForm (2 * k + 3) → BidegForm (2 * k + 3) :=
  twistedExtDeriv (dGenThetaM k) (Fin.ofNat (2 * k + 3) 0)
    ((oddModeShift k : ℚ) : ℂ) (-((oddModeShift k : ℚ) : ℂ))

private lemma mOddModeDiff_extAlgMap_theta (k : ℕ) (α : BidegForm (2 * k + 3)) :
    mOddModeDiff k (extAlgMap (thetaGen10M k) α) =
      extAlgMap (thetaGen10M k) (mOddThetaDiff k α) := by
  unfold mOddModeDiff mOddThetaDiff twistedExtDeriv
  have ht0 : thetaGen10M k (Fin.ofNat (2 * k + 3) 0) = gen10 (Fin.ofNat (2 * k + 3) 0) := by
    unfold thetaGen10M; simp
  rw [extAlgMap_add, extAlgMap_wedge (isTotDeg_one_thetaGen10M k),
      extAlgMap_add, extAlgMap_smul, extAlgMap_smul, extAlgMap_gen10, extAlgMap_gen01,
      ht0, conjForm_gen10, extDeriv_extAlgMap_thetaM]

private lemma mOddThetaDiff_extAlgMap_phi (k : ℕ) (α : BidegForm (2 * k + 3)) :
    mOddThetaDiff k (extAlgMap (phiToThetaGen10M k) α) =
      extAlgMap (phiToThetaGen10M k) (mOddModeDiff k α) := by
  have h := congrArg (extAlgMap (phiToThetaGen10M k))
    (mOddModeDiff_extAlgMap_theta k (extAlgMap (phiToThetaGen10M k) α))
  rw [extAlgMap_theta_phi_M, extAlgMap_phi_theta_M] at h
  exact h.symm

/-- `φ^0`-weight and `φ̄^0`-weight of a monomial `mon I K` under `mOddThetaDiff k`. -/
private noncomputable def mThetaWeight1 (k : ℕ) (I K : Finset (Fin (2 * k + 3))) : ℂ :=
  ((oddModeShift k : ℚ) : ℂ) +
  (I.sum fun a => if a.val = 0 then 0 else -((oddAlpha k (a.val - 1) : ℚ) : ℂ)) +
  (K.sum fun b => if b.val = 0 then 0 else -((oddBeta k (b.val - 1) : ℚ) : ℂ))

private noncomputable def mThetaWeight2 (k : ℕ) (I K : Finset (Fin (2 * k + 3))) : ℂ :=
  (-((oddModeShift k : ℚ) : ℂ)) +
  (I.sum fun a => if a.val = 0 then 0 else -((oddBeta k (a.val - 1) : ℚ) : ℂ)) +
  (K.sum fun b => if b.val = 0 then 0 else -((oddAlpha k (b.val - 1) : ℚ) : ℂ))

private lemma mOddThetaDiff_mon (k : ℕ) (I K : Finset (Fin (2 * k + 3))) :
    mOddThetaDiff k (mon I K) =
      mThetaWeight1 k I K • wedge (gen10 (Fin.ofNat (2 * k + 3) 0)) (mon I K) +
      mThetaWeight2 k I K • wedge (gen01 (Fin.ofNat (2 * k + 3) 0)) (mon I K) := by
  have hconjQ : ∀ q : ℚ, starRingEnd ℂ (q : ℂ) = (q : ℂ) := fun q => by
    rw [← Complex.ofReal_ratCast, Complex.conj_ofReal]
  have h10 : ∀ a ∈ I,
      (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) • wedge (dGenThetaM k a) (mon (I.erase a) K) =
        (if a.val = 0 then 0 else -((oddAlpha k (a.val - 1) : ℚ) : ℂ)) •
          wedge (gen10 (Fin.ofNat (2 * k + 3) 0)) (mon I K) +
        (if a.val = 0 then 0 else -((oddBeta k (a.val - 1) : ℚ) : ℂ)) •
          wedge (gen01 (Fin.ofNat (2 * k + 3) 0)) (mon I K) := by
    intro a ha
    have hreins : (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) • wedge (gen10 a) (mon (I.erase a) K) = mon I K := by
      rw [wedge_gen10_mon_of_notMem (Finset.notMem_erase a I), posIn_erase_self,
          Finset.insert_erase ha, smul_smul]
      have hsq : (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) = 1 := by
        norm_cast; exact neg_one_pow_mul_self_int _
      rw [hsq, one_smul]
    have hstep10 : ∀ (c : ℂ) (g : BidegForm (2 * k + 3)),
        (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) • wedge (c • wedge g (gen10 a)) (mon (I.erase a) K) =
        c • wedge g (mon I K) := fun c g => by
      rw [wedge_smul_left, wedge_assoc, smul_comm, ← wedge_smul_right, hreins]
    unfold dGenThetaM; split_ifs with h0
    · simp [wedge_zero_left]
    · rw [wedge_add_left, wedge_smul_left, wedge_smul_left, wedge_add_left, smul_add,
          hstep10, hstep10]
  have h01 : ∀ b ∈ K,
      (((-1 : ℤ) ^ (I.card + posIn b K) : ℤ) : ℂ) •
        wedge (conjForm (dGenThetaM k b)) (mon I (K.erase b)) =
        (if b.val = 0 then 0 else -((oddBeta k (b.val - 1) : ℚ) : ℂ)) •
          wedge (gen10 (Fin.ofNat (2 * k + 3) 0)) (mon I K) +
        (if b.val = 0 then 0 else -((oddAlpha k (b.val - 1) : ℚ) : ℂ)) •
          wedge (gen01 (Fin.ofNat (2 * k + 3) 0)) (mon I K) := by
    intro b hb
    have hreins : (((-1 : ℤ) ^ (I.card + posIn b K) : ℤ) : ℂ) •
        wedge (gen01 b) (mon I (K.erase b)) = mon I K := by
      rw [wedge_gen01_mon_of_notMem (Finset.notMem_erase b K), posIn_erase_self,
          Finset.insert_erase hb, smul_smul]
      have hsq : (((-1 : ℤ) ^ (I.card + posIn b K) : ℤ) : ℂ) *
          (((-1 : ℤ) ^ (I.card + posIn b K) : ℤ) : ℂ) = 1 := by
        norm_cast; exact neg_one_pow_mul_self_int _
      rw [hsq, one_smul]
    have hstep01 : ∀ (c : ℂ) (g : BidegForm (2 * k + 3)),
        (((-1 : ℤ) ^ (I.card + posIn b K) : ℤ) : ℂ) • wedge (c • wedge g (gen01 b)) (mon I (K.erase b)) =
        c • wedge g (mon I K) := fun c g => by
      rw [wedge_smul_left, wedge_assoc, smul_comm, ← wedge_smul_right, hreins]
    unfold dGenThetaM; split_ifs with h0
    · simp [conjForm_zero, wedge_zero_left]
    · rw [conjForm_wedge, conjForm_add, conjForm_smul, conjForm_smul,
          conjForm_gen10, conjForm_gen01, conjForm_gen10, map_neg, map_neg, hconjQ, hconjQ,
          wedge_add_left, wedge_smul_left, wedge_smul_left, wedge_add_left, smul_add,
          hstep01, hstep01]
      exact add_comm _ _
  unfold mOddThetaDiff twistedExtDeriv
  rw [wedge_add_left, wedge_smul_left, wedge_smul_left, extDeriv_mon, extDerivBasis,
      Finset.sum_congr rfl h10, Finset.sum_congr rfl h01,
      Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_smul, ← Finset.sum_smul, ← Finset.sum_smul, ← Finset.sum_smul]
  unfold mThetaWeight1 mThetaWeight2
  rw [add_smul, add_smul, add_smul, add_smul]; abel

/-- Lift a fiber basis pair `(I, K) : BidegBasis (2k + 2)` into `BidegBasis (2k + 3)` via `Fin.succEmb`. -/
private def liftFibBasis (k : ℕ) (p : BidegBasis (2 * k + 2)) : BidegBasis (2 * k + 3) :=
  (p.1.map (Fin.succEmb (2 * k + 2)), p.2.map (Fin.succEmb (2 * k + 2)))

/-- On `liftFibBasis k (oddFiberBasis k ε)`: `mThetaWeight1 = oddDenomZ k ε` and `mThetaWeight2 = 0`! -/
private lemma mThetaWeight_oddFiberBasis (k : ℕ) (ε : Fin (2 * k + 1) → Bool) :
    mThetaWeight1 k (liftFibBasis k (oddFiberBasis k ε)).1 (liftFibBasis k (oddFiberBasis k ε)).2 =
      (oddDenomZ k ε : ℂ) ∧
    mThetaWeight2 k (liftFibBasis k (oddFiberBasis k ε)).1 (liftFibBasis k (oddFiberBasis k ε)).2 = 0 := by
  unfold liftFibBasis oddFiberBasis mThetaWeight1 mThetaWeight2
  simp only [Finset.sum_map, succEmb_apply, Fin.castSuccEmb_apply, Fin.val_succ,
    Fin.val_castSucc, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have hpart : ∀ (f : Fin (2 * k + 1) → ℂ),
      ((Finset.univ.filter fun i : Fin (2 * k + 1) => ε i = false).sum f) +
      ((Finset.univ.filter fun i : Fin (2 * k + 1) => ε i = true).sum f) =
      Finset.univ.sum f := by
    intro f
    rw [← Finset.sum_union (by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2)]
    congr 1; ext i; simp
  constructor
  · have hsum_a : ((Finset.univ.filter fun i : Fin (2 * k + 1) => ε i = false).sum fun i =>
        -((oddAlpha k i.val : ℚ) : ℂ)) +
        ((Finset.univ.filter fun i : Fin (2 * k + 1) => ε i = true).sum fun i =>
          -((oddBeta k (i.val + 1) : ℚ) : ℂ)) =
        -(Finset.univ.sum fun i : Fin (2 * k + 1) => ((oddAlpha k i.val : ℚ) : ℂ)) +
        (Finset.univ.sum fun i : Fin (2 * k + 1) =>
          if ε i then (((oddWeightR k i.val - oddWeightR k (i.val + 1) : ℤ) : ℂ)) else 0) := by
      have hdiff : ((Finset.univ.filter fun i : Fin (2 * k + 1) => ε i = true).sum fun i =>
          -((oddBeta k (i.val + 1) : ℚ) : ℂ)) =
          ((Finset.univ.filter fun i : Fin (2 * k + 1) => ε i = true).sum fun i =>
            -((oddAlpha k i.val : ℚ) : ℂ)) +
          ((Finset.univ.filter fun i : Fin (2 * k + 1) => ε i = true).sum fun i =>
            (((oddWeightR k i.val - oddWeightR k (i.val + 1) : ℤ) : ℂ))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        have h := congrArg (Rat.cast (K := ℂ)) (oddAlpha_sub_oddBeta_succ k i.val)
        push_cast at h ⊢; linear_combination h
      rw [hdiff, ← add_assoc, hpart, Finset.sum_neg_distrib, Finset.sum_filter]
    rw [add_assoc, hsum_a]
    have hshift := congrArg (Rat.cast (K := ℂ)) (oddModeShift_sub_sum_alpha k)
    have hfr : (Finset.univ.sum fun i : Fin (2 * k + 1) => ((oddAlpha k i.val : ℚ) : ℂ)) =
        ((Finset.range (2 * k + 1)).sum fun j => ((oddAlpha k j : ℚ) : ℂ)) :=
      Fin.sum_univ_eq_sum_range (fun j => ((oddAlpha k j : ℚ) : ℂ)) (2 * k + 1)
    rw [hfr]; push_cast at hshift ⊢
    unfold oddDenomZ; push_cast
    linear_combination hshift
  · have hbeq : ∀ i : Fin (2 * k + 1), oddAlpha k (i.val + 1) = oddBeta k i.val := fun _ => rfl
    simp_rw [hbeq]
    rw [add_assoc, hpart (fun i : Fin (2 * k + 1) => -((oddBeta k i.val : ℚ) : ℂ)),
        Finset.sum_neg_distrib]
    unfold oddModeShift
    have hfr : (Finset.univ.sum fun i : Fin (2 * k + 1) => ((oddBeta k i.val : ℚ) : ℂ)) =
        ((Finset.range (2 * k + 1)).sum fun j => ((oddAlpha k (j + 1) : ℚ) : ℂ)) :=
      Fin.sum_univ_eq_sum_range (fun j => ((oddAlpha k (j + 1) : ℚ) : ℂ)) (2 * k + 1)
    rw [hfr]; push_cast; ring

/-- Ordered fiber monomial `M_ε` in `(θ, θ̄)` (`2k+3` variables, indices `1..2k+2`). -/
private noncomputable def oddMTheta (k : ℕ) (ε : Fin (2 * k + 1) → Bool) : BidegForm (2 * k + 3) :=
  wedgeList ((List.finRange (2 * k + 1)).map fun i =>
    if ε i then gen01 i.succ.succ else gen10 i.castSucc.succ)

private lemma mOddThetaDiff_oddMTheta (k : ℕ) (ε : Fin (2 * k + 1) → Bool) :
    mOddThetaDiff k (oddMTheta k ε) =
      (oddDenomZ k ε : ℂ) • wedge (gen10 (Fin.ofNat (2 * k + 3) 0)) (oddMTheta k ε) := by
  -- `oddMTheta k ε = sgn • mon (liftFibBasis k (oddFiberBasis k ε))` for a scalar `sgn`!
  have hprop : ∃ sgn : ℂ, oddMTheta k ε =
      sgn • mon (liftFibBasis k (oddFiberBasis k ε)).1 (liftFibBasis k (oddFiberBasis k ε)).2 := by
    have hwl : ∀ (l : List (Fin (2 * k + 1))), l.Nodup →
        ∃ sgn : ℂ, wedgeList (l.map fun i => if ε i then gen01 i.succ.succ else gen10 i.castSucc.succ) =
          sgn • mon
            ((l.toFinset.filter fun i => ε i = false).map (Fin.castSuccEmb.trans (Fin.succEmb (2 * k + 2))))
            ((l.toFinset.filter fun i => ε i = true).map ((Fin.succEmb (2 * k + 1)).trans (Fin.succEmb (2 * k + 2)))) := by
      intro l; induction l with
      | nil => intro _; exact ⟨1, by simp [wedgeList, oneForm]⟩
      | cons a ls ih =>
        intro hnd
        obtain ⟨ha, hls⟩ := List.nodup_cons.mp hnd
        obtain ⟨sgn, hsgn⟩ := ih hls
        rw [List.map_cons, wedgeList_cons, hsgn, wedge_smul_right]
        have ha_not : a ∉ ls.toFinset := by simpa using ha
        by_cases hεa : ε a = true
        · rw [ite_eq_left hεa]
          have hnm : a.succ.succ ∉ ((ls.toFinset.filter fun i => ε i = true).map
              ((Fin.succEmb (2 * k + 1)).trans (Fin.succEmb (2 * k + 2)))) := by
            simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.trans_apply,
              succEmb_apply]
            rintro ⟨b, ⟨hb, _⟩, hEq⟩
            exact ha_not (Fin.succ_injective _ (Fin.succ_injective _ hEq) ▸ hb)
          rw [wedge_gen01_mon_of_notMem hnm, smul_smul]
          have h1 : ((a :: ls).toFinset.filter fun i => ε i = false) =
              ls.toFinset.filter fun i => ε i = false := by
            ext i; simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hi, hf⟩; · rw [hεa] at hf; cases hf
              · exact ⟨hi, hf⟩
            · rintro ⟨hi, hf⟩; exact ⟨Or.inr hi, hf⟩
          have h2 : ((a :: ls).toFinset.filter fun i => ε i = true) =
              insert a (ls.toFinset.filter fun i => ε i = true) := by
            ext i; simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hi, ht⟩; · exact Or.inl rfl
              · exact Or.inr ⟨hi, ht⟩
            · rintro (rfl | ⟨hi, ht⟩); · exact ⟨Or.inl rfl, hεa⟩
              · exact ⟨Or.inr hi, ht⟩
          rw [h1, h2, Finset.map_insert]
          exact ⟨_, rfl⟩
        · have hεaf : ε a = false := Bool.eq_false_iff.mpr hεa
          rw [ite_eq_right hεa]
          have hnm : a.castSucc.succ ∉ ((ls.toFinset.filter fun i => ε i = false).map
              (Fin.castSuccEmb.trans (Fin.succEmb (2 * k + 2)))) := by
            simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.trans_apply,
              succEmb_apply, Fin.castSuccEmb_apply]
            rintro ⟨b, ⟨hb, _⟩, hEq⟩
            exact ha_not (Fin.castSucc_injective _ (Fin.succ_injective _ hEq) ▸ hb)
          rw [wedge_gen10_mon_of_notMem hnm, smul_smul]
          have h1 : ((a :: ls).toFinset.filter fun i => ε i = false) =
              insert a (ls.toFinset.filter fun i => ε i = false) := by
            ext i; simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hi, hf⟩; · exact Or.inl rfl
              · exact Or.inr ⟨hi, hf⟩
            · rintro (rfl | ⟨hi, hf⟩); · exact ⟨Or.inl rfl, hεaf⟩
              · exact ⟨Or.inr hi, hf⟩
          have h2 : ((a :: ls).toFinset.filter fun i => ε i = true) =
              ls.toFinset.filter fun i => ε i = true := by
            ext i; simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hi, ht⟩; · exact absurd ht hεa
              · exact ⟨hi, ht⟩
            · rintro ⟨hi, ht⟩; exact ⟨Or.inr hi, ht⟩
          rw [h1, h2, Finset.map_insert]
          exact ⟨_, rfl⟩
    obtain ⟨sgn, hsgn⟩ := hwl (List.finRange (2 * k + 1)) (List.nodup_finRange (2 * k + 1))
    have hto : (List.finRange (2 * k + 1)).toFinset = Finset.univ := by ext x; simp
    rw [hto] at hsgn
    refine ⟨sgn, ?_⟩
    simpa [oddMTheta, liftFibBasis, oddFiberBasis, Finset.map_map] using hsgn
  obtain ⟨sgn, hsgn⟩ := hprop
  rw [hsgn, mOddThetaDiff, twistedExtDeriv_smul, ← mOddThetaDiff, mOddThetaDiff_mon,
      (mThetaWeight_oddFiberBasis k ε).1, (mThetaWeight_oddFiberBasis k ε).2,
      zero_smul, add_zero, wedge_smul_right, smul_comm]

/-- Downward wedge elimination: `(extAlgMap (thetaGen10M k) (oddMTheta k ε))^{0, 2k+1} = -(-1)^|ε| • φ̄^{2..2k+2}`! -/
private lemma bidegProj_oddMTheta_phi (k : ℕ) (ε : Fin (2 * k + 1) → Bool) :
    bidegProj 0 (2 * k + 1) (extAlgMap (thetaGen10M k) (oddMTheta k ε)) =
      ((-((-1 : ℤ) ^ (Finset.univ.filter fun i => ε i = true).card) : ℤ) : ℂ) •
        mon ∅ ((Finset.univ.erase (Fin.ofNat (2 * k + 3) 0)).erase (Fin.ofNat (2 * k + 3) 1)) := by
  -- Prove by descending induction on `m` (`0 ≤ m ≤ 2*k+1`) for suffix `[2k+1 - m, ..., 2k]`!
  have hsuff : ∀ (m : ℕ) (hm : m ≤ 2 * k + 1),
      let l : List (Fin (2 * k + 1)) := (List.finRange (2 * k + 1)).drop (2 * k + 1 - m)
      bidegProj 0 m (extAlgMap (thetaGen10M k)
        (wedgeList (l.map fun i => if ε i then gen01 i.succ.succ else gen10 i.castSucc.succ))) =
      (((-1 : ℤ) ^ (l.filter fun i => ε i = false).length : ℤ) : ℂ) •
        mon ∅ (Finset.univ.filter fun r : Fin (2 * k + 3) => 2 * k + 3 - m ≤ r.val) := by
    intro m; induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero, List.drop_eq_nil_of_le (by simp : (List.finRange (2 * k + 1)).length ≤ 2 * k + 1),
        List.map_nil, wedgeList_nil, extAlgMap_one, List.filter_nil, List.length_nil, pow_zero,
        Int.cast_one, one_smul]
      have hemp : (Finset.univ.filter fun r : Fin (2 * k + 3) => 2 * k + 3 ≤ r.val) = ∅ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, oneForm, bidegProj_mon]; simp
    | succ m ih =>
      intro hm
      set idx : ℕ := 2 * k + 1 - (m + 1)
      have hidx_lt : idx < 2 * k + 1 := by omega
      let j : Fin (2 * k + 1) := ⟨idx, hidx_lt⟩
      have hdrop : (List.finRange (2 * k + 1)).drop idx =
          j :: (List.finRange (2 * k + 1)).drop (2 * k + 1 - m) := by
        have hlen : idx < (List.finRange (2 * k + 1)).length := by rw [List.length_finRange]; omega
        rw [List.drop_eq_getElem_cons hlen]
        congr 1
        · simp [j, List.getElem_finRange]
        · congr 1; omega
      dsimp only
      rw [hdrop, List.map_cons, wedgeList_cons,
          extAlgMap_wedge (isTotDeg_one_thetaGen10M k)]
      have h1 : IsTotDeg 1 (extAlgMap (thetaGen10M k) (if ε j then gen01 j.succ.succ else gen10 j.castSucc.succ)) := by
        apply isTotDeg_extAlgMap (isTotDeg_one_thetaGen10M k)
        split_ifs
        · exact isTotDeg_gen01 _
        · exact isTotDeg_gen10 _
      have h2 : IsTotDeg m (extAlgMap (thetaGen10M k) (wedgeList
          (((List.finRange (2 * k + 1)).drop (2 * k + 1 - m)).map fun i =>
            if ε i then gen01 i.succ.succ else gen10 i.castSucc.succ))) := by
        apply isTotDeg_extAlgMap (isTotDeg_one_thetaGen10M k)
        have h := isTotDeg_wedgeList
          (((List.finRange (2 * k + 1)).drop (2 * k + 1 - m)).map fun i =>
            if ε i then gen01 i.succ.succ else gen10 i.castSucc.succ) (by
          intro y hy; rcases List.mem_map.mp hy with ⟨i, _, rfl⟩
          split_ifs
          · exact isTotDeg_gen01 _
          · exact isTotDeg_gen10 _)
        simpa [List.length_map, List.length_drop, List.length_finRange, show 2 * k + 1 - (2 * k + 1 - m) = m by omega] using h
      rw [Nat.add_comm m 1, bidegProj_zero_wedge h1 h2, ih (by omega)]
      -- Now evaluate `bidegProj 0 1` of the head (`± bidegProj 0 1 (oddThetaBar k (idx + 2))`)!
      -- Since `bidegProj 0 1 (oddThetaBar k (idx + 2)) = gen01 (idx + 2) + rest` where `rest` is supported on `r ≥ idx + 4`,
      -- every `r ≥ idx + 4` ALREADY lies in `K_tail = {r : r ≥ 2k+3 - m = idx + 3}`, so `rest` wedges to `0`!
      set K_tail : Finset (Fin (2 * k + 3)) :=
        Finset.univ.filter fun r : Fin (2 * k + 3) => 2 * k + 3 - m ≤ r.val
      have hhead : bidegProj 0 1 (extAlgMap (thetaGen10M k)
          (if ε j then gen01 j.succ.succ else gen10 j.castSucc.succ)) =
          (if ε j then (1 : ℂ) else -1) • bidegProj 0 1 (oddThetaBar k (idx + 2)) := by
        split_ifs with hεj
        · rw [extAlgMap_gen01]
          have ht : thetaGen10M k j.succ.succ = oddTheta k (idx + 2) := by
            unfold thetaGen10M; simp [j]
          rw [ht, ← oddThetaBar_eq_conjForm, one_smul]
        · rw [extAlgMap_gen10]
          have ht : thetaGen10M k j.castSucc.succ = oddTheta k (idx + 1) := by
            unfold thetaGen10M; simp [j]
          rw [ht, bidegProj01_oddTheta_step k (idx + 1) (by omega)]; simp
      rw [hhead, wedge_smul_left, wedge_smul_right, smul_smul]
      set r_head : Fin (2 * k + 3) := Fin.ofNat (2 * k + 3) (idx + 2)
      have hr_head_val : r_head.val = idx + 2 := by
        simp only [r_head, Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hrest_kill : wedge (bidegProj 0 1 (oddThetaBar k (idx + 2)) - gen01 r_head)
          (mon ∅ K_tail) = 0 := by
        rw [form_eq_sum_mon (bidegProj 0 1 (oddThetaBar k (idx + 2)) - gen01 r_head), wedge_sum_left]
        apply Finset.sum_eq_zero; intro b hb
        obtain ⟨hb1, r, hb2, hr⟩ := (bidegProj01_oddThetaBar_support k (idx + 2) (by omega)).2 b hb
        rw [wedge_smul_left, show mon b.1 b.2 = gen01 r by rw [hb1, hb2]; rfl,
            wedge_gen01_mon_of_mem (by simp only [K_tail, Finset.mem_filter, Finset.mem_univ, true_and]; omega),
            smul_zero]
      have hsplit_bar : bidegProj 0 1 (oddThetaBar k (idx + 2)) =
          gen01 r_head + (bidegProj 0 1 (oddThetaBar k (idx + 2)) - gen01 r_head) := by abel
      rw [hsplit_bar, wedge_add_left, hrest_kill, add_zero]
      have hnm : r_head ∉ K_tail := by
        simp only [K_tail, Finset.mem_filter, Finset.mem_univ, true_and, hr_head_val]; omega
      have hpos0 : posIn r_head K_tail = 0 := by
        unfold posIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx; simp only [K_tail, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        change ¬ x.val < r_head.val; omega
      rw [wedge_gen01_mon_of_notMem hnm, hpos0, smul_smul]
      simp only [Finset.card_empty, zero_add, pow_zero, Int.cast_one, mul_one]
      have hKeq : insert r_head K_tail =
          Finset.univ.filter fun r : Fin (2 * k + 3) => 2 * k + 3 - (1 + m) ≤ r.val := by
        ext r; simp only [K_tail, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.ext_iff, hr_head_val]; omega
      rw [hKeq]; congr 1
      by_cases hεj : ε j = true
      · simp [hεj, List.filter_cons_of_neg]
      · simp only [hεj, Bool.false_eq_true, ↓reduceIte, decide_true, List.filter_cons_of_pos, List.length_cons]
        norm_cast; rw [pow_succ]; ring
  have hres := hsuff (2 * k + 1) le_rfl
  dsimp only at hres
  rw [Nat.sub_self, List.drop_zero] at hres
  have hK : (Finset.univ.filter fun r : Fin (2 * k + 3) => 2 * k + 3 - (2 * k + 1) ≤ r.val) =
      (Finset.univ.erase (Fin.ofNat (2 * k + 3) 0)).erase (Fin.ofNat (2 * k + 3) 1) := by
    ext r
    have h0v : (Fin.ofNat (2 * k + 3) 0).val = 0 := by simp
    have h1v : (Fin.ofNat (2 * k + 3) 1).val = 1 := by
      simp only [Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · intro hr; refine ⟨fun h => ?_, fun h => ?_⟩
      · have := congrArg Fin.val h; omega
      · have := congrArg Fin.val h; omega
    · rintro ⟨h1, h0⟩
      have hne0 : r.val ≠ 0 := fun h => h0 (Fin.ext (by omega))
      have hne1 : r.val ≠ 1 := fun h => h1 (Fin.ext (by omega))
      omega
  have hlen : ((List.finRange (2 * k + 1)).filter fun i => ε i = false).length =
      (2 * k + 1) - (Finset.univ.filter fun i => ε i = true).card := by
    have hnd := (List.nodup_finRange (2 * k + 1)).filter (fun i => ε i = false)
    rw [← List.toFinset_card_of_nodup hnd]
    have h1 : ((List.finRange (2 * k + 1)).filter fun i => ε i = false).toFinset =
        Finset.univ \ (Finset.univ.filter fun i => ε i = true) := by
      ext i; simp
    rw [h1, Finset.card_sdiff]; simp
  have hsign : ((-1 : ℤ) ^ ((2 * k + 1) - (Finset.univ.filter fun i => ε i = true).card)) =
      -((-1 : ℤ) ^ (Finset.univ.filter fun i => ε i = true).card) := by
    have hle : (Finset.univ.filter fun i => ε i = true).card ≤ 2 * k + 1 := by
      simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin (2 * k + 1) => ε i = true)
    have hadd : ((2 * k + 1) - (Finset.univ.filter fun i => ε i = true).card) +
        (Finset.univ.filter fun i => ε i = true).card = 2 * k + 1 := Nat.sub_add_cancel hle
    have hmul : (-1 : ℤ) ^ ((2 * k + 1) - (Finset.univ.filter fun i => ε i = true).card) *
        (-1 : ℤ) ^ (Finset.univ.filter fun i => ε i = true).card = -1 := by
      rw [← pow_add, hadd]; exact Odd.neg_one_pow ⟨k, rfl⟩
    have hsq := neg_one_pow_mul_self_int (Finset.univ.filter fun i => ε i = true).card
    linear_combination (-1 : ℤ) ^ (Finset.univ.filter fun i => ε i = true).card * hmul -
      (-1 : ℤ) ^ ((2 * k + 1) - (Finset.univ.filter fun i => ε i = true).card) * hsq
  rw [hK, hlen, hsign] at hres
  exact hres

/-- Sum of `oddMTheta k ε` over all `ε` equals `extAlgMap (phiToThetaGen10M k) (⋀_{i=1}^{2k+1} φ^i)`. -/
private lemma sum_oddMTheta_eq (k : ℕ) :
    Finset.univ.sum (fun ε : Fin (2 * k + 1) → Bool => oddMTheta k ε) =
      wedgeList ((List.finRange (2 * k + 1)).map fun i => gen10 i.castSucc.succ + gen01 i.succ.succ) := by
  have hlist : ∀ (l : List (Fin (2 * k + 1))), l.Nodup →
      wedgeList (l.map fun i => gen10 i.castSucc.succ + gen01 i.succ.succ) =
      (l.toFinset.powerset).sum fun S =>
        wedgeList (l.map fun i => if i ∈ S then gen01 i.succ.succ else gen10 i.castSucc.succ) := by
    intro l; induction l with
    | nil => intro _; simp [wedgeList]
    | cons a ls ih =>
      intro hnd
      obtain ⟨ha, hls⟩ := List.nodup_cons.mp hnd
      have ha_not : a ∉ ls.toFinset := by simpa using ha
      rw [List.map_cons, wedgeList_cons, ih hls, wedge_add_left, wedge_sum_right, wedge_sum_right]
      have hpow : (a :: ls).toFinset.powerset =
          ls.toFinset.powerset ∪ ls.toFinset.powerset.image (insert a) := by
        rw [List.toFinset_cons, Finset.powerset_insert]
      have hdisj : Disjoint ls.toFinset.powerset (ls.toFinset.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]; intro S hS1 hS2
        rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
        exact ha_not (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))
      rw [hpow, Finset.sum_union hdisj, Finset.sum_image (by
        intro T₁ hT₁ T₂ hT₂ hEq
        have ha1 : a ∉ T₁ := fun h => ha_not (Finset.mem_powerset.mp hT₁ h)
        have ha2 : a ∉ T₂ := fun h => ha_not (Finset.mem_powerset.mp hT₂ h)
        have := congrArg (fun X => X.erase a) hEq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this)]
      congr 1
      · apply Finset.sum_congr rfl; intro S hS
        rw [List.map_cons, wedgeList_cons, ite_eq_right (fun h => ha_not (Finset.mem_powerset.mp hS h))]
      · apply Finset.sum_congr rfl; intro S _
        rw [List.map_cons, wedgeList_cons, ite_eq_left (Finset.mem_insert_self a S)]
        congr 2; apply List.map_congr_left; intro x hx
        simp [Finset.mem_insert, show x ≠ a from fun h => ha (h ▸ hx)]
  have h1 := hlist (List.finRange (2 * k + 1)) (List.nodup_finRange (2 * k + 1))
  have hto : (List.finRange (2 * k + 1)).toFinset = Finset.univ := by ext x; simp
  rw [hto, Finset.powerset_univ] at h1
  rw [h1]
  refine Finset.sum_bij (fun ε _ => Finset.univ.filter fun i => ε i = true) (fun _ _ => Finset.mem_univ _)
    (fun ε₁ _ ε₂ _ h => by
      funext i; have := Finset.ext_iff.mp h i; simp at this
      cases h1 : ε₁ i <;> cases h2 : ε₂ i <;> simp_all)
    (fun S _ => ⟨fun i => decide (i ∈ S), Finset.mem_univ _, by ext i; simp⟩)
    (fun ε _ => by unfold oddMTheta; congr 1; apply List.map_congr_left; intro i _; simp)

private lemma mOddModeDiff_add (k : ℕ) (α β : BidegForm (2 * k + 3)) :
    mOddModeDiff k (α + β) = mOddModeDiff k α + mOddModeDiff k β :=
  twistedExtDeriv_add _ _ _ _ α β

private lemma mOddModeDiff_sub (k : ℕ) (α β : BidegForm (2 * k + 3)) :
    mOddModeDiff k (α - β) = mOddModeDiff k α - mOddModeDiff k β :=
  twistedExtDeriv_sub _ _ _ _ α β

private lemma mOddModeDiff_smul (k : ℕ) (c : ℂ) (α : BidegForm (2 * k + 3)) :
    mOddModeDiff k (c • α) = c • mOddModeDiff k α :=
  twistedExtDeriv_smul _ _ _ _ c α

private lemma mOddModeDiff_zero (k : ℕ) : mOddModeDiff k 0 = 0 :=
  twistedExtDeriv_zero _ _ _ _

private lemma mOddThetaDiff_add (k : ℕ) (α β : BidegForm (2 * k + 3)) :
    mOddThetaDiff k (α + β) = mOddThetaDiff k α + mOddThetaDiff k β :=
  twistedExtDeriv_add _ _ _ _ α β

private lemma mOddThetaDiff_sub (k : ℕ) (α β : BidegForm (2 * k + 3)) :
    mOddThetaDiff k (α - β) = mOddThetaDiff k α - mOddThetaDiff k β :=
  twistedExtDeriv_sub _ _ _ _ α β

private lemma mOddThetaDiff_smul (k : ℕ) (c : ℂ) (α : BidegForm (2 * k + 3)) :
    mOddThetaDiff k (c • α) = c • mOddThetaDiff k α :=
  twistedExtDeriv_smul _ _ _ _ c α

private lemma mOddThetaDiff_zero (k : ℕ) : mOddThetaDiff k 0 = 0 :=
  twistedExtDeriv_zero _ _ _ _

private lemma mOddThetaDiff_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → BidegForm (2 * k + 3)) :
    mOddThetaDiff k (s.sum f) = s.sum fun i => mOddThetaDiff k (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [mOddThetaDiff_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mOddThetaDiff_add, ih]

/-- Extract the fiber form `N_0 : BidegForm (2k + 2)` (`0 ∉ I, 0 ∉ K`) or `N_2` (`0 ∉ I, 0 ∈ K`) from a form on `2k + 3` variables. -/
private noncomputable def extractFib0 (k : ℕ) (ζ : BidegForm (2 * k + 3)) : BidegForm (2 * k + 2) :=
  ζ.sum fun p c =>
    if Fin.ofNat (2 * k + 3) 0 ∉ p.1 ∧ Fin.ofNat (2 * k + 3) 0 ∉ p.2 then
      c • mon (Finset.univ.filter fun i : Fin (2 * k + 2) => i.succ ∈ p.1)
              (Finset.univ.filter fun j : Fin (2 * k + 2) => j.succ ∈ p.2)
    else 0

private noncomputable def extractFibBar0 (k : ℕ) (ζ : BidegForm (2 * k + 3)) : BidegForm (2 * k + 2) :=
  ζ.sum fun p c =>
    if Fin.ofNat (2 * k + 3) 0 ∉ p.1 ∧ Fin.ofNat (2 * k + 3) 0 ∈ p.2 then
      (c * (((-1 : ℤ) ^ p.1.card : ℤ) : ℂ)) •
        mon (Finset.univ.filter fun i : Fin (2 * k + 2) => i.succ ∈ p.1)
            (Finset.univ.filter fun j : Fin (2 * k + 2) => j.succ ∈ p.2)
    else 0

/-- **Theorem 3 (Both extremal page-`2k+2` arrows on `M_{2k+3}` for every `k : ℕ`):** -/
theorem thm_3_odd_extremal_all_k_proof (k : ℕ) :
    ((Finset.range (2 * k + 2)).sum fun j => oddWeightR k j) = 0 ∧
    oddBeta k (2 * k + 1) ≠ 0 ∧
    IsIntegrableDGA (dGenM k) ∧
    FrolicherDiffNonzeroForm (mOddModeDiff k) (2 * k + 2) 0 (2 * k + 1) ∧
    FrolicherDiffNonzeroForm (mOddModeDiff k) (2 * k + 2) 0 (2 * k + 2) := by
  have hInt := dGenM_isIntegrable k
  have hβ_nz := oddBeta_ne_zero k (2 * k + 1)
  refine ⟨oddWeightR_sum_zero k, hβ_nz, hInt, ?_⟩
  set f0 : Fin (2 * k + 3) := Fin.ofNat (2 * k + 3) 0
  set f1 : Fin (2 * k + 3) := Fin.ofNat (2 * k + 3) 1
  set K_target : Finset (Fin (2 * k + 3)) := (Finset.univ.erase f0).erase f1
  have K_target_card : K_target.card = 2 * k + 1 := by
    have h10 : f1 ≠ f0 := by
      intro h; have := congrArg Fin.val h
      simp only [f0, f1, Fin.val_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt (show 1 < 2 * k + 3 by omega)] at this
      omega
    have h1m : f1 ∈ Finset.univ.erase f0 := Finset.mem_erase.mpr ⟨h10, Finset.mem_univ f1⟩
    rw [show K_target = (Finset.univ.erase f0).erase f1 from rfl,
        Finset.card_erase_of_mem h1m, Finset.card_erase_of_mem (Finset.mem_univ f0),
        Finset.card_univ, Fintype.card_fin]
    omega
  have hC_pos := oddC_gt_one k
  set C : ℂ := Finset.univ.sum fun ε : Fin (2 * k + 1) → Bool =>
    ((-((-1 : ℤ) ^ (Finset.univ.filter fun i => ε i = true).card) : ℤ) : ℂ) /
      (oddDenomZ k ε : ℂ)
  have hC_nz : C ≠ 0 := by
    let Cre : ℝ := Finset.univ.sum fun ε : Fin (2 * k + 1) → Bool =>
      ((-((-1 : ℤ) ^ (Finset.univ.filter fun i => ε i = true).card) : ℤ) : ℝ) /
        (oddDenomZ k ε : ℝ)
    have hCre : C = (Cre : ℂ) := by
      unfold C Cre; push_cast; rfl
    rw [hCre]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith : (0 : ℝ) < Cre))
  -- Witness `Γ_θ = ∑_ε (1 / D(ε)) • oddMTheta k ε` and `Γ = extAlgMap (thetaGen10M k) Γ_θ`!
  let Γθ : BidegForm (2 * k + 3) :=
    Finset.univ.sum fun ε : Fin (2 * k + 1) → Bool => ((oddDenomZ k ε : ℂ)⁻¹) • oddMTheta k ε
  let Γ : BidegForm (2 * k + 3) := extAlgMap (thetaGen10M k) Γθ
  have hM_deg : ∀ ε : Fin (2 * k + 1) → Bool, IsTotDeg (2 * k + 1) (oddMTheta k ε) := by
    intro ε; unfold oddMTheta
    have h := isTotDeg_wedgeList ((List.finRange (2 * k + 1)).map fun i =>
        if ε i then gen01 i.succ.succ else gen10 i.castSucc.succ) (by
      intro y hy; rcases List.mem_map.mp hy with ⟨i, _, rfl⟩
      split_ifs
      · exact isTotDeg_gen01 _
      · exact isTotDeg_gen10 _)
    simpa [List.length_map, List.length_finRange] using h
  have hΓ_deg : IsTotDeg (2 * k + 1) Γ := by
    apply isTotDeg_extAlgMap (isTotDeg_one_thetaGen10M k)
    apply isTotDeg_sum; intro ε _; exact isTotDeg_smul _ (hM_deg ε)
  -- `mOddModeDiff k Γ = ω := wedge (gen10 0) (⋀_{i=1}^{2k+1} gen10 i) ∈ Λ^{2k+2, 0}`!
  let ω : BidegForm (2 * k + 3) :=
    wedge (gen10 f0) (wedgeList ((List.finRange (2 * k + 1)).map fun i => gen10 i.castSucc.succ))
  have hdΓ_eq : mOddModeDiff k Γ = ω := by
    rw [show Γ = extAlgMap (thetaGen10M k) Γθ from rfl, mOddModeDiff_extAlgMap_theta]
    have hdΓθ : mOddThetaDiff k Γθ =
        wedge (gen10 f0) (wedgeList ((List.finRange (2 * k + 1)).map fun i =>
          gen10 i.castSucc.succ + gen01 i.succ.succ)) := by
      dsimp only [Γθ]; rw [mOddThetaDiff_sum]
      have hterm : ∀ ε : Fin (2 * k + 1) → Bool,
          mOddThetaDiff k (((oddDenomZ k ε : ℂ)⁻¹) • oddMTheta k ε) =
            wedge (gen10 f0) (oddMTheta k ε) := by
        intro ε
        rw [mOddThetaDiff_smul, mOddThetaDiff_oddMTheta,
            smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr (oddDenomZ_ne_zero k ε)), one_smul]
      simp_rw [hterm, ← wedge_sum_right, sum_oddMTheta_eq]
    rw [hdΓθ, extAlgMap_wedge (isTotDeg_one_thetaGen10M k), extAlgMap_gen10]
    have ht0 : thetaGen10M k f0 = gen10 f0 := by unfold thetaGen10M; simp [f0]
    rw [ht0]; unfold ω; congr 1
    have hwl : ∀ l : List (Fin (2 * k + 1)),
        extAlgMap (thetaGen10M k) (wedgeList (l.map fun i => gen10 i.castSucc.succ + gen01 i.succ.succ)) =
        wedgeList (l.map fun i => gen10 i.castSucc.succ) := by
      intro l; induction l with
      | nil => exact extAlgMap_one _
      | cons i ls ih =>
        rw [List.map_cons, List.map_cons, wedgeList_cons, wedgeList_cons,
            extAlgMap_wedge (isTotDeg_one_thetaGen10M k), ih]; congr 1
        rw [extAlgMap_add, extAlgMap_gen10, extAlgMap_gen01]
        have ht1 : thetaGen10M k i.castSucc.succ = oddTheta k (i.val + 1) := by
          unfold thetaGen10M; simp
        have ht2 : thetaGen10M k i.succ.succ = oddTheta k (i.val + 2) := by
          unfold thetaGen10M; simp
        rw [ht1, ht2, ← oddThetaBar_eq_conjForm, (oddThetaInPhi_step k (i.val + 1) (by omega)).1,
            sub_add_cancel]
        congr 1; apply Fin.ext; simp only [Fin.val_ofNat, Fin.val_succ, Fin.val_castSucc]
        exact Nat.mod_eq_of_lt (by omega)
    exact hwl (List.finRange (2 * k + 1))
  have hω_bideg : IsBideg (2 * k + 2) 0 ω := by
    unfold ω
    have hwl : ∀ l : List (Fin (2 * k + 1)),
        IsBideg l.length 0 (wedgeList (l.map fun i => gen10 i.castSucc.succ)) := by
      intro l; induction l with
      | nil => exact isBideg_mon rfl rfl
      | cons i ls ih =>
        rw [List.map_cons, List.length_cons, wedgeList_cons]
        have h := isBideg_wedge (isBideg_gen10 i.castSucc.succ) ih
        rwa [Nat.add_comm 1 ls.length] at h
    have h1 := isBideg_wedge (isBideg_gen10 f0) (hwl (List.finRange (2 * k + 1)))
    have hlen : 1 + (List.finRange (2 * k + 1)).length = 2 * k + 2 := by rw [List.length_finRange]; omega
    rwa [hlen, zero_add] at h1
  -- `(0, 2k+1)`-projection of `Γ` is `C • mon ∅ K_target`!
  have hΓ_proj : bidegProj 0 (2 * k + 1) Γ = C • mon ∅ K_target := by
    dsimp only [Γ, Γθ]
    rw [extAlgMap_sum, bidegProj_sum]
    simp_rw [extAlgMap_smul, bidegProj_smul, bidegProj_oddMTheta_phi, smul_smul]
    rw [← Finset.sum_smul]
    congr 1; unfold C
    apply Finset.sum_congr rfl; intro ε _; rw [div_eq_mul_inv, mul_comm]
  -- Helper: connect `extAlgMap (thetaGen10M k)` on a lifted fiber monomial to `oddThetaToPhiMap k`!
  have hlift_map : ∀ (I K : Finset (Fin (2 * k + 2))),
      extAlgMap (thetaGen10M k) (mon (I.map (Fin.succEmb (2 * k + 2))) (K.map (Fin.succEmb (2 * k + 2)))) =
      oddThetaToPhiMap k (mon I K) := by
    intro I K
    rw [extAlgMap_mon, oddThetaToPhiMap_mon]
    have hfilter_map : ∀ (s : Finset (Fin (2 * k + 2))),
        (List.finRange (2 * k + 3)).filter (fun x => x ∈ s.map (Fin.succEmb (2 * k + 2))) =
        ((List.finRange (2 * k + 2)).filter fun i => i ∈ s).map Fin.succ := by
      intro s
      rw [List.finRange_succ, List.filter_cons_of_neg (by simp), List.filter_map]
      congr 1; apply List.filter_congr; intro i _; simp
    congr 1
    · unfold orderedWedge
      rw [hfilter_map I, List.map_map]
      congr 1
    · unfold orderedWedge
      rw [hfilter_map K, List.map_map]
      congr 1; apply List.map_congr_left; intro j _
      simp [thetaGen10M, ← oddThetaBar_eq_conjForm]
  have hsub_fib : ∀ (S : Finset (Fin (2 * k + 3))), f0 ∉ S →
      (Finset.univ.filter fun i : Fin (2 * k + 2) => i.succ ∈ S).map (Fin.succEmb (2 * k + 2)) = S := by
    intro S h0S; ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, succEmb_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      have hne : x.val ≠ 0 := fun h => h0S ((show f0 = x from Fin.ext (by simp [f0, h])) ▸ hx)
      refine ⟨⟨x.val - 1, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
      have heq : (⟨x.val - 1, by omega⟩ : Fin (2 * k + 2)).succ = x := Fin.ext (by simp; omega)
      rwa [heq]
  have hinv_fib : ∀ (s : Finset (Fin (2 * k + 2))),
      (Finset.univ.filter fun i : Fin (2 * k + 2) => i.succ ∈ s.map (Fin.succEmb (2 * k + 2))) = s := by
    intro s; ext i; simp
  -- Universal decomposition of `bidegProj 0 q (extAlgMap (thetaGen10M k) ζ)` into `f0 ∉ K` (`extractFib0`) and `f0 ∈ K` (`extractFibBar0`)!
  have hno0_gen : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * k + 2 →
      (∀ c ∈ (oddTheta k j).support, f0 ∉ c.1 ∧ f0 ∉ c.2) ∧
      (∀ c ∈ (oddThetaBar k j).support, f0 ∉ c.1 ∧ f0 ∉ c.2) := by
    suffices h : ∀ step : ℕ, step ≤ 2 * k + 1 →
        (∀ c ∈ (oddTheta k (2 * k + 2 - step)).support, f0 ∉ c.1 ∧ f0 ∉ c.2) ∧
        (∀ c ∈ (oddThetaBar k (2 * k + 2 - step)).support, f0 ∉ c.1 ∧ f0 ∉ c.2) by
      intro j hj1 hj2
      have := h (2 * k + 2 - j) (by omega)
      rwa [show 2 * k + 2 - (2 * k + 2 - j) = j by omega] at this
    intro step; induction step with
    | zero =>
      intro _
      rw [Nat.sub_zero, (oddThetaInPhi_top k).1, (oddThetaInPhi_top k).2]
      have hne : f0 ≠ Fin.ofNat (2 * k + 3) (2 * k + 2) := by
        intro hEq; have := congrArg Fin.val hEq
        simp only [f0, Fin.val_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt (show 2 * k + 2 < 2 * k + 3 by omega)] at this
        omega
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · rw [gen10, support_mon, Finset.mem_singleton] at hc; subst hc
        exact ⟨by rw [Finset.mem_singleton]; exact hne, Finset.notMem_empty _⟩
      · rw [gen01, support_mon, Finset.mem_singleton] at hc; subst hc
        exact ⟨Finset.notMem_empty _, by rw [Finset.mem_singleton]; exact hne⟩
    | succ step ih =>
      intro hle
      have hstep := oddThetaInPhi_step k (2 * k + 2 - (step + 1)) (by omega)
      have hsucc : 2 * k + 2 - (step + 1) + 1 = 2 * k + 2 - step := by omega
      rw [hsucc] at hstep
      have hne : f0 ≠ Fin.ofNat (2 * k + 3) (2 * k + 2 - (step + 1)) := by
        intro hEq; have := congrArg Fin.val hEq
        simp only [f0, Fin.val_ofNat, Nat.zero_mod,
          Nat.mod_eq_of_lt (show 2 * k + 2 - (step + 1) < 2 * k + 3 by omega)] at this
        omega
      have hih := ih (by omega)
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · rw [hstep.1] at hc
        rcases Finset.mem_union.mp (Finsupp.support_sub hc) with h1 | h2
        · rw [gen10, support_mon, Finset.mem_singleton] at h1; subst h1
          exact ⟨by rw [Finset.mem_singleton]; exact hne, Finset.notMem_empty _⟩
        · exact hih.2 c h2
      · rw [hstep.2] at hc
        rcases Finset.mem_union.mp (Finsupp.support_sub hc) with h1 | h2
        · rw [gen01, support_mon, Finset.mem_singleton] at h1; subst h1
          exact ⟨Finset.notMem_empty _, by rw [Finset.mem_singleton]; exact hne⟩
        · exact hih.1 c h2
  have hno0_wedge : ∀ {α β : BidegForm (2 * k + 3)},
      (∀ c ∈ α.support, f0 ∉ c.1 ∧ f0 ∉ c.2) →
      (∀ c ∈ β.support, f0 ∉ c.1 ∧ f0 ∉ c.2) →
      ∀ c ∈ (wedge α β).support, f0 ∉ c.1 ∧ f0 ∉ c.2 := by
    intro α β hα hβ c hc
    unfold wedge at hc
    obtain ⟨p, hp, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hc)
    obtain ⟨q, hq, h3⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h2)
    have h4 := Finsupp.support_smul h3
    rw [wedgeBasis_eq_smul_mon] at h4
    split_ifs at h4 with hdisj
    · have h5 := Finsupp.support_smul h4; rw [support_mon, Finset.mem_singleton] at h5; subst h5
      exact ⟨Finset.notMem_union.mpr ⟨(hα p hp).1, (hβ q hq).1⟩,
        Finset.notMem_union.mpr ⟨(hα p hp).2, (hβ q hq).2⟩⟩
    · simp at h4
  have hno0_oddThetaToPhi : ∀ (α : BidegForm (2 * k + 2)),
      ∀ c ∈ (oddThetaToPhiMap k α).support, f0 ∉ c.1 ∧ f0 ∉ c.2 := by
    have hwl : ∀ (l : List (BidegForm (2 * k + 3))),
        (∀ g ∈ l, ∀ c ∈ g.support, f0 ∉ c.1 ∧ f0 ∉ c.2) →
        ∀ c ∈ (wedgeList l).support, f0 ∉ c.1 ∧ f0 ∉ c.2 := by
      intro l; induction l with
      | nil =>
        intro _ c hc; rw [wedgeList_nil, oneForm, support_mon, Finset.mem_singleton] at hc; subst hc; simp
      | cons g gs ih =>
        intro h c hc; rw [wedgeList_cons] at hc
        exact hno0_wedge (h g List.mem_cons_self) (ih fun g' hg' => h g' (List.mem_cons_of_mem g hg')) c hc
    intro α c hc
    rw [form_eq_sum_mon α, oddThetaToPhiMap_sum] at hc
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hc)
    rw [oddThetaToPhiMap_smul, oddThetaToPhiMap_mon] at hp
    have hp' := Finsupp.support_smul hp
    apply hno0_wedge _ _ c hp'
    · apply hwl; intro g hg
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
      exact (hno0_gen (i.val + 1) (by omega) (by omega)).1
    · apply hwl; intro g hg
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
      exact (hno0_gen (j.val + 1) (by omega) (by omega)).2
  have hpos0 : ∀ S : Finset (Fin (2 * k + 3)), posIn f0 S = 0 := fun S => by
    unfold posIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _; simp [f0]
  have htheta_f0 : thetaGen10M k f0 = gen10 f0 := by unfold thetaGen10M; simp [f0]
  have hproj0_decomp : ∀ (ζ : BidegForm (2 * k + 3)) (q : ℕ) (K : Finset (Fin (2 * k + 3))),
      (f0 ∉ K → bidegProj 0 q (extAlgMap (thetaGen10M k) ζ) (∅, K) =
        bidegProj 0 q (oddThetaToPhiMap k (extractFib0 k ζ)) (∅, K)) ∧
      (f0 ∈ K → 1 ≤ q → bidegProj 0 q (extAlgMap (thetaGen10M k) ζ) (∅, K) =
        bidegProj 0 (q - 1) (oddThetaToPhiMap k (extractFibBar0 k ζ)) (∅, K.erase f0)) := by
    intro ζ q K
    have hmon_case : ∀ (p : BidegBasis (2 * k + 3)),
        (f0 ∈ p.1 → bidegProj 0 q (extAlgMap (thetaGen10M k) (mon p.1 p.2)) = 0) ∧
        (f0 ∉ p.1 → f0 ∈ p.2 →
          extAlgMap (thetaGen10M k) (mon p.1 p.2) =
            (((-1 : ℤ) ^ p.1.card : ℤ) : ℂ) • wedge (gen01 f0)
              (oddThetaToPhiMap k (mon (Finset.univ.filter fun i : Fin (2 * k + 2) => i.succ ∈ p.1)
                (Finset.univ.filter fun j : Fin (2 * k + 2) => j.succ ∈ p.2.erase f0)))) ∧
        (f0 ∉ p.1 → f0 ∉ p.2 →
          extAlgMap (thetaGen10M k) (mon p.1 p.2) =
            oddThetaToPhiMap k (mon (Finset.univ.filter fun i : Fin (2 * k + 2) => i.succ ∈ p.1)
              (Finset.univ.filter fun j : Fin (2 * k + 2) => j.succ ∈ p.2))) := by
      intro p
      refine ⟨?_, ?_, ?_⟩
      · intro h01
        have hm : mon p.1 p.2 = wedge (gen10 f0) (mon (p.1.erase f0) p.2) := by
          rw [wedge_gen10_mon_of_notMem (Finset.notMem_erase f0 p.1), hpos0, Finset.insert_erase h01]
          simp
        rw [hm, extAlgMap_wedge (isTotDeg_one_thetaGen10M k), extAlgMap_gen10, htheta_f0]
        ext ⟨I', K'⟩; rw [bidegProj_apply, Finsupp.zero_apply]; split_ifs with h0q
        · have hI' : I' = ∅ := Finset.card_eq_zero.mp h0q.1; subst hI'
          by_contra hnz
          have hmem := Finsupp.mem_support_iff.mpr hnz
          unfold wedge at hmem
          obtain ⟨a, ha, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hmem)
          obtain ⟨b, _, h3⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h2)
          rw [gen10, support_mon, Finset.mem_singleton] at ha; subst ha
          have h4 := Finsupp.support_smul h3; rw [wedgeBasis_eq_smul_mon] at h4
          split_ifs at h4 with hdisj
          · have h5 := Finsupp.support_smul h4; rw [support_mon, Finset.mem_singleton] at h5
            have h0m : f0 ∈ (∅ : Finset (Fin (2 * k + 3))) :=
              (Prod.mk.inj h5).1 ▸ Finset.mem_union_left b.1 (Finset.mem_singleton_self f0)
            exact Finset.notMem_empty f0 h0m
          · simp at h4
        · rfl
      · intro h01 h02
        have hm : mon p.1 p.2 = (((-1 : ℤ) ^ p.1.card : ℤ) : ℂ) •
            wedge (gen01 f0) (mon p.1 (p.2.erase f0)) := by
          rw [wedge_gen01_mon_of_notMem (Finset.notMem_erase f0 p.2), hpos0, add_zero,
              Finset.insert_erase h02, smul_smul]
          have hsq : (((-1 : ℤ) ^ p.1.card : ℤ) : ℂ) * (((-1 : ℤ) ^ p.1.card : ℤ) : ℂ) = 1 := by
            norm_cast; exact neg_one_pow_mul_self_int _
          rw [hsq, one_smul]
        rw [hm, extAlgMap_smul, extAlgMap_wedge (isTotDeg_one_thetaGen10M k), extAlgMap_gen01,
            htheta_f0, conjForm_gen10, ← hlift_map, hsub_fib p.1 h01,
            hsub_fib (p.2.erase f0) (Finset.notMem_erase f0 p.2)]
      · intro h01 h02
        rw [← hlift_map, hsub_fib p.1 h01, hsub_fib p.2 h02]
    have hwedge_gen01_eval : ∀ (β : BidegForm (2 * k + 3)),
        (∀ c ∈ β.support, f0 ∉ c.1 ∧ f0 ∉ c.2) →
        (f0 ∉ K → (wedge (gen01 f0) β) (∅, K) = 0) ∧
        (f0 ∈ K → (wedge (gen01 f0) β) (∅, K) = β (∅, K.erase f0)) := by
      intro β hβ
      constructor
      · intro h0K; by_contra hnz
        have hmem := Finsupp.mem_support_iff.mpr hnz
        unfold wedge at hmem
        obtain ⟨a, ha, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hmem)
        obtain ⟨b, _, h3⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h2)
        rw [gen01, support_mon, Finset.mem_singleton] at ha; subst ha
        have h4 := Finsupp.support_smul h3; rw [wedgeBasis_eq_smul_mon] at h4
        split_ifs at h4 with hdisj
        · have h5 := Finsupp.support_smul h4; rw [support_mon, Finset.mem_singleton] at h5
          exact h0K ((Prod.mk.inj h5).2 ▸ Finset.mem_union_left b.2 (Finset.mem_singleton_self f0))
        · simp at h4
      · intro h0K
        conv_lhs => rw [form_eq_sum_mon β, wedge_sum_right]
        rw [Finsupp.finsetSum_apply]
        have hterm : ∀ c ∈ β.support,
            (wedge (gen01 f0) (β c • mon c.1 c.2)) (∅, K) =
            if c = (∅, K.erase f0) then β (∅, K.erase f0) else 0 := by
          intro c hc
          rw [wedge_smul_right, wedge_gen01_mon_of_notMem (hβ c hc).2, hpos0, add_zero,
              Finsupp.smul_apply, Finsupp.smul_apply, mon_apply, smul_eq_mul, smul_eq_mul]
          by_cases hEq : c = (∅, K.erase f0)
          · subst hEq; simp [Finset.insert_erase h0K]
          · have hne : ¬ (c.1, insert f0 c.2) = (∅, K) := fun h => hEq (by
              have h1 := (Prod.mk.inj h).1
              have h2 := congrArg (fun X => X.erase f0) (Prod.mk.inj h).2
              rw [Finset.erase_insert (hβ c hc).2] at h2
              exact Prod.ext h1 h2)
            simp [hEq, hne]
        rw [Finset.sum_congr rfl hterm]
        by_cases hmem : (∅, K.erase f0) ∈ β.support
        · rw [Finset.sum_ite_eq' β.support (∅, K.erase f0)]; simp [hmem]
        · rw [Finset.sum_ite_eq' β.support (∅, K.erase f0)]; simp [hmem, Finsupp.notMem_support_iff.mp hmem]
    have hcoeff : ∀ (r : ℕ) (S : Finset (Fin (2 * k + 3))),
        bidegProj 0 r (extAlgMap (thetaGen10M k) ζ) (∅, S) =
          ζ.support.sum fun p =>
            if f0 ∉ p.1 ∧ f0 ∉ p.2 then
              ζ p * bidegProj 0 r (oddThetaToPhiMap k (mon
                (Finset.univ.filter fun i : Fin (2 * k + 2) => i.succ ∈ p.1)
                (Finset.univ.filter fun j : Fin (2 * k + 2) => j.succ ∈ p.2))) (∅, S)
            else if f0 ∉ p.1 ∧ f0 ∈ p.2 then
              ζ p * ((((-1 : ℤ) ^ p.1.card : ℤ) : ℂ) *
                bidegProj 0 r (wedge (gen01 f0) (oddThetaToPhiMap k (mon
                  (Finset.univ.filter fun i : Fin (2 * k + 2) => i.succ ∈ p.1)
                  (Finset.univ.filter fun j : Fin (2 * k + 2) => j.succ ∈ p.2.erase f0)))) (∅, S))
            else 0 := by
      intro r S
      conv_lhs => rw [form_eq_sum_mon ζ, extAlgMap_sum, bidegProj_sum]
      rw [Finsupp.finsetSum_apply]
      apply Finset.sum_congr rfl; intro p _
      rw [extAlgMap_smul, bidegProj_smul, Finsupp.smul_apply, smul_eq_mul]
      by_cases h01 : f0 ∈ p.1
      · have h0 : bidegProj 0 r (extAlgMap (thetaGen10M k) (mon p.1 p.2)) = 0 := by
          have hm : mon p.1 p.2 = wedge (gen10 f0) (mon (p.1.erase f0) p.2) := by
            rw [wedge_gen10_mon_of_notMem (Finset.notMem_erase f0 p.1), hpos0, Finset.insert_erase h01]; simp
          rw [hm, extAlgMap_wedge (isTotDeg_one_thetaGen10M k), extAlgMap_gen10, htheta_f0]
          ext ⟨I', K'⟩; rw [bidegProj_apply, Finsupp.zero_apply]; split_ifs with h0r
          · have hI' : I' = ∅ := Finset.card_eq_zero.mp h0r.1; subst hI'
            by_contra hnz
            have hmem := Finsupp.mem_support_iff.mpr hnz
            unfold wedge at hmem
            obtain ⟨a, ha, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hmem)
            obtain ⟨b, _, h3⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h2)
            rw [gen10, support_mon, Finset.mem_singleton] at ha; subst ha
            have h4 := Finsupp.support_smul h3; rw [wedgeBasis_eq_smul_mon] at h4
            split_ifs at h4 with hdisj
            · have h5 := Finsupp.support_smul h4; rw [support_mon, Finset.mem_singleton] at h5
              exact Finset.notMem_empty f0 ((Prod.mk.inj h5).1 ▸ Finset.mem_union_left b.1 (Finset.mem_singleton_self f0))
            · simp at h4
          · rfl
        simp [h01, h0]
      · by_cases h02 : f0 ∈ p.2
        · simp only [h01, h02, not_false_eq_true, not_true_eq_false, and_false, and_self, ↓reduceIte]
          rw [(hmon_case p).2.1 h01 h02, bidegProj_smul, Finsupp.smul_apply, smul_eq_mul]
        · simp only [h01, h02, not_false_eq_true, and_self, ↓reduceIte]
          rw [(hmon_case p).2.2 h01 h02]
    constructor
    · intro h0K
      rw [hcoeff q K]
      unfold extractFib0; rw [Finsupp.sum]
      rw [oddThetaToPhiMap_sum, bidegProj_sum, Finsupp.finsetSum_apply]
      apply Finset.sum_congr rfl; intro p _
      split_ifs with h1 h2
      · rw [oddThetaToPhiMap_smul, bidegProj_smul, Finsupp.smul_apply, smul_eq_mul]
      · rw [oddThetaToPhiMap_zero, bidegProj_zero, Finsupp.zero_apply]
        rw [bidegProj_apply]
        have hw0 : (wedge (gen01 f0) (oddThetaToPhiMap k (mon
            (Finset.univ.filter fun i : Fin (2 * k + 2) => i.succ ∈ p.1)
            (Finset.univ.filter fun j : Fin (2 * k + 2) => j.succ ∈ p.2.erase f0)))) (∅, K) = 0 :=
          (hwedge_gen01_eval _ (hno0_oddThetaToPhi _)).1 h0K
        simp only [hw0, ite_self, mul_zero]
      · rw [oddThetaToPhiMap_zero, bidegProj_zero, Finsupp.zero_apply]
    · intro h0K hq1
      rw [hcoeff q K]
      unfold extractFibBar0; rw [Finsupp.sum]
      rw [oddThetaToPhiMap_sum, bidegProj_sum, Finsupp.finsetSum_apply]
      apply Finset.sum_congr rfl; intro p _
      have hfil_er : (Finset.univ.filter fun j : Fin (2 * k + 2) => j.succ ∈ p.2) =
          (Finset.univ.filter fun j : Fin (2 * k + 2) => j.succ ∈ p.2.erase f0) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        have hne : j.succ ≠ f0 := fun h => by have := congrArg Fin.val h; simp [f0] at this
        simp [hne]
      by_cases h01 : f0 ∈ p.1
      · have h01' : Fin.ofNat (2 * k + 3) 0 ∈ p.1 := h01
        simp only [h01, h01', not_true_eq_false, false_and, ↓reduceIte, oddThetaToPhiMap_zero,
          bidegProj_zero, Finsupp.zero_apply]
      · by_cases h02 : f0 ∈ p.2
        · have h01' : Fin.ofNat (2 * k + 3) 0 ∉ p.1 := h01
          have h02' : Fin.ofNat (2 * k + 3) 0 ∈ p.2 := h02
          simp only [h01, h02, h01', h02', not_false_eq_true, not_true_eq_false, and_false, and_self,
            ↓reduceIte, hfil_er, oddThetaToPhiMap_smul, bidegProj_smul, Finsupp.smul_apply, smul_eq_mul]
          rw [bidegProj_apply, bidegProj_apply,
              (hwedge_gen01_eval _ (hno0_oddThetaToPhi _)).2 h0K]
          have hcard_er : (K.erase f0).card = K.card - 1 := Finset.card_erase_of_mem h0K
          have hiff : ((∅ : Finset (Fin (2 * k + 3))).card = 0 ∧ K.card = q) ↔
              ((∅ : Finset (Fin (2 * k + 3))).card = 0 ∧ (K.erase f0).card = q - 1) := by
            have hKpos : 1 ≤ K.card := Finset.one_le_card.mpr ⟨f0, h0K⟩
            simp only [Finset.card_empty, true_and, hcard_er]; omega
          by_cases hc : (∅ : Finset (Fin (2 * k + 3))).card = 0 ∧ K.card = q
          · simp only [hc, hiff.mp hc]; ring
          · simp only [hc, mt hiff.mpr hc, ↓reduceIte, mul_zero]
        · have hl0 : bidegProj 0 q (oddThetaToPhiMap k (mon
              (Finset.univ.filter fun i : Fin (2 * k + 2) => i.succ ∈ p.1)
              (Finset.univ.filter fun j : Fin (2 * k + 2) => j.succ ∈ p.2))) (∅, K) = 0 := by
            rw [bidegProj_apply]; split_ifs
            · by_contra hnz
              exact (hno0_oddThetaToPhi _ (∅, K) (Finsupp.mem_support_iff.mpr hnz)).2 h0K
            · rfl
          have h01' : Fin.ofNat (2 * k + 3) 0 ∉ p.1 := h01
          have h02' : Fin.ofNat (2 * k + 3) 0 ∉ p.2 := h02
          simp only [h01, h02, h01', h02', not_false_eq_true, and_false, and_self, ↓reduceIte, hl0,
            mul_zero, oddThetaToPhiMap_zero, bidegProj_zero, Finsupp.zero_apply]
  -- Helper: `mOddModeDiff k (mOddModeDiff k α) = 0` for every `α` (via `mOddThetaDiff` conjugation)!
  have hmOddThetaDiff_sq_zero : ∀ α : BidegForm (2 * k + 3), mOddThetaDiff k (mOddThetaDiff k α) = 0 := by
    have hwt_ins1 : ∀ (I K : Finset (Fin (2 * k + 3))),
        mThetaWeight1 k (insert f0 I) K = mThetaWeight1 k I K ∧
        mThetaWeight2 k (insert f0 I) K = mThetaWeight2 k I K := fun I K => by
      have hf0 : f0.val = 0 := by simp [f0]
      by_cases h0 : f0 ∈ I
      · rw [Finset.insert_eq_of_mem h0]; exact ⟨rfl, rfl⟩
      · unfold mThetaWeight1 mThetaWeight2
        rw [Finset.sum_insert h0, Finset.sum_insert h0]; simp [hf0]
    have hwt_ins2 : ∀ (I K : Finset (Fin (2 * k + 3))),
        mThetaWeight1 k I (insert f0 K) = mThetaWeight1 k I K ∧
        mThetaWeight2 k I (insert f0 K) = mThetaWeight2 k I K := fun I K => by
      have hf0 : f0.val = 0 := by simp [f0]
      by_cases h0 : f0 ∈ K
      · rw [Finset.insert_eq_of_mem h0]; exact ⟨rfl, rfl⟩
      · unfold mThetaWeight1 mThetaWeight2
        rw [Finset.sum_insert h0, Finset.sum_insert h0]; simp [hf0]
    intro α
    rw [form_eq_sum_mon α, mOddThetaDiff_sum, mOddThetaDiff_sum]
    apply Finset.sum_eq_zero; intro p _
    rw [mOddThetaDiff_smul, mOddThetaDiff_smul, mOddThetaDiff_mon,
        mOddThetaDiff_add, mOddThetaDiff_smul, mOddThetaDiff_smul]
    have h1 : mOddThetaDiff k (wedge (gen10 f0) (mon p.1 p.2)) =
        mThetaWeight2 k p.1 p.2 • wedge (gen01 f0) (wedge (gen10 f0) (mon p.1 p.2)) := by
      by_cases h01 : f0 ∈ p.1
      · rw [wedge_gen10_mon_of_mem h01, mOddThetaDiff_zero, wedge_zero_right, smul_zero]
      · rw [wedge_gen10_mon_of_notMem h01, hpos0, pow_zero, Int.cast_one, one_smul,
            mOddThetaDiff_mon, (hwt_ins1 p.1 p.2).1, (hwt_ins1 p.1 p.2).2,
            wedge_gen10_mon_of_mem (Finset.mem_insert_self f0 p.1), smul_zero, zero_add]
    have h2 : mOddThetaDiff k (wedge (gen01 f0) (mon p.1 p.2)) =
        mThetaWeight1 k p.1 p.2 • wedge (gen10 f0) (wedge (gen01 f0) (mon p.1 p.2)) := by
      by_cases h02 : f0 ∈ p.2
      · rw [wedge_gen01_mon_of_mem h02, mOddThetaDiff_zero, wedge_zero_right, smul_zero]
      · rw [wedge_gen01_mon_of_notMem h02, mOddThetaDiff_smul,
            mOddThetaDiff_mon, (hwt_ins2 p.1 p.2).1, (hwt_ins2 p.1 p.2).2,
            wedge_gen01_mon_of_mem (Finset.mem_insert_self f0 p.2), smul_zero, add_zero,
            smul_comm, ← wedge_smul_right, ← wedge_gen01_mon_of_notMem h02]
    rw [h1, h2, smul_smul, smul_smul]
    have hanti : wedge (gen01 f0) (wedge (gen10 f0) (mon p.1 p.2)) =
        -wedge (gen10 f0) (wedge (gen01 f0) (mon p.1 p.2)) := by
      rw [← wedge_assoc, ← wedge_assoc, wedge_graded_comm (isTotDeg_gen01 f0) (isTotDeg_gen10 f0)]
      simp [wedge_neg_left]
    rw [hanti, smul_neg, mul_comm (mThetaWeight1 k p.1 p.2), neg_add_cancel, smul_zero]
  have hmOddModeDiff_sq_zero : ∀ α : BidegForm (2 * k + 3), mOddModeDiff k (mOddModeDiff k α) = 0 := by
    intro α
    have h1 := mOddModeDiff_extAlgMap_theta k (extAlgMap (phiToThetaGen10M k) α)
    have h2 := mOddModeDiff_extAlgMap_theta k (mOddThetaDiff k (extAlgMap (phiToThetaGen10M k) α))
    rw [extAlgMap_theta_phi_M] at h1
    rw [h1, h2, hmOddThetaDiff_sq_zero, extAlgMap_zero]
  -- NOW PROVE BOTH EXTREMAL ARROWS USING `lem_5_1_exact_support_proof`!
  constructor
  · -- Arrow 1: `FrolicherDiffNonzeroForm (mOddModeDiff k) (2k + 2) 0 (2k + 1)`
    refine ⟨Γ, by rw [zero_add, inHodgeFilt_zero_iff]; exact hΓ_deg,
      by rw [hdΓ_eq]; simpa using hω_bideg.inHodgeFilt le_rfl, ?_⟩
    intro η γ hη hγ hEq
    have hγ0 : γ = 0 := by
      ext b; rw [Finsupp.zero_apply]; by_contra hnz
      obtain ⟨hp, htot⟩ := hγ b (Finsupp.mem_support_iff.mpr hnz); omega
    rw [hγ0, add_zero] at hEq
    set ζ : BidegForm (2 * k + 3) := extAlgMap (phiToThetaGen10M k) (Γ - η)
    have hdζ : mOddThetaDiff k ζ = 0 := by
      rw [mOddThetaDiff_extAlgMap_phi, mOddModeDiff_sub, hEq, sub_self, extAlgMap_zero]
    have hζ_deg : IsTotDeg (2 * k + 1) ζ :=
      isTotDeg_extAlgMap (isTotDeg_one_phiToThetaGen10M k) (isTotDeg_sub hΓ_deg (by simpa using hη.isTotDeg))
    set N₀ : BidegForm (2 * k + 2) := extractFib0 k ζ
    have hN₀_deg : IsTotDeg (2 * k + 1) N₀ := by
      unfold N₀ extractFib0; rw [Finsupp.sum]; apply isTotDeg_sum; intro p hp
      split_ifs with h0
      · apply isTotDeg_smul; apply isTotDeg_mon
        have hc1 : (Finset.univ.filter fun i : Fin (2 * k + 2) => i.succ ∈ p.1).card = p.1.card := by
          rw [← Finset.card_map (Fin.succEmb (2 * k + 2)), hsub_fib p.1 h0.1]
        have hc2 : (Finset.univ.filter fun j : Fin (2 * k + 2) => j.succ ∈ p.2).card = p.2.card := by
          rw [← Finset.card_map (Fin.succEmb (2 * k + 2)), hsub_fib p.2 h0.2]
        rw [hc1, hc2]; exact hζ_deg p hp
      · exact isTotDeg_zero
    -- (a) `bidegProj 0 (2k + 1) (oddThetaToPhiMap k N₀) = C • mon ∅ K_target`
    have hN₀_proj : bidegProj 0 (2 * k + 1) (oddThetaToPhiMap k N₀) = C • mon ∅ K_target := by
      have htot_proj : bidegProj 0 (2 * k + 1) (extAlgMap (thetaGen10M k) ζ) = C • mon ∅ K_target := by
        rw [extAlgMap_theta_phi_M, bidegProj_sub, hΓ_proj]
        have hη0 : bidegProj 0 (2 * k + 1) η = 0 := by
          ext b; rw [bidegProj_apply, Finsupp.zero_apply]; split_ifs with hb
          · by_contra hnz; have := (hη b (Finsupp.mem_support_iff.mpr hnz)).1; omega
          · rfl
        rw [hη0, sub_zero]
      have h0notKt : f0 ∉ K_target := by simp [K_target, f0]
      ext ⟨I, K⟩
      by_cases hI : I = ∅
      · subst hI
        by_cases h0K : f0 ∈ K
        · have hne : ((∅ : Finset (Fin (2 * k + 3))), K_target) ≠ (∅, K) :=
            fun h => h0notKt ((Prod.mk.inj h).2 ▸ h0K)
          rw [Finsupp.smul_apply, mon_apply, ite_eq_right hne, smul_zero, bidegProj_apply]
          split_ifs
          · by_contra hnz
            exact (hno0_oddThetaToPhi N₀ (∅, K) (Finsupp.mem_support_iff.mpr hnz)).2 h0K
          · rfl
        · rw [← (hproj0_decomp ζ (2 * k + 1) K).1 h0K, htot_proj]
      · have hne : (∅, K_target) ≠ (I, K) := fun h => hI (Prod.mk.inj h).1.symm
        rw [Finsupp.smul_apply, mon_apply, ite_eq_right hne, smul_zero, bidegProj_apply]
        have hIc : I.card ≠ 0 := fun h => hI (Finset.card_eq_zero.mp h)
        simp [hIc]
    -- (b) `N₀ (oddFiberBasis k ε) = 0` for all `ε` from `(mOddThetaDiff k ζ) (insert f0 I_ε, K_ε) = 0`!
    have hN₀_noM : ∀ ε : Fin (2 * k + 1) → Bool, N₀ (oddFiberBasis k ε) = 0 := by
      intro ε
      set pε := liftFibBasis k (oddFiberBasis k ε)
      have h0not1 : f0 ∉ pε.1 := by
        simp only [pε, liftFibBasis, Finset.mem_map, succEmb_apply]
        rintro ⟨a, _, hEq⟩; have := congrArg Fin.val hEq; simp [f0] at this
      have h0not2 : f0 ∉ pε.2 := by
        simp only [pε, liftFibBasis, Finset.mem_map, succEmb_apply]
        rintro ⟨a, _, hEq⟩; have := congrArg Fin.val hEq; simp [f0] at this
      have hζ_zero : ζ pε = 0 := by
        have hpt := congrArg (fun α : BidegForm (2 * k + 3) => α (insert f0 pε.1, pε.2)) hdζ
        rw [Finsupp.zero_apply, form_eq_sum_mon ζ, mOddThetaDiff_sum, Finsupp.finsetSum_apply] at hpt
        have hterm : ∀ q ∈ ζ.support,
            mOddThetaDiff k (ζ q • mon q.1 q.2) (insert f0 pε.1, pε.2) =
            if q = pε then ζ pε * (oddDenomZ k ε : ℂ) else 0 := by
          intro q _
          rw [mOddThetaDiff_smul, mOddThetaDiff_mon,
              Finsupp.smul_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
              smul_eq_mul, smul_eq_mul, smul_eq_mul]
          have h2z : wedge (gen01 f0) (mon q.1 q.2) (insert f0 pε.1, pε.2) = 0 := by
            by_cases h0q2 : f0 ∈ q.2
            · rw [wedge_gen01_mon_of_mem h0q2, Finsupp.zero_apply]
            · rw [wedge_gen01_mon_of_notMem h0q2, Finsupp.smul_apply, mon_apply, ite_eq_right]
              · simp
              · intro hEq; exact h0not2 ((Prod.mk.inj hEq).2 ▸ Finset.mem_insert_self f0 q.2)
          rw [h2z, mul_zero, add_zero]
          by_cases h0q1 : f0 ∈ q.1
          · rw [wedge_gen10_mon_of_mem h0q1, Finsupp.zero_apply, mul_zero, mul_zero, ite_eq_right]
            intro hq; exact h0not1 (hq ▸ h0q1)
          · rw [wedge_gen10_mon_of_notMem h0q1, Finsupp.smul_apply, mon_apply, hpos0,
                pow_zero, Int.cast_one, smul_eq_mul, one_mul]
            by_cases hq : q = pε
            · subst hq; rw [ite_eq_left rfl, ite_eq_left rfl, (mThetaWeight_oddFiberBasis k ε).1, mul_one]
            · rw [ite_eq_right hq, ite_eq_right]
              · simp
              · intro hEq; apply hq
                have h2 := (Prod.mk.inj hEq).2
                have h1 := congrArg (fun X => X.erase f0) (Prod.mk.inj hEq).1
                rw [Finset.erase_insert h0q1, Finset.erase_insert h0not1] at h1
                exact Prod.ext h1 h2
        rw [Finset.sum_congr rfl hterm] at hpt
        by_cases hmem : pε ∈ ζ.support
        · rw [Finset.sum_ite_eq' ζ.support pε, ite_eq_left hmem] at hpt
          exact (mul_eq_zero.mp hpt).resolve_right (Int.cast_ne_zero.mpr (oddDenomZ_ne_zero k ε))
        · exact Finsupp.notMem_support_iff.mp hmem
      unfold N₀ extractFib0; rw [Finsupp.sum, Finsupp.finsetSum_apply]
      by_cases hmem : pε ∈ ζ.support
      · rw [Finset.sum_eq_single pε]
        · rw [ite_eq_left ⟨h0not1, h0not2⟩, Finsupp.smul_apply]
          have hf1 : (Finset.univ.filter fun i : Fin (2 * k + 2) => i.succ ∈ pε.1) = (oddFiberBasis k ε).1 := by
            ext i; simp [pε, liftFibBasis]
          have hf2 : (Finset.univ.filter fun j : Fin (2 * k + 2) => j.succ ∈ pε.2) = (oddFiberBasis k ε).2 := by
            ext j; simp [pε, liftFibBasis]
          rw [hf1, hf2, mon_apply_self, smul_eq_mul, mul_one]
          exact hζ_zero
        · intro q _ hq; split_ifs with h0
          · rw [Finsupp.smul_apply, mon_apply, ite_eq_right]
            · simp
            · intro hEq; apply hq
              have h1 := congrArg (Finset.map (Fin.succEmb (2 * k + 2))) (Prod.mk.inj hEq).1
              have h2 := congrArg (Finset.map (Fin.succEmb (2 * k + 2))) (Prod.mk.inj hEq).2
              rw [hsub_fib q.1 h0.1] at h1; rw [hsub_fib q.2 h0.2] at h2
              exact Prod.ext h1 h2
          · simp
        · intro h; exact absurd hmem h
      · apply Finset.sum_eq_zero; intro q hq
        split_ifs with h0
        · rw [Finsupp.smul_apply, mon_apply, ite_eq_right]
          · simp
          · intro hEq; apply hmem
            have h1 := congrArg (Finset.map (Fin.succEmb (2 * k + 2))) (Prod.mk.inj hEq).1
            have h2 := congrArg (Finset.map (Fin.succEmb (2 * k + 2))) (Prod.mk.inj hEq).2
            rw [hsub_fib q.1 h0.1] at h1; rw [hsub_fib q.2 h0.2] at h2
            exact (Prod.ext h1 h2 : q = pε) ▸ hq
        · simp
    exact hC_nz (lem_5_1_exact_support_proof k N₀ C hN₀_deg hN₀_proj hN₀_noM)
  · -- Arrow 2: `FrolicherDiffNonzeroForm (mOddModeDiff k) (2k + 2) 0 (2k + 2)`
    let Γ' : BidegForm (2 * k + 3) := wedge Γ (gen01 f0)
    have hΓ'_deg : IsTotDeg (2 * k + 2) Γ' := by
      have h := isTotDeg_wedge hΓ_deg (isTotDeg_gen01 f0); simpa using h
    have hdΓ'_eq : mOddModeDiff k Γ' = wedge ω (gen01 f0) := by
      dsimp only [Γ']
      unfold mOddModeDiff twistedExtDeriv
      rw [extDeriv_wedge (isTotDeg_two_of_isIntegrable hInt) hΓ_deg]
      have hd01 : extDeriv (dGenM k) (gen01 f0) = 0 := by
        rw [extDeriv_gen01]; unfold dGenM; simp [f0, conjForm_zero]
      rw [hd01, wedge_zero_right, smul_zero, add_zero, ← wedge_assoc, ← wedge_add_left]
      exact congrArg (fun x => wedge x (gen01 f0)) hdΓ_eq
    have hω01_bideg : IsBideg (2 * k + 2) 1 (wedge ω (gen01 f0)) := by
      simpa using isBideg_wedge hω_bideg (isBideg_gen01 f0)
    refine ⟨Γ', by rw [zero_add, inHodgeFilt_zero_iff]; exact hΓ'_deg,
      by rw [hdΓ'_eq]; simpa using hω01_bideg.inHodgeFilt le_rfl, ?_⟩
    intro η γ hη hγ hEq
    -- (i) `γ ∈ F^{2k+3}_{2k+3}` is a scalar multiple `μ • mon univ ∅`, and `mOddModeDiff k (mon univ ∅) = oddBeta k (2k+1) • mon univ {f0}` forces `μ = 0`!
    have hγ_eq : γ = γ (Finset.univ, ∅) • mon Finset.univ ∅ := by
      ext ⟨I, K⟩
      by_cases hmem : (I, K) ∈ γ.support
      · obtain ⟨hp, htot⟩ := hγ (I, K) hmem
        dsimp only at hp htot
        have hIcard : I.card = 2 * k + 3 := by
          have := Finset.card_le_univ I; rw [Fintype.card_fin] at this; omega
        have hI : I = Finset.univ := Finset.eq_univ_of_card I (by rw [Fintype.card_fin]; exact hIcard)
        have hK : K = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hI; subst hK; simp [mon_apply]
      · have h0 : γ (I, K) = 0 := Finsupp.notMem_support_iff.mp hmem
        rw [h0, Finsupp.smul_apply, mon_apply]
        split_ifs with hEq'
        · rw [hEq', h0, smul_eq_mul, mul_one]
        · simp
    have hd_top : mOddModeDiff k (mon (Finset.univ : Finset (Fin (2 * k + 3))) ∅) =
        ((oddBeta k (2 * k + 1) : ℚ) : ℂ) • mon Finset.univ {f0} := by
      unfold mOddModeDiff twistedExtDeriv
      rw [extDeriv_mon, extDerivBasis, Finset.sum_empty, add_zero,
          wedge_add_left, wedge_smul_left, wedge_smul_left,
          wedge_gen10_mon_of_mem (Finset.mem_univ f0), smul_zero, zero_add]
      have hw01_top : wedge (gen01 f0) (mon (Finset.univ : Finset (Fin (2 * k + 3))) ∅) =
          -mon Finset.univ {f0} := by
        rw [wedge_gen01_mon_of_notMem (Finset.notMem_empty f0), Finset.card_univ, Fintype.card_fin,
            hpos0, add_zero, show insert f0 (∅ : Finset (Fin (2 * k + 3))) = {f0} from rfl]
        have hpow : (-1 : ℤ) ^ (2 * k + 3) = -1 := by
          rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
        rw [hpow]; simp
      have hterm_a : ∀ a ∈ (Finset.univ : Finset (Fin (2 * k + 3))),
          (((-1 : ℤ) ^ posIn a Finset.univ : ℤ) : ℂ) •
            wedge (dGenM k a) (mon (Finset.univ.erase a) ∅) =
          (if a.val = 0 then (0 : ℂ) else ((oddBeta k (a.val - 1) : ℚ) : ℂ)) • mon Finset.univ {f0} := by
        intro a _
        by_cases ha0 : a.val = 0
        · have hd0 : dGenM k a = 0 := by unfold dGenM; simp [ha0]
          simp [ha0, hd0, wedge_zero_left]
        · have h0er : f0 ∈ (Finset.univ : Finset (Fin (2 * k + 3))).erase a :=
            Finset.mem_erase.mpr ⟨fun h => ha0 (by rw [← h]; simp [f0]), Finset.mem_univ f0⟩
          have hw10_z : ∀ g : BidegForm (2 * k + 3),
              wedge (wedge (gen10 f0) g) (mon (Finset.univ.erase a) ∅) = 0 := by
            intro g
            have h1 : ∀ (I K : Finset (Fin (2 * k + 3))),
                wedge (wedge (gen10 f0) (mon I K)) (mon (Finset.univ.erase a) ∅) = 0 := fun I K => by
              by_cases h0I : f0 ∈ I
              · rw [wedge_gen10_mon_of_mem h0I, wedge_zero_left]
              · rw [wedge_gen10_mon_of_notMem h0I, wedge_smul_left, wedge_mon, wedgeBasis_eq_smul_mon]
                have hnd : ¬ Disjoint (insert f0 I) (Finset.univ.erase a) :=
                  fun hd => Finset.disjoint_left.mp hd (Finset.mem_insert_self f0 I) h0er
                simp [hnd]
            rw [form_eq_sum_mon g, wedge_sum_right, wedge_sum_left]
            apply Finset.sum_eq_zero; intro p _
            rw [wedge_smul_right, wedge_smul_left, h1, smul_zero]
          have hreins : (((-1 : ℤ) ^ posIn a Finset.univ : ℤ) : ℂ) •
              wedge (gen10 a) (mon (Finset.univ.erase a) ∅) = mon Finset.univ ∅ := by
            rw [wedge_gen10_mon_of_notMem (Finset.notMem_erase a _), posIn_erase_self,
                Finset.insert_erase (Finset.mem_univ a), smul_smul]
            have hsq : (((-1 : ℤ) ^ posIn a Finset.univ : ℤ) : ℂ) *
                (((-1 : ℤ) ^ posIn a Finset.univ : ℤ) : ℂ) = 1 := by
              norm_cast; exact neg_one_pow_mul_self_int _
            rw [hsq, one_smul]
          have hw01_term : (((-1 : ℤ) ^ posIn a Finset.univ : ℤ) : ℂ) •
              wedge (wedge ((-((oddBeta k (a.val - 1) : ℚ) : ℂ)) • gen01 f0) (gen10 a))
                (mon (Finset.univ.erase a) ∅) =
              ((oddBeta k (a.val - 1) : ℚ) : ℂ) • mon Finset.univ {f0} := by
            rw [wedge_smul_left, wedge_smul_left, wedge_assoc, smul_comm, ← wedge_smul_right,
                hreins, hw01_top, smul_neg, neg_smul, neg_neg]
          simp only [ha0, ↓reduceIte]
          have hda_eq : wedge (dGenM k a) (mon (Finset.univ.erase a) ∅) =
              wedge (wedge ((-((oddBeta k (a.val - 1) : ℚ) : ℂ)) • gen01 f0) (gen10 a))
                (mon (Finset.univ.erase a) ∅) := by
            unfold dGenM; dsimp only
            by_cases halt : a.val < 2 * k + 2
            · simp only [ha0, halt, ↓reduceIte]
              rw [wedge_add_left, wedge_add_left, wedge_smul_left, wedge_smul_left, wedge_add_left,
                  wedge_smul_left, hw10_z, smul_zero, zero_add]
              conv_lhs => arg 2; rw [wedge_smul_left, hw10_z, smul_zero]
              rw [add_zero]
            · simp only [ha0, halt, ↓reduceIte]
              have ha_last : a.val - 1 = 2 * k + 1 := by have := a.isLt; omega
              rw [ha_last, wedge_add_left, wedge_smul_left, wedge_add_left, wedge_smul_left,
                  hw10_z, smul_zero, zero_add]
          rw [hda_eq, hw01_term]
      rw [Finset.sum_congr rfl hterm_a, ← Finset.sum_smul, hw01_top, smul_neg, neg_smul, neg_neg, ← add_smul]
      congr 1
      have hsum_beta : (Finset.univ.sum fun a : Fin (2 * k + 3) =>
          if a.val = 0 then (0 : ℂ) else ((oddBeta k (a.val - 1) : ℚ) : ℂ)) =
          (Finset.range (2 * k + 2)).sum fun j => ((oddBeta k j : ℚ) : ℂ) := by
        rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, ↓reduceIte, zero_add, Fin.val_succ,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        rw [Fin.sum_univ_eq_sum_range (fun j => ((oddBeta k j : ℚ) : ℂ)) (2 * k + 2)]
      rw [hsum_beta, Finset.sum_range_succ]
      unfold oddModeShift; push_cast
      have hsum_eq : (Finset.range (2 * k + 1)).sum (fun j => ((oddAlpha k (j + 1) : ℚ) : ℂ)) =
          (Finset.range (2 * k + 1)).sum (fun j => ((oddBeta k j : ℚ) : ℂ)) :=
        Finset.sum_congr rfl fun j _ => by rw [oddBeta_eq_oddAlpha_succ]
      rw [hsum_eq]; ring
    have hγ0 : γ = 0 := by
      have h0 : mOddModeDiff k γ = 0 := by
        have h1 : mOddModeDiff k (Γ' - η) = γ := by
          rw [mOddModeDiff_sub, hEq]; abel
        rw [← h1, hmOddModeDiff_sq_zero]
      rw [hγ_eq, mOddModeDiff_smul, hd_top, smul_smul] at h0
      have hpt := congrArg (fun f : BidegForm (2 * k + 3) => f (Finset.univ, {f0})) h0
      simp only [Finsupp.smul_apply, Finsupp.zero_apply, mon_apply_self, smul_eq_mul, mul_one] at hpt
      have hμ0 : γ (Finset.univ, ∅) = 0 :=
        (mul_eq_zero.mp hpt).resolve_right (Rat.cast_ne_zero.mpr (oddBeta_ne_zero k (2 * k + 1)))
      rw [hγ_eq, hμ0, zero_smul]
    rw [hγ0, add_zero] at hEq
    -- (ii) `Z := extAlgMap (phiToThetaGen10M k) (Γ' - η)` is `mOddThetaDiff`-closed of degree `2k + 2`!
    set Z : BidegForm (2 * k + 3) := extAlgMap (phiToThetaGen10M k) (Γ' - η)
    have hdZ : mOddThetaDiff k Z = 0 := by
      rw [mOddThetaDiff_extAlgMap_phi, mOddModeDiff_sub, hEq, sub_self, extAlgMap_zero]
    have hZ_deg : IsTotDeg (2 * k + 2) Z :=
      isTotDeg_extAlgMap (isTotDeg_one_phiToThetaGen10M k) (isTotDeg_sub hΓ'_deg (by simpa using hη.isTotDeg))
    set N₂ : BidegForm (2 * k + 2) := extractFibBar0 k Z
    have hN₂_deg : IsTotDeg (2 * k + 1) N₂ := by
      unfold N₂ extractFibBar0; rw [Finsupp.sum]; apply isTotDeg_sum; intro p hp
      split_ifs with h0
      · apply isTotDeg_smul; apply isTotDeg_mon
        have hc1 : (Finset.univ.filter fun i : Fin (2 * k + 2) => i.succ ∈ p.1).card = p.1.card := by
          rw [← Finset.card_map (Fin.succEmb (2 * k + 2)), hsub_fib p.1 h0.1]
        have hfil_er : (Finset.univ.filter fun j : Fin (2 * k + 2) => j.succ ∈ p.2) =
            (Finset.univ.filter fun j : Fin (2 * k + 2) => j.succ ∈ p.2.erase f0) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          have hne : j.succ ≠ f0 := fun h => by have := congrArg Fin.val h; simp [f0] at this
          simp [hne]
        have hc2 : (Finset.univ.filter fun j : Fin (2 * k + 2) => j.succ ∈ p.2).card =
            (p.2.erase f0).card := by
          rw [hfil_er, ← Finset.card_map (Fin.succEmb (2 * k + 2)), hsub_fib _ (Finset.notMem_erase f0 p.2)]
        have htot := hZ_deg p hp
        have her := Finset.card_erase_of_mem h0.2
        have hpos : 1 ≤ p.2.card := Finset.one_le_card.mpr ⟨f0, h0.2⟩
        rw [hc1, hc2, her]; omega
      · exact isTotDeg_zero
    -- (iii) `bidegProj 0 (2k + 1) (oddThetaToPhiMap k N₂) = (-C) • mon ∅ K_target`
    have hN₂_proj : bidegProj 0 (2 * k + 1) (oddThetaToPhiMap k N₂) = (-C) • mon ∅ K_target := by
      have h0notKt : f0 ∉ K_target := by simp [K_target, f0]
      have htot_proj : bidegProj 0 (2 * k + 2) (extAlgMap (thetaGen10M k) Z) =
          (-C) • mon ∅ (insert f0 K_target) := by
        rw [extAlgMap_theta_phi_M, bidegProj_sub]
        have hη0 : bidegProj 0 (2 * k + 2) η = 0 := by
          ext b; rw [bidegProj_apply, Finsupp.zero_apply]; split_ifs with hb
          · by_contra hnz; have := (hη b (Finsupp.mem_support_iff.mpr hnz)).1; omega
          · rfl
        rw [hη0, sub_zero]
        have hΓ'_p : bidegProj 0 (2 * k + 2) Γ' = wedge (bidegProj 0 (2 * k + 1) Γ) (gen01 f0) := by
          dsimp only [Γ']
          have hsum := eq_sum_bidegProj_of_inHodgeFilt (inHodgeFilt_zero_iff.mpr hΓ_deg)
          conv_lhs => rw [hsum, wedge_sum_left, bidegProj_sum]
          rw [Finset.sum_eq_single 0]
          · simp only [Nat.sub_zero]
            exact bidegProj_of_isBideg (by simpa using isBideg_wedge (isBideg_bidegProj (p := 0) (q := 2 * k + 1) Γ) (isBideg_gen01 f0))
          · intro p _ hp0
            exact bidegProj_eq_zero_of_isBideg_ne (isBideg_wedge (isBideg_bidegProj Γ) (isBideg_gen01 f0))
              (Or.inl (by omega))
          · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩) h
        rw [hΓ'_p, hΓ_proj, wedge_smul_left,
            wedge_graded_comm (isTotDeg_mon (k := 2 * k + 1) (by simp [K_target_card])) (isTotDeg_gen01 f0),
            wedge_gen01_mon_of_notMem h0notKt, hpos0, Finset.card_empty]
        have hpow : (-1 : ℤ) ^ ((2 * k + 1) * 1) = -1 := by
          rw [mul_one, pow_succ, pow_mul]; norm_num
        rw [hpow]; simp [neg_smul]
      ext ⟨I, K⟩
      by_cases hI : I = ∅
      · subst hI
        by_cases h0K : f0 ∈ K
        · have hne : ((∅ : Finset (Fin (2 * k + 3))), K_target) ≠ (∅, K) :=
            fun h => h0notKt ((Prod.mk.inj h).2 ▸ h0K)
          rw [Finsupp.smul_apply, mon_apply, ite_eq_right hne, smul_zero, bidegProj_apply]
          split_ifs
          · by_contra hnz
            exact (hno0_oddThetaToPhi N₂ (∅, K) (Finsupp.mem_support_iff.mpr hnz)).2 h0K
          · rfl
        · have h1 := (hproj0_decomp Z (2 * k + 2) (insert f0 K)).2 (Finset.mem_insert_self f0 K) (by omega)
          rw [Finset.erase_insert h0K, show 2 * k + 2 - 1 = 2 * k + 1 by omega, htot_proj] at h1
          rw [← h1, Finsupp.smul_apply, Finsupp.smul_apply, mon_apply, mon_apply]
          have hiff : ((∅ : Finset (Fin (2 * k + 3))), insert f0 K_target) = (∅, insert f0 K) ↔
              ((∅ : Finset (Fin (2 * k + 3))), K_target) = (∅, K) := by
            constructor
            · intro h; have h2 := congrArg (fun X => X.erase f0) (Prod.mk.inj h).2
              rw [Finset.erase_insert h0notKt, Finset.erase_insert h0K] at h2; exact Prod.ext rfl h2
            · intro h; rw [(Prod.mk.inj h).2]
          by_cases hEq : ((∅ : Finset (Fin (2 * k + 3))), K_target) = (∅, K)
          · simp [hEq, hiff.mpr hEq]
          · simp [hEq, mt hiff.mp hEq]
      · have hne : (∅, K_target) ≠ (I, K) := fun h => hI (Prod.mk.inj h).1.symm
        rw [Finsupp.smul_apply, mon_apply, ite_eq_right hne, smul_zero, bidegProj_apply]
        have hIc : I.card ≠ 0 := fun h => hI (Finset.card_eq_zero.mp h)
        simp [hIc]
    -- (iv) `N₂ (oddFiberBasis k ε) = 0` for all `ε` from `(mOddThetaDiff k Z) (insert f0 pε.1, insert f0 pε.2) = 0`!
    have hN₂_noM : ∀ ε : Fin (2 * k + 1) → Bool, N₂ (oddFiberBasis k ε) = 0 := by
      intro ε
      set pε := liftFibBasis k (oddFiberBasis k ε)
      have h0not1 : f0 ∉ pε.1 := by
        simp only [pε, liftFibBasis, Finset.mem_map, succEmb_apply]
        rintro ⟨a, _, hEq⟩; have := congrArg Fin.val hEq; simp [f0] at this
      have h0not2 : f0 ∉ pε.2 := by
        simp only [pε, liftFibBasis, Finset.mem_map, succEmb_apply]
        rintro ⟨a, _, hEq⟩; have := congrArg Fin.val hEq; simp [f0] at this
      have hZ_zero : Z (pε.1, insert f0 pε.2) = 0 := by
        have hpt := congrArg (fun α : BidegForm (2 * k + 3) => α (insert f0 pε.1, insert f0 pε.2)) hdZ
        rw [Finsupp.zero_apply, form_eq_sum_mon Z, mOddThetaDiff_sum, Finsupp.finsetSum_apply] at hpt
        have hwt_ins1 : mThetaWeight2 k (insert f0 pε.1) pε.2 = 0 := by
          unfold mThetaWeight2
          rw [Finset.sum_insert h0not1]; simp only [f0, Fin.val_ofNat, Nat.zero_mod, ↓reduceIte, zero_add]
          exact (mThetaWeight_oddFiberBasis k ε).2
        have hwt_ins2 : mThetaWeight1 k pε.1 (insert f0 pε.2) = (oddDenomZ k ε : ℂ) := by
          unfold mThetaWeight1
          rw [Finset.sum_insert h0not2]; simp only [f0, Fin.val_ofNat, Nat.zero_mod, ↓reduceIte, zero_add]
          exact (mThetaWeight_oddFiberBasis k ε).1
        have hterm : ∀ q ∈ Z.support,
            mOddThetaDiff k (Z q • mon q.1 q.2) (insert f0 pε.1, insert f0 pε.2) =
            if q = (pε.1, insert f0 pε.2) then Z (pε.1, insert f0 pε.2) * (oddDenomZ k ε : ℂ) else 0 := by
          intro q _
          rw [mOddThetaDiff_smul, mOddThetaDiff_mon,
              Finsupp.smul_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
              smul_eq_mul, smul_eq_mul, smul_eq_mul]
          have h2z : mThetaWeight2 k q.1 q.2 * wedge (gen01 f0) (mon q.1 q.2) (insert f0 pε.1, insert f0 pε.2) = 0 := by
            by_cases h0q2 : f0 ∈ q.2
            · rw [wedge_gen01_mon_of_mem h0q2, Finsupp.zero_apply, mul_zero]
            · rw [wedge_gen01_mon_of_notMem h0q2, Finsupp.smul_apply, mon_apply]
              by_cases hEq : (q.1, insert f0 q.2) = (insert f0 pε.1, insert f0 pε.2)
              · have h1 := (Prod.mk.inj hEq).1
                have h2 := congrArg (fun X => X.erase f0) (Prod.mk.inj hEq).2
                rw [Finset.erase_insert h0q2, Finset.erase_insert h0not2] at h2
                rw [h1, h2, hwt_ins1, zero_mul]
              · simp [hEq]
          rw [h2z, add_zero]
          by_cases h0q1 : f0 ∈ q.1
          · rw [wedge_gen10_mon_of_mem h0q1, Finsupp.zero_apply, mul_zero, mul_zero]
            have hne : q ≠ (pε.1, insert f0 pε.2) := fun hq => h0not1 ((Prod.mk.inj hq).1 ▸ h0q1)
            simp [hne]
          · rw [wedge_gen10_mon_of_notMem h0q1, hpos0, pow_zero, Int.cast_one, one_smul, mon_apply]
            by_cases hq : q = (pε.1, insert f0 pε.2)
            · subst hq; simp [hwt_ins2]
            · have hne : ¬ (insert f0 q.1, q.2) = (insert f0 pε.1, insert f0 pε.2) := fun hEq => hq (by
                have h2 := (Prod.mk.inj hEq).2
                have h1 := congrArg (fun X => X.erase f0) (Prod.mk.inj hEq).1
                rw [Finset.erase_insert h0q1, Finset.erase_insert h0not1] at h1
                exact Prod.ext h1 h2)
              simp [hq, hne]
        rw [Finset.sum_congr rfl hterm] at hpt
        by_cases hmem : (pε.1, insert f0 pε.2) ∈ Z.support
        · rw [Finset.sum_ite_eq' Z.support (pε.1, insert f0 pε.2)] at hpt
          simp only [hmem, ↓reduceIte] at hpt
          exact (mul_eq_zero.mp hpt).resolve_right (Int.cast_ne_zero.mpr (oddDenomZ_ne_zero k ε))
        · exact Finsupp.notMem_support_iff.mp hmem
      unfold N₂ extractFibBar0; rw [Finsupp.sum, Finsupp.finsetSum_apply]
      have hfil_er : ∀ S : Finset (Fin (2 * k + 3)),
          (Finset.univ.filter fun j : Fin (2 * k + 2) => j.succ ∈ S) =
          (Finset.univ.filter fun j : Fin (2 * k + 2) => j.succ ∈ S.erase f0) := fun S => by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        have hne : j.succ ≠ f0 := fun h => by have := congrArg Fin.val h; simp [f0] at this
        simp [hne]
      by_cases hmem : (pε.1, insert f0 pε.2) ∈ Z.support
      · rw [Finset.sum_eq_single (pε.1, insert f0 pε.2)]
        · dsimp only
          have hcond : Fin.ofNat (2 * k + 3) 0 ∉ pε.1 ∧ Fin.ofNat (2 * k + 3) 0 ∈ insert f0 pε.2 :=
            ⟨h0not1, Finset.mem_insert_self f0 pε.2⟩
          rw [ite_eq_left hcond, Finsupp.smul_apply, hfil_er (insert f0 pε.2), Finset.erase_insert h0not2]
          have hf1 : (Finset.univ.filter fun i : Fin (2 * k + 2) => i.succ ∈ pε.1) = (oddFiberBasis k ε).1 := by
            ext i; simp [pε, liftFibBasis]
          have hf2 : (Finset.univ.filter fun j : Fin (2 * k + 2) => j.succ ∈ pε.2) = (oddFiberBasis k ε).2 := by
            ext j; simp [pε, liftFibBasis]
          rw [hf1, hf2, mon_apply_self, smul_eq_mul, mul_one, hZ_zero, zero_mul]
        · intro q _ hq; split_ifs with h0
          · rw [hfil_er q.2, Finsupp.smul_apply, mon_apply]
            have hne : ¬ (Finset.univ.filter fun i : Fin (2 * k + 2) => i.succ ∈ q.1,
                Finset.univ.filter fun j : Fin (2 * k + 2) => j.succ ∈ q.2.erase f0) =
                oddFiberBasis k ε := fun hEq => hq (by
              have h1 := congrArg (Finset.map (Fin.succEmb (2 * k + 2))) (Prod.mk.inj hEq).1
              have h2 := congrArg (Finset.map (Fin.succEmb (2 * k + 2))) (Prod.mk.inj hEq).2
              rw [hsub_fib q.1 h0.1] at h1
              rw [hsub_fib (q.2.erase f0) (Finset.notMem_erase f0 q.2)] at h2
              have h2' : q.2 = insert f0 pε.2 := by
                rw [← Finset.insert_erase h0.2, h2]; rfl
              exact Prod.ext h1 h2')
            simp only [hne, ↓reduceIte, smul_zero]
          · simp
        · intro h; exact absurd hmem h
      · apply Finset.sum_eq_zero; intro q hq
        split_ifs with h0
        · rw [hfil_er q.2, Finsupp.smul_apply, mon_apply]
          have hne : ¬ (Finset.univ.filter fun i : Fin (2 * k + 2) => i.succ ∈ q.1,
              Finset.univ.filter fun j : Fin (2 * k + 2) => j.succ ∈ q.2.erase f0) =
              oddFiberBasis k ε := fun hEq => hmem (by
            have h1 := congrArg (Finset.map (Fin.succEmb (2 * k + 2))) (Prod.mk.inj hEq).1
            have h2 := congrArg (Finset.map (Fin.succEmb (2 * k + 2))) (Prod.mk.inj hEq).2
            rw [hsub_fib q.1 h0.1] at h1
            rw [hsub_fib (q.2.erase f0) (Finset.notMem_erase f0 q.2)] at h2
            have h2' : q.2 = insert f0 pε.2 := by rw [← Finset.insert_erase h0.2, h2]; rfl
            exact (Prod.ext h1 h2' : q = (pε.1, insert f0 pε.2)) ▸ hq)
          simp only [hne, ↓reduceIte, smul_zero]
        · simp
    exact hC_nz (neg_eq_zero.mp (lem_5_1_exact_support_proof k N₂ (-C) hN₂_deg hN₂_proj hN₂_noM))

end StelzigBetti
end
