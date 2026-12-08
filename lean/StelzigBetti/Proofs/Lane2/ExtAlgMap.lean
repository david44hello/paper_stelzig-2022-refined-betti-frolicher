/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import StelzigBetti.Proofs.Core.ExteriorAlgebraProps

/-!
# Exterior-Algebra Homomorphisms `extAlgMap` on `BidegForm n`

Shared helper module for Lane 2 (`Thm5AllRBounds`, `Thm3OddExtremal`, `Thm6Obstructions`):
given any degree-`1` generator assignment `f : Fin n → BidegForm n`, defines the unique
conjugation-equivariant exterior-algebra homomorphism `extAlgMap f : BidegForm n → BidegForm n`
sending `gen10 i ↦ f i` and `gen01 i ↦ conjForm (f i)`, and proves linearity, multiplicativity,
conjugation equivariance, composition, and DGA morphism laws.
-/

@[expose] public section

namespace StelzigBetti

lemma isBideg_gen10 {n : ℕ} (i : Fin n) : IsBideg 1 0 (gen10 i) :=
  isBideg_mon (by simp) rfl

lemma isBideg_gen01 {n : ℕ} (i : Fin n) : IsBideg 0 1 (gen01 i) :=
  isBideg_mon rfl (by simp)

lemma isTotDeg_gen10 {n : ℕ} (i : Fin n) : IsTotDeg 1 (gen10 i) :=
  (isBideg_gen10 i).isTotDeg

lemma isTotDeg_gen01 {n : ℕ} (i : Fin n) : IsTotDeg 1 (gen01 i) :=
  (isBideg_gen01 i).isTotDeg

/-- Ordered wedge product of a list of `1`-forms. -/
noncomputable def wedgeList {n : ℕ} (l : List (BidegForm n)) : BidegForm n :=
  l.foldr wedge (oneForm n)

lemma wedgeList_nil {n : ℕ} : wedgeList ([] : List (BidegForm n)) = oneForm n := rfl

lemma wedgeList_cons {n : ℕ} (a : BidegForm n) (l : List (BidegForm n)) :
    wedgeList (a :: l) = wedge a (wedgeList l) := rfl

lemma isTotDeg_wedgeList {n : ℕ} (l : List (BidegForm n)) (hl : ∀ x ∈ l, IsTotDeg 1 x) :
    IsTotDeg l.length (wedgeList l) := by
  induction l with
  | nil => exact isTotDeg_mon rfl
  | cons a l ih =>
    rw [wedgeList_cons, List.length_cons, Nat.add_comm]
    exact isTotDeg_wedge (hl a List.mem_cons_self)
      (ih fun x hx => hl x (List.mem_cons_of_mem a hx))

/-- Wedge product over a sorted sublist of `List.finRange n` matching `I : Finset (Fin n)`. -/
noncomputable def orderedWedge {n : ℕ} (f : Fin n → BidegForm n) (I : Finset (Fin n)) :
    BidegForm n :=
  wedgeList (((List.finRange n).filter fun i => i ∈ I).map f)

lemma orderedWedge_empty {n : ℕ} (f : Fin n → BidegForm n) :
    orderedWedge f ∅ = oneForm n := by
  unfold orderedWedge
  have h : (List.finRange n).filter (fun i => i ∈ (∅ : Finset (Fin n))) = [] := by simp
  rw [h]; rfl

lemma orderedWedge_singleton {n : ℕ} (f : Fin n → BidegForm n) (a : Fin n) :
    orderedWedge f {a} = f a := by
  unfold orderedWedge
  have h : (List.finRange n).filter (fun i => i ∈ ({a} : Finset (Fin n))) = [a] := by
    have hnd : ((List.finRange n).filter (fun i => i ∈ ({a} : Finset (Fin n)))).Nodup :=
      (List.nodup_finRange n).filter _
    have hmem : ∀ x : Fin n, x ∈ (List.finRange n).filter (fun i => i ∈ ({a} : Finset (Fin n))) ↔ x = a := by
      intro x; simp
    cases hl : (List.finRange n).filter (fun i => i ∈ ({a} : Finset (Fin n))) with
    | nil =>
      have := (hmem a).mpr rfl
      rw [hl] at this; simp at this
    | cons x xs =>
      have hx : x = a := (hmem x).mp (by rw [hl]; exact List.mem_cons_self)
      subst hx
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hy : y = x := (hmem y).mp (by rw [hl]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hl] at hnd
        have := (List.nodup_cons.mp hnd).1
        exact absurd (hy ▸ List.mem_cons_self) this
  rw [h]; simp [wedgeList, wedge_one_right]

lemma filter_finRange_length {n : ℕ} (I : Finset (Fin n)) :
    ((List.finRange n).filter fun i => i ∈ I).length = I.card := by
  have hnd : ((List.finRange n).filter fun i => i ∈ I).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext x; simp

lemma isTotDeg_orderedWedge {n : ℕ} {f : Fin n → BidegForm n} (hf : ∀ i, IsTotDeg 1 (f i))
    (I : Finset (Fin n)) : IsTotDeg I.card (orderedWedge f I) := by
  unfold orderedWedge
  have h := isTotDeg_wedgeList (((List.finRange n).filter fun i => i ∈ I).map f) (by
    intro x hx; rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; exact hf i)
  rwa [List.length_map, filter_finRange_length] at h

private lemma eq_of_pairwise_lt {α : Type*} [LinearOrder α] :
    ∀ (l₁ l₂ : List α), l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ hiff
    cases l₂ with
    | nil => rfl
    | cons y ys => exact absurd ((hiff y).mpr List.mem_cons_self) (by simp)
  | cons x xs ih =>
    intro l₂ h1 h2 hiff
    cases l₂ with
    | nil => exact absurd ((hiff x).mp List.mem_cons_self) (by simp)
    | cons y ys =>
      have hxy : x = y := by
        have hx2 := (hiff x).mp List.mem_cons_self
        have hy1 := (hiff y).mpr List.mem_cons_self
        rcases List.mem_cons.mp hx2 with rfl | hxys
        · rfl
        · rcases List.mem_cons.mp hy1 with rfl | hyxs
          · rfl
          · have hlt1 : y < x := (List.pairwise_cons.mp h2).1 x hxys
            have hlt2 : x < y := (List.pairwise_cons.mp h1).1 y hyxs
            exact absurd (lt_trans hlt1 hlt2) (lt_irrefl y)
      subst hxy
      congr 1
      apply ih ys (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2
      intro z
      have hxz1 : x ∉ xs := fun h => lt_irrefl x ((List.pairwise_cons.mp h1).1 x h)
      have hxz2 : x ∉ ys := fun h => lt_irrefl x ((List.pairwise_cons.mp h2).1 x h)
      constructor
      · intro hz
        have hne : z ≠ x := fun h => hxz1 (h ▸ hz)
        exact (List.mem_cons.mp ((hiff z).mp (List.mem_cons_of_mem x hz))).resolve_left hne
      · intro hz
        have hne : z ≠ x := fun h => hxz2 (h ▸ hz)
        exact (List.mem_cons.mp ((hiff z).mpr (List.mem_cons_of_mem x hz))).resolve_left hne

/-- Key insertion lemma: wedging `f a` on the left of `orderedWedge f I` gives `0` if `a ∈ I`
and `(-1)^(posIn a I) • orderedWedge f (insert a I)` if `a ∉ I`. -/
lemma wedge_orderedWedge_insert {n : ℕ} {f : Fin n → BidegForm n} (hf : ∀ i, IsTotDeg 1 (f i))
    (a : Fin n) (I : Finset (Fin n)) :
    wedge (f a) (orderedWedge f I) =
      if a ∈ I then 0 else (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) • orderedWedge f (insert a I) := by
  have hlist : ∀ (l : List (Fin n)), l.Pairwise (· < ·) →
      ∀ (a : Fin n),
        (a ∈ l → wedge (f a) (wedgeList (l.map f)) = 0) ∧
        (a ∉ l →
          ∀ (l' : List (Fin n)), l'.Pairwise (· < ·) →
            (∀ x, x ∈ l' ↔ x = a ∨ x ∈ l) →
            wedge (f a) (wedgeList (l.map f)) =
              (((-1 : ℤ) ^ (l.filter (· < a)).length : ℤ) : ℂ) • wedgeList (l'.map f)) := by
    intro l
    induction l with
    | nil =>
      intro _ a
      refine ⟨fun h => by simp at h, fun _ l' hl' hiff => ?_⟩
      have hl'eq : l' = [a] := eq_of_pairwise_lt l' [a] hl' (by simp) (fun x => by simpa using hiff x)
      subst hl'eq
      simp [wedgeList, wedge_one_right]
    | cons x xs ih =>
      intro hpw a
      have hxs : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      have hxlt : ∀ y ∈ xs, x < y := (List.pairwise_cons.mp hpw).1
      constructor
      · intro hamem
        rw [List.map_cons, wedgeList_cons]
        rcases List.mem_cons.mp hamem with rfl | haxs
        · rw [← wedge_assoc, wedge_self_of_odd (hf a) ⟨0, rfl⟩, wedge_zero_left]
        · rw [← wedge_assoc, wedge_graded_comm (hf a) (hf x), wedge_smul_left, wedge_assoc,
              (ih hxs a).1 haxs, wedge_zero_right, smul_zero]
      · intro hanot l' hl' hiff
        have hax_ne : a ≠ x := fun h => hanot (by simp [h])
        rcases lt_or_gt_of_ne hax_ne with hax | hxa
        · have hfil : ((x :: xs).filter (· < a)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro y hy
            simp only [decide_eq_true_eq]
            rcases List.mem_cons.mp hy with rfl | hyxs
            · exact not_lt_of_gt hax
            · exact not_lt_of_gt (lt_trans hax (hxlt y hyxs))
          have hl'eq : l' = a :: x :: xs := by
            have hpw2 : (a :: x :: xs).Pairwise (· < ·) := by
              rw [List.pairwise_cons]
              refine ⟨fun y hy => ?_, hpw⟩
              rcases List.mem_cons.mp hy with rfl | hyxs
              · exact hax
              · exact lt_trans hax (hxlt y hyxs)
            exact eq_of_pairwise_lt l' (a :: x :: xs) hl' hpw2 (fun y => by
              simpa [List.mem_cons] using hiff y)
          rw [hfil, hl'eq]; simp [wedgeList]
        · have hhead : ∃ ys, l' = x :: ys := by
            cases l' with
            | nil => have := (hiff x).mpr (Or.inr List.mem_cons_self); simp at this
            | cons z zs =>
              have hz : z = x := by
                have hzmem := (hiff z).mp List.mem_cons_self
                rcases hzmem with hza | hzxs
                · exfalso
                  subst hza
                  have hxmem := (hiff x).mpr (Or.inr List.mem_cons_self)
                  rcases List.mem_cons.mp hxmem with hxz | hxzs
                  · exact hax_ne hxz.symm
                  · exact absurd ((List.pairwise_cons.mp hl').1 x hxzs) (not_lt_of_gt hxa)
                · rcases List.mem_cons.mp hzxs with rfl | hzxs'
                  · rfl
                  · exfalso
                    have hxmem := (hiff x).mpr (Or.inr List.mem_cons_self)
                    rcases List.mem_cons.mp hxmem with hxz | hxzs
                    · exact ne_of_lt (hxlt z hzxs') hxz
                    · exact absurd (lt_trans (hxlt z hzxs') ((List.pairwise_cons.mp hl').1 x hxzs))
                        (lt_irrefl x)
              exact ⟨zs, hz ▸ rfl⟩
          obtain ⟨ys, rfl⟩ := hhead
          have hys_pw : ys.Pairwise (· < ·) := (List.pairwise_cons.mp hl').2
          have hys_iff : ∀ y, y ∈ ys ↔ y = a ∨ y ∈ xs := by
            intro y
            have hx_not_ys : x ∉ ys := fun h => lt_irrefl x ((List.pairwise_cons.mp hl').1 x h)
            constructor
            · intro hy
              have h1 := (hiff y).mp (List.mem_cons_of_mem x hy)
              rcases h1 with hya | h2
              · exact Or.inl hya
              · rcases List.mem_cons.mp h2 with hyx | h3
                · exact absurd (hyx ▸ hy) hx_not_ys
                · exact Or.inr h3
            · intro h; rcases h with hya | hy
              · subst hya
                have h1 := (hiff y).mpr (Or.inl rfl)
                exact (List.mem_cons.mp h1).resolve_left hax_ne
              · have h1 := (hiff y).mpr (Or.inr (List.mem_cons_of_mem x hy))
                exact (List.mem_cons.mp h1).resolve_left (ne_of_gt (hxlt y hy))
          have hanot_xs : a ∉ xs := fun h => hanot (List.mem_cons_of_mem x h)
          have hfil : ((x :: xs).filter (· < a)).length = (xs.filter (· < a)).length + 1 := by
            rw [List.filter_cons_of_pos (by simp [hxa]), List.length_cons]
          rw [hfil, List.map_cons, List.map_cons, wedgeList_cons, wedgeList_cons,
              ← wedge_assoc, wedge_graded_comm (hf a) (hf x), wedge_smul_left, wedge_assoc,
              (ih hxs a).2 hanot_xs ys hys_pw hys_iff, wedge_smul_right, smul_smul]
          congr 1; norm_cast; rw [pow_succ]; ring
  have hpw_range : (List.finRange n).Pairwise (· < ·) := List.pairwise_lt_finRange n
  have hpwI : ((List.finRange n).filter fun i => i ∈ I).Pairwise (· < ·) := hpw_range.filter _
  unfold orderedWedge
  split_ifs with haI
  · exact (hlist _ hpwI a).1 (List.mem_filter.mpr ⟨List.mem_finRange a, by simp [haI]⟩)
  · have hanot : a ∉ (List.finRange n).filter (fun i => i ∈ I) := by simp [haI]
    have hpwIns : ((List.finRange n).filter fun i => i ∈ insert a I).Pairwise (· < ·) :=
      hpw_range.filter _
    have hiff : ∀ x, x ∈ (List.finRange n).filter (fun i => i ∈ insert a I) ↔
        x = a ∨ x ∈ (List.finRange n).filter (fun i => i ∈ I) := by
      intro x; simp
    have hres := (hlist _ hpwI a).2 hanot _ hpwIns hiff
    have hpos : (((List.finRange n).filter fun i => i ∈ I).filter (· < a)).length = posIn a I := by
      unfold posIn
      rw [List.filter_filter]
      have hnd : ((List.finRange n).filter fun i => decide (i < a) && decide (i ∈ I)).Nodup :=
        (List.nodup_finRange n).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext x; simp [and_comm]
    rwa [hpos] at hres

/-- Canonical exterior-algebra homomorphism `extAlgMap f : BidegForm n → BidegForm n`
sending `gen10 i ↦ f i` and `gen01 i ↦ conjForm (f i)`. -/
noncomputable def extAlgMap {n : ℕ} (f : Fin n → BidegForm n) (α : BidegForm n) : BidegForm n :=
  α.sum fun p c => c • wedge (orderedWedge f p.1) (orderedWedge (fun j => conjForm (f j)) p.2)

lemma extAlgMap_zero {n : ℕ} (f : Fin n → BidegForm n) : extAlgMap f 0 = 0 := by
  simp [extAlgMap]

lemma extAlgMap_add {n : ℕ} (f : Fin n → BidegForm n) (α β : BidegForm n) :
    extAlgMap f (α + β) = extAlgMap f α + extAlgMap f β := by
  unfold extAlgMap
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂; rw [add_smul]

lemma extAlgMap_smul {n : ℕ} (f : Fin n → BidegForm n) (c : ℂ) (α : BidegForm n) :
    extAlgMap f (c • α) = c • extAlgMap f α := by
  unfold extAlgMap
  rw [Finsupp.sum_smul_index']
  · rw [Finsupp.smul_sum]
    apply Finset.sum_congr rfl; intro p _
    dsimp only; rw [smul_eq_mul, mul_smul]
  · intro p; simp

lemma extAlgMap_neg {n : ℕ} (f : Fin n → BidegForm n) (α : BidegForm n) :
    extAlgMap f (-α) = -extAlgMap f α := by
  rw [← neg_one_smul ℂ α, extAlgMap_smul, neg_one_smul]

lemma extAlgMap_sub {n : ℕ} (f : Fin n → BidegForm n) (α β : BidegForm n) :
    extAlgMap f (α - β) = extAlgMap f α - extAlgMap f β := by
  rw [sub_eq_add_neg, extAlgMap_add, extAlgMap_neg, ← sub_eq_add_neg]

lemma extAlgMap_sum {n : ℕ} {ι : Type*} (f : Fin n → BidegForm n)
    (s : Finset ι) (g : ι → BidegForm n) :
    extAlgMap f (s.sum g) = s.sum fun i => extAlgMap f (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [extAlgMap_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, extAlgMap_add, ih]

lemma extAlgMap_mon {n : ℕ} (f : Fin n → BidegForm n) (I K : Finset (Fin n)) :
    extAlgMap f (mon I K) =
      wedge (orderedWedge f I) (orderedWedge (fun j => conjForm (f j)) K) := by
  unfold extAlgMap mon
  rw [Finsupp.sum_single_index (by simp)]; simp

lemma extAlgMap_one {n : ℕ} (f : Fin n → BidegForm n) :
    extAlgMap f (oneForm n) = oneForm n := by
  rw [oneForm, extAlgMap_mon, orderedWedge_empty, orderedWedge_empty, wedge_one_left]; rfl

lemma extAlgMap_gen10 {n : ℕ} (f : Fin n → BidegForm n) (i : Fin n) :
    extAlgMap f (gen10 i) = f i := by
  rw [gen10, extAlgMap_mon, orderedWedge_singleton, orderedWedge_empty, wedge_one_right]

lemma extAlgMap_gen01 {n : ℕ} (f : Fin n → BidegForm n) (i : Fin n) :
    extAlgMap f (gen01 i) = conjForm (f i) := by
  rw [gen01, extAlgMap_mon, orderedWedge_empty, orderedWedge_singleton, wedge_one_left]

lemma isTotDeg_extAlgMap {n k : ℕ} {f : Fin n → BidegForm n} (hf : ∀ i, IsTotDeg 1 (f i))
    {α : BidegForm n} (hα : IsTotDeg k α) : IsTotDeg k (extAlgMap f α) := by
  rw [form_eq_sum_mon α, extAlgMap_sum]
  apply isTotDeg_sum; intro p hp
  rw [extAlgMap_smul, extAlgMap_mon]
  apply isTotDeg_smul
  have h := isTotDeg_wedge (isTotDeg_orderedWedge hf p.1)
    (isTotDeg_orderedWedge (fun j => isTotDeg_conjForm (hf j)) p.2)
  rwa [hα p hp] at h

lemma extAlgMap_wedge_gen10_mon {n : ℕ} {f : Fin n → BidegForm n} (hf : ∀ i, IsTotDeg 1 (f i))
    (a : Fin n) (I K : Finset (Fin n)) :
    extAlgMap f (wedge (gen10 a) (mon I K)) = wedge (f a) (extAlgMap f (mon I K)) := by
  by_cases ha : a ∈ I
  · rw [wedge_gen10_mon_of_mem ha, extAlgMap_zero, extAlgMap_mon, ← wedge_assoc,
        wedge_orderedWedge_insert hf a I]
    simp only [ha, ↓reduceIte, wedge_zero_left]
  · rw [wedge_gen10_mon_of_notMem ha, extAlgMap_smul, extAlgMap_mon, extAlgMap_mon,
        ← wedge_assoc, wedge_orderedWedge_insert hf a I]
    simp only [ha, ↓reduceIte, wedge_smul_left]

lemma extAlgMap_wedge_gen01_mon {n : ℕ} {f : Fin n → BidegForm n} (hf : ∀ i, IsTotDeg 1 (f i))
    (b : Fin n) (I K : Finset (Fin n)) :
    extAlgMap f (wedge (gen01 b) (mon I K)) = wedge (conjForm (f b)) (extAlgMap f (mon I K)) := by
  have hfc : ∀ j, IsTotDeg 1 (conjForm (f j)) := fun j => isTotDeg_conjForm (hf j)
  have hcomm : wedge (conjForm (f b)) (orderedWedge f I) =
      (((-1 : ℤ) ^ I.card : ℤ) : ℂ) • wedge (orderedWedge f I) (conjForm (f b)) := by
    have := wedge_graded_comm (hfc b) (isTotDeg_orderedWedge hf I)
    simpa [one_mul] using this
  by_cases hb : b ∈ K
  · rw [wedge_gen01_mon_of_mem hb, extAlgMap_zero, extAlgMap_mon, ← wedge_assoc,
        hcomm, wedge_smul_left, wedge_assoc, wedge_orderedWedge_insert hfc b K]
    simp only [hb, ↓reduceIte, wedge_zero_right, smul_zero]
  · rw [wedge_gen01_mon_of_notMem hb, extAlgMap_smul, extAlgMap_mon, extAlgMap_mon,
        ← wedge_assoc, hcomm, wedge_smul_left, wedge_assoc, wedge_orderedWedge_insert hfc b K]
    simp only [hb, ↓reduceIte, wedge_smul_right, smul_smul]
    congr 1; norm_cast; rw [pow_add]

lemma extAlgMap_wedge {n : ℕ} {f : Fin n → BidegForm n} (hf : ∀ i, IsTotDeg 1 (f i))
    (α β : BidegForm n) :
    extAlgMap f (wedge α β) = wedge (extAlgMap f α) (extAlgMap f β) := by
  have hmon : ∀ (m : ℕ) (I K I₂ K₂ : Finset (Fin n)), I.card + K.card = m →
      extAlgMap f (wedge (mon I K) (mon I₂ K₂)) =
        wedge (extAlgMap f (mon I K)) (extAlgMap f (mon I₂ K₂)) := by
    intro m
    induction m with
    | zero =>
      intro I K I₂ K₂ h0
      have hI : I = ∅ := Finset.card_eq_zero.mp (by omega)
      have hK : K = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hI; subst hK
      rw [← oneForm, wedge_one_left, extAlgMap_one, wedge_one_left]
    | succ m ih =>
      intro I K I₂ K₂ hcard
      by_cases hI : I.Nonempty
      · obtain ⟨a, ha⟩ := hI
        have hfact : mon I K = (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) • wedge (gen10 a) (mon (I.erase a) K) := by
          rw [wedge_gen10_mon_of_notMem (Finset.notMem_erase a I), posIn_erase_self,
              Finset.insert_erase ha, smul_smul]
          have hsq : (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) = 1 := by
            norm_cast; exact neg_one_pow_mul_self_int _
          rw [hsq, one_smul]
        have hstep : (I.erase a).card + K.card = m := by
          rw [Finset.card_erase_of_mem ha]; have := Finset.card_pos.mpr ⟨a, ha⟩; omega
        rw [hfact, wedge_smul_left, extAlgMap_smul, extAlgMap_smul, wedge_smul_left]; congr 1
        rw [wedge_assoc, extAlgMap_wedge_gen10_mon hf a (I.erase a) K, wedge_assoc]
        have hgen10 : ∀ γ : BidegForm n,
            extAlgMap f (wedge (gen10 a) γ) = wedge (f a) (extAlgMap f γ) := by
          intro γ
          conv_lhs => rw [form_eq_sum_mon γ, wedge_sum_right, extAlgMap_sum]
          conv_rhs => rw [form_eq_sum_mon γ, extAlgMap_sum, wedge_sum_right]
          apply Finset.sum_congr rfl; intro p _
          rw [wedge_smul_right, extAlgMap_smul, extAlgMap_smul, wedge_smul_right,
              extAlgMap_wedge_gen10_mon hf]
        rw [hgen10, ih (I.erase a) K I₂ K₂ hstep]
      · have hI0 : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
        subst hI0
        have hK : K.Nonempty := Finset.card_pos.mp (by simp at hcard; omega)
        obtain ⟨b, hb⟩ := hK
        have hfact : mon ∅ K = (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) • wedge (gen01 b) (mon ∅ (K.erase b)) := by
          rw [wedge_gen01_mon_of_notMem (Finset.notMem_erase b K), posIn_erase_self,
              Finset.insert_erase hb, smul_smul]
          simp only [Finset.card_empty, zero_add]
          have hsq : (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) = 1 := by
            norm_cast; exact neg_one_pow_mul_self_int _
          rw [hsq, one_smul]
        have hstep : (∅ : Finset (Fin n)).card + (K.erase b).card = m := by
          rw [Finset.card_erase_of_mem hb]; simp at hcard ⊢; omega
        rw [hfact, wedge_smul_left, extAlgMap_smul, extAlgMap_smul, wedge_smul_left]; congr 1
        rw [wedge_assoc, extAlgMap_wedge_gen01_mon hf b ∅ (K.erase b), wedge_assoc]
        have hgen01 : ∀ γ : BidegForm n,
            extAlgMap f (wedge (gen01 b) γ) = wedge (conjForm (f b)) (extAlgMap f γ) := by
          intro γ
          conv_lhs => rw [form_eq_sum_mon γ, wedge_sum_right, extAlgMap_sum]
          conv_rhs => rw [form_eq_sum_mon γ, extAlgMap_sum, wedge_sum_right]
          apply Finset.sum_congr rfl; intro p _
          rw [wedge_smul_right, extAlgMap_smul, extAlgMap_smul, wedge_smul_right,
              extAlgMap_wedge_gen01_mon hf]
        rw [hgen01, ih ∅ (K.erase b) I₂ K₂ hstep]
  conv_lhs => rw [form_eq_sum_mon α, wedge_sum_left, extAlgMap_sum]
  conv_rhs => rw [form_eq_sum_mon α, extAlgMap_sum, wedge_sum_left]
  apply Finset.sum_congr rfl; intro p _
  rw [wedge_smul_left, extAlgMap_smul, extAlgMap_smul, wedge_smul_left]; congr 1
  conv_lhs => rw [form_eq_sum_mon β, wedge_sum_right, extAlgMap_sum]
  conv_rhs => rw [form_eq_sum_mon β, extAlgMap_sum, wedge_sum_right]
  apply Finset.sum_congr rfl; intro q _
  rw [wedge_smul_right, extAlgMap_smul, extAlgMap_smul, wedge_smul_right]; congr 1
  exact hmon (p.1.card + p.2.card) p.1 p.2 q.1 q.2 rfl

lemma extAlgMap_conjForm {n : ℕ} {f : Fin n → BidegForm n} (hf : ∀ i, IsTotDeg 1 (f i))
    (α : BidegForm n) :
    extAlgMap f (conjForm α) = conjForm (extAlgMap f α) := by
  have hwl : ∀ l : List (BidegForm n), conjForm (wedgeList l) = wedgeList (l.map conjForm) := by
    intro l
    induction l with
    | nil => exact conjForm_one
    | cons a l ih => rw [List.map_cons, wedgeList_cons, wedgeList_cons, conjForm_wedge, ih]
  conv_lhs => rw [form_eq_sum_mon α, conjForm_sum, extAlgMap_sum]
  conv_rhs => rw [form_eq_sum_mon α, extAlgMap_sum, conjForm_sum]
  apply Finset.sum_congr rfl; intro p _
  rw [conjForm_smul, extAlgMap_smul, extAlgMap_smul, conjForm_smul]; congr 1
  rw [conjForm_mon, extAlgMap_smul, extAlgMap_mon, extAlgMap_mon, conjForm_wedge]
  have h1 : conjForm (orderedWedge f p.1) = orderedWedge (fun j => conjForm (f j)) p.1 := by
    unfold orderedWedge; rw [hwl, List.map_map]; rfl
  have h2 : conjForm (orderedWedge (fun j => conjForm (f j)) p.2) = orderedWedge f p.2 := by
    unfold orderedWedge; rw [hwl, List.map_map]
    congr 1; apply List.map_congr_left; intro j _; exact conjForm_invol (f j)
  rw [h1, h2]
  exact (wedge_graded_comm (isTotDeg_orderedWedge (fun j => isTotDeg_conjForm (hf j)) p.1)
    (isTotDeg_orderedWedge hf p.2)).symm

lemma extAlgMap_comp {n : ℕ} {f g : Fin n → BidegForm n}
    (hf : ∀ i, IsTotDeg 1 (f i)) (α : BidegForm n) :
    extAlgMap f (extAlgMap g α) = extAlgMap (fun i => extAlgMap f (g i)) α := by
  have hwl : ∀ l : List (BidegForm n),
      extAlgMap f (wedgeList l) = wedgeList (l.map (extAlgMap f)) := by
    intro l
    induction l with
    | nil => exact extAlgMap_one f
    | cons a l ih => rw [List.map_cons, wedgeList_cons, wedgeList_cons, extAlgMap_wedge hf, ih]
  conv_lhs => rw [form_eq_sum_mon α, extAlgMap_sum, extAlgMap_sum]
  conv_rhs => rw [form_eq_sum_mon α, extAlgMap_sum]
  apply Finset.sum_congr rfl; intro p _
  rw [extAlgMap_smul, extAlgMap_smul, extAlgMap_smul]; congr 1
  rw [extAlgMap_mon, extAlgMap_mon, extAlgMap_wedge hf]
  congr 1
  · unfold orderedWedge; rw [hwl, List.map_map]; rfl
  · unfold orderedWedge; rw [hwl, List.map_map]
    congr 1; apply List.map_congr_left; intro j _; exact extAlgMap_conjForm hf (g j)

lemma extAlgMap_id {n : ℕ} (α : BidegForm n) : extAlgMap gen10 α = α := by
  have hmon : ∀ (m : ℕ) (I K : Finset (Fin n)), I.card + K.card = m →
      extAlgMap gen10 (mon I K) = mon I K := by
    intro m
    induction m with
    | zero =>
      intro I K h0
      have hI : I = ∅ := Finset.card_eq_zero.mp (by omega)
      have hK : K = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hI; subst hK; exact extAlgMap_one gen10
    | succ m ih =>
      intro I K hcard
      by_cases hI : I.Nonempty
      · obtain ⟨a, ha⟩ := hI
        have hfact : mon I K = (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) • wedge (gen10 a) (mon (I.erase a) K) := by
          rw [wedge_gen10_mon_of_notMem (Finset.notMem_erase a I), posIn_erase_self,
              Finset.insert_erase ha, smul_smul]
          have hsq : (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) = 1 := by
            norm_cast; exact neg_one_pow_mul_self_int _
          rw [hsq, one_smul]
        have hstep : (I.erase a).card + K.card = m := by
          rw [Finset.card_erase_of_mem ha]; have := Finset.card_pos.mpr ⟨a, ha⟩; omega
        conv_lhs => rw [hfact, extAlgMap_smul, extAlgMap_wedge_gen10_mon isTotDeg_gen10,
          ih (I.erase a) K hstep]
        rw [← hfact]
      · have hI0 : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI; subst hI0
        have hK : K.Nonempty := Finset.card_pos.mp (by simp at hcard; omega)
        obtain ⟨b, hb⟩ := hK
        have hfact : mon ∅ K = (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) • wedge (gen01 b) (mon ∅ (K.erase b)) := by
          rw [wedge_gen01_mon_of_notMem (Finset.notMem_erase b K), posIn_erase_self,
              Finset.insert_erase hb, smul_smul]
          simp only [Finset.card_empty, zero_add]
          have hsq : (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) = 1 := by
            norm_cast; exact neg_one_pow_mul_self_int _
          rw [hsq, one_smul]
        have hstep : (∅ : Finset (Fin n)).card + (K.erase b).card = m := by
          rw [Finset.card_erase_of_mem hb]; simp at hcard ⊢; omega
        conv_lhs => rw [hfact, extAlgMap_smul, extAlgMap_wedge_gen01_mon isTotDeg_gen10,
          conjForm_gen10, ih ∅ (K.erase b) hstep]
        rw [← hfact]
  conv_lhs => rw [form_eq_sum_mon α, extAlgMap_sum]
  conv_rhs => rw [form_eq_sum_mon α]
  apply Finset.sum_congr rfl; intro p _
  rw [extAlgMap_smul, hmon (p.1.card + p.2.card) p.1 p.2 rfl]

/-- DGA morphism theorem: if `extDeriv d₂ (f i) = extAlgMap f (d₁ i)` for all `i`, then
`extDeriv d₂ (extAlgMap f α) = extAlgMap f (extDeriv d₁ α)` for all `α`. -/
lemma extDeriv_extAlgMap {n : ℕ} {d₁ d₂ : Fin n → BidegForm n}
    (hDeg₁ : ∀ i, IsTotDeg 2 (d₁ i)) (hDeg₂ : ∀ i, IsTotDeg 2 (d₂ i))
    {f : Fin n → BidegForm n} (hf : ∀ i, IsTotDeg 1 (f i))
    (hcomm : ∀ i, extDeriv d₂ (f i) = extAlgMap f (d₁ i)) (α : BidegForm n) :
    extDeriv d₂ (extAlgMap f α) = extAlgMap f (extDeriv d₁ α) := by
  have hmon : ∀ (m : ℕ) (I K : Finset (Fin n)), I.card + K.card = m →
      extDeriv d₂ (extAlgMap f (mon I K)) = extAlgMap f (extDeriv d₁ (mon I K)) := by
    intro m
    induction m with
    | zero =>
      intro I K h0
      have hI : I = ∅ := Finset.card_eq_zero.mp (by omega)
      have hK : K = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hI; subst hK
      rw [← oneForm, extAlgMap_one, extDeriv_one, extDeriv_one, extAlgMap_zero]
    | succ m ih =>
      intro I K hcard
      by_cases hI : I.Nonempty
      · obtain ⟨a, ha⟩ := hI
        have hfact : mon I K = (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) • wedge (gen10 a) (mon (I.erase a) K) := by
          rw [wedge_gen10_mon_of_notMem (Finset.notMem_erase a I), posIn_erase_self,
              Finset.insert_erase ha, smul_smul]
          have hsq : (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn a I : ℤ) : ℂ) = 1 := by
            norm_cast; exact neg_one_pow_mul_self_int _
          rw [hsq, one_smul]
        have hstep : (I.erase a).card + K.card = m := by
          rw [Finset.card_erase_of_mem ha]; have := Finset.card_pos.mpr ⟨a, ha⟩; omega
        rw [hfact, extAlgMap_smul, extDeriv_smul, extDeriv_smul, extAlgMap_smul]; congr 1
        rw [extAlgMap_wedge_gen10_mon hf,
            extDeriv_wedge hDeg₂ (hf a),
            extDeriv_wedge hDeg₁ (isTotDeg_gen10 a),
            extAlgMap_add, extAlgMap_smul, extAlgMap_wedge hf, extAlgMap_wedge hf,
            extDeriv_gen10, hcomm a, extAlgMap_gen10, ih (I.erase a) K hstep]
      · have hI0 : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI; subst hI0
        have hK : K.Nonempty := Finset.card_pos.mp (by simp at hcard; omega)
        obtain ⟨b, hb⟩ := hK
        have hfact : mon ∅ K = (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) • wedge (gen01 b) (mon ∅ (K.erase b)) := by
          rw [wedge_gen01_mon_of_notMem (Finset.notMem_erase b K), posIn_erase_self,
              Finset.insert_erase hb, smul_smul]
          simp only [Finset.card_empty, zero_add]
          have hsq : (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) * (((-1 : ℤ) ^ posIn b K : ℤ) : ℂ) = 1 := by
            norm_cast; exact neg_one_pow_mul_self_int _
          rw [hsq, one_smul]
        have hstep : (∅ : Finset (Fin n)).card + (K.erase b).card = m := by
          rw [Finset.card_erase_of_mem hb]; simp at hcard ⊢; omega
        rw [hfact, extAlgMap_smul, extDeriv_smul, extDeriv_smul, extAlgMap_smul]; congr 1
        rw [extAlgMap_wedge_gen01_mon hf,
            extDeriv_wedge hDeg₂ (isTotDeg_conjForm (hf b)),
            extDeriv_wedge hDeg₁ (isTotDeg_gen01 b),
            extAlgMap_add, extAlgMap_smul, extAlgMap_wedge hf, extAlgMap_wedge hf,
            extDeriv_gen01, extDeriv_conjForm hDeg₂, hcomm b, ← extAlgMap_conjForm hf,
            extAlgMap_gen01, ih ∅ (K.erase b) hstep]
  conv_lhs => rw [form_eq_sum_mon α, extAlgMap_sum, extDeriv_sum]
  conv_rhs => rw [form_eq_sum_mon α, extDeriv_sum, extAlgMap_sum]
  apply Finset.sum_congr rfl; intro p _
  rw [extAlgMap_smul, extDeriv_smul, extDeriv_smul, extAlgMap_smul,
      hmon (p.1.card + p.2.card) p.1 p.2 rfl]

end StelzigBetti
end
