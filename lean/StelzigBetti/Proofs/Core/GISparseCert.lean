/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import StelzigBetti.Proofs.Core.SparseCert

/-!
# Computable Gaussian-Integer Sparse Exterior Algebra & Rank/Cohomology Certificate Verifier

Extends `SparseCert.lean` from `ℤ` to Gaussian integers `ℤ[i]` (`GIForm := List (ℕ × ℕ × ℤ × ℤ)`),
providing pure kernel-verified computable `giExtDeriv`, `giDel`, `giDelBar`,
and universal soundness theorems for `HasDimE1`, `HasBetti`, and `HasRankD1` via pivot
linear-independence + rank-nullity certificates. Used by Proposition 1.1 (`N_4` and `K_4`)
and available to Lane 2 for Theorem 2 (`X_3`).
-/

@[expose] public section

namespace StelzigBetti

/-! ### Part 1: Gaussian-Integer Sparse Forms (`GIForm`) -/

/-- Sparse Gaussian-integer exterior form: list of `(maskI, maskK, re, im)` tuples. -/
abbrev GIForm : Type := List (ℕ × ℕ × ℤ × ℤ)

/-- Gaussian-integer complex value `re + im * I`. -/
noncomputable def evalGI (re im : ℤ) : ℂ := (re : ℂ) + (im : ℂ) * Complex.I

/-- Multiplication of Gaussian integers `(r₁ + i₁ I) * (r₂ + i₂ I)`. -/
def giMul (r₁ i₁ r₂ i₂ : ℤ) : ℤ × ℤ := (r₁ * r₂ - i₁ * i₂, r₁ * i₂ + i₁ * r₂)

lemma evalGI_zero : evalGI 0 0 = 0 := by simp [evalGI]

lemma evalGI_add (r₁ i₁ r₂ i₂ : ℤ) :
    evalGI (r₁ + r₂) (i₁ + i₂) = evalGI r₁ i₁ + evalGI r₂ i₂ := by
  unfold evalGI; push_cast; ring

lemma evalGI_mul (r₁ i₁ r₂ i₂ : ℤ) :
    evalGI (giMul r₁ i₁ r₂ i₂).1 (giMul r₁ i₁ r₂ i₂).2 = evalGI r₁ i₁ * evalGI r₂ i₂ := by
  unfold evalGI giMul; push_cast
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc (r₁ : ℂ) * r₂ - i₁ * i₂ + (r₁ * i₂ + i₁ * r₂) * Complex.I
      = r₁ * r₂ + r₁ * i₂ * Complex.I + i₁ * r₂ * Complex.I + i₁ * i₂ * (-1) := by ring
    _ = r₁ * r₂ + r₁ * i₂ * Complex.I + i₁ * r₂ * Complex.I + i₁ * i₂ * (Complex.I * Complex.I) := by rw [hI2]
    _ = (r₁ + i₁ * Complex.I) * (r₂ + i₂ * Complex.I) := by ring

lemma evalGI_conj (r i : ℤ) :
    starRingEnd ℂ (evalGI r i) = evalGI r (-i) := by
  unfold evalGI; simp [map_add, map_mul, Complex.conj_I]

lemma evalGI_mul_int (r i s : ℤ) :
    evalGI (r * s) (i * s) = evalGI r i * (s : ℂ) := by
  unfold evalGI; push_cast; ring

lemma evalGI_ne_zero {r i : ℤ} (h : r ≠ 0 ∨ i ≠ 0) : evalGI r i ≠ 0 := by
  intro h0
  unfold evalGI at h0
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.intCast_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re] at hre
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.I_re, mul_zero,
    Complex.intCast_re, Complex.I_im, mul_one, zero_add, Complex.zero_im] at him
  have hre' : r = 0 := by simpa using hre
  have him' : i = 0 := by simpa using him
  rcases h with h | h
  · exact h hre'
  · exact h him'

/-- Insert `(mI, mK, re, im)` into a sorted, nonzero-coeff `GIForm`. -/
def giInsert (mI mK : ℕ) (re im : ℤ) : GIForm → GIForm
  | [] => if re == 0 && im == 0 then [] else [(mI, mK, re, im)]
  | (i, k, r, j) :: rest =>
    if mI == i && mK == k then
      let sr := re + r
      let si := im + j
      if sr == 0 && si == 0 then rest else (i, k, sr, si) :: rest
    else if keyLt (mI, mK) (i, k) then
      if re == 0 && im == 0 then (i, k, r, j) :: rest else (mI, mK, re, im) :: (i, k, r, j) :: rest
    else
      (i, k, r, j) :: giInsert mI mK re im rest

def giNorm (f : GIForm) : GIForm :=
  f.foldr (fun t acc => giInsert t.1 t.2.1 t.2.2.1 t.2.2.2 acc) []

def giAdd (f g : GIForm) : GIForm :=
  f.foldr (fun t acc => giInsert t.1 t.2.1 t.2.2.1 t.2.2.2 acc) (giNorm g)

def giWedge (n : ℕ) (f g : GIForm) : GIForm :=
  f.foldl (fun acc t₁ =>
    g.foldl (fun acc2 t₂ =>
      if (t₁.1 &&& t₂.1) == 0 && (t₁.2.1 &&& t₂.2.1) == 0 then
        let sgn := signPow (invMask n t₁.1 t₂.1 + invMask n t₁.2.1 t₂.2.1 +
          popMask n t₁.2.1 * popMask n t₂.1)
        let pr := giMul t₁.2.2.1 t₁.2.2.2 t₂.2.2.1 t₂.2.2.2
        giInsert (t₁.1 ||| t₂.1) (t₁.2.1 ||| t₂.2.1) (pr.1 * sgn) (pr.2 * sgn) acc2
      else acc2) acc) []

def giConj (n : ℕ) (f : GIForm) : GIForm :=
  f.foldr (fun t acc =>
    let sgn := signPow (popMask n t.1 * popMask n t.2.1)
    giInsert t.2.1 t.1 (t.2.2.1 * sgn) (-t.2.2.2 * sgn) acc) []

def giExtDerivTerm (n : ℕ) (dGenGI : ℕ → GIForm) (mI mK : ℕ) (re im : ℤ) : GIForm :=
  let hPart := (List.range n).foldl (fun acc a =>
    if mI.testBit a then
      let sgn := signPow (posMask a mI)
      let rem := mI ^^^ (1 <<< a)
      giAdd (giWedge n (dGenGI a) [(rem, mK, re * sgn, im * sgn)]) acc
    else acc) []
  (List.range n).foldl (fun acc b =>
    if mK.testBit b then
      let sgn := signPow (popMask n mI + posMask b mK)
      let rem := mK ^^^ (1 <<< b)
      giAdd (giWedge n (giConj n (dGenGI b)) [(mI, rem, re * sgn, im * sgn)]) acc
    else acc) hPart

def giExtDeriv (n : ℕ) (dGenGI : ℕ → GIForm) (f : GIForm) : GIForm :=
  f.foldl (fun acc t => giAdd (giExtDerivTerm n dGenGI t.1 t.2.1 t.2.2.1 t.2.2.2) acc) []

/-- Filter a `GIForm` onto bidegree `(p, q)`. -/
def giBidegProj (n p q : ℕ) (f : GIForm) : GIForm :=
  f.filter fun t => decide (popMask n t.1 = p ∧ popMask n t.2.1 = q)

/-- Computable `∂` on a `GIForm` of bidegree `(p, q)` (assuming `f` has bidegree `(p, q)`). -/
def giDel (n p q : ℕ) (dGenGI : ℕ → GIForm) (f : GIForm) : GIForm :=
  giBidegProj n (p + 1) q (giExtDeriv n dGenGI f)

/-- Computable `∂̄` on a `GIForm` of bidegree `(p, q)`. -/
def giDelBar (n p q : ℕ) (dGenGI : ℕ → GIForm) (f : GIForm) : GIForm :=
  giBidegProj n p (q + 1) (giExtDeriv n dGenGI f)

def giCoeff (mI mK : ℕ) (f : GIForm) : ℤ × ℤ :=
  f.foldl (fun acc t => if t.1 == mI && t.2.1 == mK then (acc.1 + t.2.2.1, acc.2 + t.2.2.2) else acc) (0, 0)

def giValid (n : ℕ) (f : GIForm) : Bool :=
  f.all fun t => decide (t.1 < 2 ^ n ∧ t.2.1 < 2 ^ n)

def giIsBideg (n p q : ℕ) (f : GIForm) : Bool :=
  f.all fun t => decide (popMask n t.1 = p ∧ popMask n t.2.1 = q)

def giIsTotDeg (n k : ℕ) (f : GIForm) : Bool :=
  f.all fun t => decide (popMask n t.1 + popMask n t.2.1 = k)

/-- Evaluation map from computable `GIForm` into mathematical `BidegForm n`. -/
noncomputable def evalGIForm (n : ℕ) : GIForm → BidegForm n
  | [] => 0
  | (mI, mK, re, im) :: rest =>
      evalGI re im • mon (decodeMask n mI) (decodeMask n mK) + evalGIForm n rest

/-! ### Part 2: Soundness Bridge from `GIForm` to `BidegForm n` -/

lemma evalGIForm_nil (n : ℕ) : evalGIForm n [] = 0 := rfl

lemma evalGIForm_cons (n mI mK : ℕ) (re im : ℤ) (rest : GIForm) :
    evalGIForm n ((mI, mK, re, im) :: rest) =
      evalGI re im • mon (decodeMask n mI) (decodeMask n mK) + evalGIForm n rest := rfl

lemma giValid_iff (n : ℕ) (f : GIForm) :
    giValid n f = true ↔ ∀ t ∈ f, t.1 < 2 ^ n ∧ t.2.1 < 2 ^ n := by
  simp [giValid]

lemma evalGIForm_giInsert (n mI mK : ℕ) (re im : ℤ) (f : GIForm) :
    evalGIForm n (giInsert mI mK re im f) =
      evalGI re im • mon (decodeMask n mI) (decodeMask n mK) + evalGIForm n f := by
  induction f with
  | nil =>
    unfold giInsert
    by_cases h : re = 0 ∧ im = 0
    · rcases h with ⟨rfl, rfl⟩; simp [evalGIForm, evalGI_zero]
    · have hb : (re == 0 && im == 0) = false := by
        cases h1 : (re == 0) <;> cases h2 : (im == 0) <;> simp_all
      simp [hb, evalGIForm]
  | cons t rest ih =>
    rcases t with ⟨i, k, r, j⟩
    unfold giInsert
    by_cases heq : mI = i ∧ mK = k
    · rcases heq with ⟨rfl, rfl⟩
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
      by_cases hs : re + r = 0 ∧ im + j = 0
      · have hs1 : re + r = 0 := hs.1
        have hs2 : im + j = 0 := hs.2
        have hsum : evalGI re im + evalGI r j = 0 := by
          rw [← evalGI_add, hs1, hs2, evalGI_zero]
        simp only [hs1, hs2, beq_self_eq_true, Bool.and_self, ↓reduceIte, evalGIForm_cons]
        rw [← add_assoc, ← add_smul, hsum, zero_smul, zero_add]
      · have hbf : ((re + r == 0) && (im + j == 0)) = false := by
          cases h1 : (re + r == 0) <;> cases h2 : (im + j == 0) <;> simp_all
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, evalGIForm_cons, evalGI_add, add_smul, add_assoc]
    · have hbeq : (mI == i && mK == k) = false := by
        cases h1 : (mI == i) <;> cases h2 : (mK == k) <;> simp_all
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hlt hc
      · have h0 : re = 0 ∧ im = 0 := by simpa using hc
        rcases h0 with ⟨rfl, rfl⟩; simp [evalGIForm_cons, evalGI_zero]
      · simp [evalGIForm_cons]
      · simp only [evalGIForm_cons, ih]; abel

lemma evalGIForm_giNorm (n : ℕ) (f : GIForm) : evalGIForm n (giNorm f) = evalGIForm n f := by
  unfold giNorm
  induction f with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨i, k, r, j⟩
    simp only [List.foldr_cons, evalGIForm_giInsert, evalGIForm_cons, ih]

lemma evalGIForm_giAdd (n : ℕ) (f g : GIForm) :
    evalGIForm n (giAdd f g) = evalGIForm n f + evalGIForm n g := by
  unfold giAdd
  induction f with
  | nil => simp [evalGIForm_giNorm, evalGIForm_nil]
  | cons t rest ih =>
    rcases t with ⟨i, k, r, j⟩
    simp only [List.foldr_cons, evalGIForm_giInsert, evalGIForm_cons, ih, add_assoc]

lemma evalGIForm_apply {n mI mK : ℕ} {f : GIForm}
    (hf : giValid n f = true) (hmI : mI < 2 ^ n) (hmK : mK < 2 ^ n) :
    evalGIForm n f (decodeMask n mI, decodeMask n mK) =
      evalGI (giCoeff mI mK f).1 (giCoeff mI mK f).2 := by
  have hgen : ∀ (l : GIForm) (init : ℤ × ℤ), giValid n l = true →
      evalGI init.1 init.2 + evalGIForm n l (decodeMask n mI, decodeMask n mK) =
        let res := l.foldl (fun acc t =>
          if t.1 == mI && t.2.1 == mK then (acc.1 + t.2.2.1, acc.2 + t.2.2.2) else acc) init
        evalGI res.1 res.2 := by
    intro l
    induction l with
    | nil => intro init _; simp [evalGIForm]
    | cons t rest ih =>
      intro init hl
      rcases t with ⟨i, k, r, j⟩
      rw [giValid_iff] at hl
      have ht := hl (i, k, r, j) (List.mem_cons_self ..)
      have hrest : giValid n rest = true :=
        (giValid_iff n rest).mpr fun x hx => hl x (List.mem_cons_of_mem _ hx)
      simp only [List.foldl_cons, evalGIForm_cons, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul, mon_apply]
      by_cases heq : i = mI ∧ k = mK
      · rcases heq with ⟨rfl, rfl⟩
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, mul_one]
        have hih := ih (init.1 + r, init.2 + j) hrest
        dsimp only at hih
        rw [← hih, evalGI_add, add_assoc]
      · have hne : (decodeMask n i, decodeMask n k) ≠ (decodeMask n mI, decodeMask n mK) := by
          intro hpair
          exact heq ⟨decodeMask_inj ht.1 hmI (congrArg Prod.fst hpair),
            decodeMask_inj ht.2 hmK (congrArg Prod.snd hpair)⟩
        have hbeq : (i == mI && k == mK) = false := by
          cases h1 : (i == mI) <;> cases h2 : (k == mK) <;> simp_all
        simp only [hne, hbeq, ↓reduceIte, Bool.false_eq_true, mul_zero, zero_add]
        exact ih init hrest
  simpa [giCoeff, evalGI_zero] using hgen f (0, 0) hf

lemma evalGIForm_giConj (n : ℕ) (f : GIForm) :
    evalGIForm n (giConj n f) = conjForm (evalGIForm n f) := by
  unfold giConj
  induction f with
  | nil => simp [evalGIForm, conjForm_zero]
  | cons t rest ih =>
    rcases t with ⟨i, k, r, j⟩
    simp only [List.foldr_cons, evalGIForm_giInsert, evalGIForm_cons, ih, conjForm_add,
      conjForm_smul, conjForm_mon, smul_smul]
    congr 1
    rw [evalGI_conj, ← evalGI_mul_int, signPow_eq_neg_one_pow, popMask_eq_card, popMask_eq_card]

lemma evalGIForm_giWedge {n : ℕ} {f g : GIForm}
    (hf : giValid n f = true) (hg : giValid n g = true) :
    evalGIForm n (giWedge n f g) = wedge (evalGIForm n f) (evalGIForm n g) := by
  have hinner : ∀ (t₁ : ℕ × ℕ × ℤ × ℤ) (l : GIForm) (acc : GIForm),
      t₁.1 < 2 ^ n → t₁.2.1 < 2 ^ n → giValid n l = true →
      evalGIForm n (l.foldl (fun acc2 t₂ =>
        if (t₁.1 &&& t₂.1) == 0 && (t₁.2.1 &&& t₂.2.1) == 0 then
          let sgn := signPow (invMask n t₁.1 t₂.1 + invMask n t₁.2.1 t₂.2.1 +
            popMask n t₁.2.1 * popMask n t₂.1)
          let pr := giMul t₁.2.2.1 t₁.2.2.2 t₂.2.2.1 t₂.2.2.2
          giInsert (t₁.1 ||| t₂.1) (t₁.2.1 ||| t₂.2.1) (pr.1 * sgn) (pr.2 * sgn) acc2
        else acc2) acc) =
      wedge (evalGI t₁.2.2.1 t₁.2.2.2 • mon (decodeMask n t₁.1) (decodeMask n t₁.2.1)) (evalGIForm n l) +
        evalGIForm n acc := by
    intro t₁ l
    induction l with
    | nil => intro acc _ _ _; simp [evalGIForm, wedge_zero_right]
    | cons t₂ rest ih =>
      intro acc ht11 ht12 hl
      rcases t₂ with ⟨i2, k2, r2, j2⟩
      rw [giValid_iff] at hl
      have ht2 := hl (i2, k2, r2, j2) (List.mem_cons_self ..)
      have hrest : giValid n rest = true :=
        (giValid_iff n rest).mpr fun x hx => hl x (List.mem_cons_of_mem _ hx)
      simp only [List.foldl_cons, evalGIForm_cons, wedge_add_right]
      rw [ih _ ht11 ht12 hrest]
      have hterm : evalGIForm n (if (t₁.1 &&& i2) == 0 && (t₁.2.1 &&& k2) == 0 then
          let sgn := signPow (invMask n t₁.1 i2 + invMask n t₁.2.1 k2 +
            popMask n t₁.2.1 * popMask n i2)
          let pr := giMul t₁.2.2.1 t₁.2.2.2 r2 j2
          giInsert (t₁.1 ||| i2) (t₁.2.1 ||| k2) (pr.1 * sgn) (pr.2 * sgn) acc
        else acc) =
        wedge (evalGI t₁.2.2.1 t₁.2.2.2 • mon (decodeMask n t₁.1) (decodeMask n t₁.2.1))
          (evalGI r2 j2 • mon (decodeMask n i2) (decodeMask n k2)) + evalGIForm n acc := by
        rw [wedge_smul_left, wedge_smul_right, wedge_mon, wedgeBasis_eq_smul_mon]
        have hdI := decodeMask_disjoint_iff ht11 ht2.1
        have hdK := decodeMask_disjoint_iff ht12 ht2.2
        by_cases hcond : Disjoint (decodeMask n t₁.1) (decodeMask n i2) ∧
            Disjoint (decodeMask n t₁.2.1) (decodeMask n k2)
        · have hb1 : ((t₁.1 &&& i2) == 0) = true := hdI.mpr hcond.1
          have hb2 : ((t₁.2.1 &&& k2) == 0) = true := hdK.mpr hcond.2
          simp only [hb1, hb2, Bool.and_self, ↓reduceIte, hcond, and_self, evalGIForm_giInsert,
            decodeMask_or, smul_smul]
          congr 1
          rw [evalGI_mul_int, evalGI_mul, signPow_eq_neg_one_pow, invMask_eq_card, invMask_eq_card,
              popMask_eq_card, popMask_eq_card]
          unfold wedgeSign
          rw [pow_add, pow_add]
          push_cast; ring_nf
        · have hbf : (((t₁.1 &&& i2) == 0) && ((t₁.2.1 &&& k2) == 0)) = false := by
            cases h1 : ((t₁.1 &&& i2) == 0) <;> cases h2 : ((t₁.2.1 &&& k2) == 0)
            · rfl
            · rfl
            · rfl
            · exact absurd ⟨hdI.mp h1, hdK.mp h2⟩ hcond
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, hcond, smul_zero, zero_add]
      rw [hterm]; abel
  have houter : ∀ (l : GIForm) (acc : GIForm), giValid n l = true →
      evalGIForm n (l.foldl (fun acc t₁ =>
        g.foldl (fun acc2 t₂ =>
          if (t₁.1 &&& t₂.1) == 0 && (t₁.2.1 &&& t₂.2.1) == 0 then
            let sgn := signPow (invMask n t₁.1 t₂.1 + invMask n t₁.2.1 t₂.2.1 +
              popMask n t₁.2.1 * popMask n t₂.1)
            let pr := giMul t₁.2.2.1 t₁.2.2.2 t₂.2.2.1 t₂.2.2.2
            giInsert (t₁.1 ||| t₂.1) (t₁.2.1 ||| t₂.2.1) (pr.1 * sgn) (pr.2 * sgn) acc2
          else acc2) acc) acc) =
      wedge (evalGIForm n l) (evalGIForm n g) + evalGIForm n acc := by
    intro l
    induction l with
    | nil => intro acc _; simp [evalGIForm, wedge_zero_left]
    | cons t₁ rest ih =>
      intro acc hl
      rcases t₁ with ⟨i1, k1, r1, j1⟩
      rw [giValid_iff] at hl
      have ht1 := hl (i1, k1, r1, j1) (List.mem_cons_self ..)
      have hrest : giValid n rest = true :=
        (giValid_iff n rest).mpr fun x hx => hl x (List.mem_cons_of_mem _ hx)
      simp only [List.foldl_cons, evalGIForm_cons, wedge_add_left]
      rw [ih _ hrest, hinner (i1, k1, r1, j1) g acc ht1.1 ht1.2 hg]
      abel
  simpa [giWedge, evalGIForm] using houter f [] hf

lemma giValid_giConj {n : ℕ} {f : GIForm} (hf : giValid n f = true) :
    giValid n (giConj n f) = true := by
  have hins : ∀ mI mK r j acc, mI < 2 ^ n → mK < 2 ^ n → giValid n acc = true →
      giValid n (giInsert mI mK r j acc) = true := by
    intro mI mK r j acc h1 h2 hacc
    induction acc with
    | nil =>
      unfold giInsert; split_ifs <;> simp [giValid, h1, h2]
    | cons t rest ih =>
      rcases t with ⟨i, k, r0, j0⟩
      rw [giValid_iff] at hacc
      have ht := hacc (i, k, r0, j0) (List.mem_cons_self ..)
      have hrest : giValid n rest = true :=
        (giValid_iff n rest).mpr fun x hx => hacc x (List.mem_cons_of_mem _ hx)
      unfold giInsert
      by_cases heq : (mI == i && mK == k) = true
      · simp only [heq, ↓reduceIte]
        by_cases hs : ((r + r0 == 0) && (j + j0 == 0)) = true
        · simp only [hs]; exact hrest
        · simp only [hs]
          rw [giValid_iff]; intro x hx; rcases List.mem_cons.mp hx with rfl | hx
          · exact ht
          · exact (giValid_iff n rest).mp hrest x hx
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : keyLt (mI, mK) (i, k) = true
        · simp only [hlt, ↓reduceIte]
          by_cases hc : ((r == 0) && (j == 0)) = true
          · simp only [hc, ↓reduceIte]
            rw [giValid_iff]; intro x hx; rcases List.mem_cons.mp hx with rfl | hx
            · exact ht
            · exact (giValid_iff n rest).mp hrest x hx
          · simp only [hc]
            rw [giValid_iff]; intro x hx; rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨h1, h2⟩
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact ht
              · exact (giValid_iff n rest).mp hrest x hx
        · simp only [hlt]
          rw [giValid_iff]; intro x hx; rcases List.mem_cons.mp hx with rfl | hx
          · exact ht
          · exact (giValid_iff n _).mp (ih hrest) x hx
  unfold giConj
  induction f with
  | nil => rfl
  | cons t rest ih =>
    rw [giValid_iff] at hf
    have ht := hf t (List.mem_cons_self ..)
    have hrest : giValid n rest = true :=
      (giValid_iff n rest).mpr fun x hx => hf x (List.mem_cons_of_mem _ hx)
    simp only [List.foldr_cons]
    exact hins t.2.1 t.1 _ _ _ ht.2 ht.1 (ih hrest)

lemma evalGIForm_giExtDerivTerm {n : ℕ} {dGenGI : ℕ → GIForm}
    (hdV : ∀ i : Fin n, giValid n (dGenGI i.val) = true)
    {mI mK : ℕ} (hmI : mI < 2 ^ n) (hmK : mK < 2 ^ n) (re im : ℤ) :
    evalGIForm n (giExtDerivTerm n dGenGI mI mK re im) =
      evalGI re im • extDeriv (fun i : Fin n => evalGIForm n (dGenGI i.val))
        (mon (decodeMask n mI) (decodeMask n mK)) := by
  have hpart1 : ∀ k (hk : k ≤ n) (init : GIForm),
      evalGIForm n ((List.range k).foldl (fun acc a =>
        if mI.testBit a then
          let sgn := signPow (posMask a mI)
          let rem := mI ^^^ (1 <<< a)
          giAdd (giWedge n (dGenGI a) [(rem, mK, re * sgn, im * sgn)]) acc
        else acc) init) =
      evalGIForm n init + (Finset.range k).sum (fun a =>
        if h : a < n ∧ mI.testBit a = true then
          evalGI re im • (((-1 : ℤ) ^ posIn ⟨a, h.1⟩ (decodeMask n mI) : ℤ) : ℂ) •
            wedge (evalGIForm n (dGenGI a)) (mon ((decodeMask n mI).erase ⟨a, h.1⟩) (decodeMask n mK))
        else 0) := by
    intro k
    induction k with
    | zero => intro _ init; simp
    | succ k ih =>
      intro hk init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
      have hkn : k < n := hk
      by_cases hbit : mI.testBit k = true
      · simp only [hbit, ↓reduceIte, hkn, and_self, evalGIForm_giAdd]
        rw [ih (Nat.le_of_lt hkn) init]
        have hremV : giValid n [(mI ^^^ (1 <<< k), mK, re * signPow (posMask k mI), im * signPow (posMask k mI))] = true := by
          simp [giValid, xor_bit_lt hmI hkn, hmK]
        rw [evalGIForm_giWedge (hdV ⟨k, hkn⟩) hremV, evalGIForm_cons, evalGIForm_nil, add_zero,
            decodeMask_xor_bit (a := ⟨k, hkn⟩) hbit, wedge_smul_right,
            evalGI_mul_int, signPow_eq_neg_one_pow, posMask_eq_posIn n mI ⟨k, hkn⟩, ← smul_smul]
        simp only [↓reduceDIte]
        rw [add_left_comm]; congr 1; rw [add_comm]
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte, and_false, ↓reduceDIte, add_zero]
        exact ih (Nat.le_of_lt hkn) init
  have hpart2 : ∀ k (hk : k ≤ n) (init : GIForm),
      evalGIForm n ((List.range k).foldl (fun acc b =>
        if mK.testBit b then
          let sgn := signPow (popMask n mI + posMask b mK)
          let rem := mK ^^^ (1 <<< b)
          giAdd (giWedge n (giConj n (dGenGI b)) [(mI, rem, re * sgn, im * sgn)]) acc
        else acc) init) =
      evalGIForm n init + (Finset.range k).sum (fun b =>
        if h : b < n ∧ mK.testBit b = true then
          evalGI re im • (((-1 : ℤ) ^ ((decodeMask n mI).card + posIn ⟨b, h.1⟩ (decodeMask n mK)) : ℤ) : ℂ) •
            wedge (conjForm (evalGIForm n (dGenGI b))) (mon (decodeMask n mI) ((decodeMask n mK).erase ⟨b, h.1⟩))
        else 0) := by
    intro k
    induction k with
    | zero => intro _ init; simp
    | succ k ih =>
      intro hk init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
      have hkn : k < n := hk
      by_cases hbit : mK.testBit k = true
      · simp only [hbit, ↓reduceIte, hkn, and_self, evalGIForm_giAdd]
        rw [ih (Nat.le_of_lt hkn) init]
        have hremV : giValid n [(mI, mK ^^^ (1 <<< k), re * signPow (popMask n mI + posMask k mK),
            im * signPow (popMask n mI + posMask k mK))] = true := by
          simp [giValid, hmI, xor_bit_lt hmK hkn]
        rw [evalGIForm_giWedge (giValid_giConj (hdV ⟨k, hkn⟩)) hremV, evalGIForm_giConj,
            evalGIForm_cons, evalGIForm_nil, add_zero,
            decodeMask_xor_bit (a := ⟨k, hkn⟩) hbit, wedge_smul_right,
            evalGI_mul_int, signPow_eq_neg_one_pow, popMask_eq_card, posMask_eq_posIn n mK ⟨k, hkn⟩,
            ← smul_smul]
        simp only [↓reduceDIte]
        rw [add_left_comm]; congr 1; rw [add_comm]
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte, and_false, ↓reduceDIte, add_zero]
        exact ih (Nat.le_of_lt hkn) init
  unfold giExtDerivTerm
  rw [hpart2 n le_rfl, hpart1 n le_rfl, evalGIForm_nil, zero_add, extDeriv_mon]
  unfold extDerivBasis
  rw [smul_add, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range]; conv_rhs => rw [decodeMask, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro a _; simp only [a.isLt, true_and]; rfl
  · rw [← Fin.sum_univ_eq_sum_range]; conv_rhs => rw [decodeMask, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro b _; simp only [b.isLt, true_and]; rfl

lemma evalGIForm_giExtDeriv {n : ℕ} {dGenGI : ℕ → GIForm}
    (hdV : ∀ i : Fin n, giValid n (dGenGI i.val) = true)
    {f : GIForm} (hf : giValid n f = true) :
    evalGIForm n (giExtDeriv n dGenGI f) =
      extDeriv (fun i : Fin n => evalGIForm n (dGenGI i.val)) (evalGIForm n f) := by
  have hgen : ∀ (l acc : GIForm), giValid n l = true →
      evalGIForm n (l.foldl (fun acc t => giAdd (giExtDerivTerm n dGenGI t.1 t.2.1 t.2.2.1 t.2.2.2) acc) acc) =
      extDeriv (fun i : Fin n => evalGIForm n (dGenGI i.val)) (evalGIForm n l) + evalGIForm n acc := by
    intro l
    induction l with
    | nil => intro acc _; simp [evalGIForm, extDeriv_zero]
    | cons t rest ih =>
      intro acc hl
      rcases t with ⟨i, k, r, j⟩
      rw [giValid_iff] at hl
      have ht := hl (i, k, r, j) (List.mem_cons_self ..)
      have hrest : giValid n rest = true :=
        (giValid_iff n rest).mpr fun x hx => hl x (List.mem_cons_of_mem _ hx)
      simp only [List.foldl_cons, evalGIForm_cons, extDeriv_add, extDeriv_smul]
      rw [ih _ hrest, evalGIForm_giAdd, evalGIForm_giExtDerivTerm hdV ht.1 ht.2 r j]
      abel
  simpa [giExtDeriv, evalGIForm] using hgen f [] hf

lemma evalGIForm_giBidegProj (n p q : ℕ) (f : GIForm) :
    evalGIForm n (giBidegProj n p q f) = bidegProj p q (evalGIForm n f) := by
  unfold giBidegProj
  induction f with
  | nil => simp [evalGIForm, bidegProj_zero]
  | cons t rest ih =>
    rcases t with ⟨mI, mK, r, j⟩
    simp only [List.filter_cons, evalGIForm_cons, bidegProj_add, bidegProj_smul, bidegProj_mon]
    by_cases h : (decodeMask n mI).card = p ∧ (decodeMask n mK).card = q
    · have hpop : popMask n mI = p ∧ popMask n mK = q := by rwa [popMask_eq_card, popMask_eq_card]
      simp only [hpop, and_self, decide_true, ↓reduceIte, evalGIForm_cons, h, ih]
    · have hpop : ¬ (popMask n mI = p ∧ popMask n mK = q) := by rwa [popMask_eq_card, popMask_eq_card]
      simp only [hpop, decide_false, Bool.false_eq_true, ↓reduceIte, h, smul_zero, zero_add, ih]

lemma isBideg_evalGIForm {n p q : ℕ} {f : GIForm} (h : giIsBideg n p q f = true) :
    IsBideg p q (evalGIForm n f) := by
  induction f with
  | nil => exact isBideg_zero
  | cons t rest ih =>
    rcases t with ⟨mI, mK, r, j⟩
    simp only [giIsBideg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [evalGIForm_cons]
    exact isBideg_add (isBideg_smul _ (isBideg_mon (popMask_eq_card n mI ▸ h.1.1)
      (popMask_eq_card n mK ▸ h.1.2))) (ih h.2)

lemma isTotDeg_evalGIForm {n k : ℕ} {f : GIForm} (h : giIsTotDeg n k f = true) :
    IsTotDeg k (evalGIForm n f) := by
  induction f with
  | nil => exact isTotDeg_zero
  | cons t rest ih =>
    rcases t with ⟨mI, mK, r, j⟩
    simp only [giIsTotDeg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [evalGIForm_cons]
    exact isTotDeg_add (isTotDeg_smul _ (isTotDeg_mon (by rw [← popMask_eq_card, ← popMask_eq_card]; exact h.1)))
      (ih h.2)

lemma evalGIForm_giDel {n p q : ℕ} {dGenGI : ℕ → GIForm}
    (hdV : ∀ i : Fin n, giValid n (dGenGI i.val) = true)
    {f : GIForm} (hf : giValid n f = true) (hb : giIsBideg n p q f = true) :
    evalGIForm n (giDel n p q dGenGI f) =
      del (extDeriv (fun i : Fin n => evalGIForm n (dGenGI i.val))) (evalGIForm n f) := by
  unfold giDel
  rw [evalGIForm_giBidegProj, evalGIForm_giExtDeriv hdV hf,
      del_eq_bidegProj_of_isBideg (extDeriv_add _) (extDeriv_smul _) (extDeriv_zero _)
        (isBideg_evalGIForm hb)]

lemma evalGIForm_giDelBar {n p q : ℕ} {dGenGI : ℕ → GIForm}
    (hdV : ∀ i : Fin n, giValid n (dGenGI i.val) = true)
    {f : GIForm} (hf : giValid n f = true) (hb : giIsBideg n p q f = true) :
    evalGIForm n (giDelBar n p q dGenGI f) =
      delBar (extDeriv (fun i : Fin n => evalGIForm n (dGenGI i.val))) (evalGIForm n f) := by
  unfold giDelBar
  rw [evalGIForm_giBidegProj, evalGIForm_giExtDeriv hdV hf,
      delBar_eq_bidegProj_of_isBideg (extDeriv_add _) (extDeriv_smul _) (extDeriv_zero _)
        (isBideg_evalGIForm hb)]

/-! ### Part 3: Universal Computable Pivot & Rank-Nullity Certificate Verifiers -/

/-- Check RREF pivot linear independence of `vs` at dual coordinates `pivs` (`vs.length = pivs.length`). -/
def giCheckPivots (n : ℕ) (vs : List GIForm) (pivs : List (ℕ × ℕ)) : Bool :=
  (vs.length == pivs.length) &&
  vs.all (giValid n) &&
  pivs.all (fun p => decide (p.1 < 2 ^ n ∧ p.2 < 2 ^ n)) &&
  (List.range vs.length).all fun i =>
    let pi := pivs.getD i (0, 0)
    (List.range vs.length).all fun j =>
      let vj := vs.getD j []
      let c := giCoeff pi.1 pi.2 vj
      if i == j then c.1 != 0 || c.2 != 0
      else c.1 == 0 && c.2 == 0

lemma linearIndependent_of_giCheckPivots {n : ℕ} {vs : List GIForm} {pivs : List (ℕ × ℕ)}
    (h : giCheckPivots n vs pivs = true) :
    LinearIndependent ℂ (fun j : Fin vs.length => evalGIForm n (vs.getD j.val [])) := by
  unfold giCheckPivots at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hlen, hvValid⟩, hpValid⟩, hmat⟩
  let coord : Fin vs.length → BidegBasis n := fun i =>
    let p := pivs.getD i.val (0, 0)
    (decodeMask n p.1, decodeMask n p.2)
  have hpMem : ∀ i : Fin vs.length, (pivs.getD i.val (0, 0)).1 < 2 ^ n ∧
      (pivs.getD i.val (0, 0)).2 < 2 ^ n := by
    intro i
    have hi : i.val < pivs.length := hlen ▸ i.isLt
    have hget : pivs.getD i.val (0, 0) = pivs[i.val]'hi := by simp [List.getD_eq_getElem?_getD, hi]
    rw [hget]
    exact hpValid _ (List.getElem_mem hi)
  have hvMem : ∀ j : Fin vs.length, giValid n (vs.getD j.val []) = true := by
    intro j
    have hget : vs.getD j.val [] = vs[j.val]'j.isLt := by simp [List.getD_eq_getElem?_getD, j.isLt]
    rw [hget]
    exact hvValid _ (List.getElem_mem j.isLt)
  apply linearIndependent_of_dual _ coord
  · intro i
    have he := hmat i.val i.isLt i.val i.isLt
    simp only [↓reduceIte, Bool.or_eq_true, bne_iff_ne] at he
    dsimp only [coord]
    rw [evalGIForm_apply (hvMem i) (hpMem i).1 (hpMem i).2]
    exact evalGI_ne_zero he
  · intro i j hij
    have he := hmat i.val i.isLt j.val j.isLt
    have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
    simp only [hne, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at he
    dsimp only [coord]
    rw [evalGIForm_apply (hvMem j) (hpMem i).1 (hpMem i).2, he.1, he.2, evalGI_zero]

/-! ### Part 4: Dual-Functional Linear Independence & Universal `HasDimE1`/`HasBetti`/`HasRankD1` Checkers -/

/-- Bilinear Gaussian-integer pairing `∑ (b, c) ∈ d, c * f(b)`. -/
def giDot (f d : GIForm) : ℤ × ℤ :=
  d.foldl (fun acc t =>
    let cf := giCoeff t.1 t.2.1 f
    let pr := giMul cf.1 cf.2 t.2.2.1 t.2.2.2
    (acc.1 + pr.1, acc.2 + pr.2)) (0, 0)

/-- Complex linear functional associated to a `GIForm` `d`: `α ↦ ∑ (b, c) ∈ d, c * α(b)`. -/
noncomputable def evalGIDual (n : ℕ) (d : GIForm) (α : BidegForm n) : ℂ :=
  d.foldl (fun acc t => acc + α (decodeMask n t.1, decodeMask n t.2.1) * evalGI t.2.2.1 t.2.2.2) 0

lemma evalGIDual_zero (n : ℕ) (d : GIForm) : evalGIDual n d 0 = 0 := by
  have h : ∀ (l : GIForm) (init : ℂ),
      l.foldl (fun acc t => acc + (0 : BidegForm n) (decodeMask n t.1, decodeMask n t.2.1) *
        evalGI t.2.2.1 t.2.2.2) init = init := by
    intro l; induction l with
    | nil => intro init; rfl
    | cons t rest ih =>
      intro init
      rw [List.foldl_cons, Finsupp.zero_apply, zero_mul, add_zero]
      exact ih init
  exact h d 0

lemma evalGIDual_add (n : ℕ) (d : GIForm) (α β : BidegForm n) :
    evalGIDual n d (α + β) = evalGIDual n d α + evalGIDual n d β := by
  have h : ∀ (l : GIForm) (a b : ℂ),
      l.foldl (fun acc t => acc + (α + β) (decodeMask n t.1, decodeMask n t.2.1) *
        evalGI t.2.2.1 t.2.2.2) (a + b) =
      l.foldl (fun acc t => acc + α (decodeMask n t.1, decodeMask n t.2.1) *
        evalGI t.2.2.1 t.2.2.2) a +
      l.foldl (fun acc t => acc + β (decodeMask n t.1, decodeMask n t.2.1) *
        evalGI t.2.2.1 t.2.2.2) b := by
    intro l; induction l with
    | nil => intro a b; rfl
    | cons t rest ih =>
      intro a b
      simp only [List.foldl_cons]
      have hhead : a + b + (α + β) (decodeMask n t.1, decodeMask n t.2.1) * evalGI t.2.2.1 t.2.2.2 =
          (a + α (decodeMask n t.1, decodeMask n t.2.1) * evalGI t.2.2.1 t.2.2.2) +
          (b + β (decodeMask n t.1, decodeMask n t.2.1) * evalGI t.2.2.1 t.2.2.2) := by
        rw [Finsupp.add_apply]; ring
      rw [hhead]
      exact ih _ _
  simpa [evalGIDual] using h d 0 0

lemma evalGIDual_smul (n : ℕ) (d : GIForm) (c : ℂ) (α : BidegForm n) :
    evalGIDual n d (c • α) = c * evalGIDual n d α := by
  have h : ∀ (l : GIForm) (a : ℂ),
      l.foldl (fun acc t => acc + (c • α) (decodeMask n t.1, decodeMask n t.2.1) *
        evalGI t.2.2.1 t.2.2.2) (c * a) =
      c * l.foldl (fun acc t => acc + α (decodeMask n t.1, decodeMask n t.2.1) *
        evalGI t.2.2.1 t.2.2.2) a := by
    intro l; induction l with
    | nil => intro a; rfl
    | cons t rest ih =>
      intro a
      simp only [List.foldl_cons]
      have hhead : c * a + (c • α) (decodeMask n t.1, decodeMask n t.2.1) * evalGI t.2.2.1 t.2.2.2 =
          c * (a + α (decodeMask n t.1, decodeMask n t.2.1) * evalGI t.2.2.1 t.2.2.2) := by
        rw [Finsupp.smul_apply, smul_eq_mul]; ring
      rw [hhead]
      exact ih _
  simpa [evalGIDual] using h d 0

lemma evalGIDual_sum {ι : Type*} (n : ℕ) (d : GIForm) (s : Finset ι) (f : ι → BidegForm n) :
    evalGIDual n d (s.sum f) = s.sum fun i => evalGIDual n d (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [evalGIDual_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evalGIDual_add, ih]

lemma evalGIDual_evalGIForm {n : ℕ} {f d : GIForm}
    (hf : giValid n f = true) (hd : giValid n d = true) :
    evalGIDual n d (evalGIForm n f) = evalGI (giDot f d).1 (giDot f d).2 := by
  have h : ∀ (l : GIForm) (init : ℤ × ℤ), giValid n l = true →
      l.foldl (fun acc t => acc + evalGIForm n f (decodeMask n t.1, decodeMask n t.2.1) *
        evalGI t.2.2.1 t.2.2.2) (evalGI init.1 init.2) =
      let res := l.foldl (fun acc t =>
        let cf := giCoeff t.1 t.2.1 f
        let pr := giMul cf.1 cf.2 t.2.2.1 t.2.2.2
        (acc.1 + pr.1, acc.2 + pr.2)) init
      evalGI res.1 res.2 := by
    intro l
    induction l with
    | nil => intro init _; rfl
    | cons t rest ih =>
      intro init hl
      rcases t with ⟨mI, mK, r, j⟩
      rw [giValid_iff] at hl
      have ht := hl (mI, mK, r, j) (List.mem_cons_self ..)
      have hrest : giValid n rest = true :=
        (giValid_iff n rest).mpr fun x hx => hl x (List.mem_cons_of_mem _ hx)
      simp only [List.foldl_cons]
      rw [evalGIForm_apply hf ht.1 ht.2, ← evalGI_mul, ← evalGI_add]
      exact ih (init.1 + (giMul (giCoeff mI mK f).1 (giCoeff mI mK f).2 r j).1,
                init.2 + (giMul (giCoeff mI mK f).1 (giCoeff mI mK f).2 r j).2) hrest
  simpa [evalGIDual, giDot, evalGI_zero] using h d (0, 0) hd

/-- Check linear independence of `vs` using explicit dual functionals `duals`. -/
def giCheckDuals (n : ℕ) (vs duals : List GIForm) : Bool :=
  (vs.length == duals.length) &&
  vs.all (giValid n) &&
  duals.all (giValid n) &&
  (List.range vs.length).all fun i =>
    let di := duals.getD i []
    (List.range vs.length).all fun j =>
      let vj := vs.getD j []
      let c := giDot vj di
      if i == j then c.1 != 0 || c.2 != 0
      else c.1 == 0 && c.2 == 0

lemma linearIndependent_of_giCheckDuals {n : ℕ} {vs duals : List GIForm}
    (h : giCheckDuals n vs duals = true) :
    LinearIndependent ℂ (fun j : Fin vs.length => evalGIForm n (vs.getD j.val [])) := by
  unfold giCheckDuals at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨⟨⟨hlen, hvValid⟩, hdValid⟩, hmat⟩
  have hvMem : ∀ j : Fin vs.length, giValid n (vs.getD j.val []) = true := by
    intro j
    have hget : vs.getD j.val [] = vs[j.val]'j.isLt := by simp [List.getD_eq_getElem?_getD, j.isLt]
    rw [hget]; exact hvValid _ (List.getElem_mem j.isLt)
  have hdMem : ∀ i : Fin vs.length, giValid n (duals.getD i.val []) = true := by
    intro i
    have hi : i.val < duals.length := hlen ▸ i.isLt
    have hget : duals.getD i.val [] = duals[i.val]'hi := by simp [List.getD_eq_getElem?_getD, hi]
    rw [hget]; exact hdValid _ (List.getElem_mem hi)
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have heval := congrArg (evalGIDual n (duals.getD i.val [])) hc
  rw [evalGIDual_sum, evalGIDual_zero] at heval
  rw [Finset.sum_eq_single i] at heval
  · rw [evalGIDual_smul, evalGIDual_evalGIForm (hvMem i) (hdMem i)] at heval
    have he := hmat i.val i.isLt i.val i.isLt
    simp only [↓reduceIte, Bool.or_eq_true, bne_iff_ne] at he
    exact (mul_eq_zero.mp heval).resolve_right (evalGI_ne_zero he)
  · intro j _ hji
    rw [evalGIDual_smul, evalGIDual_evalGIForm (hvMem j) (hdMem i)]
    have he := hmat i.val i.isLt j.val j.isLt
    have hne : i.val ≠ j.val := Ne.symm (Fin.val_ne_of_ne hji)
    simp only [hne, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at he
    rw [he.1, he.2, evalGI_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Linear independence of `Sum.elim` from a concatenated `giCheckDuals` certificate. -/
lemma linearIndependent_sum_elim_of_giCheckDuals {n : ℕ} {xs ys duals : List GIForm}
    (h : giCheckDuals n (xs ++ ys) duals = true) :
    LinearIndependent ℂ (Sum.elim
      (fun j : Fin xs.length => evalGIForm n (xs.getD j.val []))
      (fun l : Fin ys.length => evalGIForm n (ys.getD l.val []))) := by
  have hLI := linearIndependent_of_giCheckDuals h
  let e : Fin xs.length ⊕ Fin ys.length ≃ Fin (xs ++ ys).length :=
    { toFun := Sum.elim
        (fun j => ⟨j.val, by rw [List.length_append]; omega⟩)
        (fun l => ⟨xs.length + l.val, by rw [List.length_append]; omega⟩)
      invFun := fun k =>
        if hk : k.val < xs.length then Sum.inl ⟨k.val, hk⟩
        else Sum.inr ⟨k.val - xs.length, by
          have h1 := k.isLt; have h2 : (xs ++ ys).length = xs.length + ys.length := List.length_append; omega⟩
      left_inv := by
        rintro (j | l)
        · simp [j.isLt]
        · have hnot : ¬ xs.length + l.val < xs.length := by omega
          simp [hnot]
      right_inv := by
        intro k
        by_cases hk : k.val < xs.length
        · simp [hk]
        · simp only [hk, ↓reduceDIte, Sum.elim_inr]
          ext; dsimp; omega }
  have hcomp : Sum.elim
      (fun j : Fin xs.length => evalGIForm n (xs.getD j.val []))
      (fun l : Fin ys.length => evalGIForm n (ys.getD l.val [])) =
      (fun k : Fin (xs ++ ys).length => evalGIForm n ((xs ++ ys).getD k.val [])) ∘ e := by
    funext s
    rcases s with j | l
    · change evalGIForm n (xs.getD j.val []) = evalGIForm n ((xs ++ ys).getD j.val [])
      have h1 : (xs ++ ys).getD j.val [] = (xs ++ ys)[j.val]'(by rw [List.length_append]; omega) := by
        simp [List.getD_eq_getElem?_getD, List.length_append, show j.val < xs.length + ys.length by omega]
      have h2 : xs.getD j.val [] = xs[j.val]'j.isLt := by simp [List.getD_eq_getElem?_getD, j.isLt]
      rw [h1, h2, List.getElem_append_left j.isLt]
    · change evalGIForm n (ys.getD l.val []) = evalGIForm n ((xs ++ ys).getD (xs.length + l.val) [])
      have hlt : xs.length + l.val < (xs ++ ys).length := by rw [List.length_append]; omega
      have h1 : (xs ++ ys).getD (xs.length + l.val) [] = (xs ++ ys)[xs.length + l.val]'hlt := by
        simp [List.getD_eq_getElem?_getD]
      have h2 : ys.getD l.val [] = ys[l.val]'l.isLt := by simp [List.getD_eq_getElem?_getD, l.isLt]
      rw [h1, h2, List.getElem_append_right (Nat.le_add_right _ _)]
      simp
  rw [hcomp]
  exact hLI.comp e e.injective

/-- Certificate for kernel & image of `∂̄` on `(p, q)` or `d` on total degree `k`. -/
structure GIKerImCert where
  kb : List GIForm
  pivK : List (ℕ × ℕ)
  pre : List GIForm
  pivI : List (ℕ × ℕ)

/-- Certificate for `HasRankD1 d p q r`. -/
structure GIRankD1Cert where
  v : List GIForm
  u : List GIForm
  w : List GIForm
  dualsVU : List GIForm
  dualsVI : List GIForm

def checkDelBarBlock (n : ℕ) (dGenGI : ℕ → GIForm) (p q dimPQ : ℕ) (c : GIKerImCert) : Bool :=
  (c.kb.length + c.pre.length == dimPQ) &&
  c.kb.all (fun f => giValid n f && giIsBideg n p q f && giDelBar n p q dGenGI f == []) &&
  c.pre.all (fun f => giValid n f && giIsBideg n p q f) &&
  giCheckPivots n c.kb c.pivK &&
  giCheckPivots n (c.pre.map (giDelBar n p q dGenGI)) c.pivI

def checkExtDerivBlock (n : ℕ) (dGenGI : ℕ → GIForm) (k dimK : ℕ) (c : GIKerImCert) : Bool :=
  (c.kb.length + c.pre.length == dimK) &&
  c.kb.all (fun f => giValid n f && giIsTotDeg n k f && giExtDeriv n dGenGI f == []) &&
  c.pre.all (fun f => giValid n f && giIsTotDeg n k f) &&
  giCheckPivots n c.kb c.pivK &&
  giCheckPivots n (c.pre.map (giExtDeriv n dGenGI)) c.pivI

def checkRankD1Block (n : ℕ) (dGenGI : ℕ → GIForm) (p q r kDim : ℕ)
    (ibPrev : List GIForm) (c : GIRankD1Cert) : Bool :=
  (c.v.length == r) &&
  (c.v.length + c.u.length == kDim) &&
  (c.u.length == c.w.length) &&
  c.v.all (fun f => giValid n f && giIsBideg n p q f && giDelBar n p q dGenGI f == []) &&
  c.u.all (fun f => giValid n f && giIsBideg n p q f && giDelBar n p q dGenGI f == []) &&
  (if q == 0 then c.w.all (· == [])
   else c.w.all (fun f => giValid n f && giIsBideg n (p + 1) (q - 1) f)) &&
  (List.range c.u.length).all (fun l =>
    giDel n p q dGenGI (c.u.getD l []) ==
      if q == 0 then [] else giDelBar n (p + 1) (q - 1) dGenGI (c.w.getD l [])) &&
  giCheckDuals n (c.v ++ c.u) c.dualsVU &&
  giCheckDuals n ((c.v.map (giDel n p q dGenGI)) ++ ibPrev) c.dualsVI

lemma kerIm_delBar_of_check {n p q dimPQ : ℕ} {dGen : Fin n → BidegForm n} {dGenGI : ℕ → GIForm}
    (heq : ∀ i : Fin n, dGen i = evalGIForm n (dGenGI i.val))
    (hdV : ∀ i : Fin n, giValid n (dGenGI i.val) = true)
    (hDim : Module.finrank ℂ (SubspaceBideg n p q) = dimPQ)
    (c : GIKerImCert) (hchk : checkDelBarBlock n dGenGI p q dimPQ c = true) :
    let kb : Fin c.kb.length → BidegForm n := fun j => evalGIForm n (c.kb.getD j.val [])
    let ib : Fin c.pre.length → BidegForm n := fun j =>
      evalGIForm n ((c.pre.map (giDelBar n p q dGenGI)).getD j.val [])
    (LinearIndependent ℂ kb ∧
      ∀ x : BidegForm n, (IsBideg p q x ∧ delBar (extDeriv dGen) x = 0) ↔
        x ∈ Submodule.span ℂ (Set.range kb)) ∧
    (LinearIndependent ℂ ib ∧
      ∀ y : BidegForm n, (∃ x : BidegForm n, IsBideg p q x ∧ delBar (extDeriv dGen) x = y) ↔
        y ∈ Submodule.span ℂ (Set.range ib)) := by
  have hfun : dGen = fun i : Fin n => evalGIForm n (dGenGI i.val) := funext heq
  subst hfun
  unfold checkDelBarBlock at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hSum, hkbAll⟩, hpreAll⟩, hpivK⟩, hpivI⟩
  let L : BidegForm n →ₗ[ℂ] BidegForm n :=
    { toFun := delBar (extDeriv fun i : Fin n => evalGIForm n (dGenGI i.val))
      map_add' := delBar_add _
      map_smul' := fun r α => by simpa using delBar_smul _ r α }
  let kb : Fin c.kb.length → BidegForm n := fun j => evalGIForm n (c.kb.getD j.val [])
  let pre : Fin c.pre.length → BidegForm n := fun j => evalGIForm n (c.pre.getD j.val [])
  have hkbMem : ∀ j : Fin c.kb.length,
      giValid n (c.kb.getD j.val []) = true ∧ giIsBideg n p q (c.kb.getD j.val []) = true ∧
      giDelBar n p q dGenGI (c.kb.getD j.val []) = [] := by
    intro j
    have hget : c.kb.getD j.val [] = c.kb[j.val]'j.isLt := by simp [List.getD_eq_getElem?_getD, j.isLt]
    rw [hget]
    have h1 := hkbAll _ (List.getElem_mem j.isLt)
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  have hpreMem : ∀ j : Fin c.pre.length,
      giValid n (c.pre.getD j.val []) = true ∧ giIsBideg n p q (c.pre.getD j.val []) = true := by
    intro j
    have hget : c.pre.getD j.val [] = c.pre[j.val]'j.isLt := by simp [List.getD_eq_getElem?_getD, j.isLt]
    rw [hget]
    exact hpreAll _ (List.getElem_mem j.isLt)
  have hibEq : (fun j : Fin c.pre.length => L (pre j)) =
      (fun j : Fin c.pre.length => evalGIForm n ((c.pre.map (giDelBar n p q dGenGI)).getD j.val [])) := by
    funext j
    have hget1 : (c.pre.map (giDelBar n p q dGenGI)).getD j.val [] =
        giDelBar n p q dGenGI (c.pre[j.val]'j.isLt) := by
      simp [List.getD_eq_getElem?_getD]
    have hget2 : c.pre.getD j.val [] = c.pre[j.val]'j.isLt := by simp [List.getD_eq_getElem?_getD, j.isLt]
    dsimp only [L, pre]
    rw [hget1, ← hget2, evalGIForm_giDelBar hdV (hpreMem j).1 (hpreMem j).2]
    rfl
  have hkbLI : LinearIndependent ℂ kb := linearIndependent_of_giCheckPivots hpivK
  have hibLI_map := linearIndependent_of_giCheckPivots hpivI
  have hibLI : LinearIndependent ℂ (fun j : Fin c.pre.length => L (pre j)) := by
    rw [hibEq]
    let e : Fin c.pre.length ≃ Fin (c.pre.map (giDelBar n p q dGenGI)).length :=
      finCongr (by simp)
    exact hibLI_map.comp e e.injective
  have hRN := hasKerImDim_of_rank_nullity L (SubspaceBideg n p q) hDim kb
    (fun j => isBideg_evalGIForm (hkbMem j).2.1)
    (fun j => by
      change delBar (extDeriv fun i : Fin n => evalGIForm n (dGenGI i.val)) (evalGIForm n (c.kb.getD j.val [])) = 0
      rw [← evalGIForm_giDelBar hdV (hkbMem j).1 (hkbMem j).2.1, (hkbMem j).2.2]; rfl)
    hkbLI pre (fun j => isBideg_evalGIForm (hpreMem j).2) hibLI hSum
  rw [hibEq] at hRN
  exact hRN

lemma kerIm_extDeriv_of_check {n k dimK : ℕ} {dGen : Fin n → BidegForm n} {dGenGI : ℕ → GIForm}
    (heq : ∀ i : Fin n, dGen i = evalGIForm n (dGenGI i.val))
    (hdV : ∀ i : Fin n, giValid n (dGenGI i.val) = true)
    (hDim : Module.finrank ℂ (SubspaceTotDeg n k) = dimK)
    (c : GIKerImCert) (hchk : checkExtDerivBlock n dGenGI k dimK c = true) :
    let kb : Fin c.kb.length → BidegForm n := fun j => evalGIForm n (c.kb.getD j.val [])
    let ib : Fin c.pre.length → BidegForm n := fun j =>
      evalGIForm n ((c.pre.map (giExtDeriv n dGenGI)).getD j.val [])
    (LinearIndependent ℂ kb ∧
      ∀ x : BidegForm n, (IsTotDeg k x ∧ extDeriv dGen x = 0) ↔
        x ∈ Submodule.span ℂ (Set.range kb)) ∧
    (LinearIndependent ℂ ib ∧
      ∀ y : BidegForm n, (∃ x : BidegForm n, IsTotDeg k x ∧ extDeriv dGen x = y) ↔
        y ∈ Submodule.span ℂ (Set.range ib)) := by
  have hfun : dGen = fun i : Fin n => evalGIForm n (dGenGI i.val) := funext heq
  subst hfun
  unfold checkExtDerivBlock at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hSum, hkbAll⟩, hpreAll⟩, hpivK⟩, hpivI⟩
  let L : BidegForm n →ₗ[ℂ] BidegForm n :=
    { toFun := extDeriv fun i : Fin n => evalGIForm n (dGenGI i.val)
      map_add' := extDeriv_add _
      map_smul' := fun r α => by simpa using extDeriv_smul _ r α }
  let kb : Fin c.kb.length → BidegForm n := fun j => evalGIForm n (c.kb.getD j.val [])
  let pre : Fin c.pre.length → BidegForm n := fun j => evalGIForm n (c.pre.getD j.val [])
  have hkbMem : ∀ j : Fin c.kb.length,
      giValid n (c.kb.getD j.val []) = true ∧ giIsTotDeg n k (c.kb.getD j.val []) = true ∧
      giExtDeriv n dGenGI (c.kb.getD j.val []) = [] := by
    intro j
    have hget : c.kb.getD j.val [] = c.kb[j.val]'j.isLt := by simp [List.getD_eq_getElem?_getD, j.isLt]
    rw [hget]
    have h1 := hkbAll _ (List.getElem_mem j.isLt)
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  have hpreMem : ∀ j : Fin c.pre.length,
      giValid n (c.pre.getD j.val []) = true ∧ giIsTotDeg n k (c.pre.getD j.val []) = true := by
    intro j
    have hget : c.pre.getD j.val [] = c.pre[j.val]'j.isLt := by simp [List.getD_eq_getElem?_getD, j.isLt]
    rw [hget]
    exact hpreAll _ (List.getElem_mem j.isLt)
  have hibEq : (fun j : Fin c.pre.length => L (pre j)) =
      (fun j : Fin c.pre.length => evalGIForm n ((c.pre.map (giExtDeriv n dGenGI)).getD j.val [])) := by
    funext j
    have hget1 : (c.pre.map (giExtDeriv n dGenGI)).getD j.val [] =
        giExtDeriv n dGenGI (c.pre[j.val]'j.isLt) := by
      simp [List.getD_eq_getElem?_getD]
    have hget2 : c.pre.getD j.val [] = c.pre[j.val]'j.isLt := by simp [List.getD_eq_getElem?_getD, j.isLt]
    dsimp only [L, pre]
    rw [hget1, ← hget2, evalGIForm_giExtDeriv hdV (hpreMem j).1]
    rfl
  have hkbLI : LinearIndependent ℂ kb := linearIndependent_of_giCheckPivots hpivK
  have hibLI_map := linearIndependent_of_giCheckPivots hpivI
  have hibLI : LinearIndependent ℂ (fun j : Fin c.pre.length => L (pre j)) := by
    rw [hibEq]
    let e : Fin c.pre.length ≃ Fin (c.pre.map (giExtDeriv n dGenGI)).length :=
      finCongr (by simp)
    exact hibLI_map.comp e e.injective
  have hRN := hasKerImDim_of_rank_nullity L (SubspaceTotDeg n k) hDim kb
    (fun j => isTotDeg_evalGIForm (hkbMem j).2.1)
    (fun j => by
      change extDeriv (fun i : Fin n => evalGIForm n (dGenGI i.val)) (evalGIForm n (c.kb.getD j.val [])) = 0
      rw [← evalGIForm_giExtDeriv hdV (hkbMem j).1, (hkbMem j).2.2]; rfl)
    hkbLI pre (fun j => isTotDeg_evalGIForm (hpreMem j).2) hibLI hSum
  rw [hibEq] at hRN
  exact hRN

lemma hasRankD1_of_check {n p q r kDim : ℕ} {dGen : Fin n → BidegForm n} {dGenGI : ℕ → GIForm}
    (heq : ∀ i : Fin n, dGen i = evalGIForm n (dGenGI i.val))
    (hdV : ∀ i : Fin n, giValid n (dGenGI i.val) = true)
    (kb : Fin kDim → BidegForm n) (hkbLI : LinearIndependent ℂ kb)
    (hker : ∀ x : BidegForm n, (IsBideg p q x ∧ delBar (extDeriv dGen) x = 0) ↔
      x ∈ Submodule.span ℂ (Set.range kb))
    (ibPrev : List GIForm)
    (him : ∀ y : BidegForm n,
      (y = 0 ∨ (1 ≤ q ∧ ∃ z : BidegForm n, IsBideg (p + 1) (q - 1) z ∧ delBar (extDeriv dGen) z = y)) ↔
        y ∈ Submodule.span ℂ (Set.range (fun l : Fin ibPrev.length => evalGIForm n (ibPrev.getD l.val []))))
    (c : GIRankD1Cert)
    (hchk : checkRankD1Block n dGenGI p q r kDim ibPrev c = true) :
    HasRankD1 (extDeriv dGen) p q r := by
  have hfun : dGen = fun i : Fin n => evalGIForm n (dGenGI i.val) := funext heq
  subst hfun
  unfold checkRankD1Block at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hrEq, hSum⟩, huw⟩, hvAll⟩, huAll⟩, hwAll⟩, hdelEq⟩, hVU⟩, hVI⟩
  subst hrEq
  let v : Fin c.v.length → BidegForm n := fun j => evalGIForm n (c.v.getD j.val [])
  let u : Fin c.u.length → BidegForm n := fun l => evalGIForm n (c.u.getD l.val [])
  let ib : Fin ibPrev.length → BidegForm n := fun l => evalGIForm n (ibPrev.getD l.val [])
  have hvMem : ∀ j : Fin c.v.length,
      giValid n (c.v.getD j.val []) = true ∧ giIsBideg n p q (c.v.getD j.val []) = true ∧
      giDelBar n p q dGenGI (c.v.getD j.val []) = [] := by
    intro j
    have hget : c.v.getD j.val [] = c.v[j.val]'j.isLt := by simp [List.getD_eq_getElem?_getD, j.isLt]
    rw [hget]; have h1 := hvAll _ (List.getElem_mem j.isLt); exact ⟨h1.1.1, h1.1.2, h1.2⟩
  have huMem : ∀ l : Fin c.u.length,
      giValid n (c.u.getD l.val []) = true ∧ giIsBideg n p q (c.u.getD l.val []) = true ∧
      giDelBar n p q dGenGI (c.u.getD l.val []) = [] := by
    intro l
    have hget : c.u.getD l.val [] = c.u[l.val]'l.isLt := by simp [List.getD_eq_getElem?_getD, l.isLt]
    rw [hget]; have h1 := huAll _ (List.getElem_mem l.isLt); exact ⟨h1.1.1, h1.1.2, h1.2⟩
  have hvCond : ∀ j : Fin c.v.length, IsBideg p q (v j) ∧
      delBar (extDeriv fun i : Fin n => evalGIForm n (dGenGI i.val)) (v j) = 0 := by
    intro j
    refine ⟨isBideg_evalGIForm (hvMem j).2.1, ?_⟩
    dsimp only [v]
    rw [← evalGIForm_giDelBar hdV (hvMem j).1 (hvMem j).2.1, (hvMem j).2.2]; rfl
  have huCond : ∀ l : Fin c.u.length, IsBideg p q (u l) ∧
      delBar (extDeriv fun i : Fin n => evalGIForm n (dGenGI i.val)) (u l) = 0 := by
    intro l
    refine ⟨isBideg_evalGIForm (huMem l).2.1, ?_⟩
    dsimp only [u]
    rw [← evalGIForm_giDelBar hdV (huMem l).1 (huMem l).2.1, (huMem l).2.2]; rfl
  have huIm : ∀ l : Fin c.u.length,
      del (extDeriv fun i : Fin n => evalGIForm n (dGenGI i.val)) (u l) ∈
        Submodule.span ℂ (Set.range ib) := by
    intro l
    rw [← him]
    have he := hdelEq l.val l.isLt
    dsimp only [u]
    rw [← evalGIForm_giDel hdV (huMem l).1 (huMem l).2.1, he]
    by_cases hq : q = 0
    · left; simp [hq, evalGIForm]
    · right
      have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq
      simp only [hq, ↓reduceIte, List.all_eq_true, Bool.and_eq_true] at hwAll ⊢
      have hlW : l.val < c.w.length := huw ▸ l.isLt
      have hget : c.w.getD l.val [] = c.w[l.val]'hlW := by simp [List.getD_eq_getElem?_getD, hlW]
      have hwM : giValid n (c.w.getD l.val []) = true ∧
          giIsBideg n (p + 1) (q - 1) (c.w.getD l.val []) = true := by
        rw [hget]; exact hwAll _ (List.getElem_mem hlW)
      refine ⟨hq1, evalGIForm n (c.w.getD l.val []), isBideg_evalGIForm hwM.2, ?_⟩
      exact (evalGIForm_giDelBar hdV hwM.1 hwM.2).symm
  have hVU_LI : LinearIndependent ℂ (Sum.elim v u) :=
    linearIndependent_sum_elim_of_giCheckDuals hVU
  have hVI_map := linearIndependent_sum_elim_of_giCheckDuals hVI
  have hVI_LI : LinearIndependent ℂ (Sum.elim
      (fun j : Fin c.v.length => del (extDeriv fun i : Fin n => evalGIForm n (dGenGI i.val)) (v j)) ib) := by
    let e : Fin c.v.length ⊕ Fin ibPrev.length ≃
        Fin (c.v.map (giDel n p q dGenGI)).length ⊕ Fin ibPrev.length :=
      Equiv.sumCongr (finCongr (by simp)) (Equiv.refl _)
    have hcomp : Sum.elim
        (fun j : Fin c.v.length => del (extDeriv fun i : Fin n => evalGIForm n (dGenGI i.val)) (v j)) ib =
        Sum.elim
          (fun j : Fin (c.v.map (giDel n p q dGenGI)).length =>
            evalGIForm n ((c.v.map (giDel n p q dGenGI)).getD j.val [])) ib ∘ e := by
      funext s
      rcases s with j | l
      · simp only [Sum.elim_inl, Function.comp_apply, e, Equiv.sumCongr_apply, Sum.map_inl,
          finCongr_apply, Fin.val_cast]
        have hget1 : (c.v.map (giDel n p q dGenGI)).getD j.val [] =
            giDel n p q dGenGI (c.v[j.val]'j.isLt) := by simp [List.getD_eq_getElem?_getD]
        have hget2 : c.v.getD j.val [] = c.v[j.val]'j.isLt := by simp [List.getD_eq_getElem?_getD, j.isLt]
        dsimp only [v]
        rw [hget1, ← hget2, evalGIForm_giDel hdV (hvMem j).1 (hvMem j).2.1]
      · rfl
    rw [hcomp]
    exact hVI_map.comp e e.injective
  exact hasRankD1_of_witnesses _ kb hkbLI hker ib him v hvCond u huCond huIm hVU_LI hSum hVI_LI

end StelzigBetti
end
