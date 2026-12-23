/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Chronological.Laplace
import SkewCoframeRigidity.Chronological.Colored

/-!
# Colored shears on the slot space

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Chronological departure colors»
(`thm:chronological-periods`): the one-particle matrix `hopC d c` of the hops of color `c`
modulo `2d`, its shear `1 + a·hopC d c` (the hop matrix squares to zero), and products of such
shears.

A slot matrix is `d`-good if it is lower triangular and commutes with the shift of the content
by `d` positions, `slotZ ^ d`.  Colored hops depart slots of a fixed residue modulo `2d`, so a
colored shear is `d`-good (`colorGood_shearC`), and so is the extra shear `1 + e` that hops every
even slot (`colorGood_one_add_slotE`).  The odd and even blocks of a `d`-good matrix are lower
triangular and commute with the content shift `S^d` (`ColorGood.oddBlock_comm`).  If every
parameter of a product of colored shears is nilpotent, the odd block of the product followed by
`1 + e` has unit determinant (`isUnit_det_oddBlock`).

Sorry-free.
-/

namespace SkewCoframeRigidity.Chronological

open SkewParityWord Finset

variable {N : ℕ} {R : Type*} [CommRing R]

/-! ## The slot shift and slot classes -/

theorem slotHopB_apply (f : SlotClass) (a b : Fin (nSlots N)) :
    slotHopB (N := N) (R := R) f a b = if a.1 = b.1 + 1 ∧ f b.1 = true then 1 else 0 := rfl

/-- The shift of the slots by `2j`: entry one at `(a, b)` when `a = b + 2j`. -/
theorem slotZ_pow_apply (j : ℕ) (a b : Fin (nSlots N)) :
    (slotZ N R ^ j) a b = if a.1 = b.1 + 2 * j then 1 else 0 := by
  induction j generalizing a b with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ j ih =>
    rw [pow_succ', slotZ_mul_apply]
    by_cases h : 2 ≤ a.1
    · rw [dite_eq_left h, ih]
      simp only []
      split_ifs <;> first | rfl | (exfalso; omega)
    · rw [dite_eq_right h]
      split_ifs with h1
      · omega
      · rfl

theorem mul_slotZ_pow_apply (A : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) (j : ℕ)
    (a b : Fin (nSlots N)) :
    (A * slotZ N R ^ j) a b = if h : b.1 + 2 * j < nSlots N then A a ⟨b.1 + 2 * j, h⟩ else 0 := by
  rw [Matrix.mul_apply, sum_fin_single (b.1 + 2 * j)]
  · by_cases h : b.1 + 2 * j < nSlots N
    · simp [slotZ_pow_apply, h]
    · simp [h]
  · intro m hm
    rw [slotZ_pow_apply, ite_eq_right_iff.2 (by omega), mul_zero]

theorem slotZ_pow_mul_apply (A : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) (j : ℕ)
    (a b : Fin (nSlots N)) :
    (slotZ N R ^ j * A) a b =
      if h : 2 * j ≤ a.1 then A ⟨a.1 - 2 * j, by have := a.isLt; omega⟩ b else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : 2 * j ≤ a.1
  · rw [sum_fin_single (a.1 - 2 * j)]
    · have : a.1 - 2 * j < nSlots N := by have := a.isLt; omega
      simp [slotZ_pow_apply, this, h]
    · intro m hm
      rw [slotZ_pow_apply, ite_eq_right_iff.2 (by omega), zero_mul]
  · rw [dite_eq_right h]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [slotZ_pow_apply, ite_eq_right_iff.2 (by omega), zero_mul]

/-- A slot class invariant under the shift of the slots by `2d` gives a one-particle matrix that
commutes with the shift of the content by `d` positions. -/
theorem slotHopB_mul_slotZ_pow (f : SlotClass) (d : ℕ) (hf : ∀ s, f (s + 2 * d) = f s) :
    slotHopB (N := N) (R := R) f * slotZ N R ^ d = slotZ N R ^ d * slotHopB f := by
  ext a b
  rw [mul_slotZ_pow_apply, slotZ_pow_mul_apply]
  have ha := a.isLt
  simp only [slotHopB_apply]
  by_cases h1 : b.1 + 2 * d < nSlots N
  · by_cases h2 : 2 * d ≤ a.1
    · rw [dite_eq_left h1, dite_eq_left h2]
      simp only [hf]
      by_cases h3 : a.1 = b.1 + 2 * d + 1 ∧ f b.1 = true
      · have h4 : a.1 - 2 * d = b.1 + 1 ∧ f b.1 = true := ⟨by omega, h3.2⟩
        rw [ite_eq_left h3, ite_eq_left h4]
      · have h4 : ¬ (a.1 - 2 * d = b.1 + 1 ∧ f b.1 = true) := fun h ↦ h3 ⟨by omega, h.2⟩
        rw [ite_eq_right h3, ite_eq_right h4]
    · rw [dite_eq_left h1, dite_eq_right h2]
      rw [ite_eq_right (fun h ↦ by omega)]
  · rw [dite_eq_right h1]
    by_cases h2 : 2 * d ≤ a.1
    · rw [dite_eq_left h2]
      rw [ite_eq_right (fun h ↦ by omega)]
    · rw [dite_eq_right h2]

/-- A one-particle matrix of a slot class whose hops cannot be repeated squares to zero. -/
theorem slotHopB_mul_self (f : SlotClass) (hf : ∀ s, f s = true → f (s + 1) = false) :
    slotHopB (N := N) (R := R) f * slotHopB f = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_zero fun m _ ↦ ?_).trans (by simp)
  simp only [slotHopB_apply]
  by_cases h1 : m.1 = b.1 + 1 ∧ f b.1 = true
  · have := hf b.1 h1.2
    rw [ite_eq_right_iff.2 (fun h ↦ by rw [h1.1] at h; simp [this] at h), zero_mul]
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h h1), mul_zero]

/-- The naturality of the one-particle matrix of a slot class. -/
theorem slotHopB_map {R' : Type*} [CommRing R'] (φ : R →+* R') (f : SlotClass) :
    (slotHopB (N := N) (R := R) f).map φ = slotHopB f := by
  ext a b
  simp only [Matrix.map_apply, slotHopB_apply]
  split_ifs <;> simp

/-! ## Colored shears -/

/-- The one-particle matrix of the hops of color `c`: slot `s ↦ s + 1` for `s ≡ c (mod 2d)`. -/
def hopC (d : ℕ) (c : Fin (2 * d)) : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R :=
  slotHopB (colorClass d c)

/-- The shear `1 + a·hopC d c` of a color. -/
def shearC (d : ℕ) (c : Fin (2 * d)) (a : R) : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R :=
  1 + a • hopC d c

/-- The product of shears along a chronological list of `(color, parameter)`: the first entry
acts first. -/
def shearProdC (d : ℕ) : List (Fin (2 * d) × R) → Matrix (Fin (nSlots N)) (Fin (nSlots N)) R
  | [] => 1
  | x :: l => shearProdC d l * shearC d x.1 x.2

theorem shearProdC_append_singleton (d : ℕ) (l : List (Fin (2 * d) × R)) (x : Fin (2 * d) × R) :
    shearProdC d (l ++ [x]) = shearC d x.1 x.2 * shearProdC (N := N) d l := by
  induction l with
  | nil => simp [shearProdC]
  | cons y l ih => simp only [List.cons_append, shearProdC, ih, Matrix.mul_assoc]

theorem shearC_map {R' : Type*} [CommRing R'] (φ : R →+* R') (d : ℕ) (c : Fin (2 * d)) (a : R) :
    (shearC (N := N) d c a).map φ = shearC d c (φ a) := by
  ext s t
  have h := congrFun (congrFun (slotHopB_map (N := N) φ (colorClass d c)) s) t
  simp only [Matrix.map_apply] at h
  simp only [shearC, hopC, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, map_add, map_mul, h]
  split_ifs <;> simp

theorem shearProdC_map {R' : Type*} [CommRing R'] (φ : R →+* R') (d : ℕ)
    (l : List (Fin (2 * d) × R)) :
    (shearProdC (N := N) d l).map φ = shearProdC (N := N) d (l.map fun x ↦ (x.1, φ x.2)) := by
  induction l with
  | nil => simp [shearProdC]
  | cons x l ih =>
    simp only [shearProdC, List.map_cons, Matrix.map_mul, ih, shearC_map]

/-- A product of shears with all parameters zero is the identity. -/
theorem shearProdC_zero (d : ℕ) (l : List (Fin (2 * d) × R)) (hl : ∀ x ∈ l, x.2 = 0) :
    shearProdC (N := N) d l = 1 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [shearProdC, ih (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)),
      shearC, hl x List.mem_cons_self, zero_smul, add_zero, Matrix.mul_one]

/-- A colored hop is not repeated: the departure slot `s + 1` has residue `c + 1`, never `c`. -/
theorem colorClass_succ (d : ℕ) (hd : 0 < d) (c : Fin (2 * d)) (s : ℕ)
    (h : colorClass d c s = true) : colorClass d c (s + 1) = false := by
  simp only [colorClass, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
  intro h2
  have h3 : (s + 1) % (2 * d) = s % (2 * d) := by rw [h, h2]
  have h4 : (2 * d) ∣ (s + 1) - s :=
    (Nat.modEq_iff_dvd' (by omega)).1 (Nat.ModEq.symm h3)
  have h5 : (s + 1) - s = 1 := by omega
  rw [h5] at h4
  have := Nat.le_of_dvd one_pos h4
  omega

/-- A colored hop matrix squares to zero, so its shear `1 + a·hopC d c` is an exponential.

**No consumer here:** the paper's step `e² = 0` for a colored hop, recorded for the statement;
the square-zero blocks of the converse are `Dmat_mul_self` and `Tmat_mul_self`. -/
theorem hopC_mul_self (d : ℕ) (hd : 0 < d) (c : Fin (2 * d)) :
    hopC (N := N) (R := R) d c * hopC d c = 0 :=
  slotHopB_mul_self _ (colorClass_succ d hd c)

/-! ## The `d`-good matrices -/

/-- A slot matrix is `d`-good if it is lower triangular and commutes with the shift of the
content by `d` positions. -/
structure ColorGood (d : ℕ) (g : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) : Prop where
  lower : ∀ a b : Fin (nSlots N), a < b → g a b = 0
  comm : g * slotZ N R ^ d = slotZ N R ^ d * g

theorem ColorGood.one (d : ℕ) : ColorGood (N := N) (R := R) d 1 :=
  ⟨fun a b h ↦ by simp [h.ne], by simp⟩

theorem ColorGood.mul {d : ℕ} {g h : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R}
    (hg : ColorGood d g) (hh : ColorGood d h) : ColorGood d (g * h) := by
  refine ⟨fun a b hab ↦ ?_, ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm : a < m
    · rw [hg.lower a m hm, zero_mul]
    · rw [hh.lower m b (lt_of_le_of_lt (not_lt.1 hm) hab), mul_zero]
  · rw [Matrix.mul_assoc, hh.comm, ← Matrix.mul_assoc, hg.comm, Matrix.mul_assoc]

/-- The shear of a slot class invariant under the shift by `2d` is `d`-good. -/
theorem colorGood_one_add_smul (d : ℕ) (f : SlotClass) (hf : ∀ s, f (s + 2 * d) = f s) (a : R) :
    ColorGood (N := N) d (1 + a • slotHopB (N := N) (R := R) f) := by
  refine ⟨fun x y hxy ↦ ?_, ?_⟩
  · simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, slotHopB_apply, smul_eq_mul]
    have h1 : x ≠ y := hxy.ne
    have h2 : ¬ x.1 = y.1 + 1 := by have := Fin.lt_def.1 hxy; omega
    simp [h1, h2]
  · rw [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      slotHopB_mul_slotZ_pow f d hf]

theorem colorGood_shearC (d : ℕ) (c : Fin (2 * d)) (a : R) :
    ColorGood (N := N) d (shearC d c a) :=
  colorGood_one_add_smul d (colorClass d c) (fun s ↦ by
    simp only [colorClass, Nat.add_mod_right]) a

theorem colorGood_shearProdC (d : ℕ) (l : List (Fin (2 * d) × R)) :
    ColorGood (N := N) d (shearProdC d l) := by
  induction l with
  | nil => exact ColorGood.one d
  | cons x l ih => exact ih.mul (colorGood_shearC d x.1 x.2)

/-- The extra shear `1 + e` hopping every even slot. -/
theorem slotE_eq_slotHopB : slotE N R = slotHopB (letterClass Letter.O) := by
  ext a b
  simp only [slotE, slotHopB_apply, Matrix.of_apply, letterClass, letterOf]
  split_ifs <;> simp_all

theorem colorGood_one_add_slotE (d : ℕ) :
    ColorGood (N := N) (R := R) d (1 + slotE N R) := by
  have := colorGood_one_add_smul (N := N) (R := R) d (letterClass Letter.O) (fun s ↦ by
    simp only [letterClass, letterOf]
    have : (s + 2 * d) % 2 = s % 2 := by omega
    simp [this]) 1
  rwa [one_smul, ← slotE_eq_slotHopB] at this

/-! ## Blocks of a `d`-good matrix -/

/-- The shift of the content by one position. -/
def contentShift (N : ℕ) (R : Type*) [CommRing R] : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.of fun x y ↦ if x.1 = y.1 + 1 then 1 else 0

theorem contentShift_pow_apply (j : ℕ) (x y : Fin (N + 1)) :
    (contentShift N R ^ j) x y = if x.1 = y.1 + j then 1 else 0 := by
  induction j generalizing x y with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ j ih =>
    rw [pow_succ', Matrix.mul_apply]
    by_cases h : 1 ≤ x.1
    · rw [Finset.sum_eq_single (⟨x.1 - 1, by have := x.isLt; omega⟩ : Fin (N + 1))]
      · rw [ih]
        have hc : (contentShift N R) x ⟨x.1 - 1, by have := x.isLt; omega⟩ = 1 := by
          simp only [contentShift, Matrix.of_apply]
          rw [ite_eq_left (show x.1 = x.1 - 1 + 1 by omega)]
        rw [hc, one_mul]
        change (if x.1 - 1 = y.1 + j then (1 : R) else 0) = _
        by_cases h3 : x.1 - 1 = y.1 + j
        · rw [ite_eq_left h3, ite_eq_left (by omega)]
        · rw [ite_eq_right h3, ite_eq_right (by omega)]
      · intro m _ hm
        simp only [contentShift, Matrix.of_apply]
        rw [ite_eq_right_iff.2 (fun h' ↦ absurd (Fin.ext (by simp; omega)) hm), zero_mul]
      · simp
    · refine (Finset.sum_eq_zero fun m _ ↦ ?_).trans ?_
      · simp only [contentShift, Matrix.of_apply]
        rw [ite_eq_right_iff.2 (fun h' ↦ by omega), zero_mul]
      · rw [ite_eq_right_iff.2 (fun h' ↦ by omega)]

theorem mul_contentShift_pow_apply (A : Matrix (Fin (N + 1)) (Fin (N + 1)) R) (j : ℕ)
    (x y : Fin (N + 1)) :
    (A * contentShift N R ^ j) x y = if h : y.1 + j < N + 1 then A x ⟨y.1 + j, h⟩ else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : y.1 + j < N + 1
  · rw [dite_eq_left h, Finset.sum_eq_single (⟨y.1 + j, h⟩ : Fin (N + 1))]
    · simp [contentShift_pow_apply]
    · intro m _ hm
      rw [contentShift_pow_apply,
        ite_eq_right_iff.2 (fun h' ↦ absurd (Fin.ext (by simp; omega)) hm), mul_zero]
    · simp
  · rw [dite_eq_right h]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [contentShift_pow_apply, ite_eq_right_iff.2 (fun h' ↦ by have := m.isLt; omega), mul_zero]

theorem contentShift_pow_mul_apply (A : Matrix (Fin (N + 1)) (Fin (N + 1)) R) (j : ℕ)
    (x y : Fin (N + 1)) :
    (contentShift N R ^ j * A) x y =
      if h : j ≤ x.1 then A ⟨x.1 - j, by have := x.isLt; omega⟩ y else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : j ≤ x.1
  · rw [dite_eq_left h, Finset.sum_eq_single (⟨x.1 - j, by have := x.isLt; omega⟩ : Fin (N + 1))]
    · simp [contentShift_pow_apply, h]
    · intro m _ hm
      rw [contentShift_pow_apply,
        ite_eq_right_iff.2 (fun h' ↦ absurd (Fin.ext (by simp; omega)) hm), zero_mul]
    · simp
  · rw [dite_eq_right h]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [contentShift_pow_apply, ite_eq_right_iff.2 (fun h' ↦ by omega), zero_mul]

/-- The odd and even blocks of a `d`-good matrix commute with the shift of the content by `d`. -/
theorem ColorGood.oddBlock_comm {d : ℕ} {g : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R}
    (hg : ColorGood d g) :
    oddBlock g * contentShift N R ^ d = contentShift N R ^ d * oddBlock g := by
  ext x y
  have h := congrFun (congrFun hg.comm ⟨2 * x + 1, by have := x.isLt; simp only [nSlots]; omega⟩)
    ⟨2 * y, by have := y.isLt; simp only [nSlots]; omega⟩
  rw [mul_slotZ_pow_apply, slotZ_pow_mul_apply] at h
  rw [mul_contentShift_pow_apply, contentShift_pow_mul_apply]
  by_cases h1 : y.1 + d < N + 1
  · have h1' : 2 * y.1 + 2 * d < nSlots N := by simp only [nSlots]; omega
    rw [dite_eq_left h1'] at h
    rw [dite_eq_left h1]
    by_cases h2 : d ≤ x.1
    · rw [dite_eq_left (show 2 * d ≤ 2 * x.1 + 1 by omega)] at h
      rw [dite_eq_left h2]
      simp only [oddBlock, Matrix.of_apply]
      convert h using 2
      · exact Fin.ext (by simp; omega)
      · exact Fin.ext (by simp; omega)
    · rw [dite_eq_right (show ¬ 2 * d ≤ 2 * x.1 + 1 by omega)] at h
      rw [dite_eq_right h2]
      simp only [oddBlock, Matrix.of_apply]
      convert h using 2
      exact Fin.ext (by simp; omega)
  · have h1' : ¬ 2 * y.1 + 2 * d < nSlots N := by simp only [nSlots]; omega
    rw [dite_eq_right h1'] at h
    rw [dite_eq_right h1]
    by_cases h2 : d ≤ x.1
    · rw [dite_eq_left (show 2 * d ≤ 2 * x.1 + 1 by omega)] at h
      rw [dite_eq_left h2]
      have : oddBlock g ⟨x.1 - d, by have := x.isLt; omega⟩ y = 0 := by
        simp only [oddBlock, Matrix.of_apply]
        convert h.symm using 2
        exact Fin.ext (by simp; omega)
      exact this.symm
    · rw [dite_eq_right h2]

theorem ColorGood.evenBlock_comm {d : ℕ} {g : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R}
    (hg : ColorGood d g) :
    evenBlock g * contentShift N R ^ d = contentShift N R ^ d * evenBlock g := by
  ext x y
  have h := congrFun (congrFun hg.comm ⟨2 * x, by have := x.isLt; simp only [nSlots]; omega⟩)
    ⟨2 * y, by have := y.isLt; simp only [nSlots]; omega⟩
  rw [mul_slotZ_pow_apply, slotZ_pow_mul_apply] at h
  rw [mul_contentShift_pow_apply, contentShift_pow_mul_apply]
  by_cases h1 : y.1 + d < N + 1
  · have h1' : 2 * y.1 + 2 * d < nSlots N := by simp only [nSlots]; omega
    rw [dite_eq_left h1'] at h
    rw [dite_eq_left h1]
    by_cases h2 : d ≤ x.1
    · rw [dite_eq_left (show 2 * d ≤ 2 * x.1 by omega)] at h
      rw [dite_eq_left h2]
      simp only [evenBlock, Matrix.of_apply]
      convert h using 2
      · exact Fin.ext (by simp; omega)
      · exact Fin.ext (by simp; omega)
    · rw [dite_eq_right (show ¬ 2 * d ≤ 2 * x.1 by omega)] at h
      rw [dite_eq_right h2]
      simp only [evenBlock, Matrix.of_apply]
      convert h using 2
      exact Fin.ext (by simp; omega)
  · have h1' : ¬ 2 * y.1 + 2 * d < nSlots N := by simp only [nSlots]; omega
    rw [dite_eq_right h1'] at h
    rw [dite_eq_right h1]
    by_cases h2 : d ≤ x.1
    · rw [dite_eq_left (show 2 * d ≤ 2 * x.1 by omega)] at h
      rw [dite_eq_left h2]
      have : evenBlock g ⟨x.1 - d, by have := x.isLt; omega⟩ y = 0 := by
        simp only [evenBlock, Matrix.of_apply]
        convert h.symm using 2
        exact Fin.ext (by simp; omega)
      exact this.symm
    · rw [dite_eq_right h2]

theorem ColorGood.oddBlock_lower {d : ℕ} {g : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R}
    (hg : ColorGood d g) (x y : Fin (N + 1)) (h : x < y) : oddBlock g x y = 0 := by
  simp only [oddBlock, Matrix.of_apply]
  exact hg.lower _ _ (by have := Fin.lt_def.1 h; simp only [Fin.lt_def]; omega)

theorem ColorGood.evenBlock_lower {d : ℕ} {g : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R}
    (hg : ColorGood d g) (x y : Fin (N + 1)) (h : x < y) : evenBlock g x y = 0 := by
  simp only [evenBlock, Matrix.of_apply]
  exact hg.lower _ _ (by have := Fin.lt_def.1 h; simp only [Fin.lt_def]; omega)

/-! ## The odd block of a product of nilpotent shears -/

/-- The odd block of the extra shear `1 + e` is the identity. -/
theorem oddBlock_one_add_slotE : oddBlock (N := N) (1 + slotE N R) = 1 := by
  ext x y
  simp only [oddBlock, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, slotE, Fin.ext_iff,
    Matrix.one_apply]
  by_cases h : x.1 = y.1
  · simp [h]
  · have : ¬ 2 * x.1 + 1 = 2 * y.1 := by omega
    have h2 : ¬ 2 * x.1 + 1 = 2 * y.1 + 1 := by omega
    simp [this, h]

/-- The odd block of a product of shears with nilpotent parameters, followed by the extra shear
`1 + e`, has unit determinant: modulo the nilradical every shear is the identity. -/
theorem isUnit_det_oddBlock (d : ℕ) (l : List (Fin (2 * d) × R)) (hl : ∀ x ∈ l, x.2 * x.2 = 0) :
    IsUnit (oddBlock (N := N) (shearProdC d l * (1 + slotE N R))).det := by
  set π : R →+* R ⧸ nilradical R := Ideal.Quotient.mk (nilradical R) with hπ
  have hzero : ∀ x ∈ l, π x.2 = 0 := by
    intro x hx
    rw [hπ, Ideal.Quotient.eq_zero_iff_mem, mem_nilradical]
    exact ⟨2, by rw [pow_two]; exact hl x hx⟩
  have hmap : ((shearProdC (N := N) d l * (1 + slotE N R)).map π) =
      1 + slotE N (R ⧸ nilradical R) := by
    rw [Matrix.map_mul, shearProdC_map, shearProdC_zero, Matrix.one_mul]
    · ext a b
      have := congrFun (congrFun (slotOf_map (N := N) π Letter.O) a) b
      simp only [slotOf, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, map_add] at this ⊢
      rw [this]
      congr 1
      split_ifs <;> simp
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hzero y hy
  have hblk : (oddBlock (N := N) (shearProdC d l * (1 + slotE N R))).map π = 1 := by
    have : (oddBlock (N := N) (shearProdC d l * (1 + slotE N R))).map π =
        oddBlock (((shearProdC (N := N) d l * (1 + slotE N R))).map π) := by
      ext x y; simp [oddBlock]
    rw [this, hmap, oddBlock_one_add_slotE]
  have hdet : π (oddBlock (N := N) (shearProdC d l * (1 + slotE N R))).det = 1 := by
    rw [RingHom.map_det]
    have := hblk
    simp only [RingHom.mapMatrix_apply, this, Matrix.det_one]
  have hn : (oddBlock (N := N) (shearProdC d l * (1 + slotE N R))).det - 1 ∈ nilradical R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
    have : (Ideal.Quotient.mk (nilradical R))
        (oddBlock (N := N) (shearProdC d l * (1 + slotE N R))).det = 1 := hdet
    rw [this, sub_self]
  have := (mem_nilradical.1 hn).isUnit_one_add
  rwa [add_sub_cancel] at this

end SkewCoframeRigidity.Chronological
