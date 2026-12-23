/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Algebra.Polynomial.Coeff
import SkewCornerDescent.Matrix.ResidueProtectedGenerator
import SkewCornerDescent.Matrix.ResidueBandFractions
import SkewRestorationBash.MixedPrivateBirth

/-!
# Noncancellation in the first coframe product birth

In `rs:product-birth` both directed readings use one tied raw alphabet.  Lexicographic
leading signs therefore have to be taken on the same finite raw coordinates in all terms.
The finite convolution below identifies which products can contribute at the first order;
the leading-sign calculation proves their sum is not zero, including repeated raws.
-/

open scoped BigOperators MonomialOrder

namespace SkewRestorationBash

section LeadingSigns

open MvPolynomial

variable {σ K : Type*} [Field K]

/-- Positivity at the common lexicographic leading term, expressed by a fraction with
positive leading numerator and denominator.  The target field itself need not carry
an order. -/
def BirthLeadingPositive (m : MonomialOrder σ) (φ : MvPolynomial σ ℚ →+* K) (x : K) : Prop :=
  ∃ a b : MvPolynomial σ ℚ, x = φ a / φ b ∧ 0 < m.leadingCoeff a ∧ 0 < m.leadingCoeff b

private theorem leading_positive_poly_add (m : MonomialOrder σ) {a b : MvPolynomial σ ℚ}
    (ha : 0 < m.leadingCoeff a) (hb : 0 < m.leadingCoeff b) :
    0 < m.leadingCoeff (a + b) := by
  rcases lt_trichotomy (m.toSyn (m.degree a)) (m.toSyn (m.degree b)) with h | h | h
  · rw [add_comm, m.leadingCoeff_add_of_lt h]
    exact hb
  · have hm := m.toSyn.injective h
    have hx : 0 < (a + b).coeff (m.degree a) := by
      rw [AddMonoidAlgebra.coeff_add]
      have hb' : 0 < b.coeff (m.degree a) := by
        rw [hm]
        exact hb
      exact add_pos ha hb'
    have hlow : m.toSyn (m.degree a) ≤ m.toSyn (m.degree (a + b)) :=
      m.le_degree (mem_support_iff.mpr hx.ne')
    have hu : m.toSyn (m.degree (a + b)) ≤ m.toSyn (m.degree a) := by
      simpa only [h, sup_idem] using (m.degree_add_le (f := a) (g := b))
    have he := m.toSyn.injective (le_antisymm hu hlow)
    change 0 < (a + b).coeff (m.degree (a + b))
    rw [he]
    exact hx
  · rw [m.leadingCoeff_add_of_lt h]
    exact ha

/-- No field embedding with a kernel is admitted for the tied signs. -/
theorem BirthLeadingPositive.ne_zero {m : MonomialOrder σ} {φ : MvPolynomial σ ℚ →+* K}
    (hφ : Function.Injective φ) {x : K} (h : BirthLeadingPositive m φ x) : x ≠ 0 := by
  obtain ⟨a, b, rfl, ha, hb⟩ := h
  apply div_ne_zero
  · apply (map_ne_zero_iff φ hφ).mpr
    intro h
    exact ha.ne' (by simp [h])
  · apply (map_ne_zero_iff φ hφ).mpr
    intro h
    exact hb.ne' (by simp [h])

theorem birth_leading_positive_one (m : MonomialOrder σ) (φ : MvPolynomial σ ℚ →+* K) :
    BirthLeadingPositive m φ (1 : K) := by
  exact ⟨1, 1, by simp, by simp, by simp⟩

theorem BirthLeadingPositive.mul {m : MonomialOrder σ} {φ : MvPolynomial σ ℚ →+* K}
    {x y : K} (hx : BirthLeadingPositive m φ x) (hy : BirthLeadingPositive m φ y) :
    BirthLeadingPositive m φ (x * y) := by
  obtain ⟨a, b, rfl, ha, hb⟩ := hx
  obtain ⟨c, d, rfl, hc, hd⟩ := hy
  refine ⟨a * c, b * d, ?_, ?_, ?_⟩
  · rw [map_mul, map_mul, div_mul_div_comm]
  · rw [MonomialOrder.leadingCoeff_mul]
    exact mul_pos ha hc
  · rw [MonomialOrder.leadingCoeff_mul]
    exact mul_pos hb hd

theorem BirthLeadingPositive.add {m : MonomialOrder σ} {φ : MvPolynomial σ ℚ →+* K}
    (hφ : Function.Injective φ) {x y : K} (hx : BirthLeadingPositive m φ x)
    (hy : BirthLeadingPositive m φ y) : BirthLeadingPositive m φ (x + y) := by
  obtain ⟨a, b, rfl, ha, hb⟩ := hx
  obtain ⟨c, d, rfl, hc, hd⟩ := hy
  have hb' : φ b ≠ 0 := (map_ne_zero_iff φ hφ).mpr
    (fun h => hb.ne' (by simp [h]))
  have hd' : φ d ≠ 0 := (map_ne_zero_iff φ hφ).mpr
    (fun h => hd.ne' (by simp [h]))
  refine ⟨a * d + c * b, b * d, ?_, ?_, ?_⟩
  · simp only [map_add, map_mul]
    simpa only [mul_comm (φ b) (φ c)] using div_add_div (φ a) (φ c) hb' hd'
  · apply leading_positive_poly_add m
    · rw [MonomialOrder.leadingCoeff_mul]
      exact mul_pos ha hd
    · rw [MonomialOrder.leadingCoeff_mul]
      exact mul_pos hc hb
  · rw [MonomialOrder.leadingCoeff_mul]
    exact mul_pos hb hd

private theorem birth_leading_positive_nonempty_sum {m : MonomialOrder σ}
    {φ : MvPolynomial σ ℚ →+* K} (hφ : Function.Injective φ) {α : Type*}
    (s : Finset α) (hs : s.Nonempty) (f : α → K)
    (hf : ∀ i ∈ s, BirthLeadingPositive m φ (f i)) :
    BirthLeadingPositive m φ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hp := hf a (Finset.mem_insert_self _ _)
    by_cases h : s.Nonempty
    · exact hp.add hφ (ih h fun i hi => hf i (Finset.mem_insert_of_mem hi))
    · have he := Finset.not_nonempty_iff_eq_empty.mp h
      simpa [he] using hp

section PhysicallyOrdered

variable [LinearOrder σ]

private theorem degree_at_of_vars_omit (m : MonomialOrder σ) (a : MvPolynomial σ ℚ)
    (i : σ) (h : i ∉ a.vars) : m.degree a i = 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact mem_support_notMem_vars_zero ((m.degree_mem_support_iff a).mpr ha) h

variable [WellFoundedGT σ]

/-- If every raw in the numerator and denominator of the lower gain is later in the
lexicographic priority order, the actual tied raw `i` is its strictly dominant term.
Here the variable order is the reverse order of physical indices: smaller means tested
first by lexicographic comparison. -/
theorem birth_leading_positive_dominant_raw (φ : MvPolynomial σ ℚ →+* K)
    (hφ : Function.Injective φ) (i : σ) (a b : MvPolynomial σ ℚ)
    (hb : b ≠ 0) (haLow : ∀ j ∈ a.vars, i < j) (hbLow : ∀ j ∈ b.vars, i < j) :
    BirthLeadingPositive MonomialOrder.lex φ (φ (X i) - φ a / φ b) := by
  let m : MonomialOrder σ := MonomialOrder.lex
  have hdegs (j : σ) (hj : j ≤ i) : m.degree a j = 0 ∧ m.degree b j = 0 :=
    ⟨degree_at_of_vars_omit m a j (fun h => (not_lt_of_ge hj) (haLow j h)),
      degree_at_of_vars_omit m b j (fun h => (not_lt_of_ge hj) (hbLow j h))⟩
  have hlt : m.toSyn (m.degree a) < m.toSyn (m.degree (X i * b)) := by
    rw [m.degree_mul (X_ne_zero i) hb, m.degree_X]
    change toLex (m.degree a) < toLex (Finsupp.single i 1 + m.degree b)
    refine ⟨i, ?_, ?_⟩
    · intro j hj
      rcases hdegs j hj.le with ⟨h1, h2⟩
      simp [hj.ne', h1, h2]
    · rcases hdegs i le_rfl with ⟨h1, h2⟩
      simp [h1, h2]
  let f := X i * b - a
  have hf : m.leadingCoeff f = m.leadingCoeff b := by
    rw [show f = X i * b - a from rfl, m.leadingCoeff_sub_of_lt hlt, m.leadingCoeff_mul,
      m.leadingCoeff_X, one_mul]
  have hb' : φ b ≠ 0 := (map_ne_zero_iff φ hφ).mpr hb
  have he : φ (X i) - φ a / φ b = φ f / φ b := by
    change _ = φ (X i * b - a) / φ b
    rw [map_sub, map_mul, sub_div, mul_div_cancel_right₀ _ hb']
  rcases lt_or_gt_of_ne (m.leadingCoeff_eq_zero_iff.not.mpr hb) with h | h
  · refine ⟨-f, -b, by simpa using he, ?_, ?_⟩
    · rw [m.leadingCoeff_neg, hf]
      exact neg_pos.mpr h
    · rw [m.leadingCoeff_neg]
      exact neg_pos.mpr h
  · exact ⟨f, b, he, hf.symm ▸ h, h⟩

end PhysicallyOrdered

/-- The product of `n` gains, each with leading negative sign, has sign `(-1)^n`.
The gains need not involve disjoint coordinates. -/
private theorem birth_gain_product_sign {m : MonomialOrder σ} {φ : MvPolynomial σ ℚ →+* K}
    (gs : List K) (h : ∀ x ∈ gs, BirthLeadingPositive m φ (-x)) :
    BirthLeadingPositive m φ ((-1 : K) ^ gs.length * gs.prod) := by
  induction gs with
  | nil => simpa using birth_leading_positive_one m φ
  | cons a gs ih =>
    have ha := h a List.mem_cons_self
    have hrest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have he : (-1 : K) ^ (a :: gs).length * (a :: gs).prod =
        (-a) * ((-1 : K) ^ gs.length * gs.prod) := by
      simp only [List.length_cons, List.prod_cons, pow_succ]
      ring
    rw [he]
    exact ha.mul hrest

end LeadingSigns

section SelectedAlphabet

open SkewCornerDescent.Matrix
open SkewCornerDescent.Matrix.SelectedCoordinate
open MvPolynomial

variable {σ : Type*}

/-- The finite tied alphabet sits in the full actual residue field. The chosen raw
labels may be used repeatedly in a determinant; an occurrence is not a variable. -/
noncomputable def birthResidueAlphabet (N : ℕ+) (e : σ ↪ {j : ℕ+ // j ≠ N}) :
    MvPolynomial σ ℚ →+* OtherField N :=
  (algebraMap _ _).comp (MvPolynomial.rename e).toRingHom

theorem birth_residue_alphabet_injective (N : ℕ+) (e : σ ↪ {j : ℕ+ // j ≠ N}) :
    Function.Injective (birthResidueAlphabet N e) :=
  (IsFractionRing.injective _ _).comp (MvPolynomial.rename_injective _ e.injective)

@[simp] theorem birth_residue_alphabet_X (N : ℕ+) (e : σ ↪ {j : ℕ+ // j ≠ N}) (i : σ) :
    birthResidueAlphabet N e (MvPolynomial.X i) = residueGenerator N (e i) := by
  simp [birthResidueAlphabet, residueGenerator]

/-- The infinite alphabet is harmless: each numerator and denominator has finite support.
The reverse physical order compares the largest retained raw first. -/
noncomputable def birthPhysicalAlphabet (N : ℕ+) :
    MvPolynomial (OrderDual {j : ℕ+ // j ≠ N}) ℚ →+* OtherField N :=
  algebraMap (OtherPolynomial N) (OtherField N)

theorem birth_physical_alphabet_injective (N : ℕ+) :
    Function.Injective (birthPhysicalAlphabet N) :=
  IsFractionRing.injective (OtherPolynomial N) (OtherField N)

/-- A negative affine gain with a strictly lower rational correction has negative
leading sign in the same original alphabet, not only in one partial derivative. -/
theorem birth_physical_gain_leading (N q : ℕ+) (hq : N < q) (b : OtherField N)
    (hb : b ∈ residueLowerField N q) :
    BirthLeadingPositive MonomialOrder.lex (birthPhysicalAlphabet N)
      (-(-residueGenerator N ⟨q, ne_of_gt hq⟩ + b)) := by
  obtain ⟨p, hp, a, ha, ha0, hba⟩ := residueLowerField_fraction N q hb
  let i : OrderDual {j : ℕ+ // j ≠ N} := ⟨q, ne_of_gt hq⟩
  have hp' : ∀ j ∈ p.vars, i < j := fun j hj => mem_supported.mp hp hj
  have ha' : ∀ j ∈ a.vars, i < j := fun j hj => mem_supported.mp ha hj
  have he : residueGenerator N ⟨q, ne_of_gt hq⟩ = birthPhysicalAlphabet N (X i) := rfl
  rw [he, hba, neg_add, neg_neg, ← sub_eq_add_neg]
  exact birth_leading_positive_dominant_raw (birthPhysicalAlphabet N)
    (birth_physical_alphabet_injective N) i p a ha0 hp' ha'

end SelectedAlphabet

section LowerCrossing

variable {K : Type*} [Field K] {I J : Type*} [Fintype I] [Fintype J]

/-- The maximal physical raw joins the last row to the least preceding column.
The two attached factors are respectively the monic pole corner and the normalized
preceding output. All other terms remain in the same smaller raw field. -/
theorem birth_crossing_affine_lower (F : Subfield K) (raw : ℤ → K)
    (row : I → ℤ) (col : J → ℤ) (t : I) (r : J)
    (hrmax : ∀ i ≠ t, row i < row t) (hcmin : ∀ j ≠ r, col r < col j)
    (hraw : ∀ q < row t - col r, raw q ∈ F)
    (left : I → K) (g : J → K) (a : K)
    (hLeft : ∀ i, left i ∈ F) (hg : ∀ j, g j ∈ F) (ha : a ∈ F)
    (ht : left t = -1) (hr : g r = 1) :
    ∃ b ∈ F, (∑ i, ∑ j, left i * raw (row i - col j) * g j) + a =
      -raw (row t - col r) + b := by
  classical
  let term (i : I) (j : J) := left i * raw (row i - col j) * g j
  have hterm (i : I) (j : J) (h : i ≠ t ∨ j ≠ r) : term i j ∈ F := by
    apply F.mul_mem (F.mul_mem (hLeft i) (hraw _ ?_)) (hg j)
    rcases h with hi | hj
    · have hh := hrmax i hi
      have hle : col r ≤ col j := by
        by_cases h : j = r
        · rw [h]
        · exact (hcmin j h).le
      omega
    · have hh := hcmin j hj
      have hle : row i ≤ row t := by
        by_cases h : i = t
        · rw [h]
        · exact (hrmax i h).le
      omega
  let b := (∑ i ∈ Finset.univ.erase t, ∑ j, term i j) +
    (∑ j ∈ Finset.univ.erase r, term t j) + a
  refine ⟨b, F.add_mem (F.add_mem ?_ ?_) ha, ?_⟩
  · exact F.sum_mem fun i hi => F.sum_mem fun j _ => hterm i j
      (Or.inl (Finset.mem_erase.mp hi).1)
  · exact F.sum_mem fun j hj => hterm t j (Or.inr (Finset.mem_erase.mp hj).1)
  · change (∑ i, ∑ j, term i j) + a = -raw (row t - col r) + b
    have hsplit := Finset.sum_erase_add Finset.univ (fun i => ∑ j, term i j) (Finset.mem_univ t)
    have hsplit' := Finset.sum_erase_add Finset.univ (term t) (Finset.mem_univ r)
    have hcorner : term t r = -raw (row t - col r) := by simp [term, ht, hr]
    rw [← hsplit, ← hsplit', hcorner]
    dsimp [b]
    ac_rfl

end LowerCrossing

section GainTrace

variable {σ K : Type*} [Field K]

/-- Assemble the single-coframe trace by multiplying the true consecutive gains.
The old product is not required to omit the current maximal raw. -/
theorem mixed_birth_gain_trace {m : MonomialOrder σ} {φ : MvPolynomial σ ℚ →+* K}
    (x gain : ℕ → K) (k : ℕ) (h0 : x 0 = 1)
    (hstep : ∀ j < k, x (j + 1) = x j * gain j)
    (hsign : ∀ j < k, BirthLeadingPositive m φ (-gain j)) :
    ∃ gs : List K, gs.length = k ∧ x k = gs.prod ∧
      ∀ a ∈ gs, BirthLeadingPositive m φ (-a) := by
  refine ⟨(List.range k).map gain, by simp, ?_, ?_⟩
  · clear hsign
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.prod_append, hstep k (Nat.lt_succ_self _)]
      rw [ih (fun j hj => hstep j (Nat.lt_trans hj (Nat.lt_succ_self _)))]
      simp
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    exact hsign j (List.mem_range.mp hj)

end GainTrace

section FirstConvolution

variable {A F K σ : Type*} [CommRing A] [Field F] [Field K]

/-- Strictness includes the true constant at zero. Different allocations and opposite
readings can nonetheless have the same sum of physical starts. -/
def MixedBirthStartsStrict (xs : List ℤ) : Prop :=
  ∀ ⦃i j : ℕ⦄, i < j → j ≤ xs.length → mixedBirthAt xs i < mixedBirthAt xs j

/-- The earliest attained degree for a fixed total order, with the actual occurrence
counts as range limits. `T` is a physical coefficient of the intact product. -/
structure MixedBirthMinimum (xs ys : List ℤ) (k T : ℕ) : Prop where
  attained : ∃ i j, i ≤ xs.length ∧ j ≤ ys.length ∧ i + j = k ∧
    mixedBirthAt xs i + mixedBirthAt ys j = (T : ℤ)
  minimal : ∀ {i j}, i ≤ xs.length → j ≤ ys.length → i + j = k →
    (T : ℤ) ≤ mixedBirthAt xs i + mixedBirthAt ys j

private theorem birth_starts_nonneg {xs : List ℤ} (hs : MixedBirthStartsStrict xs)
    {i : ℕ} (hi : i ≤ xs.length) : 0 ≤ mixedBirthAt xs i := by
  by_cases hz : i = 0
  · simp [hz, mixedBirthAt]
  · exact le_of_lt (hs (Nat.pos_of_ne_zero hz) hi)

private theorem birth_starts_mono {xs : List ℤ} (hs : MixedBirthStartsStrict xs)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ xs.length) : mixedBirthAt xs i ≤ mixedBirthAt xs j := by
  rcases lt_or_eq_of_le hij with h | h
  · exact (hs h hj).le
  · rw [h]

private theorem birth_minimum_bounds_pair {xs ys : List ℤ} (hx : MixedBirthStartsStrict xs)
    (hy : MixedBirthStartsStrict ys) {k T i j a b : ℕ} (hm : MixedBirthMinimum xs ys k T)
    (hi : i ≤ xs.length) (hj : j ≤ ys.length) (ha : mixedBirthAt xs i ≤ (a : ℤ))
    (hb : mixedBirthAt ys j ≤ (b : ℤ)) (hab : a + b ≤ T) :
    i + j ≤ k ∧ (i + j = k → a + b = T ∧
      mixedBirthAt xs i = (a : ℤ) ∧ mixedBirthAt ys j = (b : ℤ)) := by
  have hle : i + j ≤ k := by
    by_contra! h
    let u := min i k
    let v := k - u
    have hui : u ≤ i := min_le_left i k
    have huk : u ≤ k := min_le_right i k
    have huv : u + v = k := by dsimp [v]; omega
    have hvj : v ≤ j := by
      dsimp [v, u]
      omega
    have hmin := hm.minimal (hui.trans hi) (hvj.trans hj) huv
    rcases lt_or_eq_of_le hui with hui' | hui'
    · have hlu := hx hui' hi
      have hlv := birth_starts_mono hy hvj hj
      omega
    · have hvj' : v < j := by omega
      have hlv := hy hvj' hj
      rw [hui'] at hmin
      omega
  refine ⟨hle, fun h => ?_⟩
  have hs := hm.minimal hi hj h
  exact ⟨by omega, by omega, by omega⟩

/-- For each actual coefficient, clear its clipped pole order in one common regular
ring. At a true birth the residue is a product of the actual consecutive gains;
the empty product is the true coframe constant. This is the single-coframe interface,
prior to any comparison of distinct allocations. -/
structure MixedBirthCoframe (face : A →+* K) (lift : A →+* F) (u : A)
    (m : MonomialOrder σ) (φ : MvPolynomial σ ℚ →+* K)
    (order : F → ℕ) (g : Polynomial F) (xs : List ℤ) where
  clear : ℕ → A
  clear_value : ∀ d, lift (clear d) = lift u ^ order (g.coeff d) * g.coeff d
  bounded : MixedCoefficientOccurrenceCut order g xs
  at_birth : ∀ i ≤ xs.length, ∀ d : ℕ, mixedBirthAt xs i = (d : ℤ) →
    order (g.coeff d) = i ∧
      ∃ gs : List K, gs.length = i ∧ face (clear d) = gs.prod ∧
        ∀ x ∈ gs, BirthLeadingPositive m φ (-x)

private theorem mixed_birth_cleared_sum_value (lift : A →+* F) {u : A}
    {e : ℕ → ℕ} {e' : ℕ → ℕ} (L R : Polynomial F) (U V : ℕ → A)
    (hL : ∀ i, lift (U i) = lift u ^ e i * L.coeff i)
    (hR : ∀ j, lift (V j) = lift u ^ e' j * R.coeff j)
    (d k : ℕ)
    (hb : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal d, e x.1 + e' x.2 ≤ k) :
    lift (∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
        u ^ (k - (e x.1 + e' x.2)) * U x.1 * V x.2) =
      lift u ^ k * (L * R).coeff d := by
  rw [Polynomial.coeff_mul, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [map_mul, map_mul, map_pow, hL, hR]
  calc
    _ = lift u ^ ((k - (e x.1 + e' x.2)) + (e x.1 + e' x.2)) *
          (L.coeff x.1 * R.coeff x.2) := by
      simp only [pow_add]
      ring
    _ = _ := by rw [Nat.sub_add_cancel (hb x hx)]

/-- First intact-product birth in a common regular ring. Every earlier coefficient
can be cleared at order `k-1`, whereas exactly `k` clears the first coefficient
with nonzero residue. The clearing witnesses are the genuine coefficient convolution,
not products in independent alphabets. -/
theorem mixed_first_product_birth (face : A →+* K) (lift : A →+* F) {u : A}
    (hu : face u = 0) {m : MonomialOrder σ} {φ : MvPolynomial σ ℚ →+* K}
    (hφ : Function.Injective φ) (order : F → ℕ) (L R : Polynomial F)
    {xs ys : List ℤ} (hx : MixedBirthStartsStrict xs) (hy : MixedBirthStartsStrict ys)
    (UL : MixedBirthCoframe face lift u m φ order L xs)
    (UR : MixedBirthCoframe face lift u m φ order R ys)
    {k T : ℕ} (hm : MixedBirthMinimum xs ys k T) :
    (∀ d < T, ∃ a : A, lift a = lift u ^ (k - 1) * (L * R).coeff d) ∧
      ∃ a : A, lift a = lift u ^ k * (L * R).coeff T ∧ face a ≠ 0 := by
  classical
  let e := fun d : ℕ => order (L.coeff d)
  let f := fun d : ℕ => order (R.coeff d)
  have hbounded (d : ℕ) (hd : d ≤ T) (x : ℕ × ℕ)
      (hx' : x ∈ Finset.HasAntidiagonal.antidiagonal d) :=
    birth_minimum_bounds_pair hx hy hm (UL.bounded x.1).1 (UR.bounded x.2).1
      (UL.bounded x.1).2 (UR.bounded x.2).2
      (by rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hx']; exact hd)
  constructor
  · intro d hd
    have hb (x : ℕ × ℕ) (hx' : x ∈ Finset.HasAntidiagonal.antidiagonal d) :
        e x.1 + f x.2 ≤ k - 1 := by
      have h := hbounded d hd.le x hx'
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hx'
      change e x.1 + f x.2 ≤ k ∧ _ at h
      by_contra! he
      have heq : e x.1 + f x.2 = k := by omega
      exact (Nat.ne_of_lt hd) (hs.symm.trans (h.2 heq).1)
    exact ⟨_, mixed_birth_cleared_sum_value lift L R UL.clear UR.clear
      UL.clear_value UR.clear_value d (k - 1) hb⟩
  · let s := Finset.HasAntidiagonal.antidiagonal T
    let tops := s.filter (fun x => e x.1 + f x.2 = k)
    have hb (x : ℕ × ℕ) (hx' : x ∈ s) : e x.1 + f x.2 ≤ k :=
      (hbounded T le_rfl x hx').1
    have htop : tops.Nonempty := by
      obtain ⟨i, j, hi, hj, hk, ht⟩ := hm.attained
      let a := (mixedBirthAt xs i).toNat
      let b := (mixedBirthAt ys j).toNat
      have ha : (a : ℤ) = mixedBirthAt xs i := Int.toNat_of_nonneg (birth_starts_nonneg hx hi)
      have hb' : (b : ℤ) = mixedBirthAt ys j := Int.toNat_of_nonneg (birth_starts_nonneg hy hj)
      refine ⟨(a, b), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
      · change e a + f b = k
        dsimp only [e, f]
        rw [(UL.at_birth i hi a ha.symm).1, (UR.at_birth j hj b hb'.symm).1]
        exact hk
    let c (x : ℕ × ℕ) := face (UL.clear x.1) * face (UR.clear x.2)
    have hsign (x : ℕ × ℕ) (hx' : x ∈ tops) :
        BirthLeadingPositive m φ ((-1 : K) ^ k * c x) := by
      obtain ⟨hs, hk⟩ := Finset.mem_filter.mp hx'
      obtain ⟨_, hl, hr⟩ := (hbounded T le_rfl x hs).2 hk
      obtain ⟨_, gs, hlg, hvg, hgg⟩ := UL.at_birth (e x.1) (UL.bounded x.1).1 x.1 hl
      obtain ⟨_, ts, hlt, hvt, htt⟩ := UR.at_birth (f x.2) (UR.bounded x.2).1 x.2 hr
      have hp := (birth_gain_product_sign gs hgg).mul (birth_gain_product_sign ts htt)
      have he : (-1 : K) ^ k * c x =
          ((-1 : K) ^ gs.length * gs.prod) * ((-1 : K) ^ ts.length * ts.prod) := by
        have hk' : gs.length + ts.length = k := by
          rw [hlg, hlt]
          exact hk
        rw [← hk', pow_add]
        dsimp [c]
        rw [hvg, hvt]
        ac_rfl
      rw [he]
      exact hp
    let a := ∑ x ∈ s, u ^ (k - (e x.1 + f x.2)) * UL.clear x.1 * UR.clear x.2
    have hface : face a = ∑ x ∈ tops, c x := by
      change face a = ∑ x ∈ s.filter (fun x => e x.1 + f x.2 = k), c x
      simp only [a, map_sum]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x hs
      simp only [map_mul, map_pow, hu, c]
      split_ifs with h
      · rw [h, Nat.sub_self, pow_zero, one_mul]
      · have hpos : k - (e x.1 + f x.2) ≠ 0 := by have := hb x hs; omega
        rw [zero_pow hpos, zero_mul, zero_mul]
    have hpos : BirthLeadingPositive m φ ((-1 : K) ^ k * face a) := by
      rw [hface, Finset.mul_sum]
      exact birth_leading_positive_nonempty_sum hφ tops htop _ hsign
    refine ⟨a, mixed_birth_cleared_sum_value lift L R UL.clear UR.clear
      UL.clear_value UR.clear_value T k hb, ?_⟩
    intro hz
    exact hpos.ne_zero hφ (by rw [hz, mul_zero])

end FirstConvolution

end SkewRestorationBash
