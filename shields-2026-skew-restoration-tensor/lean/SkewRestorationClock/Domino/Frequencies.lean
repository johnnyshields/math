/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/Frequencies.lean (neutral strip)
import SkewRestorationClock.Domino.Fourier
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Polynomial.Roots

/-!
# Orders and colors of the transformed matrix

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, the paragraph on the transformed matrices `(d_{ij})` and `eq:transform`).

The order of the entry `d_{ij}` in `s` is read from the coefficient function `tCoeff`.  This
module proves, for the transformed matrix of any phase matrix `D`:

* the entries have no coefficient below degree `1 - p` (order at least `1 - p`);
* an entry of nonpositive order (a *red* position) is a property of the difference `i - j`
  alone, since `tCoeff (i+c) (j+c) (-a) = ζ^{-ca} tCoeff i j (-a)`;
* a nonzero upper diagonal of reach `a` of `D(0)` forces at least `a + 1` nonvanishing
  frequencies in each column, when `ζ` is a primitive `p`-th root of unity.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open PowerSeries Finset

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ} {ζ : L}

/-- The entries of the transformed matrix have order at least `1 - p` in `s`. -/
theorem tCoeff_eq_zero_of_lt (D : Fin p → Fin p → K⟦X⟧) (i j : ℕ) {e : ℤ}
    (he : e < 1 - p) : tCoeff p ζ D i j e = 0 := by
  unfold tCoeff
  have : ∀ a b : Fin p, ∀ k ∈ Finset.range (e.toNat + 2),
      ¬ ((a : ℤ) - b + p * k = e) := by
    intro a b k _
    have ha := a.2
    have hb := b.2
    have : (0 : ℤ) ≤ p * k := by positivity
    omega
  have hz : ∀ a b : Fin p, (∑ k ∈ Finset.range (e.toNat + 2),
      if (a : ℤ) - b + p * k = e then
        ζ ^ (i * (a : ℕ)) * (ζ ^ (j * (b : ℕ)))⁻¹ * algebraMap K L (coeff k (D a b)) else 0) = 0 :=
    fun a b => Finset.sum_eq_zero fun k hk => by simp [this a b k hk]
  simp [hz]

/-- A position has nonpositive order in `s`: some coefficient of degree `-a`, `0 ≤ a < p`, does
not vanish. -/
def IsRed (p : ℕ) (ζ : L) (D : Fin p → Fin p → K⟦X⟧) (i j : ℕ) : Prop :=
  ∃ a < p, tCoeff p ζ D i j (-(a : ℤ)) ≠ 0

/-- Shifting both indices by `c` multiplies the degree `-a` coefficient by `ζ^{-ca}`. -/
theorem tCoeff_neg_shift (hζ : ζ ≠ 0) (D : Fin p → Fin p → K⟦X⟧) (i j c a : ℕ) :
    tCoeff p ζ D (i + c) (j + c) (-(a : ℤ)) = (ζ ^ (c * a))⁻¹ * tCoeff p ζ D i j (-(a : ℤ)) := by
  rw [tCoeff_neg, tCoeff_neg, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · have h1 : ζ ^ ((i + c) * (r : ℕ)) = ζ ^ (i * r) * ζ ^ (c * r) := by rw [← pow_add]; ring_nf
    have h2 : ζ ^ ((j + c) * ((r : ℕ) + a)) =
        ζ ^ (j * ((r : ℕ) + a)) * ζ ^ (c * r) * ζ ^ (c * a) := by
      rw [← pow_add, ← pow_add]; ring_nf
    rw [h1, h2]
    have : ζ ^ (c * (r : ℕ)) ≠ 0 := pow_ne_zero _ hζ
    have : ζ ^ (c * a) ≠ 0 := pow_ne_zero _ hζ
    have : ζ ^ (j * ((r : ℕ) + a)) ≠ 0 := pow_ne_zero _ hζ
    field_simp
  · simp

/-- Redness depends only on the difference of the indices. -/
theorem isRed_shift_iff (hζ : ζ ≠ 0) (D : Fin p → Fin p → K⟦X⟧) (i j c : ℕ) :
    IsRed p ζ D (i + c) (j + c) ↔ IsRed p ζ D i j := by
  unfold IsRed
  refine exists_congr fun a => and_congr_right fun _ => ?_
  rw [tCoeff_neg_shift hζ]
  have : (ζ ^ (c * a))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hζ)
  simp [this]

/-- A nonzero polynomial of degree `< n` has at most `n - 1` roots among distinct points. -/
theorem card_vanishing_le (n : ℕ) (c : ℕ → L) (hc : ∃ r < n, c r ≠ 0) (S : Finset L)
    (hS : ∀ w ∈ S, ∑ r ∈ Finset.range n, c r * w ^ r = 0) : S.card + 1 ≤ n := by
  classical
  let q : Polynomial L := ∑ r ∈ Finset.range n, Polynomial.C (c r) * Polynomial.X ^ r
  have hq : ∀ r, q.coeff r = if r < n then c r else 0 := by
    intro r
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [Finset.mem_range]
  obtain ⟨r0, hr0, hc0⟩ := hc
  have hq0 : q ≠ 0 := fun h => by
    have := hq r0
    rw [h, Polynomial.coeff_zero, ite_eq_left_iff.mpr (fun h' => absurd hr0 h')] at this
    exact hc0 this.symm
  have hdeg : q.natDegree < n := by
    rw [Polynomial.natDegree_lt_iff_degree_lt hq0, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [hq, ite_eq_right_iff.mpr (fun h' => absurd h' (by omega))]
  have hsub : S ⊆ q.roots.toFinset := by
    intro w hw
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq0]
    simpa [q, Polynomial.IsRoot, Polynomial.eval_finsetSum] using hS w hw
  have h1 : S.card ≤ q.roots.toFinset.card := Finset.card_le_card hsub
  have h2 : q.roots.toFinset.card ≤ Multiset.card q.roots := Multiset.toFinset_card_le _
  have h3 := Polynomial.card_roots' q
  omega

open scoped Classical in
/-- A nonzero upper diagonal of reach `a` of `D(0)` forces at least `a + 1` nonvanishing
frequencies in column `j` (the polynomial in `eq:transform` has degree at most `p - 1 - a`). -/
theorem card_nonvanishing_frequencies (hp : 0 < p) (hζ : IsPrimitiveRoot ζ p)
    (D : Fin p → Fin p → K⟦X⟧) (j a : ℕ) (ha : a < p)
    (hD : ∃ r : Fin p, ∃ h : (r : ℕ) + a < p, constantCoeff (D r ⟨(r : ℕ) + a, h⟩) ≠ 0) :
    a + 1 ≤ ((Finset.range p).filter fun i => tCoeff p ζ D i j (-(a : ℤ)) ≠ 0).card := by
  classical
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp.ne'
  let c : ℕ → L := fun r =>
    if h : r + a < p then algebraMap K L (constantCoeff (D ⟨r, by omega⟩ ⟨r + a, h⟩)) else 0
  have hform : ∀ i : ℕ, tCoeff p ζ D i j (-(a : ℤ)) =
      (p : L)⁻¹ * (ζ ^ (j * a))⁻¹ *
        ∑ r ∈ Finset.range (p - a), c r * (ζ ^ i * (ζ ^ j)⁻¹) ^ r := by
    intro i
    rw [tCoeff_neg, mul_assoc]
    congr 1
    let g : ℕ → L := fun r =>
      if h : r + a < p then
        ζ ^ (i * r) * (ζ ^ (j * (r + a)))⁻¹ *
          algebraMap K L (constantCoeff (D ⟨r, by omega⟩ ⟨r + a, h⟩))
      else 0
    have e1 : (∑ r : Fin p, if h : (r : ℕ) + a < p then
        ζ ^ (i * (r : ℕ)) * (ζ ^ (j * ((r : ℕ) + a)))⁻¹ *
          algebraMap K L (constantCoeff (D r ⟨(r : ℕ) + a, h⟩)) else 0) =
        ∑ r ∈ Finset.range p, g r := by
      rw [← Fin.sum_univ_eq_sum_range g p]
    have e2 : ∑ r ∈ Finset.range p, g r = ∑ r ∈ Finset.range (p - a), g r := by
      symm
      refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun r hr hr' => ?_
      have : ¬ r + a < p := by
        simp only [Finset.mem_range] at hr hr'; omega
      simp [g, this]
    rw [e1, e2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : r + a < p := by simp only [Finset.mem_range] at hr; omega
    have h1 : ζ ^ (j * (r + a)) = ζ ^ (j * a) * (ζ ^ j) ^ r := by
      rw [← pow_mul, ← pow_add]; ring_nf
    have h2 : ζ ^ (i * r) = (ζ ^ i) ^ r := by rw [pow_mul]
    simp only [g, c, hr', ↓reduceDIte, h1, mul_pow, h2, mul_inv]
    have : ζ ^ (j * a) ≠ 0 := pow_ne_zero _ hζ0
    have : (ζ ^ j) ^ r ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hζ0)
    first | done | (simp only [inv_pow]; field_simp)
  obtain ⟨r0, hr0, hc0⟩ := hD
  have hcne : ∃ r < p - a, c r ≠ 0 := by
    refine ⟨r0, by omega, ?_⟩
    simp only [c, hr0, ↓reduceDIte]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr hc0
  let Z := (Finset.range p).filter fun i => tCoeff p ζ D i j (-(a : ℤ)) = 0
  let w : ℕ → L := fun i => ζ ^ i * (ζ ^ j)⁻¹
  have hinj : Set.InjOn w (Finset.range p : Set ℕ) := by
    intro i hi i' hi' h
    have hz : ζ ^ j ≠ 0 := pow_ne_zero _ hζ0
    have : ζ ^ i = ζ ^ i' := by
      simpa [w, hz] using h
    exact hζ.pow_inj (by simpa using hi) (by simpa using hi') this
  have hbound := card_vanishing_le (p - a) c hcne (Z.image w) (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have := (Finset.mem_filter.mp hi).2
    rw [hform i] at this
    have hne : (p : L)⁻¹ * (ζ ^ (j * a))⁻¹ ≠ 0 := by
      refine mul_ne_zero ?_ (inv_ne_zero (pow_ne_zero _ hζ0))
      have : NeZero p := ⟨hp.ne'⟩
      exact inv_ne_zero (hζ.neZero'.out)
    exact (mul_eq_zero.mp this).resolve_left hne)
  rw [Finset.card_image_of_injOn (hinj.mono (by
    intro i hi
    exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1))] at hbound
  have hsplit : Z.card + ((Finset.range p).filter fun i =>
      tCoeff p ζ D i j (-(a : ℤ)) ≠ 0).card = p := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.range p)
      (fun i => tCoeff p ζ D i j (-(a : ℤ)) = 0)
    simpa [Z] using this
  omega

end SkewRestorationClock.Domino
