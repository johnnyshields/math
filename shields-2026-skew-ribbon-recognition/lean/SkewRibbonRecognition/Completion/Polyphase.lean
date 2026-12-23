/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Comparison.ReturnedChart

/-!
# The polyphase matrix of an alphabet

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose` and `ph:ordinary-flags`
(the fixed block `D(u)` of the ordinary reader).  The polyphase matrix of an alphabet
`h : ℤ → K` with `h n = 0` for `n < 0` is `Φ_h(u) = (ℋ_{x-y}(u))_{x,y ∈ [0,r)}`, and the fixed
block `fixedBlock h r B₀ C₀` is its submatrix on the native rows `B₀` and columns `C₀`.  If
`h'` is the convolution inverse of `h`, then `Φ_h Φ_{h'} = 1`.  This is the matrix whose
complementary minors the Jacobi identity (`Shields.jacobi_minor`) turns into the dual fixed block.

* `polyphase`, `polyphase_mul`, `fixedBlock_eq_submatrix`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries

variable {K : Type*} [CommRing K]

/-- The polyphase matrix `Φ_h(u) = (ℋ_{x-y}(u))` of an alphabet. -/
noncomputable def polyphase (h : ℤ → K) (r : ℕ) : Matrix (Fin r) (Fin r) K⟦X⟧ :=
  Matrix.of fun x y => respSeries h r ((x : ℤ) - y)

theorem fixedBlock_eq_submatrix (h : ℤ → K) (r : ℕ) {k : ℕ} (B₀ C₀ : Fin k → ℤ)
    (b c : Fin k → Fin r) (hb : ∀ i, ((b i : ℕ) : ℤ) = B₀ i) (hc : ∀ i, ((c i : ℕ) : ℤ) = C₀ i) :
    fixedBlock h r B₀ C₀ = (polyphase h r).submatrix b c := by
  ext i j
  simp [fixedBlock, polyphase, hb, hc]

theorem block_eq_Z {n n' y y' r : ℤ} (hy : 0 ≤ y) (hyr : y < r) (hy' : 0 ≤ y') (hyr' : y' < r)
    (h : n * r - y = n' * r - y') : n = n' ∧ y = y' := by
  have hn : n = n' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · nlinarith
    · nlinarith
  subst hn
  exact ⟨rfl, by linarith⟩

theorem polyphase_coeff {r : ℕ} (hr : 0 < r) (h h' : ℤ → K) (hn : ∀ n < 0, h n = 0)
    (hn' : ∀ n < 0, h' n = 0)
    (hc : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), h i * h' ((n : ℤ) - i) = if n = 0 then 1 else 0)
    (x z : Fin r) (p : ℕ) :
    ∑ y : Fin r, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal p,
        h ((ij.1 : ℤ) * r + x - y) * h' ((ij.2 : ℤ) * r + y - z)
      = if p = 0 ∧ x = z then 1 else 0 := by
  classical
  have hx := x.2
  have hz := z.2
  rw [← Finset.sum_product']
  set e : ℤ := (p : ℤ) * r + x - z with he
  have hxz : ((p = 0 ∧ x = z) ↔ e = 0) := by
    constructor
    · rintro ⟨rfl, rfl⟩; simp [he]
    · intro h0
      have hp : p = 0 := by
        by_contra hp
        have : (1 : ℤ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
        nlinarith
      subst hp
      refine ⟨rfl, Fin.ext ?_⟩
      simp [he] at h0
      omega
  by_cases hneg : e < 0
  · rw [if_neg (fun h0 => by have := hxz.mp h0; omega)]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_product.mp ha).2
    have hs' : (a.2.1 : ℤ) + a.2.2 = p := by exact_mod_cast hsum
    by_cases h1 : (a.2.1 : ℤ) * r + x - a.1 < 0
    · rw [hn _ h1, zero_mul]
    · by_cases h2 : (a.2.2 : ℤ) * r + a.1 - z < 0
      · rw [hn' _ h2, mul_zero]
      · exfalso
        have : ((a.2.1 : ℤ) * r + x - a.1) + ((a.2.2 : ℤ) * r + a.1 - z) = e := by
          rw [he, ← hs']; ring
        omega
  · push Not at hneg
    set N : ℕ := e.toNat with hN
    have hNe : (N : ℤ) = e := Int.toNat_of_nonneg hneg
    have hN0 : (N = 0) ↔ (p = 0 ∧ x = z) := by
      rw [hxz]; omega
    rw [show (if p = 0 ∧ x = z then (1 : K) else 0) = if N = 0 then 1 else 0 by
      simp only [hN0]]
    rw [← hc N]
    refine Finset.sum_bij_ne_zero (fun a _ _ => (((a.2.1 : ℤ) * r + x - a.1).toNat))
      ?_ ?_ ?_ ?_
    · intro a ha hne
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_product.mp ha).2
      have hs' : (a.2.1 : ℤ) + a.2.2 = p := by exact_mod_cast hsum
      have h1 : 0 ≤ (a.2.1 : ℤ) * r + x - a.1 := by
        by_contra h1; push Not at h1; exact hne (by rw [hn _ h1, zero_mul])
      have h2 : 0 ≤ (a.2.2 : ℤ) * r + a.1 - z := by
        by_contra h2; push Not at h2; exact hne (by rw [hn' _ h2, mul_zero])
      have : ((a.2.1 : ℤ) * r + x - a.1) + ((a.2.2 : ℤ) * r + a.1 - z) = e := by
        rw [he, ← hs']; ring
      rw [Finset.mem_range]; omega
    · intro a ha hne a' ha' hne' heq
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_product.mp ha).2
      have hsum' := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_product.mp ha').2
      have hs1 : (a.2.1 : ℤ) + a.2.2 = p := by exact_mod_cast hsum
      have hs2 : (a'.2.1 : ℤ) + a'.2.2 = p := by exact_mod_cast hsum'
      have h1 : 0 ≤ (a.2.1 : ℤ) * r + x - a.1 := by
        by_contra h1; push Not at h1; exact hne (by rw [hn _ h1, zero_mul])
      have h1' : 0 ≤ (a'.2.1 : ℤ) * r + x - a'.1 := by
        by_contra h1; push Not at h1; exact hne' (by rw [hn _ h1, zero_mul])
      have heq' : (a.2.1 : ℤ) * r + x - a.1 = (a'.2.1 : ℤ) * r + x - a'.1 := by omega
      have := block_eq_Z (n := a.2.1) (n' := a'.2.1) (y := a.1) (y' := a'.1) (r := r)
        (by omega) (by have := a.1.2; omega) (by omega) (by have := a'.1.2; omega) (by linarith)
      obtain ⟨hn1, hy1⟩ := this
      have hn1' : a.2.1 = a'.2.1 := by exact_mod_cast hn1
      have hy1' : a.1 = a'.1 := Fin.ext (by exact_mod_cast hy1)
      have hm : a.2.2 = a'.2.2 := by omega
      exact Prod.ext hy1' (Prod.ext hn1' hm)
    · intro i hi hne
      rw [Finset.mem_range] at hi
      have hi0 : 0 ≤ (i : ℤ) := by positivity
      have hh : h (i : ℤ) ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
      have hh' : h' ((N : ℤ) - i) ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
      have hj0 : 0 ≤ (N : ℤ) - i := by
        by_contra h0; push Not at h0; exact hh' (hn' _ h0)
      set y0 : ℤ := ((x : ℤ) - i) % r with hy0
      have hy0a : 0 ≤ y0 := Int.emod_nonneg _ (by omega)
      have hy0b : y0 < r := Int.emod_lt_of_pos _ (by omega)
      obtain ⟨n0, hn0⟩ : ∃ n0 : ℤ, (i : ℤ) - x + y0 = n0 * r := by
        refine ⟨-(((x : ℤ) - i) / r), ?_⟩
        have := Int.emod_def ((x : ℤ) - i) r
        rw [hy0, this]; ring
      have hn0nn : 0 ≤ n0 := by
        by_contra h0; push Not at h0
        nlinarith [Fin.is_lt x, hr]
      have hm0 : 0 ≤ (p : ℤ) - n0 := by
        by_contra h0; push Not at h0
        have h5 : ((p : ℤ) - n0) * r + y0 - z = (N : ℤ) - i := by
          rw [hNe, he]; nlinarith
        nlinarith [Fin.is_lt z, hr]
      have hyt : ((y0.toNat : ℕ) : ℤ) = y0 := Int.toNat_of_nonneg hy0a
      have hnt : ((n0.toNat : ℕ) : ℤ) = n0 := Int.toNat_of_nonneg hn0nn
      have hmt : (((p : ℤ) - n0).toNat : ℤ) = (p : ℤ) - n0 := Int.toNat_of_nonneg hm0
      have hI : (n0 * r + x - y0 : ℤ) = i := by linarith
      have hJ : (((p : ℤ) - n0) * r + y0 - z : ℤ) = (N : ℤ) - i := by
        rw [hNe, he]; nlinarith
      have hmem : ((⟨y0.toNat, by omega⟩ : Fin r), (n0.toNat, ((p : ℤ) - n0).toNat)) ∈
          (Finset.univ : Finset (Fin r)) ×ˢ Finset.HasAntidiagonal.antidiagonal p := by
        rw [Finset.mem_product]
        refine ⟨Finset.mem_univ _, Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_⟩
        show n0.toNat + ((p : ℤ) - n0).toNat = p
        omega
      have hne2 : h (((n0.toNat : ℕ) : ℤ) * r + x - (y0.toNat : ℕ)) *
          h' ((((p : ℤ) - n0).toNat : ℕ) * r + (y0.toNat : ℕ) - z) ≠ 0 := by
        rw [hyt, hnt, hmt, hI, hJ]
        exact hne
      refine ⟨((⟨y0.toNat, by omega⟩ : Fin r), (n0.toNat, ((p : ℤ) - n0).toNat)), hmem, hne2, ?_⟩
      show (((n0.toNat : ℕ) : ℤ) * r + x - (y0.toNat : ℕ)).toNat = i
      rw [hyt, hnt, hI]; simp
    · intro a ha hne
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_product.mp ha).2
      have hs' : (a.2.1 : ℤ) + a.2.2 = p := by exact_mod_cast hsum
      have h1 : 0 ≤ (a.2.1 : ℤ) * r + x - a.1 := by
        by_contra h1; push Not at h1; exact hne (by rw [hn _ h1, zero_mul])
      have hjj : (a.2.2 : ℤ) * r + a.1 - z = (N : ℤ) - (((a.2.1 : ℤ) * r + x - a.1).toNat : ℕ) := by
        rw [Int.toNat_of_nonneg h1, hNe, he, ← hs']; ring
      rw [Int.toNat_of_nonneg h1] at hjj
      rw [hjj, Int.toNat_of_nonneg h1]

/-- **The polyphase matrices of convolution-inverse alphabets are inverse.** -/
theorem polyphase_mul {r : ℕ} (hr : 0 < r) (h h' : ℤ → K) (hn : ∀ n < 0, h n = 0)
    (hn' : ∀ n < 0, h' n = 0)
    (hc : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), h i * h' ((n : ℤ) - i) = if n = 0 then 1 else 0) :
    polyphase h r * polyphase h' r = 1 := by
  refine Matrix.ext fun x z => ?_
  rw [Matrix.mul_apply]
  refine PowerSeries.ext fun p => ?_
  have key := polyphase_coeff hr h h' hn hn' hc x z p
  simp only [polyphase, Matrix.of_apply, respSeries, map_sum, PowerSeries.coeff_mul,
    PowerSeries.coeff_mk, Matrix.one_apply]
  have key' : ∑ y : Fin r, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal p,
      h ((ij.1 : ℤ) * r + (x - y)) * h' ((ij.2 : ℤ) * r + (y - z))
      = if p = 0 ∧ x = z then 1 else 0 := by
    rw [← key]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun ij _ => ?_
    rw [← add_sub_assoc, ← add_sub_assoc]
  rw [key']
  by_cases hxz : x = z
  · subst hxz; by_cases hp : p = 0 <;> simp [PowerSeries.coeff_one, hp]
  · simp [hxz]

end SkewRibbonRecognition.Comparison
