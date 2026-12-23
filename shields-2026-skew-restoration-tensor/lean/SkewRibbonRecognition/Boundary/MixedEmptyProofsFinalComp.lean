-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsFinalComp.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsFinalComp.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsFinalComp.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsElimKernel
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Phase components of a power series in `z`, with `u = z^r`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the cyclic series ring of the paragraph "A cyclic
translation with delay at most two", realized as `K⟦z⟧` with the `K⟦u⟧`-module structure
`u ↦ z^r` (`PowerSeries.expand`).

* `compPh r b F`: the component at phase `b` of `F`, the series `∑_m [z^{r m + b}] F · u^m`.
* `compPh_mul_expand`: the components are `K⟦u⟧`-linear.
* `cycRow_eq_compPh`: the row functional `cycRow` of the cyclic annihilator is the component at
  phase `b` of `H(z) · G(z)`, `G(z) = ∑_c z^c g_c(z^r)`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Finset

section Comp

variable {K : Type*} [Field K]

/-- The component at phase `b` of a series in `z`, as a series in `u = z^r`. -/
noncomputable def compPh (r b : ℕ) (F : K⟦X⟧) : K⟦X⟧ :=
  PowerSeries.mk fun m => coeff (r * m + b) F

theorem coeff_compPh (r b m : ℕ) (F : K⟦X⟧) : coeff m (compPh r b F) = coeff (r * m + b) F := by
  simp [compPh]

theorem compPh_add (r b : ℕ) (F G : K⟦X⟧) : compPh r b (F + G) = compPh r b F + compPh r b G := by
  ext m; simp [coeff_compPh]

theorem compPh_sum (r b : ℕ) {ι : Type*} (s : Finset ι) (F : ι → K⟦X⟧) :
    compPh r b (∑ i ∈ s, F i) = ∑ i ∈ s, compPh r b (F i) := by
  ext m; simp [coeff_compPh, map_sum]

/-- The components are `K⟦u⟧`-linear. -/
theorem compPh_mul_expand {r : ℕ} (hr : r ≠ 0) {b : ℕ} (hb : b < r) (F f : K⟦X⟧) :
    compPh r b (F * expand r hr f) = compPh r b F * f := by
  ext m
  rw [coeff_compPh, coeff_mul, coeff_mul]
  simp only [coeff_compPh]
  have hinj : Function.Injective (fun q : ℕ × ℕ => (r * q.1 + b, r * q.2)) := by
    intro a c h
    simp only [Prod.mk.injEq] at h
    have h1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr) (by omega : r * a.1 = r * c.1)
    have h2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr) h.2
    exact Prod.ext h1 h2
  have hmap : ∀ q ∈ antidiagonal m, (r * q.1 + b, r * q.2) ∈ antidiagonal (r * m + b) := by
    intro q hq
    rw [mem_antidiagonal] at hq ⊢
    show r * q.1 + b + r * q.2 = r * m + b
    rw [← hq]; ring
  have hR : ∑ q ∈ antidiagonal m, coeff (r * q.1 + b) F * coeff q.2 f =
      ∑ q ∈ antidiagonal m, coeff (r * q.1 + b) F * coeff (r * q.2) (expand r hr f) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [coeff_expand_mul]
  rw [hR, ← Finset.sum_image (f := fun p : ℕ × ℕ => coeff p.1 F * coeff p.2 (expand r hr f))
    (s := antidiagonal m) (g := fun q => (r * q.1 + b, r * q.2)) (fun a _ c _ h => hinj h)]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact hmap q hq
  · intro p hp hpn
    rw [mem_antidiagonal] at hp
    by_cases hd : r ∣ p.2
    · obtain ⟨k, hk⟩ := hd
      exfalso; apply hpn
      have hkm : k ≤ m := by
        by_contra hlt
        have h1 := Nat.mul_le_mul_left r (show m + 1 ≤ k by omega)
        rw [Nat.mul_add, Nat.mul_one] at h1
        omega
      refine Finset.mem_image.mpr ⟨(m - k, k), ?_, ?_⟩
      · rw [mem_antidiagonal]; omega
      · have h2 : r * (m - k) = r * m - r * k := Nat.mul_sub r m k
        have h3 : r * k ≤ r * m := Nat.mul_le_mul_left r hkm
        refine Prod.ext ?_ hk.symm
        show r * (m - k) + b = p.1
        omega
    · rw [coeff_expand_of_not_dvd r hr _ hd, mul_zero]

/-- The generating series `H(z) = ∑_{j ≥ 0} h_j z^j`. -/
noncomputable def Hz (h : ℤ → K) : K⟦X⟧ := PowerSeries.mk fun n : ℕ => h (n : ℤ)

/-- The series `G(z) = ∑_c z^c g_c(z^r)` of an annihilator given by its fixed components. -/
noncomputable def Gz {q : ℕ} (r : ℕ) (hr : r ≠ 0) (cph : Fin q → ℕ) (t0 s0 : ℕ) (gC : Fin q → K⟦X⟧)
    (gt gs : K⟦X⟧) : K⟦X⟧ :=
  ∑ j, X ^ cph j * expand r hr (gC j) + X ^ t0 * expand r hr gt + X ^ s0 * expand r hr gs

theorem compPh_X_pow_mul_expand {r : ℕ} (hr : r ≠ 0) (h : ℤ → K) (hneg : ∀ m, m < 0 → h m = 0)
    {b : ℕ} (hb : b < r) (c : ℕ) (f : K⟦X⟧) :
    compPh r b (Hz h * (X ^ c * expand r hr f)) = Lser h (r : ℤ) (b : ℤ) (c : ℤ) * f := by
  rw [← mul_assoc, compPh_mul_expand hr hb]
  congr 1
  ext m
  rw [coeff_compPh, coeff_mul_X_pow', Lser, coeff_mk, Hz, coeff_mk]
  split_ifs with hc
  · congr 1; rw [Nat.cast_sub hc]; push_cast; ring
  · exact (hneg _ (by push_cast; omega)).symm

theorem cycRow_eq_compPh {q : ℕ} {r : ℕ} (hr : r ≠ 0) (h : ℤ → K) (hneg : ∀ m, m < 0 → h m = 0)
    (cph : Fin q → ℕ) (t0 s0 : ℕ) (gC : Fin q → K⟦X⟧) (gt gs : K⟦X⟧) {b : ℕ} (hb : b < r) :
    cycRow h (r : ℤ) (fun j => (cph j : ℤ)) (t0 : ℤ) (s0 : ℤ) gC gt gs (b : ℤ) =
      compPh r b (Hz h * Gz r hr cph t0 s0 gC gt gs) := by
  unfold cycRow Gz
  rw [mul_add, mul_add, Finset.mul_sum, compPh_add, compPh_add, compPh_sum,
    compPh_X_pow_mul_expand hr h hneg hb, compPh_X_pow_mul_expand hr h hneg hb]
  simp only [compPh_X_pow_mul_expand hr h hneg hb, Nat.cast_id]

theorem compPh_X_pow_mul_expand_self {r : ℕ} (hr : r ≠ 0) {b β : ℕ} (hb : b < r) (hβ : β < r)
    (f : K⟦X⟧) :
    compPh r b (X ^ β * expand r hr f) = if b = β then f else 0 := by
  ext m
  rw [coeff_compPh, coeff_X_pow_mul']
  by_cases hbβ : b = β
  · subst hbβ
    simp only [ite_true, le_add_iff_nonneg_left, zero_le, Nat.add_sub_cancel]
    rw [coeff_expand_mul]
  · simp only [hbβ, ite_false, map_zero]
    split_ifs with hle
    · apply coeff_expand_of_not_dvd
      intro hd
      obtain ⟨k, hk⟩ := hd
      have h1 : (r * m + b) % r = b := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hb
      have h2 : r * m + b = r * k + β := by omega
      have h3 : (r * k + β) % r = β := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hβ
      rw [h2, h3] at h1
      exact hbβ h1.symm
    · rfl

end Comp

end SkewRibbonRecognition
