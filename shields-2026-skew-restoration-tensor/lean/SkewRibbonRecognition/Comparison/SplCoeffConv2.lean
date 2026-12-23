-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplCoeffConv2.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplCoeffConv2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplCoeffConv2.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplCoeffConv

/-!
# The coefficients of \(H G_J\) and \(H C_J\) as sums over the beta sets

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`:
`coeff_HG_eq_sum` writes \([z^n] H G_J\) as \(\sum_{y \in Y_J} G_y h_{n-y}\) (the form of the
fine-point numerator coordinates), and `coeff_HC_eq_sum` writes \([z^m] H C_J\) as
\(\sum_{x \in X_J} \mathrm{cf}_x h_{m-N+x}\).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap SkewRibbonRecognition.Comparison Endpoints Polynomial

variable {K : Type*} [AddCommMonoid K]

/-- **A sum over `0 ≤ j ≤ n` is a sum over a support set.** -/
theorem sum_range_eq_sum_support (F : ℤ → K) (S : Finset ℤ) (n : ℕ) (hS0 : ∀ y ∈ S, 0 ≤ y)
    (hSn : ∀ y ∈ S, (n : ℤ) < y → F y = 0) (hF : ∀ y, y ∉ S → F y = 0) :
    ∑ j ∈ Finset.range (n + 1), F (j : ℤ) = ∑ y ∈ S, F y := by
  classical
  set A : Finset ℤ := (Finset.range (n + 1)).image (Nat.cast : ℕ → ℤ) with hA
  have h1 : ∑ j ∈ Finset.range (n + 1), F (j : ℤ) = ∑ y ∈ A, F y :=
    (Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)).symm
  have h2 : ∑ y ∈ S ∩ A, F y = ∑ y ∈ A, F y :=
    Finset.sum_subset Finset.inter_subset_right fun y hyA hyS => hF y (fun h => hyS
      (Finset.mem_inter.mpr ⟨h, hyA⟩))
  have h3 : ∑ y ∈ S ∩ A, F y = ∑ y ∈ S, F y :=
    Finset.sum_subset Finset.inter_subset_left fun y hyS hyA => hSn y hyS (by
      by_contra hle
      apply hyA
      refine Finset.mem_inter.mpr ⟨hyS, ?_⟩
      rw [hA, Finset.mem_image]
      exact ⟨y.toNat, Finset.mem_range.mpr (by have := hS0 y hyS; omega),
        by have := hS0 y hyS; omega⟩)
  rw [h1, ← h2, h3]

/-- **\([z^m] H G_J\) as a sum over the columns.** -/
theorem coeff_HG_eq_sum {n : ℕ} (P : Profile n) (m : ℕ) :
    PowerSeries.coeff m (seriesOf fracLetters *
        ((coframeOf fracLetters (betaDiagramOf P) : (FractionRing Lambda)[X]) :
          PowerSeries (FractionRing Lambda)))
      = ∑ y ∈ Finset.univ.image P.zeta, gfullK hΛK P y * hΛK ((m : ℤ) - y) := by
  classical
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have : ∀ j ∈ Finset.range (m + 1),
      PowerSeries.coeff j ((coframeOf fracLetters (betaDiagramOf P) : (FractionRing Lambda)[X]) :
          PowerSeries (FractionRing Lambda)) *
        PowerSeries.coeff (m - j) (seriesOf fracLetters)
      = gfullK hΛK P (j : ℤ) * hΛK ((m : ℤ) - (j : ℤ)) := fun j hj => by
    rw [Polynomial.coeff_coe, coeff_coframeOf_eq_gfullK, seriesOf, PowerSeries.coeff_mk,
      fracLetters_eq]
    have := Finset.mem_range.mp hj
    rw [Nat.cast_sub (by omega)]
  rw [Finset.sum_congr rfl this]
  refine sum_range_eq_sum_support (fun y => gfullK hΛK P y * hΛK ((m : ℤ) - y)) _ m ?_ ?_ ?_
  · intro y hy
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
    rw [← hi]
    exact P.zeta_nonneg i
  · intro y _ hy
    rw [hΛK_neg (by omega), mul_zero]
  · intro y hy
    rw [gfullK_eq_zero_of_not_col hΛK P y (fun i hi => hy (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)),
      zero_mul]

/-- **\([z^m] H C_J\) as a sum over the rows.** -/
theorem coeff_HC_eq_sum {n : ℕ} (P : Profile n) (m : ℕ) :
    PowerSeries.coeff m (seriesOf fracLetters *
        ((leftCoframeOf fracLetters (betaDiagramOf P) : (FractionRing Lambda)[X]) :
          PowerSeries (FractionRing Lambda)))
      = ∑ x ∈ Finset.univ.image P.xi, cfK hΛK P x * hΛK ((m : ℤ) - (P.xi 0 - x)) := by
  classical
  rw [leftCoframeOf_fracLetters_eq, coeff_HG_eq_sum]
  have himg : Finset.univ.image P.rotate.zeta
      = (Finset.univ.image P.xi).image (fun x => P.xi 0 - x) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Profile.zeta_rotate]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨P.xi i.rev, ⟨i.rev, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨i, rfl⟩, rfl⟩; exact ⟨i.rev, by rw [Fin.rev_rev]⟩
  rw [himg, Finset.sum_image (fun a _ b _ h => by simpa using h)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [cfK_eq_gfullK_rotate]

end SkewRibbonRecognition
