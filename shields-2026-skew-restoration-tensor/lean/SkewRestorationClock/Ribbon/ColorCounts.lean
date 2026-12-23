/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/ColorCounts.lean (border matching and window readout)
import SkewRestorationClock.Ribbon.PairedScalar
import SkewRestorationClock.Ribbon.WeakSquare
import SkewRestorationClock.Ribbon.ListsProfile

/-!
# The paired counts of connected whole functions

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`, last paragraph): "The product of determinants is therefore
determined up to a scalar ... Factoring recovers the paired counts of each connected whole
function".

* `detΛ e`: the determinant of the selected square of `M_H` over `Λ = ℚ[h_1, h_2, …]`.
* `paired_detΛ_scalar`: for two boards with the same terminal Schur complement,
  `detΛ^+ detΛ^-` of the source is a nonzero rational multiple of that of the mate.
* `WeakFactor e`: the determinant is a product of irreducible factors, the connected whole
  functions (isolated units contribute the factor one).  `weakFactor_of_blocks` derives this from a
  block decomposition of the square into blocks that are connected whole functions or units.
* `color_counts`: for four weak squares that factor this way, the multiset of associate classes of
  the factors of the source (the two readings together) equals that of the mate.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators PowerSeries

/-- The determinant of the selected square of `M_H` over `Λ`. -/
noncomputable def detΛ {m : ℕ} {C I : Finset (Fin (m + 1))} (e : C ≃ I) : Lambda :=
  (squareOf (mulMat m (PowerSeries.mk fun i => hh (i : ℤ))) e).det

theorem det_square_jt_eq {m : ℕ} {C I : Finset (Fin (m + 1))} (e : C ≃ I) :
    (squareOf (mulMat m jtSeries) e).det = algebraMap Lambda LambdaField (detΛ e) := by
  obtain ⟨A, hA⟩ := det_square_jt_eq_algebraMap e
  have : A = detΛ e := by
    unfold detΛ
    let M0 : Matrix (Fin (m + 1)) (Fin (m + 1)) Lambda :=
      mulMat m (PowerSeries.mk fun i => hh (i : ℤ))
    have hM : mulMat m jtSeries = M0.map (algebraMap Lambda LambdaField) := by
      ext i j
      simp only [mulMat_apply, Matrix.map_apply, M0, jtSeries, coeff_mk]
      split_ifs <;> simp
    have h2 : squareOf (mulMat m jtSeries) e =
        (squareOf M0 e).map (algebraMap Lambda LambdaField) := by
      ext c c'
      simp only [squareOf, Matrix.of_apply, Matrix.map_apply]
      rw [hM]; rfl
    rw [h2] at hA
    have := (RingHom.map_det (algebraMap Lambda LambdaField) (squareOf M0 e)).trans hA
    exact (IsFractionRing.injective Lambda LambdaField this).symm
  rw [hA, this]

/-- **`paired_det_scalar` over `Λ`.** -/
theorem paired_detΛ_scalar {m : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (eF : CF ≃ IF) (eF' : IF.map Fin.revPerm.toEmbedding ≃ CF.map Fin.revPerm.toEmbedding)
    (eH : CH ≃ IH) (eH' : IH.map Fin.revPerm.toEmbedding ≃ CH.map Fin.revPerm.toEmbedding) :
    ∃ κ : ℚ, κ ≠ 0 ∧ detΛ eF * detΛ eF' = MvPolynomial.C κ * (detΛ eH * detΛ eH') := by
  obtain ⟨κ, hκ, h⟩ := paired_det_scalar hF hH h0F h0H hlastF hlastH hχ eF eF' eH eH'
  refine ⟨κ, hκ, IsFractionRing.injective Lambda LambdaField ?_⟩
  simp only [map_mul]
  rw [← det_square_jt_eq eF, ← det_square_jt_eq eF', ← det_square_jt_eq eH,
    ← det_square_jt_eq eH']
  exact h

/-- A selected square whose determinant is a product of irreducible factors (connected whole
functions; isolated units contribute `1`). -/
def WeakFactor {m : ℕ} {C I : Finset (Fin (m + 1))} (e : C ≃ I) : Prop :=
  ∃ S : Multiset Lambda, (∀ x ∈ S, Irreducible x) ∧ detΛ e = S.prod

/-- **A block decomposition into connected whole functions and units gives `WeakFactor`.**  Let
`b` assign to every selected column the index of its component.  If every row of an earlier
component precedes every column of a later one (a cut between the components), the selected square
is lower block triangular, and its determinant is the product of the block determinants. -/
theorem weakFactor_of_blocks {m : ℕ} {C I : Finset (Fin (m + 1))} (e : C ≃ I) (b : C → ℕ)
    (hcut : ∀ c c', b c < b c' → ((e c : Fin (m + 1)) : ℕ) < (c' : Fin (m + 1)))
    (hblk : ∀ k ∈ Finset.univ.image b,
      Irreducible ((squareOf (mulMat m (PowerSeries.mk fun i => hh (i : ℤ))) e).toSquareBlock
        b k).det ∨
      ((squareOf (mulMat m (PowerSeries.mk fun i => hh (i : ℤ))) e).toSquareBlock b k).det = 1) :
    WeakFactor e := by
  classical
  set M := squareOf (mulMat m (PowerSeries.mk fun i => hh (i : ℤ))) e with hM
  have hz : ∀ c c', b c < b c' → M c c' = 0 := by
    intro c c' hb
    have := hcut c c' hb
    simp only [hM, squareOf, Matrix.of_apply, mulMat_apply]
    simp only [show ¬ ((c' : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ) by omega, ↓reduceIte]
  have hdet := det_lower_blocks M b hz
  refine ⟨((Finset.univ.image b).filter fun k => (M.toSquareBlock b k).det ≠ 1).val.map
      fun k => (M.toSquareBlock b k).det, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hx
    have hk' := Finset.mem_filter.mp hk
    exact (hblk k hk'.1).resolve_right hk'.2
  · change M.det = _
    rw [hdet]
    exact (Finset.prod_filter_ne_one _).symm

/-- **The paired counts of connected whole functions.**  If four selected squares factor into
irreducible functions and the paired products of the source and mate agree up to a nonzero rational
scalar, the associate classes of the factors, counted with multiplicity over the two readings,
agree. -/
theorem color_counts {m : ℕ} {C1 I1 C2 I2 C3 I3 C4 I4 : Finset (Fin (m + 1))}
    {e1 : C1 ≃ I1} {e2 : C2 ≃ I2} {e3 : C3 ≃ I3} {e4 : C4 ≃ I4}
    (h1 : WeakFactor e1) (h2 : WeakFactor e2) (h3 : WeakFactor e3) (h4 : WeakFactor e4)
    (hs : ∃ κ : ℚ, κ ≠ 0 ∧ detΛ e1 * detΛ e2 = MvPolynomial.C κ * (detΛ e3 * detΛ e4)) :
    ∃ S1 S2 S3 S4 : Multiset Lambda, detΛ e1 = S1.prod ∧ detΛ e2 = S2.prod ∧
      detΛ e3 = S3.prod ∧ detΛ e4 = S4.prod ∧
      (S1 + S2).map Associates.mk = (S3 + S4).map Associates.mk := by
  obtain ⟨S1, i1, d1⟩ := h1
  obtain ⟨S2, i2, d2⟩ := h2
  obtain ⟨S3, i3, d3⟩ := h3
  obtain ⟨S4, i4, d4⟩ := h4
  obtain ⟨κ, hκ, hk⟩ := hs
  refine ⟨S1, S2, S3, S4, d1, d2, d3, d4, ?_⟩
  refine associates_eq_of_prod ?_ ?_ ?_
  · intro x hx; rcases Multiset.mem_add.mp hx with h | h
    exacts [i1 x h, i2 x h]
  · intro x hx; rcases Multiset.mem_add.mp hx with h | h
    exacts [i3 x h, i4 x h]
  · rw [Multiset.prod_add, Multiset.prod_add, ← d1, ← d2, ← d3, ← d4, hk]
    have hu : IsUnit (MvPolynomial.C κ : Lambda) := (isUnit_iff_ne_zero.mpr hκ).map MvPolynomial.C
    exact (associated_isUnit_mul_left_iff hu).mpr (Associated.refl _)

end SkewRestorationClock.Ribbon
