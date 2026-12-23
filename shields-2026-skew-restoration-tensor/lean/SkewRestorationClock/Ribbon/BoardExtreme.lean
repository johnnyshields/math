/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/BoardExtreme.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.BoardColor
import SkewRestorationClock.Ribbon.BoardPole

/-!
# The extreme entry of a block of the color

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `eq:border`): "At a positive component's extreme upper entry `(a, b)` the
value is `1/χ_C` for the whole `C`", and «Ribbon outers and stationary private intervals»
(`sec:ribbon-outer`, `lem:threshold`): "At positive span use the monic `χ_C` as pole coordinate."

`ext_entry_expansion`: let `s = a₀ h_b + R₀` be a linear form, `ι` an expansion with
`ι ∘ algebraMap = expandHom b (expPoint a₀ R₀)`, and `P` a positive block whose determinant is an
associate of `s`.  Then the extreme entry `L[φ_0, e φ_n]` of the padded inverse expands to `T⁻¹`.

`bdet_pole`: the determinant of any block expands as `T^ε` times a power series with nonzero
constant coefficient, `ε = 1` for the blocks of the color and `ε = 0` otherwise.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators PowerSeries MvPolynomial Matrix

section Extreme

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

theorem ext_entry_expansion
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {b : ℕ+} {s a₀ R₀ : Lambda}
    (hs : LinForm b s a₀ R₀) (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) =
      expandHom b (expPoint a₀ R₀) p)
    {k : ℕ} (P : PosBlock e k) (hass : Associated s (bdet e k)) :
    ι (L (P.openC : Fin (m + 1)) (e P.closeC)) = HahnSeries.single (-1 : ℤ) (1 : KK) := by
  classical
  obtain ⟨R, hlin⟩ := P.linForm he
  have hb : b = P.span he := assoc_top_eq hs hlin hass
  obtain ⟨κ, hκ, hq, ha, hR⟩ := assoc_linear (hb ▸ hs) hlin hass
  subst hb
  have hcut : ∀ c c' : C, compIdx e c < compIdx e c' →
      ((e c : Fin (m + 1)) : ℕ) < (c' : Fin (m + 1)) := sorted_cut
  obtain ⟨hform, hne⟩ := extreme_entry_formula hL e (compIdx e) hcut k P.n P.φ.toEquiv
  set ak : Lambda := (-1 : Lambda) ^ P.n * ((jtInc P.rows P.cols).submatrix (Fin.last P.n).succAbove
    (0 : Fin (P.n + 1)).succAbove).det with hak
  have hdet : (jtInc P.rows P.cols).det = bdet e k := P.bdet_eq.symm
  have hLval : L (P.openC : Fin (m + 1)) (e P.closeC) =
      algebraMap Lambda LambdaField ak / algebraMap Lambda LambdaField (bdet e k) := by
    have := hform
    simp only [PosBlock.openC, PosBlock.closeC]
    rw [show (L ((P.φ 0).1 : Fin (m + 1)) (e (P.φ (Fin.last P.n)).1 : Fin (m + 1))) = _ from this]
    rw [← hdet, hak]
    simp [map_mul, map_pow, map_neg]
    rfl
  have hak0 : ak ≠ 0 := hlin.ne
  have hlak : letter ak ≠ 0 := letter_ne_zero hak0
  have hexp : expandHom (P.span he) (expPoint a₀ R₀) (bdet e k) =
      HahnSeries.C (letter ak) * HahnSeries.single (1 : ℤ) (1 : KK) := by
    rw [hlin.eq]
    refine expand_linear hs.ne ak R hlin.fa hlin.fR ?_
    rw [hR, ha]
    simp only [letter, map_mul]
    ring
  rw [hLval, map_div₀, hι, hι, hexp, expandHom_free _ _ ak hlin.fa, show toLexHom (letterHom ak) = letter ak from rfl]
  have hCne : (HahnSeries.C (letter ak) : LaurentSeries KK) ≠ 0 := by
    intro h0
    have := congrArg (fun x : LaurentSeries KK => x.coeff 0) h0
    simp at this
    exact hlak this
  have hT : (HahnSeries.single (1 : ℤ) (1 : KK) : LaurentSeries KK) *
      HahnSeries.single (-1 : ℤ) (1 : KK) = 1 := by
    rw [HahnSeries.single_mul_single]; simp
  have hT0 : (HahnSeries.single (1 : ℤ) (1 : KK) : LaurentSeries KK) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hT; exact zero_ne_one hT
  rw [div_eq_iff (mul_ne_zero hCne hT0)]
  linear_combination (-(HahnSeries.C (letter ak) : LaurentSeries KK)) * hT


theorem bdet_expand
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ)) {b : ℕ+} {s a₀ R₀ : Lambda}
    (hs : LinForm b s a₀ R₀) {k : ℕ} (P : PosBlock e k) (hass : Associated s (bdet e k)) :
    ∃ x : KK, x ≠ 0 ∧ expandHom b (expPoint a₀ R₀) (bdet e k) =
      HahnSeries.C x * HahnSeries.single (1 : ℤ) (1 : KK) := by
  obtain ⟨R, hlin⟩ := P.linForm he
  have hb : b = P.span he := assoc_top_eq hs hlin hass
  obtain ⟨κ, hκ, hq, ha, hR⟩ := assoc_linear (hb ▸ hs) hlin hass
  subst hb
  refine ⟨letter ((-1 : Lambda) ^ P.n * ((jtInc P.rows P.cols).submatrix (Fin.last P.n).succAbove
    (0 : Fin (P.n + 1)).succAbove).det), letter_ne_zero hlin.ne, ?_⟩
  rw [hlin.eq]
  refine expand_linear hs.ne _ R hlin.fa hlin.fR ?_
  rw [hR, ha]
  simp only [letter, map_mul]
  ring

open Classical in
/-- **The pole order of a block determinant.** -/
theorem bdet_pole
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {b : ℕ+}
    {s a₀ R₀ : Lambda} (hs : LinForm b s a₀ R₀) (hirr : Irreducible s)
    (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b (expPoint a₀ R₀) p)
    (k : ℕ) (hk : ∃ c : C, compIdx e c = k) :
    ∃ g : LaurentSeries KK, Regular g ∧ g.coeff 0 ≠ 0 ∧
      ι (algebraMap Lambda LambdaField (bdet e k)) = HahnSeries.single
        ((if Associated s (bdet e k) then 1 else 0 : ℕ) : ℤ) (1 : KK) * g := by
  classical
  rcases block_cases e he hweak k hk with ⟨c₀, hc₀, hone, hee⟩ | ⟨⟨P⟩⟩
  · have h1 : bdet e k = 1 := block_det_unit e (compIdx e) k c₀ hc₀ hone hee
    have hna : ¬ Associated s (bdet e k) := by
      rw [h1]; intro h
      exact hirr.not_isUnit (associated_one_iff_isUnit.mp h)
    refine ⟨1, ⟨1, map_one _⟩, by simp, ?_⟩
    rw [if_neg hna, h1, map_one, map_one]; simp
  · by_cases hass : Associated s (bdet e k)
    · obtain ⟨x, hx, hexp⟩ := bdet_expand he hs P hass
      refine ⟨HahnSeries.C x, regular_C x, ?_, ?_⟩
      · simp [hx]
      · rw [hι, hexp, if_pos hass]; simp
    · have hirr' := P.irreducible he
      refine ⟨expandHom b (expPoint a₀ R₀) (bdet e k), regular_of_expand _ _ _,
        evalAt_ne_zero_nonassoc hs hirr _ hirr' hass, ?_⟩
      rw [hι, if_neg hass]; simp

end Extreme

end SkewRestorationClock.Ribbon
