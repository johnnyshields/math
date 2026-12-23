/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/DetTrace.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.PrivateStationary
import SkewRestorationClock.Ribbon.TurnWindow
import SkewRestorationClock.Ribbon.WindowTrace
import SkewRestorationClock.Ribbon.WindowStarts
import SkewRestorationClock.Ribbon.WindowPaired

/-!
# The end traces from the multiplicities of the local determinants

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`lem:private-count`, `lem:stationary`): "both end determinants and ranks agree".

* `associated_of_emultiplicity_eq`: two nonzero elements of `Λ` with the same multiplicity at every
  prime are associates;
* `window_det_associated`: two cut windows whose numbers of blocks of every prime color agree have
  associated local determinants (`winPair_mult`);
* `blk_trace_eq_of_associated`: associated local determinants give equal traces `tr (M_f P_J)` of
  the principal blocks of the projection (`window_logDeriv`: the logarithmic derivative sees the
  determinant up to a rational constant), for every variation `D H = H f`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators PowerSeries

/-- Two nonzero elements of `Λ` with the same multiplicity at every prime are associates. -/
theorem associated_of_emultiplicity_eq {a b : Lambda} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p : Lambda, Prime p → emultiplicity p a = emultiplicity p b) : Associated a b :=
  associated_of_dvd_dvd
    ((UniqueFactorizationMonoid.dvd_iff_emultiplicity_le ha).mpr fun p hp => (h p hp).le)
    ((UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hb).mpr fun p hp => (h p hp).ge)

/-- A derivation of a field of characteristic `0` over `ℤ` vanishes on rationals. -/
theorem derivation_ratCast {K : Type*} [Field K] [CharZero K] (D : Derivation ℤ K K) (q : ℚ) :
    D (q : K) = 0 := by
  rw [Rat.cast_def, Derivation.leibniz_div_const D _ _ (by simpa using D.map_natCast q.den)]
  simp [D.map_intCast]

/-- **Proportional determinants have equal logarithmic derivatives.** -/
theorem eq_of_proportional_logDeriv {K : Type*} [Field K] [CharZero K] (D : Derivation ℤ K K)
    {d d' t t' : K} (hd' : d' ≠ 0) (κ : ℚ) (hrel : d' = (κ : K) * d) (h1 : D d = d * t)
    (h2 : D d' = d' * t') : t = t' := by
  have h3 : D d' = (κ : K) * D d := by
    rw [hrel, Derivation.leibniz, derivation_ratCast D κ, smul_zero, add_zero, smul_eq_mul]
  rw [h1] at h3
  have e : d' * t' = d' * t := by rw [← h2, h3, hrel]; ring
  exact (mul_left_cancel₀ hd' e).symm

section Window

variable {m : ℕ}

open Classical in
/-- **Associated local determinants from equal block counts.**  Two cut windows (of two boards) of
the same length with the same number of blocks of every prime color have associated local
determinants. -/
theorem window_det_associated {C I C' I' : Finset (Fin (m + 1))} {e : C ≃ I} {e' : C' ≃ I'}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (he' : ∀ c d : C', ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e' c : Fin (m + 1)) : ℕ) < ((e' d : Fin (m + 1)) : ℕ))
    (hweak' : ∀ c : C', ((c : Fin (m + 1)) : ℕ) ≤ ((e' c : Fin (m + 1)) : ℕ))
    {a a' w : ℕ} (hw : a + (w + 1) ≤ m + 1) (hw' : a' + (w + 1) ≤ m + 1)
    (hb1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a → ((e c : Fin (m + 1)) : ℕ) < a)
    (hb2 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < a + (w + 1))
    (hb1' : ∀ c : C', ((c : Fin (m + 1)) : ℕ) < a' → ((e' c : Fin (m + 1)) : ℕ) < a')
    (hb2' : ∀ c : C', ((c : Fin (m + 1)) : ℕ) < a' + (w + 1) →
      ((e' c : Fin (m + 1)) : ℕ) < a' + (w + 1))
    (hne : detΛ (winPair hw e (hwin_of_balanced hweak hb1 hb2)) ≠ 0)
    (hne' : detΛ (winPair hw' e' (hwin_of_balanced hweak' hb1' hb2')) ≠ 0)
    (hcount : ∀ s : Lambda, Prime s →
      ((startsColor e s).filter fun t => a ≤ t ∧ t < a + (w + 1)).card =
        ((startsColor e' s).filter fun t => a' ≤ t ∧ t < a' + (w + 1)).card) :
    Associated (detΛ (winPair hw e (hwin_of_balanced hweak hb1 hb2)))
      (detΛ (winPair hw' e' (hwin_of_balanced hweak' hb1' hb2'))) := by
  refine associated_of_emultiplicity_eq hne hne' fun s hs => ?_
  rw [winPair_mult hw he hweak hb1 hb2 hs, winPair_mult hw' he' hweak' hb1' hb2' hs,
    card_winColorBlocks_eq e hb1 s, card_winColorBlocks_eq e' hb1' s, hcount s hs]

end Window

section Trace

variable {m : ℕ} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CH IH : Finset (Fin (m + 1))}

/-- **Associated local determinants give equal window traces.** -/
theorem blk_trace_eq_of_associated
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) {a a' w : ℕ}
    (hw : a + (w + 1) ≤ m + 1) (hw' : a' + (w + 1) ≤ m + 1)
    (hc1 : IsCut LH a) (hc2 : IsCut LH (a + (w + 1))) (hc1' : IsCut LH a')
    (hc2' : IsCut LH (a' + (w + 1))) (U : LambdaField⟦X⟧) (hU : constantCoeff U ≠ 0)
    {f : LambdaField⟦X⟧} (D : DerOn LambdaField) (hD : IsVariation D m jtSeries f)
    (hrow : ∀ i ∈ IH, (i : ℕ) < m)
    (eA : (Finset.univ.filter fun j => winEmb a w hw j ∈ CH) ≃
      (Finset.univ.filter fun j => winEmb a w hw j ∈ IH))
    (eA' : (Finset.univ.filter fun j => winEmb a' w hw' j ∈ CH) ≃
      (Finset.univ.filter fun j => winEmb a' w hw' j ∈ IH))
    (hass : Associated (detΛ eA) (detΛ eA')) :
    Matrix.trace (mulMat w f * blk (projOpOf LH jtSeries U) a a (w + 1)) =
      Matrix.trace (mulMat w f * blk (projOpOf LH jtSeries U) a' a' (w + 1)) := by
  have l1 := window_logDeriv D hH hw hc1 hc2 U hU hD (fun i hi _ _ => hrow i hi) eA
  have l2 := window_logDeriv D hH hw' hc1' hc2' U hU hD (fun i hi _ _ => hrow i hi) eA'
  rw [det_square_jt_eq] at l1 l2
  obtain ⟨κ, hκ, hq⟩ := assoc_const hass
  have hn2 : algebraMap Lambda LambdaField (detΛ eA') ≠ 0 := by
    have := det_square_ne_zero (isPaddedInverse_blk hH hw' hc1' hc2') eA'
    rwa [det_square_jt_eq] at this
  have hrel : algebraMap Lambda LambdaField (detΛ eA') =
      (κ : LambdaField) * algebraMap Lambda LambdaField (detΛ eA) := by
    rw [hq, map_mul]
    congr 1
    exact eq_ratCast ((algebraMap Lambda LambdaField).comp MvPolynomial.C) κ
  exact eq_of_proportional_logDeriv D hn2 κ hrel l1 l2

open Classical in
/-- **The end traces of a mate reading from the block counts and the ranks.**  The principal blocks
of the projection `P` of one board at two cut windows `[a, a + w + 1)`, `[a', a' + w + 1)` have the
same trace against `S_v` for every `v ≤ w` when the numbers of starts of every prime color in the
two windows agree (`v ≥ 1`) and the ranks `tr P_J` agree (`v = 0`). -/
theorem blk_trace_shift_eq_of_counts
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : 0 ∉ CH) (hlastH : Fin.last m ∉ IH)
    (eH : CH ≃ IH)
    (heH : ∀ c d : CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH c : Fin (m + 1)) : ℕ) < ((eH d : Fin (m + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (m + 1)) : ℕ) ≤ ((eH c : Fin (m + 1)) : ℕ)) {a a' w : ℕ}
    (hw : a + (w + 1) ≤ m + 1) (hw' : a' + (w + 1) ≤ m + 1)
    (hc1 : IsCut LH a) (hc2 : IsCut LH (a + (w + 1))) (hc1' : IsCut LH a')
    (hc2' : IsCut LH (a' + (w + 1)))
    (hcount : ∀ s : Lambda, Prime s →
      ((startsColor eH s).filter fun t => a ≤ t ∧ t < a + (w + 1)).card =
        ((startsColor eH s).filter fun t => a' ≤ t ∧ t < a' + (w + 1)).card)
    (hrank : Matrix.trace (blk (projOp m LH jtSeries) a' a' (w + 1)) =
      Matrix.trace (blk (projOp m LH jtSeries) a a (w + 1))) :
    ∀ v, v < w + 1 →
      Matrix.trace (shiftMat (w + 1) v * blk (projOp m LH jtSeries) a' a' (w + 1)) =
        Matrix.trace (shiftMat (w + 1) v * blk (projOp m LH jtSeries) a a (w + 1)) := by
  intro v hv
  rcases Nat.eq_zero_or_pos v with rfl | hv1
  · have h1 : shiftMat (K := LambdaField) (w + 1) 0 = 1 := by
      ext x y
      simp [shiftMat, Matrix.one_apply, Fin.ext_iff]
    rw [h1, Matrix.one_mul, Matrix.one_mul]
    exact hrank
  · have hcut : ∀ {b : ℕ} (c : CH), IsCut LH b → ((c : Fin (m + 1)) : ℕ) < b →
        ((eH c : Fin (m + 1)) : ℕ) < b := fun c hb hcb => balanced_of_isCut heH hwH hH hb c hcb
    have hb1 := fun c => hcut c hc1
    have hb2 := fun c => hcut c hc2
    have hb1' := fun c => hcut c hc1'
    have hb2' := fun c => hcut c hc2'
    have hne : ∀ {a₀ : ℕ} (hw₀ : a₀ + (w + 1) ≤ m + 1) (c1 : IsCut LH a₀)
        (c2 : IsCut LH (a₀ + (w + 1))) (hbb1 : ∀ c : CH, ((c : Fin (m + 1)) : ℕ) < a₀ →
          ((eH c : Fin (m + 1)) : ℕ) < a₀)
        (hbb2 : ∀ c : CH, ((c : Fin (m + 1)) : ℕ) < a₀ + (w + 1) →
          ((eH c : Fin (m + 1)) : ℕ) < a₀ + (w + 1)),
        detΛ (winPair hw₀ eH (hwin_of_balanced hwH hbb1 hbb2)) ≠ 0 := by
      intro a₀ hw₀ c1 c2 hbb1 hbb2 h0
      have := det_square_ne_zero (isPaddedInverse_blk hH hw₀ c1 c2)
        (winPair hw₀ eH (hwin_of_balanced hwH hbb1 hbb2))
      rw [det_square_jt_eq, h0, map_zero] at this
      exact this rfl
    have hass := window_det_associated heH hwH heH hwH hw hw' hb1 hb2 hb1' hb2' (hne hw hc1 hc2 hb1 hb2)
      (hne hw' hc1' hc2' hb1' hb2') hcount
    have hU : constantCoeff (unitU m LH jtSeries) ≠ 0 := by
      rw [constantCoeff_unitU LH jtSeries (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
    obtain ⟨D, hD⟩ := exists_variation m v hv1 (by omega)
    have := blk_trace_eq_of_associated hH hw' hw hc1' hc2' hc1 hc2 (unitU m LH jtSeries) hU D hD
      (fun i hi => lt_of_mem hlastH hi) _ _ hass.symm
    have e1 : mulMat w ((X : LambdaField⟦X⟧) ^ v) = shiftMat (w + 1) v := by
      rw [← tmat_eq_mulMat, tmat_X_pow]
    rw [e1] at this
    exact this

end Trace

end SkewRestorationClock.Ribbon
