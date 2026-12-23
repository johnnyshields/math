-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/MixedGradeClip.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/MixedGradeClip.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/MixedGradeClip.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.MixedKeyedWaveCurrent
import SkewRibbonRecognition.Completion.LineDeckGradeClip

/-!
# The graded keyed current of a mixed source with a clipped record

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient` (`ph:mixed-whole-gradient`):
the first graded part of the keyed effective current of a mixed source at a point of the wave
ring over the grading variable, with the record of the denominator clipped to the source
(`mixed_keyed_field_current_clip` in place of `keyed_field_current_clip`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix SkewGluing Endpoints

section GradeMixedClip

variable {F : Type*} [Field F] [CharZero F] [Algebra ℚ F] {k' : ℕ}

/-- **The graded keyed current of a mixed source with a clipped record.** -/
theorem mixed_grade_keyed_current_clip {n n' nE nU : ℕ} (ev : CoordRing →+* F)
    (Hw : (WaveRing F)⟦X⟧)
    (H G P : ((WaveRing F)⟦X⟧)⟦X⟧) (hP : G * H = P) (h0 : coeff 0 H ≠ 0)
    (hHw : PowerSeries.map PowerSeries.constantCoeff H = Hw)
    (V : Profile n) (V' : Profile n') (hs : V.schur = V'.schur)
    (PE : Profile nE) (PU : Profile nU) (Q : ℕ) (hT : raisedTrace PE Q = raisedTrace PU Q)
    (hsEU : PE.schur = PU.schur) (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (σ : Fin k')
    (hσ : C₀ σ = s) (hst : s < r) (xN yN : Fin (n + 1) → ℕ) (xN' yN' : Fin (n' + 1) → ℕ)
    (hxN : ∀ i, (xN i : ℤ) = V.xi i) (hyN : ∀ l, (yN l : ℤ) = V.zeta l)
    (hxN' : ∀ i, (xN' i : ℤ) = V'.xi i) (hyN' : ∀ l, (yN' l : ℤ) = V'.zeta l)
    (hxM : ∀ i, xN i ≤ M) (hxM' : ∀ i, xN' i ≤ M) {N N' : Type*} [Fintype N] [DecidableEq N]
    [Fintype N'] [DecidableEq N'] (e : Fin (n + 1) ⊕ N ≃ FixIdx M v B₀)
    (he : ∀ i, (e (Sum.inl i)).1.1.val = xN i ∧ (e (Sum.inl i)).1.2 = σ)
    (eR eC : Fin (nE + 1) ≃ Fin (n + 1) ⊕ N)
    (hER : ∀ i, (((e (eR i)).1.1.val * r + B₀ (e (eR i)).1.2 : ℕ) : ℤ) = PE.xi i)
    (hEC : ∀ j, ((Sum.elim (fun l => yN l * r + t) (fun q : N =>
      (e (Sum.inr q)).1.1.val * r + C₀ (e (Sum.inr q)).1.2) (eC j) : ℕ) : ℤ) = PE.zeta j)
    (e' : Fin (n' + 1) ⊕ N' ≃ FixIdx M v B₀)
    (he' : ∀ i, (e' (Sum.inl i)).1.1.val = xN' i ∧ (e' (Sum.inl i)).1.2 = σ)
    (eR' eC' : Fin (nU + 1) ≃ Fin (n' + 1) ⊕ N')
    (hER' : ∀ i, (((e' (eR' i)).1.1.val * r + B₀ (e' (eR' i)).1.2 : ℕ) : ℤ) = PU.xi i)
    (hEC' : ∀ j, ((Sum.elim (fun l => yN' l * r + t) (fun q : N' =>
      (e' (Sum.inr q)).1.1.val * r + C₀ (e' (Sum.inr q)).1.2) (eC' j) : ℕ) : ℤ) = PU.zeta j)
    (hinj : Function.Injective (colVal (fun l => yN l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hinj' : Function.Injective (colVal (fun l => yN' l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse : ∀ k₀ k, shiftCoeff G (yN k₀ * r) (yN k * r + t) = if k = k₀ then 1 else 0)
    (hcoarse' : ∀ k₀ k, shiftCoeff G (yN' k₀ * r) (yN' k * r + t) = if k = k₀ then 1 else 0)
    (R : ℕ) (hR : ∀ q : FixIdx M v B₀, q.1.1.val * r + B₀ q.1.2 ≤ R)
    (hY : ∀ k₀ m', coeff m' G ≠ 0 → yN k₀ * r + m' ≤ R → ∃ z, colVal (fun l => yN l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = yN k₀ * r + m')
    (hY' : ∀ k₀ m', coeff m' G ≠ 0 → yN' k₀ * r + m' ≤ R → ∃ z, colVal (fun l => yN' l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = yN' k₀ * r + m')
    (hfix : ∀ k₀ (p : FixIdx M v B₀), yN k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - yN k₀ * r) P = 0)
    (hfix' : ∀ k₀ (p : FixIdx M v B₀), yN' k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - yN' k₀ * r) P = 0)
    (hlet : ∀ x y : ℕ, y ≤ x → x ≤ M →
      coeff ((x - y) * r + s) G = -gradedEval ev (coherentLetter ((x : ℤ) - y)))
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det)
    (hS : gradedEval ev (coherentMatrix V).det ≠ 0)
    {m : Type*} [Fintype m] [DecidableEq m] (jx ky : m → ℕ) (hjx : Function.Injective jx)
    (hky : Function.Injective ky) (hjxV : ∀ i, ∃ j, jx j = xN i)
    (hkyV : ∀ l, ∃ k, ky k = yN l) (hjxV' : ∀ i, ∃ j, jx j = xN' i)
    (hkyV' : ∀ l, ∃ k, ky k = yN' l) (μ : ℕ)
    (hlow : ∀ g < μ, ∀ j k, gradeDiff g V V' (jx j) (ky k) = 0) :
    ∑ j, ∑ k, waveC (ev (gradeDiff μ V V' (jx j) (ky k))) *
      mixedActualCompress Hw M r v t B₀ C₀ σ jx ky Q j k = 0 := by
  obtain rfl := rows_eq_of_schur_eq hs
  haveI : IsDomain (WaveRing F) := NoZeroDivisors.to_isDomain _
  set ι := algebraMap ((WaveRing F)⟦X⟧) (FractionRing ((WaveRing F)⟦X⟧))
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  haveI : CharZero (FractionRing ((WaveRing F)⟦X⟧)) :=
    charZero_of_injective_ringHom (f := ι.comp (PowerSeries.C.comp waveC)) (RingHom.injective _)
  have hDK : IsUnit (actualFixed (PowerSeries.map ι H) M r v B₀ C₀).det := by
    rw [actualFixed_map, show ((actualFixed H M r v B₀ C₀).map ι).det =
      ι (actualFixed H M r v B₀ C₀).det from (RingHom.map_det ι _).symm]; exact hD.map ι
  have hK := mixed_keyed_field_current_clip (PowerSeries.map ι H) (PowerSeries.map ι G)
    (PowerSeries.map ι P) (by rw [← map_mul, hP])
    (by rw [coeff_map]; exact (map_ne_zero_iff ι hι).mpr h0) (ι.comp (gradedEval ev)) V V' hs PE PU
    Q hT hsEU M r v s t B₀ C₀ σ hσ hst xN yN xN' yN' hxN hyN hxN' hyN' hxM hxM' e he eR eC hER
    hEC e' he' eR' eC' hER' hEC' hinj hinj'
    (fun k₀ k => by rw [shiftCoeff_map, hcoarse]; split_ifs <;> simp)
    (fun k₀ k => by rw [shiftCoeff_map, hcoarse']; split_ifs <;> simp)
    R hR
    (fun k₀ m' h hle => hY k₀ m' (fun h' => h (by rw [coeff_map, h', map_zero])) hle)
    (fun k₀ m' h hle => hY' k₀ m' (fun h' => h (by rw [coeff_map, h', map_zero])) hle)
    (fun k₀ p hp => by rw [coeff_map, hfix k₀ p hp, map_zero])
    (fun k₀ p hp => by rw [coeff_map, hfix' k₀ p hp, map_zero])
    (fun x y hxy hxM => by rw [coeff_map, hlet x y hxy hxM]; simp) hDK
    ((map_ne_zero_iff ι hι).mpr hS) jx ky hjx hky hjxV hkyV hjxV' hkyV'
  simp only [mixedActualCompress_map ι H M r v t B₀ C₀ σ jx ky Q hD, RingHom.comp_apply,
    ← map_mul, ← map_sum] at hK
  have hT0 := (map_eq_zero_iff ι hι).mp hK
  have hg := grade_current_series Finset.univ Finset.univ
    (fun j k => gradedEval ev (absAdj V (jx j) (ky k) - absAdj V' (jx j) (ky k)))
    (fun j k => mixedActualCompress H M r v t B₀ C₀ σ jx ky Q j k) μ hT0 (fun j k g hg => by
      rw [coeff_gradedEval, Polynomial.coeff_sub]
      have := hlow g hg j k
      unfold gradeDiff gradeAdj at this
      rw [this, map_zero, map_zero])
  rw [← hg]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_gradedEval, Polynomial.coeff_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← mixedActualCompress_map _ H M r v t B₀ C₀ σ jx ky Q hD, hHw]
  rfl

end GradeMixedClip

end SkewRibbonRecognition.Comparison
