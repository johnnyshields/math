-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/MixedKeyedWaveCurrent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/MixedKeyedWaveCurrent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/MixedKeyedWaveCurrent.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.MixedKeyedCurrent
import SkewRibbonRecognition.Comparison.ClippedWaveCurrent

/-!
# The keyed effective current of a mixed chart with formal waves

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:effective-current` and
`ph:mixed-whole-gradient` at a mixed finer: the full no-wave comparison at a point of the wave
ring, whose coarse record is clipped to the source.  `mixed_wave_field_current_clip` is
`mixed_keyed_field_current_clip` read over `WaveRing F`, through its fraction field, exactly as
`wave_field_current_clip` is for the ordinary source.

* `mixedActualCompress_map`: the keyed compression commutes with a ring map when the fixed block
  is invertible.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix SkewGluing PowerSeries Endpoints

section Map

variable {R S : Type*} [CommRing R] [CommRing S] {k' : ℕ}

/-- **The keyed compression commutes with a ring map**, when the fixed block is invertible. -/
theorem mixedActualCompress_map {m : Type*} [Fintype m] (f : R →+* S) (H : R⟦X⟧)
    (M r v t : ℕ) (B₀ C₀ : Fin k' → ℕ) (σ : Fin k') (jx ky : m → ℕ) (Q : ℕ)
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (j k : m) :
    mixedActualCompress (PowerSeries.map f H) M r v t B₀ C₀ σ jx ky Q j k
      = f (mixedActualCompress H M r v t B₀ C₀ σ jx ky Q j k) := by
  unfold mixedActualCompress
  simp only [Matrix.of_apply]
  split_ifs with hj
  · rw [actualFixed_map, map_nonsing_inv_of_isUnit f _ hD]
    have e1 : mixedCoarseRow (K := S) M v B₀ σ = (mixedCoarseRow (K := R) M v B₀ σ).map f := by
      ext a q; simp only [mixedCoarseRow, of_apply, map_apply]; split_ifs <;> simp
    have e2 : raisedFixed (PowerSeries.map f H) M r v Q B₀ C₀
        = (raisedFixed H M r v Q B₀ C₀).map f := by
      ext p q; simp [raisedFixed, hEntry_map]
    have e3 : ∀ Q', coarseColsFix (PowerSeries.map f H) M r v t Q' B₀ ky
        = (coarseColsFix H M r v t Q' B₀ ky).map f := by
      intro Q'; ext p q; simp [coarseColsFix, hEntry_map]
    have e4 : mixedCompress ((actualFixed H M r v B₀ C₀)⁻¹.map f)
        ((raisedFixed H M r v Q B₀ C₀).map f) ((coarseColsFix H M r v t 0 B₀ ky).map f)
        ((coarseColsFix H M r v t Q B₀ ky).map f) =
        (mixedCompress (actualFixed H M r v B₀ C₀)⁻¹ (raisedFixed H M r v Q B₀ C₀)
          (coarseColsFix H M r v t 0 B₀ ky) (coarseColsFix H M r v t Q B₀ ky)).map f := by
      have hsub : ∀ A B : Matrix (FixIdx M v B₀) m R, (A - B).map f = A.map f - B.map f :=
        fun A B => by ext; simp
      unfold mixedCompress
      simp only [Matrix.map_mul, hsub, Matrix.mul_assoc]
    rw [e1, e2, e3, e3, e4, ← Matrix.map_mul]
    rfl
  · simp

end Map

section Wave

variable {F : Type*} [Field F] [CharZero F] [Algebra ℚ F] {k' : ℕ}

/-- **The full no-wave comparison of a mixed source at a point with formal waves.** -/
theorem mixed_wave_field_current_clip {n nE nU : ℕ} (H G P : (WaveRing F)⟦X⟧) (hP : G * H = P)
    (h0 : coeff 0 H ≠ 0) (ψ : GradedRing →+* F) (V V' : Profile n) (hs : V.schur = V'.schur)
    (PE : Profile nE) (PU : Profile nU) (Q : ℕ) (hT : raisedTrace PE Q = raisedTrace PU Q)
    (hsEU : PE.schur = PU.schur) (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (σ : Fin k')
    (hσ : C₀ σ = s) (hst : s < r) (xN yN xN' yN' : Fin (n + 1) → ℕ)
    (hxN : ∀ i, (xN i : ℤ) = V.xi i) (hyN : ∀ l, (yN l : ℤ) = V.zeta l)
    (hxN' : ∀ i, (xN' i : ℤ) = V'.xi i) (hyN' : ∀ l, (yN' l : ℤ) = V'.zeta l)
    (hxM : ∀ i, xN i ≤ M) (hxM' : ∀ i, xN' i ≤ M) {N N' : Type*} [Fintype N] [DecidableEq N]
    [Fintype N'] [DecidableEq N'] (e : Fin (n + 1) ⊕ N ≃ FixIdx M v B₀)
    (he : ∀ i, (e (Sum.inl i)).1.1.val = xN i ∧ (e (Sum.inl i)).1.2 = σ)
    (eR eC : Fin (nE + 1) ≃ Fin (n + 1) ⊕ N)
    (hER : ∀ i, (((e (eR i)).1.1.val * r + B₀ (e (eR i)).1.2 : ℕ) : ℤ) = PE.xi i)
    (hEC : ∀ j, ((Sum.elim (fun l => yN l * r + t) (fun q : N =>
      (e (Sum.inr q)).1.1.val * r + C₀ (e (Sum.inr q)).1.2) (eC j) : ℕ) : ℤ) = PE.zeta j)
    (e' : Fin (n + 1) ⊕ N' ≃ FixIdx M v B₀)
    (he' : ∀ i, (e' (Sum.inl i)).1.1.val = xN' i ∧ (e' (Sum.inl i)).1.2 = σ)
    (eR' eC' : Fin (nU + 1) ≃ Fin (n + 1) ⊕ N')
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
      coeff ((x - y) * r + s) G = -waveC (ψ (coherentLetter ((x : ℤ) - y))))
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (hS : ψ (coherentMatrix V).det ≠ 0)
    {m : Type*} [Fintype m] (jx ky : m → ℕ) (hjx : Function.Injective jx)
    (hky : Function.Injective ky) (hjxV : ∀ i, ∃ j, jx j = xN i)
    (hkyV : ∀ l, ∃ k, ky k = yN l) (hjxV' : ∀ i, ∃ j, jx j = xN' i)
    (hkyV' : ∀ l, ∃ k, ky k = yN' l) :
    ∑ j, ∑ k, waveC (ψ (absAdj V (jx j) (ky k) - absAdj V' (jx j) (ky k))) *
      mixedActualCompress H M r v t B₀ C₀ σ jx ky Q j k = 0 := by
  haveI : IsDomain (WaveRing F) := NoZeroDivisors.to_isDomain _
  set ι := algebraMap (WaveRing F) (FractionRing (WaveRing F))
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  haveI : CharZero (FractionRing (WaveRing F)) :=
    charZero_of_injective_ringHom (f := ι.comp waveC) (RingHom.injective _)
  have hDK : IsUnit (actualFixed (PowerSeries.map ι H) M r v B₀ C₀).det := by
    rw [actualFixed_map, show ((actualFixed H M r v B₀ C₀).map ι).det =
      ι (actualFixed H M r v B₀ C₀).det from (RingHom.map_det ι _).symm]; exact hD.map ι
  have hψ : Function.Injective (ι.comp waveC) := hι.comp waveC_injective
  have hK := mixed_keyed_field_current_clip (PowerSeries.map ι H) (PowerSeries.map ι G)
    (PowerSeries.map ι P) (by rw [← map_mul, hP])
    (by rw [coeff_map]; exact (map_ne_zero_iff ι hι).mpr h0) ((ι.comp waveC).comp ψ) V V' hs PE PU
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
    (by
      intro h
      apply hS
      exact hψ (by rw [map_zero]; exact h))
    jx ky hjx hky hjxV hkyV hjxV' hkyV'
  simp only [mixedActualCompress_map ι H M r v t B₀ C₀ σ jx ky Q hD, RingHom.comp_apply,
    ← map_mul, ← map_sum] at hK
  exact (map_eq_zero_iff ι hι).mp hK

end Wave

end SkewRibbonRecognition.Comparison
