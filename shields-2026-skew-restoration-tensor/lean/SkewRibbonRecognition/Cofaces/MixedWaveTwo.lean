-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedWaveTwo.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedWaveTwo.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedWaveTwo.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.MixedKeyedWaveCurrent
import SkewRibbonRecognition.Endpoints.FirstGradeDiagonals

/-!
# The wave current of a mixed source for two coarse profiles of possibly different length

Equal Schur functions force equal length, so `mixed_wave_field_current_clip` applies.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix SkewGluing Endpoints

section Wave

variable {F : Type*} [Field F] [CharZero F] [Algebra ℚ F] {k' : ℕ}

theorem mixed_wave_field_current_two {n n' nE nU : ℕ} (H G P : (WaveRing F)⟦X⟧) (hP : G * H = P)
    (h0 : coeff 0 H ≠ 0) (ψ : GradedRing →+* F) (V : Profile n) (V' : Profile n') (hs : V.schur = V'.schur)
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
      coeff ((x - y) * r + s) G = -waveC (ψ (coherentLetter ((x : ℤ) - y))))
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (hS : ψ (coherentMatrix V).det ≠ 0)
    {m : Type*} [Fintype m] (jx ky : m → ℕ) (hjx : Function.Injective jx)
    (hky : Function.Injective ky) (hjxV : ∀ i, ∃ j, jx j = xN i)
    (hkyV : ∀ l, ∃ k, ky k = yN l) (hjxV' : ∀ i, ∃ j, jx j = xN' i)
    (hkyV' : ∀ l, ∃ k, ky k = yN' l) :
    ∑ j, ∑ k, waveC (ψ (absAdj V (jx j) (ky k) - absAdj V' (jx j) (ky k))) *
      mixedActualCompress H M r v t B₀ C₀ σ jx ky Q j k = 0 := by
  obtain rfl := rows_eq_of_schur_eq hs
  exact mixed_wave_field_current_clip H G P hP h0 ψ V V' hs PE PU Q hT hsEU M r v s t B₀ C₀ σ hσ hst xN yN xN' yN' hxN hyN hxN' hyN' hxM hxM' e he eR eC hER hEC e' he' eR' eC' hER' hEC' hinj hinj' hcoarse hcoarse' R hR hY hY' hfix hfix' hlet hD hS jx ky hjx hky hjxV hkyV hjxV' hkyV'

end Wave

end SkewRibbonRecognition.Comparison
