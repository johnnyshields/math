-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingWaveCurrent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingWaveCurrent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingWaveCurrent.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.KeyedChart
import SkewRibbonRecognition.Comparison.LandingBaselineEval

/-!
# The keyed effective current at a point with formal waves

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`:
"Differentiation of the full baseline" at a genuine high wave.

`keyed_field_current` is the full no-wave comparison `∑_{j,k} ψ(ΔA)(j, k) (W K_Q U)_{j,k} = 0` at a
point `H = P / G` of a field.  `wave_field_current` is the same identity at a point of the wave
ring `(L⟦T₀, T₁⟧)⟦X⟧` (`WaveRing`), `H = P / G` with `P`, `G` series over the wave ring and the
keyed array a constant `ψ(ΔA)` of the base field `L`: it is read through the fraction field of
the wave ring, which is a field of characteristic zero because `L` is.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix SkewGluing PowerSeries Endpoints

section Wave

variable {F : Type*} [Field F] [CharZero F] [Algebra ℚ F] {k' : ℕ}

/-- **The full no-wave comparison at a point with formal waves.**  `keyed_field_current` over the
wave ring: the keyed array is the constant `ψ(ΔA)` and the point is a series over the wave ring.
Every hypothesis is that of `keyed_field_current` read in the wave ring. -/
theorem wave_field_current {n n' nE nU : ℕ} (H G P : (WaveRing F)⟦X⟧) (hP : G * H = P)
    (h0 : coeff 0 H ≠ 0) (ψ : GradedRing →+* F) (V : Profile n) (V' : Profile n') (hs : V.schur = V'.schur)
    (PE : Profile nE) (PU : Profile nU) (Q : ℕ) (hT : raisedTrace PE Q = raisedTrace PU Q)
    (hsEU : PE.schur = PU.schur) (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hst : s < r)
    (xN yN : Fin (n + 1) → ℕ) (xN' yN' : Fin (n' + 1) → ℕ) (hxN : ∀ i, (xN i : ℤ) = V.xi i)
    (hyN : ∀ l, (yN l : ℤ) = V.zeta l) (hxN' : ∀ i, (xN' i : ℤ) = V'.xi i)
    (hyN' : ∀ l, (yN' l : ℤ) = V'.zeta l) (hxM : ∀ i, xN i ≤ M) (hxM' : ∀ i, xN' i ≤ M)
    (eR eC : Fin (nE + 1) ≃ Fin (n + 1) ⊕ FixIdx M v B₀)
    (hER : ∀ i, ((Sum.elim (fun i => xN i * r + s) (fun p : FixIdx M v B₀ =>
      p.1.1.val * r + B₀ p.1.2) (eR i) : ℕ) : ℤ) = PE.xi i)
    (hEC : ∀ j, ((Sum.elim (fun l => yN l * r + t) (fun q : FixIdx M v B₀ =>
      q.1.1.val * r + C₀ q.1.2) (eC j) : ℕ) : ℤ) = PE.zeta j)
    (eR' eC' : Fin (nU + 1) ≃ Fin (n' + 1) ⊕ FixIdx M v B₀)
    (hER' : ∀ i, ((Sum.elim (fun i => xN' i * r + s) (fun p : FixIdx M v B₀ =>
      p.1.1.val * r + B₀ p.1.2) (eR' i) : ℕ) : ℤ) = PU.xi i)
    (hEC' : ∀ j, ((Sum.elim (fun l => yN' l * r + t) (fun q : FixIdx M v B₀ =>
      q.1.1.val * r + C₀ q.1.2) (eC' j) : ℕ) : ℤ) = PU.zeta j)
    (hinj : Function.Injective (colVal (fun l => yN l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hinj' : Function.Injective (colVal (fun l => yN' l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse : ∀ k₀ k, shiftCoeff G (yN k₀ * r) (yN k * r + t) = if k = k₀ then 1 else 0)
    (hcoarse' : ∀ k₀ k, shiftCoeff G (yN' k₀ * r) (yN' k * r + t) = if k = k₀ then 1 else 0)
    (hY : ∀ k₀ m', coeff m' G ≠ 0 → ∃ z, colVal (fun l => yN l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = yN k₀ * r + m')
    (hY' : ∀ k₀ m', coeff m' G ≠ 0 → ∃ z, colVal (fun l => yN' l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = yN' k₀ * r + m')
    (hfix : ∀ k₀ (p : FixIdx M v B₀), yN k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - yN k₀ * r) P = 0)
    (hfix' : ∀ k₀ (p : FixIdx M v B₀), yN' k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - yN' k₀ * r) P = 0)
    (hlet : ∀ x y : ℕ, y ≤ x → x ≤ M →
      coeff ((x - y) * r + s) P = waveC (ψ (coherentLetter ((x : ℤ) - y))))
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (hS : ψ (coherentMatrix V).det ≠ 0)
    {m : Type*} [Fintype m] [DecidableEq m] (jx ky : m → ℕ) (hjx : Function.Injective jx)
    (hky : Function.Injective ky) (hjxV : ∀ i, ∃ j, jx j = xN i)
    (hkyV : ∀ l, ∃ k, ky k = yN l) (hjxV' : ∀ i, ∃ j, jx j = xN' i)
    (hkyV' : ∀ l, ∃ k, ky k = yN' l) :
    ∑ j, ∑ k, waveC (ψ (absAdj V (jx j) (ky k) - absAdj V' (jx j) (ky k))) *
      actualCompress H M r v s t B₀ C₀ jx ky Q j k = 0 := by
  obtain rfl := rows_eq_of_schur_eq hs
  haveI : IsDomain (WaveRing F) := NoZeroDivisors.to_isDomain _
  set ι := algebraMap (WaveRing F) (FractionRing (WaveRing F))
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  haveI : CharZero (FractionRing (WaveRing F)) :=
    charZero_of_injective_ringHom (f := ι.comp waveC) (RingHom.injective _)
  have hDK : IsUnit (actualFixed (PowerSeries.map ι H) M r v B₀ C₀).det := by
    rw [actualFixed_map, show ((actualFixed H M r v B₀ C₀).map ι).det =
      ι (actualFixed H M r v B₀ C₀).det from (RingHom.map_det ι _).symm]; exact hD.map ι
  have hψ : Function.Injective (ι.comp waveC) := hι.comp waveC_injective
  have hK := keyed_field_current (PowerSeries.map ι H) (PowerSeries.map ι G)
    (PowerSeries.map ι P) (by rw [← map_mul, hP])
    (by rw [coeff_map]; exact (map_ne_zero_iff ι hι).mpr h0) ((ι.comp waveC).comp ψ) V V' hs PE PU
    Q hT hsEU M r v s t
    B₀ C₀ hst xN yN xN' yN' hxN hyN hxN' hyN' hxM hxM' eR eC hER hEC eR' eC' hER' hEC' hinj hinj'
    (fun k₀ k => by rw [shiftCoeff_map, hcoarse]; split_ifs <;> simp)
    (fun k₀ k => by rw [shiftCoeff_map, hcoarse']; split_ifs <;> simp)
    (fun k₀ m' h => hY k₀ m' fun h' => h (by rw [coeff_map, h', map_zero]))
    (fun k₀ m' h => hY' k₀ m' fun h' => h (by rw [coeff_map, h', map_zero]))
    (fun k₀ p hp => by rw [coeff_map, hfix k₀ p hp, map_zero])
    (fun k₀ p hp => by rw [coeff_map, hfix' k₀ p hp, map_zero])
    (fun x y hxy hxM => by rw [coeff_map, hlet x y hxy hxM]; rfl) hDK
    (by
      intro h
      apply hS
      exact hψ (by rw [map_zero]; exact h))
    jx ky hjx hky hjxV hkyV hjxV' hkyV'
  simp only [actualCompress_map ι H M r v s t B₀ C₀ jx ky Q hD, RingHom.comp_apply, ← map_mul,
    ← map_sum] at hK
  exact (map_eq_zero_iff ι hι).mp hK

end Wave

end SkewRibbonRecognition.Comparison
