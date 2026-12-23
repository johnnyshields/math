-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/BaseWaves.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/BaseWaves.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/BaseWaves.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Inverse
import SkewRibbonRecognition.Comparison.KeyedWaves
import SkewRibbonRecognition.Comparison.ResponseMap

/-!
# The keyed wave currents read in the fine field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, proof of `ph:finite-block`): "On the simultaneous high-wave
chart, a numerator pulse of cutoff `a` meets row `(k - a) r + i - δ` ... Taking one or two actual
waves ... gives `ph:one` and `ph:two`."

A base chart `(P₀, G₀)` over the fine field `L` carries two high waves as the formal variables
`T₀`, `T₁` of the wave ring `W = L⟦T₀, T₁⟧`: the wave chart is
`P = P₀ + T₀ z^e + T₁ z^{e'}`, `G = G₀` (`waveP`, `waveLift`).  The base point is the constant
coefficient `ev : W → L`, the wave derivations are `∂/∂T₀`, `∂/∂T₁`, and a fine derivation of `L`
acts on `W` coefficientwise (`mvSerDer`).  A determinant over `W` is a unit as soon as its base
value is (`isUnit_of_isUnit_ev`), so the unit hypotheses of the crossing come from the base chart.

* `base_keyed_one_wave`, `base_keyed_two_wave`: `actual_keyed_one_wave`,
  `actual_keyed_two_wave` on the wave chart, with every premise read off the base chart, and the
  conclusion the keyed one- and two-wave currents of the base responses
  `F_{n,i} = [u^n] Λ_{i - δ}` in `L`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

/-! ### Coefficientwise derivations of a multivariate power series ring -/

section CoeffDer

variable {L : Type*} [CommRing L] [Algebra ℚ L] {σ : Type*}

/-- The coefficientwise image of a multivariate power series under a map of the coefficients. -/
def coeffwise (D : L → L) (f : MvPowerSeries σ L) : MvPowerSeries σ L :=
  fun n => D (MvPowerSeries.coeff n f)

theorem coeff_coeffwise (D : L → L) (f : MvPowerSeries σ L) (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n (coeffwise D f) = D (MvPowerSeries.coeff n f) := rfl

/-- A derivation of the coefficients, acting coefficientwise on multivariate power series. -/
noncomputable def mvSerDer (D : Derivation ℚ L L) :
    Derivation ℚ (MvPowerSeries σ L) (MvPowerSeries σ L) :=
  Derivation.mk'
    { toFun := coeffwise D
      map_add' := fun f g => by
        ext n
        simp only [coeff_coeffwise, map_add]
      map_smul' := fun q f => by
        ext n
        simp only [coeff_coeffwise, RingHom.id_apply]
        exact D.map_smul_of_tower q _ }
    fun f g => by
      classical
      change coeffwise D (f * g) = f * coeffwise D g + g * coeffwise D f
      rw [mul_comm g]
      ext n
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, map_add, coeff_coeffwise,
        MvPowerSeries.coeff_mul, map_sum, Derivation.leibniz, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring

@[simp]
theorem coeff_mvSerDer (D : Derivation ℚ L L) (f : MvPowerSeries σ L) (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n (mvSerDer D f) = D (MvPowerSeries.coeff n f) := rfl

theorem mvSerDer_C (D : Derivation ℚ L L) (c : L) :
    mvSerDer (σ := σ) D (MvPowerSeries.C c) = MvPowerSeries.C (D c) := by
  classical
  ext n
  rw [coeff_mvSerDer, MvPowerSeries.coeff_C, MvPowerSeries.coeff_C]
  split_ifs <;> simp

theorem mvSerDer_X (D : Derivation ℚ L L) (i : σ) : mvSerDer D (MvPowerSeries.X i) = 0 := by
  classical
  ext n
  rw [coeff_mvSerDer, MvPowerSeries.coeff_X, map_zero]
  split_ifs
  · exact D.map_one_eq_zero
  · exact map_zero D

theorem constantCoeff_mvSerDer (D : Derivation ℚ L L) (f : MvPowerSeries σ L) :
    MvPowerSeries.constantCoeff (mvSerDer D f) = D (MvPowerSeries.constantCoeff f) := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mvSerDer]

end CoeffDer

/-! ### The wave ring -/

section Waves

variable {L : Type*} [CommRing L] [Algebra ℚ L]

/-- The wave ring `L⟦T₀, T₁⟧`: the two high waves are its formal variables. -/
abbrev WaveRing (L : Type*) [CommRing L] : Type _ := MvPowerSeries (Fin 2) L

/-- The base point: every wave set to zero. -/
noncomputable def waveEv : WaveRing L →+* L := MvPowerSeries.constantCoeff

/-- The constant embedding of the fine field into the wave ring. -/
noncomputable def waveC : L →+* WaveRing L := MvPowerSeries.C

/-- A series over the fine field, lifted to the wave ring. -/
noncomputable def waveLift (f : L⟦X⟧) : (WaveRing L)⟦X⟧ := PowerSeries.map waveC f

/-- The wave chart numerator `P₀ + T₀ z^e + T₁ z^{e'}`. -/
noncomputable def waveP (P₀ : L⟦X⟧) (e e' : ℕ) : (WaveRing L)⟦X⟧ :=
  waveLift P₀ + PowerSeries.monomial e (MvPowerSeries.X 0) +
    PowerSeries.monomial e' (MvPowerSeries.X 1)

/-- The wave derivation `∂/∂T_j`. -/
noncomputable def waveDer (j : Fin 2) : Derivation ℚ (WaveRing L) (WaveRing L) :=
  (MvPowerSeries.pderiv j).restrictScalars ℚ

theorem waveEv_C (c : L) : waveEv (waveC c) = c := MvPowerSeries.constantCoeff_C _

theorem waveEv_X (j : Fin 2) : waveEv (MvPowerSeries.X j : WaveRing L) = 0 :=
  MvPowerSeries.constantCoeff_X _

theorem waveDer_C (j : Fin 2) (c : L) : waveDer j (waveC c) = 0 :=
  MvPowerSeries.pderiv_C

theorem waveDer_X (j j' : Fin 2) :
    waveDer j (MvPowerSeries.X j' : WaveRing L) = if j' = j then 1 else 0 := by
  unfold waveDer
  rw [Derivation.restrictScalars_apply]
  split_ifs with h
  · subst h; exact MvPowerSeries.pderiv_X_self
  · exact MvPowerSeries.pderiv_X_of_ne h

theorem coeff_waveLift (f : L⟦X⟧) (n : ℕ) : coeff n (waveLift f) = waveC (coeff n f) :=
  PowerSeries.coeff_map _ _ _

theorem coeff_waveP (P₀ : L⟦X⟧) (e e' n : ℕ) :
    coeff n (waveP P₀ e e') = waveC (coeff n P₀) + (if n = e then MvPowerSeries.X 0 else 0)
      + (if n = e' then MvPowerSeries.X 1 else 0) := by
  unfold waveP
  rw [map_add, map_add, coeff_waveLift, PowerSeries.coeff_monomial, PowerSeries.coeff_monomial]

theorem map_waveEv_waveLift (f : L⟦X⟧) : PowerSeries.map waveEv (waveLift f) = f := by
  ext n; rw [PowerSeries.coeff_map, coeff_waveLift, waveEv_C]

theorem map_waveEv_waveP (P₀ : L⟦X⟧) (e e' : ℕ) : PowerSeries.map waveEv (waveP P₀ e e') = P₀ := by
  ext n
  rw [PowerSeries.coeff_map, coeff_waveP, map_add, map_add, waveEv_C]
  split_ifs <;> simp [waveEv_X]

/-- **A series over the wave ring is a unit when its base value is.** -/
theorem isUnit_of_isUnit_waveEv {f : WaveRing L} (h : IsUnit (waveEv f)) : IsUnit f :=
  MvPowerSeries.isUnit_iff_constantCoeff.mpr h

theorem isUnit_of_isUnit_map_waveEv {f : (WaveRing L)⟦X⟧}
    (h : IsUnit (PowerSeries.map waveEv f)) : IsUnit f := by
  rw [PowerSeries.isUnit_iff_constantCoeff] at h ⊢
  refine isUnit_of_isUnit_waveEv ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at h ⊢
  rwa [PowerSeries.coeff_map] at h

theorem waveDer_coeff_waveLift (j : Fin 2) (f : L⟦X⟧) (n : ℕ) :
    waveDer j (coeff n (waveLift f)) = 0 := by
  rw [coeff_waveLift, waveDer_C]

theorem waveDer_coeff_waveP (P₀ : L⟦X⟧) (e e' n : ℕ) :
    waveDer 0 (coeff n (waveP P₀ e e')) = (if n = e then 1 else 0) ∧
      waveDer 1 (coeff n (waveP P₀ e e')) = (if n = e' then 1 else 0) := by
  rw [coeff_waveP]
  constructor <;> split_ifs <;> simp [waveDer_C, waveDer_X]

theorem mvSerDer_coeff_waveLift (D : Derivation ℚ L L) (f : L⟦X⟧) (n : ℕ) :
    mvSerDer D (coeff n (waveLift f)) = waveC (D (coeff n f)) := by
  rw [coeff_waveLift]; exact mvSerDer_C (σ := Fin 2) D _

theorem mvSerDer_coeff_waveP (D : Derivation ℚ L L) (P₀ : L⟦X⟧) (e e' n : ℕ) :
    mvSerDer D (coeff n (waveP P₀ e e')) = waveC (D (coeff n P₀)) := by
  rw [coeff_waveP, map_add, map_add]
  have h := mvSerDer_C (σ := Fin 2) D (coeff n P₀)
  change mvSerDer D (MvPowerSeries.C (coeff n P₀)) + _ + _ = _
  rw [h]
  split_ifs <;> simp [mvSerDer_X, waveC]

theorem waveEv_mvSerDer (D : Derivation ℚ L L) (x : WaveRing L) :
    waveEv (mvSerDer D x) = D (waveEv x) := constantCoeff_mvSerDer D x

variable {k' : ℕ}

theorem hEntry_map {K K' : Type*} [CommRing K] [CommRing K'] (φ : K →+* K') (H : K⟦X⟧)
    (x y : ℕ) : hEntry (PowerSeries.map φ H) x y = φ (hEntry H x y) := by
  unfold hEntry; split_ifs <;> simp

theorem actualFixed_map {K K' : Type*} [CommRing K] [CommRing K'] (φ : K →+* K') (H : K⟦X⟧)
    (M r v : ℕ) (B₀ C₀ : Fin k' → ℕ) :
    actualFixed (PowerSeries.map φ H) M r v B₀ C₀ = (actualFixed H M r v B₀ C₀).map φ := by
  ext p q; simp [actualFixed, hEntry_map]

theorem isUnit_actualFixed_wave (H : (WaveRing L)⟦X⟧) (M r v : ℕ) (B₀ C₀ : Fin k' → ℕ)
    (h : IsUnit (actualFixed (PowerSeries.map waveEv H) M r v B₀ C₀).det) :
    IsUnit (actualFixed H M r v B₀ C₀).det := by
  refine isUnit_of_isUnit_waveEv ?_
  rwa [RingHom.map_det, RingHom.mapMatrix_apply, ← actualFixed_map]

theorem isUnit_fixedBlock_wave (H : (WaveRing L)⟦X⟧) (r : ℕ) (B₀ C₀ : Fin k' → ℤ)
    (h : IsUnit (fixedBlock (alphabet (PowerSeries.map waveEv H)) r B₀ C₀).det) :
    IsUnit (fixedBlock (alphabet H) r B₀ C₀).det := by
  refine isUnit_of_isUnit_map_waveEv ?_
  have e : alphabet (PowerSeries.map waveEv H) = fun m => waveEv (alphabet H m) :=
    funext (alphabet_map waveEv H)
  rwa [RingHom.map_det, RingHom.mapMatrix_apply, ← fixedBlock_map, ← e]

theorem shiftCoeff_waveLift (G₀ : L⟦X⟧) (c y : ℕ) :
    shiftCoeff (waveLift G₀) c y = waveC (shiftCoeff G₀ c y) := by
  unfold shiftCoeff; split_ifs <;> simp [coeff_waveLift]

end Waves

/-! ### The keyed wave currents in the fine field -/

section Base

variable {L : Type*} [CommRing L] [Algebra ℚ L] {k' : ℕ} {m : Type*} [Fintype m]
  [DecidableEq m]

/-- The shared premises of the base chart, transported to the wave chart. -/
theorem wave_premises (P₀ G₀ Ginv₀ : L⟦X⟧) (hGinv₀ : Ginv₀ * G₀ = 1) (e e' : ℕ)
    (M r v : ℕ) (B₀ C₀ : Fin k' → ℕ) (ky : m → ℕ) (t Q : ℕ)
    (hcoarse₀ : ∀ k₀ k, shiftCoeff G₀ (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hY₀ : ∀ k₀ n', coeff n' G₀ ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hnull₀ : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r) P₀ = 0)
    (hoff : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      p.1.1.val * r + B₀ p.1.2 - ky k₀ * r ≠ e ∧ p.1.1.val * r + B₀ p.1.2 - ky k₀ * r ≠ e')
    (hneutral₀ : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P₀ = 0) :
    (waveLift Ginv₀ * waveLift G₀ = 1) ∧
    (∀ k₀ k, shiftCoeff (waveLift G₀) (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0) ∧
    (∀ k₀ (p : FixIdx M v B₀) n', ky k₀ * r + n' ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff n' (waveLift G₀) ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n') ∧
    (∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r)
        (waveLift G₀ * (waveP P₀ e e' * waveLift Ginv₀)) = 0) ∧
    (∀ k₀ n', coeff n' (PowerSeries.map waveEv (waveLift G₀)) ≠ 0 →
      ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n') ∧
    (∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      waveEv (coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) (waveP P₀ e e')) = 0) := by
  have hinv : waveLift Ginv₀ * waveLift G₀ = 1 := by
    unfold waveLift; rw [← map_mul, hGinv₀, map_one]
  refine ⟨hinv, fun k₀ k => ?_, fun k₀ p n' _ hn => hY₀ k₀ n' fun h0 => hn ?_,
    fun k₀ p hp => ?_, fun k₀ n' hn => hY₀ k₀ n' (by rwa [map_waveEv_waveLift] at hn),
    fun k₀ p hp => ?_⟩
  · rw [shiftCoeff_waveLift, hcoarse₀]; split_ifs <;> simp
  · rw [coeff_waveLift, h0, map_zero]
  · rw [show waveLift G₀ * (waveP P₀ e e' * waveLift Ginv₀) = waveP P₀ e e' by
      rw [mul_comm, mul_assoc, hinv, mul_one], coeff_waveP, hnull₀ k₀ p hp,
      if_neg (hoff k₀ p hp).1, if_neg (hoff k₀ p hp).2, map_zero]
    simp
  · rw [← PowerSeries.coeff_map, map_waveEv_waveP, hneutral₀ k₀ p hp]

/-- **The keyed one-wave current of the base responses.**  `actual_keyed_one_wave` on the wave
chart `P₀ + T₀ z^e`, `e = (M - a) r + i`, over `L⟦T₀, T₁⟧`, with every premise read off the base
chart `(P₀, G₀)` over `L`: the keyed array `A` in `L` against the base responses
`F_{n, i} = [u^n] Λ_{i - δ}` of `P₀ G₀⁻¹`.  The current `hcur` is the effective current
identically in the wave. -/
theorem base_keyed_one_wave (P₀ G₀ Ginv₀ : L⟦X⟧) (hGinv₀ : Ginv₀ * G₀ = 1)
    (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hs : s ≤ v)
    (hvr : v < r) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hBinj : Function.Injective B₀)
    (hsB : ∀ b, B₀ b ≠ s) (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M) (hjx1 : ∀ j, 1 ≤ jx j)
    (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ) (hQ : (Q : ℤ) = M * r + δ) (a i : ℕ) (ha : 1 ≤ a)
    (haM : a ≤ M) (hi0 : 0 ≤ (i : ℤ) - δ) (hi2 : (i : ℤ) - δ < 2 * r)
    (hwrap : ∀ b, (i : ℤ) - δ ≠ r + B₀ b)
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse₀ : ∀ k₀ k, shiftCoeff G₀ (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hY₀ : ∀ k₀ n', coeff n' G₀ ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hnull₀ : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r) P₀ = 0)
    (hoff : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      p.1.1.val * r + B₀ p.1.2 - ky k₀ * r ≠ (M - a) * r + i)
    (hneutral₀ : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P₀ = 0)
    (hDu₀ : IsUnit (fixedBlock (alphabet (P₀ * Ginv₀)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hD₀ : IsUnit (actualFixed (P₀ * Ginv₀) M r v B₀ C₀).det) (A : m → m → L)
    (hcur : ∑ j, ∑ k, waveC (A j k) * actualCompress
      (waveP P₀ ((M - a) * r + i) ((M - a) * r + i) * waveLift Ginv₀) M r v s t B₀ C₀ jx ky Q j k
        = 0) :
    ∑ j, ∑ k, A j k * (if a ≤ ky k then
        coeffZ ((jx j : ℤ) + a - ky k) (ordinaryFP (alphabet (P₀ * Ginv₀)) r s δ
          (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i) else 0) = 0 := by
  set e := (M - a) * r + i
  set P := waveP P₀ e e
  obtain ⟨hinv, hcoarse, hYsrc, hnull, hY, hneutral⟩ := wave_premises P₀ G₀ Ginv₀ hGinv₀ e e M r v
    B₀ C₀ ky t Q hcoarse₀ hY₀ hnull₀ (fun k₀ p hp => ⟨hoff k₀ p hp, hoff k₀ p hp⟩) hneutral₀
  have hmap : PowerSeries.map waveEv (P * waveLift Ginv₀) = P₀ * Ginv₀ := by
    rw [map_mul, map_waveEv_waveP, map_waveEv_waveLift]
  have hDu : IsUnit (fixedBlock (alphabet (P * waveLift Ginv₀)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det := isUnit_fixedBlock_wave _ r _ _ (by rwa [hmap])
  have hD : IsUnit (actualFixed (P * waveLift Ginv₀) M r v B₀ C₀).det :=
    isUnit_actualFixed_wave _ M r v B₀ C₀ (by rwa [hmap])
  have h := actual_keyed_one_wave waveEv (waveDer 0) P (waveLift G₀) (waveLift Ginv₀) M r v s t
    B₀ C₀ hB hC hs hvr hlo hBinj hsB jx ky hjx hjx1 hky Q δ hQ a i ha haM hi0 hi2 hwrap
    (fun n => (waveDer_coeff_waveP P₀ e e n).1) (fun n => waveDer_coeff_waveLift 0 G₀ n) hinv hinj
    hcoarse hYsrc hnull hY hneutral hDu hD (fun j k => waveC (A j k)) hcur
    (fun j k => waveDer_C 0 _)
  simp only [waveEv_C] at h
  convert h using 4 with j _ k _
  split_ifs
  · rw [map_coeffZ_ordinaryFP waveEv _ r s δ _ _ hDu, hmap]
  · rfl

/-- **The keyed two-wave current of the base responses.**  `actual_keyed_two_wave` on the wave
chart `P₀ + T₀ z^e + T₁ z^{e'}`, `e = (M - a) r + i`, `e' = (M - a') r + i'`, with the fine
derivations `D₀`, `D₀'` of `L` acting coefficientwise: they move the base numerator at `i`, `i'`
and fix the base denominator. -/
theorem base_keyed_two_wave [Finite m] (D₀ D₀' : Derivation ℚ L L) (P₀ G₀ Ginv₀ : L⟦X⟧)
    (hGinv₀ : Ginv₀ * G₀ = 1)
    (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hs : s ≤ v)
    (hvr : v < r) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hBinj : Function.Injective B₀)
    (hsB : ∀ b, B₀ b ≠ s) (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M) (hky : ∀ k, ky k + 1 ≤ M)
    (Q : ℕ) (δ : ℤ) (hQ : (Q : ℤ) = M * r + δ) (a i a' i' : ℕ) (ha : 1 ≤ a) (haM : a ≤ M)
    (ha' : 1 ≤ a') (haM' : a' ≤ M) (hi0 : 0 ≤ (i : ℤ) - δ) (hi2 : (i : ℤ) - δ < 2 * r)
    (hi0' : 0 ≤ (i' : ℤ) - δ) (hi2' : (i' : ℤ) - δ < 2 * r)
    (hwrap : ∀ b, (i : ℤ) - δ ≠ r + B₀ b) (hwrap' : ∀ b, (i' : ℤ) - δ ≠ r + B₀ b)
    (hP₀ : ∀ n, D₀ (coeff n P₀) = if n = i then 1 else 0)
    (hP₀' : ∀ n, D₀' (coeff n P₀) = if n = i' then 1 else 0)
    (hG₀ : ∀ n, D₀ (coeff n G₀) = 0) (hG₀' : ∀ n, D₀' (coeff n G₀) = 0)
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse₀ : ∀ k₀ k, shiftCoeff G₀ (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hY₀ : ∀ k₀ n', coeff n' G₀ ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hnull₀ : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r) P₀ = 0)
    (hoff : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      p.1.1.val * r + B₀ p.1.2 - ky k₀ * r ≠ (M - a) * r + i ∧
        p.1.1.val * r + B₀ p.1.2 - ky k₀ * r ≠ (M - a') * r + i')
    (hneutral₀ : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P₀ = 0)
    (hDu₀ : IsUnit (fixedBlock (alphabet (P₀ * Ginv₀)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hD₀ : IsUnit (actualFixed (P₀ * Ginv₀) M r v B₀ C₀).det) (A : m → m → L)
    (hcur : ∑ j, ∑ k, waveC (A j k) * actualCompress
      (waveP P₀ ((M - a) * r + i) ((M - a') * r + i') * waveLift Ginv₀) M r v s t B₀ C₀ jx ky Q
        j k = 0) :
    ∑ j, ∑ k, A j k *
      ((if a ≤ ky k then
          D₀' (coeffZ ((jx j : ℤ) + a + a' - M - ky k) (ordinaryFP
            (alphabet (P₀ * Ginv₀)) r s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i))
        else 0)
      + (if a' ≤ ky k then
          D₀ (coeffZ ((jx j : ℤ) + a + a' - M - ky k) (ordinaryFP
            (alphabet (P₀ * Ginv₀)) r s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i'))
        else 0)) = 0 := by
  set e := (M - a) * r + i
  set e' := (M - a') * r + i'
  set P := waveP P₀ e e'
  obtain ⟨hinv, hcoarse, hYsrc, hnull, hY, hneutral⟩ := wave_premises P₀ G₀ Ginv₀ hGinv₀ e e' M r
    v B₀ C₀ ky t Q hcoarse₀ hY₀ hnull₀ hoff hneutral₀
  have hmap : PowerSeries.map waveEv (P * waveLift Ginv₀) = P₀ * Ginv₀ := by
    rw [map_mul, map_waveEv_waveP, map_waveEv_waveLift]
  have hDu : IsUnit (fixedBlock (alphabet (P * waveLift Ginv₀)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det := isUnit_fixedBlock_wave _ r _ _ (by rwa [hmap])
  have hD : IsUnit (actualFixed (P * waveLift Ginv₀) M r v B₀ C₀).det :=
    isUnit_actualFixed_wave _ M r v B₀ C₀ (by rwa [hmap])
  have hPd : ∀ (D : Derivation ℚ L L) (c : ℕ), (∀ n, D (coeff n P₀) = if n = c then 1 else 0) →
      ∀ n, mvSerDer D (coeff n P) = if n = c then 1 else 0 := by
    intro D c hD n
    rw [mvSerDer_coeff_waveP, hD]
    split_ifs <;> simp
  have hGd : ∀ (D : Derivation ℚ L L), (∀ n, D (coeff n G₀) = 0) →
      ∀ n, mvSerDer D (coeff n (waveLift G₀)) = 0 := by
    intro D hD n
    rw [mvSerDer_coeff_waveLift, hD, map_zero]
  have h := actual_keyed_two_wave waveEv (waveDer 0) (waveDer 1) (mvSerDer D₀) (mvSerDer D₀') P
    (waveLift G₀) (waveLift Ginv₀) M r v s t B₀ C₀ hB hC hs hvr hlo hBinj hsB jx ky hjx hky Q δ hQ
    a i a' i' ha haM ha' haM' hi0 hi2 hi0' hi2' hwrap hwrap'
    (fun n => (waveDer_coeff_waveP P₀ e e' n).1) (fun n => (waveDer_coeff_waveP P₀ e e' n).2)
    (hPd D₀ i hP₀) (hPd D₀' i' hP₀')
    (fun n => waveDer_coeff_waveLift 0 G₀ n) (fun n => waveDer_coeff_waveLift 1 G₀ n)
    (hGd D₀ hG₀) (hGd D₀' hG₀') hinv hinj hcoarse hYsrc hnull hY hneutral hDu hD
    (fun j k => waveC (A j k)) hcur (fun j k => waveDer_C 0 _) (fun j k => waveDer_C 1 _)
  simp only [waveEv_C] at h
  convert h using 4 with j _ k _
  have hφ : ∀ D : Derivation ℚ L L, ∀ x, waveEv (mvSerDer D x) = D (waveEv x) :=
    fun D x => waveEv_mvSerDer D x
  congr 1
  · split_ifs
    · rw [map_coeffZ_serDer_ordinaryFP waveEv (mvSerDer D₀') D₀' (hφ D₀') _ r s δ _ _ hDu, hmap]
    · rfl
  · split_ifs
    · rw [map_coeffZ_serDer_ordinaryFP waveEv (mvSerDer D₀) D₀ (hφ D₀) _ r s δ _ _ hDu, hmap]
    · rfl

end Base

end SkewRibbonRecognition.Comparison
