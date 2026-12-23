/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SignalSeats.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.SignalReduction

/-!
# The signals of the two strips at `t = 0`, and `SignalInversion` from `SeatMatch`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "`ũ(𝓗) = v(𝓗⁻¹)` through degree `p - 1`".

The first `p` coefficients of the normalized signal of a strip are `e_s - L M e_s` (input seat
`s`) and `L e_r` (output seat `r`) with `L`, `M` the `t = 0` matrices (`vecOf_cycSig`,
`vecOf_cycSigOut`).  With `signal_in_out`, `signal_out_in` and the complementarity of the selected
lists, `SeatMatch` implies `SignalInversion` (`signalInversion_of_seatMatch`, scalar `c = 1`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Matrix

variable {p : ℕ}

theorem constantCoeff_comp_single (s : Fin p) :
    (constantCoeff : PowerSeries LambdaField →+* LambdaField) ∘
      (Pi.single s (1 : PowerSeries LambdaField)) = Pi.single s 1 := by
  funext i
  by_cases h : i = s
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

theorem constantCoeff_comp_phaseVec_X_pow (s : Fin p) :
    (constantCoeff : PowerSeries LambdaField →+* LambdaField) ∘
      (phaseVec p (X ^ (s : ℕ) : PowerSeries LambdaField)) = Pi.single s 1 := by
  funext i
  simp only [Function.comp, phaseVec, phase_X_pow]
  by_cases h : i = s
  · subst h; simp
  · simp [h, Pi.single_eq_of_ne h]

theorem vecOf_cycSig (L : Matrix (Fin p) (Fin p) (PowerSeries LambdaField)) (s : Fin p) :
    vecOf p (cycSig L jtSeries s) =
      Pi.single s 1 - constM L *ᵥ (toep p jtSeries *ᵥ Pi.single s 1) := by
  funext j
  have h := congrArg constantCoeff (congrFun (phaseVec_cycSig L jtSeries s) j)
  have hl : constantCoeff (phaseVec p (cycSig L jtSeries s) j) =
      coeff (j : ℕ) (cycSig L jtSeries s) := by
    rw [← coeff_zero_eq_constantCoeff_apply, phaseVec, coeff_phase]; simp
  rw [hl, Pi.sub_apply, map_sub, RingHom.map_mulVec] at h
  have e2 : (constantCoeff : PowerSeries LambdaField →+* LambdaField) ∘
      (phaseMat p jtSeries *ᵥ phaseVec p (X ^ (s : ℕ) : PowerSeries LambdaField)) =
      toep p jtSeries *ᵥ Pi.single s 1 := by
    funext i
    rw [Function.comp_apply, RingHom.map_mulVec, constantCoeff_comp_phaseVec_X_pow]
    rfl
  have e1 := congrFun (constantCoeff_comp_phaseVec_X_pow (p := p) s) j
  simp only [Function.comp_apply] at e1
  rw [e2] at h
  rw [vecOf, h, e1]
  rfl

theorem vecOf_cycSigOut (L : Matrix (Fin p) (Fin p) (PowerSeries LambdaField)) (r : Fin p) :
    vecOf p (cycSigOut L r) = constM L *ᵥ Pi.single r 1 := by
  funext j
  have h := congrArg constantCoeff (congrFun (phaseVec_cycSigOut L r) j)
  have hl : constantCoeff (phaseVec p (cycSigOut L r) j) = coeff (j : ℕ) (cycSigOut L r) := by
    rw [← coeff_zero_eq_constantCoeff_apply, phaseVec, coeff_phase]; simp
  rw [hl, RingHom.map_mulVec, constantCoeff_comp_single] at h
  exact h

theorem toep_mul_map_inv : toep p jtSeries * (toep p jtSeries).map invertHeatField = 1 := by
  have hH : constantCoeff (jtSeries : PowerSeries LambdaField) ≠ 0 := by
    simp [constantCoeff_jtSeries]
  rw [toep_map, map_jtSeries, ← toep_mul, PowerSeries.mul_inv_cancel _ hH, toep_one]

/-- **`SignalInversion` from `SeatMatch`.** -/
theorem signalInversion_of_seatMatch (h : SeatMatch) : SignalInversion := by
  intro p r PF PG χ χ' S T hC
  have hp : 0 < p := by have := hC.p_gt; omega
  obtain ⟨hCm, hIm⟩ := mixed_complement hC
  have hseat := h p r PF PG χ χ' S T hC
  have hkinds := hC.kinds_ne
  refine ⟨1, one_ne_zero, fun n hn => ?_⟩
  rw [one_mul]
  have hSc := SkewRestorationClock.Domino.IsPaddedInverse.constM hC.hS
  have hTc := SkewRestorationClock.Domino.IsPaddedInverse.constM hC.hT
  cases S with
  | inp S =>
    cases T with
    | inp T => exact absurd rfl hkinds
    | out T =>
      have hs : S.s ∉ neutralC (cellProfile χ.parent).2 p := by
        have := IsPaddedInverse.lists_unique S.hL hC.hS
        rw [← this]; exact S.hs
      have key := signal_in_out invertHeatField hSc hTc hCm hIm toep_mul_map_inv hs
      have h1 : vecOf p T.û = constM T.L *ᵥ Pi.single S.s 1 := by
        rw [show T.û = cycSigOut T.L T.r from rfl, vecOf_cycSigOut]
        have : S.s = T.r := hseat
        rw [this]
      have h2 : vecOf p S.û =
          Pi.single S.s 1 - constM S.L *ᵥ (toep p jtSeries *ᵥ Pi.single S.s 1) :=
        vecOf_cycSig S.L S.s
      have e3 : coeff n (jtSeries * S.û) = (toep p jtSeries *ᵥ
          (Pi.single S.s 1 - constM S.L *ᵥ (toep p jtSeries *ᵥ Pi.single S.s 1))) ⟨n, hn⟩ := by
        have := congrFun (vecOf_jt_mul hp S.û) ⟨n, hn⟩
        rw [h2] at this
        exact this
      change coeff n T.û = invertHeatField (coeff n (jtSeries * S.û))
      calc coeff n T.û = (constM T.L *ᵥ Pi.single S.s 1) ⟨n, hn⟩ := congrFun h1 ⟨n, hn⟩
        _ = invertHeatField ((toep p jtSeries *ᵥ (Pi.single S.s 1 - constM S.L *ᵥ
              (toep p jtSeries *ᵥ Pi.single S.s 1))) ⟨n, hn⟩) := (congrFun key ⟨n, hn⟩).symm
        _ = _ := by rw [e3]
  | out S =>
    cases T with
    | out T => exact absurd rfl hkinds
    | inp T =>
      have hr : S.r ∈ neutralI (cellProfile χ.parent).2 p := by
        by_contra hr
        have h0 : vecOf p S.û = 0 := by
          rw [show S.û = cycSigOut S.L S.r from rfl, vecOf_cycSigOut]
          funext i
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
          exact Finset.sum_eq_zero fun j _ => by
            by_cases hj : j = S.r
            · subst hj
              rw [Pi.single_eq_same, mul_one]
              exact hSc.col_eq_zero i S.r hr
            · rw [Pi.single_eq_of_ne hj, mul_zero]
        have h1 := S.û_const_ne hp
        apply h1
        have := congrFun h0 ⟨0, hp⟩
        simpa [vecOf, coeff_zero_eq_constantCoeff_apply] using this
      have key := signal_out_in invertHeatField hSc hTc hCm hIm toep_mul_map_inv hr
      have h1 : vecOf p T.û =
          Pi.single S.r 1 - constM T.L *ᵥ (toep p jtSeries *ᵥ Pi.single S.r 1) := by
        rw [show T.û = cycSig T.L jtSeries T.s from rfl, vecOf_cycSig]
        have : S.r = T.s := hseat
        rw [this]
      have h2 : vecOf p S.û = constM S.L *ᵥ Pi.single S.r 1 := vecOf_cycSigOut S.L S.r
      have e3 : coeff n (jtSeries * S.û) =
          (toep p jtSeries *ᵥ (constM S.L *ᵥ Pi.single S.r 1)) ⟨n, hn⟩ := by
        have := congrFun (vecOf_jt_mul hp S.û) ⟨n, hn⟩
        rw [h2] at this
        exact this
      change coeff n T.û = invertHeatField (coeff n (jtSeries * S.û))
      calc coeff n T.û = ((Pi.single S.r 1 - constM T.L *ᵥ
              (toep p jtSeries *ᵥ Pi.single S.r 1) : Fin p → LambdaField)) ⟨n, hn⟩ :=
            congrFun h1 ⟨n, hn⟩
        _ = invertHeatField ((toep p jtSeries *ᵥ (constM S.L *ᵥ Pi.single S.r 1)) ⟨n, hn⟩) :=
            (congrFun key ⟨n, hn⟩).symm
        _ = _ := by rw [e3]

end SkewRestorationClock.Domino
