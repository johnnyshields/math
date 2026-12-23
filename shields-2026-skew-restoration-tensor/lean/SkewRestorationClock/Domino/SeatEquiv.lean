/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SeatEquiv.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.SignalSeats

/-!
# `SignalInversion` is equivalent to `SeatMatch`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "`ũ(𝓗) = v(𝓗⁻¹)` through degree `p - 1`".

For a `MixedContrast` the signal inversion forces the restored seats of the two strips to
coincide (`seatMatch_of_signalInversion`): the output-seat signal `L̃ e_r` is a multiple of
`ι(𝓗 û) = L̃ e_s` only for `r = s`, and dually for the other seat kinds.  With
`signalInversion_of_seatMatch` this makes `SeatMatch` exactly the content of `SignalInversion`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Matrix

variable {p : ℕ}

theorem outSeat_mem {C I : Finset (Fin p)} (hp : 0 < p) (S : DominoStripOut LambdaField p jtSeries)
    (hSc : IsPaddedInverse (constM (phaseMat p jtSeries)) (constM S.L) C I) : S.r ∈ I := by
  by_contra hr
  have h0 : vecOf p S.û = 0 := by
    rw [show S.û = cycSigOut S.L S.r from rfl, vecOf_cycSigOut]
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    exact Finset.sum_eq_zero fun j _ => by
      by_cases hj : j = S.r
      · subst hj
        rw [Pi.single_eq_same, mul_one]
        exact hSc.col_eq_zero i _ hr
      · rw [Pi.single_eq_of_ne hj, mul_zero]
  apply S.û_const_ne hp
  have := congrFun h0 ⟨0, hp⟩
  simpa [vecOf, coeff_zero_eq_constantCoeff_apply] using this

theorem vecOf_signalInversion (hp : 0 < p) {S T : AnyStrip LambdaField p jtSeries}
    {c : LambdaField}
    (hcoef : ∀ n, n < p → coeff n T.û = c * invertHeatField (coeff n (jtSeries * S.û))) :
    vecOf p T.û = c • fun i => invertHeatField ((toep p jtSeries *ᵥ vecOf p S.û) i) := by
  funext n
  have := hcoef n.1 n.2
  show coeff (n : ℕ) T.û = c * invertHeatField ((toep p jtSeries *ᵥ vecOf p S.û) n)
  rw [← congrFun (vecOf_jt_mul hp S.û) n]
  exact this

/-- **`SignalInversion` gives `SeatMatch`.** -/
theorem seatMatch_of_signalInversion (h : SignalInversion) : SeatMatch := by
  intro p r PF PG χ χ' S T hC
  have hp : 0 < p := by have := hC.p_gt; omega
  obtain ⟨hCm, hIm⟩ := mixed_complement hC
  obtain ⟨c, hc, hcoef⟩ := h p r PF PG χ χ' S T hC
  have hkinds := hC.kinds_ne
  have hSc := SkewRestorationClock.Domino.IsPaddedInverse.constM hC.hS
  have hTc := SkewRestorationClock.Domino.IsPaddedInverse.constM hC.hT
  cases S with
  | inp S =>
    cases T with
    | inp T => exact absurd rfl hkinds
    | out T =>
      show S.s = T.r
      have hvec : vecOf p T.û =
          c • fun i => invertHeatField ((toep p jtSeries *ᵥ vecOf p S.û) i) :=
        vecOf_signalInversion hp hcoef
      have hs : S.s ∉ neutralC (cellProfile χ.parent).2 p := by
        have := IsPaddedInverse.lists_unique S.hL hC.hS
        rw [← this]; exact S.hs
      have hsI : S.s ∈ neutralI (cellProfile χ'.parent).2 p := (hIm _).mpr hs
      have hrI := outSeat_mem hp T hTc
      have key := signal_in_out invertHeatField hSc hTc hCm hIm toep_mul_map_inv hs
      have e1 : vecOf p T.û = constM T.L *ᵥ Pi.single T.r 1 := by
        rw [show T.û = cycSigOut T.L T.r from rfl, vecOf_cycSigOut]
      have e2 : vecOf p S.û =
          Pi.single S.s 1 - constM S.L *ᵥ (toep p jtSeries *ᵥ Pi.single S.s 1) :=
        vecOf_cycSig S.L S.s
      have hv : vecOf p T.û = c • (constM T.L *ᵥ Pi.single S.s 1) := by
        rw [hvec]
        congr 1
        rw [e2]
        exact key
      have hz : constM T.L *ᵥ (Pi.single T.r 1 - c • Pi.single S.s 1) = 0 := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, ← e1, hv, sub_self]
      have hk := ML_kernel hTc hz
      by_contra hne
      have := hk T.r hrI
      simp [Pi.single_eq_of_ne (Ne.symm hne)] at this
  | out S =>
    cases T with
    | out T => exact absurd rfl hkinds
    | inp T =>
      show S.r = T.s
      have hvec : vecOf p T.û =
          c • fun i => invertHeatField ((toep p jtSeries *ᵥ vecOf p S.û) i) :=
        vecOf_signalInversion hp hcoef
      have hTc' : IsPaddedInverse (constM (phaseMat p jtSeries)) (constM T.L)
          (neutralC (cellProfile χ'.parent).2 p) (neutralI (cellProfile χ'.parent).2 p) := hTc
      have hrI := outSeat_mem hp S hSc
      have hs : T.s ∉ neutralC (cellProfile χ'.parent).2 p := by
        have := IsPaddedInverse.lists_unique T.hL hC.hT
        rw [← this]; exact T.hs
      have key := signal_out_in invertHeatField hSc hTc hCm hIm toep_mul_map_inv hrI
      have e1 : vecOf p T.û =
          Pi.single T.s 1 - constM T.L *ᵥ (toep p jtSeries *ᵥ Pi.single T.s 1) :=
        vecOf_cycSig T.L T.s
      have e2 : vecOf p S.û = constM S.L *ᵥ Pi.single S.r 1 := vecOf_cycSigOut S.L S.r
      have hv : vecOf p T.û =
          c • (Pi.single S.r 1 - constM T.L *ᵥ (toep p jtSeries *ᵥ Pi.single S.r 1)) := by
        rw [hvec]
        congr 1
        rw [e2]
        exact key
      have hcoord := congrFun (e1.symm.trans hv) T.s
      rw [Pi.sub_apply, Pi.smul_apply, Pi.sub_apply,
        mulVec_L_apply_of_notMem hTc' _ hs, mulVec_L_apply_of_notMem hTc' _ hs] at hcoord
      by_contra hne
      simp [Pi.single_eq_of_ne (Ne.symm hne)] at hcoord

end SkewRestorationClock.Domino
