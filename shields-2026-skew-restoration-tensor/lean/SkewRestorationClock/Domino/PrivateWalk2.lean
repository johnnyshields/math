/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateWalk2.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateWalk1
import SkewRestorationClock.Domino.PrivateSlot
import SkewRestorationClock.Domino.AdjointPhase
import SkewRestorationClock.Domino.PrefixCyc3

/-!
# The constant square of a cyclic strip is weak, strictly before the seat

Formalizes the counting behind `prop:private-period` for a cyclic padded inverse `L` of
`phaseMat p jtSeries` on the masks `C, I` (constant coefficients: the lower triangular matrix
`H_{a - b}`):

* `weak_cyc`: `#{i ∈ I, i ≤ x} ≤ #{c ∈ C, c ≤ x}` for every `x`;
* `not_tight_inp`, `not_tight_out`: before the input seat `s` (output seat `r`) the inequality is
  strict, because a tight prefix would make `û(0) = 0` (`block_zero`): the strip signal has
  `û(0) ≠ 0`;
* `outseat_mem`: `û(0) ≠ 0` forces `r ∈ I` for the output seat.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

section Const

variable {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {C I : Finset (Fin p)}

theorem hL0 (hL : IsPaddedInverse (phaseMat p jtSeries) L C I) :
    IsPaddedInverse ((phaseMat p jtSeries).map (PowerSeries.constantCoeff (R := LambdaField)))
      (L.map (PowerSeries.constantCoeff (R := LambdaField))) C I :=
  isPaddedInverse_map (PowerSeries.constantCoeff (R := LambdaField)) hL

theorem M0_lower : ∀ a b : Fin p, a < b →
    ((phaseMat p jtSeries).map (PowerSeries.constantCoeff (R := LambdaField))) a b = 0 := by
  intro a b hab
  simp only [Matrix.map_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_phaseMat, if_neg]
  simp only [zero_mul, zero_add]
  exact not_le.mpr (Fin.lt_def.mp hab)

theorem weak_cyc (hL : IsPaddedInverse (phaseMat p jtSeries) L C I) (x : ℕ) :
    (I.filter fun i : Fin p => (i : ℕ) ≤ x).card ≤ (C.filter fun c : Fin p => (c : ℕ) ≤ x).card :=
  weak_card (hL0 hL) M0_lower x

theorem L0_zero_of_tight (hp : 0 < p) (hL : IsPaddedInverse (phaseMat p jtSeries) L C I) {x : ℕ}
    (htight : (I.filter fun i : Fin p => (i : ℕ) ≤ x).card =
      (C.filter fun c : Fin p => (c : ℕ) ≤ x).card) {m : ℕ} (hm : x < m) (hmp : m < p) :
    constantCoeff (L ⟨0, hp⟩ ⟨m, hmp⟩) = 0 := by
  by_cases hC : (⟨0, hp⟩ : Fin p) ∈ C
  · by_cases hI : (⟨m, hmp⟩ : Fin p) ∈ I
    · have := block_zero (hL0 hL) M0_lower x htight ⟨0, hp⟩ hC (Nat.zero_le _) ⟨m, hmp⟩ hI hm
      simpa using this
    · rw [hL.col_eq_zero _ _ hI]; simp
  · rw [hL.row_eq_zero _ hC]; simp

/-- `posEntry` at the output position `0`: `L_0(0, m)` for `m < p`. -/
theorem posEntry_zero_eq (hp : 0 < p) (L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) {m : ℕ}
    (hm : m < p) : posEntry L 0 m = constantCoeff (L ⟨0, hp⟩ ⟨m, hm⟩) := by
  rw [posEntry_pos hp]
  have e1 : (⟨0 % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨0, hp⟩ := Fin.ext (Nat.zero_mod p)
  have e2 : (⟨m % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨m, hm⟩ := Fin.ext (Nat.mod_eq_of_lt hm)
  rw [e1, e2, Nat.div_eq_of_lt hm, Nat.zero_div, Nat.sub_self, if_pos (by simp),
    ← coeff_zero_eq_constantCoeff_apply]

/-- The constant coefficient of the input-seat signal vanishes when `s ≠ 0` and the entries
`L_0(0, m)`, `m ≥ s`, vanish. -/
theorem cycSig_const_zero (hp : 0 < p) (L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (s : Fin p)
    (hs : (s : ℕ) ≠ 0)
    (hL0 : ∀ (m : ℕ) (hm : m < p), (s : ℕ) ≤ m → constantCoeff (L ⟨0, hp⟩ ⟨m, hm⟩) = 0) :
    constantCoeff (cycSig L jtSeries s) = 0 := by
  have h1 : cycSig L jtSeries s = X ^ (s : ℕ) - cycApply L (jtSeries * X ^ (s : ℕ)) := rfl
  rw [← coeff_zero_eq_constantCoeff_apply, h1, map_sub, coeff_X_pow, if_neg (Ne.symm hs),
    zero_sub, neg_eq_zero]
  rw [show cycApply L (jtSeries * X ^ (s : ℕ)) = cycApply L (X ^ 0 * (jtSeries * X ^ (s : ℕ)))
    by simp, coeff_cycApply_series hp]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Finset.mem_range] at hm
  rw [sLevel_eq_posEntry hp]
  by_cases hms : (s : ℕ) ≤ m
  · rw [posEntry_zero_eq hp L (by omega), hL0 m (by omega) hms, mul_zero]
  · rw [mul_comm jtSeries, coeff_X_pow_mul', if_neg hms, zero_mul]

/-- The constant coefficient of the output-seat signal is `L_0(0, r)`. -/
theorem cycSigOut_const (hp : 0 < p) (L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (r : Fin p) :
    constantCoeff (cycSigOut L r) = constantCoeff (L ⟨0, hp⟩ r) := by
  rw [← coeff_zero_eq_constantCoeff_apply, cycSigOut_eq_cycApply hp]
  have := posEntry_zero_eq hp L r.2
  unfold posEntry at this
  rw [this]

/-- Before the input seat the weak inequality is strict. -/
theorem not_tight_inp (hp : 0 < p) (hL : IsPaddedInverse (phaseMat p jtSeries) L C I) (s : Fin p)
    {û : LambdaField⟦X⟧} (hû : û = cycSig L jtSeries s) (hû0 : constantCoeff û ≠ 0) {x : ℕ}
    (hx : x < (s : ℕ)) :
    (I.filter fun i : Fin p => (i : ℕ) ≤ x).card ≠
      (C.filter fun c : Fin p => (c : ℕ) ≤ x).card := by
  intro htight
  apply hû0
  rw [hû]
  exact cycSig_const_zero hp L s (by omega) fun m hm hsm => L0_zero_of_tight hp hL htight (by omega) hm

/-- Before the output seat the weak inequality is strict. -/
theorem not_tight_out (hp : 0 < p) (hL : IsPaddedInverse (phaseMat p jtSeries) L C I) (r : Fin p)
    {û : LambdaField⟦X⟧} (hû : û = cycSigOut L r) (hû0 : constantCoeff û ≠ 0) {x : ℕ}
    (hx : x < (r : ℕ)) :
    (I.filter fun i : Fin p => (i : ℕ) ≤ x).card ≠
      (C.filter fun c : Fin p => (c : ℕ) ≤ x).card := by
  intro htight
  apply hû0
  rw [hû, cycSigOut_const hp]
  exact L0_zero_of_tight hp hL htight hx r.2

/-- The output seat is a prohibited output: `û(0) ≠ 0` forces `r ∈ I`. -/
theorem outseat_mem (hp : 0 < p) (hL : IsPaddedInverse (phaseMat p jtSeries) L C I) (r : Fin p)
    {û : LambdaField⟦X⟧} (hû : û = cycSigOut L r) (hû0 : constantCoeff û ≠ 0) : r ∈ I := by
  by_contra h
  apply hû0
  rw [hû, cycSigOut_const hp, hL.col_eq_zero _ _ h]
  simp

end Const

end SkewRestorationClock.Domino
