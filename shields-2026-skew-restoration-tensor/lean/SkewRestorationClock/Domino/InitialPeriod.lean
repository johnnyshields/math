/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/InitialPeriod.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.PeriodSumAll
import SkewRestorationClock.Domino.PeriodMotion
import SkewRestorationClock.Domino.StripData
import SkewRestorationClock.Domino.PeriodSum
import SkewRestorationClock.Ribbon.Letters

/-!
# The cyclic projection at `t = 0` and the log-variation of the signal

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`lem:period-sum`, "At `t = 0` the positive output rows of each projection agree with those of the
true initial proper period of its domino chart").

`cycProj_const_apply`: the entry `(j, i)` of the cyclic projection at `t = 0` is the coefficient of
`z^j` in `P z^i`, for `i, j < p`.  `cyc_column_logvar`: for a derivation with `∂𝓗 ≡ 𝓗 z^i` through
degree `2p - 1`, the column `i` of the projection at `t = 0` is `-(∂ log û)` in degrees `< p`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators PowerSeries Matrix

variable {K : Type*} [Field K] {p : ℕ}

theorem cycProj_const_apply (P : Matrix (Fin p) (Fin p) K⟦X⟧) (j i : Fin p) :
    constantCoeff (P j i) = coeff (j : ℕ) (cycApply P (X ^ (i : ℕ))) := by
  have h2 : phaseVec p (X ^ (i : ℕ) : K⟦X⟧) = fun l => if l = i then 1 else 0 := by
    funext l; exact phase_X_pow i l
  have h3 : (P *ᵥ fun l => if l = i then (1 : K⟦X⟧) else 0) j = P j i := by
    simp [Matrix.mulVec, dotProduct]
  have h4 := congrArg (coeff 0) (show phase p (cycApply P (X ^ (i : ℕ))) j = P j i by
    have := congrFun (phaseVec_cycApply P (X ^ (i : ℕ))) j
    simp only [phaseVec] at this
    rw [this]
    have h5 : phaseVec p (X ^ (i : ℕ) : K⟦X⟧) = fun l => if l = i then 1 else 0 := h2
    rw [h5]; exact h3)
  rw [coeff_phase] at h4
  simpa [coeff_zero_eq_constantCoeff_apply] using h4.symm

/-- **The column `i` of the projection at `t = 0` is minus the log-variation of the signal.** -/
theorem cyc_column_logvar (D : Derivation ℤ K K) {L : Matrix (Fin p) (Fin p) K⟦X⟧}
    {H û : K⟦X⟧} (i : Fin p)
    (hvar : ∀ n, n < 2 * p → coeff n (serD D H) = coeff n (H * (X ^ (i : ℕ))))
    (hsig : IsCycSignal L H û) (j : Fin p) :
    constantCoeff (cycProj L H û j i) = -coeff (j : ℕ) (û⁻¹ * serD D û) := by
  have hn : (j : ℕ) < 2 * p := by have := j.2; omega
  rw [cycProj_const_apply, cyc_partial_log_series_mod D (2 : ℕ) (f := X ^ (i : ℕ))
    (by simpa using hvar) hsig hn]
  simp

theorem coeff_mul_congr_both {a b c d : K⟦X⟧} {n : ℕ} (hab : ∀ i, i ≤ n → coeff i a = coeff i b)
    (hcd : ∀ i, i ≤ n → coeff i c = coeff i d) : coeff n (a * c) = coeff n (b * d) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [hab x.1 (by omega), hcd x.2 (by omega)]

/-- **The initial-period sentence of `lem:period-sum`.**  Let `Lf` be a finite padded inverse of
`M_𝓗` (degrees `0, …, m`, `2p ≤ m`) with `0 ∉ C_f` and last row unselected, whose strip signal
`U = unitU m Lf 𝓗` is the finite signal of the strip `S`.  Then for `1 ≤ j < p`, `i < p` the entry
`(j, i)` of the cyclic projection of `S` at `t = 0` equals that of the finite projection
`projOp m Lf 𝓗`: the positive output rows agree. -/
theorem initial_period (hp : 0 < p) {m : ℕ} (hm : 2 * p ≤ m)
    {Lf : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {Cf If : Finset (Fin (m + 1))}
    (hLf : IsPaddedInverse (mulMat m jtSeries) Lf Cf If) (h0 : (0 : Fin (m + 1)) ∉ Cf)
    (hlast : Fin.last m ∉ If) (S : AnyStrip LambdaField p jtSeries)
    (hSU : S.U = unitU m Lf jtSeries) (j i : Fin p) (hj : 1 ≤ (j : ℕ)) :
    constantCoeff (cycProj S.L jtSeries S.û j i) =
      projOp m Lf jtSeries ⟨j, by have := j.2; omega⟩ ⟨i, by have := i.2; omega⟩ := by
  have hjm : (j : ℕ) < m + 1 := by have := j.2; omega
  have him : (i : ℕ) < m + 1 := by have := i.2; omega
  by_cases hi0 : (i : ℕ) = 0
  · -- the input `1`: both sides vanish in positive rows
    have hi : i = ⟨0, hp⟩ := Fin.ext hi0
    have e1 : constantCoeff (cycProj S.L jtSeries S.û j i) = 0 := by
      rw [cycProj_const_apply, hi0, pow_zero, S.cycApply_one hp]
      by_cases hs : S.isInp
      · simp [hs]
      · simp [hs, coeff_one, show (j : ℕ) ≠ 0 by omega]
    have e2 : projOp m Lf jtSeries ⟨j, hjm⟩ ⟨i, him⟩ = 0 := by
      have h1 := congrFun (projOp_mulVec_one hLf) ⟨j, hjm⟩
      have h2 : coeffVec m (1 : LambdaField⟦X⟧) = Pi.single ⟨0, by omega⟩ 1 := by
        funext k
        simp only [coeffVec_apply, coeff_one, Pi.single_apply, Fin.ext_iff]
      rw [h2, Matrix.mulVec_single_one] at h1
      have : (⟨i, him⟩ : Fin (m + 1)) = ⟨0, by omega⟩ := Fin.ext hi0
      rw [this]; exact h1
    rw [e1, e2]
  · have hi1 : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.mpr hi0
    obtain ⟨D, hD⟩ := SkewRestorationClock.Ribbon.exists_variation m (i : ℕ) hi1 (by omega)
    have hS' : IsStripSignal m Cf If jtSeries (unitU m Lf jtSeries) := by
      have := isStripSignal_smul_unitU hLf h0 (a := (1 : LambdaField)) one_ne_zero
      simpa using this
    have hfin := strip_log_derivative D hLf hlast hD hS' j (by omega)
    have hj0 : (j : ℕ) ≠ 0 := by omega
    have hvec : coeffVec m ((X : LambdaField⟦X⟧) ^ (i : ℕ)) = Pi.single ⟨i, him⟩ 1 := by
      funext k
      simp only [coeffVec_apply, coeff_X_pow, Pi.single_apply, Fin.ext_iff]
    have hpf : coeff (j : ℕ) (stripPf m Lf jtSeries (unitU m Lf jtSeries)
        ((X : LambdaField⟦X⟧) ^ (i : ℕ))) = projOp m Lf jtSeries ⟨j, hjm⟩ ⟨i, him⟩ := by
      unfold stripPf
      rw [coeff_ofVec_of_lt _ hjm, hvec]
      have := Matrix.mulVec_single_one (projOpOf Lf jtSeries (unitU m Lf jtSeries))
        (⟨i, him⟩ : Fin (m + 1))
      exact congrFun this ⟨j, hjm⟩
    simp only [map_sub, coeff_C, hj0, ite_false, sub_zero, hpf] at hfin
    -- cyclic side
    have hvar2 : ∀ n, n < 2 * p → coeff n (serD D jtSeries) = coeff n (jtSeries * (X ^ (i : ℕ))) :=
      fun n hn => hD n (by omega)
    have hcyc := cyc_column_logvar D i hvar2 S.isCycSignal j
    -- comparison of the log-variations
    have hU0 : constantCoeff (unitU m Lf jtSeries) ≠ 0 := hS'.const_ne
    have ha : S.a ≠ 0 := S.a_ne hp
    have hû : constantCoeff S.û ≠ 0 := S.û_const_ne hp
    have hV0 : constantCoeff (C S.a * S.û) ≠ 0 := by
      rw [map_mul, constantCoeff_C]; exact mul_ne_zero ha hû
    have hUV : ∀ k, k ≤ (j : ℕ) → coeff k (unitU m Lf jtSeries) = coeff k (C S.a * S.û) := by
      intro k hk
      rw [coeff_C_mul, ← hSU, S.U_eq hp k (by have := j.2; omega)]
    have hcmp : coeff (j : ℕ) ((unitU m Lf jtSeries)⁻¹ * serD D (unitU m Lf jtSeries)) =
        coeff (j : ℕ) (S.û⁻¹ * serD D S.û) := by
      rw [coeff_mul_congr_both (c := serD D (unitU m Lf jtSeries)) (d := serD D (C S.a * S.û))
        (fun k hk => coeff_inv_congr hU0 hV0 hUV hk)
        (fun k hk => by rw [coeff_serD, coeff_serD, hUV k hk]),
        logvar_scalar_mul D ha hû, map_add]
      simp only [coeff_C, hj0, ite_false, add_zero]
    rw [hcyc, ← hcmp, hfin, neg_neg]

end SkewRestorationClock.Domino
