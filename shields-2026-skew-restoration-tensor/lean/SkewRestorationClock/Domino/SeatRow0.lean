/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SeatRow0.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.EulerSum
import SkewRestorationClock.Domino.SeatEquiv
import SkewRestorationClock.Domino.InitialPeriod

/-!
# The restored seats coincide: row `0` of `A - Ã` and the weight

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "Every positive log-heat derivative of `[z] log (ṽ/u)` vanishes in
the generic field: it is the first row of `1 + T` on this positive interval.  The coefficient has
weight one, so is zero."

For a strip `S`, entry `(0, i)` of its `t = 0` projection is `-D_i log f_S` for the variation
`D_i`, `f_S = û_0` (`projConst_row0`).  If `A - Ã` is lower triangular these agree for the two
strips of a `MixedContrast`, `i = 1, …, p - 1`.  The weight derivation gives
`E f_S = -(seat) f_S`, and on the subfield of the first `p - 1` letters `E = Σ a_i D_i`; so the
weights `seat` of the two strips agree: `SeatMatch` (`seatMatch_of_lower`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Matrix

variable {p : ℕ}

theorem projConst_row0 (hp : 0 < p) (D : SkewRestorationClock.Ribbon.DerOn LambdaField) (i : Fin p)
    (hvar : ∀ n, n < 2 * p → coeff n (serD D jtSeries) = coeff n (jtSeries * X ^ (i : ℕ)))
    (S : AnyStrip LambdaField p jtSeries) :
    projConst S ⟨0, hp⟩ i = -((coeff 0 S.û)⁻¹ * D (coeff 0 S.û)) := by
  have h := cyc_column_logvar D i hvar S.isCycSignal ⟨0, hp⟩
  have e : projConst S ⟨0, hp⟩ i = constantCoeff (cycProj S.L jtSeries S.û ⟨0, hp⟩ i) := rfl
  rw [e, h]
  congr 1
  simp only [Fin.val_mk]
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv,
    ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_serD]

theorem mem_letterField_toep (i c : Fin p) : toep p jtSeries i c ∈ letterField p := by
  show constM (phaseMat p jtSeries) i c ∈ letterField p
  rw [constM_phaseMat]
  split_ifs with h
  · exact Subfield.subset_closure ⟨⟨(i : ℕ) - c, by have := i.2; omega⟩, rfl⟩
  · exact Subfield.zero_mem _

theorem mulVec_mem {F : Subfield LambdaField} {A : Matrix (Fin p) (Fin p) LambdaField}
    {v : Fin p → LambdaField} (hA : ∀ i j, A i j ∈ F) (hv : ∀ j, v j ∈ F) (i : Fin p) :
    (A *ᵥ v) i ∈ F := by
  simp only [Matrix.mulVec, dotProduct]
  exact Subfield.sum_mem _ fun j _ => F.mul_mem (hA i j) (hv j)

theorem single_mem (F : Subfield LambdaField) (s i : Fin p) :
    (Pi.single s (1 : LambdaField) : Fin p → LambdaField) i ∈ F := by
  by_cases h : i = s
  · subst h; simpa using F.one_mem
  · rw [Pi.single_eq_of_ne h]; exact F.zero_mem

theorem coeff_zero_mem_letterField (hp : 0 < p) {C I : Finset (Fin p)}
    (S : AnyStrip LambdaField p jtSeries)
    (hSc : IsPaddedInverse (constM (phaseMat p jtSeries)) (constM S.L) C I) :
    coeff 0 S.û ∈ letterField p := by
  have hL : ∀ c i, constM S.L c i ∈ letterField p :=
    paddedInverse_mem hSc (letterField p) (fun i c => mem_letterField_toep i c)
  cases S with
  | inp S =>
    change coeff 0 S.û ∈ letterField p
    have : coeff 0 S.û = (Pi.single S.s 1 - constM S.L *ᵥ (toep p jtSeries *ᵥ Pi.single S.s 1) :
        Fin p → LambdaField) ⟨0, hp⟩ := congrFun (vecOf_cycSig S.L S.s) ⟨0, hp⟩
    rw [this, Pi.sub_apply]
    refine Subfield.sub_mem _ (single_mem _ _ _) (mulVec_mem hL (fun j => ?_) _)
    exact mulVec_mem (fun i c => mem_letterField_toep i c) (fun l => single_mem _ _ _) j
  | out S =>
    change coeff 0 S.û ∈ letterField p
    have : coeff 0 S.û = (constM S.L *ᵥ Pi.single S.r 1 : Fin p → LambdaField) ⟨0, hp⟩ :=
      congrFun (vecOf_cycSigOut S.L S.r) ⟨0, hp⟩
    rw [this]
    exact mulVec_mem hL (fun j => single_mem _ _ _) _

/-- **The weight of `û_0` is minus the seat.** -/
theorem weight_coeff_zero (hp : 0 < p) {C I : Finset (Fin p)}
    (S : AnyStrip LambdaField p jtSeries)
    (hSc : IsPaddedInverse (constM (phaseMat p jtSeries)) (constM S.L) C I) :
    eulerF (coeff 0 S.û) = -(((S.seat : Fin p) : ℕ) * coeff 0 S.û) := by
  have hd : ((((⟨0, hp⟩ : Fin p) : ℕ) : ℕ) : LambdaField) = 0 := by simp
  cases S with
  | inp S =>
    change eulerF (coeff 0 S.û) = -(((S.s : Fin p) : ℕ) * coeff 0 S.û)
    have e : coeff 0 S.û = (Pi.single S.s 1 - constM S.L *ᵥ (toep p jtSeries *ᵥ Pi.single S.s 1) :
        Fin p → LambdaField) ⟨0, hp⟩ := congrFun (vecOf_cycSig S.L S.s) ⟨0, hp⟩
    rw [e]
    exact weight_in eulerF hSc (fun i : Fin p => ((i : ℕ) : LambdaField)) matD_euler_toep S.s
      ⟨0, hp⟩ hd
  | out S =>
    change eulerF (coeff 0 S.û) = -(((S.r : Fin p) : ℕ) * coeff 0 S.û)
    have e : coeff 0 S.û = (constM S.L *ᵥ Pi.single S.r 1 : Fin p → LambdaField) ⟨0, hp⟩ :=
      congrFun (vecOf_cycSigOut S.L S.r) ⟨0, hp⟩
    rw [e]
    exact weight_out eulerF hSc (fun i : Fin p => ((i : ℕ) : LambdaField)) matD_euler_toep S.r
      ⟨0, hp⟩ hd

end SkewRestorationClock.Domino
