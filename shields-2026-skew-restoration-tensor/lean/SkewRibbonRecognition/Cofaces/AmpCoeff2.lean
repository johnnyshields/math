-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/AmpCoeff2.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/AmpCoeff2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/AmpCoeff2.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.AmpPartition
import SkewRibbonRecognition.Cofaces.AmpSpec

/-!
# The coefficients of the amplified chart at horizon two, in every degree

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: at horizon `M = 2`
the depth-`a` waves have the single depth `a = 1`, so the coefficient of the amplified chart at a
structured assignment is read off one coordinate in *every* degree, not only below `2r`.

* `coeff_ampPc_spec2`, `coeff_ampGc_spec2`: the numerator and denominator coefficients.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

section Two

variable {A : Type*} [CommRing A]

theorem coeff_wavesSum2 {S : Finset ℤ} (hS : ∀ x ∈ S, 0 < x) (f : ℕ → A) {r e : ℕ} :
    (∑ a : Fin 2, ∑ o : ↥S, if 1 ≤ a.val then
      C (f ((2 - a.val) * r + o.val.toNat)) * X ^ ((2 - a.val) * r + o.val.toNat) else 0).coeff e =
      if r ≤ e ∧ ((e - r : ℕ) : ℤ) ∈ S then f e else 0 := by
  classical
  rw [finsetSum_coeff]
  rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin 2)]
  · rw [finsetSum_coeff]
    simp only [show 1 ≤ 1 by omega, ite_true, coeff_C_mul_X_pow,
      show 2 - 1 = 1 by omega, one_mul]
    by_cases hre : r ≤ e
    · have hc : ∀ (p : ↥S), (if e = r + p.val.toNat then f (r + p.val.toNat) else 0) =
          (if e - r = p.val.toNat then f e else 0) := fun p => by
        by_cases h : e = r + p.val.toNat
        · rw [ite_eq_left h, ite_eq_left (by omega), ← h]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
      rw [Finset.sum_congr rfl fun p _ => hc p, sum_outside_eq hS (fun _ => f e) (e - r)]
      by_cases h : ((e - r : ℕ) : ℤ) ∈ S
      · rw [ite_eq_left h, ite_eq_left (show r ≤ e ∧ ((e - r : ℕ) : ℤ) ∈ S from ⟨hre, h⟩)]
      · rw [ite_eq_right h, ite_eq_right (show ¬ (r ≤ e ∧ ((e - r : ℕ) : ℤ) ∈ S) from
          fun h' => h h'.2)]
    · rw [ite_eq_right fun h => hre h.1]
      exact Finset.sum_eq_zero fun p _ => ite_eq_right fun h => by omega
  · intro a _ ha
    have ha0 : a.val = 0 := by
      have := a.isLt
      have : a.val ≠ 1 := fun h' => ha (Fin.ext h')
      omega
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun o _ => ?_
    rw [if_neg (by omega)]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem coeff_returned2 (r s : ℕ) (R : ℕ → A) (e : ℕ) :
    (returnedShift 2 r s R).coeff e =
      (if e = s + r then R 1 else 0) + (if e = s + 2 * r then R 2 else 0) := by
  unfold returnedShift
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by omega)]
  rw [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  simp only [one_mul]

variable {μ : MarkedInner}

theorem coeff_ampPc_spec2 (Pt Gt Rt : ℕ → A) (s : ℕ) (e : ℕ) :
    (ampPc μ 2 (ampSpec μ 2 Pt Gt Rt) s).coeff e =
      (if e ∈ ampLowP μ then Pt e else 0) +
        (if (e : ℤ) ∈ availableRows μ.E μ.width then Pt e else 0) +
        ((if e = s + μ.period.toNat then Rt 1 else 0) +
          (if e = s + 2 * μ.period.toNat then Rt 2 else 0)) +
        (if μ.period.toNat ≤ e ∧ ((e - μ.period.toNat : ℕ) : ℤ) ∈
          availableRows μ.E μ.width then Pt e else 0) := by
  unfold ampPc
  rw [coeff_add, coeff_add, coeff_add]
  congr 1
  · congr 1
    · congr 1
      · exact coeff_lowSum _ _ e
      · exact coeff_outsideSum (availableRows_pos' μ) Pt e
    · exact coeff_returned2 _ _ _ _
  · exact coeff_wavesSum2 (availableRows_pos' μ) Pt

theorem coeff_ampGc_spec2 (Pt Gt Rt : ℕ → A) (s t : ℕ) (e : ℕ) :
    (ampGc μ 2 (ampSpec μ 2 Pt Gt Rt) s t).coeff e =
      (if e = t then 1 else 0) + (if e ∈ ampLowG μ t then Gt e else 0) +
        (if (e : ℤ) ∈ availableCols μ.E μ.width then Gt e else 0) +
        (if μ.period.toNat ≤ e ∧ ((e - μ.period.toNat : ℕ) : ℤ) ∈
          availableCols μ.E μ.width then Gt e else 0) := by
  unfold ampGc
  rw [coeff_add, coeff_add, coeff_add, coeff_X_pow]
  congr 1
  · congr 1
    · congr 1
      exact coeff_lowSum _ _ e
    · exact coeff_outsideSum (availableCols_pos' μ) Gt e
  · exact coeff_wavesSum2 (availableCols_pos' μ) Gt

end Two

end SkewRibbonRecognition
