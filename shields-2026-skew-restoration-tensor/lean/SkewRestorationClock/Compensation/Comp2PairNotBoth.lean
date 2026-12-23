/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairNotBoth.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairNativeCorner
import SkewRestorationClock.Compensation.Comp2Euler

/-!
# The two native choices cannot both span, on the physical field

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:native-pair`, second sentence).

`not_both_native_spanning_actual`: let `Z₀`, `Z₁` be the padded inverses of `mulMat w jtSeries`
with the two neutral flags of the base of the cap table, both with nonzero corner, and let `P₁`, `P₂`
be two padded inverses (the heads of an actual pair) with zero corner whose paired sum under the
gauges `U`, `U'` of constant term one differs from the native paired sum of each `Z_x` by a multiple
of a matrix `Et` of corner one.  Then `False`.  The native corners are `2 / (h_w - α_x)` with `α_x`
in the field of the lower letters (`native_corner_monic`), the derivation by `h_w` takes
`h_w - α_x` to one (`exists_topLetter_der`), the interpolation coefficient is
`c₀ / (c₀ - c₁)`, the ranks and weights of the actual heads are integers, and equal roots would make
the two native sums equal, against `caps_invariants_differ`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewGluing SkewRestorationClock.Ribbon
  SkewAreaInduction

theorem not_both_native_spanning_actual {w : ℕ} (hw : 0 < w)
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hbase : IsBase cs s t R C)
    {Z0 : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField} {CZ0 IZ0 : Finset (Fin (w + 1))}
    (hZ0 : IsPaddedInverse (mulMat w jtSeries) Z0 CZ0 IZ0)
    (hf0 : (IZ0.image Fin.val, CZ0.image Fin.val) = slotHead cs s t R C 0 0)
    (hc0 : Z0 0 (Fin.last w) ≠ 0)
    {Z1 : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField} {CZ1 IZ1 : Finset (Fin (w + 1))}
    (hZ1 : IsPaddedInverse (mulMat w jtSeries) Z1 CZ1 IZ1)
    (hf1 : (IZ1.image Fin.val, CZ1.image Fin.val) = slotHead cs s t R C 1 1)
    (hc1 : Z1 0 (Fin.last w) ≠ 0)
    {U U' : PowerSeries PhysicalCoframeField} (hU : constantCoeff U = 1) (hU' : constantCoeff U' = 1)
    {P1 P2 : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {C1 I1 C2 I2 : Finset (Fin (w + 1))}
    (hP1 : IsPaddedInverse (mulMat w jtSeries) P1 C1 I1)
    (hP2 : IsPaddedInverse (mulMat w jtSeries) P2 C2 I2)
    (hz1 : P1 0 (Fin.last w) = 0) (hz2 : P2 0 (Fin.last w) = 0)
    (Et : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) (hEt : Et 0 (Fin.last w) = 1)
    (e0 e1 : PhysicalCoframeField)
    (hrel0 : gaugedHead jtSeries U P1 + gaugedHead jtSeries U' P2 =
      (gaugedHead jtSeries U Z0 + gaugedHead jtSeries U' (antiT Z0)) + e0 • Et)
    (hrel1 : gaugedHead jtSeries U P1 + gaugedHead jtSeries U' P2 =
      (gaugedHead jtSeries U Z1 + gaugedHead jtSeries U' (antiT Z1)) + e1 • Et) : False := by
  classical
  have hUne : constantCoeff U ≠ 0 := by rw [hU]; exact one_ne_zero
  have hU'ne : constantCoeff U' ≠ 0 := by rw [hU']; exact one_ne_zero
  set N0 := gaugedHead jtSeries U Z0 + gaugedHead jtSeries U' (antiT Z0) with hN0
  set N1 := gaugedHead jtSeries U Z1 + gaugedHead jtSeries U' (antiT Z1) with hN1
  set S := gaugedHead jtSeries U P1 + gaugedHead jtSeries U' P2 with hS
  have hcS : corner S = 0 := by
    rw [hS, corner_add_apply, corner_gaugedHead _ _ constantCoeff_jtSeries hUne,
      corner_gaugedHead _ _ constantCoeff_jtSeries hU'ne]
    simp [corner, hz1, hz2]
  have hcorn : ∀ (N : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
      (e : PhysicalCoframeField), S = N + e • Et → corner N + e = 0 := by
    intro N e h
    have := congrArg corner h
    rw [hcS, corner_add_apply] at this
    simp only [corner, Matrix.smul_apply, hEt, smul_eq_mul, mul_one] at this ⊢
    exact this.symm
  have h0 := hcorn _ _ hrel0
  have h1 := hcorn _ _ hrel1
  obtain ⟨α0, hα0⟩ := native_corner_monic hw hZ0 hc0 hUne hU'ne
  obtain ⟨α1, hα1⟩ := native_corner_monic hw hZ1 hc1 hUne hU'ne
  -- the native sums as `trace_native_pair` sums
  have hrev : ∀ X : Finset (Fin (w + 1)), X.map Fin.revPerm.toEmbedding = X.image Fin.rev := by
    intro X; ext x
    simp only [Finset.mem_map_equiv, Finset.mem_image]
    constructor
    · intro h; exact ⟨x.rev, h, by simp⟩
    · rintro ⟨a, ha, rfl⟩; simpa using ha
  have hp0 : IsPaddedInverse (mulMat w jtSeries) (antiT Z0) (IZ0.image Fin.rev)
      (CZ0.image Fin.rev) := by
    have := hZ0.antiT; rw [antiT_mulMat, hrev, hrev] at this; exact this
  have hp1 : IsPaddedInverse (mulMat w jtSeries) (antiT Z1) (IZ1.image Fin.rev)
      (CZ1.image Fin.rev) := by
    have := hZ1.antiT; rw [antiT_mulMat, hrev, hrev] at this; exact this
  obtain ⟨g, hg⟩ : ∃ g : PowerSeries PhysicalCoframeField,
      jtSeries * g = X * PowerSeries.derivative (R := PhysicalCoframeField) jtSeries := by
    refine ⟨X * PowerSeries.derivative (R := PhysicalCoframeField) jtSeries * jtSeries⁻¹, ?_⟩
    rw [mul_comm jtSeries, mul_assoc, mul_assoc, mul_comm (jtSeries⁻¹) jtSeries,
      PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_jtSeries]; exact one_ne_zero), mul_one]
  have tn0 := trace_native_pair hZ0 hp0 rfl rfl hg hUne hU'ne
  have tn1 := trace_native_pair hZ1 hp1 rfl rfl hg hUne hU'ne
  have key : N1 + e1 • Et = N0 + e0 • Et := hrel1.symm.trans hrel0
  have hsub : N1 - N0 = (e0 - e1) • Et := by
    rw [sub_smul, ← sub_eq_zero]
    have : N1 - N0 - (e0 • Et - e1 • Et) = (N1 + e1 • Et) - (N0 + e0 • Et) := by abel
    rw [this, key, sub_self]
  have tn0a : Matrix.trace N0 = ((listRank (IZ0.image Fin.val) (CZ0.image Fin.val) : ℤ) :
      PhysicalCoframeField) := tn0.1
  have tn0b : Matrix.trace (mulMat w g * N0) = ((listWeight w (IZ0.image Fin.val)
      (CZ0.image Fin.val) : ℤ) : PhysicalCoframeField) := tn0.2
  have tn1a : Matrix.trace N1 = ((listRank (IZ1.image Fin.val) (CZ1.image Fin.val) : ℤ) :
      PhysicalCoframeField) := tn1.1
  have tn1b : Matrix.trace (mulMat w g * N1) = ((listWeight w (IZ1.image Fin.val)
      (CZ1.image Fin.val) : ℤ) : PhysicalCoframeField) := tn1.2
  by_cases hαα : α0 = α1
  · -- equal roots: the two native sums coincide
    subst hαα
    have hχne : physicalCoframeLetters w - (α0 : PhysicalCoframeField) ≠ 0 := by
      intro h; rw [h, mul_zero] at hα0; exact two_ne_zero hα0.symm
    have hcc : corner N0 = corner N1 := mul_right_cancel₀ hχne (hα0.trans hα1.symm)
    have hee : e0 = e1 := by linear_combination h0 - h1 - hcc
    have hNN : N0 = N1 := by
      have := hsub; rw [hee, sub_self, zero_smul] at this
      exact (sub_eq_zero.mp this).symm
    rw [hNN] at tn0a tn0b
    have hr := Int.cast_injective (α := PhysicalCoframeField) (tn0a.symm.trans tn1a)
    have hw2 := Int.cast_injective (α := PhysicalCoframeField) (tn0b.symm.trans tn1b)
    rcases caps_invariants_differ w hbase with h | h
    · apply h
      rw [← congrArg Prod.fst hf0, ← congrArg Prod.snd hf0, ← congrArg Prod.fst hf1,
        ← congrArg Prod.snd hf1]
      exact hr
    · apply h
      rw [← congrArg Prod.fst hf0, ← congrArg Prod.snd hf0, ← congrArg Prod.fst hf1,
        ← congrArg Prod.snd hf1]
      exact hw2
  · obtain ⟨D, hDw, hDl⟩ := exists_topLetter_der w hw
    have hD0 : D (physicalCoframeLetters w - (α0 : PhysicalCoframeField)) = 1 := by
      rw [map_sub, hDw, hDl α0, sub_zero]
    have hD1 : D (physicalCoframeLetters w - (α1 : PhysicalCoframeField)) = 1 := by
      rw [map_sub, hDw, hDl α1, sub_zero]
    have hχ : physicalCoframeLetters w - (α0 : PhysicalCoframeField) ≠
        physicalCoframeLetters w - (α1 : PhysicalCoframeField) := by
      intro h
      exact hαα (Subtype.ext (sub_right_injective h))
    have hee : e0 ≠ e1 := by
      intro hee
      apply hχ
      have hcc : corner N0 = corner N1 := by linear_combination h0 - h1 - hee
      have hne0 : physicalCoframeLetters w - (α0 : PhysicalCoframeField) ≠ 0 := by
        intro h; rw [h, mul_zero] at hα0; exact two_ne_zero hα0.symm
      have hne1 : physicalCoframeLetters w - (α1 : PhysicalCoframeField) ≠ 0 := by
        intro h; rw [h, mul_zero] at hα1; exact two_ne_zero hα1.symm
      have hc0' : corner N0 ≠ 0 := by
        intro h; rw [h, zero_mul] at hα0; exact two_ne_zero hα0.symm
      have := hα0.trans hα1.symm
      rw [hcc] at this
      exact mul_left_cancel₀ (hcc ▸ hc0') this
    have hS' : S = N0 + (e0 / (e0 - e1)) • (N1 - N0) := by
      rw [hsub, smul_smul, div_mul_cancel₀ _ (sub_ne_zero.mpr hee)]
      exact hrel0
    have hS1 : ∃ n : ℤ, Matrix.trace S = n := by
      rw [hS]; unfold gaugedHead
      rw [Matrix.trace_add, trace_gauged_head hP1 hUne, trace_gauged_head hP2 hU'ne]
      exact ⟨(C1.card : ℤ) + C2.card, by push_cast; rfl⟩
    have hS2 : ∃ n : ℤ, Matrix.trace (mulMat w g * S) = n := by
      rw [hS, Matrix.mul_add, Matrix.trace_add]; unfold gaugedHead
      rw [trace_mul_gauged_head hUne g, trace_mul_gauged_head hU'ne g, hg, trace_euler hP1,
        trace_euler hP2]
      exact ⟨((∑ i ∈ I1, ((i : ℕ) : ℤ)) - ∑ c ∈ C1, ((c : ℕ) : ℤ)) +
        ((∑ i ∈ I2, ((i : ℕ) : ℤ)) - ∑ c ∈ C2, ((c : ℕ) : ℤ)), by push_cast; ring⟩
    exact not_both_native_spanning_boards D hg S (e0 / (e0 - e1)) 2
      (physicalCoframeLetters w - (α0 : PhysicalCoframeField))
      (physicalCoframeLetters w - (α1 : PhysicalCoframeField)) two_ne_zero hD0 hD1 hχ hbase
      hZ0 hp0 hZ1 hp1 rfl rfl rfl rfl (congrArg Prod.fst hf0) (congrArg Prod.snd hf0)
      (congrArg Prod.fst hf1) (congrArg Prod.snd hf1) hUne hU'ne hUne hU'ne hα0 hα1 hS' hcS hS1 hS2

end SkewRestorationClock.Compensation
