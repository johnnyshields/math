/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellFirstHighCalibration

/-!
# The complete starting diagonal at grid one

Keep the physical high pole to the end. Its regular starting diagonal is
the actual normalized initial proper block minus the full row tested by
the normalized last column of that proper block.
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationBash

open SkewGluing (Diagram cellProfile)
open SkewCoframeRigidity.Coframe (CohField cohLetters)

noncomputable section

private def physicalHeadGaugeSeries {n : ℕ} (C : PhysicalCoframeCap n) : (PowerSeries CohField)ˣ :=
  normalizedSeriesUnit (PowerSeries.mk C.coefficients) (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    exact embedded_creation_coefficient_zero C.rowEmbedding C.colEmbedding C.inverse
      C.colEmbedding_ne_zero)

private theorem high_parent_head_gauge_lower {n : ℕ} (C : PhysicalCoframeCap n) :
    (C.gauge : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField).IsLowerTriangular := by
  intro i j hij
  change Shields.toeplitzLower C.coefficients (n + 1) i j = 0
  rw [Shields.toeplitzLower_apply, ite_eq_right (not_le_of_gt (show i.val < j.val from hij))]

private theorem high_parent_head_window_gauge {n q S : ℕ} (h : q + (S + 1) ≤ n + 1)
    (C : PhysicalCoframeCap n) :
    regularWindowGauge h C.gauge (high_parent_head_gauge_lower C) =
      capSeriesGauge S (physicalHeadGaugeSeries C) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change Shields.toeplitzLower C.coefficients (n + 1) (strideWindow h i) (strideWindow h j) =
    Shields.toeplitzLower (fun k => PowerSeries.coeff k (PowerSeries.mk C.coefficients)) (S + 1) i j
  simp only [Shields.toeplitzLower_apply, PowerSeries.coeff_mk]
  change (if q + j.val ≤ q + i.val then C.coefficients (q + i.val - (q + j.val)) else 0) = _
  by_cases hij : j.val ≤ i.val
  · rw [ite_eq_left (Nat.add_le_add_left hij q), ite_eq_left hij,
      show q + i.val - (q + j.val) = i.val - j.val by omega]
  · rw [ite_eq_right (show ¬ q + j.val ≤ q + i.val by omega), ite_eq_right hij]

private theorem high_series_gauge_lower {w : ℕ} (A : (PowerSeries CohField)ˣ) :
    (capSeriesGauge w A : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField).IsLowerTriangular := by
  intro i j hij
  change Shields.toeplitzLower (fun k => PowerSeries.coeff k (A : PowerSeries CohField))
    (w + 1) i j = 0
  rw [Shields.toeplitzLower_apply, ite_eq_right (not_le_of_gt (show i.val < j.val from hij))]

private theorem high_origin_gauge {S w : ℕ} (h : 0 + (w + 1) ≤ S + 1)
    (A : (PowerSeries CohField)ˣ) :
    regularWindowGauge h (capSeriesGauge S A) (high_series_gauge_lower A) = capSeriesGauge w A := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change Shields.toeplitzLower (fun k => PowerSeries.coeff k (A : PowerSeries CohField))
    (S + 1) (strideWindow h i) (strideWindow h j) =
    Shields.toeplitzLower (fun k => PowerSeries.coeff k (A : PowerSeries CohField)) (w + 1) i j
  simp only [Shields.toeplitzLower_apply]
  change (if 0 + j.val ≤ 0 + i.val then PowerSeries.coeff (0 + i.val - (0 + j.val))
    (A : PowerSeries CohField) else 0) = _
  simp only [Nat.zero_add]

private theorem high_short_gauge_last_basis {w : ℕ} (A : (PowerSeries CohField)ˣ)
    (hA : PowerSeries.coeff 0 (A : PowerSeries CohField) = 1) :
    (capSeriesGauge w A : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        (Pi.single (Fin.last w) (1 : CohField) : Fin (w + 1) → CohField) =
      Pi.single (Fin.last w) (1 : CohField) := by
  rw [Matrix.mulVec_single_one]
  funext i
  change Shields.toeplitzLower (fun k => PowerSeries.coeff k (A : PowerSeries CohField))
    (w + 1) i (Fin.last w) = (Pi.single (Fin.last w) (1 : CohField) : Fin (w + 1) → CohField) i
  by_cases hi : i = Fin.last w
  · subst i
    rw [Shields.toeplitzLower_apply, ite_eq_left le_rfl, Nat.sub_self, hA, Pi.single_eq_same]
  · have hv : i.val < w := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h => hi (Fin.ext h))
    rw [Shields.toeplitzLower_apply, Fin.val_last, ite_eq_right (not_le_of_gt hv),
      Pi.single_eq_of_ne hi]

set_option maxHeartbeats 1400000 in
-- The proof simultaneously restricts the whole space, full child, and weak head coordinates.
/-- The first starting direction's complete diagonal equals its native
proper-column model up to entrywise strict decay. The row used by the
model is exactly the product of the actual two short multipliers. -/
theorem actual_first_full_start_diagonal {D : Diagram} {n p w : ℕ}
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < p) (hwp : w < p)
    (hw : p + (p + w + 1) ≤ n + 1) (hs : p + (w + 1) ≤ n + 1)
    (ha : HasPhysicalSquareCutBefore D p) (hb : HasPhysicalSquareCutBefore D (p + (p + w + 1)))
    {T : PowerSeries CohField} {χ : CohField}
    (B : ActualGridCell (l := w + 1) (p := p) hw (wholePhysicalCoframeCap (cellProfile D).2 ht) T χ)
    (γ : CohField) (hχ : χ = cohLetters (p + w) + γ) (hχ₀ : χ ≠ 0)
    (hγ : γ ∈ centralOtherRaws (p + w))
    (hproper : ∀ i j, i.val ≤ w → B.window.proper i j ∈ centralOtherRaws (p + w))
    (hnum : ∀ i j, coframeTensor (p + w) B.forward B.backward i j ∈ centralOtherRaws (p + w))
    (hL : ∀ k ≤ p + w, PowerSeries.coeff k B.backward ∈ centralOtherRaws (p + w)) :
    let C := wholePhysicalCoframeCap (cellProfile D).2 ht
    let A := physicalHeadGaugeSeries C
    let f : Fin (w + 1) → Fin (p + w + 1) :=
      strideWindow (by omega : 0 + (w + 1) ≤ p + w + 1)
    let I := normalizedInverse (capSeriesGauge w A) (B.window.proper.submatrix f f)
    let b := I *ᵥ (Pi.single (Fin.last w) (1 : CohField) : Fin (w + 1) → CohField)
    let v := (b ∘ Fin.rev) ᵥ* powerSeriesToeplitz w ((A : PowerSeries CohField) * B.backward)
    let Q := C.normalized.submatrix (strideWindow hs) (strideWindow hs)
    let model := I - Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) v
    ∀ i j, centralInfinity (p + w) ((Q - model) i j) < 1 := by
  let C := wholePhysicalCoframeCap (cellProfile D).2 ht
  let A := physicalHeadGaugeSeries C
  let S := p + w
  let J := Fin (w + 1)
  let h₀ : 0 + (w + 1) ≤ S + 1 := by
    simpa only [S, Nat.zero_add] using Nat.succ_le_succ (Nat.le_add_left w p)
  let f : J → Fin (S + 1) := strideWindow h₀
  let G := capSeriesGauge w A
  let P := B.window.proper.submatrix f f
  let I := normalizedInverse G P
  let e : J → CohField := Pi.single (Fin.last w) 1
  let b := I *ᵥ e
  let a : J → CohField := P *ᵥ e
  have hf (i : J) : (f i).val = i.val := Nat.zero_add _
  have hpos (i : J) : strideWindow hw (f i) = strideWindow hs i := by
    apply Fin.ext
    change p + (f i).val = p + i.val
    rw [hf]
  have he : (G : Matrix J J CohField) *ᵥ e = e := by
    apply high_short_gauge_last_basis A
    change PowerSeries.coeff 0 (PowerSeries.mk C.coefficients) = 1
    rw [PowerSeries.coeff_mk]
    exact embedded_creation_coefficient_zero C.rowEmbedding C.colEmbedding C.inverse
      C.colEmbedding_ne_zero
  have hba : (G : Matrix J J CohField) *ᵥ b = a := by
    change (G : Matrix J J CohField) *ᵥ (normalizedInverse G P *ᵥ e) = P *ᵥ e
    rw [normalizedInverse, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he,
      Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have hcut0 : HasPhysicalInverseCut B.window.proper 0 := fun _ _ h _ => (Nat.not_lt_zero _ h).elim
  have hcut1 : HasPhysicalInverseCut B.window.proper (0 + (w + 1)) := by
    simpa only [Nat.zero_add] using B.window.private_cut
  have hP := normalized_regular_window h₀ (capSeriesGauge S A) B.window.proper
    (high_series_gauge_lower A) hcut0 hcut1
  rw [high_origin_gauge] at hP
  have hown (k : ℕ) (hk : k ≤ w) : PowerSeries.coeff k (A : PowerSeries CohField) =
      PowerSeries.coeff k B.forward := by
    change PowerSeries.coeff k (PowerSeries.mk C.coefficients) = _
    rw [PowerSeries.coeff_mk]
    exact B.own_prefix k (hk.trans_lt hwp)
  let Q : Matrix J J CohField := C.normalized.submatrix (strideWindow hs) (strideWindow hs)
  let v : J → CohField :=
    (b ∘ Fin.rev) ᵥ* powerSeriesToeplitz w ((A : PowerSeries CohField) * B.backward)
  let model : Matrix J J CohField := I - Matrix.vecMulVec (Pi.single (0 : J) (1 : CohField)) v
  change ∀ i j : J, centralInfinity S ((Q - model) i j) < 1
  intro i j
  have hi : (f i).val ≤ w := (hf i).trans_le (Nat.le_of_lt_succ i.isLt)
  have hQ := high_start_head_complete_pole hw B.window C.gauge (high_parent_head_gauge_lower C)
    A (high_parent_head_window_gauge hw C) hown (f i) (f j) hi
  have hPe := congrArg (fun M : Matrix J J CohField => M i j) hP
  change normalizedInverse (capSeriesGauge S A) B.window.proper (f i) (f j) = I i j at hPe
  change C.normalized (strideWindow hw (f i)) (strideWindow hw (f j)) =
    normalizedInverse (capSeriesGauge S A) B.window.proper (f i) (f j) -
      (if (f i).val = 0 then
        χ⁻¹ * PowerSeries.coeff (S - (f j).val) (B.backward * (A : PowerSeries CohField))
       else 0) at hQ
  simp only [hpos, hPe, hf] at hQ
  have hPole := (actual_first_start_pole_row_regular ht hp hw ha hb B.window γ hχ hχ₀ hγ
    hproper hnum hL j).2
  have haCol (k : J) : a k = B.window.proper (f k) (f (Fin.last w)) := by
    change (P *ᵥ Pi.single (Fin.last w) 1) k = _
    rw [Matrix.mulVec_single_one]
    rfl
  have hshift := first_start_shifted_slope (p := p) B.backward a j
  have hrow := first_start_normalized_input_row (w := w) (A : PowerSeries CohField) B.backward b
  change coframeRow w (B.backward * windowSeries ((G : Matrix J J CohField) *ᵥ b)) = _ at hrow
  rw [hba] at hrow
  have hEarned :
      centralInfinity S (χ⁻¹ * PowerSeries.coeff (S - j.val)
        (B.backward * (A : PowerSeries CohField)) -
        ((b ∘ Fin.rev) ᵥ* powerSeriesToeplitz w ((A : PowerSeries CohField) * B.backward)) j) < 1 := by
    have hs' : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (S - j.val), PowerSeries.coeff ij.1
        B.backward * (if h : p ≤ ij.2 ∧ ij.2 ≤ S then
          B.window.proper ⟨ij.2 - p, by omega⟩ ⟨w, by omega⟩ else 0)) =
        coframeRow w (B.backward * windowSeries a) j := by
      rw [← hshift]
      refine Finset.sum_congr rfl fun ij _ => ?_
      split_ifs with h
      · have h' : p ≤ ij.2 ∧ ij.2 ≤ p + w := h
        simp only [dite_eq_left h']
        let k : J := ⟨ij.2 - p, by have hh := h'.2; omega⟩
        let r : Fin (S + 1) := ⟨ij.2 - p, by have hh := h'.2; omega⟩
        let c : Fin (S + 1) := ⟨w, by omega⟩
        have hk : f k = r := Fin.ext (hf k)
        have hc : f (Fin.last w) = c := Fin.ext ((hf (Fin.last w)).trans (Fin.val_last w))
        have he := haCol k
        rw [hk, hc] at he
        exact congrArg (fun x : CohField => PowerSeries.coeff ij.1 B.backward * x) he.symm
      · have h' : ¬ (p ≤ ij.2 ∧ ij.2 ≤ p + w) := h
        simp only [dite_eq_right h']
    rw [← hrow, ← hs']
    exact hPole
  change centralInfinity S
    (C.normalized (strideWindow hs i) (strideWindow hs j) -
      (I i j - (Pi.single (0 : J) (1 : CohField) : J → CohField) i *
        (((b ∘ Fin.rev) ᵥ* powerSeriesToeplitz w ((A : PowerSeries CohField) * B.backward)) j))) < 1
  rw [hQ]
  by_cases hi0 : i = 0
  · subst i
    rw [Fin.val_zero, ite_eq_left rfl, Pi.single_eq_same, one_mul]
    let u := χ⁻¹ * PowerSeries.coeff (S - j.val) (B.backward * (A : PowerSeries CohField))
    let v := ((b ∘ Fin.rev) ᵥ* powerSeriesToeplitz w ((A : PowerSeries CohField) * B.backward)) j
    change centralInfinity S (I 0 j - u - (I 0 j - v)) < 1
    rw [show I 0 j - u - (I 0 j - v) = -(u - v) by abel, Valuation.map_neg]
    exact hEarned
  · have hz : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
    rw [ite_eq_right hz, Pi.single_eq_of_ne hi0, zero_mul, sub_self, map_zero]
    exact zero_lt_one

end

end SkewRestorationBash
