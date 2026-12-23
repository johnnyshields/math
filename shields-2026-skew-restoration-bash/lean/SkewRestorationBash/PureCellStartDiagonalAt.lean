/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellStartPoleShape

/-!
# The complete starting diagonal at a general grid

`actual_first_full_start_diagonal` with the start position `q` separated from the period `p`.  The
affine shape of the whole coframe, which at grid one is derived from the start's own child, is the
hypothesis `hshape`; it is the first grid's column of the direction.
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
theorem actual_start_diagonal_at_b {D : Diagram} {n q p w : ℕ}
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < p) (hwp : w < p)
    (hw : q + (p + w + 1) ≤ n + 1) (hs : q + (w + 1) ≤ n + 1)
    {T : PowerSeries CohField} {χ : CohField}
    (B : ActualGridCell (l := w + 1) (p := p) (q := q) (S := p + w) hw
      (wholePhysicalCoframeCap (cellProfile D).2 ht) T χ)
    (γ : CohField) (hχ : χ = cohLetters (p + w) + γ) (hχ₀ : χ ≠ 0)
    (hγ : γ ∈ centralOtherRaws (p + w))
    (hproper : ∀ i j, i.val ≤ w → B.window.proper i j ∈ centralOtherRaws (p + w))
    (hnum : ∀ i j, coframeTensor (p + w) B.forward B.backward i j ∈ centralOtherRaws (p + w))
    (hL : ∀ k ≤ p + w, PowerSeries.coeff k B.backward ∈ centralOtherRaws (p + w))
    (b : Fin (w + 1) → CohField)
    (hbK : ∀ i, ((capSeriesGauge w (physicalHeadGaugeSeries
      (wholePhysicalCoframeCap (cellProfile D).2 ht)) : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
        *ᵥ b) i ∈ centralOtherRaws (p + w))
    (hshape : ∀ k ≤ p + w, ∃ x e : CohField, x ∈ centralOtherRaws (p + w) ∧
      e ∈ centralOtherRaws (p + w) ∧
      (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k = x + χ *
        (if h : p ≤ k ∧ k ≤ p + w then
          ((capSeriesGauge w (physicalHeadGaugeSeries
            (wholePhysicalCoframeCap (cellProfile D).2 ht)) :
              Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ b) ⟨k - p, by omega⟩ else 0) +
        χ⁻¹ * e) :
    let C := wholePhysicalCoframeCap (cellProfile D).2 ht
    let A := physicalHeadGaugeSeries C
    let f : Fin (w + 1) → Fin (p + w + 1) :=
      strideWindow (by omega : 0 + (w + 1) ≤ p + w + 1)
    let I := normalizedInverse (capSeriesGauge w A) (B.window.proper.submatrix f f)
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
  have hf (i : J) : (f i).val = i.val := Nat.zero_add _
  have hpos (i : J) : strideWindow hw (f i) = strideWindow hs i := by
    apply Fin.ext
    change q + (f i).val = q + i.val
    rw [hf]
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
  have hPole := (start_pole_row_regular_of_shape (n := n) (w := w) (S := p + w) C χ γ hχ hχ₀ hγ
    B.backward (fun k => if h : p ≤ k ∧ k ≤ p + w then
      ((G : Matrix J J CohField) *ᵥ b) ⟨k - p, by omega⟩ else 0)
    hL (fun k hk => by
      split_ifs with h
      · exact hbK _
      · exact Subfield.zero_mem _) hshape j).2
  have hshift := first_start_shifted_slope (p := p) B.backward ((G : Matrix J J CohField) *ᵥ b) j
  have hrow := first_start_normalized_input_row (w := w) (A : PowerSeries CohField) B.backward b
  change coframeRow w (B.backward * windowSeries ((G : Matrix J J CohField) *ᵥ b)) = _ at hrow
  have hEarned :
      centralInfinity S (χ⁻¹ * PowerSeries.coeff (S - j.val)
        (B.backward * (A : PowerSeries CohField)) -
        ((b ∘ Fin.rev) ᵥ* powerSeriesToeplitz w ((A : PowerSeries CohField) * B.backward)) j) < 1 := by
    have hs' : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (S - j.val), PowerSeries.coeff ij.1
        B.backward * (if h : p ≤ ij.2 ∧ ij.2 ≤ S then
          ((G : Matrix J J CohField) *ᵥ b) ⟨ij.2 - p, by omega⟩ else 0)) =
        coframeRow w (B.backward * windowSeries ((G : Matrix J J CohField) *ᵥ b)) j := hshift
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


/-- The grid-one form: the first grid's column is the start's own proper column. -/
theorem actual_start_diagonal_at {D : Diagram} {n q p w : ℕ}
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < p) (hwp : w < p)
    (hw : q + (p + w + 1) ≤ n + 1) (hs : q + (w + 1) ≤ n + 1)
    {T : PowerSeries CohField} {χ : CohField}
    (B : ActualGridCell (l := w + 1) (p := p) (q := q) (S := p + w) hw
      (wholePhysicalCoframeCap (cellProfile D).2 ht) T χ)
    (γ : CohField) (hχ : χ = cohLetters (p + w) + γ) (hχ₀ : χ ≠ 0)
    (hγ : γ ∈ centralOtherRaws (p + w))
    (hproper : ∀ i j, i.val ≤ w → B.window.proper i j ∈ centralOtherRaws (p + w))
    (hnum : ∀ i j, coframeTensor (p + w) B.forward B.backward i j ∈ centralOtherRaws (p + w))
    (hL : ∀ k ≤ p + w, PowerSeries.coeff k B.backward ∈ centralOtherRaws (p + w))
    (hshape : ∀ k ≤ p + w, ∃ x e : CohField, x ∈ centralOtherRaws (p + w) ∧
      e ∈ centralOtherRaws (p + w) ∧
      (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k = x + χ *
        (if h : p ≤ k ∧ k ≤ p + w then B.window.proper ⟨k - p, by omega⟩ ⟨w, by omega⟩ else 0) +
        χ⁻¹ * e) :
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
  intro C A f I b v Q model
  have hf (i : Fin (w + 1)) : (f i).val = i.val := Nat.zero_add _
  have he : ((capSeriesGauge w A : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)) *ᵥ
      (Pi.single (Fin.last w) (1 : CohField) : Fin (w + 1) → CohField) =
      Pi.single (Fin.last w) (1 : CohField) := by
    apply high_short_gauge_last_basis A
    change PowerSeries.coeff 0 (PowerSeries.mk C.coefficients) = 1
    rw [PowerSeries.coeff_mk]
    exact embedded_creation_coefficient_zero C.rowEmbedding C.colEmbedding C.inverse
      C.colEmbedding_ne_zero
  have hba : ((capSeriesGauge w A : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)) *ᵥ b =
      (B.window.proper.submatrix f f) *ᵥ
        (Pi.single (Fin.last w) (1 : CohField) : Fin (w + 1) → CohField) := by
    change (capSeriesGauge w A : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
      (normalizedInverse (capSeriesGauge w A) (B.window.proper.submatrix f f) *ᵥ
        (Pi.single (Fin.last w) (1 : CohField) : Fin (w + 1) → CohField)) = _
    rw [normalizedInverse, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he,
      Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have hcol (k : Fin (w + 1)) : ((capSeriesGauge w A : Matrix (Fin (w + 1)) (Fin (w + 1))
      CohField) *ᵥ b) k = B.window.proper (f k) (f (Fin.last w)) := by
    rw [hba, Matrix.mulVec_single_one]
    rfl
  refine actual_start_diagonal_at_b ht hp hwp hw hs B γ hχ hχ₀ hγ hproper hnum hL b
    (fun i => by rw [hcol]; exact hproper _ _ (by rw [hf]; exact Nat.le_of_lt_succ i.isLt))
    (fun k hk => ?_)
  obtain ⟨x, e, hx, he', hsh⟩ := hshape k hk
  refine ⟨x, e, hx, he', ?_⟩
  rw [hsh]
  by_cases h : p ≤ k ∧ k ≤ p + w
  · simp only [dite_eq_left h]
    have e1 : f ⟨k - p, by omega⟩ = ⟨k - p, by omega⟩ := Fin.ext (hf _)
    have e2 : f (Fin.last w) = ⟨w, by omega⟩ := Fin.ext (by rw [hf]; rfl)
    rw [hcol, e1, e2]
  · simp only [dite_eq_right h]

end

end SkewRestorationBash
