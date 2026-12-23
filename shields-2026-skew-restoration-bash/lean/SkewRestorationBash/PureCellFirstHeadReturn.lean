/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellHeadWords

/-!
# Pairing the original first free head

At grid one there is no preceding full child, in either directed reading.
A nonfree direction is therefore a genuine start. The vacated direction's
whole projection omits the selected physical Schur raw. The original paired
sum and start count can be combined in that same field after retaining the
strictly decaying errors of the directed high blocks.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewGluing (Diagram IsConnectedSkew rotate cellProfile cellSchur)
open SkewCoframeRigidity.Coframe (CohField)
open SkewCoframeRigidity.FixedCap (letterField)

noncomputable section

open scoped Classical in
private theorem first_cell_start_count {D : Diagram} {p S : ℕ} :
    cellStart (chartBeta D) S p = if IsFreeGridHead D 0 p S then 0 else 1 := by
  classical
  by_cases hf : IsFreeGridHead D 0 p S
  · have hn : ¬ PlacedPositiveComponent (chartBeta D) p (p + S) := by
      simpa only [Nat.zero_add] using hf.2
    simp [cellStart, hf, hn]
  · have hp := first_single_free_other_starts hf
    simp [cellStart, hf, hp]

/-- A first singly free reflected pair has a genuine full start in the
opposite direction, and exactly one source start. There is no ending case
in any of these four first-grid calibrations. -/
theorem original_first_single_free_source_split {F H : Diagram} {p S : ℕ}
    (hf : IsFreeGridHead H 0 p S) (hr : ¬ IsFreeGridHead (rotate H) 0 p S)
    (hcount : cellStart (chartBeta H) S p + cellStart (chartBeta (rotate H)) S p =
      cellStart (chartBeta F) S p + cellStart (chartBeta (rotate F)) S p) :
    PlacedPositiveComponent (chartBeta (rotate H)) p (p + S) ∧
      ((IsFreeGridHead F 0 p S ∧ PlacedPositiveComponent (chartBeta (rotate F)) p (p + S)) ∨
       (PlacedPositiveComponent (chartBeta F) p (p + S) ∧ IsFreeGridHead (rotate F) 0 p S)) := by
  refine ⟨first_single_free_other_starts hr, ?_⟩
  simp only [first_cell_start_count, ite_eq_left hf, ite_eq_right hr, Nat.zero_add] at hcount
  by_cases ha : IsFreeGridHead F 0 p S
  · left
    exact ⟨ha, first_single_free_other_starts fun hb => by simp [ha, hb] at hcount⟩
  · right
    refine ⟨first_single_free_other_starts ha, ?_⟩
    by_contra hb
    simp [ha, hb] at hcount

private theorem first_head_low_omits {p S : ℕ} (hpS : p ≤ S) {z : CohField}
    (hz : z ∈ letterField p) : z ∈ centralOtherRaws S := by
  apply Subfield.closure_mono _ hz
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨j, ne_of_lt (hj.trans_le hpS), rfl⟩

theorem head_raw_entry_omits {S w : ℕ} (hw : w < S) (i j : Fin (w + 1)) :
    physicalRawMatrix (w + 1) i j ∈ centralOtherRaws S := by
  rw [physicalRawMatrix, Shields.toeplitzLower_apply]
  split_ifs
  · rw [physicalLetters]
    split_ifs
    · exact (centralOtherRaws S).one_mem
    · apply Subfield.subset_closure
      refine ⟨(i.val - j.val : ℕ), ?_, rfl⟩
      have hi : i.val ≤ w := Nat.le_of_lt_succ i.isLt
      exact ne_of_lt ((Nat.sub_le i.val j.val).trans_lt (hi.trans_lt hw))
  · exact (centralOtherRaws S).zero_mem

theorem head_embedded_raw_inverse_omits {J : Type*} [Fintype J] [DecidableEq J]
    {w S : ℕ} (hwS : w < S) (r c : J ↪ Fin (w + 1)) (i j : Fin (w + 1)) :
    embeddedNegativeInverse r c ((physicalRawMatrix (w + 1)).submatrix r c)⁻¹ i j ∈
      centralOtherRaws S := by
  let K := centralOtherRaws S
  let B := (physicalRawMatrix (w + 1)).submatrix r c
  by_cases hi : i ∈ Set.range c
  · by_cases hj : j ∈ Set.range r
    · obtain ⟨a, rfl⟩ := hi
      obtain ⟨b, rfl⟩ := hj
      rw [embedded_entry_at_flags]
      exact K.neg_mem (subfield_inverse_entries K B (fun α β => head_raw_entry_omits hwS _ _) a b)
    · rw [embedded_entry_zero r c B⁻¹ _ _ (Or.inr hj)]
      exact K.zero_mem
  · rw [embedded_entry_zero r c B⁻¹ _ _ (Or.inl hi)]
    exact K.zero_mem

private theorem head_matrix_mul_omits {w S : ℕ} (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hA : ∀ i j, A i j ∈ centralOtherRaws S) (hB : ∀ i j, B i j ∈ centralOtherRaws S) :
    ∀ i j, (A * B) i j ∈ centralOtherRaws S := by
  intro i j
  rw [Matrix.mul_apply]
  exact (centralOtherRaws S).sum_mem fun k _ => (centralOtherRaws S).mul_mem (hA i k) (hB k j)

private theorem first_head_zero_origin_window {N p w : ℕ}
    (ha : 0 + p + (w + 1) ≤ N) (hb : p + (w + 1) ≤ N) :
    strideWindow ha = strideWindow hb := by
  funext i
  apply Fin.ext
  change 0 + p + i.val = p + i.val
  rw [Nat.zero_add]

set_option maxHeartbeats 850000 in
-- The complete translated weak flag square and both restricted unit multipliers share a width.
/-- The complete original free first-head operator lives in the field omitting
`h_S`. This is an exact coefficient ceiling, not a residue-field surrogate. -/
theorem original_first_free_head_omits {D : Diagram} {n p w S : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hw : p + (w + 1) ≤ n + 1)
    (hwp : w < p) (hpS : p ≤ S) (hf : IsFreeGridHead D 0 p S)
    (h₀ : GridBoundaryReturn D 0 S p) (h₁ : GridBoundaryReturn D p S (w + 1)) :
    ∀ i j : Fin (w + 1),
      (wholePhysicalCoframeCap (cellProfile D).2 hTop).normalized
        (strideWindow hw i) (strideWindow hw j) ∈ centralOtherRaws S := by
  let P := (cellProfile D).2
  let C := wholePhysicalCoframeCap P hTop
  have hwa : 0 + p + (w + 1) ≤ n + 1 := by simpa only [Nat.zero_add] using hw
  have h₁' : GridBoundaryReturn D (0 + p) S (w + 1) := by simpa only [Nat.zero_add] using h₁
  obtain ⟨hl, _, _⟩ := free_head_both_true_cuts hf h₀ h₁'
  have hp0 : HasPhysicalSquareCutBefore D p := by simpa only [Nat.zero_add] using hl
  have hlow := whole_central_initial_coefficients_low hTop hp0
  obtain ⟨ha, hb, hQ⟩ := actual_free_head_projection hTop hwa hf h₀ h₁'
  let legs := centralBandEmbeddings (wholeProperRows P hTop) (wholeProperCols P hTop) ha hb
  let B := embeddedNegativeInverse legs.1 legs.2
    ((physicalRawMatrix (w + 1)).submatrix legs.1 legs.2)⁻¹
  let M := (C.gauge : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField).submatrix
    (strideWindow hw) (strideWindow hw)
  have hM (i j : Fin (w + 1)) : M i j ∈ centralOtherRaws S := by
    change Shields.toeplitzLower C.coefficients (n + 1) (strideWindow hw i) (strideWindow hw j) ∈ _
    rw [Shields.toeplitzLower_apply]
    change (if p + j.val ≤ p + i.val then C.coefficients (p + i.val - (p + j.val)) else 0) ∈ _
    by_cases hij : j.val ≤ i.val
    · rw [ite_eq_left (Nat.add_le_add_left hij p)]
      change C.coefficients (p + i.val - (p + j.val)) ∈ _
      rw [show p + i.val - (p + j.val) = i.val - j.val by omega]
      exact first_head_low_omits hpS (hlow _ (by have := i.isLt; omega))
    · rw [ite_eq_right (show ¬ p + j.val ≤ p + i.val by omega)]
      exact (centralOtherRaws S).zero_mem
  have hB : ∀ i j, B i j ∈ centralOtherRaws S := head_embedded_raw_inverse_omits
    (hwp.trans_le hpS) legs.1 legs.2
  have hregular (U : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ)
      (hU : (U : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) = M) (i j : Fin (w + 1)) :
      normalizedInverse U B i j ∈ centralOtherRaws S := by
    have hinv : M⁻¹ = (↑U⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) := by
      rw [← hU]
      exact Matrix.inv_eq_right_inv (Units.mul_inv U)
    change (((↑U⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) * B) *
      (U : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)) i j ∈ centralOtherRaws S
    rw [← hinv, hU]
    exact head_matrix_mul_omits _ _ (head_matrix_mul_omits _ _
      (subfield_inverse_entries (centralOtherRaws S) M hM) hB) hM i j
  intro i j
  change _ = normalizedInverse _ B at hQ
  have heq := first_head_zero_origin_window hwa hw
  rw [heq] at hQ
  have he := congrArg (fun A : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField => A i j) hQ
  change C.normalized (strideWindow hw i) (strideWindow hw j) = _ at he
  rw [he]
  apply hregular _ _ i j
  change (C.gauge : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField).submatrix
    (strideWindow hwa) (strideWindow hwa) = M
  rw [heq]

section FirstReturn

variable {w : ℕ}
local notation "Mat" => Matrix (Fin (w + 1)) (Fin (w + 1)) CohField

/-- One directed first-grid calibration, with its actual number of starts
and its entire error. A free source read has zero start count and can take
zero error. A high read must pay the strict error for the complete head. -/
def FirstGridHeadCalibration (S count : ℕ) (Q N T V : Mat) : Prop :=
  ∃ t : CohField, t ∈ centralOtherRaws S ∧
    ∀ i j, centralInfinity S ((Q - (N + (count : CohField) • T + t • V)) i j) < 1

set_option maxHeartbeats 1350000 in
-- The four unchanged-parent profiles are compared in one physical head window.
/-- Original first singly-free same-parent consumer. The native directional
calibrations are provided for the source and the one opposite actual read;
source direction order is immaterial. The resulting flags belong to the
actually cut first head, not to a residue copy or a separately chosen board. -/
theorem original_first_single_free_native_flags {F H : Diagram} {n p S : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hw : p + (w + 1) ≤ n + 1) (hwp : w < p) (hpS : p ≤ S)
    (hFtop : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrtop : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHtop : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrtop : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hf : IsFreeGridHead H 0 p S) (hr : ¬ IsFreeGridHead (rotate H) 0 p S)
    (h₀ : GridBoundaryReturn H 0 S p) (h₁ : GridBoundaryReturn H p S (w + 1))
    (hcount : cellStart (chartBeta H) S p + cellStart (chartBeta (rotate H)) S p =
      cellStart (chartBeta F) S p + cellStart (chartBeta (rotate F)) S p)
    (A B : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (G : Matˣ) (N₁ T V : Mat)
    (hG : (G : Mat) =
      ((wholePhysicalCoframeCap (cellProfile H).2 hHtop).gauge :
        Matrix (Fin (n + 1)) (Fin (n + 1)) CohField).submatrix (strideWindow hw) (strideWindow hw))
    (c : CohField) (hc : c ≠ 0)
    (hgap : normalizedInverse G B.physicalInverse - normalizedInverse G A.physicalInverse =
      c • V)
    (hN₀ : ∀ i j, normalizedInverse G A.physicalInverse i j ∈ centralOtherRaws S)
    (hV : ∀ i j, V i j ∈ centralOtherRaws S)
    (hModelOpp : FirstGridHeadCalibration S (cellStart (chartBeta (rotate H)) S p)
      ((wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrtop).normalized.submatrix
        (strideWindow hw) (strideWindow hw)) N₁ T V)
    (hModelF : FirstGridHeadCalibration S (cellStart (chartBeta F) S p)
      ((wholePhysicalCoframeCap (cellProfile F).2 hFtop).normalized.submatrix
        (strideWindow hw) (strideWindow hw)) (normalizedInverse G A.physicalInverse) T V)
    (hModelFr : FirstGridHeadCalibration S (cellStart (chartBeta (rotate F)) S p)
      ((wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrtop).normalized.submatrix
        (strideWindow hw) (strideWindow hw)) N₁ T V) :
    let r := wholeProperRows (cellProfile H).2 hHtop
    let cols := wholeProperCols (cellProfile H).2 hHtop
    ∃ (ha : HasSquareCutBefore (fun i => (r i).val) (fun i => (cols i).val) (0 + p))
      (hb : HasSquareCutBefore (fun i => (r i).val) (fun i => (cols i).val) (0 + p + (w + 1))),
      let legs := centralBandEmbeddings r cols ha hb
      (Finset.univ.map legs.1 = A.rows ∧ Finset.univ.map legs.2 = A.cols) ∨
        (Finset.univ.map legs.1 = B.rows ∧ Finset.univ.map legs.2 = B.cols) := by
  let CH := wholePhysicalCoframeCap (cellProfile H).2 hHtop
  let CR := wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrtop
  let CF := wholePhysicalCoframeCap (cellProfile F).2 hFtop
  let CG := wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrtop
  let Q := CH.normalized.submatrix (strideWindow hw) (strideWindow hw)
  let U := CR.normalized.submatrix (strideWindow hw) (strideWindow hw)
  let F₀ := CF.normalized.submatrix (strideWindow hw) (strideWindow hw)
  let F₁ := CG.normalized.submatrix (strideWindow hw) (strideWindow hw)
  let N₀ := normalizedInverse G A.physicalInverse
  have hwa : 0 + p + (w + 1) ≤ n + 1 := by simpa only [Nat.zero_add] using hw
  have h₁a : GridBoundaryReturn H (0 + p) S (w + 1) := by simpa only [Nat.zero_add] using h₁
  obtain ⟨ha, hb, W, G', hrows, hcols, hG', hQ'⟩ :=
    original_free_head_weak_board hHtop hwa hf h₀ h₁a
  have heq := first_head_zero_origin_window hwa hw
  rw [heq] at hG' hQ'
  have heG : G' = G := by
    apply Units.ext
    exact hG'.trans hG.symm
  have hQ : Q = normalizedInverse G W.physicalInverse := by
    rw [← heG]
    exact hQ'
  have hpair : Q + U = F₀ + F₁ :=
    original_head_diagonal_pair hF hH hwhole hw hFtop hFrtop hHtop hHrtop
  let m : CohField := cellStart (chartBeta (rotate H)) S p
  let m₀ : CohField := cellStart (chartBeta F) S p
  let m₁ : CohField := cellStart (chartBeta (rotate F)) S p
  have hhcount : m = m₀ + m₁ := by
    have hz : cellStart (chartBeta H) S p = 0 := by
      rw [first_cell_start_count, ite_eq_left hf]
    rw [hz, Nat.zero_add] at hcount
    dsimp only [m, m₀, m₁]
    exact_mod_cast hcount
  obtain ⟨t, ht, hE⟩ := hModelOpp
  obtain ⟨t₀, ht₀, hE₀⟩ := hModelF
  obtain ⟨t₁, ht₁, hE₁⟩ := hModelFr
  let E := U - (N₁ + m • T + t • V)
  let E₀ := F₀ - (N₀ + m₀ • T + t₀ • V)
  let E₁ := F₁ - (N₁ + m₁ • T + t₁ • V)
  have hlo (i j : Fin (w + 1)) :
      (normalizedInverse G W.physicalInverse - (N₀ + (t₀ + t₁ - t) • V)) i j ∈
        centralOtherRaws S := by
    let K := centralOtherRaws S
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hlow := original_first_free_head_omits hHtop hw hwp hpS hf h₀ h₁ i j
    change Q i j ∈ K at hlow
    rw [hQ] at hlow
    exact K.sub_mem hlow (K.add_mem (hN₀ i j) (K.mul_mem
      (K.sub_mem (K.add_mem ht₀ ht₁) ht) (hV i j)))
  have hn := single_free_head_flags_of_regular_pair A B W G U F₀ F₁ N₁ T V E E₀ E₁
    c m m₀ m₁ t t₀ t₁ hc hgap (hQ ▸ hpair) hhcount
    (by dsimp only [E]; abel) (by dsimp only [E₀]; abel) (by dsimp only [E₁]; abel)
    hE hE₀ hE₁ hlo
  refine ⟨ha, hb, ?_⟩
  simpa only [← hrows, ← hcols] using hn

end FirstReturn

end

end SkewRestorationBash
