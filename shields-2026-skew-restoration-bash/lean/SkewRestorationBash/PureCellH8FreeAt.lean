/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellH8StartAt
import SkewRestorationBash.Exit.CellsWindowRecognition
import SkewRestorationBash.Exit.CellsFreeCuts
import SkewRestorationBash.Exit.CellsThreeBandStatement
import SkewRestorationBash.Exit.CellsBoardLastColumn
import SkewRestorationBash.PureCellFirstHeadReturn
import SkewRestorationBash.PureCellHeadCaller

/-!
# The h8 calibration of a free read at a general grid

`original_first_free_h8_calibration` at the grid `g`: the free read's window is the normalized
inverse of a weak board (`free_window_board`) whose flags are the words of the read, so when those
words are the closed words of a native table the read is calibrated against the native model.  The
weak board of a free grid at any `g` already carries the words, so the cut-word bridge of grid one is
not needed.
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

noncomputable section

local notation "PS" => PowerSeries CohField
local notation "Seat" w => Fin (w + 1)

/-- Equality of the closed words of the selected native free table and the read at the grid `g`. -/
def H8FreeNativeWordsAt (D : Diagram) (g p : ℕ) {w : ℕ} (N : H8NativeRead w) : Prop :=
  ∃ bit : Bool, let W := if bit then N.one else N.zero
    ∀ i : Seat w, (i ∈ W.rows ↔ Xw D ((g * p + 0 + i.val : ℕ) : ℤ) = 1) ∧
      (i ∈ W.cols ↔ Yw D ((g * p + 0 + i.val : ℕ) : ℤ) = 1)

/-- **The calibration of a free read at a general grid.** -/
theorem original_free_h8_calibration_at {D : Diagram} {n g p w : ℕ}
    (hD : IsConnectedSkew D) (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hg1 : 1 ≤ g) (hp : 0 < p) (hfit : g * p + 0 + (w + 1) ≤ n + 1)
    (N O : H8NativeRead w) (T : PS) (c : CohField) (hc : c ∈ centralOtherRaws (p + w))
    (hgap : N.oneModel - N.zeroModel = c • h8CommonGap w T)
    (hGauge : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k =
      PowerSeries.coeff k (N.gauge : PS))
    (hf : FreeAt D p w g) (hWords : H8FreeNativeWordsAt D g p N) :
    FirstGridHeadCalibration (p + w) (cellStart (chartBeta D) (p + w) (g * p))
      ((wholePhysicalCoframeCap (cellProfile D).2 ht).normalized.submatrix
        (strideWindow (by omega : g * p + (w + 1) ≤ n + 1))
        (strideWindow (by omega : g * p + (w + 1) ≤ n + 1))) N.zeroModel
      (h8CommonStart N O T) (h8CommonGap w T) := by
  obtain ⟨W, hW, hQ⟩ := free_window_board hg1 hp hD ht hfit N.gauge hGauge hf
  obtain ⟨bit, hwNative⟩ := hWords
  let V := if bit then N.one else N.zero
  have hVrows : W.rows = V.rows :=
    Finset.ext (fun i => (hW i).1.trans ((hwNative i).1.symm))
  have hVcols : W.cols = V.cols :=
    Finset.ext (fun i => (hW i).2.trans ((hwNative i).2.symm))
  have hFlags : (W.rows = N.zero.rows ∧ W.cols = N.zero.cols) ∨
      (W.rows = N.one.rows ∧ W.cols = N.one.cols) := by
    cases bit
    · exact Or.inl ⟨hVrows, hVcols⟩
    · exact Or.inr ⟨hVrows, hVcols⟩
  have h := first_source_native_calibration N.zero N.one W (capSeriesGauge w N.gauge)
    (h8CommonStart N O T) (h8CommonGap w T) c hc hgap hFlags
  have hcount : cellStart (chartBeta D) (p + w) (g * p) = 0 := by
    classical
    have e : (g - 1) * p + p = g * p := by
      obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
      simp [Nat.succ_mul]
    have hn : ¬ PlacedPositiveComponent (chartBeta D) (g * p) (g * p + (p + w)) := by
      have := hf.1.2
      rwa [e] at this
    simp [cellStart, hn]
  have hhw : headWin ht p w g = (wholePhysicalCoframeCap (cellProfile D).2 ht).normalized.submatrix
      (strideWindow (by omega : g * p + (w + 1) ≤ n + 1))
      (strideWindow (by omega : g * p + (w + 1) ≤ n + 1)) := by
    unfold headWin
    exact cellsWin_pos ht hfit
  rw [hcount, ← hhw, hQ]
  exact h

/-- **A free head's window omits `h_S`, at any grid.**  `original_first_free_head_omits` at the grid
`g` (`a = (g - 1) p`).  The initial coefficients of the whole coframe, below the period, being low
letters is the hypothesis `hlow` (`whole_central_initial_coefficients_low` at the first grid's cut):
the gauge window `M` is made of them, and the board inverse omits `h_S` by
`head_embedded_raw_inverse_omits`. -/
theorem free_head_window_omits_at {D : Diagram} {n g p w : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hw : (g - 1) * p + p + (w + 1) ≤ n + 1) (hwp : w < p) (hf : FreeAt D p w g)
    (hlow : ∀ k < p, (wholePhysicalCoframeCap (cellProfile D).2 hTop).coefficients k ∈
      SkewCoframeRigidity.FixedCap.letterField p) :
    ∀ i j : Fin (w + 1),
      (wholePhysicalCoframeCap (cellProfile D).2 hTop).normalized
        (strideWindow hw i) (strideWindow hw j) ∈ centralOtherRaws (p + w) := by
  let P := (cellProfile D).2
  let C := wholePhysicalCoframeCap P hTop
  let a := (g - 1) * p
  obtain ⟨hf1, h₀, h₁⟩ := hf
  have hpS : p ≤ p + w := Nat.le_add_right p w
  obtain ⟨ha, hb, hQ⟩ := actual_free_head_projection hTop (by simpa only [a] using hw) hf1 h₀ h₁
  let legs := centralBandEmbeddings (wholeProperRows P hTop) (wholeProperCols P hTop) ha hb
  let B := embeddedNegativeInverse legs.1 legs.2
    ((physicalRawMatrix (w + 1)).submatrix legs.1 legs.2)⁻¹
  let M := (C.gauge : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField).submatrix
    (strideWindow hw) (strideWindow hw)
  have hM (i j : Fin (w + 1)) : M i j ∈ centralOtherRaws (p + w) := by
    change Shields.toeplitzLower C.coefficients (n + 1) (strideWindow hw i) (strideWindow hw j) ∈ _
    rw [Shields.toeplitzLower_apply]
    change (if a + p + j.val ≤ a + p + i.val then
      C.coefficients (a + p + i.val - (a + p + j.val)) else 0) ∈ _
    by_cases hij : j.val ≤ i.val
    · rw [ite_eq_left (Nat.add_le_add_left hij (a + p))]
      rw [show a + p + i.val - (a + p + j.val) = i.val - j.val by omega]
      apply Subfield.closure_mono _ (hlow _ (by have := i.isLt; omega))
      rintro _ ⟨l, hl, rfl⟩
      exact ⟨l, ne_of_lt ((show l < p from hl).trans_le hpS), rfl⟩
    · rw [ite_eq_right (show ¬ a + p + j.val ≤ a + p + i.val by omega)]
      exact (centralOtherRaws (p + w)).zero_mem
  have hB : ∀ i j, B i j ∈ centralOtherRaws (p + w) :=
    head_embedded_raw_inverse_omits (hwp.trans_le hpS) legs.1 legs.2
  have hregular (U : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ)
      (hU : (U : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) = M) (i j : Fin (w + 1)) :
      normalizedInverse U B i j ∈ centralOtherRaws (p + w) := by
    have hinv : M⁻¹ = (↑U⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) := by
      rw [← hU]
      exact Matrix.inv_eq_right_inv (Units.mul_inv U)
    change (((↑U⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) * B) *
      (U : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)) i j ∈ centralOtherRaws (p + w)
    have mul_omits (X Y : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
        (hX : ∀ i j, X i j ∈ centralOtherRaws (p + w)) (hY : ∀ i j, Y i j ∈ centralOtherRaws (p + w)) :
        ∀ i j, (X * Y) i j ∈ centralOtherRaws (p + w) := fun i j => by
      rw [Matrix.mul_apply]
      exact (centralOtherRaws (p + w)).sum_mem fun k _ =>
        (centralOtherRaws (p + w)).mul_mem (hX i k) (hY k j)
    rw [← hinv, hU]
    exact mul_omits _ _ (mul_omits _ _
      (subfield_inverse_entries (centralOtherRaws (p + w)) M hM) hB) hM i j
  intro i j
  have he := congrArg (fun A : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField => A i j) hQ
  change C.normalized (strideWindow hw i) (strideWindow hw j) = _ at he
  rw [he]
  apply hregular _ _ i j
  rfl


/-- **The singly-free head return at the grid `g`.**  `original_first_single_free_native_flags` with
the first-grid cut and window replaced by the free window of the grid `g` (`free_window_board`):
the mate's head is free, the opposite mate read starts, and the calibrations of the opposite read and
of the source pair against a common native stencil give the words of the free head as those of one of
the two native free tables.  The conclusion is `CellsHeadWordsAt`-shaped: the closed words of the head
equal the rows and columns of `A` or of `B`. -/
theorem single_free_head_words_at {F H : Diagram} {n g p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hg1 : 1 ≤ g) (hp : 0 < p) (hwp : w < p) (hfit : g * p + 0 + (w + 1) ≤ n + 1)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hfH : FreeAt H p w g)
    (hcount : cellStart (chartBeta H) (p + w) (g * p) + cellStart (chartBeta (rotate H)) (p + w) (g * p) =
      cellStart (chartBeta F) (p + w) (g * p) + cellStart (chartBeta (rotate F)) (p + w) (g * p))
    (A B : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (gs : (PowerSeries CohField)ˣ)
    (hgs : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (gs : PS))
    (hlow : ∀ k < p, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k ∈
      SkewCoframeRigidity.FixedCap.letterField p)
    (N₁ T V : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (c : CohField) (hc : c ≠ 0)
    (hgap : normalizedInverse (capSeriesGauge w gs) B.physicalInverse -
      normalizedInverse (capSeriesGauge w gs) A.physicalInverse = c • V)
    (hN₀ : ∀ i j, normalizedInverse (capSeriesGauge w gs) A.physicalInverse i j ∈
      centralOtherRaws (p + w))
    (hV : ∀ i j, V i j ∈ centralOtherRaws (p + w))
    (hModelOpp : FirstGridHeadCalibration (p + w) (cellStart (chartBeta (rotate H)) (p + w) (g * p))
      ((wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).normalized.submatrix
        (strideWindow (by omega : g * p + (w + 1) ≤ n + 1))
        (strideWindow (by omega : g * p + (w + 1) ≤ n + 1))) N₁ T V)
    (hModelF : FirstGridHeadCalibration (p + w) (cellStart (chartBeta F) (p + w) (g * p))
      ((wholePhysicalCoframeCap (cellProfile F).2 hFT).normalized.submatrix
        (strideWindow (by omega : g * p + (w + 1) ≤ n + 1))
        (strideWindow (by omega : g * p + (w + 1) ≤ n + 1)))
      (normalizedInverse (capSeriesGauge w gs) A.physicalInverse) T V)
    (hModelFr : FirstGridHeadCalibration (p + w) (cellStart (chartBeta (rotate F)) (p + w) (g * p))
      ((wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT).normalized.submatrix
        (strideWindow (by omega : g * p + (w + 1) ≤ n + 1))
        (strideWindow (by omega : g * p + (w + 1) ≤ n + 1))) N₁ T V) :
    (∀ i : Fin (w + 1), (i ∈ A.rows ↔ Xw H ((g * p + 0 + i.val : ℕ) : ℤ) = 1) ∧
      (i ∈ A.cols ↔ Yw H ((g * p + 0 + i.val : ℕ) : ℤ) = 1)) ∨
    (∀ i : Fin (w + 1), (i ∈ B.rows ↔ Xw H ((g * p + 0 + i.val : ℕ) : ℤ) = 1) ∧
      (i ∈ B.cols ↔ Yw H ((g * p + 0 + i.val : ℕ) : ℤ) = 1)) := by
  have hw : g * p + (w + 1) ≤ n + 1 := by omega
  obtain ⟨W, hW, hQ⟩ := free_window_board hg1 hp hH hHT hfit gs hgs hfH
  let G := capSeriesGauge w gs
  let CH := wholePhysicalCoframeCap (cellProfile H).2 hHT
  let CR := wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT
  let CF := wholePhysicalCoframeCap (cellProfile F).2 hFT
  let CG := wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT
  let Q := CH.normalized.submatrix (strideWindow hw) (strideWindow hw)
  let U := CR.normalized.submatrix (strideWindow hw) (strideWindow hw)
  let F₀ := CF.normalized.submatrix (strideWindow hw) (strideWindow hw)
  let F₁ := CG.normalized.submatrix (strideWindow hw) (strideWindow hw)
  let N₀ := normalizedInverse G A.physicalInverse
  have hQW : Q = normalizedInverse G W.physicalInverse := by
    have hhw : headWin hHT p w g = Q := by
      unfold headWin
      exact cellsWin_pos hHT hfit
    rw [← hhw]; exact hQ
  have hpair : Q + U = F₀ + F₁ :=
    original_head_diagonal_pair hF hH hwhole hw hFT hFrT hHT hHrT
  let m : CohField := cellStart (chartBeta (rotate H)) (p + w) (g * p)
  let m₀ : CohField := cellStart (chartBeta F) (p + w) (g * p)
  let m₁ : CohField := cellStart (chartBeta (rotate F)) (p + w) (g * p)
  have hhcount : m = m₀ + m₁ := by
    classical
    have e : (g - 1) * p + p = g * p := by
      obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
      simp [Nat.succ_mul]
    have hz : cellStart (chartBeta H) (p + w) (g * p) = 0 := by
      have hn : ¬ PlacedPositiveComponent (chartBeta H) (g * p) (g * p + (p + w)) := by
        have := hfH.1.2
        rwa [e] at this
      simp [cellStart, hn]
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
        centralOtherRaws (p + w) := by
    let K := centralOtherRaws (p + w)
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hw' : (g - 1) * p + p + (w + 1) ≤ n + 1 := by
      have e : (g - 1) * p + p = g * p := by
        obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
        simp [Nat.succ_mul]
      omega
    have hlow' := free_head_window_omits_at hHT hw' hwp hfH hlow i j
    have e2 : strideWindow hw' = strideWindow hw := by
      funext i
      apply Fin.ext
      obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
      change (k + 1 - 1) * p + p + i.val = (k + 1) * p + i.val
      simp [Nat.succ_mul]
    rw [e2] at hlow'
    change Q i j ∈ K at hlow'
    rw [hQW] at hlow'
    exact K.sub_mem hlow' (K.add_mem (hN₀ i j) (K.mul_mem
      (K.sub_mem (K.add_mem ht₀ ht₁) ht) (hV i j)))
  have hn := single_free_head_flags_of_regular_pair A B W G U F₀ F₁ N₁ T V E E₀ E₁
    c m m₀ m₁ t t₀ t₁ hc hgap (hQW ▸ hpair) hhcount
    (by dsimp only [E]; abel) (by dsimp only [E₀]; abel) (by dsimp only [E₁]; abel)
    hE hE₀ hE₁ hlo
  rcases hn with ⟨hr, hcl⟩ | ⟨hr, hcl⟩
  · left
    intro i
    exact ⟨(Finset.ext_iff.mp hr i).symm.trans (hW i).1, (Finset.ext_iff.mp hcl i).symm.trans (hW i).2⟩
  · right
    intro i
    exact ⟨(Finset.ext_iff.mp hr i).symm.trans (hW i).1, (Finset.ext_iff.mp hcl i).symm.trans (hW i).2⟩

end

end SkewRestorationBash
