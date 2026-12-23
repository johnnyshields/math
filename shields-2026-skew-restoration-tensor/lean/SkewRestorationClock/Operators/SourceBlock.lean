/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/SourceBlock.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.KBlockSupport
import SkewRestorationClock.Operators.SpanHeadAbs
import SkewRestorationClock.Operators.ChiValue

/-!
# The principal `𝒦`-block of a source head is regular off the corner

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): "On the source the residue is `e e_w^t`, by subtracting the other
neutral choice, regular there."

With the inclusions of `lem:include` between the window `a` and the initial window for the board `L`,
and between the reflected window `a'` and the initial window for the board `antiT L`, the block
`kOp (blk L a a) U U'` agrees with the initial block outside the first row and with the terminal
block outside the last column, and both of those are regular at the pole (their selections omit
column `0`).  Hence it is regular outside the corner `(0, w)` (`kblock_regular_off_corner`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon

/-- Regularity of the multipliers and of the initial block of a board omitting column `0`. -/
theorem initial_regular {m w : ℕ} (hw0 : 0 < w) (hwm : w + 1 ≤ m + 1)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hc0 : IsCut L (w + 1)) (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨w, hw0⟩ c p) :
    (∀ k ≤ w, Regular (ι (coeff k (unitU m L jtSeries)))) ∧
      (∀ i j, Regular (ι (blk L 0 0 (w + 1) i j))) := by
  have hcut0 : IsCut L (0 + (w + 1)) := by rw [zero_add]; exact hc0
  have hL₀ := isPaddedInverse_blk hL (a := 0) (w := w) (by omega)
    (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) hcut0
  have h0₀ : (0 : Fin (w + 1)) ∉ (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C) := by
    intro hmem
    have := (Finset.mem_filter.mp hmem).2
    exact h0 (by simpa [winEmb] using this)
  have hLreg := paddedInv_regular_window hw0 ι c hι hL₀ h0₀
  have hagree := unitU_blk_agree (H := jtSeries) L (w := w) hwm hc0
  have hjt : ∀ j : ℕ, Regular (ι (coeff j jtSeries)) := regular_jt_coeff ι _ c hι
  refine ⟨fun k hk => ?_, hLreg⟩
  rw [hagree k hk]
  exact regular_unitU ι _ jtSeries hLreg (fun j => hjt j) k (by omega)

/-- `K` is regular when its block and the multipliers are. -/
theorem kOp_regular {w : ℕ} (ι : LambdaField →+* LaurentSeries KK)
    (B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (U U' : PowerSeries LambdaField)
    (hU : ∀ n ≤ w, Regular (ι (coeff n U⁻¹))) (hU' : ∀ n ≤ w, Regular (ι (coeff n U'⁻¹)))
    (hB : ∀ i j, Regular (ι (B i j))) (i j : Fin (w + 1)) : Regular (ι (kOp B U U' i j)) := by
  unfold kOp
  exact regular_matrix_mul ι _ _ (regular_matrix_mul ι _ _
    (regular_mulMat_entries (N := w) ι _ hU) hB) (regular_mulMat_entries (N := w) ι _ hU') i j

/-- **The principal `𝒦`-block of a source head is regular off the corner `(0, w)`.** -/
theorem kblock_regular_off_corner {m w a a' : ℕ} (hw0 : 0 < w) (ha : a + (w + 1) + a' = m + 1)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I C' I' : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hL' : IsPaddedInverse (mulMat m jtSeries) (antiT L) C' I')
    (h0 : (0 : Fin (m + 1)) ∉ C) (h0' : (0 : Fin (m + 1)) ∉ C')
    (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) (hc0 : IsCut L (w + 1))
    (hc0' : IsCut (antiT L) (w + 1))
    (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨w, hw0⟩ c p)
    (hIp : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I) ⊆
      Finset.univ.filter fun j => winEmb a w (by omega) j ∈ I)
    (hCp : (Finset.univ.filter fun j => winEmb a w (by omega) j ∈ C) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C))
    (hIm : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I') ⊆
      Finset.univ.filter fun j => winEmb a' w (by omega) j ∈ I')
    (hCm : (Finset.univ.filter fun j => winEmb a' w (by omega) j ∈ C') ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C')) :
    ∀ i j : Fin (w + 1), (i ≠ 0 ∨ j ≠ Fin.last w) →
      Regular (ι (kOp (blk L a a (w + 1)) (unitU m L jtSeries) (unitU m (antiT L) jtSeries) i j)) := by
  have hwm : w + 1 ≤ m + 1 := by omega
  obtain ⟨hU, hB0⟩ := initial_regular hw0 hwm hL h0 hc0 ι c hι
  obtain ⟨hU', hB0'⟩ := initial_regular hw0 hwm hL' h0' hc0' ι c hι
  have hUc : constantCoeff (unitU m L jtSeries) = 1 := constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)
  have hUc' : constantCoeff (unitU m (antiT L) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')
  have hUi := regular_inv_coeff_le ι _ hUc w hU
  have hUi' := regular_inv_coeff_le ι _ hUc' w hU'
  intro i j hij
  by_cases hi : i = 0
  · have hj : j ≠ Fin.last w := by
      rcases hij with h | h
      · exact absurd hi h
      · exact h
    have key := kblock_last_col hL' h0' ha hc1 hc2 hc0' (unitU m L jtSeries)
      (unitU m (antiT L) jtSeries) (unitU_blk_agree (H := jtSeries) (antiT L) hwm hc0') hIm hCm
      i j hj
    rw [key]
    refine kOp_regular ι _ _ _ hUi hUi' (fun p q => ?_) i j
    have e2 : blk L (m - w) (m - w) (w + 1) = antiT (blk (antiT L) 0 0 (w + 1)) := by
      have := blk_antiT L (a := m - w) (a' := 0) (ℓ := w + 1) (by omega)
      rw [this, antiT_antiT]
    rw [e2, antiT_apply]
    exact hB0' _ _
  · rw [kblock_first_row hL h0 (by omega) hc1 hc2 hc0 (unitU m L jtSeries)
      (unitU m (antiT L) jtSeries) (unitU_blk_agree (H := jtSeries) L hwm hc0) hIp hCp i hi j]
    exact kOp_regular ι _ _ _ hUi hUi' hB0 i j

/-- The corner of the `𝒦`-block is the corner of the block. -/
theorem kOp_corner {w : ℕ} (B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (U U' : PowerSeries LambdaField) (hU : PowerSeries.constantCoeff U = 1)
    (hU' : PowerSeries.constantCoeff U' = 1) :
    kOp B U U' 0 (Fin.last w) = B 0 (Fin.last w) := by
  have h1 : ∀ k : Fin (w + 1), mulMat w U⁻¹ 0 k = if k = 0 then 1 else 0 := by
    intro k
    rw [mulMat_apply]
    by_cases hk : k = 0
    · subst hk
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, hU]
    · have : ¬ ((k : ℕ) ≤ ((0 : Fin (w + 1)) : ℕ)) := by
        intro hh
        exact hk (Fin.ext (by simp at hh ⊢; omega))
      rw [if_neg this, if_neg hk]
  have h2 : ∀ l : Fin (w + 1), mulMat w U'⁻¹ l (Fin.last w) = if l = Fin.last w then 1 else 0 := by
    intro l
    rw [mulMat_apply]
    by_cases hl : l = Fin.last w
    · subst hl
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, hU']
    · have : ¬ (((Fin.last w : Fin (w + 1)) : ℕ) ≤ (l : ℕ)) := by
        intro hh
        exact hl (Fin.ext (by simp at hh ⊢; have := l.2; omega))
      rw [if_neg this, if_neg hl]
  unfold kOp
  simp only [Matrix.mul_apply, h1, h2]
  simp

/-- **The residue of the source sum is carried by the corner** (`lem:span-head`, source side): with
the inclusions of `lem:include` between the window `a` and the initial window, and between the
reflected window `a'` and the initial window, in both readings, the sum of the two principal
`𝒦`-blocks is regular off `(0, w)` and its corner is the sum of the corners of the two heads. -/
theorem source_residue_of_corner {m w a a' : ℕ} (hw0 : 0 < w) (ha : a + (w + 1) + a' = m + 1)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I C' I' : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hL' : IsPaddedInverse (mulMat m jtSeries) (antiT L) C' I')
    (h0 : (0 : Fin (m + 1)) ∉ C) (h0' : (0 : Fin (m + 1)) ∉ C')
    (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) (hc0 : IsCut L (w + 1))
    (hc1' : IsCut (antiT L) a) (hc2' : IsCut (antiT L) (a + (w + 1)))
    (hc0' : IsCut (antiT L) (w + 1))
    (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨w, hw0⟩ c p)
    (hIp : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I) ⊆
      Finset.univ.filter fun j => winEmb a w (by omega) j ∈ I)
    (hCp : (Finset.univ.filter fun j => winEmb a w (by omega) j ∈ C) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C))
    (hIp' : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I) ⊆
      Finset.univ.filter fun j => winEmb a' w (by omega) j ∈ I)
    (hCp' : (Finset.univ.filter fun j => winEmb a' w (by omega) j ∈ C) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C))
    (hIm : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I') ⊆
      Finset.univ.filter fun j => winEmb a w (by omega) j ∈ I')
    (hCm : (Finset.univ.filter fun j => winEmb a w (by omega) j ∈ C') ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C'))
    (hIm' : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I') ⊆
      Finset.univ.filter fun j => winEmb a' w (by omega) j ∈ I')
    (hCm' : (Finset.univ.filter fun j => winEmb a' w (by omega) j ∈ C') ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C'))
    (k : KK)
    (hcorner : ∃ φ : PowerSeries KK, ι (blk L a a (w + 1) 0 (Fin.last w) +
        blk (antiT L) a a (w + 1) 0 (Fin.last w)) = ofPowerSeries ℤ KK φ +
      HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (PowerSeries.C k)) :
    ∀ i j : Fin (w + 1), ∃ φ : PowerSeries KK,
      ι ((kOp (blk L a a (w + 1)) (unitU m L jtSeries) (unitU m (antiT L) jtSeries) +
        kOp (blk (antiT L) a a (w + 1)) (unitU m (antiT L) jtSeries) (unitU m L jtSeries)) i j) =
      ofPowerSeries ℤ KK φ + HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK
        (PowerSeries.C (k * (if i = 0 ∧ j = Fin.last w then (1 : KK) else 0))) := by
  have hwm : w + 1 ≤ m + 1 := by omega
  have hL'' : IsPaddedInverse (mulMat m jtSeries) (antiT (antiT L)) C I := by
    rw [antiT_antiT]; exact hL
  have hc0'' : IsCut (antiT (antiT L)) (w + 1) := by rw [antiT_antiT]; exact hc0
  have hX := kblock_regular_off_corner hw0 ha hL hL' h0 h0' hc1 hc2 hc0 hc0' ι c hι hIp hCp hIm' hCm'
  have hY := kblock_regular_off_corner (L := antiT L) hw0 ha hL' hL'' h0' h0 hc1' hc2' hc0' hc0'' ι c
    hι hIm hCm hIp' hCp'
  simp only [antiT_antiT] at hY
  have hUc : constantCoeff (unitU m L jtSeries) = 1 := constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)
  have hUc' : constantCoeff (unitU m (antiT L) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')
  intro i j
  by_cases hij : i = 0 ∧ j = Fin.last w
  · obtain ⟨rfl, rfl⟩ := hij
    obtain ⟨φ, hφ⟩ := hcorner
    refine ⟨φ, ?_⟩
    rw [Matrix.add_apply, kOp_corner _ _ _ hUc hUc', kOp_corner _ _ _ hUc' hUc, map_add]
    simpa using hφ
  · have hn : i ≠ 0 ∨ j ≠ Fin.last w := by
      by_contra h
      push_neg at h
      exact hij h
    obtain ⟨φ1, h1⟩ := hX i j hn
    obtain ⟨φ2, h2⟩ := hY i j hn
    refine ⟨φ1 + φ2, ?_⟩
    rw [Matrix.add_apply, map_add, ← h1, ← h2, if_neg hij]
    simp

theorem fullPadded_corner {n : ℕ} (P : Profile n) :
    Prof.fullPaddedInverse P 0 (Fin.last (Prof.span P)) =
      (coeff (Prof.span P) (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries))⁻¹ := by
  rw [Prof.fullPaddedInverse_eq_border]
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  have h1 : Prof.properPaddedInverse P 0 (Fin.last (Prof.span P)) = 0 :=
    hL.row_eq_zero 0 (Prof.properPadded_zero_notMem P) _
  have h2 : coeffVec (Prof.span P) (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) 0 =
      1 := by
    simp only [coeffVec_apply, Fin.val_zero]
    have := constantCoeff_unitU (Prof.properPaddedInverse P) jtSeries
      (hL.row_eq_zero 0 (Prof.properPadded_zero_notMem P))
    rwa [← coeff_zero_eq_constantCoeff_apply] at this
  have hA := Prof.isPaddedInverse_properPaddedInverse P
  obtain ⟨hAt, h0t, -⟩ := board_antiT hA (Prof.properPadded_zero_notMem P)
    (Prof.properPadded_last_notMem P)
  have h3 : coeffVec (Prof.span P)
      (unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) (Fin.last (Prof.span P)).rev
        = 1 := by
    rw [Fin.rev_last]
    simp only [coeffVec_apply, Fin.val_zero]
    have := constantCoeff_unitU (antiT (Prof.properPaddedInverse P)) jtSeries (hAt.row_eq_zero 0 h0t)
    rwa [← coeff_zero_eq_constantCoeff_apply] at this
  rw [h1, h2, h3]
  simp

theorem fullPadded_corner_window {n : ℕ} (P : Profile n) {w : ℕ} (hs : Prof.span P = w) :
    (hs ▸ Prof.fullPaddedInverse P) 0 (Fin.last w) =
      (coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries))⁻¹ := by
  subst hs
  exact fullPadded_corner P

/-- The corner of a spanning source head whose profile has the Schur function of the mate profile
is `T⁻¹` at the pole of the mate profile. -/
theorem corner_of_profile {w : ℕ} (hw0 : 0 < w) {L : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {n n' : ℕ} (P : Profile n) (PF : Profile n') (hs : Prof.span P = w) (hsF : Prof.span PF = w)
    (hS : P.schur = PF.schur) (hhead : L = hsF ▸ Prof.fullPaddedInverse PF)
    (ι : LambdaField →+* LaurentSeries KK)
    (hχ : ι (borderChi (mulMat w jtSeries) (hs ▸ Prof.properPaddedInverse P) 0 (Fin.last w)) =
      HahnSeries.single (1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (1 : PowerSeries KK)) :
    ι (L 0 (Fin.last w)) = HahnSeries.single (-1 : ℤ) (1 : KK) := by
  rw [hhead, fullPadded_corner_window PF hsF]
  have e := chi_eq_of_schur_eq P PF hs hsF hS hw0
  have hχ' : ι (coeff w (valueV w (hsF ▸ Prof.properPaddedInverse PF) jtSeries)) =
      HahnSeries.single (1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (1 : PowerSeries KK) := by
    rw [← e, ← borderChi_eq_coeff]; exact hχ
  have h1 : ofPowerSeries ℤ KK (1 : PowerSeries KK) = 1 := map_one _
  rw [map_inv₀, hχ', h1, mul_one]
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [HahnSeries.single_mul_single]
  simp

/-- A head whose window selection omits column `0` has zero corner. -/
theorem corner_zero_of_omit {m a w : ℕ} (hw : a + (w + 1) ≤ m + 1)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (w + 1)) ∉ winSel a w hw C)
    (j : Fin (w + 1)) : blk L a a (w + 1) 0 j = 0 := by
  rw [blk_apply_win]
  exact hL.row_eq_zero _ (fun h => h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) _

end SkewRestorationClock.Operators
