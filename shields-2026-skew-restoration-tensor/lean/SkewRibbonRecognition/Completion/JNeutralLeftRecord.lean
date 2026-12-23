-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/JNeutralLeftRecord.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/JNeutralLeftRecord.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/JNeutralLeftRecord.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseALeftRecordDefect
import SkewRibbonRecognition.Completion.DualNullVector
import SkewRibbonRecognition.Endpoints.ChartZeroOrd
import SkewRibbonRecognition.Completion.CaseBBlockZero

/-!
# The left record of `J` at the neutral alphabet, at general phases

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`, `ph:P-borders`.  At the
neutral alphabet `h = chartAlphabet (landingNeutralP L) (landingBaseG L s t)` of a case-`(a)` landing
at general phases `(s, t)` the returned shift is absent, so the left coframe `cf = cfK h (cellProfile E).2`
also kills the column `0` (`neutral_column_zero`: the coefficients of `G` are a right null vector on
the rows).  The order-one and order-zero left records of the native lists are then

* `J_neutral_left_record_one`: `[u¹] L_b = -cf_{B₀ b} / cf_{r+s}`,
* `J_neutral_left_record_zero`: `[u⁰] L_b = -cf_{r+B₀ b} / cf_{r+s}` for `B₀ b ≤ v`, else `0`,

given the two named hypotheses `hRJ` (the Jacobi-Trudi determinant of the rotated proper corner at the
neutral alphabet is nonzero) and `hcf` (`cf_{r+s} ≠ 0`), and `h0` (`det blockZero ≠ 0`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℕ}
  (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))

/-- The neutral alphabet of a landing. -/
noncomputable def neutralAlphabet (L : LandingData) (s t : ℕ) : ℤ → CoordField (LandingCoords L) :=
  chartAlphabet (landingNeutralP L) (landingBaseG L s t)

theorem neutralAlphabet_neg (s t : ℕ) {n : ℤ} (hn : n < 0) : neutralAlphabet L s t n = 0 := by
  unfold neutralAlphabet chartAlphabet; simp [hn]

include hc hW hph in
/-- **The column `0` relation at the neutral alphabet.**  Given the relations on the columns `y ≠ 0`
(from `hRJ`), the coframe also kills the column `0`. -/
theorem neutral_column_zero
    (hRJ : (jtK (neutralAlphabet L s t) (properRows (cellProfile L.μ.E).2.rotate)
      (properCols (cellProfile L.μ.E).2.rotate)).det ≠ 0) :
    ∑ x ∈ betaX L.μ.E, cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 x *
      neutralAlphabet L s t (x - 0) = 0 := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  have hnm : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  have htY : (t : ℤ) ∈ betaY L.μ.E := (mem_betaY_iff_Yw hJ _).2 ⟨by omega, by omega, by
    have := ordWords hl hW hc hph; exact this.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  refine column_relation_of_right_null (neutralAlphabet L s t) (betaX L.μ.E) (betaY L.μ.E) _
    (baseGZ L s t) 0 (zero_mem_betaY _) ?_ ?_ ?_
  · simp only [baseGZ, le_refl, if_true, Int.toNat_zero, coeff_zero_landingBaseG]
    split_ifs
    · exact one_ne_zero
    · exact landingX_ne_zero _
  · intro x hx
    have hx0 : 0 ≤ x := by have := ((mem_betaX_iff_Xw hJ x).mp hx).1; omega
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hx0
    exact neutral_right_null hnm s t htY n hx (by omega)
  · intro y hy hy0
    obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hy
    have hk' : k' ≠ Fin.last _ := fun h => hy0 (by rw [h, Profile.zeta_last])
    obtain ⟨k'', rfl⟩ := Fin.exists_castSucc_eq.2 hk'
    exact cfK_relation_det (neutralAlphabet L s t) (cellProfile L.μ.E).2 hRJ k''


set_option maxHeartbeats 800000 in
include hc hW hph in
/-- **`h0` at the neutral alphabet, case `(a)`.**  The entries of `blockZero` have indices below the
period, where the neutral and chart alphabets agree. -/
theorem neutral_blockZero_det_ne_zero {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ t) :
    (blockZero (neutralAlphabet L s t) B₀ C₀).det ≠ 0 := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, -⟩ := ordWords hl hW hc hph
  have hnm : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  obtain ⟨h0f, -, -⟩ := chart_local_hyps (s := (s : ℤ)) (t := (t : ℤ)) hc hW hph B₀ C₀ hBi hCi hB
    (by simpa using hC)
  simp only [Int.toNat_natCast] at h0f
  have e : blockZero (neutralAlphabet L s t) B₀ C₀ =
      blockZero (landingAlphabet L s t) B₀ C₀ := by
    ext i j
    simp only [blockZero, Matrix.of_apply]
    have hb := ((hB (B₀ i)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ i))).2.2
    have hcc := ((hC (C₀ j)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ j))).2.1
    have hlt : B₀ i - C₀ j < (s : ℤ) + L.μ.period.toNat := by omega
    have n1 : neutralAlphabet L s t (B₀ i - C₀ j) = landingBaseAlphabet L s t (B₀ i - C₀ j) := by
      have := neutral_alphabet_eq_base_lt_shift hnm s t (B₀ i - C₀ j) hlt
      have e2 : neutralAlphabet L s t = alphabet ((landingNeutralP L : PowerSeries
          (CoordField (LandingCoords L))) * landingBaseGinv (L := L) s t) := by
        funext n
        unfold neutralAlphabet chartAlphabet alphabet landingBaseGinv
        by_cases hh : n < 0
        · simp [hh]
        · simp [hh]
      rw [e2]; exact this
    rw [n1]
    exact (landingAlphabet_eq_base_low L s t _ (by omega)).symm
  rw [e]; exact h0f

include hc hW hph in
/-- **`[u¹]` of the left record of `J` at the neutral alphabet, at general phases.** -/
theorem J_neutral_left_record_one {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ t)
    (hRJ : (jtK (neutralAlphabet L s t) (properRows (cellProfile L.μ.E).2.rotate)
      (properCols (cellProfile L.μ.E).2.rotate)).det ≠ 0)
    (hcf : cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 ((L.μ.period : ℤ) + s) ≠ 0)
    (b : Fin k) :
    PowerSeries.coeff 1 (Comparison.leftRecord (neutralAlphabet L s t) L.μ.period.toNat s B₀ C₀ b) =
      -cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 (B₀ b) /
        cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 (L.μ.period + s) := by
  classical
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, -⟩ := ordWords hl hW hc hph
  obtain ⟨hXlow, hXr, hsX, hXhigh, hWX⟩ := ordinary_row_flag hl hW hc hph
  have hcol := ordinary_col_flag hl hW hc hph
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hD := neutral_column_zero hc hW hph hRJ
  have key := leftRecord_order_one_of_flags_defect (neutralAlphabet L s t)
    (fun m hm => neutralAlphabet_neg s t hm) L.μ.period.toNat s t L.μ.width 0 (by omega) hsv
    (by omega) (by omega) (betaX L.μ.E) (betaY L.μ.E) (ordMarkRows L.μ s) hXlow
    (by rw [hrz]; exact hXr) (by rw [hrz]; exact hXhigh) (by rw [hrz]; exact hWX)
    (fun w => mem_ordMarkRows) hsX B₀ C₀ hBi (by rw [hrz]; exact hB) (by rw [hrz]; exact hC)
    (by rw [hrz]; exact hcol) (neutral_blockZero_det_ne_zero hc hW hph B₀ C₀ hBi
      hCi hB hC) (cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2) ?_
    (by rw [hrz]; exact hcf) b
  · rw [hrz] at key
    simpa using key
  · intro y hy
    by_cases hy0 : y = 0
    · subst hy0; simpa using hD
    · rw [if_neg hy0]
      obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hy
      have hk' : k' ≠ Fin.last _ := fun h => hy0 (by rw [h, Profile.zeta_last])
      obtain ⟨k'', rfl⟩ := Fin.exists_castSucc_eq.2 hk'
      exact cfK_relation_det (neutralAlphabet L s t) (cellProfile L.μ.E).2 hRJ k''

include hc hW hph in
/-- **`[u⁰]` of the left record of `J` at the neutral alphabet.** -/
theorem J_neutral_left_record_zero {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ t)
    (hRJ : (jtK (neutralAlphabet L s t) (properRows (cellProfile L.μ.E).2.rotate)
      (properCols (cellProfile L.μ.E).2.rotate)).det ≠ 0)
    (hcf : cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 ((L.μ.period : ℤ) + s) ≠ 0)
    (b : Fin k) :
    PowerSeries.coeff 0 (Comparison.leftRecord (neutralAlphabet L s t) L.μ.period.toNat s B₀ C₀ b) =
      if B₀ b ≤ L.μ.width then
        -cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 (L.μ.period + B₀ b) /
          cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 (L.μ.period + s)
      else 0 :=
  leftRecord_zero_ordinary_det (neutralAlphabet L s t) (fun m hm => neutralAlphabet_neg s t hm)
    L.legal hW hc hph B₀ C₀ hBi hCi hB hC (neutral_blockZero_det_ne_zero hc hW hph B₀ C₀ hBi hCi hB hC) hRJ hcf b

end SkewRibbonRecognition
