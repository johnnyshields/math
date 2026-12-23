/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqUnitCell.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.UniqUnitStarts
import SkewRestorationClock.Cell.UniqUnitSrc

/-!
# The `0`-diagonal of `lem:unique-end` in the cell setting

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads» (`lem:unique-end`, `d = 0`) and «Admitting a mark
on a single copy» (`prop:admission`): "For `d = 0`, identical strict upper triangles already identify all positive
components by their extreme intervals and rows, so the diagonal changes count isolated units directly."

`gauged_diag_zero_of_unit_iff`: the converse of `unit_iff_of_gauged`.  `uniqueEndDiag_unit_of_cell`: in the cell
setting with the earliest start `k ≥ 2`, for the board data `D` of the first head with the bare first rows of both
source heads vanishing above `0` (`hrS`, `hrT`), `UniqueEndDiag D 0` holds, from

* `hrunU`: `[z^w] X_1 e_w = 0`, the entry `(w, w)` of every deviation of `lem:enter` (the run of `lem:free-stop` at `d = 0`);
* `hlastU`: the last column of the gauged difference of the first head and the terminal head vanishes at the rows
  `0 < x < w`.

Derived: the unit caps of the source at the first head and its reflection (`source_caps_unit_of_cuts`), the initial
starts of the mate (`initial_starts_eq` at the color `1`), the reflection of the terminal head
(`turn_indicator_unit`), `eq:free-first` in matrix form, the vanishing of the deviation above the diagonal and the
agreement of the unit indicators of the first head and the initial head at every local position `l ≥ 1`
(`unitStartsOff_of_caps`).  No residue argument and no orientation enter: the diagonal of the deviation is the
change of a unit indicator.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

/-- **The converse of `unit_iff_of_gauged`.** -/
theorem gauged_diag_zero_of_unit_iff {w : ℕ} (HP H : HeadBoard w) (u v : LambdaField⟦X⟧)
    (hu : constantCoeff u = 1) (hv : constantCoeff v = 1)
    (hvan : ∀ a b : Fin (w + 1), (a : ℕ) + 0 < (b : ℕ) →
      (mulMat w u * (HP.L - H.L) * mulMat w v) a b = 0)
    (x : Fin (w + 1)) (hiff : (x : ℕ) ∈ startsColor HP.e 1 ↔ (x : ℕ) ∈ startsColor H.e 1) :
    (mulMat w u * (HP.L - H.L) * mulMat w v) x x = 0 := by
  classical
  obtain ⟨p1, p2⟩ := gauge_peel u v hu hv 0 (HP.L - H.L) _ rfl hvan
  have hup : ∀ a b : Fin (w + 1), a < b → HP.L a b = H.L a b := fun a b h => by
    have := p1 a b (by simpa using h)
    exact sub_eq_zero.mp (by simpa using this)
  have h1 := unit_diff_eq_diag HP H hup x
  have h5 : (if (x : ℕ) ∈ startsColor HP.e 1 then (1 : LambdaField) else 0) -
      (if (x : ℕ) ∈ startsColor H.e 1 then 1 else 0) = 0 := by
    by_cases hA : (x : ℕ) ∈ startsColor HP.e 1
    · have hB := hiff.mp hA; simp [hA, hB]
    · have hB : (x : ℕ) ∉ startsColor H.e 1 := fun h => hA (hiff.mpr h)
      simp [hA, hB]
  rw [h5] at h1
  have h4 : (HP.L - H.L) x x = 0 := by
    rw [Matrix.sub_apply]; exact h1.symm
  have h2 := p2 x
  unfold dDiag at h2
  rw [dif_pos (by omega), dif_pos (by omega)] at h2
  have e1 : (⟨(x : ℕ), by omega⟩ : Fin (w + 1)) = x := Fin.ext rfl
  have e2 : (⟨(x : ℕ) + 0, by omega⟩ : Fin (w + 1)) = x := Fin.ext (by simp)
  rw [e1, e2] at h2
  rw [← h2]; exact h4


set_option maxHeartbeats 3200000 in
-- the proof assembles the cell setting with the unit caps of the source and the matrix form of the free head
/-- **`UniqueEndDiag D 0` in the cell setting.** -/
theorem uniqueEndDiag_unit_of_cell {r kk p w M k : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁) (hk2 : 2 ≤ k) (hkM : k < M)
    (hsK : Prof.span K = p + w)
    (hini : ∀ j, j < p → wordX P₂.cells j = wordX K.cells j ∧ wordY P₂.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) = wordX K.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY K.cells (p + w - c))
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K)))
    (hearlyP : ∀ a l, LargeComp P₂ p w a l → k ≤ a)
    (hearlyT : ∀ a l, LargeComp P₂ p w a l → k ≤ M - (a + l))
    (hattain : (∃ l, LargeComp P₂ p w k l) ∨ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - k)
    (hwF : ∀ j, j ≤ w → wordX P₁.cells j = wordX P₂.cells j ∧ wordY P₁.cells j = wordY P₂.cells j)
    (hwL : ∀ j, j ≤ w → wordX P₁.cells (Prof.span P₁ - j) = wordX P₂.cells (Prof.span P₂ - j) ∧
      wordY P₁.cells (Prof.span P₁ - j) = wordY P₂.cells (Prof.span P₂ - j))
    (hwpos : 0 < w)
    (D : EnterBoardData (Prof.span P₁) w p) (hLF : D.LF = Prof.properPaddedInverse P₁)
    (hLH : D.LH = castBoard P₂ hspan)
    {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
    (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ))
    (hrS : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).L 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y = 0)
    (hlastU : ∀ x : Fin (w + 1), 0 < (x : ℕ) → (x : ℕ) < w →
      (Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) p p (w + 1) -
        Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) (M * p) (M * p) (w + 1)) x
        (Fin.last w) = 0)
    (hrunU : ∀ Y, EnterOut (Prof.span P₁) w p D.LH Y → Y (Fin.last w) (Fin.last w) = 0) :
    UniqueEndDiag D 0 := by
  classical
  obtain ⟨hfc, cbM, hpE, hfreeP, hfreeM⟩ := cellSetting_facts K hS hχ hch hper hwid hM hspan hk2 hkM
    hsK hini hterm hcells hKwin hearlyP hearlyT hattain
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hfr := free_before_start hearlyP hearlyT 1 le_rfl (by omega)
  subst hwid
  subst hM
  have hsp : Prof.span P₁ = span χ.D * p + χ.ω.width :=
    (Prof.span_cells (P := P₁)).symm.trans hspF
  have hsp₂ : Prof.span P₂ = span χ.D * p + χ.ω.width := hspan.trans hsp
  have hw0' : 0 < χ.ω.width := hwpos
  have hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span P₁ + 1 := by have := D.hws; omega
  -- the heights of the outer
  have cR : IsCut (castBoard P₂ hspan) (p + (χ.ω.width + 1)) := by
    have := (hfc 1 (by omega) hfr.1).2
    rwa [one_mul] at this
  have cL : IsCut (castBoard P₂ hspan) ((span χ.D - 1) * p) :=
    (hfc (span χ.D - 1) (by omega) hfr.2).1
  obtain ⟨hh1, hh2⟩ := free_heads_heights ⟨hχ, hper⟩ hch P₁ P₂ 0
    (SkewGluing.translate_zero).symm hS hspan cR cL
  have hhM : heightB χ.D (span χ.D - 1) = 1 := heightB_pred hχ.1
  have hjh : heightB χ.D 0 = heightB χ.D 1 := by rw [heightB_zero, hh1]
  have hjhR : heightB χ.D (span χ.D - 1 - 1) = heightB χ.D (span χ.D - 1) := by
    rw [hhM, show span χ.D - 1 - 1 = span χ.D - 2 by omega, hh2]
  -- the cuts of the source at the windows `0, p, (M - 1) p, M p`
  have hfcD : FreeHeadCuts D.LH p χ.ω.width (span χ.D) (CoverHead P₂ p χ.ω.width) := by
    rw [hLH]; exact hfc
  have hnc0 : ¬ CoverHead P₂ p χ.ω.width 0 := not_cover_zero
  have hncM : ¬ CoverHead P₂ p χ.ω.width (span χ.D) := not_cover_top hsp₂
  have hnc1 := hfr.1
  have hncM1 := hfr.2
  obtain ⟨⟨a1, a2, -, a4, a5, -⟩, -⟩ := twelve_cuts_of_free D.hF D.hH D.h0F D.h0H D.hlastF
    D.hlastH D.hχ hsp hfcD (j := 1) (by omega) hnc0 hnc1 hncM1 hncM
  obtain ⟨⟨b1, b2, -, b4, b5, -⟩, -⟩ := twelve_cuts_of_free D.hF D.hH D.h0F D.h0H D.hlastF
    D.hlastH D.hχ hsp hfcD (j := span χ.D - 1) (by omega) hnc0 hncM1
    (by rw [show span χ.D - (span χ.D - 1) = 1 by omega]; exact hnc1) hncM
  obtain ⟨⟨d1, d2, -, d4, d5, -⟩, -⟩ := twelve_cuts_of_free D.hF D.hH D.h0F D.h0H D.hlastF
    D.hlastH D.hχ hsp hfcD (j := span χ.D) le_rfl hnc0 hncM
    (by rw [Nat.sub_self]; exact hnc0) hncM
  have cutsF : ∀ i, i ≤ span χ.D → (i = 0 ∨ i = 1 ∨ i = span χ.D - 1 ∨ i = span χ.D) →
      IsCut (Prof.properPaddedInverse P₁) (i * p) ∧
        IsCut (Prof.properPaddedInverse P₁) (i * p + (χ.ω.width + 1)) := by
    intro i hi hcase
    rw [← hLF]
    rcases hcase with rfl | rfl | rfl | rfl
    · exact ⟨by rw [zero_mul]; exact Strip.isCut_zero' _, by rw [zero_mul, zero_add]; exact D.cF0⟩
    · exact ⟨a1, a2⟩
    · exact ⟨b1, b2⟩
    · exact ⟨d1, d2⟩
  have cutsG : ∀ i, i ≤ span χ.D → (i = 0 ∨ i = 1 ∨ i = span χ.D - 1 ∨ i = span χ.D) →
      IsCut (antiT (Prof.properPaddedInverse P₁)) (i * p) ∧
        IsCut (antiT (Prof.properPaddedInverse P₁)) (i * p + (χ.ω.width + 1)) := by
    intro i hi hcase
    rw [← hLF]
    rcases hcase with rfl | rfl | rfl | rfl
    · exact ⟨by rw [zero_mul]; exact Strip.isCut_zero' _, by rw [zero_mul, zero_add]; exact D.cG0⟩
    · exact ⟨a4, a5⟩
    · exact ⟨b4, b5⟩
    · exact ⟨d4, d5⟩
  -- the plain corners of the source at the heads `1` and `M - 1`
  have hcP : Operators.blk (Prof.properPaddedInverse P₁) (1 * p) (1 * p) (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) = 0 := by
    have h := hrS (Fin.last χ.ω.width) (by simp; omega)
    rw [one_mul, ← hLF]
    exact h
  have hcM : Operators.blk (Prof.properPaddedInverse P₁) ((span χ.D - 1) * p)
      ((span χ.D - 1) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 := by
    have h := hrT (Fin.last χ.ω.width) (by simp; omega)
    have e1 : (span χ.D - 1) * p + (χ.ω.width + 1) + p = Prof.span P₁ + 1 := by
      have : span χ.D * p = (span χ.D - 1) * p + p := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    have hb := Operators.blk_antiT D.LF e1
    change Operators.blk (antiT D.LF) p p (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 at h
    rw [hb, antiT_apply, Fin.rev_last, Fin.rev_zero] at h
    rw [← hLF]
    exact h
  have hcorner : ∀ t, 1 ≤ t → t < span χ.D → (t = 1 ∨ t = span χ.D - 1) →
      Operators.blk (Prof.properPaddedInverse P₁) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 := by
    intro t ht1 htM hcase
    rcases hcase with rfl | rfl
    · exact hcP
    · exact hcM
  have hmaxP : ∀ d', 0 < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse P₁) (1 * p) d' := by
    intro d' h1 h2 hRS
    have h := hrS ⟨d', by omega⟩ h1
    apply hRS.2
    rw [one_mul, ← hLF]
    exact h
  have hmaxT : ∀ d', 0 < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (antiT (Prof.properPaddedInverse P₁)) (1 * p) d' := by
    intro d' h1 h2 hRS
    have h := hrT ⟨d', by omega⟩ h1
    apply hRS.2
    rw [one_mul, ← hLF]
    exact h
  have hFsrc : IsPaddedInverse (mulMat (Prof.span P₁) jtSeries) (Prof.properPaddedInverse P₁)
      D.CF D.IF := by rw [← hLF]; exact D.hF
  have hHmate : IsPaddedInverse (mulMat (Prof.span P₁) jtSeries) (castBoard P₂ hspan) D.CH D.IH := by
    rw [← hLH]; exact D.hH
  have cF : IsCut (Prof.properPaddedInverse P₁) (χ.ω.width + 1) := by rw [← hLF]; exact D.cF0
  have cFT : IsCut (antiT (Prof.properPaddedInverse P₁)) (χ.ω.width + 1) := by
    rw [← hLF]; exact D.cG0
  have cH : IsCut (castBoard P₂ hspan) (χ.ω.width + 1) := by rw [← hLH]; exact D.cH0
  have cHT : IsCut (antiT (castBoard P₂ hspan)) (χ.ω.width + 1) := by rw [← hLH]; exact D.cK0
  -- the cuts of the mate at the terminal window and at `0`
  have hwT : span χ.D * p + (χ.ω.width + 1) ≤ Prof.span P₁ + 1 := by omega
  have cb : IsCut D.LH (span χ.D * p) := by rw [hLH]; exact cbM
  have cbw : IsCut D.LH (span χ.D * p + (χ.ω.width + 1)) := by
    rw [show span χ.D * p + (χ.ω.width + 1) = Prof.span P₁ + 1 by omega]; exact isCut_top _
  have hc1 : IsCut D.LH 0 := Strip.isCut_zero' D.LH
  have hc2 : IsCut D.LH (0 + (χ.ω.width + 1)) := by simpa using D.cH0
  have hc1T : IsCut (antiT D.LH) 0 := Strip.isCut_zero' (antiT D.LH)
  have hc2T : IsCut (antiT D.LH) (0 + (χ.ω.width + 1)) := by simpa using D.cK0
  intro Y hY i j hij
  have hYfull := hY
  obtain ⟨e, he, hweak⟩ := Windows.exists_sorted_weak_pairing D.hH
  -- the unit caps of the source
  obtain ⟨hcaps, hN, hcutM⟩ := Operators.source_caps_unit_of_cuts ⟨hχ, hper⟩ hch P₁ 0
    (SkewGluing.translate_zero).symm hw0' (by omega) hFsrc eF heF hwF' hjh hjhR cutsF cutsG hcorner
    hmaxP hmaxT
  have hiniP : ∀ y, y ≤ χ.ω.width → (y ∈ startsColor e 1 ↔ y ∈ startsColor eF 1) :=
    fun y hy => (initial_starts_eq P₁ P₂ hspan (by omega) cF cFT cH cHT hwF hwL hFsrc hHmate heF
      hwF' he hweak 1 hy).1
  have hiniT : ∀ y, y ≤ χ.ω.width →
      (y ∈ startsColor (turnPair e) 1 ↔ y ∈ startsColor (turnPair eF) 1) :=
    fun y hy => (initial_starts_eq P₁ P₂ hspan (by omega) cF cFT cH cHT hwF hwL hFsrc hHmate heF
      hwF' he hweak 1 hy).2
  obtain ⟨hL', h0', hlast'⟩ := board_antiT D.hH D.h0H D.hlastH
  have hU : constantCoeff (unitU (Prof.span P₁) D.LH jtSeries) = 1 :=
    Domino.constantCoeff_unitU D.hH D.h0H
  have hU' : constantCoeff (unitU (Prof.span P₁) (antiT D.LH) jtSeries) = 1 :=
    Domino.constantCoeff_unitU hL' h0'
  have hH0c : constantCoeff (jtSeries : PowerSeries LambdaField) = 1 := constantCoeff_jtSeries
  have hu : constantCoeff ((unitU (Prof.span P₁) D.LH jtSeries)⁻¹) = 1 := by
    rw [PowerSeries.constantCoeff_inv, hU]; simp
  have hv : constantCoeff (jtSeries * unitU (Prof.span P₁) D.LH jtSeries) = 1 := by
    rw [map_mul, hH0c, hU]; simp
  have hBp := blk_projOp_head D.LH D.hws D.cH1 D.cH2
  have hBt := blk_projOp_head D.LH hwT cb cbw
  have hB0 := blk_projOp_head D.LH hw0 hc1 hc2
  have hBm := blk_projOp_head (antiT D.LH) D.hws D.cK1 D.cK2
  have hW := constantCoeff_boardW_ne_zero D.hH D.h0H D.hlastH
  have hfreeP' : ∀ x, rhoRow χ.ω.width (boardW (Prof.span P₁) D.LH jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) p p (χ.ω.width + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) (span χ.D * p) (span χ.D * p)
          (χ.ω.width + 1) *ᵥ x := by
    rw [hLH]; simpa only [one_mul] using hfreeP
  obtain ⟨col, hcol⟩ := matrix_form_of_free hW
    (Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) p p (χ.ω.width + 1) -
      Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) (span χ.D * p) (span χ.D * p)
        (χ.ω.width + 1))
    (fun x hx => by rw [Matrix.sub_mulVec, hfreeP' x hx, sub_self])
  -- the deviation of `lem:enter` at the first head
  have hvar : ∀ k, 1 ≤ k → k ≤ Prof.span P₁ →
      ∃ Dk : DerL, IsVariation Dk (Prof.span P₁) jtSeries ((X : LambdaField⟦X⟧) ^ k) :=
    fun k hk1 hkm => by
      obtain ⟨Dk, hD⟩ := Ribbon.exists_variation (Prof.span P₁) k hk1 hkm
      exact ⟨Dk, hD⟩
  obtain ⟨hY0, hp, -, -, hpolar⟩ := hY
  simp only [hBp, hBm, hB0] at hp hpolar
  obtain ⟨hrowP, hrowM⟩ := mate_row0_vanish he hweak D.hH D.h0H D.hlastH heF hwF' D.hF D.h0F
    D.hlastF D.hχ D.hws D.hs1 D.cH1 D.cH2 D.cK1 D.cK2 D.cF1 D.cF2 D.cG1 D.cG2 D.cH0 D.cK0 D.cF0
    D.cG0 hvar hrS hrT
  have hz := proj_blk_first_row_zero D.hH D.h0H hw0 D.cH0
  rw [hB0] at hz
  obtain ⟨hvanA, hXa⟩ := gauged_vanishing_of_enter
    (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2)
    (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak) hL' D.hws D.cK1 D.cK2)
    (HeadBoard.ofWindow he hweak D.hH hw0 hc1 hc2)
    ((unitU (Prof.span P₁) D.LH jtSeries)⁻¹) (jtSeries * unitU (Prof.span P₁) D.LH jtSeries)
    ((unitU (Prof.span P₁) (antiT D.LH) jtSeries)⁻¹)
    (jtSeries * unitU (Prof.span P₁) (antiT D.LH) jtSeries) 0 (by omega) hrowP hrowM Y hY0 hp
    hpolar hz
  have hlne : Fin.last χ.ω.width ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hdiagA : (mulMat χ.ω.width ((unitU (Prof.span P₁) D.LH jtSeries)⁻¹) *
      ((HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).L -
        (HeadBoard.ofWindow he hweak D.hH hw0 hc1 hc2).L) *
      mulMat χ.ω.width (jtSeries * unitU (Prof.span P₁) D.LH jtSeries))
      (Fin.last χ.ω.width) (Fin.last χ.ω.width) = 0 := by
    rw [← hXa _ _ hlne]; exact hrunU Y hYfull
  -- the corner of the first head
  have hP0 : (mulMat χ.ω.width ((unitU (Prof.span P₁) D.LH jtSeries)⁻¹) *
      (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).L *
      mulMat χ.ω.width (jtSeries * unitU (Prof.span P₁) D.LH jtSeries)) 0
      (Fin.last χ.ω.width) = 0 :=
    gauged_row0_zero _ _ _ 0 hrowP (Fin.last χ.ω.width) (by simp; omega)
  have hcornP : Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) p p (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) = 0 := by
    rw [hBp]; exact hP0
  have hturn : ∀ x, x ≤ χ.ω.width →
      (x ∈ startsColor (HeadBoard.ofWindow he hweak D.hH hwT cb cbw).e 1 ↔
        χ.ω.width - x ∈ startsColor (HeadBoard.ofWindow (turnPair_mono e he)
          (turnPair_weak e hweak) hL' hw0 hc1T hc2T).e 1) := by
    intro x hx
    rw [ofWindow_startUnit he hweak D.hH hwT cb cbw x,
      ofWindow_startUnit (turnPair_mono e he) (turnPair_weak e hweak) hL' hw0 hc1T hc2T
        (χ.ω.width - x), zero_add]
    have hti := Ribbon.Homog.turn_indicator_unit he hweak (i := 0) (j := span χ.D) (p := p)
      (w := χ.ω.width) (by rw [hsp]; simp) (balanced_of_isCut he hweak D.hH cb)
      (l := χ.ω.width - x) (by omega)
    simp only [zero_mul, zero_add] at hti
    rw [show χ.ω.width - (χ.ω.width - x) = x by omega] at hti
    constructor
    · rintro ⟨h, -⟩; exact ⟨hti.mpr ⟨by omega, h⟩, by omega⟩
    · rintro ⟨h, -⟩; exact ⟨(hti.mp h).2, by omega⟩
  have hH0P : ∀ x, x ∈ startsColor (HeadBoard.ofWindow he hweak D.hH hw0 hc1 hc2).e 1 ↔
      (x ∈ startsColor e 1 ∧ x < χ.ω.width + 1) := fun x => by
    have := ofWindow_startUnit he hweak D.hH hw0 hc1 hc2 x
    rwa [zero_add] at this
  have hH0M : ∀ x, x ∈ startsColor (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
      hL' hw0 hc1T hc2T).e 1 ↔ (x ∈ startsColor (turnPair e) 1 ∧ x < χ.ω.width + 1) := fun x => by
    have := ofWindow_startUnit (turnPair_mono e he) (turnPair_weak e hweak) hL' hw0 hc1T hc2T x
    rwa [zero_add] at this
  have hpoint := unitStartsOff_of_caps (m := Prof.span P₁) (w := χ.ω.width) (p := p)
    (M := span χ.D) heF hwF'
    (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2)
    (HeadBoard.ofWindow he hweak D.hH hwT cb cbw)
    (HeadBoard.ofWindow he hweak D.hH hw0 hc1 hc2)
    (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak) hL' hw0 hc1T hc2T)
    ((unitU (Prof.span P₁) D.LH jtSeries)⁻¹) (jtSeries * unitU (Prof.span P₁) D.LH jtSeries) hu hv
    hsp (by omega) hW col
    (by
      have h := hcol
      rw [hBp, hBt] at h
      exact h)
    (fun x hx => by
      have h : (Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) p p (χ.ω.width + 1) -
          Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) (span χ.D * p) (span χ.D * p)
            (χ.ω.width + 1)) x (Fin.last χ.ω.width) = 0 := by
        by_cases hx0 : (x : ℕ) = 0
        · have hx0' : x = 0 := Fin.ext hx0
          subst hx0'
          rw [Matrix.sub_apply, hcornP, terminal_corner_zero D.hH D.hlastH
            (by omega : span χ.D * p + χ.ω.width = Prof.span P₁), sub_zero]
        · exact hlastU x (by omega) hx
      rw [hBp, hBt] at h
      exact h)
    hturn hvanA hdiagA hH0P hH0M hiniP hiniT hcutM hcaps.1 hcaps.2 hN
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
  · have hi0 : i = 0 := Fin.ext h0
    subst hi0
    exact hY0 j
  · have hij' : i = j := Fin.ext (by simpa using hij)
    subst hij'
    rw [hXa i i (by intro h; subst h; simp at hpos)]
    exact gauged_diag_zero_of_unit_iff _ _ _ _ hu hv hvanA i
      (hpoint (i : ℕ) hpos (by have := i.2; omega))

end SkewRestorationClock.Cell
