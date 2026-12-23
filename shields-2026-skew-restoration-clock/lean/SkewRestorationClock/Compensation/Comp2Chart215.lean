/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2ZeroRowChart
import SkewRestorationClock.Domino.ThinChart215

/-!
# `ThinBranchBAt` at the zero-corner chart `(colThree, outer215)` for every Schur mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:include`, `lem:unique-end`, absent or two unit signatures) at the chart `chart215` (pitch `2`,
width `1`, thin heads `1` and `4`, both source corners zero).

* `unit_window_entries`: a window block of a padded inverse with the flags `{0, 1}`, `{0, 1}` and
  the cuts at both ends has the first row `(1, 0)`.
* `src215_zeroRow`: the source board `pf215` has `SrcZeroRow` at the windows `2` and `8`.
* `chart215_thinBranchBAt`: `ThinBranchBAt pf215.cells chart215 2`; every profile of the parent is
  `pf215` (`sigma_eq_of_translate_cells`).
* `chart215_thinInclAt`: `NonribbonThinInclAt chart215 2 PH 4` for every connected Schur mate.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Grid SkewRestorationClock.Cell
  SkewRestorationClock.Domino PowerSeries

section Window

variable {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}

/-- **The first row of a unit lower triangular window.** -/
theorem unit_window_entries (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {s : ℕ}
    (hw : s + (1 + 1) ≤ m + 1) (c1 : IsCut L s) (c2 : IsCut L (s + (1 + 1)))
    (hC : winSel s 1 hw C = Finset.univ) (hI : winSel s 1 hw I = Finset.univ) :
    Operators.blk L s s (1 + 1) 0 0 = 1 ∧ Operators.blk L s s (1 + 1) 0 1 = 0 := by
  have hb := isPaddedInverse_blk hL hw c1 c2
  change IsPaddedInverse (mulMat 1 jtSeries) (Operators.blk L s s (1 + 1)) (winSel s 1 hw C)
    (winSel s 1 hw I) at hb
  rw [hC, hI] at hb
  let a : LambdaField := coeff 1 jtSeries
  let E : Matrix (Fin (1 + 1)) (Fin (1 + 1)) LambdaField := Matrix.of ![![1, 0], ![-a, 1]]
  have h0 : coeff 0 (jtSeries : LambdaField⟦X⟧) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_jtSeries]
  have hE : IsPaddedInverse (mulMat 1 jtSeries) E Finset.univ Finset.univ := by
    refine ⟨fun c hc => absurd (Finset.mem_univ c) hc, fun c i hi => absurd (Finset.mem_univ i) hi,
      ?_, ?_⟩
    · intro c _ c' _
      fin_cases c <;> fin_cases c' <;> simp [E, a, Fin.sum_univ_two, mulMat_apply, h0]
    · intro i _ i' _
      fin_cases i <;> fin_cases i' <;> simp [E, a, Fin.sum_univ_two, mulMat_apply, h0]
  have := hb.unique hE
  rw [this]
  simp [E]

end Window

/-- The windows of `pf215` at `2` and `8` have all four seats selected. -/
theorem pf215_window_flags {s : ℕ} (hs : s = 2 ∨ s = 8)
    (hw : s + (1 + 1) ≤ Prof.span pf215 + 1) :
    (winSel s 1 hw (Finset.univ.image (Prof.properCol pf215)) = Finset.univ ∧
      winSel s 1 hw (Finset.univ.image (Prof.properRow pf215)) = Finset.univ) ∧
    (winSel s 1 hw ((Finset.univ.image (Prof.properRow pf215)).map Fin.revPerm.toEmbedding) =
        Finset.univ ∧
      winSel s 1 hw ((Finset.univ.image (Prof.properCol pf215)).map Fin.revPerm.toEmbedding) =
        Finset.univ) := by
  rcases hs with rfl | rfl <;> (unfold winSel; decide +kernel +revert)

/-- The proper board of `pf215` and its turn have the cuts at `2, 4, 8, 10`. -/
theorem pf215_cuts : ∀ d, (d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 10) →
    IsCut (Prof.properPaddedInverse pf215) d ∧
      IsCut (antiT (Prof.properPaddedInverse pf215)) d := by
  have hth : ThinAt chart215.D 1 := by unfold ThinAt; decide +kernel
  obtain ⟨hm, -, hcuts⟩ := thin_cuts_of_profile chart215_proper pf215_chartOf
    pf215.isConnectedSkew_cells rfl pf215 0 (translate_zero).symm
    chart215_span (j := 1) le_rfl (by norm_num) hth pf215 0 (translate_zero).symm
  intro d hd
  have := hcuts d (by
    rcases hd with rfl | rfl | rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by rw [chart215_width]))
    · exact Or.inr (Or.inr (Or.inl (by simp)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [chart215_width])))))
  exact ⟨this.2.2.1, this.2.2.2⟩

/-- **`SrcZeroRow` for the source board `pf215` at the windows `2` and `8`.** -/
theorem src215_zeroRow {s : ℕ} (hs : s = 2 ∨ s = 8) :
    SrcZeroRow (Prof.properPaddedInverse pf215) s 1 := by
  have hw : s + (1 + 1) ≤ Prof.span pf215 + 1 := by
    rw [pf215_span]; rcases hs with rfl | rfl <;> omega
  have hL := Prof.isPaddedInverse_properPaddedInverse pf215
  have hL' := Windows.isPaddedInverse_antiT (H := jtSeries) hL
  obtain ⟨⟨hC, hI⟩, ⟨hCt, hIt⟩⟩ := pf215_window_flags hs hw
  have c : IsCut (Prof.properPaddedInverse pf215) s ∧
      IsCut (antiT (Prof.properPaddedInverse pf215)) s ∧
      IsCut (Prof.properPaddedInverse pf215) (s + (1 + 1)) ∧
      IsCut (antiT (Prof.properPaddedInverse pf215)) (s + (1 + 1)) := by
    rcases hs with rfl | rfl
    · exact ⟨(pf215_cuts 2 (by simp)).1, (pf215_cuts 2 (by simp)).2, (pf215_cuts 4 (by simp)).1,
        (pf215_cuts 4 (by simp)).2⟩
    · exact ⟨(pf215_cuts 8 (by simp)).1, (pf215_cuts 8 (by simp)).2, (pf215_cuts 10 (by simp)).1,
        (pf215_cuts 10 (by simp)).2⟩
  obtain ⟨p0, p1⟩ := unit_window_entries hL hw c.1 c.2.2.1 hC hI
  obtain ⟨t0, t1⟩ := unit_window_entries hL' hw c.2.1 c.2.2.2 hCt hIt
  have hy : ∀ y : Fin (1 + 1), 0 < (y : ℕ) → y = 1 := by
    intro y hy; fin_cases y <;> simp_all
  refine ⟨fun y hy' => ?_, fun y hy' => ?_, ?_⟩
  · rw [hy y hy']; exact p1
  · rw [hy y hy']; exact t1
  · rw [p0, t0]

/-- **`ThinBranchBAt` at `chart215` with the source `pf215`**, for every Schur mate. -/
theorem chart215_thinBranchBAt : ThinBranchBAt pf215.cells chart215 2 := by
  refine thinBranchBAt_of_zeroRow chart215_proper pf215_chartOf ?_
  intro n PF u hFeq M' hM' j hj1 hjM hth _ _ _
  have hid : (⟨9, pf215⟩ : AnyProfile) = ⟨n + 1, PF⟩ :=
    sigma_eq_of_translate_cells (by rw [translate_zero]; exact hFeq)
  obtain ⟨hn, hPF⟩ := Sigma.mk.inj_iff.mp hid
  obtain rfl : n = 8 := by omega
  have hPF' : pf215 = PF := eq_of_heq hPF
  subst hPF'
  obtain rfl : M' = 4 := by have := chart215_span; omega
  rw [chart215_width]
  rcases outer215_thin_cases hj1 hjM hth with rfl | rfl
  · exact ⟨src215_zeroRow (Or.inl (by norm_num)), src215_zeroRow (Or.inr (by norm_num))⟩
  · exact ⟨src215_zeroRow (Or.inr (by norm_num)), src215_zeroRow (Or.inl (by norm_num))⟩

/-- **`NonribbonThinInclAt` at `chart215` for every connected Schur mate.** -/
theorem chart215_thinInclAt (H : Diagram) (hH : IsConnectedSkew H)
    (hS : cellSchur H = cellSchur pf215.cells) {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ)
    (hHeq : H = translate v PH.cells) : NonribbonThinInclAt chart215 2 PH 4 :=
  thinInclAt_of_branchBAt chart215_proper pf215_chartOf chart215_thinBranchBAt H hH hS PH v hHeq
    chart215_span

end SkewRestorationClock.Compensation