/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqCellIni.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.FreeStopIni

/-!
# The initial starts of the source and of the mate agree, from the end windows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "the owning initial cap" of the mate is that of the source, with `lem:windows` (the
mate begins and ends as the source does).

`initial_starts_eq`: if the first `w + 1` words and the last `w + 1` words of the source and of the mate
agree, a color has the same starts at the local positions `y ≤ w` of the initial head of the source and
of the mate, in the plain reading and in the turned reading.  The same window selections give the same
starts (`startsColor_window_shift`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Words

theorem initial_starts_eq {n n' : ℕ} (P₁ : Profile n) (P₂ : Profile n') {w : ℕ}
    (hspan : Prof.span P₂ = Prof.span P₁) (hw : w ≤ Prof.span P₁)
    (cF : IsCut (Prof.properPaddedInverse P₁) (w + 1))
    (cFT : IsCut (antiT (Prof.properPaddedInverse P₁)) (w + 1))
    (cH : IsCut (castBoard P₂ hspan) (w + 1))
    (cHT : IsCut (antiT (castBoard P₂ hspan)) (w + 1))
    (hwF : ∀ j, j ≤ w → wordX P₁.cells j = wordX P₂.cells j ∧ wordY P₁.cells j = wordY P₂.cells j)
    (hwL : ∀ j, j ≤ w → wordX P₁.cells (Prof.span P₁ - j) = wordX P₂.cells (Prof.span P₂ - j) ∧
      wordY P₁.cells (Prof.span P₁ - j) = wordY P₂.cells (Prof.span P₂ - j))
    {CF IF CH IH : Finset (Fin (Prof.span P₁ + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span P₁) jtSeries) (Prof.properPaddedInverse P₁) CF IF)
    (hH : IsPaddedInverse (mulMat (Prof.span P₁) jtSeries) (castBoard P₂ hspan) CH IH)
    {eF : CF ≃ IF} {e : CH ≃ IH}
    (heF : ∀ c d : CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
    (hwF' : ∀ c : CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ))
    (he : ∀ c d : CH, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
      ((e c : Fin (Prof.span P₁ + 1)) : ℕ) < ((e d : Fin (Prof.span P₁ + 1)) : ℕ))
    (hweak : ∀ c : CH, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
      ((e c : Fin (Prof.span P₁ + 1)) : ℕ))
    (s : Lambda) {y : ℕ} (hy : y ≤ w) :
    (y ∈ startsColor e s ↔ y ∈ startsColor eF s) ∧
      (y ∈ startsColor (turnPair e) s ↔ y ∈ startsColor (turnPair eF) s) := by
  have hw0 : 0 + (w + 1) ≤ Prof.span P₁ + 1 := by omega
  obtain ⟨h0H, hlH⟩ := n17_cast_sel P₂ hspan hH
  obtain ⟨c1, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse P₁)
  subst c1 c2
  obtain ⟨d1, d2⟩ := padded_sel_unique hH (castBoard_padded P₂ hspan)
  subst d1 d2
  have hF0 := Prof.isPaddedInverse_properPaddedInverse P₁
  obtain ⟨hF', -, -⟩ := board_antiT hF0 (Prof.properPadded_zero_notMem P₁)
    (Prof.properPadded_last_notMem P₁)
  obtain ⟨hH', -, -⟩ := board_antiT hH h0H hlH
  have colsF : ∀ x, x ≤ w → (x ∈ profCols P₁ ↔ x ∈ profCols P₂) := fun x hx =>
    col_flag_of_word P₁ P₂ x x (by omega) (by omega) (hwF x hx).2 Iff.rfl
  have rowsF : ∀ x, x ≤ w → (x ∈ profRows P₁ ↔ x ∈ profRows P₂) := fun x hx =>
    row_flag_of_word P₁ P₂ x x (by omega) (by omega) (hwF x hx).1
      ⟨fun h => by omega, fun h => by omega⟩
  have colsL : ∀ x, x ≤ w → (Prof.span P₁ - x ∈ profCols P₁ ↔ Prof.span P₁ - x ∈ profCols P₂) :=
    fun x hx => by
      have := col_flag_of_word P₁ P₂ (Prof.span P₁ - x) (Prof.span P₂ - x) (by omega) (by omega)
        (hwL x hx).2 ⟨fun h => by omega, fun h => by omega⟩
      rwa [hspan] at this
  have rowsL : ∀ x, x ≤ w → (Prof.span P₁ - x ∈ profRows P₁ ↔ Prof.span P₁ - x ∈ profRows P₂) :=
    fun x hx => by
      have := row_flag_of_word P₁ P₂ (Prof.span P₁ - x) (Prof.span P₂ - x) (by omega) (by omega)
        (hwL x hx).1 ⟨fun h => by omega, fun h => by omega⟩
      rwa [hspan] at this
  have b1 : ∀ {C' I' : Finset (Fin (Prof.span P₁ + 1))} (e' : C' ≃ I')
      (he' : ∀ c d : C', ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((e' c : Fin (Prof.span P₁ + 1)) : ℕ) < ((e' d : Fin (Prof.span P₁ + 1)) : ℕ)),
      ∀ c : C', ((c : Fin (Prof.span P₁ + 1)) : ℕ) < 0 → ((e' c : Fin (Prof.span P₁ + 1)) : ℕ) < 0 :=
    fun e' _ c hc => by omega
  constructor
  · -- plain reading
    have hbF := balanced_of_isCut heF hwF' hF (by simpa using cF : IsCut (Prof.properPaddedInverse P₁) (0 + (w + 1)))
    have hbH := balanced_of_isCut he hweak hH (by simpa using cH : IsCut (castBoard P₂ hspan) (0 + (w + 1)))
    have hb0F := b1 eF heF
    have hb0H := b1 e he
    have hC : (Finset.univ.filter fun j => winEmb 0 w hw0 j ∈
        Finset.univ.image (Prof.properCol P₁)) =
        (Finset.univ.filter fun j => winEmb 0 w hw0 j ∈
          Finset.univ.filter fun j : Fin (Prof.span P₁ + 1) => (j : ℕ) ∈ profCols P₂) := by
      ext x
      rw [Finset.mem_filter, Finset.mem_filter, mem_imageCol_iff]
      simp only [winEmb, Finset.mem_univ, true_and, Finset.mem_filter]
      rw [zero_add]; exact colsF x (by have := x.2; omega)
    have hI : (Finset.univ.filter fun j => winEmb 0 w hw0 j ∈
        Finset.univ.image (Prof.properRow P₁)) =
        (Finset.univ.filter fun j => winEmb 0 w hw0 j ∈
          Finset.univ.filter fun j : Fin (Prof.span P₁ + 1) => (j : ℕ) ∈ profRows P₂) := by
      ext x
      rw [Finset.mem_filter, Finset.mem_filter, mem_imageRow_iff]
      simp only [winEmb, Finset.mem_univ, true_and, Finset.mem_filter]
      rw [zero_add]; exact rowsF x (by have := x.2; omega)
    have := startsColor_window_shift (m := Prof.span P₁) (m' := Prof.span P₁) (a := 0) (a' := 0)
      (w := w) hw0 hw0 heF he (hwin_of_balanced hwF' hb0F hbF) hb0F hbF
      (hwin_of_balanced hweak hb0H hbH) hb0H hbH hC hI s y (by omega)
    simp only [zero_add] at this
    exact this.symm
  · -- turned reading
    have hbF := balanced_of_isCut (turnPair_mono eF heF) (turnPair_weak eF hwF') hF'
      (by simpa using cFT : IsCut (antiT (Prof.properPaddedInverse P₁)) (0 + (w + 1)))
    have hbH := balanced_of_isCut (turnPair_mono e he) (turnPair_weak e hweak) hH'
      (by simpa using cHT : IsCut (antiT (castBoard P₂ hspan)) (0 + (w + 1)))
    have hb0F := b1 (turnPair eF) (turnPair_mono eF heF)
    have hb0H := b1 (turnPair e) (turnPair_mono e he)
    have hC : (Finset.univ.filter fun j => winEmb 0 w hw0 j ∈
        (Finset.univ.image (Prof.properRow P₁)).map Fin.revPerm.toEmbedding) =
        (Finset.univ.filter fun j => winEmb 0 w hw0 j ∈
          (Finset.univ.filter fun j : Fin (Prof.span P₁ + 1) => (j : ℕ) ∈ profRows P₂).map
            Fin.revPerm.toEmbedding) := by
      ext x
      rw [Finset.mem_filter, Finset.mem_filter, mem_map_rev_iff, mem_map_rev_iff,
        mem_imageRow_iff]
      simp only [winEmb, Finset.mem_univ, true_and, Fin.val_rev, Finset.mem_filter]
      have := rowsL x (by have := x.2; omega)
      have e : Prof.span P₁ + 1 - (0 + (x : ℕ) + 1) = Prof.span P₁ - x := by omega
      rw [e]; exact this
    have hI : (Finset.univ.filter fun j => winEmb 0 w hw0 j ∈
        (Finset.univ.image (Prof.properCol P₁)).map Fin.revPerm.toEmbedding) =
        (Finset.univ.filter fun j => winEmb 0 w hw0 j ∈
          (Finset.univ.filter fun j : Fin (Prof.span P₁ + 1) => (j : ℕ) ∈ profCols P₂).map
            Fin.revPerm.toEmbedding) := by
      ext x
      rw [Finset.mem_filter, Finset.mem_filter, mem_map_rev_iff, mem_map_rev_iff,
        mem_imageCol_iff]
      simp only [winEmb, Finset.mem_univ, true_and, Fin.val_rev, Finset.mem_filter]
      have := colsL x (by have := x.2; omega)
      have e : Prof.span P₁ + 1 - (0 + (x : ℕ) + 1) = Prof.span P₁ - x := by omega
      rw [e]; exact this
    have := startsColor_window_shift (m := Prof.span P₁) (m' := Prof.span P₁) (a := 0) (a' := 0)
      (w := w) hw0 hw0 (turnPair_mono eF heF) (turnPair_mono e he)
      (hwin_of_balanced (turnPair_weak eF hwF') hb0F hbF) hb0F hbF
      (hwin_of_balanced (turnPair_weak e hweak) hb0H hbH) hb0H hbH hC hI s y (by omega)
    simp only [zero_add] at this
    exact this.symm

end SkewRestorationClock.Cell
