/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/WordFlags.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.WindowLists
import SkewRestorationClock.Ribbon.WindowShift
import SkewRestorationClock.Ribbon.SortedPairing
import SkewRestorationClock.Ribbon.WeakHeight

/-!
# Equal words on two windows give equal starts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:private-count`: "The opposite private square has count `m` by
repetition"): when the words `X`, `Y` of two proper boards agree on two windows of the same length
that avoid the omitted positions, the selected rows and columns of the two windows agree
(`winSel_rows_congr`, `winSel_cols_congr`), so the starts of every color in the two windows agree up
to the shift of the window offsets (`starts_repeat_of_words`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words

section Words

variable {n n' : ℕ} (P : Profile n) (P' : Profile n')

/-- **Equal `Y` words give equal selected columns.** -/
theorem winSel_cols_congr {a a' w : ℕ} (hw : a + (w + 1) ≤ Prof.span P + 1)
    (hw' : a' + (w + 1) ≤ Prof.span P' + 1) (ha : 0 < a) (ha' : 0 < a')
    (hY : ∀ x, x ≤ w → wordY P.cells (a + x) = wordY P'.cells (a' + x)) :
    winSel a w hw (Finset.univ.image (Prof.properCol P)) =
      winSel a' w hw' (Finset.univ.image (Prof.properCol P')) := by
  ext x
  rw [mem_winSel_cols, mem_winSel_cols]
  have := hY x (by have := x.2; omega)
  constructor
  · rintro ⟨h1, -⟩; exact ⟨by rw [← this]; exact h1, by omega⟩
  · rintro ⟨h1, -⟩; exact ⟨by rw [this]; exact h1, by omega⟩

/-- **Equal `X` words give equal selected rows.** -/
theorem winSel_rows_congr {a a' w : ℕ} (hw : a + (w + 1) ≤ Prof.span P + 1)
    (hw' : a' + (w + 1) ≤ Prof.span P' + 1) (hl : a + w < Prof.span P) (hl' : a' + w < Prof.span P')
    (hX : ∀ x, x ≤ w → wordX P.cells (a + x) = wordX P'.cells (a' + x)) :
    winSel a w hw (Finset.univ.image (Prof.properRow P)) =
      winSel a' w hw' (Finset.univ.image (Prof.properRow P')) := by
  ext x
  rw [mem_winSel_rows, mem_winSel_rows]
  have := hX x (by have := x.2; omega)
  have hx := x.2
  constructor
  · rintro ⟨h1, -⟩; exact ⟨by rw [← this]; exact h1, by omega⟩
  · rintro ⟨h1, -⟩; exact ⟨by rw [this]; exact h1, by omega⟩

end Words

section Starts

variable {m m' : ℕ}

/-- **Repeated words give repeated starts.**  Two proper boards (padded inverses of `M_H` with the
sorted pairings `e`, `e'`) are cut at both ends of windows of the same length whose selected rows and
columns agree: the starts of every color in the two windows agree after the shift of the offsets. -/
theorem starts_repeat_of_sel
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    {L' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField} {C' I' : Finset (Fin (m' + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hL' : IsPaddedInverse (mulMat m' jtSeries) L' C' I')
    (e : C ≃ I) (e' : C' ≃ I')
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (he' : ∀ c d : C', ((c : Fin (m' + 1)) : ℕ) < (d : Fin (m' + 1)) →
      ((e' c : Fin (m' + 1)) : ℕ) < ((e' d : Fin (m' + 1)) : ℕ))
    {a a' w : ℕ} (hw : a + (w + 1) ≤ m + 1) (hw' : a' + (w + 1) ≤ m' + 1)
    (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1)))
    (hc1' : IsCut L' a') (hc2' : IsCut L' (a' + (w + 1)))
    (hC : winSel a w hw C = winSel a' w hw' C') (hI : winSel a w hw I = winSel a' w hw' I')
    (s : Lambda) (y : ℕ) (hy : y < w + 1) :
    a + y ∈ startsColor e s ↔ a' + y ∈ startsColor e' s := by
  have hweak := padded_col_le_row hL e he
  have hweak' := padded_col_le_row hL' e' he'
  have hb1 := balanced_of_isCut he hweak hL hc1
  have hb2 := balanced_of_isCut he hweak hL hc2
  have hb1' := balanced_of_isCut he' hweak' hL' hc1'
  have hb2' := balanced_of_isCut he' hweak' hL' hc2'
  exact startsColor_window_shift hw hw' he he' (hwin_of_balanced hweak hb1 hb2) hb1 hb2
    (hwin_of_balanced hweak' hb1' hb2') hb1' hb2' hC hI s y hy

end Starts

section Private

variable {n : ℕ} (P : Profile n)

/-- **A nonvarying residue repeats the word.**  Two positions of the same residue modulo `p`, at
which the labeled residue does not vary on the word pair of the profile, carry the same bit. -/
theorem wordX_eq_of_nonvarying {p k k' : ℕ} (hk : k ≤ Prof.span P) (hk' : k' ≤ Prof.span P)
    (hkk : k % p = k' % p)
    (hnv : ¬ Varies (Prof.span P) p (wordX P.cells) (wordY P.cells) Label.X (k % p)) :
    wordX P.cells k = wordX P.cells k' :=
  not_varies_iff.mp hnv k k' hk hk' rfl hkk.symm

theorem wordY_eq_of_nonvarying {p k k' : ℕ} (hk : k ≤ Prof.span P) (hk' : k' ≤ Prof.span P)
    (hkk : k % p = k' % p)
    (hnv : ¬ Varies (Prof.span P) p (wordX P.cells) (wordY P.cells) Label.Y (k % p)) :
    wordY P.cells k = wordY P.cells k' :=
  not_varies_iff.mp hnv k k' hk hk' rfl hkk.symm

/-- **Private windows of one profile repeat.**  Two windows of the same length `w + 1` with starts
congruent modulo `p`, avoiding the omitted positions, on which no residue varies for either label,
have equal selected rows and columns. -/
theorem winSel_repeat_private {p a a' w : ℕ} (hw : a + (w + 1) ≤ Prof.span P + 1)
    (hw' : a' + (w + 1) ≤ Prof.span P + 1) (ha : 0 < a) (ha' : 0 < a')
    (hl : a + w < Prof.span P) (hl' : a' + w < Prof.span P) (haa : a % p = a' % p)
    (hnvX : ∀ x, x ≤ w →
      ¬ Varies (Prof.span P) p (wordX P.cells) (wordY P.cells) Label.X ((a + x) % p))
    (hnvY : ∀ x, x ≤ w →
      ¬ Varies (Prof.span P) p (wordX P.cells) (wordY P.cells) Label.Y ((a + x) % p)) :
    winSel a w hw (Finset.univ.image (Prof.properRow P)) =
        winSel a' w hw' (Finset.univ.image (Prof.properRow P)) ∧
      winSel a w hw (Finset.univ.image (Prof.properCol P)) =
        winSel a' w hw' (Finset.univ.image (Prof.properCol P)) := by
  have hmod : ∀ x, (a + x) % p = (a' + x) % p := fun x => by
    rw [Nat.add_mod, haa, ← Nat.add_mod]
  exact ⟨winSel_rows_congr P P hw hw' hl hl' fun x hx =>
      wordX_eq_of_nonvarying P (by omega) (by omega) (hmod x) (hnvX x hx),
    winSel_cols_congr P P hw hw' ha ha' fun x hx =>
      wordY_eq_of_nonvarying P (by omega) (by omega) (hmod x) (hnvY x hx)⟩

end Private

end SkewRestorationClock.Ribbon
