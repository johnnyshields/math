/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsEndSelPairs.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Strip.WordsEndSel
import SkewRestorationClock.Strip.WordsPrivM6Child
import SkewRestorationClock.Cell.PairP4W1
import SkewRestorationClock.Strip.WordsPairP4W2M6
import SkewRestorationClock.Cell.Pair20Grid
import SkewRestorationClock.Cell.PairN20b
import SkewRestorationClock.Windows.BordersWinPairPeriod

/-!
# `EndSelAgree` of the cell and of the mate at the one-cell-child pairs

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`).

`endSel_of_composite_occ`: for a profile `P` that is a translate of a composite `ω ∘ A` with the
large heights of `LargeHeights`, the first occurrence of a prime of span `p + w` has cell a
translate of `ω ∘ cellD`, and if `ω ∘ cellD` and `ω ∘ A` have the same first and last `p` closed
words then `EndSelAgree (compProfile (O.flags.comp 0 hr)) P (p - 1)`.  The instances are the mates
of the pairs `m6` (`p = 4`, `w = 1`), the `N = 17` pair (`p = 4`, `w = 1`), `q4` and `n6`
(`p = 4`, `w = 2`), `N = 20` and `b20` (`p = 3`, `w = 2`), each for every `Setting` of the pair.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Probes SkewRestorationClock.Cell PowerSeries

/-- **The first-occurrence cell and the mate have equal end selections** when their composite words
agree at both ends. -/
theorem endSel_of_composite_occ {n : ℕ} {P : Profile n} {f : Lambda} {s p : ℕ} {ω : MarkedInner}
    {A : Diagram} (O : ProfileOcc P f s) (hω : ω.IsLegal) (hper : ω.period = p) (hp2 : 2 ≤ p)
    (hA : IsConnectedSkew A) (hv : ∃ v, ω.compose A = translate v P.cells)
    (hLH : LargeHeights (ω.compose A) p ω.width (Prof.span P)) (hs : s = 1 * p + ω.width)
    (hw : ω.width < p) (hpP : p ≤ Prof.span P) (hr : 0 < O.r)
    (hspc : Prof.span (compProfile (O.flags.comp 0 hr)) = s)
    (h : ∀ k < p, wordX (ω.compose cellD) k = wordX (ω.compose A) k ∧
      wordY (ω.compose cellD) k = wordY (ω.compose A) k ∧
      wordX (ω.compose cellD) (span (ω.compose cellD) - k) =
        wordX (ω.compose A) (span (ω.compose A) - k) ∧
      wordY (ω.compose cellD) (span (ω.compose cellD) - k) =
        wordY (ω.compose A) (span (ω.compose A) - k)) :
    EndSelAgree (compProfile (O.flags.comp 0 hr)) P (p - 1) := by
  obtain ⟨v, hv'⟩ := hv
  obtain ⟨D, hD, hsD, u, hu⟩ := exists_composite_occ P O hω hper hp2 hA (eq_translate_symm hv')
    hLH le_rfl hs hr
  obtain ⟨w0, hw0⟩ := eq_translate_of_bits cellD_connected hD (by rw [hsD, cellD_span])
    (fun k hk1 hk2 => by rw [cellD_span] at hk2; omega)
    (fun k hk1 hk2 => by rw [cellD_span] at hk2; omega)
  have hcell : (compProfile (O.flags.comp 0 hr)).cells =
      translate (u + ω.outerShift w0) (ω.compose cellD) := by
    rw [hu, hw0, MarkedInner.compose_translate_outer w0 cellD_nonempty ω, translate_translate]
  have hC := hω.isConnectedSkew_compose cellD_connected
  have hC' := hω.isConnectedSkew_compose hA
  exact endSelAgree_of_composite_words (B := ω.compose cellD) (C := ω.compose A) hcell
    (eq_translate_symm hv') hC hC' (by omega) (by omega) (by omega) h (by omega) (by omega)

theorem m6_endWords : ∀ k < 4,
    wordX (markP4W1.compose cellD) k = wordX (markP4W1.compose m6MateOuter) k ∧
    wordY (markP4W1.compose cellD) k = wordY (markP4W1.compose m6MateOuter) k ∧
    wordX (markP4W1.compose cellD) (span (markP4W1.compose cellD) - k) =
      wordX (markP4W1.compose m6MateOuter) (span (markP4W1.compose m6MateOuter) - k) ∧
    wordY (markP4W1.compose cellD) (span (markP4W1.compose cellD) - k) =
      wordY (markP4W1.compose m6MateOuter) (span (markP4W1.compose m6MateOuter) - k) := by
  decide +kernel

/-- **`EndSelAgree` at the `m6` pair**, for every `Setting` of the pair. -/
theorem m6_endSel {f : Lambda} (S : Windows.Setting 4 1 5 f m6Src m6Mate) (hr : 0 < S.O₂.r) :
    EndSelAgree (compProfile (S.O₂.flags.comp 0 hr)) m6Mate (4 - 1) :=
  endSel_of_composite_occ (A := m6MateOuter) S.O₂ markP4W1_legal markP4W1_period (by norm_num)
    m6_outers.2.1 m6Mate_hv
    (by rw [m6Mate_span, markP4W1_width]; exact m6_largeHeights_mate)
    (by rw [markP4W1_width]) (by rw [markP4W1_width]; norm_num)
    (by rw [m6Mate_span]; norm_num) hr (S.span_comp₂ hr) m6_endWords

theorem matP4Mate_composite :
    SkewGluing.normalize p4Mate.cells = SkewGluing.normalize (markP4W1.compose matP4) := by
  decide +kernel

/-- The mate of the `N = 17` pair is a translate of the composite `markP4W1 ∘ matP4`. -/
theorem matP4Mate_hv : ∃ v, markP4W1.compose matP4 = translate v p4Mate.cells :=
  exists_translate_of_normalize_eq matP4Mate_composite.symm

theorem k4_endWords : ∀ k < 4,
    wordX (markP4W1.compose cellD) k = wordX (markP4W1.compose matP4) k ∧
    wordY (markP4W1.compose cellD) k = wordY (markP4W1.compose matP4) k ∧
    wordX (markP4W1.compose cellD) (span (markP4W1.compose cellD) - k) =
      wordX (markP4W1.compose matP4) (span (markP4W1.compose matP4) - k) ∧
    wordY (markP4W1.compose cellD) (span (markP4W1.compose cellD) - k) =
      wordY (markP4W1.compose matP4) (span (markP4W1.compose matP4) - k) := by
  decide +kernel

/-- **`EndSelAgree` at the `N = 17` pair**, for every `Setting` of the pair. -/
theorem k4_endSel {f : Lambda} (S : Windows.Setting 4 1 (9 - 4) f p4Src p4Mate)
    (hr : 0 < S.O₂.r) :
    EndSelAgree (compProfile (S.O₂.flags.comp 0 hr)) p4Mate (4 - 1) :=
  endSel_of_composite_occ (A := matP4) S.O₂ markP4W1_legal markP4W1_period (by norm_num)
    outers_connected.2.1 matP4Mate_hv
    (by rw [p4Mate_span, markP4W1_width]; exact p4w1_mat_largeHeights)
    (by rw [markP4W1_width]) (by rw [markP4W1_width]; norm_num)
    (by rw [p4Mate_span]; norm_num) hr (S.span_comp₂ hr) k4_endWords

theorem q4_endWords : ∀ k < 4,
    wordX (markP4W2.compose cellD) k = wordX (markP4W2.compose matP4) k ∧
    wordY (markP4W2.compose cellD) k = wordY (markP4W2.compose matP4) k ∧
    wordX (markP4W2.compose cellD) (span (markP4W2.compose cellD) - k) =
      wordX (markP4W2.compose matP4) (span (markP4W2.compose matP4) - k) ∧
    wordY (markP4W2.compose cellD) (span (markP4W2.compose cellD) - k) =
      wordY (markP4W2.compose matP4) (span (markP4W2.compose matP4) - k) := by
  decide +kernel

/-- **`EndSelAgree` at the `q4` pair**, for every `Setting` of the pair. -/
theorem q4_endSel {f : Lambda} (S : Windows.Setting 4 2 6 f q4Src q4Mate) (hr : 0 < S.O₂.r) :
    EndSelAgree (compProfile (S.O₂.flags.comp 0 hr)) q4Mate (4 - 1) :=
  endSel_of_composite_occ (A := matP4) S.O₂ markP4W2_legal markP4W2_period (by norm_num)
    outers_connected.2.1 q4Mate_hv
    (by rw [q4Mate_span, markP4W2_width]; exact p4w2_mat_largeHeights)
    (by rw [markP4W2_width]) (by rw [markP4W2_width]; norm_num)
    (by rw [q4Mate_span]; norm_num) hr (S.span_comp₂ hr) q4_endWords

theorem n6_endWords : ∀ k < 4,
    wordX (markP4W2.compose cellD) k = wordX (markP4W2.compose m6MateOuter) k ∧
    wordY (markP4W2.compose cellD) k = wordY (markP4W2.compose m6MateOuter) k ∧
    wordX (markP4W2.compose cellD) (span (markP4W2.compose cellD) - k) =
      wordX (markP4W2.compose m6MateOuter) (span (markP4W2.compose m6MateOuter) - k) ∧
    wordY (markP4W2.compose cellD) (span (markP4W2.compose cellD) - k) =
      wordY (markP4W2.compose m6MateOuter) (span (markP4W2.compose m6MateOuter) - k) := by
  decide +kernel

theorem n6_largeHeights_mate : LargeHeights (markP4W2.compose m6MateOuter) 4 2 26 :=
  largeHeights_of_key (by decide +kernel)

/-- **`EndSelAgree` at the `n6` pair**, for every `Setting` of the pair. -/
theorem n6_endSel {f : Lambda} (S : Windows.Setting 4 2 6 f n6Src n6Mate) (hr : 0 < S.O₂.r) :
    EndSelAgree (compProfile (S.O₂.flags.comp 0 hr)) n6Mate (4 - 1) :=
  endSel_of_composite_occ (A := m6MateOuter) S.O₂ markP4W2_legal markP4W2_period (by norm_num)
    m6_outers.2.1 n6Mate_hv
    (by rw [n6Mate_span, markP4W2_width]; exact n6_largeHeights_mate)
    (by rw [markP4W2_width]) (by rw [markP4W2_width]; norm_num)
    (by rw [n6Mate_span]; norm_num) hr (S.span_comp₂ hr) n6_endWords

theorem n20_endWords : ∀ k < 3,
    wordX (pairMark'.compose cellD) k = wordX (pairMark'.compose matOuter) k ∧
    wordY (pairMark'.compose cellD) k = wordY (pairMark'.compose matOuter) k ∧
    wordX (pairMark'.compose cellD) (span (pairMark'.compose cellD) - k) =
      wordX (pairMark'.compose matOuter) (span (pairMark'.compose matOuter) - k) ∧
    wordY (pairMark'.compose cellD) (span (pairMark'.compose cellD) - k) =
      wordY (pairMark'.compose matOuter) (span (pairMark'.compose matOuter) - k) := by
  decide +kernel

theorem n20_largeHeights_mate : LargeHeights (pairMark'.compose matOuter) 3 2 20 :=
  largeHeights_of_key (by decide +kernel)

/-- **`EndSelAgree` at the `N = 20` pair**, for every `Setting` of the pair. -/
theorem n20_endSel {f : Lambda} (S : Windows.Setting 3 2 (11 - 6) f pairSrc pairMate)
    (hr : 0 < S.O₂.r) :
    EndSelAgree (compProfile (S.O₂.flags.comp 0 hr)) pairMate (3 - 1) :=
  endSel_of_composite_occ (A := matOuter) S.O₂ pairMark'_legal pairMark'_period (by norm_num)
    (by decide +kernel)
    ⟨(0, 0), by rw [pairMate_cells]; exact (Windows.translate_zero_diagram _).symm⟩
    (by rw [pairMate_span, pairMark'_width]; exact n20_largeHeights_mate)
    (by rw [pairMark'_width]) (by rw [pairMark'_width]; norm_num)
    (by rw [pairMate_span]; norm_num) hr (S.span_comp₂ hr) n20_endWords

theorem b20_endWords : ∀ k < 3,
    wordX (pairMark.compose cellD) k = wordX (pairMark.compose b20OuterM) k ∧
    wordY (pairMark.compose cellD) k = wordY (pairMark.compose b20OuterM) k ∧
    wordX (pairMark.compose cellD) (span (pairMark.compose cellD) - k) =
      wordX (pairMark.compose b20OuterM) (span (pairMark.compose b20OuterM) - k) ∧
    wordY (pairMark.compose cellD) (span (pairMark.compose cellD) - k) =
      wordY (pairMark.compose b20OuterM) (span (pairMark.compose b20OuterM) - k) := by
  decide +kernel

theorem b20Mate_hv : ∃ v, pairMark.compose b20OuterM = translate v b20Mate.cells :=
  exists_translate_of_normalize_eq b20Mate_composite.symm

theorem b20_largeHeights_mate : LargeHeights (pairMark.compose b20OuterM) 3 2 20 :=
  largeHeights_of_key (by decide +kernel)

/-- **`EndSelAgree` at the `b20` pair**, for every `Setting` of the pair. -/
theorem b20_endSel {f : Lambda} (S : Windows.Setting 3 2 5 f b20Partner b20Mate)
    (hr : 0 < S.O₂.r) :
    EndSelAgree (compProfile (S.O₂.flags.comp 0 hr)) b20Mate (3 - 1) :=
  endSel_of_composite_occ (A := b20OuterM) S.O₂ pairMark_legal pairMark_period (by norm_num)
    b20OuterM_connected b20Mate_hv
    (by rw [b20Mate_span, pairMark_width]; exact b20_largeHeights_mate)
    (by rw [pairMark_width]) (by rw [pairMark_width]; norm_num)
    (by rw [b20Mate_span]; norm_num) hr (S.span_comp₂ hr) b20_endWords

end SkewRestorationClock.Strip
