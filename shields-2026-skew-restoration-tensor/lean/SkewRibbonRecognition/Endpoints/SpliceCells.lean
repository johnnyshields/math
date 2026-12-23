-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/SpliceCells.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/SpliceCells.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/SpliceCells.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.SpliceHeights
import SkewRibbonRecognition.Endpoints.WordHeights

/-!
# The cell diagram of a splice

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`).

The cell diagram of the splice `K ◁ B` of connected normalized beta diagrams is connected of span
`K.row 0 + B.row 0`; below the span `c = B.row 0` of `B` its words and heights are those of `B`, and
at `c + k` those of `K` at `k` (the height read through the splice height of `B` at `c - 1`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewRibbonRecognition.Comparison

variable {k b : ℕ} (K : BetaDiagram (k + 1)) (B : BetaDiagram (b + 1)) (hK : IsNorm K)
  (hB : IsNorm B) (hKc : K.Connected) (hBc : B.Connected)

theorem splice_row_zero : (splice K B hK hB).row 0 = K.row 0 + B.row 0 := by
  change spliceRow K B 0 = _
  rw [spliceRow_top K B 0 (by simp)]; simp; ring

include hKc hBc

theorem splice_cells_connected : IsConnectedSkew (betaCells (splice K B hK hB)) :=
  betaCells_connected _ (splice_norm K B hK hB) (splice_connected K B hK hB hKc hBc)

theorem splice_cells_span : (span (betaCells (splice K B hK hB)) : ℤ) = K.row 0 + B.row 0 := by
  rw [span_betaCells _ (splice_norm K B hK hB) (splice_connected K B hK hB hKc hBc),
    splice_row_zero]

theorem splice_cells_wordB_low {x : ℤ} (h1 : 1 ≤ x) (h2 : x < B.row 0) :
    SkewGluing.wordB (betaCells (splice K B hK hB)) x = (betaWord B x).2 := by
  have hrow := splice_row_zero K B hK hB
  have := top_pos K hK
  rw [wordB_betaCells _ (splice_norm K B hK hB) (splice_connected K B hK hB hKc hBc) h1
    (by omega), betaWord_splice_low K B hK hB (by omega) h2]

theorem splice_cells_wordA_low {x : ℤ} (h1 : 1 ≤ x) (h2 : x < B.row 0) :
    SkewGluing.wordA (betaCells (splice K B hK hB)) x = (betaWord B x).1 := by
  have hrow := splice_row_zero K B hK hB
  have := top_pos K hK
  rw [wordA_betaCells _ (splice_norm K B hK hB) (splice_connected K B hK hB hKc hBc) h1
    (by omega), betaWord_splice_low K B hK hB (by omega) h2]

theorem splice_cells_wordB_high {x : ℤ} (h1 : 1 ≤ x) (h2 : x < K.row 0) :
    SkewGluing.wordB (betaCells (splice K B hK hB)) (x + B.row 0) = (betaWord K x).2 := by
  have hrow := splice_row_zero K B hK hB
  have := top_pos B hB
  rw [wordB_betaCells _ (splice_norm K B hK hB) (splice_connected K B hK hB hKc hBc) (by omega)
    (by omega), betaWord_splice_high K B hK hB (by omega)]

theorem splice_cells_wordA_high {x : ℤ} (h1 : 1 ≤ x) (h2 : x < K.row 0) :
    SkewGluing.wordA (betaCells (splice K B hK hB)) (x + B.row 0) = (betaWord K x).1 := by
  have hrow := splice_row_zero K B hK hB
  have := top_pos B hB
  rw [wordA_betaCells _ (splice_norm K B hK hB) (splice_connected K B hK hB hKc hBc) (by omega)
    (by omega), betaWord_splice_high K B hK hB (by omega)]

omit hKc hBc

theorem heightAt_betaCells {n : ℕ} (D : BetaDiagram (n + 1)) (hN : IsNorm D) (hc : D.Connected)
    {x : ℤ} (h0 : 0 ≤ x) (h1 : x < D.row 0) : heightAt (betaCells D) x = bh D x := by
  have hs := span_betaCells D hN hc
  rw [heightAt_eq (betaCells_connected D hN hc) h0 (by omega),
    ← hwd_eq_height (betaCells_connected D hN hc) h0 (by omega), hwd_betaCells D hN hc h0 h1]

end SkewRibbonRecognition.Endpoints
