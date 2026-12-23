/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2CapChart.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2CapGlobal

/-!
# `CapStarts` on a chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "unchanged in the initial caps: clipping alters only the first
component and cannot create this largest span."

`capStarts_of_chart`: on the source of a proper legal chart with ribbon outer, if no signature of span
above `d` occurs at an internal window `t p` in either reading and `s` is a prime color of span `d`, the
starts of `s` in the initial head, in either reading, are the starts of the internal head at `t p` except the
start at the local position `0` (`CapStarts`).  The proof is `capStarts_global` for the plain and the turned
board, with `chart_alt_plain`, `chart_alt_turn` (the cap table) and `first_component_le`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon

/-- **The initial head against the internal head `t` on a chart.** -/
theorem capStarts_of_chart {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur)
    {CF IF : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (eF : CF ≃ IF)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D) {s : Lambda} {d : ℕ} (hs : Prime s)
    (hCS : ColorSpan s d)
    (hmaxP : ∀ d', d < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse PF) (t * p) d')
    (hmaxT : ∀ d', d < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d') :
    CapStarts eF s p χ.ω.width t := by
  classical
  obtain ⟨c1, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  subst c1 c2
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  obtain ⟨hm', cutsF, cutsG, -, -⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
  have h0F := Prof.properPadded_zero_notMem PF
  have hlF := Prof.properPadded_last_notMem PF
  obtain ⟨hF2, h0T, hlT⟩ := board_antiT hF h0F hlF
  have heT := turnPair_mono eF heF
  have hwT := turnPair_weak eF hwF
  have bal : ∀ j, j ≤ span χ.D →
      (∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < j * p → ((eF c : Fin (Prof.span PF + 1)) : ℕ) < j * p) ∧
      (∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < j * p + (χ.ω.width + 1) →
          ((eF c : Fin (Prof.span PF + 1)) : ℕ) < j * p + (χ.ω.width + 1)) := fun j hj =>
    ⟨balanced_of_isCut heF hwF hF (cutsF _ ⟨j, hj, rfl⟩).1,
      balanced_of_isCut heF hwF hF (cutsF _ ⟨j, hj, rfl⟩).2⟩
  have hsplit : ∀ j, j ≤ span χ.D → (span χ.D - j) * p + j * p = span χ.D * p := fun j hj => by
    rw [← Nat.add_mul]; congr 1; omega
  have balT : ∀ j, j ≤ span χ.D →
      (∀ c : (Finset.univ.image (Prof.properRow PF)).map Fin.revPerm.toEmbedding,
        ((c : Fin (Prof.span PF + 1)) : ℕ) < j * p →
          ((turnPair eF c : (Finset.univ.image (Prof.properCol PF)).map Fin.revPerm.toEmbedding) :
            Fin (Prof.span PF + 1)).val < j * p) ∧
      (∀ c : (Finset.univ.image (Prof.properRow PF)).map Fin.revPerm.toEmbedding,
        ((c : Fin (Prof.span PF + 1)) : ℕ) < j * p + (χ.ω.width + 1) →
          ((turnPair eF c : (Finset.univ.image (Prof.properCol PF)).map Fin.revPerm.toEmbedding) :
            Fin (Prof.span PF + 1)).val < j * p + (χ.ω.width + 1)) := fun j hj => by
    have h1 := hsplit j hj
    refine ⟨fun c hc => turn_cut eF (D := (span χ.D - j) * p + (χ.ω.width + 1)) (k := j * p)
        (by omega) (bal (span χ.D - j) (by omega)).2 c hc,
      fun c hc => turn_cut eF (D := (span χ.D - j) * p) (k := j * p + (χ.ω.width + 1))
        (by omega) (bal (span χ.D - j) (by omega)).1 c hc⟩
  have hb01 : ∀ c : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) < 0 → ((eF c : Fin (Prof.span PF + 1)) : ℕ) < 0 :=
    fun c hc => absurd hc (Nat.not_lt_zero _)
  have hb02 : ∀ c : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) < 0 + (χ.ω.width + 1) →
        ((eF c : Fin (Prof.span PF + 1)) : ℕ) < 0 + (χ.ω.width + 1) := fun c hc => by
    have := (bal 0 (Nat.zero_le _)).2 c (by simpa using hc)
    simpa using this
  have hT01 : ∀ c : (Finset.univ.image (Prof.properRow PF)).map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span PF + 1)) : ℕ) < 0 →
        ((turnPair eF c : (Finset.univ.image (Prof.properCol PF)).map Fin.revPerm.toEmbedding) :
          Fin (Prof.span PF + 1)).val < 0 := fun c hc => absurd hc (Nat.not_lt_zero _)
  have hT02 : ∀ c : (Finset.univ.image (Prof.properRow PF)).map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span PF + 1)) : ℕ) < 0 + (χ.ω.width + 1) →
        ((turnPair eF c : (Finset.univ.image (Prof.properCol PF)).map Fin.revPerm.toEmbedding) :
          Fin (Prof.span PF + 1)).val < 0 + (χ.ω.width + 1) := fun c hc => by
    have := (balT 0 (Nat.zero_le _)).2 c (by simpa using hc)
    simpa using this
  have htp : t * p ≤ span χ.D * p := Nat.mul_le_mul_right p ht.le
  have plain := capStarts_global (a₀ := t * p) (σ := d) (w := χ.ω.width) heF hwF hF hs hCS
    (by omega) (by omega) hb01 hb02 (bal t ht.le).1 (bal t ht.le).2 h0F
    (chart_alt_plain hχ hF' hD PF v hFeq eF hwF ht1 ht hb01 hb02 (bal t ht.le).1 (bal t ht.le).2)
    hmaxP
  have turned := capStarts_global (e := turnPair eF) (L := antiT (Prof.properPaddedInverse PF))
    (a₀ := t * p) (σ := d) (w := χ.ω.width) heT hwT hF2 hs hCS (by omega) (by omega) hT01 hT02
    (balT t ht.le).1 (balT t ht.le).2 h0T
    (chart_alt_turn hχ hF' hD PF v hFeq eF hwF ht1 ht (bal (span χ.D) le_rfl).1
      (bal (span χ.D) le_rfl).2 (bal (span χ.D - t) (by omega)).1 (bal (span χ.D - t) (by omega)).2
      hT01 hT02 (balT t ht.le).1 (balT t ht.le).2)
    hmaxT
  exact ⟨fun y hy => plain y hy, fun y hy => turned y hy⟩

end SkewRestorationClock.Operators
