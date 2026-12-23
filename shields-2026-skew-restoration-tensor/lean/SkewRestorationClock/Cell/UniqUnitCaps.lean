/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqUnitCaps.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.FreeStopCapsLoc
import SkewRestorationClock.Operators.Tied2CapUnit

/-!
# `CapStarts` for the unit color on a chart with the neutrality of two heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads» (`lem:unique-end`, `d = 0`): the starts of the
unit color in the initial head are those of the internal head `t p` except at the local position `0`.

`capStarts_unit_of_chart_loc` is `capStarts_of_chart_loc` for the color `1` (span `0`): the heights of the
outer at `t - 1, t` and `M - t - 1, M - t` and the cuts at the windows `0`, `t p`, `(M - t) p`, `M p`
replace the ribbon hypothesis, and no positive signature opens at the head `t` in either reading.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words Matrix HahnSeries PowerSeries

/-- **The initial head against the internal head `t` for the unit color, with the neutrality of two heads.** -/
theorem capStarts_unit_of_chart_loc {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) {r : ℕ}
    (PF : Profile (r + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    {CF IF : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (eF : CF ≃ IF)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D)
    (hjh : heightB χ.D (t - 1) = heightB χ.D t)
    (hjhR : heightB χ.D (span χ.D - t - 1) = heightB χ.D (span χ.D - t))
    (cutsF : ∀ t', (∃ j, j ≤ span χ.D ∧ t' = j * p ∧
        (j = 0 ∨ j = t ∨ j = span χ.D - t ∨ j = span χ.D)) →
      IsCut (Prof.properPaddedInverse PF) t' ∧
        IsCut (Prof.properPaddedInverse PF) (t' + (χ.ω.width + 1)))
    (cutsG : ∀ t', (∃ j, j ≤ span χ.D ∧ t' = j * p ∧
        (j = 0 ∨ j = t ∨ j = span χ.D - t ∨ j = span χ.D)) →
      IsCut (antiT (Prof.properPaddedInverse PF)) t' ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (t' + (χ.ω.width + 1)))
    (hmaxP : ∀ d', 0 < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse PF) (t * p) d')
    (hmaxT : ∀ d', 0 < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d') :
    CapStarts eF 1 p χ.ω.width t := by
  classical
  obtain ⟨c1, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  subst c1 c2
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have h0F := Prof.properPadded_zero_notMem PF
  have hlF := Prof.properPadded_last_notMem PF
  obtain ⟨hF2, h0T, hlT⟩ := board_antiT hF h0F hlF
  have heT := turnPair_mono eF heF
  have hwT := turnPair_weak eF hwF
  have bal : ∀ j, j ≤ span χ.D → (j = 0 ∨ j = t ∨ j = span χ.D - t ∨ j = span χ.D) →
      (∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < j * p → ((eF c : Fin (Prof.span PF + 1)) : ℕ) < j * p) ∧
      (∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < j * p + (χ.ω.width + 1) →
          ((eF c : Fin (Prof.span PF + 1)) : ℕ) < j * p + (χ.ω.width + 1)) := fun j hj hS =>
    ⟨balanced_of_isCut heF hwF hF (cutsF _ ⟨j, hj, rfl, hS⟩).1,
      balanced_of_isCut heF hwF hF (cutsF _ ⟨j, hj, rfl, hS⟩).2⟩
  have hsplit : ∀ j, j ≤ span χ.D → (span χ.D - j) * p + j * p = span χ.D * p := fun j hj => by
    rw [← Nat.add_mul]; congr 1; omega
  have balT : ∀ j, j ≤ span χ.D → (j = 0 ∨ j = t ∨ j = span χ.D - t ∨ j = span χ.D) →
      (∀ c : (Finset.univ.image (Prof.properRow PF)).map Fin.revPerm.toEmbedding,
        ((c : Fin (Prof.span PF + 1)) : ℕ) < j * p →
          ((turnPair eF c : (Finset.univ.image (Prof.properCol PF)).map Fin.revPerm.toEmbedding) :
            Fin (Prof.span PF + 1)).val < j * p) ∧
      (∀ c : (Finset.univ.image (Prof.properRow PF)).map Fin.revPerm.toEmbedding,
        ((c : Fin (Prof.span PF + 1)) : ℕ) < j * p + (χ.ω.width + 1) →
          ((turnPair eF c : (Finset.univ.image (Prof.properCol PF)).map Fin.revPerm.toEmbedding) :
            Fin (Prof.span PF + 1)).val < j * p + (χ.ω.width + 1)) := fun j hj hS => by
    have h1 := hsplit j hj
    refine ⟨fun c hc => turn_cut eF (D := (span χ.D - j) * p + (χ.ω.width + 1)) (k := j * p)
        (by omega) (bal (span χ.D - j) (by omega) (by omega)).2 c hc,
      fun c hc => turn_cut eF (D := (span χ.D - j) * p) (k := j * p + (χ.ω.width + 1))
        (by omega) (bal (span χ.D - j) (by omega) (by omega)).1 c hc⟩
  have hb01 : ∀ c : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) < 0 → ((eF c : Fin (Prof.span PF + 1)) : ℕ) < 0 :=
    fun c hc => absurd hc (Nat.not_lt_zero _)
  have hb02 : ∀ c : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) < 0 + (χ.ω.width + 1) →
        ((eF c : Fin (Prof.span PF + 1)) : ℕ) < 0 + (χ.ω.width + 1) := fun c hc => by
    have := (bal 0 (Nat.zero_le _) (by omega)).2 c (by simpa using hc)
    simpa using this
  have hT01 : ∀ c : (Finset.univ.image (Prof.properRow PF)).map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span PF + 1)) : ℕ) < 0 →
        ((turnPair eF c : (Finset.univ.image (Prof.properCol PF)).map Fin.revPerm.toEmbedding) :
          Fin (Prof.span PF + 1)).val < 0 := fun c hc => absurd hc (Nat.not_lt_zero _)
  have hT02 : ∀ c : (Finset.univ.image (Prof.properRow PF)).map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span PF + 1)) : ℕ) < 0 + (χ.ω.width + 1) →
        ((turnPair eF c : (Finset.univ.image (Prof.properCol PF)).map Fin.revPerm.toEmbedding) :
          Fin (Prof.span PF + 1)).val < 0 + (χ.ω.width + 1) := fun c hc => by
    have := (balT 0 (Nat.zero_le _) (by omega)).2 c (by simpa using hc)
    simpa using this
  have htp : t * p ≤ span χ.D * p := Nat.mul_le_mul_right p ht.le
  have plain := capStarts_global_unit (a₀ := t * p) (w := χ.ω.width) heF hwF hF
    (by omega) (by omega) hb01 hb02 (bal t ht.le (by omega)).1 (bal t ht.le (by omega)).2 h0F
    (chart_alt_plain_loc hχ hF' PF v hFeq eF hwF ht1 ht hjh hb01 hb02 (bal t ht.le (by omega)).1 (bal t ht.le (by omega)).2)
    hmaxP
  have turned := capStarts_global_unit (e := turnPair eF) (L := antiT (Prof.properPaddedInverse PF))
    (a₀ := t * p) (w := χ.ω.width) heT hwT hF2 (by omega) (by omega) hT01 hT02
    (balT t ht.le (by omega)).1 (balT t ht.le (by omega)).2 h0T
    (chart_alt_turn_loc hχ hF' PF v hFeq eF hwF ht1 ht hjhR (bal (span χ.D) le_rfl (by omega)).1
      (bal (span χ.D) le_rfl (by omega)).2 (bal (span χ.D - t) (by omega) (by omega)).1 (bal (span χ.D - t) (by omega) (by omega)).2
      hT01 hT02 (balT t ht.le (by omega)).1 (balT t ht.le (by omega)).2)
    hmaxT
  exact ⟨fun y hy => plain y hy, fun y hy => turned y hy⟩

end SkewRestorationClock.Operators
