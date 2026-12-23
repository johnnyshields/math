-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBCoarse.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBCoarse.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBCoarse.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBBaseline

/-!
# The coarse rows of a case-(b) source are not those of `V`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:source-chart` and `ph:transpose`
(`X† = (0, N] \ Y`).  For a finer of case `(b)` the rows of the source `μ ∘ V` on the residue class of
the phase `t` are `x r + t` with `x ∈ (0, M) \ Y_V` (`caseB_coarse_rows`): the complement of the
column flags of `V`, that is the row flags of the antitranspose `V†`, and not the row flags `X_V` that
the case-(a) listing `ordinary_source_listing` uses.  A case-(b) analog of that listing, and of every
statement built on it (`landing_keyed_current_ok`), is therefore a statement about `V†`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

theorem caseB_coarse_rows {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .b) {s t : ℤ}
    (hph : μ.IsPhases s t) (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)
    {x : ℕ} (hx1 : 1 ≤ x) (hxM : x < span V) :
    ((x : ℤ) * μ.period + t) ∈ betaX (μ.compose V) ↔ (x : ℤ) ∉ betaY V := by
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinaryB_phases hl hc hph hW
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hspan := MarkedInner.span_compose hV hl
  have hlt : (x : ℤ) * μ.period + t < (span (μ.compose V) : ℤ) := by
    rw [hspan]
    have : (x : ℤ) + 1 ≤ span V := by exact_mod_cast hxM
    nlinarith
  have hpos : 1 ≤ (x : ℤ) * μ.period + t := by nlinarith
  rw [caseB_rows_iff hl hc hph hW hV]
  have hanti : μ.anti.IsLegal ∧ μ.anti.case = .a ∧ μ.anti.IsPhases s t ∧ μ.anti.W.Nonempty ∧
      μ.anti.E = antitranspose μ.E ∧ μ.anti.period = μ.period ∧ μ.anti.width = μ.width :=
    caseB_anti_data hl hc hph hW
  obtain ⟨hl', hc', hph', hW', -, hp, hw⟩ := hanti
  have hcols := ordinary_cols_iff hl' hc' hph' hW' hV ((x : ℤ) * μ.period + t)
  simp only [hp] at hcols
  constructor
  · rintro (h | ⟨-, -, h3⟩)
    · omega
    · intro hxY
      exact h3 (hcols.mpr (Or.inl ⟨x, hxY, rfl⟩))
  · intro hxY
    refine Or.inr ⟨hpos, hlt, fun hmem => ?_⟩
    rcases hcols.mp hmem with ⟨y, hy, hyk⟩ | ⟨q, -, c, hcY, hcr, hct, -, hk⟩
    · have : (y : ℤ) = x := by
        have : ((y : ℤ) - x) * μ.period = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · omega
        · omega
      exact hxY (this ▸ hy)
    · -- the residue class of `t` is not a fixed column
      have hc0 : 0 ≤ c := ((mem_betaY_iff_Yw hl'.1.1 c).mp hcY).1
      have h1 : ((x : ℤ) - q) * μ.period = c - t := by linarith
      have h2 : (c : ℤ) - t < μ.period := by omega
      have h3 : -(μ.period : ℤ) < c - t := by omega
      have hxq : (x : ℤ) - q = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt
        · nlinarith
        · nlinarith
      have : (c : ℤ) = t := by rw [hxq, zero_mul] at h1; omega
      exact hct this

end SkewRibbonRecognition.Comparison
