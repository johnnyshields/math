-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/LocalData.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonPeriod/LocalData.lean
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/LocalData.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/LocalData.lean (spanning ribbon head inclusions)
import SkewRibbonPeriod.Defs

/-!
# Local data of a legal positive mark

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Marked charts, boundary words, and
Jacobi-Trudi data" (`sec:charts`, `prop:local-data`, `eq:coding`, `eq:caps`).

For a legal mark with a nonempty copy and a connected outer: the copy is the full intersection,
the middle is thin off the interior marked diagonals and the private diagonals are singletons,
the middle has the phase interval, the span is `M p + w`, the first and last windows are
translated windows of `E`, the windows determine `E`, and the boundary words are periodic away
from the table of exceptional residues with the initial and terminal values of the table of caps.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MarkedInner

/-- Parts (1) and (2) of `prop:local-data`. -/
theorem local_data_mark {ω : MarkedInner} (h : ω.IsLegal) (hW : ω.W.Nonempty) :
    (ω.W = ω.fullIntersection ∧
      (∀ x ∈ ω.middle, ∀ y ∈ ω.middle, content x = content y →
        (content x ≤ minContent ω.E + ω.widthZ - 1 ∨ minContent ω.E + ω.period ≤ content x) →
          x = y) ∧
      diagLo ω.E (minContent ω.E + ω.widthZ) = diagHi ω.E (minContent ω.E + ω.widthZ) ∧
      diagLo ω.E (minContent ω.E + (ω.period - 1)) =
        diagHi ω.E (minContent ω.E + (ω.period - 1))) ∧
    ∃ s t : ℤ, 1 ≤ s ∧ s ≤ ω.widthZ ∧ 0 ≤ t ∧ t < ω.widthZ ∧
      contents ω.middle = Finset.Icc (minContent ω.E + s) (minContent ω.E + ω.period + t - 1) ∧
      (ω.case.IsMixed → t < s) :=
  ⟨h.gluing_local_one hW, by
    obtain ⟨s, t, h1, h2, h3, h4, h5, -, h7, -⟩ := h.gluing_local_two hW
    exact ⟨s, t, h1, h2, h3, h4, h5, fun hm => (h7 hm).1⟩⟩

/-- Part (3) of `prop:local-data`: the span law and the two end windows. -/
theorem local_data_windows {ω : MarkedInner} {D : Diagram} (h : ω.IsLegal)
    (hD : IsConnectedSkew D) :
    (span (ω.compose D) : ℤ) = (span D : ℤ) * ω.period + ω.width ∧
    (ω.compose D).filter
        (fun x => content x ≤ minContent ω.E + minContent D * ω.period + ω.period - 1) =
      translate (ω.origin D (sw D))
        (ω.E.filter fun y => content y ≤ minContent ω.E + ω.period - 1) ∧
    (ω.compose D).filter
        (fun x => minContent ω.E + maxContent D * ω.period + ω.width ≤ content x) =
      translate (ω.origin D (ne D))
        (ω.E.filter fun y => minContent ω.E + ω.width ≤ content y) :=
  ⟨span_compose hD h, h.compose_first_window hD, h.compose_last_window hD⟩

/-- Part (3) of `prop:local-data`: the two end windows of a composition, which overlap in the
private diagonals, determine the marked inner up to translation. -/
theorem local_data_reconstructs {ω ω' : MarkedInner} {D D' : Diagram}
    (h : ω.IsLegalNonempty) (h' : ω'.IsLegalNonempty) (hD : IsConnectedSkew D)
    (hD' : IsConnectedSkew D') (hq : ω'.period = ω.period) (hw : ω'.widthZ = ω.widthZ)
    {σ₁ σ₂ : ℤ × ℤ}
    (h1 : translate σ₁ ((ω.compose D).filter fun x =>
        content x ≤ minContent (ω.compose D) + ω.period - 1) =
      (ω'.compose D').filter fun x => content x ≤ minContent (ω'.compose D') + ω.period - 1)
    (h2 : translate σ₂ ((ω.compose D).filter fun x =>
        maxContent (ω.compose D) - ω.period + 1 ≤ content x) =
      (ω'.compose D').filter fun x => maxContent (ω'.compose D') - ω.period + 1 ≤ content x) :
    ∃ δ, ω'.E = translate δ ω.E :=
  h.windows_determine h' hD hD' hq hw h1 h2

/-- Part (4) of `prop:local-data`: the boundary words are `p`-periodic away from the exceptional
residues of `eq:coding`, with the initial and terminal values of `eq:caps`. -/
theorem local_data_words {ω : MarkedInner} {D : Diagram} (h : ω.IsLegalNonempty)
    (hD : IsConnectedSkew D) {s t : ℤ} (hph : ω.IsPhases s t) :
    (PeriodWords.PeriodExcept (span (ω.compose D) - 1) ω.period.toNat
        (holesA ω.case s t) (wordA (ω.compose D)) ∧
      PeriodWords.PeriodExcept (span (ω.compose D) - 1) ω.period.toNat
        (holesB ω.case s t) (wordB (ω.compose D))) ∧
    (ω.case = .a →
      (1 ≤ t → wordA (ω.compose D) t = 1) ∧ wordB (ω.compose D) s = 0 ∧
      wordA (ω.compose D) ((span (ω.compose D) : ℤ) - ω.widthZ + t) = 0 ∧
      (s < ω.widthZ → wordB (ω.compose D) ((span (ω.compose D) : ℤ) - ω.widthZ + s) = 1)) ∧
    (ω.case = .b →
      (1 ≤ t → wordB (ω.compose D) t = 0) ∧ wordA (ω.compose D) s = 1 ∧
      wordB (ω.compose D) ((span (ω.compose D) : ℤ) - ω.widthZ + t) = 1 ∧
      (s < ω.widthZ → wordA (ω.compose D) ((span (ω.compose D) : ℤ) - ω.widthZ + s) = 0)) ∧
    (ω.case = .c →
      (1 ≤ t → wordB (ω.compose D) t = 0) ∧ wordB (ω.compose D) s = 0 ∧
      wordB (ω.compose D) ((span (ω.compose D) : ℤ) - ω.widthZ + t) = 1 ∧
      (s < ω.widthZ → wordB (ω.compose D) ((span (ω.compose D) : ℤ) - ω.widthZ + s) = 1) ∧
      wordA (ω.compose D) ((span (ω.compose D) : ℤ) - ω.widthZ) = 1 ∧
      wordA (ω.compose D) ((span (ω.compose D) : ℤ) - ω.period) = 0) ∧
    (ω.case = .d →
      (1 ≤ t → wordA (ω.compose D) t = 1) ∧ wordA (ω.compose D) s = 1 ∧
      wordA (ω.compose D) ((span (ω.compose D) : ℤ) - ω.widthZ + t) = 0 ∧
      (s < ω.widthZ → wordA (ω.compose D) ((span (ω.compose D) : ℤ) - ω.widthZ + s) = 0) ∧
      wordB (ω.compose D) ω.widthZ = 1 ∧ wordB (ω.compose D) ω.period = 0) :=
  ⟨h.gluing_coding_periodic hD hph, fun hc => h.caps_a hD hc hph, fun hc => h.caps_b hD hc hph,
    fun hc => h.caps_c hD hc hph, fun hc => h.caps_d hD hc hph⟩

end SkewRibbonPeriod
