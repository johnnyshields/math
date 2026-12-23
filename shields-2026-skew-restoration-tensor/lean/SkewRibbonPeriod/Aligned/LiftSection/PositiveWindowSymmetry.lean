-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveWindowSymmetry.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveWindowSymmetry.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveWindowSymmetry.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.MarkDetermined
import SkewRibbonPeriod.Aligned.LiftSection.QuotientLists
import SkewRibbonPeriod.Aligned.LiftSection.PhaseUniqueQuotient
import SkewRibbonPeriod.Aligned.LiftSection.PositiveTransportPhase
import SkewClassInflation.InflateLegalPhases

/-!
# One end window of an inner against its own half-turn forces the half-turn symmetry

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`): a transport `ν ∈ {η, η*}` of
the fine mark whose first end window holds against the source orients the comparison, and when the
two transports differ the one window already identifies the inner of the mark with its half-turn.

For a legal mark of period `q` and width `w < q`, the inner `I` has span `q + w`, and the upper list
of its half-turn is the reflection of the lower list of `I` (`mem_betaX_rotate`).  The window
`X_{I*} ∩ (0, q) ⊆ X_I` covers the entries below `q`, and `Y_I ∩ (-∞, q) ⊆ Y_{I*}` covers, after
reflection, the entries above `w`; since `w < q` these exhaust `X_{I*}`, and the two lists have the
same number of entries.  Hence `I* = I` up to translation (`rotate_inner_eq_of_windows`) and the
half-turn of an empty or ordinary mark is a translate of the mark (`rotate_eq_translate_of_window`),
so its phases coincide (`phase_eq_of_window`).

Checked by `scripts/check_phase_match_orientation.py`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- The two lists of the half-turn of a connected diagram have the sizes of the original. -/
theorem card_betaX_rotate {D : Diagram} (hD : IsConnectedSkew D) :
    (betaX (rotate D)).card = (betaX D).card := by
  have h1 : (betaX (rotate D)).card = (betaY D).card := by
    refine Finset.card_bij (fun x _ => (span D : ℤ) - x) (fun x hx => ?_) (fun a _ b _ h => ?_)
      (fun y hy => ?_)
    · exact (mem_betaX_rotate hD x).1 hx
    · simpa using h
    · refine ⟨(span D : ℤ) - y, (mem_betaX_rotate hD _).2 (by simpa using hy), by ring⟩
  rw [h1, ← card_betaX_eq_card_betaY]

/-- **One end window of an inner against its half-turn forces the lists to coincide.**  If the upper
list of the half-turn below `q` lies in that of the inner and the lower list of the inner below `q`
lies in that of the half-turn, and `span I = q + w` with `w < q`, then the upper lists agree. -/
theorem betaX_rotate_eq_of_windows {I : Diagram} (hI : IsConnectedSkew I) {q w : ℤ}
    (hs : (span I : ℤ) = q + w) (hwq : w < q)
    (hX : ∀ x ∈ betaX (rotate I), 0 < x → x < q → x ∈ betaX I)
    (hY : ∀ y ∈ betaY I, y < q → y ∈ betaY (rotate I)) :
    betaX (rotate I) = betaX I := by
  have hsub : betaX (rotate I) ⊆ betaX I := by
    intro x hx
    have hxb : 1 ≤ x := ((mem_betaX_iff_Xw (isConnectedSkew_rotate hI) x).1 hx).1
    by_cases hxq : x < q
    · exact hX x hx (by omega) hxq
    · have hy : (span I : ℤ) - x ∈ betaY I := (mem_betaX_rotate hI x).1 hx
      have hlt : (span I : ℤ) - x < q := by omega
      have := hY _ hy hlt
      rw [mem_betaY_rotate hI] at this
      simpa using this
  exact Finset.eq_of_subset_of_card_le hsub (by rw [card_betaX_rotate hI])

/-- The half-turn of an inner with one end window against itself is a translate of it. -/
theorem rotate_inner_eq_of_windows {I : Diagram} (hI : IsConnectedSkew I) {q w : ℤ}
    (hs : (span I : ℤ) = q + w) (hwq : w < q)
    (hX : ∀ x ∈ betaX (rotate I), 0 < x → x < q → x ∈ betaX I)
    (hY : ∀ y ∈ betaY I, y < q → y ∈ betaY (rotate I)) :
    ∃ u : ℤ × ℤ, rotate I = translate u I := by
  have hXe := betaX_rotate_eq_of_windows hI hs hwq hX hY
  have hYe : betaY (rotate I) = betaY I := by
    ext y
    rw [mem_betaY_rotate hI, ← hXe, mem_betaX_rotate hI]
    simp
  exact exists_translate_of_lists_eq hI (isConnectedSkew_rotate hI) hXe.symm hYe.symm

/-- The lower middle phase of a mark is determined. -/
theorem isPhases_lower_unique {ζ : MarkedInner} {s t s' t' : ℤ} (h : ζ.IsPhases s t)
    (h' : ζ.IsPhases s' t') : s = s' := by
  obtain ⟨a1, a2, -, -, a5, -⟩ := h
  obtain ⟨b1, b2, -, -, b5, -⟩ := h'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := (a5 s (by omega) (by omega)).2 le_rfl
    have := (b5 s (by omega) (by omega)).1 this
    omega
  · have := (b5 s' (by omega) (by omega)).2 le_rfl
    have := (a5 s' (by omega) (by omega)).1 this
    omega

/-- **The half-turn of an empty or ordinary mark with one end window against itself is a translate of
the mark.** -/
theorem rotate_eq_translate_of_window {ζ : MarkedInner} (h : ζ.IsLegal)
    (hk : ζ.W = ∅ ∨ (ζ.W.Nonempty ∧ (ζ.case = .a ∨ ζ.case = .b)))
    (hX : ∀ x ∈ betaX (SkewGluing.rotate ζ.E), 0 < x → x < ζ.period → x ∈ betaX ζ.E)
    (hY : ∀ y ∈ betaY ζ.E, y < ζ.period → y ∈ betaY (SkewGluing.rotate ζ.E)) :
    ∃ u : ℤ × ℤ, ζ.rotate = ζ.translate u := by
  have hI : IsConnectedSkew ζ.E := h.1.1
  have hq : 0 < ζ.period := h.period_pos
  obtain ⟨hs, hw⟩ : (span ζ.E : ℤ) = ζ.period + ζ.width ∧ (ζ.width : ℤ) < ζ.period := by
    by_cases hW : ζ.W = ∅
    · have h0 := MarkedInner.width_eq_zero_of_eq_empty hW
      have := (MarkedInner.IsLegalEmpty.span_eq ⟨h, hW⟩)
      rw [h0]; push_cast; exact ⟨by omega, hq⟩
    · have hne : ζ.W.Nonempty := Finset.nonempty_iff_ne_empty.2 hW
      have h1 := MarkedInner.IsLegalNonempty.span_eq ⟨h, hne⟩
      have h2 := MarkedInner.IsLegalNonempty.width_lt_period ⟨h, hne⟩
      have e : ζ.widthZ = (ζ.width : ℤ) := rfl
      exact ⟨by omega, by omega⟩
  obtain ⟨u, hu⟩ := rotate_inner_eq_of_windows hI hs hw hX hY
  exact ⟨u, rotate_eq_translate h hk hu⟩

/-- **The phase of a transport of the fine mark.**  If an end window of the inner of an ordinary
coincident mark `ζ` of phase `s` and width `w` holds against its own half-turn, then `2 s = w`. -/
theorem phase_eq_of_window {ζ : MarkedInner} (h : ζ.IsLegalNonempty)
    (hk : ζ.case = .a ∨ ζ.case = .b) {s : ℤ} (hph : ζ.IsPhases s s)
    (hX : ∀ x ∈ betaX (SkewGluing.rotate ζ.E), 0 < x → x < ζ.period → x ∈ betaX ζ.E)
    (hY : ∀ y ∈ betaY ζ.E, y < ζ.period → y ∈ betaY (SkewGluing.rotate ζ.E)) :
    2 * s = ζ.widthZ := by
  obtain ⟨u, hu⟩ := rotate_eq_translate_of_window h.1 (Or.inr ⟨h.2, hk⟩) hX hY
  have h1 : ζ.rotate.IsPhases (ζ.widthZ - s) (ζ.widthZ - s) := isPhases_rotate h hph
  rw [hu, SkewClassInflation.isPhases_translate_iff h] at h1
  have := isPhases_lower_unique hph h1
  omega

end SkewRibbonPeriod
