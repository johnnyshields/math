-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/TransportWindows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/TransportWindows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/TransportWindows.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.WindowCompose
import SkewRibbonPeriod.Aligned.LiftSection.QuotientLists

/-!
# Both-end windows of an empty composite, through the half-turn

Formalizes `shields-2026-skew-ribbon-period.tex`, "Whole coframes recover actual end windows"
(`lem:conormal-caps`): "the first and last `q` windows of the original `E` are the complete
windows of one permitted transport of the original marked `U`".

`Win E U` is the first-window comparison of the lists of `E` below `span U` with those of `U`, and
`BothWin E U` adds the same comparison for the half-turns, which is the last window.  Both-end
windows pass through a legal empty outer mark (`bothWin_compose`), hold for an empty composite
against its own mark (`bothWin_self`), are unchanged by translating `E`, and exchange the
half-turn of `E` with that of `U` (`bothWin_rotate`).  The half-turn of one side alone is not a
symmetry of `Win`; this is why the end windows are stated against a transport of `U`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- The first window: the entries of the upper list of `E` strictly between `0` and `span U` lie
in that of `U`, and the lower list of `U` lies in that of `E`. -/
def Win (E U : Diagram) : Prop :=
  (∀ x ∈ betaX E, 0 < x → x < (span U : ℤ) → x ∈ betaX U) ∧ ∀ y ∈ betaY U, y ∈ betaY E

/-- Both end windows: the first window of `(E, U)` and of their half-turns. -/
def BothWin (E U : Diagram) : Prop := Win E U ∧ Win (rotate E) (rotate U)

theorem bothWin_rotate {E U : Diagram} (h : BothWin (rotate E) U) : BothWin E (rotate U) := by
  obtain ⟨h1, h2⟩ := h
  rw [SkewGluing.rotate_rotate] at h2
  exact ⟨h2, by rw [SkewGluing.rotate_rotate]; exact h1⟩

theorem win_translate {E U : Diagram} (hE : IsConnectedSkew E) (t : ℤ × ℤ) :
    Win (translate t E) U ↔ Win E U := by
  unfold Win
  simp only [mem_betaX_translate hE, mem_betaY_translate hE]

theorem bothWin_translate {E U : Diagram} (hE : IsConnectedSkew E) (t : ℤ × ℤ) :
    BothWin (translate t E) U ↔ BothWin E U := by
  unfold BothWin
  rw [win_translate hE, rotate_translate_eq, win_translate (isConnectedSkew_rotate hE)]

theorem isLegalEmpty_rotate {ω : MarkedInner} (h : ω.IsLegalEmpty) : ω.rotate.IsLegalEmpty :=
  ⟨isLegal_rotate h.1, by
    simp [MarkedInner.rotate, MarkedInner.upper, h.2, SkewGluing.rotate, SkewGluing.translate]⟩

/-- **Both-end windows pass through an empty outer mark.**  If `span D₂ = q' ≤ span D₁` and
`(D₁, D₂)` have both-end windows, so have `(ω ∘ D₁, ω ∘ D₂)`. -/
theorem bothWin_compose {ω : MarkedInner} {D₁ D₂ : Diagram} (h : ω.IsLegalEmpty)
    (hD₁ : IsConnectedSkew D₁) (hD₂ : IsConnectedSkew D₂) {q' : ℕ} (hs₁ : q' ≤ span D₁)
    (hs₂ : span D₂ = q') (hW : BothWin D₁ D₂) : BothWin (ω.compose D₁) (ω.compose D₂) := by
  have hsp := span_compose_empty_int h hD₂
  have hq : (span (ω.compose D₂) : ℤ) = ω.period * q' := by
    rw [hsp, hs₂]; ring
  have key : ∀ {ω : MarkedInner}, ω.IsLegalEmpty → ∀ {D₁ D₂ : Diagram}, IsConnectedSkew D₁ →
      IsConnectedSkew D₂ → ∀ {q' : ℕ}, q' ≤ span D₁ → span D₂ = q' → Win D₁ D₂ →
      Win (ω.compose D₁) (ω.compose D₂) := by
    intro ω h D₁ D₂ hD₁ hD₂ q' hs₁ hs₂ hw
    have hsp := span_compose_empty_int h hD₂
    obtain ⟨a, b⟩ := window_compose_step h hD₁ hD₂ hs₁ hs₂
      (fun x hx h0 hlt => hw.1 x hx h0 (by rw [hs₂]; exact_mod_cast hlt)) hw.2
    refine ⟨fun x hx h0 hlt => a x hx h0 ?_, b⟩
    rw [hsp, hs₂] at hlt
    rw [mul_comm]; exact_mod_cast hlt
  refine ⟨key h hD₁ hD₂ hs₁ hs₂ hW.1, ?_⟩
  have hr := isLegalEmpty_rotate h
  have e1 := rotate_compose hD₁.2.1 ω
  have e2 := rotate_compose hD₂.2.1 ω
  rw [← e1, ← e2]
  exact key hr (isConnectedSkew_rotate hD₁) (isConnectedSkew_rotate hD₂) (q' := q')
    (by rw [span_rotate]; exact hs₁) (by rw [span_rotate]; exact hs₂) hW.2

/-- **Both-end windows of an empty composite against its own mark.** -/
theorem bothWin_self {ω : MarkedInner} {D : Diagram} (h : ω.IsLegalEmpty)
    (hD : IsConnectedSkew D) : BothWin (ω.compose D) ω.E := by
  have key : ∀ {ω : MarkedInner}, ω.IsLegalEmpty → ∀ {D : Diagram}, IsConnectedSkew D →
      Win (ω.compose D) ω.E := by
    intro ω h D hD
    obtain ⟨a, b⟩ := window_compose_self h hD h.span_eq
    exact ⟨fun x hx h0 hlt => a x hx h0 (by rw [h.span_eq] at hlt; exact hlt), b⟩
  refine ⟨key h hD, ?_⟩
  have e := rotate_compose hD.2.1 ω
  rw [← e]
  exact key (isLegalEmpty_rotate h) (isConnectedSkew_rotate hD)

end SkewRibbonPeriod
