/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailStationary

/-!
# The live-window link at the first live window

Live windows of the forward reading share their closed words (`Exit/RibbonOrdinaryNoTailWindows`),
so the link between a live window and the first window needs proving at the first live window
only.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner

/-- The live-window link at the first live window. -/
def LiveWindowCapLinkFirst : Prop :=
  ∀ (ω : MarkedInner) (D H : Diagram) (N : ℕ), ω.IsLegalNonempty → ω.case = .a → 2 ≤ ω.period →
    ω.IsPhases ω.widthZ 0 → ∀ (_ : IsConnectedSkew D), SkewRibbonPeriod.interior D = ∅ →
    2 ≤ D.card → ¬ IsRowDiagram D → ∀ (hH : IsConnectedSkew H),
    cellSchur (ω.compose D) = cellSchur H →
    span (ω.compose D) = N + 1 → ∀ (hNH : span H = N + 1),
    N + 1 = span D * ω.period.toNat + ω.width →
    ∀ j : ℕ, 0 < j → j < span D →
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
        (Fin.last ω.width) ≠ 0 →
      (∀ j' : ℕ, 0 < j' → j' < j →
        oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j' 0
          (Fin.last ω.width) = 0) →
      ∀ r : ℕ, 0 < r → r < ω.width →
        Xw H ((j * ω.period.toNat + r : ℕ) : ℤ) = Xw H (r : ℤ) ∧
          Yw H ((j * ω.period.toNat + r : ℕ) : ℤ) = Yw H (r : ℤ)

/-- The link at the first live window gives it at every live window. -/
theorem liveWindowCapLink_of_first (h : LiveWindowCapLinkFirst) : LiveWindowCapLink := by
  intro ω D H N hω ha hp hph hD hI hD₂ hrow hH hWhole hNF hNH hN j hj hjM hlive r hr0 hrw
  classical
  have hex : ∃ j' : ℕ, 0 < j' ∧ j' < span D ∧
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j' 0
        (Fin.last ω.width) ≠ 0 := ⟨j, hj, hjM, hlive⟩
  let j₀ := Nat.find hex
  obtain ⟨hj₀0, hj₀M, hj₀live⟩ := Nat.find_spec hex
  have hle : j₀ ≤ j := Nat.find_min' hex ⟨hj, hjM, hlive⟩
  have hmin : ∀ j' : ℕ, 0 < j' → j' < j₀ →
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j' 0
        (Fin.last ω.width) = 0 := by
    intro j' h0 h1
    by_contra hne
    exact Nat.find_min hex h1 ⟨h0, by omega, hne⟩
  have h₀ := h ω D H N hω ha hp hph hD hI hD₂ hrow hH hWhole hNF hNH hN j₀ hj₀0 hj₀M hj₀live
    hmin r hr0 hrw
  have hF := hω.1.isConnectedSkew_compose hD
  obtain ⟨α, g, A, ⟨P⟩, hα⟩ := ribbon_hh_no_tail_live_pole hω ha hp hph hD hI hrow
  have hw := ribbon_hh_no_tail_live_windows_words hω ha hp hph hD hI hD₂ hH hWhole hNF hNH hN P hα
    false hj hjM hj₀0 hj₀M hlive hj₀live r hrw.le
  exact ⟨hw.1.trans h₀.1, hw.2.trans h₀.2⟩

end SkewRestorationBash
