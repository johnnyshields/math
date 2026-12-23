/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.TerminalNativeIncidence
import SkewAreaInduction.SingleAnchorRestoration

/-!
# Both actual cuts of the native terminal anchor

At the last proper marked grid of a native anchor the coarse predecessor is
an actual singleton. Its physical successor is therefore a true square cut.
The other end of the window is after the true top, so no proper flag is
removed there. Rotation supplies the same two cuts at the opposite end.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (rowPos colPos rowPos_lt_span colPos_lt_span)

private theorem terminal_actual_cut_after_span {D : Diagram} (hD : IsConnectedSkew D) :
    HasPhysicalSquareCutBefore D (span D + 1) := by
  let B := profileBetaDiagram (cellProfile D).2
  have hspan : SkewCoframeRigidity.Coframe.span B = span D := by
    rw [profileBetaDiagram_span]
    obtain ⟨v, hv⟩ := hD.exists_translate_cells
    exact ((congrArg span hv).trans (span_translate v)).symm
  intro i
  change rowPos B i < span D + 1 ↔ colPos B i < span D + 1
  have hr := rowPos_lt_span B i
  have hc := colPos_lt_span B i
  rw [hspan] at hr hc
  exact iff_of_true (hr.trans (Nat.lt_succ_self _)) (hc.trans (Nat.lt_succ_self _))

private theorem terminal_forward_native_anchor_cuts {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : 2 ≤ ω.period) {A : Diagram} (hA : IsConnectedSkew A) :
    let F := ω.compose A
    let q := span A * ω.period.toNat
    q + ω.width = span F ∧ HasPhysicalSquareCutBefore F q ∧
      HasPhysicalSquareCutBefore F (q + ω.width + 1) := by
  intro F q
  have hF := hω.isConnectedSkew_compose hA
  have hm := span_pos hA
  have hp' := hω.period_pos
  have hpz := Int.toNat_of_nonneg hp'.le
  have hCast : (q : ℤ) = (span A : ℤ) * ω.period := by
    dsimp only [q]
    rw [Nat.cast_mul, hpz]
  have hq : 0 < q := by
    have he := mul_pos (show 0 < (span A : ℤ) by omega) hp'
    omega
  have hSpanZ : (span F : ℤ) = (q : ℤ) + (ω.width : ℤ) := by
    rw [hCast]
    exact MarkedInner.span_compose_Z hω hA
  have hSpan : q + ω.width = span F := by exact_mod_cast hSpanZ.symm
  have hEnd := hwd_succ A (k := (span A : ℤ) - 1) (by omega)
  rw [sub_add_cancel, hwd_span hA, Xw_span hm, Yw_span hm] at hEnd
  have hPin : hwd A ((span A : ℤ) - 1) = 1 := by omega
  have hPre := (hω.hwd_compose_private hp hA (j := (span A : ℤ) - 1)
    (by omega) (by omega)).2
  rw [hPin, show ((span A : ℤ) - 1) * ω.period + ω.period - 1 = (q : ℤ) - 1 by
    rw [hCast]; ring] at hPre
  have hqF : q ≤ span F := by rw [← hSpan]; omega
  refine ⟨hSpan, nativeCut_of_hwd_pred (D := F) hF hq hqF hPre, ?_⟩
  rw [hSpan]
  exact terminal_actual_cut_after_span hF

/-- A native anchor's terminal window has two actual cuts in both readings.
The proof allows an arbitrary connected coarse anchor in the same mark. -/
theorem terminal_native_anchor_two_cuts {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : 2 ≤ ω.period) {A : Diagram} (hA : IsConnectedSkew A) :
    let F := ω.compose A
    let q := span A * ω.period.toNat
    q + ω.width = span F ∧
      HasPhysicalSquareCutBefore F q ∧ HasPhysicalSquareCutBefore F (q + ω.width + 1) ∧
      HasPhysicalSquareCutBefore (rotate F) q ∧
      HasPhysicalSquareCutBefore (rotate F) (q + ω.width + 1) := by
  dsimp only
  obtain ⟨hS, hl, hu⟩ := terminal_forward_native_anchor_cuts hω hp hA
  have hr := terminal_forward_native_anchor_cuts (MarkedInner.isLegal_rotate hω)
    (by rwa [MarkedInner.period_rotate]) (isConnectedSkew_rotate hA)
  dsimp only at hr
  rw [span_rotate, MarkedInner.period_rotate, MarkedInner.width_rotate,
    MarkedInner.rotate_compose hA.2.1 ω] at hr
  exact ⟨hS, hl, hu, hr.2.1, hr.2.2⟩

/-- The long-margin original entrance produces the actual exterior cuts of
its specified mate, plus both cuts of an actual native anchor in the carried
mark. No chart on the full mate is used to supply a cut. -/
theorem terminal_mate_native_cap_cuts_of_long_margins {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : 2 ≤ ω.period) {A B H : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (ω.compose A) = cellSchur H)
    (hI : IsConnectedSkew (SkewRibbonPeriod.interior A))
    (hL : (span B : ℤ) * ω.period + ω.widthZ <
      (minContent (SkewRibbonPeriod.interior A) - minContent A) * ω.period)
    (hU : (span B : ℤ) * ω.period + ω.widthZ <
      (maxContent A - maxContent (SkewRibbonPeriod.interior A)) * ω.period) :
    TerminalCapCuts H (ω.compose B) (span B * ω.period.toNat) ω.width := by
  have ht : 0 < span B := by have := span_pos hB; omega
  obtain ⟨hl, hl', hu, hu'⟩ :=
    mate_terminal_grid_cuts_of_long_margins hω hp hA hH hwhole hI ht hL hU
  obtain ⟨_, hlB, huB, hlB', huB'⟩ := terminal_native_anchor_two_cuts hω hp hB
  exact ⟨⟨hl, hu⟩, ⟨hl', hu'⟩, ⟨hlB, huB⟩, ⟨hlB', huB'⟩⟩

/-- Normalizing an actual original or anchor by its translation leaves
each literal square flag cut unchanged. -/
theorem terminal_cut_translate_iff {D : Diagram} (hD : IsConnectedSkew D)
    (v : ℤ × ℤ) (k : ℕ) :
    HasPhysicalSquareCutBefore (translate v D) k ↔ HasPhysicalSquareCutBefore D k := by
  unfold HasPhysicalSquareCutBefore
  rw [cellProfile_translate hD v]

/-- Both full cap cut packets survive the translations used to choose the
actual normalized original and selected-anchor profiles. -/
theorem terminal_cap_cuts_translate {F T : Diagram} (hF : IsConnectedSkew F)
    (hT : IsConnectedSkew T) {q w : ℕ} (u v : ℤ × ℤ)
    (h : TerminalCapCuts F T q w) : TerminalCapCuts (translate u F) (translate v T) q w := by
  have f (k : ℕ) := terminal_cut_translate_iff hF u k
  have t (k : ℕ) := terminal_cut_translate_iff hT v k
  have fr (k : ℕ) := terminal_cut_translate_iff (isConnectedSkew_rotate hF) (-u) k
  have tr (k : ℕ) := terminal_cut_translate_iff (isConnectedSkew_rotate hT) (-v) k
  refine ⟨⟨(f _).mpr h.whole.1, (f _).mpr h.whole.2⟩, ?_,
    ⟨(t _).mpr h.core.1, (t _).mpr h.core.2⟩, ?_⟩
  · rw [rotate_translate_eq]
    exact ⟨(fr _).mpr h.wholeTurn.1, (fr _).mpr h.wholeTurn.2⟩
  · rw [rotate_translate_eq]
    exact ⟨(tr _).mpr h.coreTurn.1, (tr _).mpr h.coreTurn.2⟩

end SkewRestorationBash
