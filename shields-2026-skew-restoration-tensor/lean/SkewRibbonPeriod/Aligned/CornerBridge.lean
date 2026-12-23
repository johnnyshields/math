-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/CornerBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/CornerBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/CornerBridge.lean (spanning ribbon head inclusions)
import SkewGluing.MainTheorems
import CornerGluing.TransportFactors


/-!
# The cofactor API on actual charts

Supports `cor:equal-width-ribbon` in `shields-2026-skew-ribbon-period.tex` (`sec:fold`), through
`eq:exact-corner-transport`.

The corner-transport development of `CornerGluing` states its results for its own copies of
diagrams and marked inners.  This module identifies, on connected diagrams, the two skew Schur
functions (`cellSchur_eq_corner`), on marked inners the legality, composition, period and width
(`toCornerMark_*`), and proves that Schur-equal connected diagrams have equal complete proper
corners (`interiorSchur_eq_of_cellSchur_eq`): the top-variable derivative of the common function
is `(-1)^n` times the interior function.

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- The same profile in the cofactor API. -/
def toCornerProfile {n : ℕ} (P : SkewGluing.Profile n) : CornerGluing.Profile n where
  r := P.r
  g := P.g
  r_pos := P.r_pos
  g_lt_castSucc := P.g_lt_castSucc
  g_lt_succ := P.g_lt_succ

theorem toCornerProfile_cells {n : ℕ} (P : SkewGluing.Profile n) :
    (toCornerProfile P).cells = P.cells := rfl

theorem toCornerProfile_schur {n : ℕ} (P : SkewGluing.Profile n) :
    (toCornerProfile P).schur = P.schur := rfl

theorem cellSchur_eq_corner {D : SkewGluing.Diagram} (hD : SkewGluing.IsConnectedSkew D) :
    SkewGluing.cellSchur D = CornerGluing.cellSchur D hD.1 := by
  obtain ⟨w, hw⟩ := hD.exists_translate_cells
  rw [SkewGluing.cellSchur_of_isConnectedSkew hD]
  exact (CornerGluing.cellSchur_eq_profile (D := D) hD (toCornerProfile (SkewGluing.cellProfile D).2) w
    hw).symm


/-- Schur-equal connected diagrams have equal complete proper corners: the top-variable
derivative of the common function is `(-1)^n` times the interior function of either. -/
theorem interiorSchur_eq_of_cellSchur_eq {F H : SkewGluing.Diagram}
    (hF : SkewGluing.IsConnectedSkew F) (hH : SkewGluing.IsConnectedSkew H)
    (h : SkewGluing.cellSchur F = SkewGluing.cellSchur H) :
    CornerGluing.cellSchur (CornerGluing.diagramInterior F) (CornerGluing.IsSkew.interior hF.1) =
      CornerGluing.cellSchur (CornerGluing.diagramInterior H) (CornerGluing.IsSkew.interior hH.1) := by
  obtain ⟨wF, hwF⟩ := hF.exists_translate_cells
  obtain ⟨wH, hwH⟩ := hH.exists_translate_cells
  have hn := SkewGluing.cellProfile_fst_eq_of_cellSchur_eq hF hH h
  have hsp := SkewGluing.span_eq_of_cellSchur_eq hF hH h
  set PF := (SkewGluing.cellProfile F).2 with hPF
  set PH := (SkewGluing.cellProfile H).2 with hPH
  have hFd := CornerGluing.pderiv_cellSchur_eq_interiorSchur hF (toCornerProfile PF) wF hwF
  have hHd := CornerGluing.pderiv_cellSchur_eq_interiorSchur hH (toCornerProfile PH) wH hwH
  have hxF : ((SkewGluing.span F : ℕ) : ℤ) = PF.xi 0 := by
    have := SkewGluing.Profile.span_cells PF
    rw [← this]
    exact congrArg (fun x => ((SkewGluing.span x : ℕ) : ℤ)) (hwF.trans rfl) |>.trans
      (by rw [SkewGluing.span_translate])
  have hxH : ((SkewGluing.span H : ℕ) : ℤ) = PH.xi 0 := by
    have := SkewGluing.Profile.span_cells PH
    rw [← this]
    exact congrArg (fun x => ((SkewGluing.span x : ℕ) : ℤ)) (hwH.trans rfl) |>.trans
      (by rw [SkewGluing.span_translate])
  have htop : (toCornerProfile PF).topVar = (toCornerProfile PH).topVar := by
    apply PNat.coe_injective
    apply Nat.cast_injective (R := ℤ)
    rw [CornerGluing.Profile.topVar_coe, CornerGluing.Profile.topVar_coe]
    exact hxF.symm.trans ((congrArg _ hsp).trans hxH)
  have hS : CornerGluing.cellSchur F hF.1 = CornerGluing.cellSchur H hH.1 := by
    rw [← cellSchur_eq_corner hF, ← cellSchur_eq_corner hH, h]
  rw [← hS, ← htop, hFd] at hHd
  have hpow : (-1 : CornerGluing.Lambda) ^ (SkewGluing.cellProfile F).1 =
      (-1) ^ (SkewGluing.cellProfile H).1 := by rw [hn]
  rw [← hpow] at hHd
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hHd


/-- The attachment case in the cofactor API. -/
def toCornerCase : SkewGluing.AttachCase → CornerGluing.AttachCase
  | .a => .a
  | .b => .b
  | .c => .c
  | .d => .d

/-- The same marked inner in the cofactor API. -/
def toCornerMark (ω : SkewGluing.MarkedInner) : CornerGluing.MarkedInner :=
  ⟨ω.E, ω.W, ω.v, toCornerCase ω.case⟩

theorem toCornerMark_isLegal {ω : SkewGluing.MarkedInner} (h : ω.IsLegal) :
    (toCornerMark ω).IsLegal := by
  have hi : (toCornerMark ω).IsLegal ↔ ω.IsLegal := by
    cases ω with
    | mk E W v ac =>
      cases ac <;>
        simp [CornerGluing.MarkedInner.IsLegal, SkewGluing.MarkedInner.IsLegal,
          CornerGluing.MarkedInner.IsWellFormed, SkewGluing.MarkedInner.IsWellFormed,
          CornerGluing.MarkedInner.IsEmptyMark, SkewGluing.MarkedInner.IsEmptyMark,
          CornerGluing.MarkedInner.IsNonemptyMark, SkewGluing.MarkedInner.IsNonemptyMark,
          CornerGluing.MarkedInner.AttachmentMatches, SkewGluing.MarkedInner.AttachmentMatches,
          toCornerMark, toCornerCase] <;> rfl
  exact hi.mpr h

theorem toCornerMark_compose (ω : SkewGluing.MarkedInner) (D : SkewGluing.Diagram) :
    (toCornerMark ω).compose D = ω.compose D := by
  cases ω with
  | mk E W v ac => cases ac <;> rfl

theorem toCornerMark_period (ω : SkewGluing.MarkedInner) :
    (toCornerMark ω).period = ω.period := rfl

theorem toCornerMark_width (ω : SkewGluing.MarkedInner) :
    (toCornerMark ω).width = ω.width := rfl

end SkewRibbonPeriod
