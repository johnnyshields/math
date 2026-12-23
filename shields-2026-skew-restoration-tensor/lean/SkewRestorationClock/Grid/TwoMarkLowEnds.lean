/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkLowEnds.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionSumsEr
import SkewRestorationClock.Strip.WordsFree

/-!
# Common initial sums for two independent marked inners

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(\eqref{eq:two-frames}): "The initial and terminal sums are common on the two originals."

The initial head `neutralHead ω A p 0` (resp. turned initial head `neutralHeadTurn ω A p 0`) of a
composite `ω ∘ A` agrees with the block `0` of the forward (resp. turned) global projection of any
board `P` that has the end windows of `ω` (`LowEnds`) and the corresponding end cut
(`neutralHead_zero_eq_profile`, `neutralHeadTurn_zero_eq_profile`).

For a source profile `P₁` over the mark `ω_L` (the mark of the chart) and a Schur mate `P₂` over an
independent legal mark `ω_K` of the same pitch and width, equality of Schur functions gives equality
of the sums of the forward and turned projections at block `0` (`hsum_profiles_own`).  Thus the sum
of the two initial heads of the mate's incident child equals the sum of the initial head of the left
source end and the turned initial head of the right source end (`hsum_two_marks`), with no
identification of the marks `ω_L` and `ω_K` or of the end windows of `P₁` and `P₂`.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

set_option maxHeartbeats 2000000

/-- **The neutral head at block `0` agrees with the block `0` of any board with the same first
window and end cut.** -/
theorem neutralHead_zero_eq_profile {p n : ℕ} {P : Profile n} {ω : MarkedInner} {A : Diagram}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hA : IsConnectedSkew A)
    (hw : ω.width ≤ Prof.span P) (hcut : IsCut (Prof.properPaddedInverse P) (ω.width + 1))
    (hl : LowEnds (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
      ω p A) :
    neutralHead ω A p 0 =
      Operators.blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
        0 0 (ω.width + 1) := by
  unfold neutralHead
  simp only [Nat.zero_mul]
  obtain ⟨hL₁, h0₁, -⟩ := bdL_facts (ω.compose A)
  have hs₁ := strip_span hω hp hA
  have hw₁ := width_lt_of_legal hω hp
  have hpos₁ := Words.span_pos hA
  exact blk_projOp_zero_eq hL₁ (Prof.isPaddedInverse_properPaddedInverse P) h0₁
    (Prof.properPadded_zero_notMem P) (by rw [hs₁]; nlinarith) (by omega)
    (isCut_head_zero hω hp hf hA) (by simpa using hcut)
    (fun c hc => (hl.1 c hc).symm) (fun c hc => (hl.2.1 c hc).symm)

/-- **The turned neutral head at block `0` agrees with the block `0` of the turned board of any
profile with the same last window and end cut.** -/
theorem neutralHeadTurn_zero_eq_profile {p n : ℕ} {P : Profile n} {ω : MarkedInner} {A : Diagram}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hA : IsConnectedSkew A)
    (hw : ω.width ≤ Prof.span P)
    (hcut : IsCut (Prof.properPaddedInverse P) (Prof.span P - ω.width))
    (hl : LowEnds (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
      ω p A) :
    neutralHeadTurn ω A p 0 =
      Operators.blk (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
        0 0 (ω.width + 1) := by
  unfold neutralHeadTurn
  simp only [Nat.zero_mul]
  obtain ⟨hL₁, -, hlast₁⟩ := bdL_facts (ω.compose A)
  have hs₁ := strip_span hω hp hA
  have hw₁ := width_lt_of_legal hω hp
  have hpos₁ := Words.span_pos hA
  have e₁ : Prof.span (cellProfile (ω.compose A)).2 - ω.width = span A * p := by rw [hs₁]; omega
  have c₁ : IsCut (bdL (ω.compose A)) (Prof.span (cellProfile (ω.compose A)).2 - ω.width) := by
    rw [e₁]; exact isCut_head_last hω hp hf hA
  obtain ⟨hP₁, hQ₁, tC₁, tI₁⟩ := hl.2.2
  have hwin₁ : (Prof.span (cellProfile (ω.compose A)).2 - ω.width) + (ω.width + 1) ≤
      Prof.span (cellProfile (ω.compose A)).2 + 1 := by rw [hs₁]; omega
  have f₁C := winSel_congr_idx e₁ hwin₁ hQ₁
    (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2))
  have f₁I := winSel_congr_idx e₁ hwin₁ hQ₁
    (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2))
  refine blk_projOp_antiT_zero_eq hL₁ (Prof.isPaddedInverse_properPaddedInverse P) hlast₁
    (Prof.properPadded_last_notMem P) (by rw [hs₁]; omega) hw c₁ hcut
    (blk_last_eq hL₁ (Prof.isPaddedInverse_properPaddedInverse P) hwin₁ hP₁ c₁ hcut ?_ ?_)
  · exact f₁C.trans tC₁.symm
  · exact f₁I.trans tI₁.symm

/-- **The common initial sums for two independent marks.**  The source profile `P₁` has the end
windows of `ωL` (`DL`, `DR` source outers), the Schur mate `P₂` has the end windows of `ωK` (`AK`
mate outer), and both have their end cuts; no relation between `ωL` and `ωK` is assumed beyond
equal pitch and width. -/
theorem hsum_two_marks {p n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
    (hm : Prof.span P₂ = Prof.span P₁) (hS : P₁.schur = P₂.schur) (hw0 : 0 < Prof.span P₁)
    {ωL ωK ωE ωR : MarkedInner} {DL DR AK AE AR : Diagram}
    (hωL : ωL.IsLegal) (hpL : ωL.period = p) (hf : 2 ≤ p)
    (hωK : ωK.IsLegal) (hpK : ωK.period = p)
    (hDL : IsConnectedSkew DL) (hDR : IsConnectedSkew DR) (hAK : IsConnectedSkew AK)
    (hE : ωE = ωK.rotate) (hAE : AE = rotate AK) (hR : ωR = ωL.rotate) (hAR : AR = rotate DR)
    (hwK : ωE.width = ωL.width) (hwR : ωR.width = ωL.width) (hwK' : ωK.width = ωL.width)
    (hwP₁ : ωL.width ≤ Prof.span P₁)
    (c₁0 : IsCut (Prof.properPaddedInverse P₁) (ωL.width + 1))
    (c₁T : IsCut (Prof.properPaddedInverse P₁) (Prof.span P₁ - ωL.width))
    (c₂0 : IsCut (Prof.properPaddedInverse P₂) (ωL.width + 1))
    (c₂T : IsCut (Prof.properPaddedInverse P₂) (Prof.span P₂ - ωL.width))
    (hlL : LowEnds (Finset.univ.image (Prof.properCol P₁)) (Finset.univ.image (Prof.properRow P₁))
      ωL p DL)
    (hlR : LowEnds (Finset.univ.image (Prof.properCol P₁)) (Finset.univ.image (Prof.properRow P₁))
      ωL p DR)
    (hlK : LowEnds (Finset.univ.image (Prof.properCol P₂)) (Finset.univ.image (Prof.properRow P₂))
      ωK p AK) :
    castMat hwK (neutralHeadTurn ωE AE p 0) + castMat hwK (neutralHead ωE AE p 0) =
      neutralHead ωL DL p 0 + castMat hwR (neutralHead ωR AR p 0) := by
  subst hE hAE hR hAR
  have fL := neutralHead_zero_eq_profile (P := P₁) hωL hpL hf hDL hwP₁ c₁0 hlL
  have fR := neutralHeadTurn_zero_eq_profile (P := P₁) hωL hpL hf hDR hwP₁ c₁T hlR
  have hwP₂ : ωK.width ≤ Prof.span P₂ := by omega
  have fK1 := neutralHead_zero_eq_profile (P := P₂) hωK hpK hf hAK hwP₂
    (by rw [hwK']; exact c₂0) hlK
  have fK2 := neutralHeadTurn_zero_eq_profile (P := P₂) hωK hpK hf hAK hwP₂
    (by rw [hwK']; exact c₂T) hlK
  have eK1 : castMat hwK (neutralHeadTurn ωK.rotate (rotate AK) p 0) =
      Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
        0 0 (ωL.width + 1) := by
    have h1 := congrArg (castMat hwK') fK1
    unfold neutralHead at h1
    unfold neutralHeadTurn
    simp only [Nat.zero_mul] at h1 ⊢
    rw [castMat_blk hwK', castMat_blk hwK'] at h1
    rw [castMat_blk hwK, blk_zero_antiT_rotate_compose hωK hAK ωL.width]
    exact h1
  have eK2 : castMat hwK (neutralHead ωK.rotate (rotate AK) p 0) =
      Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
        0 0 (ωL.width + 1) := by
    have h2 := congrArg (castMat hwK') fK2
    unfold neutralHeadTurn at h2
    unfold neutralHead
    simp only [Nat.zero_mul] at h2 ⊢
    rw [castMat_blk hwK', castMat_blk hwK'] at h2
    rw [castMat_blk hwK, blk_zero_rotate_compose hωK hAK ωL.width]
    exact h2
  have eR : castMat hwR (neutralHead ωL.rotate (rotate DR) p 0) =
      Operators.blk (projOp (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries)
        0 0 (ωL.width + 1) := by
    unfold neutralHeadTurn at fR
    unfold neutralHead
    simp only [Nat.zero_mul] at fR ⊢
    rw [castMat_blk hwR, blk_zero_rotate_compose hωL hDR ωL.width]
    exact fR
  rw [eK1, eK2, fL, eR]
  exact (hsum_profiles_own P₁ P₂ hm hS hw0 0 ωL.width).symm

end SkewRestorationClock.Grid
