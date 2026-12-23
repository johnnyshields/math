/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2HTrail.lean (dependency closure of the cell admission)
import SkewRestorationClock.Operators.Tied2RowsMain
import SkewRestorationClock.Operators.Tied2Trail
import SkewRestorationClock.Operators.Tied2Corner

/-!
# `hTrail` of `lem:tied` from the leading windows at the heads `M - t` and `M`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "In each source read the leading interval is stationary at sites
`1, …, M` ... Evaluation of the initial gauge gives the intrinsic coframe of the leading component and
hence its literal flags, the same at sites `1` through `M`.  They are contained in the initial support
pair.  The terminal interval at sites `0` through `M - 1` is fixed by reflection."

`tied_hTrail`: the trailing window `[w - d, w]` of the plus head `t`, and of the minus head `t`, is
contained in the initial window.  The route: the reflection `x ↦ N - x` turns the trailing window of
the head `t` into the leading window of the head `s = M - t` (`trail_of_rows`); the rows of the leading
windows of the heads `s` and `M` agree (`tied_rows_eq`, the pole argument on the conjugate boards); the
nonzero corner of the mate at the terminal head `M` follows from that at `s` because the source windows
at `s` and `M` have equal selections (`corner_ne_zero_terminal`).  Inputs: the tied signature at the
head `s` (nonzero corners and associate leading colors), the equal selections of the source windows at
`s` and `M`, the first-row inclusions of `lem:include` at `s`, and the heights of the source word.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The rows of the leading windows of the heads `s` and `M` of the mate agree.** -/
theorem tied_hTrail {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w d s t : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (hd0 : 0 < d) (hdw : d + 1 ≤ w) (hs1 : 1 ≤ s) (hsM : s < M) (hst : s + t = M)
    (hwfull : t * p + (w + 1) ≤ Prof.span PF + 1)
    (hm : Prof.span PH = Prof.span PF)
    (h1 : ∀ j, j < M → heightB PF.cells (j * p + w) = 1)
    (h2 : ∀ j, j < M → heightB PF.cells ((j + 1) * p - 1) = 1)
    (hall : ∀ i ≤ M, heightB PF.cells (i * p + d) = 1 ∧
      heightB PF.cells (i * p + (w - d - 1)) = 1)
    (hconjF : ∃ s, conjN PF = s + 1) (hconjH : ∃ s, conjN PH = s + 1)
    (hws : s * p + (d + 1) ≤ Prof.span PF + 1) (hwM : M * p + (d + 1) ≤ Prof.span PF + 1)
    (hcs : blk (hm ▸ Prof.properPaddedInverse PH) (s * p) (s * p) (d + 1) 0 (Fin.last d) ≠ 0)
    (hcsm : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (s * p) (s * p) (d + 1) 0
      (Fin.last d) ≠ 0)
    (hA1 : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = d)
      (hs' : Prof.span P' = d),
      blk (hm ▸ Prof.properPaddedInverse PH) (s * p) (s * p) (d + 1) =
        hs ▸ Prof.fullPaddedInverse P →
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (s * p) (s * p) (d + 1) =
        hs' ▸ Prof.fullPaddedInverse P' → Associated P.schur P'.schur)
    (hsrcSel : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      winSel (s * p) d hws CF = winSel (M * p) d hwM CF ∧
        winSel (s * p) d hws IF = winSel (M * p) d hwM IF ∧
        winSel (s * p) d hws (CF.map Fin.revPerm.toEmbedding) =
          winSel (M * p) d hwM (CF.map Fin.revPerm.toEmbedding) ∧
        winSel (s * p) d hws (IF.map Fin.revPerm.toEmbedding) =
          winSel (M * p) d hwM (IF.map Fin.revPerm.toEmbedding))
    (hsrcIncl : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl d (s * p) (by omega) hws CF IF ∧
      Incl d (s * p) (by omega) hws (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding)) :
    ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (∀ x : Fin (w + 1), w - d ≤ (x : ℕ) → x ∈ winSel (t * p) w hwfull CH →
        winEmb 0 w (by omega) x ∈ CH) ∧
      (∀ x : Fin (w + 1), w - d ≤ (x : ℕ) →
        x ∈ winSel (t * p) w hwfull (IH.map Fin.revPerm.toEmbedding) →
        winEmb 0 w (by omega) x ∈ IH.map Fin.revPerm.toEmbedding)   := by
  intro CH IH hH
  have wcs := winCuts_lead PF PH hS hm hp hspan hdw hs1 hsM.le h1 h2 hall
  have wcM := winCuts_lead PF PH hS hm hp hspan hdw (show 1 ≤ M by omega) le_rfl h1 h2 hall
  have wc0 := winCuts_init PF PH hS hm hspan hdw hall
  obtain ⟨hcM, hcMm⟩ := corner_ne_zero_terminal PF PH hS hm hd0 hws hwM wcs wcM (by simpa using wc0) hcs hcsm
    hsrcSel
  obtain ⟨R1, R2⟩ := tied_rows_eq PF PH hS hp hspan hd0 hdw hs1 hsM hm h1 h2 hall hconjF hconjH hws
    hwM hcs hcsm hcM hcMm hA1 hsrcSel hsrcIncl CH IH hH
  exact trail_of_rows hst hspan hdw hwfull hws hwM CH IH R1 R2

end SkewRestorationClock.Operators
