/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2SelInclWire.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2SigTransfer
import SkewRestorationClock.Operators.RibbonJoin

/-!
# The tied case of `RibbonSelIncl`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`prop:ribbon-outer`, `lem:tied`): "At positive width ... the nonspanning arguments give the initial
inclusion in both readings"; the case "coincident positive signatures".

`ribbonSelIncl_of_tied_case`: for one proper legal ribbon chart `F`, a source profile `PF` and a Schur
mate `PH` (the data of `RibbonSelIncl`), the signature of the source at one internal head `t` (`hd0`,
`hdle`, `hnosp`, `hsigH`, `hsa`, `hsb`, `hcolor`: see `lem_tied_chart_incl_sig`) gives the two inclusions
that `RibbonSelIncl` asks at every internal head: `Incl w (j p)` of the proper selections of `PH` and
`Incl w ((M - j) p)` of the turned ones.  `lem_tied_chart_incl_sig_all` supplies them on a padded inverse
of the mate board over the span of `PF`; `natSet_sel_cast` identifies that padded inverse with the proper
selections of `PH`, and `incl_iff` transports `Incl` along equal selected values.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Ribbon.Homog

/-- `Incl` depends on the selections only through their values. -/
theorem incl_of_natSet_eq {m m' w a : ℕ} (hw0 : 0 + (w + 1) ≤ m + 1) (hb : a + (w + 1) ≤ m + 1)
    (hw0' : 0 + (w + 1) ≤ m' + 1) (hb' : a + (w + 1) ≤ m' + 1)
    {C I : Finset (Fin (m + 1))} {C' I' : Finset (Fin (m' + 1))}
    (hC : natSet C = natSet C') (hI : natSet I = natSet I') (h : Incl w a hw0 hb C I) :
    Incl w a hw0' hb' C' I' := by
  rw [incl_iff] at h ⊢
  rw [hC, hI] at h
  exact h

theorem natSet_map_rev_congr {m m' : ℕ} (hm : m = m') (S : Finset (Fin (m + 1)))
    (S' : Finset (Fin (m' + 1))) (h : natSet S = natSet S') :
    natSet (S.map Fin.revPerm.toEmbedding) = natSet (S'.map Fin.revPerm.toEmbedding) := by
  subst hm
  have : S = S' := by
    ext x
    have := congrArg (fun T => (x : ℕ) ∈ T) h
    simpa [mem_natSet_iff] using this
  rw [this]

/-- **The tied case of `RibbonSelIncl`**, from the signature of the source at one internal head. -/
theorem ribbonSelIncl_of_tied_case {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r : ℕ}
    (PF PH : Profile (r + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {M' t d : ℕ}
    (hM' : span χ.D = M' + 1) (hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1)
    (ht1 : 1 ≤ t) (ht : t < span χ.D) (hd0 : 0 < d) (hdle : d ≤ χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    (hsigH : heightB PF.cells (t * p + d) = 1 ∧
      heightB PF.cells (Prof.span PF - (t * p + (d + 1))) = 1)
    (hsa : blk (Prof.properPaddedInverse PF) (t * p) (t * p) (d + 1) 0 (Fin.last d) ≠ 0)
    (hsb : blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (d + 1) 0 (Fin.last d) ≠ 0)
    (hcolor : blk (Prof.properPaddedInverse PF) (t * p) (t * p) (d + 1) 0 (Fin.last d) =
      blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (d + 1) 0 (Fin.last d)) :
    (∀ j, 1 ≤ j → j < M' + 1 → ∀ hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
        Incl χ.ω.width (j * p) hw0 hws (Finset.univ.image (Prof.properCol PH))
          (Finset.univ.image (Prof.properRow PH))) ∧
      (∀ j, 1 ≤ j → j < M' + 1 → ∀ hws : (M' + 1 - j) * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
        Incl χ.ω.width ((M' + 1 - j) * p) hw0 hws
          ((Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding)) := by
  have hall := lem_tied_chart_incl_sig_all hchart hF' hD PF PH v hFeq hS hm ht1 ht hd0 hdle hnosp
    hsigH hsa hsb hcolor
  have hcast : ∀ (CH IH : Finset (Fin (Prof.span PF + 1))),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      natSet CH = natSet (Finset.univ.image (Prof.properCol PH)) ∧
        natSet IH = natSet (Finset.univ.image (Prof.properRow PH)) := fun CH IH hH =>
    natSet_sel_cast hm (Prof.isPaddedInverse_properPaddedInverse PH) hH
  refine ⟨fun j hj1 hjM hws => ?_, fun j hj1 hjM hws => ?_⟩
  · obtain ⟨CH, IH, hH, hI⟩ := hall j hj1 (by omega)
    obtain ⟨hc, hi⟩ := hcast CH IH hH
    exact incl_of_natSet_eq (by omega) (by omega) hw0 hws hc hi
      (hI (by omega) (by omega)).1
  · obtain ⟨CH, IH, hH, hI⟩ := hall (M' + 1 - j) (by omega) (by omega)
    obtain ⟨hc, hi⟩ := hcast CH IH hH
    exact incl_of_natSet_eq (by omega) (by omega) hw0 hws
      (natSet_map_rev_congr hm.symm _ _ hi) (natSet_map_rev_congr hm.symm _ _ hc)
      (hI (by omega) (by omega)).2

end SkewRestorationClock.Operators
