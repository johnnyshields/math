/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairTurned.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairFinal

/-!
# `lem:native-pair`, first sentence for a member spanning in the turned reading

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`): "A doubly free pair with a spanning member is native in both readings."

The proper board of the half-turned mate `PH.rotate` is the turned board of `PH`
(`properPaddedInverse_rotate`), so a member spanning in the turned reading is the plain member of the
half-turned pair, whose chart is `χ.rotate`.  `lem_native_pair_chart_turned` is
`lem_native_pair_chart_prod` for `(χ.rotate, PF.rotate, PH.rotate)`, restated on the boards of `PH`:
the head of the turned reading has the flags of a neutral choice (the flags of the proper board of
`PH.rotate` in the window `[a, a + w]`) and is the gauged head of any padded inverse with those
flags, and the plain head is the turn of such a padded inverse.  The cap table is that of the
half-turned mark.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing SkewRestorationClock.Words SkewRestorationClock.Probes
  SkewRestorationClock.Windows SkewRestorationClock.Grid

theorem blk_antiT_rotate {r : ℕ} (PH : Profile (r + 1)) (a w : ℕ) :
    blk (antiT (Prof.properPaddedInverse PH.rotate)) a a (w + 1) =
      blk (Prof.properPaddedInverse PH) a a (w + 1) := by
  have e1 := blk_rotate PH.rotate a w
  rw [Profile.rotate_rotate] at e1
  exact e1.symm

theorem isCut_antiT_rotate {r : ℕ} (PH : Profile (r + 1)) (d : ℕ) :
    IsCut (antiT (Prof.properPaddedInverse PH.rotate)) d ↔ IsCut (Prof.properPaddedInverse PH) d := by
  have e1 := isCut_rotate_iff PH.rotate d
  rw [Profile.rotate_rotate] at e1
  exact e1.symm

/-- **The half-turned data of a chart source and a mate.** -/
theorem lem_native_pair_chart_turned {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1)) (hS : PF.schur = PH.schur)
    (v : ℤ × ℤ) (hFeq : F = translate v PF.cells) (hwinE : WindowsAgree p χ.ω.E PH.cells)
    {t w a : ℕ} (hwid : χ.ω.width = w) (hat : a = t * p) (ht1 : 1 ≤ t) (htM : t < span χ.D)
    (hw : 0 < w)
    (cH : IsCut (Prof.properPaddedInverse PH) a)
    (cH' : IsCut (Prof.properPaddedInverse PH) (a + (w + 1)))
    (cHa : IsCut (antiT (Prof.properPaddedInverse PH)) a)
    (cHa' : IsCut (antiT (Prof.properPaddedInverse PH)) (a + (w + 1))) :
    ∃ (cs : SkewGluing.AttachCase) (s t' : ℕ) (R Cb : Finset ℕ), IsBase cs s t' R Cb ∧
      (blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) 0 (Fin.last w) ≠ 0 →
        (∃ e : ℤ, (e = 0 ∨ e = 1) ∧
          ∀ hwin : a + (w + 1) ≤ Prof.span PH.rotate + 1,
          ((winSel a w hwin (properBoardPair PH.rotate).I).image Fin.val,
            (winSel a w hwin (properBoardPair PH.rotate).C).image Fin.val) =
              slotHead cs s t' R Cb e e ∧
          ∀ (Ln : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
            (Cn In : Finset (Fin (w + 1))),
            IsPaddedInverse (mulMat w jtSeries) Ln Cn In →
            In.image Fin.val = (slotHead cs s t' R Cb e e).1 →
            Cn.image Fin.val = (slotHead cs s t' R Cb e e).2 →
            blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) = Ln ∧
              ∀ g : PhysicalCoframeField⟦X⟧,
                gaugedHead jtSeries g (blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1)) =
                  gaugedHead jtSeries g Ln) ∧
        ∃ e' : ℤ, (e' = 0 ∨ e' = 1) ∧
          ∀ (Zn : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
            (Cn In : Finset (Fin (w + 1))),
            IsPaddedInverse (mulMat w jtSeries) Zn Cn In →
            (In.image Fin.val, Cn.image Fin.val) = slotHead cs s t' R Cb e' e' →
            blk (Prof.properPaddedInverse PH) a a (w + 1) = antiT Zn ∧
              ∀ g : PhysicalCoframeField⟦X⟧,
                gaugedHead jtSeries g (blk (Prof.properPaddedInverse PH) a a (w + 1)) =
                  gaugedHead jtSeries g (antiT Zn)) := by
  classical
  have hχ' : IsProperLegalOfPitch χ.rotate p := ⟨hχ.1.rotate, hχ.2⟩
  have hF' : χ.rotate.IsChartOf (SkewGluing.rotate F) := TwoRoots.chart_rotate hχ.1 hF
  obtain ⟨v', hFeq'⟩ := rotate_mate_cells PF hFeq
  have hS' : PF.rotate.schur = PH.rotate.schur := by
    rw [Profile.schur_rotate, Profile.schur_rotate]; exact hS
  have hwid' : χ.rotate.ω.width = w := by rw [← hwid]; exact MarkedInner.width_rotate _
  have hM' : t < span χ.rotate.D := by
    change t < span (SkewGluing.rotate χ.D); rw [span_rotate]; exact htM
  have hwinE' : WindowsAgree p χ.rotate.ω.E PH.rotate.cells := by
    have hEc : IsConnectedSkew χ.ω.E := (hχ.1.2.2.2).1.1
    have h1 := windowsAgree_rotate hEc PH.isConnectedSkew_cells hwinE
    obtain ⟨c, hc⟩ : ∃ c, SkewGluing.rotate PH.cells = translate c PH.rotate.cells :=
      ⟨_, Windows.rotate_cells_eq PH⟩
    have hne := (isConnectedSkew_rotate PH.isConnectedSkew_cells).2.1
    have h2 := Domino.windowsAgree_translate_right hne (-c) h1
    rwa [hc, translate_translate_eq, neg_add_cancel, translate_zero] at h2
  obtain ⟨cs, s, t', R, Cb, hbase, h1, -⟩ := lem_native_pair_chart_prod hχ' hF' PF.rotate PH.rotate
    hS' v' hFeq' hwinE' hwid' hat ht1 hM' hw
    ((isCut_rotate_iff PH a).mpr cHa) ((isCut_rotate_iff PH _).mpr cHa')
    ((isCut_antiT_rotate PH a).mpr cH) ((isCut_antiT_rotate PH _).mpr cH')
  refine ⟨cs, s, t', R, Cb, hbase, fun hc => ?_⟩
  rw [← blk_rotate PH a w] at hc
  obtain ⟨⟨e, he, hfl, hnat⟩, e', he', hturn⟩ := h1 hc
  refine ⟨⟨e, he, fun hwin => ⟨hfl, ?_⟩⟩, e', he', ?_⟩
  · intro Ln Cn In hLn hI hC
    have := hnat Ln Cn In hLn hI hC
    rwa [blk_rotate] at this
  · intro Zn Cn In hZn hf
    have := hturn Zn Cn In hZn hf
    rwa [blk_antiT_rotate] at this

end SkewRestorationClock.Compensation
