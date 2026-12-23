-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedLeftZ.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedLeftZ.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedLeftZ.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedZ
import SkewRibbonRecognition.Cofaces.MixedZRecords

/-!
# The left coframe of the two-copy diagram at a low row, over `Frac Λ`

The port of `Z_left_coframe_upper` from the coherent letters to the generic letters of `Frac Λ`: at
a row `i` below the third period, the left coframe of `Z` is the ratio of two entries of the
`α`-row of the inverse baseline.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewRibbonRecognition.Comparison SkewCofactorIndependence
  SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap

section Z

variable {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .d) {s t : ℤ} (hph : ω.HasPhases s t)
include hl hc hph

theorem Z_left_coframe_upperΛ {n : ℕ} {P : Profile n} (hP : cellProfile (twoCopy ω) = ⟨n, P⟩) :
    ∃ (hX : (mixRows ω).card = n + 1) (hY : (mixCols ω s t).card = n + 1)
      (cB : Fin (n + 1) → ℤ) (α : Fin (n + 1)), cB = decEnum (mixCols ω s t) hY ∧
      P.xi = decEnum (mixRows ω) hX ∧ cB α = 2 * ω.period + s ∧
      ∀ hf : ((jtLab (letterOf Endpoints.fracLetters) P.xi cB)⁻¹ *ᵥ fun i => letterOf Endpoints.fracLetters (P.xi i - t)) α ≠ 0,
      ∀ i : Fin n, ∃ e : Fin (n + 1) ≃ Fin (n + 1),
        (∀ k, P.zeta (e k) = Function.update cB α t k) ∧
        (i.succ.val < (ordBp ω).card + ((ordBm ω).card + (ordBp ω).card) →
          leftVecOf Endpoints.fracLetters (betaDiagramOf P) i =
            (jtLab (letterOf Endpoints.fracLetters) P.xi cB)⁻¹ α i.succ /
              (jtLab (letterOf Endpoints.fracLetters) P.xi cB)⁻¹ α 0) := by
  obtain ⟨hX, hY, cB, α, hcB, hxi, hα, H⟩ := coframes_twoCopy_d_invΛ hl hc hph hP
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  refine ⟨hX, hY, cB, α, hcB, hxi, hα, fun hf i => ?_⟩
  obtain ⟨-, hall⟩ := H hf
  obtain ⟨e, he, hQ, hle⟩ := hall i
  refine ⟨e, he, fun hi => ?_⟩
  have hdet := baselineΛ_ne_zero hl hc hph hX hY
  have hfilt1 : ((mixCols ω s t).filter (ω.period ≤ ·)).card =
      (ordBp ω).card + ((ordBm ω).card + (ordBp ω).card) :=
    card_filter_one_baseSet (r := ω.period) (w := ω.width) (by omega) (by omega)
      (mixCs_bounds hl hc hph) (ordCm_bounds (ω := ω)) (card_mixCs hl hc hph)
      (card_ordBm_eq_ordCm hl hc hph).symm
  have hfilt : ((mixCols ω s t).filter (2 * ω.period ≤ ·)).card = (ordBp ω).card :=
    card_filter_two_baseSet (r := ω.period) (w := ω.width) (by omega) (by omega)
      (mixCs_bounds hl hc hph) (ordCm_bounds (ω := ω)) (card_mixCs hl hc hph)
  have ha0 : 0 < (ordBp ω).card := by
    rw [card_ordBp_eq_mixCp hl hc hph]; omega
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hαlt : α.val < (ordBp ω).card := by
    have := (decEnum_lt_card_iff (mixCols ω s t) hY (2 * ω.period) α).mp (by
      rw [← hcB, hα]; omega)
    rwa [hfilt] at this
  set B := jtLab (letterOf Endpoints.fracLetters) P.xi cB with hBdef
  set bt : Fin (n + 1) → FractionRing Lambda := fun i => letterOf Endpoints.fracLetters (P.xi i - t) with hbt
  set d := e.symm (Fin.last n) with hddef
  have hle' : leftVecOf Endpoints.fracLetters (betaDiagramOf P) i = zQ B bt α d i.succ / zQ B bt α d 0 := hle
  have hQ' : zQ B bt α d 0 ≠ 0 := hQ
  by_cases hdα : d = α
  · rw [hle', hdα, Q_col_alpha, Q_col_alpha]
  · have hdl : (ordBp ω).card + ((ordBm ω).card + (ordBp ω).card) ≤ d.val := by
      by_contra hlt
      push_neg at hlt
      have hk : (ordBp ω).card + ((ordBm ω).card + (ordBp ω).card) < n + 1 := by
        have h1 := mixRows_card hl hc hph
        rw [hX] at h1
        have h2 := card_ordBp_eq_mixCp hl hc hph
        omega
      set k : Fin (n + 1) := ⟨(ordBp ω).card + ((ordBm ω).card + (ordBp ω).card), hk⟩ with hkdef
      have hkα : k ≠ α := fun h => by have := congrArg Fin.val h; simp [hkdef] at this; omega
      have hk2 : cB k < ω.period := by
        by_contra hge
        push_neg at hge
        have := (decEnum_lt_card_iff (mixCols ω s t) hY ω.period k).mp (by rw [← hcB]; exact hge)
        rw [hfilt1] at this
        simp [hkdef] at this
      have hd2 : ω.period ≤ cB d := by
        rw [hcB]
        exact (decEnum_lt_card_iff (mixCols ω s t) hY ω.period d).mpr (by rw [hfilt1]; exact hlt)
      have hz1 := he k
      have hz2 := he d
      rw [Function.update_of_ne hkα] at hz1
      rw [Function.update_of_ne hdα] at hz2
      have hlast : e d = Fin.last n := by simp [hddef]
      have := P.zeta_strictAnti.antitone (Fin.le_last (e k))
      rw [hz1, ← hlast, hz2] at this
      omega
    have hda : (ordBp ω).card ≤ d.val := by omega
    have hB0 : B⁻¹ d 0 = 0 := by
      have := mixBaseline_inv_zero_two hl hc hph hΛ hΛ_neg hX hY hdet d 0 hda (by simpa using ha0)
      rw [hBdef, hxi, hcB, letterOf_fracΛ]
      exact this
    have hBi : B⁻¹ d i.succ = 0 := by
      have := mixBaseline_inv_zero_one hl hc hph hΛ hΛ_neg hX hY hdet d i.succ hdl hi
      rw [hBdef, hxi, hcB, letterOf_fracΛ]
      exact this
    have hQ0 : zQ B bt α d 0 = -((B⁻¹ *ᵥ bt) d * B⁻¹ α 0) := Q_col_lower B bt α d 0 hdα hB0
    have hQi : zQ B bt α d i.succ = -((B⁻¹ *ᵥ bt) d * B⁻¹ α i.succ) :=
      Q_col_lower B bt α d i.succ hdα hBi
    rw [hQ0] at hQ'
    have hd0 : (B⁻¹ *ᵥ bt) d ≠ 0 := fun h0 => hQ' (by rw [h0, zero_mul, neg_zero])
    rw [hle', hQi, hQ0, neg_div_neg_eq, mul_div_mul_left _ _ hd0]

end Z

end SkewRibbonRecognition
