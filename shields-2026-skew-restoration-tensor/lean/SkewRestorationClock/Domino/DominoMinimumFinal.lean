/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/DominoMinimumFinal.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.DominoMinimum
import SkewRestorationClock.Domino.SmallerFromChain
import SkewRestorationClock.Domino.BlueReach

/-!
# `prop:domino-minimum`

Formalizes `shields-2026-skew-restoration-clock.tex`, `prop:domino-minimum`: two proper legal
charts of the same pitch with domino outers and equal skew Schur functions, the first
source-minimal, have at least one empty color.

* `PropDominoMinimum`: in a domino base with a source minimum and canonical strips, no orientation
  has both colors with the largest order in red.
* `LemActiveRow`: in the setting of `sec:shifts`, some positive row is active ("the nonzero skew
  list cannot be supported at zero alone").
* `propDominoMinimum_of`: the case `d_* = q` (the test `eq:generate`) is `false_of_oriented`; the
  case `q < d_*` is `nonGenerating_false` for the `SubgroupContext` built from the oriented data.

Sorry-free; conditional on `LemOrderTwo`, the old `LemSmaller` (the case `d_* = q`), `LemActiveRow`
and the five statements of `nonGenerating_false`.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- **`prop:domino-minimum`.** -/
def PropDominoMinimum : Prop :=
  ∀ (p r : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart), DominoBase p r PF PH χ χ' →
    χ.IsSourceMinimal χ.parent →
    ∀ S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries,
      CanonicalStrips χ.parent χ'.parent PF PH S₁ S₂ S₃ S₄ →
      ∀ (K' : Type) [Field K'] [Algebra LambdaField K'] (ζ : K'), IsPrimitiveRoot ζ p →
        (p : K') ≠ 0 → (2 : K') ≠ 0 →
        ∀ Z B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧,
          OrientedLeading ζ S₁ S₂ S₃ S₄ Z B → False

/-- **Some positive row is active** in the setting of `sec:shifts`. -/
def LemActiveRow : Prop :=
  ∀ (p w q h b : ℕ) (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    ShiftSetting p w q h b S₁ S₂ S₃ S₄ → ∃ y, ActiveShift (redMat S₁ S₂ S₃) h q y

/-- The test `eq:generate` follows from `d_* = q`, in the form of the generation test. -/
theorem passes_of_generates {p q h : ℕ} {Z B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (hh : h < p) (hgen : GeneratesLiftCycle Z h q) : (dominoTestData Z B q h).Passes p := by
  classical
  right
  have key : ((Finset.Ioo 0 p).filter fun x => theta Z h q x ≠ 0) =
      ((Finset.Ioo 0 p).filter fun x => (dominoTestData Z B q h).θ x ≠ 0) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    have hx : ∀ x, x < p → theta Z h q x = (dominoTestData Z B q h).θ x := fun x hx =>
      theta_eq_ite Z hh hx
    constructor
    · rintro ⟨hx', hθ⟩
      exact ⟨hx', by rwa [← hx x hx'.2]⟩
    · rintro ⟨hx', hθ⟩
      exact ⟨hx', by rwa [hx x hx'.2]⟩
  unfold GeneratesLiftCycle at hgen
  rw [Finset.gcd_insert, key] at hgen
  convert hgen using 1
  · rw [gcd_eq_nat_gcd]; simp only [id_eq]; congr!
  · rfl

/-- **`prop:domino-minimum`** from `lem:order-two`, the generating case (`false_of_oriented`),
`LemActiveRow` and the statements of `sec:proper-subgroup`. -/
theorem propDominoMinimum_of (hO : LemOrderTwo) (hSm : LemSmaller) (hAct : LemActiveRow)
    (hNG : ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
      (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
      SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ → False)
    (hThm : ThmPitch) : PropDominoMinimum := by
  intro p r PF PH χ χ' hbase hmin S₁ S₂ S₃ S₄ hA K' _ _ ζ hζ hpK h2 Z B hor
  obtain ⟨hχ, hχ', hs⟩ := hbase.pair
  obtain ⟨w, hp2, hw, hNF, hNH, hwid, hwid'⟩ := domino_numerics hχ hχ' hs hbase.dom hbase.dom'
  have hch : χ.IsChartOf χ.parent := ⟨0, (SkewGluing.translate_zero).symm⟩
  have hch' : χ'.IsChartOf χ'.parent := ⟨0, (SkewGluing.translate_zero).symm⟩
  have hFc := hχ.1.isConnectedSkew_parent_of hch
  have hHc := hχ'.1.isConnectedSkew_parent_of hch'
  have hVF := varies_le_two hThm hχ
  have hVH := varies_le_two hThm hχ'
  have hsk := lem_skew_domino_of hFc hHc hp2 hw hNF hNH hVF hVH hbase.hcF hbase.hcH hbase.hS hA.1
    K' ζ hζ hpK
  have hspF : Prof.span PF = 2 * p + w := by
    have h := span_cellProfile hFc
    rw [hbase.hcF] at h
    exact h.trans hNF
  have hspH : Prof.span PH = 2 * p + w := by
    have h := span_cellProfile hHc
    rw [hbase.hcH] at h
    exact h.trans hNH
  have hq2 := hO p r PF PH χ χ' hbase hmin S₁ S₂ S₃ S₄ hA K' ζ hζ hpK h2 Z B hor
  obtain ⟨hcase, hboth, hmax⟩ := hor
  have core : ∀ T₃ T₄ : AnyStrip LambdaField p jtSeries,
      ((T₃ = S₃ ∧ T₄ = S₄) ∨ (T₃ = S₄ ∧ T₄ = S₃)) → SkewLawData ζ w S₁ S₂ T₃ T₄ →
      Z = redMat S₁ S₂ T₃ → B = blueMat S₁ S₂ T₄ → False := by
    intro T₃ T₄ hT hskT hZ hB
    subst hZ hB
    obtain ⟨hq1, hqp, hqd, hhw⟩ := leadingFacts hp2 hζ hpK h2 hskT hboth hmax
    have hq3 : 2 < blueQ ζ (blueMat S₁ S₂ T₄) := by omega
    have hbq := blueReachBound p w K' ζ S₁ S₂ T₃ T₄ hζ hpK h2 hskT hboth hmax hq3
    have hhlt := greatestReach_lt (by omega : 0 < p) (constMat (redMat S₁ S₂ T₃))
    have hsupp : ∀ y, 0 < y → y < p →
        theta (redMat S₁ S₂ T₃) (greatestReach (constMat (redMat S₁ S₂ T₃)) p)
          (blueQ ζ (blueMat S₁ S₂ T₄)) y ≠ 0 →
        blueQ ζ (blueMat S₁ S₂ T₄) ∣ y ∧ y + greatestReach (constMat (redMat S₁ S₂ T₃)) p < p :=
      fun y _ hyp hθ => theta_support _ hhlt hyp hθ
    have hshift : ShiftSetting p w (blueQ ζ (blueMat S₁ S₂ T₄))
        (greatestReach (constMat (redMat S₁ S₂ T₃)) p)
        (greatestReach (constMat (blueMat S₁ S₂ T₄)) p) S₁ S₂ T₃ T₄ :=
      { hp := hp2, hw := hw, hq := hq3, hqp := hqp, hqd := hqd
        root := ⟨K', inferInstance, inferInstance, ζ, hζ, hpK, h2, rfl, hmax, hskT⟩
        hh := rfl, hb := rfl, both := hboth, hbq := hbq, hhw := hhw, shiftMult := hsupp }
    by_cases hgen : GeneratesLiftCycle (redMat S₁ S₂ T₃)
        (greatestReach (constMat (redMat S₁ S₂ T₃)) p) (blueQ ζ (blueMat S₁ S₂ T₄))
    · exact false_of_oriented hO hSm hbase hmin hp2 hA hζ hpK h2 hsk _ _ ⟨hcase, hboth, hmax⟩
        (by
          rcases hT with ⟨e3, e4⟩ | ⟨e3, e4⟩
          · subst e3 e4
            exact passes_of_generates hhlt hgen
          · subst e3 e4
            exact passes_of_generates hhlt hgen)
    · -- `q < d_*`
      have hdpos : 0 < dStar (redMat S₁ S₂ T₃) (greatestReach (constMat (redMat S₁ S₂ T₃)) p)
          (blueQ ζ (blueMat S₁ S₂ T₄)) := Nat.pos_of_dvd_of_pos dStar_dvd_p (by omega)
      have hqdS : blueQ ζ (blueMat S₁ S₂ T₄) ∣ dStar (redMat S₁ S₂ T₃)
          (greatestReach (constMat (redMat S₁ S₂ T₃)) p) (blueQ ζ (blueMat S₁ S₂ T₄)) :=
        q_dvd_dStar hqd (fun y h0 hp hθ => (hsupp y h0 hp hθ).1)
      have hdq : blueQ ζ (blueMat S₁ S₂ T₄) < dStar (redMat S₁ S₂ T₃)
          (greatestReach (constMat (redMat S₁ S₂ T₃)) p) (blueQ ζ (blueMat S₁ S₂ T₄)) :=
        lt_of_le_of_ne (Nat.le_of_dvd hdpos hqdS) (fun e => hgen ((generatesLiftCycle_iff _ _ _).mpr e.symm))
      classical
      obtain ⟨y, hy⟩ := hAct p w _ _ _ S₁ S₂ T₃ T₄ hshift
      have hleast : ∃ x, ActiveShift (redMat S₁ S₂ T₃) (greatestReach (constMat (redMat S₁ S₂ T₃)) p)
          (blueQ ζ (blueMat S₁ S₂ T₄)) x ∧ ∀ z, ActiveShift (redMat S₁ S₂ T₃)
            (greatestReach (constMat (redMat S₁ S₂ T₃)) p) (blueQ ζ (blueMat S₁ S₂ T₄)) z → x ≤ z :=
        ⟨Nat.find ⟨y, hy⟩, Nat.find_spec ⟨y, hy⟩, fun z hz => Nat.find_min' ⟨y, hy⟩ hz⟩
      obtain ⟨x, hx⟩ := hleast
      exact hNG p r w _ _ _ x PF PH χ χ' S₁ S₂ T₃ T₄
        ⟨hbase, hmin, ⟨S₃, S₄, hA, hT⟩, hspF, hspH, ⟨hshift, hx, hdq⟩⟩
  rcases hcase with ⟨hZ, hB⟩ | ⟨hZ, hB⟩
  · exact core S₃ S₄ (Or.inl ⟨rfl, rfl⟩) hsk hZ hB
  · exact core S₄ S₃ (Or.inr ⟨rfl, rfl⟩) hsk.swap hZ hB

end SkewRestorationClock.Domino
