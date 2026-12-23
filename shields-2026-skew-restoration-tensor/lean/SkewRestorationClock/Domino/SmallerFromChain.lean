/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SmallerFromChain.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.SmallerChain
import SkewRestorationClock.Domino.CollectiveBase

/-!
# `lem:smaller` from the chain of `sec:lifts` and `sec:individual`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`sec:individual`, `lem:smaller`) with «The leading levels on the pitch cycle» (`lem:leading`).

`lemSmaller_of_chain` turns the hypotheses of `LemSmaller` into a `LiftContext`: the oriented
quadruple is the canonical one or the one with the two strips of the mate exchanged;
`q = blueQ`, `q ∣ p`, `q < p` and `h ≡ w (mod q)` come from the arithmetic of `lem:leading`
(`leadingFacts`, from `leading_domino_of`); the skew relation of the simultaneous row list `θ`
is `thetaSkew_of_skewLaw`; the generating test `eq:generate` of `GeneratesLiftCycle` is the test of
the generation test (`generates_of_passes`); the chosen active shift exists (`exists_chosenShift`).
The one assertion of `lem:leading` not proved is the reach bound `b ≤ q - 2`, the Prop
`BlueReachBound`.

`lemSmaller_of_chain`: `LemSmaller` from `ThmPitch`, `BlueReachBound` and the three statements of
the chain `OrderedStep`, `Ceiling`, `SmallerFromRegular`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- **The reach bound of `lem:leading`.**  For the skew-law data of an oriented quadruple with both
colors, the largest order of a colored frequency in red and `2 < q`, the blue input list has reach
`b ≤ q - 2`, `b` the greatest reach of `B₀` and `q = blueQ`.  The rest of `lem:leading` is proved
here: the arithmetic part is `leading_domino_of` (`leadingFacts`), and the skew relation of the row
list is `thetaSkew_of_skewLaw`. -/
def BlueReachBound : Prop :=
  ∀ (p w : ℕ) (K' : Type) [Field K'] [Algebra LambdaField K'] (ζ : K')
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    IsPrimitiveRoot ζ p → (p : K') ≠ 0 → (2 : K') ≠ 0 → SkewLawData ζ w S₁ S₂ S₃ S₄ →
    BothLevels (redMat S₁ S₂ S₃) (blueMat S₁ S₂ S₄) →
    MaxInRed ζ (redMat S₁ S₂ S₃) (blueMat S₁ S₂ S₄) →
    2 < blueQ ζ (blueMat S₁ S₂ S₄) →
      greatestReach (constMat (blueMat S₁ S₂ S₄)) p + 2 ≤ blueQ ζ (blueMat S₁ S₂ S₄)

open Classical in
theorem greatestReach_lt {K : Type*} [Field K] {p : ℕ} (hp : 0 < p) (D0 : ℕ → ℕ → K) :
    greatestReach D0 p < p := by
  unfold greatestReach
  have := Nat.findGreatest_le (P := fun a => levelPoly D0 p a ≠ 0) (p - 1)
  omega

/-- **The row list at an input within `[0, p)`**: `Z(0)_{x, x+h}` at multiples of `q`, `0`
elsewhere (and `0` when `x + h ≥ p`). -/
theorem theta_eq_ite {p h q x : ℕ} (Z : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (hh : h < p)
    (hx : x < p) :
    theta Z h q x = if q ∣ x then constMat Z x (x + h) else 0 := by
  unfold theta
  by_cases hq : q ∣ x
  · simp only [if_pos hq]
    by_cases hxh : x + h < p
    · rw [sLevel_neg _ (by omega) (by omega)]
      unfold constMat
      rw [dif_pos ⟨hx, hxh⟩]
      have e1 : (⟨h + x - h, by omega⟩ : Fin p) = ⟨x, hx⟩ := Fin.ext (by simp)
      have e2 : (⟨h + x, by omega⟩ : Fin p) = ⟨x + h, hxh⟩ := Fin.ext (by simp [Nat.add_comm])
      rw [e1, e2]
    · have hm : (h + x) % p = h + x - p := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      unfold sLevel
      rw [hm, if_neg (by omega)]
      simp [constMat, hxh]
  · simp [hq]

/-- A nonzero row shift is a multiple of `q` with `y + h < p`. -/
theorem theta_support {p h q y : ℕ} (Z : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (hh : h < p)
    (hy : y < p) (hθ : theta Z h q y ≠ 0) : q ∣ y ∧ y + h < p := by
  rw [theta_eq_ite Z hh hy] at hθ
  by_cases hq : q ∣ y
  · refine ⟨hq, ?_⟩
    rw [if_pos hq] at hθ
    by_contra hc
    exact hθ (by simp [constMat, hc])
  · rw [if_neg hq] at hθ; exact absurd rfl hθ

/-- **The test of the generation test is `eq:generate`**: with both colors present and `h < p`, the
passing test says the active positive shifts together with `p` generate `q ℤ / p ℤ`. -/
theorem generates_of_passes {p q h : ℕ} {Z B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (hboth : BothLevels Z B) (hh : h < p) (hpass : (dominoTestData Z B q h).Passes p) :
    GeneratesLiftCycle Z h q := by
  classical
  have hne : ¬ (dominoTestData Z B q h).upperSupportEmpty := by
    rintro (h1 | h1)
    · exact h1 hboth.1
    · exact h1 hboth.2
  have hg := hpass.resolve_left hne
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
  unfold GeneratesLiftCycle
  rw [Finset.gcd_insert, key]
  convert hg using 1
  · rw [gcd_eq_nat_gcd]; simp only [id_eq]; congr!
  · rfl

/-- **The chosen active shift exists**: from the skew relation of the row list and the generating
test `eq:generate` with `q < p`. -/
theorem exists_chosenShift {p w h q : ℕ} {Z : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (hw : w < p) (hqp : q < p) (hgen : GeneratesLiftCycle Z h q)
    (hskew : ∀ x, x < p →
      theta Z h q x = -theta Z h q ((((w : ℤ) - h - x) % p).toNat)) :
    ∃ x, ChosenShift Z h q w x := by
  classical
  by_cases hHM : HeadMeets Z h q w
  · obtain ⟨n, hn, hθ⟩ := hHM
    by_cases hn0 : n = 0
    · subst hn0
      by_cases hwh : h = w
      · exfalso
        subst hwh
        have h0 := hskew 0 (by omega)
        have e : (((h : ℤ) - h - ((0 : ℕ) : ℤ)) % p).toNat = 0 := by simp
        rw [e] at h0
        exact hθ (self_eq_neg.mp h0)
      · have e : ((((w : ℤ) - h - ((0 : ℕ) : ℤ)) % p).toNat) = w - h := by
          have : (((w : ℤ) - h - ((0 : ℕ) : ℤ)) % p) = ((w - h : ℕ) : ℤ) := by
            rw [Int.emod_eq_of_lt] <;> push_cast <;> omega
          rw [this]; simp
        have h0 := hskew 0 (by omega)
        rw [e] at h0
        refine ⟨w - h, ⟨by omega, by omega, ?_⟩, fun _ => by omega,
          fun hc => absurd ⟨0, hn, hθ⟩ hc⟩
        intro hz
        rw [hz, neg_zero] at h0
        exact hθ h0
    · exact ⟨n, ⟨by omega, by omega, hθ⟩, fun _ => hn, fun hc => absurd ⟨n, hn, hθ⟩ hc⟩
  · have hne : ∃ y, ActiveShift Z h q y := by
      by_contra hno
      push Not at hno
      have hempty : (Finset.Ioo 0 p).filter (fun x => theta Z h q x ≠ 0) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.notMem_empty, iff_false, not_and,
          not_not]
        intro hy
        by_contra hθ
        exact hno y ⟨hy.1, hy.2, hθ⟩
      unfold GeneratesLiftCycle at hgen
      rw [hempty] at hgen
      simp at hgen
      omega
    exact ⟨Nat.find hne, Nat.find_spec hne, fun h => absurd h hHM, fun _ y hy => Nat.find_min' hne hy⟩

/-- **The arithmetic of `lem:leading` for an oriented quadruple**: `1 < q < p`, `q ∣ p` and
`h ≡ w (mod q)` for `q = blueQ`, `h` the greatest reach of `Z`. -/
theorem leadingFacts {p w : ℕ} (hp : 2 ≤ p)
    {S₁ S₂ T₃ T₄ : AnyStrip LambdaField p jtSeries}
    {K' : Type} [Field K'] [Algebra LambdaField K'] {ζ : K'} (hζ : IsPrimitiveRoot ζ p)
    (hpK : (p : K') ≠ 0) (h2 : (2 : K') ≠ 0) (hsk : SkewLawData ζ w S₁ S₂ T₃ T₄)
    (hboth : BothLevels (redMat S₁ S₂ T₃) (blueMat S₁ S₂ T₄))
    (hmax : MaxInRed ζ (redMat S₁ S₂ T₃) (blueMat S₁ S₂ T₄)) :
    1 < blueQ ζ (blueMat S₁ S₂ T₄) ∧ blueQ ζ (blueMat S₁ S₂ T₄) < p ∧
      blueQ ζ (blueMat S₁ S₂ T₄) ∣ p ∧
      ((greatestReach (constMat (redMat S₁ S₂ T₃)) p : ℕ) : ℤ) ≡ w [ZMOD blueQ ζ (blueMat S₁ S₂ T₄)] := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨cd, h, b, hh, hb', hhne, hDr, hbne, hBr, hred, hblue, hlead⟩ :=
    leading_domino_of hp hζ hpK h2 hsk hboth.1 hboth.2
  have hgZ := greatestReach_eq hh hhne hDr
  have hgB := greatestReach_eq hb' hbne hBr
  obtain ⟨x, hx, hxmax⟩ := hmax
  rw [hgZ] at hx hxmax
  rw [hgB] at hxmax
  have hq : blueQ ζ (blueMat S₁ S₂ T₄) = blueOrder cd := by
    unfold blueQ blueOrder
    rw [hgB, hblue]
  rw [hq, hgZ]
  obtain ⟨h1, h3, h4, h5, h6⟩ := hlead (addOrderOf x)
    ⟨x, hred ▸ hx, rfl, fun y hy => hxmax y (by rwa [hred, hblue] at hy)⟩
  refine ⟨h1, lt_of_lt_of_le h3 (Nat.le_of_dvd (by omega) h5), h4.trans h5, ?_⟩
  exact Int.modEq_iff_dvd.2 (by simpa using dvd_neg.2 h6)

/-- **The skew relation of the row list** `θ_x = -θ_{w - h - x}` (indices modulo `p`), for the
skew-law data of an oriented quadruple with both colors, `q = blueQ` dividing `p` and
`h ≡ w (mod q)`. -/
theorem thetaSkew_of_skewLaw {p w : ℕ} (hp : 2 ≤ p)
    {S₁ S₂ T₃ T₄ : AnyStrip LambdaField p jtSeries}
    {K' : Type} [Field K'] [Algebra LambdaField K'] {ζ : K'} (hζ : IsPrimitiveRoot ζ p)
    (hpK : (p : K') ≠ 0) (h2 : (2 : K') ≠ 0) (hsk : SkewLawData ζ w S₁ S₂ T₃ T₄)
    (hboth : BothLevels (redMat S₁ S₂ T₃) (blueMat S₁ S₂ T₄))
    (hqp : blueQ ζ (blueMat S₁ S₂ T₄) ∣ p)
    (hhw : ((greatestReach (constMat (redMat S₁ S₂ T₃)) p : ℕ) : ℤ) ≡ w
      [ZMOD blueQ ζ (blueMat S₁ S₂ T₄)]) :
    ∀ x, x < p →
      theta (redMat S₁ S₂ T₃) (greatestReach (constMat (redMat S₁ S₂ T₃)) p)
          (blueQ ζ (blueMat S₁ S₂ T₄)) x =
        -theta (redMat S₁ S₂ T₃) (greatestReach (constMat (redMat S₁ S₂ T₃)) p)
          (blueQ ζ (blueMat S₁ S₂ T₄)) ((((w : ℤ) -
            greatestReach (constMat (redMat S₁ S₂ T₃)) p - x) % p).toNat) := by
  have : NeZero p := ⟨by omega⟩
  have hbase := leadBase_domino_normalized_of hp hζ hpK h2 hsk
  obtain ⟨h, hh, hhne, hDr⟩ := exists_greatest_reach (L := K') _ hboth.1
  obtain ⟨b, hb, hBne, hBr⟩ := exists_greatest_reach (L := K') _ hboth.2
  have hLH := LeadHyp.mk hbase hDr hBr
  have hgZ := greatestReach_eq hh hhne hDr
  rw [hgZ] at hhw ⊢
  have hqd : ((blueQ ζ (blueMat S₁ S₂ T₄) : ℕ) : ℤ) ∣ (h : ℤ) - w := by
    have := Int.modEq_iff_dvd.1 hhw
    simpa using dvd_neg.2 this
  set Z := redMat S₁ S₂ T₃
  set q := blueQ ζ (blueMat S₁ S₂ T₄)
  have hskΘ : ∀ r : ℕ, r < p → constMat Z r (r + h) =
      -constMat Z ((-(r : ℤ) - ((h : ℤ) - w)) % (p : ℤ)).toNat
        (((-(r : ℤ) - ((h : ℤ) - w)) % (p : ℤ)).toNat + h) := by
    intro r hr
    have := row_skew_of_leadHyp (σ := ℕ+) hζ hpK hLH hr
    rw [← map_neg] at this
    exact (algebraMap LambdaField K').injective this
  intro x hx
  have hs := theta_skew hqp hqd (fun r => constMat Z r (r + h)) hskΘ hx
  have hr' : ((-(x : ℤ) - ((h : ℤ) - w)) % (p : ℤ)).toNat < p := by
    have h0 : 0 ≤ (-(x : ℤ) - ((h : ℤ) - w)) % (p : ℤ) := Int.emod_nonneg _ (by omega)
    have h1 : (-(x : ℤ) - ((h : ℤ) - w)) % (p : ℤ) < p := Int.emod_lt_of_pos _ (by omega)
    omega
  have e : (-(x : ℤ) - ((h : ℤ) - w)) = (w : ℤ) - h - x := by ring
  rw [e] at hs hr'
  rw [theta_eq_ite Z hh hx, theta_eq_ite Z hh hr']
  exact hs

/-- **`lem:smaller` from the chain.**  Given `thm:pitch`, the reach bound of `lem:leading`
(`BlueReachBound`) and the three statements `OrderedStep`, `Ceiling`, `SmallerFromRegular` over
lift contexts: in a domino comparison with a source minimum, both colors present and the test
`eq:generate` passing with `2 < q`, the source composition has a proper legal chart of pitch
`q`. -/
theorem lemSmaller_of_chain (hThm : ThmPitch) (hLS : BlueReachBound)
    (hO : OrderedStep) (hC : Ceiling) (hS : SmallerFromRegular) : LemSmaller := by
  intro p r PF PH χ χ' hbase hmin S₁ S₂ S₃ S₄ hA K' _ _ ζ hζ hpK h2 Z B hor hpass hq3
  obtain ⟨hχ, hχ', hs⟩ := hbase.pair
  obtain ⟨w, hp2, hw, hNF, hNH, hwid, hwid'⟩ := domino_numerics hχ hχ' hs hbase.dom hbase.dom'
  have hch : χ.IsChartOf χ.parent := ⟨0, (translate_zero).symm⟩
  have hch' : χ'.IsChartOf χ'.parent := ⟨0, (translate_zero).symm⟩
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
  obtain ⟨hcase, hboth, hmax⟩ := hor
  have core : ∀ T₃ T₄ : AnyStrip LambdaField p jtSeries,
      ((T₃ = S₃ ∧ T₄ = S₄) ∨ (T₃ = S₄ ∧ T₄ = S₃)) → SkewLawData ζ w S₁ S₂ T₃ T₄ →
      Z = redMat S₁ S₂ T₃ → B = blueMat S₁ S₂ T₄ →
        ∃ χ'' : Chart, IsProperLegalOfPitch χ'' (blueQ ζ B) ∧ χ''.IsChartOf χ.parent := by
    intro T₃ T₄ hT hskT hZ hB
    subst hZ hB
    obtain ⟨hq1, hqp, hqd, hhw⟩ := leadingFacts hp2 hζ hpK h2 hskT hboth hmax
    have hbq := hLS p w K' ζ S₁ S₂ T₃ T₄ hζ hpK h2 hskT hboth hmax hq3
    have hhlt := greatestReach_lt (by omega : 0 < p) (constMat (redMat S₁ S₂ T₃))
    have hsupp : ∀ y, 0 < y → y < p →
        theta (redMat S₁ S₂ T₃) (greatestReach (constMat (redMat S₁ S₂ T₃)) p)
          (blueQ ζ (blueMat S₁ S₂ T₄)) y ≠ 0 →
        blueQ ζ (blueMat S₁ S₂ T₄) ∣ y ∧ y + greatestReach (constMat (redMat S₁ S₂ T₃)) p < p :=
      fun y _ hyp hθ => theta_support _ hhlt hyp hθ
    have hgen := generates_of_passes hboth hhlt hpass
    obtain ⟨x, hx⟩ := exists_chosenShift hw hqp hgen
      (thetaSkew_of_skewLaw hp2 hζ hpK h2 hskT hboth hqd hhw)
    have setting : LiftSetting p w (blueQ ζ (blueMat S₁ S₂ T₄))
        (greatestReach (constMat (redMat S₁ S₂ T₃)) p)
        (greatestReach (constMat (blueMat S₁ S₂ T₄)) p) x S₁ S₂ T₃ T₄ :=
      { hp := hp2, hw := hw, hq := hq3, hqp := hqp, hqd := hqd
        root := ⟨K', inferInstance, inferInstance, ζ, hζ, hpK, h2, rfl, hmax, hskT⟩
        hh := rfl, hb := rfl, both := hboth, hbq := hbq, hhw := hhw, shiftMult := hsupp
        gen := hgen, chosen := hx }
    have ctx : LiftContext p r w (blueQ ζ (blueMat S₁ S₂ T₄))
        (greatestReach (constMat (redMat S₁ S₂ T₃)) p)
        (greatestReach (constMat (blueMat S₁ S₂ T₄)) p) x PF PH χ χ' S₁ S₂ T₃ T₄ :=
      { base := hbase, hmin := hmin, strips := ⟨S₃, S₄, hA, hT⟩, spanF := hspF, spanH := hspH,
        setting := setting }
    exact hS _ _ _ _ _ _ _ PF PH χ χ' S₁ S₂ T₃ T₄ ctx (allRegular_of_chain hO hC ctx)
  rcases hcase with ⟨hZ, hB⟩ | ⟨hZ, hB⟩
  · exact core S₃ S₄ (Or.inl ⟨rfl, rfl⟩) hsk hZ hB
  · exact core S₄ S₃ (Or.inr ⟨rfl, rfl⟩) hsk.swap hZ hB

end SkewRestorationClock.Domino
