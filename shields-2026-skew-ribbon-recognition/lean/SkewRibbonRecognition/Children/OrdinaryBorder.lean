/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.OrdinaryBorderReadout
import SkewRibbonRecognition.Children.PinchedRowValue
import SkewRibbonRecognition.Comparison.DenWaves
import SkewRibbonRecognition.Comparison.OrdinaryBorderChart

/-!
# Both returned-column identities

Formalizes `ph:P-borders` in `shields-2026-skew-ribbon-recognition.tex`.
Recovers the neutral row by undoing the returned substitution, then reads
the two exact signed indices with the genuine opposite normalizer.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing PowerSeries Endpoints

/-- The row value before clock substitution. In each coefficient the lower-order substitution
corrections vanish because the previously recovered values are denominator coefficients. -/
theorem ordinary_border_fine_row {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) (hp : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (hδ : 0 < L.δ) :
    let r := L.μ.period.toNat
    let B := listOf (landingRows L) (landingRows L).card
    let D := listOf (landingColsOrd L t) (landingRows L).card
    let τ : ℕ := if (s : ℤ) < L.δ then 1 else 0
    let β := (s : ℤ) - L.δ + τ * r
    ∀ j ≤ L.M - 1 + τ, fineRec L t r s B D β j =
      -fineGz L t (((j : ℤ) - τ) * r + L.δ + t) := by
  classical
  intro r B D τ β
  have hp' : L.μ.HasPhases (s : ℤ) (t : ℤ) := Or.inr ⟨hW, hp⟩
  have hmix := not_isMixed_of_a hc
  obtain ⟨hs₀, hsv, _, _, _, hvr, _⟩ := ordWords L.legal hW hc hp
  obtain ⟨hr₀, hrz⟩ := period_toNat_pos L
  have hδv : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hδr : L.δ < (r : ℤ) := by change L.δ < (L.μ.period.toNat : ℤ); omega
  have hβ₀ : 0 ≤ β := by
    dsimp [β, τ]
    split_ifs <;> push_cast <;> omega
  let b := β.toNat
  have hbz : (b : ℤ) = β := Int.toNat_of_nonneg hβ₀
  obtain ⟨hBe, hDe⟩ := landing_lists_eq hc hp'
  have hl := landing_wholeLists hc hp'
  rw [← hBe, ← hDe] at hl
  have hs' := phase_mem_lowP hc hp'
  have Ho := emptyBaselineHyp_of_current (originalMark_of_branch hb) hcur hc hp'
  obtain ⟨q, hq, hfirst⟩ := exists_first_grade L
  have bd := ordinary_landing_bundle Ho.o hc hp' q hq hfirst (landingWaveCurrents_of_first Ho q hfirst)
  have hD := bd.hD
  rw [← hBe, ← hDe] at hD
  have hRow := landingRowValue_of_current_pinched hb hcur hc hW hp hδ
  have he (j : ℕ) (hj : j ≤ L.M - 1 + τ) : landingRecord L s t r (natRows L) (natCols L t) b j =
      -fineMap L (fineGz L t (((j : ℤ) - τ) * r + L.δ + t)) := by
    have hx := hRow j hj
    change PowerSeries.coeff j (rowRecordAt (landingBaseAlphabet L s t) r s B D β) = _ at hx
    unfold landingRecord
    rw [hBe, hDe, hbz, hx, ← map_neg]
    let z : ℤ := ((j : ℤ) - τ) * r + L.δ + t
    change -(if 0 ≤ z then (landingBaseG L s t).coeff z.toNat else 0) =
      fineMap L (-(if 0 ≤ z then (fineBaseG L t).coeff z.toNat else 0))
    split_ifs <;> simp only [map_neg, map_zero, ← fineMap_baseG L s t hmix, Polynomial.coeff_map]
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have hx := he j hj
    rw [landingRecord_eq_twist s t hmix hs' hr₀.ne' _ _ _ hl hD j,
      Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_wholeTwistMap, hBe, hDe, hbz] at hx
    change (∑ m ∈ Finset.range j, PowerSeries.coeff (j - m) (wholeTwistMap L s
          (fineRec L t r s B D β m))) + fineMap L (fineRec L t r s B D β j) = _ at hx
    have hz : (∑ m ∈ Finset.range j, PowerSeries.coeff (j - m) (wholeTwistMap L s
        (fineRec L t r s B D β m))) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm' := Finset.mem_range.mp hm
      rw [ih m hm' (by omega), map_neg, wholeTwistMap_fineGz, map_neg, PowerSeries.coeff_C,
        ite_eq_right (by omega), neg_zero]
    rw [hz, zero_add, ← map_neg] at hx
    exact (fineMap L).injective hx

end SkewRibbonRecognition.Comparison

namespace SkewRibbonRecognition

open SkewGluing Comparison Endpoints PowerSeries

noncomputable local instance (priority := 2000) borderAlg {ι : Type*} :
    Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra

private theorem coeff_one_affine_weight {K : Type*} [CommRing K] (x l : K) (f : PowerSeries K) :
    PowerSeries.coeff 1 ((PowerSeries.X * PowerSeries.C x + PowerSeries.C l) * f) =
      x * PowerSeries.coeff 0 f + l * PowerSeries.coeff 1 f := by
  rw [add_mul, map_add, mul_assoc, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul]
  simp [PowerSeries.coeff_C_mul]

set_option maxHeartbeats 1500000 in
/-- The two neutral coefficients at the returned column. The available outside coefficients,
all nonreturning low mates and the fixed denominator return enter the same compiler identity. -/
theorem ordinary_border_neutral_values {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) (hp : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (hδ : 0 < L.δ) :
    let B := listOf (landingRows L) (landingRows L).card
    let D := listOf (landingColsOrd L t) (landingRows L).card
    let Θ := Comparison.thetaSeries (neutralAlphabet L s t) L.μ.period.toNat s B D
      (L.μ.period + t - L.δ)
    PowerSeries.coeff 0 Θ = ordinaryBorderP L (L.δ + s - L.μ.period) ∧
      PowerSeries.coeff 1 Θ = ordinaryBorderP L (L.δ + s) := by
  classical
  intro B D Θ
  let r := L.μ.period.toNat
  let τ : ℕ := if (s : ℤ) < L.δ then 1 else 0
  let β : ℤ := (s : ℤ) - L.δ + τ * r
  let h := alphabet (fineH L t)
  let A := fineA (L := L) t r s L.δ B D
  let x := fun i : OutIn L => coordElt (inFine L i)
  let R := coordElt (clockCoord L s)
  let Θf := Comparison.thetaSeries h r s B D ((r : ℤ) + t - L.δ)
  let P (z : ℤ) := alphabet (↑(fineNeutralP L) : PowerSeries (CoordField (FineCoords L))) z
  let d₀ := Comparison.borderD L (L.δ + t)
  let d₁ := Comparison.borderD L ((r : ℤ) + L.δ + t)
  let E := Comparison.borderE L s
  have hph : L.μ.HasPhases (s : ℤ) (t : ℤ) := Or.inr ⟨hW, hp⟩
  obtain ⟨hr, hrz⟩ := period_toNat_pos L
  obtain ⟨hs, hsv, ht₀, htv, _, hvr, hN, _⟩ := ordWords L.legal hW hc hp
  have hδw : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hδv : L.δ ≤ L.μ.width := by omega
  have hδr : L.δ < (r : ℤ) := by change L.δ < (L.μ.period.toNat : ℤ); omega
  have o := originalMark_of_branch hb
  have hpin := pinches_of_original L hW hp (by change (L.w : ℤ) < L.μ.width; omega) o
  have he : (L.μ.width : ℤ) < L.δ + s := by have := hpin.1; omega
  have Ho := emptyBaselineHyp_of_current o hcur hc hph
  obtain ⟨q, hq, hfirst⟩ := exists_first_grade L
  have bd := ordinary_landing_bundle o hc hph q hq hfirst (landingWaveCurrents_of_first Ho q hfirst)
  have := outsideG_nonempty_of_not_row bd.mates (fun h => hb.2.2.2.1 (Or.inl h))
  have : CharZero (CoordField (FineCoords L)) := charZero_coordField _
  have nl := natListFacts hc hph
  have hl := landing_wholeLists hc hph
  obtain ⟨hBi, _, hB, _⟩ := landing_listingsH hc hph
  have hB' (b : Fin (landingRows L).card) : B b ≠ s := by
    intro he
    have hmem := ((hB (B b)).mp (Finset.mem_image_of_mem _ (Finset.mem_univ b))).1
    exact ordinary_s_not_mem_betaX L.legal hph hc (he ▸ hmem)
  have hM : 3 ≤ L.M := L.span_ge
  have h₂ (i j : OutIn L) : partialField (inFine L j) (fineF L t r s L.δ B D 2 i) = 0 :=
    bd.fb.mid 2 le_rfl (by omega) i j
  let l := borderLow bd.mates
  obtain ⟨hf₀, hf₁⟩ := ordinary_border_affine bd nl (by omega) (by omega) he h₂
  have hiso := fine_ordinary_border_isolation B D hl hBi hB' hδ hδr hδv bd.hs bd.mates
  have hrow := ordinary_border_fine_row hb hcur hc hW hp hδ
  have hrterm₀ : PowerSeries.coeff 0 (PowerSeries.X ^ (1 - τ) * rowRecordAt h r s B D β) =
      -(∑ i, l i * d₀ i) := by
    obtain ⟨hd₀, _⟩ := border_d_contractions bd.mates hδ hδr (by omega : t ≤ L.μ.width)
    change (∑ i, l i * d₀ i) = _ at hd₀
    rw [hd₀]
    by_cases hcarr : (s : ℤ) < L.δ
    · have hv := hrow 0 (by omega)
      change PowerSeries.coeff 0 (rowRecordAt h r s B D β) =
        -fineGz L t ((((0 : ℕ) : ℤ) - τ) * r + L.δ + t) at hv
      have ht : τ = 1 := ite_eq_left hcarr
      rw [ht, Nat.sub_self, pow_zero, one_mul]
      have hj : (((0 : ℕ) : ℤ) - τ) * r + L.δ + t = L.δ + t - r := by
        rw [ht]; push_cast; ring
      rwa [hj] at hv
    · have ht : τ = 0 := ite_eq_right hcarr
      rw [ht, Nat.sub_zero, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega : ¬ 1 ≤ 0)]
      have hd : ∀ i, d₀ i = 0 := by
        intro i
        rcases i with p | g
        · rfl
        · change (if (g.val.toNat : ℤ) = L.δ + t then _ else _) = 0
          refine ite_eq_right fun eq => ?_
          have hlo (b : Fin (landingRows L).card) : B b ≤ L.μ.width ↔ D b ≤ L.μ.width := by
            change listOf (landingRows L) (landingRows L).card b ≤ _ ↔
              listOf (landingColsOrd L t) (landingRows L).card b ≤ _
            rw [← nl.hB b, ← nl.hC b]
            exact_mod_cast nl.hlo b
          have hz := der_coeff_zero_rowRecordAt (h := h) (v := (L.μ.width : ℤ))
            (s := (s : ℤ)) (B₀ := B) (C₀ := D) (partialField (inFine L (.inr g))) r
            (fun m hm => alphabet_neg _ hm) (by positivity) (partialField_alphabet_outside (.inr g))
            hlo hsv hl.hC bd.hD β
          have hv := hrow 0 (by omega)
          change fineRec L t r s B D β 0 = _ at hv
          unfold fineRec at hv
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hv] at hz
          have hh : (((0 : ℕ) : ℤ) - τ) * (r : ℤ) + L.δ + t = (g.val.toNat : ℤ) := by
            simp [ht, eq]
          change partialField (outGC g) (-fineGz L t _) = 0 at hz
          rw [hh, map_neg, partialField_fineGz_outG, ite_eq_left rfl] at hz
          exact neg_ne_zero.mpr one_ne_zero hz
      rw [← hd₀, Finset.sum_eq_zero (fun i _ => by rw [hd i, mul_zero]), neg_zero]
  have hrterm₁ : PowerSeries.coeff 1 (PowerSeries.X ^ (1 - τ) * rowRecordAt h r s B D β) =
      -((∑ i, x i * d₀ i) + ∑ i, l i * d₁ i) := by
    obtain ⟨_, hd₁⟩ := border_d_contractions bd.mates hδ hδr (by omega : t ≤ L.μ.width)
    change ((∑ i, x i * d₀ i) + ∑ i, l i * d₁ i) = _ at hd₁
    rw [hd₁]
    by_cases hcarr : (s : ℤ) < L.δ
    · have hv := hrow 1 (by omega)
      change PowerSeries.coeff 1 (rowRecordAt h r s B D β) =
        -fineGz L t ((((1 : ℕ) : ℤ) - τ) * r + L.δ + t) at hv
      have ht : τ = 1 := ite_eq_left hcarr
      rw [ht, Nat.sub_self, pow_zero, one_mul]
      have hj : (((1 : ℕ) : ℤ) - τ) * r + L.δ + t = L.δ + t := by
        rw [ht]; push_cast; ring
      rwa [hj] at hv
    · have hv := hrow 0 (by omega)
      change PowerSeries.coeff 0 (rowRecordAt h r s B D β) =
        -fineGz L t ((((0 : ℕ) : ℤ) - τ) * r + L.δ + t) at hv
      have ht : τ = 0 := ite_eq_right hcarr
      rw [ht, Nat.sub_zero, pow_one, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul]
      have hj : (((0 : ℕ) : ℤ) - τ) * r + L.δ + t = L.δ + t := by
        rw [ht]; push_cast; ring
      rwa [hj] at hv
  let f₀ := fineF (L := L) t r s L.δ B D 0
  let f₁ := fineF (L := L) t r s L.δ B D 1
  have c₀ : PowerSeries.coeff 0 Θf + (∑ i, l i * f₀ i) - R * (∑ i, l i * d₀ i) = 0 := by
    have he := congrArg (PowerSeries.coeff 0) hiso
    rw [mul_assoc (PowerSeries.C R), map_sub, map_neg, map_sum, PowerSeries.coeff_C_mul, hrterm₀] at he
    have hx (i : OutIn L) : PowerSeries.coeff 0
        ((PowerSeries.X * PowerSeries.C (x i) + PowerSeries.C (l i)) *
          kindF (inKind L i) h r s L.δ B D (inPos L i)) = l i * f₀ i := by
      simp [h, f₀, fineF, coeffZ, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [Finset.sum_congr rfl (fun i _ => hx i)] at he
    change PowerSeries.coeff 0 Θf = _ at he
    linear_combination he
  have c₁ : PowerSeries.coeff 1 Θf + (∑ i, (x i * f₀ i + l i * f₁ i)) -
      R * ((∑ i, x i * d₀ i) + ∑ i, l i * d₁ i) = 0 := by
    have he := congrArg (PowerSeries.coeff 1) hiso
    rw [mul_assoc (PowerSeries.C R), map_sub, map_neg, map_sum, PowerSeries.coeff_C_mul, hrterm₁] at he
    simp only [coeff_one_affine_weight] at he
    change PowerSeries.coeff 1 Θf = -(∑ i, (x i * f₀ i + l i * f₁ i)) - _ at he
    linear_combination he
  obtain ⟨he₀, he₁⟩ := ordinary_border_low_orders A bd.skew x l E d₀ d₁ f₀ f₁ R _ _ hf₀ hf₁ c₀ c₁
  obtain ⟨ep₀, ep₁⟩ := border_e_contractions bd.mates hδ hδr (by omega : s ≤ L.μ.width) he bd.hs
  have hp₀ : PowerSeries.coeff 0 Θf = P (L.δ + s - r) := he₀.trans ep₀
  have hp₁ : PowerSeries.coeff 1 Θf = P (L.δ + s) := he₁.trans ep₁
  have hmap : neutralAlphabet L s t = (fun m => fineMap L (h m)) := by
    funext m
    rw [← alphabet_map, map_fineH L s t (not_isMixed_of_a hc)]
    unfold neutralAlphabet landingBaseGinv
    rw [chartAlphabet_eq_alphabet]
  have hθ : Θ = PowerSeries.map (fineMap L) Θf := by
    change Comparison.thetaSeries (neutralAlphabet L s t) r s B D (L.μ.period + t - L.δ) = _
    rw [hmap, ← hrz, thetaSeries_map (fineMap L) h r s B D bd.hD]
  have hP (z : ℤ) : fineMap L (P z) = ordinaryBorderP L z := by
    unfold P ordinaryBorderP
    rw [← alphabet_map, ← Polynomial.polynomial_map_coe, fineMap_neutralP]
  rw [hθ, PowerSeries.coeff_map, PowerSeries.coeff_map, hp₀, hp₁, hP, hP, hrz]
  exact ⟨rfl, rfl⟩

/-- `ph:P-borders` with the actual returned normalizer separately rebuilt for each coframe. -/
theorem ordinary_P_borders_of_current {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) (hp : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (hδ : 0 < L.δ) :
    let P := (cellProfile L.μ.E).2
    let g := gfullK hΛ P t
    let gStar := gfullK hΛ P.rotate (L.μ.width - (s : ℤ))
    cofaceP P.rotate (L.δ + L.μ.width - t) / gStar = cofaceP P (L.δ + s) / g ∧
      cofaceP P.rotate (L.δ + L.μ.width - t - L.μ.period) / gStar =
        cofaceP P (L.δ + s - L.μ.period) / g := by
  intro P g gStar
  obtain ⟨_, hsv, _, _, _, hvr, hN, _⟩ := ordWords L.legal hW hc hp
  have hv : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hN' : P.xi 0 = L.μ.period + L.μ.width :=
    (span_eq_xi_zero L.legal.1.1).symm.trans hN
  obtain ⟨h₀, h₁⟩ := ordinary_physical_borders_of_theta hW hc hp (L.μ.period + t - L.δ)
    (L.δ + s - L.μ.period) (L.δ + s) (by omega) (by omega) (by omega)
    (ordinary_border_neutral_values hb hcur hc hW hp hδ)
  rw [hN', show L.μ.period + (L.μ.width : ℤ) - (L.μ.period + (t : ℤ) - L.δ) =
    L.δ + L.μ.width - t by ring] at h₁
  rw [hN', show L.μ.period + (L.μ.width : ℤ) - (L.μ.period + (L.μ.period + (t : ℤ) - L.δ)) =
    L.δ + L.μ.width - t - L.μ.period by ring] at h₀
  exact ⟨h₁, h₀⟩

end SkewRibbonRecognition
