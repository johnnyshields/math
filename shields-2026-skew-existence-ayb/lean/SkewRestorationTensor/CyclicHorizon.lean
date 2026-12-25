/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CyclicHorizon.lean (cited tensor)
import SkewRestorationTensor.CanonicalPairedReadouts

/-!
# Recognition of bilateral period strips on a finite horizon

A measured coefficient at a signed depth can be placed with its column in the first period.
If the shifted output is negative, causality makes it zero; otherwise the physical board contains
it through the fitted horizon. This transfers a finite paired comparison to the actual bilateral
compensated strips in `sec:starts`.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Words PowerSeries PeriodPromotion NeutralContinuation

variable {K : Type*} [Field K]

private theorem integerPhase_shift {p : ℕ} (hp : 0 < p) (r q : ℤ) :
    integerPhase p hp (r + q * p) = integerPhase p hp r := by
  apply Fin.ext
  change ((r + q * (p : ℤ)) % (p : ℤ)).toNat = (r % (p : ℤ)).toNat
  rw [Int.add_mul_emod_self_right]

/-- Finite phase matrices extend by simultaneous shifts of their actual physical coordinates. -/
theorem bilateralPhaseEntry_shift {p : ℕ} (hp : 0 < p) (A : Matrix (Fin p) (Fin p) K⟦X⟧)
    (r c q : ℤ) : bilateralPhaseEntry p hp A (r + q * p) (c + q * p) =
      bilateralPhaseEntry p hp A r c := by
  have hpZ : (p : ℤ) ≠ 0 := by omega
  unfold bilateralPhaseEntry
  rw [Int.add_mul_ediv_right _ _ hpZ, Int.add_mul_ediv_right _ _ hpZ,
    integerPhase_shift, integerPhase_shift, add_sub_add_right_eq_sub]
  by_cases h : c / (p : ℤ) ≤ r / (p : ℤ)
  · rw [ite_eq_left (show c / (p : ℤ) + q ≤ r / (p : ℤ) + q by omega), ite_eq_left h]
  · rw [ite_eq_right (show ¬ c / (p : ℤ) + q ≤ r / (p : ℤ) + q by omega), ite_eq_right h]

private theorem bilateralPhaseEntry_neg_row {p : ℕ} (hp : 0 < p)
    (A : Matrix (Fin p) (Fin p) K⟦X⟧) {r c : ℤ}
    (hr : r < 0) (hc : 0 ≤ c) (hcp : c < p) : bilateralPhaseEntry p hp A r c = 0 := by
  have hpZ : (0 : ℤ) < p := by omega
  have hc0 := Int.ediv_eq_zero_of_lt hc hcp
  have horder : ¬ c / (p : ℤ) ≤ r / (p : ℤ) := by
    intro h
    rw [hc0] at h
    have hm := Int.emod_nonneg r (ne_of_gt hpZ)
    have he := Int.emod_add_mul_ediv r p
    have hprod := mul_nonneg (le_of_lt hpZ) h
    omega
  rw [bilateralPhaseEntry, ite_eq_right horder]

private theorem bilateralPhaseEntry_add {p : ℕ} (hp : 0 < p)
    (A B : Matrix (Fin p) (Fin p) K⟦X⟧) (r c : ℤ) :
    bilateralPhaseEntry p hp (A + B) r c =
      bilateralPhaseEntry p hp A r c + bilateralPhaseEntry p hp B r c := by
  unfold bilateralPhaseEntry
  split_ifs <;> simp

private theorem depthEntry_cyclicMatrixStrip_pair {p : ℕ} (hp : 0 < p)
    (A B : Matrix (Fin p) (Fin p) K⟦X⟧) (v y : ℤ) :
    depthEntry p (cyclicMatrixStrip p hp A + cyclicMatrixStrip p hp B) v y =
      bilateralPhaseEntry p hp (A + B) y (y - v) := by
  rw [bilateralPhaseEntry_add]
  by_cases hv : (1 : ℤ) - p ≤ v
  · rw [← cyclicMatrixStrip_entry, ← cyclicMatrixStrip_entry]
    simp only [matrixEntry, sub_sub_cancel, depthEntry, ite_eq_left hv, Pi.add_apply, map_add]
  · have hv' : y - (y - v) < 1 - (p : ℤ) := by omega
    rw [bilateralPhaseEntry_upperBand _ _ _ _ _ hv',
      bilateralPhaseEntry_upperBand _ _ _ _ _ hv', add_zero]
    exact ite_eq_right hv

/-- Equality of the paired cyclic unrollings on a physical board determines the signed rows
through depth `D` whenever that board contains a period plus the fitting reach `D`. -/
theorem sameThrough_of_finite_cyclic_pair {N p : ℕ} (hp : 0 < p) (hspan : p ≤ N + 1)
    {D : ℤ} (hfit : D + (p : ℤ) - 1 ≤ N)
    (A B C E : Matrix (Fin p) (Fin p) K⟦X⟧)
    (hfinite : unrollPhaseMatrix N hp A + unrollPhaseMatrix N hp B =
      unrollPhaseMatrix N hp C + unrollPhaseMatrix N hp E) :
    SameThrough p D (cyclicMatrixStrip p hp A + cyclicMatrixStrip p hp B)
      (cyclicMatrixStrip p hp C + cyclicMatrixStrip p hp E) := by
  intro v hv y
  rw [depthEntry_cyclicMatrixStrip_pair, depthEntry_cyclicMatrixStrip_pair]
  let c := y - v
  let q := -(c / (p : ℤ))
  let r' := y + q * p
  let c' := c + q * p
  change bilateralPhaseEntry p hp (A + B) y c = bilateralPhaseEntry p hp (C + E) y c
  rw [← bilateralPhaseEntry_shift hp (A + B) y c q, ← bilateralPhaseEntry_shift hp (C + E) y c q]
  change bilateralPhaseEntry p hp (A + B) r' c' = bilateralPhaseEntry p hp (C + E) r' c'
  have hpZ : (0 : ℤ) < p := by omega
  have hcmod : c' = c % (p : ℤ) := by
    have he := Int.emod_add_mul_ediv c p
    dsimp only [c', q]
    linear_combination -he
  have hc0 : 0 ≤ c' := by rw [hcmod]; exact Int.emod_nonneg c (ne_of_gt hpZ)
  have hcp : c' < p := by rw [hcmod]; exact Int.emod_lt_of_pos c hpZ
  by_cases hr0 : 0 ≤ r'
  · have hrel : r' = c' + v := by dsimp [r', c', c]; ring
    have hrN : r' ≤ N := by omega
    have hcN : c' ≤ N := by omega
    let ri : Fin (N + 1) := ⟨r'.toNat, by omega⟩
    let ci : Fin (N + 1) := ⟨c'.toNat, by omega⟩
    have hri : (ri.val : ℤ) = r' := Int.toNat_of_nonneg hr0
    have hci : (ci.val : ℤ) = c' := Int.toNat_of_nonneg hc0
    rw [← hri, ← hci, bilateralPhaseEntry_add, bilateralPhaseEntry_add]
    simp only [bilateralPhaseEntry_eq_unroll hp]
    exact congrArg (fun X : Matrix (Fin (N + 1)) (Fin (N + 1)) K => X ri ci) hfinite
  · rw [bilateralPhaseEntry_neg_row hp (A + B) (by omega) hc0 hcp,
      bilateralPhaseEntry_neg_row hp (C + E) (by omega) hc0 hcp]

/-- Equality of the actual paired compensated matrices gives the finite-depth paired premise
of `CyclicPromotionData` on the same four cyclic strips. -/
theorem actual_cyclic_pair_sameThrough {N k w : ℕ} {D : ℤ}
    (hspan : k + 1 ≤ N + 1) (hfit : D + (k + 1 : ℕ) - 1 ≤ N)
    (S S' T T' : AnyStrip LambdaField (k + 1) jtSeries)
    (hS : HeadData w S) (hS' : HeadData w S') (hT : HeadData w T) (hT' : HeadData w T')
    (hmod : N % (k + 1) = w)
    (hfinite : let F := canonicalFiniteReading S hS hmod
      let F' := canonicalFiniteReading S' hS' hmod
      let G := canonicalFiniteReading T hT hmod
      let G' := canonicalFiniteReading T' hT' hmod
      F.compensated F' + F'.compensated F = G.compensated G' + G'.compensated G) :
    let A := actualCyclicComparison S S' T T'
    SameThrough (k + 1) D
      (A.compensated.sourcePlus + A.compensated.sourceTurn)
      (A.compensated.matePlus + A.compensated.mateTurn) := by
  dsimp only at hfinite
  rw [canonicalFiniteReading_compensated_eq_unroll, canonicalFiniteReading_compensated_eq_unroll,
    canonicalFiniteReading_compensated_eq_unroll, canonicalFiniteReading_compensated_eq_unroll]
    at hfinite
  exact sameThrough_of_finite_cyclic_pair (by omega) hspan (by omega)
    (cyclicCompensatedMatrix S S') (cyclicCompensatedMatrix S' S)
    (cyclicCompensatedMatrix T T') (cyclicCompensatedMatrix T' T) hfinite

/-- The two paired sums of actual canonical strips agree throughout the fitting bilateral depth
range. The only range input is that a physical period plus the measured depth fits the board. -/
theorem canonical_bilateral_pair_sameThrough {B H : Diagram} {χ θ : Chart} {k r : ℕ}
    (hB : IsConnectedSkew B) (hH : IsConnectedSkew H) (hEq : cellSchur B = cellSchur H)
    (hχ : χ.IsProperLegal) (hθ : θ.IsProperLegal) (hch : χ.IsChartOf B) (hch' : θ.IsChartOf H)
    (hp : χ.period = k + 1) (hp' : θ.period = k + 1) (hD : span χ.D = 2) (hC : span θ.D = 2)
    {P Q : Profile (r + 1)} (hP : cellProfile B = ⟨r + 1, P⟩) (hQ : cellProfile H = ⟨r + 1, Q⟩)
    (S S' T T' : AnyStrip LambdaField (k + 1) jtSeries)
    (hcanonical : CanonicalStrips B H P Q S S' T T') {D : ℤ}
    (hfit : D + (k + 1 : ℕ) - 1 ≤ twoCopySpan (k + 1) χ.ω.width) :
    let A := actualCyclicComparison S S' T T'
    SameThrough (k + 1) D
      (A.compensated.sourcePlus + A.compensated.sourceTurn)
      (A.compensated.matePlus + A.compensated.mateTurn) := by
  obtain ⟨hS, hS', hT, hT', _, hfinite⟩ :=
    canonical_paired_readouts_of_chart_pair hB hH hEq hχ hθ hch hch' hp hp' hD hC hP hQ
      S S' T T' hcanonical
  have hmod : twoCopySpan (k + 1) χ.ω.width % (k + 1) = χ.ω.width := by
    have hw : χ.ω.width < k + 1 := (chart_numerics hp.symm hχ).2.2.2.1
    simp [twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt hw]
  exact actual_cyclic_pair_sameThrough (by unfold twoCopySpan; omega) hfit
    S S' T T' hS hS' hT hT' hmod hfinite

/-- The actual domino comparison needs only the signed leading, propagation, and rise data,
with the numerical fit of the measured depths. The paired identities follow from the canonical
continuation of the given Schur-equal charts. -/
theorem domino_comparison_of_signed_cyclic_data
    (produce : ∀ (χ θ : Chart) (k : ℕ), χ.IsProperLegal → θ.IsProperLegal →
      χ.period = k + 1 → θ.period = k + 1 → cellSchur χ.parent = cellSchur θ.parent →
      χ.D.card = 2 → ¬ SameInnerUpToTurn χ.ω.E θ.ω.E →
      ∀ (r : ℕ) (P Q : Profile (r + 1)),
        cellProfile χ.parent = ⟨r + 1, P⟩ → cellProfile θ.parent = ⟨r + 1, Q⟩ →
        ∀ S S' T T' : AnyStrip LambdaField (k + 1) jtSeries,
          CanonicalStrips χ.parent θ.parent P Q S S' T T' →
          ∃ q d h L, CyclicSignedData (actualCyclicComparison S S' T T') (k + 1)
            χ.ω.width q d h L ∧
            max ((d : ℤ) - 1) ((L : ℤ) - h) + (k + 1 : ℕ) - 1 ≤
              twoCopySpan (k + 1) χ.ω.width) :
    DominoComparisonStep := by
  apply domino_comparison_of_cyclic_data
  intro χ θ k hχ hθ hp hp' hEq ha hne r P Q hP hQ S S' T T' hcanonical
  obtain ⟨q, d, h, L, signed, fit⟩ :=
    produce χ θ k hχ hθ hp hp' hEq ha hne r P Q hP hQ S S' T T' hcanonical
  have hB := hχ.2.2.2.isConnectedSkew_compose hχ.1
  have hH := hθ.2.2.2.isConnectedSkew_compose hθ.1
  have hch : χ.IsChartOf χ.parent := ⟨0, translate_zero.symm⟩
  have hch' : θ.IsChartOf θ.parent := ⟨0, translate_zero.symm⟩
  have hD : span χ.D = 2 := by
    have h₁ := SkewGluing.two_le_span_of_two_le_card hχ.1 hχ.2.1
    have h₂ : span χ.D ≤ χ.D.card := Finset.card_image_le
    omega
  have hsp := span_eq_of_cellSchur_eq hB hH hEq
  have hC : span θ.D = 2 :=
    (chart_numerics hp'.symm hθ).2.2.2.2.2.1.trans
      ((congrArg (· / (k + 1)) hsp.symm).trans
        ((chart_numerics hp.symm hχ).2.2.2.2.2.1.symm.trans hD))
  have weights := canonical_weights_eq_of_chart_pair hB hH hEq hχ hθ hch hch' hp hp' hD hC
    hP hQ S S' T T' hcanonical
  have paired := canonical_bilateral_pair_sameThrough hB hH hEq hχ hθ hch hch' hp hp' hD hC
    hP hQ S S' T T' hcanonical fit
  exact ⟨q, d, h, L, ⟨signed, weights, paired⟩⟩

end SkewRestorationTensor
