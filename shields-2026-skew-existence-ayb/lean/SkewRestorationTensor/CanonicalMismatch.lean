/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CanonicalMismatch.lean (cited tensor)
import SkewRestorationTensor.CyclicHorizon
import SkewRestorationTensor.DegenerateEndWindows

/-!
# Nonzero upper lists of a domino comparison

An empty upper comparison already identifies the two literal inners. Right convolution uses only
measured upper entries, and the positive initial rows in each actual canonical reading are the
proper ones. Thus the leading searches in `sec:leading` start with two nonempty lists whenever the
inners differ up to turn.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Domino SkewRestorationClock.Operators
  SkewRestorationClock.Words PowerSeries PeriodPromotion NeutralContinuation

/-- Agreement of both strips and both multipliers through the required degrees gives agreement
of the uncompensated strips through the same signed depth. -/
theorem SameThrough.rightMul_both {K : Type*} [Field K] {p N : ℕ} {D : ℤ}
    {A B : Strip K} {U V : K⟦X⟧} (hAB : SameThrough p D A B)
    (hUV : Through N U V) (fit : D - (1 - (p : ℤ)) ≤ N) :
    SameThrough p D (rightMul A U) (rightMul B V) := by
  intro v hv y
  have he : depthEntry p (rightMul A U) v y = depthEntry p (rightMul B U) v y := by
    by_cases h : (1 : ℤ) - p ≤ v
    · simp only [depthEntry, ite_eq_left h, rightMul, coeff_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      have hij' : ij.1 + ij.2 = (v - (1 - (p : ℤ))).toNat := by simpa using hij
      have ht : (1 : ℤ) - p + (ij.1 : ℤ) ≤ D := by omega
      have hh := hAB _ ht y
      have hindex : ((1 : ℤ) - p + (ij.1 : ℤ) - (1 - (p : ℤ))).toNat = ij.1 := by omega
      have hband : (1 : ℤ) - p ≤ (1 : ℤ) - p + (ij.1 : ℤ) := by omega
      simp only [depthEntry, ite_eq_left hband, hindex] at hh
      rw [hh]
    · simp only [depthEntry, ite_eq_right h]
  exact he.trans (sameThrough_rightMul hUV fit v hv y)

private theorem positive_window_eq_of_neutral_upper {B H : Diagram} {χ θ : Chart} {k : ℕ}
    (hB : IsConnectedSkew B) (hH : IsConnectedSkew H)
    (hχ : χ.IsProperLegal) (hθ : θ.IsProperLegal) (hch : χ.IsChartOf B) (hch' : θ.IsChartOf H)
    (hp : χ.period = k + 1) (hp' : θ.period = k + 1)
    {NF NG N : ℕ} (hNF : 2 * (k + 1) ≤ NF + 1) (hNG : 2 * (k + 1) ≤ NG + 1)
    (hN : k ≤ N)
    (F F' : Reading NF jtSeries) (G G' : Reading NG jtSeries) (C T : Strip LambdaField)
    (hF : UpperCompensatedReadout (p := k + 1) F F' C)
    (hG : UpperCompensatedReadout (p := k + 1) G G' T)
    (heF : ∀ i j : Fin (k + 1), 0 < i.val →
      (1 - chartRankMatrix hB hχ hch hp) i j =
        F.projection ⟨i.val, by have := i.isLt; omega⟩ ⟨j.val, by have := j.isLt; omega⟩)
    (heG : ∀ i j : Fin (k + 1), 0 < i.val →
      (1 - chartRankMatrix hH hθ hch' hp') i j =
        G.projection ⟨i.val, by have := i.isLt; omega⟩ ⟨j.val, by have := j.isLt; omega⟩)
    (hwgt : Through N (F.weight F') (G.weight G')) (same : SameThrough (k + 1) 0 C T) :
    ∀ i j : Fin (k + 1), 0 < i.val → i ≤ j →
      (1 - chartRankMatrix hB hχ hch hp) i j = (1 - chartRankMatrix hH hθ hch' hp') i j := by
  have hs := SameThrough.rightMul_both same hwgt (by omega)
  intro i j hi hij
  rw [heF i j hi, heG i j hi]
  have hir := i.isLt
  have hjr := j.isLt
  have hunit : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have eF := upper_uncompensate_of_readout hunit hNF hF i.val j.val hir hij (by omega)
  have eG := upper_uncompensate_of_readout hunit hNG hG i.val j.val hir hij (by omega)
  exact eF.symm.trans ((hs ((i.val : ℤ) - j.val) (by omega) i.val).trans eG)

private theorem window_at_eq_diagram {B : Diagram} {χ : Chart} {k : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B) (hp : χ.period = k + 1) :
    1 - chartRankMatrix hB hχ hch hp = diagramProjectionPrefix B k
      (profile_chart_cut hB hχ hch hp).1 := by
  rw [chartRankMatrix_eq_actual_prefix, sub_sub_cancel]
  rfl

/-- If one actual upper comparison is empty, the corresponding inner agrees up to translation.
This applies to either directed reading without assumptions about its leading shift. -/
theorem inner_translate_of_canonical_upper_agreement
    {B H : Diagram} {χ θ : Chart} {k N : ℕ}
    (hB : IsConnectedSkew B) (hH : IsConnectedSkew H) (hS : cellSchur B = cellSchur H)
    (hχ : χ.IsProperLegal) (hθ : θ.IsProperLegal) (hch : χ.IsChartOf B) (hch' : θ.IsChartOf H)
    (hp : χ.period = k + 1) (hp' : θ.period = k + 1)
    (hD : span χ.D = 2) (hC : span θ.D = 2)
    (hNF : Prof.span (cellProfile B).2 = N) (hNG : Prof.span (cellProfile H).2 = N)
    (S S' T T' : AnyStrip LambdaField (k + 1) jtSeries)
    (hF : HeadData χ.ω.width S) (hF' : HeadData χ.ω.width S')
    (hG : HeadData θ.ω.width T) (hG' : HeadData θ.ω.width T')
    (LS : IsPaddedInverse (phaseMat (k + 1) jtSeries) S.L
      (neutralC (cellProfile B).2 (k + 1)) (neutralI (cellProfile B).2 (k + 1)))
    (LT : IsPaddedInverse (phaseMat (k + 1) jtSeries) T.L
      (neutralC (cellProfile H).2 (k + 1)) (neutralI (cellProfile H).2 (k + 1)))
    (uS : S.U = (properReading (cellProfile B).2).signal)
    (uT : T.U = (properReading (cellProfile H).2).signal)
    (weights : Through N (cyclicReadingWeight S S') (cyclicReadingWeight T T'))
    (same : SameThrough (k + 1) 0
      (cyclicMatrixStrip (k + 1) (by omega) (cyclicCompensatedMatrix S S'))
      (cyclicMatrixStrip (k + 1) (by omega) (cyclicCompensatedMatrix T T'))) :
    ∃ t, θ.ω.E = translate t χ.ω.E := by
  have hNF' := (domino_chart_profile_span hB hχ hch hp hD).symm.trans hNF
  have hNG' := (domino_chart_profile_span hH hθ hch' hp' hC).symm.trans hNG
  have hmodF : N % (k + 1) = χ.ω.width := by
    rw [← hNF']
    simp [twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt (chart_numerics hp.symm hχ).2.2.2.1]
  have hmodG : N % (k + 1) = θ.ω.width := by
    rw [← hNG']
    simp [twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt (chart_numerics hp'.symm hθ).2.2.2.1]
  have hN : 2 * (k + 1) ≤ N + 1 := by unfold twoCopySpan at hNF'; omega
  have hmodF' : Prof.span (cellProfile B).2 % (k + 1) = χ.ω.width := by rwa [hNF]
  have hmodG' : Prof.span (cellProfile H).2 % (k + 1) = θ.ω.width := by rwa [hNG]
  have hFF := canonicalFiniteReading_upperCompensatedReadout S S' hF hF' hmodF'
  have hGG := canonicalFiniteReading_upperCompensatedReadout T T' hG hG' hmodG'
  have eqF := chart_canonical_positive_head hB hχ hch hp hD S hF LS uS
  have eqG := chart_canonical_positive_head hH hθ hch' hp' hC T hG LT uT
  have hwindows := positive_window_eq_of_neutral_upper hB hH hχ hθ hch hch' hp hp'
    (by omega) (by omega) (by omega) _ _ _ _ _ _ hFF hGG eqF eqG weights same
  rw [window_at_eq_diagram, window_at_eq_diagram] at hwindows
  have hsize : k + 1 - 1 = k := Nat.add_sub_cancel _ _
  refine legal_chart_inner_translate_of_upper hB hH hχ.1 hχ.2.2.2 hθ.1 hθ.2.2.2 hch hch'
    hp hp' hS ?_
  intro i j hi hij
  let i' : Fin (k + 1) := ⟨i.val, by simpa only [hsize] using i.isLt⟩
  let j' : Fin (k + 1) := ⟨j.val, by simpa only [hsize] using j.isLt⟩
  have h := hwindows i' j' hi hij
  exact h

private theorem cyclicReadingWeight_comm {k : ℕ}
    (S T : AnyStrip LambdaField (k + 1) jtSeries) :
    cyclicReadingWeight S T = cyclicReadingWeight T S := by
  unfold cyclicReadingWeight wOf
  rw [mul_comm (PowerSeries.C S.a * S.û) (PowerSeries.C T.a * T.û)]

/-- A nonliteral pair of canonical readings has a nonempty upper comparison in both
orientations of the mate. -/
theorem canonical_mismatch_nonempty_upper {B H : Diagram} {χ θ : Chart} {k r : ℕ}
    (hB : IsConnectedSkew B) (hH : IsConnectedSkew H) (hEq : cellSchur B = cellSchur H)
    (hχ : χ.IsProperLegal) (hθ : θ.IsProperLegal) (hch : χ.IsChartOf B) (hch' : θ.IsChartOf H)
    (hp : χ.period = k + 1) (hp' : θ.period = k + 1) (hD : span χ.D = 2) (hC : span θ.D = 2)
    {P Q : Profile (r + 1)} (hP : cellProfile B = ⟨r + 1, P⟩) (hQ : cellProfile H = ⟨r + 1, Q⟩)
    (S S' T T' : AnyStrip LambdaField (k + 1) jtSeries)
    (hcanonical : CanonicalStrips B H P Q S S' T T')
    (hne : ¬ SameInnerUpToTurn χ.ω.E θ.ω.E) :
    let A := actualCyclicComparison S S' T T'
    (¬ SameThrough (k + 1) 0 A.compensated.sourcePlus A.compensated.matePlus) ∧
      (¬ SameThrough (k + 1) 0 A.compensated.sourcePlus A.compensated.mateTurn) := by
  let N := twoCopySpan (k + 1) χ.ω.width
  have hNF : Prof.span (cellProfile B).2 = N := domino_chart_profile_span hB hχ hch hp hD
  have hNG : Prof.span (cellProfile H).2 = N := by
    rw [diagram_profile_operator_span H hH, ← span_eq_of_cellSchur_eq hB hH hEq,
      ← diagram_profile_operator_span B hB]
    exact hNF
  have hg : Prof.span (cellProfile H).2 = twoCopySpan (k + 1) θ.ω.width :=
    domino_chart_profile_span hH hθ hch' hp' hC
  have hwF : Prof.span P - 2 * (k + 1) = χ.ω.width := by
    rw [hP] at hNF
    change Prof.span P = 2 * (k + 1) + χ.ω.width at hNF
    omega
  have hwG : Prof.span Q - 2 * (k + 1) = θ.ω.width := by
    rw [hQ] at hg
    change Prof.span Q = 2 * (k + 1) + θ.ω.width at hg
    omega
  have hW := canonical_weights_eq_of_chart_pair hB hH hEq hχ hθ hch hch' hp hp' hD hC
    hP hQ S S' T T' hcanonical
  obtain ⟨⟨⟨uS, _, uT, uT'⟩, L, _, R, R'⟩, _, _, _, _, hF, hF', hG, hG'⟩ := hcanonical
  rw [hwF] at hF hF'
  rw [hwG] at hG hG'
  have hUS : S.U = (properReading (cellProfile B).2).signal := by rwa [hP]
  have hUT : T.U = (properReading (cellProfile H).2).signal := by rwa [hQ]
  constructor
  · intro same
    obtain ⟨t, ht⟩ := inner_translate_of_canonical_upper_agreement hB hH hEq hχ hθ hch hch'
      hp hp' hD hC hNF hNG S S' T T' hF hF' hG hG' L R hUS hUT hW same
    exact hne ⟨t, Or.inl ht⟩
  · intro same
    have hHrot := isConnectedSkew_rotate hH
    have hEqR : cellSchur B = cellSchur (rotate H) := by rwa [cellSchur_rotate]
    have hpR : θ.rotate.period = k + 1 := chart_turn_period hp'
    have hCR : span θ.rotate.D = 2 := by change span (rotate θ.D) = 2; rwa [span_rotate]
    have hNR : Prof.span (cellProfile (rotate H)).2 = N := by
      rw [diagram_profile_operator_span _ hHrot, span_rotate,
        ← diagram_profile_operator_span H hH]
      exact hNG
    have hW' : Through N (cyclicReadingWeight S S') (cyclicReadingWeight T' T) := by
      rwa [cyclicReadingWeight_comm T' T]
    have hUT' : T'.U = (properReading (cellProfile (rotate H)).2).signal := by
      rw [cellProfile_rotate hH, hQ]
      change T'.U = unitU (Prof.span Q.rotate) (Prof.properPaddedInverse Q.rotate) jtSeries
      rwa [unitU_rotate]
    have hG₁ : HeadData θ.rotate.ω.width T' := by rwa [show θ.rotate.ω.width = θ.ω.width from
      MarkedInner.width_rotate θ.ω]
    have hG₂ : HeadData θ.rotate.ω.width T := by rwa [show θ.rotate.ω.width = θ.ω.width from
      MarkedInner.width_rotate θ.ω]
    obtain ⟨t, ht⟩ := inner_translate_of_canonical_upper_agreement hB hHrot hEqR hχ hθ.rotate hch
      (legal_chart_rotate hθ.1 hch') hp hpR hD hCR hNF hNR S S' T' T hF hF' hG₁ hG₂
      L R' hUS hUT' hW' same
    change rotate θ.ω.E = translate t χ.ω.E at ht
    have he := congrArg rotate ht
    rw [rotate_rotate, rotate_translate_eq] at he
    exact hne ⟨-t, Or.inr he⟩

end SkewRestorationTensor
