/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CanonicalContinuation.lean (cited tensor)
import SkewRestorationTensor.ActualContinuationMasks
import SkewRestorationTensor.DominoPeriodCriterion

/-!
# Continuation of the two actual canonical readings

Both local terminal readouts are transported to the same physical board. The terminal coefficient
agrees under antitranspose, so the continuation identity uses the actual common terminal monic
and the common Hall direction (`eq:continuation`).
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Domino SkewRestorationClock.Operators
  SkewRestorationClock.Words SkewRestorationClock.Ribbon PowerSeries NeutralContinuation

private def readingAt {m N : ℕ} (h : m = N) (F : Reading m jtSeries) : Reading N jtSeries :=
  h ▸ F

private def boardAt {m N : ℕ} (h : m = N)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) LambdaField :=
  h ▸ A

private theorem mask_cast {m N : ℕ} (h : m = N)
    (F : Reading m jtSeries) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (he : LastMaskExtension F.cols F.rows jtSeries (unitU m L jtSeries) F.signal
      (coeff m (valueV m L jtSeries))) :
    let G := readingAt h F
    let M := boardAt h L
    LastMaskExtension G.cols G.rows jtSeries (unitU N M jtSeries) G.signal
      (coeff N (valueV N M jtSeries)) := by
  cases h
  exact he

private theorem projection_cast {m N : ℕ} (h : m = N)
    (F : Reading m jtSeries) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    (boardAt h (projOpOf F.inverse jtSeries F.signal) =
      projOpOf (readingAt h F).inverse jtSeries (readingAt h F).signal) ∧
    (boardAt h (projOpOf L jtSeries (unitU m L jtSeries)) =
      projOpOf (boardAt h L) jtSeries (unitU N (boardAt h L) jtSeries)) := by
  cases h
  exact ⟨rfl, rfl⟩

private theorem proper_cast_data {n N : ℕ} (P : Profile n) (h : Prof.span P = N) :
    ∃ C I, IsPaddedInverse (mulMat N jtSeries) (h ▸ Prof.properPaddedInverse P) C I ∧
      0 ∉ C ∧ Fin.last N ∉ I := by
  subst N
  exact ⟨_, _, Prof.isPaddedInverse_properPaddedInverse P, Prof.properPadded_zero_notMem P,
    Prof.properPadded_last_notMem P⟩

private noncomputable def inverseAt {n N : ℕ} (P : Profile n) (h : Prof.span P = N) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) LambdaField :=
  boardAt h (Prof.properPaddedInverse P)

private theorem inverseAt_cellProfile_rotate {B : Diagram} (hB : IsConnectedSkew B) {N : ℕ}
    (hm : Prof.span (cellProfile B).2 = N) (hmR : Prof.span (cellProfile (rotate B)).2 = N) :
    inverseAt (cellProfile (rotate B)).2 hmR = antiT (inverseAt (cellProfile B).2 hm) := by
  let P := (cellProfile B).2
  have go (Q : Sigma Profile) (he : Q = ⟨(cellProfile B).1, P.rotate⟩)
      (h : Prof.span Q.2 = N) : inverseAt Q.2 h = antiT (inverseAt P hm) := by
    subst Q
    change inverseAt P.rotate h = antiT (inverseAt P hm)
    have ht : h = (operator_span_rotate P).trans hm := Subsingleton.elim _ _
    rw [ht]
    unfold inverseAt
    cases hm
    exact proper_padded_inverse_rotate P
  exact go _ (cellProfile_rotate hB) hmR

private theorem lastDataAt {B : Diagram} {χ : Chart} {k w : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hp : χ.period = k + 1) (houter : span χ.D = 2) (hw : χ.ω.width = w)
    (S : AnyStrip LambdaField (k + 1) jtSeries) (hS : HeadData w S)
    (hL : IsPaddedInverse (phaseMat (k + 1) jtSeries) S.L
      (neutralC (cellProfile B).2 (k + 1)) (neutralI (cellProfile B).2 (k + 1)))
    (hproper : S.U = unitU (Prof.span (cellProfile B).2)
      (Prof.properPaddedInverse (cellProfile B).2) jtSeries)
    (hm : Prof.span (cellProfile B).2 = twoCopySpan (k + 1) w)
    (hmod : twoCopySpan (k + 1) w % (k + 1) = w) :
    let N := twoCopySpan (k + 1) w
    let L := inverseAt (cellProfile B).2 hm
    let F := canonicalFiniteReading S hS hmod
    constantCoeff F.signal = 1 ∧
      LastMaskExtension F.cols F.rows jtSeries (unitU N L jtSeries) F.signal
        (coeff N (valueV N L jtSeries)) ∧
      LastColumnReadout (k + 1) w F.projection (projOp N L jtSeries) := by
  subst w
  let P := (cellProfile B).2
  let m := Prof.span P
  let N := twoCopySpan (k + 1) χ.ω.width
  let L := Prof.properPaddedInverse P
  have hm' : m = N := hm
  have hm0 : m % (k + 1) = χ.ω.width := by rw [hm']; exact hmod
  let G : Reading m jtSeries := canonicalFiniteReading S hS hm0
  let F : Reading N jtSeries := canonicalFiniteReading S hS hmod
  have hG : readingAt hm' G = F :=
    canonicalFiniteReading_cast hm'.symm S hS hm0
  have hmask := chart_canonicalReading_lastMaskExtension hB hχ hch hp houter S hS hL hproper
  have hmask' := mask_cast hm' G L hmask
  dsimp only at hmask'
  rw [hG] at hmask'
  have hread := chart_canonical_lastColumnReadout hB hχ hch hp houter S hS hL hproper
  change LastColumnReadout (k + 1) χ.ω.width (boardAt hm' (projOpOf G.inverse jtSeries G.signal))
    (boardAt hm' (projOpOf L jtSeries (unitU m L jtSeries))) at hread
  rw [(projection_cast hm' G L).1, (projection_cast hm' G L).2, hG] at hread
  have hunit : constantCoeff F.signal = 1 := by
    change constantCoeff (PowerSeries.C S.a * S.û) = 1
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_C_mul, ← S.U_eq (by omega) 0 (by omega),
      hproper, coeff_zero_eq_constantCoeff_apply, Prof.unitU_zero]
  exact ⟨hunit, hmask', hread⟩

/-- The true paired canonical weight has the continuation expansion through the physical
horizon. Both masks, both terminal readouts, and the equality of terminal monics are proved. -/
theorem chart_canonical_continuation {B : Diagram} {χ : Chart} {k : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hp : χ.period = k + 1) (houter : span χ.D = 2)
    (S T : AnyStrip LambdaField (k + 1) jtSeries)
    (hS : HeadData χ.ω.width S) (hT : HeadData χ.ω.width T)
    (hL : IsPaddedInverse (phaseMat (k + 1) jtSeries) S.L
      (neutralC (cellProfile B).2 (k + 1)) (neutralI (cellProfile B).2 (k + 1)))
    (hR : IsPaddedInverse (phaseMat (k + 1) jtSeries) T.L
      (neutralC (cellProfile (rotate B)).2 (k + 1))
      (neutralI (cellProfile (rotate B)).2 (k + 1)))
    (hproper : S.U = unitU (Prof.span (cellProfile B).2)
      (Prof.properPaddedInverse (cellProfile B).2) jtSeries)
    (hproperT : T.U = unitU (Prof.span (cellProfile (rotate B)).2)
      (Prof.properPaddedInverse (cellProfile (rotate B)).2) jtSeries) :
    let w := χ.ω.width
    let N := twoCopySpan (k + 1) w
    let L := inverseAt (cellProfile B).2 (domino_chart_profile_span hB hχ hch hp houter)
    let D := continuationHallDer (k + 1) w
    let W := properWeight L jtSeries
    let a := coeff N (valueV N L jtSeries)
    Through N (cyclicReadingWeight S T)
      (W - PowerSeries.C a * X ^ N + PowerSeries.C a * X ^ (k + 1) * serD D W) := by
  let P := (cellProfile B).2
  let w := χ.ω.width
  let N := twoCopySpan (k + 1) w
  let hm : Prof.span P = N := domino_chart_profile_span hB hχ hch hp houter
  let L := inverseAt P hm
  have hw : w < k + 1 := (chart_numerics hp.symm hχ).2.2.2.1
  have hmod : N % (k + 1) = w := by simp [N, twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt hw]
  let F := canonicalFiniteReading S hS hmod
  let F' := canonicalFiniteReading T hT hmod
  obtain ⟨hunit, hmask, hread⟩ :=
    lastDataAt hB hχ hch hp houter rfl S hS hL hproper hm hmod
  have hpR : χ.rotate.period = k + 1 := by
    change χ.ω.rotate.period = k + 1
    rw [MarkedInner.period_rotate]
    exact hp
  have hdR : span χ.rotate.D = 2 := by change span (rotate χ.D) = 2; rwa [span_rotate]
  have hwR : χ.rotate.ω.width = w := MarkedInner.width_rotate χ.ω
  have hmR : Prof.span (cellProfile (rotate B)).2 = N := by
    rw [cellProfile_rotate hB]
    exact (operator_span_rotate P).trans hm
  obtain ⟨hunitR, hmaskR, hreadR⟩ := lastDataAt (isConnectedSkew_rotate hB) hχ.rotate
    (TwoRoots.chart_rotate hχ hch) hpR hdR hwR T hT hR hproperT hmR hmod
  have hanti : inverseAt (cellProfile (rotate B)).2 hmR = antiT L :=
    inverseAt_cellProfile_rotate hB hm hmR
  change LastMaskExtension F'.cols F'.rows jtSeries
    (unitU N (inverseAt (cellProfile (rotate B)).2 hmR) jtSeries) F'.signal _ at hmaskR
  rw [hanti] at hmaskR hreadR
  obtain ⟨C, I, hpad, h0, hlast⟩ := proper_cast_data P hm
  change IsPaddedInverse (mulMat N jtSeries) L C I at hpad
  rw [← proper_terminal_eq_turned hpad h0 hlast] at hmaskR
  change Through N (wOf jtSeries F.signal F'.signal) _
  exact continuation (continuationHallDer (k + 1) w) hw constantCoeff_jtSeries hunit hunitR
    hpad h0 hlast F.padded F'.padded hmask hmaskR hread hreadR (continuationHallDer_heat hw)

private theorem proper_terminal_at {n N : ℕ} (P : Profile n) (hm : Prof.span P = N)
    (j : ℕ+) (hj : j.val = N) :
    coeff N (valueV N (inverseAt P hm) jtSeries) =
      algebraMap Lambda LambdaField P.schur /
        algebraMap Lambda LambdaField (MvPolynomial.pderiv j P.schur) := by
  subst N
  exact proper_terminal_eq_top_normalization P hj

private theorem properWeight_eq_heat_mul (N : ℕ) (L : Matrix (Fin (N + 1))
    (Fin (N + 1)) LambdaField) :
    properWeight L jtSeries = jtSeries * gOf N jtSeries L := by
  change jtSeries * (unitU N L jtSeries * unitU N (antiT L) jtSeries) =
    jtSeries * (unitU N (antiT L) jtSeries * unitU N L jtSeries)
  rw [mul_comm (unitU N L jtSeries) (unitU N (antiT L) jtSeries)]

private theorem chart_canonical_continuation_at {B : Diagram} {χ : Chart} {k w : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hp : χ.period = k + 1) (houter : span χ.D = 2) (hw : χ.ω.width = w)
    (S T : AnyStrip LambdaField (k + 1) jtSeries)
    (hS : HeadData w S) (hT : HeadData w T)
    (hL : IsPaddedInverse (phaseMat (k + 1) jtSeries) S.L
      (neutralC (cellProfile B).2 (k + 1)) (neutralI (cellProfile B).2 (k + 1)))
    (hR : IsPaddedInverse (phaseMat (k + 1) jtSeries) T.L
      (neutralC (cellProfile (rotate B)).2 (k + 1))
      (neutralI (cellProfile (rotate B)).2 (k + 1)))
    (hproper : S.U = unitU (Prof.span (cellProfile B).2)
      (Prof.properPaddedInverse (cellProfile B).2) jtSeries)
    (hproperT : T.U = unitU (Prof.span (cellProfile (rotate B)).2)
      (Prof.properPaddedInverse (cellProfile (rotate B)).2) jtSeries)
    (hm : Prof.span (cellProfile B).2 = twoCopySpan (k + 1) w) :
    let N := twoCopySpan (k + 1) w
    let L := inverseAt (cellProfile B).2 hm
    let W := properWeight L jtSeries
    let a := coeff N (valueV N L jtSeries)
    Through N (cyclicReadingWeight S T)
      (W - PowerSeries.C a * X ^ N +
        PowerSeries.C a * X ^ (k + 1) * serD (continuationHallDer (k + 1) w) W) := by
  subst w
  exact chart_canonical_continuation hB hχ hch hp houter S T hS hT hL hR hproper hproperT

/-- Schur-equal actual two-copy charts have the same canonical neutral weight through the full
physical horizon, including the final partial head. -/
theorem canonical_weights_eq_of_chart_pair {B H : Diagram} {χ θ : Chart} {k r : ℕ}
    (hB : IsConnectedSkew B) (hH : IsConnectedSkew H) (hEq : cellSchur B = cellSchur H)
    (hχ : χ.IsProperLegal) (hθ : θ.IsProperLegal) (hch : χ.IsChartOf B) (hch' : θ.IsChartOf H)
    (hp : χ.period = k + 1) (hp' : θ.period = k + 1) (hD : span χ.D = 2) (hC : span θ.D = 2)
    {P Q : Profile (r + 1)} (hP : cellProfile B = ⟨r + 1, P⟩) (hQ : cellProfile H = ⟨r + 1, Q⟩)
    (S S' T T' : AnyStrip LambdaField (k + 1) jtSeries)
    (hcanonical : CanonicalStrips B H P Q S S' T T') :
    Through (twoCopySpan (k + 1) χ.ω.width)
      (cyclicReadingWeight S S') (cyclicReadingWeight T T') := by
  let N := twoCopySpan (k + 1) χ.ω.width
  let PF := (cellProfile B).2
  let PH := (cellProfile H).2
  have hs : PF.schur = PH.schur := by
    rw [← cellSchur_of_isConnectedSkew hB, ← cellSchur_of_isConnectedSkew hH]
    exact hEq
  have hmF : Prof.span PF = N := domino_chart_profile_span hB hχ hch hp hD
  have hmH : Prof.span PH = N := (operator_span_eq_of_schur_eq PF PH hs).symm.trans hmF
  have hwidth : θ.ω.width = χ.ω.width := by
    have h := (chart_numerics_of_isChartOf hp.symm hχ hch).2.1
    have h' := (chart_numerics_of_isChartOf hp'.symm hθ hch').2.1
    rw [h', h, span_eq_of_cellSchur_eq hB hH hEq]
  have hwF : Prof.span P - 2 * (k + 1) = χ.ω.width := by
    have h := hmF
    change Prof.span (cellProfile B).2 = _ at h
    rw [hP] at h
    change Prof.span P = 2 * (k + 1) + χ.ω.width at h
    omega
  have hwH : Prof.span Q - 2 * (k + 1) = χ.ω.width := by
    have h := hmH
    change Prof.span (cellProfile H).2 = _ at h
    rw [hQ] at h
    change Prof.span Q = 2 * (k + 1) + χ.ω.width at h
    omega
  obtain ⟨⟨⟨hu, hu', hv, hv'⟩, hL, hL', hR, hR'⟩, _, _, _, _, hS, hS', hT, hT'⟩ := hcanonical
  rw [hwF] at hS hS'
  rw [hwH] at hT hT'
  have hUF : S.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries := by
    change S.U = unitU (Prof.span (cellProfile B).2) (Prof.properPaddedInverse (cellProfile B).2)
      jtSeries
    rwa [hP]
  have hUH : T.U = unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries := by
    change T.U = unitU (Prof.span (cellProfile H).2) (Prof.properPaddedInverse (cellProfile H).2)
      jtSeries
    rwa [hQ]
  have hUF' : S'.U = unitU (Prof.span (cellProfile (rotate B)).2)
      (Prof.properPaddedInverse (cellProfile (rotate B)).2) jtSeries := by
    rwa [cellProfile_rotate hB, hP, unitU_rotate]
  have hUH' : T'.U = unitU (Prof.span (cellProfile (rotate H)).2)
      (Prof.properPaddedInverse (cellProfile (rotate H)).2) jtSeries := by
    rwa [cellProfile_rotate hH, hQ, unitU_rotate]
  have hF := chart_canonical_continuation_at hB hχ hch hp hD rfl S S' hS hS' hL hL' hUF hUF' hmF
  have hH' := chart_canonical_continuation_at hH hθ hch' hp' hC hwidth T T' hT hT' hR hR' hUH hUH'
    hmH
  have hN : 0 < N := by dsimp [N, twoCopySpan]; omega
  let j : ℕ+ := ⟨N, hN⟩
  let LF := inverseAt PF hmF
  let LH := inverseAt PH hmH
  have he : coeff N (valueV N LF jtSeries) = coeff N (valueV N LH jtSeries) := by
    rw [proper_terminal_at PF hmF j rfl, proper_terminal_at PH hmH j rfl, hs]
  have hGH : Through N (gOf N jtSeries LF) (gOf N jtSeries LH) :=
    (schur_eq_paired_proper PF PH hmF hmH hs hN).1
  have hproperW : Through N (properWeight LF jtSeries) (properWeight LH jtSeries) := by
    rw [properWeight_eq_heat_mul, properWeight_eq_heat_mul]
    exact (Through.refl _).mul hGH
  change Through N (cyclicReadingWeight S S') (cyclicReadingWeight T T')
  exact common_weight_of_continuation (continuationHallDer (k + 1) χ.ω.width) hproperW hF
    (by rw [he]; exact hH')

/-- In either actual canonical strip the positive rows of the initial period are the proper
rows, before any period-promotion hypothesis is imposed. -/
theorem chart_canonical_positive_head {B : Diagram} {χ : Chart} {k : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hp : χ.period = k + 1) (hD : span χ.D = 2)
    (S : AnyStrip LambdaField (k + 1) jtSeries) (hS : HeadData χ.ω.width S)
    (hL : IsPaddedInverse (phaseMat (k + 1) jtSeries) S.L
      (neutralC (cellProfile B).2 (k + 1)) (neutralI (cellProfile B).2 (k + 1)))
    (hproper : S.U = unitU (Prof.span (cellProfile B).2)
      (Prof.properPaddedInverse (cellProfile B).2) jtSeries) :
    let N := Prof.span (cellProfile B).2
    let hmod : N % (k + 1) = χ.ω.width := by
      have hN := domino_chart_profile_span hB hχ hch hp hD
      have hw : χ.ω.width < k + 1 := (chart_numerics hp.symm hχ).2.2.2.1
      change Prof.span (cellProfile B).2 % (k + 1) = χ.ω.width
      rw [hN]
      simp [twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt hw]
    let F := canonicalFiniteReading S hS hmod
    ∀ i j : Fin (k + 1), 0 < i.val →
      (1 - chartRankMatrix hB hχ hch hp) i j =
        F.projection
          ⟨i.val, by have := (profile_chart_cut hB hχ hch hp).1; have := i.isLt; omega⟩
          ⟨j.val, by have := (profile_chart_cut hB hχ hch hp).1; have := j.isLt; omega⟩ := by
  let N := Prof.span (cellProfile B).2
  have hmod : N % (k + 1) = χ.ω.width := by
    have hN : N = twoCopySpan (k + 1) χ.ω.width := domino_chart_profile_span hB hχ hch hp hD
    have hw : χ.ω.width < k + 1 := (chart_numerics hp.symm hχ).2.2.2.1
    rw [hN]
    simp [twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt hw]
  let F := canonicalFiniteReading S hS hmod
  have hmatch : CanonicalPrefixMatch hB hχ hch hp F S :=
    canonicalFiniteReading_prefixMatch hB hχ hch hp hD S hS hL hproper
  dsimp only
  intro i j hi
  exact chart_neutral_positive_head_of_prefix hB hχ hch hp rfl F
    (canonicalPrefixScalarGeometry hB hχ hch hp F S hmatch) i j hi

end SkewRestorationTensor
