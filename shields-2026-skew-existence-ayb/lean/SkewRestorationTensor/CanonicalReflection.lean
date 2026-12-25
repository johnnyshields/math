/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CanonicalReflection.lean (cited tensor)
import SkewRestorationClock.Domino.TurnRelation
import SkewRestorationTensor.PropagationJoin

/-!
# Reflection at the physical horizon

Reflection takes the repeated neutral input mask to the opposite test-row mask, including the
partial final head. Uniqueness then gives antidiagonal transpose of the compensated finite
matrices. The bilateral reflection inherits this equality at all fitting signed depths.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Domino SkewRestorationClock.Operators
  SkewRestorationClock.Words PowerSeries PeriodPromotion NeutralContinuation

private theorem phase_rev {N p w : ℕ} (hp : 0 < p) (hw : w < p) (hN : N % p = w)
    (i : Fin (N + 1)) :
    (⟨i.rev.val % p, Nat.mod_lt _ hp⟩ : Fin p) =
      reflect p w hw ⟨i.val % p, Nat.mod_lt _ hp⟩ := by
  apply Fin.ext
  simp only [reflect_apply, Fin.val_rev, Nat.succ_sub_succ_eq_sub]
  have hval : i.val ≤ N := by have := i.isLt; omega
  let x := i.val % p
  let y := (N - i.val) % p
  have hx : x < p := Nat.mod_lt _ hp
  have hy : y < p := Nat.mod_lt _ hp
  have he : (y + x) % p = w := by
    dsimp [x, y]
    rw [← Nat.add_mod, Nat.sub_add_cancel hval, hN]
  have hlt : y + x < 2 * p := by omega
  unfold reflectFun
  change y = if x ≤ w then w - x else w + p - x
  by_cases hab : y + x < p
  · rw [Nat.mod_eq_of_lt hab] at he
    rw [ite_eq_left (by omega)]
    omega
  · have he' : y + x = y + x - p + p := by omega
    rw [he', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at he
    rw [ite_eq_right (by omega)]
    omega

private theorem repeatedPhaseSeats_reflect {N p w : ℕ} (hp : 0 < p) (hw : w < p)
    (hN : N % p = w) (C : Finset (Fin p)) :
    repeatedPhaseSeats N hp (C.map (reflect p w hw).toEmbedding) =
      (repeatedPhaseSeats N hp C).map Fin.revPerm.toEmbedding := by
  ext i
  have hrev : Fin.revPerm.symm i = i.rev := rfl
  have hphase : (reflect p w hw).symm ⟨i.val % p, Nat.mod_lt _ hp⟩ =
      (⟨i.rev.val % p, Nat.mod_lt _ hp⟩ : Fin p) := (phase_rev hp hw hN i).symm
  simp only [repeatedPhaseSeats, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_map_equiv, hrev, hphase]

/-- The compensated reading of the turned chart is the antidiagonal transpose of its mate
reading on any finite horizon with the correct partial head. -/
theorem canonical_finite_compensated_turn {B : Diagram} {χ : Chart} {k N : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hp : χ.period = k + 1) (hD : span χ.D = 2)
    (S T : AnyStrip LambdaField (k + 1) jtSeries)
    (hS : HeadData χ.ω.width S) (hT : HeadData χ.ω.width T)
    (L : IsPaddedInverse (phaseMat (k + 1) jtSeries) S.L
      (neutralC (cellProfile B).2 (k + 1)) (neutralI (cellProfile B).2 (k + 1)))
    (R : IsPaddedInverse (phaseMat (k + 1) jtSeries) T.L
      (neutralC (cellProfile (rotate B)).2 (k + 1))
      (neutralI (cellProfile (rotate B)).2 (k + 1)))
    (hmod : N % (k + 1) = χ.ω.width) :
    let F := canonicalFiniteReading S hS hmod
    let G := canonicalFiniteReading T hT hmod
    antiT (F.compensated G) = G.compensated F := by
  let p := k + 1
  let w := χ.ω.width
  have hp2 : 2 ≤ p := (chart_numerics hp.symm hχ).2.1
  have hw : w < p := (chart_numerics hp.symm hχ).2.2.2.1
  have hspan : span B = 2 * p + w := by
    have h := (chart_numerics_of_isChartOf hp.symm hχ hch).1
    rwa [hD] at h
  have hV := chart_at_most_two_slots hB hχ hch hp
  have hle := varies_le hB hp2 hw hspan hV
  obtain ⟨hSC, hSI⟩ := stripPhase_eq_neutral (cellProfile B).2 S L
  obtain ⟨hTC, hTI⟩ := stripPhase_eq_neutral (cellProfile (rotate B)).2 T R
  have hC : repeatedPhaseSeats N (by omega : 0 < p) (stripPhaseCols T) =
      (repeatedPhaseSeats N (by omega : 0 < p) (stripPhaseRows S)).map
        Fin.revPerm.toEmbedding := by
    rw [hTC, hSI, neutralC_rotate hB hp2 hw hspan hle, repeatedPhaseSeats_reflect _ hw hmod]
  have hI : repeatedPhaseSeats N (by omega : 0 < p) (stripPhaseRows T) =
      (repeatedPhaseSeats N (by omega : 0 < p) (stripPhaseCols S)).map
        Fin.revPerm.toEmbedding := by
    rw [hTI, hSC, neutralI_rotate hB hp2 hw hspan hle, repeatedPhaseSeats_reflect _ hw hmod]
  have hFL := (canonicalFinitePadded S hS hmod).antiT
  rw [antiT_mulMat, ← hC, ← hI] at hFL
  have hanti := hFL.unique (canonicalFinitePadded T hT hmod)
  let F := canonicalFiniteReading S hS hmod
  let G := canonicalFiniteReading T hT hmod
  change antiT (mulMat N F.signal⁻¹ * unrollPhaseMatrix N (by omega) S.L * mulMat N G.signal⁻¹) =
    mulMat N G.signal⁻¹ * unrollPhaseMatrix N (by omega) T.L * mulMat N F.signal⁻¹
  rw [antiT_mul, antiT_mul, antiT_mulMat, antiT_mulMat, hanti, Matrix.mul_assoc]

/-- A compensated antidiagonal transpose identity on the actual board transfers to the
bilateral entries through every signed depth that fits with a full period. -/
theorem bilateral_turn_of_finite {K : Type*} [Field K] {N p : ℕ} (hp : 0 < p)
    (hspan : 2 * p ≤ N + 1) {D : ℤ} (hfit : D + (p : ℤ) - 1 ≤ N)
    (A B : Matrix (Fin p) (Fin p) K⟦X⟧)
    (hturn : antiT (unrollPhaseMatrix N hp A) = unrollPhaseMatrix N hp B) :
    ∀ v ≤ D, ∀ y : ℤ,
      depthEntry p (cyclicMatrixStrip p hp B) v ((N : ℤ) + v - y) =
        depthEntry p (cyclicMatrixStrip p hp A) v y := by
  intro v hv y
  by_cases hband : 1 - (p : ℤ) ≤ v
  · let c := y - v
    let q := -(c / (p : ℤ))
    let j := c % (p : ℤ)
    let shift := if 0 ≤ j + v then q else q + 1
    let u := y + shift * p
    let z := c + shift * p
    have hj : 0 ≤ j := Int.emod_nonneg c (by omega)
    have hjp : j < p := Int.emod_lt_of_pos c (by omega)
    have hbase : c + q * p = j := by
      have he := Int.emod_add_mul_ediv c p
      dsimp only [q, j]
      linear_combination -he
    have hzu : u = z + v := by dsimp [u, z, c]; ring
    have bounds : 0 ≤ u ∧ u ≤ N ∧ 0 ≤ z ∧ z ≤ N := by
      by_cases h : 0 ≤ j + v
      · have hz : z = j := by simp only [z, shift, ite_eq_left h, hbase]
        omega
      · have hz : z = j + p := by
          dsimp only [z, shift]
          rw [ite_eq_right h, add_mul, ← add_assoc, hbase, one_mul]
        omega
    obtain ⟨hu, huN, hz, hzN⟩ := bounds
    let i : Fin (N + 1) := ⟨u.toNat, by omega⟩
    let j' : Fin (N + 1) := ⟨z.toNat, by omega⟩
    have hi : (i.val : ℤ) = u := Int.toNat_of_nonneg hu
    have hj' : (j'.val : ℤ) = z := Int.toNat_of_nonneg hz
    have hiv : (i.rev.val : ℤ) = (N : ℤ) - u := by
      rw [Fin.val_rev, Nat.succ_sub_succ_eq_sub, Int.natCast_sub (by omega : i.val ≤ N), hi]
    have hjv : (j'.rev.val : ℤ) = (N : ℤ) - z := by
      rw [Fin.val_rev, Nat.succ_sub_succ_eq_sub, Int.natCast_sub (by omega : j'.val ≤ N), hj']
    have he := congrArg (fun M : Matrix (Fin (N + 1)) (Fin (N + 1)) K => M j'.rev i.rev) hturn
    rw [antiT_apply, Fin.rev_rev, Fin.rev_rev, ← bilateralPhaseEntry_eq_unroll hp,
      ← bilateralPhaseEntry_eq_unroll hp, hi, hj', hiv, hjv] at he
    have hvA : depthEntry p (cyclicMatrixStrip p hp A) v y = bilateralPhaseEntry p hp A y c := by
      simpa only [matrixEntry, c, sub_sub_cancel] using cyclicMatrixStrip_entry p hp A y c
    have hvB : depthEntry p (cyclicMatrixStrip p hp B) v ((N : ℤ) + v - y) =
        bilateralPhaseEntry p hp B ((N : ℤ) - c) ((N : ℤ) - y) := by
      have h := cyclicMatrixStrip_entry p hp B ((N : ℤ) - c) ((N : ℤ) - y)
      rw [matrixEntry, show (N : ℤ) - c - ((N : ℤ) - y) = v by dsimp [c]; ring] at h
      rw [show (N : ℤ) + v - y = (N : ℤ) - c by dsimp [c]; ring]
      exact h
    rw [hvA, hvB, ← bilateralPhaseEntry_shift hp A y c shift,
      ← bilateralPhaseEntry_shift hp B ((N : ℤ) - c) ((N : ℤ) - y) (-shift)]
    have h₁ : (N : ℤ) - c + (-shift) * p = (N : ℤ) - z := by dsimp [z]; ring
    have h₂ : (N : ℤ) - y + (-shift) * p = (N : ℤ) - u := by dsimp [u]; ring
    rw [h₁, h₂]
    exact he.symm
  · simp only [depthEntry, ite_eq_right hband]

/-- The source and mate compensated lists have the negative reflection signs used in the
cyclic and ordered measurements. The midpoint has the positive sign without any comparison
hypothesis on the individual readings. -/
theorem canonical_comparison_signs {B H : Diagram} {χ θ : Chart} {k r : ℕ}
    (hB : IsConnectedSkew B) (hH : IsConnectedSkew H) (hEq : cellSchur B = cellSchur H)
    (hχ : χ.IsProperLegal) (hθ : θ.IsProperLegal) (hch : χ.IsChartOf B) (hch' : θ.IsChartOf H)
    (hp : χ.period = k + 1) (hp' : θ.period = k + 1) (hD : span χ.D = 2) (hC : span θ.D = 2)
    {P Q : Profile (r + 1)} (hP : cellProfile B = ⟨r + 1, P⟩) (hQ : cellProfile H = ⟨r + 1, Q⟩)
    (S S' T T' : AnyStrip LambdaField (k + 1) jtSeries)
    (hcanonical : CanonicalStrips B H P Q S S' T T') :
    let p := k + 1
    let w := χ.ω.width
    let N := twoCopySpan p w
    let A := actualCyclicComparison S S' T T'
    let C := A.compensated
    ∀ v ≤ (p : ℤ) + w + 1, ∀ y : ℤ,
      depthEntry p A.diff v ((N : ℤ) + v - y) = -depthEntry p A.diff v y ∧
      depthEntry p (C.sourcePlus - C.mateTurn) v ((N : ℤ) + v - y) =
        -depthEntry p (C.sourcePlus - C.mateTurn) v y ∧
      depthEntry p (C.sourcePlus + C.sourceTurn) v ((N : ℤ) + v - y) =
        depthEntry p (C.sourcePlus + C.sourceTurn) v y := by
  let p := k + 1
  let w := χ.ω.width
  let N := twoCopySpan p w
  have hp0 : 0 < p := by omega
  have hw : w < p := (chart_numerics hp.symm hχ).2.2.2.1
  have hspan := (span_eq_of_cellSchur_eq hB hH hEq)
  have hnF := (chart_numerics_of_isChartOf hp.symm hχ hch).1
  have hnG := (chart_numerics_of_isChartOf hp'.symm hθ hch').1
  rw [hD] at hnF
  rw [hC] at hnG
  have hwidth : θ.ω.width = w := by omega
  have hmod : N % p = w := by simp [N, twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt hw]
  have hmod' : N % p = θ.ω.width := by rwa [hwidth]
  obtain ⟨hS, hS', hT, hT', _, _⟩ :=
    canonical_paired_readouts_of_chart_pair hB hH hEq hχ hθ hch hch' hp hp' hD hC hP hQ
      S S' T T' hcanonical
  obtain ⟨_, LL, LR, RL, RR⟩ := hcanonical.1
  have hF := canonical_finite_compensated_turn hB hχ hch hp hD S S' hS hS' LL LR hmod
  have hT₀ : HeadData θ.ω.width T := hwidth.symm ▸ hT
  have hT₁ : HeadData θ.ω.width T' := hwidth.symm ▸ hT'
  have hG := canonical_finite_compensated_turn hH hθ hch' hp' hC T T' hT₀ hT₁ RL RR hmod'
  dsimp only at hF hG
  rw [canonicalFiniteReading_compensated_eq_unroll, canonicalFiniteReading_compensated_eq_unroll]
    at hF hG
  have hN' : 2 * p ≤ N + 1 := by dsimp [N, twoCopySpan]; omega
  have hfit : (p : ℤ) + w + 1 + p - 1 ≤ N := by dsimp [N, twoCopySpan]; omega
  have hf := bilateral_turn_of_finite hp0 hN' hfit _ _ hF
  have hg := bilateral_turn_of_finite hp0 hN' hfit _ _ hG
  have hpairs := canonical_bilateral_pair_sameThrough hB hH hEq hχ hθ hch hch' hp hp' hD hC
    hP hQ S S' T T' hcanonical hfit
  let C := (actualCyclicComparison S S' T T').compensated
  have subE (U V : Strip LambdaField) (v y : ℤ) :
      depthEntry p (U - V) v y = depthEntry p U v y - depthEntry p V v y := by
    by_cases h : 1 - (p : ℤ) ≤ v <;> simp [depthEntry, h]
  have addE (U V : Strip LambdaField) (v y : ℤ) :
      depthEntry p (U + V) v y = depthEntry p U v y + depthEntry p V v y := by
    by_cases h : 1 - (p : ℤ) ≤ v <;> simp [depthEntry, h]
  dsimp only
  intro v hv y
  let z := (N : ℤ) + v - y
  have hz : (N : ℤ) + v - z = y := by dsimp [z]; ring
  have e1 : depthEntry p C.sourceTurn v z = depthEntry p C.sourcePlus v y := hf v hv y
  have e2 : depthEntry p C.mateTurn v z = depthEntry p C.matePlus v y := hg v hv y
  have e3 : depthEntry p C.sourceTurn v ((N : ℤ) + v - z) = depthEntry p C.sourcePlus v z :=
    hf v hv z
  have e4 : depthEntry p C.mateTurn v ((N : ℤ) + v - z) = depthEntry p C.matePlus v z :=
    hg v hv z
  rw [hz] at e3 e4
  have hs : depthEntry p (C.sourcePlus + C.sourceTurn) v y =
      depthEntry p (C.matePlus + C.mateTurn) v y := hpairs v hv y
  rw [addE, addE] at hs
  change (depthEntry p (C.sourcePlus - C.matePlus) v z =
      -depthEntry p (C.sourcePlus - C.matePlus) v y) ∧
    (depthEntry p (C.sourcePlus - C.mateTurn) v z =
      -depthEntry p (C.sourcePlus - C.mateTurn) v y) ∧
    depthEntry p (C.sourcePlus + C.sourceTurn) v z =
      depthEntry p (C.sourcePlus + C.sourceTurn) v y
  simp only [subE, addE]
  exact ⟨by linear_combination hs - e3 + e4, by linear_combination hs - e3 - e2,
    by linear_combination e1 - e3⟩

/-- The signed-depth row lists of an actual cyclic strip repeat on every integer period. -/
theorem depthEntry_cyclic_shift {K : Type*} [Field K] {p : ℕ} (hp : 0 < p)
    (A : Matrix (Fin p) (Fin p) K⟦X⟧) (v y q : ℤ) :
    depthEntry p (cyclicMatrixStrip p hp A) v (y + q * p) =
      depthEntry p (cyclicMatrixStrip p hp A) v y := by
  have read (r : ℤ) :
      depthEntry p (cyclicMatrixStrip p hp A) v r = bilateralPhaseEntry p hp A r (r - v) := by
    simpa only [matrixEntry, sub_sub_cancel] using cyclicMatrixStrip_entry p hp A r (r - v)
  rw [read, read, show y + q * p - v = y - v + q * p by ring, bilateralPhaseEntry_shift]

/-- Antidiagonal reflection on the finite board gives exactly the signed reflection centered at
`w + a - h` on the cyclic lists; the discarded `2p` is a genuine period of each list. -/
theorem canonical_negativeReflection {B H : Diagram} {χ θ : Chart} {k r h L : ℕ}
    (hB : IsConnectedSkew B) (hH : IsConnectedSkew H) (hEq : cellSchur B = cellSchur H)
    (hχ : χ.IsProperLegal) (hθ : θ.IsProperLegal) (hch : χ.IsChartOf B) (hch' : θ.IsChartOf H)
    (hp : χ.period = k + 1) (hp' : θ.period = k + 1) (hD : span χ.D = 2) (hC : span θ.D = 2)
    {P Q : Profile (r + 1)} (hP : cellProfile B = ⟨r + 1, P⟩) (hQ : cellProfile H = ⟨r + 1, Q⟩)
    (S S' T T' : AnyStrip LambdaField (k + 1) jtSeries)
    (hcanonical : CanonicalStrips B H P Q S S' T T') (fit : (L : ℤ) - h ≤ k + 1 + χ.ω.width + 1) :
    NegativeReflection (k + 1) χ.ω.width h L (actualCyclicComparison S S' T T').diff := by
  let p := k + 1
  let w := χ.ω.width
  let A := (actualCyclicComparison S S' T T').diff
  have hsign := canonical_comparison_signs hB hH hEq hχ hθ hch hch' hp hp' hD hC hP hQ
    S S' T T' hcanonical
  have subE (U V : Strip LambdaField) (v y : ℤ) :
      depthEntry p (U - V) v y = depthEntry p U v y - depthEntry p V v y := by
    by_cases h : 1 - (p : ℤ) ≤ v <;> simp [depthEntry, h]
  have periodic (v y : ℤ) : depthEntry p A v (y + 2 * (p : ℤ)) = depthEntry p A v y := by
    change depthEntry p (cyclicMatrixStrip p (by omega) (cyclicCompensatedMatrix S S') -
      cyclicMatrixStrip p (by omega) (cyclicCompensatedMatrix T T')) v (y + 2 * (p : ℤ)) = _
    change _ = depthEntry p (cyclicMatrixStrip p (by omega) (cyclicCompensatedMatrix S S') -
      cyclicMatrixStrip p (by omega) (cyclicCompensatedMatrix T T')) v y
    rw [subE, subE, depthEntry_cyclic_shift, depthEntry_cyclic_shift]
  intro a ha y
  have e := (hsign ((a : ℤ) - h) (by omega) y).1
  change depthEntry p A ((a : ℤ) - h) ((twoCopySpan p w : ℕ) + ((a : ℤ) - h) - y) = _ at e
  have he : ((twoCopySpan p w : ℕ) : ℤ) + ((a : ℤ) - h) - y =
      (w : ℤ) + a - h - y + 2 * (p : ℤ) := by unfold twoCopySpan; push_cast; ring
  rw [he, periodic] at e
  exact e

/-- The upper leading-reach bound on the actual physical difference gives the corresponding
bilateral leading-depth bound. -/
theorem canonical_leadingBound_of_physical {N k w h : ℕ} (hfit : k + 1 ≤ N + 1)
    (S S' T T' : AnyStrip LambdaField (k + 1) jtSeries)
    (hS : HeadData w S) (hS' : HeadData w S') (hT : HeadData w T) (hT' : HeadData w T')
    (hmod : N % (k + 1) = w) :
    let Z := (canonicalFiniteReading S hS hmod).compensated (canonicalFiniteReading S' hS' hmod) -
      (canonicalFiniteReading T hT hmod).compensated (canonicalFiniteReading T' hT' hmod)
    ShiftContraction.ReachBound Z (k + 1) h →
      LeadingBound (k + 1) h (actualCyclicComparison S S' T T').diff := by
  dsimp only
  intro bound v hv y
  obtain ⟨read, _, _⟩ := PropagationJoin.actual_cyclic_propagation_reads hfit
    (E := 0) (D := 0) (by omega) (by omega) S S' T T' hS hS' hT hT' hmod
  rw [read v (by omega)]
  exact bound _ (by omega) _

end SkewRestorationTensor
