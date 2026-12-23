/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowRegularData
import SkewRestorationBash.Exit.MatchingHeadResidue

/-!
# The coframes of a live window head

A live window of the mate whose head, added to a head of zero cleared residue, is the source
with cleared residue the source tensor.  The window has the pole of its own Schur root, the
nonzero residue of the source puts that root at the selected one, and comparing the two coframe
tensors returns the cap multiplier and the output-input product through degree \(w\).
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner

local notation "Kphys" => PhysicalCoframeField

section Clear

variable {L K : Type*} [Field L] [Field K] {w : ℕ}

/-- A cleared residue passes to a summand when the other summand has zero residue. -/
theorem cleared_live_matrix_of_sub (e : L[X] →+* K) (α : L)
    {F Q Z : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {V : Matrix (Fin (w + 1)) (Fin (w + 1)) L}
    (hF : HasClearedLiveMatrix e α F V) (hZ : HasClearedLiveMatrix e α Z 0) (h : F = Q + Z) :
    HasClearedLiveMatrix e α Q V := by
  obtain ⟨N₁, d₁, hd₁, he₁, hρ₁⟩ := hF
  obtain ⟨N₂, d₂, hd₂, he₂, hρ₂⟩ := hZ
  refine ⟨d₂ • N₁ - d₁ • N₂, d₁ * d₂, by rw [eval_mul]; exact mul_ne_zero hd₁ hd₂, ?_, ?_⟩
  · ext a b
    have h1 := congrFun (congrFun he₁ a) b
    have h2 := congrFun (congrFun he₂ a) b
    have h3 := congrFun (congrFun h a) b
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply] at h1 h2 h3
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul,
      Polynomial.smul_eq_C_mul, Matrix.smul_apply, map_mul, h1, h2] 
    rw [h3]
    ring
  · ext a b
    have h1 := congrFun (congrFun hρ₁ a) b
    have h2 := congrFun (congrFun hρ₂ a) b
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      mul_zero] at h1 h2
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Polynomial.smul_eq_C_mul, eval_sub, eval_mul, eval_C, coe_evalRingHom] at h1 h2 ⊢
    rw [h1, h2]
    ring

end Clear

/-- The constant coefficient of the cap gauge residue is one. -/
theorem liveCapGaugeResidue_const {w : ℕ} {D : Diagram} (A : OneTailActualCap D w)
    (α : markedCapLowerField w) :
    PowerSeries.constantCoeff (liveCapGaugeResidue α A.lowerInverse A.no_zero :
      PowerSeries (markedCapLowerField w)) = 1 := by
  let gh := liveCapPolynomialGauge (livePhysicalLowerLetters w) A.lowerInverse A.no_zero
  have h := congrArg PowerSeries.constantCoeff gh.val_inv
  rw [map_mul] at h
  have h2 : PowerSeries.constantCoeff gh.inv = 1 := by
    change PowerSeries.constantCoeff (PowerSeries.invOfUnit _ 1) = 1
    simp [PowerSeries.constantCoeff_invOfUnit]
  rw [h2, mul_one] at h
  have h3 : PowerSeries.constantCoeff (gh : PowerSeries (markedCapLowerField w)[X]) = 1 := by
    simpa using h
  change PowerSeries.constantCoeff (PowerSeries.map (evalRingHom α)
    (gh : PowerSeries (markedCapLowerField w)[X])) = 1
  have h4 := PowerSeries.coeff_map (evalRingHom α) 0
    (gh : PowerSeries (markedCapLowerField w)[X])
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    h3] at h4
  simpa using h4

/-- The one-tail live window with its window data, the extreme entry derived from a nonzero
cleared residue. -/
theorem liveWindowClearedMatrixOneTailOfResidue' {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (Q : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j)
    (R : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width))
    (hR : R ≠ 0)
    (hcl : HasClearedLiveMatrix (markedCapRawEval ω.width) α Q R) :
    ∃ (m : ℕ) (U : SkewCofactorIndependence.BetaDiagram (m + 1))
      (Qw : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
      (Rs q : PowerSeries (markedCapLowerField ω.width)),
      Qw.map positiveRawEmbedding =
        oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j ∧
      (∀ i : Fin (ω.width + 1), algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
        (PowerSeries.coeff i.val Rs) = (physicalCoframe U).coeff i.val) ∧
      PowerSeries.constantCoeff q = 1 ∧
      HasClearedLiveMatrix (markedCapRawEval ω.width) α Qw
        (-coframeTensor ω.width
          ((↑(liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
            (OneTailActualCap.ofCut H ω.width hcap).no_zero)⁻¹ :
              PowerSeries (markedCapLowerField ω.width)) * Rs) q) ∧
      ∃ (s : Finset (Fin (cellProfile H).1)) (r c : ↥s ↪ Fin (ω.width + 1))
        (V : Matrix ↥s ↥s SkewCoframeRigidity.Coframe.CohField) (top bot : ↥s)
        (σ : Fin (m + 1) ≃ ↥s),
        Fintype.card ↥s = m + 1 ∧
        (physicalRawMatrix (ω.width + 1)).submatrix r c * V = 1 ∧
        V * (physicalRawMatrix (ω.width + 1)).submatrix r c = 1 ∧
        c bot = 0 ∧ r top = Fin.last ω.width ∧
        V bot top = (noTailTopEval ω.width (X - C α))⁻¹ ∧
        σ (Fin.last m) = top ∧ σ 0 = bot ∧ U.Connected ∧
        (∀ i, U.row i = ((r (σ (Fin.rev i))).val : ℤ)) ∧
        (∀ i, U.col i = ((c (σ (Fin.rev i))).val : ℤ)) ∧
        Qw.map positiveRawEmbedding = normalizedInverse
          (liveGauge ω.width (noTailTopEval ω.width)
            (liveCapPolynomialGauge (livePhysicalLowerLetters ω.width)
              (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
              (OneTailActualCap.ofCut H ω.width hcap).no_zero))
          (embeddedNegativeInverse r c V) := by
  have hF := hω.1.isConnectedSkew_compose hD
  obtain ⟨hspan, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have hw : 0 < ω.width := by
    have := hω.width_pos
    have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast h
  have hwp : ω.width < ω.period.toNat := by
    have h := hω.width_lt_period
    have h2 := hω.1.period_toNat_cast
    have : (ω.width : ℤ) < (ω.period.toNat : ℤ) := by rw [h2]; exact h
    exact_mod_cast this
  obtain ⟨cH, -⟩ := ordinary_ribbon_mate_grid_cuts hF hH hWhole hspan hwp cf cfr
  exact liveWindowClearedRegular' hw hwp hH hNH hN cH hcap α hj hjM
    (corner_value_of_residue_ne_zero hw hwp hH hNH hN cH hcap α hj hjM hlive Q hQ R hR hcl)

/-- **Coframes of a window head.**  If the window head `Q` of the mate, together with a head `Z`
of zero cleared residue, sums to `F` with cleared residue the source tensor of a series `S` with
constant coefficient one, then the cap multiplier of `Q` equals its anchor output through degree
`w`, and the output-input product agrees with `S` through degree `w`. -/
theorem matching_occurrence_coframes_of_window {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (Q Z F : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j)
    (hpair : F = Q + Z) (hZ : HasClearedLiveMatrix (markedCapRawEval ω.width) α Z 0)
    (S : PowerSeries (markedCapLowerField ω.width)) (hS : PowerSeries.constantCoeff S = 1)
    (hF : HasClearedLiveMatrix (markedCapRawEval ω.width) α F (-coframeTensor ω.width 1 S)) :
    ∃ (m : ℕ) (U : SkewCofactorIndependence.BetaDiagram (m + 1))
      (Rs q : PowerSeries (markedCapLowerField ω.width)),
      (∀ i : Fin (ω.width + 1), algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
        (PowerSeries.coeff i.val Rs) = (physicalCoframe U).coeff i.val) ∧
      PowerSeries.constantCoeff q = 1 ∧
      PowerSeries.trunc (ω.width + 1)
        (liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
          (OneTailActualCap.ofCut H ω.width hcap).no_zero :
            PowerSeries (markedCapLowerField ω.width)) =
        PowerSeries.trunc (ω.width + 1) Rs ∧
      PowerSeries.trunc (ω.width + 1)
        (Rs * (q * (↑(liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
          (OneTailActualCap.ofCut H ω.width hcap).no_zero)⁻¹ :
            PowerSeries (markedCapLowerField ω.width)))) =
        PowerSeries.trunc (ω.width + 1) S := by
  have hw : 0 < ω.width := by
    have := hω.width_pos
    have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast h
  have hQcl := cleared_live_matrix_of_sub (markedCapRawEval ω.width) α hF hZ hpair
  have hR : -coframeTensor ω.width 1 S ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun h0 0) (Fin.last ω.width)
    simp [coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow, Fin.rev_last,
      hS] at h1
  obtain ⟨m, U, Qw, Rs, q, hQw, hcoef, hq0, hcl, -⟩ :=
    liveWindowClearedMatrixOneTailOfResidue' hω hp hD hI hH hWhole hNH hN α hj hjM hcap hlive Q hQ
      _ hR hQcl
  have hQQ : Qw = Q := Matrix.map_injective positiveRawEmbedding.injective (hQw.trans hQ.symm)
  subst hQQ
  have hten := cleared_live_matrix_unique (markedCapRawEval ω.width) (marked_cap_raw_eval_injective hw)
    α hcl hQcl
  have hten' : coframeTensor ω.width 1 S = coframeTensor ω.width
      ((↑(liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
        (OneTailActualCap.ofCut H ω.width hcap).no_zero)⁻¹ : PowerSeries (markedCapLowerField ω.width))
        * Rs) q := neg_injective hten.symm
  set G : (PowerSeries (markedCapLowerField ω.width))ˣ :=
    liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
      (OneTailActualCap.ofCut H ω.width hcap).no_zero with hG
  have hG0 := liveCapGaugeResidue_const (OneTailActualCap.ofCut H ω.width hcap) α
  set Gi : PowerSeries (markedCapLowerField ω.width) := (↑G⁻¹ : PowerSeries (markedCapLowerField ω.width))
    with hGi
  set Gp : PowerSeries (markedCapLowerField ω.width) := (G : PowerSeries (markedCapLowerField ω.width))
    with hGp
  have hGG : Gp * Gi = 1 := Units.mul_inv G
  have hGi0 : PowerSeries.constantCoeff Gi = 1 := by
    have h := congrArg PowerSeries.constantCoeff (Units.inv_mul G)
    rw [map_mul, hG0, mul_one, map_one] at h
    exact h
  have hRs0 : PowerSeries.constantCoeff Rs = 1 := by
    apply (algebraMap (markedCapLowerField ω.width) PhysicalCoframeField).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using hcoef 0
  have hu : PowerSeries.constantCoeff (Gi * Rs) = 1 := by
    rw [map_mul, hGi0, hRs0, one_mul]
  obtain ⟨h1, h2⟩ := trunc_factors_of_normalized_coframe_tensor_eq ω.width (map_one _) hS hu hq0 hten'
  refine ⟨m, U, Rs, q, hcoef, hq0, ?_, ?_⟩
  · have hh : PowerSeries.trunc (ω.width + 1) (Gp * (Gi * Rs)) =
        PowerSeries.trunc (ω.width + 1) (Gp * 1) := by
      rw [← PowerSeries.trunc_mul_trunc Gp (Gi * Rs), ← h1, PowerSeries.trunc_mul_trunc]
    rw [← mul_assoc, hGG, one_mul, mul_one] at hh
    exact hh.symm
  · have e1 : Rs * (q * Gi) = (Gi * Rs) * q := by ring
    rw [e1, ← PowerSeries.trunc_trunc_mul (Gi * Rs) q, ← h1, PowerSeries.trunc_trunc_mul, one_mul]
    exact h2.symm

end SkewRestorationBash
