/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowResidueFlags
import SkewRestorationBash.Exit.RibbonLiveWindowReflected

/-!
# The window with its flags and reflected coframe from a nonzero cleared residue

A live window head with an arbitrary nonzero cleared residue at the selected root has the window
data of `liveWindowClearedRegular''`: the realizing beta board, its flags and inverse, and the
membership of the flags among the whole proper rows and columns of the read diagram.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner

local notation "Kphys" => PhysicalCoframeField

/-- The window flags from a nonzero residue, for a read diagram with its grid cuts. -/
theorem windowReflectedOfResidueCore {ω : MarkedInner} {M N : ℕ} {H : Diagram}
    (hw : 0 < ω.width) (hwp : ω.width < ω.period.toNat) (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (hN : N + 1 = M * ω.period.toNat + ω.width)
    (cH : OrdinaryRibbonGridCuts H M ω.period.toNat ω.width)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < M)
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
      (∀ k : Fin (ω.width + 1), algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
        (PowerSeries.coeff k.val (q * (↑(liveCapGaugeResidue α
          (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
          (OneTailActualCap.ofCut H ω.width hcap).no_zero)⁻¹ :
            PowerSeries (markedCapLowerField ω.width)))) =
        (physicalCoframe U.rotation).coeff k.val) ∧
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
          (embeddedNegativeInverse r c V) ∧
        ∀ (hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
          (hjb : j * ω.period.toNat + (ω.width + 1) ≤ N + 1),
          (∀ x, x ∈ Set.range r ↔
            strideWindow hjb x ∈ Set.range (wholeProperRows (cellProfile H).2 hTop)) ∧
          (∀ x, x ∈ Set.range c ↔
            strideWindow hjb x ∈ Set.range (wholeProperCols (cellProfile H).2 hTop)) ∧
          (∀ i, j * ω.period.toNat + (r i).val =
            (wholeProperRows (cellProfile H).2 hTop i.val).val) ∧
          (∀ i, j * ω.period.toNat + (c i).val =
            (wholeProperCols (cellProfile H).2 hTop i.val).val) := by
  obtain ⟨m, U, Qw, Rs, q, hQw, hcoef, hq0, hcl2, s, r, c, V, top, bot, σ, hm, hAV, hVA, hbot,
      htop, hVc, hσt, hσb, hUcon, hUr, hUc, hband, hflags, v, hv, hvc⟩ :=
    liveWindowClearedRegular4 hw hwp hH hNH hN cH hcap α hj hjM
      (corner_value_of_residue_ne_zero hw hwp hH hNH hN cH hcap α hj hjM hlive Q hQ R hR hcl)
  set G : (PowerSeries (markedCapLowerField ω.width))ˣ :=
    liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
      (OneTailActualCap.ofCut H ω.width hcap).no_zero with hG
  have hG0 := liveCapGaugeResidue_const (OneTailActualCap.ofCut H ω.width hcap) α
  set Gi : PowerSeries (markedCapLowerField ω.width) :=
    (↑G⁻¹ : PowerSeries (markedCapLowerField ω.width)) with hGi
  set Gp : PowerSeries (markedCapLowerField ω.width) :=
    (G : PowerSeries (markedCapLowerField ω.width)) with hGp
  have hrefl : ∀ k : Fin (ω.width + 1), algebraMap (markedCapLowerField ω.width)
      PhysicalCoframeField (PowerSeries.coeff k.val (q * Gi)) =
      (physicalCoframe U.rotation).coeff k.val := by
    have hinj : Function.Injective (noTailTopEval ω.width) :=
      positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
    have hχ : noTailTopEval ω.width (X - C α) ≠ 0 := fun h0 =>
      Polynomial.X_sub_C_ne_zero α (hinj (by rw [h0, map_zero]))
    have hVne : V bot top ≠ 0 := by rw [hVc]; exact inv_ne_zero hχ
    have hphys : ∀ x y : Fin (ω.width + 1),
        physicalRawMatrix (ω.width + 1) y.rev x.rev = physicalRawMatrix (ω.width + 1) x y := by
      intro x y
      rw [physical_raw_matrix_apply, physical_raw_matrix_apply]
      congr 1
      have := x.isLt
      have := y.isLt
      simp only [Fin.val_rev]
      omega
    let r' : ↥s ↪ Fin (ω.width + 1) := ⟨fun x => (c x).rev, fun a b h =>
      c.injective (Fin.rev_injective h)⟩
    let c' : ↥s ↪ Fin (ω.width + 1) := ⟨fun x => (r x).rev, fun a b h =>
      r.injective (Fin.rev_injective h)⟩
    have hA' : (physicalRawMatrix (ω.width + 1)).submatrix r' c' =
        ((physicalRawMatrix (ω.width + 1)).submatrix r c).transpose := by
      ext a b
      exact hphys (r b) (c a)
    have hAV' : (physicalRawMatrix (ω.width + 1)).submatrix r' c' * V.transpose = 1 := by
      rw [hA', ← Matrix.transpose_mul, hVA, Matrix.transpose_one]
    have hVA' : V.transpose * (physicalRawMatrix (ω.width + 1)).submatrix r' c' = 1 := by
      rw [hA', ← Matrix.transpose_mul, hAV, Matrix.transpose_one]
    let σ' : Fin (m + 1) ≃ ↥s := Fin.revPerm.trans σ
    have hσt' : σ' (Fin.last m) = bot := by
      change σ (Fin.rev (Fin.last m)) = bot
      rw [Fin.rev_last]; exact hσb
    have hσb' : σ' 0 = top := by
      change σ (Fin.rev 0) = top
      rw [Fin.rev_zero]; exact hσt
    have hbot' : c' top = 0 := by
      change (r top).rev = 0
      rw [htop, Fin.rev_last]
    have hlargest : U.largestLabel = (ω.width : ℤ) := by
      have h1 := hUr 0
      have h2 := hUc (Fin.last m)
      rw [Fin.rev_zero, hσt, htop] at h1
      rw [Fin.rev_last, hσb, hbot] at h2
      simp only [SkewCofactorIndependence.BetaDiagram.largestLabel]
      rw [h1, h2]
      simp
    have hUr' : ∀ i, U.rotation.row i = ((r' (σ' (Fin.rev i))).val : ℤ) := by
      intro i
      rw [SkewCofactorIndependence.BetaDiagram.rotation_row, hlargest, hUc (Fin.rev i)]
      change (ω.width : ℤ) - ((c (σ (Fin.rev (Fin.rev i)))).val : ℤ) =
        (((c (σ (Fin.rev (Fin.rev i)))).rev).val : ℤ)
      have := (c (σ (Fin.rev (Fin.rev i)))).isLt
      simp only [Fin.val_rev]
      omega
    have hUc' : ∀ i, U.rotation.col i = ((c' (σ' (Fin.rev i))).val : ℤ) := by
      intro i
      rw [SkewCofactorIndependence.BetaDiagram.rotation_col, hlargest, hUr (Fin.rev i)]
      change (ω.width : ℤ) - ((r (σ (Fin.rev (Fin.rev i)))).val : ℤ) =
        (((r (σ (Fin.rev (Fin.rev i)))).rev).val : ℤ)
      have := (r (σ (Fin.rev (Fin.rev i)))).isLt
      simp only [Fin.val_rev]
      omega
    have hcorner' : (V.transpose) top bot ≠ 0 := by simpa using hVne
    -- the pole row of the window
    set A := (physicalRawMatrix (ω.width + 1)).submatrix r c with hAdef
    have hprow : ∀ j', poleRow top bot A (minorInverse V top bot) j' = (V bot top)⁻¹ * V bot j' := by
      intro j'
      have h := inverse_decomp A V hAV hVA top bot hVne bot j'
      have h1 : extendZero top bot (minorInverse V top bot) bot j' = 0 := by simp [extendZero]
      have h2 : poleCol top bot A (minorInverse V top bot) bot = 1 := by simp [poleCol]
      rw [h1, h2, one_mul, zero_add] at h
      rw [h]
      field_simp
    have hpc : ∀ j', poleCol bot top ((physicalRawMatrix (ω.width + 1)).submatrix r' c')
        (minorInverse V.transpose bot top) j' = (V bot top)⁻¹ * V bot j' := by
      intro j'
      by_cases hj : j' = top
      · subst hj
        simp [poleCol, inv_mul_cancel₀ hVne]
      · rw [← hprow j']
        unfold poleCol poleRow
        rw [dif_pos hj, dif_pos hj]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hAe : ((physicalRawMatrix (ω.width + 1)).submatrix r' c') i top = A top i := by
          exact hphys (r top) (c i)
        rw [hAe]
        simp only [minorInverse, Matrix.of_apply, Matrix.transpose_apply]
        ring
    intro k
    apply positiveRawEmbedding.injective
    have h1 := physicalCoframe_coeff_pushforward hm σ' r' c' bot top hσt' hσb' hbot'
      U.rotation hUr' hUc' V.transpose hAV' hVA' hcorner' k
    rw [h1]
    change noTailLowerEmbedding ω.width (PowerSeries.coeff k.val (q * Gi)) = _
    rw [hvc k, map_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    have hiff : (c' j' = k) ↔ (r j' = k.rev) := by
      change (r j').rev = k ↔ _
      exact Fin.rev_eq_iff
    by_cases hk : r j' = k.rev
    · rw [if_pos hk, if_pos (hiff.mpr hk), hv j', hpc j']
    · rw [if_neg hk, if_neg (fun h => hk (hiff.mp h)), map_zero]
  exact ⟨m, U, Qw, Rs, q, hQw, hcoef, hq0, hcl2, hrefl, s, r, c, V, top, bot, σ, hm, hAV, hVA,
    hbot, htop, hVc, hσt, hσb, hUcon, hUr, hUc, hband, hflags⟩

/-- The window flags from a nonzero residue, forward reading. -/
theorem liveWindowClearedMatrixOneTailOfResidueReflected {ω : MarkedInner} {D H : Diagram} {N : ℕ}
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
      (∀ k : Fin (ω.width + 1), algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
        (PowerSeries.coeff k.val (q * (↑(liveCapGaugeResidue α
          (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
          (OneTailActualCap.ofCut H ω.width hcap).no_zero)⁻¹ :
            PowerSeries (markedCapLowerField ω.width)))) =
        (physicalCoframe U.rotation).coeff k.val) ∧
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
          (embeddedNegativeInverse r c V) ∧
        ∀ (hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
          (hjb : j * ω.period.toNat + (ω.width + 1) ≤ N + 1),
          (∀ x, x ∈ Set.range r ↔
            strideWindow hjb x ∈ Set.range (wholeProperRows (cellProfile H).2 hTop)) ∧
          (∀ x, x ∈ Set.range c ↔
            strideWindow hjb x ∈ Set.range (wholeProperCols (cellProfile H).2 hTop)) ∧
          (∀ i, j * ω.period.toNat + (r i).val =
            (wholeProperRows (cellProfile H).2 hTop i.val).val) ∧
          (∀ i, j * ω.period.toNat + (c i).val =
            (wholeProperCols (cellProfile H).2 hTop i.val).val) := by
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
  exact windowReflectedOfResidueCore hw hwp hH hNH hN cH hcap α hj hjM hlive Q hQ R hR hcl

/-- The window flags from a nonzero residue, turned reading. -/
theorem liveWindowClearedMatrixOneTailOfResidueReflectedTurned {ω : MarkedInner} {D H : Diagram}
    {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore (rotate H) (ω.width + 1))
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (Q : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j)
    (R : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width))
    (hR : R ≠ 0)
    (hcl : HasClearedLiveMatrix (markedCapRawEval ω.width) α Q R) :
    ∃ (m : ℕ) (U : SkewCofactorIndependence.BetaDiagram (m + 1))
      (Qw : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
      (Rs q : PowerSeries (markedCapLowerField ω.width)),
      Qw.map positiveRawEmbedding =
        oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j ∧
      (∀ i : Fin (ω.width + 1), algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
        (PowerSeries.coeff i.val Rs) = (physicalCoframe U).coeff i.val) ∧
      PowerSeries.constantCoeff q = 1 ∧
      HasClearedLiveMatrix (markedCapRawEval ω.width) α Qw
        (-coframeTensor ω.width
          ((↑(liveCapGaugeResidue α (OneTailActualCap.ofCut (rotate H) ω.width hcap).lowerInverse
            (OneTailActualCap.ofCut (rotate H) ω.width hcap).no_zero)⁻¹ :
              PowerSeries (markedCapLowerField ω.width)) * Rs) q) ∧
      (∀ k : Fin (ω.width + 1), algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
        (PowerSeries.coeff k.val (q * (↑(liveCapGaugeResidue α
          (OneTailActualCap.ofCut (rotate H) ω.width hcap).lowerInverse
          (OneTailActualCap.ofCut (rotate H) ω.width hcap).no_zero)⁻¹ :
            PowerSeries (markedCapLowerField ω.width)))) =
        (physicalCoframe U.rotation).coeff k.val) ∧
      ∃ (s : Finset (Fin (cellProfile (rotate H)).1)) (r c : ↥s ↪ Fin (ω.width + 1))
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
              (OneTailActualCap.ofCut (rotate H) ω.width hcap).lowerInverse
              (OneTailActualCap.ofCut (rotate H) ω.width hcap).no_zero))
          (embeddedNegativeInverse r c V) ∧
        ∀ (hTop : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
          (hjb : j * ω.period.toNat + (ω.width + 1) ≤ N + 1),
          (∀ x, x ∈ Set.range r ↔
            strideWindow hjb x ∈ Set.range (wholeProperRows (cellProfile (rotate H)).2 hTop)) ∧
          (∀ x, x ∈ Set.range c ↔
            strideWindow hjb x ∈ Set.range (wholeProperCols (cellProfile (rotate H)).2 hTop)) ∧
          (∀ i, j * ω.period.toNat + (r i).val =
            (wholeProperRows (cellProfile (rotate H)).2 hTop i.val).val) ∧
          (∀ i, j * ω.period.toNat + (c i).val =
            (wholeProperCols (cellProfile (rotate H)).2 hTop i.val).val) := by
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
  obtain ⟨-, cHr⟩ := ordinary_ribbon_mate_grid_cuts hF hH hWhole hspan hwp cf cfr
  exact windowReflectedOfResidueCore (H := rotate H) hw hwp (isConnectedSkew_rotate hH)
    (span_rotate.trans hNH) hN cHr hcap α hj hjM hlive Q hQ R hR hcl

end SkewRestorationBash
