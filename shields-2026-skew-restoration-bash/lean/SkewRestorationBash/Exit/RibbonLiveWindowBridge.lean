/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowOneTail

/-!
# The pole of a live window

A live window of the mate has its pole at the Schur root of its border: its extreme entry is
the reciprocal of the monic of that root, and the window is a regular part plus that simple pole
over the polynomial ring of the top raw.  A nonzero cleared residue at the selected root `α`
therefore forces the Schur root to be `α`, which fixes the value of the extreme entry.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField rowPos colPos rowSet colSet)

local notation "Kphys" => PhysicalCoframeField

set_option maxHeartbeats 1600000 in
-- The window data, the regular gauge and the split are assembled in one proof.
/-- A live window of a read diagram is a regular part plus a simple pole at its Schur root.
TODO-COPIED window data from `liveWindowClearedRegular`. -/
theorem liveWindowPoleData {ω : MarkedInner} {M N : ℕ} {H : Diagram}
    (hw : 0 < ω.width) (hwp : ω.width < ω.period.toNat) (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (hN : N + 1 = M * ω.period.toNat + ω.width)
    (cH : OrdinaryRibbonGridCuts H M ω.period.toNat ω.width)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0) :
    ∃ (αV : markedCapLowerField ω.width)
      (Bp Tp : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width)[X]),
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j =
        Bp.map (noTailTopEval ω.width) +
          (noTailTopEval ω.width (X - C αV))⁻¹ • Tp.map (noTailTopEval ω.width) ∧
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
        (Fin.last ω.width) = -(noTailTopEval ω.width (X - C αV))⁻¹ := by
  have het : (noTailTopEval ω.width).comp (Polynomial.C :
      markedCapLowerField ω.width →+* (markedCapLowerField ω.width)[X]) =
      noTailLowerEmbedding ω.width := by
    ext x
    change positiveRawEmbedding (markedCapRawEval ω.width (Polynomial.C x)) =
      positiveRawEmbedding ((algebraMap (markedCapLowerField ω.width) PhysicalCoframeField) x)
    exact congrArg positiveRawEmbedding (Polynomial.aeval_C (physicalCoframeLetters ω.width) x)
  have hinj : Function.Injective (noTailTopEval ω.width) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  have hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hH).symm.trans (by exact_mod_cast hNH)
  have hjb : j * ω.period.toNat + (ω.width + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right ω.period.toNat (Nat.succ_le_of_lt hjM)
    rw [Nat.succ_mul] at this; omega
  have h0b : 0 * ω.period.toNat + (ω.width + 1) ≤ N + 1 := by omega
  have hcutL : HasPhysicalSquareCutBefore H (j * ω.period.toNat) := cH.1 j hj hjM.le
  have hcutR : HasPhysicalSquareCutBefore H (j * ω.period.toNat + (ω.width + 1)) := by
    rw [← Nat.add_assoc]; exact cH.2 j hjM
  have hcut0 : HasPhysicalSquareCutBefore H 0 := by
    intro i; exact ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  have hcut0' : HasPhysicalSquareCutBefore H (0 * ω.period.toNat + (ω.width + 1)) := by
    rw [Nat.zero_mul, Nat.zero_add]; exact hcap
  have hcut0'' : HasPhysicalSquareCutBefore H (0 * ω.period.toNat) := by
    rw [Nat.zero_mul]; exact hcut0
  obtain ⟨hg, s, r, c, V, hAV, hVA, hrR, hcC, hQj, hrv, hcv⟩ :=
    link_window_data' H hTop hjb hcutL hcutR
  obtain ⟨hg0, s0, r0, c0, V0, hAV0, hVA0, hrR0, hcC0, hQ0⟩ :=
    link_window_data H hTop h0b hcut0'' hcut0'
  -- the two windows as conjugated embedded inverses
  set R := oneTailOriginalRead H hH hNH false with hR
  have e : ∀ jj (hb : jj * ω.period.toNat + (ω.width + 1) ≤ N + 1),
      oneTailBand R ω.period.toNat ω.width jj =
        (emptyRibbonPhysicalQ H hTop).submatrix (strideWindow hb) (strideWindow hb) :=
    fun jj hb => dite_eq_left hb
  have hbandj : oneTailBand R ω.period.toNat ω.width j =
      normalizedInverse (toeplitzGaugeUnit (ω.width + 1) hg) (embeddedNegativeInverse r c V) :=
    (e j hjb).trans hQj
  have hband0 : oneTailBand R ω.period.toNat ω.width 0 =
      normalizedInverse (toeplitzGaugeUnit (ω.width + 1) hg) (embeddedNegativeInverse r0 c0 V0) :=
    (e 0 h0b).trans hQ0
  -- the live corner
  have hcorner : embeddedNegativeInverse r c V 0 (Fin.last ω.width) ≠ 0 := by
    intro h0
    apply hlive
    have := congrFun (congrFun hbandj 0) (Fin.last ω.width)
    rw [normalizedInverse_corner hg ω.width] at this
    exact this.trans h0
  have h0c : (0 : Fin (ω.width + 1)) ∈ Set.range c := by
    by_contra h
    exact hcorner (embed_apply_not_col r c V h _)
  have hlr : Fin.last ω.width ∈ Set.range r := by
    by_contra h
    exact hcorner (embed_apply_not_row r c V _ h)
  obtain ⟨bot, hbot⟩ := h0c
  obtain ⟨top, htop⟩ := hlr
  have hcorner' : V bot top ≠ 0 := by
    have := embed_apply_flags r c V bot top
    rw [hbot, htop] at this
    intro hz
    exact hcorner (by rw [this, hz, neg_zero])
  -- lower-field data of the minor and of its border
  let f := noTailLowerEmbedding ω.width
  let lo := Shields.toeplitzLower (livePhysicalLowerLetters ω.width) (ω.width + 1)
  have hc_ne : ∀ j', j' ≠ bot → (c j').val ≠ 0 := by
    intro j' hj' h0
    apply hj'
    apply c.injective
    rw [hbot]; exact Fin.ext h0
  have hr_ne : ∀ i', i' ≠ top → (r i').val ≠ ω.width := by
    intro i' hi' h0
    apply hi'
    apply r.injective
    rw [htop]; exact Fin.ext h0
  let A := (physicalRawMatrix (ω.width + 1)).submatrix r c
  let Mlow : Matrix {i // i ≠ top} {j // j ≠ bot} (markedCapLowerField ω.width) :=
    Matrix.of fun i j => lo (r i) (c j)
  have hM : Mlow.map f = minorOf A top bot := by
    ext i j
    exact link_entry_map (r i) (c j) (Or.inr (hc_ne j j.2))
  have hacol : ∀ i : {i // i ≠ top}, f (lo (r i) (c bot)) = A i bot := fun i =>
    link_entry_map (r i) (c bot) (Or.inl (hr_ne i i.2))
  have harow : ∀ j : {j // j ≠ bot}, f (lo (r top) (c j)) = A top j := fun j =>
    link_entry_map (r top) (c j) (Or.inr (hc_ne j j.2))
  obtain ⟨hMN, hNM⟩ := minorOf_mul_minorInverse A V hAV hVA top bot hcorner'
  -- the regular cap gauge
  let Acap := OneTailActualCap.ofCut H ω.width hcap
  let gh : (PowerSeries (markedCapLowerField ω.width)[X])ˣ :=
    liveCapPolynomialGauge (livePhysicalLowerLetters ω.width) Acap.lowerInverse Acap.no_zero
  let Gh : (Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width)[X])ˣ :=
    Units.map (powerSeriesToeplitz ω.width).toMonoidHom gh
  have hgh0 : PowerSeries.constantCoeff (gh : PowerSeries (markedCapLowerField ω.width)[X]) = 1 := by
    have h := congrArg PowerSeries.constantCoeff gh.val_inv
    rw [map_mul] at h
    have h2 : PowerSeries.constantCoeff gh.inv = 1 := by
      change PowerSeries.constantCoeff (PowerSeries.invOfUnit _ 1) = 1
      simp [PowerSeries.constantCoeff_invOfUnit]
    rw [h2, mul_one] at h
    simpa using h
  -- the window gauge is the image of the regular gauge
  have hGg : toeplitzGaugeUnit (ω.width + 1) hg =
      Units.map (noTailTopEval ω.width).mapMatrix.toMonoidHom Gh := by
    have hT := congrArg (fun G : (Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) Kphys)ˣ =>
      (G : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) Kphys))
      (ordinary_one_tail_original_gauge Acap hcap)
    apply Units.ext
    apply Matrix.ext
    intro i k
    change Shields.toeplitzLower (wholeCreationCoefficients (cellProfile H).2 hTop) (ω.width + 1) i k =
      noTailTopEval ω.width (Shields.toeplitzLower (fun n => PowerSeries.coeff n
        (gh : PowerSeries (markedCapLowerField ω.width)[X])) (ω.width + 1) i k)
    have hT' := congrFun (congrFun hT i) k
    change Shields.toeplitzLower (fun n => PowerSeries.coeff n
        (directedMarkedCap H ω.width : PowerSeries Kphys)) (ω.width + 1) i k =
      markedCapRawEval ω.width (Shields.toeplitzLower (fun n => PowerSeries.coeff n
        (gh : PowerSeries (markedCapLowerField ω.width)[X])) (ω.width + 1) i k) at hT'
    rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply] at hT' ⊢
    by_cases hik : k.val ≤ i.val
    · rw [ite_eq_left hik] at hT' ⊢
      rw [Polynomial.coeff_coe] at hT'
      have hle : i.val - k.val ≤ ω.width := (Nat.sub_le _ _).trans (Nat.lt_succ_iff.mp i.isLt)
      have hlt : ω.width < N + 1 := by omega
      rw [ordinary_no_tail_gauge_coeff_cut (⟨H, hTop⟩ : NoTailRead N) hlt hcap _ hle]
      exact congrArg positiveRawEmbedding hT'
    · rw [ite_eq_right hik]
      rw [ite_eq_right hik, map_zero]
  -- the lower-field split of the embedded inverse
  obtain ⟨Nlow, u, v, hubot, hvtop, hfu, hfv, hNlow, hsplit⟩ := embed_split f r c A V hAV hVA top
    bot hcorner' Mlow hM (fun i => lo (r i) (c bot)) hacol (fun j => lo (r top) (c j)) harow
  let Bp := normalizedInverse Gh
    ((embeddedNegativeInverse (rowsWithout r top) (colsWithout c bot) Nlow).map
      (C : markedCapLowerField ω.width →+* (markedCapLowerField ω.width)[X]))
  let Tp := normalizedInverse Gh
    ((embeddedNegativeInverse r c (Matrix.vecMulVec u v)).map
      (C : markedCapLowerField ω.width →+* (markedCapLowerField ω.width)[X]))
  have hf : ∀ Y : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width),
      Y.map f = (Y.map (C : markedCapLowerField ω.width →+*
        (markedCapLowerField ω.width)[X])).map (noTailTopEval ω.width) := by
    intro Y
    ext a b
    simp only [Matrix.map_apply]
    exact (RingHom.congr_fun het (Y a b)).symm
  have hbd : oneTailBand R ω.period.toNat ω.width j =
      Bp.map (noTailTopEval ω.width) + V bot top • Tp.map (noTailTopEval ω.width) := by
    rw [hbandj, hGg, hsplit, normalizedInverse_add, normalizedInverse_smul, hf, hf]
    have h1 := normalizedInverse_map_ring (noTailTopEval ω.width) Gh
      ((embeddedNegativeInverse (rowsWithout r top) (colsWithout c bot) Nlow).map
        (C : markedCapLowerField ω.width →+* (markedCapLowerField ω.width)[X]))
    have h2 := normalizedInverse_map_ring (noTailTopEval ω.width) Gh
      ((embeddedNegativeInverse r c (Matrix.vecMulVec u v)).map
        (C : markedCapLowerField ω.width →+* (markedCapLowerField ω.width)[X]))
    rw [h1, h2]
  -- the Schur root of the border
  have hcolV : ∀ j', V j' top = V bot top * poleCol top bot A (minorInverse V top bot) j' := by
    intro j'
    have h := inverse_decomp A V hAV hVA top bot hcorner' j' top
    have h1 : extendZero top bot (minorInverse V top bot) j' top = 0 := by
      simp [extendZero]
    have h2 : poleRow top bot A (minorInverse V top bot) top = 1 := by simp [poleRow]
    rw [h, h1, h2, zero_add, mul_one]
  have hAtop : A top bot = noTailTopEval ω.width X := by
    have h : physicalRawMatrix (ω.width + 1) (Fin.last ω.width) 0 = noTailTopEval ω.width X := by
      rw [← no_tail_full_eval ω.width, Matrix.map_apply]
      congr 1
      simp [affineHeadRaw, Shields.toeplitzLower_apply]
    change physicalRawMatrix (ω.width + 1) (r top) (c bot) = _
    rw [htop, hbot]
    exact h
  let S0 : markedCapLowerField ω.width := ∑ j' : {j' // j' ≠ bot}, lo (r top) (c j') * u j'
  have hSig : ∑ j', A top j' * poleCol top bot A (minorInverse V top bot) j' =
      noTailTopEval ω.width X + f S0 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ bot]
    congr 1
    · have h1 : poleCol top bot A (minorInverse V top bot) bot = 1 := by simp [poleCol]
      rw [h1, mul_one]
      exact hAtop
    · simp only [S0, map_sum, map_mul]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [harow j', hfu j']
  have hone : V bot top * noTailTopEval ω.width (X - C (-S0)) = 1 := by
    have h := congrFun (congrFun hAV top) top
    rw [Matrix.mul_apply] at h
    simp only [Matrix.one_apply_eq] at h
    have h' : ∑ j', A top j' * V j' top = V bot top *
        ∑ j', A top j' * poleCol top bot A (minorInverse V top bot) j' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [hcolV j']
      ring
    have hX : noTailTopEval ω.width (X - C (-S0)) = noTailTopEval ω.width X + f S0 := by
      have hC : ∀ x, noTailTopEval ω.width (C x) = f x := fun x => RingHom.congr_fun het x
      rw [map_sub, hC, map_neg]
      ring
    rw [hX, ← hSig, ← h', h]
  have hVc : V bot top = (noTailTopEval ω.width (X - C (-S0)))⁻¹ :=
    eq_inv_of_mul_eq_one_left hone
  refine ⟨-S0, Bp, Tp, ?_, ?_⟩
  · rw [hbd, hVc]
  · have h := congrFun (congrFun hbandj 0) (Fin.last ω.width)
    rw [normalizedInverse_corner hg ω.width] at h
    have h2 := embed_apply_flags r c V bot top
    rw [hbot, htop] at h2
    rw [h, h2, hVc]

/-- A nonzero cleared residue at `α` fixes the value of the extreme entry of a live window. -/
theorem corner_value_of_residue_ne_zero {ω : MarkedInner} {M N : ℕ} {H : Diagram}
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
    oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) = -(noTailTopEval ω.width (X - C α))⁻¹ := by
  obtain ⟨αV, Bp, Tp, hband, hcorner⟩ := liveWindowPoleData hw hwp hH hNH hN cH hcap hj hjM hlive
  have hinj : Function.Injective (noTailTopEval ω.width) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  suffices hαV : αV = α by rw [hcorner, hαV]
  by_contra hne
  have hcl' := ordinary_no_tail_cleared_residue_at_original_raw hcl
  rw [hQ] at hcl'
  obtain ⟨Nn, d, hd, hNe, hNρ⟩ := hcl'
  have hχV : noTailTopEval ω.width (X - C αV) ≠ 0 := by
    intro h0
    exact Polynomial.X_sub_C_ne_zero αV (hinj (by rw [h0, map_zero]))
  -- clear the pole of the window by its own monic
  let Wm : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width)[X] :=
    (X - C αV) • Bp + Tp
  have hWe : Wm.map (noTailTopEval ω.width) = noTailTopEval ω.width (X - C αV) •
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j := by
    rw [hband]
    ext a b
    simp only [Wm, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
      map_mul]
    field_simp
  have hkey : (X - C αV) • Nn = (d * (X - C α)) • Wm := by
    apply Matrix.map_injective hinj
    ext a b
    have h1 := congrFun (congrFun hNe a) b
    have h2 := congrFun (congrFun hWe a) b
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul] at h1 h2 ⊢
    rw [h1, h2]
    ring
  apply hR
  ext a b
  have h3 := congrArg (Polynomial.eval α) (congrFun (congrFun hkey a) b)
  simp only [Matrix.smul_apply, smul_eq_mul, eval_mul, eval_sub, eval_X, eval_C, sub_self,
    mul_zero, zero_mul] at h3
  have h4 := congrFun (congrFun hNρ a) b
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, coe_evalRingHom] at h4
  rw [h4] at h3
  have hne' : α - αV ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd h hne'
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h hd
    · simpa using h

/-- The one-tail live window with the extreme entry derived from a nonzero cleared residue. -/
theorem liveWindowClearedMatrixOneTailOfResidue {ω : MarkedInner} {D H : Diagram} {N : ℕ}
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
              PowerSeries (markedCapLowerField ω.width)) * Rs) q) := by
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
  exact liveWindowClearedMatrixOneTail hω hp hD hI hH hWhole hNH hN α hj hjM hcap
    (corner_value_of_residue_ne_zero hw hwp hH hNH hN cH hcap α hj hjM hlive Q hQ R hR hcl)

end SkewRestorationBash
