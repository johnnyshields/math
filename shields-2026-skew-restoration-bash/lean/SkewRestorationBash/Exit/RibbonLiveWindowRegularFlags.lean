/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowMatching
import SkewRestorationBash.OrdinaryOneTailPhysicalReference

/-!
# The regular-gauge live window with its window flags

The cap gauge of an actual first cut is a Toeplitz unit over the polynomial ring of the top raw,
regular at the selected root.  The window inverse is conjugated by it, so the regular part and the
simple pole are matrices over that ring, and the cleared residue is read after evaluation at the
root.  Neither vacancy of the top seat nor a lower-field gauge is used.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField rowPos colPos rowSet colSet)

local notation "Kphys" => PhysicalCoframeField

set_option maxHeartbeats 1600000 in
-- The window data, the regular gauge and the split are assembled in one proof.
/-- The regular-gauge live window, with the window flags, the inverse of their block and the
beta diagram relation exported.  The extreme entry
of the window is the reciprocal of the selected monic.  TODO-COPIED from
`liveWindowClearedRegular'`. -/
theorem liveWindowClearedRegular'' {ω : MarkedInner} {M N : ℕ} {H : Diagram}
    (hw : 0 < ω.width) (hwp : ω.width < ω.period.toNat) (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (hN : N + 1 = M * ω.period.toNat + ω.width)
    (cH : OrdinaryRibbonGridCuts H M ω.period.toNat ω.width)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (hcornerval : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) = -(noTailTopEval ω.width (X - C α))⁻¹) :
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
  have het : (noTailTopEval ω.width).comp (Polynomial.C :
      markedCapLowerField ω.width →+* (markedCapLowerField ω.width)[X]) =
      noTailLowerEmbedding ω.width := by
    ext x
    change positiveRawEmbedding (markedCapRawEval ω.width (Polynomial.C x)) =
      positiveRawEmbedding ((algebraMap (markedCapLowerField ω.width) PhysicalCoframeField) x)
    exact congrArg positiveRawEmbedding (Polynomial.aeval_C (physicalCoframeLetters ω.width) x)
  have hinj : Function.Injective (noTailTopEval ω.width) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  have hχ : noTailTopEval ω.width (X - C α) ≠ 0 := by
    intro h0
    exact Polynomial.X_sub_C_ne_zero α (hinj (by rw [h0, map_zero]))
  have hlive : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0 := by
    rw [hcornerval]; exact neg_ne_zero.mpr (inv_ne_zero hχ)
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
  let gres : (PowerSeries (markedCapLowerField ω.width))ˣ :=
    liveCapGaugeResidue α Acap.lowerInverse Acap.no_zero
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
  have hgcoef (n : ℕ) : PowerSeries.coeff n (gres : PowerSeries (markedCapLowerField ω.width)) =
      (evalRingHom α) (PowerSeries.coeff n (gh : PowerSeries (markedCapLowerField ω.width)[X])) :=
    PowerSeries.coeff_map (evalRingHom α) n _
  have hb : (fun k => PowerSeries.coeff k (gres : PowerSeries (markedCapLowerField ω.width))) 0
      = 1 := by
    show PowerSeries.coeff 0 (gres : PowerSeries (markedCapLowerField ω.width)) = 1
    rw [hgcoef, PowerSeries.coeff_zero_eq_constantCoeff_apply, hgh0]
    simp
  have hg0' : PowerSeries.constantCoeff (gres : PowerSeries (markedCapLowerField ω.width)) = 1 := by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hb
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
  have hcornerV : V bot top = (noTailTopEval ω.width (X - C α))⁻¹ := by
    have h := congrFun (congrFun hbandj 0) (Fin.last ω.width)
    rw [normalizedInverse_corner hg ω.width] at h
    have h2 := embed_apply_flags r c V bot top
    rw [hbot, htop] at h2
    have h3 : -V bot top = -(noTailTopEval ω.width (X - C α))⁻¹ := by
      rw [← hcornerval, h, h2]
    exact neg_injective h3
  -- the pole tensor as a coframe tensor
  obtain ⟨p, q, hp0, hq0, hpc, hTt⟩ := pole_tensor_coframe
    (a := fun k => PowerSeries.coeff k (gres : PowerSeries (markedCapLowerField ω.width)))
    hb r c u v bot top hbot htop hubot hvtop
  let ûL : Fin (ω.width + 1) → markedCapLowerField ω.width :=
    fun b => ∑ j, if c j = b then u j else 0
  let Rs : PowerSeries (markedCapLowerField ω.width) :=
    PowerSeries.mk fun k => if hk : k < ω.width + 1 then ûL ⟨k, hk⟩ else 0
  have hser : coframeColumn ω.width p = coframeColumn ω.width
      ((↑gres⁻¹ : PowerSeries (markedCapLowerField ω.width)) * Rs) := by
    funext i
    rw [coframeColumn, coframeColumn, hpc i]
    exact (toeplitz_recip_mulVec_eq_coeff gres hg0' ûL i)
  have hTt' : normalizedInverse (toeplitzGaugeUnit (a := fun k => PowerSeries.coeff k
      (gres : PowerSeries (markedCapLowerField ω.width))) (ω.width + 1) hb)
      (embeddedNegativeInverse r c (Matrix.vecMulVec u v)) =
      -coframeTensor ω.width ((↑gres⁻¹ : PowerSeries (markedCapLowerField ω.width)) * Rs) q := by
    rw [hTt]
    simp only [coframeTensor, hser]
  -- the residue is the conjugated tensor at the root
  have hGev : Units.map (evalRingHom α).mapMatrix.toMonoidHom Gh =
      toeplitzGaugeUnit (a := fun k => PowerSeries.coeff k
        (gres : PowerSeries (markedCapLowerField ω.width))) (ω.width + 1) hb := by
    apply Units.ext
    apply Matrix.ext
    intro i k
    change (evalRingHom α) (Shields.toeplitzLower (fun n => PowerSeries.coeff n
        (gh : PowerSeries (markedCapLowerField ω.width)[X])) (ω.width + 1) i k) =
      Shields.toeplitzLower (fun n => PowerSeries.coeff n
        (gres : PowerSeries (markedCapLowerField ω.width))) (ω.width + 1) i k
    rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
    by_cases hik : k.val ≤ i.val
    · rw [ite_eq_left hik, ite_eq_left hik, hgcoef]
    · rw [ite_eq_right hik, ite_eq_right hik, map_zero]
  have hTpα : Tp.map (evalRingHom α) = -coframeTensor ω.width
      ((↑gres⁻¹ : PowerSeries (markedCapLowerField ω.width)) * Rs) q := by
    rw [← hTt', ← hGev]
    change (normalizedInverse Gh ((embeddedNegativeInverse r c (Matrix.vecMulVec u v)).map
      (C : markedCapLowerField ω.width →+* (markedCapLowerField ω.width)[X]))).map
        (evalRingHom α) = _
    rw [← normalizedInverse_map_ring]
    congr 1
    rw [Matrix.map_map]
    ext a b
    simp
  -- the beta diagram of the window flags
  have hm : Fintype.card s = (Fintype.card s - 1) + 1 :=
    (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.mpr ⟨bot⟩)).symm
  obtain ⟨hord, hle⟩ := window_order_of_positions H hTop s r c hrv hcv
  obtain ⟨σ, U, hUcon, hUr, hUc, hSr, hSc⟩ := liveWindowBeta_exists' hm r c V hVA top bot hbot htop
    hcorner' hord hle hw
  have hσt := sorted_last_eq_top σ r top htop hSr
  have hσb := sorted_zero_eq_bot σ c bot hbot hSc
  refine ⟨Fintype.card s - 1, U, ?_⟩
  obtain ⟨Q0, hQ0'⟩ := emptyRibbonPhysicalQ_preimage H hTop
  refine ⟨Q0.submatrix (strideWindow hjb) (strideWindow hjb), Rs, q, ?_, ?_, hq0, ?_,
    s, r, c, V, top, bot, σ, hm, hAV, hVA, hbot, htop, hcornerV, hσt, hσb, hUcon, hUr, hUc, ?_, ?_⟩
  · rw [← Matrix.submatrix_map, hQ0', ← e j hjb]
  · intro i
    apply positiveRawEmbedding.injective
    have h1 := physicalCoframe_coeff_pushforward hm σ r c top bot hσt hσb hbot U hUr hUc V hAV hVA
      hcorner' i
    change positiveRawEmbedding (algebraMap (markedCapLowerField ω.width) Kphys _) = _
    rw [h1]
    have h2 : positiveRawEmbedding ((algebraMap (markedCapLowerField ω.width) Kphys)
        (PowerSeries.coeff i.val Rs)) = f (ûL i) := by
      simp only [Rs, PowerSeries.coeff_mk, dif_pos i.isLt]
      exact (RingHom.comp_apply positiveRawEmbedding (algebraMap (markedCapLowerField ω.width) Kphys) _)
    rw [h2]
    simp only [ûL, map_sum, apply_ite f, map_zero, hfu]
    rfl
  · have hcl : HasClearedLiveMatrix (noTailTopEval ω.width) α (oneTailBand R ω.period.toNat ω.width j)
        (Tp.map (evalRingHom α)) := by
      refine hasClearedLiveMatrix_of_exact (noTailTopEval ω.width) α
        ((X - C α) • Bp + Tp) ?_ ?_
      · rw [hbd, hcornerV]
        ext a b
        simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
          map_mul]
        field_simp
      · ext a b
        simp [Matrix.map_apply]
    rw [hTpα] at hcl
    refine hasClearedLiveMatrix_of_positive α _ _ ?_
    rw [← Matrix.submatrix_map, hQ0', ← e j hjb]
    exact hcl
  · rw [← Matrix.submatrix_map, hQ0', ← e j hjb, hbandj, hGg]
    rfl
  · intro hTop' hjb'
    exact ⟨hrR, hcC, hrv, hcv⟩

end SkewRestorationBash
