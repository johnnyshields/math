/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowHead

/-!
# The cleared residue of a live window in the turned reading

The window analysis of a live window does not depend on the phase or on the direction: it needs
the grid cuts of the read diagram, the vacancy of its top seat, and the marked energy
decomposition of the window.  It is proved once for an abstract read diagram and then applied to
the turned read, which is the read of the rotated mate.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField rowPos colPos rowSet colSet)

local notation "Kphys" => PhysicalCoframeField

/-- The live-window cleared residue of a read diagram, from its cuts, vacancy and energy
decomposition.  TODO-COPIED from `liveWindowClearedMatrix'`. -/
theorem liveWindowClearedCore {ω : MarkedInner} {M N : ℕ} {H : Diagram}
    (hw : 0 < ω.width) (hwp : ω.width < ω.period.toNat) (hH : IsConnectedSkew H) (hNH : span H = N + 1)
    (hN : N + 1 = M * ω.period.toNat + ω.width)
    (cH : OrdinaryRibbonGridCuts H M ω.period.toNat ω.width)
    (hvacw : NoTailVacant H ω.width) (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    (α : markedCapLowerField ω.width) (Rr Ll : PowerSeries (markedCapLowerField ω.width))
    (hRr : PowerSeries.constantCoeff Rr = 1) (hLl : PowerSeries.constantCoeff Ll = 1)
    {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (Bj : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width))
    (hlcj : ∀ i, Bj i (Fin.last ω.width) = 0)
    (hEj : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j =
      Bj.map (noTailLowerEmbedding ω.width) -
        (noTailTopEval ω.width (X - C α))⁻¹ •
          (coframeTensor ω.width 1 (Rr * Ll)).map (noTailLowerEmbedding ω.width)) :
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
          (liveGauge ω.width (noTailLowerEmbedding ω.width)
            (liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
              (OneTailActualCap.ofCut H ω.width hcap).no_zero))
          (embeddedNegativeInverse r c V) := by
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
  -- the gauge over the lower field
  obtain ⟨h₀, hGl⟩ := ordinary_no_tail_gauge_lower R (by omega) hcap hvacw α
  let Glow := toeplitzGaugeUnit (ω.width + 1) h₀
  have hGl' : toeplitzGaugeUnit (ω.width + 1) hg =
      Units.map f.mapMatrix.toMonoidHom Glow := hGl
  obtain ⟨Nlow, u, v, hubot, hvtop, hfu, hfv, hNlow, hsplit⟩ := live_window_pole_split f Glow
    (toeplitzGaugeUnit (ω.width + 1) hg) hGl' r c A V hAV hVA top bot hcorner' Mlow hM
    (fun i => lo (r i) (c bot)) hacol (fun j => lo (r top) (c j)) harow
  let Bt := normalizedInverse Glow
    (embeddedNegativeInverse (rowsWithout r top) (colsWithout c bot) Nlow)
  let Tt := normalizedInverse Glow (embeddedNegativeInverse r c (Matrix.vecMulVec u v))
  have hbd : oneTailBand R ω.period.toNat ω.width j = Bt.map f + V bot top • Tt.map f := by
    rw [hbandj, hsplit]
  let χ := noTailTopEval ω.width (X - C α)
  let E := coframeTensor ω.width 1 (Rr * Ll)
  have c1 : oneTailBand R ω.period.toNat ω.width j 0 (Fin.last ω.width) = -V bot top := by
    have h := congrFun (congrFun hbandj 0) (Fin.last ω.width)
    rw [normalizedInverse_corner hg ω.width] at h
    rw [h]
    have h2 := embed_apply_flags r c V bot top
    rw [hbot, htop] at h2
    exact h2
  have c2 : oneTailBand R ω.period.toNat ω.width j 0 (Fin.last ω.width) =
      -(χ⁻¹ * f (E 0 (Fin.last ω.width))) := by
    have h := congrFun (congrFun hEj 0) (Fin.last ω.width)
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h
    rw [hlcj 0, map_zero, zero_sub] at h
    exact h
  have hx : V bot top = χ⁻¹ * f (E 0 (Fin.last ω.width)) := neg_inj.mp (c1.symm.trans c2)
  have hw0 : 0 < ω.width := hw
  have het : (noTailTopEval ω.width).comp (Polynomial.C :
      markedCapLowerField ω.width →+* (markedCapLowerField ω.width)[X]) =
      noTailLowerEmbedding ω.width := by
    ext x
    change positiveRawEmbedding (markedCapRawEval ω.width (Polynomial.C x)) =
      positiveRawEmbedding ((algebraMap (markedCapLowerField ω.width) PhysicalCoframeField) x)
    exact congrArg positiveRawEmbedding (Polynomial.aeval_C (physicalCoframeLetters ω.width) x)
  have hinj : Function.Injective (noTailTopEval ω.width) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw0)
  -- the source tensor has corner one
  have hR := hRr
  have hL := hLl
  have e1 : E 0 (Fin.last ω.width) = 1 := by
    show coframeTensor ω.width 1 (Rr * Ll) 0 (Fin.last ω.width) = 1
    simp [coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow, Fin.rev_last, hR, hL]
  have hxform : V bot top = χ⁻¹ := by rw [hx, e1, map_one, mul_one]
  -- the pole tensor as a coframe tensor
  obtain ⟨p, q, hp0, hq0, hpc, hTt⟩ := pole_tensor_coframe
    (a := noTailLowerGauge R.diagram ω.width α) h₀ r c u v bot top hbot htop hubot hvtop
  -- the cap gauge and the series identity
  let Acap := OneTailActualCap.ofCut H ω.width hcap
  let gres : (PowerSeries (markedCapLowerField ω.width))ˣ :=
    liveCapGaugeResidue α Acap.lowerInverse Acap.no_zero
  have hb : (fun k => PowerSeries.coeff k (gres : PowerSeries (markedCapLowerField ω.width))) 0
      = 1 := by
    have := noTailLowerGauge_eq_capGaugeResidue (D := H) Acap α 0 (Nat.succ_pos _)
    exact this.symm.trans h₀
  have hg0' : PowerSeries.constantCoeff (gres : PowerSeries (markedCapLowerField ω.width)) = 1 := by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hb
  have hGeq : toeplitzGaugeUnit (ω.width + 1) h₀ = toeplitzGaugeUnit (a := fun k => PowerSeries.coeff k
      (gres : PowerSeries (markedCapLowerField ω.width))) (ω.width + 1) hb :=
    Units.ext (toeplitz_noTailLowerGauge_eq_capGaugeResidue (D := H) Acap α)
  let ûL : Fin (ω.width + 1) → markedCapLowerField ω.width :=
    fun b => ∑ j, if c j = b then u j else 0
  let Rs : PowerSeries (markedCapLowerField ω.width) :=
    PowerSeries.mk fun k => if hk : k < ω.width + 1 then ûL ⟨k, hk⟩ else 0
  have hser : coframeColumn ω.width p = coframeColumn ω.width
      ((↑gres⁻¹ : PowerSeries (markedCapLowerField ω.width)) * Rs) := by
    funext i
    rw [coframeColumn, coframeColumn, hpc i, hGeq]
    exact (toeplitz_recip_mulVec_eq_coeff gres hg0' ûL i)
  have hTt' : Tt = -coframeTensor ω.width ((↑gres⁻¹ : PowerSeries (markedCapLowerField ω.width)) * Rs) q := by
    have : Tt = -coframeTensor ω.width p q := hTt
    rw [this]
    simp only [coframeTensor, hser]
  -- the beta diagram of the window flags
  have hm : Fintype.card s = (Fintype.card s - 1) + 1 :=
    (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.mpr ⟨bot⟩)).symm
  obtain ⟨hord, hle⟩ := window_order_of_positions H hTop s r c hrv hcv
  obtain ⟨σ, U, hUcon, hUr, hUc, hSr, hSc⟩ := liveWindowBeta_exists' hm r c V hVA top bot hbot htop
    hcorner' hord hle hw0
  have hσt := sorted_last_eq_top σ r top htop hSr
  have hσb := sorted_zero_eq_bot σ c bot hbot hSc
  refine ⟨Fintype.card s - 1, U, ?_⟩
  obtain ⟨Q0, hQ0'⟩ := emptyRibbonPhysicalQ_preimage H hTop
  have hGg : toeplitzGaugeUnit (ω.width + 1) h₀ =
      Units.map (powerSeriesToeplitz ω.width).toMonoidHom gres := by
    refine hGeq.trans (Units.ext ?_)
    rfl
  refine ⟨Q0.submatrix (strideWindow hjb) (strideWindow hjb), Rs, q, ?_, ?_, hq0, ?_,
    s, r, c, V, top, bot, σ, hm, hAV, hVA, hbot, htop, ?_, hσt, hσb, hUcon, hUr, hUc, ?_⟩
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
  · have hχ : χ ≠ 0 := by
      intro h0
      have h0' : noTailTopEval ω.width (X - C α) = 0 := h0
      exact Polynomial.X_sub_C_ne_zero α (hinj (by rw [h0', map_zero]))
    have hcl := hasClearedLiveMatrix_of_pole_split (noTailTopEval ω.width) α hχ Bt Tt 1
      (oneTailBand R ω.period.toNat ω.width j) (by
        rw [hbd, hxform, het]
        simp only [map_one, mul_one]
        rfl)
    rw [one_smul, hTt'] at hcl
    refine hasClearedLiveMatrix_of_positive α _ _ ?_
    rw [← Matrix.submatrix_map, hQ0', ← e j hjb]
    exact hcl
  · exact hxform
  · have hlg : liveGauge ω.width (noTailLowerEmbedding ω.width) gres =
        toeplitzGaugeUnit (ω.width + 1) hg := by
      rw [hGl']
      change Units.map f.mapMatrix.toMonoidHom (Units.map (powerSeriesToeplitz ω.width).toMonoidHom
        gres) = _
      rw [← hGg]
    rw [← Matrix.submatrix_map, hQ0', ← e j hjb, hbandj, hlg]



/-- The live-window cleared residue in the turned reading. -/
theorem liveWindowClearedMatrixTurned {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hD₂ : 2 ≤ D.card)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNF : span (ω.compose D) = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = span D * ω.period.toNat + ω.width)
    {α : markedCapLowerField ω.width} {g : (PowerSeries (markedCapLowerField ω.width))ˣ}
    {A : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) Kphys}
    (P : ConnectedMarkedPole (profileBetaDiagram (cellProfile ω.W).2) g α A)
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile ω.W).2)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (hcap : HasPhysicalSquareCutBefore (rotate H) (ω.width + 1)) :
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
          (liveGauge ω.width (noTailLowerEmbedding ω.width)
            (liveCapGaugeResidue α (OneTailActualCap.ofCut (rotate H) ω.width hcap).lowerInverse
              (OneTailActualCap.ofCut (rotate H) ω.width hcap).no_zero))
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
  obtain ⟨cH, cHr⟩ := ordinary_ribbon_mate_grid_cuts hF hH hWhole hspan hwp cf cfr
  obtain ⟨B, hQ, hr0, hlc, hup⟩ := ordinary_no_tail_original_marked_energy hω ha hp hph hD hI hD₂
    hH hWhole hNF hNH hN P hα
  obtain ⟨-, ⟨hvacw, -, -⟩⟩ := ordinary_no_tail_true_caps hω ha hp hph hD hH hWhole
  have hne : ¬ (j = 0 ∨ oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
      (Fin.last ω.width) = 0) := not_or.mpr ⟨by omega, hlive⟩
  have hEj := hQ true ⟨j, hjM⟩
  dsimp only at hEj
  rw [if_neg hne] at hEj
  have hR : PowerSeries.constantCoeff P.right = 1 := by
    apply (algebraMap (markedCapLowerField ω.width) Kphys).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using P.right_coeff 0
  have hL : PowerSeries.constantCoeff P.left = 1 := by
    apply (algebraMap (markedCapLowerField ω.width) Kphys).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using P.left_coeff 0
  exact liveWindowClearedCore (H := rotate H) hw hwp (isConnectedSkew_rotate hH)
    (span_rotate.trans hNH) hN cHr hvacw hcap α P.right P.left hR hL hj hjM hlive
    (B true ⟨j, hjM⟩) (hlc true ⟨j, hjM⟩) hEj

end SkewRestorationBash
