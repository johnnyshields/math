/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowMatchingFlags

/-!
# The cleared residue of a window at any pin

At any pin of the original grid, the cleared residue at the selected root of the window of a read
diagram is zero or the negative coframe tensor of two series with constant coefficient one.  A
window with a nonzero corner has its pole at its own Schur root; a window with a zero corner has
an inverse with polynomial entries in the top raw, so it is regular.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

local notation "Kphys" => PhysicalCoframeField

section Poly

variable {w : ℕ}
local notation "Low" => markedCapLowerField w

/-- The embedded inverse commutes with ring homomorphisms. -/
theorem embed_map_ring {ι I C R S : Type*} [DecidableEq ι] [Fintype ι] [Fintype I] [Fintype C]
    [DecidableEq I] [DecidableEq C] [CommRing R] [CommRing S] (f : R →+* S)
    (rows : I ↪ ι) (cols : C ↪ ι) (B : Matrix C I R) :
    (embeddedNegativeInverse rows cols B).map f = embeddedNegativeInverse rows cols (B.map f) := by
  ext a b
  rw [Matrix.map_apply, embed_apply, embed_apply, map_neg, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : cols j = a <;> by_cases h2 : rows i = b <;> simp [h1, h2, Matrix.map_apply]

/-- Away from the top corner every entry of the affine head is a lower-field constant. -/
theorem affine_entry_const (a : ℕ → Low) (i j : Fin (w + 1))
    (h : ¬ (i = Fin.last w ∧ j = 0)) :
    affineHeadRaw w a i j = C (Shields.toeplitzLower a (w + 1) i j) := by
  have hi := i.isLt
  simp only [affineHeadRaw, Shields.toeplitzLower_apply]
  by_cases hij : j.val ≤ i.val
  · have hne : i.val - j.val ≠ w := by
      intro h'
      apply h
      constructor
      · exact Fin.ext (by rw [Fin.val_last]; omega)
      · exact Fin.ext (by rw [Fin.val_zero]; omega)
    simp [hij, hne]
  · simp [hij]

end Poly

/-- A window inverse with vanishing corner has polynomial entries in the top raw. -/
theorem polyInverse_of_corner_zero {w : ℕ} {s : Type*} [Fintype s] [DecidableEq s]
    (r c : s ↪ Fin (w + 1)) (V : Matrix s s CohField)
    (hAV : (physicalRawMatrix (w + 1)).submatrix r c * V = 1)
    (hz : ∀ top bot, r top = Fin.last w → c bot = 0 → V bot top = 0) :
    ∃ Vp : Matrix s s (markedCapLowerField w)[X], Vp.map (noTailTopEval w) = V := by
  classical
  let e := noTailTopEval w
  let a := livePhysicalLowerLetters w
  let AX : Matrix s s (markedCapLowerField w)[X] := (affineHeadRaw w a).submatrix r c
  let ML : Matrix s s (markedCapLowerField w) := (Shields.toeplitzLower a (w + 1)).submatrix r c
  have het : e.comp (Polynomial.C : markedCapLowerField w →+* (markedCapLowerField w)[X]) =
      noTailLowerEmbedding w := by
    ext x
    change positiveRawEmbedding (markedCapRawEval w (Polynomial.C x)) =
      positiveRawEmbedding ((algebraMap (markedCapLowerField w) PhysicalCoframeField) x)
    exact congrArg positiveRawEmbedding (Polynomial.aeval_C (physicalCoframeLetters w) x)
  have hC : ∀ x, e (C x) = noTailLowerEmbedding w x := fun x => RingHom.congr_fun het x
  have hA : AX.map e = (physicalRawMatrix (w + 1)).submatrix r c := by
    ext i j
    have h := congrFun (congrFun (no_tail_full_eval w) (r i)) (c j)
    simpa [AX, Matrix.map_apply] using h
  set Asub := (physicalRawMatrix (w + 1)).submatrix r c with hAs
  have hdetA : IsUnit Asub.det := Matrix.isUnit_det_of_right_inverse hAV
  have hdet_ne : Asub.det ≠ 0 := hdetA.ne_zero
  have hVinv : V = (Asub.det)⁻¹ • Matrix.adjugate Asub := by
    have h1 : Asub⁻¹ = V := Matrix.inv_eq_right_inv hAV
    rw [← h1, Matrix.inv_def, Ring.inverse_eq_inv']
  have hdetX : Asub.det = e AX.det := by
    rw [← hA]
    exact (RingHom.map_det e AX).symm
  have hadj : Matrix.adjugate Asub = (Matrix.adjugate AX).map e := by
    rw [← hA]
    exact (RingHom.map_adjugate e AX).symm
  have hconst : ∃ d0 : markedCapLowerField w, AX.det = C d0 := by
    by_cases hfl : ∃ top bot, r top = Fin.last w ∧ c bot = 0
    · obtain ⟨top, bot, htop, hbot⟩ := hfl
      have hrow : ∀ i j, i ≠ top → AX i j = C (ML i j) := fun i j hi =>
        affine_entry_const a (r i) (c j) (fun h => hi (r.injective (h.1.trans htop.symm)))
      have hadjc : ∀ j, Matrix.adjugate AX j top =
          C (Matrix.det (Matrix.updateRow ML top (Pi.single j 1))) := by
        intro j
        rw [Matrix.adjugate_apply]
        have h : Matrix.updateRow AX top (Pi.single j 1) =
            (C : markedCapLowerField w →+* (markedCapLowerField w)[X]).mapMatrix
              (Matrix.updateRow ML top (Pi.single j 1)) := by
          ext x y
          by_cases hx : x = top
          · subst hx
            by_cases hy : y = j <;> simp [Matrix.updateRow_self, Pi.single_apply, hy]
          · rw [Matrix.updateRow_ne hx, RingHom.mapMatrix_apply, Matrix.map_apply,
              Matrix.updateRow_ne hx, hrow x y hx]
        rw [h]
        exact (RingHom.map_det C _).symm
      have hlap := Matrix.det_eq_sum_mul_adjugate_row AX top
      have hmbot : Matrix.det (Matrix.updateRow ML top (Pi.single bot 1)) = 0 := by
        have h1 := hz top bot htop hbot
        rw [hVinv, Matrix.smul_apply, hadj, Matrix.map_apply, hadjc bot, hC, smul_eq_mul] at h1
        rcases mul_eq_zero.mp h1 with h | h
        · exact absurd (inv_eq_zero.mp h) hdet_ne
        · exact (noTailLowerEmbedding w).injective (by rw [h, map_zero])
      refine ⟨∑ j, ML top j * Matrix.det (Matrix.updateRow ML top (Pi.single j 1)), ?_⟩
      rw [hlap, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hadjc j]
      by_cases hj : j = bot
      · subst hj; rw [hmbot]; simp
      · have : AX top j = C (ML top j) :=
          affine_entry_const a (r top) (c j) (fun h => hj (c.injective (h.2.trans hbot.symm)))
        rw [this, map_mul]
    · push_neg at hfl
      have hall : ∀ i j, AX i j = C (ML i j) := fun i j =>
        affine_entry_const a (r i) (c j) (fun h => hfl i j h.1 h.2)
      refine ⟨Matrix.det ML, ?_⟩
      have : AX = (C : markedCapLowerField w →+* (markedCapLowerField w)[X]).mapMatrix ML := by
        ext i j; simp [hall]
      rw [this, ← RingHom.map_det]
  obtain ⟨d0, hd0⟩ := hconst
  have hd0ne : d0 ≠ 0 := by
    intro h
    apply hdet_ne
    rw [hdetX, hd0, h, map_zero, map_zero]
  refine ⟨C (d0⁻¹) • Matrix.adjugate AX, ?_⟩
  rw [hVinv, hadj, hdetX, hd0, hC]
  ext i j
  have h3 : noTailTopEval w (C d0⁻¹) = ((noTailLowerEmbedding w) d0)⁻¹ := by
    rw [← map_inv₀]; exact hC _
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  rw [h3]

set_option maxHeartbeats 1600000 in
-- The window data, the regular gauge and the two cases are assembled in one proof.
/-- **The cleared residue of a window at any pin.**  It is zero, or the negative coframe tensor of
two series with constant coefficient one.  TODO-COPIED window data from `liveWindowPoleData`. -/
theorem bandResidueDichotomy {ω : MarkedInner} {M N : ℕ} {H : Diagram}
    (hw : 0 < ω.width) (hwp : ω.width < ω.period.toNat) (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (hN : N + 1 = M * ω.period.toNat + ω.width)
    (cH : OrdinaryRibbonGridCuts H M ω.period.toNat ω.width)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (Q : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j) :
    ∃ V : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width),
      HasClearedLiveMatrix (markedCapRawEval ω.width) α Q V ∧
      (V = 0 ∨ ∃ u v : PowerSeries (markedCapLowerField ω.width),
        PowerSeries.constantCoeff u = 1 ∧ PowerSeries.constantCoeff v = 1 ∧
          V = -coframeTensor ω.width u v) := by
  have het : (noTailTopEval ω.width).comp (Polynomial.C :
      markedCapLowerField ω.width →+* (markedCapLowerField ω.width)[X]) =
      noTailLowerEmbedding ω.width := by
    ext x
    change positiveRawEmbedding (markedCapRawEval ω.width (Polynomial.C x)) =
      positiveRawEmbedding ((algebraMap (markedCapLowerField ω.width) PhysicalCoframeField) x)
    exact congrArg positiveRawEmbedding (Polynomial.aeval_C (physicalCoframeLetters ω.width) x)
  have hinj : Function.Injective (noTailTopEval ω.width) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  by_cases hz : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) = 0
  · -- a zero corner: the inverse is polynomial in the top raw, so the window is regular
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
    have hzero : ∀ top bot, r top = Fin.last ω.width → c bot = 0 → V bot top = 0 := by
      intro top bot htop hbot
      have h := congrFun (congrFun hbandj 0) (Fin.last ω.width)
      rw [normalizedInverse_corner hg ω.width] at h
      have h2 := embed_apply_flags r c V bot top
      rw [hbot, htop] at h2
      have h3 : embeddedNegativeInverse r c V 0 (Fin.last ω.width) = 0 := h.symm.trans hz
      rw [h2] at h3
      exact neg_eq_zero.mp h3
    obtain ⟨Vp, hVp⟩ := polyInverse_of_corner_zero r c V hAV hzero
    have hbandp : oneTailBand R ω.period.toNat ω.width j =
        (normalizedInverse Gh (embeddedNegativeInverse r c Vp)).map (noTailTopEval ω.width) := by
      rw [hbandj, hGg, ← hVp, ← embed_map_ring, normalizedInverse_map_ring]
    refine ⟨0, ?_, Or.inl rfl⟩
    apply hasClearedLiveMatrix_of_positive α Q 0
    rw [hQ]
    refine hasClearedLiveMatrix_of_exact (noTailTopEval ω.width) α
      ((X - C α) • normalizedInverse Gh (embeddedNegativeInverse r c Vp)) ?_ ?_
    · rw [hbandp]
      ext a b
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    · ext a b
      simp [Matrix.map_apply]
  · -- a nonzero corner: the pole is at the Schur root
    obtain ⟨αV, Bp, Tp, hband, hcorner⟩ := liveWindowPoleData hw hwp hH hNH hN cH hcap hj hjM hz
    have hχV : noTailTopEval ω.width (X - C αV) ≠ 0 := by
      intro h0
      exact Polynomial.X_sub_C_ne_zero αV (hinj (by rw [h0, map_zero]))
    by_cases hαV : αV = α
    · subst hαV
      obtain ⟨m, U, Qw, Rs, q, hQw, hcoef, hq0, hcl, -⟩ :=
        liveWindowClearedRegular' hw hwp hH hNH hN cH hcap αV hj hjM hcorner
      have hQQ : Qw = Q := Matrix.map_injective positiveRawEmbedding.injective (hQw.trans hQ.symm)
      rw [hQQ] at hcl
      have hG0 := liveCapGaugeResidue_const (OneTailActualCap.ofCut H ω.width hcap) αV
      set G : (PowerSeries (markedCapLowerField ω.width))ˣ :=
        liveCapGaugeResidue αV (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
          (OneTailActualCap.ofCut H ω.width hcap).no_zero with hG
      have hGi0 : PowerSeries.constantCoeff (↑G⁻¹ : PowerSeries (markedCapLowerField ω.width)) = 1 := by
        have h := congrArg PowerSeries.constantCoeff (Units.inv_mul G)
        rw [map_mul, hG0, mul_one, map_one] at h
        exact h
      have hRs0 : PowerSeries.constantCoeff Rs = 1 := by
        apply (algebraMap (markedCapLowerField ω.width) PhysicalCoframeField).injective
        simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          physicalCoframe_coeff_zero, map_one] using hcoef 0
      refine ⟨_, hcl, Or.inr ⟨(↑G⁻¹ : PowerSeries (markedCapLowerField ω.width)) * Rs, q, ?_, hq0, rfl⟩⟩
      rw [map_mul, hGi0, hRs0, one_mul]
    · refine ⟨0, ?_, Or.inl rfl⟩
      apply hasClearedLiveMatrix_of_positive α Q 0
      rw [hQ]
      refine ⟨(X - C α) • ((X - C αV) • Bp + Tp), X - C αV, ?_, ?_, ?_⟩
      · simp only [eval_sub, eval_X, eval_C]
        exact sub_ne_zero.mpr (Ne.symm hαV)
      · rw [hband]
        ext a b
        simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
          map_mul]
        field_simp
      · ext a b
        simp [Matrix.map_apply]

/-- The residue dichotomy of the forward window of the mate. -/
theorem bandResidueDichotomyOneTail {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    (Q : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j) :
    ∃ V : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width),
      HasClearedLiveMatrix (markedCapRawEval ω.width) α Q V ∧
      (V = 0 ∨ ∃ u v : PowerSeries (markedCapLowerField ω.width),
        PowerSeries.constantCoeff u = 1 ∧ PowerSeries.constantCoeff v = 1 ∧
          V = -coframeTensor ω.width u v) := by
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
  exact bandResidueDichotomy hw hwp hH hNH hN cH hcap α hj hjM Q hQ

/-- The residue dichotomy of the turned window of the mate. -/
theorem bandResidueDichotomyOneTailTurned {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore (rotate H) (ω.width + 1))
    (Q : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j) :
    ∃ V : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width),
      HasClearedLiveMatrix (markedCapRawEval ω.width) α Q V ∧
      (V = 0 ∨ ∃ u v : PowerSeries (markedCapLowerField ω.width),
        PowerSeries.constantCoeff u = 1 ∧ PowerSeries.constantCoeff v = 1 ∧
          V = -coframeTensor ω.width u v) := by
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
  exact bandResidueDichotomy (H := rotate H) hw hwp (isConnectedSkew_rotate hH)
    (span_rotate.trans hNH) hN cHr hcap α hj hjM Q hQ

end SkewRestorationBash
