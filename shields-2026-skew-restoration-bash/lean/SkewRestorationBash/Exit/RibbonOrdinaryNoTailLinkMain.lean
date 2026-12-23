/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkPole
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkOne

/-!
# The live-window link

At a live window, the window inverse is the conjugated minor inverse plus a pole multiple of a
lower-field tensor.  The energy theorem's regular part is therefore the conjugated minor
inverse, whose upper triangle is that of the first window.  Recognition of the minor's flags
returns the interior words of the first window.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField rowPos colPos rowSet colSet)

local notation "Kphys" => PhysicalCoframeField

/-- A simple pole at an injective evaluation determines its regular part. -/
theorem link_pole_unique {L K : Type*} [Field L] [Field K] (e : L[X] →+* K)
    (he : Function.Injective e) (α : L) {w : ℕ}
    {A B A' B' : Matrix (Fin (w + 1)) (Fin (w + 1)) L}
    (h : A.map (e.comp (C : L →+* L[X])) + (e (X - C α))⁻¹ • B.map (e.comp (C : L →+* L[X])) =
      A'.map (e.comp (C : L →+* L[X])) + (e (X - C α))⁻¹ • B'.map (e.comp (C : L →+* L[X]))) :
    A = A' := by
  have hx : e (X - C α) ≠ 0 := (map_ne_zero_iff e he).mpr (Polynomial.X_sub_C_ne_zero α)
  ext i j
  have h1 := congrFun (congrFun h i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at h1
  have h2 : e ((X - C α) * C (A i j) + C (B i j)) = e ((X - C α) * C (A' i j) + C (B' i j)) := by
    simp only [map_add, map_mul, RingHom.comp_apply] at h1 ⊢
    have := congrArg (fun y => e (X - C α) * y) h1
    simp only [mul_add] at this
    rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul] at this
    rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul] at this
    exact this
  have h3 := congrArg (fun q : L[X] => q.coeff 1) (he h2)
  simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul] using h3

private theorem link_bit_eq {u v : ℤ} (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1)
    (h : u = 1 ↔ v = 1) : u = v := by
  rcases hu with h0 | h1
  · rcases hv with hz | h1
    · exact h0.trans hz.symm
    · have := h.mpr h1
      omega
  · exact h1.trans (h.mp h1).symm

/-- The live-window link at an arbitrary live window. -/
theorem ribbon_hh_no_tail_live_window_link {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hD₂ : 2 ≤ D.card) (hrow : ¬ IsRowDiagram D)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNF : span (ω.compose D) = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = span D * ω.period.toNat + ω.width)
    {α : markedCapLowerField ω.width} {g : (PowerSeries (markedCapLowerField ω.width))ˣ}
    {A : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) Kphys}
    (P : ConnectedMarkedPole (profileBetaDiagram (cellProfile ω.W).2) g α A)
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile ω.W).2)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0) :
    ∀ r : ℕ, 0 < r → r < ω.width →
      Xw H ((j * ω.period.toNat + r : ℕ) : ℤ) = Xw H (r : ℤ) ∧
        Yw H ((j * ω.period.toNat + r : ℕ) : ℤ) = Yw H (r : ℤ) := by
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
  have hp₀ : 0 < ω.period.toNat := by omega
  have hM : 2 ≤ span D := two_le_span_of_two_le_card hD hD₂
  obtain ⟨cH, cHr⟩ := ordinary_ribbon_mate_grid_cuts hF hH hWhole hspan hwp cf cfr
  obtain ⟨B, hQ, hr0, hlc, hup⟩ := ordinary_no_tail_original_marked_energy hω ha hp hph hD hI hD₂
    hH hWhole hNF hNH hN P hα
  have hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hH).symm.trans (by exact_mod_cast hNH)
  have hjb : j * ω.period.toNat + (ω.width + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right ω.period.toNat (Nat.succ_le_of_lt hjM)
    rw [Nat.succ_mul] at this; omega
  have h0b : 0 * ω.period.toNat + (ω.width + 1) ≤ N + 1 := by omega
  have hcutL : HasPhysicalSquareCutBefore H (j * ω.period.toNat) := cH.1 j hj hjM.le
  have hcutR : HasPhysicalSquareCutBefore H (j * ω.period.toNat + (ω.width + 1)) := by
    rw [← Nat.add_assoc]; exact cH.2 j hjM
  obtain ⟨⟨hvacw, hcapw, hcapw1⟩, -⟩ := ordinary_no_tail_true_caps hω ha hp hph hD hH hWhole
  have hcut0 : HasPhysicalSquareCutBefore H 0 := by
    intro i; exact ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  have hcut0' : HasPhysicalSquareCutBefore H (0 * ω.period.toNat + (ω.width + 1)) := by
    rw [Nat.zero_mul, Nat.zero_add]; exact hcapw1
  have hcut0'' : HasPhysicalSquareCutBefore H (0 * ω.period.toNat) := by
    rw [Nat.zero_mul]; exact hcut0
  obtain ⟨hg, s, r, c, V, hAV, hVA, hrR, hcC, hQj⟩ := link_window_data H hTop hjb hcutL hcutR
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
  obtain ⟨h₀, hGl⟩ := ordinary_no_tail_gauge_lower R (by omega) hcapw1 hvacw α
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
  -- the energy decomposition of the same window
  have hne : ¬ (j = 0 ∨ oneTailBand R ω.period.toNat ω.width j 0 (Fin.last ω.width) = 0) :=
    not_or.mpr ⟨by omega, hlive⟩
  have hEj := hQ false ⟨j, hjM⟩
  dsimp only at hEj
  rw [if_neg hne] at hEj
  let χ := noTailTopEval ω.width (X - C α)
  let E := coframeTensor ω.width 1 (P.right * P.left)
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
    rw [hlc false ⟨j, hjM⟩ 0, map_zero, zero_sub] at h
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
  have L1 : (B false ⟨j, hjM⟩).map f + χ⁻¹ • (-E).map f =
      oneTailBand R ω.period.toNat ω.width j := by
    rw [hEj]; ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
      Matrix.map_apply, smul_eq_mul, map_neg]
    ring
  have R1 : Bt.map f + χ⁻¹ • ((E 0 (Fin.last ω.width)) • Tt).map f =
      oneTailBand R ω.period.toNat ω.width j := by
    rw [hbd, hx]; ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]
    ring
  have hz : (0 : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width)).map f
      = 0 := by ext; simp
  have key : B false ⟨j, hjM⟩ = Bt := by
    refine link_pole_unique (noTailTopEval ω.width) hinj α
      (A := B false ⟨j, hjM⟩) (B := -E) (A' := Bt)
      (B' := (E 0 (Fin.last ω.width)) • Tt) ?_
    rw [het]
    exact L1.trans R1.symm
  -- the first window
  have hne0 : (0 : ℕ) = 0 ∨ oneTailBand R ω.period.toNat ω.width 0 (Fin.last ω.width) = 0 :=
    Or.inl rfl
  have hE0 := hQ false ⟨0, by omega⟩
  dsimp only at hE0
  rw [if_pos (Or.inl rfl)] at hE0
  have hband0' : ∀ i k : Fin (ω.width + 1),
      oneTailBand R ω.period.toNat ω.width 0 i k = f (B false ⟨0, by omega⟩ i k) := by
    intro i k
    have h := congrFun (congrFun hE0 i) k
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.zero_apply, map_zero,
      smul_eq_mul, mul_zero, sub_zero] at h
    exact h
  have hupper : ∀ i k : Fin (ω.width + 1), i ≤ k →
      normalizedInverse (toeplitzGaugeUnit (ω.width + 1) hg)
          (embeddedNegativeInverse (rowsWithout r top) (colsWithout c bot)
            (minorInverse V top bot)) i k =
        normalizedInverse (toeplitzGaugeUnit (ω.width + 1) hg)
          (embeddedNegativeInverse r0 c0 V0) i k := by
    intro i k hik
    rw [← hband0, ← hNlow, ← live_cap_embedded_map, hGl', normalizedInverse_map]
    simp only [Matrix.map_apply]
    rw [hband0' i k]
    show f (Bt i k) = f (B false ⟨0, by omega⟩ i k)
    rw [← congrFun (congrFun key i) k, hup false ⟨j, hjM⟩ i k hik]
  have hLow : (physicalRawMatrix (ω.width + 1)).IsLowerTriangular := by
    intro i j hij
    rw [physicalRawMatrix, Shields.toeplitzLower_apply,
      ite_eq_right (not_le.mpr (show i.val < j.val from hij))]
  have hGlow : (↑(toeplitzGaugeUnit (ω.width + 1) hg) : Matrix (Fin (ω.width + 1))
      (Fin (ω.width + 1)) CohField).IsLowerTriangular := by
    intro i j hij
    change Shields.toeplitzLower _ (ω.width + 1) i j = 0
    rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show i.val < j.val from hij))]
  obtain ⟨hRr, hCc, -⟩ := upper_recognition (rowsWithout r top) (colsWithout c bot) r0 c0
    (physicalRawMatrix (ω.width + 1)) hLow (minorInverse V top bot) V0 hMN hNM hAV0 hVA0
    (toeplitzGaugeUnit (ω.width + 1) hg) (toeplitzGaugeUnit (ω.width + 1) hg) hGlow hGlow hupper
  intro x hx0 hxw
  let xf : Fin (ω.width + 1) := ⟨x, by omega⟩
  have hspH : (span H : ℤ) = ((N + 1 : ℕ) : ℤ) := by exact_mod_cast hNH
  have pos1 : 0 < (strideWindow hjb xf).val := by
    change 0 < j * ω.period.toNat + x
    omega
  have pos0 : 0 < (strideWindow h0b xf).val := by
    change 0 < 0 * ω.period.toNat + x
    omega
  have hxne : xf ≠ Fin.last ω.width := fun h => by
    have := congrArg Fin.val h
    change x = ω.width at this
    omega
  have hxne0 : xf ≠ 0 := fun h => by
    have := congrArg Fin.val h
    change x = 0 at this
    omega
  have hjx : ((strideWindow hjb xf).val : ℤ) = ((j * ω.period.toNat + x : ℕ) : ℤ) := rfl
  have h0x : ((strideWindow h0b xf).val : ℤ) = (x : ℤ) := by
    change ((0 * ω.period.toNat + x : ℕ) : ℤ) = _
    simp
  have bit1 := Xw_bit hH (k := ((strideWindow hjb xf).val : ℤ)) (by positivity)
    (by rw [hspH]; have := (strideWindow hjb xf).isLt; exact_mod_cast this.le)
  have bit0 := Xw_bit hH (k := ((strideWindow h0b xf).val : ℤ)) (by positivity)
    (by rw [hspH]; have := (strideWindow h0b xf).isLt; exact_mod_cast this.le)
  have bity1 := Yw_bit hH (k := ((strideWindow hjb xf).val : ℤ)) (by positivity)
    (by rw [hspH]; have := (strideWindow hjb xf).isLt; exact_mod_cast this.le)
  have bity0 := Yw_bit hH (k := ((strideWindow h0b xf).val : ℤ)) (by positivity)
    (by rw [hspH]; have := (strideWindow h0b xf).isLt; exact_mod_cast this.le)
  have hxr := rib_xw_eq_one_iff H hH hTop (strideWindow hjb xf) pos1
  have hxr0 := rib_xw_eq_one_iff H hH hTop (strideWindow h0b xf) pos0
  have hyc := rib_yw_eq_one_iff H hH hTop (strideWindow hjb xf) pos1
  have hyc0 := rib_yw_eq_one_iff H hH hTop (strideWindow h0b xf) pos0
  rw [h0x] at bit0 bity0 hxr0 hyc0
  constructor
  · refine link_bit_eq (by rw [← hjx]; exact bit1) bit0 ?_
    rw [← hjx, ← hxr, ← hxr0, ← hrR, ← hrR0]
    rw [← hRr]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨⟨i, fun h => hxne ?_⟩, hi⟩
      rw [← hi, h, htop]
    · rintro ⟨i, hi⟩
      exact ⟨i.1, hi⟩
  · refine link_bit_eq (by rw [← hjx]; exact bity1) bity0 ?_
    rw [← hjx, ← hyc, ← hyc0, ← hcC, ← hcC0]
    rw [← hCc]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨⟨i, fun h => hxne0 ?_⟩, hi⟩
      rw [← hi, h, hbot]
    · rintro ⟨i, hi⟩
      exact ⟨i.1, hi⟩

end SkewRestorationBash
