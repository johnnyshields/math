/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedCapCuts
import SkewRestorationBash.Exit.OneTailFirstRowResidue
import SkewRestorationBash.Exit.OneTailFrameCorner
import SkewRestorationBash.Exit.OneTailSourceBoundary

/-!
# The source first rows of the all-east mixed (c) source, longer last component

When the last square component of the forward first cap is strictly longer than that of the turned
first cap (\(c_f<c_t\); `subsec:two-mixed-tails-e51`: "the unique larger prime when \(A<B\)"), with
\(d=w-c_f\):

* the forward increment \(X_1-X_0\) is \(e_0\otimes r\) with \(r_b=0\) for \(b>d\) and \(r_d=0\);
* the turned increment \(Y_1-Y_0\) is \(e_0\otimes y\) with \(y_b=0\) for \(b>d\);
* both cap windows have zero first row;
* the turned first-row entry at \(d\) is the corner \((c_f,w)\) of the forward cap window.

So the forward source carries no pole of the prime at its first-row corner and the turned source
carries the cap corner: the owner is the turned reading of the first interior site.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **Source first-row data, forward cap longer.** -/
theorem mixed_source_owner_data {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : cf.val < ct.val) :
    ∃ r y : Fin (χ.ω.width + 1) → CohField,
      (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (1 * χ.ω.period.toNat) χ.ω.width -
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (0 * χ.ω.period.toNat) χ.ω.width =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) r) ∧
      (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (1 * χ.ω.period.toNat) χ.ω.width -
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (0 * χ.ω.period.toNat) χ.ω.width =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y) ∧
      (∀ b, padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0) ∧
      (∀ b, padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0) ∧
      (∀ b : Fin (χ.ω.width + 1), χ.ω.width - cf.val < b.val → r b = 0) ∧
      (∀ b : Fin (χ.ω.width + 1), χ.ω.width - cf.val < b.val → y b = 0) ∧
      (∀ b : Fin (χ.ω.width + 1), b.val = χ.ω.width - cf.val → r b = 0) := by
  classical
  revert hcut hcutr cf ct hcf hct htf hst hlt
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  intro hcut hcutr cf ct hcf hct htf hst hlt
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, -, -⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hF rfl
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hfitN : ∀ i, i < M → i * p + (w + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hct1 := ct.isLt
  have hcf1 := cf.isLt
  have hcf0 := hcf.pos
  have hct0 := hct.pos
  -- the cuts
  have h1 := mixed_c_turned_cut_of_cap hχ hW hc hI hph hF hNF hFTop hGr hAE hcutr hct hst
  have h2 := mixed_c_forward_cut_of_cap hχ hW hc hI hph ht0 hF hNF hFTop hAE hcut hcf htf
  have h2' := mixed_c_turned_split_of_forward hχ hW hc hI hph hF hNF hFTop hAE
    (L₂ := cf.val) (by omega) h2
  -- the first rows
  obtain ⟨r, hr, hr0⟩ := mixed_c_source_first_row_support hχ hW hc hI hph hF hFTop hN hwp
    (by omega) cF (j := 1) (by omega) (by omega) (hAE 1 (by omega) (by omega))
    (L := w + 1 - ct.val) (by omega) h1
  have hFs : span F₀ = M * p + w := hFspan
  obtain ⟨y, hy, hy0⟩ := mixed_c_source_turned_first_row_support hχ hW hc hI hph hF hGr hN hwp
    (by omega) cFr (k := 1) (by omega) (by omega)
    (by simpa using hAE (M - 1) (by omega) (by omega)) (L := w + 1 - cf.val) (by omega) h2'
  have hread : ∀ b : Bool, (oneTailOriginalRead F₀ hF hNF b) =
      (if b then (⟨rotate F₀, hGr⟩ : NoTailRead N) else ⟨F₀, hFTop⟩) := by
    intro b; cases b <;> rfl
  have hXband : ∀ j, j < M → padWin (padSource (cellProfile F₀).2 hFTop false) (j * p) w =
      oneTailBand (⟨F₀, hFTop⟩ : NoTailRead N) p w j := by
    intro j hj
    have := padWin_eq_band_false hF hNF hFTop (hfitN j hj)
    rw [hread false] at this
    exact this
  have hYband : ∀ j, j < M → padWin (padSource (cellProfile F₀).2 hFTop true) (j * p) w =
      oneTailBand (⟨rotate F₀, hGr⟩ : NoTailRead N) p w j := by
    intro j hj
    have := padWin_eq_band_true hF hNF hFTop (hfitN j hj)
    rw [hread true] at this
    exact this
  have hMp : p ≤ M * p := Nat.le_mul_of_pos_left _ (by omega)
  have hf0 := window_zero_first_row (⟨F₀, hFTop⟩ : NoTailRead N)
    (show 0 + (w + 1) ≤ N + 1 by omega) (by simpa using cF.2 0 (by omega))
  have ht0' := window_zero_first_row (⟨rotate F₀, hGr⟩ : NoTailRead N)
    (show 0 + (w + 1) ≤ N + 1 by omega) (by simpa using cFr.2 0 (by omega))
  refine ⟨r, y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hXband 1 (by omega), hXband 0 (by omega)]; exact hr
  · rw [hYband 1 (by omega), hYband 0 (by omega)]; exact hy
  · intro b
    rw [hXband 0 (by omega)]
    have e : oneTailBand (⟨F₀, hFTop⟩ : NoTailRead N) p w 0 = noTailWindow ⟨F₀, hFTop⟩ 0 (w + 1) := by
      simp [oneTailBand]
    rw [e]; exact hf0 b
  · intro b
    rw [hYband 0 (by omega)]
    have e : oneTailBand (⟨rotate F₀, hGr⟩ : NoTailRead N) p w 0 =
        noTailWindow ⟨rotate F₀, hGr⟩ 0 (w + 1) := by
      simp [oneTailBand]
    rw [e]; exact ht0' b
  · intro b hb; exact hr0 b (by change w + 1 - ct.val ≤ b.val; omega)
  · intro b hb; exact hy0 b (by change w + 1 - cf.val ≤ b.val; omega)
  · intro b hb; exact hr0 b (by change w + 1 - ct.val ≤ b.val; omega)

/-- **The turned first-row entry at \(d\) is the forward cap corner.**  With \(c_f>0\) the start of
the last square component of the forward cap, the entry \((0,w-c_f)\) of the turned window at the
first interior site is the corner \((c_f,w)\) of the forward cap window. -/
theorem mixed_turned_corner {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (r : Fin (χ.ω.width + 1) → CohField)
    (hrS : padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (1 * χ.ω.period.toNat) χ.ω.width -
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (0 * χ.ω.period.toNat) χ.ω.width =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) r)
    (hrsupp : ∀ b : Fin (χ.ω.width + 1), χ.ω.width - cf.val < b.val → r b = 0) :
    ∀ j a : Fin (χ.ω.width + 1), j.val = χ.ω.width - cf.val → a = cf →
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (1 * χ.ω.period.toNat) χ.ω.width 0 j =
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (0 * χ.ω.period.toNat) χ.ω.width a (Fin.last χ.ω.width) := by
  classical
  revert hcut hcutr cf hcf r hrS hrsupp
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  intro hcut hcutr cf hcf r hrS hrsupp
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, -, -⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hF rfl
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hfit : ∀ i, i ≤ M → i * p + (w + 1) ≤ N + 1 + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p hi
    omega
  have hfitN : ∀ i, i < M → i * p + (w + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hcf1 := cf.isLt
  have hcf0 := hcf.pos
  let G := (cellProfile F₀).2
  have hGr' : G.rotate.xi 0 = ((N + 1 : ℕ) : ℤ) := (profile_rotate_top G).trans hFTop
  let Qf := padSource G hFTop false
  let Qt := padSource G hFTop true
  let g := gridCoframeUnit (paddedWholeCoframeCap G hFTop)
  let g' := gridCoframeUnit (paddedWholeCoframeCap G.rotate hGr')
  let X (j : ℕ) := padWin Qf (j * p) w
  let Y (j : ℕ) := padWin Qt (j * p) w
  have hdual : ∀ j, j ≤ M → ordinaryCapFrameTurn g' g (X j) = Y (M - j) := by
    intro j hj
    have h := grid_window_duality hF hN hj hFTop cF cFr (hfit j hj) (hfit (M - j) (Nat.sub_le _ _))
    change ordinaryCapFrameTurn g' g (padWin Qf (j * p) w) = padWin Qt ((M - j) * p) w
    rw [padWin_eq _ (hfit j hj), padWin_eq _ (hfit (M - j) (Nat.sub_le _ _))]
    exact h
  have hbitC : ordinarySourceLiveBit χ.D ((M - 1 : ℕ) : ℤ) = ordinarySourceLiveBit χ.D ((1 : ℕ) : ℤ) := by
    rw [hAE (M - 1) (by omega) (by omega), hAE 1 (by omega) (by omega)]
  have hread : (oneTailOriginalRead F₀ hF hNF false) = (⟨F₀, hFTop⟩ : NoTailRead N) := rfl
  have hXband : ∀ j, j < M → X j = oneTailBand (⟨F₀, hFTop⟩ : NoTailRead N) p w j := by
    intro j hj
    have := padWin_eq_band_false hF hNF hFTop (hfitN j hj)
    rw [hread] at this
    exact this
  have hX1 : X (M - 1) = X 1 := by
    rw [hXband (M - 1) (by omega), hXband 1 (by omega)]
    have := mixed_c_source_band_eq_of_bits hχ hW hc hI hph hF hNF hN cF (j := M - 1) (j' := 1)
      (by omega) (by omega) (by omega) (by omega) hbitC
    rw [hread] at this
    exact this
  have hY1 : ordinaryCapFrameTurn g' g (X 1) = Y 1 := by
    have h := hdual (M - 1) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self (by omega : 1 ≤ M), hX1] at h
    exact h
  -- the last column of the cap window vanishes below the start
  have hXc : ∀ a : Fin (w + 1), a.val < cf.val → X 0 a (Fin.last w) = 0 := by
    intro a ha
    have e := ordinary_one_tail_actual_cap_window_map (oneTailOriginalRead F₀ hF hNF false) hN
      hwp hM cF (OneTailActualCap.ofCut F₀ w hcut)
    have h1 := congrFun (congrFun e a) (Fin.last w)
    have e2 : X 0 = oneTailBand (oneTailOriginalRead F₀ hF hNF false) p w 0 := by
      have := padWin_eq_band_false hF hNF hFTop (hfitN 0 (by omega))
      exact this
    change X 0 a (Fin.last w) = 0
    rw [e2, ← h1]
    exact (congrArg positiveRawEmbedding ((hcf.column hw).1 a ha)).trans (map_zero _)
  have hX10 : X 1 - X 0 = Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) r := hrS
  have hrow : ∀ a b : Fin (w + 1), X 1 a b = X 0 a b + (Pi.single (0 : Fin (w + 1)) (1 : CohField) : Fin (w + 1) → CohField) a * r b := by
    intro a b
    have h1 := congrFun (congrFun hX10 a) b
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply] at h1
    linear_combination h1
  have hX1c : ∀ a : Fin (w + 1), a.val < cf.val → X 1 a (Fin.last w) = 0 := by
    intro a ha
    rw [hrow a (Fin.last w), hXc a ha]
    by_cases ha0 : a = 0
    · subst ha0
      have : r (Fin.last w) = 0 := hrsupp _ (by change w - cf.val < w; omega)
      rw [this]; ring
    · have e : (Pi.single (0 : Fin (w + 1)) (1 : CohField) : Fin (w + 1) → CohField) a = 0 := by
        simp only [Pi.single_apply, ha0, if_false]
      rw [e]; ring
  intro j a hj ha
  have hcorner := frame_turn_first_row_corner g' g (grid_unit_coeff_zero _) (grid_unit_coeff_zero _)
    (X 1) cf.val hX1c j a hj (by rw [ha])
  change Y 1 0 j = X 0 a (Fin.last w)
  rw [← hY1, hcorner]
  have ha0 : a ≠ 0 := by
    intro h; rw [h] at ha; have := hcf.pos; rw [← ha] at this; simp at this
  have e : (Pi.single (0 : Fin (w + 1)) (1 : CohField) : Fin (w + 1) → CohField) a = 0 := by
    simp only [Pi.single_apply, ha0, if_false]
  rw [hrow a (Fin.last w), e]; ring

end SkewRestorationBash
