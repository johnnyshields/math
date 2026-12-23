/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedSourceOwner
import SkewRestorationBash.Exit.TwoTailSplitIncrements

/-!
# The source first rows of the split-zero source

The analog of `mixed_source_owner_data` and `mixed_source_owner_data_turned` for the all-east
two-tail source with a split native zero board.  The pin board is the cap with the column `t`
replaced by `0`, so the increment of the first interior pin over the first window is a first-row
tensor whose row ends at the first square cut of the pin board
(`tts_split_source_first_row_support`).  With `c_f < c_t` and `d = w - c_f` the forward increment
vanishes at and above `w + 1 - c_t`, the turned increment above `d`, and the turned first-row entry
at `d` is the corner of the forward cap window (`tts_split_turned_corner`); with `c_t < c_f` the
roles are exchanged (`tts_split_forward_corner`).  The split geometry of the two caps is the
hypothesis `TtsSplitCuts`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The split geometry of the first caps.**  The forward pin board has as many rows as columns
before `w + 1 - c_t` and the turned pin board before `w + 1 - c_f`: the first components of the pin
boards of the split zero board end there. -/
def TtsSplitCuts (χ : Chart) (cf ct : Fin (χ.ω.width + 1)) : Prop :=
  (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
      x.val < χ.ω.width + 1 - ct.val ∧
        Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
    (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
      x.val < χ.ω.width + 1 - ct.val ∧
        Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card ∧
  (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
      x.val < χ.ω.width + 1 - cf.val ∧
        Xw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
    (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
      x.val < χ.ω.width + 1 - cf.val ∧
        Yw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card

/-- **Source first-row data of the split-zero source, forward cap longer.** -/
theorem tts_split_source_owner_data {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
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
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : cf.val < ct.val)
    (hcuts : TtsSplitCuts χ cf ct) :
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
  revert hcut hcutr cf ct hcf hct htf hst hlt hcuts
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  intro hcut hcutr cf ct hcf hct htf hst hlt hcuts
  obtain ⟨hsplitF, hsplitT⟩ := hcuts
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
  -- the first rows
  obtain ⟨r, hr, hr0⟩ := tts_split_source_first_row_support hχ hW hHH hI hph ht0 hF hFTop hN hwp
    (by omega) cF (j := 1) (by omega) (by omega) (hAE 1 (by omega) (by omega))
    (L := w + 1 - ct.val) (by omega) hsplitF
  have hFs : span F₀ = M * p + w := hFspan
  obtain ⟨y, hy, hy0⟩ := tts_split_source_turned_first_row_support hχ hW hHH hI hph ht0 hF hGr hN
    hwp (by omega) cFr (k := 1) (by omega) (by omega)
    (by simpa using hAE (M - 1) (by omega) (by omega)) (L := w + 1 - cf.val) (by omega) hsplitT
    hNF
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
    have e : oneTailBand (⟨F₀, hFTop⟩ : NoTailRead N) p w 0 =
        noTailWindow ⟨F₀, hFTop⟩ 0 (w + 1) := by
      simp [oneTailBand]
    rw [e]; exact hf0 b
  · intro b
    rw [hYband 0 (by omega)]
    have e : oneTailBand (⟨rotate F₀, hGr⟩ : NoTailRead N) p w 0 =
        noTailWindow ⟨rotate F₀, hGr⟩ 0 (w + 1) := by
      simp [oneTailBand]
    rw [e]; exact ht0' b
  · intro b hb; exact hr0 b (by omega)
  · intro b hb; exact hy0 b (by omega)
  · intro b hb; exact hr0 b (by omega)

/-- **The turned first-row entry at \(d\) is the forward cap corner.**  With \(c_f>0\) the start of
the last square component of the forward cap, the entry \((0,w-c_f)\) of the turned window at the
first interior site is the corner \((c_f,w)\) of the forward cap window. -/
theorem tts_split_turned_corner {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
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
  have hread : (oneTailOriginalRead F₀ hF hNF false) = (⟨F₀, hFTop⟩ : NoTailRead N) := rfl
  have hXband : ∀ j, j < M → X j = oneTailBand (⟨F₀, hFTop⟩ : NoTailRead N) p w j := by
    intro j hj
    have := padWin_eq_band_false hF hNF hFTop (hfitN j hj)
    rw [hread] at this
    exact this
  have hX1 : X (M - 1) = X 1 := by
    rw [hXband (M - 1) (by omega), hXband 1 (by omega)]
    have := tts_split_source_band_eq hχ hW hHH hI hph hF hFTop hN hwp cF (j := M - 1) (j' := 1)
      (by omega) (by omega) (by omega) (by omega) (hAE (M - 1) (by omega) (by omega))
      (hAE 1 (by omega) (by omega))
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
  have hrow : ∀ a b : Fin (w + 1), X 1 a b = X 0 a b +
      (Pi.single (0 : Fin (w + 1)) (1 : CohField) : Fin (w + 1) → CohField) a * r b := by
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

/-- **Source first-row data of the split-zero source, turned cap longer.** -/
theorem tts_split_source_owner_data_turned {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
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
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : ct.val < cf.val)
    (hcuts : TtsSplitCuts χ cf ct) :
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
      (∀ b : Fin (χ.ω.width + 1), χ.ω.width - ct.val < b.val → r b = 0) ∧
      (∀ b : Fin (χ.ω.width + 1), χ.ω.width - ct.val < b.val → y b = 0) ∧
      (∀ b : Fin (χ.ω.width + 1), b.val = χ.ω.width - ct.val → y b = 0) := by
  classical
  revert hcut hcutr cf ct hcf hct htf hst hlt hcuts
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  intro hcut hcutr cf ct hcf hct htf hst hlt hcuts
  obtain ⟨hsplitF, hsplitT⟩ := hcuts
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
  -- the first rows
  obtain ⟨r, hr, hr0⟩ := tts_split_source_first_row_support hχ hW hHH hI hph ht0 hF hFTop hN hwp
    (by omega) cF (j := 1) (by omega) (by omega) (hAE 1 (by omega) (by omega))
    (L := w + 1 - ct.val) (by omega) hsplitF
  have hFs : span F₀ = M * p + w := hFspan
  obtain ⟨y, hy, hy0⟩ := tts_split_source_turned_first_row_support hχ hW hHH hI hph ht0 hF hGr hN
    hwp (by omega) cFr (k := 1) (by omega) (by omega)
    (by simpa using hAE (M - 1) (by omega) (by omega)) (L := w + 1 - cf.val) (by omega) hsplitT
    hNF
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
    have e : oneTailBand (⟨F₀, hFTop⟩ : NoTailRead N) p w 0 =
        noTailWindow ⟨F₀, hFTop⟩ 0 (w + 1) := by
      simp [oneTailBand]
    rw [e]; exact hf0 b
  · intro b
    rw [hYband 0 (by omega)]
    have e : oneTailBand (⟨rotate F₀, hGr⟩ : NoTailRead N) p w 0 =
        noTailWindow ⟨rotate F₀, hGr⟩ 0 (w + 1) := by
      simp [oneTailBand]
    rw [e]; exact ht0' b
  · intro b hb; exact hr0 b (by omega)
  · intro b hb; exact hy0 b (by omega)
  · intro b hb; exact hy0 b (by omega)

/-- **The forward first-row entry at \(d\) is the turned cap corner.**  With \(c_t>0\) the start of
the last square component of the turned cap, the entry \((0,w-c_t)\) of the forward window at the
first interior site is the corner \((c_t,w)\) of the turned cap window. -/
theorem tts_split_forward_corner {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {ct : Fin (χ.ω.width + 1)}
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (y : Fin (χ.ω.width + 1) → CohField)
    (hyS : padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (1 * χ.ω.period.toNat) χ.ω.width -
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (0 * χ.ω.period.toNat) χ.ω.width =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y)
    (hysupp : ∀ b : Fin (χ.ω.width + 1), χ.ω.width - ct.val < b.val → y b = 0) :
    ∀ j a : Fin (χ.ω.width + 1), j.val = χ.ω.width - ct.val → a = ct →
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (1 * χ.ω.period.toNat) χ.ω.width 0 j =
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (0 * χ.ω.period.toNat) χ.ω.width a (Fin.last χ.ω.width) := by
  classical
  revert hcutr ct hct y hyS hysupp
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  intro hcutr ct hct y hyS hysupp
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
  have hct1 := ct.isLt
  have hct0 := hct.pos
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
  have hread : (oneTailOriginalRead F₀ hF hNF false) = (⟨F₀, hFTop⟩ : NoTailRead N) := rfl
  have hXband : ∀ j, j < M → X j = oneTailBand (⟨F₀, hFTop⟩ : NoTailRead N) p w j := by
    intro j hj
    have := padWin_eq_band_false hF hNF hFTop (hfitN j hj)
    rw [hread] at this
    exact this
  have hX1 : X (M - 1) = X 1 := by
    rw [hXband (M - 1) (by omega), hXband 1 (by omega)]
    have := tts_split_source_band_eq hχ hW hHH hI hph hF hFTop hN hwp cF (j := M - 1) (j' := 1)
      (by omega) (by omega) (by omega) (by omega) (hAE (M - 1) (by omega) (by omega))
      (hAE 1 (by omega) (by omega))
    exact this
  have hY1 : ordinaryCapFrameTurn g' g (X 1) = Y 1 := by
    have h := hdual (M - 1) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self (by omega : 1 ≤ M), hX1] at h
    exact h
  have hX1' : X 1 = ordinaryCapFrameTurn g' g (Y 1) := by
    rw [← hY1, frame_turn_frame_turn]
  have hYc : ∀ a : Fin (w + 1), a.val < ct.val → Y 0 a (Fin.last w) = 0 := by
    intro a ha
    have e := ordinary_one_tail_actual_cap_window_map (oneTailOriginalRead F₀ hF hNF true) hN
      hwp hM cFr (OneTailActualCap.ofCut (rotate F₀) w hcutr)
    have h1 := congrFun (congrFun e a) (Fin.last w)
    have e2 : Y 0 = oneTailBand (oneTailOriginalRead F₀ hF hNF true) p w 0 := by
      have := padWin_eq_band_true hF hNF hFTop (hfitN 0 (by omega))
      exact this
    change Y 0 a (Fin.last w) = 0
    rw [e2, ← h1]
    exact (congrArg positiveRawEmbedding ((hct.column hw).1 a ha)).trans (map_zero _)
  have hY10 : Y 1 - Y 0 = Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) y := hyS
  have hrow : ∀ a b : Fin (w + 1), Y 1 a b = Y 0 a b +
      (Pi.single (0 : Fin (w + 1)) (1 : CohField) : Fin (w + 1) → CohField) a * y b := by
    intro a b
    have h1 := congrFun (congrFun hY10 a) b
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply] at h1
    linear_combination h1
  have hY1c : ∀ a : Fin (w + 1), a.val < ct.val → Y 1 a (Fin.last w) = 0 := by
    intro a ha
    rw [hrow a (Fin.last w), hYc a ha]
    by_cases ha0 : a = 0
    · subst ha0
      have : y (Fin.last w) = 0 := hysupp _ (by change w - ct.val < w; omega)
      rw [this]; ring
    · have e : (Pi.single (0 : Fin (w + 1)) (1 : CohField) : Fin (w + 1) → CohField) a = 0 := by
        simp only [Pi.single_apply, ha0, if_false]
      rw [e]; ring
  intro j a hj ha
  have hcorner := frame_turn_first_row_corner g' g (grid_unit_coeff_zero _) (grid_unit_coeff_zero _)
    (Y 1) ct.val hY1c j a hj (by rw [ha])
  change X 1 0 j = Y 0 a (Fin.last w)
  rw [hX1', hcorner]
  have ha0 : a ≠ 0 := by
    intro h; rw [h] at ha; rw [← ha] at hct0; simp at hct0
  have e : (Pi.single (0 : Fin (w + 1)) (1 : CohField) : Fin (w + 1) → CohField) a = 0 := by
    simp only [Pi.single_apply, ha0, if_false]
  rw [hrow a (Fin.last w), e]; ring

end SkewRestorationBash
