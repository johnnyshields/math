/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedSourceTurned
import SkewRestorationBash.Exit.OneTailSourceBoundary

/-!
# The source windows along the grid, all-east mixed (c)

The mixed analog of `source_window_increments`.  In the all-east mixed (c) source the forward
interior windows are all equal; the first window differs from them by a first-row tensor, and the
terminal window by a turned first-row tensor.  The turned windows are the frame turns of the
forward ones.  The two first rows end at the first square cuts of the forward and of the turned
interior boards, and the increments between any two forward or turned windows have no entry
\((a,b)\) with \(a+\Omega<b\), for \(\Omega\) the larger of the two cut offsets.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The frame turn of a first-row tensor with a short row has no entry beyond the offset. -/
theorem frame_turn_rank_one_bound {w : ℕ} (g h : (PowerSeries CohField)ˣ) (d : ℕ)
    (y : Fin (w + 1) → CohField) (hy : ∀ b : Fin (w + 1), d < b.val → y b = 0) :
    ∀ a b : Fin (w + 1), a.val + d < b.val →
      ordinaryCapFrameTurn g h
        (Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) y) a b = 0 :=
  toeplitz_turn_rank_one_bound _ _ d y hy

/-- The frame turn is additive. -/
theorem frame_turn_sub {w : ℕ} (g h : (PowerSeries CohField)ˣ)
    (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    ordinaryCapFrameTurn g h (A - B) = ordinaryCapFrameTurn g h A - ordinaryCapFrameTurn g h B := by
  have h : ordinaryCapTurn (A - B) = ordinaryCapTurn A - ordinaryCapTurn B := rfl
  simp only [ordinaryCapFrameTurn, h, mul_sub, sub_mul]

/-- **The source windows along the grid, all-east mixed (c).**  For an all-east source
(forward coarse bit zero at every interior pin) whose forward and turned interior boards have
equal flag counts before \(L\) and \(L'\), the forward windows at the interior pins agree, and
between any two sites \(j\le j+t\le M\) the forward and the turned padded windows differ by a
matrix with no entry \((a,b)\) with \(a+\Omega<b\), for \(\Omega=\max(L-1,L'-1)\). -/
theorem mixed_c_source_window_increments {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    {L L' : ℕ} (hL : 0 < L) (hL' : 0 < L')
    (hsplit : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card)
    (hsplit' : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L' ∧ Xw (rotate (χ.ω.compose χ.D))
          ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L' ∧ Yw (rotate (χ.ω.compose χ.D))
          ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card) :
    (∀ j, 0 < j → j < span χ.D →
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
            (j * χ.ω.period.toNat) χ.ω.width =
          padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
            (1 * χ.ω.period.toNat) χ.ω.width) ∧
      (∀ j, 0 < j → j < span χ.D →
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
            (j * χ.ω.period.toNat) χ.ω.width =
          padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
            (1 * χ.ω.period.toNat) χ.ω.width) ∧
      ∀ (σ : Bool) (j t' : ℕ), j + t' ≤ span χ.D →
        ∀ a b : Fin (χ.ω.width + 1), a.val + max (L - 1) (L' - 1) < b.val →
          (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop σ)
              ((j + t') * χ.ω.period.toNat) χ.ω.width -
            padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop σ)
              (j * χ.ω.period.toNat) χ.ω.width) a b = 0 := by
  classical
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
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
  have hGr : (cellProfile (rotate F₀)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead F₀ hF hNF true).top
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
  have hread : ∀ b : Bool, (oneTailOriginalRead F₀ hF hNF b) =
      (if b then (⟨rotate F₀, hGr⟩ : NoTailRead N) else ⟨F₀, hFTop⟩) := by
    intro b; cases b <;> rfl
  have hbitC : ∀ j, 0 < j → j < M → ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit χ.D ((1 : ℕ) : ℤ) := by
    intro j hj hjM
    rw [hAE j hj hjM, hAE 1 (by omega) (by omega)]
  -- forward windows
  have hXband : ∀ j, j < M → X j = oneTailBand (⟨F₀, hFTop⟩ : NoTailRead N) p w j := by
    intro j hj
    have := padWin_eq_band_false hF hNF hFTop (hfitN j hj)
    rw [hread false] at this
    exact this
  have hXint : ∀ j, 0 < j → j < M → X j = X 1 := by
    intro j hj hjM
    rw [hXband j hjM, hXband 1 (by omega)]
    have := mixed_c_source_band_eq_of_bits hχ hW hc hI hph hF hNF hN cF hj hjM
      (j' := 1) (by omega) (by omega) (hbitC j hj hjM)
    rw [hread false] at this
    exact this
  obtain ⟨r, hr, hr0⟩ := mixed_c_source_first_row_support hχ hW hc hI hph hF hFTop hN hwp
    (by omega) cF (j := 1) (by omega) (by omega) (hAE 1 (by omega) (by omega)) hL hsplit
  have hX10 : X 1 - X 0 = Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) r := by
    rw [hXband 1 (by omega), hXband 0 (by omega)]; exact hr
  -- turned windows
  have hYband : ∀ j, j < M → Y j = oneTailBand (⟨rotate F₀, hGr⟩ : NoTailRead N) p w j := by
    intro j hj
    have := padWin_eq_band_true hF hNF hFTop (hfitN j hj)
    rw [hread true] at this
    exact this
  obtain ⟨y, hy, hy0⟩ := mixed_c_source_turned_first_row_support hχ hW hc hI hph hF hGr hN hwp
    (by omega) cFr (k := 1) (by omega) (by omega)
    (by simpa using hAE (M - 1) (by omega) (by omega)) hL' hsplit'
  have hY10 : Y 1 - Y 0 = Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) y := by
    rw [hYband 1 (by omega), hYband 0 (by omega)]; exact hy
  have hYk : ∀ k, 0 < k → k < M → Y k = Y 1 := by
    intro k hk hkM
    have h1 := hdual (M - k) (Nat.sub_le _ _)
    have h2 := hdual (M - 1) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hkM.le] at h1
    rw [Nat.sub_sub_self (by omega : 1 ≤ M)] at h2
    rw [← h1, ← h2, hXint (M - k) (by omega) (by omega), hXint (M - 1) (by omega) (by omega)]
  have hYM : Y M = ordinaryCapFrameTurn g' g (X 0) := by
    have h := hdual 0 (Nat.zero_le _)
    rw [Nat.sub_zero] at h
    exact h.symm
  have hY1 : Y 1 = ordinaryCapFrameTurn g' g (X 1) := by
    have h := hdual (M - 1) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self (by omega : 1 ≤ M), hXint (M - 1) (by omega) (by omega)] at h
    exact h.symm
  have hY0 : Y 0 = ordinaryCapFrameTurn g' g (X M) := by
    have h := hdual M le_rfl
    rw [Nat.sub_self] at h
    exact h.symm
  -- the entry bounds
  have hr' : ∀ b : Fin (w + 1), L - 1 < b.val → r b = 0 := fun b hb => hr0 b (by omega)
  have hy' : ∀ b : Fin (w + 1), L' - 1 < b.val → y b = 0 := fun b hb => hy0 b (by omega)
  have hX1b : ∀ a b : Fin (w + 1), a.val + max (L - 1) (L' - 1) < b.val → (X 1 - X 0) a b = 0 := by
    intro a b hab
    rw [hX10]
    simp only [Matrix.vecMulVec_apply, Pi.single_apply]
    by_cases ha : a = 0
    · subst ha
      rw [hr' b (by simp at hab ⊢; omega)]
      simp
    · simp [ha]
  have hXMb : ∀ a b : Fin (w + 1), a.val + max (L - 1) (L' - 1) < b.val → (X M - X 1) a b = 0 := by
    intro a b hab
    have hsol1 := frame_turn_solve g' g (X M) (Y 0) (by rw [hY0])
    have hsol2 := frame_turn_solve g' g (X 1) (Y 1) (by rw [hY1])
    have hneg : Y 0 - Y 1 =
        Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) (fun b => - y b) := by
      rw [← neg_sub, hY10]
      ext i j
      simp [Matrix.vecMulVec_apply]
    have hdiff : X M - X 1 = powerSeriesToeplitz w (↑((g * g')⁻¹) : PowerSeries CohField) *
        ordinaryCapTurn (Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
          (fun b => - y b)) * powerSeriesToeplitz w (↑(g * g') : PowerSeries CohField) := by
      rw [hsol1, hsol2, ← hneg]
      simp only [← Matrix.mul_sub, ← Matrix.sub_mul]
      congr 2
    rw [hdiff]
    exact toeplitz_turn_rank_one_bound _ _ (max (L - 1) (L' - 1)) (fun b => - y b)
      (fun b hb => by
        have := hy' b (by omega)
        simp [this]) a b hab
  have hXb : ∀ k, k ≤ M → ∀ a b : Fin (w + 1), a.val + max (L - 1) (L' - 1) < b.val →
      (X k - X 0) a b = 0 := by
    intro k hk a b hab
    by_cases hk0 : k = 0
    · subst hk0; simp
    by_cases hkM : k = M
    · subst hkM
      have h1 := hXMb a b hab
      have h2 := hX1b a b hab
      simp only [Matrix.sub_apply] at h1 h2 ⊢
      linear_combination h1 + h2
    · rw [hXint k (by omega) (by omega)]; exact hX1b a b hab
  have hYb : ∀ k, k ≤ M → ∀ a b : Fin (w + 1), a.val + max (L - 1) (L' - 1) < b.val →
      (Y k - Y 0) a b = 0 := by
    intro k hk a b hab
    have hy1 : ∀ a b : Fin (w + 1), a.val + max (L - 1) (L' - 1) < b.val →
        (Y 1 - Y 0) a b = 0 := by
      intro a b hab
      rw [hY10]
      simp only [Matrix.vecMulVec_apply, Pi.single_apply]
      by_cases ha : a = 0
      · subst ha
        rw [hy' b (by simp at hab ⊢; omega)]
        simp
      · simp [ha]
    by_cases hk0 : k = 0
    · subst hk0; simp
    by_cases hkM : k = M
    · subst hkM
      have hrneg : X 0 - X 1 =
          Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) (fun b => - r b) := by
        rw [← neg_sub, hX10]
        ext i j
        simp [Matrix.vecMulVec_apply]
      have h1 : (Y M - Y 1) a b = 0 := by
        rw [hYM, hY1, ← frame_turn_sub, hrneg]
        exact frame_turn_rank_one_bound g' g (max (L - 1) (L' - 1)) (fun b => - r b)
          (fun b hb => by
            have := hr' b (by omega)
            simp [this]) a b hab
      have h2 := hy1 a b hab
      simp only [Matrix.sub_apply] at h1 h2 ⊢
      linear_combination h1 + h2
    · rw [hYk k (by omega) (by omega)]; exact hy1 a b hab
  refine ⟨fun j hj hjM => hXint j hj hjM, fun j hj hjM => hYk j hj hjM, ?_⟩
  intro σ j t' hjt a b hab
  cases σ
  · have h1 := hXb (j + t') hjt a b hab
    have h2 := hXb j (by omega) a b hab
    change (X (j + t') - X j) a b = 0
    simp only [Matrix.sub_apply] at h1 h2 ⊢
    linear_combination h1 - h2
  · have h1 := hYb (j + t') hjt a b hab
    have h2 := hYb j (by omega) a b hab
    change (Y (j + t') - Y j) a b = 0
    simp only [Matrix.sub_apply] at h1 h2 ⊢
    linear_combination h1 - h2

end SkewRestorationBash
