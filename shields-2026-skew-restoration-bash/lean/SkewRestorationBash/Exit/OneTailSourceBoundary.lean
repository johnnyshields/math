/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailTerminalPair
import SkewRestorationBash.Exit.OneTailGridDuality
import SkewRestorationBash.Exit.OneTailTurnedInitial
import SkewRestorationBash.Exit.OneTailFrameCorner

/-!
# The marked windows of the all-east source along the grid

For the all-east source in phases \((s,0)\), the padded windows of the whole and of its half-turn
at the grid sites \(0,\dots,M\): the forward windows at the interior sites equal the cap window,
the turned cap window is the interior one plus \(e_0y\), and the half-turn exchanges the two
families.  All increments between the sites on the adjacent and extreme strides have no entry
above the offset \(w-c\).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

section SourceBoundary

variable {n : ℕ}

/-- The window of a padded matrix at \(a\), zero past the end. -/
noncomputable def padWin (Q : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) CohField) (a w : ℕ) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
  if h : a + (w + 1) ≤ n + 1 + 1 then Q.submatrix (strideWindow h) (strideWindow h) else 0

theorem padWin_eq (Q : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) CohField) {a w : ℕ}
    (h : a + (w + 1) ≤ n + 1 + 1) :
    padWin Q a w = Q.submatrix (strideWindow h) (strideWindow h) :=
  dite_eq_left h

theorem oneTailBand_eq_window {N p w : ℕ} (D : NoTailRead N) (j : ℕ)
    (h : j * p + (w + 1) ≤ N + 1) :
    oneTailBand D p w j = D.Q.submatrix (strideWindow h) (strideWindow h) :=
  dite_eq_left h

/-- The unpadded window of the forward whole, in the padded whole. -/
theorem padWin_eq_band_false {F : Diagram} (hF : IsConnectedSkew F) {N p w j : ℕ}
    (hNF : span F = N + 1) (hTop : (cellProfile F).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (h : j * p + (w + 1) ≤ N + 1) :
    padWin (paddedWholeCoframeCap (cellProfile F).2 hTop).normalized (j * p) w =
      oneTailBand (oneTailOriginalRead F hF hNF false) p w j := by
  rw [padWin_eq _ (by omega), padded_window_eq_unpadded _ _ _ h,
    oneTailBand_eq_window _ j h, ← wholeCap_normalized_eq_Q]
  rfl

/-- The unpadded window of the turned whole, in the padded whole of the half-turn profile. -/
theorem padWin_eq_band_true {F : Diagram} (hF : IsConnectedSkew F) {N p w j : ℕ}
    (hNF : span F = N + 1) (hTop : (cellProfile F).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (h : j * p + (w + 1) ≤ N + 1) :
    padWin (paddedWholeCoframeCap (cellProfile F).2.rotate
        ((profile_rotate_top (cellProfile F).2).trans hTop)).normalized (j * p) w =
      oneTailBand (oneTailOriginalRead F hF hNF true) p w j := by
  rw [padWin_eq _ (by omega), padded_window_eq_unpadded _ _ _ h,
    oneTailBand_eq_window _ j h, ← wholeCap_normalized_eq_Q]
  have h2 := whole_normalized_congr (n := N)
    (cellProfile (oneTailOriginalRead F hF hNF true).diagram) ⟨_, (cellProfile F).2.rotate⟩
    (cellProfile_rotate hF) (oneTailOriginalRead F hF hNF true).top
    ((profile_rotate_top (cellProfile F).2).trans hTop)
  rw [h2]

/-- The two padded normalized wholes of a profile and of its half-turn. -/
noncomputable def padSource {r : ℕ} (P : Profile r) (hP : P.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    Bool → Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) CohField
  | false => (paddedWholeCoframeCap P hP).normalized
  | true => (paddedWholeCoframeCap P.rotate ((profile_rotate_top P).trans hP)).normalized

/-- **The source windows along the grid.**  For the all-east source there is a start \(c\) of the
last component of the source cap such that, between any two sites \(j\le j+t\le M\), the forward
and the turned padded windows differ by a matrix with no entry \((a,b)\) with
\(a+(w-c)<b\). -/
theorem source_window_increments {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ) :
    ∃ c : Fin (χ.ω.width + 1),
      (∀ hcF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1),
        BlockCorner.ReaderStart (OneTailActualCap.ofCut _ χ.ω.width hcF) c) ∧
      0 < c.val ∧ c.val < χ.ω.width ∧
      (∀ j, 0 < j → j < span χ.D →
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
            (j * χ.ω.period.toNat) χ.ω.width =
          padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
            (0 * χ.ω.period.toNat) χ.ω.width) ∧
      (∀ j a : Fin (χ.ω.width + 1), j.val = χ.ω.width - c.val → a = c →
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
            (1 * χ.ω.period.toNat) χ.ω.width 0 j =
          padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
            (0 * χ.ω.period.toNat) χ.ω.width a (Fin.last χ.ω.width)) ∧
      (∀ j k, 1 ≤ j → j ≤ span χ.D → 1 ≤ k → k ≤ span χ.D →
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
            (j * χ.ω.period.toNat) χ.ω.width =
          padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
            (k * χ.ω.period.toNat) χ.ω.width) ∧
      (∀ a b : Fin (χ.ω.width + 1), a ≠ 0 →
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
            (0 * χ.ω.period.toNat) χ.ω.width a b =
          padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
            (1 * χ.ω.period.toNat) χ.ω.width a b) ∧
      (∀ b : Fin (χ.ω.width + 1),
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
            (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0) ∧
      (∀ b : Fin (χ.ω.width + 1), χ.ω.width - c.val < b.val →
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
            (1 * χ.ω.period.toNat) χ.ω.width 0 b = 0) ∧
      ∀ (σ : Bool) (j t : ℕ), j + t ≤ span χ.D →
        ∀ a b : Fin (χ.ω.width + 1), a.val + (χ.ω.width - c.val) < b.val →
          (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop σ)
              ((j + t) * χ.ω.period.toNat) χ.ω.width -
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
  have hcutF : HasPhysicalSquareCutBefore F₀ (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
  have hcutFr : HasPhysicalSquareCutBefore (rotate F₀) (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cFr.2 0 (by omega)
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]; exact_mod_cast hχ.1.two_le_period
  obtain ⟨⟨c, hs₁⟩, hs₂⟩ := BlockCorner.source_support_data hω hHH hp2 hχ.1.1 hph hshort hNF hw
    (OneTailActualCap.ofCut F₀ w hcutF) (OneTailActualCap.ofCut (rotate F₀) w hcutFr)
  refine ⟨c, fun _ => hs₁, hs₁.pos, hs₁.lt, ?_⟩
  have hFpTop := hFTop
  let G := (cellProfile F₀).2
  have hGr : G.rotate.xi 0 = ((N + 1 : ℕ) : ℤ) := (profile_rotate_top G).trans hFTop
  let Qf := padSource G hFTop false
  let Qt := padSource G hFTop true
  let g := gridCoframeUnit (paddedWholeCoframeCap G hFTop)
  let g' := gridCoframeUnit (paddedWholeCoframeCap G.rotate hGr)
  let X (j : ℕ) := padWin Qf (j * p) w
  let Y (j : ℕ) := padWin Qt (j * p) w
  -- the window duality at every site
  have hdual : ∀ j, j ≤ M → ordinaryCapFrameTurn g' g (X j) = Y (M - j) := by
    intro j hj
    have h := grid_window_duality hF hN hj hFTop cF cFr (hfit j hj) (hfit (M - j) (Nat.sub_le _ _))
    change ordinaryCapFrameTurn g' g (padWin Qf (j * p) w) = padWin Qt ((M - j) * p) w
    rw [padWin_eq _ (hfit j hj), padWin_eq _ (hfit (M - j) (Nat.sub_le _ _))]
    exact h
  have hfitN : ∀ i, i < M → i * p + (w + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  -- forward interior windows equal the cap window
  have hXint : ∀ j, 0 < j → j < M → X j = X 0 := by
    intro j hj hjM
    have hbits := hAE j hj hjM
    have h1 := source_band_zero_eq_interior hχ hW hHH hI hph hF hNF hN cF hj hjM hbits.1
    have e1 : padWin Qf (j * p) w = oneTailBand (oneTailOriginalRead F₀ hF hNF false) p w j :=
      padWin_eq_band_false hF hNF hFTop (hfitN j hjM)
    have e2 : padWin Qf (0 * p) w = oneTailBand (oneTailOriginalRead F₀ hF hNF false) p w 0 :=
      padWin_eq_band_false hF hNF hFTop (by simpa using hfitN 0 (by omega))
    change padWin Qf (j * p) w = padWin Qf (0 * p) w
    rw [e1, e2]
    exact h1.symm
  -- last column of the cap window
  have hXc : ∀ a : Fin (w + 1), a.val < c.val → X 0 a (Fin.last w) = 0 := by
    intro a ha
    have e := ordinary_one_tail_actual_cap_window_map (oneTailOriginalRead F₀ hF hNF false) hN
      hwp hM cF (OneTailActualCap.ofCut F₀ w hcutF)
    have h1 := congrFun (congrFun e a) (Fin.last w)
    have e2 : padWin Qf (0 * p) w = oneTailBand (oneTailOriginalRead F₀ hF hNF false) p w 0 :=
      padWin_eq_band_false hF hNF hFTop (by simpa using hfitN 0 (by omega))
    change padWin Qf (0 * p) w a (Fin.last w) = 0
    rw [e2, ← h1]
    exact (congrArg positiveRawEmbedding ((hs₁.column hw).1 a ha)).trans (map_zero _)
  -- the turned cap window differs from an interior one by e₀ y
  obtain ⟨y, hy, hY0row⟩ := turned_initial_diff hχ hW hHH hI hph hshort hF hNF hN cFr
    (j := 1) (by omega) (by omega) (hAE 1 (by omega) (by omega)).2
  have hY01 : Y 0 - Y 1 = Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) y := by
    have e0 : padWin Qt (0 * p) w = oneTailBand (oneTailOriginalRead F₀ hF hNF true) p w 0 :=
      padWin_eq_band_true hF hNF hFTop (by simpa using hfitN 0 (by omega))
    have e1 : padWin Qt (1 * p) w = oneTailBand (oneTailOriginalRead F₀ hF hNF true) p w 1 :=
      padWin_eq_band_true hF hNF hFTop (hfitN 1 (by omega))
    change padWin Qt (0 * p) w - padWin Qt (1 * p) w = _
    rw [e0, e1]
    exact hy
  have hY0r : ∀ b, Y 0 0 b = 0 := by
    intro b
    have e0 : padWin Qt (0 * p) w = oneTailBand (oneTailOriginalRead F₀ hF hNF true) p w 0 :=
      padWin_eq_band_true hF hNF hFTop (by simpa using hfitN 0 (by omega))
    change padWin Qt (0 * p) w 0 b = 0
    rw [e0]
    exact hY0row b
  -- every turned window from site one on is the turn of the cap window
  have hYk : ∀ k, 1 ≤ k → k ≤ M → Y k = ordinaryCapFrameTurn g' g (X 0) := by
    intro k hk1 hkM
    have h := hdual (M - k) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hkM] at h
    rw [← h]
    by_cases hkM' : k = M
    · subst hkM'; rw [Nat.sub_self]
    · rw [hXint (M - k) (by omega) (by omega)]
  have hd : ∀ b : Fin (w + 1), w - c.val < b.val → Y 1 0 b = 0 := by
    intro b hb
    rw [hYk 1 le_rfl (by omega)]
    exact frame_turn_first_row_of_last_col g' g (X 0) c.val hXc b hb
  have hyb : ∀ b : Fin (w + 1), w - c.val < b.val → y b = 0 := by
    intro b hb
    have h1 := congrFun (congrFun hY01 0) b
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul] at h1
    rw [hY0r b, hd b hb] at h1
    simpa using h1.symm
  -- the terminal forward window
  have hXM : X M - X 0 = powerSeriesToeplitz w (↑((g * g')⁻¹) : PowerSeries CohField) *
      ordinaryCapTurn (Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) y) *
      powerSeriesToeplitz w (↑(g * g') : PowerSeries CohField) := by
    have h1 := frame_turn_solve g' g (X M) (Y 0) (by
      have := hdual M le_rfl
      rwa [Nat.sub_self] at this)
    have h2 := frame_turn_solve g' g (X 0) (Y 1) (hYk 1 le_rfl (by omega)).symm
    rw [h1, h2, ← hY01]
    simp only [← Matrix.mul_sub, ← Matrix.sub_mul]
    congr 2
  have hXMb : ∀ a b : Fin (w + 1), a.val + (w - c.val) < b.val → (X M - X 0) a b = 0 := by
    intro a b hab
    rw [hXM]
    exact toeplitz_turn_rank_one_bound _ _ (w - c.val) y hyb a b hab
  have hXb : ∀ k, k ≤ M → ∀ a b : Fin (w + 1), a.val + (w - c.val) < b.val →
      (X k - X 0) a b = 0 := by
    intro k hk a b hab
    by_cases hk0 : k = 0
    · subst hk0; simp
    by_cases hkM : k = M
    · subst hkM; exact hXMb a b hab
    · rw [hXint k (by omega) (by omega)]; simp
  have hYb : ∀ k, k ≤ M → ∀ a b : Fin (w + 1), a.val + (w - c.val) < b.val →
      (Y k - Y 0) a b = 0 := by
    intro k hk a b hab
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [hYk k (by omega) hk, ← hYk 1 le_rfl (by omega)]
      have h1 := congrFun (congrFun hY01 a) b
      simp only [Matrix.sub_apply, Matrix.vecMulVec_apply] at h1 ⊢
      by_cases ha : a = 0
      · subst ha
        have : y b = 0 := hyb b (by simpa using (by omega : w - c.val < b.val))
        simp [this] at h1
        linear_combination -h1
      · simp [Pi.single_apply, ha] at h1
        linear_combination -h1
  refine ⟨fun j hj hjM => hXint j hj hjM, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j' a' hj' ha'
    have h1 := frame_turn_first_row_corner g' g (grid_unit_coeff_zero _) (grid_unit_coeff_zero _)
      (X 0) c.val hXc j' a' hj' (by rw [ha'])
    change Y 1 0 j' = X 0 a' (Fin.last w)
    rw [hYk 1 le_rfl (by omega)]
    exact h1
  · intro j k hj hjM hk hkM
    change Y j = Y k
    rw [hYk j hj hjM, hYk k hk hkM]
  · intro a b ha
    have h1 := congrFun (congrFun hY01 a) b
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.single_apply, ha, if_false,
      zero_mul] at h1
    exact sub_eq_zero.mp h1
  · intro b
    exact hY0r b
  · intro b hb
    exact hd b hb
  intro σ j t hjt a b hab
  cases σ
  · have h1 := hXb (j + t) hjt a b hab
    have h2 := hXb j (by omega) a b hab
    change (X (j + t) - X j) a b = 0
    simp only [Matrix.sub_apply] at h1 h2 ⊢
    linear_combination h1 - h2
  · have h1 := hYb (j + t) hjt a b hab
    have h2 := hYb j (by omega) a b hab
    change (Y (j + t) - Y j) a b = 0
    simp only [Matrix.sub_apply] at h1 h2 ⊢
    linear_combination h1 - h2

end SourceBoundary

end SkewRestorationBash
