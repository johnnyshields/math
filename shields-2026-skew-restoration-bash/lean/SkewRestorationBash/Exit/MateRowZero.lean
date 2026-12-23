/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailMateStationary
import SkewRestorationBash.Exit.OneTailFirstRowResidue

/-!
# The first row of the marked bands vanishes above the terminal span

For the all-east one-tail source and its specified mate, with `d = w - c` the terminal span, the
first output row of each marked band `Z_σ` at an interior site has no entry at an input beyond `d`,
in both readings.  The forward reading is the stationarity of the mate above the terminal span
together with the zero first row of the first window.  The turned reading follows from the paired
node equation `A_false + A_true = S_false + S_true` and the stationarity of the two source
readings.

The paper (`rs:interior-cap-separation`): "By \cref{subsec:private-suffix-e30} the actual row-zero
of \(D\) has highest nonzero input \(d\)".  Equivalently `D_{0,b} = 0` for every `b > d`, where
`D = Z_- - Z_+`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

section MateRowZero

variable {n : ℕ}

theorem mate_first_row_zero_above_terminal_span {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ) :
    ∃ c : Fin (χ.ω.width + 1),
      (∀ hcF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1),
        BlockCorner.ReaderStart (OneTailActualCap.ofCut _ χ.ω.width hcF) c) ∧
      0 < c.val ∧ c.val < χ.ω.width ∧
      (∀ j, 0 < j → j < span χ.D → ∀ (σ : Bool) (b : Fin (χ.ω.width + 1)),
        χ.ω.width - c.val < b.val →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j 0 b = 0) ∧
      (∀ j, 0 < j → j < span χ.D → ∀ (σ : Bool) (a b : Fin (χ.ω.width + 1)),
        a.val + (χ.ω.width - c.val) < b.val →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j a b =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 0 a b) := by
  classical
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  obtain ⟨c, hcR, hc0, hcw, -, -, -, -, -, -, hSrc⟩ :=
    source_window_increments hχ hW hHH hI hph hshort hF hNF hFTop hAE
  refine ⟨c, hcR, hc0, hcw, ?_⟩
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hωL : χ.ω.IsLegal := hχ.1.2.2.2
  have hω : χ.ω.IsLegalNonempty := ⟨hωL, hW⟩
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]; exact_mod_cast hχ.1.two_le_period
  have hfit : ∀ i, i ≤ M → i * p + (w + 1) ≤ N + 1 + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p hi
    omega
  have hSchur : (cellProfile F₀).2.schur = (cellProfile H).2.schur :=
    (cellSchur_of_isConnectedSkew hF).symm.trans (hs.trans (cellSchur_of_isConnectedSkew hH))
  have hcutF : HasPhysicalSquareCutBefore F₀ (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
  have hcutFr : HasPhysicalSquareCutBefore (rotate F₀) (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cFr.2 0 (by omega)
  have hvan : ∀ (hcH : HasPhysicalSquareCutBefore H (w + 1))
      (hcHr : HasPhysicalSquareCutBefore (rotate H) (w + 1)) (a : Fin (w + 1)),
      a.val < c.val →
      liveCapNormalized (OneTailActualCap.ofCut H w hcH).physicalBoard.inverse
          (OneTailActualCap.ofCut H w hcH).no_zero a (Fin.last w) = 0 ∧
        liveCapNormalized (OneTailActualCap.ofCut (rotate H) w hcHr).physicalBoard.inverse
          (OneTailActualCap.ofCut (rotate H) w hcHr).no_zero a (Fin.last w) = 0 := by
    intro hcH hcHr a ha
    obtain ⟨⟨c', hs₁'⟩, hs₂⟩ := BlockCorner.source_support_data hω hHH hp2 hχ.1.1 hph hshort
      hNF hw (OneTailActualCap.ofCut F₀ w hcutF) (OneTailActualCap.ofCut (rotate F₀) w hcutFr)
    have hPair := ordinary_one_tail_original_true_cap_pair hF hH hs hNF hNH hN hwp hM cF cFr cH cHr
      (OneTailActualCap.ofCut F₀ w hcutF) (OneTailActualCap.ofCut (rotate F₀) w hcutFr)
      (OneTailActualCap.ofCut H w hcH) (OneTailActualCap.ofCut (rotate H) w hcHr)
    exact BlockCorner.pair_support_below hw _ _ _ _ hPair (hcR hcutF) hs₂ a ha
  have hmate := mate_terminal_first_row_zero_of_vanish hχ hW hI hH hs hNH hHTop c hvan
  let Qm := padSource (cellProfile H).2 hHTop
  let Qs := padSource (cellProfile F₀).2 hFTop
  let A (σ : Bool) (j : ℕ) := padWin (Qm σ) (j * p) w
  let S (σ : Bool) (j : ℕ) := padWin (Qs σ) (j * p) w
  let cc (σ : Bool) (t q k : ℕ) : CohField :=
    if h : t * p + q < N + 1 + 1 then
      columnCoefficients (Qm σ *ᵥ Pi.single (⟨t * p + q, h⟩ : Fin (N + 1 + 1)) 1) (t * p + k)
    else 0
  let ff (σ : Bool) (t q k : ℕ) : CohField :=
    if h : t * p + q < N + 1 + 1 then
      columnCoefficients (Qs σ *ᵥ Pi.single (⟨t * p + q, h⟩ : Fin (N + 1 + 1)) 1) (t * p + k)
    else 0
  have hNode : ∀ j ≤ M, A false j + A true j = S false j + S true j := by
    intro j hj
    exact padWin_add_eq (padded_whole_normalized_pair _ _ hFTop hHTop hSchur)
  have hSelf : ∀ j ≤ M, ∀ q < w + 1,
      let T := ordinaryStrideShift CohField (w + 1) q
      tracePair T T (A false j) (A false j) + tracePair T T (A true j) (A true j) =
        tracePair T T (S false j) (S false j) + tracePair T T (S true j) (S true j) := by
    intro j hj q hq T
    have h := padded_ordinary_window_self_trace hωL hp2 hχ.1.1 hI hH hs hFTop hHTop j hj q
      (by omega) (hfit j hj)
    have e : ∀ Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) CohField,
        padWin Q (j * p) w = Q.submatrix (strideWindow (hfit j hj)) (strideWindow (hfit j hj)) :=
      fun Q => padWin_eq Q (hfit j hj)
    change tracePair T T (padWin (Qm false) (j * p) w) (padWin (Qm false) (j * p) w) +
        tracePair T T (padWin (Qm true) (j * p) w) (padWin (Qm true) (j * p) w) =
      tracePair T T (padWin (Qs false) (j * p) w) (padWin (Qs false) (j * p) w) +
        tracePair T T (padWin (Qs true) (j * p) w) (padWin (Qs true) (j * p) w)
    simp only [Qm, Qs, padSource, e]
    exact h
  have hEdge : ∀ j t q, (t = 1 ∨ t = M) → j + t ≤ M → q < w + 1 →
      let T := ordinaryStrideShift CohField (w + 1) q
      pathEdge T (Shields.toeplitzLower (cc false t q) (w + 1)) (A false j) (A false (j + t)) +
        pathEdge T (Shields.toeplitzLower (cc true t q) (w + 1)) (A true j) (A true (j + t)) =
      pathEdge T (Shields.toeplitzLower (ff false t q) (w + 1)) (S false j) (S false (j + t)) +
        pathEdge T (Shields.toeplitzLower (ff true t q) (w + 1)) (S true j) (S true (j + t)) := by
    intro j t q ht hjt hq T
    have ht1 : 1 ≤ t := by rcases ht with h | h <;> omega
    have htM : t ≤ M := by omega
    have hu : t * p + q < N + 1 + 1 := by
      have := Nat.mul_le_mul_right p htM
      omega
    have hsum : (j + t) * p = j * p + t * p := Nat.add_mul _ _ _
    have hb : j * p + t * p + (w + 1) ≤ N + 1 + 1 := by rw [← hsum]; exact hfit (j + t) hjt
    have h := padded_balanced_adjacent_of_ordinary_chart_stride hωL hp2 hχ.1.1 hI hH hs hFTop
      hHTop j t ht1 hjt (⟨t * p + q, hu⟩ : Fin (N + 1 + 1)) q rfl (hfit j (by omega)) hb
    have ea : ∀ Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) CohField,
        padWin Q (j * p) w =
          Q.submatrix (strideWindow (hfit j (by omega))) (strideWindow (hfit j (by omega))) :=
      fun Q => padWin_eq Q (hfit j (by omega))
    have eb : ∀ Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) CohField,
        padWin Q ((j + t) * p) w = Q.submatrix (strideWindow hb) (strideWindow hb) := by
      intro Q
      rw [hsum]; exact padWin_eq Q hb
    change pathEdge T (Shields.toeplitzLower (cc false t q) (w + 1))
        (padWin (Qm false) (j * p) w) (padWin (Qm false) ((j + t) * p) w) +
      pathEdge T (Shields.toeplitzLower (cc true t q) (w + 1))
        (padWin (Qm true) (j * p) w) (padWin (Qm true) ((j + t) * p) w) =
      pathEdge T (Shields.toeplitzLower (ff false t q) (w + 1))
        (padWin (Qs false) (j * p) w) (padWin (Qs false) ((j + t) * p) w) +
      pathEdge T (Shields.toeplitzLower (ff true t q) (w + 1))
        (padWin (Qs true) (j * p) w) (padWin (Qs true) ((j + t) * p) w)
    simp only [Qm, Qs, padSource, cc, ff, dif_pos hu, ea, eb]
    exact h
  have hEnd : ∀ q < w + 1, w - c.val < q →
      cc false M q 0 - cc true M q 0 = 0 ∨
        cc false M q 0 - cc true M q 0 = -(cc false 1 q 0 - cc true 1 q 0) := by
    intro q hq hqc
    left
    have hu : M * p + q < N + 1 + 1 := by omega
    obtain ⟨h1, h2⟩ := hmate (hfit M le_rfl) ⟨q, hq⟩ hqc
    have e (Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) CohField)
        (h : Q (strideWindow (hfit M le_rfl) 0) (strideWindow (hfit M le_rfl) ⟨q, hq⟩) = 0) :
        columnCoefficients (Q *ᵥ Pi.single (⟨M * p + q, hu⟩ : Fin (N + 1 + 1)) 1) (M * p + 0) =
          0 := by
      rw [Matrix.mulVec_single_one]
      have hlt : M * p + 0 < N + 1 + 1 := by omega
      simp only [columnCoefficients, dif_pos hlt]
      exact h
    simp only [cc, dif_pos hu, Qm, padSource]
    rw [e _ h1, e _ h2, sub_zero]
  have hF0 := ordinary_boundary_stationary_upper (d := w + 1) (L := M)
    (d0 := w - c.val) A S cc ff (by omega) hNode hSelf hEdge hEnd
    (fun σ j t _ hjt a b hab => hSrc σ j t hjt a b hab)
  -- the source readings are stationary above the diagonal
  have hS : ∀ σ : Bool, ∀ j ≤ M, ∀ a b : Fin (w + 1), a.val + (w - c.val) < b.val →
      S σ j a b = S σ 0 a b := by
    intro σ j
    induction j with
    | zero => intro _ a b _; rfl
    | succ i ih =>
      intro hi a b hab
      have h1 : (S σ (i + 1) - S σ i) a b = 0 := hSrc σ i 1 (by omega) a b hab
      have h2 := ih (by omega) a b hab
      rw [Matrix.sub_apply, sub_eq_zero] at h1
      rw [h1, h2]
  have hTrue : ∀ j ≤ M, ∀ a b : Fin (w + 1), a.val + (w - c.val) < b.val →
      A true j a b = A true 0 a b := by
    intro j hj a b hab
    have e1 := congrFun (congrFun (hNode j hj) a) b
    have e0 := congrFun (congrFun (hNode 0 (Nat.zero_le _)) a) b
    simp only [Matrix.add_apply] at e1 e0
    have f0 := hF0 j hj a b hab
    have g1 := hS false j hj a b hab
    have g2 := hS true j hj a b hab
    linear_combination e1 - e0 - f0 + g1 + g2
  have hband : ∀ σ : Bool, ∀ j, j * p + (w + 1) ≤ N + 1 →
      A σ j = oneTailBand (oneTailOriginalRead H hH hNH σ) p w j := by
    intro σ j hj
    cases σ
    · exact padWin_eq_band_false hH hNH hHTop hj
    · exact padWin_eq_band_true hH hNH hHTop hj
  have hcutH : HasPhysicalSquareCutBefore H (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hcutHr : HasPhysicalSquareCutBefore (rotate H) (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hfit0 : 0 * p + (w + 1) ≤ N + 1 := by
    have : 0 < M * p := Nat.mul_pos (by omega) (by omega)
    omega
  have hrow0 : ∀ σ : Bool, ∀ b : Fin (w + 1),
      oneTailBand (oneTailOriginalRead H hH hNH σ) p w 0 0 b = 0 := by
    intro σ b
    unfold oneTailBand
    cases σ
    · have := window_zero_first_row (oneTailOriginalRead H hH hNH false) (w := w)
        (by simpa using hfit0) (by simpa [oneTailOriginalRead] using hcutH) b
      simpa [oneTailOriginalRead] using this
    · have := window_zero_first_row (oneTailOriginalRead H hH hNH true) (w := w)
        (by simpa using hfit0) (by simpa [oneTailOriginalRead] using hcutHr) b
      simpa [oneTailOriginalRead] using this
  have hjfit : ∀ j, 0 < j → j < M → j * p + (w + 1) ≤ N + 1 := by
    intro j hj0 hjM
    have := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    have h2 : (j + 1) * p = j * p + p := Nat.succ_mul j p
    omega
  have hstat' : ∀ j, 0 < j → j < M → ∀ (σ : Bool) (a b : Fin (w + 1)),
      a.val + (w - c.val) < b.val → A σ j a b = A σ 0 a b := by
    intro j hj0 hjM σ a b hab
    cases σ
    · exact hF0 j (by omega) a b hab
    · exact hTrue j (by omega) a b hab
  refine ⟨?_, ?_⟩
  · intro j hj0 hjM σ b hb
    have hstat : A σ j 0 b = A σ 0 0 b := by
      have hb' : (0 : Fin (w + 1)).val + (w - c.val) < b.val := by simpa using hb
      exact hstat' j hj0 hjM σ 0 b hb'
    rw [← hband σ j (hjfit j hj0 hjM)]
    rw [hstat, hband σ 0 hfit0]
    exact hrow0 σ b
  · intro j hj0 hjM σ a b hab
    rw [← hband σ j (hjfit j hj0 hjM), ← hband σ 0 hfit0]
    exact hstat' j hj0 hjM σ a b hab

/-- **The first row of the difference of the two marked bands vanishes above the terminal span.** -/
theorem mate_band_difference_row_zero {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ) :
    ∃ c : Fin (χ.ω.width + 1),
      (∀ hcF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1),
        BlockCorner.ReaderStart (OneTailActualCap.ofCut _ χ.ω.width hcF) c) ∧
      0 < c.val ∧ c.val < χ.ω.width ∧
      ∀ j, 0 < j → j < span χ.D → ∀ b : Fin (χ.ω.width + 1), χ.ω.width - c.val < b.val →
        (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j -
          oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j) 0 b =
          0 := by
  obtain ⟨c, hcR, hc0, hcw, h, -⟩ := mate_first_row_zero_above_terminal_span hχ hW hHH hI hph hshort
    hF hNF hFTop hH hs hNH hHTop hAE
  refine ⟨c, hcR, hc0, hcw, fun j hj hjM b hb => ?_⟩
  rw [Matrix.sub_apply, h j hj hjM false b hb, h j hj hjM true b hb, sub_zero]

/-- **The marked bands of the mate repeat above the terminal span.**  For each reading, the first
marked band has no entry above the `d`-diagonal that differs from the cap window. -/
theorem mate_band_stationary_above {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ) :
    ∃ c : Fin (χ.ω.width + 1),
      (∀ hcF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1),
        BlockCorner.ReaderStart (OneTailActualCap.ofCut _ χ.ω.width hcF) c) ∧
      0 < c.val ∧ c.val < χ.ω.width ∧
      ∀ j, 0 < j → j < span χ.D → ∀ (σ : Bool) (a b : Fin (χ.ω.width + 1)),
        a.val + (χ.ω.width - c.val) < b.val →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j a b =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 0 a b := by
  obtain ⟨c, hcR, hc0, hcw, -, h⟩ := mate_first_row_zero_above_terminal_span hχ hW hHH hI hph hshort
    hF hNF hFTop hH hs hNH hHTop hAE
  exact ⟨c, hcR, hc0, hcw, h⟩

end MateRowZero

end SkewRestorationBash
