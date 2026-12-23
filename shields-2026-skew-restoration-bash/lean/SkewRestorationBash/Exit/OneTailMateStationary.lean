/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailSourceBoundary
import SkewRestorationBash.Exit.OneTailBoundaryUpper
import SkewRestorationBash.Exit.PaddedStrideEdge

/-!
# Stationarity of the specified mate above the terminal span

For the all-east one-tail source and its specified mate, every entry of the padded mate window
above offset \(w-c\) is the same at every grid site, where \(c\) is the start of the last square
component of the source cap.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

section MateStationary

variable {n : ℕ}

theorem padWin_add_eq {Q₁ Q₂ Q₃ Q₄ : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) CohField}
    {a w : ℕ} (h : Q₁ + Q₂ = Q₃ + Q₄) :
    padWin Q₁ a w + padWin Q₂ a w = padWin Q₃ a w + padWin Q₄ a w := by
  unfold padWin
  by_cases ha : a + (w + 1) ≤ n + 1 + 1
  · simp only [dif_pos ha]
    apply Matrix.ext
    intro i j
    exact congrArg (fun X : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) CohField =>
      X (strideWindow ha i) (strideWindow ha j)) h
  · simp [dif_neg ha]

/-- **Stationarity of the mate above the terminal span.** -/
theorem mate_stationary_above_terminal_span {χ : Chart} {H : Diagram} {N : ℕ}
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
      ∀ j, j ≤ span χ.D → ∀ a b : Fin (χ.ω.width + 1), a.val + (χ.ω.width - c.val) < b.val →
        padWin (padSource (cellProfile H).2 hHTop false) (j * χ.ω.period.toNat) χ.ω.width a b =
          padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat)
            χ.ω.width a b := by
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
  exact fun j hj a b hab => ordinary_boundary_stationary_upper (d := w + 1) (L := M)
    (d0 := w - c.val) A S cc ff (by omega) hNode hSelf hEdge hEnd
    (fun σ j t _ hjt a b hab => hSrc σ j t hjt a b hab) j hj a b hab

end MateStationary

end SkewRestorationBash
