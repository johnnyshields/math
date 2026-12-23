/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailPairWiring
import SkewRestorationBash.Exit.OneTailTerminalSupport
import SkewRestorationBash.Exit.OneTailTerminalReflect
import SkewRestorationBash.Exit.PaddedStrideEdge
import SkewRestorationBash.OrdinaryOneTailEntrance

/-!
# The terminal first row of the specified mate vanishes beyond the terminal span

The padded normalized wholes of the specified mate and of its half-turn have, in the terminal
window at \(Mp\), a first row that vanishes in the columns beyond \(w-c\), where \(c\) is the start
of the last square component of the source cap.  It is the half-turn of the vanishing of the last
columns of the two mate caps below \(c\).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section TerminalPair

variable {n : ℕ}

theorem whole_normalized_congr (P₁ P₂ : Σ k, Profile k) (e : P₁ = P₂)
    (h₁ : P₁.2.xi 0 = ((n + 1 : ℕ) : ℤ)) (h₂ : P₂.2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    (wholePhysicalCoframeCap P₁.2 h₁).normalized =
      (wholePhysicalCoframeCap P₂.2 h₂).normalized := by
  subst e
  rfl

theorem padded_whole_congr {r : ℕ} {P P' : Profile r} (e : P = P')
    (h : P.xi 0 = ((n + 1 : ℕ) : ℤ)) (h' : P'.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    paddedWholeCoframeCap P h = paddedWholeCoframeCap P' h' := by
  subst e
  rfl

theorem oneTailBand_zero_eq {N p w : ℕ} (D : NoTailRead N) (h0 : 0 + (w + 1) ≤ N + 1) :
    oneTailBand D p w 0 = D.Q.submatrix (strideWindow h0) (strideWindow h0) := by
  unfold oneTailBand noTailWindow
  have h0' : 0 * p + (w + 1) ≤ N + 1 := by rw [Nat.zero_mul]; exact h0
  rw [dite_eq_left h0']
  congr 1 <;> (funext x; apply Fin.ext; simp [strideWindow])

/-- **The terminal first row of the specified mate, from the vanishing of the mate cap
columns.**  If the last columns of the normalized caps of the mate and of its half-turn vanish
above \(c\), the first rows of the terminal windows of the padded wholes vanish beyond
\(w-c\). -/
theorem mate_terminal_first_row_zero_of_vanish {F H : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur F = cellSchur H) (hNH : span H = N + 1)
    (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ)) :
    ∀ (c : Fin (χ.ω.width + 1))
    (hvan : ∀ (hcH : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
      (hcHr : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1))
      (a : Fin (χ.ω.width + 1)), a.val < c.val →
      liveCapNormalized (OneTailActualCap.ofCut H χ.ω.width hcH).physicalBoard.inverse
          (OneTailActualCap.ofCut H χ.ω.width hcH).no_zero a (Fin.last χ.ω.width) = 0 ∧
        liveCapNormalized (OneTailActualCap.ofCut (rotate H) χ.ω.width hcHr).physicalBoard.inverse
          (OneTailActualCap.ofCut (rotate H) χ.ω.width hcHr).no_zero a
          (Fin.last χ.ω.width) = 0),
    ∀ (hA : span χ.D * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 + 1)
      (j : Fin (χ.ω.width + 1)), χ.ω.width - c.val < j.val →
      (paddedWholeCoframeCap (cellProfile H).2 hHTop).normalized
          (strideWindow hA 0) (strideWindow hA j) = 0 ∧
      (paddedWholeCoframeCap (cellProfile H).2.rotate
          ((profile_rotate_top (cellProfile H).2).trans hHTop)).normalized
          (strideWindow hA 0) (strideWindow hA j) = 0 := by
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  intro c hvan hA j hj
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hEq
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNH.symm.trans hHspan
  have hcH : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hcHr : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  let H₁ := OneTailActualCap.ofCut H χ.ω.width hcH
  let H₂ := OneTailActualCap.ofCut (rotate H) χ.ω.width hcHr
  have hvan := hvan hcH hcHr
  have hpos : 0 < M * p := Nat.mul_pos (by omega) (by omega)
  have hB0 : 0 + (w + 1) ≤ N + 1 := by omega
  have hB : 0 + (w + 1) ≤ N + 1 + 1 := by omega
  let G := (cellProfile H).2
  have hGr : G.rotate.xi 0 = ((N + 1 : ℕ) : ℤ) := (profile_rotate_top G).trans hHTop
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ := padded_actual_grid_window_cuts hH hN (j := M) le_rfl hHTop
    cH cHr
  obtain ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩ := padded_actual_grid_window_cuts hH hN (j := 0)
    (Nat.zero_le _) hHTop cH cHr
  -- the window of the rotated reading at zero
  let D₀ := oneTailOriginalRead H hH hNH false
  let D₁ := oneTailOriginalRead H hH hNH true
  have hd₀ : D₀.diagram = H := rfl
  have hd₁ : D₁.diagram = rotate H := rfl
  have e₀ := ordinary_one_tail_actual_cap_window_map D₀ hN hwp hM cH H₁
  have e₁ := ordinary_one_tail_actual_cap_window_map D₁ hN hwp hM cHr H₂
  have hY₀ : ∀ a : Fin (w + 1), a.val < c.val →
      (wholePhysicalCoframeCap G hHTop).normalized.submatrix (strideWindow hB0)
        (strideWindow hB0) a (Fin.last w) = 0 := by
    intro a ha
    have h1 := congrFun (congrFun e₀ a) (Fin.last w)
    rw [oneTailBand_zero_eq D₀ hB0, ← wholeCap_normalized_eq_Q] at h1
    refine Eq.trans h1.symm ?_
    exact (congrArg positiveRawEmbedding (hvan a ha).1).trans (map_zero _)
  have hY₁ : ∀ a : Fin (w + 1), a.val < c.val →
      (wholePhysicalCoframeCap G.rotate hGr).normalized.submatrix (strideWindow hB0)
        (strideWindow hB0) a (Fin.last w) = 0 := by
    intro a ha
    have h1 := congrFun (congrFun e₁ a) (Fin.last w)
    rw [oneTailBand_zero_eq D₁ hB0, ← wholeCap_normalized_eq_Q] at h1
    have h2 := whole_normalized_congr (n := N) (cellProfile D₁.diagram) ⟨_, G.rotate⟩
      (cellProfile_rotate hH) D₁.top hGr
    rw [h2] at h1
    refine Eq.trans h1.symm ?_
    exact (congrArg positiveRawEmbedding (hvan a ha).2).trans (map_zero _)
  have hGrr : G.rotate.rotate = G := Profile.rotate_rotate G
  constructor
  · exact terminal_first_row_of_cap_support G hHTop hN hA hB hB0
      (padded_negativeInverse_cut G hHTop _ a₁) (by
        have := padded_negativeInverse_cut G.rotate hGr (0 * p + (w + 1)) b₂'
        simpa only [Nat.zero_mul, Nat.zero_add] using this) c.val hY₁ j hj
  · have hq : (profile_rotate_top G.rotate).trans hGr = (profile_rotate_top G.rotate).trans hGr :=
      rfl
    refine terminal_first_row_of_cap_support G.rotate hGr hN hA hB hB0
      (padded_negativeInverse_cut G.rotate hGr _ b₁) ?_ c.val ?_ j hj
    · have hz := padded_whole_congr (n := N) hGrr ((profile_rotate_top G.rotate).trans hGr) hHTop
      rw [hz]
      have := padded_negativeInverse_cut G hHTop (0 * p + (w + 1)) a₂'
      simpa only [Nat.zero_mul, Nat.zero_add] using this
    · intro a ha
      have h2 := whole_normalized_congr (n := N) ⟨_, G.rotate.rotate⟩ ⟨_, G⟩
        (by simp [hGrr]) ((profile_rotate_top G.rotate).trans hGr) hHTop
      rw [h2]
      exact hY₀ a ha


/-- **The terminal first row of the specified mate.**  The first rows of the terminal windows of
the padded normalized wholes of the mate and of its half-turn vanish in the columns beyond
\(w-c\). -/
theorem mate_terminal_first_row_zero {F H : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur F = cellSchur H) {s : ℤ} (hph : χ.ω.IsPhases s 0)
    (hshort : s < χ.ω.widthZ) (hNH : span H = N + 1)
    (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ)) :
    ∃ c : ℕ, 0 < c ∧ c < χ.ω.width ∧
      ∀ (hA : span χ.D * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 + 1)
        (j : Fin (χ.ω.width + 1)), χ.ω.width - c < j.val →
        (paddedWholeCoframeCap (cellProfile H).2 hHTop).normalized
            (strideWindow hA 0) (strideWindow hA j) = 0 ∧
        (paddedWholeCoframeCap (cellProfile H).2.rotate
            ((profile_rotate_top (cellProfile H).2).trans hHTop)).normalized
            (strideWindow hA 0) (strideWindow hA j) = 0 := by
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hEq
  have hcH : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hcHr : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  obtain ⟨c, hc0, hcw, hvan⟩ := BlockCorner.original_pair_support hχ hW hHH hI hH hEq hph hshort
    (OneTailActualCap.ofCut H χ.ω.width hcH) (OneTailActualCap.ofCut (rotate H) χ.ω.width hcHr)
  exact ⟨c.val, hc0, hcw, mate_terminal_first_row_zero_of_vanish hχ hW hI hH hEq hNH hHTop c
    (fun _ _ => hvan)⟩

end TerminalPair

end SkewRestorationBash
