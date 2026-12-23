/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionSumsEr.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionLowEnds
import SkewRestorationClock.Operators.HeadsBothPole

/-!
# The initial heads of a strip depend only on the end windows of the board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`eq:two-frames`): "the common initial sums".

The head block at the window `0` of the global projection of the proper board of a composite
`ω ∘ A` is the projection of the padded inverse `blk L 0 0 (w + 1)`, which is determined by its
flags, the first window selection of the board (`blk_projOp_zero_eq`).  The head block of the
turned board is that of the turn of the last window block, determined by the last window selection
(`blk_projOp_antiT_zero_eq`).  For two composites `ω₁ ∘ A₁`, `ω₂ ∘ A₂` whose boards have the end
windows of the same board `P` (`LowEnds`), `neutralHead_zero_eq` and `neutralHeadTurn_zero_eq` say
that the neutral heads at block `0` and the turned ones coincide.  Consequently the sum of the
initial heads of a child and its turn is the sum of the initial head of any source end of the left
read and the turned initial head of any source end of the right read, with no relation between the
outers (`hsum_unequal`): the identity needs no equality of the spans or of the Schur functions
of the child and of the source ends.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

set_option maxHeartbeats 2000000

/-- Two window selections with the same positions are equal. -/
theorem winSel_zero_eq_of_posSet {m₁ m₂ w : ℕ} (hw₁ : 0 + (w + 1) ≤ m₁ + 1)
    (hw₂ : 0 + (w + 1) ≤ m₂ + 1) {C₁ : Finset (Fin (m₁ + 1))} {C₂ : Finset (Fin (m₂ + 1))}
    (h : ∀ c < w + 1, c ∈ posSet C₁ ↔ c ∈ posSet C₂) :
    winSel 0 w hw₁ C₁ = winSel 0 w hw₂ C₂ := by
  ext j
  have hj := j.2
  have a := mem_posSet_winSel_zero hw₁ C₁ (c := (j : ℕ)) hj
  have b := mem_posSet_winSel_zero hw₂ C₂ (c := (j : ℕ)) hj
  have key : ∀ {k : ℕ} (X : Finset (Fin (k + 1))) (j : Fin (k + 1)), (j : ℕ) ∈ posSet X ↔ j ∈ X :=
    fun X j => ⟨fun ⟨_, h⟩ => h, fun h => ⟨j.2, h⟩⟩
  rw [← key, ← key, a, b]
  exact h _ hj

/-- **The head block at the window `0` of the global projection depends only on the first window
selection.** -/
theorem blk_projOp_zero_eq {m₁ m₂ w : ℕ} {L₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) LambdaField}
    {L₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) LambdaField} {C₁ I₁ : Finset (Fin (m₁ + 1))}
    {C₂ I₂ : Finset (Fin (m₂ + 1))} (hL₁ : IsPaddedInverse (mulMat m₁ jtSeries) L₁ C₁ I₁)
    (hL₂ : IsPaddedInverse (mulMat m₂ jtSeries) L₂ C₂ I₂) (h0₁ : (0 : Fin (m₁ + 1)) ∉ C₁)
    (h0₂ : (0 : Fin (m₂ + 1)) ∉ C₂) (hw₁ : 0 + (w + 1) ≤ m₁ + 1) (hw₂ : 0 + (w + 1) ≤ m₂ + 1)
    (c₁ : IsCut L₁ (0 + (w + 1))) (c₂ : IsCut L₂ (0 + (w + 1)))
    (hC : ∀ c < w + 1, c ∈ posSet C₁ ↔ c ∈ posSet C₂)
    (hI : ∀ c < w + 1, c ∈ posSet I₁ ↔ c ∈ posSet I₂) :
    Operators.blk (projOp m₁ L₁ jtSeries) 0 0 (w + 1) =
      Operators.blk (projOp m₂ L₂ jtSeries) 0 0 (w + 1) := by
  have c₁' : IsCut L₁ (w + 1) := by rwa [zero_add] at c₁
  have c₂' : IsCut L₂ (w + 1) := by rwa [zero_add] at c₂
  rw [blk_projOp_local_unit hL₁ h0₁ hw₁ (isCut_zero' L₁) c₁ c₁',
    blk_projOp_local_unit hL₂ h0₂ hw₂ (isCut_zero' L₂) c₂ c₂']
  have p₁ : IsPaddedInverse (mulMat w jtSeries) (Operators.blk L₁ 0 0 (w + 1))
      (winSel 0 w hw₁ C₁) (winSel 0 w hw₁ I₁) :=
    isPaddedInverse_blk hL₁ hw₁ (isCut_zero' L₁) c₁
  have p₂ : IsPaddedInverse (mulMat w jtSeries) (Operators.blk L₂ 0 0 (w + 1))
      (winSel 0 w hw₂ C₂) (winSel 0 w hw₂ I₂) :=
    isPaddedInverse_blk hL₂ hw₂ (isCut_zero' L₂) c₂
  rw [← winSel_zero_eq_of_posSet hw₁ hw₂ hC, ← winSel_zero_eq_of_posSet hw₁ hw₂ hI] at p₂
  rw [p₁.unique p₂]

/-- **The head block at the window `0` of the turned board depends only on the last window block.** -/
theorem blk_projOp_antiT_zero_eq {m₁ m₂ w : ℕ}
    {L₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) LambdaField}
    {L₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) LambdaField} {C₁ I₁ : Finset (Fin (m₁ + 1))}
    {C₂ I₂ : Finset (Fin (m₂ + 1))} (hL₁ : IsPaddedInverse (mulMat m₁ jtSeries) L₁ C₁ I₁)
    (hL₂ : IsPaddedInverse (mulMat m₂ jtSeries) L₂ C₂ I₂) (hl₁ : Fin.last m₁ ∉ I₁)
    (hl₂ : Fin.last m₂ ∉ I₂) (hw₁ : w ≤ m₁) (hw₂ : w ≤ m₂) (c₁ : IsCut L₁ (m₁ - w))
    (c₂ : IsCut L₂ (m₂ - w))
    (hB : Operators.blk L₁ (m₁ - w) (m₁ - w) (w + 1) =
      Operators.blk L₂ (m₂ - w) (m₂ - w) (w + 1)) :
    Operators.blk (projOp m₁ (antiT L₁) jtSeries) 0 0 (w + 1) =
      Operators.blk (projOp m₂ (antiT L₂) jtSeries) 0 0 (w + 1) := by
  have key : ∀ {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
      {C I : Finset (Fin (m + 1))}, IsPaddedInverse (mulMat m jtSeries) L C I →
      Fin.last m ∉ I → w ≤ m → IsCut L (m - w) →
      Operators.blk (projOp m (antiT L) jtSeries) 0 0 (w + 1) =
        projOpOf (antiT (Operators.blk L (m - w) (m - w) (w + 1))) jtSeries
          (unitU w (antiT (Operators.blk L (m - w) (m - w) (w + 1))) jtSeries) := by
    intro m L C I hL hl hw c
    have hLT := isPaddedInverse_antiT (H := jtSeries) hL
    have h0T : (0 : Fin (m + 1)) ∉ I.map Fin.revPerm.toEmbedding := by
      intro h
      rw [Cell.mem_map_rev, Fin.rev_zero] at h
      exact hl h
    have cT : IsCut (antiT L) (w + 1) :=
      Cell.isCut_antiT_of L (by rwa [show m + 1 - (w + 1) = m - w by omega])
    have hba : Operators.blk (antiT L) 0 0 (w + 1) =
        antiT (Operators.blk L (m - w) (m - w) (w + 1)) :=
      blk_antiT L (a := m - w) (a' := 0) (by omega)
    have := blk_projOp_local_unit hLT h0T (a := 0) (w := w) (by omega) (isCut_zero' _)
      (by rwa [zero_add]) cT
    rw [hba] at this
    exact this
  rw [key hL₁ hl₁ hw₁ c₁, key hL₂ hl₂ hw₂ c₂, hB]

/-- **The last window blocks of two boards with the same last window selection agree.** -/
theorem blk_last_eq {m₁ m₂ w : ℕ} {L₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) LambdaField}
    {L₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) LambdaField} {C₁ I₁ : Finset (Fin (m₁ + 1))}
    {C₂ I₂ : Finset (Fin (m₂ + 1))} (hL₁ : IsPaddedInverse (mulMat m₁ jtSeries) L₁ C₁ I₁)
    (hL₂ : IsPaddedInverse (mulMat m₂ jtSeries) L₂ C₂ I₂) (hw₁ : (m₁ - w) + (w + 1) ≤ m₁ + 1)
    (hw₂ : (m₂ - w) + (w + 1) ≤ m₂ + 1) (c₁ : IsCut L₁ (m₁ - w)) (c₂ : IsCut L₂ (m₂ - w))
    (hC : winSel (m₁ - w) w hw₁ C₁ = winSel (m₂ - w) w hw₂ C₂)
    (hI : winSel (m₁ - w) w hw₁ I₁ = winSel (m₂ - w) w hw₂ I₂) :
    Operators.blk L₁ (m₁ - w) (m₁ - w) (w + 1) = Operators.blk L₂ (m₂ - w) (m₂ - w) (w + 1) := by
  have p₁ : IsPaddedInverse (mulMat w jtSeries) (Operators.blk L₁ (m₁ - w) (m₁ - w) (w + 1))
      (winSel (m₁ - w) w hw₁ C₁) (winSel (m₁ - w) w hw₁ I₁) :=
    isPaddedInverse_blk hL₁ hw₁ c₁
      (by rw [show m₁ - w + (w + 1) = m₁ + 1 by omega]; exact Cell.isCut_top _)
  have p₂ : IsPaddedInverse (mulMat w jtSeries) (Operators.blk L₂ (m₂ - w) (m₂ - w) (w + 1))
      (winSel (m₂ - w) w hw₂ C₂) (winSel (m₂ - w) w hw₂ I₂) :=
    isPaddedInverse_blk hL₂ hw₂ c₂
      (by rw [show m₂ - w + (w + 1) = m₂ + 1 by omega]; exact Cell.isCut_top _)
  rw [← hC, ← hI] at p₂
  exact p₁.unique p₂

variable {p : ℕ} {ω₁ ω₂ : MarkedInner} {A₁ A₂ : Diagram} {n : ℕ} {P : Profile n}

/-- **The neutral head at the block `0` depends only on the first window of the board.** -/
theorem neutralHead_zero_eq (hω₁ : ω₁.IsLegal) (hp₁ : ω₁.period = p) (hf : 2 ≤ p)
    (hA₁ : IsConnectedSkew A₁) (hω₂ : ω₂.IsLegal) (hp₂ : ω₂.period = p)
    (hA₂ : IsConnectedSkew A₂) (hw : ω₂.width = ω₁.width)
    (hl₁ : LowEnds (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
      ω₁ p A₁)
    (hl₂ : LowEnds (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
      ω₂ p A₂) :
    castMat hw (neutralHead ω₂ A₂ p 0) = neutralHead ω₁ A₁ p 0 := by
  symm
  unfold neutralHead
  simp only [Nat.zero_mul]
  rw [castMat_blk hw]
  obtain ⟨hL₁, h0₁, -⟩ := bdL_facts (ω₁.compose A₁)
  obtain ⟨hL₂, h0₂, -⟩ := bdL_facts (ω₂.compose A₂)
  have hs₁ := strip_span hω₁ hp₁ hA₁
  have hs₂ := strip_span hω₂ hp₂ hA₂
  have hw₁ := width_lt_of_legal hω₁ hp₁
  have hpos₁ := Words.span_pos hA₁
  have hpos₂ := Words.span_pos hA₂
  refine blk_projOp_zero_eq hL₁ hL₂ h0₁ h0₂ (by rw [hs₁]; nlinarith) (by rw [hs₂, hw]; nlinarith)
    (isCut_head_zero hω₁ hp₁ hf hA₁) (by have := isCut_head_zero hω₂ hp₂ hf hA₂; rwa [hw] at this)
    (fun c hc => (hl₁.1 c hc).symm.trans (hl₂.1 c (by rw [hw]; exact hc)))
    (fun c hc => (hl₁.2.1 c hc).symm.trans (hl₂.2.1 c (by rw [hw]; exact hc)))

/-- **The turned neutral head at the block `0` depends only on the last window of the board.** -/
theorem neutralHeadTurn_zero_eq (hω₁ : ω₁.IsLegal) (hp₁ : ω₁.period = p) (hf : 2 ≤ p)
    (hA₁ : IsConnectedSkew A₁) (hω₂ : ω₂.IsLegal) (hp₂ : ω₂.period = p)
    (hA₂ : IsConnectedSkew A₂) (hw : ω₂.width = ω₁.width)
    (hl₁ : LowEnds (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
      ω₁ p A₁)
    (hl₂ : LowEnds (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
      ω₂ p A₂) :
    castMat hw (neutralHeadTurn ω₂ A₂ p 0) = neutralHeadTurn ω₁ A₁ p 0 := by
  symm
  unfold neutralHeadTurn
  simp only [Nat.zero_mul]
  rw [castMat_blk hw]
  obtain ⟨hL₁, h0₁, hlast₁⟩ := bdL_facts (ω₁.compose A₁)
  obtain ⟨hL₂, h0₂, hlast₂⟩ := bdL_facts (ω₂.compose A₂)
  have hs₁ := strip_span hω₁ hp₁ hA₁
  have hs₂ := strip_span hω₂ hp₂ hA₂
  have hw₁ := width_lt_of_legal hω₁ hp₁
  have hpos₁ := Words.span_pos hA₁
  have hpos₂ := Words.span_pos hA₂
  have e₁ : Prof.span (cellProfile (ω₁.compose A₁)).2 - ω₁.width = span A₁ * p := by
    rw [hs₁]; omega
  have e₂ : Prof.span (cellProfile (ω₂.compose A₂)).2 - ω₁.width = span A₂ * p := by
    rw [hs₂, hw]; omega
  have c₁ : IsCut (bdL (ω₁.compose A₁))
      (Prof.span (cellProfile (ω₁.compose A₁)).2 - ω₁.width) := by
    rw [e₁]; exact isCut_head_last hω₁ hp₁ hf hA₁
  have c₂ : IsCut (bdL (ω₂.compose A₂))
      (Prof.span (cellProfile (ω₂.compose A₂)).2 - ω₁.width) := by
    rw [e₂]; exact isCut_head_last hω₂ hp₂ hf hA₂
  obtain ⟨hP₁, hQ₁, tC₁, tI₁⟩ := hl₁.2.2
  have t₂ : ∃ (hP : (Prof.span P - ω₁.width) + (ω₁.width + 1) ≤ Prof.span P + 1)
      (hQ : span A₂ * p + (ω₁.width + 1) ≤ Prof.span (cellProfile (ω₂.compose A₂)).2 + 1),
      winSel (Prof.span P - ω₁.width) ω₁.width hP
        (Finset.univ.image (Prof.properCol P)) =
        winSel (span A₂ * p) ω₁.width hQ
          (Finset.univ.image (Prof.properCol (cellProfile (ω₂.compose A₂)).2)) ∧
      winSel (Prof.span P - ω₁.width) ω₁.width hP
        (Finset.univ.image (Prof.properRow P)) =
        winSel (span A₂ * p) ω₁.width hQ
          (Finset.univ.image (Prof.properRow (cellProfile (ω₂.compose A₂)).2)) := by
    have key : ∀ w : ℕ, ω₂.width = w →
        ∃ (hP : (Prof.span P - w) + (w + 1) ≤ Prof.span P + 1)
          (hQ : span A₂ * p + (w + 1) ≤ Prof.span (cellProfile (ω₂.compose A₂)).2 + 1),
          winSel (Prof.span P - w) w hP (Finset.univ.image (Prof.properCol P)) =
            winSel (span A₂ * p) w hQ
              (Finset.univ.image (Prof.properCol (cellProfile (ω₂.compose A₂)).2)) ∧
          winSel (Prof.span P - w) w hP (Finset.univ.image (Prof.properRow P)) =
            winSel (span A₂ * p) w hQ
              (Finset.univ.image (Prof.properRow (cellProfile (ω₂.compose A₂)).2)) := by
      intro w h
      subst h
      exact hl₂.2.2
    exact key _ hw
  obtain ⟨hP₂, hQ₂, tC₂, tI₂⟩ := t₂
  have hwin₁ : (Prof.span (cellProfile (ω₁.compose A₁)).2 - ω₁.width) + (ω₁.width + 1) ≤
      Prof.span (cellProfile (ω₁.compose A₁)).2 + 1 := by rw [hs₁]; omega
  have hwin₂ : (Prof.span (cellProfile (ω₂.compose A₂)).2 - ω₁.width) + (ω₁.width + 1) ≤
      Prof.span (cellProfile (ω₂.compose A₂)).2 + 1 := by rw [hs₂, hw]; omega
  have f₁C := winSel_congr_idx e₁ hwin₁ hQ₁
    (Finset.univ.image (Prof.properCol (cellProfile (ω₁.compose A₁)).2))
  have f₁I := winSel_congr_idx e₁ hwin₁ hQ₁
    (Finset.univ.image (Prof.properRow (cellProfile (ω₁.compose A₁)).2))
  have f₂C := winSel_congr_idx e₂ hwin₂ hQ₂
    (Finset.univ.image (Prof.properCol (cellProfile (ω₂.compose A₂)).2))
  have f₂I := winSel_congr_idx e₂ hwin₂ hQ₂
    (Finset.univ.image (Prof.properRow (cellProfile (ω₂.compose A₂)).2))
  refine blk_projOp_antiT_zero_eq hL₁ hL₂ hlast₁ hlast₂ (by rw [hs₁]; omega)
    (by rw [hs₂, hw]; omega) c₁ c₂ (blk_last_eq hL₁ hL₂ hwin₁ hwin₂ c₁ c₂ ?_ ?_)
  · exact f₁C.trans ((tC₁.symm.trans tC₂).trans f₂C.symm)
  · exact f₁I.trans ((tI₁.symm.trans tI₂).trans f₂I.symm)

/-- The head block of the board of a half-turned composite is that of the turned board. -/
theorem blk_zero_rotate_compose (hω : ω₁.IsLegal) (hA : IsConnectedSkew A₁) (w' : ℕ) :
    Operators.blk (projOp (Prof.span (cellProfile (ω₁.rotate.compose (rotate A₁))).2)
        (bdL (ω₁.rotate.compose (rotate A₁))) jtSeries) 0 0 (w' + 1) =
      Operators.blk (projOp (Prof.span (cellProfile (ω₁.compose A₁)).2)
        (antiT (bdL (ω₁.compose A₁))) jtSeries) 0 0 (w' + 1) := by
  rw [MarkedInner.rotate_compose hA.2.1 ω₁]
  exact blk_projOp_rotate (hω.isConnectedSkew_compose hA) w' 0

/-- The head block of the turned board of a half-turned composite is that of the board. -/
theorem blk_zero_antiT_rotate_compose (hω : ω₁.IsLegal) (hA : IsConnectedSkew A₁) (w' : ℕ) :
    Operators.blk (projOp (Prof.span (cellProfile (ω₁.rotate.compose (rotate A₁))).2)
        (antiT (bdL (ω₁.rotate.compose (rotate A₁)))) jtSeries) 0 0 (w' + 1) =
      Operators.blk (projOp (Prof.span (cellProfile (ω₁.compose A₁)).2)
        (bdL (ω₁.compose A₁)) jtSeries) 0 0 (w' + 1) := by
  rw [MarkedInner.rotate_compose hA.2.1 ω₁]
  have h := blk_projOp_rotate (D := rotate (ω₁.compose A₁))
    (SkewGluing.isConnectedSkew_rotate (hω.isConnectedSkew_compose hA)) w' 0
  rw [SkewGluing.rotate_rotate] at h
  exact h.symm

/-- **The common initial sums with unequal source ends.**  The child is the strip of the half-turned
mark `ω_K^*` over `A_K^*`, the left source end is `ω_L ∘ D_L`, the right one is the half-turn of
`ω_L ∘ D_R`; the boards of `ω_L ∘ D_L`, `ω_L ∘ D_R`, `ω_K ∘ A_K` all have the end windows of `P`
(`LowEnds`).  No relation between `D_L`, `D_R`, `A_K` is needed. -/
theorem hsum_unequal {ωL ωK ωE ωR : MarkedInner} {DL DR AK AE AR : Diagram}
    (hωL : ωL.IsLegal) (hpL : ωL.period = p) (hf : 2 ≤ p) (hωK : ωK.IsLegal)
    (hpK : ωK.period = p) (hDL : IsConnectedSkew DL) (hDR : IsConnectedSkew DR)
    (hAK : IsConnectedSkew AK) (hE : ωE = ωK.rotate) (hAE : AE = rotate AK)
    (hR : ωR = ωL.rotate) (hAR : AR = rotate DR) (hwK : ωE.width = ωL.width)
    (hwR : ωR.width = ωL.width) (hwK' : ωK.width = ωL.width)
    (hlL : LowEnds (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
      ωL p DL)
    (hlR : LowEnds (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
      ωL p DR)
    (hlK : LowEnds (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
      ωK p AK) :
    castMat hwK (neutralHeadTurn ωE AE p 0) + castMat hwK (neutralHead ωE AE p 0) =
      neutralHead ωL DL p 0 + castMat hwR (neutralHead ωR AR p 0) := by
  subst hE hAE hR hAR
  have f1 := neutralHead_zero_eq (P := P) hωL hpL hf hDL hωK hpK hAK hwK' hlL hlK
  have f2 := neutralHeadTurn_zero_eq (P := P) hωL hpL hf hDR hωK hpK hAK hwK' hlR hlK
  unfold neutralHead at f1
  unfold neutralHeadTurn at f2
  unfold neutralHead neutralHeadTurn
  simp only [Nat.zero_mul] at f1 f2 ⊢
  rw [castMat_blk hwK'] at f1 f2
  rw [castMat_blk hwK, castMat_blk hwK, castMat_blk hwR,
    blk_zero_antiT_rotate_compose hωK hAK, blk_zero_rotate_compose hωK hAK,
    blk_zero_rotate_compose hωL hDR, f1, f2]

end SkewRestorationClock.Grid
