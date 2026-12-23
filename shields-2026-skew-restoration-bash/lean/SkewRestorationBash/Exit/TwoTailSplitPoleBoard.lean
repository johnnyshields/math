/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitOffsetRead
import SkewRestorationBash.Exit.TwoTailSplitSourceCorner
import SkewRestorationBash.Exit.TwoTailSplitFlagsOuter
import SkewRestorationBash.Exit.TwoTailSplitEqEndSchur
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpHeadSchur

/-!
# A window with the words of a connected board is a pole of that board

A window of an original read at an offset `a`, between three square cuts, whose flag words are
those of a connected diagram `U` of span `B`, is occupied at the root of the monic of `U`, and the
connected board of its pole has the cell profile of `U`.  So the right and left coframes of the
pole are the coframes of `U` and of its half-turn.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField)

section PoleBoard

/-- **A normalized connected beta diagram whose rows and columns are the words of a connected
diagram has that diagram's cell profile.** -/
theorem tts_board_profile_eq {U : Diagram} (hU : IsConnectedSkew U) {B r : ℕ}
    (hspan : span U = B) (E : BetaDiagram (r + 1)) (hn : SkewCoframeRigidity.IsNorm E)
    (hc : E.Connected)
    (hrows : ∀ z : ℤ, z ∈ Set.range E.row ↔ (1 ≤ z ∧ z ≤ B ∧ Xw U z = 1))
    (hcols : ∀ z : ℤ, z ∈ Set.range E.col ↔ (0 ≤ z ∧ z < B ∧ Yw U z = 1)) :
    cellProfile U = ⟨r, connectedBetaProfile E hn hc⟩ := by
  classical
  have hX : SkewRibbonPeriod.betaX U = Finset.univ.image E.row := by
    ext z
    rw [SkewRibbonPeriod.mem_betaX_iff_Xw hU, Finset.mem_image]
    have h := hrows z
    rw [hspan]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨i, hi⟩ := h.mpr ⟨h1, by exact_mod_cast h2, h3⟩
      exact ⟨i, Finset.mem_univ _, hi⟩
    · rintro ⟨i, -, hi⟩
      obtain ⟨h1, h2, h3⟩ := h.mp ⟨i, hi⟩
      exact ⟨h1, by exact_mod_cast h2, h3⟩
  have hY : SkewRibbonPeriod.betaY U = Finset.univ.image E.col := by
    ext z
    rw [SkewRibbonPeriod.mem_betaY_iff_Yw hU, Finset.mem_image]
    have h := hcols z
    rw [hspan]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨i, hi⟩ := h.mpr ⟨h1, by exact_mod_cast h2, h3⟩
      exact ⟨i, Finset.mem_univ _, hi⟩
    · rintro ⟨i, -, hi⟩
      obtain ⟨h1, h2, h3⟩ := h.mp ⟨i, hi⟩
      exact ⟨h1, by exact_mod_cast h2, h3⟩
  have hPr := placed_profile_beta_eq E hn hc
  have hPx : (connectedBetaProfile E hn hc).xi = E.row := congrArg BetaDiagram.row hPr
  have hPz : (connectedBetaProfile E hn hc).zeta = E.col := congrArg BetaDiagram.col hPr
  unfold SkewRibbonPeriod.betaX at hX
  unfold SkewRibbonPeriod.betaY at hY
  generalize cellProfile U = a at hX hY ⊢
  obtain ⟨m, P⟩ := a
  have hmr : m = r := by
    have h1 := congrArg Finset.card hX
    rw [Finset.card_image_of_injective _ P.xi_strictAnti.injective,
      Finset.card_image_of_injective _ E.row_strictAnti.injective] at h1
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  subst hmr
  have hxi : P.xi = (connectedBetaProfile E hn hc).xi := by
    rw [hPx]
    exact strictAnti_eq_of_image_eq P.xi_strictAnti E.row_strictAnti hX
  have hze : P.zeta = (connectedBetaProfile E hn hc).zeta := by
    rw [hPz]
    exact strictAnti_eq_of_image_eq P.zeta_strictAnti E.col_strictAnti hY
  rw [Profile.eq_of_beta_eq hxi hze]

/-- **A window with the words of a connected board is occupied at the root of that board's monic,
and the board of its pole has the cell profile of the board.** -/
theorem tts_window_pole {N a B : ℕ} (D : NoTailRead N) (hD : IsConnectedSkew D.diagram)
    (hB : 0 < B) (ha : 0 < a) (h₀ : 0 + (B + 1) ≤ N + 1) (hh : a + (B + 1) ≤ N + 1)
    (hc : HasPhysicalSquareCutBefore D.diagram (B + 1))
    (hl : HasPhysicalSquareCutBefore D.diagram a)
    (hr : HasPhysicalSquareCutBefore D.diagram (a + (B + 1)))
    (cap : OneTailActualCap D.diagram B) {U : Diagram} (hU : IsConnectedSkew U)
    (hspan : span U = B)
    (hword : ∀ k : ℕ, k ≤ B → Xw D.diagram ((a + k : ℕ) : ℤ) = Xw U k ∧
      Yw D.diagram ((a + k : ℕ) : ℤ) = Yw U k)
    (α : markedCapLowerField B)
    (hα : noTailTopEval B (X - C α) = noTailPanelMonic (cellProfile U).2) :
    ∃ (P : Matrix (Fin (B + 1)) (Fin (B + 1)) PhysicalCoframeField) (r : ℕ)
      (E : BetaDiagram (r + 1))
      (Pole : ConnectedMarkedPole (w := B) E
        (liveCapGaugeResidue α cap.lowerInverse cap.no_zero) α P),
      P.map positiveRawEmbedding = D.Q.submatrix (strideWindow hh) (strideWindow hh) ∧
      cellProfile U = ⟨r, connectedBetaProfile E Pole.normalized Pole.connected⟩ ∧
      noTailPanelMonic (connectedBetaProfile E Pole.normalized Pole.connected) =
        noTailTopEval B (X - C α) := by
  classical
  have hcorner : D.Q.submatrix (strideWindow hh) (strideWindow hh) 0 (Fin.last B) =
      -(noTailTopEval B (X - C α))⁻¹ := by
    rw [hα]
    exact tts_window_corner D hD ha hh hl hr hU hspan hword
  obtain ⟨P, V, hP, hV, hdich⟩ := tts_offset_head_read D hB h₀ hh hc hl hr cap α
  rcases hdich with ⟨-, hne⟩ | ⟨-, -, r, E, hE, ⟨Pole⟩, hmon, htop⟩
  · exact absurd hcorner hne
  have hn := Pole.normalized
  have hEw : SkewCoframeRigidity.Coframe.span E = B := Pole.width
  have hrow0 := SkewCoframeRigidity.Coframe.row_zero_eq E hn
  have hrb : ∀ i : Fin (r + 1), 1 ≤ E.row i ∧ E.row i ≤ B := fun i => by
    have h1 := SkewCoframeRigidity.Coframe.col_last_le E i
    have h2 := E.row_nonempty i
    have h3 : E.row i ≤ E.row 0 := E.row_strictAnti.antitone (Fin.zero_le i)
    rw [hn] at h1
    rw [hEw] at hrow0
    omega
  have hcb : ∀ i : Fin (r + 1), 0 ≤ E.col i ∧ E.col i < B := fun i => by
    have h1 := SkewCoframeRigidity.Coframe.col_last_le E i
    have h2 := E.row_nonempty i
    have h3 : E.row i ≤ E.row 0 := E.row_strictAnti.antitone (Fin.zero_le i)
    rw [hn] at h1
    rw [hEw] at hrow0
    omega
  have hwin : ∀ x : Fin (B + 1),
      (strideWindow hh x ∈ Set.range (wholeProperRows (cellProfile D.diagram).2 D.top) ↔
        Xw D.diagram ((a + x.val : ℕ) : ℤ) = 1) ∧
      (strideWindow hh x ∈ Set.range (wholeProperCols (cellProfile D.diagram).2 D.top) ↔
        Yw D.diagram ((a + x.val : ℕ) : ℤ) = 1) := fun x =>
    tts_window_word_iff D hD hh x (by omega)
  have hrows : ∀ z : ℤ, z ∈ Set.range E.row ↔ (1 ≤ z ∧ z ≤ B ∧ Xw U z = 1) := by
    intro z
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨h1, h2⟩ := hrb i
      have hxn : ((E.row i).toNat : ℤ) = E.row i := Int.toNat_of_nonneg (by omega)
      let x : Fin (B + 1) := ⟨(E.row i).toNat, by omega⟩
      have hx : (x.val : ℤ) = E.row i := hxn
      have h3 := ((hE x).1.mpr ⟨i, hx.symm⟩)
      have h4 := (hwin x).1.mp h3
      rw [(hword x.val (by omega)).1] at h4
      rw [← hx]
      exact ⟨by omega, by omega, h4⟩
    · rintro ⟨h1, h2, h3⟩
      have hxn : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
      let x : Fin (B + 1) := ⟨z.toNat, by omega⟩
      have hx : (x.val : ℤ) = z := hxn
      have h4 : Xw D.diagram ((a + x.val : ℕ) : ℤ) = 1 := by
        rw [(hword x.val (by omega)).1, hx]; exact h3
      obtain ⟨i, hi⟩ := (hE x).1.mp ((hwin x).1.mpr h4)
      exact ⟨i, by rw [hi, hx]⟩
  have hcols : ∀ z : ℤ, z ∈ Set.range E.col ↔ (0 ≤ z ∧ z < B ∧ Yw U z = 1) := by
    intro z
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨h1, h2⟩ := hcb i
      have hxn : ((E.col i).toNat : ℤ) = E.col i := Int.toNat_of_nonneg h1
      let x : Fin (B + 1) := ⟨(E.col i).toNat, by omega⟩
      have hx : (x.val : ℤ) = E.col i := hxn
      have h3 := ((hE x).2.mpr ⟨i, hx.symm⟩)
      have h4 := (hwin x).2.mp h3
      rw [(hword x.val (by omega)).2] at h4
      rw [← hx]
      exact ⟨by omega, by omega, h4⟩
    · rintro ⟨h1, h2, h3⟩
      have hxn : (z.toNat : ℤ) = z := Int.toNat_of_nonneg h1
      let x : Fin (B + 1) := ⟨z.toNat, by omega⟩
      have hx : (x.val : ℤ) = z := hxn
      have h4 : Yw D.diagram ((a + x.val : ℕ) : ℤ) = 1 := by
        rw [(hword x.val (by omega)).2, hx]; exact h3
      obtain ⟨i, hi⟩ := (hE x).2.mp ((hwin x).2.mpr h4)
      exact ⟨i, by rw [hi, hx]⟩
  exact ⟨P, r, E, Pole, hP, tts_board_profile_eq hU hspan E hn Pole.connected hrows hcols,
    hmon hn Pole.connected⟩

/-- **The two coframe series of a pole whose board has the cell profile of `U`.** -/
theorem tts_pole_coframes {U : Diagram} (hU : IsConnectedSkew U) {w r : ℕ}
    {E : BetaDiagram (r + 1)} {g : (PowerSeries (markedCapLowerField w))ˣ}
    {α : markedCapLowerField w} {A : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    (P : ConnectedMarkedPole (w := w) E g α A)
    (hprof : cellProfile U = ⟨r, connectedBetaProfile E P.normalized P.connected⟩) :
    ∀ k : ℕ, k ≤ w →
      algebraMap (markedCapLowerField w) PhysicalCoframeField (PowerSeries.coeff k P.right) =
          (cellPhysicalCoframe U).coeff k ∧
        algebraMap (markedCapLowerField w) PhysicalCoframeField (PowerSeries.coeff k P.left) =
          (cellPhysicalCoframe (rotate U)).coeff k := by
  intro k hk
  have e1 : cellPhysicalCoframe U = physicalCoframe E := by
    unfold cellPhysicalCoframe
    rw [hprof]
    exact congrArg physicalCoframe (placed_profile_beta_eq E P.normalized P.connected)
  have e2 : cellPhysicalCoframe (rotate U) = physicalCoframe E.rotation := by
    unfold cellPhysicalCoframe
    rw [cellProfile_rotate hU, hprof]
    change physicalCoframe (profileBetaDiagram (connectedBetaProfile E P.normalized
      P.connected).rotate) = _
    rw [profileBetaDiagram_rotate, placed_profile_beta_eq E P.normalized P.connected]
  rw [e1, e2]
  exact ⟨P.right_coeff ⟨k, by omega⟩, P.left_coeff ⟨k, by omega⟩⟩

end PoleBoard

end SkewRestorationBash
