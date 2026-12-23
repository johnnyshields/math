/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitDistinctOcc

/-!
# Boards of poles with one residue tensor, and the words of an occupied window

Two connected poles at one root with one normalized cap gauge and one residue tensor have the same
board.  A window occupied at the root of a connected prime carries a placed copy of that prime at
its offset, with both cuts, and two connected diagrams with the same span and the same words have
the same Schur function.  Boards that are equal make the words of two windows at different offsets
agree.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)

section DistinctPole

/-- **Two connected poles at one root with one gauge and one tensor have one board.** -/
theorem tts_pole_atlas_of_tensor {B r s : ℕ} {D : BetaDiagram (r + 1)} {E : BetaDiagram (s + 1)}
    {g : (PowerSeries (markedCapLowerField B))ˣ} {α : markedCapLowerField B}
    {A N : Matrix (Fin (B + 1)) (Fin (B + 1)) PhysicalCoframeField}
    (P : ConnectedMarkedPole (w := B) D g α A) (Q : ConnectedMarkedPole (w := B) E g α N)
    (hg : PowerSeries.constantCoeff (g : PowerSeries (markedCapLowerField B)) = 1)
    (hT : P.tensor = Q.tensor) : r = s ∧ HEq D E := by
  obtain ⟨hout, -⟩ := trunc_factors_of_normalized_coframe_tensor_eq B (tts_output_const P hg)
    (tts_input_const P hg) (tts_output_const Q hg) (tts_input_const Q hg) hT
  exact tts_pole_atlas_of_output P Q hout

/-- **Two connected diagrams with the same span and the same words have the same Schur
function.** -/
theorem tts_schur_eq_of_words {U V : Diagram} (hU : IsConnectedSkew U) (hV : IsConnectedSkew V)
    (hs : span U = span V)
    (hw : ∀ k : ℕ, k ≤ span U → Xw U k = Xw V k ∧ Yw U k = Yw V k) :
    cellSchur U = cellSchur V := by
  have hX : SkewRibbonPeriod.betaX U = SkewRibbonPeriod.betaX V := by
    ext z
    rw [SkewRibbonPeriod.mem_betaX_iff_Xw hU, SkewRibbonPeriod.mem_betaX_iff_Xw hV, ← hs]
    constructor
    · rintro ⟨h1, h2, h3⟩
      lift z to ℕ using (by omega)
      have hk : z ≤ span U := by exact_mod_cast h2
      exact ⟨h1, h2, by rw [← (hw z hk).1]; exact h3⟩
    · rintro ⟨h1, h2, h3⟩
      lift z to ℕ using (by omega)
      have hk : z ≤ span U := by exact_mod_cast h2
      exact ⟨h1, h2, by rw [(hw z hk).1]; exact h3⟩
  have hY : SkewRibbonPeriod.betaY U = SkewRibbonPeriod.betaY V := by
    ext z
    rw [SkewRibbonPeriod.mem_betaY_iff_Yw hU, SkewRibbonPeriod.mem_betaY_iff_Yw hV, ← hs]
    constructor
    · rintro ⟨h1, h2, h3⟩
      lift z to ℕ using h1
      have hk : z ≤ span U := by exact_mod_cast h2.le
      exact ⟨by positivity, h2, by rw [← (hw z hk).2]; exact h3⟩
    · rintro ⟨h1, h2, h3⟩
      lift z to ℕ using h1
      have hk : z ≤ span U := by exact_mod_cast h2.le
      exact ⟨by positivity, h2, by rw [(hw z hk).2]; exact h3⟩
  exact cellSchur_eq_of_beta hU hV hX hY

/-- **A window occupied at the root of a connected prime carries a placed copy of it.** -/
theorem tts_occupied_placed {N a B r : ℕ} (D : NoTailRead N) (hD : IsConnectedSkew D.diagram)
    (ha : 0 < a) (hh : a + (B + 1) ≤ N + 1)
    (hl : HasPhysicalSquareCutBefore D.diagram a)
    (hr : HasPhysicalSquareCutBefore D.diagram (a + (B + 1)))
    {g : (PowerSeries (markedCapLowerField B))ˣ} {β : markedCapLowerField B}
    {P : Matrix (Fin (B + 1)) (Fin (B + 1)) PhysicalCoframeField} {E : BetaDiagram (r + 1)}
    (Pole : ConnectedMarkedPole (w := B) E g β P)
    (hE : ∀ x : Fin (B + 1),
      (strideWindow hh x ∈ Set.range (wholeProperRows (cellProfile D.diagram).2 D.top) ↔
        (x.val : ℤ) ∈ Set.range E.row) ∧
      (strideWindow hh x ∈ Set.range (wholeProperCols (cellProfile D.diagram).2 D.top) ↔
        (x.val : ℤ) ∈ Set.range E.col))
    {Z : Diagram} (hZ : IsConnectedSkew Z)
    (hmon : noTailPanelMonic (connectedBetaProfile E Pole.normalized Pole.connected) =
      noTailPanelMonic (cellProfile Z).2) :
    OrdinaryPlacedPrivatePrime D ⟨a, by omega⟩ ⟨a + B, by omega⟩ (cellSchur Z) := by
  obtain ⟨hV0c, hV0w, hV0words, -, -⟩ := mixed_pole_board_words D hD ha hh E Pole.normalized
    Pole.connected Pole.width hE
  have hmonV : noTailPanelMonic
      (cellProfile (connectedBetaProfile E Pole.normalized Pole.connected).cells).2 =
      noTailPanelMonic (cellProfile Z).2 := by
    rw [SkewGluing.cellProfile_cells]
    exact hmon
  refine ⟨_, hV0c, ordinary_no_tail_same_monic_schur hV0c hZ hmonV, ?_, hl, hr, ?_⟩
  · simp only [hV0w]
  · intro k hk
    rw [hV0w] at hk
    exact hV0words k hk

/-- **Equal boards at two offsets make the words at the two offsets agree.** -/
theorem tts_trail_words_of_boards {N B p a : ℕ} (D : NoTailRead N)
    (hD : IsConnectedSkew D.diagram) (h1 : a + (B + 1) ≤ N + 1)
    (h2 : p + a + (B + 1) ≤ N + 1) (ha : 0 < a) {r s : ℕ} {E : BetaDiagram (r + 1)}
    {E' : BetaDiagram (s + 1)} (hrs : r = s) (hEE : HEq E E')
    (hE1 : ∀ x : Fin (B + 1),
      (strideWindow h1 x ∈ Set.range (wholeProperRows (cellProfile D.diagram).2 D.top) ↔
        (x.val : ℤ) ∈ Set.range E.row) ∧
      (strideWindow h1 x ∈ Set.range (wholeProperCols (cellProfile D.diagram).2 D.top) ↔
        (x.val : ℤ) ∈ Set.range E.col))
    (hE2 : ∀ x : Fin (B + 1),
      (strideWindow h2 x ∈ Set.range (wholeProperRows (cellProfile D.diagram).2 D.top) ↔
        (x.val : ℤ) ∈ Set.range E'.row) ∧
      (strideWindow h2 x ∈ Set.range (wholeProperCols (cellProfile D.diagram).2 D.top) ↔
        (x.val : ℤ) ∈ Set.range E'.col)) :
    ∀ y : ℕ, y ≤ B →
      (Xw D.diagram ((p + a + y : ℕ) : ℤ) = 1 ↔ Xw D.diagram ((a + y : ℕ) : ℤ) = 1) ∧
      (Yw D.diagram ((p + a + y : ℕ) : ℤ) = 1 ↔ Yw D.diagram ((a + y : ℕ) : ℤ) = 1) := by
  intro y hy
  obtain ⟨hrows, hcols⟩ := tts_range_eq_of_heq hrs hEE
  let z : Fin (B + 1) := ⟨y, by omega⟩
  have hw0 := tts_window_word_iff D hD h1 z (by change 0 < a + y; omega)
  have hw1 := tts_window_word_iff D hD h2 z (by change 0 < p + a + y; omega)
  refine ⟨?_, ?_⟩
  · exact hw1.1.symm.trans (((hE2 z).1).trans ((by rw [hrows] :
      ((z.val : ℤ) ∈ Set.range E'.row) ↔ ((z.val : ℤ) ∈ Set.range E.row)).trans
      (((hE1 z).1).symm.trans hw0.1)))
  · exact hw1.2.symm.trans (((hE2 z).2).trans ((by rw [hcols] :
      ((z.val : ℤ) ∈ Set.range E'.col) ↔ ((z.val : ℤ) ∈ Set.range E.col)).trans
      (((hE1 z).2).symm.trans hw0.2)))

/-- **A reading occupied at one root at two offsets, with one residue tensor, has the same words
at the two offsets.** -/
theorem tts_trail_words_of_poles {N B p a : ℕ} (D : NoTailRead N)
    (hD : IsConnectedSkew D.diagram) (h1 : a + (B + 1) ≤ N + 1)
    (h2 : p + a + (B + 1) ≤ N + 1) (ha : 0 < a) (cap : OneTailActualCap D.diagram B)
    (β : markedCapLowerField B) {r s : ℕ} {E : BetaDiagram (r + 1)} {E' : BetaDiagram (s + 1)}
    {P P' : Matrix (Fin (B + 1)) (Fin (B + 1)) PhysicalCoframeField}
    (Pole : ConnectedMarkedPole (w := B) E
      (liveCapGaugeResidue β cap.lowerInverse cap.no_zero) β P)
    (Pole' : ConnectedMarkedPole (w := B) E'
      (liveCapGaugeResidue β cap.lowerInverse cap.no_zero) β P')
    (hT : Pole.tensor = Pole'.tensor)
    (hE1 : ∀ x : Fin (B + 1),
      (strideWindow h1 x ∈ Set.range (wholeProperRows (cellProfile D.diagram).2 D.top) ↔
        (x.val : ℤ) ∈ Set.range E.row) ∧
      (strideWindow h1 x ∈ Set.range (wholeProperCols (cellProfile D.diagram).2 D.top) ↔
        (x.val : ℤ) ∈ Set.range E.col))
    (hE2 : ∀ x : Fin (B + 1),
      (strideWindow h2 x ∈ Set.range (wholeProperRows (cellProfile D.diagram).2 D.top) ↔
        (x.val : ℤ) ∈ Set.range E'.row) ∧
      (strideWindow h2 x ∈ Set.range (wholeProperCols (cellProfile D.diagram).2 D.top) ↔
        (x.val : ℤ) ∈ Set.range E'.col)) :
    ∀ y : ℕ, y ≤ B →
      (Xw D.diagram ((p + a + y : ℕ) : ℤ) = 1 ↔ Xw D.diagram ((a + y : ℕ) : ℤ) = 1) ∧
      (Yw D.diagram ((p + a + y : ℕ) : ℤ) = 1 ↔ Yw D.diagram ((a + y : ℕ) : ℤ) = 1) := by
  obtain ⟨hrs, hEE⟩ := tts_pole_atlas_of_tensor Pole Pole' (tts_cap_gauge_one cap β) hT
  exact tts_trail_words_of_boards D hD h1 h2 ha hrs hEE hE1 hE2

/-- **A window occupied at a root whose half-turn reading is unoccupied there is the other
reading.**  If the half-turn reading `rdH σ0` carries no placed copy of `π` at the reflected
corner while the reading `rdH τ` carries one at `(x, y)`, then `τ = σ0`. -/
theorem tts_occupant_polarity {N : ℕ} (rdH : Bool → NoTailRead N)
    (hrot : ∀ τ : Bool, (rdH (!τ)).diagram = rotate (rdH τ).diagram)
    (hconn : ∀ τ : Bool, IsConnectedSkew (rdH τ).diagram)
    (hspan : ∀ τ : Bool, span (rdH τ).diagram = N + 1) (σ0 : Bool) (π : Lambda)
    {x y u v : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hxN : x ≤ N) (hyN : y ≤ N)
    (hu : u = N + 1 - y) (hv : v = N + 1 - x) (h0 : seatBit (rdH σ0) u v π = 0) (τ : Bool)
    (hpl : OrdinaryPlacedPrivatePrime (rdH τ) ⟨x, by omega⟩ ⟨y, by omega⟩ π) : τ = σ0 := by
  classical
  have h1 : seatBit (rdH τ) x y π = 1 := by
    have hxy : x < N + 1 ∧ y < N + 1 := ⟨by omega, by omega⟩
    simp [seatBit, placedBit, hxy, hpl]
  have h2 := seatBit_rotate (rdH τ) (rdH (!τ)) (hrot τ) (hconn τ) (hspan τ) x y π hx hy hxN hyN
  rw [h1, ← hu, ← hv] at h2
  by_cases hne : τ = σ0
  · exact hne
  exfalso
  have hb : ∀ c d : Bool, ¬ c = d → (!c) = d := by decide
  have hσ : (!τ) = σ0 := hb τ σ0 hne
  rw [hσ, h0] at h2
  exact absurd h2 (by norm_num)

end DistinctPole

end SkewRestorationBash
