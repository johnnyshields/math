/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryConnectedWindowWords

/-!
# Realizing the original live occurrence

The selected connected atlas is read on both literal flag lists of the
same two-cut physical window. Turning this occurrence changes its own
orientation, not the numerical index or the chosen specified mate
(`subsec:asymmetric-bit-allocations-e9`).
-/

open scoped Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewRibbonPeriod (betaX betaY betaX_cells betaY_cells)
open SkewCoframeRigidity.Coframe (CohField)

variable {N w a : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "PS" => PowerSeries Low
local notation "Mat" K => Matrix Seat Seat K
local notation "Kphys" => PhysicalCoframeField

private theorem full_bits_eq_of_unit_iff {x y : ℤ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (e : x = 1 ↔ y = 1) : x = y := by
  rcases hx with h | h <;> rcases hy with g | g <;> simp_all

/-- A first-pole occupied border with its actual retained ranges provides
one full connected marked occurrence and both original closed words.
Their identification is independent of any comparison between the two
true cap gauges on the original parents. -/
theorem ordinary_one_tail_live_diagram_of_actual_window (D : NoTailRead N)
    (hD : IsConnectedSkew D.diagram) (hw : 0 < w) (ha : 0 < a)
    (h : a + (w + 1) ≤ N + 1)
    (cL : HasPhysicalSquareCutBefore D.diagram a)
    (cR : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    {α : Low} {g : PSˣ} {P : Mat Kphys}
    (S : SecondPoleBorderReceipt (w := w) α g P) (hInc : OccupiedWindowIncidence D h S)
    (hTop : D.Q (strideWindow h 0) (strideWindow h (Fin.last w)) =
      -(noTailTopEval w (X - C α))⁻¹) :
    ∃ U : Diagram, IsConnectedSkew U ∧ span U = w ∧
      (∀ k : ℕ, k ≤ w → Xw D.diagram ((a + k : ℕ) : ℤ) = Xw U k ∧
        Yw D.diagram ((a + k : ℕ) : ℤ) = Yw U k) ∧
      noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile U).2 ∧
      Nonempty (ConnectedMarkedPole (w := w) (profileBetaDiagram (cellProfile U).2) g α P) := by
  obtain ⟨B, hr, hc, ⟨R⟩⟩ := ordinary_connected_atlas_of_occupied_window hw S
  obtain ⟨V, hV, hspan⟩ := ordinary_normalized_connected_atlas_profile B R.connected R.normalized
  let U := V.cells
  have hU : IsConnectedSkew U := V.isConnectedSkew_cells
  have hUw : span U = w := by
    have ht := V.span_cells.trans (hspan.trans (by rw [R.width]))
    exact Int.ofNat_inj.mp ht
  have hActual := ordinary_occupied_window_flags_of_atlas D h ha S hInc B hr hc
    ⟨rfl, HEq.rfl⟩
  change ConnectedWindowFlags (w := w) (a := a) D B at hActual
  rw [← hV] at hActual
  have hWord (k : ℕ) (hk : k ≤ w) :
      Xw D.diagram ((a + k : ℕ) : ℤ) = Xw U k ∧
        Yw D.diagram ((a + k : ℕ) : ℤ) = Yw U k := by
    let i : Seat := ⟨k, Nat.lt_succ_of_le hk⟩
    have hv := hActual i
    change (((a + k : ℕ) : ℤ) ∈ betaX D.diagram ↔ (k : ℤ) ∈ Set.range V.xi) ∧
      (((a + k : ℕ) : ℤ) ∈ betaY D.diagram ↔ (k : ℤ) ∈ Set.range V.zeta) at hv
    have hx : (k : ℤ) ∈ betaX U ↔ (k : ℤ) ∈ Set.range V.xi := by
      change (k : ℤ) ∈ betaX V.cells ↔ _
      rw [betaX_cells]
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
    have hy : (k : ℤ) ∈ betaY U ↔ (k : ℤ) ∈ Set.range V.zeta := by
      change (k : ℤ) ∈ betaY V.cells ↔ _
      rw [betaY_cells]
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
    have hDspan : span D.diagram = N + 1 := by
      exact_mod_cast (SkewRibbonPeriod.span_eq_xi_zero hD).trans D.top
    have hDk : (((a + k : ℕ) : ℤ)) ≤ span D.diagram := by
      rw [hDspan]
      omega
    have hUk : (k : ℤ) ≤ span U := by rw [hUw]; exact_mod_cast hk
    have hf := native_beta_words hD (k := ((a + k : ℕ) : ℤ)) (by positivity) hDk
    have hu := native_beta_words hU (k := (k : ℤ)) (by positivity) hUk
    exact ⟨full_bits_eq_of_unit_iff (Xw_bit hD (by positivity) hDk)
      (Xw_bit hU (by positivity) hUk) (hf.1.symm.trans (hv.1.trans (hx.symm.trans hu.1))),
      full_bits_eq_of_unit_iff (Yw_bit hD (by positivity) hDk)
        (Yw_bit hU (by positivity) hUk) (hf.2.symm.trans (hv.2.trans (hy.symm.trans hu.2)))⟩
  have hMonic := ordinary_no_tail_actual_panel_monic D hD ha h cL cR hU hUw hWord
  have hMonic' := inv_injective (neg_injective (hTop.symm.trans hMonic))
  refine ⟨U, hU, hUw, hWord, hMonic', ⟨?_⟩⟩
  change ConnectedMarkedPole (w := w) (profileBetaDiagram (cellProfile V.cells).2) g α P
  rw [cellProfile_cells V, hV]
  exact R

private theorem full_mark_profile_of_words {U V : Diagram} (hU : IsConnectedSkew U)
    (hV : IsConnectedSkew V) (hw : span U = w) (hv : span V = w)
    (h : ∀ k : ℕ, k ≤ w → Xw U k = Xw V k ∧ Yw U k = Yw V k) :
    cellProfile U = cellProfile V := by
  have hs : span U = span V := hw.trans hv.symm
  obtain ⟨z, hz⟩ := eq_translate_of_bits hU hV hs
    (fun k hk0 hk1 => by
      have he := (h k (by omega)).2
      change wordA U (k : ℤ) = wordA V (k : ℤ)
      rw [Yw_of_mem (by exact_mod_cast hk0) (by exact_mod_cast hk1),
        Yw_of_mem (by exact_mod_cast hk0) (by rw [← hs]; exact_mod_cast hk1)] at he
      exact he)
    (fun k hk0 hk1 => by
      have he := (h k (by omega)).1
      change wordB U (k : ℤ) = wordB V (k : ℤ)
      rw [Xw_of_mem (by exact_mod_cast hk0) (by exact_mod_cast hk1),
        Xw_of_mem (by exact_mod_cast hk0) (by rw [← hs]; exact_mod_cast hk1)] at he
      exact he)
  rw [hz, cellProfile_translate hU z]

/-- If a compiled source window has the literal full mark words, the
occupied border witness is precisely the connected profile of that mark.
This identifies the entire source pole tensor, not just its denominator. -/
theorem ordinary_one_tail_source_pole_of_compiled_words (D : NoTailRead N)
    (hD : IsConnectedSkew D.diagram) (hw : 0 < w) (ha : 0 < a)
    (h : a + (w + 1) ≤ N + 1)
    (cL : HasPhysicalSquareCutBefore D.diagram a)
    (cR : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    {α : Low} {g : PSˣ} {P : Mat Kphys}
    (S : SecondPoleBorderReceipt (w := w) α g P) (hInc : OccupiedWindowIncidence D h S)
    (hTop : D.Q (strideWindow h 0) (strideWindow h (Fin.last w)) =
      -(noTailTopEval w (X - C α))⁻¹)
    {W : Diagram} (hW : IsConnectedSkew W) (hWw : span W = w)
    (hWord : ∀ k : ℕ, k ≤ w → Xw D.diagram ((a + k : ℕ) : ℤ) = Xw W k ∧
      Yw D.diagram ((a + k : ℕ) : ℤ) = Yw W k) :
    Nonempty (ConnectedMarkedPole (w := w) (profileBetaDiagram (cellProfile W).2) g α P) := by
  obtain ⟨U, hU, hu, hWords, _, hPole⟩ := ordinary_one_tail_live_diagram_of_actual_window
    D hD hw ha h cL cR S hInc hTop
  have he := full_mark_profile_of_words hU hW hu hWw fun k hk =>
    ⟨(hWords k hk).1.symm.trans (hWord k hk).1, (hWords k hk).2.symm.trans (hWord k hk).2⟩
  rwa [he] at hPole

end SkewRestorationBash
