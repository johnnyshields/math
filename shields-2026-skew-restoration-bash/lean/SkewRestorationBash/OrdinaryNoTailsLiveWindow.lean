/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsPolarization
import SkewRestorationBash.OrdinaryBalancedSecondPole
import SkewRestorationBash.OrdinaryNoTailsPanelRead

/-!
# The actual live or zero window at the selected original monic

The occupied branch keeps the literal connected panel and a complete
physical inverse residue. The zero branch is regular as a full matrix:
its tied or split internal components are allowed before endpoint removal.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)
open SkewRibbonRecognition.Comparison (cornerIdx)

variable {w : ℕ}
local notation "Low" => markedCapLowerField w
local notation "Kphys" => PhysicalCoframeField
local notation "PS" => PowerSeries Low
local notation "Mat" K => Matrix (Fin (w + 1)) (Fin (w + 1)) K

private theorem no_tail_selected_eval_injective (hw : 0 < w) :
    Function.Injective (noTailTopEval w) :=
  positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)

private theorem no_tail_selected_eval_monic_ne_zero (hw : 0 < w) (α : Low) :
    noTailTopEval w (X - C α) ≠ 0 := by
  intro h
  have he : (X - C α : Low[X]) = 0 :=
    no_tail_selected_eval_injective hw (h.trans (map_zero _).symm)
  have h₁ := congrArg (fun x : Low[X] => x.coeff 1) he
  simp at h₁

/-- Equal original full connected Schur functions have the same normalized
monic when their actual spans are equal. In particular, this applies to a
source mark and its whole half-turn. -/
theorem ordinary_no_tail_monic_of_connected_whole_eq {U V : Diagram}
    (hU : IsConnectedSkew U) (hV : IsConnectedSkew V) (hSpan : span U = span V)
    (hEq : cellSchur U = cellSchur V) :
    noTailPanelMonic (cellProfile U).2 = noTailPanelMonic (cellProfile V).2 := by
  have hS : (cellProfile U).2.schur = (cellProfile V).2.schur := by
    simpa only [cellSchur_of_isConnectedSkew hU, cellSchur_of_isConnectedSkew hV] using hEq
  have hIdx : cornerIdx (cellProfile U).2 = cornerIdx (cellProfile V).2 := by
    apply Subtype.ext
    change ((cellProfile U).2.xi 0).toNat = ((cellProfile V).2.xi 0).toNat
    rw [← SkewRibbonPeriod.span_eq_xi_zero hU, ← SkewRibbonPeriod.span_eq_xi_zero hV, hSpan]
  unfold noTailPanelMonic
  rw [hIdx, hS]

/-- Choose the physical lower-field root of the actual source monic before
choosing any live site. The chosen source panel need not be a ribbon. -/
theorem ordinary_no_tail_source_root {W : Diagram} (hW : IsConnectedSkew W)
    (hspan : span W = w) (hw : 0 < w) :
    ∃ α : Low, noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile W).2 := by
  let Q := (cellProfile W).2
  have hQ : Q.xi 0 = (w : ℤ) := by
    change (cellProfile W).2.xi 0 = _
    rw [← SkewRibbonPeriod.span_eq_xi_zero hW, hspan]
  let α := liveSchurRoot (livePhysicalLowerLetters w) (noTailPanelRows Q hQ)
    (noTailPanelCols Q hQ) (noTailProperLower Q hQ)⁻¹
  exact ⟨α, (ordinary_no_tail_intrinsic_anchor Q hQ hw).2⟩

/-- At the selected mark pole an actual occupied corner supplies the
complete connected panel in the same physical window. Its root is forced
by the actual corner, not by an ordered correspondence of the marks. -/
theorem ordinary_no_tail_live_window_at_selected_root {n a : ℕ} (D : NoTailRead n)
    (hD : IsConnectedSkew D.diagram) (ha : 0 < a) (hw : 0 < w)
    (h : a + (w + 1) ≤ n + 1) (c₀ : HasPhysicalSquareCutBefore D.diagram a)
    (c₁ : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    (hCap : HasPhysicalSquareCutBefore D.diagram (w + 1)) (hVac : NoTailVacant D.diagram w)
    (α : Low) (ht : D.Q (strideWindow h 0) (strideWindow h (Fin.last w)) =
      -(noTailTopEval w (X - C α))⁻¹) :
    ∃ (U : Diagram) (h₀ : noTailLowerGauge D.diagram w α 0 = 1) (A : Mat Kphys),
      IsConnectedSkew U ∧ span U = w ∧
      (∀ k : ℕ, k ≤ w → Xw D.diagram ((a + k : ℕ) : ℤ) = Xw U k ∧
        Yw D.diagram ((a + k : ℕ) : ℤ) = Yw U k) ∧
      Nonempty (ConnectedMarkedPole (profileBetaDiagram (cellProfile U).2)
        (noTailCapSeries (noTailLowerGauge D.diagram w α) h₀) α A) ∧
      A.map positiveRawEmbedding = D.Q.submatrix (strideWindow h) (strideWindow h) ∧
      noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile U).2 := by
  have ht₀ : D.Q (strideWindow h 0) (strideWindow h (Fin.last w)) ≠ 0 := by
    rw [ht]
    exact neg_ne_zero.mpr (inv_ne_zero (no_tail_selected_eval_monic_ne_zero hw α))
  have c₁' : HasPhysicalSquareCutBefore D.diagram (a + w + 1) := by
    simpa only [Nat.add_assoc] using c₁
  obtain ⟨U, hU, hUw, hWord⟩ := ordinary_no_tail_read_live_panel D hD ha hw h c₀ c₁' ht₀
  obtain ⟨β, h₀, A, hPole, hA, hβ⟩ := ordinary_no_tail_actual_connected_pole D hD ha hw
    h c₀ c₁ hCap hVac hU hUw hWord
  have hχ := ordinary_no_tail_actual_panel_monic D hD ha h c₀ c₁ hU hUw hWord
  have he := inv_injective (neg_injective (hχ.symm.trans ht))
  have hEq := no_tail_selected_eval_injective hw (hβ.trans he)
  have hr : β = α := by
    have hh := congrArg (fun f : Low[X] => f.eval β) hEq
    simp only [eval_sub, eval_X, eval_C, sub_self] at hh
    exact sub_eq_zero.mp hh.symm
  subst β
  exact ⟨U, h₀, A, hU, hUw, hWord, hPole, hA, hβ⟩

/-- If an actual complete original window has zero top corner, it has zero
full residue at the selected source monic. No absence of either of the
individual extreme flags is assumed here. -/
theorem ordinary_no_tail_zero_window_cleared {N M p : ℕ} (D : NoTailRead N)
    (hN : N + 1 = M * p + w) (hw : 0 < w) (hp : w < p)
    (cuts : OrdinaryRibbonGridCuts D.diagram M p w) {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (α : Low) (h0 : oneTailBand D p w j 0 (Fin.last w) = 0) :
    HasClearedLiveMatrix (noTailTopEval w) α (oneTailBand D p w j) 0 := by
  have hc : HasPhysicalSquareCutBefore D.diagram (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cuts.2 0 (by omega)
  let A := OneTailActualCap.ofCut D.diagram w hc
  obtain ⟨P, _, ⟨obs⟩⟩ := ordinary_second_pole_actual_window D hN hw hp cuts hj hjM A α
  cases obs with
  | regular h _ => exact h
  | occupied _ _ _ _ _ _ h _ =>
      exact ((neg_ne_zero.mpr (inv_ne_zero (no_tail_selected_eval_monic_ne_zero hw α)))
        (h.symm.trans h0)).elim

end SkewRestorationBash
