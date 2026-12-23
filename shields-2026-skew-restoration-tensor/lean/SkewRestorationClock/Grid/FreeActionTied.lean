/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionTied.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionCombined
import SkewRestorationClock.Grid.FreeActionNativeRows
import SkewRestorationClock.Grid.EndCutsLt

/-!
# `lem:free-action` with the cap table of the end heads, and the native head

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, second sentence; `eq:flags`).

`FreeHeadActionTied P p M a w` is `FreeHeadAction P p M a w` with the slot data a base of the cap table
whose caps are the end heads of the board of `P` (`CapTie`).  `lem_free_action_tied` is
`lem_free_action` with that conclusion (`lem_free_action_a1_tied`, `lem_free_action_at_tied` and
their half-turn forms).

`lem_free_action_native` composes it with `freeNative_of_action_dev_w`: on a chart source with a
mate whose head `a` is free, `a = 1` or `a = t`, cut at `a p` and `a p + w + 1`, and with
`Cell.headDev (properPaddedInverse P₂) p w a = 0` (the native positive output rows), the mate has
`FreeNative` for the mark of the chart or of its half-turn that has the windows of the mate.  The
one-cell case enters through `hcell`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip SkewRestorationClock.Cell PowerSeries Matrix

/-- **The free head `a` of the mate acts on `R_0` as a native neutral projection**, with the slot data
a base of the cap table of the end heads of the board. -/
def FreeHeadActionTied {n : ℕ} (P : Profile n) (p M a w : ℕ) : Prop :=
  ∃ (cs : AttachCase) (s₀ t₀ : ℕ) (R₀ C₀ : Finset ℕ), CapTie P p w M cs s₀ t₀ R₀ C₀ ∧
    ∀ (L₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
      (_ : IsPaddedInverse (mulMat w jtSeries) L₀
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1)),
    ∀ x, rhoRow w (endGram P w M p) ⬝ᵥ x = 0 →
      projOpOf (Operators.blk (Prof.properPaddedInverse P) (a * p) (a * p) (w + 1)) jtSeries
        (unitU w (endBoardInit P w) jtSeries) *ᵥ x =
      projOpOf L₀ jtSeries (unitU w (endBoardInit P w) jtSeries) *ᵥ x

theorem FreeHeadActionTied.congr_width {n : ℕ} {P : Profile n} {p M a w w' : ℕ} (h : w' = w)
    (hP : ∃ (cs : AttachCase) (s₀ t₀ : ℕ) (R₀ C₀ : Finset ℕ), CapTie P p w M cs s₀ t₀ R₀ C₀ ∧
      ∀ (L₀ : Matrix (Fin (w' + 1)) (Fin (w' + 1)) LambdaField)
        (_ : IsPaddedInverse (mulMat w' jtSeries) L₀
          (Finset.univ.filter fun c : Fin (w' + 1) => (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
          (Finset.univ.filter fun r : Fin (w' + 1) => (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1)),
      ∀ x, rhoRow w' (endGram P w' M p) ⬝ᵥ x = 0 →
        projOpOf (Operators.blk (Prof.properPaddedInverse P) (a * p) (a * p) (w' + 1)) jtSeries
          (unitU w' (endBoardInit P w') jtSeries) *ᵥ x =
        projOpOf L₀ jtSeries (unitU w' (endBoardInit P w') jtSeries) *ᵥ x) :
    FreeHeadActionTied P p M a w := by
  subst h; exact hP

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 8000000

/-- **`lem:free-action`, first sentence, with the cap table of the end heads.** -/
theorem lem_free_action_tied {r p w M a : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ha : a = 1 ∨ a * p + w = B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hwin : WindowsAgree p χ.ω.E P₂.cells ∨
      (WindowsAgree p χ.ω.rotate.E P₂.cells ∧ WindowsAgree p χ.ω.E P₂.rotate.cells))
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l))
    (hcell : B - A = p + w → FreeHeadActionTied P₂ p M a w) :
    FreeHeadActionTied P₂ p M a w := by
  have hω : χ.ω.IsLegal := hχ.2.2.2
  obtain ⟨-, -, -, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hwid] at hwp
  have hp0 : 0 < p := by omega
  -- the multiple `t` of the component
  obtain ⟨u, hu⟩ := hch
  have hxi : P₁.xi 0 = P₂.xi 0 := by
    have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
    have a1 := P₁.xi_pos 0
    have a2 := P₂.xi_pos 0
    have : (P₁.xi 0).toNat = (P₂.xi 0).toNat := h1
    omega
  have hP := Cell.properDet_eq_of_schur_eq hS hxi
  obtain ⟨S, -, -⟩ := setting_of_component_of_chart ⟨hχ, hper⟩ hu hwid hS hP h0 hl
  obtain ⟨t, hst⟩ := exists_t_of_setting S hl hwp
  have ht1 : 1 ≤ t := by
    by_contra h
    have : t = 0 := by omega
    subst this
    omega
  rcases Nat.lt_or_ge 1 t with ht2 | ht2
  · -- `t ≥ 2`
    have ht2' : 2 * p + w ≤ B - A := by
      have : 2 * p ≤ t * p := Nat.mul_le_mul_right p ht2
      omega
    rcases ha with rfl | hat
    · rcases hwin with hw | ⟨hw, hr⟩
      · obtain ⟨EL, hELω, hact⟩ := lem_free_action_a1_tied hS hχ ⟨u, hu⟩ hper hwid hspD h0 hl ht2' hIH
          hw hfree
        exact FreeHeadActionTied.congr_width (by rw [hELω]; exact hwid) hact
      · obtain ⟨EL, hELω, hact⟩ := lem_free_action_a1_rot_tied hS hχ ⟨u, hu⟩ hper hwid hspD h0 hl ht2'
          hIH hw hr hfree
        exact FreeHeadActionTied.congr_width (by rw [hELω]; exact hwid) hact
    · have ha2 : 2 ≤ a := by
        have : 2 * p ≤ a * p := by omega
        exact Nat.le_of_mul_le_mul_right this hp0
      rcases hwin with hw | ⟨hw, hr⟩
      · obtain ⟨EL, EY, ER, -, -, -, hELω, -, -, hact⟩ := lem_free_action_at_tied hS hχ ⟨u, hu⟩ hper
          hwid hspD h0 hl hat ha2 hIH hw hfree
        exact FreeHeadActionTied.congr_width (by rw [hELω]; exact hwid) hact
      · obtain ⟨EL, EY, ER, -, -, -, hELω, -, -, hact⟩ := lem_free_action_at_rot_tied hS hχ ⟨u, hu⟩
          hper hwid hspD h0 hl hat ha2 hIH hw hr hfree
        exact FreeHeadActionTied.congr_width (by rw [hELω]; exact hwid) hact
  · -- `t = 1`
    have ht : t = 1 := by omega
    subst ht
    exact hcell (by omega)

/-- **The head `a` of the mate is native for the mark.**  On a chart source with a Schur mate whose
head `a` (`a = 1` or `a = t`) is free, cut at `a p` and `a p + w + 1`, with native positive output
rows (`Cell.headDev (properPaddedInverse P₂) p w a = 0`), the mate has `FreeNative` for the mark of
the chart, or of its half-turn, whose windows agree with the mate. -/
theorem lem_free_action_native {r p w M a : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ha : a = 1 ∨ a * p + w = B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hwin : WindowsAgree p χ.ω.E P₂.cells ∨
      (WindowsAgree p χ.ω.rotate.E P₂.cells ∧ WindowsAgree p χ.ω.E P₂.rotate.cells))
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l))
    (hcell : B - A = p + w → FreeHeadActionTied P₂ p M a w) (haM : a < M)
    (c1 : IsCut (Prof.properPaddedInverse P₂) (a * p))
    (c2 : IsCut (Prof.properPaddedInverse P₂) (a * p + (w + 1)))
    (hdev : Cell.headDev (Prof.properPaddedInverse P₂) p w a = 0) :
    (WindowsAgree p χ.ω.E P₂.cells ∧ FreeNative P₂ χ.ω p M a) ∨
      (WindowsAgree p χ.ω.rotate.E P₂.cells ∧ FreeNative P₂ χ.ω.rotate p M a) := by
  have hT := lem_free_action_tied hS hχ hch hper hwid hspD h0 hl ha hIH hwin hfree hcell
  obtain ⟨cs, s, t, R, C, ⟨hb, hI, hTT, hs, ht, hR, hC⟩, hact⟩ := hT
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hwid] at hwp
  rw [hspD] at hM2
  have hspP₂ : Prof.span P₂ = M * p + w :=
    (span_eq_of_schur_eq' P₂ P₁ hS.symm).trans ((Prof.span_cells (P := P₁)).symm.trans hspF)
  have ha1 : 1 ≤ a := by
    rcases ha with rfl | hat
    · exact le_rfl
    · by_contra h
      have : a = 0 := by omega
      subst this
      omega
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  obtain ⟨⟨e1, -⟩, -, -, ⟨e4, -⟩⟩ := chart_source_end_cuts_of_lt (M' := M') (P₁ := P₁) (P₂ := P₂) hS
    hχ hch hper hwid hp2 (by omega) hwp hspF
  rcases hwin with hw | ⟨hw, hr⟩
  · exact Or.inl ⟨hw, freeNative_of_action_dev_w hwid hω hωp hp2 hspP₂ hw ha1 haM e1 e4 c1 c2 hb hs
      ht hR hC hI hTT hact hdev⟩
  · exact Or.inr ⟨hw, freeNative_of_action_dev_w ((MarkedInner.width_rotate χ.ω).trans hwid)
      (MarkedInner.isLegal_rotate hω) ((MarkedInner.period_rotate _).trans hωp) hp2 hspP₂ hw ha1
      haM e1 e4 c1 c2 hb hs ht hR hC hI hTT hact hdev⟩

end SkewRestorationClock.Grid
