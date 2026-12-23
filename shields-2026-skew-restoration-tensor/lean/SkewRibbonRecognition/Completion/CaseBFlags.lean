-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBFlags.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBFlags.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBFlags.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBNatLists

/-!
# The ordinary flags of a case-(b) finer from listings of the native rows and columns

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-flags` for case `(b)`.  Source:
`ordinary_flags_of_lists` of `Comparison/LandingCurrents.lean`, with the roles of the two phases
interchanged as forced by `ordinaryB_slots` (`Y_J(s) = 1`, `X_J(t) = 0`, `Y_J(r+s) = 0`,
`X_J(r+t) = 1`): the erased column is `s`, no row is `t`, and `r + s ∉ Y_J`.  The proofs use
`ordinaryB_period` in place of `ordinary_row_mate` and `ordinary_col_mate`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

theorem ordinaryB_flags_of_lists {μ : MarkedInner} (hμ : μ.IsLegal) (hc : μ.case = .b)
    {s t : ℕ} (hph : μ.IsPhases (s : ℤ) (t : ℤ)) (hW : μ.W.Nonempty) {r v : ℕ}
    (hr : (r : ℤ) = μ.period) (hv : (v : ℤ) = μ.width) {k : ℕ} (B₀ C₀ : Fin k → ℕ)
    (hρ : ∀ y, y ∈ nativeRows μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols μ (s : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y) :
    (∀ b, B₀ b < r) ∧ (∀ c, C₀ c < r) ∧ (∀ c, C₀ c ≠ s) ∧ (∀ b, B₀ b ≠ t) ∧
    (∀ b, ((B₀ b : ℕ) : ℤ) ∈ betaX μ.E) ∧
    (∀ b, B₀ b ≤ v → ((r + B₀ b : ℕ) : ℤ) ∈ betaX μ.E) ∧
    (∀ y : ℕ, y < r → y ≠ s → (y : ℤ) ∈ betaY μ.E → ∃ c, C₀ c = y) ∧
    (∀ y : ℕ, y < v → ((r + y : ℕ) : ℤ) ∈ betaY μ.E → ∃ c, C₀ c = y ∧ C₀ c ≤ v) ∧
    ((r + s : ℕ) : ℤ) ∉ betaY μ.E := by
  obtain ⟨hr1, hsp⟩ := period_span hμ
  have hnar := hμ.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinaryB_phases hμ hc hph hW
  obtain ⟨hYs, hXt, hYrs, hXrt⟩ := ordinaryB_slots hμ hc hph hW
  have hE : IsConnectedSkew μ.E := hμ.1.1
  have hrow : ∀ b, ((B₀ b : ℕ) : ℤ) ∈ betaX μ.E ∧ ((B₀ b : ℕ) : ℤ) < μ.period := fun b =>
    Finset.mem_filter.mp ((hρ _).mpr ⟨b, rfl⟩)
  have hcol : ∀ c, ((C₀ c : ℕ) : ℤ) ≠ s ∧ ((C₀ c : ℕ) : ℤ) ∈ betaY μ.E ∧
      ((C₀ c : ℕ) : ℤ) < μ.period := fun c => by
    have h := Finset.mem_erase.mp ((hκ _).mpr ⟨c, rfl⟩)
    exact ⟨h.1, (Finset.mem_filter.mp h.2).1, (Finset.mem_filter.mp h.2).2⟩
  have hrs : ((r + s : ℕ) : ℤ) ∉ betaY μ.E := by
    intro h
    have := ((mem_betaY_iff_Yw hE _).mp h).2.2
    push_cast at this; rw [hr] at this; omega
  have hcolmem : ∀ y : ℕ, y < r → y ≠ s → (y : ℤ) ∈ betaY μ.E → ∃ c, C₀ c = y := by
    intro y hy hys hY
    obtain ⟨c, hc'⟩ := (hκ (y : ℤ)).mp (Finset.mem_erase.mpr ⟨by exact_mod_cast hys,
      Finset.mem_filter.mpr ⟨hY, by omega⟩⟩)
    exact ⟨c, by exact_mod_cast hc'⟩
  refine ⟨fun b => by have := (hrow b).2; omega, fun c => by have := (hcol c).2.2; omega,
    fun c h => (hcol c).1 (by exact_mod_cast h), fun b h => ?_,
    fun b => (hrow b).1, fun b hb => ?_, hcolmem, fun y hy hY => ?_, hrs⟩
  · -- no row is `t`
    have h3 := (hrow b).1
    have := ((mem_betaX_iff_Xw hE _).mp h3).2.2
    rw [h] at this; omega
  · obtain ⟨h3, -⟩ := hrow b
    have h1 : 1 ≤ ((B₀ b : ℕ) : ℤ) := ((mem_betaX_iff_Xw hE _).mp h3).1
    have hX1 := ((mem_betaX_iff_Xw hE _).mp h3).2.2
    push_cast; rw [hr]
    rcases (show B₀ b < v ∨ B₀ b = v by omega) with hbv | hbv
    · have hbt : ((B₀ b : ℕ) : ℤ) ≠ t := by
        intro h; rw [h] at hX1; omega
      have hper := (ordinaryB_period hμ hc hph hW (x := (B₀ b : ℤ)) h1 (by omega)).2 hbt
      rw [mem_betaX_iff_Xw hE]
      refine ⟨by omega, by omega, ?_⟩
      omega
    · rw [hbv, show ((v : ℕ) : ℤ) = μ.width from hv]
      have : (μ.period + μ.width : ℤ) = (span μ.E : ℤ) := by omega
      rw [this]
      exact span_mem_betaX hE
  · -- columns above the width
    have hY' := (mem_betaY_iff_Yw hE _).mp hY
    push_cast at hY'
    rw [hr] at hY'
    have hys : y ≠ s := by
      intro h; subst h; omega
    have hy0 : (y : ℤ) ∈ betaY μ.E := by
      rcases Nat.eq_zero_or_pos y with h0 | hpos
      · subst h0; exact zero_mem_betaY _
      · have hper := (ordinaryB_period hμ hc hph hW (x := (y : ℤ)) (by omega) (by omega)).1
          (by exact_mod_cast hys)
        rw [mem_betaY_iff_Yw hE]
        refine ⟨by omega, by omega, ?_⟩
        omega
    obtain ⟨c, hc'⟩ := hcolmem y (by omega) hys hy0
    exact ⟨c, hc', by omega⟩

end SkewRibbonRecognition.Comparison
