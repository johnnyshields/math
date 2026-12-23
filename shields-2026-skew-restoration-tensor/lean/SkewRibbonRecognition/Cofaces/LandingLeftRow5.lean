-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/LandingLeftRow5.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/LandingLeftRow5.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/LandingLeftRow5.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LandingLeftRow4
import SkewRibbonRecognition.Cofaces.BlockInvMem

/-!
# The top coefficient of the one-period row is a mark letter expression

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:zero-matrix`): the top coefficient
`η = λ_{N_J} = (JT(ρ, κ)⁻¹)_{σ, v}` lies in the mark field `letterField (v + 1)`, because the
constant block is block lower triangular across the mark and private bands and its mark block has
entries `h_{ρ_b - κ_c}` with indices at most `v`.

* `leftRow_top_mem`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
open SkewCoframeRigidity.FixedCap

section Landing

variable {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ} (hph : L.μ.HasPhases s t)
  {k : ℕ} (ρ κ : Fin k → ℤ) (hρi : Function.Injective ρ) (hκi : Function.Injective κ)
  (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, ρ i = y) (hκ : ∀ y, y ∈ nativeCols L.μ t ↔ ∃ j, κ j = y)
  (h : ℤ → CohField) (hh : ∀ n : ℤ, n ≤ (span L.μ.E : ℤ) → h n = cohH n) {σ : Fin k}
  (hσ : κ σ = s)
include hc hph hρi hκi hρ hκ hh hσ

/-- **The top coefficient `η` lies in the mark field.** -/
theorem leftRow_top_mem {β : Fin k} (hβ : ρ β = L.μ.width) :
    (jtG cohH ρ κ)⁻¹ σ β ∈ letterField (L.μ.width + 1) := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hb1, hb2⟩ := listing_bounds hc hph ρ κ hρi hκi hρ hκ h hh hσ
  have hcard : Fintype.card {β // (L.μ.width : ℤ) < ρ β} =
      Fintype.card {j // (L.μ.width : ℤ) < κ j} := by
    rw [card_subtype_of_list hρi hρ, card_subtype_of_list hκi hκ]
    have e1 : (nativeRows L.μ).filter (fun y => (L.μ.width : ℤ) < y) = privX L.μ := by
      ext y
      simp only [nativeRows, privX, Finset.mem_filter]
      tauto
    have e2 : (nativeCols L.μ t).filter (fun y => (L.μ.width : ℤ) < y) = privY L.μ := by
      ext y
      simp only [nativeCols, privY, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨-, h1, h2⟩, h3⟩; exact ⟨h1, h3, h2⟩
      · rintro ⟨h1, h3, h2⟩; exact ⟨⟨by omega, h1, h2⟩, h3⟩
    rw [e1, e2]
    exact priv_card_eq hc hph
  refine inv_entry_mem_of_block (letterField (L.μ.width + 1)) _
    (native_det_coh_ne_zero L.legal hc hph ρ κ hρi hκi hρ hκ)
    (fun β => (L.μ.width : ℤ) < ρ β) (fun j => (L.μ.width : ℤ) < κ j) hcard
    (fun β j hβ hj => ?_) (fun β j hβ hj => ?_) (by rw [hσ]; omega) (by omega)
  · simp only [jtG, of_apply]
    rw [cohH_neg _ (by omega)]
  · simp only [jtG, of_apply]
    exact cohH_mem_letterField (by have := (hb2 j).1; push_cast; omega)

end Landing

end SkewRibbonRecognition
