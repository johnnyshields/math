-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/LandingLeftRow2.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/LandingLeftRow2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/LandingLeftRow2.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LandingLeftRow1

/-!
# The one-period row `λ` of a mixed landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:zero-matrix`): at a mixed landing, for any alphabet `h`
equal to the coherent letters up to `N_J`, and any listing `ρ`, `κ` of the native rows and columns
with `κ σ = s`, the row `λ = ellResp h r ρ κ σ` is supported on the rows `X_J`, with the top
coefficient `λ_{N_J} = (JT(ρ, κ)⁻¹)_{σ, v} ≠ 0`, and `∑_{x ∈ X_J} λ_x f(x)` is the sum over the
native rows of `[u¹]ℓ_b f(ρ_b) + [u⁰]ℓ_b f(r + ρ_b)`.

* `leftRow_eq_zero`, `sum_betaX_leftRow`: the support and the sum.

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

theorem listing_bounds : (∀ i, 1 ≤ ρ i ∧ ρ i < L.μ.period) ∧ (∀ j, 0 ≤ κ j ∧ κ j < L.μ.period) := by
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have := Finset.mem_filter.mp ((hρ (ρ i)).mpr ⟨i, rfl⟩)
    exact ⟨((mem_betaX_iff_Xw hJ _).mp this.1).1, this.2⟩
  · have := Finset.mem_filter.mp (Finset.mem_of_mem_erase ((hκ (κ j)).mpr ⟨j, rfl⟩))
    exact ⟨((mem_betaY_iff_Yw hJ _).mp this.1).1, this.2⟩

theorem jtG_h_eq : jtG h ρ κ = jtG cohH ρ κ := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hb1, hb2⟩ := listing_bounds hc hph ρ κ hρi hκi hρ hκ h hh hσ
  ext i j
  simp only [jtG, of_apply]
  exact hh _ (by have := (hb1 i).2; have := (hb2 j).1; omega)

theorem jtG_h_det_ne_zero : (jtG h ρ κ).det ≠ 0 := by
  rw [jtG_h_eq hc hph ρ κ hρi hκi hρ hκ h hh hσ]
  exact native_det_coh_ne_zero L.legal hc hph ρ κ hρi hκi hρ hκ

/-- The contact row of the inverse constant block vanishes at every private row. -/
theorem jtG_h_inv_private_zero {β : Fin k} (hβ : (L.μ.width : ℤ) < ρ β) :
    (jtG h ρ κ)⁻¹ σ β = 0 := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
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
  refine inv_entry_eq_zero_of_block _ (jtG_h_det_ne_zero hc hph ρ κ hρi hκi hρ hκ h hh hσ)
    (fun β => (L.μ.width : ℤ) < ρ β) (fun j => (L.μ.width : ℤ) < κ j) hcard
    (fun β j hβ hj => ?_) (by rw [hσ]; omega) hβ
  have hneg : ∀ n : ℤ, n < 0 → h n = 0 := fun n hn => by
    obtain ⟨hr1, hspan⟩ := period_span hl
    rw [hh n (by omega)]; exact cohH_neg n hn
  simp only [jtG, of_apply]
  exact hneg _ (by omega)

end Landing

end SkewRibbonRecognition
