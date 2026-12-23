-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/LandingLeftRow1.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/LandingLeftRow1.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/LandingLeftRow1.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.NativeCohInv
import SkewRibbonRecognition.Cofaces.NativeStructure
import SkewRibbonRecognition.Cofaces.LeftRowAlg
import SkewRibbonRecognition.Cofaces.BaseSupport

/-!
# The native block over the coherent letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:mixed-native`, `ph:zero-matrix`): for any listing `ρ`,
`κ` of the native rows and columns of a mixed finer, over the coherent letters,

* `native_det_coh_ne_zero`: the constant block `JT(ρ, κ)` is invertible;
* `native_inv_private_zero`: the contact row of its inverse vanishes at every private row;
* `native_eta_ne_zero`: the entry at the top mark row `v` is nonzero.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe

section Actual

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ} (hph : μ.HasPhases s t)
  {k : ℕ} (ρ κ : Fin k → ℤ) (hρi : Function.Injective ρ) (hκi : Function.Injective κ)
  (hρ : ∀ y, y ∈ nativeRows μ ↔ ∃ i, ρ i = y) (hκ : ∀ y, y ∈ nativeCols μ t ↔ ∃ j, κ j = y)
include hl hc hph hρi hκi hρ hκ

/-- **The native constant block is invertible over the coherent letters.** -/
theorem native_det_coh_ne_zero : (jtG cohH ρ κ).det ≠ 0 := by
  obtain ⟨k', ξ, ζ, hξ, hζ, hle, hR, hC, -, -⟩ := native_lists hl hc hph
  have hk : k' = k := (card_of_range hξ.injective hR).symm.trans (card_of_range hρi hρ)
  subst hk
  obtain ⟨e, he⟩ := exists_equiv_of_values ρ ξ hρi hξ.injective fun y => by rw [← hρ, hR]
  obtain ⟨f, hf⟩ := exists_equiv_of_values κ ζ hκi hζ.injective fun y => by rw [← hκ, hC]
  set g : Equiv.Perm (Fin k') := f.trans e.symm with hg
  have h0 : jtG cohH ρ κ = ((jtG cohH ξ ζ).submatrix e e).submatrix id g := by
    ext i j; simp [jtG, he, hf, hg]
  have hdet := det_jtG_cohH_ne_zero hξ hζ hle
  rw [h0, Matrix.det_permute', Matrix.det_submatrix_equiv_self e]
  refine mul_ne_zero ?_ hdet
  simp

/-- **The top mark row `v` is a native row.** -/
theorem native_top_row : ∃ β, ρ β = μ.width ∧ (μ.width : ℤ) ∈ nativeRows μ := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hN : (span μ.E : ℤ) ∈ betaX μ.E :=
    (mem_betaX_iff_Xw hJ _).mpr ⟨by omega, le_rfl, Xw_span (by omega)⟩
  have := betaX_high hl hc hph hN (by omega)
  have hv : (μ.width : ℤ) ∈ nativeRows μ := by
    refine Finset.mem_filter.mpr ⟨?_, by omega⟩
    have := this.1
    rwa [show (span μ.E : ℤ) - μ.period = μ.width by omega] at this
  obtain ⟨β, hβ⟩ := (hρ _).mp hv
  exact ⟨β, hβ, hv⟩

/-- **The top entry of the contact row of `JT(ρ, κ)⁻¹` is nonzero.** -/
theorem native_eta_ne_zero {σ : Fin k} (hσ : κ σ = s) {β : Fin k} (hβ : ρ β = μ.width) :
    (jtG cohH ρ κ)⁻¹ σ β ≠ 0 :=
  native_coh_zero_order_ne_zero hl hc hph ρ κ hρi hκi hρ hκ hσ (by omega)

end Actual

end SkewRibbonRecognition
