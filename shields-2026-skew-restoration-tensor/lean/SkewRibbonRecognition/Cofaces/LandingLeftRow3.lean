-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/LandingLeftRow3.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/LandingLeftRow3.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/LandingLeftRow3.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LandingLeftRow2

/-!
# The support and the sums of the one-period row

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:zero-matrix`), continuing `LandingLeftRow2`.

* `leftRow_eq_zero_of_not_mem`: the row `λ` is supported on `X_J`.
* `sum_betaX_leftRow`: for any `f`, `∑_{x ∈ X_J} λ_x f(x) =
  ∑_b ([u¹]ℓ_b f(ρ_b) + [u⁰]ℓ_b f(r + ρ_b))`.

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

/-- The high coefficient `[u⁰]ℓ_b` is the entry of the inverse constant block. -/
theorem leftRow_high (b : Fin k) :
    ellResp h L.μ.period.toNat ρ κ σ ((L.μ.period : ℤ) + ρ b) = (jtG h ρ κ)⁻¹ σ b := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hb1, hb2⟩ := listing_bounds hc hph ρ κ hρi hκi hρ hκ h hh hσ
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have := ellResp_row_high h L.μ.period.toNat ρ κ σ hρi (fun i => by have := (hb1 i).1; omega)
    (fun i => by rw [hrz]; exact (hb1 i).2) b
  rw [hrz] at this
  rw [this, mixedEll_coeff_zero _ _ _ _ _ _ (jtG_h_det_ne_zero hc hph ρ κ hρi hκi hρ hκ h hh hσ)]

/-- **The row `λ` is supported on `X_J`.** -/
theorem leftRow_eq_zero_of_not_mem {x : ℤ} (hx : x ∉ betaX L.μ.E) :
    ellResp h L.μ.period.toNat ρ κ σ x = 0 := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hb1, hb2⟩ := listing_bounds hc hph ρ κ hρi hκi hρ hκ h hh hσ
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  by_cases h1 : ∃ i, ρ i = x
  · obtain ⟨i, rfl⟩ := h1
    exact absurd (Finset.mem_filter.mp ((hρ _).mpr ⟨i, rfl⟩)).1 hx
  by_cases h2 : ∃ i, ρ i = x - L.μ.period
  · obtain ⟨i, hi⟩ := h2
    have hx' : x = L.μ.period + ρ i := by omega
    subst hx'
    have := leftRow_high hc hph ρ κ hρi hκi hρ hκ h hh hσ i
    rw [this]
    by_cases hv : ρ i ≤ L.μ.width
    · exfalso
      refine hx ((betaX_high_iff L.legal hc hph (a := ρ i) (hb1 i).1 hv).mpr ?_)
      exact (Finset.mem_filter.mp ((hρ _).mpr ⟨i, rfl⟩)).1
    · exact jtG_h_inv_private_zero hc hph ρ κ hρi hκi hρ hκ h hh hσ (by omega)
  · push Not at h1 h2
    exact ellResp_eq_zero h L.μ.period.toNat ρ κ σ (fun i => h1 i) (fun i => by
      rw [hrz]; exact h2 i)

/-- **The sum of `λ f` over `X_J`.** -/
theorem sum_betaX_leftRow (f : ℤ → CohField) :
    ∑ x ∈ betaX L.μ.E, ellResp h L.μ.period.toNat ρ κ σ x * f x =
      ∑ b, (PowerSeries.coeff 1 (mixedEll h L.μ.period.toNat ρ κ σ b) * f (ρ b) +
        PowerSeries.coeff 0 (mixedEll h L.μ.period.toNat ρ κ σ b) * f (L.μ.period + ρ b)) := by
  classical
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hb1, hb2⟩ := listing_bounds hc hph ρ κ hρi hκi hρ hκ h hh hσ
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  set T : Finset ℤ := Finset.univ.image ρ ∪ Finset.univ.image (fun b => L.μ.period + ρ b)
    with hT
  have hsub : betaX L.μ.E ⊆ T := by
    intro x hx
    rw [hT, Finset.mem_union]
    by_cases hxr : x < L.μ.period
    · left
      obtain ⟨i, hi⟩ := (hρ x).mp (Finset.mem_filter.mpr ⟨hx, hxr⟩)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
    · right
      obtain ⟨hx1, hx2⟩ := betaX_high L.legal hc hph hx (by omega)
      obtain ⟨i, hi⟩ := (hρ (x - L.μ.period)).mp
        (Finset.mem_filter.mpr ⟨hx1, by
          have := (mem_betaX_iff_Xw hl.1.1 _).mp hx; omega⟩)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by omega⟩
  rw [Finset.sum_subset hsub (fun x _ hx => by
    rw [leftRow_eq_zero_of_not_mem hc hph ρ κ hρi hκi hρ hκ h hh hσ hx, zero_mul])]
  rw [hT, Finset.sum_union, Finset.sum_image (fun a _ b _ hab => hρi hab),
    Finset.sum_image (fun a _ b _ hab => hρi (by simpa using hab)), ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [ellResp_row h L.μ.period.toNat ρ κ σ hρi b, leftRow_high hc hph ρ κ hρi hκi hρ hκ h hh hσ b,
      mixedEll_coeff_zero _ _ _ _ _ _ (jtG_h_det_ne_zero hc hph ρ κ hρi hκi hρ hκ h hh hσ)]
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hx'
    have := (hb1 i).2; have := (hb1 j).1; omega

end Landing

end SkewRibbonRecognition
