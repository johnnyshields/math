/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.MixedNativeGatesCurrent
import SkewRibbonRecognition.Cofaces.MixedChildren

/-!
# Complete paired mixed first-response products

Formalizes the active mixed conclusion of `ph:first-response` in
`shields-2026-skew-ribbon-recognition.tex`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

/-- The connected children and the complete sorting-signed component identity in one mixed row. -/
def MixedRowChildProducts (μ : MarkedInner) (k a : ℤ) (c : ℚ) : Prop :=
  ∃ (S T NW DW PiG PiQ : Diagram) (H L bN kN : ℕ) (ξ : ℚ),
    (bN : ℤ) = span μ.E - a ∧ (kN : ℤ) = k ∧ L + H = span μ.E ∧ μ.width < H ∧
    H < span μ.E ∧ L ≤ bN ∧ kN ≤ H ∧ (bN : ℤ) < μ.period ∧
    IsConnectedSkew S ∧ IsConnectedSkew T ∧ span S = H ∧ span T = H ∧
    (∀ x ≤ H, closedX S x = closedX μ.E x) ∧
    (∀ x ≤ H, closedY S x = closedY μ.E x - if x = kN then 1 else 0) ∧
    (∀ x ≤ H, closedX T x = closedX μ.E (x + L)) ∧
    (∀ x ≤ H, closedY T x = closedY μ.E (x + L) + if x + L = bN then 1 else 0) ∧
    cellSchur S = cellSchur T ∧ S.card < μ.E.card ∧ T.card < μ.E.card ∧
    IsSkew NW ∧ IsSkew DW ∧ IsSkew PiG ∧ IsSkew PiQ ∧
    (∀ C ∈ edgeComponents NW, (span C : ℤ) < μ.width) ∧
    (∀ C ∈ edgeComponents DW, (span C : ℤ) < μ.width) ∧
    cellSchur PiG * cellSchur NW = cellSchur PiQ * cellSchur DW ∧ (ξ = 1 ∨ ξ = -1) ∧
    c * (-1) ^ ((betaY μ.E).filter fun y => 0 < y ∧ y ≤ k).card *
      (-1) ^ ((betaY μ.E).filter fun y => (span μ.E : ℤ) - a < y).card = ξ

/-- Both physical children of `ph:first-response`, with their actual cuts and complete products.
The two rows keep the same scalar with opposite signs, and no two-copy identity is used. -/
theorem mixed_active_child_products_of_current {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    {L : LandingData} {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hc : L.μ.case = .d) (hp : L.μ.IsPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (j k : OutsideG L.μ.E L.μ.width)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr j) (.inr k) ≠ 0) :
    let ε : ℤ := (L.μ.width : ℤ) - s - t
    HalfTurnPair L ∧ j.val + k.val = L.μ.period + s + t + L.δ ∧
      (L.δ < 0 → PrivateMixed L.μ L.δ j.val k.val) ∧
      ∃ c : ℚ,
        mixedEta L.μ s t * mixedQ L.μ.E (k.val + ε) =
          (c : FractionRing Lambda) * mixedG L.μ.E k.val / mixedGt L.μ.E t ∧
        mixedEta L.μ s t * mixedQ L.μ.E (j.val + ε) =
          ((-c : ℚ) : FractionRing Lambda) * mixedG L.μ.E j.val / mixedGt L.μ.E t ∧
        MixedRowChildProducts L.μ k.val (k.val + ε) c ∧
        MixedRowChildProducts L.μ j.val (j.val + ε) (-c) := by
  intro ε
  obtain ⟨hline, hHT⟩ := mixed_active_line_of_current hb hcur hc hp σ hσ j k hne
  obtain ⟨c, hj, hk, hvj, hvk, hka, hkaN, hkb, hja, hjaN, hjb, heqk, heqj⟩ :=
    mixed_CF0_of_current hb hcur hc hp σ hσ j k hne
  have hph := hasPhases_of_isPhases hc hp
  exact ⟨hHT, hline, fun hδ => mixed_native_negative_of_current hb hcur hc hp σ hσ j k hδ hne,
    c, heqk, heqj, mixed_children L.legal hc hph hk hvk hka hkaN hkb heqk,
    mixed_children L.legal hc hph hj hvj hja hjaN hjb heqj⟩

end SkewRibbonRecognition
