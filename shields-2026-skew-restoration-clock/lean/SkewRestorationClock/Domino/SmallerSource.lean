/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.CanonicalColors
import SkewRestorationClock.Domino.VaryGFinal
import SkewRestorationClock.Probes.SingleRow

/-!
# A smaller chart from the two source readings

`lem:smaller` in «Individual entries and the smaller pitch» needs no separate mate. For a
one-row parent, the two-slot criterion applies directly.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators

/-- An arbitrary proper divisor with the individual row periods gives a smaller chart. -/
theorem lem_smaller_source {p : ℕ} {χ : Chart} (hχ : IsProperLegalOfPitch χ p)
    (hdom : IsDominoOuter χ.D) {S₁ S₂ : AnyStrip LambdaField p jtSeries}
    (h₁ : CanonicalRead χ.parent S₁) (h₂ : CanonicalRead (rotate χ.parent) S₂)
    (g : ℕ) (hg : 1 < g) (hgp : g < p) (hd : g ∣ p)
    (hper₁ : RowPeriodic g (indOp S₁ S₁ S₂)) (hper₂ : RowPeriodic g (indOp S₂ S₁ S₂)) :
    ∃ χ' : Chart, IsProperLegalOfPitch χ' g ∧ χ'.IsChartOf χ.parent := by
  have hch : χ.IsChartOf χ.parent := ⟨0, SkewGluing.translate_zero.symm⟩
  have hF := hχ.1.isConnectedSkew_parent_of hch
  obtain ⟨w, hp, hw, hN, -, -, -⟩ := domino_numerics hχ hχ rfl hdom hdom
  have hspan := span_cellProfile hF
  rcases hP : cellProfile χ.parent with ⟨n, P⟩
  rw [hP, hN] at hspan
  cases n with
  | zero =>
    obtain ⟨v, hv⟩ := hF.exists_translate_cells
    rw [hP] at hv
    have hlen : span χ.parent = (P.xi 0).toNat := by
      rw [hv, SkewGluing.span_translate]
      have := Prof.span_cells (P := P)
      omega
    have hcard : (diagramVariesSet χ.parent g).card ≤ 2 := by
      rw [hv, diagramVariesSet_translate P.isConnectedSkew_cells v g,
        Ribbon.variesSet_row (by omega) (by omega : g ≤ (P.xi 0).toNat)]
      simp
    obtain ⟨-, χ', hlegal, hchart, hpitch, -⟩ := prop_two_slots (p := g)
      (M := span χ.parent / g) (w := span χ.parent % g) hF (by omega)
      (by rw [hN, Nat.le_div_iff_mul_le (by omega)]; omega) (Nat.mod_lt _ (by omega))
      (by rw [Nat.div_add_mod' (span χ.parent) g]) hcard
    exact ⟨χ', ⟨hlegal, hpitch⟩, hchart⟩
  | succ r =>
    have hC := canonicalStrips_of_reads hF hF hP hP h₁ h₂ h₁ h₂
    exact lemSmallerG p r w P P χ χ S₁ S₂ S₁ S₂
      ⟨⟨⟨hχ, hχ, rfl⟩, hdom, hdom, hP, hP, rfl⟩, hp, hw,
        ⟨S₁, S₂, hC, Or.inl ⟨rfl, rfl⟩⟩, hspan, hspan⟩ g hg hgp hd hper₁ hper₂

end SkewRestorationClock.Domino
