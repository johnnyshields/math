/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Words

/-!
# Stationary private labels give a proper chart

The last step of `shields-2026-skew-existence-ayb.tex`, `subsec:full-read`: if both labels of `F`
at every position `k g + a`, `0 < a < g`, are independent of `k`, then only the two slots at
residue `0` can vary, and `lem:two-positions` gives a proper chart at `g`.  The stationarity is
the hypothesis; it is not proved here.
-/

namespace SkewExistenceAyb.FullDiagonal

open SkewGluing SkewRestorationClock SkewRestorationClock.Words Finset

/-- **A proper chart from stationary private labels.** -/
theorem exists_chart_of_stationary {F : Diagram} (hF : IsConnectedSkew F) {g M : ℕ} (hg : 2 ≤ g)
    (hM : 2 ≤ M) (hN : span F = M * g)
    (hstat : ∀ (ℓ : Label) (a k : ℕ), 0 < a → a < g → k * g + a ≤ span F →
      word (wordX F) (wordY F) ℓ (k * g + a) = word (wordX F) (wordY F) ℓ a) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = g := by
  have hsub : diagramVariesSet F g ⊆ univ ×ˢ {0} := by
    intro v hv
    obtain ⟨hr, hvar⟩ := mem_variesSet.1 hv
    refine mem_product.2 ⟨mem_univ _, mem_singleton.2 (by_contra fun h0 => ?_)⟩
    refine not_varies_iff.2 (fun i j hi hj hir hjr => ?_) hvar
    have key : ∀ i ≤ span F, i % g = v.2 →
        word (wordX F) (wordY F) v.1 i = word (wordX F) (wordY F) v.1 v.2 := fun i hi hir => by
      have e : i / g * g + v.2 = i := by rw [← hir, Nat.div_add_mod']
      have := hstat v.1 v.2 (i / g) (Nat.pos_of_ne_zero h0) hr (e.le.trans hi)
      rwa [e] at this
    rw [key i hi hir, key j hj hjr]
  have hcard : (diagramVariesSet F g).card ≤ 2 := by
    refine (card_le_card hsub).trans ?_
    rw [card_product, card_singleton, mul_one]
    decide
  obtain ⟨-, χ, h1, h2, h3, -⟩ := two_positions hF hg hM (w := 0) (by omega)
    (by rw [hN, add_zero]) hcard
  exact ⟨χ, h1, h2, h3⟩

end SkewExistenceAyb.FullDiagonal
