/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.FlatWide
import SkewExistenceAyb.Layers.HolderPaper

/-!
# The trivial change of variable below the step, from `lem:holder-price`

The input `flat` of the zeros of `subsec:clock-lag` of `shields-2026-skew-existence-ayb.tex`.
The whole item of the first diagonal, of total `M₀`, has width `N - M₀ + K`.  At `K = 0` part 3
of `lem:holder-price` applies; at `K > 0` part 1, at unequal weights.
-/

namespace SkewExistenceAyb.ClockMeas

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Induction
  SkewExistenceAyb.Layers
open PowerSeries (coeff constantCoeff)

variable {F G : Diagram} {N : ℕ}

/-- The item of the first diagonal of total `M₀` which `lem:holder-price` needs: at the exact
width `N - M₀`, or with excess `K ≥ s` on `s` and unequal weights. -/
def PriceItem (h : Coequal F G N) (M₀ s : ℕ) : Prop :=
  (∃ (q : ℕ) (D : Diagram), ItemOf F q (N - M₀) D ∧
      (∀ b e, h.Covers q (N - M₀) b e → b = q ∧ e = q + (N - M₀)) ∧
      ent h.xM q (M₀ - q) ≠ 0 ∧ ∀ i < q, ent h.xM i (M₀ - i) = 0) ∨
    ∃ (q K : ℕ) (D : Diagram), ItemOf F q (N - M₀ + K) D ∧ s ≤ K ∧ s ∣ q ∧ s ∣ K ∧
      q ≠ M₀ - q - K ∧ ent h.xM q (M₀ - q) ≠ 0 ∧ ∀ i < q, ent h.xM i (M₀ - i) = 0

/-- **The change of variable is trivial through `s`**, when the normalized entries vanish below
the total `M₀` and are on `s` on both axes through the span. -/
theorem flat_of_price (h : Coequal F G N) {M₀ s : ℕ} (M₀N : M₀ ≤ N) (s1 : 1 < s)
    (sH : s ≤ N - M₀) (sM : s ∣ M₀) {φ : PowerSeries HField} (h0 : constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) (below : ∀ p q, p + q < M₀ → substXY φ (ent h.xM) p q = 0)
    (grid : ∀ p q, p + q ≤ N → substXY φ (ent h.xM) p q ≠ 0 → s ∣ p ∧ s ∣ q)
    (item : PriceItem h M₀ s) : ∀ t, 2 ≤ t → t ≤ s → coeff t φ = 0 := by
  have mH : N - (N - M₀) = M₀ := by omega
  rcases item with ⟨q, D, I, width, active, first⟩ | ⟨q, K, D, I, sK, sq, sKd, weights, active,
    first⟩
  · obtain ⟨V, V1, inv⟩ := exists_subst_inverse h0 h1
    have res := holder_item3 (b := s) h I (T := V) V1 s1 sH width (by rwa [mH])
      (fun i iq => by rw [mH]; exact first i iq) (substXY φ (ent h.xM))
      (fun p r pr => below p r (by omega))
      (fun r _ c _ => History.physical_of_normalized h h0 inv (fun _ _ => rfl) r c) grid
    exact History.flat_of_inverse h0 V1 inv res.1
  · exact History.flat_of_positive_excess h I (m := M₀) (by omega) (by omega) sH sK sq sM sKd
      weights active first h0 h1 (fun _ _ => rfl) below grid

end SkewExistenceAyb.ClockMeas
