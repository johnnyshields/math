/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.WideCross.Rows
import SkewExistenceAyb.FullDiagonal.Stationary
import SkewGluing.MixedFold

/-!
# A stabilized comparison at empty width

`subsec:empty-colors`, the conclusion in the form of the subsection: **one** lower comparison of
the word `A` gives an empty chart of `A` at the step `g`; nothing is assumed on the other
comparison of the given board.

The second alternative (a true scalar at a multiple `q` of the step, with its post comparison) is
covered when `q + 4 g ≤ N`.  The first alternative (a maximal proper item of width at least
`2 g`) is **not** covered.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock SkewRestorationClock.Words SkewExistenceAyb.Induction
  SkewExistenceAyb.FullDiagonal SkewExistenceAyb.WideCross Finset
open PowerSeries (coeff)

variable {N g q M d : ℕ} [NeZero g] [NeZero d] {A B : Diagram} {Φ : ℕ → ZMod g → HField}
  {B₀ : ZMod d → HField}

/-- `A` has an **empty chart** at `g`: a proper chart of period `g` whose mark is empty. -/
def HasEmptyChart (A : Diagram) (g : ℕ) : Prop :=
  ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf A ∧ χ.period = g ∧ χ.ω.W = ∅

omit [NeZero g] [NeZero d] in
/-- Stationary private labels at a step dividing the span at least twice give an empty chart. -/
theorem hasEmptyChart_of_stationary (hA : IsConnectedSkew A) (g2 : 2 ≤ g) (M2 : 2 ≤ M)
    (hN : span A = M * g)
    (hs : ∀ (ℓ : Label) (a k : ℕ), 0 < a → a < g → k * g + a ≤ span A →
      word (wordX A) (wordY A) ℓ (k * g + a) = word (wordX A) (wordY A) ℓ a) :
    HasEmptyChart A g := by
  obtain ⟨χ, legal, chart, period⟩ := exists_chart_of_stationary hA g2 M2 hN hs
  refine ⟨χ, legal, chart, period, ?_⟩
  have p : χ.ω.period.toNat = g := by
    have e : χ.ω.period = (g : ℤ) := period
    rw [e, Int.toNat_natCast]
  have w : χ.ω.width = 0 := by
    rw [legal.width_eq_span_mod chart, p, hN, Nat.mul_mod_left]
  have : contents χ.ω.W = ∅ := card_eq_zero.1 w
  exact image_eq_empty.1 this

/-- **`subsec:empty-colors`, the cap form.**  The lists of one lower comparison with their growth
to `g`, and the repetitions of the word and of its turn at a multiple `q` of `g`, give an empty
chart at `g`. -/
theorem hasEmptyChart_of_setting {h : Coequal A B N}
    (E : SkewExistenceAyb.Wide.Setting h 0 g q M d Φ B₀) : HasEmptyChart A g :=
  hasEmptyChart_of_stationary h.left E.two E.cells (h.span_left.trans E.span)
    (stationaryPrivate E)

/-- **`subsec:empty-colors`, the scalar form.**  The lists of one lower comparison with their
growth to `g`, and a post comparison of `A` with a true scalar at a multiple `q` of `g`, whose
ratios vanish below the step, give an empty chart at `g`. -/
theorem hasEmptyChart_of_scalar {h : Coequal A B N} (L : Lists h 0 g Φ) (C : Chain 0 d g B₀ Φ)
    (g2 : 2 ≤ g) (M2 : 2 ≤ M) (NM : N = M * g) (gq : g ∣ q) (room : q + 4 * g ≤ N)
    {B' : Diagram} {h₀ : Coequal A B' N} (site : ActiveFirst h₀ q) {P : ℕ} (hPq : P ∣ q)
    (grid : ∀ i ≤ N, h₀.diagK i ≠ 0 → P ∣ i) (gP : g ≤ P)
    (sig : ∀ s, 0 < s → s < g → PowerSeries.coeff (q + s) h₀.ratio = 0 ∧
      PowerSeries.coeff (q + s) h₀.rot.ratio = 0) : HasEmptyChart A g :=
  hasEmptyChart_of_stationary h.left g2 M2 (h.span_left.trans NM)
    (wide_stationary_zero L C g2 M2 NM gq room site hPq grid gP sig)

end SkewExistenceAyb
