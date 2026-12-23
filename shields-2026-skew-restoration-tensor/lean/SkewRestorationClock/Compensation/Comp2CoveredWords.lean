/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2CoveredWords.lean (spanning ribbon head inclusions: clock import closure)
import SkewRestorationClock.Probes.CoveredSplit
import SkewRestorationClock.Windows.BordersWinTrailing
import SkewRestorationClock.Windows.BordersWinWordsComp

/-!
# The mate's words on a whole large interval are the component's

`lem:windows`, `lem:private-return`: a large interval `[a p, (a + l) p + w]` of the mate is a positive
component of the flags of its profile; "the covered words were already known": on the interval the
words of the mate are those of the component.

* `headSupp_covered_eq` (R2): for `P` a profile and `h : IsPosComp (profRows P, profCols P) (a p) b`
  with `b - a p = l p + w`, every head `j ∈ [a, a + l]` has `headSupp (compProfile h).cells p w (j - a) =
  headSupp P.cells p w j`: the heads of the component are those of the mate, for all `j`, not only the
  end heads.  It follows from `trailing_window_words` (the words after the opening cut) at the
  positions `(j - a) p + r`, `r ≤ w`.
* `coveredHeadAt_of_component`: `CoveredHeadAt' P.cells p w j` from the component `Y = (compProfile h).cells`,
  given the three properties of `Y` that are not words of `P`: connectedness, `HeadSandwich Y p w l`
  and `WindowsAgree p Y P.cells`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Windows

variable {n : ℕ}

theorem headSupp_covered_eq (P : Profile n) {a l p w b : ℕ}
    (h : IsPosComp (profRows P, profCols P) (a * p) b) (hb : b - a * p = l * p + w)
    {j : ℕ} (haj : a ≤ j) (hjl : j ≤ a + l) :
    headSupp (compProfile h).cells p w (j - a) = headSupp P.cells p w j := by
  ext ⟨ℓ, r⟩
  simp only [headSupp, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_range]
  constructor <;> rintro ⟨hr, hs⟩ <;> refine ⟨hr, ?_⟩
  · have hm : (j - a) * p + r ≤ b - a * p := by
      rw [hb]
      have : (j - a) * p ≤ l * p := Nat.mul_le_mul_right p (by omega)
      omega
    have hw := trailing_window_words P h (j := (j - a) * p + r) hm
    have e : a * p + ((j - a) * p + r) = j * p + r := by
      rw [← add_assoc, ← add_mul]
      congr 2; omega
    rw [e] at hw
    cases ℓ
    · simp only [support] at hs ⊢
      rw [hw.1]; exact hs
    · simp only [support] at hs ⊢
      rw [hw.2]; exact hs
  · have hm : (j - a) * p + r ≤ b - a * p := by
      rw [hb]
      have : (j - a) * p ≤ l * p := Nat.mul_le_mul_right p (by omega)
      omega
    have hw := trailing_window_words P h (j := (j - a) * p + r) hm
    have e : a * p + ((j - a) * p + r) = j * p + r := by
      rw [← add_assoc, ← add_mul]
      congr 2; omega
    rw [e] at hw
    cases ℓ
    · simp only [support] at hs ⊢
      rw [hw.1] at hs; exact hs
    · simp only [support] at hs ⊢
      rw [hw.2] at hs; exact hs

/-- **`CoveredHeadAt'` from a component of the flags of the mate's profile.** -/
theorem coveredHeadAt_of_component (P : Profile n) {a l p w b : ℕ}
    (h : IsPosComp (profRows P, profCols P) (a * p) b) (hb : b - a * p = l * p + w) (hl : 1 ≤ l)
    (hY : IsConnectedSkew (compProfile h).cells)
    (hsand : HeadSandwich (compProfile h).cells p w l)
    (hwin : WindowsAgree p (compProfile h).cells P.cells) {j : ℕ} (haj : a ≤ j) (hjl : j ≤ a + l) :
    CoveredHeadAt' P.cells p w j := by
  refine ⟨(compProfile h).cells, a, l, haj, hjl, hl, hY, ?_, hsand, hwin,
    headSupp_covered_eq P h hb haj hjl⟩
  rw [Prof.span_cells]
  exact (span_compProfile (h := h)).trans hb

/-- **The covered heads of a component with at most two varying residues** (`l ≥ 2`): the sandwich
comes from `ySandwich_of_varies_le_two`; what remains are connectedness, the two-residue count of
the component, and `WindowsAgree` (`lem:windows`). -/
theorem coveredHeadAt_of_component_varies (P : Profile n) {a l p w b : ℕ}
    (h : IsPosComp (profRows P, profCols P) (a * p) b) (hb : b - a * p = l * p + w) (hl : 2 ≤ l)
    (hp : 2 ≤ p) (hw : w < p) (hY : IsConnectedSkew (compProfile h).cells)
    (hV : (diagramVariesSet (compProfile h).cells p).card ≤ 2)
    (hwin : WindowsAgree p (compProfile h).cells P.cells) {j : ℕ} (haj : a ≤ j) (hjl : j ≤ a + l) :
    CoveredHeadAt' P.cells p w j := by
  have hN : span (compProfile h).cells = l * p + w := by
    rw [Prof.span_cells]
    exact (span_compProfile (h := h)).trans hb
  exact coveredHeadAt_of_component P h hb (by omega) hY
    (ySandwich_of_varies_le_two hY hp hl hw hN hV) hwin haj hjl

end SkewRestorationClock.Ribbon
