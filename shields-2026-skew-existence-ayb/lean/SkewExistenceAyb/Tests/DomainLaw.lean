/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Tests.ShortLaw
import SkewExistenceAyb.Tests.ChildCuts
import SkewExistenceAyb.CutDomains.AlignedSub

/-!
# `eq:nested-upper-law` in a childless domain of a word with wider items

A domain of the word (`CutDomains.AlignedSub`) has the lists of the word, the word's cuts before
position `b` at both ends, and the word's smallest-domain entries.  When it has no item wider than
`b + c`, its entries of longer reach vanish, so `upperLaw_of_short` applies to its comparison.

* `diffZ_eq_of_domain`: the differences of the domain are smallest-domain differences of the word.
* `upperLaw_of_domain`: `Short.UpperLaw` at threshold `c` for the differences of the domain.
-/

namespace SkewExistenceAyb.Tests

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements
  SkewExistenceAyb.Slab SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes
  SkewExistenceAyb.CutDomains SkewGluing SkewRestorationClock.Words

variable {N l o b c d : ℕ} {F G D D' : Diagram} {h : Coequal F G N} {k : Coequal D D' l}
  {Φ : ℕ → ZMod b → HField}

/-- In a domain without wider items the smallest-domain entries are the individual entries. -/
private lemma domEntry_childless
    (narrow : ∀ s w, IsPositiveItem (wordX D) (wordY D) s (s + w) → s + w < l → w ≤ b + c)
    (x j : ℕ) : domEntry (b + c) D k.left x j = cI k x j :=
  domEntry_root k.left k.span_left fun s w W => by
    have := narrow s w W.1 (k.span_left ▸ W.2.1)
    have := W.2.2.1
    omega

/-- **The differences of a childless domain** are the smallest-domain differences of the word at
its offset. -/
theorem diffZ_eq_of_domain (S : AlignedSub h b c Φ k o)
    (narrow : ∀ s w, IsPositiveItem (wordX D) (wordY D) s (s + w) → s + w < l → w ≤ b + c)
    {T y : ℕ} (hT : 0 < T) (hy : 0 < y) (hyl : y + b + T < l) :
    diffZ k b T y = domEntry (b + c) F h.left (o + y) (o + y + T)
      - domEntry (b + c) F h.left (o + y + b) (o + y + b + T) := by
  unfold diffZ
  rw [ite_eq_left (show 0 < y ∧ y + b + T < l from ⟨hy, hyl⟩)]
  change cI k y (y + T) - cI k (y + b) (y + b + T) = _
  rw [← domEntry_childless (k := k) narrow, ← domEntry_childless (k := k) narrow,
    S.entries _ _ (by omega) (by omega), S.entries _ _ (by omega) (by omega),
    show o + (y + T) = o + y + T by omega, show o + (y + b) = o + y + b by omega,
    show o + (y + b + T) = o + y + b + T by omega]

/-- **`eq:nested-upper-law` in a childless domain**, at every reach above `c`.  The word is cut
before position `b` at both ends; `exceptional` is the period at the classes the lists leave
free. -/
theorem upperLaw_of_domain [NeZero b] (S : AlignedSub h b c Φ k o) (cb : c < b)
    (cut : IsCut F (b - 1)) (rcut : IsCut (rotate F) (b - 1)) (lN : l < N)
    (narrow : ∀ s w, IsPositiveItem (wordX D) (wordY D) s (s + w) → s + w < l → w ≤ b + c)
    (exceptional : ∀ u i, u < b → u < i → i < l → Excluded l b c u i →
      (k.board 0 S.reach).arm u i = Φ u i) :
    Short.UpperLaw c l b d (l + 1) Φ (diffZ k b) ∧
      Short.UpperLaw c l b d (l + 1) Φ (Short.flip l b (diffZ k b)) := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have two := S.two
  by_cases short : l < 3 * b + c
  · -- no start with margins `b` has a reach above `c`
    have none : ∀ {Γ : ℕ → ℕ → HField}, Short.UpperLaw c l b d (l + 1) Φ Γ := by
      intro Γ E hE _ T x r hT hx
      unfold Short.Id at hx
      omega
    exact ⟨none, none⟩
  have periodic : ∀ u i, u < b → u < i → i < l →
      (k.board 0 S.reach).arm u i = Φ u (i : ZMod b) := by
    intro u i ub ui il
    by_cases ex : Excluded l b c u i
    · exact exceptional u i ub ui il ex
    rw [arm_eq_ent ui.le il.le, show l - (i - u) = l + u - i by omega]
    exact S.lists u ub i ui.le il.le ex
  have long : ∀ y R : ℕ, b + c < R → cI k y (y + R) = 0 := by
    intro y R hR
    by_cases h4 : l ≤ y + R
    · unfold cI
      rw [show l - (y + R) = 0 by omega]
      exact ent_cM_col_zero _ _ _
    rw [← domEntry_childless (k := k) narrow]
    exact domEntry_large k.left (by rw [k.span_left]; omega) (by omega)
  have cutD : IsCut D (b - 1) := isCut_child h.left k.left h.span_left k.span_left lN b0
    (by omega) (fun t ht => (S.units.left t ht).symm) cut
  have rcutD : IsCut (rotate D) (b - 1) := isCut_child (isConnectedSkew_rotate h.left)
    (isConnectedSkew_rotate k.left) (span_rotate.trans h.span_left)
    (span_rotate.trans k.span_left) lN b0 (by omega)
    (fun t ht => (S.units.right t ht).symm) rcut
  exact upperLaw_of_short k S.reach cb S.span periodic long cutD rcutD dvd_rfl dvd_rfl le_rfl
    le_rfl (by omega)

end SkewExistenceAyb.Tests
