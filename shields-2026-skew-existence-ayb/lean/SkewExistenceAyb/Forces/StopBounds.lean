/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Chain
import SkewExistenceAyb.Forces.WindowWords

/-!
# The stop bounds of the window facts from the chain of periods

For gap masks of the left word of a comparison of reach `0`, the stop bounds asked by
`windowFacts_of_word` follow from the periodicity of the diagonals and the last period of each
opening.

* `OpeningPeriods`: the hypothesis on the openings of a window.
* `stop_lt_of_openings`: the touched whole ends before the bound.
* `windowFacts_of_openings`: the window facts from `top` and these.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask

variable {F G : Diagram} {N U : ℕ} [NeZero U]

/-- **The openings of `[s, s + w]`** allow the bound `b`: each positive item opening there closes
before `N`, its opening has a last period `m_r` of the chain with `a + U + m_r ≤ s + b`, and the
diagonals of grade below `m_r` have period `U` through its end. -/
def OpeningPeriods (h : Coequal F G N) (E : ℕ → ℕ → Set (ZMod U)) (s w b : ℕ) : Prop :=
  ∀ a c, s ≤ a → a ≤ s + w → IsPositiveItem (wordX F) (wordY F) a c →
    c < N ∧ ∃ r, chain (lists h U) E r ∣ a ∧ ¬chain (lists h U) E (r + 1) ∣ a ∧
      a + U + chain (lists h U) E r ≤ s + b ∧
      ∀ u < chain (lists h U) E r, ∀ t, 0 < t → t + U + u < c →
        h.rx (t + U + u) (t + U) = h.rx (t + u) t

variable {M s w b : ℕ} (h : Coequal F G N) (reach : h.ReachLE 0)
  (E : ℕ → ℕ → Set (ZMod U))
  (invariant : ∀ d u, ∀ y : ZMod U, ∀ t : ℕ, d ∣ t → (y + t ∈ E d u ↔ y ∈ E d u))
include reach invariant

/-- The touched whole of the gap mask ends before `b`. -/
theorem stop_lt_of_openings (s0 : 0 < s) (cut₀ : IsCut F (s - 1)) (cut₁ : IsCut F (s + M))
    (v : Fin (M + 1)) (vb : v.val < b) (bN : s + b ≤ N) (open_ : OpeningPeriods h E s v.val b) :
    ((gapMask h.left s0 cut₀ cut₁).stopFrom v).val < b :=
  gapMask_stopFrom_lt_of_chain h reach s0 cut₀ cut₁ v vb bN E invariant open_

/-- **The window facts from `top` and the openings.**  The gaps of the levels are the gap masks
of the left word at the positions `gs i`, the slab that at `ss`. -/
theorem windowFacts_of_openings (D : ForceData M) {c : ℕ → HField} {m : ℕ}
    (L : LineFacts D c m) (ha : D.a = D.z) (unit : D.unit = uS h.left)
    (cutA : IsCut F (D.z - 1)) (v : Fin (M + 1)) (δ : ℕ) (δ0 : 0 < δ) (δv : δ ≤ v.val)
    (vz : v.val < D.z) (cut : ∀ y : ℕ+, D.z + δ ≤ (y : ℕ) → dh y (D.α v.val) = 0)
    (top : ∑ i ∈ Icc D.level D.data.k, c i / c D.data.k * ∑ l : Fin (M + 1),
      ((D.gap i).stopPostRow D.unit v (D.α v.val) l
        - D.slab.stopPostRow D.unit v (D.α v.val) l)
        * postForce D.unit (D.date i) l.val = 0)
    (gs : ℕ → ℕ) (ss : ℕ) (g0 : ∀ i, D.level ≤ i → i ≤ D.data.k → 0 < gs i)
    (gc₀ : ∀ i, D.level ≤ i → i ≤ D.data.k → IsCut F (gs i - 1))
    (gc₁ : ∀ i, D.level ≤ i → i ≤ D.data.k → IsCut F (gs i + M))
    (gaps : ∀ i (li : D.level ≤ i) (ik : i ≤ D.data.k),
      D.gap i = gapMask h.left (g0 i li ik) (gc₀ i li ik) (gc₁ i li ik))
    (s0 : 0 < ss) (sc₀ : IsCut F (ss - 1)) (sc₁ : IsCut F (ss + M))
    (slab : D.slab = gapMask h.left s0 sc₀ sc₁)
    (upper : ∀ i, D.level < i → i ≤ D.data.k → v.val < m ∧ gs i + m ≤ N ∧
      OpeningPeriods h E (gs i) v.val m)
    (bottom : gs D.level + (D.z + δ) ≤ N ∧ OpeningPeriods h E (gs D.level) v.val (D.z + δ))
    (slabOpen : ss + (D.z + δ) ≤ N ∧ OpeningPeriods h E ss v.val (D.z + δ)) :
    WindowFacts D c m v δ := by
  have lk := D.level_le
  refine windowFacts_of_word D L ha h.left unit cutA v δ δ0 δv vz cut top
    (fun i li ik => ?_) ?_ ?_
  · obtain ⟨vm, bN, op⟩ := upper i li ik
    rw [gaps i li.le ik]
    exact stop_lt_of_openings h reach E invariant _ _ _ v vm bN op
  · rw [gaps D.level le_rfl lk]
    exact stop_lt_of_openings h reach E invariant _ _ _ v (by omega) bottom.1 bottom.2
  · rw [slab]
    exact stop_lt_of_openings h reach E invariant _ _ _ v (by omega) slabOpen.1 slabOpen.2

end SkewExistenceAyb.Forces
