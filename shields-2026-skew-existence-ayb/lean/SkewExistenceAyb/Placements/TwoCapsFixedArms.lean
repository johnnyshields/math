/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.TwoCapsEndTests

/-! # Fixed arms at the two-caps crossing

In the paper's crossing case `I=x+s<t`, `J=x+T≥t+c`, the direction
`q=η+s` satisfies `q<T`. Thus both fixed arms clip; their actual endpoint
coefficients are zero without replacing any closing column by initial data.
-/

namespace SkewExistenceAyb.Placements.TwoCapsFixedArms

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

/-- Both fixed intervals in `eq:padded-arms` lie outside the true board when
the reach exceeds the direction. -/
theorem fixed_arms_clip (B : Board HField) {q T : ℕ} (negative : q < T) (v : ℕ) :
    B.ent ((q : ℤ)-T-v) q = 0 ∧
    B.ent ((B.l : ℤ)-q) ((B.l : ℤ)-q+T+v) = 0 := by
  constructor
  · unfold Board.ent cint
    rw [ite_eq_right (by omega)]
  · unfold Board.ent cint
    rw [ite_eq_right (by omega)]

/-- The first physical inequality of the crossing branch. -/
theorem crossing_negative_grade {x s t c η T : ℕ} (before : x+s<t)
    (after : t+c ≤ x+T) (eta : η ≤ c) : η+s < T := by omega

/-- The two actual fixed terms of `eq:padded-arms`, with their genuine board
span, derivative row and input. -/
noncomputable def fixedTerm (B : Board HField) (I J q T v : ℕ) : HField :=
  B.arm v (B.l-J) * B.ent ((q : ℤ)-T-v) q -
    B.arm v I * B.ent ((B.l : ℤ)-q) ((B.l : ℤ)-q+T+v)

/-- Every actual fixed coefficient vanishes, independent of the low units,
the interior, and any value of the terminal column. -/
theorem fixedTerm_zero (B : Board HField) (I J : ℕ) {q T : ℕ}
    (negative : q < T) (v : ℕ) : fixedTerm B I J q T v = 0 := by
  have H := fixed_arms_clip B negative v
  rw [fixedTerm, H.1, H.2, mul_zero, mul_zero, sub_self]

/-- Consequently the two fixed-arm coefficients agree on any two actual
boards; the two stops may be distinct and no completion at either terminal
is involved. -/
theorem two_boards_fixed_comparison (B₁ B₂ : Board HField)
    (I₁ J₁ I₂ J₂ : ℕ) {q T : ℕ} (negative : q < T) (v : ℕ) :
    fixedTerm B₁ I₁ J₁ q T v = fixedTerm B₂ I₂ J₂ q T v := by
  rw [fixedTerm_zero B₁ I₁ J₁ negative, fixedTerm_zero B₂ I₂ J₂ negative]

/-- The full crossing equation is zero at the actual natural stop, as in the
third end test: both moving arms cross the before-cut, both fixed arms clip,
and the quadratic part has negative grade. -/
theorem crossing_zero {F G : Diagram} {N η t c b : ℕ} {h : Coequal F G N}
    (head : NaturalHead F N t c b)
    (reach : ∀ i j, i+j+η < N → ent h.xM i j = 0)
    {x s T : ℕ} (tpos : 0 < t) (before : x+s < t)
    (after : t+c ≤ x+T) (fit : x+T ≤ N)
    (eta : η ≤ c) (dirpos : 0 < η+s) (dirfit : η+s ≤ N) :
    (h.board η reach).deriv (x+s) (N-(x+T)) (N-(η+s)) = 0 := by
  have neg := crossing_negative_grade before after eta
  have H := TwoCapsEndTests.crossing_ordered_test (h := h) head reach tpos before
    (by omega) fit dirpos dirfit (by omega)
  rw [H]
  apply Finset.sum_eq_zero
  intro v _
  have hv := fixed_arms_clip (h.board η reach) neg v
  change (h.board η reach).arm v (N-(x+T)) *
      (h.board η reach).ent ((η+s : ℤ)-T-v) (η+s) -
      (h.board η reach).arm v (x+s) *
        (h.board η reach).ent ((N : ℤ)-(η+s)) ((N : ℤ)-(η+s)+T+v) = 0
  change (h.board η reach).ent (((η+s : ℕ) : ℤ)-T-v) (η+s) = 0 ∧
    (h.board η reach).ent ((N : ℤ)-(η+s)) ((N : ℤ)-(η+s)+T+v) = 0 at hv
  simp only [Nat.cast_add] at hv
  rw [hv.1, hv.2, mul_zero, mul_zero, sub_self]

/-- A crossing on each of two natural stops gives the same genuine ordered
derivative: both are zero. This compares the actual fixed coefficients rather
than using an initial substitute for either last column. -/
theorem two_natural_stops {F₁ G₁ F₂ G₂ : Diagram} {N₁ N₂ η c b t₁ t₂ : ℕ}
    (h₁ : Coequal F₁ G₁ N₁) (h₂ : Coequal F₂ G₂ N₂)
    (head₁ : NaturalHead F₁ N₁ t₁ c b) (head₂ : NaturalHead F₂ N₂ t₂ c b)
    (r₁ : ∀ i j, i+j+η < N₁ → ent h₁.xM i j = 0)
    (r₂ : ∀ i j, i+j+η < N₂ → ent h₂.xM i j = 0)
    {x₁ x₂ s T : ℕ} (t₁pos : 0 < t₁) (t₂pos : 0 < t₂)
    (before₁ : x₁+s < t₁) (before₂ : x₂+s < t₂)
    (after₁ : t₁+c ≤ x₁+T) (after₂ : t₂+c ≤ x₂+T)
    (fit₁ : x₁+T ≤ N₁) (fit₂ : x₂+T ≤ N₂) (eta : η ≤ c)
    (dirpos : 0 < η+s) (dirfit₁ : η+s ≤ N₁) (dirfit₂ : η+s ≤ N₂) :
    (∀ v : ℕ, fixedTerm (h₁.board η r₁) (x₁+s) (x₁+T) (η+s) T v =
      fixedTerm (h₂.board η r₂) (x₂+s) (x₂+T) (η+s) T v) ∧
    (h₁.board η r₁).deriv (x₁+s) (N₁-(x₁+T)) (N₁-(η+s)) =
      (h₂.board η r₂).deriv (x₂+s) (N₂-(x₂+T)) (N₂-(η+s)) := by
  have neg := crossing_negative_grade before₁ after₁ eta
  constructor
  · intro v
    exact two_boards_fixed_comparison _ _ _ _ _ _ neg v
  · rw [crossing_zero head₁ r₁ t₁pos before₁ after₁ fit₁ eta dirpos dirfit₁,
        crossing_zero head₂ r₂ t₂pos before₂ after₂ fit₂ eta dirpos dirfit₂]

/-- The zero crossing equation on the ambient pair, together with both gauges
of the actual cap leaf. Unlike the next boundary branch this needs neither
low-unit comparison nor an initial-column replacement. -/
theorem cap_leaf_and_crossing
    {F G P Zs D D' : Diagram} {N t b c d a A : ℕ} [NeZero b]
    (E : Layers.CapData F G P Zs N t c)
    (f : ℕ → ZMod b → HField)
    (C : CapLists (Layers.cap_input E).1 t b c d a f)
    (M : Matched (D := D) (D' := D') (Layers.cap_input E).1.turn A (b+c))
    (capReach : (Layers.cap_input E).1.turn.ReachLE (c-a))
    (aligned : d ∣ A) (pitch : b ∣ t)
    (head : NaturalHead F N t c b)
    (ambientReach : ∀ i j, i+j+(c-a) < N → ent E.pair.turn.xM i j = 0)
    {x s T : ℕ} (before : x+s < t) (after : t+c ≤ x+T) (fit : x+T ≤ N)
    (dirpos : 0 < (c-a)+s) (dirfit : (c-a)+s ≤ N) :
    (coeff 0 (M.left.nu (Layers.cap_input E).1.turn.left) = 1 ∧
      ∀ w, 0 < w → w ≤ c → coeff w (M.left.nu (Layers.cap_input E).1.turn.left) = 0) ∧
    (coeff 0 (M.left.mu (Layers.cap_input E).1.turn.left) = 1 ∧
      ∀ w, 0 < w → w ≤ c → coeff w (M.left.mu (Layers.cap_input E).1.turn.left) = 0) ∧
    (E.pair.turn.board (c-a) ambientReach).deriv
      (x+s) (N-(x+T)) (N-((c-a)+s)) = 0 := by
  have gauges := TwoCapsTurnedGauge.both_end_parent_gauges f C M capReach aligned rfl pitch
  have zero := crossing_zero (h := E.pair.turn) head ambientReach E.capF.pos before after fit
    (Nat.sub_le _ _) dirpos dirfit
  exact ⟨gauges.1, gauges.2, zero⟩

end SkewExistenceAyb.Placements.TwoCapsFixedArms
