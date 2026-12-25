/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Top.Prefix
import SkewExistenceAyb.Boundary.Native
import SkewExistenceAyb.Induction.Statements

/-!
# The two-loss exit of a full first diagonal

Formalizes the entry of `sec:top` of `shields-2026-skew-existence-ayb.tex`: if no active pair of
the first diagonal lies strictly inside `(q, N - q)`, then `eq:native-hole` leaves at most two
losses, and `lem:losses` applies.

* `losses_le_two`: at most two losses (unconditional).
* `oriented_of_no_interior`: the oriented conclusion, from `LossesStatement`.
-/

namespace SkewExistenceAyb.Top

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Induction Matrix Finset

variable {F G : Diagram} {N q : ℕ}

/-- With no active pair strictly inside `(q, N - q)`, the reading `G` loses at most two labeled
positions of `F`. -/
theorem losses_le_two (h : Coequal F G N) (vX : VanishesBelow (ent h.xM) N N)
    (hmin : ∀ i < q, diagList (ent h.xM) N i = 0)
    (hno : ∀ a, q < a → a < N - q → diagList (ent h.xM) N a = 0) :
    (losses F G).card ≤ 2 := by
  have hl : h.Lower := Coequal.lower_of_vanishesBelow vX
  -- a loss sits strictly inside the word, and its diagonal entry is `±1`
  have key : ∀ v ∈ losses F G, v.2 ≤ N ∧ diagList (ent h.xM) N v.2
      = match v.1 with | .Y => 1 | .X => -1 := by
    rintro ⟨lab, i⟩ hv
    rw [losses, mem_filter, mem_product, mem_range] at hv
    obtain ⟨⟨-, hi⟩, hF, hG⟩ := hv
    rw [h.span_left] at hi
    have hiN : i ≤ N := by omega
    refine ⟨hiN, ?_⟩
    have hi0 : 0 < i := by
      refine Nat.pos_of_ne_zero fun e => ?_
      change i = 0 at e
      subst e
      cases lab <;> simp [support, wordX_zero, wordY_zero] at hF hG
    have hiN' : i < N := by
      refine lt_of_le_of_ne hiN fun e => ?_
      have e1 : span F = i := h.span_left.trans e.symm
      have x1 := wordX_span h.left
      have y1 := wordY_span h.left
      rw [e1] at x1 y1
      cases lab <;> simp [support, x1, y1] at hF hG
    rw [← h.diagK_eq_diagList hiN]
    cases lab
    · simp only [support] at hF hG
      refine h.diagK_of_loss_output hl hi0 hiN' (fun c => ?_) ?_
      · rw [boundaryX, mem_filter] at c
        omega
      · rw [boundaryX, mem_filter, mem_range]
        exact ⟨by rw [h.span_right]; omega, by omega⟩
    · simp only [support] at hF hG
      refine h.diagK_of_loss_input hl hi0 hiN' ?_ fun c => ?_
      · rw [boundaryY, mem_filter, mem_range]
        exact ⟨by rw [h.span_left]; omega, hF⟩
      · rw [boundaryY, mem_filter] at c
        omega
  -- so it sits at `q` or at `N - q`, one label at each
  have hpos : ∀ v ∈ losses F G, v.2 = q ∨ v.2 = N - q := by
    intro v hv
    obtain ⟨hvN, ha⟩ := key v hv
    have hne : diagList (ent h.xM) N v.2 ≠ 0 := by
      rw [ha]
      cases v.1 <;> simp
    have h1 : ¬v.2 < q := fun c => hne (hmin _ c)
    have h2 : ¬N - q < v.2 := fun c => by
      have := h.diagList_odd (m := N) hvN
      rw [hmin (N - v.2) (by omega)] at this
      exact hne (neg_eq_zero.1 this.symm)
    rcases eq_or_lt_of_le (not_lt.1 h1) with e | h3
    · exact Or.inl e.symm
    rcases eq_or_lt_of_le (not_lt.1 h2) with e | h4
    · exact Or.inr e
    exact absurd (hno _ h3 h4) hne
  have hinj : Set.InjOn Prod.snd (losses F G : Set (Label × ℕ)) := by
    rintro ⟨l, i⟩ hv ⟨l', j⟩ hw (e : i = j)
    subst e
    have a := (key _ hv).2
    have b := (key _ hw).2
    rw [a] at b
    have htwo : (1 : HField) ≠ -1 := fun c => by
      have : (2 : HField) = 0 := by linear_combination c
      exact two_ne_zero this
    cases l <;> cases l'
    · rfl
    · exact absurd b.symm htwo
    · exact absurd b htwo
    · rfl
  rw [← card_image_of_injOn hinj]
  refine le_trans (card_le_card (t := {q, N - q}) fun i hi => ?_) card_le_two
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hi
  rcases hpos v hv with e | e <;> simp [e]

/-- **The two-loss exit.**  Conditional on `LossesStatement` (`lem:losses`) and the statement of
the smaller spans: if no active pair lies strictly inside `(q, N - q)`, the pair satisfies the
oriented conclusion, for either choice `B` of the mate of which `G` is a reading. -/
theorem oriented_of_no_interior (hL : LossesStatement N) (hE : FirstMarkBelow N) {B : Diagram}
    (hp : IsNonrotationPair F B) (hGB : G = B ∨ G = rotate B) (h : Coequal F G N)
    (vX : VanishesBelow (ent h.xM) N N) (hmin : ∀ i < q, diagList (ent h.xM) N i = 0)
    (hno : ∀ a, q < a → a < N - q → diagList (ent h.xM) N a = 0) :
    OrientedConclusion F B hp.left :=
  hL hE F B hp h.span_left ⟨G, hGB, losses_le_two h vX hmin hno⟩

end SkewExistenceAyb.Top
