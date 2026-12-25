/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Prefix.FlatWitness
import SkewExistenceAyb.Induction.Consequences
import SkewExistenceAyb.Grids.TrueStrip

/-!
# The hypotheses of the cases `m = N` of `sec:consequences` on a coequal pair

The coequal pair of span `15` of `Prefix/FlatWitness.lean` is a nonrotation pair with more than
two losses in both readings, and one of its readings satisfies `Entry` with both first totals
equal to the span.  So every hypothesis of the case `m = n = N` other than the induction
hypotheses `FirstMarkBelow` and `OrientedBelow` holds together.
-/

namespace SkewExistenceAyb.Closeout

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Flat
  SkewExistenceAyb.Induction

/-- Every entry of `X` of total below the span vanishes for a lower triangular `[X]`, so the
first totals of an entry are the span. -/
private theorem total_eq {F B : Diagram} {N m Q : ℕ} {M : ℕ → ℕ → HField}
    (low : VanishesBelow M N N) (mN : m ≤ N) (QN : 2 * Q ≤ m) (ne : M Q (m - Q) ≠ 0) : m = N := by
  by_contra c
  exact ne (low _ _ (by omega) (by omega) (by omega))

theorem full_entry_instance :
    ∃ (F B : Diagram) (h : Coequal F B 15) (Q t D q₀ : ℕ),
      IsNonrotationPair F B ∧ TwoReadingsLose F B ∧ Entry h 15 15 Q t D q₀ := by
  have diagram_ne : ∀ {A A' : Diagram} {R R' : Finset ℕ} (f : IsFlat A 15 R)
      (f' : IsFlat A' 15 R') (k : ℕ), 0 < k → k < 15 → k ∈ R → k ∉ R' → ¬ IsTranslate A A' := by
    intro A A' R R' f f' k k0 k15 kR kR' tr
    have e := Grids.uA_of_isTranslate f.connected f'.connected tr
    have h1 : uA f.connected k ≠ 0 := (uA_ne_zero_iff f.connected).2 (by
      rw [boundaryY, mem_filter, mem_range, f.span_eq]
      exact ⟨by omega, by rw [(f.letters k k0 k15).2, ite_eq_left kR]⟩)
    have h2 : uA f'.connected k = 0 := by
      by_contra c
      have m := (uA_ne_zero_iff f'.connected).1 c
      rw [boundaryY, mem_filter] at m
      rw [(f'.letters k k0 k15).2, ite_eq_right kR'] at m
      exact zero_ne_one m.2
    exact h1 (e ▸ h2)
  have rotF := flatF.rot
  rw [show SF.image (15 - ·) = {2, 5, 8, 9, 11, 12, 14} by decide] at rotF
  have rotG := flatG.rot
  rw [show SG.image (15 - ·) = {2, 3, 5, 6, 8, 11, 14} by decide] at rotG
  have pair : IsNonrotationPair F G :=
    ⟨flatF.connected, flatG.connected, coequal.schur,
      diagram_ne flatF flatG 3 (by omega) (by omega) (by decide) (by decide),
      diagram_ne rotF flatG 2 (by omega) (by omega) (by decide) (by decide)⟩
  -- more than two losses in either reading
  have many : ∀ {A A' : Diagram} {R R' : Finset ℕ} (f : IsFlat A 15 R) (f' : IsFlat A' 15 R')
      (T : Finset ℕ), 2 < T.card → (∀ k ∈ T, 0 < k ∧ k < 15 ∧ k ∈ R ∧ k ∉ R') →
      2 < (losses A A').card := by
    intro A A' R R' f f' T hT hk
    refine lt_of_lt_of_le hT (card_le_card_of_injOn (fun k => (Label.Y, k)) (fun k hkT => ?_)
      (fun a _ b _ e => (Prod.ext_iff.1 e).2))
    obtain ⟨k0, k15, kR, kR'⟩ := hk k hkT
    rw [mem_coe, mem_losses]
    refine ⟨by rw [f.span_eq]; omega, ?_, ?_⟩
    · change wordY A k = 1
      rw [(f.letters k k0 k15).2, ite_eq_left kR]
    · change wordY A' k = 0
      rw [(f'.letters k k0 k15).2, ite_eq_right kR']
  have lose : ∀ B : Diagram, B = G ∨ B = rotate G → TwoReadingsLose F B := by
    have a : 2 < (losses F G).card := by
      refine lt_of_lt_of_le (show 2 < ({(Label.Y, 3), (Label.Y, 6), (Label.X, 9)} :
        Finset (Label × ℕ)).card by decide) (card_le_card fun v hv => ?_)
      simp only [mem_insert, mem_singleton] at hv
      have lf := flatF.letters
      have lg := flatG.letters
      rcases hv with rfl | rfl | rfl
      all_goals
        rw [mem_losses]
        refine ⟨by rw [flatF.span_eq]; omega, ?_, ?_⟩
      · exact (lf 3 (by omega) (by omega)).2.trans (by decide)
      · exact (lg 3 (by omega) (by omega)).2.trans (by decide)
      · exact (lf 6 (by omega) (by omega)).2.trans (by decide)
      · exact (lg 6 (by omega) (by omega)).2.trans (by decide)
      · change 1 - wordX F 9 = 1
        rw [(lf 9 (by omega) (by omega)).1]
        decide
      · change 1 - wordX G 9 = 0
        rw [(lg 9 (by omega) (by omega)).1]
        decide
    have b : 2 < (losses F (rotate G)).card :=
      many flatF rotG {1, 4, 7} (by decide) (by decide)
    rintro B (rfl | rfl)
    · exact ⟨a, b⟩
    · exact ⟨b, by rw [SkewGluing.rotate_rotate]; exact a⟩
  obtain ⟨B, h, m, n, Q, t, D, q₀, hB, data⟩ := exists_entry pair flatF.span_eq
  have low : VanishesBelow (ent h.xM) 15 15 ∧ VanishesBelow (ent h.turn.xM) 15 15 := by
    have lowX : ∀ {A A' : Diagram} {R R' : Finset ℕ} (f : IsFlat A 15 R) (f' : IsFlat A' 15 R')
        (k : Coequal A A' 15), VanishesBelow (ent k.xM) 15 15 := fun f f' k =>
      Coequal.Lower.vanishesBelow (Flat.lower k f f')
    have pairB : IsNonrotationPair F B := by
      rcases hB with rfl | rfl
      exacts [pair, isNonrotationPair_rotate_right pair]
    rcases hB with rfl | rfl
    · exact ⟨lowX flatF flatG h, lowX flatF rotG h.turn⟩
    · have rr : IsFlat (rotate (rotate G)) 15 SG := by
        rw [SkewGluing.rotate_rotate]
        exact flatG
      exact ⟨lowX flatF rotG h, lowX flatF rr h.turn⟩
  have mN : m = 15 := total_eq (F := F) (B := B) low.1 data.mN (by have := data.double; omega)
    data.activeX
  have nN : n = 15 := by
    have := data.order
    have := data.double
    have := data.mN
    have := data.nN
    by_contra c
    exact data.activeY (low.2 t (n - t) (by omega) (by omega) (by omega))
  subst mN nN
  have pairB : IsNonrotationPair F B := by
    rcases hB with rfl | rfl
    exacts [pair, isNonrotationPair_rotate_right pair]
  exact ⟨F, B, h, Q, t, D, q₀, pairB, lose B hB, data⟩

end SkewExistenceAyb.Closeout
