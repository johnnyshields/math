/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropSelectedShorterLists

/-! The certified base case and the exact first missing least-step obligation. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewGluing
  SkewRestorationClock SkewRestorationClock.Words
open PowerSeries (coeff)

/-- Every certified intermediate step remains between `d` and the actual selected `b` in
the divisibility order. -/
theorem offset_growth_divisors {b d H D : ℕ} {Fu : ℕ → ZMod b → HField}
    (db : d ∣ b) (growth : OffsetGrowth Fu H d D) : d ∣ D ∧ D ∣ b := by
  induction growth with
  | base => exact ⟨dvd_rfl, db⟩
  | step prev DE Eb keeps least ih => exact ⟨ih.1.trans DE, Eb⟩

/-- The `ZMod` exceptional class in `OffsetGrowth` is exactly divisibility of the actual
representative by the current step. -/
theorem offset_off_grid_iff {b d : ℕ} [NeZero b] (db : d ∣ b) (r : ZMod b) :
    ZMod.castHom db (ZMod d) r ≠ 0 ↔ ¬d ∣ r.val := by
  have eq : ZMod.castHom db (ZMod d) r = (r.val : ZMod d) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val r]
    simp
  rw [eq]
  exact not_congr (ZMod.natCast_eq_zero_iff r.val d)

/-- At a positive grade the `OffsetGrowth` guard is the same off-grid disjunction used by the
integer stable-period construction; the `H=0` alternative there is impossible on this grade. -/
theorem offset_positive_exception_iff {b d H u : ℕ} [NeZero b]
    (db : d ∣ b) (r : ZMod b) (u0 : 0 < u) :
    (u = H → ZMod.castHom db (ZMod d) r ≠ 0) ↔
      (u ≠ H ∨ H = 0 ∨ ¬d ∣ r.val) := by
  rw [offset_off_grid_iff]
  by_cases e : u = H
  · subst H
    simp [u0.ne']
  · simp [e]

/-- The first strict constructor step of `OffsetGrowth` on these exact cyclic profiles. -/
def FirstOffsetStep {b : ℕ} (Fu : ℕ → ZMod b → HField) (H d : ℕ) : Prop :=
  ∃ (E : ℕ) (dE : d ∣ E) (Eb : E ∣ b), d < E ∧
    (∀ u, 0 < u → u < d → ∀ r : ZMod b,
      (u = H → ZMod.castHom (dE.trans Eb) (ZMod d) r ≠ 0) → Fu u (r + E) = Fu u r) ∧
    (∀ E', d ∣ E' → E' ∣ b →
      (∀ u, 0 < u → u < d → ∀ r : ZMod b,
        (u = H → ZMod.castHom (dE.trans Eb) (ZMod d) r ≠ 0) → Fu u (r + E') = Fu u r) →
      E ∣ E')

/-- If an `OffsetGrowth` certificate actually reaches a larger selected step, it contains a
first strict increase from `d`, with the precise least-shift condition and the off-d exception. -/
theorem offset_growth_first_strict_step {b d H D : ℕ} {Fu : ℕ → ZMod b → HField}
    (b0 : 0 < b) (db : d ∣ b) (growth : OffsetGrowth Fu H d D) (strict : d < D) :
    FirstOffsetStep Fu H d := by
  induction growth with
  | base => omega
  | @step D E prev DE Eb keeps least ih =>
    by_cases eq : D = d
    · subst D
      exact ⟨E, DE, Eb, strict, keeps, least⟩
    · have div := (offset_growth_divisors db prev).1
      have D_b := (offset_growth_divisors db prev).2
      have D0 : 0 < D := Nat.pos_of_dvd_of_pos D_b b0
      have dD : d < D := lt_of_le_of_ne (Nat.le_of_dvd D0 div) (Ne.symm eq)
      exact ih dD

/-- The actual selected `CaseA` profile has a certified growth chain when its selected step is
the leading period.  The `d=Q` subcase forces that equality from the same divisibility data. -/
theorem selected_caseA_growth_base {F B : Diagram} {m c n Q t q₀ : ℕ}
    {h : Coequal F B (m + c)} (FM : FirstMarkBelow (m + c)) (OB : OrientedBelow (m + c))
    (pair : IsNonrotationPair F B) (c0 : 0 < c) (nm : n ≤ m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ)) :
    ∃ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField) (d : ℕ) (G : ℤ → HField),
      Changed (ent h.xM) (ent h.turn.xM) X' Y' ∧
      (∀ i ≤ m + c, ∀ j ≤ m + c, m < i + j → i + j ≤ m + c → X' i j = 0) ∧
      PowerSeries.constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
      (∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0) ∧
      (m - n + 2 * c + 3 ≤ d) ∧
      (∀ i : ℤ, -(c : ℤ) ≤ i → i ≤ (m - n : ℕ) + c → G i = 0) ∧
      TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
        (boxX X' m φ) (boxY Y' m φ (m - n)) ∧
      (CaseA (boxX X' m φ) (m : ℤ) Q Q →
        ∃ (b : ℕ) (Fu : ℕ → ZMod b → HField), b ∣ Q ∧
          ShorterLists h (m - n) b c d Fu ∧
          NaturalHead F (m + c) Q c b ∧ NaturalHead B (m + c) Q c b ∧
          NaturalHead (rotate F) (m + c) Q c b ∧ NaturalHead (rotate B) (m + c) Q c b ∧
          2 * Q + 3 * b + c ≤ m + c ∧
          (d = b → OffsetGrowth Fu (m - n) d b) ∧
          (d = Q → b = Q ∧ OffsetGrowth Fu (m - n) d b) ∧
          (d < b → OffsetGrowth Fu (m - n) d b → FirstOffsetStep Fu (m - n) d)) := by
  obtain ⟨X', Y', φ, d, G, ch, low, h0, h1, norm, step, blank, TL, caseA⟩ :=
    selected_caseA_raw_shorter_and_heads FM OB pair c0 nm lose data interior gcd
  refine ⟨X', Y', φ, d, G, ch, low, h0, h1, norm, step, blank, TL, ?_⟩
  intro empty
  obtain ⟨b, Fu, bQ, SL, headF, headB, headRF, headRB, fit⟩ := caseA empty
  refine ⟨b, Fu, bQ, SL, headF, headB, headRF, headRB, fit, ?_, ?_, ?_⟩
  · intro eq
    subst b
    exact OffsetGrowth.base
  · intro dQ
    have bEq : b = Q := Nat.dvd_antisymm bQ (dQ ▸ SL.dvd)
    refine ⟨bEq, ?_⟩
    rw [← dQ] at bEq
    subst b
    exact OffsetGrowth.base
  · intro strict growth
    exact offset_growth_first_strict_step (Nat.pos_of_dvd_of_pos bQ data.lag_pos) SL.dvd growth strict

end SkewExistenceAyb.OneShort
