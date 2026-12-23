/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkRunGeometry.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionMirrorEnd
import SkewRestorationClock.Grid.PrivateReturnPaired
import SkewRestorationClock.Grid.LargeMateUnique
import SkewRestorationClock.Operators.HeadsHalfTurn

/-!
# Free runs and their boundary heads

This module supplies the grid-index geometry for `lem:last-column` and the entering edge.
The turned board at index `j` uses the rotated profile at `j`, not at `M - j`; the latter
index comes in only when reflecting the *intervals* of the original profile.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Domino

/-- Head `j` is outside every large component in this reading. -/
def IsFreeForward {r : ℕ} (PH : Profile (r + 1)) (p w j : ℕ) : Prop :=
  ¬ ∃ a l, LargeComp PH p w a l ∧ a ≤ j ∧ j ≤ a + l

/-- Head `j` is free in both readings, with the same index in their respective coordinates. -/
def IsDoublyFree {r : ℕ} (PH : Profile (r + 1)) (p w j : ℕ) : Prop :=
  IsFreeForward PH p w j ∧ IsFreeForward PH.rotate p w j

/-- Diagram-level freeness is independent of the profile presenting the diagram. -/
theorem isFreeForward_iff_no_largeMateComp {r : ℕ} (PH : Profile (r + 1)) {H : Diagram}
    {v : ℤ × ℤ} (hHv : H = translate v PH.cells) (p w j : ℕ) :
    IsFreeForward PH p w j ↔
      ∀ a l, LargeMateComp H p w a l → ¬ (a ≤ j ∧ j ≤ a + l) := by
  constructor
  · intro hf a l hL hj
    exact hf ⟨a, l, (largeMateComp_iff PH hHv p w a l).mp hL, hj.1, hj.2⟩
  · rintro hf ⟨a, l, hL, h₁, h₂⟩
    exact hf a l ((largeMateComp_iff PH hHv p w a l).mpr hL) ⟨h₁, h₂⟩

/-- The large spans, without their start indices, are invariant under the turn. -/
theorem exists_largeComp_rotate_iff {r p w M l : ℕ} {PH : Profile (r + 1)}
    (hsp : Prof.span PH = M * p + w) :
    (∃ a, LargeComp PH.rotate p w a l) ↔ ∃ a, LargeComp PH p w a l := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨_, (Strip.largeComp_rotate hsp ha).2⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, (largeComp_rotate' hsp ha).2⟩

/-- Freeness of an interval reflects its index when transported to the opposite profile. -/
theorem isFreeForward_rotate_iff {r p w M j : ℕ} {PH : Profile (r + 1)}
    (hsp : Prof.span PH = M * p + w) (hj : j ≤ M) :
    IsFreeForward PH.rotate p w j ↔ IsFreeForward PH p w (M - j) := by
  constructor
  · rintro hf ⟨a, l, hL, ha, hb⟩
    obtain ⟨hbound, hL'⟩ := largeComp_rotate' hsp hL
    exact hf ⟨M - a - l, l, hL', by omega, by omega⟩
  · rintro hf ⟨a, l, hL, ha, hb⟩
    obtain ⟨hbound, hL'⟩ := Strip.largeComp_rotate hsp hL
    exact hf ⟨M - a - l, l, hL', by omega, by omega⟩

private theorem isCut_cast_iff {m n k : ℕ} (e : m = n)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    IsCut (e ▸ L : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField) k ↔ IsCut L k := by
  subst n
  rfl

/-- A cut at index `a` on the turned board is at index `a` on the rotated profile. -/
theorem isCut_antiT_iff_rotate {r a : ℕ} (PH : Profile (r + 1)) :
    IsCut (antiT (Prof.properPaddedInverse PH)) a ↔
      IsCut (Prof.properPaddedInverse PH.rotate) a := by
  rw [← properPaddedInverse_rotate PH]
  exact isCut_cast_iff (Domino.span_rotate_eq PH) _

/-- If a covered head immediately follows a free head, it is the start of its component. -/
theorem largeComp_start_of_free_pred {r p w j a l : ℕ} {PH : Profile (r + 1)}
    (hj : 0 < j) (hf : IsFreeForward PH p w (j - 1))
    (hL : LargeComp PH p w a l) (ha : a ≤ j) (hb : j ≤ a + l) : a = j := by
  by_contra h
  exact hf ⟨a, l, hL, by omega, by omega⟩

/-- If a covered head immediately precedes a free head, it is the end of its component. -/
theorem largeComp_end_of_free_succ {r p w j a l : ℕ} {PH : Profile (r + 1)}
    (hf : IsFreeForward PH p w (j + 1))
    (hL : LargeComp PH p w a l) (ha : a ≤ j) (hb : j ≤ a + l) : a + l = j := by
  by_contra h
  exact hf ⟨a, l, hL, by omega, by omega⟩

/-- Given a later obstruction, the run of heads satisfying `Q` has a first stop no later than it. -/
theorem exists_first_run_stop {Q : ℕ → Prop} {i b : ℕ} (hi : Q i) (hib : i ≤ b) (hb : ¬ Q b) :
    ∃ k, i < k ∧ k ≤ b ∧ ¬ Q k ∧ (∀ j, i ≤ j → j < k → Q j) := by
  classical
  have hex : ∃ k, i ≤ k ∧ ¬ Q k := ⟨b, hib, hb⟩
  obtain ⟨hik, hk⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, lt_of_le_of_ne hik (fun e => hk (e ▸ hi)),
    Nat.find_min' hex ⟨hib, hb⟩, hk, ?_⟩
  intro j hij hj
  by_contra h
  exact (Nat.find_min hex hj) ⟨hij, h⟩

/-- A maximum gives a later obstruction for a run of doubly free heads beginning at its span. -/
theorem exists_first_stop_at_greatest {r p w M t a : ℕ} {PH : Profile (r + 1)}
    (hp : 0 < p) (hsp : Prof.span PH = M * p + w) (hL : LargeComp PH p w a t)
    {Q : ℕ → Prop} (hQ : ∀ j, Q j → IsDoublyFree PH p w j) (ht : Q t) :
    ∃ k, t < k ∧ k < M ∧ ¬ Q k ∧ (∀ j, t ≤ j → j < k → Q j) := by
  have hta : t < a := by
    by_contra h
    exact (hQ t ht).1 ⟨a, t, hL, by omega, by omega⟩
  have ha : a < M := by have := largeComp_end_lt hp hsp hL; omega
  have hbad : ¬ Q a := fun h => (hQ a h).1 ⟨a, t, hL, le_rfl, Nat.le_add_right a t⟩
  obtain ⟨k, htk, hka, hk, hrun⟩ := exists_first_run_stop ht hta.le hbad
  exact ⟨k, htk, lt_of_le_of_lt hka ha, hk, hrun⟩

end SkewRestorationClock.Grid
