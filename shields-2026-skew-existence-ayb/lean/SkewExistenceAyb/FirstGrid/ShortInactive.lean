/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FirstGrid.HighGrid

/-!
# Short inactive station (`subsec:first-grid`)

Composition at the next grade, with the actual short-aperture mover made
explicit. The zero-phase branch uses the paper's negative blank instead.
-/

namespace SkewExistenceAyb.FirstGrid

open SkewExistenceAyb.Offsets
open SkewGluing SkewExistenceAyb.Layers SkewRestorationClock.Words
open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Classification Finset

variable {K : Type*} [Field K]
variable {d n a e N M P : ℕ} {X Y : ℕ → ℕ → K}
variable {F : ZMod d → K} {B : ℤ → K}

/-- A fitted actual short-aperture mover is an additional geometric condition,
not a consequence of nonzero zero phase. -/
def ShortMover (d a : ℕ) (F : ZMod d → K) : Prop :=
  ∃ j : ℕ, 0 < j ∧ j + 1 < d ∧ (j : ZMod d) ≠ a ∧
    (j : ZMod d) ≠ -((d + a + 1 : ℕ) : ZMod d) ∧
    F j ≠ F ((j : ZMod d) + ((d + a + 1 : ℕ) : ZMod d))

/-- Both orientations of the short station vanish under a fitted mover.
Old inactivity follows from the actual old-active fit. -/
theorem short_mover_both [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (ae : a < e) (ed : e < d) (mover : ShortMover d a F) :
    Y (2 * d) (n + a + 1 - d) = 0 ∧
      Y (n + a + 1 - d) (2 * d) = 0 := by
  have := D.a_pos
  have := D.M4
  have old : X (2 * d) (n - 2 * d) = 0 := by
    by_contra nz
    have fit := first_high_active_fit D (dvd_mul_left d 2) (by omega) nz
    omega
  obtain ⟨j, j0, fit, ja, jp, move⟩ := mover
  have z := next_high_short_private D post norm norm_next ae ed old j0 fit ja jp move
  exact ⟨z, by rw [D.Y_skew, z, neg_zero]⟩

/-- Full next-grade support when an actual fitted short mover is available. -/
theorem next_support_of_mover [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (ae : a < e) (ed : e < d) (mover : ShortMover d a F)
    {x q : ℕ} (sum : x + q = n + (d + a + 1)) (ne : Y x q ≠ 0) :
    x = d ∨ q = d := by
  have := D.M4
  have := D.a_pos
  have short := short_mover_both D post norm norm_next ae ed mover
  by_cases xs : x = 2 * d
  · subst x
    have qval : q = n + a + 1 - d := by omega
    exact absurd (by rw [qval]; exact short.1) ne
  by_cases qs : q = 2 * d
  · subst q
    have xval : x = n + a + 1 - d := by omega
    exact absurd (by rw [xval]; exact short.2) ne
  exact next_high_support_except_short D post norm norm_next ae ed sum xs qs ne

/-- The next grade is supported in either the zero-phase blank branch or
when a genuine fitted mover is supplied. -/
theorem next_support_of_short_cases [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (ae : a < e) (ed : e < d)
    (cases : (F 0 = 0 ∧ F (-(1 : ZMod d)) = 0) ∨ ShortMover d a F)
    {x q : ℕ} (sum : x + q = n + (d + a + 1)) (ne : Y x q ≠ 0) :
    x = d ∨ q = d := by
  rcases cases with ⟨zero, blank⟩ | mover
  · exact next_high_support_zero D post norm norm_next ae ed zero blank sum ne
  · exact next_support_of_mover D post norm norm_next ae ed mover sum ne

/-- The two established grades supply the complete predecessor support
contract for the grade `d+a+2`. -/
theorem two_grade_prior [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (ae : a < e) (ed : e < d)
    (cases : (F 0 = 0 ∧ F (-(1 : ZMod d)) = 0) ∨ ShortMover d a F) :
    ∀ g, d + a ≤ g → g < d + (a + 2) → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d := by
  intro g lo hi x q sum ne
  by_cases eq : g = d + a
  · subst g
    exact first_high_support D post norm sum ne
  · have eq' : g = d + a + 1 := by omega
    subst g
    exact next_support_of_short_cases D post norm norm_next ae ed cases sum ne

/-- Active predecessor transfers and anchor cancellation at `d+a+2`,
conditional on the actual short-site case and on this grade existing. -/
theorem two_grade_next_inputs [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (ae : a < e) (ed : e < d) (two : a + 2 ≤ e)
    (cases : (F 0 = 0 ∧ F (-(1 : ZMod d)) = 0) ∨ ShortMover d a F) :
    ActiveLowerGrades d n a N (d + (a + 2)) X Y ∧
    (∀ g, 0 < g → g < d + (a + 2) → ∀ v w, ¬d ∣ v → ¬d ∣ w →
      v ≤ n + a → w ≤ n + a →
      n - d + v + w = n + (n + a) + (d + (a + 2)) →
      lift Y n g (n - d) * (X v (n + a + (d + (a + 2)) - g - v) +
        X w (n + a + (d + (a + 2)) - g - w)) = 0) := by
  have prior := two_grade_prior D post norm norm_next ae ed cases
  exact ⟨later_high_active_lower D (by omega) two prior,
    later_high_anchor D (by omega) two ed prior⟩

/-- At the doubled-grid station, every positive predecessor other than
grade `d` has zero responses on both grid legs. -/
theorem collision_predecessor_lifts [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    {g : ℕ} (g0 : 0 < g) (gs : g < d + a + 1) (gd : g ≠ d) :
    lift Y n g (2 * d) = 0 ∧ lift Y n g n = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have uval : lift Y n g (2 * d) = Y (n + g - 2 * d) (2 * d) := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + g - (2 * d : ℕ)).toNat = n + g - 2 * d by omega]
  have nval : lift Y n g n = Y g n := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + g - (n : ℕ)).toNat = g by omega]
  have cap : n + g - 2 * d = d → False := by
    intro eq
    have div : d ∣ g := by
      have h : d ∣ n + g := by
        rw [show n + g = 2 * d + d by omega]
        exact dvd_add (dvd_mul_left d 2) dvd_rfl
      exact (Nat.dvd_add_right D.d_n).1 h
    obtain ⟨m, hm⟩ := div
    have m2 : m < 2 := by
      by_contra c
      have := Nat.mul_le_mul_left d (show 2 ≤ m by omega)
      omega
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · omega
    · exact gd (by rw [hm, Nat.mul_one])
  have capn : g = d ∨ n = d → False := by
    rintro (h | h)
    · exact gd h
    · omega
  have capu : n + g - 2 * d = d ∨ 2 * d = d → False := by
    rintro (h | h)
    · exact cap h
    · omega
  constructor
  · rw [uval]
    by_contra nz
    rcases lt_trichotomy g d with lt | eq | gt
    · exact capu ((D.toTiedData.settled g0 lt).support _ _ (by omega) nz).2
    · exact gd eq
    · by_cases before : g < d + a
      · exact capu ((D.upper gt before).1 _ _ (by omega) nz)
      · have eq : g = d + a := by omega
        subst g
        exact capu (first_high_support D post norm (by omega) nz)
  · rw [nval]
    by_contra nz
    rcases lt_trichotomy g d with lt | eq | gt
    · exact capn ((D.toTiedData.settled g0 lt).support _ _ (by omega) nz).2
    · exact gd eq
    · by_cases before : g < d + a
      · exact capn ((D.upper gt before).1 _ _ (by omega) nz)
      · have eq : g = d + a := by omega
        subst g
        exact capn (first_high_support D post norm (by omega) nz)

/-- All three old legs of the doubled-grid station vanish. -/
theorem collision_old_legs [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B) :
    SiteArrays.oldLeg X Y n a (2 * d) n n = 0 ∧
      SiteArrays.oldLeg X Y n a n n (2 * d) = 0 ∧
      SiteArrays.oldLeg X Y n a n (2 * d) n = 0 := by
  have := D.M4
  have := D.a_pos
  have := D.a_lt
  have old : X (2 * d) (n - 2 * d) = 0 := by
    by_contra nz
    have fit := first_high_active_fit D (dvd_mul_left d 2) (by omega) nz
    omega
  have uold : ∀ v w, SiteArrays.oldLeg X Y n a (2 * d) v w = 0 := by
    intro v w
    unfold SiteArrays.oldLeg
    refine sum_eq_zero fun p hp => ?_
    have := mem_range.1 hp
    by_cases z : X (2 * d) p = 0
    · rw [z, zero_mul]
    exfalso
    have dp := (D.X_old (2 * d) p (by omega) z).2
    have np : n ≤ 2 * d + p := by
      by_contra b
      exact z (D.X_below _ _ (by omega))
    have div : d ∣ p - (n - 2 * d) :=
      Nat.dvd_sub dp (Nat.dvd_sub D.d_n (dvd_mul_left d 2))
    have diff := Nat.eq_zero_of_dvd_of_lt div (by omega : p - (n - 2 * d) < d)
    exact z (by rw [show p = n - 2 * d by omega]; exact old)
  have nold : ∀ v w, SiteArrays.oldLeg X Y n a n v w = 0 := by
    intro v w
    unfold SiteArrays.oldLeg
    refine sum_eq_zero fun p hp => ?_
    have pbound := mem_range.1 hp
    by_cases z : X n p = 0
    · rw [z, zero_mul]
    exfalso
    have dp := (D.X_old n p (by omega) z).2
    have p0 := Nat.eq_zero_of_dvd_of_lt dp (by omega : p < d)
    subst p
    exact z (D.toSiteArrays.X_axis n)
  exact ⟨uold _ _, nold _ _, nold _ _⟩

 
/-- The cubic station `(2d,n,n)` is actually fitted precisely in the
double-grid collision; its earlier responses are not presumed to cancel. -/
theorem collision_fitted_station [NeZero d]
    (D : UpperData d n a e N M P X Y F B) (collision : 2 * a + 1 = d) :
    (∑ g ∈ range (d + a + 1 + 1),
      (lift Y n g (2 * d) *
        (X n (n + a + (d + a + 1) - g - n) +
         X n (n + a + (d + a + 1) - g - n)) +
       lift Y n g n *
        (X (2 * d) (n + a + (d + a + 1) - g - 2 * d) +
         X n (n + a + (d + a + 1) - g - n)) +
       lift Y n g n *
        (X (2 * d) (n + a + (d + a + 1) - g - 2 * d) +
         X n (n + a + (d + a + 1) - g - n))))
      + (SiteArrays.oldLeg X Y n a (2 * d) n n +
        SiteArrays.oldLeg X Y n a n n (2 * d) +
        SiteArrays.oldLeg X Y n a n (2 * d) n) = 0 := by
  have := D.M4
  have := D.a_pos
  exact D.toSiteArrays.sites (by omega) (by omega) (by omega) (by omega)

 
/-- One grade's contribution at the fitted doubled-grid station. -/
def collisionTerm (n a d g : ℕ) (X Y : ℕ → ℕ → K) : K :=
  lift Y n g (2 * d) *
      (X n (n + a + (d + a + 1) - g - n) +
       X n (n + a + (d + a + 1) - g - n)) +
    lift Y n g n *
      (X (2 * d) (n + a + (d + a + 1) - g - 2 * d) +
       X n (n + a + (d + a + 1) - g - n)) +
    lift Y n g n *
      (X (2 * d) (n + a + (d + a + 1) - g - 2 * d) +
       X n (n + a + (d + a + 1) - g - n))

/-- The fitted doubled-grid identity reduces exactly to the leading,
grade-`d`, and current responses. -/
theorem collision_three_terms [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (collision : 2 * a + 1 = d) :
    collisionTerm n a d 0 X Y + collisionTerm n a d d X Y +
      collisionTerm n a d (d + a + 1) X Y = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  let s := d + a + 1
  let t := fun g => collisionTerm n a d g X Y
  have eq : ∑ g ∈ range (s + 1), t g = 0 := by
    have st := collision_fitted_station D collision
    have old := collision_old_legs D
    rw [old.1, old.2.1, old.2.2, add_zero, add_zero, add_zero] at st
    exact st
  have split : (∑ g ∈ range (s + 1), t g) = t 0 + t d + t s := by
    calc
      _ = ∑ g ∈ range (s + 1),
          ((if g = 0 then t 0 else 0) + (if g = d then t d else 0) +
           (if g = s then t s else 0)) := by
        apply sum_congr rfl
        intro g hg
        have gs : g ≤ s := by simpa using mem_range.1 hg
        by_cases z : g = 0
        · subst g
          simp [show 0 ≠ d by omega, show 0 ≠ s by dsimp [s]; omega]
        by_cases gd : g = d
        · subst g
          simp [show d ≠ 0 by omega, show d ≠ s by dsimp [s]; omega]
        by_cases last : g = s
        · subst g
          simp [show s ≠ 0 by dsimp [s]; omega, show s ≠ d by dsimp [s]; omega]
        have h := collision_predecessor_lifts D post norm (g := g)
          (by omega) (by omega) gd
        simp [t, collisionTerm, h.1, h.2, z, gd, last]
      _ = t 0 + t d + t s := by
        simp [sum_add_distrib, show d < s + 1 by dsimp [s]; omega]
  rw [split] at eq
  exact eq

 
/-- The grade-one list is genuinely constant at the two fitted grid
stations used in the short-site geometry. -/
theorem collision_grade_one_reads [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B) (ae : a < e) (ed : e < d) :
    X (2 * d) (n + a + 1 - 2 * d) = X n (a + 1) ∧
      X (n - d) (a + d + 1) = X n (a + 1) := by
  have := D.M4
  have first := next_high_one_grid D ae ed (u := 2 * d) (dvd_mul_left d 2)
    (by omega) (by omega)
  have second := next_high_one_grid D ae ed (u := n - d) (Nat.dvd_sub D.d_n dvd_rfl)
    (by omega) (by omega)
  rw [show n + a + 1 - (n - d) = a + d + 1 by omega] at second
  exact ⟨first, second⟩

 
/-- The two exceptional predecessor responses read the current and
grade-`a+1` lists at their fitted grid indices. -/
theorem collision_history_terms [NeZero d]
    (D : UpperData d n a e N M P X Y F B)
    (collision : 2 * a + 1 = d) :
    collisionTerm n a d 0 X Y =
      Y (n - 2 * d) (2 * d) * (X n (2 * d) + X n (2 * d)) ∧
    collisionTerm n a d d X Y =
      Y (n - d) (2 * d) * (X n d + X n d) +
      Y d n * (X (2 * d) (n - d) + X n d) +
      Y d n * (X (2 * d) (n - d) + X n d) := by
  have := D.a_pos
  have := D.M4
  have u0 : lift Y n 0 (2 * d) = Y (n - 2 * d) (2 * d) := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (0 : ℕ) - (2 * d : ℕ)).toNat = n - 2 * d by omega]
  have n0 : lift Y n 0 n = 0 := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (0 : ℕ) - n).toNat = 0 by omega]
    exact D.below 0 n (by omega)
  have ud : lift Y n d (2 * d) = Y (n - d) (2 * d) := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + d - (2 * d : ℕ)).toNat = n - d by omega]
  have nd : lift Y n d n = Y d n := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + d - n).toNat = d by omega]
  constructor
  · unfold collisionTerm
    rw [u0, n0, zero_mul, add_zero, add_zero,
      show n + a + (d + a + 1) - 0 - n = 2 * d by omega]
  · unfold collisionTerm
    rw [ud, nd, show n + a + (d + a + 1) - d - n = d by omega,
      show n + a + (d + a + 1) - d - 2 * d = n - d by omega]

 
/-- The current response at the doubled station is exactly the short
entry times the two leading samples. -/
theorem collision_current_term [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ae : a < e) (ed : e < d) :
    collisionTerm n a d (d + a + 1) X Y =
      Y (n + a + 1 - d) (2 * d) * (F a + F a) := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have un : lift Y n (d + a + 1) n = 0 := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (d + a + 1 : ℕ) - n).toNat = d + a + 1 by omega]
    exact post _ _ (by omega) (by omega)
  have uu : lift Y n (d + a + 1) (2 * d) =
      Y (n + a + 1 - d) (2 * d) := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (d + a + 1 : ℕ) - (2 * d : ℕ)).toNat =
        n + a + 1 - d by omega]
  have value : X n a = F a := by
    have h := D.values a D.a_pos (by omega)
    rwa [show n + a - a = n by omega] at h
  unfold collisionTerm
  rw [un, zero_mul, add_zero, add_zero, uu,
    show n + a + (d + a + 1) - (d + a + 1) - n = a by omega, value]

/-- At the collision the exact outstanding grid-history identity is the
cancellation of the grade-zero and grade-`d` station responses. -/
theorem collision_short_of_history [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (ae : a < e) (ed : e < d) (collision : 2 * a + 1 = d)
    (nonzero : F 0 ≠ 0)
    (history : collisionTerm n a d 0 X Y + collisionTerm n a d d X Y = 0) :
    Y (2 * d) (n + a + 1 - d) = 0 ∧
      Y (n + a + 1 - d) (2 * d) = 0 := by
  have eq := collision_three_terms D post norm collision
  rw [history, zero_add, collision_current_term D post ae ed] at eq
  have odd := D.cycle.odd 0
  rw [sub_zero] at odd
  have fa : F (a : ZMod d) ≠ 0 := by rw [odd]; exact neg_ne_zero.2 nonzero
  have two : (2 : K) ≠ 0 := NeZero.ne _
  have multiplier : F (a : ZMod d) + F a ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero two fa
  have out := (mul_eq_zero.1 eq).resolve_right multiplier
  exact ⟨by rw [D.Y_skew, out, neg_zero], out⟩

 
/-- A cycle-level obstruction to manufacturing a fitted mover in the
double-grid collision. This is not an array or existence witness. -/
theorem collision_profile_no_mover :
    ∃ F : ZMod 5 → ℚ, F 0 ≠ 0 ∧ F (-1) = 0 ∧
      OddCycle F 2 ∧ ¬ ShortMover 5 2 F := by
  let F : ZMod 5 → ℚ := fun z => if z = 0 then 1 else if z = 2 then -1 else 0
  refine ⟨F, by decide, by decide, ⟨?_, ?_⟩, ?_⟩
  · intro z
    fin_cases z <;> decide
  · intro c h
    fin_cases c
    all_goals first | rfl | (exfalso; exact (show F (0 + _) ≠ F 0 by decide) (h 0))
  · rintro ⟨j, j0, fit, ja, jp, move⟩
    have bound : j ≤ 3 := by omega
    interval_cases j <;> first | exact ja (by decide) | exact move (by decide)
 
end SkewExistenceAyb.FirstGrid
