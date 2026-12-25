/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClockMeas.CycleJoin
import SkewExistenceAyb.ClockMeas.SafeTables
import SkewExistenceAyb.ClockMeas.SignedTables

/-!
# Nonzero instances of the table hypotheses

Two tables each carried by one grade, one supported on the even positions and the other equal to
`(-1)^w`, satisfy the skew reflections and the cyclic identity of `eq:polarized`.  They give
instances of `signed_constant` and of `safeEq_of_tables` with nonzero data.  They are formal
tables, not the tables of a pair of words.
-/

namespace SkewExistenceAyb.ClockMeas

open Finset

/-- A table carried by the single grade `g`. -/
private def single (g : ℕ) (F : ℤ → ℚ) (u i : ℤ) : ℚ := if u = g then F i else 0

/-- `(-1)^w`. -/
private def par (w : ℤ) : ℚ := if w % 2 = 0 then 1 else -1

private theorem pairSum_single (gU gV : ℕ) (F G : ℤ → ℚ) (lam i j : ℤ) :
    pairSum (single gU F) (single gV G) 0 0 lam i j
      = if lam = (gU + gV : ℕ) then F i * G j else 0 := by
  unfold pairSum single
  rw [sum_eq_single (gU : ℤ)]
  · rw [ite_eq_left rfl]
    by_cases h : lam = (gU + gV : ℕ)
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega), mul_zero]
  · intro u _ ne
    rw [ite_eq_right ne, zero_mul]
  · intro m
    rw [mem_Icc] at m
    by_cases h : lam - (gU : ℤ) = gV
    · omega
    · rw [ite_eq_right h, mul_zero]

private theorem parity (F : ℤ → ℚ) (odd : ∀ w, w % 2 = 1 → F w = 0) {i j l : ℤ}
    (s : (i + j + l) % 2 = 1) :
    F i * (par j + par l) + F j * (par l + par i) + F l * (par i + par j) = 0 := by
  have v : ∀ w : ℤ, (w % 2 = 0 ∧ par w = 1) ∨ (w % 2 = 1 ∧ par w = -1 ∧ F w = 0) := by
    intro w
    rcases Int.emod_two_eq_zero_or_one w with h | h
    · exact Or.inl ⟨h, ite_eq_left h⟩
    · exact Or.inr ⟨h, ite_eq_right (by omega), odd w h⟩
  rcases v i with ⟨a, pi⟩ | ⟨a, pi, zi⟩ <;> rcases v j with ⟨b, pj⟩ | ⟨b, pj, zj⟩ <;>
    rcases v l with ⟨c, pl⟩ | ⟨c, pl, zl⟩ <;> first
    | omega
    | (simp [*]; try ring)

/-- The two single-grade tables form a chronological pair when the total is odd. -/
private theorem pair_single {M₀ N gU gV : ℕ} (le : M₀ ≤ N) (F : ℤ → ℚ)
    (odd : ∀ w, w % 2 = 1 → F w = 0) (tot : ((M₀ : ℤ) - (gU + gV : ℕ)) % 2 = 1)
    (rF : ∀ w, F w = -F (M₀ - gU - w)) (rP : ∀ w, par w = -par (M₀ - gV - w)) :
    ChronPair (single gU F) (single gV par) M₀ N 0 0 := by
  refine ⟨le, fun u i => ?_, fun v i => ?_, fun lam i j l _ _ _ _ _ _ sum => ?_⟩
  · unfold single
    split_ifs with h
    · rw [h]; exact rF i
    · rw [neg_zero]
  · unfold single
    split_ifs with h
    · rw [h]; exact rP i
    · rw [neg_zero]
  · simp only [pairSum_single]
    split_ifs with h
    · have := parity F odd (i := i) (j := j) (l := l) (by rw [sum, h]; exact tot)
      linear_combination this
    · ring

/-- `1, 0, -1, 0` on the classes mod `4`. -/
private def alt (w : ℤ) : ℚ := if w % 4 = 0 then 1 else if w % 4 = 2 then -1 else 0

/-- `0, 0, 1, 0, 0, 0, -1, 0` on the classes mod `8`. -/
private def wave (w : ℤ) : ℚ := if w % 8 = 2 then 1 else if w % 8 = 6 then -1 else 0

private theorem signed_pair :
    ChronPair (single 2 alt) (single 1 par) 16 40 0 0 := by
  refine pair_single (by omega) alt (fun w h => ?_) (by decide) (fun w => ?_) (fun w => ?_)
  · unfold alt
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · unfold alt
    rw [show ((16 : ℕ) : ℤ) - (2 : ℕ) - w = 14 - w by push_cast; ring]
    have a : (14 - w) % 4 = 0 ↔ w % 4 = 2 := by omega
    have b : (14 - w) % 4 = 2 ↔ w % 4 = 0 := by omega
    simp only [a, b]
    split_ifs <;> first | omega | norm_num
  · unfold par
    rw [show ((16 : ℕ) : ℤ) - (1 : ℕ) - w = 15 - w by push_cast; ring]
    have a : (15 - w) % 2 = 0 ↔ ¬w % 2 = 0 := by omega
    simp only [a]
    split_ifs <;> norm_num

/-- **A nonzero instance of `signed_constant`**: `p = 4`, the tested class `{0, 2}`, all of it
safe.  Every hypothesis of `signed_constant` holds for those tables, the leading list is nonzero
on the class and the measured list is `1` there. -/
theorem signed_constant_witness :
    ∃ (U V : ℤ → ℤ → ℚ), ChronPair U V 16 40 0 0 ∧
      (∀ q : AddSubgroup.zmultiples (2 : ZMod 4),
        signedX U 2 0 (signedRep 2 (q : ZMod 4)) ≠ 0 ∧
          signedY V 2 1 0 (signedRep 2 (q : ZMod 4)) = 1) ∧
      ∀ q : AddSubgroup.zmultiples (2 : ZMod 4),
        signedY V 2 1 0 (signedRep 2 (q : ZMod 4))
          = signedY V 2 1 0
              (signedRep 2 ((0 : AddSubgroup.zmultiples (2 : ZMod 4)) : ZMod 4)) := by
  have even : ∀ q : AddSubgroup.zmultiples (2 : ZMod 4),
      (q : ZMod 4) = 0 ∨ (q : ZMod 4) = 2 := by
    intro q
    have all : ∀ n : Fin 4, (n.val : ZMod 4) * 2 = 0 ∨ (n.val : ZMod 4) * 2 = 2 := by decide
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 q.2
    have e : (((n % 4).toNat : ℕ) : ZMod 4) = (n : ZMod 4) := by
      have c : (((n % 4).toNat : ℕ) : ℤ) = n % 4 := Int.toNat_of_nonneg (by omega)
      have := congrArg (Int.cast : ℤ → ZMod 4) c
      rw [Int.cast_natCast] at this
      rw [this]
      exact ZMod.intCast_mod n 4
    have := all ⟨(n % 4).toNat, by omega⟩
    simp only [e] at this
    rwa [← zsmul_eq_mul, hn] at this
  have r0 : signedRep 2 (0 : ZMod 4) = 4 := by decide
  have r2 : signedRep 2 (2 : ZMod 4) = 2 := by decide
  have rep : ∀ q : AddSubgroup.zmultiples (2 : ZMod 4),
      signedRep 2 (q : ZMod 4) = 4 ∨ signedRep 2 (q : ZMod 4) = 2 := fun q => by
    rcases even q with h | h <;> rw [h]
    · exact Or.inl r0
    · exact Or.inr r2
  have Y : ∀ i : ℤ, i % 2 = 0 → signedY (single 1 par) 2 1 0 i = 1 := fun i hi => by
    unfold signedY single par
    rw [ite_eq_left (by norm_num), ite_eq_left (by omega)]
  have E1 : ∀ q : AddSubgroup.zmultiples (2 : ZMod 4),
      signedY (single 1 par) 2 1 0 (signedRep 2 (q : ZMod 4)) = 1 := fun q =>
    Y _ (by rcases rep q with h | h <;> omega)
  have act : ∀ q : AddSubgroup.zmultiples (2 : ZMod 4),
      signedX (single 2 alt) 2 0 (signedRep 2 (q : ZMod 4)) ≠ 0 := fun q => by
    unfold signedX single
    rw [ite_eq_left (by norm_num)]
    rcases rep q with h | h <;> rw [h] <;> decide
  refine ⟨single 2 alt, single 1 par, signed_pair, fun q => ⟨act q, E1 q⟩, fun q => ?_⟩
  refine signed_constant (S := Set.univ) signed_pair (α := 2) (β := 1) (c := 0) (p := 4)
    (f := fun q => signedX (single 2 alt) 2 0 (signedRep 2 (q : ZMod 4)))
    (E := fun q => signedY (single 1 par) 2 1 0 (signedRep 2 (q : ZMod 4)))
    (by omega) (by omega) (by omega) (by omega) (fun _ => rfl) (fun _ => rfl) (Set.mem_univ _)
    (fun a b => ?_) (fun a b u hu => ?_) (fun _ _ u u0 uc => by omega) (fun a _ b _ => ?_)
    (fun _ _ _ _ h => absurd (Set.mem_univ _) h) (fun _ _ h => absurd (Set.mem_univ _) h)
    (AddSubgroup.subset_closure ⟨Set.mem_univ _, act q⟩)
  · rw [E1, Y _ (by rcases rep a with h | h <;> rcases rep b with h' | h' <;> omega)]
  · obtain rfl : u = 0 := by omega
    unfold signedX signedThird single alt
    rw [ite_eq_left (by norm_num)]
    rcases rep a with h | h <;> rcases rep b with h' | h' <;> rw [h, h'] <;> decide
  · have z : ∀ lam i j : ℤ,
        firstOld (single 2 alt) (single 1 par) 0 0 lam (2 : ℕ) i j = 0 := by
      intro lam i j
      refine sum_eq_zero fun u hu => ?_
      rw [mem_filter] at hu
      rw [show single 2 alt u i = 0 from ite_eq_right (by omega), zero_mul]
    have z' : ∀ lam i j : ℤ,
        secondOld (single 2 alt) (single 1 par) 0 0 lam (2 : ℕ) (1 : ℕ) i j = 0 := by
      intro lam i j
      refine sum_eq_zero fun v hv => ?_
      rw [mem_filter] at hv
      rw [show single 1 par v i = 0 from ite_eq_right (by omega), zero_mul]
    unfold signedOld olderSum
    simp only [z, z', add_zero]

/-- **A nonzero instance of `constant_cycle`**: the same tables as in `signed_constant_witness`,
on the cycle `ZMod 2` of the sites of step `2`.  The leading list is `±1` and the measured list
is `1`. -/
theorem constant_cycle_witness :
    ∃ (U V : ℤ → ℤ → ℚ), ChronPair U V 16 40 0 0 ∧
      (∀ x : ZMod 2, cycleF U 2 2 1 x ≠ 0 ∧ cycleE V 1 0 2 1 0 x = 1) ∧
      ∀ x : ZMod 2, cycleE V 1 0 2 1 0 x = cycleE V 1 0 2 1 0 (0 : ZMod 2) := by
  have site : ∀ x : ZMod 2, siteRep 2 (x - ((1 : ℕ) : ZMod 2)) = 4 ∨
      siteRep 2 (x - ((1 : ℕ) : ZMod 2)) = 2 := by
    intro x
    have all : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases all x with rfl | rfl
    · right; decide
    · left; decide
  have E1 : ∀ x : ZMod 2, cycleE (single 1 par) 1 0 2 1 0 x = 1 := fun x => by
    unfold cycleE single par
    rw [ite_eq_left (by norm_num)]
    rcases site x with h | h <;> rw [h] <;> decide
  have F1 : ∀ x : ZMod 2, cycleF (single 2 alt) 2 2 1 x ≠ 0 := fun x => by
    unfold cycleF single
    rw [ite_eq_left rfl]
    rcases site x with h | h <;> rw [h] <;> decide
  refine ⟨single 2 alt, single 1 par, signed_pair, fun x => ⟨F1 x, E1 x⟩, fun x => ?_⟩
  refine constant_cycle (S := Set.univ) (α := 2) (β := 1) (r := 0) (b := 2) (q := 2) (g := 1)
    (T := 0) (R := 20) (n := 0) signed_pair (by omega) (by omega) (by omega) (by omega) rfl
    (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ le_rfl rfl rfl
    (Set.mem_univ _) ?_ (fun _ _ _ _ h => absurd (Set.mem_univ _) h)
    (fun _ _ h => absurd (Set.mem_univ _) h) (AddSubgroup.subset_closure ⟨Set.mem_univ _, F1 x⟩)
  · intro v hv w _ _ ne
    obtain rfl : v = 0 := by omega
    refine ⟨?_, dvd_zero _⟩
    unfold single alt at ne
    split_ifs at ne <;> first | omega | exact absurd rfl ne
  · intro s hs w w' _ _ _ _ _ d
    obtain rfl : s = 0 := by omega
    unfold single par
    have : w % 2 = w' % 2 := by omega
    rw [this]
  · intro v w vw y _ z
    obtain rfl : w = 0 := by omega
    rw [E1, E1]
  · intro a _ c _
    have z : ∀ lam i j : ℤ,
        firstOld (single 2 alt) (single 1 par) 0 0 lam (2 : ℕ) i j = 0 := by
      intro lam i j
      refine sum_eq_zero fun u hu => ?_
      rw [mem_filter] at hu
      rw [show single 2 alt u i = 0 from ite_eq_right (by omega), zero_mul]
    have z' : ∀ lam i j : ℤ,
        secondOld (single 2 alt) (single 1 par) 0 0 lam (2 : ℕ) (1 : ℕ) i j = 0 := by
      intro lam i j
      refine sum_eq_zero fun v hv => ?_
      rw [mem_filter] at hv
      rw [show single 1 par v i = 0 from ite_eq_right (by omega), zero_mul]
    unfold cycleOld olderSum
    simp only [z, z', add_zero]

/-- **A nonzero instance of `safeEq_of_tables`**: `M₀ = 32`, `N = 36`, the grade `l = 5` against
the grade zero, on the even positions.  The leading list has least period `4`. -/
theorem safeEq_of_tables_witness :
    ∃ (U V : ℤ → ℤ → ℚ) (v : ℤ → ℚ), ChronPair U V 32 36 0 0 ∧ v 1 ≠ 0 ∧ U 5 0 ≠ 0 ∧
      (∀ x, v (x + 4) = v x) ∧ (∀ x, v (0 - x) = -v x) ∧
      SafeEq v (fun i => U 5 (2 * i)) 4 0 2 15 := by
  have P : ChronPair (single 5 par) (single 0 wave) 32 36 0 0 := by
    refine (pair_single (gU := 0) (gV := 5) (by omega) wave (fun w h => ?_) (by decide)
      (fun w => ?_) (fun w => ?_)).swap
    · unfold wave
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · unfold wave
      rw [show ((32 : ℕ) : ℤ) - (0 : ℕ) - w = 32 - w by push_cast; ring]
      have a : (32 - w) % 8 = 2 ↔ w % 8 = 6 := by omega
      have b : (32 - w) % 8 = 6 ↔ w % 8 = 2 := by omega
      simp only [a, b]
      split_ifs <;> first | omega | norm_num
    · unfold par
      rw [show ((32 : ℕ) : ℤ) - (5 : ℕ) - w = 27 - w by push_cast; ring]
      have a : (27 - w) % 2 = 0 ↔ ¬w % 2 = 0 := by omega
      simp only [a]
      split_ifs <;> norm_num
  set v : ℤ → ℚ := fun i => wave (2 * i) with hv
  have v0 : v 0 = 0 := by simp [v, wave]
  refine ⟨single 5 par, single 0 wave, v, P, ?_, ?_, fun x => ?_, fun x => ?_, ?_⟩
  · simp [v, wave]
  · simp [single, par]
  · simp only [v, wave]
    rw [show 2 * (x + 4) = 2 * x + 8 by ring, Int.add_emod_right]
  · simp only [v, wave]
    have a : (2 * (0 - x)) % 8 = 2 ↔ (2 * x) % 8 = 6 := by omega
    have b : (2 * (0 - x)) % 8 = 6 ↔ (2 * x) % 8 = 2 := by omega
    simp only [a, b]
    split_ifs <;> first | omega | norm_num
  · have old : ∀ x : ℤ, ∀ u : ℤ, u ≠ (5 : ℕ) → ∀ y : ℤ,
        single 5 par u x * single 0 wave ((5 : ℕ) - u) y = 0 := fun x u ne y => by
      rw [show single 5 par u x = 0 from ite_eq_right ne, zero_mul]
    refine safeEq_of_tables (l := 5) P (by omega) le_rfl (by omega) (b := 2) (by omega)
      (by omega) (by omega) (fun i _ _ => ?_) (fun i _ u _ ne y => old _ u ne y)
      (fun i j _ _ u _ ne y => old _ u ne y) (fun i j _ _ => ?_)
    · change wave (2 * i) = literal v i
      unfold literal
      split_ifs with h
      · rw [h]; exact v0
      · rfl
    · change wave _ = 0
      unfold wave
      push_cast
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]

end SkewExistenceAyb.ClockMeas
