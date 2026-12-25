/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.Growth

/-!
# Placements with a positive profile

An instance of `Placed` for `eq:shifted-upper` with a nonzero profile of positive grade and a
nonzero difference: `d = 4`, `b = 8`, `M = 16`, `c = 3`, `h = 1`, domains of span `59` over `ℚ`.
The domains are abstract `Board`s, not the domains of two diagrams: the instance shows that the
hypotheses placed on the two placements are consistent.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Columns

/-- The profiles: the leading list at grade `0`, a nonzero list at grade `1`. -/
def profile (u : ℕ) (r : ZMod 8) : ℚ :=
  if u = 0 then exampleList (ZMod.castHom (by norm_num : 4 ∣ 8) (ZMod 4) r)
  else if u = 1 then (if r = 0 then 1 else if r = 3 then -1 else 0) else 0

theorem profile_reflect (u : ℕ) (i : ZMod 8) : profile u (2 + u - i) = -profile u i := by
  unfold profile
  by_cases h0 : u = 0
  · subst h0
    rw [ite_eq_left rfl, ite_eq_left rfl, Nat.cast_zero, add_zero, map_sub, map_ofNat]
    have refl : ∀ i : ZMod 4, exampleList (2 - i) = -exampleList i := by
      unfold exampleList; decide
    exact refl _
  by_cases h1 : u = 1
  · subst h1
    revert i
    decide +kernel
  · simp only [ite_eq_right h0, ite_eq_right h1, neg_zero]

theorem profile_high {u : ℕ} (hu : 2 ≤ u) (r : ZMod 8) : profile u r = 0 := by
  unfold profile
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The difference of the slab domain. -/
def witnessX (i j : ℕ) : ℚ :=
  if i ≤ 59 ∧ j ≤ 59 ∧ 59 ≤ i + j + 1 then profile (i + j + 1 - 59) i else 0

theorem witnessX_skew (i j : ℕ) : witnessX i j = -witnessX j i := by
  unfold witnessX
  by_cases H : i ≤ 59 ∧ j ≤ 59 ∧ 59 ≤ i + j + 1
  swap
  · rw [ite_eq_right H, ite_eq_right (by omega), neg_zero]
  rw [ite_eq_left H, ite_eq_left (show j ≤ 59 ∧ i ≤ 59 ∧ 59 ≤ j + i + 1 by omega),
    show j + i + 1 - 59 = i + j + 1 - 59 by omega]
  have e : (j : ZMod 8) = 2 + ((i + j + 1 - 59 : ℕ) : ZMod 8) - i := by
    have h64 : ((64 : ℕ) : ZMod 8) = 0 := by decide
    have : i + j + 1 + 5 = (i + j + 1 - 59) + 64 := by omega
    have := congrArg (fun n : ℕ => (n : ZMod 8)) this
    simp only [Nat.cast_add, h64, add_zero, Nat.cast_one, Nat.cast_ofNat] at this
    have h8 : (8 : ZMod 8) = 0 := by decide
    linear_combination this - h8
  rw [e, profile_reflect, neg_neg]

/-- The individual kernel of the domain: the intervals of length `3` starting on `16ℤ`. -/
def witnessC (i j : ℕ) : ℚ := if i + j + 3 = 59 ∧ i % 16 = 0 then 1 else 0

/-- The domain. -/
def witnessBoard : Board ℚ where
  l := 59
  e := 1
  C := witnessC
  X := witnessX
  deriv a b k := linearPart witnessC witnessX a b k + quadPart witnessX a b k
  skew := witnessX_skew
  reach i j h := by
    unfold witnessX
    rw [ite_eq_right (by omega)]
  X_supp i j h := by
    unfold witnessX
    rw [ite_eq_right (by omega)]
  ordered _ _ _ _ _ _ := rfl

theorem witness_arm (u : ℕ) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ 58) :
    witnessBoard.arm u i = profile u i := by
  change armF witnessX 59 1 u i = _
  unfold armF witnessX
  split_ifs with h h'
  · rw [show i + (59 + u - 1 - i) + 1 - 59 = u by omega]
  · exact (profile_high (by omega) _).symm
  · exact (profile_high (by omega) _).symm

theorem witness_ent (s j : ℕ) (hj : j ≤ 59) :
    witnessBoard.ent s j = if j = s + 3 ∧ (s : ZMod 16) = 0 then 1 else 0 := by
  change cint witnessC (s : ℤ) ((59 : ℕ) - (j : ℤ)) = _
  unfold cint witnessC
  rw [ite_eq_left (by omega), Int.toNat_natCast, show (((59 : ℕ) : ℤ) - j).toNat = 59 - j by omega]
  refine if_congr (and_congr (by omega) ?_) rfl rfl
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

/-- The individual difference of the two placements is `exampleReach`. -/
theorem witness_diff (s T : ℕ) (hs : s + T + 8 ≤ 59) :
    witnessBoard.ent s ((s + T : ℕ)) - witnessBoard.ent ((s + 8 : ℕ)) ((s + T + 8 : ℕ))
      = exampleReach T s := by
  rw [witness_ent _ _ (by omega), witness_ent _ _ (by omega)]
  unfold exampleReach
  have e : ((s + 8 : ℕ) : ZMod 16) = 0 ↔ (s : ZMod 16) = 8 := by
    push_cast
    generalize (s : ZMod 16) = z
    revert z
    decide
  by_cases hT : T = 3
  swap
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hT, sub_zero]
  simp only [e, hT, ite_true]
  simp only [true_and]
  generalize (s : ZMod 16) = z
  revert z
  decide +kernel

private theorem hdb48 : 4 ∣ 8 := by norm_num
private theorem hbM816 : 8 ∣ 16 := by norm_num

theorem exampleReach_supp {n : ℕ} {y : ZMod 16} (h : exampleReach n y ≠ 0) :
    n = 3 ∧ ZMod.castHom hbM816 (ZMod 8) y = 0 := by
  unfold exampleReach at h
  split_ifs at h with h1 h2 h3
  · exact ⟨h1, by rw [h2, map_zero]⟩
  · refine ⟨h1, ?_⟩
    rw [h3, map_ofNat]
    decide
  all_goals exact absurd rfl h

/-- The families of `exampleReach` vanish term by term. -/
theorem example_terms (T u s : ℕ) (x : ZMod 16) (r : ZMod 8) (hs : (s : ZMod 8) = r) :
    (profile u (ZMod.castHom hbM816 (ZMod 8) x + r) - profile u (r + u))
        * exampleReach (T + u) (x - u) = 0 ∧
      (profile u (ZMod.castHom hbM816 (ZMod 8) x + T - (1 : ℕ) + u) + profile u (r + u))
        * exampleReach (T + u) (x + (s : ZMod 16)) = 0 := by
  constructor
  · by_cases h : exampleReach (T + u) (x - u) = 0
    · rw [h, mul_zero]
    have h2 := (exampleReach_supp h).2
    rw [map_sub, map_natCast, sub_eq_zero] at h2
    rw [h2, add_comm (u : ZMod 8), sub_self, zero_mul]
  · by_cases h : exampleReach (T + u) (x + (s : ZMod 16)) = 0
    · rw [h, mul_zero]
    obtain ⟨h1, h2⟩ := exampleReach_supp h
    rw [map_add, map_natCast, hs] at h2
    have hT : (T : ZMod 8) + u = 3 := by
      rw [← Nat.cast_add, h1, Nat.cast_ofNat]
    have e : ZMod.castHom hbM816 (ZMod 8) x + T - (1 : ℕ) + u = 2 + u - (r + u) := by
      push_cast at hT ⊢
      linear_combination h2 + hT
    rw [e, profile_reflect, neg_add_cancel, zero_mul]

/-- Every admissible test is placed. -/
theorem witness_placed : Placed hdb48 hbM816 profile 1 61 exampleReach := by
  intro T x r _ _ _
  by_cases hT : T = 2 ∨ T = 3
  swap
  · left
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : u < 2
    · have z : ∀ y, exampleReach (T + u) y = 0 := fun y => by
        unfold exampleReach
        rw [ite_eq_right (by omega)]
      rw [z, z, mul_zero, mul_zero, add_zero]
    · simp only [profile_high (not_lt.1 hu), sub_self, add_zero, zero_mul]
  right
  have hsh : shift 1 r = (r.val : ℤ) := by
    simp [shift]
  have hr : r.val < 8 := ZMod.val_lt r
  have hx : x.val < 16 := ZMod.val_lt x
  set n := x.val with hn
  set s := r.val with hs
  set χ : ZMod 8 := ZMod.castHom hbM816 (ZMod 8) x with hχ
  have cx : (n : ZMod 8) = χ := by
    rw [hχ, hn, ZMod.castHom_apply, ← ZMod.natCast_val]
  have cr : (s : ZMod 8) = r := ZMod.natCast_zmod_val r
  have cx16 : (n : ZMod 16) = x := ZMod.natCast_zmod_val x
  have h64 : (64 : ZMod 8) = 0 := by decide
  have h16 : (16 : ZMod 8) = 0 := by decide
  have h8 : (8 : ZMod 8) = 0 := by decide
  have start : ∀ (u i : ℕ), 1 ≤ i → i ≤ 58 → (i : ZMod 8) = χ + r →
      witnessBoard.arm u i = profile u (χ + r) := fun u i h1 h2 e => by
    rw [witness_arm u h1 h2, e]
  have col : ∀ (u i : ℕ), 1 ≤ i → i ≤ 58 → (i : ZMod 8) = 2 - r →
      witnessBoard.arm u i = -profile u (r + u) := fun u i h1 h2 e => by
    rw [witness_arm u h1 h2, e, ← profile_reflect]
    congr 1
    ring
  have fin : ∀ (u i : ℕ), 1 ≤ i → i ≤ 58 → (i : ZMod 8) = 3 - χ - T →
      witnessBoard.arm u i = -profile u (χ + T - (1 : ℕ) + u) := fun u i h1 h2 e => by
    rw [witness_arm u h1 h2, e, ← profile_reflect]
    congr 1
    push_cast
    ring
  have ecol : ((59 - (1 + s) : ℕ) : ZMod 8) = 2 - r := by
    have : (59 - (1 + s)) + s + 6 = 64 := by omega
    have := congrArg (fun m : ℕ => (m : ZMod 8)) this
    simp only [Nat.cast_add, Nat.cast_ofNat, cr, h64] at this
    linear_combination this - h8
  have eend : ∀ k : ℕ, k = 0 ∨ k = 8 → ((59 - (n + 16 + k + T) : ℕ) : ZMod 8) = 3 - χ - T := by
    intro k hk
    have : (59 - (n + 16 + k + T)) + n + T + k + 16 = 59 := by omega
    have := congrArg (fun m : ℕ => (m : ZMod 8)) this
    have h59 : (59 : ZMod 8) = 3 := by decide
    have hk' : (k : ZMod 8) = 0 := by
      rcases hk with rfl | rfl
      · simp
      · exact h8
    simp only [Nat.cast_add, Nat.cast_ofNat, cx, h16, hk', h59, add_zero] at this
    linear_combination this
  have estart : ∀ k : ℕ, k = 0 ∨ k = 8 → ((n + 16 + k + s : ℕ) : ZMod 8) = χ + r := by
    intro k hk
    have hk' : (k : ZMod 8) = 0 := by
      rcases hk with rfl | rfl
      · simp
      · exact h8
    simp only [Nat.cast_add, Nat.cast_ofNat, cx, cr, h16, hk', add_zero]
  -- the two moving families
  have first : ∀ u < 61, (profile u (χ + r) - profile u (r + u))
      * (witnessBoard.ent (((n + 16 : ℕ) : ℤ) - u) (n + 16 + T : ℕ)
        - witnessBoard.ent (((n + 24 : ℕ) : ℤ) - u) (n + 24 + T : ℕ)
        - exampleReach (T + u) (x - u)) = 0 := by
    intro u _
    by_cases hu : u < 2
    swap
    · rw [profile_high (not_lt.1 hu), profile_high (not_lt.1 hu), sub_self, zero_mul]
    have e1 : ((n + 16 : ℕ) : ℤ) - u = ((n + 16 - u : ℕ) : ℤ) := by omega
    have e2 : ((n + 24 : ℕ) : ℤ) - u = ((n + 16 - u + 8 : ℕ) : ℤ) := by omega
    have e3 : n + 16 + T = n + 16 - u + (T + u) := by omega
    have e4 : n + 24 + T = n + 16 - u + (T + u) + 8 := by omega
    have e5 : ((n + 16 - u : ℕ) : ZMod 16) = x - u := by
      have h0 : (16 : ZMod 16) = 0 := by decide
      rw [Nat.cast_sub (by omega), Nat.cast_add, cx16, Nat.cast_ofNat, h0, add_zero]
    rw [e1, e2, e3, e4, witness_diff _ _ (by omega), e5, sub_self, mul_zero]
  have second : ∀ u < 61, (profile u (χ + T - (1 : ℕ) + u) + profile u (r + u))
      * (witnessBoard.ent (n + 16 + s : ℕ) (((n + 16 + T : ℕ) : ℤ) + shift 1 r + u)
        - witnessBoard.ent (n + 24 + s : ℕ) (((n + 24 + T : ℕ) : ℤ) + shift 1 r + u)
        - exampleReach (T + u) (x + (shift 1 r : ZMod 16))) = 0 := by
    intro u _
    by_cases hu : u < 2
    swap
    · rw [profile_high (not_lt.1 hu), profile_high (not_lt.1 hu), add_zero, zero_mul]
    have e1 : ((n + 16 + T : ℕ) : ℤ) + shift 1 r + u = ((n + 16 + s + (T + u) : ℕ) : ℤ) := by
      rw [hsh]; push_cast; ring
    have e2 : ((n + 24 + T : ℕ) : ℤ) + shift 1 r + u
        = ((n + 16 + s + (T + u) + 8 : ℕ) : ℤ) := by
      rw [hsh]; push_cast; ring
    have e3 : n + 24 + s = n + 16 + s + 8 := by omega
    have e5 : ((n + 16 + s : ℕ) : ZMod 16) = x + (shift 1 r : ZMod 16) := by
      have h0 : (16 : ZMod 16) = 0 := by decide
      rw [hsh, Nat.cast_add, Nat.cast_add, cx16, Nat.cast_ofNat, h0, add_zero, Int.cast_natCast]
    rw [e1, e2, e3, witness_diff _ _ (by omega), e5, sub_self, mul_zero]
  have quad : ∀ k : ℕ, k = 0 ∨ k = 8 →
      quadPart witnessBoard.X (n + 16 + k + s) (59 - (n + 16 + k + T)) (59 - (1 + s)) = 0 := by
    intro k hk
    refine witnessBoard.quadPart_eq_zero ?_
    change _ + _ + _ + 2 * 1 < 2 * 59
    omega
  have I₁ : ((n + 16 + s : ℕ) : ℤ) = ((n + 16 : ℕ) : ℤ) + shift 1 r := by
    rw [hsh]; push_cast; ring
  have I₂ : ((n + 24 + s : ℕ) : ℤ) = ((n + 24 : ℕ) : ℤ) + shift 1 r := by
    rw [hsh]; push_cast; ring
  -- the derivatives
  have deq : witnessBoard.deriv (n + 16 + s) (59 - (n + 16 + T)) (59 - (1 + s))
      = witnessBoard.deriv (n + 24 + s) (59 - (n + 24 + T)) (59 - (1 + s)) := by
    have H : ∀ (y : ℤ) (I J : ℕ), (I : ℤ) = y + (1 + s : ℕ) - (1 : ℕ) → (J : ℤ) = y + T →
        I ≤ 59 → J ≤ 59 → witnessBoard.deriv I (59 - J) (59 - (1 + s))
          = ∑ u ∈ Finset.range 61, witnessBoard.arms y T (1 + s) I J u
            + quadPart witnessBoard.X I (59 - J) (59 - (1 + s)) := fun y I J hI hJ h1 h2 =>
      witnessBoard.ordered_arms hI hJ h1 h2 (by omega) (show 1 + s ≤ 59 by omega)
        (show 1 + 59 < 61 by omega)
    rw [H (n + 16 : ℕ) _ (n + 16 + T) (by push_cast; ring) (by push_cast; ring) (by omega)
        (by omega),
      H (n + 24 : ℕ) _ (n + 24 + T) (by push_cast; ring) (by push_cast; ring) (by omega)
        (by omega)]
    have q1 := quad 0 (Or.inl rfl)
    have q2 := quad 8 (Or.inr rfl)
    rw [show n + 16 + 0 + s = n + 16 + s by omega, show n + 16 + 0 + T = n + 16 + T by omega] at q1
    rw [show n + 16 + 8 + s = n + 24 + s by omega, show n + 16 + 8 + T = n + 24 + T by omega] at q2
    rw [q1, q2]
    congr 1
    refine sub_eq_zero.1 ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun u hu => ?_
    have hu' := Finset.mem_range.1 hu
    have sh : ∀ J : ℕ, (J : ℤ) + (1 + s : ℕ) - (witnessBoard.e : ℕ) + u
        = J + shift 1 r + u := fun J => by
      rw [show witnessBoard.e = 1 from rfl, hsh]; push_cast; ring
    have a1 := start u (n + 16 + s) (by omega) (by omega) (estart 0 (Or.inl rfl))
    have a2 := start u (n + 24 + s) (by omega) (by omega) (by
      rw [show n + 24 + s = n + 16 + 8 + s by omega]; exact estart 8 (Or.inr rfl))
    have b1 := col u (59 - (1 + s)) (by omega) (by omega) ecol
    have c1 := fin u (59 - (n + 16 + T)) (by omega) (by omega) (eend 0 (Or.inl rfl))
    have c2 := fin u (59 - (n + 24 + T)) (by omega) (by omega) (by
      rw [show n + 24 + T = n + 16 + 8 + T by omega]; exact eend 8 (Or.inr rfl))
    simp only [Board.arms, show witnessBoard.l = 59 from rfl, sh, a1, a2, b1, c1, c2]
    obtain ⟨z1, z2⟩ := example_terms T u s x r cr
    rw [show (s : ZMod 16) = (shift 1 r : ZMod 16) by rw [hsh, Int.cast_natCast]] at z2
    linear_combination first u hu' + second u hu' + z1 + z2
  exact ⟨{
    B₁ := witnessBoard
    B₂ := witnessBoard
    x₁ := (n + 16 : ℕ)
    x₂ := (n + 24 : ℕ)
    t := 1 + s
    I₁ := n + 16 + s
    I₂ := n + 24 + s
    J₁ := n + 16 + T
    J₂ := n + 24 + T
    reach₁ := rfl
    reach₂ := rfl
    bound₁ := show 1 + 59 < 61 by omega
    bound₂ := show 1 + 59 < 61 by omega
    t_eq := by rw [hsh]; push_cast; ring
    t_pos := by omega
    t_le₁ := show 1 + s ≤ 59 by omega
    t_le₂ := show 1 + s ≤ 59 by omega
    I_eq₁ := I₁
    I_eq₂ := I₂
    J_eq₁ := by push_cast; ring
    J_eq₂ := by push_cast; ring
    I_le₁ := show n + 16 + s ≤ 59 by omega
    I_le₂ := show n + 24 + s ≤ 59 by omega
    J_le₁ := show n + 16 + T ≤ 59 by omega
    J_le₂ := show n + 24 + T ≤ 59 by omega
    deriv_eq := deq
    quad_eq := by
      have q1 := quad 0 (Or.inl rfl)
      have q2 := quad 8 (Or.inr rfl)
      rw [show n + 16 + 0 + s = n + 16 + s by omega,
        show n + 16 + 0 + T = n + 16 + T by omega] at q1
      rw [show n + 16 + 8 + s = n + 24 + s by omega,
        show n + 16 + 8 + T = n + 24 + T by omega] at q2
      exact q1.trans q2.symm
    arm_start₁ := fun u _ => start u _ (by omega) (by omega) (estart 0 (Or.inl rfl))
    arm_start₂ := fun u _ => start u _ (by omega) (by omega) (by
      rw [show n + 24 + s = n + 16 + 8 + s by omega]; exact estart 8 (Or.inr rfl))
    arm_col₁ := fun u _ => col u _ (show 1 ≤ 59 - (1 + s) by omega)
      (show 59 - (1 + s) ≤ 58 by omega) ecol
    arm_col₂ := fun u _ => col u _ (show 1 ≤ 59 - (1 + s) by omega)
      (show 59 - (1 + s) ≤ 58 by omega) ecol
    arm_end₁ := fun u _ => fin u _ (show 1 ≤ 59 - (n + 16 + T) by omega)
      (show 59 - (n + 16 + T) ≤ 58 by omega) (eend 0 (Or.inl rfl))
    arm_end₂ := fun u _ => fin u _ (show 1 ≤ 59 - (n + 24 + T) by omega)
      (show 59 - (n + 24 + T) ≤ 58 by omega) (by
        rw [show n + 24 + T = n + 16 + 8 + T by omega]; exact eend 8 (Or.inr rfl))
    fixed_open := fun u _ => by rw [sub_self, mul_zero]
    fixed_close := fun u _ => by rw [sub_self, mul_zero]
    first := first
    second := second }⟩

theorem turned_exampleReach : turned (3 : ZMod 16) exampleReach = exampleReach := by
  funext T x
  unfold turned exampleReach
  by_cases hT : T = 3
  swap
  · rw [ite_eq_right hT, ite_eq_right hT]
  subst hT
  simp only [ite_true, Nat.cast_ofNat]
  revert x
  decide +kernel

/-- **Non-vacuity**: every hypothesis of `compared_of_placed` holds with a nonzero profile of grade
`1` and a nonzero difference. -/
theorem witness_compared_hyps :
    ∃ (hdb : 4 ∣ 8) (hbM : 8 ∣ 16), Lists hdb exampleList profile 3 1 ∧
      res hdb hbM (3 : ZMod 16) = (3 : ℕ) ∧
      Placed hdb hbM profile 1 61 exampleReach ∧
      Placed hdb hbM profile 1 61 (turned 3 exampleReach) ∧
      (∃ Tm, ∀ T, Tm < T → ∀ x, exampleReach T x = 0) ∧
      (∃ E : ℕ → ZMod 16 → ℚ, ∀ T x, exampleReach T x = E T (x + (8 : ℕ)) - E T x) ∧
      profile 1 0 ≠ 0 ∧ exampleReach 3 0 ≠ 0 := by
  obtain ⟨hdb, hbM, L, hκ, -, -, hbig, hE, hD⟩ := example_compared_hyps
  refine ⟨hdb, hbM, ⟨L.c_pos, L.c_lt, L.h_pos, L.h_lt, fun r => ?_, L.refl, L.blank, L.least⟩,
    hκ, witness_placed, ?_, hbig, hE, by simp [profile], hD⟩
  · simp [profile]
  · rw [turned_exampleReach]
    exact witness_placed

/-! ## The growth step -/

/-- Differences `1` and `-1` at reach `11`, starts `0` and `8`. -/
def growthReach (T : ℕ) (x : ZMod 16) : ℚ := if T = 11 then exampleReach 3 x else 0

theorem growthReach_supp {T : ℕ} {y : ZMod 16} (h : growthReach T y ≠ 0) :
    T = 11 ∧ ZMod.castHom hbM816 (ZMod 8) y = 0 := by
  unfold growthReach at h
  split_ifs at h with h1
  · exact ⟨h1, (exampleReach_supp h).2⟩
  · exact absurd rfl h

private theorem h48 : 4 ∣ 8 := by norm_num
private theorem h88 : 8 ∣ 8 := dvd_rfl

theorem growth_orderedAt (Δ : ℕ → ZMod 16 → ℚ)
    (supp : ∀ T y, Δ T y ≠ 0 → T = 11 ∧ ZMod.castHom hbM816 (ZMod 8) y = 0) :
    OrderedAt h48 hbM816 profile 1 61 Δ := by
  intro T x r _ _ _
  refine Finset.sum_eq_zero fun u _ => ?_
  have hsh : ((shift 1 r : ℤ) : ZMod 16) = (r.val : ZMod 16) := by
    simp [shift]
  have h1 : (profile u (ZMod.castHom hbM816 (ZMod 8) x + r) - profile u (r + u))
      * Δ (T + u) (x - u) = 0 := by
    by_cases h : Δ (T + u) (x - u) = 0
    · rw [h, mul_zero]
    have h2 := (supp _ _ h).2
    rw [map_sub, map_natCast, sub_eq_zero] at h2
    rw [h2, add_comm (u : ZMod 8), sub_self, zero_mul]
  have h2 : (profile u (ZMod.castHom hbM816 (ZMod 8) x + T - (1 : ℕ) + u) + profile u (r + u))
      * Δ (T + u) (x + (shift 1 r : ZMod 16)) = 0 := by
    by_cases h : Δ (T + u) (x + (shift 1 r : ZMod 16)) = 0
    · rw [h, mul_zero]
    obtain ⟨h1, h2⟩ := supp _ _ h
    rw [hsh, map_add, map_natCast, ZMod.natCast_zmod_val] at h2
    have hT : (T : ZMod 8) + u = 3 := by
      rw [← Nat.cast_add, h1]
      decide
    have e : ZMod.castHom hbM816 (ZMod 8) x + T - (1 : ℕ) + u = 2 + u - (r + u) := by
      push_cast at hT ⊢
      linear_combination h2 + hT
    rw [e, profile_reflect, neg_add_cancel, zero_mul]
  rw [h1, h2, add_zero]

/-- **Non-vacuity of `growth_step`**: its hypotheses hold with `D = 4`, `E = b = 8`, `c = 3`,
`h = 1`, and a nonzero difference at a reach at least `D + c`. -/
theorem growth_witness :
    ∃ (hDb : 4 ∣ 8) (hEb : 8 ∣ 8) (hbM : 8 ∣ 16),
      OrderedAt hDb hbM profile 1 61 growthReach ∧
      (∀ i : ℕ, i < 4 →
          ∀ w : ZMod 8, profile i (((3 : ℕ) : ZMod 8) - (1 : ℕ) + i - w) = -profile i w) ∧
      (∀ T y, 3 < T → growthReach T y ≠ 0 → res hDb hbM y = 0) ∧
      (∀ i : ℕ, 0 < i → i < 4 → ∀ w r : ZMod 8, ZMod.castHom hEb (ZMod 8) w = 0 →
        ZMod.castHom hDb (ZMod 4) r ≠ 0 → profile i (r + w) = profile i r) ∧
      (∀ y : ZMod 8, ZMod.castHom hDb (ZMod 4) y = 0 →
        (∀ i : ℕ, 0 < i → i < 4 → ∀ z : ZMod 8,
          (ZMod.castHom hDb (ZMod 4) z ≠ 0 ∨ (i : ZMod 4) + (3 : ℕ) - (1 : ℕ) ≠ 0) →
          profile i (z + y) = profile i z) → ZMod.castHom hEb (ZMod 8) y = 0) ∧
      (∃ Tm, ∀ T, Tm < T → ∀ x, growthReach T x = 0) ∧
      4 + 3 ≤ 11 ∧ growthReach 11 0 ≠ 0 := by
  refine ⟨h48, h88, hbM816, growth_orderedAt _ (fun _ _ => growthReach_supp),
    fun i _ w => ?_, fun T y _ h => ?_,
    fun i _ _ w r hw _ => ?_, fun y hy g => ?_, ⟨11, fun T hT x => ?_⟩, by omega, ?_⟩
  · rw [show ((3 : ℕ) : ZMod 8) - (1 : ℕ) + i - w = 2 + i - w by push_cast; ring]
    exact profile_reflect i w
  · have h2 := (growthReach_supp h).2
    have e : res h48 hbM816 y = ZMod.castHom h48 (ZMod 4) (ZMod.castHom hbM816 (ZMod 8) y) := rfl
    rw [e, h2, map_zero]
  · rw [ZMod.castHom_self, RingHom.id_apply] at hw
    rw [hw, add_zero]
  · rw [ZMod.castHom_self, RingHom.id_apply]
    have key := g 1 one_pos (by omega) 7 (Or.inl (by decide))
    clear g
    revert key hy
    revert y
    decide +kernel
  · unfold growthReach
    rw [ite_eq_right (by omega)]
  · simp [growthReach, exampleReach]

theorem turned_growthReach_supp (T : ℕ) (y : ZMod 16) (h : turned 3 growthReach T y ≠ 0) :
    T = 11 ∧ ZMod.castHom hbM816 (ZMod 8) y = 0 := by
  unfold turned at h
  obtain ⟨hT, h2⟩ := growthReach_supp h
  refine ⟨hT, ?_⟩
  subst hT
  rw [map_sub, map_sub, map_ofNat, map_natCast] at h2
  have e : (3 : ZMod 8) - ((11 : ℕ) : ZMod 8) = 0 := by decide
  linear_combination -h2 + e

/-- **Non-vacuity of `compared_next`**: with the data of `growth_witness`, the turned differences
are placed too and every difference is compared at `D = 4`. -/
theorem compared_next_witness :
    ∃ (hDb : 4 ∣ 8) (hbM : 8 ∣ 16), res hDb hbM (3 : ZMod 16) = (3 : ℕ) ∧
      OrderedAt hDb hbM profile 1 61 growthReach ∧
      OrderedAt hDb hbM profile 1 61 (turned 3 growthReach) ∧
      (∀ T, 3 < T → Compared hDb hbM 3 growthReach T) := by
  refine ⟨h48, hbM816, by simpa using res_natCast (hdb := h48) (hbM := hbM816) 3,
    growth_orderedAt _ (fun _ _ => growthReach_supp),
    growth_orderedAt _ turned_growthReach_supp, fun T _ x h => ?_⟩
  obtain ⟨hT, h2⟩ := growthReach_supp h
  have e : res h48 hbM816 x = ZMod.castHom h48 (ZMod 4) (ZMod.castHom hbM816 (ZMod 8) x) := rfl
  rw [e, h2, map_zero, zero_add, hT]
  exact ⟨rfl, by decide⟩

end SkewExistenceAyb.Placements
