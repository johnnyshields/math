/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TwoWords.Consumer

/-!
# A nonzero instance of the truncated placements

`b = M = 5`, `c = 1`, `H = 0`, a domain of span `21`: the leading profile and the two differences
entering `eq:shifted-upper` are nonzero.  The domain is an abstract `Board`, not one built from two
diagrams.
-/

namespace SkewExistenceAyb.TwoWords

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements

/-- The odd profile blank on `{-1, 0, 1}`. -/
def wf (z : ZMod 5) : ℚ := if z = 2 then 1 else if z = 3 then -1 else 0

/-- The profiles: only grade `0` is nonzero. -/
def wF (u : ℕ) (z : ZMod 5) : ℚ := if u = 0 then wf z else 0

theorem wf_skew (i j : ℕ) (h : i + j = 20) : wf i = -wf j := by
  have e : (i : ZMod 5) = -(j : ZMod 5) := by
    have : ((i + j : ℕ) : ZMod 5) = 0 := by rw [h]; decide
    push_cast at this
    exact eq_neg_of_add_eq_zero_left this
  rw [e]
  generalize (j : ZMod 5) = z
  revert z
  decide

/-- The difference: the profile on the intervals of length `1`. -/
def wX (i j : ℕ) : ℚ := if i + j = 20 then wf i else 0

/-- Two individual entries, on `[6, 8]` and `[8, 10]`. -/
def wC (i j : ℕ) : ℚ := if (i = 6 ∧ j = 13) ∨ (i = 8 ∧ j = 11) then 1 else 0

/-- A domain of span `21` and reach `1`. -/
def wB : Board ℚ where
  l := 21
  e := 1
  C := wC
  X := wX
  deriv a b k := linearPart wC wX a b k + quadPart wX a b k
  skew i j := by
    unfold wX
    by_cases h : i + j = 20
    · rw [ite_eq_left h, ite_eq_left (by omega), wf_skew i j h]
    · rw [ite_eq_right h, ite_eq_right (by omega), neg_zero]
  reach i j h := by unfold wX; rw [ite_eq_right (by omega)]
  X_supp i j h := by unfold wX; rw [ite_eq_right (by omega)]
  ordered _ _ _ _ _ _ := rfl

theorem wB_arm (u i : ℕ) (hi : i ≤ 20) : wB.arm u i = if u = 0 then wf i else 0 := by
  change SkewExistenceAyb.armF wX 21 1 u i = _
  unfold SkewExistenceAyb.armF wX
  by_cases h : u = 0
  · subst h
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left rfl]
  · rw [ite_eq_right h]
    split_ifs <;> first | rfl | omega

/-- The differences: `1` at reach `2` and starts `1`, `3`. -/
def wD (T : ℕ) (x : ZMod 5) : ℚ := if T = 2 ∧ (x = 1 ∨ x = 3) then 1 else 0

theorem wB_ent (x j : ℕ) (hj : j ≤ 21) : wB.ent x j = wC x (21 - j) := by
  change SkewExistenceAyb.cint wC x ((21 : ℕ) - (j : ℤ)) = _
  unfold SkewExistenceAyb.cint
  rw [ite_eq_left (by omega), Int.toNat_natCast, show ((21 : ℕ) - (j : ℤ)).toNat = 21 - j by omega]

theorem wB_ent_neg (x j : ℤ) (h : x < 0 ∨ 21 < j) : wB.ent x j = 0 := by
  change SkewExistenceAyb.cint wC x ((21 : ℕ) - j) = 0
  unfold SkewExistenceAyb.cint
  rw [ite_eq_right (by omega)]

/-- The entry of `[x, x + L]` vanishes unless `L = 2` and `x` is `6` or `8`. -/
theorem wB_ent_eq (x j : ℕ) (hj : j ≤ 21) :
    wB.ent x j = if (x = 6 ∧ j = 8) ∨ (x = 8 ∧ j = 10) then 1 else 0 := by
  rw [wB_ent x j hj]
  unfold wC
  refine if_congr ?_ rfl rfl
  omega

/-- The sum of `eq:padded-arms` at each placement vanishes term by term. -/
theorem wB_arms₁ (u : ℕ) : wB.arms 6 2 3 8 8 u = 0 := by
  unfold Board.arms
  change (wB.arm u 8 + wB.arm u 18) * wB.ent ((6 : ℤ) - u) (8 : ℕ)
    - (wB.arm u 13 + wB.arm u 18) * wB.ent (8 : ℕ) ((8 : ℤ) + 3 - 1 + u)
    + wB.arm u 13 * wB.ent ((3 : ℤ) - 2 - u) (3 : ℕ)
    - wB.arm u 8 * wB.ent (18 : ℕ) ((18 : ℤ) + 2 + u) = 0
  rcases Nat.eq_zero_or_pos u with h | h
  · subst h
    have e1 : wB.ent ((6 : ℤ) - (0 : ℕ)) (8 : ℕ) = 1 := by
      rw [show (6 : ℤ) - (0 : ℕ) = (6 : ℕ) by norm_num, wB_ent_eq 6 8 (by norm_num)]; simp
    have e2 : wB.ent (8 : ℕ) ((8 : ℤ) + 3 - 1 + (0 : ℕ)) = 1 := by
      rw [show (8 : ℤ) + 3 - 1 + (0 : ℕ) = (10 : ℕ) by norm_num, wB_ent_eq 8 10 (by norm_num)]
      simp
    have e3 : wB.ent ((3 : ℤ) - 2 - (0 : ℕ)) (3 : ℕ) = 0 := by
      rw [show (3 : ℤ) - 2 - (0 : ℕ) = (1 : ℕ) by norm_num, wB_ent_eq 1 3 (by norm_num)]; simp
    have e4 : wB.ent (18 : ℕ) ((18 : ℤ) + 2 + (0 : ℕ)) = 0 := by
      rw [show (18 : ℤ) + 2 + (0 : ℕ) = (20 : ℕ) by norm_num, wB_ent_eq 18 20 (by norm_num)]
      simp
    rw [e1, e2, e3, e4, wB_arm 0 8 (by norm_num), wB_arm 0 13 (by norm_num),
      wB_arm 0 18 (by norm_num)]
    have w1 : wf (8 : ℕ) = -1 := by decide
    have w2 : wf (13 : ℕ) = -1 := by decide
    have w3 : wf (18 : ℕ) = -1 := by decide
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, w1, w2, w3]
    ring
  · have z : ∀ i ≤ 20, wB.arm u i = 0 := fun i hi => by
      rw [wB_arm u i hi, ite_eq_right (by omega)]
    rw [z 8 (by norm_num), z 13 (by norm_num), z 18 (by norm_num)]
    ring

theorem wB_arms₂ (u : ℕ) : wB.arms 11 2 3 13 13 u = 0 := by
  have off : ∀ x j : ℕ, 9 ≤ x → wB.ent x j = 0 := fun x j hx => by
    by_cases hj : j ≤ 21
    · rw [wB_ent_eq x j hj, ite_eq_right (by omega)]
    · exact wB_ent_neg _ _ (Or.inr (by omega))
  unfold Board.arms
  change (wB.arm u 13 + wB.arm u 18) * wB.ent ((11 : ℤ) - u) (13 : ℕ)
    - (wB.arm u 8 + wB.arm u 18) * wB.ent (13 : ℕ) ((13 : ℤ) + 3 - 1 + u)
    + wB.arm u 8 * wB.ent ((3 : ℤ) - 2 - u) (3 : ℕ)
    - wB.arm u 13 * wB.ent (18 : ℕ) ((18 : ℤ) + 2 + u) = 0
  have e1 : wB.ent ((11 : ℤ) - u) (13 : ℕ) = 0 := by
    by_cases h : u ≤ 11
    · rw [show (11 : ℤ) - u = (11 - u : ℕ) by omega, wB_ent_eq _ 13 (by norm_num),
        ite_eq_right (by omega)]
    · exact wB_ent_neg _ _ (Or.inl (by omega))
  have e2 : wB.ent (13 : ℕ) ((13 : ℤ) + 3 - 1 + u) = 0 := by
    rw [show (13 : ℤ) + 3 - 1 + u = (15 + u : ℕ) by push_cast; ring]
    exact off _ _ (by norm_num)
  have e3 : wB.ent ((3 : ℤ) - 2 - u) (3 : ℕ) = 0 := by
    by_cases h : u ≤ 1
    · rw [show (3 : ℤ) - 2 - u = (1 - u : ℕ) by omega, wB_ent_eq _ 3 (by norm_num),
        ite_eq_right (by omega)]
    · exact wB_ent_neg _ _ (Or.inl (by omega))
  have e4 : wB.ent (18 : ℕ) ((18 : ℤ) + 2 + u) = 0 := by
    rw [show (18 : ℤ) + 2 + u = (20 + u : ℕ) by push_cast; ring]
    exact off _ _ (by norm_num)
  rw [e1, e2, e3, e4]
  ring

/-- **A nonzero truncated placement**: reach `2`, start `1`, shift `2`. -/
def wP : TPlacement (b := 5) (M := 5) dvd_rfl wF 1 5 wD 2 1 2 where
  B₁ := wB
  B₂ := wB
  x₁ := 6
  x₂ := 11
  t := 3
  I₁ := 8
  I₂ := 13
  J₁ := 8
  J₂ := 13
  V := 23
  le_V := by norm_num
  reach₁ := rfl
  reach₂ := rfl
  bound₁ := by change 1 + 21 < 23; norm_num
  bound₂ := by change 1 + 21 < 23; norm_num
  t_eq := by decide
  t_pos := by norm_num
  t_le₁ := by change 3 ≤ 21; norm_num
  t_le₂ := by change 3 ≤ 21; norm_num
  I_eq₁ := by decide
  I_eq₂ := by decide
  J_eq₁ := by norm_num
  J_eq₂ := by norm_num
  I_le₁ := by change 8 ≤ 21; norm_num
  I_le₂ := by change 13 ≤ 21; norm_num
  J_le₁ := by change 8 ≤ 21; norm_num
  J_le₂ := by change 13 ≤ 21; norm_num
  deriv_eq := by
    have q₁ : quadPart wB.X 8 (21 - 8) (21 - 3) = 0 :=
      wB.quadPart_eq_zero (by change 8 + (21 - 8) + (21 - 3) + 2 * 1 < 2 * 21; norm_num)
    have q₂ : quadPart wB.X 13 (21 - 13) (21 - 3) = 0 :=
      wB.quadPart_eq_zero (by change 13 + (21 - 13) + (21 - 3) + 2 * 1 < 2 * 21; norm_num)
    have o₁ := wB.ordered_arms (x := 6) (T := 2) (t := 3) (I := 8) (J := 8) (U := 23)
      (by change (8 : ℤ) = 6 + 3 - 1; norm_num) (by norm_num) (by change 8 ≤ 21; norm_num)
      (by change 8 ≤ 21; norm_num) (by norm_num) (by change 3 ≤ 21; norm_num)
      (by change 1 + 21 < 23; norm_num)
    have o₂ := wB.ordered_arms (x := 11) (T := 2) (t := 3) (I := 13) (J := 13) (U := 23)
      (by change (13 : ℤ) = 11 + 3 - 1; norm_num) (by norm_num) (by change 13 ≤ 21; norm_num)
      (by change 13 ≤ 21; norm_num) (by norm_num) (by change 3 ≤ 21; norm_num)
      (by change 1 + 21 < 23; norm_num)
    rw [Finset.sum_eq_zero fun u _ => wB_arms₁ u] at o₁
    rw [Finset.sum_eq_zero fun u _ => wB_arms₂ u] at o₂
    change wB.deriv 8 (21 - 8) (21 - 3) = wB.deriv 13 (21 - 13) (21 - 3)
    change wB.deriv 8 (21 - 8) (21 - 3) = 0 + quadPart wB.X 8 (21 - 8) (21 - 3) at o₁
    change wB.deriv 13 (21 - 13) (21 - 3) = 0 + quadPart wB.X 13 (21 - 13) (21 - 3) at o₂
    rw [o₁, o₂, q₁, q₂]
  quad_eq := by
    change quadPart wB.X 8 (21 - 8) (21 - 3) = quadPart wB.X 13 (21 - 13) (21 - 3)
    rw [wB.quadPart_eq_zero (by change 8 + (21 - 8) + (21 - 3) + 2 * 1 < 2 * 21; norm_num),
      wB.quadPart_eq_zero (by change 13 + (21 - 13) + (21 - 3) + 2 * 1 < 2 * 21; norm_num)]
  arm_start₁ u _ := by
    rw [wB_arm u 8 (by norm_num), wF]
    exact if_congr Iff.rfl (congrArg wf (by decide)) rfl
  arm_start₂ u _ := by
    rw [wB_arm u 13 (by norm_num), wF]
    exact if_congr Iff.rfl (congrArg wf (by decide)) rfl
  arm_col₁ u hu := by
    have e : wB.arm u (21 - 3) + wF u (2 + u) = 0 := by
      rw [wB_arm u (21 - 3) (by norm_num), wF]
      split_ifs with h
      · subst h
        rw [show wf ((21 - 3 : ℕ)) = -1 by decide, show wf (2 + (0 : ℕ)) = 1 by decide]
        norm_num
      · rw [add_zero]
    change (wB.arm u (21 - 3) + wF u (2 + u)) * _ = 0
    rw [e, zero_mul]
  arm_col₂ u hu := by
    have e : wB.arm u (21 - 3) + wF u (2 + u) = 0 := by
      rw [wB_arm u (21 - 3) (by norm_num), wF]
      split_ifs with h
      · subst h
        rw [show wf ((21 - 3 : ℕ)) = -1 by decide, show wf (2 + (0 : ℕ)) = 1 by decide]
        norm_num
      · rw [add_zero]
    change (wB.arm u (21 - 3) + wF u (2 + u)) * _ = 0
    rw [e, zero_mul]
  arm_end₁ u hu := by
    change wB.arm u (21 - 8) = _
    rw [wB_arm u (21 - 8) (by norm_num), wF]
    split_ifs with h
    · subst h
      rw [show wf ((21 - 8 : ℕ)) = -1 by decide,
        show wf (ZMod.castHom (dvd_refl 5) (ZMod 5) 1 + (2 : ℕ) - (1 : ℕ) + (0 : ℕ)) = 1 by
          decide]
    · rw [neg_zero]
  arm_end₂ u hu := by
    change wB.arm u (21 - 13) = _
    rw [wB_arm u (21 - 13) (by norm_num), wF]
    split_ifs with h
    · subst h
      rw [show wf ((21 - 13 : ℕ)) = -1 by decide,
        show wf (ZMod.castHom (dvd_refl 5) (ZMod 5) 1 + (2 : ℕ) - (1 : ℕ) + (0 : ℕ)) = 1 by
          decide]
    · rw [neg_zero]
  fixed_open _ _ := by rw [sub_self, mul_zero]
  fixed_close _ _ := by rw [sub_self, mul_zero]
  first u hu := by
    rcases Nat.eq_zero_or_pos u with h | h
    swap
    · have e : ∀ z, wF u z = 0 := fun z => ite_eq_right (by omega)
      rw [e, e, sub_self, zero_mul]
    subst h
    have e1 : wB.ent ((6 : ℤ) - (0 : ℕ)) (8 : ℕ) = 1 := by
      rw [show (6 : ℤ) - (0 : ℕ) = (6 : ℕ) by norm_num, wB_ent_eq 6 8 (by norm_num)]; simp
    have e2 : wB.ent ((11 : ℤ) - (0 : ℕ)) (13 : ℕ) = 0 := by
      rw [show (11 : ℤ) - (0 : ℕ) = (11 : ℕ) by norm_num, wB_ent_eq 11 13 (by norm_num)]; simp
    have e3 : wD (2 + 0) (1 - (0 : ℕ)) = 1 := ite_eq_left ⟨rfl, Or.inl (by simp)⟩
    rw [e1, e2, e3]
    norm_num
  second u hu := by
    rcases Nat.eq_zero_or_pos u with h | h
    swap
    · have e : ∀ z, wF u z = 0 := fun z => ite_eq_right (by omega)
      rw [e, e, add_zero, zero_mul]
    subst h
    have s : shift 1 (2 : ZMod 5) = 2 := by decide
    have e1 : wB.ent (8 : ℕ) (((8 : ℕ) : ℤ) + shift 1 (2 : ZMod 5) + (0 : ℕ)) = 1 := by
      rw [s, show ((8 : ℕ) : ℤ) + 2 + (0 : ℕ) = (10 : ℕ) by norm_num,
        wB_ent_eq 8 10 (by norm_num)]
      simp
    have e2 : wB.ent (13 : ℕ) (((13 : ℕ) : ℤ) + shift 1 (2 : ZMod 5) + (0 : ℕ)) = 0 := by
      rw [s, show ((13 : ℕ) : ℤ) + 2 + (0 : ℕ) = (15 : ℕ) by norm_num,
        wB_ent_eq 13 15 (by norm_num)]
      simp
    have e3 : wD (2 + 0) (1 + (shift 1 (2 : ZMod 5) : ZMod 5)) = 1 :=
      ite_eq_left ⟨rfl, Or.inr (by rw [s]; decide)⟩
    rw [e1, e2, e3]
    norm_num
  tail := Finset.sum_eq_zero fun u _ => by rw [wB_arms₁, wB_arms₂, sub_self]

/-- The multipliers and differences of the instance are nonzero. -/
theorem wP_nonzero :
    wF 0 (1 + 2) - wF 0 (2 + (0 : ℕ)) ≠ 0 ∧ wF 0 (1 + (2 : ℕ) - (1 : ℕ) + (0 : ℕ))
      + wF 0 (2 + (0 : ℕ)) ≠ 0 ∧ wD 2 1 ≠ 0 ∧ wD 2 3 ≠ 0 := by
  have a : wF 0 (1 + 2) = -1 := by decide
  have b : wF 0 (2 + (0 : ℕ)) = 1 := by decide
  have c : wF 0 (1 + (2 : ℕ) - (1 : ℕ) + (0 : ℕ)) = 1 := by decide
  have d : wD 2 1 = 1 := ite_eq_left ⟨rfl, Or.inl rfl⟩
  have e : wD 2 3 = 1 := ite_eq_left ⟨rfl, Or.inr rfl⟩
  rw [a, b, c, d, e]
  norm_num

end SkewExistenceAyb.TwoWords
