/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.Words
import SkewExistenceAyb.Placements.TwoOffsetsStatement

/-!
# `eq:shifted-upper` at two translated placements of two words

The two placements of a test differ by a translation `a` with `b ∣ a`.  Both are read in the root
domain of the pair `(F, rotate G)`, whose individual entries are those of `F` and whose difference
is the matrix `Y` of `eq:shorter-lists`.  The multipliers of the two placements are obtained from
the measurements `eq:shorter-lists`; the derivative, quadratic and fixed terms are discharged.

What is not discharged is the equality of the two moving families of grades `u ≥ b`, and the range
of tests is restricted to reaches `T > H + c` with both placements at distance at least `b` from the
two ends.
-/

namespace SkewExistenceAyb.TwoWords

open SkewExistenceAyb SkewExistenceAyb.Placements SkewGluing

variable {F G : Diagram} {N H b c : ℕ} {h : Coequal F G N} {Fu : ℕ → ZMod b → HField}

/-- The part of `eq:shorter-lists` used by the two placements: the reach, the profiles on positive
exponent pairs, their reflection and the blanks of the lower grades. -/
structure Measured (h : Coequal F G N) (H b c : ℕ) (Fu : ℕ → ZMod b → HField) : Prop where
  step : H + 2 * c + 3 ≤ b
  span : c ≤ N ∧ b ∣ N - c
  reach : ∀ i j, i + j + (H + c) < N → SkewExistenceAyb.ent h.turn.xM i j = 0
  lists : ∀ u < b, ∀ i : ℕ, 0 < i → u ≤ H + c + i → i + (H + c) < N + u →
    (u = H → ¬b ∣ i) → i ≤ N →
    SkewExistenceAyb.ent h.turn.xM i (N + u - (H + c) - i) = Fu u i
  reflect : ∀ u < b, ∀ z : ZMod b, Fu u (u - H - z) = -Fu u z
  lower_blank : ∀ u < H + c, ∀ z : ℤ,
    ((u : ℤ) - (H + c : ℕ) ≤ z ∧ z ≤ -1) ∨ ((u : ℤ) - H < z ∧ z ≤ c)
      ∨ (u < H ∧ (u : ℤ) - H ≤ z ∧ z ≤ 0) → (u = H → ¬(b : ℤ) ∣ z) → Fu u z = 0

/-- The lists of `lem:two-offsets` contain the measurements used here. -/
theorem Measured.of_shorter {d : ℕ} (S : ShorterLists h H b c d Fu) (hb : d ≤ b) :
    Measured h H b c Fu :=
  ⟨S.step.trans hb, S.span, S.reach, S.lists, S.reflect, S.lower_blank⟩

/-- The domain of `(F, rotate G)`: individual entries of `F`, difference `Y`. -/
noncomputable abbrev root (M : Measured h H b c Fu) : Board HField :=
  h.turn.board (H + c) M.reach

/-- An arm of the root domain at a position at distance at least `b` from both ends is the
measured profile. -/
theorem arm_eq (M : Measured h H b c Fu) {u p : ℕ} (hu : u < b) (hp : b ≤ p) (hpN : p ≤ N)
    (hfit : p + (H + c) < N + u) (hex : u = H → ¬b ∣ p) : (root M).arm u p = Fu u p := by
  have hs := M.step
  change SkewExistenceAyb.armF (SkewExistenceAyb.ent h.turn.xM) N (H + c) u p = _
  rw [SkewExistenceAyb.armF, ite_eq_left (by omega)]
  exact M.lists u hu p (by omega) (by omega) hfit hex hpN

/-- The column `N - t` of `eq:padded-arms`: the arm may be replaced by the profile in the sum of
the two moving entries.  On an omitted exponent pair both vanish, and at `t + u = H + c` the two
moving entries agree. -/
theorem col_term (M : Measured h H b c Fu) {u t i I J : ℕ} (hu : u < b) (ht : 0 < t)
    (htb : t ≤ b) (hN : 2 * b ≤ N) (hI : I + (H + c) = i + t)
    (hex : u = H → ¬b ∣ (N - t)) :
    ((root M).arm u (N - t) - Fu u ((N - t : ℕ) : ZMod b))
      * ((root M).ent ((i : ℤ) - u) J
        - (root M).ent I ((J : ℤ) + t - (H + c : ℕ) + u)) = 0 := by
  have hs := M.step
  rcases lt_trichotomy (t + u) (H + c) with hlt | heq | hgt
  swap
  · rw [show ((i : ℤ) - u) = I by omega,
      show ((J : ℤ) + t - (H + c : ℕ) + u) = J by omega, sub_self, mul_zero]
  swap
  · rw [arm_eq M hu (by omega) (by omega) (by omega) hex, sub_self, zero_mul]
  have hz : ((N - t : ℕ) : ZMod b) = (c : ZMod b) - t := by
    obtain ⟨k, hk⟩ := M.span.2
    rw [show N - t = b * k + c - t by omega, Nat.cast_sub (by omega), Nat.cast_add,
      Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  have hF : Fu u ((N - t : ℕ) : ZMod b) = 0 := by
    have e : ((N - t : ℕ) : ZMod b)
        = (u : ZMod b) - H - (((t + u : ℤ) - (H + c : ℕ) : ℤ) : ZMod b) := by
      rw [hz]; push_cast; ring
    rw [e, M.reflect u hu, neg_eq_zero]
    refine M.lower_blank u (by omega) _ (Or.inl ⟨by omega, by omega⟩) fun huH hdvd => ?_
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by omega)
    omega
  have ha : (root M).arm u (N - t) = 0 := by
    change SkewExistenceAyb.armF (SkewExistenceAyb.ent h.turn.xM) N (H + c) u (N - t) = 0
    rw [SkewExistenceAyb.armF, ite_eq_right (by omega)]
  rw [ha, hF, sub_self, zero_mul]

/-- The two moving entries of `eq:padded-arms` at the placement `(i, I, J)`, with the arms as
multipliers. -/
noncomputable def moving (M : Measured h H b c Fu) (u t i I J : ℕ) : HField :=
  ((root M).arm u I + (root M).arm u (N - t)) * (root M).ent ((i : ℤ) - u) J
    - ((root M).arm u (N - J) + (root M).arm u (N - t))
      * (root M).ent I ((J : ℤ) + t - (H + c : ℕ) + u)

/-- **`eq:shifted-upper` for two words.**  For two placements `i` and `i + a`, `b ∣ a`, of a test of
reach `T > H + c`, both at distance at least `b` from the ends: the difference of the individual
entries satisfies the mixed identity with the measured profiles, provided the moving entries of
grades `u ≥ b` agree at the two placements.  Here `t = s + H + c` and `I = i + s`. -/
theorem shifted_upper (M : Measured h H b c Fu) {a i I T t : ℕ} (hab : b ∣ a) (ht : 0 < t)
    (htb : t ≤ b) (hI : I + (H + c) = i + t) (hbI : b ≤ I) (hT : H + c < T)
    (hend : i + T + a + b ≤ N) (hN : 2 * b ≤ N)
    (exI : ¬b ∣ I) (exJ : ¬b ∣ (N - (i + T))) (exK : ¬b ∣ (N - t))
    (tail : ∀ u, b ≤ u → u ≤ N + (H + c) →
      moving M u t i I (i + T) = moving M u t (i + a) (I + a) (i + T + a)) :
    ∑ u ∈ Finset.range b,
      ((Fu u I + Fu u ((N - t : ℕ) : ZMod b))
          * ((root M).ent ((i : ℤ) - u) (i + T : ℕ)
            - (root M).ent (((i + a : ℕ) : ℤ) - u) (i + T + a : ℕ))
        - (Fu u ((N - (i + T) : ℕ) : ZMod b) + Fu u ((N - t : ℕ) : ZMod b))
          * ((root M).ent I (((i + T : ℕ) : ℤ) + t - (H + c : ℕ) + u)
            - (root M).ent (I + a : ℕ) (((i + T + a : ℕ) : ℤ) + t - (H + c : ℕ) + u))) = 0 := by
  have hs := M.step
  obtain ⟨k, hk⟩ := hab
  set B := root M with hB
  have hBl : B.l = N := rfl
  have hBe : B.e = H + c := rfl
  have castI : ((I + a : ℕ) : ZMod b) = I := by simp [hk]
  have castJ : ((N - (i + T + a) : ℕ) : ZMod b) = ((N - (i + T) : ℕ) : ZMod b) := by
    rw [show N - (i + T) = N - (i + T + a) + a by omega, Nat.cast_add _ a]
    simp [hk]
  have dvI : b ∣ I + a ↔ b ∣ I := Nat.dvd_add_left ⟨k, hk⟩
  have dvJ : b ∣ N - (i + T + a) ↔ b ∣ N - (i + T) := by
    rw [show N - (i + T) = N - (i + T + a) + a by omega]
    exact (Nat.dvd_add_left ⟨k, hk⟩).symm
  have armI : ∀ u < b, B.arm u I = Fu u I ∧ B.arm u (I + a) = Fu u I := fun u hu => by
    refine ⟨arm_eq M hu hbI (by omega) (by omega) fun _ => exI, ?_⟩
    rw [← castI]
    exact arm_eq M hu (by omega) (by omega) (by omega) fun _ => dvI.not.2 exI
  have armJ : ∀ u < b, B.arm u (N - (i + T)) = Fu u ((N - (i + T) : ℕ) : ZMod b)
      ∧ B.arm u (N - (i + T + a)) = Fu u ((N - (i + T) : ℕ) : ZMod b) := fun u hu => by
    refine ⟨arm_eq M hu (by omega) (by omega) (by omega) fun _ => exJ, ?_⟩
    rw [← castJ]
    exact arm_eq M hu (by omega) (by omega) (by omega) fun _ => dvJ.not.2 exJ
  -- `eq:ordered` at the two placements
  have o1 := B.ordered_arms (x := i) (T := T) (t := t) (I := I) (J := i + T)
    (U := N + (H + c) + 1) (by rw [hBe]; omega) (by push_cast; ring) (by rw [hBl]; omega)
    (by rw [hBl]; omega) ht (by rw [hBl]; omega) (by rw [hBe, hBl]; omega)
  have o2 := B.ordered_arms (x := (i + a : ℕ)) (T := T) (t := t) (I := I + a) (J := i + T + a)
    (U := N + (H + c) + 1) (by rw [hBe]; omega) (by push_cast; ring) (by rw [hBl]; omega)
    (by rw [hBl]; omega) ht (by rw [hBl]; omega) (by rw [hBe, hBl]; omega)
  have quad : ∀ I' J' : ℕ, I' + 2 * (H + c) < J' + t → J' ≤ N → I' ≤ N →
      quadPart B.X I' (B.l - J') (B.l - t) = 0 := fun I' J' h1 h2 h3 =>
    B.quadPart_eq_zero (by rw [hBe, hBl]; omega)
  have der : B.deriv I (B.l - (i + T)) (B.l - t)
      = B.deriv (I + a) (B.l - (i + T + a)) (B.l - t) := by
    refine h.turn.board_deriv_congr M.reach (h.turn.xM_translate M.reach (t := t) (T := T)
      (x₁ := i) (x₂ := (i + a : ℕ)) (by omega) (by omega) (by push_cast; ring)
      (by push_cast; ring) (by omega) (by omega) fun hTt => ?_)
    have hu : t - T < b := by omega
    exact (armI _ hu).1.trans (armI _ hu).2.symm
  rw [der, quad I (i + T) (by omega) (by omega) (by omega),
    ← quad (I + a) (i + T + a) (by omega) (by omega) (by omega), o2] at o1
  have key := sub_eq_zero.2 (add_right_cancel o1).symm
  rw [← Finset.sum_sub_distrib, ← Finset.sum_range_add_sum_Ico _
    (show b ≤ N + (H + c) + 1 by omega)] at key
  have hi : ∑ u ∈ Finset.Ico b (N + (H + c) + 1),
      (B.arms i T t I (i + T) u - B.arms (i + a : ℕ) T t (I + a) (i + T + a) u) = 0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [Finset.mem_Ico] at hu
    have fixed : ∀ (I' J' : ℕ), B.arms (J' - T : ℤ) T t I' J' u = moving M u t (J' - T) I' J'
        ∨ T + i > J' := fun I' J' => by
      by_cases hJ : T ≤ J'
      swap
      · exact Or.inr (by omega)
      left
      have z1 : B.ent ((t : ℤ) - T - u) t = 0 := by
        unfold Board.ent cint
        rw [ite_eq_right (by omega)]
      have z2 : B.ent ((N : ℤ) - t) ((N : ℤ) - t + T + u) = 0 := by
        unfold Board.ent cint
        rw [ite_eq_right (by rw [hBl]; omega)]
      simp only [Board.arms, z1, z2, mul_zero, sub_zero, add_zero, moving, ← hB, hBl, hBe,
        Nat.cast_sub hJ]
    have f1 := (fixed I (i + T)).resolve_right (by omega)
    have f2 := (fixed (I + a) (i + T + a)).resolve_right (by omega)
    rw [show ((i + T : ℕ) : ℤ) - T = (i : ℤ) by push_cast; ring,
      show i + T - T = i by omega] at f1
    rw [show ((i + T + a : ℕ) : ℤ) - T = ((i + a : ℕ) : ℤ) by push_cast; ring,
      show i + T + a - T = i + a by omega] at f2
    rw [f1, f2, tail u hu.1 (by omega), sub_self]
  rw [hi, add_zero] at key
  refine Eq.trans (Finset.sum_congr rfl fun u hu => ?_) key
  have hu' := Finset.mem_range.1 hu
  have c1 := col_term M (u := u) (t := t) (i := i) (I := I) (J := i + T) hu' ht htb hN hI
    fun _ => exK
  have c2 := col_term M (u := u) (t := t) (i := i + a) (I := I + a) (J := i + T + a) hu' ht htb
    hN (by omega) fun _ => exK
  simp only [← hB] at c1 c2
  simp only [Board.arms, hBl, hBe, (armI u hu').1, (armI u hu').2, (armJ u hu').1,
    (armJ u hu').2]
  linear_combination -c1 + c2

/-- **`eq:shifted-upper` in the form of the paper**: `x = i`, `J = x + T`, `s = t - h`,
`h = H + c`, the multipliers being rewritten by the reflection of the profiles. -/
theorem shifted_upper_reflected (M : Measured h H b c Fu) {a i I T t : ℕ} (hab : b ∣ a)
    (ht : 0 < t) (htb : t ≤ b) (hI : I + (H + c) = i + t) (hbI : b ≤ I) (hT : H + c < T)
    (hend : i + T + a + b ≤ N) (hN : 2 * b ≤ N)
    (exI : ¬b ∣ I) (exJ : ¬b ∣ (N - (i + T))) (exK : ¬b ∣ (N - t))
    (tail : ∀ u, b ≤ u → u ≤ N + (H + c) →
      moving M u t i I (i + T) = moving M u t (i + a) (I + a) (i + T + a)) :
    let s : ZMod b := (t : ZMod b) - (H + c : ℕ)
    ∑ u ∈ Finset.range b,
      ((Fu u ((i : ZMod b) + s) - Fu u (s + u))
          * ((root M).ent ((i : ℤ) - u) (i + T : ℕ)
            - (root M).ent (((i + a : ℕ) : ℤ) - u) (i + T + a : ℕ))
        + (Fu u (((i + T : ℕ) : ZMod b) - (H + c : ℕ) + u) + Fu u (s + u))
          * ((root M).ent I (((i + T : ℕ) : ℤ) + t - (H + c : ℕ) + u)
            - (root M).ent (I + a : ℕ) (((i + T + a : ℕ) : ℤ) + t - (H + c : ℕ) + u))) = 0 := by
  intro s
  refine Eq.trans (Finset.sum_congr rfl fun u hu => ?_)
    (shifted_upper M hab ht htb hI hbI hT hend hN exI exJ exK tail)
  have hu' := Finset.mem_range.1 hu
  have hs := M.step
  obtain ⟨k, hk⟩ := M.span.2
  have castN : (N : ZMod b) = c := by
    rw [show N = c + b * k by have := M.span.1; omega]
    simp
  have e1 : (I : ZMod b) = (i : ZMod b) + s := by
    have e : ((I + (H + c) : ℕ) : ZMod b) = ((i + t : ℕ) : ZMod b) := by rw [hI]
    push_cast at e
    simp only [s]
    push_cast
    linear_combination e
  have r : ∀ q : ℕ, q ≤ N →
      Fu u ((N - q : ℕ) : ZMod b) = -Fu u ((q : ZMod b) - (H + c : ℕ) + u) := fun q hq => by
    have := M.reflect u hu' ((N - q : ℕ) : ZMod b)
    rw [show (u : ZMod b) - H - ((N - q : ℕ) : ZMod b) = (q : ZMod b) - (H + c : ℕ) + u by
      rw [Nat.cast_sub hq, castN]; push_cast; ring] at this
    rw [this, neg_neg]
  rw [e1, r t (by omega), r (i + T) (by omega)]
  simp only [s]
  ring

/-- **Consistency of the hypotheses** on a diagram equal to its turn: the difference and all
profiles vanish.  This has no nonzero data. -/
theorem measured_self {F : Diagram} {N H b c : ℕ} (h : Coequal F F N) (hr : rotate F = F)
    (step : H + 2 * c + 3 ≤ b) (span : c ≤ N ∧ b ∣ N - c) :
    Measured h H b c (fun _ _ => 0) := by
  have z : h.turn.xM = 0 := by
    have key : ∀ (A : Diagram) (hA : IsConnectedSkew A) (hN : SkewGluing.span A = N),
        A = F → cM hA hN = cM h.left h.span_left := by
      intro A hA hN e
      subst e
      rfl
    exact sub_eq_zero.2 (key _ _ _ hr)
  have ez : ∀ i j, SkewExistenceAyb.ent h.turn.xM i j = 0 := fun i j => by
    unfold SkewExistenceAyb.ent
    rw [z]
    split_ifs <;> rfl
  exact ⟨step, span, fun i j _ => ez i j, fun _ _ i _ _ _ _ _ => ez i _,
    fun _ _ _ => by simp, fun _ _ _ _ _ => rfl⟩

end SkewExistenceAyb.TwoWords
