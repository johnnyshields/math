/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.LowReach

/-!
# The leaf term from the period of the high arms

`lem:two-offsets`, natural heads.  At a reach `1 ≤ T ≤ c` the one term of `eq:shifted-upper` with
grade at least `b` sits at the grade `u = b + c - T`.  By skewness its multiplier is the difference
of the grade-`u` arm between two private rows that differ by a multiple of `b`.

* `ArmPeriodic`: the arms of grades `b ≤ u < b + c` have period `b` on private rows.
* `leafTerm_of_armPeriodic`: `LeafTerm` follows.
* `leafTerm_of_no_leaf`, `leafTerm_of_shortItems`: `LeafTerm` when no entry of reach `b + c`
  occurs.
* `natural_compared_all_of_armPeriodic`: the comparisons of every positive reach from the period of
  the arms on the two domains.

`ArmPeriodic` is not among the measurements `eq:shorter-lists`, which stop below grade `b`; it is
taken as a hypothesis.
-/

namespace SkewExistenceAyb.LeafArms

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Induction
  SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements SkewGluing SkewRestorationClock
  SkewRestorationClock.Words

variable {d b N H h c : ℕ}

/-- **The arms of grades `b ≤ u < b + c` have period `b`** between two private rows `i`, `i + b`
of the range `u - h < i ≤ N - h - b`. -/
def ArmPeriodic (b : ℕ) (B : Board HField) (N h c : ℕ) : Prop :=
  ∀ u, b ≤ u → u < b + c → ∀ i, u < i + h → i + h + b ≤ N → ¬b ∣ i →
    B.arm u (i + b) = B.arm u i

/-- The period through several steps. -/
theorem arm_add_mul {B : Board HField} (P : ArmPeriodic b B N h c) {u i : ℕ} (bu : b ≤ u)
    (uc : u < b + c) (low : u < i + h) (off : ¬b ∣ i) (k : ℕ) (top : i + b * k + h ≤ N) :
    B.arm u (i + b * k) = B.arm u i := by
  induction k with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ k IH =>
    have e : i + b * (k + 1) = i + b * k + b := by rw [Nat.mul_succ, Nat.add_assoc]
    rw [e] at top ⊢
    rw [P u bu uc (i + b * k) (by omega) (by omega)
      (fun d' => off ((Nat.dvd_add_left (dvd_mul_right b k)).1 d')), IH (by omega)]

/-- **The leaf term from the period of the arms**: both multipliers vanish. -/
theorem leafTerm_of_armPeriodic [NeZero b] {B : Board HField} {F : ℕ → ZMod b → HField}
    {C : ℕ → ℕ → HField} (D : ListDomain B F N h c C) (h0 : 0 < h) (hb : h < b) (cb : c < b)
    (P : ArmPeriodic b B N h c) : LeafTerm b B N h c C := by
  intro T T0 Tc y y' wy wy' same yc r priv
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have s1 : -(h : ℤ) < shift h r := by unfold shift; omega
  have s2 : (h : ℤ) + shift h r ≤ b := by
    have := ZMod.val_lt (r + ((h - 1 : ℕ) : ZMod b))
    unfold shift; omega
  set t := ((h : ℤ) + shift h r).toNat with ht
  have tc : (t : ℤ) = h + shift h r := by omega
  have tb : t ≤ b := by omega
  have t0 : 0 < t := by omega
  have zero : ∀ v : ℕ, InWindow N b T v → (v : ZMod b) = y →
      B.arm (b + c - T) ((v : ℤ) + shift h r).toNat + B.arm (b + c - T) (N - t) = 0 := by
    intro v wv vy
    have wv1 := wv.1
    have wv2 := wv.2
    set u := b + c - T with hu
    set I := ((v : ℤ) + shift h r).toNat with hI
    have Ic : (I : ℤ) = v + shift h r := by omega
    -- the grade lies on the class of the start
    have uv : u ≤ v := by
      have e : (v : ZMod b) = ((c - T : ℕ) : ZMod b) := by
        rw [Nat.cast_sub Tc, vy]
        linear_combination yc
      have m := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
      rw [Nat.mod_eq_of_lt (show c - T < b by omega)] at m
      have := Nat.div_add_mod v b
      have : b * 1 ≤ b * (v / b) := Nat.mul_le_mul_left b (Nat.div_pos wv1 b0)
      omega
    have dv : b ∣ v - u := by
      refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
      have eu : (u : ZMod b) = ((c - T : ℕ) : ZMod b) := by
        rw [show u = b + (c - T) by omega, Nat.cast_add, ZMod.natCast_self, zero_add]
      rw [Nat.cast_sub uv, eu, Nat.cast_sub Tc, vy]
      linear_combination yc
    obtain ⟨k, hk⟩ := dv
    set j := u + t - h with hj
    have Ij : I = j + b * k := by omega
    have offI : ¬b ∣ I := fun d' => priv (by
      have e := (ZMod.natCast_eq_zero_iff _ _).2 d'
      have c' := congrArg (Int.cast : ℤ → ZMod b) Ic
      push_cast at c'
      rwa [c', cast_shift h0, vy] at e)
    have offj : ¬b ∣ j := fun d' => offI (by rw [Ij]; exact d'.add (dvd_mul_right b k))
    have sk : B.arm u (N - t) = -B.arm u j :=
      B.arm_skew (by rw [D.e_eq, D.l_eq]; omega)
    rw [sk, Ij, arm_add_mul P (by omega) (by omega) (by omega) offj k (by omega), add_neg_cancel]
  rw [zero y wy rfl, zero y' wy' same.symm, zero_mul, zero_mul]

/-- With no entry of reach `b + c` both sides of the leaf term vanish. -/
theorem leafTerm_of_no_leaf {B : Board HField} {C : ℕ → ℕ → HField}
    (none : ∀ z, C (b + c) z = 0) : LeafTerm b B N h c C := by
  intro T _ _ y y' _ _ _ _ r _
  rw [none, none, mul_zero, mul_zero]

/-- The leaf term of a word with no proper item wider than `b + c - 1`. -/
theorem leafTerm_of_shortItems {A : Diagram} (hA : IsConnectedSkew A)
    (hN : SkewGluing.span A = N) (c0 : 0 < c) (short : ShortItems A (b + c - 1))
    (B : Board HField) : LeafTerm b B N h c (entryAt hA hN) :=
  leafTerm_of_no_leaf fun z => large_of_shortItems hA hN short (b + c) z (by omega)

/-- **Every positive reach is compared at `d`** (`lem:two-offsets`, natural heads), when the arms
of grades `b ≤ u < b + c` have period `b` on the two domains. -/
theorem natural_compared_all_of_armPeriodic {F G : Diagram} {Q : ℕ} [NeZero d] [NeZero b]
    (h : Coequal F G N) {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (H₁ : NaturalHead F N Q c b) (H₂ : NaturalHead (rotate F) N Q c b) (bQ : b ≤ Q)
    (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N) (short : ShortItems F (b + c))
    (Gr : OffsetGrowth Fu H d b)
    (P : ArmPeriodic b (h.turn.board (H + c) S.reach) N (H + c) c)
    (PT : ArmPeriodic b (h.turn.rot.board (H + c) (Placements.reach_rot S.reach)) N (H + c) c) :
    ∀ T, 0 < T → PairCompared S.dvd N c (entryAt h.left h.span_left) T ∧
      PairCompared S.dvd N c (entryAt (isConnectedSkew_rotate h.left) h.span_leftT) T := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have db : d ≤ b := Nat.le_of_dvd b0 S.dvd
  have c0 := S.width
  have step := S.step
  obtain ⟨D, Dr⟩ := natural_domains h S
  exact natural_compared_all h S H₁ H₂ bQ dvd room short Gr
    (leafTerm_of_armPeriodic D (by omega) (by omega) (by omega) P)
    (leafTerm_of_armPeriodic Dr (by omega) (by omega) (by omega) PT)

end SkewExistenceAyb.LeafArms
