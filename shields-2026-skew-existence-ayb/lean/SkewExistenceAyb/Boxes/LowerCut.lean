/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.Quadratic
import SkewExistenceAyb.Placements.CellRow
import SkewExistenceAyb.Placements.Domains
import SkewExistenceAyb.Wide.CutRemainder
import SkewExistenceAyb.Boxes.CutLevelsPos

/-!
# `eq:cut-difference` on the matrices of the lower comparison

The physical lower comparison of `lem:two-cuts` is a domain of reach `0` whose proper diagonal
repeats a cycle `B`.  This file derives the first identity of `eq:cut-difference` from
`eq:ordered` on it (`cut_identity`), passes to the turned domain, and concludes that the
individual differences vanish at every reach below `b` (`lower_differences_vanish`).

**Not derived here**, and taken as hypotheses on both headings (`LowerInputs`): the agreement of
the terms of positive grade of `eq:padded-arms`, the compensated idempotence identity, and at
`B 0 ≠ 0` the relations on the row phase `c`.  `lem:two-cuts` itself is `TwoCutsStatement`,
**not proved**.

**Differs from the paper's route.**  The turn is used by applying the level argument to
`D x + λ D x'`, where `D'` is the difference of the turned domain and `λ` is generic.
-/

namespace SkewExistenceAyb.Boxes

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements

/-- What is read of a domain of the lower comparison: reach `0`, the derivative depending on the
differentiated value only, span `c` modulo `b`, the proper diagonal `B`, and the measured period
of the lists of grades `0 < v < b`. -/
structure LowerFacts (Bd : Board HField) (b c : ℕ) (B : ZMod b → HField) : Prop where
  zero : Bd.e = 0
  deriv : ∀ a a' d d' k, Bd.X a d = Bd.X a' d' → Bd.deriv a d k = Bd.deriv a' d' k
  span : (Bd.l : ZMod b) = c
  odd : ∀ i, B (c - i) = -B i
  diag : ∀ i, 0 < i → i < Bd.l → (c = 0 → ¬b ∣ i) → Bd.arm 0 i = B i
  arms : ∀ v, 0 < v → v < b → ∀ i, v ≤ i → i + b ≤ Bd.l → (0 < c → v = b - c → ¬b ∣ i) →
    Bd.arm v (i + b) = Bd.arm v i

/-- The difference of the individual entry at `(x, x + T)` and its translate by `b`, on the
positions with both endpoints private; zero elsewhere. -/
noncomputable def cutDiff (Bd : Board HField) (b c T x : ℕ) : HField :=
  if 0 < x ∧ x + b + T < Bd.l ∧ (x : ZMod b) ≠ 0 ∧ (x : ZMod b) + T ≠ c then
    Bd.ent x (x + T : ℕ) - Bd.ent (x + b : ℕ) (x + b + T : ℕ)
  else 0

/-- The terms of positive grade of `eq:padded-arms` agree at the starts `x` and `x + b`. -/
def HigherAgree (Bd : Board HField) (b T x h : ℕ) : Prop :=
  ∑ u ∈ Ico 1 (Bd.l + 1), Bd.armsZ (x : ℕ) T h (x + h) (x + T) u
    = ∑ u ∈ Ico 1 (Bd.l + 1), Bd.armsZ (x + b : ℕ) T h (x + b + h) (x + b + T) u

/-- **The first identity of `eq:cut-difference`**, from `eq:ordered` at the starts `x` and
`x + b`. -/
theorem cut_identity {Bd : Board HField} {b c : ℕ} {B : ZMod b → HField}
    (L : LowerFacts Bd b c B) (cb : c < b) {T x h : ℕ} (Tb : T < b) (x0 : 0 < x)
    (x1 : (x : ZMod b) ≠ 0) (x2 : (x : ZMod b) + T ≠ c) (h0 : 0 < h)
    (hb : h < b ∨ h = b ∧ 0 < T ∧ 0 < c) (fit : x + h + b + T < Bd.l)
    (land : (x : ZMod b) + h ≠ 0) (higher : HigherAgree Bd b T x h) :
    (B ((x : ZMod b) + h) - B h) * cutDiff Bd b c T x
      + (B ((x : ZMod b) + T) + B h) * cutDiff Bd b c T (x + h) = 0 := by
  have b0 : 0 < b := by omega
  have hle : h ≤ b := by
    rcases hb with d | d
    exacts [d.le, d.1.le]
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have ndvd : ∀ i : ℕ, (i : ZMod b) ≠ 0 → ¬b ∣ i := fun i ne d =>
    ne ((ZMod.natCast_eq_zero_iff i b).2 d)
  -- the diagonal values
  have dI : ∀ y : ℕ, y < Bd.l → (y : ZMod b) ≠ 0 → Bd.arm 0 y = B y := fun y yl ne =>
    L.diag y (Nat.pos_of_ne_zero fun e => ne (by rw [e, Nat.cast_zero])) yl fun _ => ndvd y ne
  have dC : ∀ y : ℕ, 0 < y → y < Bd.l → (c = 0 → (y : ZMod b) ≠ 0) →
      Bd.arm 0 (Bd.l - y) = -B y := by
    intro y y0 yl' ne
    have yl := yl'.le
    have e : ((Bd.l - y : ℕ) : ZMod b) = c - y := by rw [Nat.cast_sub yl, L.span]
    rw [L.diag _ (by omega) (by omega) (fun c0 => ndvd _ (by
      rw [e, c0, Nat.cast_zero, zero_sub]
      exact neg_ne_zero.2 (ne c0))), e, L.odd]
  have hne : c = 0 → (h : ZMod b) ≠ 0 := by
    intro c0 z
    have : h < b := by
      rcases hb with d | d
      · exact d
      · omega
    have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff h b).1 z) this
    omega
  have JC : ∀ y : ℕ, (y : ZMod b) + T ≠ c → c = 0 → ((y + T : ℕ) : ZMod b) ≠ 0 := by
    intro y ne c0 z
    refine ne ?_
    rw [c0, Nat.cast_zero, ← Nat.cast_add]
    exact z
  have xb : ((x + b : ℕ) : ZMod b) = x := by rw [Nat.cast_add, self, add_zero]
  -- the differentiated values agree
  have value : Bd.X (x + h) (Bd.l - (x + T)) = Bd.X (x + b + h) (Bd.l - (x + b + T)) := by
    have I0 : ((x + h : ℕ) : ZMod b) ≠ 0 := by rwa [Nat.cast_add]
    have Ib : ((x + b + h : ℕ) : ZMod b) = (x + h : ℕ) := by
      rw [Nat.cast_add, xb, ← Nat.cast_add]
    rcases lt_trichotomy h T with d | d | d
    · rw [Bd.reach _ _ (by rw [L.zero]; omega), Bd.reach _ _ (by rw [L.zero]; omega)]
    · have e : ∀ y : ℕ, y + h ≤ Bd.l → Bd.X (y + h) (Bd.l - (y + T)) = Bd.arm 0 (y + h) := by
        intro y yl
        unfold Board.arm armF
        rw [L.zero, ite_eq_left (by omega : y + h + 0 ≤ Bd.l + 0), d,
          show Bd.l + 0 - 0 - (y + T) = Bd.l - (y + T) by omega]
      rw [e x (by omega), e (x + b) (by omega), dI _ (by omega) I0,
        dI _ (by omega) (Ib.symm ▸ I0), Ib]
    · have vb : h - T < b := by
        rcases hb with e | e
        · omega
        · omega
      have e : ∀ y : ℕ, y + h + T ≤ Bd.l →
          Bd.X (y + h) (Bd.l - (y + T)) = Bd.arm (h - T) (y + h) := by
        intro y yl
        unfold Board.arm armF
        rw [L.zero, ite_eq_left (by omega : y + h + 0 ≤ Bd.l + (h - T)),
          show Bd.l + (h - T) - 0 - (y + h) = Bd.l - (y + T) by omega]
      rw [e x (by omega), e (x + b) (by omega),
        show x + b + h = x + h + b by omega,
        L.arms (h - T) (by omega) vb (x + h) (by omega) (by omega) (fun _ _ => ndvd _ I0)]
  have deriv : Bd.deriv (x + h) (Bd.l - (x + T)) (Bd.l - h)
      = Bd.deriv (x + b + h) (Bd.l - (x + b + T)) (Bd.l - h) :=
    L.deriv _ _ _ _ _ value
  -- the quadratic parts agree
  have quad : quadPart Bd.X (x + h) (Bd.l - (x + T)) (Bd.l - h)
      = quadPart Bd.X (x + b + h) (Bd.l - (x + b + T)) (Bd.l - h) := by
    rcases Nat.eq_zero_or_pos T with T0 | T0
    swap
    · rw [Bd.quadPart_eq_zero (by rw [L.zero]; omega),
        Bd.quadPart_eq_zero (by rw [L.zero]; omega)]
    have q : ∀ y : ℕ, 0 < y → y + h + T < Bd.l → (y : ZMod b) + h ≠ 0 → (y : ZMod b) + T ≠ c →
        quadPart Bd.X (y + h) (Bd.l - (y + T)) (Bd.l - h)
          = -(B ((y : ZMod b) + h) * -B (y : ZMod b) + B ((y : ZMod b) + h) * -B (h : ZMod b)
            + -B (y : ZMod b) * -B (h : ZMod b)) := by
      intro y y0 yl n1 n2
      rw [Bd.quadPart_eq_arms (m := 0) (by rw [L.zero]; omega), sum_range_one, Nat.sub_self, T0,
        Nat.add_zero, dI (y + h) (by omega) (by rwa [Nat.cast_add]),
        dC y (by omega) (by omega) (fun c0 => by
          have := JC y n2 c0
          rwa [T0, Nat.add_zero] at this),
        dC h h0 (by omega) hne, Nat.cast_add]
    rw [q x x0 (by omega) land x2, q (x + b) (by omega) (by omega) (by rwa [xb]) (by rwa [xb]), xb]
  -- `eq:padded-arms` at the two starts
  have expand : ∀ y : ℕ, y + h + T ≤ Bd.l →
      Bd.deriv (y + h) (Bd.l - (y + T)) (Bd.l - h)
        = ∑ u ∈ range (Bd.l + 1), Bd.armsZ (y : ℕ) T h (y + h) (y + T) u
          + quadPart Bd.X (y + h) (Bd.l - (y + T)) (Bd.l - h) := by
    intro y yl
    exact Bd.ordered_armsZ (by rw [L.zero]; push_cast; ring) (by push_cast; ring) (by omega)
      (by omega) h0 (by omega) (by rw [L.zero]; omega)
  have e1 := expand x (by omega)
  have e2 := expand (x + b) (by omega)
  rw [deriv, quad] at e1
  have sums := add_right_cancel (e1.symm.trans e2)
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos _),
    sum_eq_sum_Ico_succ_bot (Nat.succ_pos _), higher] at sums
  have zero := add_right_cancel sums
  -- the term of grade `0`
  have arm0 : ∀ y : ℕ, 0 < y → y + h + T < Bd.l → (y : ZMod b) + h ≠ 0 → (y : ZMod b) + T ≠ c →
      Bd.armsZ (y : ℕ) T h (y + h) (y + T) 0
        = (B ((y : ZMod b) + h) - B h) * Bd.ent y (y + T : ℕ)
          + (B ((y : ZMod b) + T) + B h) * Bd.ent (y + h : ℕ) (y + h + T : ℕ)
          - B ((y : ZMod b) + T) * Bd.ent ((h : ℤ) - T) h
          - B ((y : ZMod b) + h) * Bd.ent ((Bd.l : ℤ) - h) ((Bd.l : ℤ) - h + T) := by
    intro y y0 yl n1 n2
    unfold Board.armsZ
    rw [dI (y + h) (by omega) (by rwa [Nat.cast_add]), dC h h0 (by omega) hne,
      dC (y + T) (by omega) (by omega) (JC y n2), Nat.cast_add, Nat.cast_add]
    rw [L.zero]
    push_cast
    simp only [sub_zero, add_zero, add_right_comm (y : ℤ) (T : ℤ) (h : ℤ)]
    ring
  rw [arm0 x x0 (by omega) land x2,
    arm0 (x + b) (by omega) (by omega) (by rwa [xb]) (by rwa [xb]), xb]
    at zero
  -- read the four entries as differences
  have D1 : cutDiff Bd b c T x = Bd.ent x (x + T : ℕ) - Bd.ent (x + b : ℕ) (x + b + T : ℕ) :=
    ite_eq_left ⟨x0, by omega, x1, x2⟩
  have D2 : (B ((x : ZMod b) + T) + B h) * cutDiff Bd b c T (x + h)
      = (B ((x : ZMod b) + T) + B h)
        * (Bd.ent (x + h : ℕ) (x + h + T : ℕ)
          - Bd.ent (x + b + h : ℕ) (x + b + h + T : ℕ)) := by
    by_cases p : (x : ZMod b) + h + T = c
    · have : B ((x : ZMod b) + T) + B h = 0 := by
        have e : (x : ZMod b) + T = c - h := by linear_combination p
        rw [e, L.odd, neg_add_cancel]
      rw [this, zero_mul, zero_mul]
    congr 1
    rw [cutDiff, ite_eq_left ⟨by omega, by omega, by rwa [Nat.cast_add],
      by rwa [Nat.cast_add]⟩, show x + h + b = x + b + h by omega]
  rw [D1, D2]
  linear_combination zero

/-! ## The turned domain -/

variable {F G : Diagram} {N b c : ℕ} {B : ZMod b → HField}

/-- The turned domain has the same facts, with the cycle `-B`. -/
theorem LowerFacts.turned {h : Coequal F G N}
    {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
    (L : LowerFacts (h.board 0 hreach) b c B) :
    LowerFacts (h.rot.board 0 (reach_rot hreach)) b c (fun i => -B i) := by
  have arm : ∀ v i, (h.rot.board 0 (reach_rot hreach)).arm v i = -(h.board 0 hreach).arm v i := by
    intro v i
    change armF (SkewExistenceAyb.ent h.rot.xM) N 0 v i = -armF (SkewExistenceAyb.ent h.xM) N 0 v i
    unfold armF
    split_ifs
    · rw [h.ent_rot]
    · rw [neg_zero]
  refine
    { zero := rfl
      deriv := fun _ _ _ _ _ e => ?_
      span := L.span
      odd := fun i => by rw [L.odd]
      diag := fun i i0 il c0 => by rw [arm, L.diag i i0 il c0]
      arms := fun v v0 vb i vi il ex => by rw [arm, arm, L.arms v v0 vb i vi il ex] }
  change (∑ n ∈ Ico 1 N, _ * dh n.toPNat' (SkewExistenceAyb.ent h.rot.xM _ _))
    = ∑ n ∈ Ico 1 N, _ * dh n.toPNat' (SkewExistenceAyb.ent h.rot.xM _ _)
  change SkewExistenceAyb.ent h.rot.xM _ _ = SkewExistenceAyb.ent h.rot.xM _ _ at e
  rw [e]

/-- The difference on the turned domain is that of the reflected position. -/
theorem cutDiff_turned {h : Coequal F G N}
    {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0} (b0 : 0 < b)
    (cN : (N : ZMod b) = c) (T x : ℕ) :
    cutDiff (h.rot.board 0 (reach_rot hreach)) b c T x
      = -cutDiff (h.board 0 hreach) b c T (N - b - T - x) := by
  have lN : (h.board 0 hreach).l = N := rfl
  have lN' : (h.rot.board 0 (reach_rot hreach)).l = N := rfl
  have cast : x + b + T < N →
      ((N - b - T - x : ℕ) : ZMod b) = c - T - x := by
    intro d
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega), cN,
      ZMod.natCast_self, sub_zero]
  have ent : ∀ i j : ℕ, i ≤ N → j ≤ N →
      (h.rot.board 0 (reach_rot hreach)).ent i j
        = (h.board 0 hreach).ent ((N - j : ℕ) : ℤ) ((N - i : ℕ) : ℤ) := by
    intro i j iN jN
    rw [ent_board_rot, Nat.cast_sub iN, Nat.cast_sub jN]
  by_cases p : 0 < x ∧ x + b + T < N ∧ (x : ZMod b) ≠ 0 ∧ (x : ZMod b) + T ≠ c
  · obtain ⟨x0, xl, x1, x2⟩ := p
    have q : 0 < N - b - T - x ∧ N - b - T - x + b + T < N ∧
        ((N - b - T - x : ℕ) : ZMod b) ≠ 0 ∧ ((N - b - T - x : ℕ) : ZMod b) + T ≠ c := by
      refine ⟨by omega, by omega, fun e => x2 ?_, fun e => x1 ?_⟩
      · rw [cast xl] at e
        linear_combination -e
      · rw [cast xl] at e
        linear_combination -e
    rw [cutDiff, cutDiff, lN, lN', ite_eq_left ⟨x0, xl, x1, x2⟩, ite_eq_left q,
      ent x (x + T) (by omega) (by omega), ent (x + b) (x + b + T) (by omega) (by omega),
      show N - (x + T) = N - b - T - x + b by omega,
      show N - x = N - b - T - x + b + T by omega,
      show N - (x + b + T) = N - b - T - x by omega,
      show N - (x + b) = N - b - T - x + T by omega]
    ring
  · have q : ¬(0 < N - b - T - x ∧ N - b - T - x + b + T < N ∧
        ((N - b - T - x : ℕ) : ZMod b) ≠ 0 ∧ ((N - b - T - x : ℕ) : ZMod b) + T ≠ c) := by
      rintro ⟨q0, ql, q1, q2⟩
      have xl : x + b + T < N := by omega
      refine p ⟨?_, xl, fun e => q2 ?_, fun e => q1 ?_⟩
      · refine Nat.pos_of_ne_zero fun e => ?_
        omega
      · rw [cast xl, e]; ring
      · rw [cast xl]; linear_combination -e
    rw [cutDiff, cutDiff, lN, lN', ite_eq_right p, ite_eq_right q, neg_zero]

/-! ## The conclusion -/

/-- The inputs on the lower comparison which are **not derived** from the words, at a reach `T`,
on one domain: the terms of positive grade of `eq:padded-arms`, compensated idempotence, and at
`B 0 ≠ 0` the relations on the row phase `c`. -/
structure ReachInputs (Bd : Board HField) (b c T : ℕ) (B : ZMod b → HField) : Prop where
  higher : ∀ x h : ℕ, 0 < x → (x : ZMod b) ≠ 0 → (x : ZMod b) + T ≠ c → 0 < h →
    h < b ∨ h = b ∧ 0 < T ∧ 0 < c → x + h + b + T < Bd.l → (x : ZMod b) + h ≠ 0 →
    HigherAgree Bd b T x h
  diagonal : ∀ x : ℕ, (B x + B ((x : ZMod b) + T)) * cutDiff Bd b c T x = 0
  crow0 : 0 < c → B 0 ≠ 0 → B (-(T : ZMod b)) ≠ 3 * B 0 → ∀ k, c + k * b < Bd.l - b - T →
    cutDiff Bd b c T (c + k * b) = 0
  crow1 : 0 < c → B 0 ≠ 0 → B (-(T : ZMod b)) = 3 * B 0 → ∀ k,
    c + (k + 1) * b < Bd.l - b - T →
    cutDiff Bd b c T (c + (k + 1) * b) = -cutDiff Bd b c T (c + k * b)

/-- **The individual differences vanish** (`lem:two-cuts`, from `eq:cut-difference` to the level
arguments).  On a lower comparison of span `N ≥ 4 b`, and `N ≥ 5 b + c` at `c > 0`, whose two
headings have the inputs at each reach below `b` once the larger reaches vanish. -/
theorem lower_differences_vanish {h : Coequal F G N}
    {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
    (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b) (NL : b ∣ N - c) (cN : c ≤ N)
    (long : if c = 0 then 4 * b ≤ N else 5 * b + c ≤ N) (least : ∀ p, Periodic B p → p = 0)
    (inputs : ∀ T < b,
      (∀ T', T < T' → T' < b → ∀ x, cutDiff (h.board 0 hreach) b c T' x = 0 ∧
        cutDiff (h.rot.board 0 (reach_rot hreach)) b c T' x = 0) →
      ReachInputs (h.board 0 hreach) b c T B ∧
        ReachInputs (h.rot.board 0 (reach_rot hreach)) b c T (fun i => -B i)) :
    ∀ T < b, ∀ x, cutDiff (h.board 0 hreach) b c T x = 0 := by
  have b0 : 0 < b := by omega
  have : NeZero b := ⟨b0.ne'⟩
  have NZ : (N : ZMod b) = c := by
    have := (ZMod.natCast_eq_zero_iff (N - c) b).2 NL
    rwa [Nat.cast_sub cN, sub_eq_zero] at this
  have L' := L.turned
  have both : ∀ d, ∀ T < b, b - T = d → ∀ x, cutDiff (h.board 0 hreach) b c T x = 0 ∧
      cutDiff (h.rot.board 0 (reach_rot hreach)) b c T x = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d IH =>
      intro T Tb hd
      obtain ⟨I, I'⟩ := inputs T Tb fun T' lt T'b => IH (b - T') (by omega) T' T'b rfl
      set R := N - b - T with hR
      set D : ℕ → HField := cutDiff (h.board 0 hreach) b c T with hD
      set D' : ℕ → HField := cutDiff (h.rot.board 0 (reach_rot hreach)) b c T with hD'
      have D'D : ∀ x, D' x = -D (R - x) := fun x => cutDiff_turned b0 NZ T x
      have Dsupp : ∀ x, D x ≠ 0 → 0 < x ∧ x < R ∧ (x : ZMod b) ≠ 0 ∧ (x : ZMod b) + T ≠ c := by
        intro x hx
        simp only [hD, cutDiff] at hx
        split_ifs at hx with p
        swap
        · exact absurd rfl hx
        have l : (h.board 0 hreach).l = N := rfl
        rw [l] at p
        exact ⟨p.1, by omega, p.2.2.1, p.2.2.2⟩
      have D'supp : ∀ x, D' x ≠ 0 → 0 < x ∧ x < R ∧ (x : ZMod b) ≠ 0 ∧ (x : ZMod b) + T ≠ c := by
        intro x hx
        simp only [hD', cutDiff] at hx
        split_ifs at hx with p
        swap
        · exact absurd rfl hx
        have l : (h.rot.board 0 (reach_rot hreach)).l = N := rfl
        rw [l] at p
        exact ⟨p.1, by omega, p.2.2.1, p.2.2.2⟩
      have invol : ∀ x, D x ≠ 0 → D' (R - x) = -D x := by
        intro x hx
        have := (Dsupp x hx).2.1
        rw [D'D, show R - (R - x) = x by omega]
      -- a generic combination of the two differences
      obtain ⟨lam, lam1, lam2, lam3⟩ : ∃ lam : HField, lam ≠ 1 ∧ lam ≠ -1 ∧
          ∀ x < R, D x ≠ 0 → lam ≠ -D' x / D x := by
        classical
        obtain ⟨lam, hl⟩ := Infinite.exists_notMem_finset
          (insert 1 (insert (-1) ((range R).image fun x => -D' x / D x)))
        rw [mem_insert, mem_insert, not_or, not_or] at hl
        exact ⟨lam, hl.1, hl.2.1, fun x xR _ e =>
          hl.2.2 (mem_image.2 ⟨x, mem_range.2 xR, e.symm⟩)⟩
      set E : ℕ → HField := fun x => D x + lam * D' x with hE
      have Esupp : ∀ x, E x ≠ 0 → 0 < x ∧ x < R ∧ (x : ZMod b) ≠ 0 ∧ (x : ZMod b) + T ≠ c := by
        intro x hx
        by_cases d1 : D x = 0
        · refine D'supp x fun d2 => hx ?_
          simp only [hE, d1, d2, mul_zero, add_zero]
        · exact Dsupp x d1
      have ER : ∀ x, x < R → E (R - x) = -(D' x + lam * D x) := by
        intro x xR
        have e1 : D (R - x) = -D' x := by rw [D'D, neg_neg]
        have e2 : D' (R - x) = -D x := by rw [D'D, show R - (R - x) = x by omega]
        simp only [hE, e1, e2]
        ring
      have Eturn : ∀ x, E x ≠ 0 → E (R - x) ≠ 0 := by
        intro x hx
        have xR := (Esupp x hx).2.1
        rw [ER x xR, neg_ne_zero]
        intro e
        by_cases d1 : D x = 0
        · rw [d1, mul_zero, add_zero] at e
          exact hx (by simp only [hE, d1, e, mul_zero, add_zero])
        · refine lam3 x xR d1 ?_
          rw [eq_div_iff d1]
          linear_combination e
      have Ediag : ∀ x : ℕ, (B x + B ((x : ZMod b) + T)) * E x = 0 := by
        intro x
        have a := I.diagonal x
        have a' := I'.diagonal x
        simp only [hE]
        linear_combination a - lam * a'
      have Estep : ∀ x h' : ℕ, 0 < x → (x : ZMod b) ≠ 0 → (x : ZMod b) + T ≠ c → 0 < h' →
          h' < b ∨ h' = b ∧ 0 < T ∧ 0 < c → x + h' < R → (x : ZMod b) + h' ≠ 0 →
          (B ((x : ZMod b) + h') - B h') * E x + (B ((x : ZMod b) + T) + B h') * E (x + h')
            = 0 := by
        intro x h' x0 x1 x2 h0 hb fit land
        have l : (h.board 0 hreach).l = N := rfl
        have l' : (h.rot.board 0 (reach_rot hreach)).l = N := rfl
        have a := cut_identity L cb Tb x0 x1 x2 h0 hb (by rw [l]; omega) land
          (I.higher x h' x0 x1 x2 h0 hb (by rw [l]; omega) land)
        have a' := cut_identity L' cb Tb x0 x1 x2 h0 hb (by rw [l']; omega) land
          (I'.higher x h' x0 x1 x2 h0 hb (by rw [l']; omega) land)
        simp only [hE, hD, hD']
        linear_combination a - lam * a'
      have Ezero : ∀ x, E x = 0 := by
        have Rc : (R : ZMod b) = c - T := by
          have : b + T ≤ N := by
            split_ifs at long <;> omega
          rw [hR, show N - b - T = N - (b + T) by omega, Nat.cast_sub this, NZ, Nat.cast_add,
            ZMod.natCast_self, zero_add]
        by_cases c0 : c = 0
        · rw [ite_eq_left c0] at long
          refine cut_differences_vanish (b := b) (T := T) (R := R) (B := B) (D := E)
            { least := least
              odd := fun i => ?_
              long := by omega
              turnR := by rw [Rc, c0, Nat.cast_zero, zero_sub]
              support := fun x hx => ?_
              turn := Eturn
              diagonal := Ediag
              step := fun x h' x0 x1 x2 h0 hb fit land => ?_ }
          · have := L.odd i
            rwa [c0, Nat.cast_zero, zero_sub] at this
          · obtain ⟨a1, a2, a3, a4⟩ := Esupp x hx
            rw [c0, Nat.cast_zero] at a4
            exact ⟨a1, a2, a3, a4⟩
          · exact Estep x h' x0 x1 (by rwa [c0, Nat.cast_zero]) h0 (Or.inl hb) fit land
        rw [ite_eq_right c0] at long
        have cpos : 0 < c := Nat.pos_of_ne_zero c0
        have cz : (c : ZMod b) ≠ 0 := fun e =>
          c0 (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff c b).1 e) cb)
        by_cases B0 : B 0 = 0
        · have W : Wide.RemainderCutData b c T R B E :=
            { least := least
              refl := L.odd
              blank := B0
              phase := cz
              long := by omega
              turnR := Rc
              support := Esupp
              turn := Eturn
              diagonal := Ediag
              step := fun x h' x0 x1 x2 h0 hle hT fit land => by
                refine Estep x h' x0 x1 x2 h0 ?_ fit land
                rcases hle.lt_or_eq with d | d
                exacts [Or.inl d, Or.inr ⟨d, hT d, cpos⟩] }
          exact fun x => W.vanish x
        have P : PosCutData b c T R B E :=
          { c_pos := cpos
            c_lt := cb
            T_lt := Tb
            least := least
            odd := L.odd
            long := by omega
            turnR := Rc
            support := Esupp
            turn := Eturn
            diagonal := Ediag
            step := fun x h' x0 x1 x2 h0 hb fit land => by
              refine Estep x h' x0 x1 x2 h0 ?_ fit land
              rcases hb with d | d
              exacts [Or.inl d, Or.inr ⟨d.1, d.2, cpos⟩] }
        have B0' : -B (0 : ZMod b) ≠ 0 := neg_ne_zero.2 B0
        have iff3 : -B (-(T : ZMod b)) = 3 * -B 0 ↔ B (-(T : ZMod b)) = 3 * B 0 := by
          rw [mul_neg, neg_inj]
        refine cut_differences_vanish_ne P B0 (fun alt k hk => ?_) (fun alt k hk => ?_)
        · have a : D (c + k * b) = 0 := I.crow0 cpos B0 alt k hk
          have a' : D' (c + k * b) = 0 := I'.crow0 cpos B0' (fun e => alt (iff3.1 e)) k hk
          simp only [hE, a, a', mul_zero, add_zero]
        · have a : D (c + (k + 1) * b) = -D (c + k * b) := I.crow1 cpos B0 alt k hk
          have a' : D' (c + (k + 1) * b) = -D' (c + k * b) :=
            I'.crow1 cpos B0' (iff3.2 alt) k hk
          simp only [hE, a, a']
          ring
      -- recover the two differences
      have Dzero : ∀ x, D x = 0 := by
        intro x
        by_contra d1
        have xR := (Dsupp x d1).2.1
        have a := Ezero x
        have a' := Ezero (R - x)
        rw [ER x xR, neg_eq_zero] at a'
        simp only [hE] at a
        have : (1 - lam * lam) * D x = 0 := by linear_combination a - lam * a'
        rcases mul_eq_zero.1 this with z | z
        · have : (lam - 1) * (lam + 1) = 0 := by linear_combination -z
          rcases mul_eq_zero.1 this with w | w
          · exact lam1 (sub_eq_zero.1 w)
          · exact lam2 (eq_neg_of_add_eq_zero_left w)
        · exact d1 z
      intro x
      refine ⟨Dzero x, ?_⟩
      rw [D'D, Dzero, neg_zero]
  exact fun T Tb x => (both (b - T) T Tb rfl x).1

/-! ## The statement of the lemma -/

/-- **`lem:two-cuts`**, **not proved** here.  On a lower comparison `Y` of the first word `F` whose
proper diagonal is the repetition of a nonzero cycle `B` of least period `b`, odd about `c`, with
the lists of grades below `b` of period `b`, and with a cut of `F` before `A` and after `C`, the
first word has a proper chart of period `b`, if `N ≥ 5 b + c`, and `N ≥ 4 b` at `c = 0`. -/
def TwoCutsStatement : Prop :=
  ∀ (F G : Diagram) (N b c A C : ℕ) (h : Coequal F G N)
    (hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0) (B : ZMod b → HField),
    c < b → c ≤ N → b ∣ N - c → (if c = 0 then 4 * b ≤ N else 5 * b ≤ N - c) →
    B ≠ 0 → (∀ p, Periodic B p → p = 0) → LowerFacts (h.board 0 hreach) b c B →
    b ≤ A → A ≤ N - b → b ∣ A → b ≤ C → C ≤ N - b → b ∣ N - C →
    heightB F (A - 1) = 1 → heightB F C = 1 →
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = b

end SkewExistenceAyb.Boxes
