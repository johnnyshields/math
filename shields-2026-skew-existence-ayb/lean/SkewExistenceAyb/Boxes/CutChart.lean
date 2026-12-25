/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.CutClosing
import SkewExistenceAyb.Boxes.CutRanks
import SkewExistenceAyb.Induction.Heights
import SkewRestorationClock.Words.PropTwoSlots

/-!
# The chart of `lem:two-cuts`

The diagonal of `eq:free-closing` (`closing_diag`), the cuts between heads and slabs
(`closing_cut`), the comparison of each weak head with the first one by the flag ranks
(`head_le`), and the chart at the period `b` by `lem:two-positions`
(`two_cuts_of_largeZero`).

`two_cuts_of_largeZero` is `lem:two-cuts` with three further hypotheses: `LargeZero`, and
`ColumnsFree` on the comparison and on its turn.  All three hold when every `b` consecutive
positions contain a cut (`two_cuts_of_cuts`).

**Differs from the paper's route.**  No rank equality of a flag is carried from a head to the
next one: each head is compared with the first and, on the turn, with the last, and the number of
descents is read from the populations of the two end heads.  The last term of the identity of
idempotence is zero by the cut after `C`, without heat annihilation at `(c, 0)`.
-/

namespace SkewExistenceAyb.Boxes

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements

variable {F G : Diagram} {N b c A C : ℕ} {B : ZMod b → HField}

/-- The hypotheses of `lem:two-cuts` on one heading, with `LargeZero` and `ColumnsFree`. -/
structure Heading (h : Coequal F G N)
    (hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0) (b c A C : ℕ)
    (B : ZMod b → HField) : Prop where
  facts : LowerFacts (h.board 0 hreach) b c B
  cb : c < b
  dvd : b ∣ N - c
  cN : c ≤ N
  long : if c = 0 then 4 * b ≤ N else 5 * b + c ≤ N
  least : ∀ p, Periodic B p → p = 0
  bA : b ≤ A
  AN : A ≤ N - b
  bdA : b ∣ A
  bC : b ≤ C
  CN : C ≤ N - b
  bdC : b ∣ N - C
  cutA : heightB F (A - 1) = 1
  cutC : heightB F C = 1
  large : LargeZero (h.board 0 hreach) b c
  free : ColumnsFree (h.board 0 hreach) b c

namespace Heading

variable {h : Coequal F G N} {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
variable (H : Heading h hreach b c A C B)
include H

theorem b_pos : 0 < b := by have := H.cb; omega

theorem cuts : BoardCuts (h.board 0 hreach) b A C :=
  boardCuts H.bA H.AN H.bdA H.bC H.CN H.bdC H.b_pos H.cutA H.cutC

theorem diff : ∀ T < b, ∀ x, cutDiff (h.board 0 hreach) b c T x = 0 :=
  lower_differences_vanish_of_reach H.facts H.cb H.dvd H.cN H.long H.least H.bA H.AN H.bdA H.bC
    H.CN H.bdC H.cutA H.cutC H.large

theorem closed : ∀ T, 0 < T → T < b → T ≠ c → Closed (h.board 0 hreach) b c T :=
  free_closing_of_reach H.facts H.cb H.dvd H.cN H.long H.least H.bA H.AN H.bdA H.bC H.CN H.bdC
    H.cutA H.cutC H.large H.free

theorem above : Above (h.board 0 hreach) b c 0 := fun T _ Tb x => H.diff T Tb x

/-- A private interval of reach below `b` translates by the period. -/
theorem translate {T : ℕ} (Tb : T < b) {x : ℕ} (x0 : 0 < x) (x1 : (x : ZMod b) ≠ 0)
    (x2 : (x : ZMod b) + T ≠ c) (k : ℕ) (fit : x + k * b + T < N) :
    (h.board 0 hreach).ent x (x + T : ℕ)
      = (h.board 0 hreach).ent (x + k * b : ℕ) (x + k * b + T : ℕ) := by
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (k + 1) * b = k * b + b := by rw [Nat.add_mul, one_mul]
    rw [ih (by omega)]
    have cz : ((x + k * b : ℕ) : ZMod b) = x := by
      rw [Nat.cast_add, Nat.cast_mul, self, mul_zero, add_zero]
    have d := H.diff T Tb (x + k * b)
    have l : (h.board 0 hreach).l = N := rfl
    rw [cutDiff, ite_eq_left ⟨by omega, by rw [l]; omega, by rwa [cz], by rwa [cz]⟩,
      sub_eq_zero] at d
    rw [d, show x + (k + 1) * b = x + k * b + b by omega, Nat.cast_add (x + k * b) b]

/-- An interval of reach below `b` which starts off the grid and contains a closing position
vanishes. -/
theorem crossing {T x i : ℕ} (T0 : 0 < T) (Tb : T < b) (x0 : 0 < x) (x1 : (x : ZMod b) ≠ 0)
    (x2 : (x : ZMod b) + T ≠ c) (lo : x ≤ i * b + c) (hi : i * b + c < x + T)
    (fit : x + T ≤ N) (_ : i * b + c < N) :
    (h.board 0 hreach).ent x (x + T : ℕ) = 0 := by
  have b0 := H.b_pos
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have l : (h.board 0 hreach).l = N := rfl
  have K := H.cuts
  have CN := H.CN
  have bC := H.bC
  have cb := H.cb
  obtain ⟨q, hq⟩ := H.bdC
  obtain ⟨p, hp⟩ := H.dvd
  have cN := H.cN
  have eN : N = p * b + c := by rw [mul_comm]; omega
  have eC : C + q * b = N := by rw [mul_comm]; omega
  have Cc : C = (p - q) * b + c := by
    have qp : q ≤ p := by
      by_contra n
      have : (p + 1) * b ≤ q * b := Nat.mul_le_mul_right b (by omega)
      rw [Nat.add_mul, one_mul] at this
      omega
    have : (p - q) * b + q * b = p * b := by rw [← Nat.add_mul, Nat.sub_add_cancel qp]
    omega
  have shift : ∀ (s : ℤ) (k : ℕ), (s : ZMod b) = x → 0 < s + T → s + (k * b : ℕ) ≤ N →
      (h.board 0 hreach).ent (s + (k * b : ℕ)) (s + (k * b : ℕ) + T)
        = (h.board 0 hreach).ent s (s + T) := by
    intro s k sx pos start
    have sx' : (s : ZMod b) = (x : ℕ) := sx
    exact ent_shift K H.facts cb H.above T0 Tb (sx'.symm ▸ x1) (sx'.symm ▸ x2) pos k
      (by rw [l]; exact start)
  have zero : ∀ s : ℤ, s ≤ C → (C : ℤ) < s + T → (h.board 0 hreach).ent s (s + T) = 0 := by
    intro s s1 s2
    rcases lt_or_ge s 0 with n | n
    · exact ent_neg n
    obtain ⟨z, hz⟩ : ∃ z : ℕ, (z : ℤ) = s := ⟨s.toNat, by omega⟩
    rw [← hz, show (z : ℤ) + T = ((z + T : ℕ) : ℤ) by omega]
    exact K.zC z (z + T) (by omega) (by omega) (by rw [l]; omega)
  rw [show ((x + T : ℕ) : ℤ) = (x : ℤ) + T by omega]
  rcases le_total (p - q) i with le | le
  · have ek : (i - (p - q)) * b + (p - q) * b = i * b := by
      rw [← Nat.add_mul, Nat.sub_add_cancel le]
    set k := i - (p - q) with hk
    obtain ⟨s, hs⟩ : ∃ s : ℤ, s + (k * b : ℕ) = x := ⟨(x : ℤ) - (k * b : ℕ), by omega⟩
    have sx : (s : ZMod b) = x := by
      have z : (((k * b : ℕ) : ℤ) : ZMod b) = 0 := by
        rw [Int.cast_natCast, Nat.cast_mul, self, mul_zero]
      have := congrArg (fun t : ℤ => (t : ZMod b)) hs
      simp only [Int.cast_add, z, add_zero, Int.cast_natCast] at this
      exact this
    rw [← hs, shift s k sx (by omega) (by omega)]
    exact zero s (by omega) (by omega)
  · have ek : ((p - q) - i) * b + i * b = (p - q) * b := by
      rw [← Nat.add_mul, Nat.sub_add_cancel le]
    set k := (p - q) - i with hk
    rw [← shift x k (by rw [Int.cast_natCast]) (by omega) (by omega)]
    exact zero _ (by omega) (by omega)

/-- **The diagonal of `eq:free-closing`**: the diagonal entry at a closing column is that of the
column `c`. -/
theorem closing_diag (c0 : 0 < c) {i : ℕ} (fit : i * b + c + b ≤ N) :
    (h.board 0 hreach).ent (i * b + c : ℕ) (i * b + c : ℕ)
      = (h.board 0 hreach).ent (c : ℕ) (c : ℕ) := by
  have b0 := H.b_pos
  have cb := H.cb
  have cN := H.cN
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have L := H.facts
  have K := H.cuts
  have l : (h.board 0 hreach).l = N := rfl
  have lc : (N : ZMod b) = c := L.span
  have N5 : 5 * b + c ≤ N := by
    have := H.long
    rwa [ite_eq_right c0.ne'] at this
  set Bd := h.board 0 hreach with hBd
  set J := i * b + c with hJ
  have Jz : (J : ZMod b) = c := by
    rw [hJ, Nat.cast_add, Nat.cast_mul, self, mul_zero, zero_add]
  have cz : (c : ZMod b) ≠ 0 := zmod_ne_zero_of_lt c0 cb
  have nd : ∀ n : ℕ, (n : ZMod b) ≠ 0 → ¬b ∣ n := fun n ne d =>
    ne ((ZMod.natCast_eq_zero_iff n b).2 d)
  have Bc : B (c : ZMod b) = -B 0 := by
    have := L.odd 0
    rwa [sub_zero] at this
  have armc : ∀ n : ℕ, 0 < n → n < N → (n : ZMod b) = c → Bd.arm 0 n = -B 0 := by
    intro n n0 nN e
    rw [L.diag n n0 (by rw [l]; exact nN) (fun z => absurd z c0.ne'), e, Bc]
  by_cases B0 : B 0 = 0
  swap
  · -- `B c ≠ 0`: compensated idempotence at the two closings
    have right : ∀ j : ℕ, (j : ZMod b) = c → 0 < j → j + b ≤ N → ∀ s, 0 < s →
        Bd.ent j (j + s : ℕ) = 0 := by
      intro j jz j0 jN s s0
      have j1 : (j : ZMod b) ≠ 0 := jz.symm ▸ cz
      rcases lt_or_ge s b with sb | sb
      swap
      · rcases lt_or_ge N (j + s) with p | p
        · exact ent_past (by rw [l]; exact_mod_cast p)
        exact H.large j s sb p (Or.inl j1)
      have j2 : (j : ZMod b) + s ≠ c := by
        rw [jz]
        intro e
        exact zmod_ne_zero_of_lt s0 sb (add_left_cancel (e.trans (add_zero _).symm))
      have jc : c ≤ j := by
        by_contra n
        have := (ZMod.natCast_eq_natCast_iff j c b).1 jz
        exact n (le_of_eq (Nat.ModEq.eq_of_lt_of_lt this (by omega) cb).symm)
      have d : b ∣ j - c := by
        refine (ZMod.natCast_eq_zero_iff _ b).1 ?_
        rw [Nat.cast_sub jc, jz, sub_self]
      obtain ⟨k, hk⟩ := d
      have ej : j = k * b + c := by rw [mul_comm]; omega
      exact H.crossing (i := k) s0 sb j0 j1 j2 (by omega) (by omega) (by omega) (by omega)
    have left : ∀ s, 0 < s → mulL h hreach s J * Bd.ent ((J : ℤ) - s) J
        = mulL h hreach s c * Bd.ent ((c : ℤ) - s) c := by
      intro s s0
      rcases lt_or_ge s b with sb | sb
      swap
      · have a : Bd.ent ((J : ℤ) - s) J = 0 := by
          have := H.free i s (by rw [l]; omega) sb
          rwa [← hBd, ← hJ] at this
        rw [a, ent_neg (by omega : (c : ℤ) - s < 0), mul_zero, mul_zero]
      by_cases sc : s = c
      · have z : ∀ y : ℕ, y < N → c ≤ y → ((y - c : ℕ) : ZMod b) = 0 → mulL h hreach c y = 0 := by
          intro y yN cy ph
          obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff (y - c) b).1 ph
          have ey : y = c + k * b := by rw [mul_comm]; omega
          refine Eq.trans (sum_congr rfl fun u hu => ?_) (mulL_self (h := h) (hreach := hreach)
            (x := c) (by omega))
          rw [mem_range] at hu
          rw [← hBd]
          congr 1
          rcases Nat.eq_zero_or_pos u with u0 | u0
          · rw [u0, armc y (by omega) yN (by
                rw [ey, Nat.cast_add, Nat.cast_mul, self, mul_zero, add_zero]),
              armc c c0 (by omega) rfl]
          rw [ey]
          exact arm_period L u0 (by omega) (by omega) (fun _ _ => nd _ cz) k (by rw [l]; omega)
        rw [sc, z J (by omega) (by omega) (by
              rw [show J - c = i * b by omega, Nat.cast_mul, self, mul_zero]),
          z c (by omega) le_rfl (by rw [Nat.sub_self, Nat.cast_zero]), zero_mul, zero_mul]
      have e : Bd.ent ((J : ℤ) - s) J = Bd.ent ((c : ℤ) - s) c := by
        have := H.closed s s0 sb sc i (by rw [l]; omega)
        rwa [← hBd, ← hJ] at this
      rw [e]
      rcases lt_or_ge c s with p | p
      · rw [ent_neg (by omega : (c : ℤ) - s < 0), mul_zero, mul_zero]
      congr 1
      refine sum_congr rfl fun u hu => ?_
      rw [mem_range] at hu
      rw [← hBd]
      congr 1
      rcases Nat.eq_zero_or_pos u with u0 | u0
      · rw [u0, armc J (by omega) (by omega) Jz, armc c c0 (by omega) rfl]
      rw [show J = c + i * b by omega]
      exact arm_period L u0 (by omega) (by omega) (fun _ _ => nd _ cz) i (by rw [l]; omega)
    have e1 := idempotence_entry (h := h) (hreach := hreach) (T := 0) (x := J) (by omega)
    have e2 := idempotence_entry (h := h) (hreach := hreach) (T := 0) (x := c) (by omega)
    rw [← hBd, ite_eq_left rfl] at e1 e2
    simp only [Nat.add_zero] at e1 e2
    have rsum : ∀ j : ℕ, (j : ZMod b) = c → 0 < j → j + b ≤ N →
        ∑ s ∈ range (N + 1), mulR h hreach s j * Bd.ent j (j + s : ℕ)
          = mulR h hreach 0 j * Bd.ent j j := by
      intro j jz j0 jN
      rw [sum_eq_single 0]
      · rw [Nat.add_zero]
      · intro s _ ne
        rw [right j jz j0 jN s (Nat.pos_of_ne_zero ne), mul_zero]
      · exact fun n => absurd (mem_range.2 (Nat.succ_pos _)) n
    rw [rsum J Jz (by omega) (by omega), sum_range_succ' (fun s => mulL h hreach s J
      * Bd.ent ((J : ℤ) - s) J)] at e1
    rw [rsum c rfl c0 (by omega), sum_range_succ' (fun s => mulL h hreach s c
      * Bd.ent ((c : ℤ) - s) c)] at e2
    rw [sum_congr rfl fun s _ => left (s + 1) (Nat.succ_pos s)] at e1
    have m0 : ∀ y : ℕ, mulL h hreach 0 y = Bd.arm 0 y ∧ mulR h hreach 0 y = Bd.arm 0 y := by
      intro y
      simp [mulL, mulR, compW_zero, hBd]
    rw [(m0 J).1, (m0 J).2, armc J (by omega) (by omega) Jz] at e1
    rw [(m0 c).1, (m0 c).2, armc c c0 (by omega) rfl] at e2
    simp only [Nat.cast_zero, sub_zero] at e1 e2
    have E := e1.trans e2.symm
    have z : (2 * B 0) * (Bd.ent J J - Bd.ent c c) = 0 := by linear_combination E
    rcases mul_eq_zero.1 z with w | w
    · exact absurd w (mul_ne_zero two_ne_zero B0)
    · exact sub_eq_zero.1 w
  -- `B c = 0`: the free closing at `T = 0`
  by_contra diff
  rw [← sub_eq_zero] at diff
  have i0 : 0 < i := by
    refine Nat.pos_of_ne_zero fun e => diff ?_
    rw [show J = c by rw [hJ, e, zero_mul, zero_add], sub_self]
  have bJ : b ≤ i * b := Nat.le_mul_of_pos_left b i0
  have diagt : ∀ z : ℕ, 0 < z → (z : ZMod b) ≠ 0 → (z : ZMod b) ≠ c → ∀ k, z + k * b < N →
      Bd.ent z z = Bd.ent (z + k * b : ℕ) (z + k * b : ℕ) := by
    intro z z0 z1 z2 k fit
    have := H.translate (T := 0) b0 z0 z1 (by simpa using z2) k (by omega)
    simpa only [Nat.add_zero] using this
  have IH : ∀ T', 0 < T' → T' < b → T' ≠ c → Closed Bd b c T' := H.closed
  have step : ∀ t, 0 < t → t < b → (c : ZMod b) + t ≠ 0 → B ((c : ZMod b) + t) = B t := by
    intro t t0 tb priv
    have ct : c + t ≠ b := fun e => priv (by rw [← Nat.cast_add, e, self])
    have priv' : (c : ZMod b) - (0 : ℕ) + t ≠ 0 := by simpa using priv
    have higher : ∀ u ∈ range Bd.l, closeTerm Bd 0 t J (u + 1) = closeTerm Bd 0 t c (u + 1) := by
      intro u hu
      rw [mem_range] at hu
      exact close_higher L K cb H.large H.free H.above H.long b0 (Ne.symm c0.ne') IH t0 tb.le
        (fun _ => tb) (fun _ => tb) priv' (by rw [l]; omega) (Nat.succ_pos u) (by omega)
    have expand : ∀ n J' : ℕ, n = J' + t → n ≤ N → J' ≤ N →
        Bd.deriv n (N - J') (N - t)
          = ∑ u ∈ range (N + 1), closeTerm Bd 0 t J' u
            + quadPart Bd.X n (N - J') (N - t) := by
      intro n J' e nl Jl
      have o := Bd.ordered_armsZ (x := (J' : ℤ)) (T := 0) (t := t) (I := n) (J := J') (U := N + 1)
        (by rw [L.zero]; push_cast; omega) (by ring) (by rw [l]; exact nl)
        (by rw [l]; exact Jl) t0 (by rw [l]; omega) (by rw [L.zero, l]; omega)
      rw [l] at o
      rw [o]
      congr 1
      refine sum_congr rfl fun u _ => ?_
      have en : ((J' : ℤ) - (0 : ℕ) + t).toNat = n := by omega
      unfold Board.armsZ closeTerm
      rw [L.zero, en]
      simp only [Nat.cast_zero, sub_zero, add_zero]
      rw [show (n : ℤ) = (J' : ℤ) + t by omega]
    have e1 := expand (J + t) J rfl (by omega) (by omega)
    have e2 := expand (c + t) c rfl (by omega) (by omega)
    have value : Bd.X (J + t) (N - J) = Bd.X (c + t) (N - c) := by
      have val : ∀ m J' : ℕ, m = J' + t → J' ≤ N → Bd.X m (N - J') = Bd.arm t m := by
        intro m J' e Jl
        unfold Board.arm armF
        rw [L.zero, l, ite_eq_left (by omega : m + 0 ≤ N + t),
          show N + t - 0 - m = N - J' by omega]
      rw [val _ J rfl (by omega), val _ c rfl (by omega),
        show J + t = c + t + i * b by omega]
      refine arm_period L t0 tb (by omega) (fun _ e d => ct (by omega)) i (by rw [l]; omega)
    have deriv := L.deriv _ _ _ _ (N - t) value
    -- the quadratic parts
    have quad : ∀ J' : ℕ, (J' : ZMod b) = c → 0 < J' → J' + b ≤ N →
        quadPart Bd.X (J' + t) (N - J') (N - t) = B ((c : ZMod b) + t) * B t := by
      intro J' jz j0 jN
      have q := Bd.quadPart_eq_arms (a := J' + t) (b := N - J') (k := N - t) (m := 0)
        (by rw [L.zero, l]; omega)
      rw [q, sum_range_one]
      have a1 : Bd.arm 0 (J' + t) = B ((c : ZMod b) + t) := by
        rw [L.diag (J' + t) (by omega) (by rw [l]; omega) (fun z => absurd z c0.ne'),
          Nat.cast_add, jz]
      have a2 : Bd.arm 0 (N - J') = 0 := by
        have e : ((N - J' : ℕ) : ZMod b) = 0 := by
          rw [Nat.cast_sub (by omega), lc, jz, sub_self]
        rw [L.diag (N - J') (by omega) (by rw [l]; omega) (fun z => absurd z c0.ne'), e, B0]
      have a3 : Bd.arm 0 (N - t) = -B t := by
        have e : ((N - t : ℕ) : ZMod b) = c - t := by rw [Nat.cast_sub (by omega), lc]
        rw [L.diag (N - t) (by omega) (by rw [l]; omega) (fun z => absurd z c0.ne'), e, L.odd]
      simp only [Nat.sub_zero]
      rw [a1, a2, a3]
      ring
    have quadJ := quad J Jz (by omega) (by omega)
    have quadc := quad c rfl c0 (by omega)
    rw [quadJ] at e1
    rw [quadc] at e2
    have sums := add_right_cancel (e1.symm.trans (deriv.trans e2))
    rw [sum_range_succ', sum_range_succ',
      sum_congr rfl fun u hu => higher u (by rw [mem_range] at hu ⊢; rw [l]; omega)] at sums
    have zeroth := add_left_cancel sums
    -- the term of grade `0`
    have term : ∀ J' : ℕ, (J' : ZMod b) = c → 0 < J' → J' + b ≤ N →
        closeTerm Bd 0 t J' 0 = (B ((c : ZMod b) + t) - B t) * Bd.ent J' J'
          + B t * Bd.ent (J' + t : ℕ) (J' + t : ℕ)
          - B ((c : ZMod b) + t) * Bd.ent ((N : ℤ) - t) ((N : ℤ) - t) := by
      intro J' jz j0 jN
      have a1 : Bd.arm 0 (J' + t) = B ((c : ZMod b) + t) := by
        rw [L.diag (J' + t) (by omega) (by rw [l]; omega) (fun z => absurd z c0.ne'),
          Nat.cast_add, jz]
      have a2 : Bd.arm 0 (N - J') = 0 := by
        have e : ((N - J' : ℕ) : ZMod b) = 0 := by
          rw [Nat.cast_sub (by omega), lc, jz, sub_self]
        rw [L.diag (N - J') (by omega) (by rw [l]; omega) (fun z => absurd z c0.ne'), e, B0]
      have a3 : Bd.arm 0 (N - t) = -B t := by
        have e : ((N - t : ℕ) : ZMod b) = c - t := by rw [Nat.cast_sub (by omega), lc]
        rw [L.diag (N - t) (by omega) (by rw [l]; omega) (fun z => absurd z c0.ne'), e, L.odd]
      unfold closeTerm
      simp only [Nat.cast_zero, sub_zero, add_zero, l]
      rw [show ((J' : ℤ) + t).toNat = J' + t by omega, a1, a2, a3,
        show (J' : ℤ) + t = ((J' + t : ℕ) : ℤ) by omega]
      ring
    rw [term J Jz (by omega) (by omega), term c rfl c0 (by omega)] at zeroth
    have same : B t * Bd.ent (J + t : ℕ) (J + t : ℕ) = B t * Bd.ent (c + t : ℕ) (c + t : ℕ) := by
      have z1 : ((c + t : ℕ) : ZMod b) ≠ 0 := by rwa [Nat.cast_add]
      have z2 : ((c + t : ℕ) : ZMod b) ≠ c := by
        rw [Nat.cast_add]
        intro e
        exact zmod_ne_zero_of_lt t0 tb (add_left_cancel (e.trans (add_zero _).symm))
      rw [diagt (c + t) (by omega) z1 z2 i (by omega), show c + t + i * b = J + t by omega]
    have z : (B ((c : ZMod b) + t) - B t) * (Bd.ent J J - Bd.ent c c) = 0 := by
      linear_combination zeroth - same
    exact sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_right diff)
  have : NeZero b := ⟨b0.ne'⟩
  have total : ∑ z : ZMod b, (B (c + z) - B z) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addLeft (c : ZMod b)) B
  have most : ∀ z : ZMod b, z ≠ -(c : ZMod b) → B (c + z) - B z = 0 := by
    intro z z1
    by_cases z0 : z = 0
    · rw [z0, add_zero, Bc, B0, neg_zero, sub_zero]
    have v0 : 0 < z.val := Nat.pos_of_ne_zero fun e => z0 ((ZMod.val_eq_zero z).1 e)
    have hz : (z.val : ZMod b) = z := ZMod.natCast_zmod_val z
    have priv : (c : ZMod b) + (z.val : ℕ) ≠ 0 := by
      rw [hz]
      exact fun e => z1 (by linear_combination e)
    have := step z.val v0 (ZMod.val_lt z) priv
    rw [hz] at this
    rw [this, sub_self]
  have all : ∀ z : ZMod b, B (c + z) - B z = 0 := by
    intro z
    by_cases z1 : z = -(c : ZMod b)
    swap
    · exact most z z1
    have one : ∑ w ∈ ({-(c : ZMod b)} : Finset (ZMod b)), (B (c + w) - B w) = 0 := by
      rw [← total]
      refine sum_subset (subset_univ _) fun w _ n => ?_
      rw [mem_singleton] at n
      exact most w n
    rw [sum_singleton] at one
    rw [z1]
    exact one
  exact cz (H.least c fun z => by
    rw [add_comm]
    exact sub_eq_zero.1 (all z))

/-! ## The cuts between heads and slabs -/

/-- The strict entries from a grid position of reach above the remainder vanish. -/
def OpenZero (h : Coequal F G N)
    (hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0) (b c : ℕ) : Prop :=
  ∀ i T : ℕ, 0 < i → i * b + c ≤ N → c < T → T < b →
    (h.board 0 hreach).ent (i * b : ℕ) (i * b + T : ℕ) = 0

/-- **A cut at the closing of every head.** -/
theorem closing_cut (Z : OpenZero h hreach b c) {i : ℕ} (iN : i * b + c < N) :
    heightB F (i * b + c) = 1 := by
  have b0 := H.b_pos
  have cb := H.cb
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have l : (h.board 0 hreach).l = N := rfl
  have lc : (N : ZMod b) = c := H.facts.span
  obtain ⟨p, hp⟩ := H.dvd
  have cN := H.cN
  have eN : N = p * b + c := by rw [mul_comm]; omega
  have N3 : 3 * b ≤ N := by
    have := H.long
    split_ifs at this <;> omega
  refine cut_of_zero h.left h.span_left iN fun x j xi ij jN => ?_
  have e : kap h.left h.span_left x j = (h.board 0 hreach).ent x j := by
    change _ = cint (SkewExistenceAyb.ent (cM h.left h.span_left)) x ((N : ℤ) - j)
    rw [kap, cint, ite_eq_left (by omega), show ((x : ℤ)).toNat = x by omega,
      show ((N : ℤ) - j).toNat = N - j by omega]
  rw [e]
  rcases Nat.eq_zero_or_pos x with x0 | x0
  · -- the first row
    subst x0
    have := board_ent_cut (h := h) (hreach := hreach) (k := 0) (x := 0) (y := j) (F := F)
      (by
        have cw := closedWord_wordX_wordY h.left
        rw [heightB, wordHeight_zero, cw.cap_zero.1, cw.cap_zero.2, sub_zero])
      (by omega) le_rfl (by omega) jN
    exact this
  rcases jN.lt_or_eq with jN' | jN'
  swap
  · -- the last column
    have v : (h.board 0 hreach).ent x j = SkewExistenceAyb.ent (cM h.left h.span_left) x 0 := by
      rw [← e, kap, jN', Nat.sub_self]
    rw [v]
    exact ent_cM_col_zero h.left h.span_left _
  rcases lt_or_ge (j - x) b with rb | rb
  swap
  · rw [show j = x + (j - x) by omega]
    by_cases priv : (x : ZMod b) ≠ 0 ∨ (x : ZMod b) + (j - x : ℕ) ≠ c
    · exact H.large x (j - x) rb (by rw [l]; omega) priv
    obtain ⟨x1, x2⟩ := not_or.1 priv
    rw [ne_eq, not_not] at x1 x2
    have jz : (j : ZMod b) = c := by
      rw [x1, zero_add, Nat.cast_sub (by omega), x1, sub_zero] at x2
      exact x2
    have jc : c ≤ j := by
      by_contra n
      have := (ZMod.natCast_eq_natCast_iff j c b).1 jz
      exact n (le_of_eq (Nat.ModEq.eq_of_lt_of_lt this (by omega) cb).symm)
    obtain ⟨k, hk⟩ : b ∣ j - c := by
      refine (ZMod.natCast_eq_zero_iff _ b).1 ?_
      rw [Nat.cast_sub jc, jz, sub_self]
    have ej : j = k * b + c := by rw [mul_comm]; omega
    have kp : k < p := Nat.lt_of_mul_lt_mul_right (show k * b < p * b by omega)
    have le : (k + 1) * b ≤ p * b := Nat.mul_le_mul_right b kp
    rw [Nat.add_mul, one_mul] at le
    have := H.free k (j - x) (by rw [l]; omega) rb
    rw [← ej] at this
    rw [show x + (j - x) = j by omega]
    rwa [show (j : ℤ) - ((j - x : ℕ) : ℤ) = x by omega] at this
  obtain ⟨T, rfl⟩ : ∃ T, j = x + T := ⟨j - x, by omega⟩
  have T0 : 0 < T := by omega
  have Tb : T < b := by omega
  by_cases x1 : (x : ZMod b) = 0
  · obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff x b).1 x1
    have ex : x = k * b := by rw [mul_comm]; omega
    have ki : k = i := by
      have h1 : k * b < (i + 1) * b := by rw [Nat.add_mul, one_mul]; omega
      have h2 : i * b < (k + 1) * b := by rw [Nat.add_mul, one_mul]; omega
      have a := Nat.lt_of_mul_lt_mul_right h1
      have c' := Nat.lt_of_mul_lt_mul_right h2
      omega
    subst ki
    have k0 : 0 < k := Nat.pos_of_ne_zero fun z => by rw [z, zero_mul] at ex; omega
    have := Z k T k0 (by omega) (by omega) Tb
    rwa [← ex] at this
  have x2 : (x : ZMod b) + T ≠ c := by
    intro q
    have jz : ((x + T : ℕ) : ZMod b) = c := by rwa [Nat.cast_add]
    have jc : c ≤ x + T := by omega
    obtain ⟨k, hk⟩ : b ∣ x + T - c := by
      refine (ZMod.natCast_eq_zero_iff _ b).1 ?_
      rw [Nat.cast_sub jc, jz, sub_self]
    have ej : x + T = k * b + c := by rw [mul_comm]; omega
    have h1 : i * b < k * b := by omega
    have ik : i < k := Nat.lt_of_mul_lt_mul_right h1
    have : (i + 1) * b ≤ k * b := Nat.mul_le_mul_right b ik
    rw [Nat.add_mul, one_mul] at this
    omega
  exact H.crossing T0 Tb x0 x1 x2 xi ij (by omega) iN

/-! ## The heads against the first one -/

omit H in
theorem kap_board {x j : ℕ} (_ : x ≤ N) (jN : j ≤ N) :
    kap h.left h.span_left x j = (h.board 0 hreach).ent x j := by
  change _ = cint (SkewExistenceAyb.ent (cM h.left h.span_left)) x ((N : ℤ) - j)
  rw [kap, cint, ite_eq_left (by omega), show ((x : ℤ)).toNat = x by omega,
    show ((N : ℤ) - j).toNat = N - j by omega]

/-- The upper triangle of every weak head, on its positions `1, …, c`, is that of the first. -/
theorem triangle {i x j : ℕ} (_ : 0 < i) (fit : i * b + c + b ≤ N) (x0 : 0 < x) (xj : x ≤ j)
    (jc : j ≤ c) :
    kap h.left h.span_left (x + i * b) (j + i * b) = kap h.left h.span_left x j := by
  have b0 := H.b_pos
  have cb := H.cb
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have l : (h.board 0 hreach).l = N := rfl
  rw [Heading.kap_board (hreach := hreach) (by omega) (by omega),
    Heading.kap_board (hreach := hreach) (by omega) (by omega)]
  have xz : (x : ZMod b) ≠ 0 := zmod_ne_zero_of_lt x0 (by omega)
  rcases jc.lt_or_eq with jc' | jc'
  · obtain ⟨T, rfl⟩ : ∃ T, j = x + T := ⟨j - x, by omega⟩
    have x2 : (x : ZMod b) + T ≠ c := by
      intro e
      rw [← Nat.cast_add] at e
      have := (ZMod.natCast_eq_natCast_iff (x + T) c b).1 e
      exact jc'.ne (Nat.ModEq.eq_of_lt_of_lt this (by omega) cb)
    rw [show x + T + i * b = x + i * b + T by omega]
    exact (H.translate (T := T) (by omega) x0 xz x2 i (by omega)).symm
  subst j
  rcases xj.lt_or_eq with p | p
  · have d := H.closed (c - x) (by omega) (by omega) (by omega) i (by rw [l]; omega)
    rwa [show ((i * b + c : ℕ) : ℤ) - (c - x : ℕ) = ((x + i * b : ℕ) : ℤ) by omega,
      show (c : ℤ) - (c - x : ℕ) = (x : ℤ) by omega,
      show i * b + c = c + i * b by omega] at d
  · subst x
    rw [show c + i * b = i * b + c by omega]
    exact H.closing_diag x0 fit

/-- **The flags**: the letters of a weak head are below those of the first head. -/
theorem head_le (Z : OpenZero h hreach b c) {i s : ℕ} (i0 : 0 < i) (fit : i * b + c + b ≤ N)
    (s0 : 0 < s) (sc : s ≤ c) (cutd' : heightB F (i * b - 1) = 1) :
    wordY F (i * b + s) ≤ wordY F s ∧ wordX F s ≤ wordX F (i * b + s) := by
  have b0 := H.b_pos
  have cb := H.cb
  have bib : b ≤ i * b := Nat.le_mul_of_pos_left b i0
  set κ := kap h.left h.span_left with hκ
  set d := i * b with hd
  have N3 : 3 * b ≤ N := by
    have := H.long
    split_ifs at this <;> omega
  -- the two cuts of the weak head, and those of the first
  have zero : ∀ k, k < N → heightB F k = 1 → ∀ x j, x ≤ k → k < j → j ≤ N → κ x j = 0 := by
    intro k kN hk x j xk kj jN
    rw [hκ, Heading.kap_board (hreach := hreach) (by omega) jN]
    exact board_ent_cut hk kN xk kj jN
  have cut0 : heightB F 0 = 1 := by
    have cw := closedWord_wordX_wordY h.left
    rw [heightB, wordHeight_zero, cw.cap_zero.1, cw.cap_zero.2, sub_zero]
  have cutc : heightB F c = 1 := by
    have := H.closing_cut Z (i := 0) (by omega)
    rwa [zero_mul, zero_add] at this
  have cutd : heightB F (d + c) = 1 := H.closing_cut Z (i := i) (by omega)
  -- the block ranks
  have weak : ∀ p t, p ≤ d + c → d ≤ t → rk κ 0 p t N = rk κ d p t (d + c) := by
    intro p t pc dt
    refine rk_block dt pc (by omega) (fun x j x1 x2 x3 => ?_) (fun x j x1 x2 x3 => ?_)
    · exact zero (d - 1) (by omega) cutd' x j (by omega) (by omega) x3
    · exact zero (d + c) (by omega) cutd x j x1 x2 x3
  have first : ∀ p t, p ≤ c → 1 ≤ t → rk κ 0 p t N = rk κ 1 p t c := by
    intro p t pc t1
    refine rk_block t1 pc (by omega) (fun x j x1 x2 x3 => ?_) (fun x j x1 x2 x3 => ?_)
    · exact zero 0 (by omega) cut0 x j (by omega) (by omega) x3
    · exact zero c (by omega) cutc x j x1 x2 x3
  have split : ∀ p t : ℕ, p ≤ s → s ≤ t → d ≤ d + p →
      rk κ 0 (d + p) (d + t) N = rk κ 0 p t N + jump κ d (d + p) (d + t) (d + c) := by
    intro p t ps st _
    rw [weak (d + p) (d + t) (by omega) (by omega),
      rk_first_row (κ := κ) (α := d) (i := d + p) (by omega), first p t (by omega) (by omega)]
    congr 1
    have tr := rk_translate (κ := κ) (α := 1) (i := p) (t := t) (β := c) (d := d)
      (fun x j x1 x2 x3 x4 =>
      (H.triangle i0 fit (by omega) (by omega) x4).symm)
    rwa [show 1 + d = d + 1 by omega, show p + d = d + p by omega,
      show t + d = d + t by omega, show c + d = d + c by omega] at tr
  have r1 := split s s le_rfl le_rfl (by omega)
  have r2 := split (s - 1) s (by omega) le_rfl (by omega)
  have r3 := split s (s + 1) le_rfl (by omega) (by omega)
  have m1 : jump κ d (d + s) (d + s) (d + c) ≤ jump κ d (d + (s - 1)) (d + s) (d + c) :=
    jump_anti (by omega) le_rfl
  have m2 : jump κ d (d + s) (d + (s + 1)) (d + c) ≤ jump κ d (d + s) (d + s) (d + c) :=
    jump_anti le_rfl (by omega)
  have y1 := wordY_eq_rank h.left h.span_left (p := d + s) (by omega) (by omega)
  have y2 := wordY_eq_rank h.left h.span_left (p := s) s0 (by omega)
  have x1 := wordX_eq_rank h.left h.span_left (p := d + s) (by omega)
  have x2 := wordX_eq_rank h.left h.span_left (p := s) (by omega)
  rw [← hκ] at y1 y2 x1 x2
  rw [show d + s - 1 = d + (s - 1) by omega] at y1
  rw [show d + s + 1 = d + (s + 1) by omega] at x1
  constructor <;> omega

/-- The turned comparison has the same hypotheses, with the cycle `-B`. -/
theorem turned (free' : ColumnsFree (h.rot.board 0 (reach_rot hreach)) b c) :
    Heading h.rot (reach_rot hreach) b c (N - C) (N - A) (fun z => -B z) := by
  have b0 := H.b_pos
  have NZ : (N : ZMod b) = c := H.facts.span
  have spF : span F = N := h.span_left
  have rcut : ∀ k < N, heightB (SkewGluing.rotate F) k = heightB F (N - 1 - k) := by
    intro k kN
    rw [Induction.heightB_rotate h.left (by rw [spF]; exact kN), spF]
  have AN := H.AN
  have CN := H.CN
  have bA := H.bA
  have bC := H.bC
  have cN := H.cN
  exact
    { facts := H.facts.turned
      cb := H.cb
      dvd := H.dvd
      cN := cN
      long := H.long
      least := fun p hp => H.least p fun z => neg_injective (hp z)
      bA := by omega
      AN := by omega
      bdA := H.bdC
      bC := by omega
      CN := by omega
      bdC := by rw [show N - (N - A) = A by omega]; exact H.bdA
      cutA := by
        rw [rcut _ (by omega), show N - 1 - (N - C - 1) = C by omega]
        exact H.cutC
      cutC := by
        rw [rcut _ (by omega), show N - 1 - (N - A) = A - 1 by omega]
        exact H.cutA
      large := H.large.turned NZ
      free := free' }

/-- The opening zeros of a heading, from the free closings of the turned one. -/
theorem openZero {A' C' : ℕ} {B' : ZMod b → HField}
    (H' : Heading h.rot (reach_rot hreach) b c A' C' B') : OpenZero h hreach b c := by
  have b0 := H.b_pos
  have cb := H.cb
  have cN := H.cN
  obtain ⟨Λ, hΛ⟩ := H.dvd
  have eN : N = Λ * b + c := by rw [mul_comm]; omega
  intro i T i0 le cT Tb
  have iΛ : i ≤ Λ := by
    refine Nat.le_of_mul_le_mul_right (c := b) ?_ b0
    omega
  have e : (Λ - i) * b + i * b = Λ * b := by rw [← Nat.add_mul, Nat.sub_add_cancel iΛ]
  have bib : b ≤ i * b := Nat.le_mul_of_pos_left b i0
  have e1 : (Λ - i) * b + c + i * b = N := by omega
  have e2 : (Λ - i) * b + c + b ≤ N := by omega
  have v := (H'.closed T (by omega) Tb (by omega)).eq_zero cT (i := Λ - i) e2
  set J := (Λ - i) * b + c with hJ
  rcases lt_or_ge N (i * b + T) with p | p
  · exact ent_past (by exact_mod_cast p)
  rw [show (J : ℤ) - T = ((J - T : ℕ) : ℤ) by omega, ent_board_rot (h := h) (hreach := hreach),
    show (N : ℤ) - (J : ℤ) = ((i * b : ℕ) : ℤ) by omega,
    show (N : ℤ) - ((J - T : ℕ) : ℤ) = ((i * b + T : ℕ) : ℤ) by omega] at v
  exact v

end Heading

/-! ## The chart -/

local notation "supp" => SkewRestorationClock.Words.support

/-- **`lem:two-cuts`, given `LargeZero` and `ColumnsFree`** on the comparison and on its turn: the
first word has a proper chart of period `b`. -/
theorem two_cuts_of_largeZero {h : Coequal F G N}
    {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
    (H : Heading h hreach b c A C B) (B0 : B ≠ 0)
    (free' : ColumnsFree (h.rot.board 0 (reach_rot hreach)) b c) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = b := by
  have b0 := H.b_pos
  have cb := H.cb
  have cN := H.cN
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have NZ : (N : ZMod b) = c := H.facts.span
  have b2 : 2 ≤ b := by
    by_contra n
    have b1 : b = 1 := by omega
    subst b1
    refine B0 (funext fun z => ?_)
    have o := H.facts.odd z
    rw [show (c : ZMod 1) - z = z from Subsingleton.elim _ _] at o
    have : (2 : HField) * B z = 0 := by linear_combination o
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  obtain ⟨Λ, hΛ⟩ := H.dvd
  have eN : N = Λ * b + c := by rw [mul_comm]; omega
  have Λ4 : 4 ≤ Λ := by
    have := H.long
    have : 4 * b ≤ N - c := by split_ifs at this <;> omega
    refine Nat.le_of_mul_le_mul_right (c := b) ?_ b0
    omega
  have spF : span F = N := h.span_left
  -- the turned heading
  have rcut : ∀ k < N, heightB (SkewGluing.rotate F) k = heightB F (N - 1 - k) := by
    intro k kN
    rw [Induction.heightB_rotate h.left (by rw [spF]; exact kN), spF]
  have turnpos : ∀ i, 0 < i → i * b + c ≤ N →
      (Λ - i) * b + c + i * b = N ∧ (Λ - i) * b + c + b ≤ N := by
    intro i i0 le
    have iΛ : i ≤ Λ := by
      refine Nat.le_of_mul_le_mul_right (c := b) ?_ b0
      omega
    have e : (Λ - i) * b + i * b = Λ * b := by rw [← Nat.add_mul, Nat.sub_add_cancel iΛ]
    have : b ≤ i * b := Nat.le_mul_of_pos_left b i0
    omega
  have H' := H.turned free'
  have Z : Heading.OpenZero h hreach b c := H.openZero H'
  have Z' : Heading.OpenZero h.rot (reach_rot hreach) b c := by
    intro i T i0 le cT Tb
    obtain ⟨e1, e2⟩ := turnpos i i0 le
    have bib : b ≤ i * b := Nat.le_mul_of_pos_left b i0
    have v := (H.closed T (by omega) Tb (by omega)).eq_zero cT (i := Λ - i) e2
    set J := (Λ - i) * b + c with hJ
    rcases lt_or_ge N (i * b + T) with p | p
    · exact ent_past (by exact_mod_cast p)
    rw [ent_board_rot (h := h) (hreach := hreach),
      show (N : ℤ) - ((i * b + T : ℕ) : ℤ) = ((J - T : ℕ) : ℤ) by omega,
      show (N : ℤ) - ((i * b : ℕ) : ℤ) = (J : ℤ) by omega,
      show ((J - T : ℕ) : ℤ) = (J : ℤ) - T by omega]
    exact v
  have cw := closedWord_wordX_wordY h.left
  rw [spF] at cw
  set X := wordX F with hX
  set Y := wordY F with hY
  have caps : Y 0 = 1 ∧ X 0 = 0 ∧ Y N = 0 ∧ X N = 1 :=
    ⟨cw.cap_zero.1, cw.cap_zero.2, cw.cap_span.1, cw.cap_span.2⟩
  have bin : ∀ k ≤ N, (X k = 0 ∨ X k = 1) ∧ (Y k = 0 ∨ Y k = 1) := fun k kN => cw.binary_le kN
  have rot : ∀ k ≤ N, wordY (SkewGluing.rotate F) k = X (N - k) ∧
      wordX (SkewGluing.rotate F) k = Y (N - k) := by
    intro k kN
    exact ⟨wordY_rotate h.left (by rw [spF]; exact kN) |>.trans (by rw [spF]),
      wordX_rotate h.left (by rw [spF]; exact kN) |>.trans (by rw [spF])⟩
  have mono : ∀ i, i ≤ Λ → i * b ≤ Λ * b := fun i le => Nat.mul_le_mul_right b le
  -- the cuts before the openings
  have open_ : ∀ n, 0 < n → n * b ≤ N → heightB F (n * b - 1) = 1 := by
    intro n n0 nN
    have bn : b ≤ n * b := Nat.le_mul_of_pos_left b n0
    have nΛ : n ≤ Λ := by
      by_contra q
      have := Nat.mul_le_mul_right b (show Λ + 1 ≤ n by omega)
      rw [Nat.add_mul, one_mul] at this
      omega
    have e : (Λ - n) * b + n * b = Λ * b := by rw [← Nat.add_mul, Nat.sub_add_cancel nΛ]
    have v := H'.closing_cut Z' (i := Λ - n) (by omega)
    rwa [rcut _ (by omega), show N - 1 - ((Λ - n) * b + c) = n * b - 1 by omega] at v
  -- weak heads lie between the first and the last
  have upper : ∀ i v, 0 < i → i < Λ → v ≤ c → Y (i * b + v) ≤ Y v ∧ X v ≤ X (i * b + v) := by
    intro i v i0 iΛ vc
    have le : (i + 1) * b ≤ Λ * b := mono _ iΛ
    rw [Nat.add_mul, one_mul] at le
    have bib : b ≤ i * b := Nat.le_mul_of_pos_left b i0
    rcases Nat.eq_zero_or_pos v with v0 | v0
    · subst v0
      rw [caps.1, caps.2.1, Nat.add_zero]
      have := bin (i * b) (by omega)
      omega
    exact H.head_le Z i0 (by omega) v0 vc (open_ i i0 (by omega))
  have lower : ∀ i v, 0 < i → i < Λ → v ≤ c →
      Y (Λ * b + v) ≤ Y (i * b + v) ∧ X (i * b + v) ≤ X (Λ * b + v) := by
    intro i v i0 iΛ vc
    have le : (i + 1) * b ≤ Λ * b := mono _ iΛ
    rw [Nat.add_mul, one_mul] at le
    have bib : b ≤ i * b := Nat.le_mul_of_pos_left b i0
    rcases vc.lt_or_eq with v1 | v1
    swap
    · rw [v1, show Λ * b + c = N by omega, caps.2.2.1, caps.2.2.2]
      have := bin (i * b + c) (by omega)
      omega
    have e : (Λ - i) * b + i * b = Λ * b := by rw [← Nat.add_mul, Nat.sub_add_cancel iΛ.le]
    have j0 : 0 < Λ - i := by omega
    have bj : b ≤ (Λ - i) * b := Nat.le_mul_of_pos_left b j0
    have cutO : heightB (SkewGluing.rotate F) ((Λ - i) * b - 1) = 1 := by
      rw [rcut _ (by omega), show N - 1 - ((Λ - i) * b - 1) = i * b + c by omega]
      exact H.closing_cut Z (by omega)
    have := H'.head_le Z' (i := Λ - i) (s := c - v) j0 (by omega) (by omega) (by omega) cutO
    rw [(rot _ (by omega)).1, (rot _ (by omega)).1, (rot _ (by omega)).2,
      (rot _ (by omega)).2, show N - ((Λ - i) * b + (c - v)) = i * b + v by omega,
      show N - (c - v) = Λ * b + v by omega] at this
    exact ⟨this.2, this.1⟩
  -- the slabs repeat
  have slab : ∀ i v, i < Λ → c < v → v < b → Y (i * b + v) = Y v ∧ X (i * b + v) = X v := by
    intro i v iΛ cv vb
    rcases Nat.eq_zero_or_pos i with i0 | i0
    · rw [i0, zero_mul, zero_add]
      exact ⟨rfl, rfl⟩
    have le : (i + 1) * b ≤ Λ * b := mono _ iΛ
    have le' : (i + 1) * b = i * b + b := by rw [Nat.add_mul, one_mul]
    have bib : b ≤ i * b := Nat.le_mul_of_pos_left b i0
    have l : (h.board 0 hreach).l = N := rfl
    set κ := kap h.left h.span_left with hκ
    have zero : ∀ k, k < N → heightB F k = 1 → ∀ x j, x ≤ k → k < j → j ≤ N → κ x j = 0 := by
      intro k kN hk x j xk kj jN
      rw [hκ, Heading.kap_board (hreach := hreach) (by omega) jN]
      exact board_ent_cut hk kN xk kj jN
    set d := i * b with hd
    have N4 : 4 * b ≤ N := by
      have := H.long
      split_ifs at this <;> omega
    have cut1 : heightB F (d + c) = 1 := H.closing_cut Z (i := i) (by omega)
    have cut0 : heightB F c = 1 := by
      have := H.closing_cut Z (i := 0) (by omega)
      rwa [zero_mul, zero_add] at this
    have cut2 : heightB F (d + b - 1) = 1 := by
      have := open_ (i + 1) (Nat.succ_pos _) (by omega)
      rwa [le'] at this
    have cut3 : heightB F (b - 1) = 1 := by
      have := open_ 1 Nat.one_pos (by omega)
      rwa [one_mul] at this
    have zc : ∀ p t, p ≤ b - 1 → c + 1 ≤ t → rk κ 0 p t N = rk κ (c + 1) p t (b - 1) := by
      intro p t pb ct
      refine rk_block ct pb (by omega) (fun x j x1 x2 x3 => ?_) (fun x j x1 x2 x3 => ?_)
      · exact zero c (by omega) cut0 x j (by omega) (by omega) x3
      · exact zero (b - 1) (by omega) cut3 x j x1 x2 x3
    have zd : ∀ p t, p ≤ d + b - 1 → d + c + 1 ≤ t →
        rk κ 0 p t N = rk κ (d + c + 1) p t (d + b - 1) := by
      intro p t pb ct
      refine rk_block ct pb (by omega) (fun x j x1 x2 x3 => ?_) (fun x j x1 x2 x3 => ?_)
      · exact zero (d + c) (by omega) cut1 x j (by omega) (by omega) x3
      · exact zero (d + b - 1) (by omega) cut2 x j x1 x2 x3
    have tri : ∀ x j, c + 1 ≤ x → x ≤ j → j ≤ b - 1 → κ x j = κ (x + d) (j + d) := by
      intro x j x1 xj jb
      rw [hκ, Heading.kap_board (hreach := hreach) (by omega) (by omega),
        Heading.kap_board (hreach := hreach) (by omega) (by omega)]
      obtain ⟨T, rfl⟩ : ∃ T, j = x + T := ⟨j - x, by omega⟩
      have x2 : (x : ZMod b) + T ≠ c := by
        intro e
        rw [← Nat.cast_add] at e
        have := (ZMod.natCast_eq_natCast_iff (x + T) c b).1 e
        have := Nat.ModEq.eq_of_lt_of_lt this (by omega) cb
        omega
      rw [show x + T + d = x + d + T by omega]
      exact H.translate (T := T) (by omega) (by omega) (zmod_ne_zero_of_lt (by omega) (by omega))
        x2 i (by omega)
    have same : ∀ p t : ℕ, p ≤ v → v ≤ t → rk κ 0 (d + p) (d + t) N = rk κ 0 p t N := by
      intro p t pv vt
      rw [zd (d + p) (d + t) (by omega) (by omega), zc p t (by omega) (by omega)]
      have tr := rk_translate (κ := κ) (α := c + 1) (i := p) (t := t) (β := b - 1) (d := d)
        (fun x j x1 x2 x3 x4 => tri x j x1 (by omega) x4)
      rwa [show c + 1 + d = d + c + 1 by omega, show p + d = d + p by omega,
        show t + d = d + t by omega, show b - 1 + d = d + b - 1 by omega] at tr
    have r1 := same v v le_rfl le_rfl
    have r2 := same (v - 1) v (by omega) le_rfl
    have r3 := same v (v + 1) le_rfl (by omega)
    have y1 := wordY_eq_rank h.left h.span_left (p := d + v) (by omega) (by omega)
    have y2 := wordY_eq_rank h.left h.span_left (p := v) (by omega) (by omega)
    have x1 := wordX_eq_rank h.left h.span_left (p := d + v) (by omega)
    have x2 := wordX_eq_rank h.left h.span_left (p := v) (by omega)
    rw [← hκ, ← hY] at y1 y2
    rw [← hκ, ← hX] at x1 x2
    rw [show d + v - 1 = d + (v - 1) by omega] at y1
    rw [show d + v + 1 = d + (v + 1) by omega] at x1
    constructor <;> omega
  -- the descents
  have binS : ∀ ℓ k, k ≤ N → supp X Y ℓ k = 0 ∨ supp X Y ℓ k = 1 := by
    intro ℓ k kN
    have := bin k kN
    cases ℓ <;> simp only [SkewRestorationClock.Words.support] <;> omega
  have Λb : b ≤ Λ * b := Nat.le_mul_of_pos_left b (by omega)
  have chain : ∀ ℓ i v, i ≤ Λ → v ≤ c →
      supp X Y ℓ (Λ * b + v) ≤ supp X Y ℓ (i * b + v) ∧
        supp X Y ℓ (i * b + v) ≤ supp X Y ℓ v := by
    intro ℓ i v iΛ vc
    have mid : ∀ i, 0 < i → i < Λ → supp X Y ℓ (Λ * b + v) ≤ supp X Y ℓ (i * b + v) ∧
        supp X Y ℓ (i * b + v) ≤ supp X Y ℓ v := by
      intro i i0 iΛ
      have u := upper i v i0 iΛ vc
      have w := lower i v i0 iΛ vc
      cases ℓ <;> simp only [SkewRestorationClock.Words.support] <;> omega
    have ends : supp X Y ℓ (Λ * b + v) ≤ supp X Y ℓ v := by
      have := mid 1 Nat.one_pos (by omega)
      exact this.1.trans this.2
    rcases Nat.eq_zero_or_pos i with i0 | i0
    · rw [i0, zero_mul, zero_add]
      exact ⟨ends, le_rfl⟩
    rcases iΛ.lt_or_eq with p | p
    · exact mid i i0 p
    · rw [p]
      exact ⟨le_rfl, ends⟩
  set T : Finset (Label × ℕ) := (univ ×ˢ range (c + 1)).filter fun a =>
    supp X Y a.1 a.2 - supp X Y a.1 (Λ * b + a.2) = 1 with hT
  have pop : ∑ a ∈ (univ : Finset Label) ×ˢ range (c + 1),
      (supp X Y a.1 a.2 - supp X Y a.1 (Λ * b + a.2)) = 2 := by
    have total : ∀ s : ℕ, ∑ v ∈ range (c + 1), (supp X Y .X (s + v) + supp X Y .Y (s + v))
        = (c + 1 : ℕ) + ∑ v ∈ range (c + 1), (Y (s + v) - X (s + v)) := by
      intro s
      have : ((c + 1 : ℕ) : ℤ) = ∑ v ∈ range (c + 1), (1 : ℤ) := by simp
      rw [this, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      have := support_sum_sub_one X Y (s + v)
      omega
    have N3 : 3 * b ≤ N := by
      have := H.long
      split_ifs at this <;> omega
    have cut0 : heightB F c = 1 := by
      have := H.closing_cut Z (i := 0) (by omega)
      rwa [zero_mul, zero_add] at this
    have cutL : heightB F (Λ * b - 1) = 1 := by
      have v := H'.closing_cut Z' (i := 0) (by omega)
      rwa [zero_mul, zero_add, rcut _ (by omega), show N - 1 - c = Λ * b - 1 by omega] at v
    have first : ∑ v ∈ range (c + 1), (Y v - X v) = 1 := cut0
    have last : ∑ v ∈ range (c + 1), (Y (Λ * b + v) - X (Λ * b + v)) = -1 := by
      have h0 : wordHeight X Y N = 0 := cw.height_span
      have h1 : wordHeight X Y (Λ * b - 1) = 1 := cutL
      unfold wordHeight at h0 h1
      rw [show N + 1 = (Λ * b - 1 + 1) + (c + 1) by omega, sum_range_add, h1] at h0
      rw [show Λ * b - 1 + 1 = Λ * b by omega] at h0
      omega
    have a := total 0
    have b' := total (Λ * b)
    simp only [zero_add] at a
    rw [first] at a
    rw [last] at b'
    rw [sum_product, show (univ : Finset Label) = {Label.X, Label.Y} from rfl,
      sum_pair (by decide)]
    simp only [sum_sub_distrib]
    rw [sum_add_distrib] at a b'
    omega
  have Tcard : T.card ≤ 2 := by
    have nonneg : ∀ a ∈ (univ : Finset Label) ×ˢ range (c + 1),
        0 ≤ supp X Y a.1 a.2 - supp X Y a.1 (Λ * b + a.2) := by
      intro a ha
      rw [mem_product, mem_range] at ha
      have := chain a.1 0 a.2 (Nat.zero_le _) (by omega)
      rw [zero_mul, zero_add] at this
      omega
    have le : ∑ a ∈ T, (supp X Y a.1 a.2 - supp X Y a.1 (Λ * b + a.2)) ≤ 2 := by
      rw [← pop]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a ha _ => nonneg a ha
    have one : ∑ a ∈ T, (supp X Y a.1 a.2 - supp X Y a.1 (Λ * b + a.2)) = (T.card : ℤ) := by
      rw [card_eq_sum_ones, Nat.cast_sum]
      refine sum_congr rfl fun a ha => ?_
      rw [hT, mem_filter] at ha
      exact ha.2
    omega
  have sub : diagramVariesSet F b ⊆ T := by
    rintro ⟨ℓ, r⟩ hr
    unfold diagramVariesSet at hr
    rw [mem_variesSet] at hr
    obtain ⟨rb, v⟩ := hr
    unfold Varies at v
    obtain ⟨p, hp, q, hq, pr, qr, ne⟩ := v
    rw [spF, mem_range] at hp hq
    rw [← hX, ← hY] at ne
    change p % b = r at pr
    change q % b = r at qr
    have lift : ∀ p, p < N + 1 → p % b = r → ∃ i, p = i * b + r ∧ (r ≤ c → i ≤ Λ) ∧
        (c < r → i < Λ) := by
      intro p pN pr
      refine ⟨p / b, ?_, fun rc => ?_, fun cr => ?_⟩
      · rw [← pr, mul_comm]
        exact (Nat.div_add_mod p b).symm
      all_goals
        have e := Nat.div_add_mod p b
        rw [pr, mul_comm] at e
      · by_contra n
        have := mono
        have := Nat.mul_le_mul_right b (show Λ + 1 ≤ p / b by omega)
        rw [Nat.add_mul, one_mul] at this
        omega
      · by_contra n
        have := Nat.mul_le_mul_right b (show Λ ≤ p / b by omega)
        omega
    obtain ⟨i, ei, i1, i2⟩ := lift p hp pr
    obtain ⟨j, ej, j1, j2⟩ := lift q hq qr
    dsimp only at ne ⊢
    rcases le_or_gt r c with rc | rc
    swap
    · exfalso
      refine ne ?_
      have a := slab i r (i2 rc) rc rb
      have a' := slab j r (j2 rc) rc rb
      rw [ei, ej]
      cases ℓ <;> simp only [word, a.1, a.2, a'.1, a'.2]
    have ne' : supp X Y ℓ p
        ≠ supp X Y ℓ q := by
      cases ℓ
      · simp only [word] at ne
        simp only [SkewRestorationClock.Words.support]
        omega
      · exact ne
    rw [hT, mem_filter, mem_product, mem_range]
    refine ⟨⟨mem_univ _, by omega⟩, ?_⟩
    have ci := chain ℓ i r (i1 rc) rc
    have cj := chain ℓ j r (j1 rc) rc
    rw [← ei] at ci
    rw [← ej] at cj
    have s0 := binS ℓ r (by omega)
    have s1 := binS ℓ (Λ * b + r) (by omega)
    dsimp only
    omega
  have := two_positions h.left (b := b) (M := Λ) (w := c) b2 (by omega) cb
    (by rw [spF]; exact eN) ((card_le_card sub).trans Tcard)
  obtain ⟨-, χ, c1, c2, c3, -⟩ := this
  exact ⟨χ, c1, c2, c3⟩

/-- **`lem:two-cuts` when every `b` consecutive positions contain a cut** of the first word. -/
theorem two_cuts_of_cuts {h : Coequal F G N}
    {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
    (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b) (NL : b ∣ N - c) (cN : c ≤ N)
    (long : if c = 0 then 4 * b ≤ N else 5 * b + c ≤ N) (least : ∀ p, Periodic B p → p = 0)
    (B0 : B ≠ 0) (bA : b ≤ A) (AN : A ≤ N - b) (bdA : b ∣ A) (bC : b ≤ C) (CN : C ≤ N - b)
    (bdC : b ∣ N - C) (cutA : heightB F (A - 1) = 1) (cutC : heightB F C = 1)
    (cuts : ∀ x, x + b ≤ N → ∃ k, x ≤ k ∧ k < x + b ∧ heightB F k = 1) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = b := by
  have b0 : 0 < b := by omega
  have NZ : (N : ZMod b) = c := L.span
  have spF : span F = N := h.span_left
  have cuts' : ∀ x, x + b ≤ N → ∃ k, x ≤ k ∧ k < x + b ∧ heightB (SkewGluing.rotate F) k = 1 := by
    intro x xb
    obtain ⟨k, k1, k2, kh⟩ := cuts (N - x - b) (by omega)
    refine ⟨N - 1 - k, by omega, by omega, ?_⟩
    rw [Induction.heightB_rotate h.left (by rw [spF]; omega), spF,
      show N - 1 - (N - 1 - k) = k by omega]
    exact kh
  exact two_cuts_of_largeZero (h := h) (hreach := hreach) (A := A) (C := C)
    { facts := L, cb := cb, dvd := NL, cN := cN, long := long, least := least, bA := bA, AN := AN
      bdA := bdA, bC := bC, CN := CN, bdC := bdC, cutA := cutA, cutC := cutC
      large := largeZero_of_cuts cuts
      free := columnsFree_of_cuts cuts } B0 (columnsFree_of_cuts cuts')

end SkewExistenceAyb.Boxes
