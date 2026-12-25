/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.LowerCut
import SkewExistenceAyb.Boundary.LocalBlock

/-!
# The row phase of `lem:two-cuts`

At `B 0 ≠ 0` the recurrence `(B (-T) - B 0) d j + 2 B 0 d (j + 1) = 0` of `lem:two-cuts`, its
terminal zero at the cut and the two relations on the row phase `c` are derived from the terms of
positive grade of `eq:padded-arms` (`Boxes.CoreInputs`) and the cuts of the first word
(`Boxes.lower_differences_vanish_of_cuts`).

**Differs from the paper's route.**  The first step of the recurrence is the same computation as
the later ones, at the start `-T`; the individual entry there is zero.
-/

namespace SkewExistenceAyb.Boxes

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements Polynomial

/-- The only roots of unity of the field of letters are `±1`. -/
theorem hfield_units (z : HField) (n : ℕ) (n0 : 0 < n) (hz : z ^ n = 1) : z = 1 ∨ z = -1 := by
  have int : IsIntegral Lambda z :=
    ⟨X ^ n - 1, monic_X_pow_sub_C 1 n0.ne', by simp [hz]⟩
  obtain ⟨p, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 int
  have pn : p ^ n = 1 :=
    IsFractionRing.injective Lambda HField (by rw [map_pow, hz, map_one])
  have p0 : p ≠ 0 := by
    rintro rfl
    rw [zero_pow n0.ne'] at pn
    exact zero_ne_one pn
  have deg : p.totalDegree = 0 := by
    have pow : ∀ m, (p ^ m).totalDegree = m * p.totalDegree := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero _ p0) p0, ih]
        ring
    have := pow n
    rw [pn, MvPolynomial.totalDegree_one] at this
    exact (Nat.mul_eq_zero.1 this.symm).resolve_left n0.ne'
  obtain ⟨a, rfl⟩ : ∃ a, p = MvPolynomial.C a :=
    ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 deg⟩
  have an : a ^ n = 1 :=
    MvPolynomial.C_injective ℕ+ ℚ (by rw [map_pow, pn, map_one])
  have : |a| = 1 := by
    have h := congrArg abs an
    rw [abs_pow, abs_one] at h
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg a) n0.ne').1 h
  rcases (abs_eq (zero_le_one' ℚ)).1 this with e | e
  · left; simp [e]
  · right; simp [e]

/-- The terms of positive grade of `eq:padded-arms` agree at the starts `y` and `y + b`, at
`h = b`; the start may be negative. -/
def HigherAgreeZ (Bd : Board HField) (b T : ℕ) (y : ℤ) : Prop :=
  ∑ u ∈ Ico 1 (Bd.l + 1), Bd.armsZ y T b (y + b).toNat (y + T).toNat u
    = ∑ u ∈ Ico 1 (Bd.l + 1),
      Bd.armsZ (y + b) T b (y + b + b).toNat (y + b + T).toNat u

/-- The inputs of `lem:two-cuts` not derived from the words, after the row phase: the terms of
positive grade of `eq:padded-arms`, at the private starts and at the start `-T`, and compensated
idempotence. -/
structure CoreInputs (Bd : Board HField) (b c T : ℕ) (B : ZMod b → HField) : Prop where
  higher : ∀ x h : ℕ, 0 < x → (x : ZMod b) ≠ 0 → (x : ZMod b) + T ≠ c → 0 < h →
    h < b ∨ h = b ∧ 0 < T ∧ 0 < c → x + h + b + T < Bd.l → (x : ZMod b) + h ≠ 0 →
    HigherAgree Bd b T x h
  initial : 0 < c → 0 < T → HigherAgreeZ Bd b T (-T)
  diagonal : ∀ x : ℕ, (B x + B ((x : ZMod b) + T)) * cutDiff Bd b c T x = 0

variable {Bd : Board HField} {b c T : ℕ} {B : ZMod b → HField}

/-- **The recurrence of `lem:two-cuts`** on the individual entries `s j` at `(j b - T, j b)`. -/
theorem row_recurrence (L : LowerFacts Bd b c B) (I : CoreInputs Bd b c T B) (cb : c < b)
    (Tb : T < b) (T0 : 0 < T) (c0 : 0 < c) {j : ℕ} (fit : (j + 2) * b + c ≤ Bd.l) :
    let s : ℕ → HField := fun j => Bd.ent ((j * b : ℕ) - T) (j * b : ℕ)
    (B (-(T : ZMod b)) - B 0) * (s j - s (j + 1)) + 2 * B 0 * (s (j + 1) - s (j + 2)) = 0 := by
  intro s
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have fit' : j * b + 2 * b + c ≤ Bd.l := by rwa [Nat.add_mul] at fit
  have Tz : (T : ZMod b) ≠ 0 := fun e =>
    T0.ne' (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff T b).1 e) Tb)
  -- the arm values
  have Bc : B (c : ZMod b) = -B 0 := by
    have := L.odd 0
    rwa [sub_zero] at this
  have ndvd : ∀ i : ℕ, (i : ZMod b) = -(T : ZMod b) → ¬b ∣ i := fun i e d =>
    Tz (neg_eq_zero.1 (e.symm.trans ((ZMod.natCast_eq_zero_iff i b).2 d)))
  have dT : ∀ i : ℕ, i < Bd.l → (i : ZMod b) = -(T : ZMod b) → Bd.arm 0 i = B (-(T : ZMod b)) :=
    fun i il e => by
      have i0 : 0 < i := Nat.pos_of_ne_zero fun z => by
        rw [z, Nat.cast_zero] at e
        exact Tz (neg_eq_zero.1 e.symm)
      rw [L.diag i i0 il (fun _ => ndvd i e), e]
  have dC : ∀ i : ℕ, 0 < i → i < Bd.l → (i : ZMod b) = c → Bd.arm 0 i = -B 0 := by
    intro i i0 il e
    rw [L.diag i i0 il (fun h => absurd h c0.ne'), e, Bc]
  have lb : ((Bd.l - b : ℕ) : ZMod b) = c := by
    rw [Nat.cast_sub (by omega), self, sub_zero, L.span]
  have armb : Bd.arm 0 (Bd.l - b) = -B 0 := dC _ (by omega) (by omega) lb
  -- `eq:padded-arms` at one start
  have expand : ∀ y J I' : ℕ, J = y * b → I' = J + b - T → J + b ≤ Bd.l →
      Bd.deriv I' (Bd.l - J) (Bd.l - b)
        = ∑ u ∈ range (Bd.l + 1), Bd.armsZ ((J : ℤ) - T) T b I' J u
          + quadPart Bd.X I' (Bd.l - J) (Bd.l - b) := by
    intro y J I' _ eI Jl
    exact Bd.ordered_armsZ (by rw [L.zero]; omega) (by omega) (by omega) (by omega) b0 (by omega)
      (by rw [L.zero]; omega)
  have jb1 : (j + 1) * b = j * b + b := by rw [Nat.add_mul, one_mul]
  have e1 := expand j (j * b) (j * b + b - T) rfl rfl (by omega)
  have e2 := expand (j + 1) (j * b + b) (j * b + b + b - T) jb1.symm rfl (by omega)
  -- the differentiated values agree
  have value : Bd.X (j * b + b - T) (Bd.l - j * b)
      = Bd.X (j * b + b + b - T) (Bd.l - (j * b + b)) := by
    have e : ∀ i J : ℕ, i + T = J + b → J + b ≤ Bd.l →
        Bd.X i (Bd.l - J) = Bd.arm (b - T) i := by
      intro i J h1 h2
      unfold Board.arm armF
      rw [L.zero, ite_eq_left (by omega : i + 0 ≤ Bd.l + (b - T)),
        show Bd.l + (b - T) - 0 - i = Bd.l - J by omega]
    rw [e (j * b + b - T) (j * b) (by omega) (by omega),
      e (j * b + b + b - T) (j * b + b) (by omega) (by omega),
      show j * b + b + b - T = j * b + b - T + b by omega]
    refine (L.arms (b - T) (by omega) (by omega) _ (by omega) (by omega) (fun _ eq d => ?_)).symm
    have Tc : T = c := by omega
    have z := (ZMod.natCast_eq_zero_iff _ b).2 d
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, self, mul_zero, zero_add, zero_sub,
      neg_eq_zero] at z
    exact Tz z
  have deriv := L.deriv _ _ _ _ (Bd.l - b) value
  have q1 : quadPart Bd.X (j * b + b - T) (Bd.l - j * b) (Bd.l - b) = 0 :=
    Bd.quadPart_eq_zero (by rw [L.zero]; omega)
  have q2 : quadPart Bd.X (j * b + b + b - T) (Bd.l - (j * b + b)) (Bd.l - b) = 0 :=
    Bd.quadPart_eq_zero (by rw [L.zero]; omega)
  rw [q1, add_zero] at e1
  rw [q2, add_zero] at e2
  have sums := e1.symm.trans (deriv.trans e2)
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos _),
    sum_eq_sum_Ico_succ_bot (Nat.succ_pos _), Nat.zero_add] at sums
  -- the terms of positive grade
  have higher : ∑ u ∈ Ico 1 (Bd.l + 1),
        Bd.armsZ (((j * b : ℕ) : ℤ) - T) T b (j * b + b - T) (j * b) u
      = ∑ u ∈ Ico 1 (Bd.l + 1),
        Bd.armsZ (((j * b + b : ℕ) : ℤ) - T) T b (j * b + b + b - T) (j * b + b) u := by
    rcases Nat.eq_zero_or_pos j with j0 | j0
    · have z : j * b = 0 := by rw [j0, zero_mul]
      have h := I.initial c0 T0
      unfold HigherAgreeZ at h
      rw [z, show (0 : ℕ) + b - T = (-(T : ℤ) + b).toNat by omega,
        show (0 : ℕ) + b + b - T = (-(T : ℤ) + b + b).toNat by omega,
        show (0 : ℕ) = (-(T : ℤ) + T).toNat by omega,
        show ((((-(T : ℤ) + T).toNat : ℕ)) : ℤ) - T = -(T : ℤ) by omega,
        show ((((-(T : ℤ) + T).toNat + b : ℕ)) : ℤ) - T = -(T : ℤ) + b by omega,
        show (-(T : ℤ) + T).toNat + b = (-(T : ℤ) + b + T).toNat by omega]
      exact h
    · set x := j * b - T with hx
      have bj : b ≤ j * b := Nat.le_mul_of_pos_left b j0
      have xz : (x : ZMod b) = -(T : ZMod b) := by
        rw [hx, Nat.cast_sub (by omega), Nat.cast_mul, self, mul_zero, zero_sub]
      have h := I.higher x b (by omega) (by rw [xz]; exact neg_ne_zero.2 Tz)
        (by rw [xz, neg_add_cancel]; exact fun e => by
              exact c0.ne' (Nat.eq_zero_of_dvd_of_lt
                ((ZMod.natCast_eq_zero_iff c b).1 e.symm) cb))
        b0 (Or.inr ⟨rfl, T0, c0⟩) (by omega)
        (by rw [xz, self, add_zero]; exact neg_ne_zero.2 Tz)
      unfold HigherAgree at h
      rw [show j * b + b - T = x + b by omega, show j * b + b + b - T = x + b + b by omega,
        show ((j * b : ℕ) : ℤ) - T = x by omega,
        show (((j * b + b : ℕ)) : ℤ) - T = ((x : ℕ) : ℤ) + b by omega,
        show j * b = x + T by omega, show x + T + b = x + b + T by omega]
      exact h
  rw [higher] at sums
  have zero := add_right_cancel sums
  -- the term of grade `0`
  have arm0 : ∀ J I' : ℕ, I' + T = J + b → (J : ZMod b) = 0 → J + b ≤ Bd.l →
      Bd.armsZ ((J : ℤ) - T) T b I' J 0
        = (B (-(T : ZMod b)) - B 0) * Bd.ent ((J : ℤ) - T) J
          + 2 * B 0 * Bd.ent ((J + b : ℕ) - T) (J + b : ℕ)
          - B 0 * Bd.ent ((b : ℤ) - T) b
          - B (-(T : ZMod b)) * Bd.ent ((Bd.l : ℤ) - b) ((Bd.l : ℤ) - b + T) := by
    intro J I' h1 h2 h3
    have I0 : (I' : ZMod b) = -(T : ZMod b) := by
      have := congrArg (fun n : ℕ => (n : ZMod b)) h1
      simp only [Nat.cast_add, h2, self, add_zero] at this
      exact eq_neg_of_add_eq_zero_left this
    have lJ : ((Bd.l - J : ℕ) : ZMod b) = c := by
      rw [Nat.cast_sub (by omega), h2, sub_zero, L.span]
    unfold Board.armsZ
    rw [dT I' (by omega) I0, armb, L.zero]
    rw [show (J : ℤ) - T - (0 : ℕ) = (J : ℤ) - T by omega,
      show ((J : ℤ) + b - (0 : ℕ) + (0 : ℕ)) = ((J + b : ℕ) : ℤ) by omega,
      show (I' : ℤ) = ((J + b : ℕ) : ℤ) - T by omega,
      show (b : ℤ) - T - (0 : ℕ) = (b : ℤ) - T by omega,
      show (Bd.l : ℤ) - b + T + (0 : ℕ) = (Bd.l : ℤ) - b + T by omega]
    rcases Nat.eq_zero_or_pos J with J0 | J0
    · -- at the terminal closing the two occurrences of the first fixed arm cancel
      subst J0
      rw [Nat.zero_add]
      ring
    · rw [dC (Bd.l - J) (by omega) (by omega) lJ]
      ring
  rw [arm0 (j * b) (j * b + b - T) (by omega) (by rw [Nat.cast_mul, self, mul_zero]) (by omega),
    arm0 (j * b + b) (j * b + b + b - T) (by omega)
      (by rw [Nat.cast_add, Nat.cast_mul, self, mul_zero, zero_add]) (by omega)] at zero
  have s1 : s (j + 1) = Bd.ent ((j * b + b : ℕ) - T) (j * b + b : ℕ) := by
    simp only [s, jb1]
  have s2 : s (j + 2) = Bd.ent ((j * b + b + b : ℕ) - T) (j * b + b + b : ℕ) := by
    simp only [s, show (j + 2) * b = j * b + b + b by ring]
  rw [s1, s2]
  change (B (-(T : ZMod b)) - B 0) * (Bd.ent ((j * b : ℕ) - T) (j * b : ℕ) - _) + _ = 0
  linear_combination zero

/-- **The differences at the turned row phase vanish**, from the recurrence, the initial zero and
a terminal zero `s J = 0` supplied by a cut. -/
theorem row_vanish (L : LowerFacts Bd b c B) (I : CoreInputs Bd b c T B) (cb : c < b)
    (Tb : T < b) (T0 : 0 < T) (c0 : 0 < c) (B0 : B 0 ≠ 0) (alt : B (-(T : ZMod b)) ≠ 3 * B 0)
    {Λ J : ℕ} (span : Bd.l = Λ * b + c) (J0 : 0 < J) (JΛ : J < Λ)
    (term : Bd.ent ((J * b : ℕ) - T) (J * b : ℕ) = 0) {j : ℕ} (j0 : 0 < j) (jΛ : j < Λ) :
    cutDiff Bd b c T (j * b - T) = 0 := by
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have Tz : (T : ZMod b) ≠ 0 := fun e =>
    T0.ne' (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff T b).1 e) Tb)
  set s : ℕ → HField := fun j => Bd.ent ((j * b : ℕ) - T) (j * b : ℕ) with hs
  have s0 : s 0 = 0 := by
    have : ¬0 ≤ ((0 * b : ℕ) : ℤ) - T := by omega
    simp only [hs, Board.ent, cint]
    exact ite_eq_right fun h => this h.1
  have key := progression_vanishes hfield_units B0 alt (M := Λ - 1) (J := J) J0 (by omega) s s0 term
    (fun k hk => by
      have le : (k + 2) * b ≤ Λ * b := Nat.mul_le_mul_right b (by omega)
      exact row_recurrence L I cb Tb T0 c0 (by omega))
  have bj : b ≤ j * b := Nat.le_mul_of_pos_left b j0
  have le : (j + 1) * b ≤ Λ * b := Nat.mul_le_mul_right b jΛ
  have jb1 : (j + 1) * b = j * b + b := by rw [Nat.add_mul, one_mul]
  have xz : ((j * b - T : ℕ) : ZMod b) = -(T : ZMod b) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, self, mul_zero, zero_sub]
  have priv : 0 < j * b - T ∧ j * b - T + b + T < Bd.l ∧ ((j * b - T : ℕ) : ZMod b) ≠ 0 ∧
      ((j * b - T : ℕ) : ZMod b) + T ≠ c := by
    refine ⟨by omega, by omega, by rw [xz]; exact neg_ne_zero.2 Tz, ?_⟩
    rw [xz, neg_add_cancel]
    exact fun e => c0.ne' (Nat.eq_zero_of_dvd_of_lt
      ((ZMod.natCast_eq_zero_iff c b).1 e.symm) cb)
  have d := key j (by omega)
  simp only [hs] at d
  rw [cutDiff, ite_eq_left priv,
    show ((j * b - T : ℕ) : ℤ) = ((j * b : ℕ) : ℤ) - T by omega,
    show j * b - T + T = j * b by omega,
    show j * b - T + b + T = (j + 1) * b by omega,
    show ((j * b - T + b : ℕ) : ℤ) = (((j + 1) * b : ℕ) : ℤ) - T by omega]
  exact d

/-- The individual entry across a cut of the first word vanishes on the board. -/
theorem board_ent_cut {F G : Diagram} {N : ℕ} {h : Coequal F G N}
    {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0} {k x y : ℕ}
    (hk : heightB F k = 1) (kN : k < N) (xk : x ≤ k) (ky : k < y) (yN : y ≤ N) :
    (h.board 0 hreach).ent x y = 0 := by
  have cut : IsCut F k := ⟨by rw [h.span_left]; exact kN, hk⟩
  have z := cM_eq_zero_of_cut h.left h.span_left cut xk ky yN
  change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) x ((N : ℤ) - y) = 0
  rw [cint, ite_eq_left (by omega), show ((x : ℤ)).toNat = x by omega,
    show ((N : ℤ) - y).toNat = N - y by omega]
  exact z

variable {F G : Diagram} {N : ℕ}

/-- **The individual differences vanish** (`lem:two-cuts`), from the terms of positive grade,
compensated idempotence on both headings, and the two cuts of the first word. -/
theorem lower_differences_vanish_of_cuts {h : Coequal F G N}
    {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
    (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b) (NL : b ∣ N - c) (cN : c ≤ N)
    (long : if c = 0 then 4 * b ≤ N else 5 * b + c ≤ N) (least : ∀ p, Periodic B p → p = 0)
    {A C : ℕ} (bA : b ≤ A) (AN : A ≤ N - b) (bdA : b ∣ A) (bC : b ≤ C) (CN : C ≤ N - b)
    (bdC : b ∣ N - C) (cutA : heightB F (A - 1) = 1) (cutC : heightB F C = 1)
    (inputs : ∀ T < b,
      (∀ T', T < T' → T' < b → ∀ x, cutDiff (h.board 0 hreach) b c T' x = 0 ∧
        cutDiff (h.rot.board 0 (reach_rot hreach)) b c T' x = 0) →
      CoreInputs (h.board 0 hreach) b c T B ∧
        CoreInputs (h.rot.board 0 (reach_rot hreach)) b c T (fun i => -B i)) :
    ∀ T < b, ∀ x, cutDiff (h.board 0 hreach) b c T x = 0 := by
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have NZ : (N : ZMod b) = c := by
    have := (ZMod.natCast_eq_zero_iff (N - c) b).2 NL
    rwa [Nat.cast_sub cN, sub_eq_zero] at this
  refine lower_differences_vanish L cb NL cN long least fun T Tb ih => ?_
  obtain ⟨I, I'⟩ := inputs T Tb ih
  have L' := L.turned (h := h) (hreach := hreach)
  have T0of : 0 < c → B 0 ≠ 0 → B (-(T : ZMod b)) = 3 * B 0 → 0 < T := by
    intro _ B0 e
    refine Nat.pos_of_ne_zero fun T0 => B0 ?_
    rw [T0, Nat.cast_zero, neg_zero] at e
    have : (2 : HField) * B 0 = 0 := by linear_combination -e
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have T0diff : ∀ (Bd : Board HField) (k : ℕ), T = 0 → cutDiff Bd b c T (c + k * b) = 0 := by
    intro Bd k T0
    refine ite_eq_right fun p => p.2.2.2 ?_
    rw [T0, Nat.cast_add, Nat.cast_mul, self, mul_zero, add_zero, Nat.cast_zero, add_zero]
  -- `crow1`: the recurrence at its first step on the row phase
  have row1 : ∀ (Bd : Board HField) (B' : ZMod b → HField), LowerFacts Bd b c B' →
      CoreInputs Bd b c T B' → 0 < c → B' 0 ≠ 0 → B' (-(T : ZMod b)) = 3 * B' 0 → 0 < T →
      ∀ k, c + (k + 1) * b < Bd.l - b - T →
      cutDiff Bd b c T (c + (k + 1) * b) = -cutDiff Bd b c T (c + k * b) := by
    intro Bd B' M J c0 B0 alt T0 k hk
    have k1 : (k + 1) * b = k * b + b := by rw [Nat.add_mul, one_mul]
    have xz : ((c + k * b : ℕ) : ZMod b) = c := by
      rw [Nat.cast_add, Nat.cast_mul, self, mul_zero, add_zero]
    have cz : (c : ZMod b) ≠ 0 := fun e =>
      c0.ne' (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff c b).1 e) cb)
    have Tz : (T : ZMod b) ≠ 0 := fun e =>
      T0.ne' (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff T b).1 e) Tb)
    have x0 : 0 < c + k * b := by omega
    have x1 : ((c + k * b : ℕ) : ZMod b) ≠ 0 := by rwa [xz]
    have x2 : ((c + k * b : ℕ) : ZMod b) + T ≠ c := by
      rw [xz]
      exact fun e => Tz (add_left_cancel (e.trans (add_zero _).symm))
    have land : ((c + k * b : ℕ) : ZMod b) + b ≠ 0 := by rwa [xz, self, add_zero]
    have fit : c + k * b + b + b + T < Bd.l := by omega
    have a := cut_identity M cb Tb x0 x1 x2 b0 (Or.inr ⟨rfl, T0, c0⟩) fit land
      (J.higher _ b x0 x1 x2 b0 (Or.inr ⟨rfl, T0, c0⟩) fit land)
    have Bc : B' (c : ZMod b) = -B' 0 := by
      have := M.odd 0
      rwa [sub_zero] at this
    have BcT : B' ((c : ZMod b) + T) = -B' (-(T : ZMod b)) := by
      rw [show (c : ZMod b) + T = c - -(T : ZMod b) by ring, M.odd]
    rw [xz, self, add_zero, Bc, BcT, alt, show c + k * b + b = c + (k + 1) * b by omega] at a
    have : (2 * B' 0) * (cutDiff Bd b c T (c + k * b)
        + cutDiff Bd b c T (c + (k + 1) * b)) = 0 := by
      linear_combination -a
    rcases mul_eq_zero.1 this with z | z
    · exact absurd z (mul_ne_zero two_ne_zero B0)
    · linear_combination z
  -- `crow0`: the recurrence, the terminal zero of the other heading and the turn
  have split : b ∣ N - c := NL
  obtain ⟨Λ, hΛ⟩ := split
  have span : N = Λ * b + c := by rw [mul_comm]; omega
  have turnpos : ∀ k, c + k * b < N - b - T →
      ∃ j, 0 < j ∧ j < Λ ∧ N - b - T - (c + k * b) = j * b - T := by
    intro k hk
    have lt : (k + 1) * b < Λ * b := by
      rw [Nat.add_mul, one_mul]; omega
    have kΛ : k + 1 < Λ := Nat.lt_of_mul_lt_mul_right lt
    refine ⟨Λ - 1 - k, by omega, by omega, ?_⟩
    have : (Λ - 1 - k) * b + (k + 1) * b = Λ * b := by
      rw [← Nat.add_mul, show Λ - 1 - k + (k + 1) = Λ by omega]
    rw [Nat.add_mul k 1, one_mul] at this
    omega
  have quot : ∀ D, b ≤ D → D ≤ N - b → b ∣ D → ∃ J, 0 < J ∧ J < Λ ∧ J * b = D := by
    intro D h1 h2 ⟨J, hJ⟩
    refine ⟨J, ?_, ?_, by rw [hJ, mul_comm]⟩
    · refine Nat.pos_of_ne_zero fun e => ?_
      rw [e, mul_zero] at hJ
      omega
    · refine Nat.lt_of_mul_lt_mul_right (a := b) ?_
      rw [mul_comm J b]
      omega
  -- the terminal zeros from the two cuts
  have termA : 0 < T → ∀ J, J * b = A →
      (h.board 0 hreach).ent ((J * b : ℕ) - T) (J * b : ℕ) = 0 := by
    intro T0 J e
    rw [e, show ((A : ℕ) : ℤ) - T = ((A - T : ℕ) : ℤ) by omega]
    exact board_ent_cut cutA (by omega) (by omega) (by omega) (by omega)
  have termC : 0 < T → ∀ J, J * b = N - C →
      (h.rot.board 0 (reach_rot hreach)).ent ((J * b : ℕ) - T) (J * b : ℕ) = 0 := by
    intro T0 J e
    rw [ent_board_rot (h := h) (hreach := hreach), e,
      show (N : ℤ) - ((N - C : ℕ) : ℤ) = (C : ℕ) by omega,
      show (N : ℤ) - (((N - C : ℕ) : ℤ) - T) = ((C + T : ℕ) : ℤ) by omega]
    exact board_ent_cut cutC (by omega) (by omega) (by omega) (by omega)
  have neg : ∀ B' : ZMod b → HField, -B' (-(T : ZMod b)) = 3 * -B' 0 ↔
      B' (-(T : ZMod b)) = 3 * B' 0 := by
    intro B'
    rw [mul_neg, neg_inj]
  refine ⟨?_, ?_⟩
  · refine ⟨I.higher, I.diagonal, fun c0 B0 alt k hk => ?_, fun c0 B0 alt k hk =>
      row1 _ _ L I c0 B0 alt (T0of c0 B0 alt) k hk⟩
    rcases Nat.eq_zero_or_pos T with T0 | T0
    · exact T0diff _ _ T0
    change c + k * b < N - b - T at hk
    obtain ⟨j, j0, jΛ, ej⟩ := turnpos k hk
    obtain ⟨J, J0, JΛ, eJ⟩ := quot (N - C) (by omega) (by omega) bdC
    have v := row_vanish (Λ := Λ) (J := J) L' I' cb Tb T0 c0 (neg_ne_zero.2 B0)
      (fun e => alt ((neg B).1 e)) span J0 JΛ (termC T0 J eJ) j0 jΛ
    rw [cutDiff_turned (h := h) (hreach := hreach) b0 NZ, neg_eq_zero, ← ej] at v
    rwa [show N - b - T - (N - b - T - (c + k * b)) = c + k * b by omega] at v
  · refine ⟨I'.higher, I'.diagonal, fun c0 B0 alt k hk => ?_, fun c0 B0 alt k hk =>
      row1 _ _ L' I' c0 B0 alt
        (T0of c0 (neg_ne_zero.1 B0) ((neg B).1 alt)) k hk⟩
    rcases Nat.eq_zero_or_pos T with T0 | T0
    · exact T0diff _ _ T0
    change c + k * b < N - b - T at hk
    obtain ⟨j, j0, jΛ, ej⟩ := turnpos k hk
    obtain ⟨J, J0, JΛ, eJ⟩ := quot A bA AN bdA
    have v := row_vanish (Λ := Λ) (J := J) L I cb Tb T0 c0 (neg_ne_zero.1 B0)
      (fun e => alt ((neg B).2 e)) span J0 JΛ (termA T0 J eJ) j0 jΛ
    rw [cutDiff_turned (h := h) (hreach := hreach) b0 NZ, ej, v, neg_zero]

end SkewExistenceAyb.Boxes
