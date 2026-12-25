/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.PairShort
import SkewExistenceAyb.Placements.HeadSolve

/-!
# The reaches up to the width

`lem:two-offsets`, natural heads.  After the growth to `b` and the leaf alignment, every entry of
reach at least `b` with a private end vanishes, and the comparison descends through the reaches
`1 ≤ T ≤ c`.

* `privReloc_low`: a private start moves into the window at a short reach, by the forced solve on
  the head.
* `LeafTerm`: the one term of `eq:shifted-upper` at a short reach whose grade is at least `b`, an
  entry from the `b`-grid of reach `b + c`.
* `identAt_low`: `eq:shifted-upper` at a short reach.
* `natural_compared_all`: every positive reach is compared at `d`, on both headings, given
  `LeafTerm`.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Induction
  SkewExistenceAyb.FullDiagonal SkewGluing SkewRestorationClock SkewRestorationClock.Words Finset

variable {d b N H c Q : ℕ}

/-- **A private start moves into the window at a short reach.** -/
theorem privReloc_low {A : Diagram} (hA : IsConnectedSkew A) (hN : SkewGluing.span A = N)
    (H₁ : NaturalHead A N Q c b) (H₂ : NaturalHead (rotate A) N Q c b) (bQ : b ≤ Q)
    (dvd : b ∣ Q) (cb : c < b) (room : 2 * Q + 3 * b + c ≤ N) {T : ℕ} (T0 : 0 < T) (Tc : T ≤ c) :
    PrivReloc N b c (entryAt hA hN) T := by
  intro z zN zp
  have Q0 : (Q : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 dvd
  have z0 : 0 < z := Nat.pos_of_ne_zero fun e => zp (by rw [e, Nat.cast_zero])
  by_cases low : z < b
  · refine ⟨Q + z, ⟨by omega, by omega⟩, by rw [Nat.cast_add, Q0, zero_add], ?_⟩
    rw [entryAt_eq hA hN (by omega), entryAt_eq hA hN (by omega)]
    exact (relocate_open_all hA hN H₁ bQ cb (by omega) z0 low (by omega)).symm
  by_cases inside : z + T + b ≤ N
  · exact ⟨z, ⟨by omega, inside⟩, rfl, rfl⟩
  have zQ : Q ≤ z := by omega
  refine ⟨z - Q, ⟨by omega, by omega⟩, by rw [Nat.cast_sub zQ, Q0, sub_zero], ?_⟩
  rw [entryAt_eq hA hN (by omega), entryAt_eq hA hN (by omega)]
  exact (relocate_close_all hA hN H₂ bQ cb (by omega) (by omega) zQ (by omega)).symm

/-- **The term of `eq:shifted-upper` at a short reach whose grade is at least `b`** contributes
equally at two starts: at `u = b + c - T` the entry runs from the `b`-grid with reach `b + c`. -/
def LeafTerm (b : ℕ) (B : Board HField) (N h c : ℕ) (C : ℕ → ℕ → HField) : Prop :=
  ∀ T, 0 < T → T ≤ c → ∀ y y' : ℕ, InWindow N b T y → InWindow N b T y' → (y : ZMod b) = y' →
    (y : ZMod b) + T = c → ∀ r : ZMod b, (y : ZMod b) + r ≠ 0 →
    (B.arm (b + c - T) ((y : ℤ) + shift h r).toNat
        + B.arm (b + c - T) (N - ((h : ℤ) + shift h r).toNat)) * C (b + c) (y - (b + c - T))
      = (B.arm (b + c - T) ((y' : ℤ) + shift h r).toNat
        + B.arm (b + c - T) (N - ((h : ℤ) + shift h r).toNat)) * C (b + c) (y' - (b + c - T))

/-- **`eq:shifted-upper` at a short reach.** -/
theorem identAt_low [NeZero b] {B : Board HField} {F : ℕ → ZMod b → HField} {h : ℕ}
    {C : ℕ → ℕ → HField} (D : ListDomain B F N h c C) (h0 : 0 < h) (hb : h < b) (cp : 0 < c)
    (cb : c < b) (hc : c ≤ h) (large : ∀ T z, b + c < T → C T z = 0)
    (van : ∀ T z, b ≤ T → z + c < N → ((z : ZMod b) ≠ 0 ∨ (z : ZMod b) + T ≠ c) → C T z = 0)
    (leaf : LeafTerm b B N h c C) {T : ℕ} (T0 : 0 < T) (Tc : T ≤ c) :
    PairIdentAt F N h c C T := by
  intro y y' wy wy' same r priv grid
  refine pairIdent_at D h0 hb cp cb hc T0 y y' wy wy' same r priv grid fun u bu => ?_
  have s1 : -(h : ℤ) < shift h r := by unfold shift; omega
  have s2 : (h : ℤ) + shift h r ≤ b := by
    have := ZMod.val_lt (r + ((h - 1 : ℕ) : ZMod b))
    unfold shift; omega
  set t := ((h : ℤ) + shift h r).toNat with ht
  have tc : (t : ℤ) = h + shift h r := by omega
  have tb : t ≤ b := by omega
  have neg : ∀ x z : ℤ, x < 0 → ∀ m : ℕ, z = x + m → B.ent x z = 0 := fun x z x0 m e => by
    rw [e]
    exact D.neg x m x0
  -- the value at one start: only the entry from the `b`-grid of reach `b + c` survives
  have value : ∀ v : ℕ, InWindow N b T v → (v : ZMod b) = y → ∀ I : ℕ, (I : ℤ) = v + shift h r →
      B.arms (v : ℤ) T t I (v + T) u
        = (B.arm u I + B.arm u (B.l - t)) * B.ent ((v : ℤ) - u) (v + T : ℕ) := by
    intro v wv vy I hI
    have wv1 := wv.1
    have wv2 := wv.2
    have cI : (I : ZMod b) = (y : ZMod b) + r := by
      have c' := congrArg (Int.cast : ℤ → ZMod b) hI
      push_cast at c'
      rw [c', cast_shift h0, vy]
    have second : B.ent (I : ℤ) (((v + T : ℕ) : ℤ) + t - B.e + u) = 0 := by
      rw [show ((v + T : ℕ) : ℤ) + t - B.e + u = ((I + (T + u) : ℕ) : ℤ) by
        rw [D.e_eq]; push_cast; omega, D.ent]
      rcases lt_or_ge (b + c) (T + u) with big | small
      · exact large _ _ big
      exact van _ _ (by omega) (by omega) (Or.inl (by rw [cI]; exact priv))
    have third : B.ent ((t : ℤ) - T - u) t = 0 :=
      neg _ _ (by omega) (T + u) (by push_cast; ring)
    have fourth : B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t + T + u) = 0 := by
      change cint B.C _ ((B.l : ℤ) - ((B.l : ℤ) - t + T + u)) = 0
      unfold cint
      exact ite_eq_right (by omega)
    unfold Board.arms
    rw [second, third, fourth]
    ring
  have I1 : (((y : ℤ) + shift h r).toNat : ℤ) = y + shift h r := by
    have := wy.1
    omega
  have I2 : (((y' : ℤ) + shift h r).toNat : ℤ) = y' + shift h r := by
    have := wy'.1
    omega
  rw [value y wy rfl _ I1, value y' wy' same.symm _ I2]
  by_cases ex : u = b + c - T ∧ (y : ZMod b) + T = c
  · obtain ⟨eu, yc⟩ := ex
    have at_ : ∀ v : ℕ, InWindow N b T v → (v : ZMod b) = y →
        B.ent ((v : ℤ) - u) (v + T : ℕ) = C (b + c) (v - u) := by
      intro v wv vy
      have uv : u ≤ v := by
        have e : (v : ZMod b) = ((c - T : ℕ) : ZMod b) := by
          rw [Nat.cast_sub Tc, vy]
          linear_combination yc
        have m := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
        rw [Nat.mod_eq_of_lt (show c - T < b by omega)] at m
        have := wv.1
        have := Nat.div_add_mod v b
        have : b * 1 ≤ b * (v / b) :=
          Nat.mul_le_mul_left b (Nat.div_pos wv.1 (by omega))
        omega
      rw [show ((v : ℤ) - u) = ((v - u : ℕ) : ℤ) by omega,
        show v + T = v - u + (b + c) by omega, D.ent]
    rw [at_ y wy rfl, at_ y' wy' same.symm, D.l_eq, eu]
    exact leaf T T0 Tc y y' wy wy' same yc r priv
  -- otherwise the entry vanishes at both starts
  have zero : ∀ v : ℕ, InWindow N b T v → (v : ZMod b) = y →
      B.ent ((v : ℤ) - u) (v + T : ℕ) = 0 := by
    intro v wv vy
    have wv1 := wv.1
    have wv2 := wv.2
    rcases lt_or_ge v u with neg' | uv
    · exact neg _ _ (by omega) (T + u) (by push_cast; ring)
    rw [show ((v : ℤ) - u) = ((v - u : ℕ) : ℤ) by omega,
      show v + T = v - u + (T + u) by omega, D.ent]
    rcases lt_or_ge (b + c) (T + u) with big | small
    · exact large _ _ big
    refine van _ _ (by omega) (by omega) ?_
    by_contra none
    rw [not_or, not_not, not_not] at none
    obtain ⟨z0, ze⟩ := none
    have yT : (y : ZMod b) + T = c := by
      have e : ((v - u + (T + u) : ℕ) : ZMod b) = c := by rw [Nat.cast_add]; exact ze
      rw [show v - u + (T + u) = v + T by omega, Nat.cast_add, vy] at e
      exact e
    have e : ((T + u - b : ℕ) : ZMod b) = (c : ZMod b) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, sub_zero]
      rwa [z0, zero_add] at ze
    have m := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    rw [Nat.mod_eq_of_lt (show T + u - b < b by omega), Nat.mod_eq_of_lt cb] at m
    exact ex ⟨by omega, yT⟩
  rw [zero y wy rfl, zero y' wy' same.symm, mul_zero, mul_zero]

/-- **Every positive reach is compared at `d`** (`lem:two-offsets`, natural heads): on the word and
on its turn, two starts of the window congruent modulo `b` have the same entry unless both ends
are on the `d`-grid.  At the reach `c` that leaves the pairs `(x, x + c)` with `d ∣ x`. -/
theorem natural_compared_all {F G : Diagram} [NeZero d] [NeZero b] (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (H₁ : NaturalHead F N Q c b) (H₂ : NaturalHead (rotate F) N Q c b) (bQ : b ≤ Q)
    (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N) (short : ShortItems F (b + c))
    (Gr : OffsetGrowth Fu H d b)
    (leaf : LeafTerm b (h.turn.board (H + c) S.reach) N (H + c) c (entryAt h.left h.span_left))
    (leafT : LeafTerm b (h.turn.rot.board (H + c) (Placements.reach_rot S.reach)) N (H + c) c
      (entryAt (isConnectedSkew_rotate h.left) h.span_leftT)) :
    ∀ T, 0 < T → PairCompared S.dvd N c (entryAt h.left h.span_left) T ∧
      PairCompared S.dvd N c (entryAt (isConnectedSkew_rotate h.left) h.span_leftT) T := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have d0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have db : d ≤ b := Nat.le_of_dvd b0 S.dvd
  have c0 := S.width
  have step := S.step
  have cb : c < b := by omega
  have hb : H + c < b := by omega
  have h0 : 0 < H + c := by omega
  have hc : c ≤ H + c := Nat.le_add_left c H
  have cN : c < N := by omega
  have span : (N : ZMod d) = c := by
    have e : ((N - c : ℕ) : ZMod d) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (S.dvd.trans S.span.2)
    rwa [Nat.cast_sub S.span.1, sub_eq_zero] at e
  obtain ⟨B, L, B0⟩ := shorter_lists S
  have large := large_of_shortItems h.left h.span_left short
  obtain ⟨rel, rel', zrep, zrep', large', -, -⟩ := natural_data h S H₁ H₂ bQ dvd room large
  have H₁' : NaturalHead (rotate (rotate F)) N Q c b := by rwa [rotate_rotate]
  have van := fun T z (bT : b ≤ T) (zN : z + c < N) p =>
    natural_vanishing h S H₁ H₂ bQ dvd room short Gr (T := T) (z := z) bT zN p
  obtain ⟨D, Dr⟩ := natural_domains h S
  have turn : ∀ T y, y + T ≤ N → entryAt (isConnectedSkew_rotate h.left) h.span_leftT T y
      = entryAt h.left h.span_left T (N - y - T) :=
    fun T y f => entryAt_turn h.left h.span_left _ _ f
  have above := natural_compared_growth h S H₁ H₂ bQ dvd room large Gr dvd_rfl
  set C := entryAt h.left h.span_left with hC
  set C' := entryAt (isConnectedSkew_rotate h.left) h.span_leftT with hC'
  -- the comparison on private starts from the comparison on the window
  have private_ : ∀ (E : ℕ → ℕ → HField), PairReloc N b c E → (∀ T z, b + c < T → E T z = 0) →
      (∀ T, 0 < T → T ≤ c → PrivReloc N b c E T) → 
        (∀ T, c < T → PairCompared (dvd_refl b) N c E T) →
      ∀ T, 0 < T → (T ≤ c → PairCompared S.dvd N c E T) → PrivCompared S.dvd N c E T := by
    intro E relE largeE low aboveE T T0 cmp z z' zN z'N e zp off
    by_cases cT : c < T
    · exact compared_any (dvd_refl b) relE largeE cT (fun v : ZMod b => v ≠ 0 ∨ v + T ≠ c)
        (aboveE T cT) zN z'N e (Or.inl zp)
    obtain ⟨w, ww, we, wv⟩ := low T T0 (by omega) z zN zp
    obtain ⟨w', ww', we', wv'⟩ := low T T0 (by omega) z' z'N (by rwa [← e])
    have cast : ∀ m : ℕ, ((m : ZMod b).cast : ZMod d) = (m : ZMod d) := fun m =>
      ZMod.cast_natCast S.dvd m
    have ed : (w : ZMod d) = z := by rw [← cast w, we, cast]
    rw [← wv, ← wv']
    exact cmp (by omega) w w' ww ww' (by rw [we, we', e]) (by rwa [ed])
  have low := fun T (T0 : 0 < T) (Tc : T ≤ c) =>
    privReloc_low h.left h.span_left H₁ H₂ bQ dvd cb room T0 Tc
  have low' := fun T (T0 : 0 < T) (Tc : T ≤ c) =>
    privReloc_low (isConnectedSkew_rotate h.left) h.span_leftT H₂ H₁' bQ dvd cb room T0 Tc
  have all : ∀ n T, 0 < T → c + 1 - T = n →
      PairCompared S.dvd N c C T ∧ PairCompared S.dvd N c C' T := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      intro T T0 hn
      by_cases cT : c < T
      · have a := above T cT
        refine ⟨fun y y' wy wy' e off => a.1 y y' wy wy' e ?_,
          fun y y' wy wy' e off => a.2 y y' wy wy' e ?_⟩
        all_goals
          refine off.imp (fun p c' => p ?_) (fun p c' => p ?_)
          · have := congrArg (ZMod.castHom S.dvd (ZMod d)) c'
            rwa [map_natCast, map_zero] at this
          · have := congrArg (ZMod.castHom S.dvd (ZMod d)) c'
            rwa [map_add, map_natCast, map_natCast, map_natCast] at this
      have Tc : T ≤ c := by omega
      have ih : ∀ T', T < T' → PairCompared S.dvd N c C T' ∧ PairCompared S.dvd N c C' T' :=
        fun T' lt => IH (c + 1 - T') (by omega) T' (by omega) rfl
      have high : ∀ T', T < T' → PrivCompared S.dvd N c C T' := fun T' lt =>
        private_ C rel large low (fun T cT => (above T cT).1) T' (by omega) fun _ => (ih T' lt).1
      have high' : ∀ T', T < T' → PrivCompared S.dvd N c C' T' := fun T' lt =>
        private_ C' rel' large' low' (fun T cT => (above T cT).2) T' (by omega)
          fun _ => (ih T' lt).2
      have ident := identAt_low D h0 hb c0 cb hc large
        (fun T z bT zN p => (van T z bT zN p).1) leaf T0 Tc
      have identr := identAt_low Dr h0 hb c0 cb hc large'
        (fun T z bT zN p => (van T z bT zN p).2) leafT T0 Tc
      have ident' : PairIdentAt Fu N (H + c) c C' T := by
        intro y y' wy wy' same r priv grid
        have o := identr y y' wy wy' same r priv grid
        rw [← neg_eq_zero, ← sum_neg_distrib] at o
        refine Eq.trans (sum_congr rfl fun u _ => ?_) o
        ring
      have priv := low T T0 Tc
      have priv' := low' T T0 Tc
      have two := pairs_two_private L B0 cb hb hc large T0 (fun _ => priv) ident high
      have two' := pairs_two_private L B0 cb hb hc large' T0 (fun _ => priv') ident' high'
      have here := privTwo_of S.dvd priv two
      have here' := privTwo_of S.dvd priv' two'
      have mix := fun y y' wy wy' e py pe =>
        pairs_mixed L B0 cb hb hc cN zrep (T := T) T0 ident here high y y' wy wy' e py pe
      have mix' := fun y y' wy wy' e py pe =>
        pairs_mixed L B0 cb hb hc cN zrep' (T := T) T0 ident' here' high' y y' wy wy' e py pe
      -- the turn of a start of the window
      have back : ∀ y : ℕ, InWindow N b T y → InWindow N b T (N - y - T) ∧
          ((N - y - T : ℕ) : ZMod d) = c - y - T := by
        intro y wy
        have w1 := wy.1
        have w2 := wy.2
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), span]
      have sameb : ∀ y y' : ℕ, InWindow N b T y → InWindow N b T y' → (y : ZMod b) = y' →
          ((N - y - T : ℕ) : ZMod b) = (N - y' - T : ℕ) := by
        intro y y' wy wy' e
        have w2 := wy.2
        have w2' := wy'.2
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
          Nat.cast_sub (by omega), e]
      have finish : ∀ (E E' : ℕ → ℕ → HField) (_ : ∀ y, y + T ≤ N → E' T y = E T (N - y - T))
          (_ : ∀ y y' : ℕ, InWindow N b T y → InWindow N b T y' → (y : ZMod b) = y' →
            (y : ZMod d) ≠ 0 → (y : ZMod d) + T ≠ c → E T y = E T y')
          (_ : ∀ y y' : ℕ, InWindow N b T y → InWindow N b T y' → (y : ZMod b) = y' →
            (y : ZMod d) ≠ 0 → (y : ZMod d) + T = c → E T y = E T y')
          (_ : ∀ y y' : ℕ, InWindow N b T y → InWindow N b T y' → (y : ZMod b) = y' →
            (y : ZMod d) ≠ 0 → (y : ZMod d) + T = c → E' T y = E' T y'),
          PairCompared S.dvd N c E T := by
        intro E E' tu twoE mixE mixE' y y' wy wy' e off
        have w2 := wy.2
        have w2' := wy'.2
        by_cases py : (y : ZMod d) = 0
        swap
        · by_cases pe : (y : ZMod d) + T = c
          · exact mixE y y' wy wy' e py pe
          · exact twoE y y' wy wy' e py pe
        have pe : (y : ZMod d) + T ≠ c := off.resolve_left fun h' => h' py
        obtain ⟨wz, ze⟩ := back y wy
        obtain ⟨wz', -⟩ := back y' wy'
        have z0 : ((N - y - T : ℕ) : ZMod d) ≠ 0 := by
          rw [ze]
          intro h'
          exact pe (by linear_combination -h')
        have zc : ((N - y - T : ℕ) : ZMod d) + T = c := by
          rw [ze, py]
          ring
        have := mixE' _ _ wz wz' (sameb y y' wy wy' e) z0 zc
        have w1 := wz.2
        have w1' := wz'.2
        rw [tu _ (by omega), tu _ (by omega), show N - (N - y - T) - T = y by omega,
          show N - (N - y' - T) - T = y' by omega] at this
        exact this
      have turn' : ∀ y, y + T ≤ N → C T y = C' T (N - y - T) := fun y yN => by
        rw [turn T _ (by omega), show N - (N - y - T) - T = y by omega]
      exact ⟨finish C C' (turn T) two mix mix', finish C' C turn' two' mix' mix⟩
  exact fun T T0 => all _ T T0 rfl

end SkewExistenceAyb.Placements
