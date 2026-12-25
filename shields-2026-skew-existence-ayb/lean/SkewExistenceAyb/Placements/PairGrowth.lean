/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.NaturalCase

/-!
# The growth of the grid on pairs of starts

`lem:two-offsets`: `eq:reach-increment` and the step `D → D'` for differences given on pairs of
starts, and natural heads carried from `d` to `b`.

* `pairs_reach_increment`, `pairs_growth_step`, `pairs_compared_next`.
* `pairs_compared_growth`: along `OffsetGrowth`.
* `natural_compared_growth`: every reach above `c` is compared at every grid reached.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Induction
  SkewExistenceAyb.FullDiagonal SkewGluing SkewRestorationClock SkewRestorationClock.Words Finset

variable {D E b : ℕ} {K : Type*} [Field K] [CharZero K] {F : ℕ → ZMod b → K} {N h c : ℕ}
  {C C' : ℕ → ℕ → K}

/-- **`eq:reach-increment` on pairs.**  If off the `D`-grid all pairs of reach at least `T - i`
agree, and off the `E`-grid all pairs of reach above `T`, then a nonzero pair of reach `T` on the
`D`-grid makes the list of grade `i` invariant under its class off the `D`-grid. -/
theorem pairs_reach_increment [NeZero b] (hDE : D ∣ E) (hEb : E ∣ b) (hDb : D ∣ b)
    (h0 : 0 < h) (hb : h < b) (hc : c ≤ h) (rel : PairReloc N b c C) (zrep : PairZero N b c C)
    (large : ∀ T z, b + c < T → C T z = 0) (ident : PairIdent F N h c C) {T i : ℕ}
    (i0 : 0 < i) (iD : i < D) (ci : c < T - i) (y y' : ℕ) (wy : InWindow N b T y)
    (wy' : InWindow N b T y') (same : (y : ZMod b) = y') (yD : (y : ZMod D) = 0)
    (level : ∀ T', T - i ≤ T' → ∀ z z' : ℕ, InWindow N b T' z → InWindow N b T' z' →
      (z : ZMod b) = z' → (z : ZMod D) ≠ 0 → C T' z = C T' z')
    (higher : ∀ T', T < T' → ∀ z z' : ℕ, InWindow N b T' z → InWindow N b T' z' →
      (z : ZMod b) = z' → (z : ZMod E) ≠ 0 → C T' z = C T' z')
    (per : ∀ w r : ZMod b, ZMod.castHom hEb (ZMod E) w = 0 → ZMod.castHom hDb (ZMod D) r ≠ 0 →
      F i (r + w) = F i r)
    (ne : C T y ≠ C T y') (z : ZMod b) (hz : ZMod.castHom hDb (ZMod D) z ≠ 0) :
    F i (z + (y : ZMod b)) = F i z := by
  classical
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have ib : i < b := lt_of_lt_of_le iD (Nat.le_of_dvd b0 hDb)
  set εD := ZMod.castHom hDb (ZMod D) with hεD
  set εE := ZMod.castHom hEb (ZMod E) with hεE
  have εDn : ∀ m : ℕ, εD (m : ZMod b) = (m : ZMod D) := fun m => map_natCast εD m
  have εEn : ∀ m : ℕ, εE (m : ZMod b) = (m : ZMod E) := fun m => map_natCast εE m
  have comp : ∀ w, εE w = εE z → εD w = εD z := by
    intro w hw
    have e : (ZMod.castHom hDE (ZMod D)).comp εE = εD := RingHom.ext_zmod _ _
    rw [← e, RingHom.comp_apply, RingHom.comp_apply, hw]
  set x : ZMod b := (y : ZMod b) with hx
  have hxD : εD x = 0 := by rw [hx, εDn, yD]
  have iD0 : (i : ZMod D) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h' => absurd (Nat.le_of_dvd i0 h') (not_le.2 iD)
  have wy1 := wy.1
  have wy2 := wy.2
  have wy1' := wy'.1
  have wy2' := wy'.2
  have wi : InWindow N b (T - i) (y + i) := ⟨by omega, by omega⟩
  have wi' : InWindow N b (T - i) (y' + i) := ⟨by omega, by omega⟩
  have samei : ((y + i : ℕ) : ZMod b) = (y' + i : ℕ) := by
    rw [Nat.cast_add, Nat.cast_add, ← hx, same]
  set S : Finset (ZMod b) := Finset.univ.filter (fun r => εE (r + i) = εE z) with hS
  have hmem : ∀ r, r ∈ S ↔ εE (r + i) = εE z := fun r => by simp [hS]
  have hSne : S.Nonempty := ⟨z - i, (hmem _).2 (by rw [sub_add_cancel])⟩
  have off : ∀ r ∈ S, εD r + (i : ZMod D) ≠ 0 := by
    intro r hr
    have := comp _ ((hmem r).1 hr)
    rw [map_add, map_natCast] at this
    rwa [this]
  have facts : ∀ r : ZMod b, -(h : ℤ) < shift h r ∧ (h : ℤ) + shift h r ≤ b := fun r => by
    have := ZMod.val_lt (r + ((h - 1 : ℕ) : ZMod b))
    unfold shift
    omega
  have castI : ∀ (r : ZMod b) (v : ℕ), b ≤ v →
      ((((v : ℤ) + shift h r).toNat : ℕ) : ZMod b) = (v : ZMod b) + r := by
    intro r v bv
    have := facts r
    have c' := congrArg (Int.cast : ℤ → ZMod b)
      (Int.toNat_of_nonneg (show (0 : ℤ) ≤ v + shift h r by omega))
    push_cast at c'
    rw [c', cast_shift h0]
  -- pairs of one class off the `D`-grid agree from reach `T - i` on
  have agree : ∀ T', T - i ≤ T' → ∀ z₁ z₂ : ℕ, z₁ + c < N → z₂ + c < N → (z₁ : ZMod b) = z₂ →
      (z₁ : ZMod D) ≠ 0 → C T' z₁ = C T' z₂ := fun T' le z₁ z₂ h1 h2 e o =>
    compared_any hDb rel large (by omega) (fun v => v ≠ 0) (level T' le) h1 h2 e o
  have id : ∀ r ∈ S, ∑ u ∈ Finset.range b,
      (F u (x + i + r) - F u (r + u))
        * (C (T - i + u) (y + i - u) - C (T - i + u) (y' + i - u)) = 0 := by
    intro r hr
    have := facts r
    have priv : ((y + i : ℕ) : ZMod b) + r ≠ 0 := fun c' => off r hr (by
      have := congrArg εD c'
      rw [map_add, εDn, map_zero, Nat.cast_add, yD, zero_add] at this
      rwa [add_comm])
    have row : ∀ v : ℕ, InWindow N b (T - i) v → (v : ZMod b) = (y + i : ℕ) →
        ((((v : ℤ) + shift h r).toNat : ℕ) : ZMod D) = (i : ZMod D) + εD r := by
      intro v wv vy
      rw [← εDn, castI r v wv.1, map_add, vy, Nat.cast_add, map_add, εDn, εDn, yD, zero_add]
    have vals : ∀ v : ℕ, v = y + i ∨ v = y' + i →
        InWindow N b (T - i) v ∧ (v : ZMod b) = (y + i : ℕ) := by
      rintro v (rfl | rfl)
      · exact ⟨wi, rfl⟩
      · exact ⟨wi', samei.symm⟩
    have o := ident (T - i) ci (y + i) (y' + i) wi wi' samei r priv fun grid v hv => by
      obtain ⟨wv, vy⟩ := vals v hv
      obtain ⟨v1, v2⟩ := wv
      set H := h - c with hH
      set t := ((h : ℤ) + shift h r).toNat with ht
      set w := ((v : ℤ) + shift h r).toNat with hw
      have tc : (t : ℤ) = h + shift h r := by omega
      have wt : (w : ZMod b) = (t : ZMod b) - (T - i + H : ℕ) := by
        have c' := congrArg (Int.cast : ℤ → ZMod b) tc
        push_cast at c'
        rw [cast_shift h0] at c'
        rw [castI r v v1, vy, Nat.cast_add (T - i), hH, Nat.cast_sub hc, c']
        linear_combination grid
      have wd : (w : ZMod D) ≠ 0 := by
        rw [row v ⟨v1, v2⟩ vy, add_comm]
        exact off r hr
      have wN : w + c < N := by omega
      unfold gridFix
      split_ifs with le
      · refine agree _ (by omega) w _ wN (by omega) ?_ wd
        rw [wt, Nat.sub_sub, Nat.cast_sub le]
      · obtain ⟨m, mN, mz, m0⟩ := zrep (T - i + H) t (by omega) (by omega) (by omega)
        rw [agree _ (by omega) w m wN mN (by rw [wt, mz]) wd, m0]
    have zero : ∀ u ∈ range b,
        (F u (((y + i : ℕ) : ZMod b) + (T - i : ℕ) - h + u) + F u (r + u))
          * (C (T - i + u) (((y + i : ℕ) : ℤ) + shift h r).toNat
            - C (T - i + u) (((y' + i : ℕ) : ℤ) + shift h r).toNat) = 0 := by
      intro u _
      refine mul_eq_zero_of_right _ (sub_eq_zero.2 (agree _ (by omega) _ _ (by omega) (by omega)
        (by rw [castI r _ wi.1, castI r _ wi'.1, samei]) ?_))
      rw [row _ wi rfl, add_comm]
      exact off r hr
    refine Eq.trans (sum_congr rfl fun u hu => ?_) o
    rw [zero u hu, add_zero, Nat.cast_add]
  have total := Finset.sum_eq_zero id
  rw [Finset.sum_comm, Finset.sum_eq_single i] at total
  rotate_left
  · intro u ub ui
    have ub' := mem_range.1 ub
    by_cases h0' : C (T - i + u) (y + i - u) - C (T - i + u) (y' + i - u) = 0
    · simp only [h0', mul_zero, Finset.sum_const_zero]
    have uN : y + i - u + c < N := by omega
    have uN' : y' + i - u + c < N := by omega
    have e : ((y + i - u : ℕ) : ZMod b) = (y' + i - u : ℕ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), samei]
    have onD : ((y + i - u : ℕ) : ZMod D) = 0 := by
      by_contra c'
      exact h0' (sub_eq_zero.2 (agree _ (by omega) _ _ uN uN' e c'))
    have iu : ((i : ℕ) : ZMod D) = u := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, yD, zero_add, sub_eq_zero] at onD
      exact onD
    have gt : i < u := by
      by_contra c'
      have : ((i - u : ℕ) : ZMod D) = 0 := by rw [Nat.cast_sub (by omega), iu, sub_self]
      rw [ZMod.natCast_eq_zero_iff] at this
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    have onE : ((y + i - u : ℕ) : ZMod E) = 0 := by
      by_contra c'
      exact h0' (sub_eq_zero.2 (compared_any hEb rel large (by omega) (fun v => v ≠ 0)
        (higher (T - i + u) (by omega)) uN uN' e c'))
    have hy : εE (x + i - u) = 0 := by
      have : ((y + i - u : ℕ) : ZMod b) = x + i - u := by
        rw [Nat.cast_sub (by omega), Nat.cast_add]
      rw [← this, εEn, onE]
    have perm : ∑ r ∈ S, F u (x + i + r) = ∑ r ∈ S, F u (r + u) := by
      refine Finset.sum_equiv (Equiv.addRight (x + i - u)) (fun r => ?_) (fun r _ => ?_)
      · rw [hmem, hmem, Equiv.coe_addRight,
          show r + (x + i - u) + i = r + i + (x + i - u) by ring, map_add εE (r + i), hy,
          add_zero]
      · rw [Equiv.coe_addRight]
        congr 1
        ring
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, perm, sub_self, zero_mul]
  · intro c'
    exact absurd (Finset.mem_range.2 ib) c'
  have lead : ∀ r ∈ S, (F i (x + i + r) - F i (r + i))
        * (C (T - i + i) (y + i - i) - C (T - i + i) (y' + i - i))
      = (F i (z + x) - F i z) * (C T y - C T y') := by
    intro r hr
    have hr' := (hmem r).1 hr
    have hw : εE (r + i - z) = 0 := by rw [map_sub, hr', sub_self]
    have p1 := per _ z hw hz
    have p2 := per _ (z + x) hw (by rw [map_add, hxD, add_zero]; exact hz)
    rw [show z + (r + i - z) = r + i by ring] at p1
    rw [show z + x + (r + i - z) = x + i + r by ring] at p2
    rw [p1, p2, Nat.sub_add_cancel (by omega : i ≤ T), Nat.add_sub_cancel, Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl lead, Finset.sum_const, nsmul_eq_mul] at total
  rcases mul_eq_zero.1 total with t0 | t0
  · exact absurd t0 (Nat.cast_ne_zero.2 hSne.card_pos.ne')
  · exact sub_eq_zero.1 ((mul_eq_zero.1 t0).resolve_right (sub_ne_zero.2 ne))

/-- **The growth step on pairs**: every pair of reach at least `D + c` agrees off the `E`-grid. -/
theorem pairs_growth_step [NeZero b] (hDE : D ∣ E) (hEb : E ∣ b) (hDb : D ∣ b) (h0 : 0 < h)
    (hb : h < b) (hc : c ≤ h) (rel : PairReloc N b c C) (zrep : PairZero N b c C)
    (large : ∀ T z, b + c < T → C T z = 0) (ident : PairIdent F N h c C)
    (refl : ∀ i < D, ∀ w : ZMod b, F i ((c : ZMod b) - h + i - w) = -F i w)
    (level : ∀ T, c < T → PairCompared hDb N c C T)
    (per : ∀ i, 0 < i → i < D → ∀ w r : ZMod b, ZMod.castHom hEb (ZMod E) w = 0 →
      ZMod.castHom hDb (ZMod D) r ≠ 0 → F i (r + w) = F i r)
    (grow : ∀ x : ZMod b, ZMod.castHom hDb (ZMod D) x = 0 →
      (∀ i, 0 < i → i < D → ∀ z : ZMod b,
        (ZMod.castHom hDb (ZMod D) z ≠ 0 ∨ (i : ZMod D) + c - h ≠ 0) → F i (z + x) = F i z) →
      ZMod.castHom hEb (ZMod E) x = 0) :
    ∀ T, D + c ≤ T → ∀ y y' : ℕ, InWindow N b T y → InWindow N b T y' → (y : ZMod b) = y' →
      (y : ZMod E) ≠ 0 → C T y = C T y' := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have D0 : 0 < D := Nat.pos_of_ne_zero fun e => by
    subst e
    exact NeZero.ne b (Nat.eq_zero_of_zero_dvd hDb)
  have all : ∀ n T, D + c ≤ T → b + c + 1 - T = n → ∀ y y' : ℕ, InWindow N b T y →
      InWindow N b T y' → (y : ZMod b) = y' → (y : ZMod E) ≠ 0 → C T y = C T y' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      intro T hT hn y y' wy wy' same yE
      by_cases big : b + c < T
      · rw [large T y big, large T y' big]
      by_contra ne
      have cT : c < T := by omega
      have yD : (y : ZMod D) = 0 := by
        by_contra c'
        exact ne (level T cT y y' wy wy' same (Or.inl c'))
      have εD : ∀ m : ℕ, ZMod.castHom hDb (ZMod D) (m : ZMod b) = (m : ZMod D) :=
        fun m => map_natCast _ m
      have εE : ∀ m : ℕ, ZMod.castHom hEb (ZMod E) (m : ZMod b) = (m : ZMod E) :=
        fun m => map_natCast _ m
      refine yE ?_
      rw [← εE]
      refine grow _ (by rw [εD, yD]) fun i i0 iD z hz => ?_
      have inc : ∀ z : ZMod b, ZMod.castHom hDb (ZMod D) z ≠ 0 → F i (z + (y : ZMod b)) = F i z :=
        fun z hz => pairs_reach_increment hDE hEb hDb h0 hb hc rel zrep large ident (T := T) i0 iD
          (by omega) y y' wy wy' same yD
          (fun T' le z z' wz wz' e o => level T' (by omega) z z' wz wz' e (Or.inl o))
          (fun T' lt z z' wz wz' e o => IH (b + c + 1 - T') (by omega) T' (by omega) rfl z z' wz
            wz' e o)
          (per i i0 iD) ne z hz
      by_cases hz0 : ZMod.castHom hDb (ZMod D) z = 0
      swap
      · exact inc z hz0
      have hH := hz.resolve_left (fun c' => c' hz0)
      set x : ZMod b := (y : ZMod b) with hx
      set w : ZMod b := (c : ZMod b) - h + i - z - x with hw
      have hwD : ZMod.castHom hDb (ZMod D) w ≠ 0 := by
        have hxD : ZMod.castHom hDb (ZMod D) x = 0 := by rw [hx, εD, yD]
        rw [hw, map_sub, map_sub, hz0, hxD, sub_zero, sub_zero, map_add, map_sub, map_natCast,
          map_natCast, map_natCast]
        intro e
        exact hH (by linear_combination e)
      have e1 := refl i iD (z + x)
      have e2 := refl i iD z
      rw [show (c : ZMod b) - h + i - (z + x) = w by rw [hw]; ring] at e1
      rw [show (c : ZMod b) - h + i - z = w + x by rw [hw]; ring, inc w hwD, e1] at e2
      exact neg_injective e2
  exact fun T hT => all _ T hT rfl

/-- **From `D` to `E` on both headings.** -/
theorem pairs_compared_next [NeZero b] (hDE : D ∣ E) (hEb : E ∣ b) (hDb : D ∣ b) (h0 : 0 < h)
    (hb : h < b) (hc : c ≤ h) (hN : (N : ZMod E) = c) (rel : PairReloc N b c C)
    (rel' : PairReloc N b c C') (zrep : PairZero N b c C) (zrep' : PairZero N b c C')
    (large : ∀ T z, b + c < T → C T z = 0) (large' : ∀ T z, b + c < T → C' T z = 0)
    (ident : PairIdent F N h c C) (ident' : PairIdent F N h c C')
    (turn : ∀ T y, y + T ≤ N → C' T y = C T (N - y - T))
    (refl : ∀ i < D, ∀ w : ZMod b, F i ((c : ZMod b) - h + i - w) = -F i w)
    (level : ∀ T, c < T → PairCompared hDb N c C T ∧ PairCompared hDb N c C' T)
    (per : ∀ i, 0 < i → i < D → ∀ w r : ZMod b, ZMod.castHom hEb (ZMod E) w = 0 →
      ZMod.castHom hDb (ZMod D) r ≠ 0 → F i (r + w) = F i r)
    (grow : ∀ x : ZMod b, ZMod.castHom hDb (ZMod D) x = 0 →
      (∀ i, 0 < i → i < D → ∀ z : ZMod b,
        (ZMod.castHom hDb (ZMod D) z ≠ 0 ∨ (i : ZMod D) + c - h ≠ 0) → F i (z + x) = F i z) →
      ZMod.castHom hEb (ZMod E) x = 0) :
    ∀ T, c < T → PairCompared hEb N c C T ∧ PairCompared hEb N c C' T := by
  intro T cT
  have step := pairs_growth_step hDE hEb hDb h0 hb hc rel zrep large ident refl
    (fun T' lt => (level T' lt).1) per grow
  have step' := pairs_growth_step hDE hEb hDb h0 hb hc rel' zrep' large' ident' refl
    (fun T' lt => (level T' lt).2) per grow
  -- off the `D`-grid at either end there is nothing to prove
  have far : ∀ y : ℕ, ¬((y : ZMod D) ≠ 0 ∨ (y : ZMod D) + T ≠ c) → D + c ≤ T := by
    intro y off
    push Not at off
    have e : (T : ZMod D) = c := by
      have := off.2
      rwa [off.1, zero_add] at this
    rw [ZMod.natCast_eq_natCast_iff] at e
    have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' cT.le).1 e.symm)
    omega
  have both : ∀ (A A' : ℕ → ℕ → K), (∀ T, c < T → PairCompared hDb N c A T) →
      (∀ T, D + c ≤ T → ∀ y y' : ℕ, InWindow N b T y → InWindow N b T y' → (y : ZMod b) = y' →
        (y : ZMod E) ≠ 0 → A T y = A T y') →
      (∀ T, D + c ≤ T → ∀ y y' : ℕ, InWindow N b T y → InWindow N b T y' → (y : ZMod b) = y' →
        (y : ZMod E) ≠ 0 → A' T y = A' T y') →
      (∀ y, y + T ≤ N → A' T y = A T (N - y - T)) → PairCompared hEb N c A T := by
    intro A A' lv s s' tu y y' wy wy' same off
    by_cases offD : (y : ZMod D) ≠ 0 ∨ (y : ZMod D) + T ≠ c
    · exact lv T cT y y' wy wy' same offD
    have DT := far y offD
    by_cases yE : (y : ZMod E) = 0
    swap
    · exact s T DT y y' wy wy' same yE
    have pe : (y : ZMod E) + T ≠ c := off.resolve_left fun h' => h' yE
    have w1 := wy.1
    have w2 := wy.2
    have w1' := wy'.1
    have w2' := wy'.2
    have turnE : ((N - y - T : ℕ) : ZMod E) ≠ 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hN, yE, sub_zero]
      intro h'
      exact pe (by rw [yE, zero_add]; linear_combination -h')
    have sameT : ((N - y - T : ℕ) : ZMod b) = (N - y' - T : ℕ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Nat.cast_sub (by omega), same]
    have := s' T DT (N - y - T) (N - y' - T) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ sameT
      turnE
    rw [tu _ (by omega), tu _ (by omega), show N - (N - y - T) - T = y by omega,
      show N - (N - y' - T) - T = y' by omega] at this
    exact this
  have turn' : ∀ y, y + T ≤ N → C T y = C' T (N - y - T) := fun y yN => by
    rw [turn T _ (by omega), show N - (N - y - T) - T = y by omega]
  exact ⟨both C C' (fun T' lt => (level T' lt).1) step step' (turn T),
    both C' C (fun T' lt => (level T' lt).2) step' step turn'⟩

/-- **Along the growth of `lem:two-offsets`**: compared at `d` implies compared at every grid
reached. -/
theorem pairs_compared_growth [NeZero b] {d H : ℕ} {F : ℕ → ZMod b → HField}
    {C C' : ℕ → ℕ → HField} (hdb : d ∣ b) (Hd : H < d) (hH : h = H + c)
    (h0 : 0 < h) (hb : h < b) (hN : ((N : ℕ) : ZMod b) = c) (rel : PairReloc N b c C)
    (rel' : PairReloc N b c C') (zrep : PairZero N b c C) (zrep' : PairZero N b c C')
    (large : ∀ T z, b + c < T → C T z = 0) (large' : ∀ T z, b + c < T → C' T z = 0)
    (ident : PairIdent F N h c C) (ident' : PairIdent F N h c C')
    (turn : ∀ T y, y + T ≤ N → C' T y = C T (N - y - T))
    (refl : ∀ u < b, ∀ z : ZMod b, F u (u - H - z) = -F u z)
    (base : ∀ T, c < T → PairCompared hdb N c C T ∧ PairCompared hdb N c C' T)
    (G : OffsetGrowth F H d D) (hDb : D ∣ b) (dD : d ∣ D) :
    ∀ T, c < T → PairCompared hDb N c C T ∧ PairCompared hDb N c C' T := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have dvdD : ∀ D, OffsetGrowth F H d D → d ∣ D := by
    intro D G
    induction G with
    | base => exact dvd_rfl
    | step _ DE _ _ _ ih => exact ih.trans DE
  clear dD
  induction G with
  | base => exact base
  | @step D E prev DE Eb keeps least ih =>
    have hD : D ∣ b := DE.trans Eb
    have dD := dvdD D prev
    have D0 : 0 < D := Nat.pos_of_ne_zero fun e => by
      subst e
      exact NeZero.ne b (Nat.eq_zero_of_zero_dvd hD)
    have HD : H < D := lt_of_lt_of_le Hd (Nat.le_of_dvd D0 dD)
    have Db : D ≤ b := Nat.le_of_dvd b0 hD
    have NE : ((N : ℕ) : ZMod E) = c := by
      have := congrArg (ZMod.castHom Eb (ZMod E)) hN
      rwa [map_natCast, map_natCast] at this
    have εD : ∀ m : ℕ, ZMod.castHom hD (ZMod D) (m : ZMod b) = (m : ZMod D) :=
      fun m => map_natCast _ m
    refine pairs_compared_next DE Eb hD h0 hb (by omega) NE rel rel' zrep zrep' large large'
      ident ident' turn ?_ (ih hD) ?_ ?_
    · intro i iD w
      have := refl i (lt_of_lt_of_le iD Db) w
      rwa [show (c : ZMod b) - h + i - w = i - H - w by rw [hH, Nat.cast_add]; ring]
    · intro i i0 iD w r wE rD
      -- `w` is a multiple of `E`
      have Ew : E ∣ w.val := by
        have e : (ZMod.castHom Eb (ZMod E)) w = (w.val : ZMod E) := by
          rw [ZMod.castHom_apply, ← ZMod.natCast_val]
        rw [e, ZMod.natCast_eq_zero_iff] at wE
        exact wE
      obtain ⟨k, hk⟩ := Ew
      have wk : w = (k : ZMod b) * E := by
        rw [← ZMod.natCast_zmod_val w, hk, Nat.cast_mul, mul_comm]
      have shiftE : ∀ n : ℕ, F i (r + (n : ZMod b) * E) = F i r := by
        intro n
        induction n with
        | zero => rw [Nat.cast_zero, zero_mul, add_zero]
        | succ n ih' =>
          rw [show r + ((n + 1 : ℕ) : ZMod b) * E = r + (n : ZMod b) * E + E by push_cast; ring,
            keeps i i0 iD _ fun _ => ?_, ih']
          have e0 : ZMod.castHom (DE.trans Eb) (ZMod D) ((n : ZMod b) * E) = 0 := by
            rw [map_mul, map_natCast, map_natCast,
              (ZMod.natCast_eq_zero_iff _ _).2 DE, mul_zero]
          rw [map_add, e0, add_zero]
          exact rD
      rw [wk, shiftE]
    · intro x xD inv
      -- the period generated by `x` and `b` is preserved, so `E` divides it
      set g := Nat.gcd x.val b with hg
      have gb : g ∣ b := Nat.gcd_dvd_right _ _
      have Dx : D ∣ x.val := by
        have e : (ZMod.castHom hD (ZMod D)) x = (x.val : ZMod D) := by
          rw [ZMod.castHom_apply, ← ZMod.natCast_val]
        rw [e, ZMod.natCast_eq_zero_iff] at xD
        exact xD
      have Dg : D ∣ g := Nat.dvd_gcd Dx hD
      obtain ⟨n, hn⟩ : ∃ n : ℕ, (g : ZMod b) = n * x := by
        refine ⟨((Nat.gcdA x.val b : ℤ) : ZMod b).val, ?_⟩
        rw [ZMod.natCast_zmod_val]
        have := congrArg (Int.cast : ℤ → ZMod b) (Nat.gcd_eq_gcd_ab x.val b)
        push_cast at this
        rw [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero] at this
        rw [hg, this, mul_comm]
      have Eg : E ∣ g := by
        refine least g Dg gb fun u u0 uD r off => ?_
        have many : ∀ m : ℕ, F u (r + (m : ZMod b) * x) = F u r := by
          intro m
          induction m with
          | zero => rw [Nat.cast_zero, zero_mul, add_zero]
          | succ m ih' =>
            rw [show r + ((m + 1 : ℕ) : ZMod b) * x = r + (m : ZMod b) * x + x by
              push_cast; ring, inv u u0 uD _ ?_, ih']
            by_cases uH : u = H
            · refine Or.inl ?_
              rw [map_add, map_mul, xD, mul_zero, add_zero]
              exact off uH
            refine Or.inr fun e => uH ?_
            have e' : (u : ZMod D) = H := by
              rw [hH, Nat.cast_add] at e
              linear_combination e
            rw [ZMod.natCast_eq_natCast_iff] at e'
            exact e'.eq_of_lt_of_lt uD HD
        rw [hn]
        exact many n
      have Ex : E ∣ x.val := Eg.trans (Nat.gcd_dvd_left _ _)
      rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.natCast_eq_zero_iff]
      exact Ex

/-- **Natural heads along the growth** (`lem:two-offsets`): every reach above `c` is compared at
every grid reached, on the word and on its turn. -/
theorem natural_compared_growth {F G : Diagram} {N H c d Q D : ℕ} [NeZero d] [NeZero b]
    (h : Coequal F G N) {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (H₁ : NaturalHead F N Q c b) (H₂ : NaturalHead (rotate F) N Q c b) (bQ : b ≤ Q)
    (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (large : ∀ T z, b + c < T → entryAt h.left h.span_left T z = 0)
    (Gr : OffsetGrowth Fu H d D) (hDb : D ∣ b) :
    ∀ T, c < T → PairCompared hDb N c (entryAt h.left h.span_left) T ∧
      PairCompared hDb N c (entryAt (isConnectedSkew_rotate h.left) h.span_leftT) T := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have d0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have db : d ≤ b := Nat.le_of_dvd b0 S.dvd
  have c0 := S.width
  have step := S.step
  obtain ⟨rel, rel', zrep, zrep', large', ident, ident'⟩ :=
    natural_data h S H₁ H₂ bQ dvd room large
  have Nb : (N : ZMod b) = c := by
    have e : ((N - c : ℕ) : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.span.2
    rwa [Nat.cast_sub S.span.1, sub_eq_zero] at e
  exact pairs_compared_growth (H := H) S.dvd (by omega) rfl (by omega) (by omega) Nb rel rel'
    zrep zrep' large large' ident ident' (fun T y f => entryAt_turn h.left h.span_left _ _ f)
    S.reflect (natural_compared h S H₁ H₂ bQ dvd room large) Gr hDb
    (by
      clear hDb
      induction Gr with
      | base => exact dvd_rfl
      | step _ DE _ _ _ ih => exact ih.trans DE)

end SkewExistenceAyb.Placements
