/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.LowReach

/-!
# The reaches up to the width, from the closings of the leaves

`lem:two-offsets`, natural heads.  At a reach `1 ≤ T ≤ c` the one term of `eq:shifted-upper` with
grade at least `b` carries an entry of reach `b + c`, so the identity holds without further input
between two starts `y` for which `y + T` closes no leaf (`identFree_low`).

* The two-private comparison uses the identity only off the grid, where no start closes a leaf.
* The mixed test uses the identity only at the two starts it compares, and the start `Q + c - T` at
  the head closes no leaf, by the cut before the head.
* So the only input left is `LeafClose`: at a reach `T < c`, a start whose end closes a leaf has
  the entry of the start `Q + c - T`.

**Differs from the paper's route.**  The paper compares a free closing with the column `c`; here the
reference start is `Q + c - T`, and the closings of leaves are a separate input.
-/

namespace SkewExistenceAyb.LeafArms

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Induction
  SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements SkewGluing SkewRestorationClock
  SkewRestorationClock.Words Finset

variable {K : Type*} [Field K] [CharZero K] {d b N H c Q : ℕ}

/-- The end `y + T` closes no leaf of width `b + c`: the entry of reach `b + c` from the `b`-grid
vanishes. -/
def ClosesNoLeaf (b c : ℕ) (C : ℕ → ℕ → K) (T y : ℕ) : Prop :=
  (y : ZMod b) + T = c → C (b + c) (y - (b + c - T)) = 0

/-- `PairIdentAt` between starts closing no leaf. -/
def PairIdentFree (b : ℕ) (F : ℕ → ZMod b → K) (N h c : ℕ) (C : ℕ → ℕ → K) (T : ℕ) : Prop :=
  ∀ y y' : ℕ, InWindow N b T y → InWindow N b T y' → (y : ZMod b) = y' →
    ClosesNoLeaf b c C T y → ClosesNoLeaf b c C T y' →
    ∀ r : ZMod b, (y : ZMod b) + r ≠ 0 →
    ((y : ZMod b) + T = c → ∀ v : ℕ, v = y ∨ v = y' →
      C (T + (h - c)) ((v : ℤ) + shift h r).toNat
        = gridFix C T (h - c) ((h : ℤ) + shift h r).toNat) →
    ∑ u ∈ range b,
      ((F u ((y : ZMod b) + r) - F u (r + u)) * (C (T + u) (y - u) - C (T + u) (y' - u))
        + (F u ((y : ZMod b) + T - h + u) + F u (r + u))
          * (C (T + u) ((y : ℤ) + shift h r).toNat
            - C (T + u) ((y' : ℤ) + shift h r).toNat)) = 0

/-- **The closings of the leaves**: at a reach `T < c`, a start of the window whose end closes a
leaf of width `b + c` has the entry of the start `Q + c - T` at the head. -/
def LeafClose (b N c Q : ℕ) (C : ℕ → ℕ → K) : Prop :=
  ∀ T, 0 < T → T < c → ∀ y : ℕ, InWindow N b T y → (y : ZMod b) + T = c →
    C (b + c) (y - (b + c - T)) ≠ 0 → C T y = C T (Q + c - T)

section Descent

variable {d : ℕ} {hdb : d ∣ b} {B : ZMod d → K} {F : ℕ → ZMod b → K} {N h c : ℕ}
  {C : ℕ → ℕ → K}

theorem two_private_free [NeZero d] [NeZero b] (L : Lists hdb B F c h) (hb0 : B 0 = 0)
    (cb : c < b) (hb : h < b) (hc : c ≤ h) (large : ∀ T z, b + c < T → C T z = 0) {T : ℕ}
    (T0 : 0 < T) (rel : T ≤ b + c → PrivReloc N b c C T) (ident : PairIdentFree b F N h c C T)
    (high : ∀ T', T < T' → PrivCompared hdb N c C T') (y y' : ℕ) (wy : InWindow N b T y)
    (wy' : InWindow N b T y') (same : (y : ZMod b) = y') (py : (y : ZMod d) ≠ 0)
    (pe : (y : ZMod d) + T ≠ c) : C T y = C T y' := by
  have h0 := L.h_pos
  set π : ZMod b →+ ZMod d := (ZMod.castHom hdb (ZMod d)).toAddMonoidHom with hπ
  have πn : ∀ m : ℕ, π (m : ZMod b) = (m : ZMod d) := fun m => by
    change ZMod.castHom hdb (ZMod d) (m : ZMod b) = _
    rw [map_natCast]
  set τ : ZMod d → ZMod b := fun q => (q.val : ZMod b) with hτ
  have lift : ∀ q, π (τ q) = q := fun q => by rw [hτ, πn, ZMod.natCast_zmod_val]
  set S : ZMod b → Prop := fun x => ∃ z z' : ℕ, InWindow N b T z ∧ InWindow N b T z' ∧
    (z : ZMod b) = x ∧ (z' : ZMod b) = x ∧ C T z ≠ C T z' with hS
  -- the identity at a nonzero pair
  have key : ∀ z z' : ℕ, InWindow N b T z → InWindow N b T z' → (z : ZMod b) = z' →
      (z : ZMod d) ≠ 0 → (z : ZMod d) + T ≠ c → ∀ r : ZMod b,
      (z : ZMod d) + π r ≠ 0 →
      (B ((z : ZMod d) + π r) - B (π r)) * (C T z - C T z')
        + (B ((z : ZMod d) + T - h) + B (π r))
          * (C T ((z : ℤ) + shift h r).toNat - C T ((z' : ℤ) + shift h r).toNat) = 0 := by
    intro z z' wz wz' e zd ze r zr
    have castd : ∀ m : ℕ, π (m : ZMod b) = (m : ZMod d) := πn
    have zrb : (z : ZMod b) + r ≠ 0 := fun c' => zr (by
      have := congrArg π c'
      rwa [map_add, πn, map_zero] at this)
    have offb : (z : ZMod b) + T ≠ c := fun c' => ze (by
      have := congrArg π c'
      rwa [map_add, πn, πn, πn] at this)
    have := ident z z' wz wz' e (fun c' => absurd c' offb)
      (fun c' => absurd (e ▸ c') offb) r zrb (fun c' => absurd c' offb)
    rw [Finset.sum_eq_single 0] at this
    · have lead : ∀ v : ZMod b, F 0 v = B (π v) := fun v => L.leading v
      simpa only [lead, Nat.cast_zero, add_zero, Nat.sub_zero, map_add, map_sub, πn] using this
    · intro u ub u0
      have ub' := mem_range.1 ub
      have Tu : T < T + u := by omega
      have wz1 := wz.1
      have wz2 := wz.2
      have wz1' := wz'.1
      have wz2' := wz'.2
      have s1 : -(h : ℤ) < shift h r := by unfold shift; omega
      have s2 : (h : ℤ) + shift h r ≤ b := by
        have := ZMod.val_lt (r + ((h - 1 : ℕ) : ZMod b))
        unfold shift; omega
      set s := shift h r with hs
      have sr : ((s : ℤ) : ZMod b) = r := cast_shift h0 r
      have first : (F u ((z : ZMod b) + r) - F u (r + u))
          * (C (T + u) (z - u) - C (T + u) (z' - u)) = 0 := by
        by_cases zu : (z : ZMod b) = u
        · rw [zu, add_comm, sub_self, zero_mul]
        refine mul_eq_zero_of_right _ (sub_eq_zero.2 (high _ Tu _ _ (by omega) (by omega)
          (by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), e])
          (by rw [Nat.cast_sub (by omega), sub_ne_zero]; exact zu) (Or.inr ?_)))
        rw [Nat.cast_sub (by omega), Nat.cast_add]
        intro c'
        exact ze (by linear_combination c')
      have castI : ∀ v : ℕ, InWindow N b T v →
          ((((v : ℤ) + s).toNat : ℕ) : ZMod b) = (v : ZMod b) + r := by
        intro v wv
        have wv1 := wv.1
        have c' := congrArg (Int.cast : ℤ → ZMod b)
          (Int.toNat_of_nonneg (show (0 : ℤ) ≤ v + s by omega))
        push_cast at c'
        rw [c', sr]
      have second : C (T + u) ((z : ℤ) + s).toNat = C (T + u) ((z' : ℤ) + s).toNat := by
        refine high _ Tu _ _ (by omega) (by omega) (by rw [castI z wz, castI z' wz', e])
          (by rw [castI z wz]; exact zrb) (Or.inl ?_)
        have : ((((z : ℤ) + s).toNat : ℕ) : ZMod d) = (z : ZMod d) + π r := by
          rw [← πn, castI z wz, map_add, πn]
        rwa [this]
      rw [first, second, sub_self, mul_zero, add_zero]
    · intro c'
      exact absurd (mem_range.2 (Nat.pos_of_ne_zero (NeZero.ne b))) c'
  have s0 : shift h (0 : ZMod b) = 0 := by
    simpa using shift_natCast (b := b) (s := 0) h0 (by omega)
  have refl' : ∀ i, B ((c : ZMod d) - h - i) = -B i := L.refl
  have mirror : ∀ x : ZMod d, B (x + T - h) = -B ((c : ZMod d) - T - x) := by
    intro x
    rw [← refl']
    congr 1
    ring
  have forced : Forced B ((c : ZMod d) - h) ((c : ZMod d) - T) π τ S := by
    refine ⟨lift, refl', ?_, ?_⟩
    · rintro x ⟨z, z', wz, wz', zx, z'x, ne⟩ px pxe
      have zd : (z : ZMod d) = π x := by rw [← zx, πn]
      have pz : (z : ZMod d) + T ≠ c := by
        rw [zd]; intro c'; exact pxe (by linear_combination -c')
      have := key z z' wz wz' (by rw [zx, z'x]) (by rwa [zd]) pz 0
        (by rw [map_zero, add_zero, zd]; exact px)
      rw [map_zero, add_zero, s0, add_zero, add_zero, Int.toNat_natCast, Int.toNat_natCast,
        zd, mirror] at this
      have f : (B (π x) - B ((c : ZMod d) - T - π x)) * (C T z - C T z') = 0 := by
        linear_combination this
      exact sub_eq_zero.1 ((mul_eq_zero.1 f).resolve_right (sub_ne_zero.2 ne))
    · rintro x q ⟨z, z', wz, wz', zx, z'x, ne⟩ px pxe pq
      have e_zz : (z : ZMod b) = z' := by rw [zx, z'x]
      have zd : (z : ZMod d) = π x := by rw [← zx, πn]
      have pz : (z : ZMod d) + T ≠ c := by
        rw [zd]; intro c'; exact pxe (by linear_combination -c')
      set r := τ q with hr
      have πr : π r = q := lift q
      set z₁ := ((z : ℤ) + shift h r).toNat with hz₁
      set z₂ := ((z' : ℤ) + shift h r).toNat with hz₂
      refine ⟨C T z - C T z', C T z₁ - C T z₂, sub_ne_zero.2 ne, fun ne2 => ?_, ?_⟩
      swap
      · have := key z z' wz wz' (by rw [zx, z'x]) (by rwa [zd]) pz r (by rwa [zd, πr])
        rw [πr, zd, mirror] at this
        linear_combination this
      have s1 : -(h : ℤ) < shift h r := by unfold shift; omega
      have s2 : (h : ℤ) + shift h r ≤ b := by
        have := ZMod.val_lt (r + ((h - 1 : ℕ) : ZMod b))
        unfold shift; omega
      have wz1 := wz.1
      have wz2 := wz.2
      have wz1' := wz'.1
      have wz2' := wz'.2
      have castI : ∀ v : ℕ, b ≤ v →
          ((((v : ℤ) + shift h r).toNat : ℕ) : ZMod b) = (v : ZMod b) + r := by
        intro v bv
        have c' := congrArg (Int.cast : ℤ → ZMod b)
          (Int.toNat_of_nonneg (show (0 : ℤ) ≤ v + shift h r by omega))
        push_cast at c'
        rw [c', cast_shift h0]
      have small : T ≤ b + c := by
        by_contra big
        exact ne2 (by rw [large T z₁ (by omega), large T z₂ (by omega), sub_self])
      have rb : (z : ZMod b) + r ≠ 0 := fun c' => by
        have := congrArg π c'
        rw [map_add, πn, map_zero, zd, πr] at this
        exact pq this
      obtain ⟨w, ww, we, wv⟩ := rel small z₁ (by omega) (by rwa [hz₁, castI z wz1])
      obtain ⟨w', ww', we', wv'⟩ := rel small z₂ (by omega)
        (by rwa [hz₂, castI z' wz1', ← e_zz])
      refine ⟨w, w', ww, ww', by rw [we, hz₁, castI z wz1, zx],
        by rw [we', hz₂, castI z' wz1', z'x], ?_⟩
      rw [wv, wv']
      exact sub_ne_zero.1 ne2
  by_contra ne
  refine forced.empty L.least hb0 (y : ZMod b) ⟨⟨y, y', wy, wy', rfl, same.symm, ne⟩, ?_, ?_⟩
  · rwa [πn]
  · rw [πn]
    intro c'
    exact pe (by linear_combination -c')

theorem mixed_free [NeZero d] [NeZero b] (L : Lists hdb B F c h) (hb0 : B 0 = 0) (cb : c < b)
    (hb : h < b) (hc : c ≤ h) (hN : c < N) (zrep : PairZero N b c C)
    {T : ℕ} (T0 : 0 < T)
    (ident : PairIdentFree b F N h c C T)
    (here : ∀ z z' : ℕ, z + c < N → z' + c < N → (z : ZMod b) = z' → (z : ZMod d) ≠ 0 →
      (z : ZMod d) + T ≠ c → C T z = C T z')
    (high : ∀ T', T < T' → PrivCompared hdb N c C T')
    (y y' : ℕ) (wy : InWindow N b T y) (wy' : InWindow N b T y') (same : (y : ZMod b) = y')
    (py : (y : ZMod d) ≠ 0) (pe : (y : ZMod d) + T = c) (fy : ClosesNoLeaf b c C T y)
    (fy' : ClosesNoLeaf b c C T y') : C T y = C T y' := by
  classical
  have h0 := L.h_pos
  have hc0 : (c : ZMod d) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h' => absurd (Nat.le_of_dvd L.c_pos h') (not_le.2 L.c_lt)
  set ε := ZMod.castHom hdb (ZMod d) with hε
  have εn : ∀ m : ℕ, ε (m : ZMod b) = (m : ZMod d) := fun m => map_natCast ε m
  -- a moving shift; at `h = c` it is taken different from zero
  obtain ⟨q, hqx, hq0, hmove⟩ : ∃ q : ZMod d, q ≠ -(y : ZMod d) ∧ (h = c → q ≠ 0) ∧
      B ((y : ZMod d) + q) ≠ B q := by
    by_cases e : h = c
    swap
    · obtain ⟨q, hqx, -, -, hmove⟩ :=
        exists_moving_shift (a := (c : ZMod d) - (h : ZMod d)) L.refl hc0 L.blank L.least py
      exact ⟨q, hqx, fun c' => absurd c' e, hmove⟩
    by_contra none
    have van : ∀ q : ZMod d, q ≠ 0 → q ≠ -(y : ZMod d) → B ((y : ZMod d) + q) - B q = 0 :=
      fun q q0 qx => sub_eq_zero.2 (by_contra fun c' => none ⟨q, qx, fun _ => q0, c'⟩)
    have odd : ∀ i : ZMod d, B (-i) = -B i := fun i => by
      have := L.refl i
      rwa [e, sub_self, zero_sub] at this
    have ne : (0 : ZMod d) ≠ -(y : ZMod d) := fun c' => py (neg_eq_zero.1 c'.symm)
    have total : ∑ q : ZMod d, (B ((y : ZMod d) + q) - B q) = 0 := by
      rw [sum_sub_distrib, sub_eq_zero]
      exact Equiv.sum_comp (Equiv.addLeft (y : ZMod d)) B
    rw [← sum_subset (subset_univ {0, -(y : ZMod d)}) fun q _ hq => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      exact van q hq.1 hq.2, sum_pair ne, add_zero, hb0, sub_zero, add_neg_cancel, hb0,
      odd, zero_sub, neg_neg, ← two_mul] at total
    have By : B (y : ZMod d) = 0 := (mul_eq_zero.1 total).resolve_left two_ne_zero
    refine py (L.least _ fun i => sub_eq_zero.1 ?_)
    by_cases i0 : i = 0
    · rw [i0, add_zero, By, hb0, sub_zero]
    by_cases iy : i = -(y : ZMod d)
    · rw [iy, add_neg_cancel, hb0, odd, By, neg_zero, sub_zero]
    exact van i i0 iy
  have hxq : (y : ZMod d) + q ≠ 0 := fun e => hqx (eq_neg_of_add_eq_zero_right e)
  set S : Finset (ZMod b) := Finset.univ.filter (fun r => ε r = q) with hS
  have hmem : ∀ r, r ∈ S ↔ ε r = q := fun r => by simp [hS]
  have hSne : S.Nonempty := by
    obtain ⟨r, hr⟩ := ZMod.castHom_surjective hdb q
    exact ⟨r, (hmem r).2 hr⟩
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
  have ident' : ∀ r ∈ S, ∑ u ∈ Finset.range b,
      ((F u ((y : ZMod b) + r) - F u (r + u)) * (C (T + u) (y - u) - C (T + u) (y' - u))
        + (F u ((y : ZMod b) + T - h + u) + F u (r + u))
          * (C (T + u) ((y : ℤ) + shift h r).toNat
            - C (T + u) ((y' : ℤ) + shift h r).toNat)) = 0 := by
    intro r hr
    have hr' := (hmem r).1 hr
    have rb : (y : ZMod b) + r ≠ 0 := fun c' => hxq (by
      have := congrArg ε c'
      rwa [map_add, εn, map_zero, hr'] at this)
    refine ident y y' wy wy' same fy fy' r rb fun grid v hv => ?_
    have vw : InWindow N b T v ∧ (v : ZMod b) = y := by
      rcases hv with rfl | rfl
      · exact ⟨wy, rfl⟩
      · exact ⟨wy', same.symm⟩
    obtain ⟨⟨v1, v2⟩, vy⟩ := vw
    have := facts r
    set H := h - c with hH
    set t := ((h : ℤ) + shift h r).toNat with ht
    set z := ((v : ℤ) + shift h r).toNat with hz
    have tc : (t : ℤ) = h + shift h r := by omega
    have zb : (z : ZMod b) = (v : ZMod b) + r := castI r v v1
    have zt : (z : ZMod b) = (t : ZMod b) - (T + H : ℕ) := by
      have c' := congrArg (Int.cast : ℤ → ZMod b) tc
      push_cast at c'
      rw [cast_shift h0] at c'
      rw [zb, vy, Nat.cast_add, hH, Nat.cast_sub hc, c']
      linear_combination grid
    have zd : (z : ZMod d) = (y : ZMod d) + q := by
      rw [← εn, zb, vy, map_add, εn, hr']
    have zN : z + c < N := by omega
    -- the class of `z` at reach `T + H` is compared
    have zp : (z : ZMod b) ≠ 0 := fun c' => hxq (by
      rw [← zd, ← εn, c', map_zero])
    have same' : ∀ w : ℕ, w + c < N → (w : ZMod b) = z → C (T + H) z = C (T + H) w := by
      intro w wN wz
      rcases Nat.eq_zero_or_pos H with H0 | H0
      · rw [H0, Nat.add_zero]
        have q0 : q ≠ 0 := hq0 (by omega)
        exact here _ _ zN wN wz.symm (by rw [zd]; exact hxq)
          (by rw [zd]; exact fun e => q0 (by linear_combination e - pe))
      · exact high _ (by omega) _ _ zN wN wz.symm zp (Or.inl (by rw [zd]; exact hxq))
    unfold gridFix
    split_ifs with le
    · refine same' _ (by omega) ?_
      rw [zt, Nat.sub_sub, Nat.cast_sub le]
    · obtain ⟨w, wN, wz, w0⟩ := zrep (T + H) t (by omega) (by omega) (by omega)
      rw [same' w wN (by rw [wz, zt]), w0]
  have total := Finset.sum_eq_zero (s := S) ident'
  have wy1 := wy.1
  have wy2 := wy.2
  have wy1' := wy'.1
  have wy2' := wy'.2
  rw [Finset.sum_comm, Finset.sum_eq_single 0] at total
  rotate_left
  · intro u ub u0
    have ub' := mem_range.1 ub
    have Tu : T < T + u := by omega
    have second : ∀ r ∈ S, C (T + u) ((y : ℤ) + shift h r).toNat
        = C (T + u) ((y' : ℤ) + shift h r).toNat := by
      intro r hr
      have := facts r
      have e : ((((y : ℤ) + shift h r).toNat : ℕ) : ZMod d) = (y : ZMod d) + q := by
        rw [← εn, castI r y wy1, map_add, εn, (hmem r).1 hr]
      refine high _ Tu _ _ (by omega) (by omega) (by rw [castI r y wy1, castI r y' wy1', same])
        (fun c' => hxq (by rw [← e, ← εn, c', map_zero])) (Or.inl ?_)
      rwa [e]
    rw [Finset.sum_congr rfl (g := fun r =>
      (F u ((y : ZMod b) + r) - F u (r + u)) * (C (T + u) (y - u) - C (T + u) (y' - u)))
      (fun r hr => by rw [second r hr, sub_self, mul_zero, add_zero]), ← Finset.sum_mul]
    by_cases hxu : (y : ZMod d) - (u : ZMod d) = 0
    swap
    · have off : ((y - u : ℕ) : ZMod d) ≠ 0 := by
        rw [Nat.cast_sub (by omega)]
        exact hxu
      rw [high _ Tu (y - u) (y' - u) (by omega) (by omega)
        (by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), same])
        (fun c' => off (by rw [← εn, c', map_zero])) (Or.inl off), sub_self, mul_zero]
    set e : ZMod b := (y : ZMod b) - u with he
    have he0 : ε e = 0 := by
      rw [he, map_sub, εn, map_natCast]
      exact hxu
    have hperm : ∑ r ∈ S, F u ((y : ZMod b) + r) = ∑ r ∈ S, F u (r + u) := by
      refine Finset.sum_equiv (Equiv.addRight e) (fun r => ?_) (fun r _ => ?_)
      · rw [hmem, hmem, Equiv.coe_addRight, map_add, he0, add_zero]
      · rw [Equiv.coe_addRight, he]
        congr 1
        ring
    rw [Finset.sum_sub_distrib, hperm, sub_self, zero_mul]
  · intro c'
    exact absurd (mem_range.2 (Nat.pos_of_ne_zero (NeZero.ne b))) c'
  have lead : ∀ r ∈ S,
      (F 0 ((y : ZMod b) + r) - F 0 (r + (0 : ℕ)))
          * (C (T + 0) (y - 0) - C (T + 0) (y' - 0))
        + (F 0 ((y : ZMod b) + T - h + (0 : ℕ)) + F 0 (r + (0 : ℕ)))
          * (C (T + 0) ((y : ℤ) + shift h r).toNat - C (T + 0) ((y' : ℤ) + shift h r).toNat)
      = (B ((y : ZMod d) + q) - B q) * (C T y - C T y') := by
    intro r hr
    have hr' := (hmem r).1 hr
    have lead0 : ∀ v : ZMod b, F 0 v = B (ε v) := fun v => L.leading v
    simp only [Nat.cast_zero, add_zero, Nat.sub_zero, lead0, map_add, map_sub, map_natCast, hr']
    refine add_eq_left.2 ?_
    by_cases hq : q = 0
    · have e : (y : ZMod d) + T - h = (c : ZMod d) - h - 0 := by rw [pe, sub_zero]
      rw [e, L.refl, hq, neg_add_cancel, zero_mul]
    · have := facts r
      have ez : ((((y : ℤ) + shift h r).toNat : ℕ) : ZMod d) = (y : ZMod d) + q := by
        rw [← εn, castI r y wy1, map_add, εn, hr']
      have pz : (y : ZMod d) + q ≠ 0 ∧ (y : ZMod d) + q + T ≠ c :=
        ⟨hxq, fun e => hq (by linear_combination e - pe)⟩
      have small := here ((y : ℤ) + shift h r).toNat ((y' : ℤ) + shift h r).toNat
        (by omega) (by omega) (by rw [castI r y wy1, castI r y' wy1', same])
        (by rw [ez]; exact pz.1) (by rw [ez]; exact pz.2)
      rw [small, sub_self, mul_zero]
  rw [Finset.sum_congr rfl lead, Finset.sum_const, nsmul_eq_mul] at total
  rcases mul_eq_zero.1 total with t0 | t0
  · exact absurd t0 (Nat.cast_ne_zero.2 hSne.card_pos.ne')
  · exact sub_eq_zero.1 ((mul_eq_zero.1 t0).resolve_left (sub_ne_zero.2 hmove))

end Descent

/-- **The mixed test at all starts**, from the mixed test between starts closing no leaf. -/
theorem mixed_of_leafClose {A : Diagram} (hA : IsConnectedSkew A) (hN : SkewGluing.span A = N)
    (H₁ : NaturalHead A N Q c b) (bQ : b ≤ Q) (dvd : b ∣ Q) (cb : c < b)
    (room : 2 * Q + 3 * b + c ≤ N) {d : ℕ} [NeZero d] (hdb : d ∣ b) (cd : c < d)
    (close : LeafClose b N c Q (entryAt hA hN)) {T : ℕ} (T0 : 0 < T) (Tc : T ≤ c)
    (free : ∀ y y' : ℕ, InWindow N b T y → InWindow N b T y' → (y : ZMod b) = y' →
      (y : ZMod d) ≠ 0 → (y : ZMod d) + T = c → ClosesNoLeaf b c (entryAt hA hN) T y →
      ClosesNoLeaf b c (entryAt hA hN) T y' → entryAt hA hN T y = entryAt hA hN T y') :
    ∀ y y' : ℕ, InWindow N b T y → InWindow N b T y' → (y : ZMod b) = y' →
      (y : ZMod d) ≠ 0 → (y : ZMod d) + T = c → entryAt hA hN T y = entryAt hA hN T y' := by
  intro y y' wy wy' same py pe
  have Q0 : (Q : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 dvd
  -- the reference start at the head
  set w := Q + c - T with hw
  have ww : InWindow N b T w := ⟨by omega, by omega⟩
  have wc : (w : ZMod b) = (c : ZMod b) - T := by
    rw [hw, Nat.cast_sub (by omega), Nat.cast_add, Q0, zero_add]
  have fw : ClosesNoLeaf b c (entryAt hA hN) T w := fun _ => by
    rw [show w - (b + c - T) = Q - b by omega, entryAt_eq hA hN (by omega)]
    have cut : IsCut A (Q - 1) := ⟨by omega, H₁.cut_before⟩
    exact cM_eq_zero_of_cut hA hN cut (by omega) (by omega) (by omega)
  -- every start is replaced by one closing no leaf
  have rep : ∀ v : ℕ, InWindow N b T v → (v : ZMod b) = y →
      ∃ v', InWindow N b T v' ∧ (v' : ZMod b) = y ∧ ClosesNoLeaf b c (entryAt hA hN) T v'
        ∧ entryAt hA hN T v = entryAt hA hN T v' := by
    intro v wv vy
    by_cases f : ClosesNoLeaf b c (entryAt hA hN) T v
    · exact ⟨v, wv, vy, f, rfl⟩
    unfold ClosesNoLeaf at f
    rw [Classical.not_imp] at f
    obtain ⟨vc, ne⟩ := f
    have Tlt : T < c := by
      refine lt_of_le_of_ne Tc fun e => py ?_
      subst e
      have y0 : (y : ZMod b) = 0 := by rw [← vy]; linear_combination vc
      have := congrArg (ZMod.castHom hdb (ZMod d)) y0
      rwa [map_natCast, map_zero] at this
    have yw : (w : ZMod b) = y := by
      rw [wc, ← vy]
      linear_combination -vc
    exact ⟨w, ww, yw, fw, close T T0 Tlt v wv vc ne⟩
  obtain ⟨v, wv, vc, fv, e⟩ := rep y wy rfl
  obtain ⟨v', wv', vc', fv', e'⟩ := rep y' wy' same.symm
  have cast : ∀ m : ℕ, ZMod.castHom hdb (ZMod d) (m : ZMod b) = (m : ZMod d) := fun m =>
    map_natCast _ m
  have vd : (v : ZMod d) = y := by rw [← cast v, vc, cast]
  rw [e, e']
  exact free v v' wv wv' (by rw [vc, vc']) (by rwa [vd]) (by rwa [vd]) fv fv'

/-! ## The identity and the descent -/

/-- **`eq:shifted-upper` at a short reach between starts closing no leaf.** -/
theorem identFree_low [NeZero b] {B : Board HField} {F : ℕ → ZMod b → HField} {h : ℕ}
    {C : ℕ → ℕ → HField} (D : ListDomain B F N h c C) (h0 : 0 < h) (hb : h < b) (cp : 0 < c)
    (cb : c < b) (hc : c ≤ h) (large : ∀ T z, b + c < T → C T z = 0)
    (van : ∀ T z, b ≤ T → z + c < N → ((z : ZMod b) ≠ 0 ∨ (z : ZMod b) + T ≠ c) → C T z = 0)
    {T : ℕ} (T0 : 0 < T) (Tc : T ≤ c) :
    PairIdentFree b F N h c C T := by
  intro y y' wy wy' same fy fy' r priv grid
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
    have z : ∀ v : ℕ, InWindow N b T v → (v : ZMod b) = y → ClosesNoLeaf b c C T v →
        B.ent ((v : ℤ) - u) (v + T : ℕ) = 0 := fun v wv vy fv => by
      rw [at_ v wv vy, eu]
      exact fv (by rw [vy]; exact yc)
    rw [z y wy rfl fy, z y' wy' same.symm fy', mul_zero, mul_zero]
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

/-- **Every positive reach is compared at `d`** (`lem:two-offsets`, natural heads), from the
closings of the leaves at the reaches `T < c`. -/
theorem natural_compared_of_leafClose {F G : Diagram} [NeZero d] [NeZero b] (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (H₁ : NaturalHead F N Q c b) (H₂ : NaturalHead (rotate F) N Q c b) (bQ : b ≤ Q)
    (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N) (short : ShortItems F (b + c))
    (Gr : OffsetGrowth Fu H d b)
    (close : LeafClose b N c Q (entryAt h.left h.span_left))
    (closeT : LeafClose b N c Q (entryAt (isConnectedSkew_rotate h.left) h.span_leftT)) :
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
  have cd : c < d := by omega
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
      have ident := identFree_low D h0 hb c0 cb hc large
        (fun T z bT zN p => (van T z bT zN p).1) T0 Tc
      have identr := identFree_low Dr h0 hb c0 cb hc large'
        (fun T z bT zN p => (van T z bT zN p).2) T0 Tc
      have ident' : PairIdentFree b Fu N (H + c) c C' T := by
        intro y y' wy wy' same fy fy' r priv grid
        have o := identr y y' wy wy' same fy fy' r priv grid
        rw [← neg_eq_zero, ← sum_neg_distrib] at o
        refine Eq.trans (sum_congr rfl fun u _ => ?_) o
        ring
      have priv := low T T0 Tc
      have priv' := low' T T0 Tc
      have two := two_private_free L B0 cb hb hc large T0 (fun _ => priv) ident high
      have two' := two_private_free L B0 cb hb hc large' T0 (fun _ => priv') ident' high'
      have here := privTwo_of S.dvd priv two
      have here' := privTwo_of S.dvd priv' two'
      have mix := mixed_of_leafClose h.left h.span_left H₁ bQ dvd cb room S.dvd cd close T0 Tc
        (fun y y' wy wy' e py pe fy fy' =>
          mixed_free L B0 cb hb hc cN zrep (T := T) T0 ident here high y y' wy wy' e py pe fy fy')
      have mix' := mixed_of_leafClose (isConnectedSkew_rotate h.left) h.span_leftT H₂ bQ dvd cb room
        S.dvd cd closeT T0 Tc (fun y y' wy wy' e py pe fy fy' =>
          mixed_free L B0 cb hb hc cN zrep' (T := T) T0 ident' here' high' y y' wy wy' e py pe
            fy fy')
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

omit [CharZero K] in
/-- At width `1` the closings of the leaves ask nothing. -/
theorem leafClose_one (b N Q : ℕ) (C : ℕ → ℕ → K) : LeafClose b N 1 Q C :=
  fun T T0 T1 => absurd T1 (by omega)

omit [CharZero K] in
/-- With no entry of reach `b + c` the closings of the leaves ask nothing. -/
theorem leafClose_of_no_leaf {C : ℕ → ℕ → K} (none : ∀ z, C (b + c) z = 0) :
    LeafClose b N c Q C :=
  fun _ _ _ _ _ _ ne => absurd (none _) ne

omit [CharZero K] in
/-- **`LeafClose` is necessary**: it follows from the comparisons of the reaches below `c`. -/
theorem leafClose_of_compared {d : ℕ} (hdb : d ∣ b) (cd : c < d) (cb : c < b) (bQ : b ≤ Q)
    (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N) {C : ℕ → ℕ → K}
    (cmp : ∀ T, 0 < T → T < c → PairCompared hdb N c C T) : LeafClose b N c Q C := by
  intro T T0 Tc y wy yc _
  have Q0 : (Q : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 dvd
  have ww : InWindow N b T (Q + c - T) := ⟨by omega, by omega⟩
  refine cmp T T0 Tc y _ wy ww ?_ (Or.inl fun y0 => ?_)
  · rw [Nat.cast_sub (by omega), Nat.cast_add, Q0, zero_add]
    linear_combination yc
  have yd : (y : ZMod d) = ((c - T : ℕ) : ZMod d) := by
    have e : (y : ZMod b) = ((c - T : ℕ) : ZMod b) := by
      rw [Nat.cast_sub Tc.le]
      linear_combination yc
    have := congrArg (ZMod.castHom hdb (ZMod d)) e
    rwa [map_natCast, map_natCast] at this
  have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 (yd ▸ y0))
  omega

/-- **Every positive reach is compared at `d` at width `1`** (`lem:two-offsets`, natural heads),
with no input on the arms or the leaves. -/
theorem natural_compared_width_one {F G : Diagram} [NeZero d] [NeZero b] (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b 1 d Fu)
    (H₁ : NaturalHead F N Q 1 b) (H₂ : NaturalHead (rotate F) N Q 1 b) (bQ : b ≤ Q)
    (dvd : b ∣ Q) (room : 2 * Q + 3 * b + 1 ≤ N) (short : ShortItems F (b + 1))
    (Gr : OffsetGrowth Fu H d b) :
    ∀ T, 0 < T → PairCompared S.dvd N 1 (entryAt h.left h.span_left) T ∧
      PairCompared S.dvd N 1 (entryAt (isConnectedSkew_rotate h.left) h.span_leftT) T :=
  natural_compared_of_leafClose h S H₁ H₂ bQ dvd room short Gr (leafClose_one _ _ _ _)
    (leafClose_one _ _ _ _)

end SkewExistenceAyb.LeafArms
