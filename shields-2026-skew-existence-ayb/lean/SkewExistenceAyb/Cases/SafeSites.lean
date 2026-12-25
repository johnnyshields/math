/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Constancy on the safe sites (`subsec:negative-ages`, before `eq:affine-lift`)

`c` is the leading list of the second reading on the multiples of `q`, a function on `ZMod N`
(`N = p / q`), odd about `-h` (`h = H / q`), blank on `[-h, 0]`, with first support site `τ` and
least period `e`.  `T` is the list of the grade on the sites `-h ≤ i < M N - h`.  A site is
*safe* when its mirror carries no leading coefficient of the first reading, which holds off the
class `-h`.  If the two-leg equation holds for safe legs, `T` is constant on the safe sites
(`safe_constant`).
-/

namespace SkewExistenceAyb.Induction

open Finset

variable {K : Type*} [Field K] [CharZero K]

/-- **Constancy on the safe sites.** -/
theorem safe_constant {N M h τ e : ℕ} [NeZero N] (eN : e ∣ N) (c : ZMod N → K) (T : ℤ → K)
    (S : ℤ → Prop) (M3 : 3 ≤ M) (h0 : 0 < h) (τ0 : 0 < τ) (bound : h + 2 * τ + 1 ≤ e)
    (per : ∀ g z, ZMod.castHom eN (ZMod e) z = 0 → c (g + z) = c g)
    (least : ∀ z, (∀ g, c (g + z) = c g) → ZMod.castHom eN (ZMod e) z = 0)
    (odd : ∀ g, c (-(h : ZMod N) - g) = -c g)
    (blank : ∀ i : ℤ, -(h : ℤ) ≤ i → i < τ → c (i : ZMod N) = 0)
    (first : c (τ : ZMod N) ≠ 0)
    (gen : AddSubgroup.closure {g : ZMod N | c g ≠ 0} = ⊤)
    (safe : ∀ i : ℤ, -(h : ℤ) ≤ i → (i : ZMod N) ≠ -(h : ZMod N) → S i)
    (square : ∀ i j : ℤ, -(h : ℤ) ≤ i → -(h : ℤ) ≤ j → -(h : ℤ) ≤ i + j →
      i + j < (M : ℤ) * N - h → i < (M : ℤ) * N - h → j < (M : ℤ) * N - h → S i → S j →
      c (i : ZMod N) * (T j - T (i + j)) + c (j : ZMod N) * (T i - T (i + j)) = 0) :
    ∀ i : ℤ, -(h : ℤ) ≤ i → i < (M : ℤ) * N - h → S i → T i = T 0 := by
  have eN' : e ≤ N := Nat.le_of_dvd (NeZero.pos N) eN
  have hN : h < N := by omega
  have τN : τ < N := by omega
  have room : (3 : ℤ) * N ≤ (M : ℤ) * N := by
    have : (3 : ℤ) ≤ M := by exact_mod_cast M3
    exact mul_le_mul_of_nonneg_right this (by positivity)
  set π := ZMod.castHom eN (ZMod e) with hπ
  -- classes modulo `e` of small integers
  have small : ∀ z : ℤ, 0 < z → z < e → (z : ZMod e) ≠ 0 := by
    intro z z0 ze hz
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    have := Int.le_of_dvd z0 hz
    omega
  have ne_h : ∀ i : ℤ, π (i : ZMod N) ≠ π (-(h : ZMod N)) → (i : ZMod N) ≠ -(h : ZMod N) :=
    fun i hi e' => hi (by rw [e'])
  have cm : c (-(h : ZMod N)) = 0 := by
    have := blank (-(h : ℤ)) le_rfl (by omega)
    rwa [Int.cast_neg, Int.cast_natCast] at this
  have S_of : ∀ i : ℤ, -(h : ℤ) ≤ i → c (i : ZMod N) ≠ 0 → S i := fun i hi ne =>
    safe i hi fun e' => ne (by rw [e', cm])
  have c0 : c ((0 : ℤ) : ZMod N) = 0 := blank 0 (by omega) (by exact_mod_cast τ0)
  have S0 : S 0 := by
    refine safe 0 (by omega) (ne_h 0 ?_)
    rw [Int.cast_zero, map_zero, map_neg, map_natCast]
    intro e'
    have := small (h : ℤ) (by exact_mod_cast h0) (by exact_mod_cast (show h < e by omega))
    rw [Int.cast_natCast] at this
    exact this (neg_eq_zero.1 e'.symm)
  -- an active leg and an inactive one
  have adv : ∀ i j : ℤ, -(h : ℤ) ≤ i → -(h : ℤ) ≤ j → -(h : ℤ) ≤ i + j →
      i + j < (M : ℤ) * N - h → i < (M : ℤ) * N - h → j < (M : ℤ) * N - h → S j →
      c (i : ZMod N) ≠ 0 → c (j : ZMod N) = 0 → T j = T (i + j) := by
    intro i j hi hj hij top iK jK Sj ci cj
    have := square i j hi hj hij top iK jK (S_of i hi ci) Sj
    rw [cj, zero_mul, add_zero] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ci)
  have active : ∀ i : ℤ, -(h : ℤ) ≤ i → i < (M : ℤ) * N - h → c (i : ZMod N) ≠ 0 →
      T i = T 0 := by
    intro i hi top ci
    have := square i 0 hi (by omega) (by omega) (by omega) top (by omega) (S_of i hi ci) S0
    rw [c0, zero_mul, add_zero, add_zero] at this
    exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ci)).symm
  have cτ : c (((τ : ℕ) : ℤ) : ZMod N) ≠ 0 := by rwa [Int.cast_natCast]
  -- the period `N` on the first cycle
  have period : ∀ y : ℤ, 0 ≤ y → y < N → (y : ZMod N) ≠ -(h : ZMod N) → T (y + N) = T y := by
    intro y y0 yN ny
    have cyc : ((y + N : ℤ) : ZMod N) = (y : ZMod N) := by
      rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
    by_cases cy : c (y : ZMod N) = 0
    swap
    · rw [active y (by omega) (by omega) cy,
        active (y + N) (by omega) (by omega) (by rwa [cyc])]
    have cτN : c (((τ : ℤ) + N : ℤ) : ZMod N) ≠ 0 := by
      rwa [Int.cast_add, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, add_zero]
    have a := adv ((τ : ℤ) + N) y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (safe y (by omega) ny) cτN cy
    have b := adv τ (y + N) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (safe _ (by omega) (by rwa [cyc])) cτ (by rwa [cyc])
    rw [a, b]
    congr 1
    ring
  -- no nonzero level on the first cycle
  set B : ZMod N → Prop := fun g => g ≠ -(h : ZMod N) ∧ T (g.val : ℤ) ≠ T 0 with hB
  have rep : ∀ g : ZMod N, ((g.val : ℤ) : ZMod N) = g := fun g => by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have move : ∀ x : ZMod N, c x ≠ 0 → ∀ g, B g → B (g + x) := by
    rintro x cx g ⟨gh, gT⟩
    have vg := g.val_lt
    have vx := x.val_lt
    have cg : c g = 0 := by
      by_contra cg
      exact gT (active _ (by omega) (by omega) (by rwa [rep]))
    have step := adv (x.val : ℤ) (g.val : ℤ) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
      (safe _ (by omega) (by rwa [rep])) (by rwa [rep]) (by rwa [rep])
    have nh : g + x ≠ -(h : ZMod N) := fun e' => by
      have : g = -(h : ZMod N) - x := by rw [← e']; ring
      exact cx (neg_eq_zero.1 ((odd x).symm.trans (this ▸ cg)))
    have val : T (((g + x).val : ℕ) : ℤ) = T ((x.val : ℤ) + (g.val : ℤ)) := by
      rcases lt_or_ge (g.val + x.val) N with c' | c'
      · rw [ZMod.val_add_of_lt c']
        congr 1
        push_cast
        ring
      · rw [ZMod.val_add_of_le c']
        have := period ((g.val + x.val - N : ℕ) : ℤ) (by omega) (by omega) (by
          rw [Int.cast_natCast, Nat.cast_sub c', Nat.cast_add, ZMod.natCast_zmod_val,
            ZMod.natCast_zmod_val, ZMod.natCast_self, sub_zero]
          exact nh)
        rw [← this]
        congr 1
        push_cast [c']
        ring
    exact ⟨nh, by rw [val, ← step]; exact gT⟩
  have level : ∀ g, ¬B g := by
    intro g Bg
    set Z : AddSubmonoid (ZMod N) :=
      { carrier := {z | ∀ g, B g → B (g + z)}
        zero_mem' := fun g hg => by rwa [add_zero]
        add_mem' := fun ha hb g hg => by
          rw [← add_assoc]
          exact hb _ (ha g hg) } with hZ
    set Z' : AddSubgroup (ZMod N) :=
      { Z with
        neg_mem' := fun {z} hz => by
          have e' : -z = (N - 1) • z := by
            rw [neg_eq_iff_add_eq_zero, ← succ_nsmul',
              show N - 1 + 1 = N from Nat.sub_add_cancel (NeZero.pos N), nsmul_eq_mul,
              ZMod.natCast_self, zero_mul]
          rw [e']
          exact Z.nsmul_mem hz _ } with hZ'
    have all : (⊤ : AddSubgroup (ZMod N)) ≤ Z' := by
      rw [← gen, AddSubgroup.closure_le]
      exact fun x cx => move x cx
    have := all (AddSubgroup.mem_top (-(h : ZMod N) - g)) g Bg
    rw [add_sub_cancel] at this
    exact this.1 rfl
  have first_cycle : ∀ y : ℤ, 0 ≤ y → y < 2 * N → (y : ZMod N) ≠ -(h : ZMod N) → T y = T 0 := by
    have low : ∀ y : ℤ, 0 ≤ y → y < N → (y : ZMod N) ≠ -(h : ZMod N) → T y = T 0 := by
      intro y y0 yN ny
      by_contra ne
      refine level (y : ZMod N) ⟨ny, ?_⟩
      have : (((y : ZMod N)).val : ℤ) = y := by
        rw [ZMod.val_intCast, Int.emod_eq_of_lt y0 yN]
      rwa [this]
    intro y y0 yN ny
    rcases lt_or_ge y N with c' | c'
    · exact low y y0 c' ny
    have cyc : ((y - N : ℤ) : ZMod N) = (y : ZMod N) := by
      rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, sub_zero]
    have := period (y - N) (by omega) (by omega) (by rwa [cyc])
    rw [sub_add_cancel] at this
    rw [this]
    exact low _ (by omega) (by omega) (by rwa [cyc])
  have off_class : ∀ y : ℤ, (y : ZMod e) ≠ -(h : ZMod e) → (y : ZMod N) ≠ -(h : ZMod N) := by
    intro y hy
    refine ne_h y ?_
    rwa [map_intCast, map_neg, map_natCast]
  have τclass : ∀ z : ℤ, (z : ZMod e) = -(h : ZMod e) →
      ((z + τ : ℤ) : ZMod e) ≠ -(h : ZMod e) := by
    intro z hz e'
    rw [Int.cast_add, hz, add_eq_left] at e'
    exact small τ (by exact_mod_cast τ0) (by exact_mod_cast (show τ < e by omega)) e'
  -- the sites below `N`
  have below : ∀ y : ℤ, -(h : ℤ) ≤ y → y < N → S y → T y = T 0 := by
    have nonneg : ∀ y : ℤ, 0 ≤ y → y < N → S y → T y = T 0 := by
      intro y y0 yN Sy
      by_cases ny : (y : ZMod N) = -(h : ZMod N)
      swap
      · exact first_cycle y y0 (by omega) ny
      have cy : c (y : ZMod N) = 0 := by rw [ny, cm]
      have eyh : y = (N : ℤ) - h := by
        have : ((y + h : ℤ) : ZMod N) = 0 := by
          rw [Int.cast_add, ny, Int.cast_natCast, neg_add_cancel]
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
        obtain ⟨k, hk⟩ := this
        have k0 : 0 < k := by
          rcases le_or_gt k 0 with c' | c'
          · have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg N) c'
            omega
          · exact c'
        have k1 : k < 2 := by
          by_contra c'
          have := mul_le_mul_of_nonneg_left (not_lt.1 c') (Int.natCast_nonneg N)
          omega
        have : k = 1 := by omega
        rw [this, mul_one] at hk
        omega
      have a := adv τ y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) Sy cτ cy
      rw [a]
      have eyN : (y : ZMod e) = -(h : ZMod e) := by
        have := congrArg π ny
        rwa [map_intCast, map_neg, map_natCast] at this
      refine first_cycle _ (by omega) (by omega) (off_class _ ?_)
      rw [add_comm]
      exact τclass y eyN
    have main : ∀ k : ℕ, ∀ y : ℤ, y.natAbs = k → -(h : ℤ) ≤ y → y < 0 → S y → T y = T 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
      intro y yk hy yneg Sy
      have cy : c (y : ZMod N) = 0 := blank y hy (by omega)
      rw [adv τ y (by omega) hy (by omega) (by omega) (by omega) (by omega) Sy cτ cy]
      rcases lt_or_ge ((τ : ℤ) + y) 0 with c' | c'
      · refine ih ((τ : ℤ) + y).natAbs (by omega) _ rfl (by omega) c' (safe _ (by omega) ?_)
        intro e'
        have : ((τ + y + h : ℤ) : ZMod N) = 0 := by
          rw [Int.cast_add, e', Int.cast_natCast, neg_add_cancel]
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
        have := Int.le_of_dvd (by omega) this
        omega
      · refine nonneg _ c' (by omega) (safe _ (by omega) (off_class _ ?_))
        intro e'
        have : ((τ + y + h : ℤ) : ZMod e) = 0 := by
          rw [Int.cast_add, e', Int.cast_natCast, neg_add_cancel]
        exact small _ (by omega) (by omega) this
    intro y hy yN Sy
    rcases le_or_gt 0 y with c' | c'
    · exact nonneg y c' yN Sy
    · exact main y.natAbs y rfl hy c' Sy
  -- the sites from `N` on
  have sum_c : ∑ g, c g = 0 := by
    have : ∑ g, c (-(h : ZMod N) - g) = ∑ g, c g := Equiv.sum_comp (Equiv.subLeft _) c
    simp only [odd, sum_neg_distrib] at this
    have two : (2 : K) * ∑ g, c g = 0 := by linear_combination -this
    exact (mul_eq_zero.1 two).resolve_left two_ne_zero
  have pairs : ∀ z : ZMod N, ∑ g, (c g + c (z - g)) = 0 := fun z => by
    rw [sum_add_distrib, show ∑ g, c (z - g) = ∑ g, c g from
      Equiv.sum_comp (Equiv.subLeft z) c, sum_c, add_zero]
  have main : ∀ k : ℕ, ∀ y : ℤ, y.toNat = k → -(h : ℤ) ≤ y → y < (M : ℤ) * N - h → S y →
      T y = T 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro y yk hy top Sy
    rcases lt_or_ge y N with yN | yN
    · exact below y hy yN Sy
    by_contra ne
    have earlier : ∀ z : ℤ, -(h : ℤ) ≤ z → z < y → S z → T z = T 0 := by
      intro z hz zy Sz
      rcases lt_or_ge z N with zN | zN
      · exact below z hz zN Sz
      exact ih z.toNat (by omega) z rfl hz (by omega) Sz
    have cy : c (y : ZMod N) = 0 := by
      by_contra cy
      exact ne (active y hy top cy)
    -- a split of a site `y'` with a nonzero level
    have split : ∀ y' : ℤ, (N : ℤ) ≤ y' → y' < (M : ℤ) * N - h → T y' ≠ T 0 → ∀ g : ZMod N,
        c g ≠ 0 → g ≠ (y' : ZMod N) + h → (y' - g.val < y) → c g + c ((y' : ZMod N) - g) = 0 := by
      intro y' y'N top' ne' g cg gh less
      have vg := g.val_lt
      have g0 : g.val ≠ 0 := fun h' => cg (by
        rw [(ZMod.val_eq_zero g).1 h']
        simpa using c0)
      have zc : ((y' - g.val : ℤ) : ZMod N) = (y' : ZMod N) - g := by
        rw [Int.cast_sub, rep]
      have Sz : S (y' - g.val) := by
        refine safe _ (by omega) fun e' => gh ?_
        rw [zc, sub_eq_iff_eq_add] at e'
        rw [e']
        ring
      have Tz := earlier _ (by omega) less Sz
      have Tg : T (g.val : ℤ) = T 0 :=
        active _ (by omega) (by omega) (by rwa [rep])
      have sq := square (g.val : ℤ) (y' - g.val) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (S_of _ (by omega) (by rwa [rep])) Sz
      rw [show (g.val : ℤ) + (y' - g.val) = y' by ring, rep, zc, Tz, Tg, ← add_mul] at sq
      exact (mul_eq_zero.1 sq).resolve_right (sub_ne_zero.2 (Ne.symm ne'))
    -- first, the period of `c` puts `y` in the class of `-h` modulo `e`
    have ey : ((y + h : ℤ) : ZMod e) = 0 := by
      set i0 : ZMod N := (y : ZMod N) + h with hi0
      set f : ZMod N → K := fun g => c g + c ((y : ZMod N) - g) with hf
      have sym : ∀ g, f ((y : ZMod N) - g) = f g := fun g => by
        simp only [hf, sub_sub_cancel]
        exact add_comm _ _
      have gen0 : ∀ g, c g ≠ 0 → g ≠ i0 → f g = 0 := by
        intro g cg gi
        have g0 : g.val ≠ 0 := fun h' => cg (by
          rw [(ZMod.val_eq_zero g).1 h']
          simpa using c0)
        exact split y yN top ne g cg gi (by omega)
      have only : ∀ g, g ≠ i0 → g ≠ -(h : ZMod N) → f g = 0 := by
        intro g g1 g2
        by_cases cg : c g = 0
        swap
        · exact gen0 g cg g1
        by_cases cg' : c ((y : ZMod N) - g) = 0
        · simp only [hf, cg, cg', add_zero]
        rw [← sym]
        refine gen0 _ cg' fun e' => g2 ?_
        rw [hi0, sub_eq_iff_eq_add] at e'
        linear_combination -e'
      have ci0 : c i0 = 0 := by
        by_cases e' : i0 = -(h : ZMod N)
        · rw [e', cm]
        have v1 : f i0 = c i0 := by
          simp only [hf]
          rw [show (y : ZMod N) - i0 = -(h : ZMod N) by rw [hi0]; ring, cm, add_zero]
        have v2 : f (-(h : ZMod N)) = c i0 := by
          simp only [hf]
          rw [show (y : ZMod N) - -(h : ZMod N) = i0 by rw [hi0]; ring, cm, zero_add]
        have total := pairs (y : ZMod N)
        rw [← sum_subset (subset_univ {i0, -(h : ZMod N)}), sum_pair e'] at total
        · change f i0 + f (-(h : ZMod N)) = 0 at total
          rw [v1, v2, ← two_mul] at total
          exact (mul_eq_zero.1 total).resolve_left two_ne_zero
        · intro g _ hg
          rw [mem_insert, mem_singleton, not_or] at hg
          exact only g hg.1 hg.2
      have zero : ∀ g, f g = 0 := by
        intro g
        by_cases g1 : g = i0
        · subst g1
          simp only [hf]
          rw [show (y : ZMod N) - i0 = -(h : ZMod N) by rw [hi0]; ring, cm, ci0, add_zero]
        by_cases g2 : g = -(h : ZMod N)
        · subst g2
          simp only [hf]
          rw [show (y : ZMod N) - -(h : ZMod N) = i0 by rw [hi0]; ring, cm, ci0, add_zero]
        exact only g g1 g2
      have shift : ∀ g, c (g + i0) = c g := by
        intro g
        have h1 := zero (-(h : ZMod N) - g)
        simp only [hf] at h1
        rw [odd, show (y : ZMod N) - (-(h : ZMod N) - g) = g + i0 by rw [hi0]; ring] at h1
        linear_combination h1
      have := least i0 shift
      rwa [hi0, map_add, map_intCast, map_natCast, ← Int.cast_natCast (R := ZMod e) h,
        ← Int.cast_add] at this
    have eyc : (y : ZMod e) = -(h : ZMod e) := by
      rw [Int.cast_add, Int.cast_natCast] at ey
      exact eq_neg_of_add_eq_zero_left ey
    -- the site `y + τ` has the same level
    have topτ : y + τ < (M : ℤ) * N - h := by
      have d : (e : ℤ) ∣ (M : ℤ) * N - h - y := by
        have d1 : (e : ℤ) ∣ y + h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ey
        have d2 : (e : ℤ) ∣ (M : ℤ) * N := dvd_mul_of_dvd_right (by exact_mod_cast eN) _
        have := dvd_sub d2 d1
        rwa [show (M : ℤ) * N - (y + h) = (M : ℤ) * N - h - y by ring] at this
      have := Int.le_of_dvd (by omega) d
      omega
    have level' : T y = T (τ + y) := adv τ y (by omega) hy (by omega) (by omega) (by omega)
      (by omega) Sy
      cτ cy
    have ne' : T (y + τ) ≠ T 0 := by rwa [add_comm, ← level']
    set y' : ℤ := y + τ with hy'
    have y'c : (y' : ZMod N) = (y : ZMod N) + τ := by
      rw [hy', Int.cast_add, Int.cast_natCast]
    -- its splits
    set i1 : ZMod N := (y' : ZMod N) + h with hi1
    set f : ZMod N → K := fun g => c g + c ((y' : ZMod N) - g) with hf
    have sym : ∀ g, f ((y' : ZMod N) - g) = f g := fun g => by
      simp only [hf, sub_sub_cancel]
      exact add_comm _ _
    have gen1 : ∀ g, c g ≠ 0 → g ≠ (τ : ZMod N) → g ≠ i1 → f g = 0 := by
      intro g cg gτ gi
      have vg := g.val_lt
      have g0 : g.val ≠ 0 := fun h' => cg (by
        rw [(ZMod.val_eq_zero g).1 h']
        simpa using c0)
      have gt : τ < g.val := by
        refine lt_of_le_of_ne (not_lt.1 fun c' => cg ?_) fun e' => gτ ?_
        · have := blank (g.val : ℤ) (by omega) (by exact_mod_cast c')
          rwa [rep] at this
        · rw [e', ZMod.natCast_zmod_val]
      exact split y' (by omega) topτ ne' g cg gi (by omega)
    -- the values at the unpaired points
    have cy0 : c (y : ZMod N) = 0 := cy
    have per_y : ∀ g, c (g + ((y : ZMod N) + h)) = c g := fun g => by
      refine per g _ ?_
      rwa [map_add, map_intCast, map_natCast, ← Int.cast_natCast (R := ZMod e) h,
        ← Int.cast_add]
    have ci1 : c i1 = c (τ : ZMod N) := by
      rw [hi1, y'c, show (y : ZMod N) + τ + h = (τ : ZMod N) + ((y : ZMod N) + h) by ring, per_y]
    have vτ : f (τ : ZMod N) = c (τ : ZMod N) := by
      simp only [hf]
      rw [show (y' : ZMod N) - τ = (y : ZMod N) by rw [y'c]; ring, cy0, add_zero]
    have vy : f (y : ZMod N) = c (τ : ZMod N) := by
      rw [← vτ, ← sym (τ : ZMod N), y'c, add_sub_cancel_right]
    have vi1 : f i1 = c (τ : ZMod N) := by
      simp only [hf]
      rw [show (y' : ZMod N) - i1 = -(h : ZMod N) by rw [hi1]; ring, cm, add_zero, ci1]
    have vm : f (-(h : ZMod N)) = c (τ : ZMod N) := by
      rw [← vi1, ← sym i1, show (y' : ZMod N) - i1 = -(h : ZMod N) by rw [hi1]; ring]
    have only : ∀ g, g ≠ (τ : ZMod N) → g ≠ (y : ZMod N) → g ≠ i1 → g ≠ -(h : ZMod N) →
        f g = 0 := by
      intro g g1 g2 g3 g4
      by_cases cg : c g = 0
      swap
      · exact gen1 g cg g1 g3
      by_cases cg' : c ((y' : ZMod N) - g) = 0
      · simp only [hf, cg, cg', add_zero]
      rw [← sym]
      refine gen1 _ cg' (fun e' => g2 ?_) fun e' => g4 ?_
      · rw [sub_eq_iff_eq_add, y'c] at e'
        linear_combination -e'
      · rw [hi1, sub_eq_iff_eq_add] at e'
        linear_combination -e'
    -- the points are distinct modulo `e`
    have pτ : π (τ : ZMod N) = (τ : ZMod e) := map_natCast _ _
    have py : π (y : ZMod N) = -(h : ZMod e) := by rw [map_intCast, eyc]
    have pm : π (-(h : ZMod N)) = -(h : ZMod e) := by rw [map_neg, map_natCast]
    have pi1 : π i1 = (τ : ZMod e) := by
      rw [hi1, y'c, map_add, map_add, map_natCast, map_natCast, py]
      ring
    have τm : (τ : ZMod e) ≠ -(h : ZMod e) := by
      intro e'
      have : (((τ + h : ℕ) : ℤ) : ZMod e) = 0 := by
        rw [Int.cast_natCast, Nat.cast_add, e', neg_add_cancel]
      exact small _ (by omega) (by omega) this
    have dist : ∀ a b : ZMod N, π a = (τ : ZMod e) → π b = -(h : ZMod e) → a ≠ b :=
      fun a b ha hb e' => τm (by rw [← ha, e', hb])
    have total := pairs (y' : ZMod N)
    change ∑ g, f g = 0 at total
    by_cases z : (y : ZMod N) + h = 0
    · have ym : (y : ZMod N) = -(h : ZMod N) := eq_neg_of_add_eq_zero_left z
      have i1τ : i1 = (τ : ZMod N) := by
        rw [hi1, y'c]
        linear_combination z
      rw [← sum_subset (subset_univ {(τ : ZMod N), -(h : ZMod N)}),
        sum_pair (dist _ _ pτ pm), vτ, vm, ← two_mul] at total
      · exact first ((mul_eq_zero.1 total).resolve_left two_ne_zero)
      · intro g _ hg
        rw [mem_insert, mem_singleton, not_or] at hg
        exact only g hg.1 (by rw [ym]; exact hg.2) (by rw [i1τ]; exact hg.1) hg.2
    · have n1 : (τ : ZMod N) ≠ i1 := fun e' => z (by
        rw [hi1, y'c] at e'
        linear_combination -e')
      have n2 : (y : ZMod N) ≠ -(h : ZMod N) := fun e' => z (by rw [e', neg_add_cancel])
      have set4 : ∑ g ∈ ({(τ : ZMod N), (y : ZMod N), i1, -(h : ZMod N)} : Finset (ZMod N)), f g
          = 4 * c (τ : ZMod N) := by
        rw [sum_insert (by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨dist _ _ pτ py, n1, dist _ _ pτ pm⟩),
          sum_insert (by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨(dist _ _ pi1 py).symm, n2⟩),
          sum_pair (dist _ _ pi1 pm), vτ, vy, vi1, vm]
        ring
      rw [← sum_subset (subset_univ _) (fun g _ hg => ?_), set4] at total
      · exact first ((mul_eq_zero.1 total).resolve_left (by norm_num))
      · simp only [mem_insert, mem_singleton, not_or] at hg
        exact only g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
  intro i hi top Si
  exact main i.toNat i rfl hi top Si

end SkewExistenceAyb.Induction
