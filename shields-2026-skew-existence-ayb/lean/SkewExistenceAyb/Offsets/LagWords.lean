/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LagLate
import SkewExistenceAyb.FirstGrid.PostRows

/-!
# `lem:lag-slice` on the arrays of two words

The stable step `b` and its cycles are built from the measured cycles of the strict divisor `l`,
so that the growth of the lemma reaches `b`.  The lemma is then composed on one pair of arrays,
the coefficient matrices of a coequal pair: skewness and `eq:polarized` are those of the words,
the lag and the post rows are those of `subsec:first-grid`, and the grids of both arrays and the
layers of the reduced test come from the data of `lem:late-extension`.

* `exists_stable_cycles`: the stable step and its cycles, completed by zero at a coincidence.
* `lag_slice_of_words`: **`lem:lag-slice`**.
-/

namespace SkewExistenceAyb.Offsets

open Finset SkewExistenceAyb.Layers SkewExistenceAyb.FirstGrid SkewExistenceAyb.Boxes
  SkewExistenceAyb.Induction SkewGluing

variable {K : Type*} [Field K]

omit [Field K] in
/-- From a grid reached below `l`, the growth ends at a grid whose own shift preserves the lists
below it. -/
private theorem exists_stable {G : ℕ → ℤ → K} {a : ℤ} {d l : ℕ} (l0 : 0 < l)
    (per : ∀ v x, G v (x + l) = G v x) (p : ℕ) (pl : p ∣ l) (g : LagData.Grows G a d l p) :
    ∃ b, b ∣ l ∧ LagData.Grows G a d l b ∧ LagData.Preserves G a b b := by
  classical
  induction h : l - p using Nat.strong_induction_on generalizing p with
  | _ m ih =>
  by_cases stable : LagData.Preserves G a p p
  · exact ⟨p, pl, g, stable⟩
  have p0 : 0 < p := Nat.pos_of_dvd_of_pos pl l0
  have add : ∀ I J : ℤ, (p : ℤ) ∣ I → LagData.Preserves G a p I → LagData.Preserves G a p J →
      LagData.Preserves G a p (I + J) := by
    intro I J pI hI hJ v v0 vp j off
    rw [← add_assoc, hJ v v0 vp (j + I) fun c => off ⟨(dvd_add_left pI).1 c.1, c.2⟩]
    exact hI v v0 vp j off
  have neg : ∀ I : ℤ, (p : ℤ) ∣ I → LagData.Preserves G a p I →
      LagData.Preserves G a p (-I) := by
    intro I pI hI v v0 vp j off
    have := hI v v0 vp (j + -I) fun c => off ⟨(dvd_add_left (dvd_neg.2 pI)).1 c.1, c.2⟩
    rw [neg_add_cancel_right] at this
    exact this.symm
  have mult : ∀ (I : ℤ), (p : ℤ) ∣ I → LagData.Preserves G a p I → ∀ k : ℤ,
      (p : ℤ) ∣ k * I ∧ LagData.Preserves G a p (k * I) := by
    intro I pI hI k
    have nat : ∀ (J : ℤ), (p : ℤ) ∣ J → LagData.Preserves G a p J → ∀ k : ℕ,
        LagData.Preserves G a p ((k : ℤ) * J) := by
      intro J pJ hJ k
      induction k with
      | zero => intro v _ _ j _; simp
      | succ k ih =>
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact add _ _ (dvd_mul_of_dvd_right pJ _) ih hJ
    refine ⟨dvd_mul_of_dvd_right pI _, ?_⟩
    obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
    · exact nat I pI hI k
    · rw [neg_mul, ← mul_neg]
      exact nat _ (dvd_neg.2 pI) (neg I pI hI) k
  have lS : (p : ℤ) ∣ (l : ℤ) ∧ LagData.Preserves G a p l :=
    ⟨Int.natCast_dvd_natCast.2 pl, fun v _ _ j _ => per v j⟩
  have ex : ∃ q : ℕ, 0 < q ∧ (p : ℤ) ∣ (q : ℤ) ∧ LagData.Preserves G a p q := ⟨l, l0, lS⟩
  obtain ⟨q0, pq, hq⟩ := Nat.find_spec ex
  set q := Nat.find ex with hqd
  have least : ∀ I : ℤ, (p : ℤ) ∣ I → LagData.Preserves G a p I → (q : ℤ) ∣ I := by
    intro I pI hI
    have qz : (q : ℤ) ≠ 0 := by omega
    have r0 := Int.emod_nonneg I qz
    have rq := Int.emod_lt_of_pos I (show (0 : ℤ) < q by omega)
    have m := mult q pq hq (-(I / q))
    have pr : (p : ℤ) ∣ I % q ∧ LagData.Preserves G a p (I % q) := by
      rw [show I % (q : ℤ) = I + -(I / q) * q by
        rw [neg_mul, ← sub_eq_add_neg, mul_comm]; exact Int.emod_def _ _]
      exact ⟨dvd_add pI m.1, add _ _ pI hI m.2⟩
    refine Int.dvd_of_emod_eq_zero (by_contra fun c => ?_)
    obtain ⟨r, hr⟩ : ∃ r : ℕ, I % (q : ℤ) = r := ⟨(I % q).toNat, by omega⟩
    rw [hr] at pr c rq
    exact Nat.find_min ex (show r < Nat.find ex by omega) ⟨by omega, pr⟩
  have pq' : p ∣ q := Int.natCast_dvd_natCast.1 pq
  have ql : q ∣ l := Int.natCast_dvd_natCast.1 (least l lS.1 lS.2)
  have ne : q ≠ p := fun c => stable (c ▸ hq)
  have lt : p < q := lt_of_le_of_ne (Nat.le_of_dvd q0 pq') ne.symm
  have qle : q ≤ l := Nat.le_of_dvd l0 ql
  exact ih (l - q) (by omega) q ql (.step g pq' ql least) rfl

/-- **The stable step and its cycles**: from cycles of period `l`, odd about `-a - v`, with a
leading list of period `d`, there is a step `b` with `d ∣ b ∣ l` and `b`-cycles, completed by
zero at a coincidence, to which the growth from `d` passes. -/
theorem exists_stable_cycles [CharZero K] {G : ℕ → ℤ → K} {a : ℤ} {d l : ℕ} (l0 : 0 < l)
    (dl : d ∣ l) (ag : -(d : ℤ) < a) (al : a < d) (per : ∀ v x, G v (x + l) = G v x)
    (odd : ∀ v x, G v x = -G v (-a - v - x)) (lead : ∀ x, G 0 (x + d) = G 0 x) :
    ∃ (b : ℕ) (F : ℕ → ℤ → K), d ∣ b ∧ b ∣ l ∧ LagData.Grows F a d b b ∧
      (∀ v x, F v (x + b) = F v x) ∧ (∀ v x, F v x = -F v (-a - v - x)) ∧ F 0 = G 0 ∧
      ∀ v < b, ∀ x, ¬((b : ℤ) ∣ x ∧ (b : ℤ) ∣ a + v) → F v x = G v x := by
  obtain ⟨b, bl, g, stable⟩ := exists_stable (a := a) l0 per d dl .base
  have db : d ∣ b := (g.dvd dl).1
  have b0 : 0 < b := Nat.pos_of_dvd_of_pos bl l0
  set F : ℕ → ℤ → K := fun v x =>
    if v < b then (if (b : ℤ) ∣ x ∧ (b : ℤ) ∣ a + v then 0 else G v x) else 0 with hF
  have same : ∀ v < b, ∀ x, ¬((b : ℤ) ∣ x ∧ (b : ℤ) ∣ a + v) → F v x = G v x := by
    intro v vb x off
    simp only [hF, ite_eq_left vb, ite_eq_right off]
  have zero : F 0 = G 0 := by
    funext x
    by_cases c : (b : ℤ) ∣ x ∧ (b : ℤ) ∣ a + (0 : ℕ)
    swap
    · exact same 0 b0 x c
    have dx : (d : ℤ) ∣ x := dvd_trans (Int.natCast_dvd_natCast.2 db) c.1
    have a0 : a = 0 := by
      have dbz : (d : ℤ) ∣ b := Int.natCast_dvd_natCast.2 db
      have da : (d : ℤ) ∣ a := by simpa using dvd_trans dbz c.2
      exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs da (by omega)
    have P : Function.Periodic (G 0) (d : ℤ) := lead
    have at0 : ∀ y : ℤ, (d : ℤ) ∣ y → G 0 y = G 0 0 := by
      rintro y ⟨k, hk⟩
      rw [show y = 0 + k * d by rw [hk, zero_add, mul_comm]]
      exact P.int_mul k 0
    have g0 : G 0 0 = 0 := by
      have := odd 0 0
      rw [a0] at this
      simp only [neg_zero, Nat.cast_zero, sub_zero] at this
      exact CharZero.eq_neg_self_iff.1 this
    rw [at0 x dx, g0]
    simp only [hF, ite_eq_left b0, ite_eq_left c]
  have trans : ∀ p : ℕ, LagData.Grows G a d l p → p ∣ b → LagData.Grows F a d b p := by
    intro p gp
    induction gp with
    | base => intro _; exact .base
    | @step p p' _ pp' _ least ih =>
      intro p'b
      have pb := pp'.trans p'b
      refine .step (ih pb) pp' p'b fun I pI pres => least I pI fun v v0 vp j off => ?_
      have vb : v < b := lt_of_lt_of_le vp (Nat.le_of_dvd b0 pb)
      have bp : (p : ℤ) ∣ b := Int.natCast_dvd_natCast.2 pb
      have off' : ∀ y : ℤ, ¬((p : ℤ) ∣ y ∧ (p : ℤ) ∣ a + v) →
          ¬((b : ℤ) ∣ y ∧ (b : ℤ) ∣ a + v) :=
        fun y c c' => c ⟨bp.trans c'.1, bp.trans c'.2⟩
      rw [← same v vb _ (off' _ fun c => off ⟨(dvd_add_left pI).1 c.1, c.2⟩),
        ← same v vb _ (off' _ off)]
      exact pres v v0 vp j off
  refine ⟨b, F, db, bl, trans b g dvd_rfl, fun v x => ?_, fun v x => ?_, zero, same⟩
  · rcases Nat.eq_zero_or_pos v with rfl | v0
    · rw [zero]
      have P : Function.Periodic (G 0) (d : ℤ) := lead
      obtain ⟨k, hk⟩ := db
      rw [hk, Nat.cast_mul, mul_comm]
      exact P.nat_mul k x
    by_cases vb : v < b
    swap
    · simp only [hF, ite_eq_right vb]
    have e : (b : ℤ) ∣ x + b ↔ (b : ℤ) ∣ x := dvd_add_self_right
    by_cases c : (b : ℤ) ∣ x ∧ (b : ℤ) ∣ a + v
    · simp only [hF, ite_eq_left vb, e, ite_eq_left c]
    rw [same v vb _ (by rwa [e]), same v vb _ c]
    exact stable v v0 vb x c
  · by_cases vb : v < b
    swap
    · simp only [hF, ite_eq_right vb, neg_zero]
    have e : (b : ℤ) ∣ a + v → ((b : ℤ) ∣ -a - v - x ↔ (b : ℤ) ∣ x) := by
      intro c
      rw [show -a - (v : ℤ) - x = -(a + v) - x by ring]
      exact (dvd_sub_right (dvd_neg.2 c))
    by_cases c : (b : ℤ) ∣ x ∧ (b : ℤ) ∣ a + v
    · simp only [hF, ite_eq_left vb, ite_eq_left c, ite_eq_left (And.intro ((e c.2).2 c.1) c.2),
        neg_zero]
    rw [same v vb x c, same v vb _ fun c' => c ⟨(e c'.2).1 c'.1, c'.2⟩]
    exact odd v x

/-- **`lem:lag-slice` for two words.**  `G` are the measured cycles of the strict divisor `l`.
There is a step `b`, `d ∣ b ∣ l`, depending on the cycles alone, at which the slice of cost zero of
every coequal pair has both exponents on `b`, provided the pair carries the measured values, the
first-grid data with every grade below `b` zero, the late data at each grade, and, according to
the case, the top layers (`H = t`) or the `p`-step (`t < H`). -/
theorem lag_slice_of_words {G : ℕ → ℤ → HField} {a : ℤ} {d l : ℕ} (d0 : 0 < d) (l0 : 0 < l)
    (dl : d ∣ l) (ag : -(d : ℤ) < a) (al : a < d) (per : ∀ v x, G v (x + l) = G v x)
    (odd : ∀ v x, G v x = -G v (-a - v - x)) (lead : ∀ x, G 0 (x + d) = G 0 x)
    (least : ∀ p : ℤ, (∀ x, G 0 (x + p) = G 0 x) → (d : ℤ) ∣ p)
    (blank : ∀ x, 0 ≤ x → x ≤ -a → G 0 x = 0) :
    ∃ b : ℕ, d ∣ b ∧ b ∣ l ∧ ∀ {F B : Diagram} {n e t H p : ℕ} (h : Coequal F B (n + e)),
      l ∣ t → l ∣ n → t + 4 * b ≤ n → a ≤ e →
      ShortStep h.turn PowerSeries.X t e b (b - 1) →
      (∀ i : ℤ, ¬(b : ℤ) ∣ i → zEntry (ent h.turn.xM) (n - i) (i + t) ≠ 0 → (d : ℤ) ∣ i) →
      MeasuredLists b n a (ent h.xM) G →
      (∀ v < b, 0 < v → 0 < a + v → a + v < b →
        LateAt b t n H p a (ent h.xM) (ent h.turn.xM) v) →
      (H = t → t + a < b → ∀ x r : ℕ, (n : ℤ) + a ≤ x + r → x + r + t < n + b →
        ent h.xM x r = 0) →
      (t < H → ∀ s : ℕ, s + d ≤ b → ∀ α ≤ s, ∀ i i' : ℤ, Admitted b n a i →
        Admitted b n a i' → i + i' + t + α ≤ n + max (-a) 0 → (p : ℤ) ∣ i' - (n - t - α - i) →
          zEntry (ent h.turn.xM) (n - i') (i' + t + α)
            = zEntry (ent h.turn.xM) (n - (n - t - α - i)) ((n - t - α - i) + t + α)) →
      ∀ i : ℤ, zEntry (ent h.turn.xM) (n - i) (i + t) ≠ 0 →
        (b : ℤ) ∣ (n : ℤ) - i ∧ (b : ℤ) ∣ i + t := by
  obtain ⟨b, C, db, bl, grows, Cper, Codd, C0, same⟩ :=
    exists_stable_cycles l0 dl ag al per odd lead
  refine ⟨b, db, bl, fun {F B n e t H p} h lt ln room ae S zero lists late top step i ne => ?_⟩
  have b0 : 0 < b := Nat.pos_of_dvd_of_pos bl l0
  have bt : b ∣ t := bl.trans lt
  have bn : b ∣ n := bl.trans ln
  have bnz : (b : ℤ) ∣ n := Int.natCast_dvd_natCast.2 bn
  have btz : (b : ℤ) ∣ t := Int.natCast_dvd_natCast.2 bt
  have t0 := S.t_pos
  have dble : d ≤ b := Nat.le_of_dvd b0 db
  -- at `b = d` the slice is on `b` already
  by_cases bd : b = d
  · have bi : (b : ℤ) ∣ i := by
      by_contra c
      have := zero i c ne
      rw [← bd] at this
      exact c this
    exact ⟨dvd_sub bnz bi, dvd_add bi btz⟩
  have b2 : 2 * d ≤ b := by
    obtain ⟨k, hk⟩ := db
    have k2 : 2 ≤ k := by
      rcases k with _ | _ | k
      · rw [mul_zero] at hk; omega
      · rw [zero_add, mul_one] at hk; exact absurd hk bd
      · omega
    have := Nat.mul_le_mul_left d k2
    omega
  -- the cycles carry the measured values
  have zeroAt : ∀ v : ℕ, a + v = 0 → G v 0 = 0 := by
    intro v c
    have := odd v 0
    rw [show -a - (v : ℤ) - 0 = 0 by omega] at this
    exact CharZero.eq_neg_self_iff.1 this
  have lists' : MeasuredLists b n a (ent h.xM) C := by
    refine ⟨fun z hz zf => ?_, fun v vb av z hz zf => ?_, fun v vb ab => ?_,
      fun v vb v0 av ab z hz zf off => ?_⟩
    · rw [C0]; exact lists.grade_zero z hz zf
    · rw [lists.nonpositive v vb av z hz zf]
      by_cases c : (b : ℤ) ∣ z ∧ (b : ℤ) ∣ a + v
      swap
      · exact (same v vb z c).symm
      have z0 : z = 0 := by
        rcases hz.2.2 with off | z0
        · exact absurd c.1 off
        · exact z0
      have av0 : a + (v : ℤ) = 0 :=
        Int.eq_zero_of_dvd_of_natAbs_lt_natAbs c.2 (by omega)
      have e := Codd v 0
      rw [show -a - (v : ℤ) - 0 = 0 by omega] at e
      rw [z0, zeroAt v av0, CharZero.eq_neg_self_iff.1 e]
    · rw [lists.at_zero v vb ab]
      by_cases c : (b : ℤ) ∣ (0 : ℤ) ∧ (b : ℤ) ∣ a + v
      swap
      · exact (same v vb 0 c).symm
      have av0 : a + (v : ℤ) = 0 :=
        Int.eq_zero_of_dvd_of_natAbs_lt_natAbs c.2 (by omega)
      have e := Codd v 0
      rw [show -a - (v : ℤ) - 0 = 0 by omega] at e
      rw [zeroAt v av0, CharZero.eq_neg_self_iff.1 e]
    · rw [lists.regular v vb v0 av ab z hz zf off]
      refine (same v vb z fun c => off ?_).symm
      exact dvd_add c.2 c.1
  -- one grade of late data
  have dz : (d : ℤ) + d ≤ b := by exact_mod_cast (show d + d ≤ b by omega)
  obtain ⟨L, hI, LX, LY, Lb, Lt, LH, Lp, -, Ln, La, -⟩ :=
    late d (by omega) d0 (by omega) (by omega)
  have bl' : b ∣ L.l := Lb ▸ L.hbl
  have bP : b ∣ L.P := bl'.trans L.hlP
  have bp : b ∣ L.p := bP.trans L.hPp
  have Pm : L.P ∣ L.m := L.hPp.trans L.hpm
  have Rn : (L.m : ℤ) + L.R = n + a := by omega
  have skew := h.turn.ent_skew
  have Yx : ∀ x y : ℕ, x < t → ent h.turn.xM x y = 0 := by
    intro x y xt
    have := S.below xt y
    rwa [substXY_X] at this
  have Ylow : ∀ x y : ℕ, x + y < n → ent h.turn.xM x y = 0 := by
    intro x y c
    have := S.below_lowest x y (by omega)
    rwa [substXY_X] at this
  have Ypost : ∀ x y : ℕ, t < x → x < t + b → ent h.turn.xM x y = 0 := by
    intro x y tx xb
    have := S.post (by omega) tx xb y
    rwa [substXY_X] at this
  have A : Arrays d b t n (n + e) a (ent h.xM) (ent h.turn.xM) := by
    refine
      { X_skew := h.ent_skew
        Y_skew := skew
        X_row := fun j => ?_
        polarized := fun x hx y hy z hz => h.polarized hx hy hz
        d_pos := d0
        d_b := db
        b_pos := b0
        b_t := bt
        b_le_t := Nat.le_of_dvd t0 bt
        b_n := bn
        a_gt := ag
        a_lt := al
        fit := by omega
        Y_below := Ylow
        Y_lag := fun x y _ yt => by rw [skew, Yx y x yt, neg_zero]
        Y_grid := fun x y c ne' => ?_
        X_old := fun x r c ne' => ?_ }
    · unfold ent
      split_ifs
      · exact h.xM_zero_row _
      · rfl
    · by_cases c' : x + y < n
      · exact absurd (Ylow x y c') ne'
      have := L.Y_layers x y (by omega) (by omega) (by rw [LY]; exact ne')
      exact bl'.trans this.1
    · rw [← LX] at ne'
      by_cases c' : x + r < L.m
      · exact absurd (L.X_below x r c') ne'
      have := L.X_layers x r (by omega) (by omega) ne'
      exact ⟨bP.trans this.1, bP.trans this.2⟩
  have tie : H = t → Arrays.Tie b t n (ent h.xM) (ent h.turn.xM) ∧
      ∀ α : ℕ, 0 < α → α < b → zEntry (ent h.turn.xM) n (t + α) = 0 := by
    intro Ht
    have mt : L.m + t = n := by omega
    refine ⟨⟨fun x r c => ?_, fun x r c1 c2 => ?_, fun x r c ne' => ?_, fun x y c1 c2 => ?_⟩,
      fun α α0 αb => ?_⟩
    · rw [← LX]; exact L.X_below x r (by omega)
    · by_cases c : (n : ℤ) + a ≤ x + r
      · exact top Ht (by omega) x r c c2
      by_contra ne'
      rw [← LX] at ne'
      have P := L.X_layers x r (by omega) (by omega) ne'
      have d' : L.P ∣ x + r - L.m := Nat.dvd_sub (Nat.dvd_add P.1 P.2) Pm
      have := Nat.le_of_dvd (by omega) d'
      have := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos Pm (by have := L.hQm; have := L.hQ; omega)) bP
      omega
    · rw [← LX] at ne'
      have xm : x + r = L.m := by omega
      have px := (L.a_supp x r xm ne').1
      have pr : L.p ∣ r := (Nat.dvd_add_right px).1 (xm ▸ L.hpm)
      exact bp.trans pr
    · have := S.grades (x + y - n) x y (by omega) (by omega) (by omega)
      rwa [substXY_X] at this
    · rw [← Nat.cast_add, zEntry_nat, skew, Ypost (t + α) n (by omega) (by omega), neg_zero]
  have Ylow' : ∀ α : ℕ, α + d ≤ b → ∀ x y : ℤ, x + y = (n : ℤ) + t + α → x < t →
      zEntry (ent h.turn.xM) x y = 0 := by
    intro α αb x y e' xt
    have := S.lag_field n d α αb x y e' xt
    rwa [show substXY PowerSeries.X (ent h.turn.xM) = ent h.turn.xM from
      funext fun i => funext fun j => substXY_X _ i j] at this
  have Ypost' : ∀ α : ℕ, α + d ≤ b → ∀ x y : ℤ, x + y = (n : ℤ) + t + α → (t : ℤ) < x →
      x < t + b → zEntry (ent h.turn.xM) x y = 0 := by
    intro α αb x y e' tx xb
    have := S.post_field (by omega) n d α αb x y e' tx xb
    rwa [show substXY PowerSeries.X (ent h.turn.xM) = ent h.turn.xM from
      funext fun i => funext fun j => substXY_X _ i j] at this
  refine A.lag_slice_of_late room Ylow' Ypost' Cper (fun x => by rw [C0]; exact lead x)
    (fun q hq => least q (by rwa [C0] at hq)) Codd (fun x x0 xa => by rw [C0]; exact blank x x0 xa)
    zero lists' late tie step grows ne

end SkewExistenceAyb.Offsets
