/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Clocks.Older
import SkewExistenceAyb.ClockMeas.SignedTables

/-!
# `eq:two-safe` on the cycle of gridded sites

`subsec:signed-measure` of `shields-2026-skew-existence-ayb.tex`.  The positions are read at the
representatives `siteRep b (z - g)` in `(0, bq]` of the cycle `ZMod q`, as in the regular step
(`TerminalInput.gridded`).  The grid of the first list makes the third leg vanish, and the
individual positive shifts leave only the grade zero.  On the cycle no literal zero position
enters.
-/

namespace SkewExistenceAyb.ClockMeas

open Finset

variable {K : Type*} [Field K] {U V : ℤ → ℤ → K} {M₀ N : ℕ} {hU hV : ℤ}
  {α β r b q g T R : ℕ}

/-- The leading list on the cycle. -/
def cycleF (U : ℤ → ℤ → K) (α b g : ℕ) {q : ℕ} (z : ZMod q) : K :=
  U α (siteRep b (z - (g : ZMod q)))

/-- The measured list of cost `r + n b` on the cycle. -/
def cycleE (V : ℤ → ℤ → K) (β r b g n : ℕ) {q : ℕ} (z : ZMod q) : K :=
  V (β + (r + n * b) : ℕ) (siteRep b (z - (g : ZMod q)))

/-- The older sums at two positions of the cycle and the third position fixed by them. -/
def cycleOld (U V : ℤ → ℤ → K) (hU hV : ℤ) (M₀ α β r b g n : ℕ) {q : ℕ} (x y : ZMod q) : K :=
  olderSum U V hU hV (α + β + (r + n * b) : ℕ) α β (siteRep b (x - (g : ZMod q)))
    (siteRep b (y - (g : ZMod q)))
    ((M₀ : ℤ) - (α + β + (r + n * b) : ℕ) - siteRep b (x - (g : ZMod q))
      - siteRep b (y - (g : ZMod q)))

/-- **`eq:two-safe` with the older sums**, on the cycle of gridded sites.  `shifts` is
`eq:strict-shifts` as `TerminalInput.gridded` states it. -/
theorem two_safe_cycle [NeZero q] (P : ChronPair U V M₀ N hU hV) (hα : -hU ≤ α) (hβ : -hV ≤ β)
    (b0 : 0 < b) (rb : r < b) (hg : α = b * g) (bM : b ∣ M₀) (third : ¬b ∣ β + r)
    (small : 2 * (b * q) ≤ M₀) (span : α + β + (r + T * b) + 3 * (b * q) ≤ N)
    (window : 3 * (b * q) + α + β + (r + T * b) ≤ R)
    (grid : ∀ v ≤ r + T * b, ∀ w : ℤ, (M₀ : ℤ) - N ≤ w → w ≤ M₀ → U (α + v : ℕ) w ≠ 0 →
      (b : ℤ) ∣ w ∧ b ∣ v)
    (period : ∀ s ≤ r + T * b, PeriodOffPairs (V (β + s : ℕ)) (β + s : ℕ) (b * q) b R)
    (shifts : ∀ v w, v + w ≤ T → ∀ x : ZMod q,
      U (α + b * v : ℕ) (siteRep b (x - (g : ZMod q))) ≠ 0 →
        ∀ y, cycleE V β r b g w (y + (x + (v : ZMod q))) = cycleE V β r b g w y)
    {n : ℕ} (hn : n ≤ T) (x y : ZMod q) :
    cycleF U α b g x * (cycleE V β r b g n y - cycleE V β r b g n (x + y))
      + cycleF U α b g y * (cycleE V β r b g n x - cycleE V β r b g n (x + y))
      + cycleOld U V hU hV M₀ α β r b g n x y = 0 := by
  have nb : n * b ≤ T * b := Nat.mul_le_mul_right _ hn
  have N0 := P.le
  set s : ZMod q → ℤ := fun z => siteRep b (z - (g : ZMod q)) with hs
  have sb : ∀ z, 0 < s z ∧ s z ≤ (b * q : ℕ) ∧ (b : ℤ) ∣ s z := fun z =>
    siteRep_bounds b0 _
  have sc : ∀ t : ℤ, ((b * q : ℕ) : ℤ) ∣ b * (t - g) - s (t : ZMod q) := fun t => by
    have := siteRep_intCast (M := q) (q := b) (t - g)
    simpa only [hs, Int.cast_sub, Int.cast_natCast] using this
  set c := r + n * b with hc
  set l : ℤ := (M₀ : ℤ) - (α + β + c : ℕ) - s x - s y with hl
  have bx := sb x
  have by' := sb y
  have cT : c ≤ r + T * b := by omega
  -- the third leg is off the grid
  have lw : (M₀ : ℤ) - N ≤ l ∧ l ≤ M₀ := by
    have h1 := bx
    have h2 := by'
    obtain ⟨p, hp⟩ : ∃ p, p = b * q := ⟨_, rfl⟩
    rw [← hp] at h1 h2 small span
    omega
  have lv : ∀ u ≤ c, U (α + u : ℕ) l = 0 := by
    intro u uc
    by_contra ne
    have d := (grid u (uc.trans cT) l lw.1 lw.2 ne).1
    apply third
    have h1 : (b : ℤ) ∣ (M₀ : ℤ) - α - (n * b : ℕ) := by
      refine dvd_sub (dvd_sub (Int.natCast_dvd_natCast.2 bM) ?_) ?_
      · exact Int.natCast_dvd_natCast.2 (hg ▸ Nat.dvd_mul_right _ _)
      · exact Int.natCast_dvd_natCast.2 (Nat.dvd_mul_left _ _)
    have h2 := dvd_sub (dvd_sub (dvd_sub h1 d) bx.2.2) by'.2.2
    refine Int.natCast_dvd_natCast.1 ?_
    convert h2 using 1
    rw [hl, hc]
    push_cast
    ring
  -- a value at the literal landing is the value at its representative
  have land : ∀ (x y : ZMod q) (v w : ℕ), v + w = n →
      V (β + (r + w * b) : ℕ) (s x + s y + α + (b * v : ℕ))
        = cycleE V β r b g w (y + (x + (v : ZMod q))) := by
    intro x y v w vw
    have hw : r + w * b ≤ r + T * b := by
      have := Nat.mul_le_mul_right b (show w ≤ T by omega)
      omega
    have hv : b * v ≤ T * b := by
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨tx, htx⟩ := ZMod.intCast_surjective x
    obtain ⟨ty, hty⟩ := ZMod.intCast_surjective y
    have e : y + (x + (v : ZMod q)) = ((ty + tx + v : ℤ) : ZMod q) := by
      push_cast
      rw [htx, hty]
      ring
    have h1 := sc tx
    have h2 := sc ty
    have h3 := sc (ty + tx + v)
    rw [htx] at h1
    rw [hty] at h2
    rw [← e] at h3
    have d : ((b * q : ℕ) : ℤ) ∣ (s x + s y + α + (b * v : ℕ)) - s (y + (x + (v : ZMod q))) := by
      have := dvd_add (dvd_sub h3 h1) (dvd_neg.2 h2)
      convert this using 1
      rw [hg]
      push_cast
      ring
    have bx := sb x
    have by' := sb y
    have bz := sb (y + (x + (v : ZMod q)))
    have off : ¬b ∣ β + (r + w * b) := fun h => third (by
      rw [← add_assoc] at h
      exact (Nat.dvd_add_left (Nat.dvd_mul_left _ _)).1 h)
    refine period _ hw _ _ (by omega) ?_ bz.1 ?_
      (fun h => off (Int.natCast_dvd_natCast.1 ((dvd_add_right h.1).1 h.2))) d
    · obtain ⟨p, hp⟩ : ∃ p, p = b * q := ⟨_, rfl⟩
      obtain ⟨bv, hbv⟩ : ∃ z, z = b * v := ⟨_, rfl⟩
      obtain ⟨tb, htb⟩ : ∃ z, z = T * b := ⟨_, rfl⟩
      rw [← hp] at bx by' window
      rw [← hbv] at hv ⊢
      rw [← htb] at hv window
      omega
    · refine bz.2.1.trans ?_
      obtain ⟨p, hp⟩ : ∃ p, p = b * q := ⟨_, rfl⟩
      rw [← hp] at window ⊢
      omega
  have leg : ∀ (x y : ZMod q) (u : ℕ), 0 < u → u ≤ c →
      U (α + u : ℕ) (s x) * (V (β + (c - u) : ℕ) (s x + s y + α + u) - V (β + (c - u) : ℕ) (s y))
        = 0 := by
    intro x y u u0 uc
    by_cases ne : U (α + u : ℕ) (s x) = 0
    · rw [ne, zero_mul]
    have bx := sb x
    have bu : b ∣ u := by
      obtain ⟨p, hp⟩ : ∃ p, p = b * q := ⟨_, rfl⟩
      rw [← hp] at bx small
      exact (grid u (uc.trans cT) (s x) (by omega) (by omega) ne).2
    obtain ⟨v, rfl⟩ := bu
    have vn : v ≤ n := by
      by_contra h
      have := Nat.mul_le_mul_left b (show n + 1 ≤ v by omega)
      rw [hc] at uc
      nlinarith
    have cu : c - b * v = r + (n - v) * b := by
      have := Nat.mul_le_mul_right b vn
      rw [hc, Nat.sub_mul, mul_comm b v]
      omega
    have base : V (β + (r + (n - v) * b) : ℕ) (s y)
        = cycleE V β r b g (n - v) y := rfl
    rw [cu, land x y v (n - v) (by omega), base, shifts v (n - v) (by omega) x ne y, sub_self,
      mul_zero]
  have E := signed_equation (c := c) P hα hβ (i := s x + α) (j := s y + α) (l := l + α)
    (by rw [hl]; push_cast; ring)
    (by
      obtain ⟨p, hp⟩ : ∃ p, p = b * q := ⟨_, rfl⟩
      rw [← hp] at bx small
      omega)
    (by
      obtain ⟨p, hp⟩ : ∃ p, p = b * q := ⟨_, rfl⟩
      rw [← hp] at bx small
      omega)
    (by
      obtain ⟨p, hp⟩ : ∃ p, p = b * q := ⟨_, rfl⟩
      rw [← hp] at by' small
      omega)
    (by
      obtain ⟨p, hp⟩ : ∃ p, p = b * q := ⟨_, rfl⟩
      rw [← hp] at by' small
      omega)
    (by omega) (by omega)
    (fun u uc => by
      unfold signedX
      rw [add_sub_cancel_right]
      exact lv u uc)
    (fun u u0 uc => by
      unfold signedX signedY
      rw [add_sub_cancel_right, add_sub_cancel_right,
        show s x + α + (s y + α) + u - α = s x + s y + α + u by ring]
      exact leg x y u u0 uc)
    (fun u u0 uc => by
      unfold signedX signedY
      rw [add_sub_cancel_right, add_sub_cancel_right,
        show s x + α + (s y + α) + u - α = s y + s x + α + u by ring]
      exact leg y x u u0 uc)
  have zero : V (β + c : ℕ) (s x + s y + α) = cycleE V β r b g n (x + y) := by
    have := land x y 0 n (by omega)
    simpa only [mul_zero, Nat.cast_zero, add_zero, add_comm y x, ← hc] using this
  unfold signedX signedY signedOld at E
  simp only [add_zero, add_sub_cancel_right] at E
  rw [show s x + α + (s y + α) - α = s x + s y + α by ring, zero] at E
  exact E

/-- **The zero leg on the cycle.**  With the older sums vanishing on safe pairs and averaging to
zero at the unsafe classes, the measured list is constant on the group of active safe shifts. -/
theorem constant_cycle [CharZero K] [NeZero q] (P : ChronPair U V M₀ N hU hV) (hα : -hU ≤ α)
    (hβ : -hV ≤ β) (b0 : 0 < b) (rb : r < b) (hg : α = b * g) (bM : b ∣ M₀)
    (third : ¬b ∣ β + r) (small : 2 * (b * q) ≤ M₀)
    (span : α + β + (r + T * b) + 3 * (b * q) ≤ N)
    (window : 3 * (b * q) + α + β + (r + T * b) ≤ R)
    (grid : ∀ v ≤ r + T * b, ∀ w : ℤ, (M₀ : ℤ) - N ≤ w → w ≤ M₀ → U (α + v : ℕ) w ≠ 0 →
      (b : ℤ) ∣ w ∧ b ∣ v)
    (period : ∀ s ≤ r + T * b, PeriodOffPairs (V (β + s : ℕ)) (β + s : ℕ) (b * q) b R)
    (shifts : ∀ v w, v + w ≤ T → ∀ x : ZMod q,
      U (α + b * v : ℕ) (siteRep b (x - (g : ZMod q))) ≠ 0 →
        ∀ y, cycleE V β r b g w (y + (x + (v : ZMod q))) = cycleE V β r b g w y)
    {n : ℕ} (hn : n ≤ T) {f E : ZMod q → K} (hf : f = cycleF U α b g)
    (hE : E = cycleE V β r b g n) {S : Set (ZMod q)} (h0 : (0 : ZMod q) ∈ S)
    (old : ∀ x ∈ S, ∀ y ∈ S, cycleOld U V hU hV M₀ α β r b g n x y = 0)
    (hland : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S → f x + f y = 0)
    (rest : ∀ i ∈ AddSubgroup.closure {a | a ∈ S ∧ f a ≠ 0}, i ∉ S →
      ∃ J : Finset (ZMod q), J.Nonempty ∧
        (∀ j ∈ J, j ∈ S ∧ j ∈ AddSubgroup.closure {a | a ∈ S ∧ f a ≠ 0}) ∧
        ∑ j ∈ J, cycleOld U V hU hV M₀ α β r b g n i j = 0 ∧
        ((f i ≠ 0 ∧ ∀ j ∈ J, f j = -f i) ∨
          ∃ lev : K, lev ≠ 0 ∧ (∀ j ∈ J, f j = lev) ∧
            ∀ j ∈ J, i + j ∈ S ∧ i + j ∈ AddSubgroup.closure {a | a ∈ S ∧ f a ≠ 0}))
    {x : ZMod q} (hx : x ∈ AddSubgroup.closure {a | a ∈ S ∧ f a ≠ 0}) : E x = E 0 := by
  have eq : ∀ x y : ZMod q, f x • (E y - E (x + y)) + f y • (E x - E (x + y))
      + cycleOld U V hU hV M₀ α β r b g n x y = 0 := fun x y => by
    rw [hf, hE]
    exact two_safe_cycle P hα hβ b0 rb hg bM third small span window grid period shifts hn x y
  refine constant_on_class (S := S) (fun x hx y hy => ?_) hland h0 (fun i hi iS safe => ?_) hx
  · have e := eq x y
    rwa [old x hx y hy, add_zero] at e
  · obtain ⟨J, ne, mem, mean, kind⟩ := rest i hi iS
    have heq := fun j (_ : j ∈ J) => eq i j
    have sv : ∀ j ∈ J, E j = E 0 := fun j hj => safe j (mem j hj).1 (mem j hj).2
    rcases kind with ⟨fi, opp⟩ | ⟨lev, lev0, val, sums⟩
    · exact remaining_site_opposite ne fi sv opp heq mean
    · exact remaining_site_constant ne lev0 sv (fun j hj => safe _ (sums j hj).1 (sums j hj).2)
        val heq mean

/-- **The regular step feeds `shifts`.**  Under `TerminalInput` the individual shifts of
`TerminalInput.gridded` give `eq:two-safe` with older sums at every pair of the cycle. -/
theorem two_safe_of_terminal [CharZero K] [NeZero q] {a c h : ℕ}
    (D : TerminalInput U V M₀ N hU hV α a r b c q g T R h) (third : ¬b ∣ a + r)
    (period : ∀ z ∈ AddSubgroup.zmultiples (c : ZMod q), ∀ x : ZMod q,
      cycleF U α b g (x + z) = cycleF U α b g x)
    (odd : ∀ x : ZMod q, cycleF U α b g ((g : ZMod q) - x) = -cycleF U α b g x)
    (nonzero : ∃ x : ZMod q, cycleF U α b g x ≠ 0) {n : ℕ} (hn : n ≤ T) (x y : ZMod q) :
    cycleF U α b g x * (cycleE V a r b g n y - cycleE V a r b g n (x + y))
      + cycleF U α b g y * (cycleE V a r b g n x - cycleE V a r b g n (x + y))
      + cycleOld U V hU hV M₀ α a r b g n x y = 0 := by
  have G := D.gridded third period odd nonzero
  refine two_safe_cycle D.pair D.age_first D.age_second D.step_pos D.residue D.age_grid D.base
    third D.fit_base D.fit_span (by have := D.fit_window; omega) D.grid D.period ?_ hn x y
  exact fun v w vw z nz y => G.2 v w vw z nz y

end SkewExistenceAyb.ClockMeas
