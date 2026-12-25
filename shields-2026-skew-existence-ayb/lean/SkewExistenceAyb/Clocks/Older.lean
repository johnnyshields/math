/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Clocks.Terminal

/-!
# The older-term tests on the terminal tables

The three tests on the older sums of `eq:higher-histories` in the two means of
`prop:stopped-period`.  Two facts are used: below the respective ages both exponents are on `h`
(`eq:terminal-data`), and the older partners have their `p`-step off the multiples of `h`, which
is what the terminal lists of `subsec:clock-high` and `subsec:clock-low` supply.  Chained with
the tables, this leaves the two inductions of `prop:stopped-period` conditional on these two
facts, the grid of the first list and the `p`-step of the second.
-/

namespace SkewExistenceAyb

open Finset

variable {K : Type*} [Field K]

/-- Below the age `α` both exponents of the table are on `h`. -/
def OlderGrid (U : ℤ → ℤ → K) (α h : ℕ) : Prop :=
  ∀ u < (α : ℤ), ∀ w : ℤ, U u w ≠ 0 → (h : ℤ) ∣ w ∧ (h : ℤ) ∣ w + u

/-- The list of grade `t` has the period `p` on the fitted sites `(0, R]` of the regular classes,
where neither exponent is a multiple of `h`. -/
def PeriodReg (F : ℤ → K) (t : ℤ) (p h R : ℕ) : Prop :=
  ∀ w w' : ℤ, 0 < w → w ≤ R → 0 < w' → w' ≤ R → ¬ (h : ℤ) ∣ w → ¬ (h : ℤ) ∣ w + t →
    (p : ℤ) ∣ w - w' → F w = F w'

/-- Off the multiples of `h` neither history has an entry on the leg. -/
theorem older_leg_eq_zero {U V : ℤ → ℤ → K} {γ a h : ℕ} (gU : OlderGrid U γ h)
    (gV : OlderGrid V a h) {hU hV lam i : ℤ} (hi : ¬ (h : ℤ) ∣ i) (j : ℤ) :
    firstOld U V hU hV lam γ i j + secondOld U V hU hV lam γ a i j = 0 := by
  have h1 : firstOld U V hU hV lam γ i j = 0 := by
    refine sum_eq_zero fun u hu => ?_
    rw [show U u i = 0 from by_contra fun hne => hi (gU u (mem_filter.1 hu).2 i hne).1,
      zero_mul]
  have h2 : secondOld U V hU hV lam γ a i j = 0 := by
    refine sum_eq_zero fun v hv => ?_
    rw [show V v i = 0 from by_contra fun hne => hi (gV v (mem_filter.1 hv).2.1 i hne).1,
      zero_mul]
  rw [h1, h2, add_zero]

/-- A class of the cycle `ZMod q` lies in the multiples of `c` exactly when its site lies in the
multiples of `h = b c`. -/
theorem mem_zmultiples_iff_site {b c q h : ℕ} [NeZero q] (hb : 0 < b) (hh : h = b * c)
    (hc : c ∣ q) (z : ZMod q) :
    z ∈ AddSubgroup.zmultiples (c : ZMod q) ↔ (h : ℤ) ∣ siteRep b z := by
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective z
  have s := siteRep_intCast (M := q) (q := b) t
  have hcq : (c : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.2 hc
  have hhp : (h : ℤ) ∣ ((b * q : ℕ) : ℤ) := by
    rw [hh]
    exact Int.natCast_dvd_natCast.2 (Nat.mul_dvd_mul_left b hc)
  have key : (h : ℤ) ∣ siteRep b (t : ZMod q) ↔ (c : ℤ) ∣ t := by
    rw [← dvd_iff_dvd_of_dvd_sub (hhp.trans s), hh, Nat.cast_mul]
    exact mul_dvd_mul_iff_left (by exact_mod_cast hb.ne')
  rw [key, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, hn⟩
    have : ((n * c - t : ℤ) : ZMod q) = 0 := by
      rw [zsmul_eq_mul] at hn
      push_cast
      rw [hn, sub_self]
    have h2 := hcq.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this)
    exact (dvd_sub_right (dvd_mul_left _ _)).1 h2
  · rintro ⟨n, rfl⟩
    exact ⟨n, by rw [zsmul_eq_mul]; push_cast; ring⟩

/-- Over a subgroup containing the multiples of `h`, the differences of a partner by an exponent
pair on `h` have zero mean on a class off `h`. -/
private theorem sum_difference {b c q h R y0 : ℕ} [NeZero q] (hb : 0 < b) (hh : h = b * c)
    (hc : c ∣ q) {F : ℤ → K} {t' : ℤ} (per : PeriodReg F t' (b * q) h R) (g : ZMod q)
    (M : AddSubgroup (ZMod q)) [Fintype M] (hM : AddSubgroup.zmultiples (c : ZMod q) ≤ M)
    (y : ZMod q) (off : ∀ k : M, ¬ (h : ℤ) ∣ y0 + siteRep b (y + (k : ZMod q) - g)) (hy0 : y0 ≤ b
        * q)
    (off' : ∀ k : M, ¬ (h : ℤ) ∣ y0 + siteRep b (y + (k : ZMod q) - g) + t')
    {s : ℤ} (hs : (h : ℤ) ∣ s) (s0 : 0 ≤ s) (hR : 2 * (b * q) + s ≤ R) :
    ∑ k : M, (F (y0 + siteRep b (y + (k : ZMod q) - g)) - F (y0 + siteRep b (y + (k : ZMod q) -
        g) + s)) = 0 := by
  have hbs : (b : ℤ) ∣ s :=
    (Int.natCast_dvd_natCast.2 (hh ▸ Nat.dvd_mul_right b c)).trans hs
  obtain ⟨t, rfl⟩ := hbs
  have htc : (c : ℤ) ∣ t := by
    rw [hh, Nat.cast_mul] at hs
    exact (mul_dvd_mul_iff_left (by exact_mod_cast hb.ne')).1 hs
  have hmem : (t : ZMod q) ∈ M := hM <| by
    obtain ⟨n, rfl⟩ := htc
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by rw [zsmul_eq_mul]; push_cast; ring⟩
  have land : ∀ k : M, F (y0 + siteRep b (y + (k : ZMod q) - g) + b * t)
      = F (y0 + siteRep b (y + ((k + ⟨t, hmem⟩ : M) : ZMod q) - g)) := by
    intro k
    have r1 := siteRep_bounds (M := q) (q := b) hb (y + (k : ZMod q) - g)
    have r2 := siteRep_bounds (M := q) (q := b) hb (y + ((k + ⟨t, hmem⟩ : M) : ZMod q) - g)
    obtain ⟨w, hw⟩ := ZMod.intCast_surjective (y + (k : ZMod q) - g)
    have e : y + ((k + ⟨t, hmem⟩ : M) : ZMod q) - g = ((w + t : ℤ) : ZMod q) := by
      push_cast
      rw [hw]
      abel
    have s1 := siteRep_intCast (M := q) (q := b) w
    have s2 := siteRep_intCast (M := q) (q := b) (w + t)
    rw [hw] at s1
    rw [← e] at s2
    have d : ((b * q : ℕ) : ℤ) ∣ y0 + siteRep b (y + (k : ZMod q) - g) + b * t
        - (y0 + siteRep b (y + ((k + ⟨t, hmem⟩ : M) : ZMod q) - g)) := by
      have := dvd_sub s2 s1
      convert this using 1
      ring
    have hhp : (h : ℤ) ∣ ((b * q : ℕ) : ℤ) := by
      rw [hh]
      exact Int.natCast_dvd_natCast.2 (Nat.mul_dvd_mul_left b hc)
    refine per _ _ (by omega) (by omega) (by omega) (by omega) (fun hd => off k ?_)
      (fun hd => off' k ?_) d
    · exact (dvd_add_left hs).1 hd
    · rw [add_right_comm] at hd
      exact (dvd_add_left hs).1 hd
  rw [sum_sub_distrib, sum_congr rfl fun k _ => land k, sub_eq_zero]
  exact (Fintype.sum_equiv (Equiv.addRight (⟨t, hmem⟩ : M)) _ _ fun _ => rfl).symm

set_option linter.unusedVariables false in
/-- **The older-term mean test.**  The older differences on the leg of the site `i`, averaged in
the partner argument over a class off `h` of a subgroup containing the multiples of `h`,
vanish. -/
theorem older_mean {U V : ℤ → ℤ → K} {γ a b c q h R y0 : ℕ} [NeZero q] (hb : 0 < b)
    (hh : h = b * c) (hc : c ∣ q) (gU : OlderGrid U γ h) (gV : OlderGrid V a h)
    {hU hV lam i : ℤ} (hi : 0 < i) (hip : i ≤ (b * q : ℕ)) (hy0 : y0 ≤ b * q)
    (hR : 3 * (b * q) + γ + a ≤ R)
    (perV : ∀ u, -hU ≤ u → u < (γ : ℤ) → PeriodReg (V (lam - u)) (lam - u) (b * q) h R)
    (perU : ∀ v, -hV ≤ v → v < (a : ℤ) → PeriodReg (U (lam - v)) (lam - v) (b * q) h R)
    (negU : ∀ u w, w + u < 0 → U u w = 0) (negV : ∀ v w, w + v < 0 → V v w = 0)
    (g : ZMod q) (M : AddSubgroup (ZMod q)) [Fintype M]
    (hM : AddSubgroup.zmultiples (c : ZMod q) ≤ M) (y : ZMod q)
    (off : ∀ k : M, ¬ (h : ℤ) ∣ y0 + siteRep b (y + (k : ZMod q) - g))
    (third : (h : ℤ) ∣ i → ∀ k : M, ¬ (h : ℤ) ∣ y0 + siteRep b (y + (k : ZMod q) - g) + lam) :
    ∑ k : M, (firstOld U V hU hV lam γ i (y0 + siteRep b (y + (k : ZMod q) - g))
      + secondOld U V hU hV lam γ a i (y0 + siteRep b (y + (k : ZMod q) - g))) = 0 := by
  rw [sum_add_distrib]
  have h1 : ∑ k : M, firstOld U V hU hV lam γ i (y0 + siteRep b (y + (k : ZMod q) - g)) = 0 := by
    unfold firstOld
    rw [sum_comm]
    refine sum_eq_zero fun u hu => ?_
    rw [mem_filter, mem_Icc] at hu
    rw [← mul_sum]
    by_cases hne : U u i = 0
    · rw [hne, zero_mul]
    have s0 : 0 ≤ i + u := by
      by_contra hcon
      exact hne (negU u i (by omega))
    have hi' := gU u hu.2 i hne
    have hu' : (h : ℤ) ∣ u := (dvd_add_right hi'.1).1 hi'.2
    have e := sum_difference hb hh hc (perV u hu.1.1 hu.2) g M hM y off hy0
      (fun k hd => third hi'.1 k <| by
        have := dvd_add hd hu'
        rwa [show (y0 : ℤ) + siteRep b (y + (k : ZMod q) - g) + (lam - u) + u
          = y0 + siteRep b (y + (k : ZMod q) - g) + lam by ring] at this)
      hi'.2 s0 (by omega)
    rw [sum_congr rfl fun k _ => by
      rw [show i + (y0 + siteRep b (y + (k : ZMod q) - g)) + u
        = y0 + siteRep b (y + (k : ZMod q) - g) + (i + u) by ring], e, mul_zero]
  have h2 : ∑ k : M, secondOld U V hU hV lam γ a i (y0 + siteRep b (y + (k : ZMod q) - g)) = 0 := by
    unfold secondOld
    rw [sum_comm]
    refine sum_eq_zero fun v hv => ?_
    rw [mem_filter, mem_Icc] at hv
    rw [← mul_sum]
    by_cases hne : V v i = 0
    · rw [hne, zero_mul]
    have s0 : 0 ≤ i + v := by
      by_contra hcon
      exact hne (negV v i (by omega))
    have hi' := gV v hv.2.1 i hne
    have hv' : (h : ℤ) ∣ v := (dvd_add_right hi'.1).1 hi'.2
    have e := sum_difference hb hh hc (perU v hv.1.1 hv.2.1) g M hM y off hy0
      (fun k hd => third hi'.1 k <| by
        have := dvd_add hd hv'
        rwa [show (y0 : ℤ) + siteRep b (y + (k : ZMod q) - g) + (lam - v) + v
          = y0 + siteRep b (y + (k : ZMod q) - g) + lam by ring] at this)
      hi'.2 s0 (by omega)
    rw [sum_congr rfl fun k _ => by
      rw [show i + (y0 + siteRep b (y + (k : ZMod q) - g)) + v
        = y0 + siteRep b (y + (k : ZMod q) - g) + (i + v) by ring], e, mul_zero]
  rw [h1, h2, add_zero]

/-- The inputs of the two inductions which remain after the tables: the two ages and the base
length, the grid of the first list, the `p`-step of the second, the grid below the two ages and
the `p`-step of the older partners.  `b` is the step of the gridded sites, `p = b q` the period,
`h = b c` the preceding step, `γ = b g`, and the costs are `r + n b` with `n ≤ T`. -/
structure TerminalInput (U V : ℤ → ℤ → K) (M₀ N : ℕ) (hU hV : ℤ)
    (γ a r b c q g T R h : ℕ) : Prop where
  pair : ChronPair U V M₀ N hU hV
  age_first : -hU ≤ (γ : ℤ)
  age_second : -hV ≤ (a : ℤ)
  step_pos : 0 < b
  residue : r < b
  age_grid : γ = b * g
  base : b ∣ M₀
  prior : h = b * c
  prior_base : h ∣ M₀
  divides : c ∣ q
  fit_base : 2 * (b * q) ≤ M₀
  fit_span : γ + a + (r + T * b) + 3 * (b * q) ≤ N
  fit_window : 3 * (b * q) + γ + a + (r + T * b) ≤ R
  grid : ∀ v ≤ r + T * b, ∀ w : ℤ, (M₀ : ℤ) - N ≤ w → w ≤ M₀ → U (γ + v : ℕ) w ≠ 0 →
    (b : ℤ) ∣ w ∧ b ∣ v
  period : ∀ s ≤ r + T * b, PeriodOffPairs (V (a + s : ℕ)) (a + s : ℕ) (b * q) b R
  older_first : OlderGrid U γ h
  older_second : OlderGrid V a h
  partner_second : ∀ n ≤ T, ∀ u, -hU ≤ u → u < (γ : ℤ) →
    PeriodReg (V ((γ + a + (r + n * b) : ℕ) - u)) ((γ + a + (r + n * b) : ℕ) - u) (b * q) h R
  partner_first : ∀ n ≤ T, ∀ v, -hV ≤ v → v < (a : ℤ) →
    PeriodReg (U ((γ + a + (r + n * b) : ℕ) - v)) ((γ + a + (r + n * b) : ℕ) - v) (b * q) h R
  neg_first : ∀ u w, w + u < 0 → U u w = 0
  neg_second : ∀ v w, w + v < 0 → V v w = 0

variable {U V : ℤ → ℤ → K} {M₀ N : ℕ} {hU hV : ℤ} {γ a r b c q g T R h : ℕ}

/-- On the multiples of `b` off `h`, and on a site off `b`, the older leg vanishes. -/
private theorem TerminalInput.leg_off (D : TerminalInput U V M₀ N hU hV γ a r b c q g T R h)
    {w : ℤ} (hw : ¬ (b : ℤ) ∣ w) : ¬ (h : ℤ) ∣ w := fun hd =>
  hw ((Int.natCast_dvd_natCast.2 (D.prior ▸ Nat.dvd_mul_right b c)).trans hd)

/-- The third site is off the grid of step `b`. -/
private theorem TerminalInput.third_off (D : TerminalInput U V M₀ N hU hV γ a r b c q g T R h)
    [NeZero q] (n y0 : ℕ) (x y : ZMod q) (hbu : ¬ b ∣ a + r + y0) :
    ¬ (b : ℤ) ∣ (M₀ : ℤ) - (γ + a + (r + n * b) : ℕ) - siteRep b (x - (g : ZMod q))
      - (y0 + siteRep b (y - (g : ZMod q))) := by
  intro hd
  apply hbu
  have bi := siteRep_bounds (M := q) (q := b) D.step_pos (x - (g : ZMod q))
  have bj := siteRep_bounds (M := q) (q := b) D.step_pos (y - (g : ZMod q))
  have h1 : (b : ℤ) ∣ (M₀ : ℤ) - γ - (n * b : ℕ) := by
    refine dvd_sub (dvd_sub (Int.natCast_dvd_natCast.2 D.base) ?_) ?_
    · exact Int.natCast_dvd_natCast.2 (D.age_grid ▸ Nat.dvd_mul_right _ _)
    · exact Int.natCast_dvd_natCast.2 (Nat.dvd_mul_left _ _)
  have h2 := dvd_sub (dvd_sub (dvd_sub h1 hd) bi.2.2) bj.2.2
  refine Int.natCast_dvd_natCast.1 ?_
  convert h2 using 1
  push_cast
  ring

/-- When the fixed site is on `h` and the third site off `h`, the partner argument shifted by the
total is off `h`. -/
private theorem TerminalInput.third_far (D : TerminalInput U V M₀ N hU hV γ a r b c q g T R h)
    {lam i j : ℤ} (hl : ¬ (h : ℤ) ∣ (M₀ : ℤ) - lam - i - j) (hi : (h : ℤ) ∣ i) :
    ¬ (h : ℤ) ∣ j + lam := fun hd => hl <| by
  have := dvd_sub (dvd_sub (Int.natCast_dvd_natCast.2 D.prior_base) hi) hd
  rwa [show (M₀ : ℤ) - i - (j + lam) = M₀ - lam - i - j by ring] at this

/-- **The induction over two gridded starts, from the tables.**  Every list on the progression
has period `B = ⟨h, supp f⟩` on the gridded sites and every active coefficient shifts every
partner whose combined cost fits. -/
theorem TerminalInput.gridded [CharZero K]
    (D : TerminalInput U V M₀ N hU hV γ a r b c q g T R h) [NeZero q]
    (third : ¬ b ∣ a + r) :
    let H := AddSubgroup.zmultiples (c : ZMod q)
    let f : ZMod q → K := fun x => U γ (siteRep b (x - (g : ZMod q)))
    let X : ℕ → ZMod q → K := fun k x => U (γ + b * k : ℕ) (siteRep b (x - (g : ZMod q)))
    let W : ℕ → ZMod q → K := fun m y =>
      V (a + (r + m * b) : ℕ) (siteRep b (y - (g : ZMod q)))
    (∀ z ∈ H, ∀ x, f (x + z) = f x) → (∀ x, f ((g : ZMod q) - x) = -f x) → (∃ x, f x ≠ 0) →
    (∀ n ≤ T, ∀ w ∈ periodGroup H f, ∀ x, W n (x + w) = W n x) ∧
      ∀ v w, v + w ≤ T → ∀ x, X v x ≠ 0 → ∀ y,
        W w (y + (x + (v : ZMod q))) = W w y := by
  intro H f X W period odd nonzero
  classical
  have := Fintype.ofFinite H
  have := Fintype.ofFinite (periodGroup H f)
  have hb := D.step_pos
  have hgB : (g : ZMod q) ∈ periodGroup H f := by
    obtain ⟨x, hx⟩ := nonzero
    have h' : f ((g : ZMod q) - x) ≠ 0 := by rw [odd]; exact neg_ne_zero.2 hx
    have h1 : x ∈ periodGroup H f := AddSubgroup.subset_closure (Or.inr hx)
    have h2 : (g : ZMod q) - x ∈ periodGroup H f := AddSubgroup.subset_closure (Or.inr h')
    have := add_mem h1 h2
    rwa [add_sub_cancel] at this
  have hHB : H ≤ periodGroup H f := fun z hz => AddSubgroup.subset_closure (Or.inl hz)
  have site : ∀ z : ZMod q, z ∉ H → ¬ (h : ℤ) ∣ siteRep b z := fun z hz hd =>
    hz ((mem_zmultiples_iff_site hb D.prior D.divides z).2 hd)
  have hbu : ¬ b ∣ a + r + 0 := third
  -- the older sums on a safe partner argument reduce to the leg of the first one
  have reduce : ∀ n ≤ T, ∀ x y : ZMod q, y - (g : ZMod q) ∉ H →
      olderSum U V hU hV (γ + a + (r + n * b) : ℕ) γ a (siteRep b (x - (g : ZMod q)))
        (siteRep b (y - (g : ZMod q))) ((M₀ : ℤ) - (γ + a + (r + n * b) : ℕ)
          - siteRep b (x - (g : ZMod q)) - siteRep b (y - (g : ZMod q)))
      = firstOld U V hU hV (γ + a + (r + n * b) : ℕ) γ (siteRep b (x - (g : ZMod q)))
          (siteRep b (y - (g : ZMod q)))
        + secondOld U V hU hV (γ + a + (r + n * b) : ℕ) γ a (siteRep b (x - (g : ZMod q)))
          (siteRep b (y - (g : ZMod q))) := by
    intro n _ x y hy
    have l := D.leg_off (D.third_off n 0 x y hbu)
    simp only [Nat.cast_zero, zero_add] at l
    unfold olderSum
    rw [older_leg_eq_zero D.older_first D.older_second (site _ hy),
      older_leg_eq_zero D.older_first D.older_second l, add_zero, add_zero]
  have mean : ∀ n ≤ T, ∀ (M : AddSubgroup (ZMod q)) [Fintype M], H ≤ M → ∀ x y : ZMod q,
      (∀ k : M, y + (k : ZMod q) - (g : ZMod q) ∉ H) →
      ∑ k : M, -olderSum U V hU hV (γ + a + (r + n * b) : ℕ) γ a
        (siteRep b (x - (g : ZMod q))) (siteRep b (y + (k : ZMod q) - (g : ZMod q)))
        ((M₀ : ℤ) - (γ + a + (r + n * b) : ℕ) - siteRep b (x - (g : ZMod q))
          - siteRep b (y + (k : ZMod q) - (g : ZMod q))) = 0 := by
    intro n hn M _ hM x y off
    have bi := siteRep_bounds (M := q) (q := b) hb (x - (g : ZMod q))
    have hnb : n * b ≤ T * b := Nat.mul_le_mul_right _ hn
    have e := older_mean (y0 := 0) (R := R) (lam := (γ + a + (r + n * b) : ℕ)) hb D.prior
      D.divides D.older_first D.older_second (hU := hU) (hV := hV) bi.1 bi.2.1 (Nat.zero_le _)
      (by have := D.fit_window; omega) (D.partner_second n hn) (D.partner_first n hn)
      D.neg_first D.neg_second g M hM y (fun k => by
        rw [Nat.cast_zero, zero_add]; exact site _ (off k))
      (fun hi k => by
        have := D.third_far (D.leg_off (D.third_off n 0 x (y + k) hbu)) hi
        simpa using this)
    simp only [Nat.cast_zero, zero_add] at e
    rw [sum_neg_distrib, sum_congr rfl fun (k : M) _ => reduce n hn x (y + k) (off k), e,
      neg_zero]
  have G := D.pair.griddedData (T := T) (R := R) D.age_first D.age_second hb D.residue
    D.age_grid D.base third D.fit_base D.fit_span
    (by have := D.fit_window; omega) D.grid D.period H period odd nonzero
    (fun n hn x y hx hy => by
      dsimp only
      rw [reduce n hn x y hy, older_leg_eq_zero D.older_first D.older_second (site _ hx),
        neg_zero])
    (fun n hn x y hy => mean n hn (periodGroup H f) hHB x y fun k hk => hy <| by
      have := add_mem (sub_mem (hHB hk) k.2) hgB
      rwa [show y + (k : ZMod q) - g - k + g = y by abel] at this)
    (fun n hn x y _ hy => mean n hn H le_rfl x y fun k hk => hy <| by
      have := sub_mem hk k.2
      rwa [show y + (k : ZMod q) - g - k = y - g by abel] at this)
  exact G.periodic_and_shifts

/-- **The one-leg induction, from the tables**: the same conclusion on the partner class
`y₀ + bℤ` off the grid. -/
theorem TerminalInput.oneLeg [CharZero K]
    (D : TerminalInput U V M₀ N hU hV γ a r b c q g T R h) [NeZero q] {y0 : ℕ}
    (hy : ¬ b ∣ y0) (hbu : ¬ b ∣ a + r + y0) (hy0 : y0 ≤ b * q) :
    let H := AddSubgroup.zmultiples (c : ZMod q)
    let f : ZMod q → K := fun x => U γ (siteRep b (x - (g : ZMod q)))
    let X : ℕ → ZMod q → K := fun k x => U (γ + b * k : ℕ) (siteRep b (x - (g : ZMod q)))
    let W : ℕ → ZMod q → K := fun m y =>
      V (a + (r + m * b) : ℕ) (y0 + siteRep b (y - (g : ZMod q)))
    (∀ z ∈ H, ∀ x, f (x + z) = f x) → (∀ x, f ((g : ZMod q) - x) = -f x) →
    (∃ x, x ∉ H ∧ f x ≠ 0) →
    (∀ n ≤ T, ∀ w ∈ periodGroup H f, ∀ x, W n (x + w) = W n x) ∧
      ∀ v w, v + w ≤ T → ∀ x y,
        X v x * (W w (y + (x + (v : ZMod q))) - W w y) = 0 := by
  intro H f X W period odd proper
  classical
  have := Fintype.ofFinite H
  have := Fintype.ofFinite (periodGroup H f)
  have hb := D.step_pos
  have hHB : H ≤ periodGroup H f := fun z hz => AddSubgroup.subset_closure (Or.inl hz)
  have site : ∀ z : ZMod q, z ∉ H → ¬ (h : ℤ) ∣ siteRep b z := fun z hz hd =>
    hz ((mem_zmultiples_iff_site hb D.prior D.divides z).2 hd)
  have off : ∀ z : ZMod q, ¬ (h : ℤ) ∣ y0 + siteRep b z := fun z => by
    refine D.leg_off fun hd => hy (Int.natCast_dvd_natCast.1 ?_)
    exact (dvd_add_left (siteRep_bounds (M := q) (q := b) hb z).2.2).1 hd
  have reduce : ∀ n ≤ T, ∀ x y : ZMod q,
      olderSum U V hU hV (γ + a + (r + n * b) : ℕ) γ a (siteRep b (x - (g : ZMod q)))
        (y0 + siteRep b (y - (g : ZMod q))) ((M₀ : ℤ) - (γ + a + (r + n * b) : ℕ)
          - siteRep b (x - (g : ZMod q)) - (y0 + siteRep b (y - (g : ZMod q))))
      = firstOld U V hU hV (γ + a + (r + n * b) : ℕ) γ (siteRep b (x - (g : ZMod q)))
          (y0 + siteRep b (y - (g : ZMod q)))
        + secondOld U V hU hV (γ + a + (r + n * b) : ℕ) γ a (siteRep b (x - (g : ZMod q)))
          (y0 + siteRep b (y - (g : ZMod q))) := by
    intro n _ x y
    have l := D.leg_off (D.third_off n y0 x y hbu)
    unfold olderSum
    rw [older_leg_eq_zero D.older_first D.older_second (off _),
      older_leg_eq_zero D.older_first D.older_second l, add_zero, add_zero]
  have mean : ∀ n ≤ T, ∀ (M : AddSubgroup (ZMod q)) [Fintype M], H ≤ M → ∀ x y : ZMod q,
      ∑ k : M, -olderSum U V hU hV (γ + a + (r + n * b) : ℕ) γ a
        (siteRep b (x - (g : ZMod q))) (y0 + siteRep b (y + (k : ZMod q) - (g : ZMod q)))
        ((M₀ : ℤ) - (γ + a + (r + n * b) : ℕ) - siteRep b (x - (g : ZMod q))
          - (y0 + siteRep b (y + (k : ZMod q) - (g : ZMod q)))) = 0 := by
    intro n hn M _ hM x y
    have bi := siteRep_bounds (M := q) (q := b) hb (x - (g : ZMod q))
    have hnb : n * b ≤ T * b := Nat.mul_le_mul_right _ hn
    have e := older_mean (y0 := y0) (R := R) (lam := (γ + a + (r + n * b) : ℕ)) hb D.prior
      D.divides D.older_first D.older_second (hU := hU) (hV := hV) bi.1 bi.2.1 hy0
      (by have := D.fit_window; omega) (D.partner_second n hn) (D.partner_first n hn)
      D.neg_first D.neg_second g M hM y (fun k => off _)
      (fun hi k => D.third_far (D.leg_off (D.third_off n y0 x (y + k) hbu)) hi)
    rw [sum_neg_distrib, sum_congr rfl fun (k : M) _ => reduce n hn x (y + k), e, neg_zero]
  have O := D.pair.oneLegData (T := T) (R := R) D.age_first D.age_second hb D.residue
    D.age_grid D.base hy hbu hy0 D.fit_base D.fit_span (by have := D.fit_window; omega)
    D.grid D.period H period odd proper
    (fun n hn x y hx _ => by
      dsimp only
      rw [reduce n hn x y, older_leg_eq_zero D.older_first D.older_second (site _ hx),
        neg_zero])
    (fun n hn y _ _ => mean n hn H le_rfl g y)
    (fun n hn x y => mean n hn (periodGroup H f) hHB x y)
  exact O.periodic_and_shifts

/-! ## A consistency instance -/

/-- A first table on the single grade `γ = 2`, alternating on the even sites of `[-2, 16]`. -/
private def witnessU (u w : ℤ) : ℚ :=
  if u = 2 ∧ 2 ∣ w ∧ -2 ≤ w ∧ w ≤ 16 then (if 4 ∣ w then -1 else 1) else 0

private theorem witnessU_of_ne {u : ℤ} (hu : u ≠ 2) (w : ℤ) : witnessU u w = 0 :=
  ite_eq_right fun h => hu h.1

/-- The inputs of `TerminalInput` are jointly satisfiable with a nonzero leading cycle, odd
about `γ` and of period `h`, not supported on `H`.  The second table is zero, and no pair of
words is exhibited. -/
example : TerminalInput witnessU (fun _ _ => (0 : ℚ)) 16 30 0 0 2 1 0 2 2 4 1 1 29 4 ∧
    witnessU 2 (siteRep 2 ((0 : ZMod 4) - 1)) ≠ 0 := by
  have refl : ∀ u i, witnessU u i = -witnessU u ((16 : ℕ) - u - i) := by
    intro u i
    by_cases hu : u = 2
    swap
    · rw [witnessU_of_ne hu, witnessU_of_ne hu, neg_zero]
    subst hu
    have e : ((16 : ℕ) : ℤ) - 2 - i = 14 - i := by push_cast; ring
    rw [e]
    unfold witnessU
    simp only [true_and]
    by_cases h : 2 ∣ i ∧ -2 ≤ i ∧ i ≤ 16
    · have h' : 2 ∣ 14 - i ∧ -2 ≤ 14 - i ∧ 14 - i ≤ 16 := ⟨by omega, by omega, by omega⟩
      rw [ite_eq_left h, ite_eq_left h']
      by_cases h4 : (4 : ℤ) ∣ i
      · have h4' : ¬ (4 : ℤ) ∣ 14 - i := by omega
        rw [ite_eq_left h4, ite_eq_right h4']
      · have h4' : (4 : ℤ) ∣ 14 - i := by omega
        rw [ite_eq_right h4, ite_eq_left h4', neg_neg]
    · have h' : ¬ (2 ∣ 14 - i ∧ -2 ≤ 14 - i ∧ 14 - i ≤ 16) := fun c => h (by omega)
      rw [ite_eq_right h, ite_eq_right h', neg_zero]
  have zero_of : ∀ u w : ℤ, witnessU u w ≠ 0 → u = 2 ∧ 2 ∣ w ∧ -2 ≤ w := by
    intro u w h
    unfold witnessU at h
    split_ifs at h with c d
    · exact ⟨c.1, c.2.1, c.2.2.1⟩
    · exact ⟨c.1, c.2.1, c.2.2.1⟩
    · exact absurd rfl h
  refine ⟨?_, ?_⟩
  · refine
      { pair := ⟨by omega, refl, fun _ _ => by simp, fun _ _ _ _ _ _ _ _ _ _ _ => by
          simp [pairSum]⟩
        age_first := by omega
        age_second := by omega
        step_pos := by omega
        residue := by omega
        age_grid := rfl
        base := by omega
        prior := rfl
        prior_base := by omega
        divides := by omega
        fit_base := by omega
        fit_span := by omega
        fit_window := by omega
        grid := fun v _ w _ _ h => ?_
        period := fun _ _ _ _ _ _ _ _ _ _ => rfl
        older_first := fun u hu w h => ?_
        older_second := fun _ _ _ h => absurd rfl h
        partner_second := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
        partner_first := fun n _ v hv hv' w w' _ _ _ _ _ _ _ => ?_
        neg_first := fun u w h => by_contra fun hne => by
          have := zero_of u w hne
          omega
        neg_second := fun _ _ _ => rfl }
    · have := zero_of _ _ h
      push_cast at this ⊢
      omega
    · have := zero_of _ _ h
      push_cast at hu
      omega
    · rw [witnessU_of_ne (by push_cast; omega), witnessU_of_ne (by push_cast; omega)]
  · have e : siteRep 2 ((0 : ZMod 4) - 1) = 6 := by decide
    rw [e]
    decide

end SkewExistenceAyb
