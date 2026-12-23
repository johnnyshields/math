/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/MidIncHighMain.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.MidIncHighLemmas
import SkewRestorationClock.Joint.IncHigh

/-!
# `lem:joint-transfer`: the gridded increment vanishes, `S` test

`JointMid.increment_high`: `E(i,j) = ∑_{g ∣ a} R_a(i)(A_a(j) - A_a(j + i - h + a)) = 0` for every
gridded `i` and every `j` private at both ends (`S` test; needs `2g ≤ L + T`, `2g < p`).  The proof follows the paper: for a low gridded `i`
(`JointBlue.increment_low`), constancy on the fiber and the fiber sum; for arbitrary gridded `i`,
the row with the low private `j` as pulse compared with the row at `ℓ = h + x`
(`E(i, j) = -∑_a (F̄_a(j) + F̄_a(k))(A_a(i) - A_a(ℓ))` for low `j`), the period `gcd(x, p)` of `E(i, ·)`
(`period_d0_of_inc`) reducing every private `j` to a low representative modulo `gcd(x, p)`, and the
fiber sum.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

variable {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}
  {Rhs : ℤ → ℤ → LambdaField}

theorem JointMid.increment_high [CharZero LambdaField] (d : JointMid p q g D w h x T L U F A Rhs)
    (hg : 0 < g) (h2L : 2 * (g : ℤ) ≤ L + T) (h2p : 2 * g < p) (hhwg : (h : ℤ) ≡ w [ZMOD g]) {i j : ℤ} (hi : i ≡ (w : ℤ) [ZMOD g])
    (hj1 : ¬ j ≡ (w : ℤ) [ZMOD g]) (hj2 : ¬ j ≡ T [ZMOD g]) :
    incE p g h L F A i j = 0 := by
  classical
  have b := d.base
  have hgD := b.hgD
  have hDp := b.hDp
  have hp := b.hp
  have hgp : g ∣ p := hgD.trans hDp
  have hDx := dvd_x_base b
  have hgx : (g : ℤ) ∣ (x : ℤ) := by exact_mod_cast hgD.trans hDx
  set s : ℤ := (w : ℤ) + h + T with hs
  set l : ℤ := (h : ℤ) + x with hl
  have hl_grid : l ≡ (w : ℤ) [ZMOD g] := by
    have := hhwg.add (Int.modEq_zero_iff_dvd.2 hgx)
    rwa [add_zero] at this
  have hl0 : 1 ≤ l := by rw [hl]; have := b.hx; have : (0 : ℤ) ≤ h := by positivity
                         omega
  have hlL : l ≤ (L : ℤ) + T := by have := b.hLℓ; push_cast at this; linarith
  have hlp : l < p := by have := b.hxh; omega
  have hlow : ∀ j' : ℤ, ¬ j' ≡ (w : ℤ) [ZMOD g] → ¬ j' ≡ T [ZMOD g] →
      incE p g h L F A l j' = 0 := fun j' h1 h2 =>
    JointMid.increment_low d hg h2L h2p hhwg hl_grid hl0 hlL hlp h1 h2
  have hd0 := period_d0_of_inc b hhwg d.Aper d.Ahigh hlow
  set d0 : ℕ := Nat.gcd x p with hd0def
  have hd0pos : 0 < d0 := Nat.gcd_pos_of_pos_left _ b.hx
  have hd0x : d0 ≤ x := Nat.gcd_le_left _ b.hx
  have hDd0 : D ∣ d0 := Nat.dvd_gcd hDx hDp
  obtain ⟨e0, he0⟩ : (D : ℤ) ∣ (d0 : ℤ) := by exact_mod_cast hDd0
  have hgd0 : (g : ℤ) ∣ (d0 : ℤ) := by exact_mod_cast hgD.trans hDd0
  set Priv : ℤ → Prop := fun j => ¬ j ≡ (w : ℤ) [ZMOD g] ∧ ¬ j ≡ T [ZMOD g] with hPrivdef
  have hPriv : ∀ j m : ℤ, (g : ℤ) ∣ m → (Priv (j + m) ↔ Priv j) := by
    intro j m hm
    have e : j + m ≡ j [ZMOD g] := (Int.modEq_iff_dvd.2 (by simpa using hm)).symm
    simp only [hPrivdef]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (e.trans h), fun h => h2 (e.trans h)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (e.symm.trans h), fun h => h2 (e.symm.trans h)⟩
  have hmb : ∀ a, ∀ x : ℤ, mbar p g (F a) (x + g) = mbar p g (F a) x := fun a x =>
    mbar_periodic hg hgp (b.Fper a) x
  have hmbm : ∀ a, ∀ x y : ℤ, x ≡ y [ZMOD g] → mbar p g (F a) x = mbar p g (F a) y := fun a x y h =>
    per_eq_of_modEq (hmb a) h
  have hgil : (g : ℤ) ∣ i - h := by
    have e1 := Int.modEq_iff_dvd.1 hhwg
    have e2 := Int.modEq_iff_dvd.1 hi
    have h5 := dvd_sub e1 e2
    convert h5 using 1; ring
  -- `E(i, ·)` has period `d0` at the private ends
  have hincper : ∀ j', Priv j' → incE p g h L F A i (j' + d0) = incE p g h L F A i j' := by
    intro j' hP
    unfold incE
    refine Finset.sum_congr rfl fun a ha => ?_
    have haL : a ≤ L := by have := Finset.mem_range.1 ha; omega
    by_cases hga : g ∣ a
    · rw [if_pos hga, if_pos hga]
      have hga' : (g : ℤ) ∣ (a : ℤ) := by exact_mod_cast hga
      have hPs : Priv (j' + i - h + a) := by
        have := (hPriv j' (i - h + a) (dvd_add hgil hga')).2 hP
        rwa [show j' + (i - h + a) = j' + i - h + a by ring] at this
      by_cases ha0 : a = 0
      · subst ha0
        have u1 := hd0 j' hP.1 hP.2
        have u2 := hd0 _ hPs.1 hPs.2
        simp only [Nat.cast_zero, add_zero] at u2 ⊢
        rw [show j' + (d0 : ℤ) + i - h = j' + i - h + d0 by ring, u1, u2]
      · have u1 := Ahigh_mul hgD d.Ahigh (by omega : 1 ≤ a) haL
          (fun hs => hP.1 hs.1) e0
        have u2 := Ahigh_mul hgD d.Ahigh (by omega : 1 ≤ a) haL (y := j' + i - h + a)
          (by
            rintro ⟨h1, h2⟩
            apply hP.2
            have e1 : j' + i - h + a ≡ j' [ZMOD g] := by
              refine Int.modEq_iff_dvd.2 ?_
              have h6 := dvd_neg.2 (dvd_add hgil hga')
              convert h6 using 1; ring
            have h3 : (a : ℤ) ≡ 0 [ZMOD g] := Int.modEq_zero_iff_dvd.2 hga'
            have h4 : T + a ≡ T [ZMOD g] := by
              have := (Int.ModEq.refl T).add h3; simpa using this
            exact (e1.symm.trans h2).trans h4) e0
        rw [show j' + (d0 : ℤ) + i - h + a = j' + i - h + a + e0 * D by rw [he0]; ring,
          show j' + (d0 : ℤ) = j' + e0 * D by rw [he0]; ring, u1, u2]
    · rw [if_neg hga, if_neg hga]
  have hperk : ∀ j', Priv j' → ∀ k : ℤ,
      incE p g h L F A i (j' + k * d0) = incE p g h L F A i j' := fun j' hP k =>
    per_int_mul (S := Priv) (fun z => (hPriv z d0 hgd0).symm) (fun z hz => hincper z hz) hP k
  -- the low private arguments
  set Δ : ℤ → LambdaField := fun j' => ∑ a ∈ Finset.range (L + 1),
    (mbar p g (F a) j' + mbar p g (F a) (s - i - j')) * (A a i - A a l) with hΔ
  have hΔcl : ∀ j' j'' : ℤ, j' ≡ j'' [ZMOD g] → Δ j' = Δ j'' := by
    intro j' j'' hc
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hmbm a j' j'' hc, hmbm a (s - i - j') (s - i - j'') ((Int.ModEq.refl _).sub hc)]
  have hRhsper : ∀ P : ℤ, 1 ≤ P → P ≤ (L : ℤ) + T → ∀ z : ℤ, ¬ z ≡ (w : ℤ) [ZMOD g] →
      ∀ t : ℤ, Rhs P (z + t * g) = Rhs P z := by
    intro P hP1 hPL z hz t
    refine per_int_mul (S := fun y => ¬ y ≡ (w : ℤ) [ZMOD g]) (fun y => ?_)
      (fun y hy => d.Rreg P y hP1 hPL (fun h => hy h.1) (fun h => hy h.1)) hz t
    have e : y + g ≡ y [ZMOD g] := by simpa using Int.modEq_add_self y g
    constructor
    · rintro h1 h2; exact h1 (e.symm.trans h2) |> fun h => h
    · rintro h1 h2; exact h1 (e.trans h2)
  have hlowrep : ∀ j', 1 ≤ j' → j' ≤ (L : ℤ) + T → j' < p → Priv j' →
      incE p g h L F A i j' = - Δ j' := by
    intro j' hj'1 hj'L hj'p hP
    set k : ℤ := s - i - j' with hk
    set k0 : ℤ := s - l - j' with hk0
    have hkp : ¬ k ≡ (w : ℤ) [ZMOD g] := not_w_of_not_T hhwg hi hP.2
    have hk0p : ¬ k0 ≡ (w : ℤ) [ZMOD g] := not_w_of_not_T hhwg hl_grid hP.2
    have rowA := d.Aeq j' i k hj'1 hj'L hj'p (by rw [hk, hs]; ring_nf; exact Int.ModEq.refl _)
    have rowB := d.Aeq j' l k0 hj'1 hj'L hj'p (by rw [hk0, hs]; ring_nf; exact Int.ModEq.refl _)
    have rowC := d.Aeq j' k i hj'1 hj'L hj'p (by rw [hk, hs]; ring_nf; exact Int.ModEq.refl _)
    have rowD := d.Aeq j' k0 l hj'1 hj'L hj'p (by rw [hk0, hs]; ring_nf; exact Int.ModEq.refl _)
    have anti1 : Rhs j' i = - Rhs j' k := by
      rw [← rowA, ← rowC, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_; ring
    have anti2 : Rhs j' l = - Rhs j' k0 := by
      rw [← rowB, ← rowD, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_; ring
    obtain ⟨m, hm⟩ : (g : ℤ) ∣ l - i := by
      have e1 := Int.modEq_iff_dvd.1 hhwg
      have e2 := Int.modEq_iff_dvd.1 hi
      have h5 := dvd_add (dvd_add (dvd_neg.2 e1) e2) hgx
      convert h5 using 1; rw [hl]; ring
    have hkk : k0 + m * g = k := by rw [hk, hk0]; linarith
    have hRk : Rhs j' k = Rhs j' k0 := by
      have := hRhsper j' hj'1 hj'L k0 hk0p m
      rw [hkk] at this; exact this
    have hRil : Rhs j' i = Rhs j' l := by rw [anti1, anti2, hRk]
    have E1 := row_expand_mid b hg hP.1 hkp rowA
    have E2 := row_expand_mid b hg hP.1 hk0p rowB
    have hmi : ∀ a, mbar p g (F a) l = mbar p g (F a) i := fun a => hmbm a l i (hl_grid.trans hi.symm)
    have hmk : ∀ a, mbar p g (F a) k0 = mbar p g (F a) k := fun a =>
      hmbm a k0 k (Int.modEq_iff_dvd.2 ⟨m, by rw [← hkk]; ring⟩)
    have T3 := JointMid.priv_first_arg_mul d hg h2L h2p (y := k0) (u := i) (v := j') hk0p
      (by
        rw [show i + j' + k0 = s + (i - l) by rw [hk0]; ring]
        have : (g : ℤ) ∣ i - l := by simpa using dvd_neg.2 (⟨m, hm⟩ : (g : ℤ) ∣ l - i)
        exact (Int.modEq_iff_dvd.2 (by simpa using dvd_neg.2 this) : s + (i - l) ≡ s [ZMOD g]).symm
          |>.symm) m
    rw [hkk] at T3
    have Ep1 : ∑ a ∈ Finset.range (L + 1), (F a i - mbar p g (F a) i) * (A a j' - A a k) =
        incE p g h L F A i j' := Ep_eq_incE_mid d hg hhwg hi j'
    have Ep2 : ∑ a ∈ Finset.range (L + 1), (F a l - mbar p g (F a) l) * (A a j' - A a k0) = 0 :=
      (Ep_eq_incE_mid d hg hhwg hl_grid j').trans (hlow j' hP.1 hP.2)
    have key : ∑ a ∈ Finset.range (L + 1), (
        ((F a i - mbar p g (F a) i) * (A a j' - A a k) +
          (mbar p g (F a) j' + mbar p g (F a) k) * A a i +
          (mbar p g (F a) i - mbar p g (F a) k) * A a j' -
          (mbar p g (F a) j' + mbar p g (F a) i) * A a k) -
        ((F a l - mbar p g (F a) l) * (A a j' - A a k0) +
          (mbar p g (F a) j' + mbar p g (F a) k0) * A a l +
          (mbar p g (F a) l - mbar p g (F a) k0) * A a j' -
          (mbar p g (F a) j' + mbar p g (F a) l) * A a k0)) =
        (∑ a ∈ Finset.range (L + 1), (F a i - mbar p g (F a) i) * (A a j' - A a k)) -
        (∑ a ∈ Finset.range (L + 1), (F a l - mbar p g (F a) l) * (A a j' - A a k0)) +
        (∑ a ∈ Finset.range (L + 1),
          (mbar p g (F a) j' + mbar p g (F a) k) * (A a i - A a l)) -
        ∑ a ∈ Finset.range (L + 1), (mbar p g (F a) i + mbar p g (F a) j') * (A a k - A a k0) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hmi a, hmk a]; ring
    rw [Finset.sum_sub_distrib, E1, E2, hRil, sub_self] at key
    have T3' : ∑ a ∈ Finset.range (L + 1),
        (mbar p g (F a) i + mbar p g (F a) j') * (A a k - A a k0) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib] at T3 ⊢
      linear_combination T3
    have hΔ' : Δ j' = ∑ a ∈ Finset.range (L + 1),
        (mbar p g (F a) j' + mbar p g (F a) k) * (A a i - A a l) := rfl
    rw [hΔ']
    linear_combination (-1 : LambdaField) * key - Ep1 + Ep2 + T3'
  -- every private argument
  have hall : ∀ j', Priv j' → incE p g h L F A i j' = - Δ j' := by
    intro j' hP
    have hd0Z : (0 : ℤ) < d0 := by exact_mod_cast hd0pos
    set jr : ℤ := (j' - 1) % (d0 : ℤ) + 1 with hjr
    have hdec := Int.emod_add_mul_ediv (j' - 1) d0
    have hjr0 : 1 ≤ jr := by have := Int.emod_nonneg (j' - 1) hd0Z.ne'; omega
    have hjrlt : jr ≤ d0 := by have := Int.emod_lt_of_pos (j' - 1) hd0Z; omega
    have hmdvd : (g : ℤ) ∣ -((j' - 1) / (d0 : ℤ)) * d0 := dvd_mul_of_dvd_right hgd0 _
    have hPr : Priv jr := by
      have := (hPriv j' _ hmdvd).2 hP
      rwa [show j' + -((j' - 1) / (d0 : ℤ)) * d0 = jr by linarith] at this
    have hd0x' : (d0 : ℤ) ≤ x := by exact_mod_cast hd0x
    have hxp : (x : ℤ) < p := by have := b.hxh; exact_mod_cast (by omega : x < p)
    have hxl : (x : ℤ) ≤ l := by
      rw [hl]
      have : (0 : ℤ) ≤ h := by positivity
      linarith
    have e1 := hlowrep jr hjr0 (by linarith) (by linarith) hPr
    have e2 := hperk jr hPr ((j' - 1) / (d0 : ℤ))
    rw [show jr + ((j' - 1) / (d0 : ℤ)) * d0 = j' by linarith] at e2
    have hcl : j' ≡ jr [ZMOD g] := Int.modEq_iff_dvd.2 (by
      have : jr - j' = -(d0 : ℤ) * ((j' - 1) / (d0 : ℤ)) := by linarith
      rw [this]; exact dvd_mul_of_dvd_left (dvd_neg.2 hgd0) _)
    rw [e2, e1, hΔcl jr j' hcl.symm]
  -- the fiber
  have hfib := incE_fiber (L := L) (F := F) hg hgp hhwg d.Aper hi j
  have hterm : ∀ t : ℕ, incE p g h L F A i (j + (t : ℤ) * g) = - Δ j := by
    intro t
    have hP : Priv (j + (t : ℤ) * g) := (hPriv j _ (dvd_mul_left _ _)).2 ⟨hj1, hj2⟩
    rw [hall _ hP]
    congr 1
    exact hΔcl _ _ (Int.modEq_iff_dvd.2 ⟨-t, by ring⟩)
  simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hfib
  have hNpos : 0 < p / g := Nat.div_pos (Nat.le_of_dvd hp hgp) hg
  have hΔ0 : Δ j = 0 := by
    have : ((p / g : ℕ) : LambdaField) * Δ j = 0 := by linear_combination -hfib
    exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 hNpos.ne')
  rw [hall j ⟨hj1, hj2⟩, hΔ0, neg_zero]

end SkewRestorationClock.Joint
