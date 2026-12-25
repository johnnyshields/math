/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Top.Lists
import SkewExistenceAyb.Boundary.TopPure

/-!
# A least nonzero position

Formalizes `shields-2026-skew-existence-ayb.tex`, `subsec:least-regular`: given the regular period
and the gridding at all earlier grades, the grade `r ≤ p` has no regular nonzero position.
-/

namespace SkewExistenceAyb.Top

open Function

variable {K : Type*} [Field K] [CharZero K] {N p d H q : ℤ} {G : ℤ → K} {x y : ℕ → ℤ → K}

namespace TopLists

omit [CharZero K] in
/-- The regular period, iterated. -/
theorem _root_.SkewExistenceAyb.Top.TopData.y_add_mul
    (T : TopData N p d H q G x y) {v : ℕ} (hy : YRegular N p d H y v) {i : ℤ}
    (h1 : ¬d ∣ i) (h2 : ¬d ∣ H - v - i) (h0 : 0 ≤ i) (m : ℕ) (hN : i + m * p ≤ N)
    (hH : i + m * p ≤ N + H - v) : y v (i + m * p) = y v i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp := T.p_pos
    have e : i + ((m + 1 : ℕ) : ℤ) * p = i + m * p + p := by push_cast; ring
    rw [e] at hN hH ⊢
    have hdm : d ∣ m * p := Dvd.dvd.mul_left T.d_dvd _
    have hm : 0 ≤ (m : ℤ) * p := by positivity
    rw [hy (i + m * p) (fun c => h1 ((dvd_add_left hdm).1 c)) (fun c => h2 (by
      have := c.add hdm
      rwa [show H - v - (i + m * p) + m * p = H - v - i by ring] at this)) (by omega) hN hH]
    exact ih (by omega) (by omega)

/-- A witness for the least site, in integer positions. -/
theorem witness (T : TopLists N p d H q G x y) {i : ℤ} (hi : ¬d ∣ i) :
    ∃ j, H < j ∧ j < d ∧ G j ≠ 0 ∧ G j ≠ G (j - i) ∧ ¬d ∣ j - i - H := by
  have hd := T.d_pos
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = d := ⟨d.toNat, by omega⟩
  obtain ⟨h, hh⟩ : ∃ h : ℕ, (h : ℤ) = H := ⟨H.toNat, by have := T.H_nonneg; omega⟩
  have : NeZero n := ⟨by omega⟩
  have hper : ∀ a b : ℤ, d ∣ a - b → G a = G b := by
    rintro a b ⟨c, hc⟩
    have := Periodic.int_mul T.G_periodic c b
    simp only [Int.cast_id] at this
    rwa [show b + c * d = a by linear_combination -hc] at this
  set G' : ZMod n → K := fun z => G z.val with hG'
  have hG : ∀ a : ℤ, G' a = G a := fun a => by
    refine hper _ _ ?_
    rw [ZMod.val_intCast, ← hn]
    exact ⟨-(a / n), by rw [Int.emod_def]; ring⟩
  have hodd : ∀ z, G' ((h : ZMod n) - z) = -G' z := fun z => by
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
    rw [show (h : ZMod n) - (a : ZMod n) = ((H - a : ℤ) : ZMod n) by rw [← hh]; push_cast; ring,
      hG, hG, T.G_odd]
  have hzero : ∀ k ≤ h, G' (k : ZMod n) = 0 := fun k hk => by
    rw [← Int.cast_natCast, hG]
    exact T.G_blank _ (by omega) (by omega)
  have hleast : ∀ s, (∀ b, G' (b + s) = G' b) → s = 0 := fun s hs => by
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective s
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hn]
    refine T.G_least a fun b => ?_
    have := hs b
    rwa [← Int.cast_add, hG, hG] at this
  have hi' : (i : ZMod n) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, hn]
  obtain ⟨z, hz1, hj3, hj4, hj5⟩ := exists_witness G' hodd hzero hleast hi'
  obtain ⟨j, hj1, hj2, rfl⟩ : ∃ j : ℕ, h < j ∧ j < n ∧ (j : ZMod n) = z :=
    ⟨z.val, hz1, z.val_lt, ZMod.natCast_zmod_val z⟩
  have e : (j : ZMod n) - (i : ZMod n) = (((j : ℤ) - i : ℤ) : ZMod n) := by push_cast; ring
  rw [e] at hj4 hj5
  rw [← Int.cast_natCast, hG] at hj3 hj4
  rw [hG] at hj4
  refine ⟨j, by omega, by omega, hj3, hj4, fun c => hj5 ?_⟩
  rw [← Int.cast_natCast h, ZMod.intCast_eq_intCast_iff_dvd_sub, hn, hh,
    show H - ((j : ℤ) - i) = -((j : ℤ) - i - H) by ring]
  exact dvd_neg.2 c

/-- **The least site.**  If the earlier grades satisfy the regular period of `y` and the gridding
of `x`, then `x^r` vanishes at every regular position, for `0 < r ≤ p`. -/
theorem xRegular (T : TopLists N p d H q G x y) {r : ℕ} (hr0 : 0 < r) (hrp : (r : ℤ) ≤ p)
    (hy : ∀ u, 0 < u → u < r → YRegular N p d H y u)
    (hx : ∀ u, 0 < u → u < r → XGrid N p d q x u) : XRegular d x r := by
  classical
  by_contra hcon
  have hd := T.d_pos
  have hp := T.p_pos
  have hpq := T.p_le_q
  have hroom := T.room
  have hH0 := T.H_nonneg
  have hHd := T.H_lt
  have hdp : d ≤ p := Int.le_of_dvd hp T.d_dvd
  have hdN : d ∣ N := T.d_dvd.trans T.p_dvd_N
  -- the least active regular position
  have hex : ∃ n : ℕ, ¬d ∣ (n : ℤ) ∧ ¬d ∣ (n : ℤ) + r ∧ x r n ≠ 0 := by
    simp only [XRegular, not_forall] at hcon
    obtain ⟨i, h1, h2, h3⟩ := hcon
    have := (T.x_supp r i h3).1
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
    exact ⟨n, h1, h2, h3⟩
  obtain ⟨hreg1, hreg2, hne⟩ := Nat.find_spec hex
  set n := Nat.find hex with hn
  set i : ℤ := (n : ℤ) with hi
  have hmin : ∀ a : ℤ, 0 ≤ a → a < i → ¬d ∣ a → ¬d ∣ a + r → x r a = 0 := by
    intro a ha0 hai h1 h2
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ha0
    by_contra h
    exact Nat.find_min hex (show m < n by omega) ⟨h1, h2, h⟩
  have hsupp := T.x_supp r i hne
  have hi0 : 0 ≤ i := by omega
  -- the position is at least `d`
  have hid : d ≤ i := by
    by_contra hid
    rw [not_le] at hid
    rcases eq_or_lt_of_le hpq with hqp | hqp
    swap
    · have : 2 * p ≤ q := by
        obtain ⟨c, hc⟩ := T.p_dvd_q
        have : 1 < c := by
          by_contra h
          have : p * c ≤ p * 1 := mul_le_mul_of_nonneg_left (by omega) hp.le
          omega
        have : p * 2 ≤ p * c := mul_le_mul_of_nonneg_left (by omega) hp.le
        omega
      omega
    have hi_ne : i ≠ 0 := fun h => hreg1 (h ▸ dvd_zero d)
    have hil : p < i + r := by
      have h1 : p ≤ i + r := by omega
      rcases eq_or_lt_of_le h1 with h | h
      · exact absurd (h ▸ T.d_dvd) hreg2
      · exact h
    obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = min (r : ℤ) d - 1 := ⟨(min (r : ℤ) d - 1).toNat, by omega⟩
    have hrows := T.prefix_rows hqp.symm c (by omega) (fun u a hu0 huc hpa hau => by
      by_contra h
      rcases hx u hu0 (by omega) a h with ⟨-, hdu⟩ | ⟨-, h1 | h1⟩
      · have := Int.le_of_dvd (by omega) hdu
        omega
      · omega
      · omega) r (i + r - p) (by omega) (by omega)
    rw [show N - p - (i + r - p) = N - r - i by ring, T.x_odd, neg_eq_zero] at hrows
    exact hne hrows
  -- the triple `(N - r - i, j, H + i - j)`
  obtain ⟨j, hjH, hjd, hGj, hGji, hjiH⟩ := T.witness hreg1
  set a : ℤ := N - r - i with ha
  set k : ℤ := H + i - j with hk
  have hia : i ≤ N - q := hsupp.2
  have ha0 : 0 ≤ a := by omega
  have haN : a ≤ N := by omega
  have hj0 : 0 ≤ j := by omega
  have hjN : j ≤ N := by omega
  have hk0 : 0 ≤ k := by omega
  have hkN : k ≤ N := by omega
  have hsum : a + j + k = N + H - r := by omega
  -- residues modulo `d`
  have hdj : ¬d ∣ j := fun c => by
    have := Int.le_of_dvd (by omega) c
    omega
  have hda : ¬d ∣ a := fun c => hreg2 (by
    have := hdN.sub c
    rwa [show N - a = i + r by omega] at this)
  have hdk : ¬d ∣ k := fun c => hjiH (by
    have := c.neg_right
    rwa [show -k = j - i - H by omega] at this)
  have hNp : d ∣ N - p := hdN.sub T.d_dvd
  have hGmod : ∀ b c : ℤ, d ∣ b - c → G b = G c := by
    rintro b c ⟨m, hm⟩
    have := Periodic.int_mul T.G_periodic m c
    simp only [Int.cast_id] at this
    rwa [show c + m * d = b by linear_combination -hm] at this
  -- the initial grade of `y` at a position off the grid
  have hy0 : ∀ b, 0 ≤ b → b ≤ N → (H = 0 → ¬d ∣ b) → y 0 b = -G b := fun b h0 h1 h =>
    T.y_zero b h0 h1 fun hH c => h hH (T.d_dvd.trans c)
  -- the earlier cap terms
  have hcap : ∀ (u : ℕ), 0 < u → u < r → ∀ c j' t : ℤ, ¬d ∣ c → x u c ≠ 0 → c + j' + t = N + H - r →
      0 ≤ t → 0 ≤ j' → j' ≤ N → ¬d ∣ j' → ¬d ∣ H - ((r - u : ℕ) : ℤ) - j' →
      x u c * (y (r - u) j' - y (r - u) (j' + c + u)) = 0 := by
    intro u hu0 hur c j' t hdc hxc hs ht hj'0 hj'N hdj' hreg
    rcases hx u hu0 hur c hxc with ⟨h, -⟩ | ⟨hqp, h | h⟩
    · exact absurd h hdc
    swap
    · exact absurd (h ▸ hNp) hdc
    have hv : (((r - u : ℕ)) : ℤ) = r - u := by omega
    have hfar : j' + c + u = j' + p := by omega
    rw [hfar]
    refine mul_eq_zero_of_right _ (sub_eq_zero.2 (Eq.symm ?_))
    by_cases hN : j' + p ≤ N
    · exact hy _ (by omega) (by omega) j' hdj' hreg hj'0 hN (by omega)
    -- the far argument exceeds `N`
    have h1 : y (r - u) (j' + p) = 0 := by
      by_contra h
      have := (T.y_supp _ _ h).2.2.1
      omega
    rw [h1]
    set b := j' + p - N with hb
    have h2 : y (r - u) b = 0 := by
      by_contra h
      have := (T.y_supp _ _ h).2.1
      omega
    obtain ⟨m, hm⟩ : ∃ m : ℕ, b + m * p = j' := by
      obtain ⟨e, he⟩ := T.p_dvd_N.sub (dvd_refl p)
      have he0 : 0 ≤ e := by
        by_contra h
        have : p * e ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) hp.le
        omega
      exact ⟨e.toNat, by rw [Int.toNat_of_nonneg he0, mul_comm]; omega⟩
    have hbj : d ∣ j' - b := by
      have := hdN.sub T.d_dvd
      rwa [show j' - b = N - p by omega]
    have := T.y_add_mul (hy (r - u) (by omega) (by omega)) (i := b)
      (fun c => hdj' (by simpa using hbj.add c))
      (fun c => hreg (by
        have := c.sub hbj
        rwa [show H - ((r - u : ℕ) : ℤ) - b - (j' - b) = H - ((r - u : ℕ) : ℤ) - j' by ring]
          at this)) (by omega) m (by omega) (by omega)
    rw [hm, h2] at this
    exact this.symm
  have heq := T.full_sum r hrp a j k ha0 haN hj0 hjN hk0 hkN hsum
  rw [Finset.sum_range_succ, Finset.sum_eq_single 0] at heq
  rotate_left
  · -- an earlier positive grade
    intro u hu hu0
    have hur : u < r := Finset.mem_range.1 hu
    have hu0' : 0 < u := Nat.pos_of_ne_zero hu0
    have hv : (((r - u : ℕ)) : ℤ) = r - u := by omega
    have hzero : ∀ c j' t : ℤ, ¬d ∣ c → c + j' + t = N + H - r → 0 ≤ t → 0 ≤ j' → j' ≤ N →
        ¬d ∣ j' → (d ∣ c + u → ¬d ∣ H - ((r - u : ℕ) : ℤ) - j') →
        x u c * (y (r - u) j' - y (r - u) (j' + c + u)) = 0 := by
      intro c j' t hdc hs ht hj'0 hj'N hdj' hreg
      by_cases hxc : x u c = 0
      · rw [hxc, zero_mul]
      refine hcap u hu0' hur c j' t hdc hxc hs ht hj'0 hj'N hdj' (hreg ?_)
      rcases hx u hu0' hur c hxc with ⟨h, -⟩ | ⟨-, h | h⟩
      · exact absurd h hdc
      · rw [h, sub_add_cancel]
        exact T.d_dvd
      · exact absurd (h ▸ hNp) hdc
    rw [hzero a j k hda hsum hk0 hj0 hjN hdj, hzero j k a hdj (by omega) ha0 hk0 hkN hdk,
      hzero k a j hdk (by omega) hj0 ha0 haN hda, add_zero, add_zero]
    · intro h c'
      apply hdj
      have := (c'.sub h).add (hdN.sub hdN)
      rw [hv, sub_self, add_zero] at this
      -- `H - (r - u) - a - (k + u) = j - N`
      have h3 := this.add hdN
      rwa [show H - (r - (u : ℤ)) - a - (k + u) + N = j by omega] at h3
    · intro h c'
      apply hreg2
      have h3 := (c'.sub h).neg_right
      rwa [show -(H - ((r - u : ℕ) : ℤ) - k - (j + u)) = i + r by omega] at h3
    · intro h c'
      apply hjiH
      have h3 := (c'.sub h).add hdN
      rwa [show H - ((r - u : ℕ) : ℤ) - j - (a + u) + N = -(j - i - H) + 0 * d by omega, zero_mul,
        add_zero, dvd_neg] at h3
  · intro h
    exact absurd (Finset.mem_range.2 hr0) h
  simp only [Nat.sub_zero, Nat.sub_self, Nat.cast_zero, add_zero] at heq
  -- the initial grade of `x` vanishes at all three legs
  have hx0 : ∀ c, ¬d ∣ c → x 0 c = 0 := fun c hc => by
    by_contra h
    exact hc (T.d_dvd.trans (T.x_zero c h))
  rw [hx0 a hda, hx0 j hdj, hx0 k hdk] at heq
  simp only [zero_mul, add_zero, zero_add] at heq
  -- the term on the leg `j`
  have htermj : x r j * (y 0 k - y 0 (k + j + r)) = 0 := by
    by_cases hreg : d ∣ j + r
    swap
    · rw [hmin j hj0 (by omega) hdj hreg, zero_mul]
    refine mul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
    have hfar : k + j + r = H + i + r := by omega
    have hdfar : d ∣ (k + j + r) - k := by
      rwa [show k + j + r - k = j + r by ring]
    have hdk' : ¬d ∣ k + j + r := fun c => hdk (by simpa using c.sub hdfar)
    rw [hy0 k hk0 hkN (fun _ => hdk)]
    by_cases hN : k + j + r ≤ N
    · rw [hy0 _ (by omega) hN (fun _ => hdk'), hGmod _ _ hdfar]
    have h1 : y 0 (k + j + r) = 0 := by
      by_contra h
      have := (T.y_supp _ _ h).2.2.1
      omega
    rw [h1, neg_eq_zero, hGmod k (k + j + r - N)
      (by have := hdN.sub hdfar; rwa [show N - (k + j + r - k) = k - (k + j + r - N) by ring]
        at this)]
    exact T.G_blank _ (by omega) (by omega)
  -- the term on the leg `k`
  have htermk : x r k * (y 0 a - y 0 (a + k + r)) = 0 := by
    by_cases hreg : d ∣ k + r
    swap
    · rw [hmin k hk0 (by omega) hdk hreg, zero_mul]
    refine mul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
    have hdfar : d ∣ (a + k + r) - a := by rwa [show a + k + r - a = k + r by ring]
    have hdafar : ¬d ∣ a + k + r := fun c => hda (by simpa using c.sub hdfar)
    rw [hy0 a ha0 haN (fun _ => hda), hy0 _ (by omega) (by omega) (fun _ => hdafar),
      hGmod _ _ hdfar]
  rw [htermj, htermk, add_zero, add_zero] at heq
  -- the surviving term
  have hxa : x r a ≠ 0 := by rw [ha, T.x_odd]; exact neg_ne_zero.2 hne
  have h1 : y 0 j = -G j := hy0 j hj0 hjN fun _ => hdj
  have h2 : y 0 (j + a + r) = -G (j - i) := by
    have e : j + a + r = N + (j - i) := by omega
    have hdji : H = 0 → ¬d ∣ j + a + r := fun hH c => hjiH (by
      rw [hH, sub_zero]
      rw [e] at c
      simpa using c.sub hdN)
    rw [hy0 _ (by omega) (by omega) hdji,
      hGmod (j + a + r) (j - i) (by rwa [show j + a + r - (j - i) = N by omega])]
  rw [h1, h2] at heq
  exact mul_ne_zero hxa (by
    rw [neg_sub_neg]
    exact sub_ne_zero.2 (Ne.symm hGji)) heq

end TopLists

end SkewExistenceAyb.Top
