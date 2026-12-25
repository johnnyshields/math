/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Top.CapStep
import SkewExistenceAyb.Top.LowGrades
import SkewExistenceAyb.Top.AnchorDivisor
import SkewExistenceAyb.Boundary.TopPure

/-!
# The singular shifts and the regular induction for every `q`

Formalizes `shields-2026-skew-existence-ayb.tex`, `subsec:anchor-full`, «singular shifts after a
settled cost»: `eq:singular-shift`, `eq:singular-walk` and `eq:gamma`; and assembles the regular
induction of `sec:top`.

* `AnchorStep.shift_off`: the grid positions off `p ℤ`.
* `AnchorStep.shift_walk`: the multiples of `p`.
* `TopLists.anchor_general`: the case `q = p`, `d < p`.
* `TopLists.regular_induction`: **the regular induction for every `q`**.
-/

namespace SkewExistenceAyb.Top

open Function Finset

variable {K : Type*} [Field K] [CharZero K] {N p d H q : ℤ} {G : ℤ → K} {x y : ℕ → ℤ → K} {r : ℕ}

namespace AnchorStep

/-- **`eq:singular-shift` solved.**  At a grid position `c` off `p ℤ` the difference of `y^r`
vanishes, except at the positions `N - 2p - m`, where `eq:gamma` holds. -/
theorem shift_off (S : AnchorStep N p d H q G x y r) (hr0 : 0 < r) (hgr : XGrid N p d q x r)
    (hrH : ¬d ∣ (r : ℤ) - H) {c : ℤ} (hdc : d ∣ c) (hpc : ¬p ∣ c) (hc0 : 0 ≤ c)
    (hc : c + p ≤ N + H - r) :
    ((∀ m : ℕ, d ∣ (m : ℤ) → 0 < m → (m : ℤ) < r - H → c ≠ N - 2 * p - m) → diff y r c p = 0) ∧
      (∀ m : ℕ, d ∣ (m : ℤ) → 0 < m → (m : ℤ) < r - H → c = N - 2 * p - m →
        diff y r c p
          = x (r - H.toNat - m) (p - ((r - H.toNat - m : ℕ) : ℤ)) * gam x y N p H m) := by
  have T := S.lists
  have hp := T.p_pos
  have hd := T.d_pos
  have hH0 := T.H_nonneg
  have hHd := T.H_lt
  have hdp := S.lt
  have hfive := T.five
  have hrp := S.le
  have hq := S.anchor
  have h2d := S.two_d
  have hdN : d ∣ N := T.d_dvd.trans T.p_dvd_N
  have hdpd := T.d_dvd
  have hHn : ((H.toNat : ℕ) : ℤ) = H := Int.toNat_of_nonneg hH0
  have hcd : d ≤ c := Int.le_of_dvd
    (lt_of_le_of_ne hc0 fun e => hpc (e ▸ dvd_zero p)) hdc
  have hgrid : ∀ u, 0 < u → u ≤ r → XGrid N p d q x u := fun u h0 h => by
    rcases lt_or_eq_of_le h with h | rfl
    · exact S.grid u h0 h
    · exact hgr
  set k1 : ℤ := N + H - r - p - c with hk1
  set k0 : ℤ := N + H - r - c with hk0
  have hdk1 : ¬d ∣ k1 := fun e => hrH (by
    have := ((hdN.sub hdpd).sub hdc).sub e
    rwa [show N - p - c - k1 = r - H by omega] at this)
  have hdk0 : ¬d ∣ k0 := fun e => hrH (by
    have := (hdN.sub hdc).sub e
    rwa [show N - c - k0 = r - H by omega] at this)
  have hHpos : d ∣ (r : ℤ) → 0 < H := fun h => by
    refine lt_of_le_of_ne hH0 fun e => hrH ?_
    rwa [← e, sub_zero]
  have hxlag : ∀ u ≤ r, x u 0 = 0 := fun u hu => by
    by_contra h
    have := (T.x_supp u 0 h).1
    omega
  have hxc0 : x 0 c = 0 := by
    by_contra h
    exact hpc (T.x_zero c h)
  have hdu : ∀ u ≤ r, x u c ≠ 0 → d ∣ (u : ℤ) := by
    intro u hu h
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · exact dvd_zero d
    rcases hgrid u hu0 hu c h with ⟨-, h1⟩ | ⟨-, h1 | h1⟩
    · exact h1
    · have := hdc.sub hdpd
      rw [h1, show p - (u : ℤ) - p = -u by ring] at this
      exact dvd_neg.1 this
    · exact absurd (h1 ▸ dvd_sub T.p_dvd_N dvd_rfl) hpc
  -- the carrier on the private legs is a cap
  have hk1cap : ∀ u ≤ r, x u k1 ≠ 0 → 0 < u ∧ k1 = p - u := by
    intro u hu h
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · exact absurd (hdpd.trans (T.x_zero k1 h)) hdk1
    refine ⟨hu0, ?_⟩
    rcases hgrid u hu0 hu k1 h with ⟨h1, -⟩ | ⟨-, h1 | h1⟩
    · exact absurd h1 hdk1
    · exact h1
    · exact absurd (h1 ▸ hdN.sub hdpd) hdk1
  have hk0zero : ∀ u ≤ r, x u k0 = 0 := by
    intro u hu
    by_contra h
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · exact hdk0 (hdpd.trans (T.x_zero k0 h))
    rcases hgrid u hu0 hu k0 h with ⟨h1, -⟩ | ⟨-, h1 | h1⟩
    · exact hdk0 h1
    · omega
    · exact hdk0 (h1 ▸ hdN.sub hdpd)
  -- the two tests
  have T1 := T.full_sum r hrp.le p c k1 hp.le (by omega) hc0 (by omega) (by omega) (by omega)
    (by omega)
  have T0 := T.full_sum r hrp.le 0 c k0 le_rfl (by omega) hc0 (by omega) (by omega) (by omega)
    (by omega)
  rw [sum_add_distrib, sum_add_distrib] at T1 T0
  have z0 : ∀ f : ℕ → K, ∑ u ∈ range (r + 1), x u 0 * f u = 0 := fun f =>
    sum_eq_zero fun u hu => by
      rw [hxlag u (by have := mem_range.1 hu; omega), zero_mul]
  have z1 : ∀ f : ℕ → K, ∑ u ∈ range (r + 1), x u k0 * f u = 0 := fun f =>
    sum_eq_zero fun u hu => by
      rw [hk0zero u (by have := mem_range.1 hu; omega), zero_mul]
  have zp : ∑ u ∈ range (r + 1), x u p * (y (r - u) c - y (r - u) (c + p + u))
      = x 0 p * diff y r c p := by
    rw [sum_eq_single 0, Nat.sub_zero, Nat.cast_zero, add_zero, diff]
    · intro u hu hu0
      have := mem_range.1 hu
      rw [← hq, T.x_norm u (Nat.pos_of_ne_zero hu0) (by omega), zero_mul]
    · exact fun h => absurd (mem_range.2 (Nat.succ_pos _)) h
  rw [zp] at T1
  rw [z0, z1, zero_add, add_zero] at T0
  -- the current grade contributes nothing
  have hcur1 : x r c * (y 0 k1 - y 0 (k1 + c + r)) = 0 := by
    by_cases h : x r c = 0
    · rw [h, zero_mul]
    have hdr := hdu r le_rfl h
    have hH := hHpos hdr
    have e : d ∣ k1 - H := by
      have := ((hdN.sub hdpd).sub hdc).sub hdr
      rwa [show N - p - c - r = k1 - H by omega] at this
    rw [T.y_zero_grid hH (Or.inr e), T.y_zero_grid hH (Or.inr (by
      have := (e.add hdc).add hdr
      rwa [show k1 - H + c + r = k1 + c + r - H by ring] at this)), sub_zero, mul_zero]
  have hcur0 : x r c * (y 0 k0 - y 0 (k0 + c + r)) = 0 := by
    by_cases h : x r c = 0
    · rw [h, zero_mul]
    have hdr := hdu r le_rfl h
    have hH := hHpos hdr
    have e : d ∣ k0 - H := by
      have := (hdN.sub hdc).sub hdr
      rwa [show N - c - r = k0 - H by omega] at this
    rw [T.y_zero_grid hH (Or.inr e), T.y_zero_grid hH (Or.inr (by
      have := (e.add hdc).add hdr
      rwa [show k0 - H + c + r = k0 + c + r - H by ring] at this)), sub_zero, mul_zero]
  -- the earlier grades in front of `c`
  have hdiffc : ∑ u ∈ range (r + 1), x u c * (y (r - u) k1 - y (r - u) (k1 + c + u))
        - ∑ u ∈ range (r + 1), x u c * (y (r - u) k0 - y (r - u) (k0 + c + u))
      = ∑ u ∈ Ico 1 r, x u c * diff y (r - u) (c + u) p := by
    rw [← sum_sub_distrib, sum_range_succ, range_eq_Ico, sum_eq_sum_Ico_succ_bot hr0]
    simp only [zero_add, Nat.sub_self]
    rw [hcur1, hcur0, sub_self, add_zero, hxc0, zero_mul, zero_mul, sub_self, zero_add]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_Ico] at hu
    by_cases hxu : x u c = 0
    · rw [hxu, zero_mul, zero_mul, zero_mul, sub_zero]
    have hdu' := hdu u hu.2.le hxu
    have hv : (((r - u : ℕ)) : ℤ) = r - u := by omega
    have hvH : ¬d ∣ (((r - u : ℕ)) : ℤ) - H := fun e => hrH (by
      have := e.add hdu'
      rwa [show ((r - u : ℕ) : ℤ) - H + u = r - H by omega] at this)
    -- the two differences, by oddness
    have m1 : diff y (r - u) k1 p = diff y (r - u) (c + u) p := by
      have e1 : y (r - u) k1 = -y (r - u) (c + u + p) := by
        rw [show k1 = N + H - (r - u : ℕ) - (c + u + p) by omega, T.y_odd]
      have e2 : y (r - u) (k1 + p) = -y (r - u) (c + u) := by
        rw [show k1 + p = N + H - (r - u : ℕ) - (c + u) by omega, T.y_odd]
      rw [diff, diff, e1, e2]
      ring
    have m2 : diff y (r - u) (k1 + c + u) p = diff y (r - u) 0 p := by
      have e1 : y (r - u) (k1 + c + u) = -y (r - u) (0 + p) := by
        rw [show k1 + c + u = N + H - (r - u : ℕ) - (0 + p) by omega, T.y_odd]
      have e2 : y (r - u) (k1 + c + u + p) = -y (r - u) 0 := by
        rw [show k1 + c + u + p = N + H - (r - u : ℕ) - 0 by omega, T.y_odd]
      rw [diff, diff, e1, e2]
      ring
    have m3 : diff y (r - u) 0 p = 0 :=
      S.step_zero (by omega) (by omega) hvH le_rfl (by omega) (by omega) fun m' _ hm0 hmv =>
        ⟨fun e => by omega, fun e => by omega⟩
    have ek : k0 = k1 + p := by omega
    have e3 : y (r - u) (k0 + c + u) = y (r - u) (k1 + c + u + p) := by
      rw [ek]
      congr 1
      ring
    rw [diff] at m1 m2
    rw [e3, ek]
    linear_combination (x u c) * m1 - (x u c) * m2 - (x u c) * m3
  have main : x 0 p * diff y r c p + ∑ u ∈ Ico 1 r, x u c * diff y (r - u) (c + u) p
      + ∑ u ∈ range (r + 1), x u k1 * (y (r - u) p - y (r - u) (p + k1 + u)) = 0 := by
    linear_combination T1 - T0 - hdiffc
  have hlag : x 0 p ≠ 0 := by
    rw [← hq]
    exact T.x_zero_lag
  -- the earlier differences at `c + u`
  have hval : ∀ u ∈ Ico 1 r, x u c ≠ 0 →
      (∀ m'' : ℕ, d ∣ (m'' : ℤ) → 0 < m'' → (m'' : ℤ) < r - u - H →
        c + u ≠ N - 2 * p - m'') → diff y (r - u) (c + u) p = 0 := by
    intro u hu hxu hno
    rw [mem_Ico] at hu
    have hdu' := hdu u hu.2.le hxu
    have hv : (((r - u : ℕ)) : ℤ) = r - u := by omega
    have hvH : ¬d ∣ (((r - u : ℕ)) : ℤ) - H := fun e => hrH (by
      have := e.add hdu'
      rwa [show ((r - u : ℕ) : ℤ) - H + u = r - H by omega] at this)
    have hfit : c + u + p ≤ N := by
      by_contra h
      have h1 : d ∣ c + u + p - N := ((hdc.add hdu').add hdpd).sub hdN
      have := Int.le_of_dvd (by omega) h1
      omega
    refine S.step_zero (by omega) (by omega) hvH (by omega) hfit (by omega) fun m' hm' hm0 hmv =>
      ⟨fun e => ?_, fun e => hvH ?_⟩
    · obtain ⟨m'', rfl⟩ := Int.eq_ofNat_of_zero_le hm0.le
      exact hno m'' hm' (by omega) (by omega) e
    · have := (((hdc.add hdu').sub hm').sub hdpd).neg_right
      rwa [show -(c + u - m' - p) = ((r - u : ℕ) : ℤ) - H by omega] at this
  refine ⟨fun hno => ?_, fun m hdm hm0 hm hcm => ?_⟩
  · have h1 : ∑ u ∈ Ico 1 r, x u c * diff y (r - u) (c + u) p = 0 := by
      refine sum_eq_zero fun u hu => ?_
      by_cases hxu : x u c = 0
      · rw [hxu, zero_mul]
      refine mul_eq_zero_of_right _ (hval u hu hxu fun m'' hm'' h0 hlt e => ?_)
      rw [mem_Ico] at hu
      refine hno (m'' + u) ?_ (by omega) (by push_cast; omega) (by push_cast; omega)
      rw [Nat.cast_add]
      exact hm''.add (hdu u hu.2.le hxu)
    have h2 : ∑ u ∈ range (r + 1), x u k1 * (y (r - u) p - y (r - u) (p + k1 + u)) = 0 := by
      refine sum_eq_zero fun u hu => ?_
      by_cases hxu : x u k1 = 0
      · rw [hxu, zero_mul]
      have hur : u ≤ r := by
        have := mem_range.1 hu
        omega
      obtain ⟨hu0, hcap⟩ := hk1cap u hur hxu
      exfalso
      set m' : ℤ := r - H - u with hm'
      have hcm : c = N - 2 * p - m' := by omega
      have hdm' : d ∣ m' := by
        have := (hdN.sub (hdpd.mul_left 2)).sub hdc
        rwa [show N - 2 * p - c = m' by omega] at this
      have hm'0 : 0 ≤ m' := by
        by_contra h
        have := Int.le_of_dvd (by omega : 0 < -m') hdm'.neg_right
        omega
      have hm'1 : m' ≠ 0 := fun e => hpc (by
        rw [hcm, e, sub_zero]
        exact T.p_dvd_N.sub (dvd_mul_left p 2))
      obtain ⟨m, hmm⟩ := Int.eq_ofNat_of_zero_le hm'0
      exact hno m (hmm ▸ hdm') (by omega) (by omega) (by omega)
    rw [h1, h2, add_zero, add_zero] at main
    exact (mul_eq_zero.1 main).resolve_left hlag
  · set s := r - H.toNat - m with hs
    have hsz : (s : ℤ) = r - H - m := by omega
    have h2 : ∑ u ∈ range (r + 1), x u k1 * (y (r - u) p - y (r - u) (p + k1 + u))
        = x s (p - s) * diff y (H.toNat + m) p p := by
      have hk1s : k1 = p - s := by omega
      rw [sum_eq_single s]
      · have e1 : r - s = H.toNat + m := by omega
        have e2 : p + k1 + (s : ℤ) = p + p := by omega
        rw [e1, e2, hk1s, diff]
      · intro u hu hne
        by_cases hxu : x u k1 = 0
        · rw [hxu, zero_mul]
        have hur : u ≤ r := by
          have := mem_range.1 hu
          omega
        have := (hk1cap u hur hxu).2
        omega
      · intro h
        exact absurd (mem_range.2 (by omega)) h
    have h1 : ∑ u ∈ Ico 1 r, x u c * diff y (r - u) (c + u) p
        = x s (p - s) * ∑ u ∈ Ico 1 m, x u (N - 2 * p - m) * gam x y N p H (m - u) := by
      rw [mul_sum, ← sum_subset (Ico_subset_Ico_right (show m ≤ r by omega))]
      · refine sum_congr rfl fun u hu => ?_
        rw [mem_Ico] at hu
        have hur : u < r := by omega
        rw [← hcm]
        by_cases hxu : x u c = 0
        · rw [hxu, zero_mul, zero_mul, mul_zero]
        have hdu' := hdu u hur.le hxu
        have hv : (((r - u : ℕ)) : ℤ) = r - u := by omega
        have hvH : ¬d ∣ (((r - u : ℕ)) : ℤ) - H := fun e => hrH (by
          have := e.add hdu'
          rwa [show ((r - u : ℕ) : ℤ) - H + u = r - H by omega] at this)
        have hdmu : d ∣ (((m - u : ℕ)) : ℤ) := by
          rw [Nat.cast_sub (by omega)]
          exact hdm.sub hdu'
        have := S.gamma (r - u) (by omega) (by omega) hvH (m - u) hdmu (by omega) (by omega)
        rw [show c + u = N - 2 * p - ((m - u : ℕ) : ℤ) by omega, this,
          show r - u - H.toNat - (m - u) = s by omega]
        ring
      · intro u hu hnot
        rw [mem_Ico] at hu hnot
        by_cases hxu : x u c = 0
        · rw [hxu, zero_mul]
        refine mul_eq_zero_of_right _ (hval u (mem_Ico.2 hu) hxu fun m'' _ _ _ e => ?_)
        omega
    have hg := gam_eq x y N p H m
    rw [eq_div_iff hlag] at hg
    rw [h1, h2] at main
    have : x 0 p * (diff y r c p - x s (p - s) * gam x y N p H m) = 0 := by
      linear_combination main - x s (p - s) * hg
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hlag)

/-- **`eq:singular-walk`.**  At the multiples of `p` the difference of `y^r` vanishes, for
`r > H`. -/
theorem shift_walk (S : AnchorStep N p d H q G x y r) (hr0 : 0 < r) (hgr : XGrid N p d q x r)
    (hrH : ¬d ∣ (r : ℤ) - H) (hHr : H < r)
    (hvan : ∀ u : ℕ, 0 < u → (u : ℤ) ≤ H → ∀ i, x u i = 0) {c : ℤ} (hpc : p ∣ c) (hc0 : 0 ≤ c)
    (hc : c + p ≤ N + H - r) : diff y r c p = 0 := by
  have T := S.lists
  have hp := T.p_pos
  have hd := T.d_pos
  have hH0 := T.H_nonneg
  have hHd := T.H_lt
  have hdp := S.lt
  have hfive := T.five
  have hrp := S.le
  have hq := S.anchor
  have h2d := S.two_d
  have hdN : d ∣ N := T.d_dvd.trans T.p_dvd_N
  have hdpd := T.d_dvd
  have hHn : ((H.toNat : ℕ) : ℤ) = H := Int.toNat_of_nonneg hH0
  have hgrid : ∀ u, 0 < u → u ≤ r → XGrid N p d q x u := fun u h0 h => by
    rcases lt_or_eq_of_le h with h | rfl
    · exact S.grid u h0 h
    · exact hgr
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (M : ℤ) * p = N := by
    obtain ⟨e, he⟩ := T.p_dvd_N
    have : 0 ≤ e := by
      by_contra h
      have : p * e ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) hp.le
      omega
    exact ⟨e.toNat, by rw [Int.toNat_of_nonneg this, mul_comm, he]⟩
  have hM5 : 5 ≤ M := by
    by_contra h
    have : (M : ℤ) * p ≤ 4 * p := mul_le_mul_of_nonneg_right (by omega) hp.le
    omega
  have hmul : ∀ i : ℕ, 0 < i → i < M → p ≤ i * p ∧ (i : ℤ) * p ≤ N - p := by
    intro i hi0 hiM
    have h1 : 1 * p ≤ i * p := mul_le_mul_of_nonneg_right (by omega) hp.le
    have h2 : ((i : ℤ) + 1) * p ≤ M * p := mul_le_mul_of_nonneg_right (by omega) hp.le
    rw [add_mul] at h2
    omega
  have hsmall : ∀ z : ℤ, p ∣ z → -p < z → z < p → z = 0 := by
    rintro z ⟨e, rfl⟩ h1 h2
    have c1 : -1 < e := by
      by_contra h
      have : p * e ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) hp.le
      omega
    have c2 : e < 1 := by
      by_contra h
      have : p * 1 ≤ p * e := mul_le_mul_of_nonneg_left (by omega) hp.le
      omega
    rw [show e = 0 by omega, mul_zero]
  have hoff : ∀ z : ℤ, p ∣ z → ¬d ∣ N + H - r - z := fun z hz e => hrH (by
    have := (hdN.sub (hdpd.trans hz)).sub e
    rwa [show N - z - (N + H - r - z) = r - H by ring] at this)
  -- the carrier at a multiple of `p` away from the far cap is on the `d`-grid
  have hdu : ∀ u ≤ r, ∀ a, p ∣ a → a ≤ N - 2 * p → x u a ≠ 0 → d ∣ (u : ℤ) := by
    intro u hu a hpa ha h
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · exact dvd_zero d
    rcases hgrid u hu0 hu a h with ⟨-, h1⟩ | ⟨-, h1 | h1⟩
    · exact h1
    · have := (hdpd.trans hpa).sub hdpd
      rw [h1, show p - (u : ℤ) - p = -u by ring] at this
      exact dvd_neg.1 this
    · omega
  have hxlag : ∀ u ≤ r, ∀ z : ℤ, z ≤ 0 → x u z = 0 := fun u hu z hz => by
    by_contra h
    have := (T.x_supp u z h).1
    omega
  have hx0 : ∀ z : ℤ, ¬d ∣ z → x 0 z = 0 := fun z hz => by
    by_contra h
    exact hz (hdpd.trans (T.x_zero z h))
  -- the carrier on the third leg is a cap
  have hxk : ∀ u ≤ r, ∀ z : ℤ, p ∣ z → x u (N + H - r - z) ≠ 0 →
      0 < u ∧ N + H - r - z = p - u := by
    intro u hu z hz h
    have hk := hoff z hz
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · exact absurd (hx0 _ hk) h
    refine ⟨hu0, ?_⟩
    rcases hgrid u hu0 hu _ h with ⟨h1, -⟩ | ⟨-, h1 | h1⟩
    · exact absurd h1 hk
    · exact h1
    · exact absurd (h1 ▸ hdN.sub hdpd) hk
  -- the transfer along the multiples of `p`, from `0` and from an earlier offset
  have trans : ∀ v : ℕ, 0 < v → v < r → ¬d ∣ (v : ℤ) - H → ∀ s : ℤ, 0 ≤ s → s + v ≤ r →
      d ∣ s → ∀ n : ℕ, s + n * p ≤ N → s + n * p ≤ N + H - v → y v (s + n * p) = y v s := by
    intro v hv0 hv hvH s hs0 hsv hds n
    induction n with
    | zero => simp
    | succ n ih =>
      intro h1 h2
      have e : s + ((n + 1 : ℕ) : ℤ) * p = s + n * p + p := by push_cast; ring
      rw [e] at h1 h2 ⊢
      have hn : 0 ≤ (n : ℤ) * p := by positivity
      have hpn : p ∣ (n : ℤ) * p := dvd_mul_left p n
      have hstep : diff y v (s + n * p) p = 0 := by
        refine S.step_zero hv0 hv hvH (by omega) h1 h2 fun m hm hm0 hmv => ⟨fun e => ?_,
          fun e => hvH ?_⟩
        · have h3 : p ∣ m + s := by
            have e' : m + s = N - 2 * p - n * p := by omega
            rw [e']
            exact (T.p_dvd_N.sub (dvd_mul_left p 2)).sub hpn
          have := hsmall _ h3 (by omega) (by omega)
          omega
        · have := ((hm.sub (hdpd.trans hpn)).sub hds).add hdpd
          rwa [show m - n * p - s + p = (v : ℤ) - H by omega] at this
      rw [diff, sub_eq_zero] at hstep
      rw [← hstep]
      exact ih (by omega) (by omega)
  set A : ℕ → K := fun i => x 0 (i * p) with hA
  set V : ℕ → K := fun i => y H.toNat (i * p) with hV
  set W : ℕ → K := fun i => y r (i * p) - y r 0 with hW
  set α : K := x (r - H.toNat) (p - ((r : ℤ) - H)) with hα
  have hAodd : ∀ i ≤ M, A (M - i) = -A i := fun i hi => by
    have h1 := T.x_odd 0 (i * p)
    rw [Nat.cast_zero, sub_zero] at h1
    have e : ((M - i : ℕ) : ℤ) * p = N - i * p := by rw [Nat.cast_sub hi, sub_mul, hM]
    simp only [hA, e, h1]
  have hVodd : ∀ i ≤ M, V (M - i) = -V i := fun i hi => by
    have h1 := T.y_odd H.toNat (i * p)
    have e : ((M - i : ℕ) : ℤ) * p = N + H - (H.toNat : ℕ) - i * p := by
      rw [Nat.cast_sub hi, sub_mul, hM, hHn]
      ring
    simp only [hV, e, h1]
  have hA0 : A 0 = 0 := by
    simp only [hA, Nat.cast_zero, zero_mul]
    exact hxlag 0 (Nat.zero_le r) 0 le_rfl
  have hV0 : V 0 = 0 := by
    simp only [hV, Nat.cast_zero, zero_mul]
    by_contra h
    have := (T.y_supp _ _ h).2.1
    omega
  have hlag : x 0 p ≠ 0 := by
    rw [← hq]
    exact T.x_zero_lag
  have hA1 : A 1 ≠ 0 := by simpa [hA] using hlag
  have hW0 : W 0 = 0 := by simp [hW]
  have heqV : ∀ i j k : ℕ, i + j + k = M →
      A i * (V j + V k) + A j * (V k + V i) + A k * (V i + V j) = 0 := by
    intro i j k hijk
    have hsum : (i : ℤ) * p + j * p + k * p = N := by
      rw [← hM, ← hijk]
      push_cast
      ring
    have hi0 : 0 ≤ (i : ℤ) * p := by positivity
    have hj0 : 0 ≤ (j : ℤ) * p := by positivity
    have hk0 : 0 ≤ (k : ℤ) * p := by positivity
    have h := T.full_sum H.toNat (by omega) (i * p) (j * p) (k * p) hi0 (by omega) hj0 (by omega)
      hk0 (by omega) (by omega)
    have hz : ∀ u ∈ range (H.toNat + 1), u ≠ 0 → ∀ z, x u z = 0 := fun u hu hu0 z => by
      have := mem_range.1 hu
      exact hvan u (Nat.pos_of_ne_zero hu0) (by omega) z
    rw [sum_eq_single 0 (fun u hu hu0 => by
        rw [hz u hu hu0, hz u hu hu0, hz u hu hu0]
        ring)
      (fun h0 => absurd (mem_range.2 (Nat.succ_pos _)) h0), Nat.sub_zero] at h
    have refl : ∀ a b c : ℕ, a + b + c = M →
        y H.toNat ((b : ℤ) * p + a * p + ((0 : ℕ) : ℤ)) = -V c := by
      intro a b c habc
      have e : (b : ℤ) * p + a * p + ((0 : ℕ) : ℤ) = N + H - (H.toNat : ℕ) - c * p := by
        rw [← hM, ← habc, hHn]
        push_cast
        ring
      rw [e, T.y_odd]
    rw [refl i j k hijk, refl j k i (by omega), refl k i j (by omega)] at h
    have eV : ∀ a : ℕ, y H.toNat ((a : ℤ) * p) = V a := fun a => rfl
    simp only [eV] at h
    simp only [hA]
    linear_combination h
  -- the zero test
  set Z : ℤ → ℕ → K := fun a u => x u a * (y (r - u) 0 - y (r - u) (0 + a + u))
    + x u 0 * (y (r - u) (N + H - r - a) - y (r - u) (N + H - r - a + 0 + u))
    + x u (N + H - r - a) * (y (r - u) a - y (r - u) (a + (N + H - r - a) + u)) with hZ
  have zero : ∀ a, 0 ≤ a → a ≤ N - p → ∑ u ∈ range (r + 1), Z a u = 0 := by
    intro a ha0 ha1
    exact T.full_sum r hrp.le a 0 (N + H - r - a) ha0 (by omega) le_rfl (by omega) (by omega)
      (by omega) (by omega)
  have split : ∀ i j : ℕ, 0 < i → 0 < j → i + j ≤ M - 1 →
      (A i + A j) * (W i + W j - W (i + j))
        + (if i + j = M - 1 then α * (V i + V j) else 0) = 0 := by
    intro i j hi hj hij
    obtain ⟨hai, -⟩ := hmul i hi (by omega)
    obtain ⟨haj, -⟩ := hmul j hj (by omega)
    obtain ⟨-, haij⟩ := hmul (i + j) (by omega) (by omega)
    push_cast at haij
    rw [add_mul] at haij
    set a : ℤ := i * p with ha
    set b : ℤ := j * p with hb
    have hpa : p ∣ a := Dvd.intro_left _ rfl
    have hpb : p ∣ b := Dvd.intro_left _ rfl
    set k : ℤ := N + H - r - a - b with hk
    have hk' : k = N + H - r - (a + b) := by omega
    have eij : ((i + j : ℕ) : ℤ) * p = a + b := by
      push_cast
      rw [add_mul]
    have h := T.full_sum r hrp.le a b k (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have za := zero a (by omega) (by omega)
    have zb := zero b (by omega) (by omega)
    -- the carrier on the third legs of the zero tests vanishes
    have hza : ∀ c : ℤ, p ∣ c → c ≤ N - 2 * p → ∀ u ≤ r, x u (N + H - r - c) = 0 := by
      intro c hpc' hc' u hu
      by_contra hx
      obtain ⟨hu0, h1⟩ := hxk u hu c hpc' hx
      have h2 : p ∣ H - r + u := by
        have e : H - (r : ℤ) + u = c - N + p := by omega
        rw [e]
        exact (hpc'.sub T.p_dvd_N).add dvd_rfl
      have := hsmall _ h2 (by omega) (by omega)
      omega
    have ha2 : a ≤ N - 2 * p := by omega
    have hb2 : b ≤ N - 2 * p := by omega
    set F : ℕ → K := fun u => x u a * (y (r - u) b - y (r - u) (b + a + u))
      + x u b * (y (r - u) k - y (r - u) (k + b + u))
      + x u k * (y (r - u) a - y (r - u) (a + k + u)) with hF
    have hdiff : ∑ u ∈ range (r + 1), (F u - Z a u - Z b u) = 0 := by
      rw [sum_sub_distrib, sum_sub_distrib, za, zb, sub_zero, sub_zero]
      exact h
    -- the earlier and current grades leave only the cap on the third leg
    have hrest : ∀ u ∈ range (r + 1), u ≠ 0 →
        F u - Z a u - Z b u = x u k * (y (r - u) a - y (r - u) (a + k + u)) := by
      intro u hu hu0
      have hur : u ≤ r := by
        have := mem_range.1 hu
        omega
      have hu0' : 0 < u := Nat.pos_of_ne_zero hu0
      have key : x u a * (y (r - u) b - y (r - u) (b + a + u))
            - x u a * (y (r - u) 0 - y (r - u) (0 + a + u)) = 0 ∧
          x u b * (y (r - u) k - y (r - u) (k + b + u))
            - x u b * (y (r - u) 0 - y (r - u) (0 + b + u)) = 0 := by
        rcases lt_or_eq_of_le hur with hlt | heq
        swap
        · -- the current grade: the initial list vanishes on the grid classes
          subst heq
          have g : ∀ c : ℤ, p ∣ c → c ≤ N - 2 * p → x u c ≠ 0 → 0 < H ∧ d ∣ (u : ℤ) := by
            intro c hpc' hc' hx
            have h1 := hdu u le_rfl c hpc' hc' hx
            refine ⟨lt_of_le_of_ne hH0 fun e => hrH ?_, h1⟩
            rwa [← e, sub_zero]
          have hkH : d ∣ (u : ℤ) → d ∣ k - H := fun h1 => by
            have := ((hdN.sub (hdpd.trans hpa)).sub (hdpd.trans hpb)).sub h1
            rwa [show N - a - b - u = k - H by omega] at this
          simp only [Nat.sub_self]
          constructor
          · by_cases hx : x u a = 0
            · rw [hx, zero_mul, zero_mul, sub_self]
            obtain ⟨hH, h1⟩ := g a hpa ha2 hx
            have da := hdpd.trans hpa
            have db := hdpd.trans hpb
            rw [T.y_zero_grid hH (Or.inl db), T.y_zero_grid hH (Or.inl ((db.add da).add h1)),
              T.y_zero_grid hH (Or.inl (dvd_zero d)),
              T.y_zero_grid hH (Or.inl (((dvd_zero d).add da).add h1))]
            ring
          · by_cases hx : x u b = 0
            · rw [hx, zero_mul, zero_mul, sub_self]
            obtain ⟨hH, h1⟩ := g b hpb hb2 hx
            have db := hdpd.trans hpb
            rw [T.y_zero_grid hH (Or.inr (hkH h1)), T.y_zero_grid hH (Or.inr (by
                have := ((hkH h1).add db).add h1
                rwa [show k - H + b + u = k + b + u - H by ring] at this)),
              T.y_zero_grid hH (Or.inl (dvd_zero d)),
              T.y_zero_grid hH (Or.inl (((dvd_zero d).add db).add h1))]
            ring
        · have hv : (((r - u : ℕ)) : ℤ) = r - u := by omega
          have hvH : d ∣ (u : ℤ) → ¬d ∣ (((r - u : ℕ)) : ℤ) - H := fun h1 e => hrH (by
            have := e.add h1
            rwa [show ((r - u : ℕ) : ℤ) - H + u = r - H by omega] at this)
          -- the values of `y^{r-u}` at the multiples of `p` and at their shifts by `u`
          have t0 : d ∣ (u : ℤ) → ∀ n : ℕ, (n : ℤ) * p ≤ N - p →
              y (r - u) (n * p) = y (r - u) 0 := fun h1 n hn => by
            have := trans (r - u) (by omega) (by omega) (hvH h1) 0 le_rfl (by omega)
              (dvd_zero d) n (by omega) (by omega)
            rwa [zero_add] at this
          have tu : d ∣ (u : ℤ) → ∀ n : ℕ, (n : ℤ) * p ≤ N - p →
              y (r - u) (u + n * p) = y (r - u) u := fun h1 n hn =>
            trans (r - u) (by omega) (by omega) (hvH h1) u (Int.natCast_nonneg _) (by omega) h1 n
              (by omega) (by omega)
          constructor
          · by_cases hx : x u a = 0
            · rw [hx, zero_mul, zero_mul, sub_self]
            have h1 := hdu u hur a hpa ha2 hx
            have e1 : y (r - u) b = y (r - u) 0 := t0 h1 j (by omega)
            have e2 : y (r - u) (b + a + u) = y (r - u) u := by
              rw [show b + a + (u : ℤ) = u + ((i + j : ℕ) : ℤ) * p by rw [eij]; ring]
              exact tu h1 _ (by omega)
            have e3 : y (r - u) (0 + a + u) = y (r - u) u := by
              rw [show 0 + a + (u : ℤ) = u + a by ring]
              exact tu h1 i (by omega)
            rw [e1, e2, e3, sub_self]
          · by_cases hx : x u b = 0
            · rw [hx, zero_mul, zero_mul, sub_self]
            have h1 := hdu u hur b hpb hb2 hx
            have e1 : y (r - u) k = -y (r - u) u := by
              rw [show k = N + H - (r - u : ℕ) - (u + ((i + j : ℕ) : ℤ) * p) by
                rw [eij]; omega, T.y_odd, tu h1 _ (by omega)]
            have e2 : y (r - u) (k + b + u) = -y (r - u) 0 := by
              rw [show k + b + (u : ℤ) = N + H - (r - u : ℕ) - a by omega, T.y_odd,
                show y (r - u) a = y (r - u) 0 from t0 h1 i (by omega)]
            have e3 : y (r - u) (0 + b + u) = y (r - u) u := by
              rw [show 0 + b + (u : ℤ) = u + b by ring]
              exact tu h1 j (by omega)
            rw [e1, e2, e3]
            ring
      simp only [hF, hZ]
      rw [hxlag u hur 0 le_rfl, hza a hpa ha2 u hur, hza b hpb hb2 u hur]
      linear_combination key.1 + key.2
    -- the cap
    have hC : ∑ u ∈ range (r + 1), (if u = 0 then 0 else
          x u k * (y (r - u) a - y (r - u) (a + k + u)))
        = if i + j = M - 1 then α * (V i + V j) else 0 := by
      have hcap : ∀ u ∈ range (r + 1), x u k ≠ 0 →
          i + j = M - 1 ∧ u = r - H.toNat ∧ k = p - ((r : ℤ) - H) := by
        intro u hu hne
        have hur : u ≤ r := by
          have := mem_range.1 hu
          omega
        have hk'' : x u (N + H - r - (a + b)) ≠ 0 := by rwa [← hk']
        obtain ⟨hu0, h1⟩ := hxk u hur _ (hpa.add hpb) hk''
        rw [← hk'] at h1
        have h2 : p ∣ H - r + u := by
          have e : H - (r : ℤ) + u = a + b - N + p := by omega
          rw [e]
          exact ((hpa.add hpb).sub T.p_dvd_N).add dvd_rfl
        have h3 := hsmall _ h2 (by omega) (by omega)
        have hsum : (i : ℤ) + j = M - 1 := by
          have e : ((i : ℤ) + j) * p = (M - 1) * p := by
            rw [add_mul, sub_mul, one_mul, hM, ← ha, ← hb]
            omega
          exact mul_right_cancel₀ hp.ne' e
        exact ⟨by omega, by omega, by omega⟩
      split_ifs with h1
      · have hk2 : k = p - ((r : ℤ) - H) := by
          have e : a + b = N - p := by
            rw [← eij, h1, Nat.cast_sub (by omega), sub_mul, hM, Nat.cast_one, one_mul]
          omega
        have hr0' : r - H.toNat ≠ 0 := by omega
        rw [sum_eq_single (r - H.toNat)]
        · have hru : r - (r - H.toNat) = H.toNat := by omega
          have e1 : a + k + ((r - H.toNat : ℕ) : ℤ) = a + p := by omega
          have e2 : y H.toNat (a + p) = -V j := by
            have e : a + p = N + H - (H.toNat : ℕ) - b := by
              have e' : a + b = N - p := by omega
              omega
            rw [e, T.y_odd]
          have e3 : y H.toNat a = V i := rfl
          rw [ite_eq_right hr0', hru, e1, e2, e3, hk2, sub_neg_eq_add]
        · intro u hu hne
          split_ifs
          · rfl
          by_cases hz : x u k = 0
          · rw [hz, zero_mul]
          exact absurd (hcap u hu hz).2.1 hne
        · intro hn
          exact absurd (mem_range.2 (by omega)) hn
      · refine sum_eq_zero fun u hu => ?_
        split_ifs
        · rfl
        by_cases hz : x u k = 0
        · rw [hz, zero_mul]
        exact absurd (hcap u hu hz).1 h1
    -- the initial grade
    have h00 : F 0 - Z a 0 - Z b 0 = (A i + A j) * (W i + W j - W (i + j)) := by
      have hk0 : x 0 k = 0 := hx0 k (by rw [hk']; exact hoff _ (hpa.add hpb))
      have o1 : y r k = -y r (a + b) := by rw [hk', T.y_odd]
      have o2 : y r (k + b) = -y r a := by
        rw [show k + b = N + H - r - a by omega, T.y_odd]
      have z1 := hza a hpa ha2 0 (Nat.zero_le r)
      have z2 := hza b hpb hb2 0 (Nat.zero_le r)
      have w1 : W i = y r a - y r 0 := rfl
      have w2 : W j = y r b - y r 0 := rfl
      have w3 : W (i + j) = y r (a + b) - y r 0 := by simp only [hW, eij]
      have e1 : x 0 a = A i := rfl
      have e2 : x 0 b = A j := rfl
      simp only [hF, hZ, Nat.sub_zero, Nat.cast_zero, add_zero, zero_add]
      rw [hxlag 0 (Nat.zero_le r) 0 le_rfl, z1, z2, hk0, o1, o2, e1, e2, w1, w2, w3,
        show b + a = a + b by ring]
      ring
    have hsum : ∑ u ∈ range (r + 1), (F u - Z a u - Z b u)
        = (F 0 - Z a 0 - Z b 0) + ∑ u ∈ range (r + 1), (if u = 0 then 0 else
          x u k * (y (r - u) a - y (r - u) (a + k + u))) := by
      have h0mem : (0 : ℕ) ∈ range (r + 1) := mem_range.2 (Nat.succ_pos _)
      rw [← add_sum_erase _ _ h0mem, ← add_sum_erase _ (fun u => if u = 0 then (0 : K) else
        x u k * (y (r - u) a - y (r - u) (a + k + u))) h0mem, ite_eq_left rfl, zero_add]
      congr 1
      refine sum_congr rfl fun u hu => ?_
      rw [mem_erase] at hu
      rw [hrest u hu.2 hu.1, ite_eq_right hu.1]
    rw [hsum, h00, hC] at hdiff
    exact hdiff
  -- the first value
  have hW1 : W 1 = 0 := by
    have h := T.full_sum r hrp.le 0 p (N + H - r - p) le_rfl (by omega) hp.le (by omega)
      (by omega) (by omega) (by omega)
    have hz : ∀ u ∈ range (r + 1), u ≠ 0 →
        x u 0 = 0 ∧ x u p = 0 ∧ x u (N + H - r - p) = 0 := by
      intro u hu hu0
      have hur : u ≤ r := by
        have := mem_range.1 hu
        omega
      refine ⟨hxlag u hur 0 le_rfl, ?_, ?_⟩
      · rw [← hq]
        exact T.x_norm u (Nat.pos_of_ne_zero hu0) (by omega)
      · by_contra hc'
        obtain ⟨-, h1⟩ := hxk u hur p dvd_rfl hc'
        omega
    rw [sum_eq_single 0 (fun u hu hu0 => by
        obtain ⟨z1, z2, z3⟩ := hz u hu hu0
        rw [z1, z2, z3]
        ring)
      (fun h0 => absurd (mem_range.2 (Nat.succ_pos _)) h0), Nat.sub_zero] at h
    have hk0 : x 0 (N + H - r - p) = 0 := hx0 _ (hoff p dvd_rfl)
    rw [hxlag 0 (Nat.zero_le r) 0 le_rfl, hk0, zero_mul, zero_mul, add_zero, zero_add,
      Nat.cast_zero, add_zero] at h
    have h1 := (mul_eq_zero.1 h).resolve_left hlag
    have o1 : y r (N + H - r - p) = -y r p := T.y_odd r p
    have o2 : y r (N + H - r - p + p) = -y r 0 := by
      rw [show N + H - (r : ℤ) - p + p = N + H - r - 0 by ring, T.y_odd]
    rw [o1, o2] at h1
    simp only [hW, Nat.cast_one, one_mul]
    linear_combination -h1
  have hWz : ∀ i ≤ M - 1, W i = 0 :=
    SkewExistenceAyb.singular_walk (by omega) A V W α hAodd hVodd hA0 hV0 hA1 heqV hW0 hW1
      split
  obtain ⟨e, he⟩ := hpc
  have he0 : 0 ≤ e := by
    by_contra h
    have : p * e ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) hp.le
    omega
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le he0
  have hnM : n + 1 ≤ M - 1 := by
    by_contra h
    have : p * ((M : ℤ) - 1) ≤ p * n := mul_le_mul_of_nonneg_left (by omega) hp.le
    have e' : p * ((M : ℤ) - 1) = N - p := by rw [mul_sub, mul_comm p (M : ℤ), hM, mul_one]
    omega
  have e1 : c = (n : ℤ) * p := by rw [he, mul_comm]
  have e2 : c + p = ((n + 1 : ℕ) : ℤ) * p := by
    push_cast
    rw [add_mul, one_mul, e1]
  have h0 := hWz n (by omega)
  have h1 := hWz (n + 1) hnM
  simp only [hW, ← e1, sub_eq_zero] at h0
  simp only [hW, ← e2, sub_eq_zero] at h1
  rw [diff, h0, h1, sub_self]

/-- The singular period of `y^r` on its whole fitted range, and `eq:gamma`, for `r > H`. -/
theorem singular_step (S : AnchorStep N p d H q G x y r) (hr0 : 0 < r) (hgr : XGrid N p d q x r)
    (hHr : H < r) (hvan : ∀ u : ℕ, 0 < u → (u : ℤ) ≤ H → ∀ i, x u i = 0) :
    YSingular N p d H q y r ∧ Gamma x y N p d H r := by
  have T := S.lists
  have hp := T.p_pos
  have hd := T.d_pos
  have hH0 := T.H_nonneg
  have hHd := T.H_lt
  have hdp := S.lt
  have hfive := T.five
  have hrp := S.le
  have hq := S.anchor
  have h2d := S.two_d
  have hdN : d ∣ N := T.d_dvd.trans T.p_dvd_N
  have hdpd := T.d_dvd
  refine ⟨fun hrH i hi0 hiN hiH hs hsm => ?_, fun hrH m hdm hm0 hm => ?_⟩
  swap
  · have hpm : ¬p ∣ N - 2 * p - (m : ℤ) := fun c => by
      have h1 : p ∣ (m : ℤ) := by
        have := (T.p_dvd_N.sub (dvd_mul_left p 2)).sub c
        rwa [show N - 2 * p - (N - 2 * p - (m : ℤ)) = m by ring] at this
      have := Int.le_of_dvd (by omega) h1
      omega
    exact (S.shift_off hr0 hgr hrH ((hdN.sub (hdpd.mul_left 2)).sub hdm) hpm (by omega)
      (by omega)).2 m hdm hm0 hm rfl
  -- the class of `0`
  have zero : ∀ c, d ∣ c → 0 ≤ c → c + p ≤ N + H - r →
      (∀ m, d ∣ m → 0 < m → m < r - H → c ≠ N - 2 * p - m) → diff y r c p = 0 := by
    intro c hdc hc0 hc hno
    by_cases hpc : p ∣ c
    · exact S.shift_walk hr0 hgr hrH hHr hvan hpc hc0 hc
    exact (S.shift_off hr0 hgr hrH hdc hpc hc0 hc).1 fun m hdm hm0 hm =>
      hno m hdm (by omega) hm
  suffices diff y r i p = 0 by
    rw [diff, sub_eq_zero] at this
    exact this.symm
  by_cases hdi : d ∣ i
  · exact zero i hdi hi0 hiH fun m a b c e => hs ⟨hq, m, a, b, c, e⟩
  by_cases hdi' : d ∣ H - r - i
  swap
  · rw [diff, S.period r hr0 le_rfl i hdi hdi' hi0 hiN hiH, sub_self]
  -- the mirrored class
  have h := zero (N + H - r - p - i) (by
    have := (hdi'.add hdN).sub hdpd
    rwa [show H - r - i + N - p = N + H - r - p - i by ring] at this) (by omega) (by omega)
    fun m a b c e => hsm ⟨hq, m, a, b, c, e⟩
  have e1 : y r (N + H - r - p - i) = -y r (i + p) := by
    rw [show N + H - (r : ℤ) - p - i = N + H - r - (i + p) by ring, T.y_odd]
  have e2 : y r (N + H - r - p - i + p) = -y r i := by
    rw [show N + H - (r : ℤ) - p - i + p = N + H - r - i by ring, T.y_odd]
  rw [diff, e1, e2] at h
  rw [diff]
  linear_combination h

end AnchorStep

namespace TopLists

/-- **The regular induction when `q = p` and `d < p`.** -/
theorem anchor_general (T : TopLists N p d H q G x y) (hqp : q = p) (hdp : d < p) :
    ∀ r : ℕ, 0 < r → (r : ℤ) < p →
      XRegular d x r ∧ YRegular N p d H y r ∧ XGrid N p d q x r ∧ YSingular N p d H q y r ∧
        Gamma x y N p d H r ∧ ((r : ℤ) < d → ∀ i, x r i = 0) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr0 hrp
    have hd := T.d_pos
    have hH0 := T.H_nonneg
    have hHd := T.H_lt
    by_cases hrd : (r : ℤ) < d
    · obtain ⟨h1, h2, h3, h4, h5⟩ := T.low_grades hqp hdp r hr0 hrd
      refine ⟨h1, h2, h3, h4, fun _ m hdm hm0 hm => ?_, fun _ => h5⟩
      have := Int.le_of_dvd (by omega) hdm
      omega
    have IH : ∀ u, 0 < u → u < r → XRegular d x u ∧ YRegular N p d H y u ∧ XGrid N p d q x u ∧
        YSingular N p d H q y u ∧ Gamma x y N p d H u ∧ ((u : ℤ) < d → ∀ i, x u i = 0) :=
      fun u hu0 hur => ih u hur hu0 (by omega)
    have hx : ∀ u, 0 < u → u < r → XGrid N p d q x u := fun u h0 h => (IH u h0 h).2.2.1
    have hy : ∀ u, 0 < u → u < r → YSingular N p d H q y u := fun u h0 h => (IH u h0 h).2.2.2.1
    have hyr : ∀ u, 0 < u → u < r → YRegular N p d H y u := fun u h0 h => (IH u h0 h).2.1
    have h1 : XRegular d x r := T.xRegular hr0 hrp.le hyr hx
    have h2 : YRegular N p d H y r := fun j hj1 hj2 hj0 hjN hjH => by
      have := T.yRegular_lag hr0 hrp h1 hx hy hj1 hj2 hj0 (hqp.symm ▸ hjN) (hqp.symm ▸ hjH)
      rwa [hqp] at this
    have S : AnchorStep N p d H q G x y r :=
      { lists := T.toTopData
        anchor := hqp
        lt := hdp
        le := hrp
        regular := fun v h0 h => by
          rcases lt_or_eq_of_le h with h | rfl
          · exact (IH v h0 h).1
          · exact h1
        period := fun v h0 h => by
          rcases lt_or_eq_of_le h with h | rfl
          · exact hyr v h0 h
          · exact h2
        grid := hx
        singular := hy
        gamma := fun u h0 h => (IH u h0 h).2.2.2.2.1 }
    have h3 := S.xGrid hr0 fun _ h => T.exists_change h
    have hvan : ∀ u : ℕ, 0 < u → (u : ℤ) ≤ H → ∀ i, x u i = 0 := fun u h0 h =>
      (IH u h0 (by omega)).2.2.2.2.2 (by omega)
    obtain ⟨h4, h5⟩ := S.singular_step hr0 h3 (by omega) hvan
    exact ⟨h1, h2, h3, h4, h5, fun h => absurd h hrd⟩

/-- **The regular induction of `sec:top`**, for every `q`: at every grade `0 < r < p` the regular
`x^r` vanish, `y^r` has period `p` on the regular classes, the remaining `x^r` are on the `d`-grid
up to the cap pair, and for `d ∤ r - H` the `p`-period of `y^r` holds on its whole fitted range up
to `eq:singular-strip`. -/
theorem regular_induction (T : TopLists N p d H q G x y) :
    ∀ r : ℕ, 0 < r → (r : ℤ) < p →
      XRegular d x r ∧ YRegular N p d H y r ∧ XGrid N p d q x r ∧ YSingular N p d H q y r := by
  intro r hr0 hrp
  rcases eq_or_lt_of_le (Int.le_of_dvd T.p_pos T.d_dvd) with hdp | hdp
  · exact T.regular_induction_of_period hdp r hr0 hrp
  by_cases hqp : q = p
  · obtain ⟨h1, h2, h3, h4, -⟩ := T.anchor_general hqp hdp r hr0 hrp
    exact ⟨h1, h2, h3, h4⟩
  · exact T.later_induction hqp r hr0 hrp

end TopLists

end SkewExistenceAyb.Top
