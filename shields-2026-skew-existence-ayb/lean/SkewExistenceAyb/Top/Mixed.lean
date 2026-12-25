/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Top.LeastSite

/-!
# The mixed equation and the transfer by the lag

Formalizes `shields-2026-skew-existence-ayb.tex`, `subsec:least-regular`: `eq:full-mixed` with its
incoming cap terms written out, and the transfer of the regular classes of `y^r` by the lag `q`.

* `TopData.mixed`: `eq:full-mixed`.
* `TopData.yRegular_lag`: `y^r_{j+q} = y^r_j` at regular `j`.
-/

namespace SkewExistenceAyb.Top

open Function Finset

variable {K : Type*} [Field K] [CharZero K] {N p d H q : ℤ} {G : ℤ → K} {x y : ℕ → ℤ → K}

/-- The difference of `y^v` under the step `s` from the position `i`. -/
def diff (y : ℕ → ℤ → K) (v : ℕ) (i s : ℤ) : K := y v i - y v (i + s)

/-- The incoming cap term at the leg `c`, whose partner leg is `t`. -/
def capTerm (p q : ℤ) (x y : ℕ → ℤ → K) (r : ℕ) (c t : ℤ) : K :=
  if q = p ∧ 0 < p - c ∧ p - c < r then
    x (p - c).toNat c * diff y (r - (p - c).toNat) t p
  else 0

namespace TopLists

omit [CharZero K] in
theorem _root_.SkewExistenceAyb.Top.TopData.G_congr
    (T : TopData N p d H q G x y) {b c : ℤ} (h : d ∣ b - c) : G b = G c := by
  obtain ⟨m, hm⟩ := h
  have := Periodic.int_mul T.G_periodic m c
  simp only [Int.cast_id] at this
  rwa [show c + m * d = b by linear_combination -hm] at this

omit [CharZero K] in
/-- **`eq:full-mixed`.**  At a grid position `a` and private positions `j`, `k`, once `x^r`
vanishes at regular positions and the earlier grades are gridded. -/
theorem _root_.SkewExistenceAyb.Top.TopData.mixed
    (T : TopData N p d H q G x y) {r : ℕ} (hr0 : 0 < r) (hrp : (r : ℤ) ≤ p)
    (hreg : XRegular d x r) (hx : ∀ u, 0 < u → u < r → XGrid N p d q x u) {a j k : ℤ}
    (hda : d ∣ a) (hdj : ¬d ∣ j) (hdk : ¬d ∣ k) (ha0 : 0 ≤ a) (haN : a ≤ N) (hj0 : 0 ≤ j)
    (hjN : j ≤ N) (hk0 : 0 ≤ k) (hkN : k ≤ N) (hsum : a + j + k = N + H - r) :
    x 0 a * diff y r j a + ∑ u ∈ Ico 1 r, x u a * diff y (r - u) j (a + u)
      + x r a * (G (j + r) - G j) + capTerm p q x y r j k + capTerm p q x y r k a = 0 := by
  have hd := T.d_pos
  have hH0 := T.H_nonneg
  have hHd := T.H_lt
  have hdN : d ∣ N := T.d_dvd.trans T.p_dvd_N
  have hNp : d ∣ N - p := hdN.sub T.d_dvd
  have hy0 : ∀ b, 0 ≤ b → b ≤ N → (H = 0 → ¬d ∣ b) → y 0 b = -G b := fun b h0 h1 h =>
    T.y_zero b h0 h1 fun hH c => h hH (T.d_dvd.trans c)
  -- an earlier cap term at a private leg
  have hcap : ∀ (c t s : ℤ), ¬d ∣ c → 0 ≤ t →
      ∑ u ∈ Ico 1 r, x u c * diff y (r - u) t (c + u) = capTerm p q x y r c t := by
    intro c t s hdc ht
    have hx0 : ∀ u ∈ Ico 1 r, x u c ≠ 0 → q = p ∧ c = p - u := fun u hu h => by
      rw [mem_Ico] at hu
      rcases hx u (by omega) hu.2 c h with ⟨h1, -⟩ | ⟨hq, h1 | h1⟩
      · exact absurd h1 hdc
      · exact ⟨hq, h1⟩
      · exact absurd (h1 ▸ hNp) hdc
    unfold capTerm
    split_ifs with h
    · obtain ⟨hq, h1, h2⟩ := h
      set u := (p - c).toNat with hu
      have huc : (u : ℤ) = p - c := by omega
      rw [sum_eq_single u]
      · rw [huc, add_sub_cancel]
      · intro v hv hvu
        by_cases hxv : x v c = 0
        · rw [hxv, zero_mul]
        have := (hx0 v hv hxv).2
        omega
      · intro hu'
        exact absurd (mem_Ico.2 ⟨by omega, by omega⟩) hu'
    · refine sum_eq_zero fun u hu => ?_
      by_cases hxu : x u c = 0
      · rw [hxu, zero_mul]
      obtain ⟨hq, hc⟩ := hx0 u hu hxu
      rw [mem_Ico] at hu
      exact absurd ⟨hq, by omega, by omega⟩ h
  have heq := T.full_sum r hrp a j k ha0 haN hj0 hjN hk0 hkN hsum
  rw [sum_range_succ, range_eq_Ico, sum_eq_sum_Ico_succ_bot hr0] at heq
  simp only [zero_add, Nat.sub_zero, Nat.sub_self, Nat.cast_zero, add_zero] at heq
  have hx0j : x 0 j = 0 := by
    by_contra h
    exact hdj (T.d_dvd.trans (T.x_zero j h))
  have hx0k : x 0 k = 0 := by
    by_contra h
    exact hdk (T.d_dvd.trans (T.x_zero k h))
  rw [hx0j, hx0k] at heq
  simp only [zero_mul, add_zero] at heq
  rw [sum_add_distrib, sum_add_distrib] at heq
  have e1 : ∑ u ∈ Ico 1 r, x u j * (y (r - u) k - y (r - u) (k + j + u))
      = capTerm p q x y r j k := by
    rw [← hcap j k 0 hdj hk0]
    exact sum_congr rfl fun u _ => by rw [diff, add_assoc]
  have e2 : ∑ u ∈ Ico 1 r, x u k * (y (r - u) a - y (r - u) (a + k + u))
      = capTerm p q x y r k a := by
    rw [← hcap k a 0 hdk ha0]
    exact sum_congr rfl fun u _ => by rw [diff, add_assoc]
  have e3 : ∑ u ∈ Ico 1 r, x u a * (y (r - u) j - y (r - u) (j + a + u))
      = ∑ u ∈ Ico 1 r, x u a * diff y (r - u) j (a + u) :=
    sum_congr rfl fun u _ => by rw [diff, add_assoc]
  rw [e1, e2, e3] at heq
  -- the current terms on the two private legs vanish
  have hj' : x r j * (y 0 k - y 0 (k + j + r)) = 0 := by
    by_cases h : d ∣ j + r
    swap
    · rw [hreg j hdj h, zero_mul]
    refine mul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
    have hkH : d ∣ k - H := by
      have := (hdN.sub h).sub hda
      rwa [show N - (j + r) - a = k - H by omega] at this
    have hH : H ≠ 0 := fun e => hdk (by simpa [e] using hkH)
    have hfar : d ∣ (k + j + r) - H := by
      have := hkH.add h
      rwa [show k - H + (j + r) = k + j + r - H by ring] at this
    have hGH : G H = 0 := T.G_blank H hH0 le_rfl
    rw [hy0 k hk0 hkN (fun e => absurd e hH), T.G_congr hkH, hGH]
    by_cases hN : k + j + r ≤ N
    · rw [hy0 _ (by omega) hN (fun e => absurd e hH), T.G_congr hfar, hGH]
    have : y 0 (k + j + r) = 0 := by
      by_contra h
      have := (T.y_supp _ _ h).2.2.1
      omega
    rw [this, neg_zero]
  have hk' : x r k * (y 0 a - y 0 (a + k + r)) = 0 := by
    by_cases h : d ∣ k + r
    swap
    · rw [hreg k hdk h, zero_mul]
    refine mul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
    have hjH : d ∣ j - H := by
      have := (hdN.sub h).sub hda
      rwa [show N - (k + r) - a = j - H by omega] at this
    have hH : H ≠ 0 := fun e => hdj (by simpa [e] using hjH)
    have hfar : d ∣ a + k + r := by
      rw [add_assoc]
      exact hda.add h
    have hG0 : G 0 = 0 := T.G_blank 0 le_rfl hH0
    have h0 : ∀ b, d ∣ b → G b = 0 := fun b hb => by
      rw [T.G_congr (c := 0) (by rwa [sub_zero]), hG0]
    rw [hy0 a ha0 haN (fun e => absurd e hH), h0 a hda]
    by_cases hN : a + k + r ≤ N
    · rw [hy0 _ (by omega) hN (fun e => absurd e hH), h0 _ hfar]
    have : y 0 (a + k + r) = 0 := by
      by_contra h
      have := (T.y_supp _ _ h).2.2.1
      omega
    rw [this, neg_zero]
  -- the current term on the grid leg
  have ha' : x r a * (y 0 j - y 0 (j + a + r)) = x r a * (G (j + r) - G j) := by
    have h1 : y 0 j = -G j := hy0 j hj0 hjN fun _ => hdj
    have h2 : y 0 (j + a + r) = -G (j + r) := by
      have hcongr : d ∣ (j + a + r) - (j + r) := by
        rwa [show j + a + r - (j + r) = a by ring]
      by_cases hN : j + a + r ≤ N
      · refine (hy0 _ (by omega) hN fun hH c => hdk ?_).trans (by rw [T.G_congr hcongr])
        have := hdN.sub c
        rwa [show N - (j + a + r) = k by omega] at this
      have h0 : y 0 (j + a + r) = 0 := by
        by_contra h
        have := (T.y_supp _ _ h).2.2.1
        omega
      have hk : G (H - k) = 0 := by rw [T.G_odd, T.G_blank k hk0 (by omega), neg_zero]
      have : d ∣ (j + r) - (H - k) := by
        have := hdN.sub hda
        rwa [show N - a = j + r - (H - k) by omega] at this
      rw [h0, T.G_congr this, hk, neg_zero]
    rw [h1, h2]
    ring
  rw [hj', hk', ha'] at heq
  rw [show diff y r j a = y r j - y r (j + a) from rfl]
  linear_combination heq

/-- **The transfer by the lag.**  Once `x^r` vanishes at regular positions and the earlier grades
satisfy the gridding and the singular period, `y^r_{j+q} = y^r_j` at regular `j`. -/
theorem _root_.SkewExistenceAyb.Top.TopData.yRegular_lag
    (T : TopData N p d H q G x y) {r : ℕ} (hr0 : 0 < r) (hrp : (r : ℤ) < p)
    (hreg : XRegular d x r) (hx : ∀ u, 0 < u → u < r → XGrid N p d q x u)
    (hy : ∀ u, 0 < u → u < r → YSingular N p d H q y u) {j : ℤ} (hdj : ¬d ∣ j)
    (hdj' : ¬d ∣ H - r - j) (hj0 : 0 ≤ j) (hjN : j + q ≤ N) (hjH : j + q ≤ N + H - r) :
    y r (j + q) = y r j := by
  have hd := T.d_pos
  have hp := T.p_pos
  have hpq := T.p_le_q
  have hfive := T.five
  have hH0 := T.H_nonneg
  have hHd := T.H_lt
  have hdp : d ≤ p := Int.le_of_dvd hp T.d_dvd
  have hdN : d ∣ N := T.d_dvd.trans T.p_dvd_N
  have hdq : d ∣ q := T.d_dvd.trans T.p_dvd_q
  set k : ℤ := N + H - r - q - j with hk
  have hdk : ¬d ∣ k := fun c => hdj' (by
    have := (c.sub hdN).add hdq
    rwa [show k - N + q = H - r - j by omega] at this)
  have hm := T.mixed hr0 hrp.le hreg hx hdq hdj hdk (by omega) (by omega) hj0 (by omega)
    (by omega) (by omega) (by omega)
  have hsum : ∑ u ∈ Ico 1 r, x u q * diff y (r - u) j (q + u) = 0 :=
    sum_eq_zero fun u hu => by
      rw [mem_Ico] at hu
      rw [T.x_norm u (by omega) (by omega), zero_mul]
  rw [hsum, T.x_norm r hr0 hrp, zero_mul, add_zero, add_zero] at hm
  -- incoming caps: the step from their partner is a singular period at an earlier grade
  have hcap : ∀ c t : ℤ, ¬d ∣ H - r + (p - c) → (q = p → 0 < p - c → p - c < r →
      0 ≤ t ∧ t + p ≤ N ∧ t + p ≤ N + H - (r - (p - c)) ∧
      (∀ m, d ∣ m → 0 < m → m < r - (p - c) - H → t ≠ N - 2 * p - m ∧
        N + H - (r - (p - c)) - p - t ≠ N - 2 * p - m)) → capTerm p q x y r c t = 0 := by
    intro c t hsing h
    unfold capTerm
    split_ifs with hc
    swap
    · rfl
    obtain ⟨hq, h1, h2⟩ := hc
    obtain ⟨ht0, htN, htH, hstrip⟩ := h hq h1 h2
    set u := (p - c).toNat with hu
    have huc : (u : ℤ) = p - c := by omega
    have hv : (((r - u : ℕ)) : ℤ) = r - (p - c) := by omega
    have := hy (r - u) (by omega) (by omega) (fun e => hsing (by
      have := e.neg_right
      rwa [hv, show -(r - (p - c) - H) = H - r + (p - c) by ring] at this)) t ht0 htN
      (by omega) (fun ⟨_, m, hm1, hm2, hm3, hm4⟩ => (hstrip m hm1 hm2 (by omega)).1 hm4)
      (fun ⟨_, m, hm1, hm2, hm3, hm4⟩ => (hstrip m hm1 hm2 (by omega)).2 (by omega))
    rw [diff, this, sub_self, mul_zero]
  have hcj : capTerm p q x y r j k = 0 := by
    by_cases hc : q = p ∧ 0 < p - j ∧ p - j < r
    swap
    · exact ite_eq_right hc
    refine hcap j k (fun c => hdk ?_) fun hq h1 h2 => ?_
    · have := (c.add hdN).sub (hdq.add T.d_dvd)
      rwa [show H - r + (p - j) + N - (q + p) = k by omega] at this
    refine ⟨by omega, by omega, by omega, fun m hm1 hm2 hm3 => ⟨fun e => hdk ?_, fun e => ?_⟩⟩
    · rw [e]
      exact (hdN.sub (T.d_dvd.mul_left 2)).sub hm1
    · omega
  have hck : capTerm p q x y r k q = 0 := by
    by_cases hc : q = p ∧ 0 < p - k ∧ p - k < r
    swap
    · exact ite_eq_right hc
    refine hcap k q (fun c => hdj ?_) fun hq h1 h2 => ?_
    · have := ((c.add hdN).sub (hdq.add T.d_dvd)).add (dvd_zero d)
      have h3 : H - r + (p - k) + N - (q + p) + 0 = j + (0 : ℤ) := by omega
      rwa [h3, add_zero] at this
    refine ⟨by omega, by omega, by omega, fun m hm1 hm2 hm3 => ⟨fun e => ?_, fun e => ?_⟩⟩
    · omega
    · omega
  rw [hcj, hck, add_zero, add_zero] at hm
  have := (mul_eq_zero.1 hm).resolve_left T.x_zero_lag
  rw [diff, sub_eq_zero] at this
  exact this.symm

end TopLists

end SkewExistenceAyb.Top
