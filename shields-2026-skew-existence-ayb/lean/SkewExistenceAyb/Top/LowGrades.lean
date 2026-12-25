/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Top.LaterInduction
import SkewExistenceAyb.Boundary.TopPure

/-!
# The first site at the divisor, grades below `d`

Formalizes `shields-2026-skew-existence-ayb.tex`, `subsec:anchor-full`, the grades `0 < r < d`
when `q = p` and `d < p`: every cost below `d` is empty, `y^r` has its regular period, and, when
`r ≠ H`, the `p`-period on its whole fitted range.

**Differs from the paper's route.**  The classes on the multiples of `p` are compared by the walk
of `eq:singular-walk` with no extra term, instead of `eq:full-ages` and the equal-degree system.

* `TopLists.low_grades`.
-/

namespace SkewExistenceAyb.Top

open Function Finset

variable {K : Type*} [Field K] [CharZero K] {N p d H q : ℤ} {G : ℤ → K} {x y : ℕ → ℤ → K}

namespace TopLists

/-- A cost `r < d` is empty, given that the earlier ones are. -/
theorem x_vanishes_low (T : TopLists N p d H q G x y) (hqp : q = p) (hdp : d < p) {r : ℕ}
    (hr0 : 0 < r) (hrd : (r : ℤ) < d) (hreg : XRegular d x r) (hyr : YRegular N p d H y r)
    (hvan : ∀ u : ℕ, 0 < u → u < r → ∀ i, x u i = 0) : ∀ i, x r i = 0 := by
  have hp := T.p_pos
  have hd := T.d_pos
  have hH0 := T.H_nonneg
  have hHd := T.H_lt
  have hfive := T.five
  have hdN : d ∣ N := T.d_dvd.trans T.p_dvd_N
  have h2d : 2 * d ≤ p := by
    obtain ⟨c, hc⟩ := T.d_dvd
    have : 1 < c := by
      by_contra h
      have : d * c ≤ d * 1 := mul_le_mul_of_nonneg_left (by omega) hd.le
      omega
    have : d * 2 ≤ d * c := mul_le_mul_of_nonneg_left (by omega) hd.le
    omega
  have hdr : ¬d ∣ (r : ℤ) := fun c => by
    have := Int.le_of_dvd (by omega) c
    omega
  -- the position of the second leg
  obtain ⟨j, hj0, hjd, hdj, hdk, hGj⟩ : ∃ j : ℤ, 0 ≤ j ∧ j < d ∧ ¬d ∣ j ∧
      ¬d ∣ H - r - j ∧ G (j + r) ≠ G j := by
    obtain ⟨c, h1, h2, h3⟩ := T.exists_change hdr
    have hc : d ∣ c % d - c := by
      rw [show c % d - c = -(d * (c / d)) by rw [Int.emod_def]; ring]
      exact (dvd_mul_right _ _).neg_right
    refine ⟨c % d, Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd, fun e => h1 ?_,
      fun e => h2 ?_, ?_⟩
    · have := e.sub hc
      rwa [sub_sub_cancel] at this
    · have := e.add hc
      rwa [show H - (r : ℤ) - c % d + (c % d - c) = H - r - c by ring] at this
    · rwa [T.G_congr hc, T.G_congr (b := c % d + r) (c := c + r)
        (by rwa [add_sub_add_right_eq_sub])]
  have hx : ∀ u, 0 < u → u < r → XGrid N p d q x u := fun u h0 h i hi =>
    absurd (hvan u h0 h i) hi
  -- the grid positions
  have main : ∀ a, d ∣ a → p - r ≤ a → a ≤ N - p → x r a = 0 := by
    intro a hda har haN
    have ha0 : 0 ≤ a := by omega
    have hk0 : 0 ≤ N + H - r - a - j := by omega
    have hdk' : ¬d ∣ N + H - r - a - j := fun e => hdk (by
      have := (e.add hda).sub hdN
      rwa [show N + H - r - a - j + a - N = H - r - j by ring] at this)
    have hm := T.mixed hr0 (by omega) hreg hx hda hdj hdk' ha0 (by omega) hj0 (by omega)
      hk0 (by omega) (by ring)
    have hS : ∑ u ∈ Ico 1 r, x u a * diff y (r - u) j (a + u) = 0 :=
      sum_eq_zero fun u hu => by
        rw [mem_Ico] at hu
        rw [hvan u (by omega) hu.2, zero_mul]
    have hcap : ∀ c t, capTerm p q x y r c t = 0 := fun c t => by
      unfold capTerm
      split_ifs with h
      · obtain ⟨-, h1, h2⟩ := h
        rw [hvan _ (by omega) (by omega), zero_mul]
      · rfl
    have hD : x 0 a * diff y r j a = 0 := by
      by_cases hxa : x 0 a = 0
      · rw [hxa, zero_mul]
      obtain ⟨c, hc⟩ := T.x_zero a hxa
      have hc0 : 0 ≤ c := by
        by_contra h
        have : p * c ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) hp.le
        omega
      have e : ((c.toNat : ℕ) : ℤ) * p = a := by rw [Int.toNat_of_nonneg hc0, mul_comm, ← hc]
      have := T.y_add_mul hyr hdj hdk hj0 c.toNat (by omega) (by omega)
      rw [e] at this
      rw [diff, this, sub_self, mul_zero]
    rw [hD, hS, hcap, hcap, zero_add, zero_add, add_zero, add_zero] at hm
    exact (mul_eq_zero.1 hm).resolve_right (sub_ne_zero.2 hGj)
  intro i
  by_contra hi
  have hs := T.x_supp r i hi
  by_cases hdi : d ∣ i
  · exact hi (main i hdi (by omega) (by omega))
  by_cases hdir : d ∣ i + r
  swap
  · exact hi (hreg i hdi hdir)
  have hda : d ∣ N - r - i := by
    have := hdN.sub hdir
    rwa [show N - (i + r) = N - r - i by ring] at this
  have hne : x r (N - r - i) ≠ 0 := by
    rw [T.x_odd]
    exact neg_ne_zero.2 hi
  have hs' := T.x_supp r _ hne
  exact hne (main _ hda (by omega) (by omega))

/-- The `p`-period of `y^r` on the whole fitted range when all positive costs through `r < d`
are empty, `q = p`, and `r ≠ H`. -/
theorem ySingular_low (T : TopLists N p d H q G x y) (hqp : q = p) {r : ℕ} (hr0 : 0 < r)
    (hrd : (r : ℤ) < d) (hyr : YRegular N p d H y r)
    (hvan : ∀ u : ℕ, 0 < u → u ≤ r → ∀ i, x u i = 0) : YSingular N p d H q y r := by
  intro hrH i hi0 hiN hiH _ _
  have hp := T.p_pos
  have hd := T.d_pos
  have hfive := T.five
  have hH0 := T.H_nonneg
  have hHd := T.H_lt
  have hdp : d ≤ p := Int.le_of_dvd hp T.d_dvd
  have hdN : d ∣ N := T.d_dvd.trans T.p_dvd_N
  have hrH' : (r : ℤ) ≠ H := fun e => hrH (by rw [e, sub_self]; exact dvd_zero d)
  -- `eq:full-sum` keeps only the initial cost
  have pure : ∀ a j k : ℤ, 0 ≤ a → a ≤ N → 0 ≤ j → j ≤ N → 0 ≤ k → k ≤ N →
      a + j + k = N + H - r →
      x 0 a * (y r j - y r (j + a)) + x 0 j * (y r k - y r (k + j))
        + x 0 k * (y r a - y r (a + k)) = 0 := by
    intro a j k ha0 ha1 hj0 hj1 hk0 hk1 hs
    have h := T.full_sum r (by omega) a j k ha0 ha1 hj0 hj1 hk0 hk1 hs
    rw [sum_eq_single 0 (fun u hu hu0 => by
        have := mem_range.1 hu
        have hu' : 0 < u := Nat.pos_of_ne_zero hu0
        rw [hvan u hu' (by omega), hvan u hu' (by omega), hvan u hu' (by omega)]
        ring)
      (fun h0 => absurd (mem_range.2 (Nat.succ_pos _)) h0), Nat.sub_zero] at h
    simpa only [Nat.cast_zero, add_zero] using h
  have hsmall : ∀ z : ℤ, d ∣ z → -d < z → z < d → z = 0 := by
    rintro z ⟨c, rfl⟩ h1 h2
    have c1 : -1 < c := by
      by_contra h
      have : d * c ≤ d * (-1) := mul_le_mul_of_nonneg_left (by omega) hd.le
      omega
    have c2 : c < 1 := by
      by_contra h
      have : d * 1 ≤ d * c := mul_le_mul_of_nonneg_left (by omega) hd.le
      omega
    rw [show c = 0 by omega, mul_zero]
  have hoff : ¬d ∣ H - (r : ℤ) := fun c => by
    have := hsmall _ c (by omega) (by omega)
    omega
  have hx0 : ∀ z : ℤ, ¬d ∣ z → x 0 z = 0 := fun z hz => by
    by_contra h
    exact hz (T.d_dvd.trans (T.x_zero z h))
  have hxp : ∀ z : ℤ, ¬p ∣ z → x 0 z = 0 := fun z hz => by
    by_contra h
    exact hz (T.x_zero z h)
  have hxlag : x 0 0 = 0 := by
    by_contra h
    have := (T.x_supp 0 0 h).1
    omega
  have hlag : x 0 p ≠ 0 := by
    rw [← hqp]
    exact T.x_zero_lag
  have hdk : ∀ z : ℤ, d ∣ z → ¬d ∣ N + H - r - z := fun z hz c => hoff (by
    have := (c.add hz).sub hdN
    rwa [show N + H - r - z + z - N = H - r by ring] at this)
  -- off `p ℤ` the step is read directly at the lag
  have hoffp : ∀ j, d ∣ j → ¬p ∣ j → 0 ≤ j → j + p ≤ N → j + p ≤ N + H - r →
      y r (j + p) = y r j := by
    intro j hdj hpj hj0 hjN hjH
    have h := pure p j (N + H - r - p - j) hp.le (by omega) hj0 (by omega) (by omega) (by omega)
      (by ring)
    have hk : x 0 (N + H - r - p - j) = 0 := by
      refine hx0 _ fun c => hdk (p + j) (T.d_dvd.add hdj) ?_
      rwa [show N + H - r - (p + j) = N + H - r - p - j by ring]
    rw [hxp j hpj, hk, zero_mul, zero_mul, add_zero, add_zero] at h
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hlag)).symm
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (M : ℤ) * p = N := by
    obtain ⟨c, hc⟩ := T.p_dvd_N
    have : 0 ≤ c := by
      by_contra h
      have : p * c ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) hp.le
      omega
    exact ⟨c.toNat, by rw [Int.toNat_of_nonneg this, mul_comm, hc]⟩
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
  set A : ℕ → K := fun i => x 0 (i * p) with hA
  set W : ℕ → K := fun i => y r (i * p) - y r 0 with hW
  have hAodd : ∀ i ≤ M, A (M - i) = -A i := fun i hi => by
    have h1 := T.x_odd 0 (i * p)
    rw [Nat.cast_zero, sub_zero] at h1
    have e : ((M - i : ℕ) : ℤ) * p = N - i * p := by rw [Nat.cast_sub hi, sub_mul, hM]
    simp only [hA, e, h1]
  have hA0 : A 0 = 0 := by simpa [hA] using hxlag
  have hA1 : A 1 ≠ 0 := by simpa [hA] using hlag
  have hW0 : W 0 = 0 := by simp [hW]
  have zeroleg : ∀ i : ℕ, 0 < i → i < M → A i * W i = 0 := by
    intro i hi hiM
    obtain ⟨h1, h2⟩ := hmul i hi hiM
    set a : ℤ := i * p with ha
    have hda : d ∣ a := T.d_dvd.trans (Dvd.intro_left _ rfl)
    have h := pure a 0 (N + H - r - a) (by omega) (by omega) le_rfl (by omega) (by omega)
      (by omega) (by ring)
    rw [hxlag, hx0 _ (hdk a hda), zero_mul, zero_mul, add_zero, add_zero, zero_add] at h
    have e : x 0 a = A i := rfl
    have w : W i = y r a - y r 0 := rfl
    rw [e] at h
    rw [w]
    linear_combination -h
  have split : ∀ i j : ℕ, 0 < i → 0 < j → i + j ≤ M - 1 →
      A i * (W j - W (i + j)) + A j * (W i - W (i + j)) = 0 := by
    intro i j hi hj hij
    obtain ⟨hai, -⟩ := hmul i hi (by omega)
    obtain ⟨haj, -⟩ := hmul j hj (by omega)
    obtain ⟨-, haij⟩ := hmul (i + j) (by omega) (by omega)
    push_cast at haij
    rw [add_mul] at haij
    set a : ℤ := i * p with ha
    set b : ℤ := j * p with hb
    have hda : d ∣ a := T.d_dvd.trans (Dvd.intro_left _ rfl)
    have hdb : d ∣ b := T.d_dvd.trans (Dvd.intro_left _ rfl)
    have eij : ((i + j : ℕ) : ℤ) * p = a + b := by
      push_cast
      rw [add_mul]
    have h := pure a b (N + H - r - a - b) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by ring)
    have hk : x 0 (N + H - r - a - b) = 0 := by
      refine hx0 _ fun c => hdk (a + b) (hda.add hdb) ?_
      rwa [show N + H - r - (a + b) = N + H - r - a - b by ring]
    have o1 : y r (N + H - r - a - b) = -y r (a + b) := by
      rw [show N + H - (r : ℤ) - a - b = N + H - r - (a + b) by ring, T.y_odd]
    have o2 : y r (N + H - r - a - b + b) = -y r a := by
      rw [show N + H - (r : ℤ) - a - b + b = N + H - r - a by ring, T.y_odd]
    rw [hk, zero_mul, add_zero, o1, o2, show b + a = a + b by ring] at h
    have w1 : W i = y r a - y r 0 := rfl
    have w2 : W j = y r b - y r 0 := rfl
    have w3 : W (i + j) = y r (a + b) - y r 0 := by simp only [hW, eij]
    have e1 : x 0 a = A i := rfl
    have e2 : x 0 b = A j := rfl
    rw [e1, e2] at h
    rw [w1, w2, w3]
    linear_combination h
  have hW1 : W 1 = 0 := (mul_eq_zero.1 (zeroleg 1 one_pos (by omega))).resolve_left hA1
  have hWz : ∀ i ≤ M - 1, W i = 0 := by
    refine SkewExistenceAyb.singular_walk (by omega) A (fun _ => 0) W 0 hAodd (by simp) hA0 rfl
      hA1 (by simp) hW0 hW1 fun i j hi hj hij => ?_
    have h := split i j hi hj hij
    have zi := zeroleg i hi (by omega)
    have zj := zeroleg j hj (by omega)
    simp only [zero_mul, ite_self, add_zero]
    linear_combination h + zi + zj
  -- the class `d ℤ`
  have hzero : ∀ i, d ∣ i → 0 ≤ i → i + p ≤ N → i + p ≤ N + H - r → y r (i + p) = y r i := by
    intro i hdi hi0 hiN hiH
    by_cases hpi : p ∣ i
    swap
    · exact hoffp i hdi hpi hi0 hiN hiH
    obtain ⟨c, hc⟩ := hpi
    have hc0 : 0 ≤ c := by
      by_contra h
      have : p * c ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) hp.le
      omega
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hc0
    have hnM : n + 1 ≤ M := by
      by_contra h
      have : p * (M : ℤ) ≤ p * n := mul_le_mul_of_nonneg_left (by omega) hp.le
      rw [mul_comm] at hM
      omega
    have e1 : i = (n : ℤ) * p := by rw [hc, mul_comm]
    have e2 : i + p = ((n + 1 : ℕ) : ℤ) * p := by
      push_cast
      rw [add_mul, one_mul, e1]
    have h0 := hWz n (by omega)
    simp only [hW, ← e1, sub_eq_zero] at h0
    rcases lt_or_eq_of_le hnM with h | h
    · have h1 := hWz (n + 1) (by omega)
      simp only [hW, ← e2, sub_eq_zero] at h1
      rw [h1, h0]
    have hiN' : i + p = N := by rw [e2, h, hM]
    have z1 : y r (i + p) = 0 := by
      by_contra hne
      have := (T.y_supp _ _ hne).2.2.1
      omega
    have z2 : y r 0 = 0 := by
      by_contra hne
      have := (T.y_supp _ _ hne).2.1
      omega
    rw [z1, h0, z2]
  by_cases hdi : d ∣ i
  · exact hzero i hdi hi0 hiN hiH
  by_cases hdi' : d ∣ H - r - i
  swap
  · exact hyr i hdi hdi' hi0 hiN hiH
  have hge : H - r ≤ i := by
    by_contra h
    have := Int.le_of_dvd (by omega) hdi'
    omega
  have h := hzero (N + H - r - i - p) (by
    have := (hdi'.add hdN).sub T.d_dvd
    rwa [show H - r - i + N - p = N + H - r - i - p by ring] at this) (by omega) (by omega)
    (by omega)
  rw [show N + H - (r : ℤ) - i - p + p = N + H - r - i by ring, T.y_odd,
    show N + H - (r : ℤ) - i - p = N + H - r - (i + p) by ring, T.y_odd, neg_inj] at h
  exact h.symm

/-- **The grades below `d`** when `q = p` and `d < p`. -/
theorem low_grades (T : TopLists N p d H q G x y) (hqp : q = p) (hdp : d < p) :
    ∀ r : ℕ, 0 < r → (r : ℤ) < d →
      XRegular d x r ∧ YRegular N p d H y r ∧ XGrid N p d q x r ∧ YSingular N p d H q y r ∧
        ∀ i, x r i = 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr0 hrd
    have IH : ∀ u, 0 < u → u < r → XRegular d x u ∧ YRegular N p d H y u ∧ XGrid N p d q x u ∧
        YSingular N p d H q y u ∧ ∀ i, x u i = 0 :=
      fun u hu0 hur => ih u hur hu0 (by omega)
    have hrp : (r : ℤ) < p := by omega
    have hx : ∀ u, 0 < u → u < r → XGrid N p d q x u := fun u h0 h => (IH u h0 h).2.2.1
    have hy : ∀ u, 0 < u → u < r → YSingular N p d H q y u := fun u h0 h => (IH u h0 h).2.2.2.1
    have hyr : ∀ u, 0 < u → u < r → YRegular N p d H y u := fun u h0 h => (IH u h0 h).2.1
    have hvan : ∀ u : ℕ, 0 < u → u < r → ∀ i, x u i = 0 := fun u h0 h => (IH u h0 h).2.2.2.2
    have h1 : XRegular d x r := T.xRegular hr0 hrp.le hyr hx
    have h2 : YRegular N p d H y r := fun j hj1 hj2 hj0 hjN hjH => by
      have := T.yRegular_lag hr0 hrp h1 hx hy hj1 hj2 hj0 (hqp.symm ▸ hjN) (hqp.symm ▸ hjH)
      rwa [hqp] at this
    have h5 := T.x_vanishes_low hqp hdp hr0 hrd h1 h2 hvan
    have h3 : XGrid N p d q x r := fun i hi => absurd (h5 i) hi
    refine ⟨h1, h2, h3, T.ySingular_low hqp hr0 hrd h2 (fun u h0 h => ?_), h5⟩
    rcases lt_or_eq_of_le h with h | rfl
    · exact hvan u h0 h
    · exact h5

end TopLists

end SkewExistenceAyb.Top
