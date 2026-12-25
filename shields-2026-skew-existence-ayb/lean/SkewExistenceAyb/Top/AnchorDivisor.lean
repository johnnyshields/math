/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Top.LaterInduction
import SkewExistenceAyb.Boundary.TopPure

/-!
# The first site at the divisor, `d = p`

Formalizes `shields-2026-skew-existence-ayb.tex`, `subsec:anchor-full` in the case `d = p`, and
with it the whole regular induction of `sec:top` when `q = d = p`.  With `later_induction` this
gives the induction for every `q` when `d = p`.

**Differs from the paper's route.**  Below `H` the values on the multiples of `p` are compared by
the walk of `eq:singular-walk` with no extra term, instead of `eq:full-ages`.

* `TopLists.anchor_induction`: the case `q = p = d`.
* `TopLists.regular_induction_of_period`: every `q`, `d = p`.
-/

namespace SkewExistenceAyb.Top

open Function Finset

variable {K : Type*} [Field K] [CharZero K] {N p d H q : ℤ} {G : ℤ → K} {x y : ℕ → ℤ → K}

namespace TopLists

/-- The gridding of `x^r` when `q = d = p`, and the vanishing of the whole grade when `r ≤ H`. -/
theorem xGrid_anchor (T : TopLists N p d H q G x y) (hqp : q = p) (hdp : d = p) {r : ℕ}
    (hr0 : 0 < r) (hrp : (r : ℤ) < p) (hreg : XRegular d x r)
    (hx : ∀ u, 0 < u → u < r → XGrid N p d q x u)
    (hy : ∀ u, 0 < u → u < r → YSingular N p d H q y u) (hyr : YRegular N p d H y r)
    (hvan : ∀ u : ℕ, 0 < u → u < r → (u : ℤ) ≤ H → ∀ i, x u i = 0) :
    XGrid N p d q x r ∧ ((r : ℤ) ≤ H → ∀ i, x r i = 0) := by
  have hp := T.p_pos
  have hfive := T.five
  have hH0 := T.H_nonneg
  have hHd := T.H_lt
  have hHp : H < p := hdp ▸ hHd
  have hdN : d ∣ N := T.d_dvd.trans T.p_dvd_N
  -- the position of the second leg
  obtain ⟨j, hj0, hjp, hdj, hdk, hGj⟩ : ∃ j : ℤ, 0 ≤ j ∧ j < p ∧ ¬d ∣ j ∧
      ¬d ∣ H - r - j ∧ G (j + r) ≠ G j := by
    have hdr : ¬d ∣ (r : ℤ) := fun c => by
      have := Int.le_of_dvd (by omega) c
      omega
    obtain ⟨c, h1, h2, h3⟩ := T.exists_change hdr
    have hc : d ∣ c % p - c := by
      rw [hdp, show c % p - c = -(p * (c / p)) by rw [Int.emod_def]; ring]
      exact (dvd_mul_right _ _).neg_right
    refine ⟨c % p, Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp, fun e => h1 ?_,
      fun e => h2 ?_, ?_⟩
    · have := e.sub hc
      rwa [sub_sub_cancel] at this
    · have := e.add hc
      rwa [show H - (r : ℤ) - c % p + (c % p - c) = H - r - c by ring] at this
    · rwa [T.G_congr hc, T.G_congr (b := c % p + r) (c := c + r)
        (by rwa [add_sub_add_right_eq_sub])]
  -- the current term vanishes at a grid position `a` whose earlier grid terms vanish
  have main : ∀ a, p ∣ a → p ≤ a → (a ≤ N - 2 * p ∨ (a = N - p ∧ (r : ℤ) ≤ H)) →
      x r a = 0 := by
    intro a hpa hpa' hcase
    have hda : d ∣ a := hdp ▸ hpa
    have haN : a ≤ N - p := by omega
    have hja : j + a ≤ N := by omega
    have hjaH : j + a ≤ N + H - r := by omega
    have hk0 : 0 ≤ N + H - r - a - j := by omega
    have hdk' : ¬d ∣ N + H - r - a - j := fun e => hdk (by
      have := (e.add hda).sub hdN
      rwa [show N + H - r - a - j + a - N = H - r - j by ring] at this)
    have hm := T.mixed hr0 hrp.le hreg hx hda hdj hdk' (by omega) (by omega) hj0 (by omega)
      hk0 (by omega) (by ring)
    have hD : diff y r j a = 0 := by
      obtain ⟨c, hc⟩ := hpa
      have hc0 : 0 ≤ c := by
        by_contra h
        have : p * c ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) hp.le
        omega
      have e : ((c.toNat : ℕ) : ℤ) * p = a := by rw [Int.toNat_of_nonneg hc0, mul_comm, ← hc]
      have := T.y_add_mul hyr hdj hdk hj0 c.toNat (by omega) (by omega)
      rw [e] at this
      rw [diff, this, sub_self]
    have hS : ∑ u ∈ Ico 1 r, x u a * diff y (r - u) j (a + u) = 0 := by
      refine sum_eq_zero fun u hu => ?_
      rw [mem_Ico] at hu
      by_cases h : x u a = 0
      · rw [h, zero_mul]
      rcases hcase with hc | ⟨-, hrH⟩
      swap
      · exact absurd (hvan u (by omega) hu.2 (by omega) a) h
      rcases hx u (by omega) hu.2 a h with ⟨-, h1⟩ | ⟨-, h1 | h1⟩
      · have := Int.le_of_dvd (by omega) h1
        omega
      · omega
      · omega
    -- the incoming caps multiply singular steps at earlier grades
    have hcap : ∀ c t : ℤ, (¬d ∣ c) → (0 ≤ t) → (¬d ∣ H - r + (p - c) - 0) →
        (0 < p - c → p - c < r → t + p ≤ N ∧ t + p ≤ N + H - (r - (p - c))) →
        (a = N - p → 0 < p - c → p - c < r → False) → capTerm p q x y r c t = 0 := by
      intro c t _ ht0 hsing hfit hlast
      unfold capTerm
      split_ifs with h
      swap
      · rfl
      obtain ⟨-, h1, h2⟩ := h
      rcases hcase with hc | ⟨ha, -⟩
      swap
      · exact (hlast ha h1 h2).elim
      obtain ⟨hN, hH⟩ := hfit h1 h2
      set u := (p - c).toNat with hu
      have hv : (((r - u : ℕ)) : ℤ) = r - (p - c) := by omega
      have := hy (r - u) (by omega) (by omega) (fun e => hsing (by
        have := e.neg_right
        rwa [hv, show -(r - (p - c) - H) = H - r + (p - c) - 0 by ring] at this)) t ht0 hN
        (by omega) (fun ⟨_, m, hm1, hm2, hm3, _⟩ => by
          have := Int.le_of_dvd hm2 hm1
          omega) (fun ⟨_, m, hm1, hm2, hm3, _⟩ => by
          have := Int.le_of_dvd hm2 hm1
          omega)
      rw [diff, this, sub_self, mul_zero]
    have hlast : ∀ c : ℤ, a = N - p → 0 < p - c → p - c < r → ∀ t, capTerm p q x y r c t = 0 := by
      intro c ha h1 h2 t
      rcases hcase with hc | ⟨-, hrH⟩
      · omega
      unfold capTerm
      split_ifs
      · rw [hvan _ (by omega) (by omega) (by omega), zero_mul]
      · rfl
    have h1 : capTerm p q x y r j (N + H - r - a - j) = 0 := by
      by_cases hl : a = N - p ∧ 0 < p - j ∧ p - j < r
      · exact hlast j hl.1 hl.2.1 hl.2.2 _
      refine hcap j _ hdj hk0 (fun e => hdk' ?_) (fun h1 h2 => by omega)
        (fun a1 a2 a3 => hl ⟨a1, a2, a3⟩)
      have := (e.add hdN).sub (hda.add T.d_dvd)
      convert this using 1
      ring
    have h2 : capTerm p q x y r (N + H - r - a - j) a = 0 := by
      by_cases hl : a = N - p ∧ 0 < p - (N + H - r - a - j) ∧ p - (N + H - r - a - j) < r
      · exact hlast _ hl.1 hl.2.1 hl.2.2 _
      refine hcap _ a hdk' (by omega) (fun e => hdj ?_) (fun h1 h2 => by omega)
        (fun a1 a2 a3 => hl ⟨a1, a2, a3⟩)
      have := (e.sub T.d_dvd).add (hdN.sub hda)
      convert this using 1
      ring
    rw [hD, hS, h1, h2, mul_zero, zero_add, zero_add, add_zero, add_zero] at hm
    exact (mul_eq_zero.1 hm).resolve_right (sub_ne_zero.2 hGj)
  -- the gridding
  have hgrid : XGrid N p d q x r := by
    intro i hi
    have hs := T.x_supp r i hi
    have hdr : ¬d ∣ (r : ℤ) := fun c => by
      have := Int.le_of_dvd (by omega) c
      omega
    -- a nonzero entry at a grid position is the far cap
    have hfar : ∀ a, p ∣ a → x r a ≠ 0 → a = N - p := by
      intro a hpa ha
      have hs := T.x_supp r a ha
      have hpa' : p ≤ a := Int.le_of_dvd (by omega) hpa
      by_contra hne
      have h2p : a ≤ N - 2 * p := by
        have h1 := Int.le_of_dvd (by omega : 0 < N - p - a) ((T.p_dvd_N.sub (dvd_refl p)).sub hpa)
        omega
      exact ha (main a hpa hpa' (Or.inl h2p))
    refine Or.inr ⟨hqp, ?_⟩
    by_cases hdi : d ∣ i
    · exact Or.inr (hfar i (hdp ▸ hdi) hi)
    by_cases hdir : d ∣ i + r
    swap
    · exact absurd (hreg i hdi hdir) hi
    have hpa : p ∣ N - r - i := by
      have := (T.p_dvd_N).sub (hdp ▸ hdir : p ∣ i + r)
      rwa [show N - (i + r) = N - r - i by ring] at this
    have := hfar _ hpa (by rw [T.x_odd]; exact neg_ne_zero.2 hi)
    exact Or.inl (by omega)
  refine ⟨hgrid, fun hrH i => ?_⟩
  have hN : x r (N - p) = 0 :=
    main _ (T.p_dvd_N.sub dvd_rfl) (by omega) (Or.inr ⟨rfl, hrH⟩)
  by_contra hi
  rcases hgrid i hi with ⟨-, h⟩ | ⟨-, h | h⟩
  · have := Int.le_of_dvd (by omega) h
    omega
  · have := T.x_odd r (N - p)
    rw [show N - (r : ℤ) - (N - p) = i by omega, hN, neg_zero] at this
    exact hi this
  · exact hi (h ▸ hN)

/-- The `p`-period of `y^r` on the whole fitted range when `q = d = p` and `r ≠ H`, by the walk
of `eq:singular-walk`. -/
theorem ySingular_anchor (T : TopLists N p d H q G x y) (hqp : q = p) (hdp : d = p) {r : ℕ}
    (hr0 : 0 < r) (hrp : (r : ℤ) < p) (hx : ∀ u, 0 < u → u ≤ r → XGrid N p d q x u)
    (hyr : YRegular N p d H y r)
    (hvan : ∀ u : ℕ, 0 < u → u < r → (u : ℤ) ≤ H → ∀ i, x u i = 0) :
    YSingular N p d H q y r := by
  intro hrH i hi0 hiN hiH _ _
  have hp := T.p_pos
  have hfive := T.five
  have hH0 := T.H_nonneg
  have hHd := T.H_lt
  have hHp : H < p := hdp ▸ hHd
  have hdN : d ∣ N := T.d_dvd.trans T.p_dvd_N
  have hrH' : (r : ℤ) ≠ H := fun e => hrH (by rw [e, sub_self]; exact dvd_zero d)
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
  -- a number strictly between `-p` and `p` which `p` divides is `0`
  have hsmall : ∀ z : ℤ, p ∣ z → -p < z → z < p → z = 0 := by
    rintro z ⟨c, rfl⟩ h1 h2
    have c1 : -1 < c := by
      by_contra h
      have : p * c ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) hp.le
      omega
    have c2 : c < 1 := by
      by_contra h
      have : p * 1 ≤ p * c := mul_le_mul_of_nonneg_left (by omega) hp.le
      omega
    rw [show c = 0 by omega, mul_zero]
  have hoff : ¬p ∣ H - (r : ℤ) := fun c => by
    have := hsmall _ c (by omega) (by omega)
    omega
  -- the three legs of the carrier
  have hxa : ∀ u : ℕ, 0 < u → u ≤ r → ∀ a : ℤ, p ∣ a → a ≠ N - p → x u a = 0 := by
    intro u hu0 hur a hpa hne
    by_contra h
    rcases hx u hu0 hur a h with ⟨-, h1⟩ | ⟨-, h1 | h1⟩
    · have := Int.le_of_dvd (by omega) h1
      omega
    · have := hsmall u (by
        have e : (u : ℤ) = p - a := by omega
        rw [e]
        exact (dvd_refl p).sub hpa) (by omega) (by omega)
      omega
    · exact hne h1
  have hx0 : ∀ z : ℤ, ¬p ∣ z → x 0 z = 0 := fun z hz => by
    by_contra h
    exact hz (T.x_zero z h)
  have hxlag : ∀ u : ℕ, u ≤ r → ∀ z : ℤ, z ≤ 0 → x u z = 0 := fun u hu z hz => by
    by_contra h
    have := (T.x_supp u z h).1
    omega
  have hxk : ∀ u : ℕ, u ≤ r → ∀ z : ℤ, p ∣ z → x u (N + H - r - z) ≠ 0 →
      0 < u ∧ N + H - r - z = p - u := by
    intro u hu z hz h
    have hk : ¬p ∣ N + H - r - z := fun c => hoff (by
      have := (c.add hz).sub T.p_dvd_N
      rwa [show N + H - r - z + z - N = H - r by ring] at this)
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · exact absurd (hx0 _ hk) h
    refine ⟨hu0, ?_⟩
    rcases hx u hu0 hu _ h with ⟨h1, -⟩ | ⟨-, h1 | h1⟩
    · exact absurd (hdp ▸ h1) hk
    · exact h1
    · exact absurd (h1 ▸ T.p_dvd_N.sub dvd_rfl) hk
  set A : ℕ → K := fun i => x 0 (i * p) with hA
  set V : ℕ → K := fun i => if H < r then y H.toNat (i * p) else 0 with hV
  set W : ℕ → K := fun i => y r (i * p) - y r 0 with hW
  set α : K := x (r - H.toNat) (p - ((r : ℤ) - H)) with hα
  have hHn : ((H.toNat : ℕ) : ℤ) = H := Int.toNat_of_nonneg hH0
  have hAodd : ∀ i ≤ M, A (M - i) = -A i := fun i hi => by
    have h1 := T.x_odd 0 (i * p)
    rw [Nat.cast_zero, sub_zero] at h1
    have e : ((M - i : ℕ) : ℤ) * p = N - i * p := by rw [Nat.cast_sub hi, sub_mul, hM]
    simp only [hA, e, h1]
  have hVodd : ∀ i ≤ M, V (M - i) = -V i := fun i hi => by
    simp only [hV]
    split_ifs
    · have h1 := T.y_odd H.toNat (i * p)
      have e : ((M - i : ℕ) : ℤ) * p = N + H - (H.toNat : ℕ) - i * p := by
        rw [Nat.cast_sub hi, sub_mul, hM, hHn]
        ring
      rw [e, h1]
    · rw [neg_zero]
  have hA0 : A 0 = 0 := by
    simp only [hA, Nat.cast_zero, zero_mul]
    exact hxlag 0 (Nat.zero_le r) 0 le_rfl
  have hV0 : V 0 = 0 := by
    simp only [hV, Nat.cast_zero, zero_mul]
    split_ifs
    · by_contra h
      have := (T.y_supp _ _ h).2.1
      omega
    · rfl
  have hA1 : A 1 ≠ 0 := by
    simp only [hA, Nat.cast_one, one_mul, ← hqp]
    exact T.x_zero_lag
  have hW0 : W 0 = 0 := by simp [hW]
  -- the equal-degree system
  have heqV : ∀ i j k : ℕ, i + j + k = M →
      A i * (V j + V k) + A j * (V k + V i) + A k * (V i + V j) = 0 := by
    intro i j k hijk
    by_cases hHr : H < r
    swap
    · simp [hV, hHr]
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
      exact hvan u (Nat.pos_of_ne_zero hu0) (by omega) (by omega) z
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
      simp only [hV, ite_eq_left hHr]
    rw [refl i j k hijk, refl j k i (by omega), refl k i j (by omega)] at h
    have eV : ∀ a : ℕ, y H.toNat ((a : ℤ) * p) = V a := fun a => by simp only [hV, ite_eq_left hHr]
    simp only [eV] at h
    simp only [hA]
    linear_combination h
  -- the grade `r` with two legs on the multiples of `p`
  have split : ∀ i j : ℕ, 0 < i → 0 < j → i + j ≤ M - 1 →
      A i * (W j - W (i + j)) + A j * (W i - W (i + j))
        + (if i + j = M - 1 then (if H < r then α else 0) * (V i + V j) else 0) = 0 := by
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
    rw [sum_add_distrib, sum_add_distrib] at h
    have only0 : ∀ c : ℤ, p ∣ c → c ≠ N - p → 0 < c → ∀ f : ℕ → K,
        ∑ u ∈ range (r + 1), x u c * f u = x 0 c * f 0 := by
      intro c hpc hc _ f
      refine sum_eq_single 0 (fun u hu hu0 => ?_)
        (fun h0 => absurd (mem_range.2 (Nat.succ_pos _)) h0)
      have := mem_range.1 hu
      rw [hxa u (Nat.pos_of_ne_zero hu0) (by omega) c hpc hc, zero_mul]
    rw [only0 a hpa (by omega) (by omega), only0 b hpb (by omega) (by omega)] at h
    simp only [Nat.sub_zero, Nat.cast_zero, add_zero] at h
    have o1 : y r k = -y r (a + b) := by rw [hk', T.y_odd]
    have o2 : y r (k + b) = -y r a := by
      rw [show k + b = N + H - r - a by omega, T.y_odd]
    -- the third leg only carries the last cap
    have hC : ∑ u ∈ range (r + 1), x u k * (y (r - u) a - y (r - u) (a + k + u))
        = if i + j = M - 1 then (if H < r then α else 0) * (V i + V j) else 0 := by
      have hcap : ∀ u ∈ range (r + 1), x u k ≠ 0 →
          i + j = M - 1 ∧ H < r ∧ u = r - H.toNat ∧ k = p - ((r : ℤ) - H) := by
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
        exact ⟨by omega, by omega, by omega, by omega⟩
      split_ifs with h1 h2
      · have hk2 : k = p - ((r : ℤ) - H) := by
          have e : a + b = N - p := by
            rw [← eij, h1, Nat.cast_sub (by omega), sub_mul, hM, Nat.cast_one, one_mul]
          omega
        rw [sum_eq_single (r - H.toNat)]
        · have hru : r - (r - H.toNat) = H.toNat := by omega
          have e1 : a + k + ((r - H.toNat : ℕ) : ℤ) = a + p := by omega
          have e2 : y H.toNat (a + p) = -V j := by
            have e : a + p = N + H - (H.toNat : ℕ) - b := by
              have e' : a + b = N - p := by omega
              omega
            rw [e, T.y_odd]
            simp only [hV, ite_eq_left h2, ← hb]
          have e3 : y H.toNat a = V i := by simp only [hV, ite_eq_left h2, ← ha]
          rw [hru, e1, e2, e3, hk2, sub_neg_eq_add]
        · intro u hu hne
          by_cases hz : x u k = 0
          · rw [hz, zero_mul]
          exact absurd (hcap u hu hz).2.2.1 hne
        · intro hn
          exact absurd (mem_range.2 (by omega)) hn
      · rw [zero_mul]
        refine sum_eq_zero fun u hu => ?_
        by_cases hz : x u k = 0
        · rw [hz, zero_mul]
        exact absurd (hcap u hu hz).2.1 h2
      · refine sum_eq_zero fun u hu => ?_
        by_cases hz : x u k = 0
        · rw [hz, zero_mul]
        exact absurd (hcap u hu hz).1 h1
    rw [hC, o1, o2] at h
    have ea : x 0 a = A i := rfl
    have eb : x 0 b = A j := rfl
    have w1 : W i = y r a - y r 0 := rfl
    have w2 : W j = y r b - y r 0 := rfl
    have w3 : W (i + j) = y r (a + b) - y r 0 := by simp only [hW, eij]
    rw [ea, eb, show b + a = a + b by ring] at h
    rw [w1, w2, w3]
    linear_combination h
  -- the zero leg
  have zeroleg : ∀ i : ℕ, 0 < i → i < M - 1 → A i * W i = 0 := by
    intro i hi hiM
    obtain ⟨hai, -⟩ := hmul i hi (by omega)
    obtain ⟨-, hai'⟩ := hmul (i + 1) (by omega) (by omega)
    push_cast at hai'
    rw [add_mul, one_mul] at hai'
    set a : ℤ := i * p with ha
    have hpa : p ∣ a := Dvd.intro_left _ rfl
    set k : ℤ := N + H - r - a with hk
    have h := T.full_sum r hrp.le a 0 k (by omega) (by omega) le_rfl (by omega) (by omega)
      (by omega) (by omega)
    rw [sum_eq_single 0, Nat.sub_zero] at h
    · have hk0 : x 0 k = 0 := by
        by_contra hz
        exact absurd (hxk 0 (Nat.zero_le r) a hpa hz).1 (lt_irrefl 0)
      rw [hxlag 0 (Nat.zero_le r) 0 le_rfl, hk0, zero_mul, zero_mul, add_zero, add_zero,
        Nat.cast_zero, add_zero, zero_add] at h
      have e : x 0 a = A i := rfl
      have w : W i = y r a - y r 0 := rfl
      rw [e] at h
      rw [w]
      linear_combination -h
    · intro u hu hu0
      have hur : u ≤ r := by
        have := mem_range.1 hu
        omega
      have hxk0 : x u k = 0 := by
        by_contra hz
        obtain ⟨hu1, h1⟩ := hxk u hur a hpa hz
        have h2 : p ∣ H - r + u := by
          have e : H - (r : ℤ) + u = a - N + p := by omega
          rw [e]
          exact (hpa.sub T.p_dvd_N).add dvd_rfl
        have h3 := hsmall _ h2 (by omega) (by omega)
        omega
      rw [hxa u (Nat.pos_of_ne_zero hu0) hur a hpa (by omega), hxlag u hur 0 le_rfl, hxk0]
      ring
    · exact fun h0 => absurd (mem_range.2 (Nat.succ_pos _)) h0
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
      · rw [← hqp]
        exact T.x_norm u (Nat.pos_of_ne_zero hu0) (by omega)
      · by_contra hc
        obtain ⟨-, h1⟩ := hxk u hur p dvd_rfl hc
        omega
    rw [sum_eq_single 0 (fun u hu hu0 => by
        obtain ⟨z1, z2, z3⟩ := hz u hu hu0
        rw [z1, z2, z3]
        ring)
      (fun h0 => absurd (mem_range.2 (Nat.succ_pos _)) h0), Nat.sub_zero] at h
    have hk0 : x 0 (N + H - r - p) = 0 := by
      by_contra hc
      exact absurd (hxk 0 (Nat.zero_le r) p dvd_rfl hc).1 (lt_irrefl 0)
    rw [hxlag 0 (Nat.zero_le r) 0 le_rfl, hk0, zero_mul, zero_mul, add_zero, zero_add,
      Nat.cast_zero, add_zero] at h
    have hlag : x 0 p ≠ 0 := by
      rw [← hqp]
      exact T.x_zero_lag
    have h1 := (mul_eq_zero.1 h).resolve_left hlag
    have o1 : y r (N + H - r - p) = -y r p := T.y_odd r p
    have o2 : y r (N + H - r - p + p) = -y r 0 := by
      rw [show N + H - (r : ℤ) - p + p = N + H - r - 0 by ring, T.y_odd]
    rw [o1, o2] at h1
    simp only [hW, Nat.cast_one, one_mul]
    linear_combination -h1
  -- the walk
  have hWz : ∀ i ≤ M - 1, W i = 0 := by
    refine SkewExistenceAyb.singular_walk (by omega) A V W (if H < r then α else 0) hAodd hVodd
      hA0 hV0 hA1 heqV hW0 hW1 fun i j hi hj hij => ?_
    have h := split i j hi hj hij
    have zi := zeroleg i hi (by omega)
    have zj := zeroleg j hj (by omega)
    linear_combination h + zi + zj
  -- the class `d ℤ`
  have hzero : ∀ i, p ∣ i → 0 ≤ i → i + p ≤ N → i + p ≤ N + H - r → y r (i + p) = y r i := by
    rintro i ⟨c, hc⟩ hi0 hiN hiH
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
  -- the three kinds of classes
  by_cases hdi : d ∣ i
  · exact hzero i (hdp ▸ hdi) hi0 hiN hiH
  by_cases hdi' : d ∣ H - r - i
  swap
  · exact hyr i hdi hdi' hi0 hiN hiH
  have hge : H - r ≤ i := by
    by_contra h
    have := Int.le_of_dvd (by omega) hdi'
    omega
  have h := hzero (N + H - r - i - p) (by
    have := ((hdp ▸ hdi' : p ∣ H - r - i).add T.p_dvd_N).sub dvd_rfl
    rwa [show H - r - i + N - p = N + H - r - i - p by ring] at this) (by omega) (by omega)
    (by omega)
  rw [show N + H - (r : ℤ) - i - p + p = N + H - r - i by ring, T.y_odd,
    show N + H - (r : ℤ) - i - p = N + H - r - (i + p) by ring, T.y_odd, neg_inj] at h
  exact h.symm

/-- **The regular induction when `q = d = p`**, with the vanishing of the whole of `x^r` at the
grades `r ≤ H`. -/
theorem anchor_induction (T : TopLists N p d H q G x y) (hqp : q = p) (hdp : d = p) :
    ∀ r : ℕ, 0 < r → (r : ℤ) < p →
      XRegular d x r ∧ YRegular N p d H y r ∧ XGrid N p d q x r ∧ YSingular N p d H q y r ∧
        ((r : ℤ) ≤ H → ∀ i, x r i = 0) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr0 hrp
    have IH : ∀ u, 0 < u → u < r → XRegular d x u ∧ YRegular N p d H y u ∧ XGrid N p d q x u ∧
        YSingular N p d H q y u ∧ ((u : ℤ) ≤ H → ∀ i, x u i = 0) :=
      fun u hu0 hur => ih u hur hu0 (by omega)
    have hx : ∀ u, 0 < u → u < r → XGrid N p d q x u := fun u h0 h => (IH u h0 h).2.2.1
    have hy : ∀ u, 0 < u → u < r → YSingular N p d H q y u := fun u h0 h => (IH u h0 h).2.2.2.1
    have hyr : ∀ u, 0 < u → u < r → YRegular N p d H y u := fun u h0 h => (IH u h0 h).2.1
    have hvan : ∀ u : ℕ, 0 < u → u < r → (u : ℤ) ≤ H → ∀ i, x u i = 0 :=
      fun u h0 h => (IH u h0 h).2.2.2.2
    have h1 : XRegular d x r := T.xRegular hr0 hrp.le hyr hx
    have h2 : YRegular N p d H y r := fun j hj1 hj2 hj0 hjN hjH => by
      have := T.yRegular_lag hr0 hrp h1 hx hy hj1 hj2 hj0 (hqp.symm ▸ hjN) (hqp.symm ▸ hjH)
      rwa [hqp] at this
    obtain ⟨h3, h4⟩ := T.xGrid_anchor hqp hdp hr0 hrp h1 hx hy h2 hvan
    refine ⟨h1, h2, h3, T.ySingular_anchor hqp hdp hr0 hrp (fun u h0 h => ?_) h2 hvan, h4⟩
    rcases lt_or_eq_of_le h with h | rfl
    · exact hx u h0 h
    · exact h3

/-- **The regular induction when `d = p`**, for every `q`. -/
theorem regular_induction_of_period (T : TopLists N p d H q G x y) (hdp : d = p) :
    ∀ r : ℕ, 0 < r → (r : ℤ) < p →
      XRegular d x r ∧ YRegular N p d H y r ∧ XGrid N p d q x r ∧ YSingular N p d H q y r := by
  intro r hr0 hrp
  by_cases hqp : q = p
  · obtain ⟨h1, h2, h3, h4, -⟩ := T.anchor_induction hqp hdp r hr0 hrp
    exact ⟨h1, h2, h3, h4⟩
  · exact T.later_induction hqp r hr0 hrp

end TopLists

end SkewExistenceAyb.Top
