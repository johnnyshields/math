/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Top.Singular
import SkewExistenceAyb.Boundary.TopPure

/-!
# The empty principal square

Formalizes `shields-2026-skew-existence-ayb.tex`, the first alternative of `sec:top` (`q = p` and
no principal entry of cost below `p`), `subsec:physical-growth`, «the empty principal square».

* `CaseA`: the alternative.
* `TopLists.cap_only`: only the cap pair survives below `p`.
* `TopLists.caseA_period`: `alpha_r = 0` for `r ≤ H`, and the `p`-period of every `y^r`, off
  `p ℤ` when `r = H`.

**Differs from the paper's route.**  Below `H` the multiples of `p` are compared by the walk of
`eq:singular-walk` with no extra term, instead of `eq:full-ages`.
-/

namespace SkewExistenceAyb.Top

open Function Finset

variable {K : Type*} [Field K] [CharZero K] {N p d H q : ℤ} {G : ℤ → K} {x y : ℕ → ℤ → K}

/-- The first alternative: the lag is `p` and the principal square is empty below `p`. -/
def CaseA (x : ℕ → ℤ → K) (N p q : ℤ) : Prop :=
  q = p ∧ ∀ (u : ℕ) (i : ℤ), 0 < u → (u : ℤ) < p → p ≤ i → i + u ≤ N - p → x u i = 0

namespace TopLists

/-- **Only the cap pair survives** below `p`. -/
theorem cap_only (T : TopLists N p d H q G x y) (hA : CaseA x N p q) {r : ℕ} (hr0 : 0 < r)
    (hrp : (r : ℤ) < p) {i : ℤ} (hi : x r i ≠ 0) : i = p - r ∨ i = N - p := by
  have hp := T.p_pos
  have hfive := T.five
  have hq := hA.1
  have hs := T.x_supp r i hi
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = p - 1 := ⟨(p - 1).toNat, by omega⟩
  have rows := T.prefix_rows hq c (by omega) fun u j hu0 huc hpj hju =>
    hA.2 u j hu0 (by omega) hpj hju
  by_contra h
  have h1 : i ≠ p - r := fun e => h (Or.inl e)
  have h2 : i ≠ N - p := fun e => h (Or.inr e)
  by_cases hip : p ≤ i
  · -- principal, or a row just below the square
    by_cases h3 : i + r ≤ N - p
    · exact hi (hA.2 r i hr0 hrp hip h3)
    · have := rows r (N - p - i) (by omega) (by omega)
      rw [show N - p - (N - p - i) = i by ring] at this
      exact hi this
  · have := rows r (r + i - p) (by omega) (by omega)
    rw [show N - p - (r + i - p) = N - r - i by ring, T.x_odd, neg_eq_zero] at this
    exact hi this

/-- The claims of the first alternative at a grade. -/
private def Claim (y : ℕ → ℤ → K) (x : ℕ → ℤ → K) (N p H : ℤ) (r : ℕ) : Prop :=
  (∀ j : ℤ, ((r : ℤ) = H → ¬p ∣ j) → 0 ≤ j → j + p ≤ N → j + p ≤ N + H - r →
      y r (j + p) = y r j) ∧ ((r : ℤ) ≤ H → x r (p - r) = 0)

/-- **The periods of the first alternative.**  At every grade `0 < r < p` the list `y^r` has
period `p` on its whole fitted range (off `p ℤ` when `r = H`), and the cap entry vanishes when
`r ≤ H`. -/
theorem caseA_period (T : TopLists N p d H q G x y) (hA : CaseA x N p q) :
    ∀ r : ℕ, 0 < r → (r : ℤ) < p →
      (∀ j : ℤ, ((r : ℤ) = H → ¬p ∣ j) → 0 ≤ j → j + p ≤ N → j + p ≤ N + H - r →
        y r (j + p) = y r j) ∧ ((r : ℤ) ≤ H → x r (p - r) = 0) := by
  have hp := T.p_pos
  have hd := T.d_pos
  have hH0 := T.H_nonneg
  have hHd := T.H_lt
  have hfive := T.five
  have hq := hA.1
  have hdp : d ≤ p := Int.le_of_dvd hp T.d_dvd
  have hHp : H < p := by omega
  have hHn : ((H.toNat : ℕ) : ℤ) = H := Int.toNat_of_nonneg hH0
  have hdN : d ∣ N := T.d_dvd.trans T.p_dvd_N
  have hdpd := T.d_dvd
  have hlag : x 0 p ≠ 0 := by
    rw [← hq]
    exact T.x_zero_lag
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
  have hx0 : ∀ z : ℤ, ¬p ∣ z → x 0 z = 0 := fun z hz => by
    by_contra h
    exact hz (T.x_zero z h)
  have hxlag : ∀ u : ℕ, (u : ℤ) < p → ∀ z : ℤ, z ≤ 0 → x u z = 0 := fun u hu z hz => by
    by_contra h
    have := (T.x_supp u z h).1
    omega
  -- the initial list on the multiples of `p`
  have hG : ∀ i : ℤ, p ∣ i → G i = 0 := fun i hi => by
    rw [T.G_congr (c := 0) (by rw [sub_zero]; exact hdpd.trans hi)]
    exact T.G_blank 0 le_rfl hH0
  have hy0p : 0 < H → ∀ i : ℤ, p ∣ i → y 0 i = 0 := fun hH i hi =>
    T.y_zero_grid hH (Or.inl (hdpd.trans hi))
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr0 hrp
    have IH : ∀ u, 0 < u → u < r → Claim y x N p H u := fun u h0 h => ih u h h0 (by omega)
    have hcapsupp : ∀ u : ℕ, 0 < u → (u : ℤ) < p → ∀ z, x u z ≠ 0 → z = p - u ∨ z = N - p :=
      fun u h0 h z hz => T.cap_only hA h0 h hz
    -- earlier costs through `H` are empty
    have hvan : ∀ u : ℕ, 0 < u → u < r → (u : ℤ) ≤ H → ∀ z, x u z = 0 := by
      intro u h0 h hH z
      have ha := (IH u h0 h).2 hH
      by_contra hz
      rcases hcapsupp u h0 (by omega) z hz with e | e
      · exact hz (e ▸ ha)
      · have := T.x_odd u (p - u)
        rw [show N - (u : ℤ) - (p - u) = N - p by ring, ha, neg_zero] at this
        exact hz (e ▸ this)
    -- the classes private modulo `p`
    have regular : ∀ j : ℤ, ¬p ∣ j → ¬p ∣ H - r - j → 0 ≤ j → j + p ≤ N → j + p ≤ N + H - r →
        y r (j + p) = y r j := by
      intro j hj1 hj2 hj0 hjN hjH
      set k : ℤ := N + H - r - p - j with hk
      have h := T.full_sum r hrp.le p j k hp.le (by omega) hj0 (by omega) (by omega) (by omega)
        (by omega)
      rw [sum_add_distrib, sum_add_distrib] at h
      -- the step from `p` at an earlier grade
      have hstep : ∀ u : ℕ, 0 < u → u ≤ r → (H ≠ 0 ∨ u ≠ r) → (r : ℤ) - u ≠ H →
          y (r - u) p - y (r - u) (p + p) = 0 := by
        intro u h0 hur hne hvH
        have hv : (((r - u : ℕ)) : ℤ) = r - u := by omega
        rcases lt_or_eq_of_le hur with h1 | h1
        · have := (IH (r - u) (by omega) (by omega)).1 p (fun e => absurd e (by omega)) hp.le
            (by omega) (by omega)
          rw [this, sub_self]
        · subst h1
          have hH : 0 < H := lt_of_le_of_ne hH0 fun e => by
            rcases hne with h | h
            · exact h e.symm
            · exact h rfl
          rw [Nat.sub_self, hy0p hH p dvd_rfl, hy0p hH _ (dvd_add dvd_rfl dvd_rfl), sub_zero]
      have h1 : ∑ u ∈ range (r + 1), x u p * (y (r - u) j - y (r - u) (j + p + u))
          = x 0 p * (y r j - y r (j + p)) := by
        rw [sum_eq_single 0, Nat.sub_zero, Nat.cast_zero, add_zero]
        · intro u hu hu0
          have := mem_range.1 hu
          rw [← hq, T.x_norm u (Nat.pos_of_ne_zero hu0) (by omega), zero_mul]
        · exact fun c => absurd (mem_range.2 (Nat.succ_pos _)) c
      have h2 : ∑ u ∈ range (r + 1), x u j * (y (r - u) k - y (r - u) (k + j + u)) = 0 := by
        refine sum_eq_zero fun u hu => ?_
        have hur : u ≤ r := by
          have := mem_range.1 hu
          omega
        by_cases hxu : x u j = 0
        · rw [hxu, zero_mul]
        rcases Nat.eq_zero_or_pos u with rfl | hu0
        · exact absurd (hx0 j hj1) hxu
        rcases hcapsupp u hu0 (by omega) j hxu with e | e
        swap
        · exact absurd (e ▸ T.p_dvd_N.sub dvd_rfl) hj1
        have hv : (((r - u : ℕ)) : ℤ) = r - u := by omega
        have hvH : (r : ℤ) - u ≠ H := fun c => hj2 (by
          rw [show H - (r : ℤ) - j = -p by omega]
          exact dvd_neg.2 dvd_rfl)
        have e1 : y (r - u) k = -y (r - u) (p + p) := by
          rw [show k = N + H - (r - u : ℕ) - (p + p) by omega, T.y_odd]
        have e2 : y (r - u) (k + j + u) = -y (r - u) p := by
          rw [show k + j + u = N + H - (r - u : ℕ) - p by omega, T.y_odd]
        have := hstep u hu0 hur (by
          by_cases hH : H = 0
          · refine Or.inr fun c => hj2 ?_
            rw [show H - (r : ℤ) - j = -p by omega]
            exact dvd_neg.2 dvd_rfl
          · exact Or.inl hH) hvH
        refine mul_eq_zero_of_right _ ?_
        rw [e1, e2]
        linear_combination this
      have h3 : ∑ u ∈ range (r + 1), x u k * (y (r - u) p - y (r - u) (p + k + u)) = 0 := by
        refine sum_eq_zero fun u hu => ?_
        have hur : u ≤ r := by
          have := mem_range.1 hu
          omega
        have hk' : ¬p ∣ k := fun c => hj2 (by
          have := (c.sub T.p_dvd_N).add (dvd_refl p)
          rwa [show k - N + p = H - r - j by omega] at this)
        by_cases hxu : x u k = 0
        · rw [hxu, zero_mul]
        rcases Nat.eq_zero_or_pos u with rfl | hu0
        · exact absurd (hx0 k hk') hxu
        rcases hcapsupp u hu0 (by omega) k hxu with e | e
        swap
        · exact absurd (e ▸ T.p_dvd_N.sub dvd_rfl) hk'
        have hvH : (r : ℤ) - u ≠ H := fun c => hj1 (by
          have e' : j = N - p - p := by omega
          rw [e']
          exact (T.p_dvd_N.sub dvd_rfl).sub dvd_rfl)
        have := hstep u hu0 hur (by
          by_cases hH : H = 0
          · refine Or.inr fun c => hj1 ?_
            have e' : j = N - p - p := by omega
            rw [e']
            exact (T.p_dvd_N.sub dvd_rfl).sub dvd_rfl
          · exact Or.inl hH) hvH
        refine mul_eq_zero_of_right _ ?_
        rw [show p + k + (u : ℤ) = p + p by omega]
        exact this
      rw [h1, h2, h3, add_zero, add_zero] at h
      exact (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hlag)).symm
    -- the cap entry through `H`
    have cap : (r : ℤ) ≤ H → x r (p - r) = 0 := by
      intro hrH
      have hdr : ¬d ∣ (r : ℤ) := fun c => by
        have := Int.le_of_dvd (by omega) c
        omega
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
      have hj' : 0 < j := by
        rcases eq_or_lt_of_le hj0 with e | e
        · exact absurd (e ▸ dvd_zero d) hdj
        · exact e
      have hpj : ¬p ∣ j := fun c => hdj (hdpd.trans c)
      have hpk : ¬p ∣ H - r - j := fun c => hdk (hdpd.trans c)
      set k : ℤ := p + H - r - j with hk
      have h := T.full_sum r hrp.le (N - p) j k (by omega) (by omega) hj0 (by omega) (by omega)
        (by omega) (by omega)
      -- the initial list off the multiples of `p`
      have hy0 : ∀ i, 0 ≤ i → i ≤ N → ¬p ∣ i → y 0 i = -G i := fun i h0 h1 h2 =>
        T.y_zero i h0 h1 fun _ => h2
      have h0 : y r j - y r (j + (N - p)) = 0 := by
        obtain ⟨c, hc⟩ := T.p_dvd_N.sub (dvd_refl p)
        have hc0 : 0 ≤ c := by
          by_contra h
          have : p * c ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) hp.le
          omega
        have key : ∀ n : ℕ, (n : ℤ) ≤ c → y r (j + n * p) = y r j := by
          intro n
          induction n with
          | zero => simp
          | succ n ih' =>
            intro hn
            have hnc : p * ((n : ℤ) + 1) ≤ p * c :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hp.le
            rw [mul_add, mul_one, mul_comm p (n : ℤ)] at hnc
            have hn0 : 0 ≤ (n : ℤ) * p := by positivity
            have hpn : p ∣ (n : ℤ) * p := dvd_mul_left p n
            rw [show j + ((n + 1 : ℕ) : ℤ) * p = j + n * p + p by push_cast; ring,
              regular (j + n * p) (fun e => hpj ((dvd_add_left hpn).1 e)) (fun e => hpk (by
                have := e.add hpn
                rwa [show H - (r : ℤ) - (j + n * p) + n * p = H - r - j by ring] at this))
              (by omega) (by omega) (by omega)]
            exact ih' (by push_cast at hn; omega)
        have := key c.toNat (by omega)
        rw [Int.toNat_of_nonneg hc0, mul_comm, ← hc] at this
        rw [this, sub_self]
      have zero : ∀ u ∈ range (r + 1), u ≠ 0 → u ≠ r →
          x u (N - p) * (y (r - u) j - y (r - u) (j + (N - p) + u))
            + x u j * (y (r - u) k - y (r - u) (k + j + u))
            + x u k * (y (r - u) (N - p) - y (r - u) (N - p + k + u)) = 0 := by
        intro u hu hu0 hur
        have := mem_range.1 hu
        have z := hvan u (Nat.pos_of_ne_zero hu0) (by omega) (by omega)
        rw [z, z, z]
        ring
      have hrr : r ≠ 0 := by omega
      rw [← sum_erase_add _ _ (mem_range.2 (Nat.lt_succ_self r)),
        sum_eq_single_of_mem 0 (mem_erase.2 ⟨Ne.symm hrr, mem_range.2 (Nat.succ_pos _)⟩)
          (fun u hu hu0 => zero u (mem_erase.1 hu).2 hu0 (mem_erase.1 hu).1)] at h
      simp only [Nat.sub_zero, Nat.cast_zero, add_zero, Nat.sub_self] at h
      -- the initial grade
      have hx0k : x 0 k = 0 := by
        refine hx0 k fun c => ?_
        have h1 := hsmall (k - p) (c.sub dvd_rfl) (by omega) (by omega)
        exact hdk (by
          rw [show H - (r : ℤ) - j = 0 by omega]
          exact dvd_zero d)
      rw [h0, hx0 j hpj, hx0k, mul_zero, zero_mul, zero_mul, zero_add, zero_add, zero_add] at h
      -- the two caps on the small legs face the blank levels
      have e1 : x r j * (y 0 k - y 0 (k + j + r)) = 0 := by
        by_cases hxr : x r j = 0
        · rw [hxr, zero_mul]
        rcases hcapsupp r hr0 hrp j hxr with e | e
        swap
        · exact absurd (e ▸ T.p_dvd_N.sub dvd_rfl) hpj
        have hH : 0 < H := by omega
        rw [T.y_zero_grid hH (Or.inr (by
            rw [show k - H = 0 by omega]
            exact dvd_zero d)),
          T.y_zero_grid hH (Or.inr (by
            rw [show k + j + r - H = p by omega]
            exact hdpd)), sub_zero, mul_zero]
      have e2 : x r k * (y 0 (N - p) - y 0 (N - p + k + r)) = 0 := by
        have hH : 0 < H := by omega
        rw [hy0p hH _ (T.p_dvd_N.sub dvd_rfl)]
        by_cases hxr : x r k = 0
        · rw [hxr, zero_mul]
        rcases hcapsupp r hr0 hrp k hxr with e | e
        swap
        · omega
        rw [show N - p + k + (r : ℤ) = N by omega, hy0p hH N T.p_dvd_N, sub_zero, mul_zero]
      have e3 : y 0 j - y 0 (j + (N - p) + r) = G (j + r) - G j := by
        have a1 : y 0 j = -G j := hy0 j hj0 (by omega) hpj
        have a2 : y 0 (j + (N - p) + r) = -G (j + r) := by
          have hcongr : G (j + (N - p) + r) = G (j + r) := T.G_congr (by
            rw [show j + (N - p) + (r : ℤ) - (j + r) = N - p by ring]
            exact hdN.sub hdpd)
          by_cases hN : j + (N - p) + r ≤ N
          · rw [T.y_zero _ (by omega) hN, hcongr]
            intro hH
            omega
          have : y 0 (j + (N - p) + r) = 0 := by
            by_contra h
            have := (T.y_supp _ _ h).2.2.1
            omega
          rw [this, ← hcongr, T.G_congr (b := j + (N - p) + r) (c := j + r - p) (by
              rw [show j + (N - p) + (r : ℤ) - (j + r - p) = N by ring]
              exact hdN),
            T.G_blank _ (by omega) (by omega), neg_zero]
        rw [a1, a2]
        ring
      rw [e1, e2, e3, add_zero, add_zero] at h
      have h1 := (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hGj)
      have h2 := T.x_odd r (p - r)
      rw [show N - (r : ℤ) - (p - r) = N - p by ring, h1, eq_comm, neg_eq_zero] at h2
      exact h2
    refine ⟨fun j hjH hj0 hjN hjH' => ?_, cap⟩
    by_cases hrH : (r : ℤ) = H
    · have hpj := hjH hrH
      exact regular j hpj (by
        rw [show H - (r : ℤ) - j = -j by omega]
        exact fun c => hpj (dvd_neg.1 c)) hj0 hjN hjH'
    -- the multiples of `p`, by the walk
    have zero : ∀ i, p ∣ i → 0 ≤ i → i + p ≤ N → i + p ≤ N + H - r → y r (i + p) = y r i := by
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
      set A : ℕ → K := fun i => x 0 (i * p) with hAd
      set V : ℕ → K := fun i => if H < r then y H.toNat (i * p) else 0 with hV
      set W : ℕ → K := fun i => y r (i * p) - y r 0 with hW
      set α : K := if H < r then x (r - H.toNat) (p - ((r : ℤ) - H)) else 0 with hα
      have hAodd : ∀ i ≤ M, A (M - i) = -A i := fun i hi => by
        have h1 := T.x_odd 0 (i * p)
        rw [Nat.cast_zero, sub_zero] at h1
        have e : ((M - i : ℕ) : ℤ) * p = N - i * p := by rw [Nat.cast_sub hi, sub_mul, hM]
        simp only [hAd, e, h1]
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
        simp only [hAd, Nat.cast_zero, zero_mul]
        exact hxlag 0 hp 0 le_rfl
      have hV0 : V 0 = 0 := by
        simp only [hV, Nat.cast_zero, zero_mul]
        split_ifs
        · by_contra h
          have := (T.y_supp _ _ h).2.1
          omega
        · rfl
      have hA1 : A 1 ≠ 0 := by simpa [hAd] using hlag
      have hW0 : W 0 = 0 := by simp [hW]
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
        have hj0' : 0 ≤ (j : ℤ) * p := by positivity
        have hk0 : 0 ≤ (k : ℤ) * p := by positivity
        have h := T.full_sum H.toNat (by omega) (i * p) (j * p) (k * p) hi0 (by omega) hj0'
          (by omega) hk0 (by omega) (by omega)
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
        have eV : ∀ a : ℕ, y H.toNat ((a : ℤ) * p) = V a := fun a => by
          simp only [hV, ite_eq_left hHr]
        simp only [eV] at h
        simp only [hAd]
        linear_combination h
      -- `eq:full-sum` with two legs on the multiples of `p`
      have legs : ∀ i j : ℕ, 0 < i → i ≤ M - 2 → i + j ≤ M - 1 →
          x 0 (i * p) * (y r (j * p) - y r (j * p + i * p))
            + x 0 (j * p) * (y r (N + H - r - i * p - j * p)
                - y r (N + H - r - i * p - j * p + j * p))
            + (if i + j = M - 1 then α * (V i + V j) else 0) = 0 := by
        intro i j hi hiM hij
        obtain ⟨hai, haN⟩ := hmul i hi (by omega)
        set a : ℤ := i * p with ha
        set b : ℤ := j * p with hb
        have hpa : p ∣ a := dvd_mul_left p i
        have hpb : p ∣ b := dvd_mul_left p j
        have hb0 : 0 ≤ b := by positivity
        have haij : a + b ≤ N - p := by
          have := (hmul (i + j) (by omega) (by omega)).2
          push_cast at this
          rwa [add_mul] at this
        have ha2 : a ≤ N - 2 * p := by
          have h3 : ((i : ℤ) + 2) * p ≤ M * p := mul_le_mul_of_nonneg_right (by omega) hp.le
          rw [add_mul] at h3
          omega
        set k : ℤ := N + H - r - a - b with hk
        have h := T.full_sum r hrp.le a b k (by omega) (by omega) hb0 (by omega) (by omega)
          (by omega) (by omega)
        rw [sum_add_distrib, sum_add_distrib] at h
        have only0 : ∀ z : ℤ, p ∣ z → z ≤ N - 2 * p → ∀ f : ℕ → K,
            ∑ u ∈ range (r + 1), x u z * f u = x 0 z * f 0 := by
          intro z hz hzN f
          refine sum_eq_single 0 (fun u hu hu0 => ?_)
            (fun h0 => absurd (mem_range.2 (Nat.succ_pos _)) h0)
          have := mem_range.1 hu
          refine mul_eq_zero_of_left (by_contra fun hx => ?_) _
          rcases hcapsupp u (Nat.pos_of_ne_zero hu0) (by omega) z hx with e | e
          · have := hsmall u (by
              have e' : (u : ℤ) = p - z := by omega
              rw [e']
              exact (dvd_refl p).sub hz) (by omega) (by omega)
            omega
          · omega
        have hB : ∑ u ∈ range (r + 1), x u b * (y (r - u) k - y (r - u) (k + b + u))
            = x 0 b * (y r k - y r (k + b)) := by
          by_cases hj : j = 0
          · have hbz : b = 0 := by rw [hb, hj, Nat.cast_zero, zero_mul]
            rw [hbz, sum_eq_single 0, Nat.sub_zero, Nat.cast_zero, add_zero]
            · intro u hu _
              have := mem_range.1 hu
              rw [hxlag u (by omega) 0 le_rfl, zero_mul]
            · exact fun h0 => absurd (mem_range.2 (Nat.succ_pos _)) h0
          have h2 : b ≤ N - 2 * p := by
            have h3 : ((j : ℤ) + 2) * p ≤ M * p := mul_le_mul_of_nonneg_right (by omega) hp.le
            rw [add_mul] at h3
            omega
          rw [only0 b hpb h2, Nat.sub_zero, Nat.cast_zero, add_zero]
        rw [only0 a hpa ha2, hB] at h
        simp only [Nat.sub_zero, Nat.cast_zero, add_zero] at h
        have hkp : ¬p ∣ k := fun c => hrH (by
          have h1 := hsmall ((r : ℤ) - H) (by
            have := ((T.p_dvd_N.sub hpa).sub hpb).sub c
            rwa [show N - a - b - k = r - H by omega] at this) (by omega) (by omega)
          omega)
        have hC : ∑ u ∈ range (r + 1), x u k * (y (r - u) a - y (r - u) (a + k + u))
            = if i + j = M - 1 then α * (V i + V j) else 0 := by
          have hcap : ∀ u ∈ range (r + 1), x u k ≠ 0 →
              i + j = M - 1 ∧ H < r ∧ u = r - H.toNat ∧ k = p - ((r : ℤ) - H) := by
            intro u hu hne
            have hur : u ≤ r := by
              have := mem_range.1 hu
              omega
            rcases Nat.eq_zero_or_pos u with rfl | hu0
            · exact absurd (hx0 k hkp) hne
            rcases hcapsupp u hu0 (by omega) k hne with e | e
            swap
            · exact absurd (e ▸ T.p_dvd_N.sub dvd_rfl) hkp
            have h2 : p ∣ H - r + u := by
              have e' : H - (r : ℤ) + u = a + b - N + p := by omega
              rw [e']
              exact ((hpa.add hpb).sub T.p_dvd_N).add dvd_rfl
            have h3 := hsmall _ h2 (by omega) (by omega)
            have hsum : (i : ℤ) + j = M - 1 := by
              have e' : ((i : ℤ) + j) * p = (M - 1) * p := by
                rw [add_mul, sub_mul, one_mul, hM, ← ha, ← hb]
                omega
              exact mul_right_cancel₀ hp.ne' e'
            exact ⟨by omega, by omega, by omega, by omega⟩
          split_ifs with h1
          swap
          · refine sum_eq_zero fun u hu => ?_
            by_cases hz : x u k = 0
            · rw [hz, zero_mul]
            exact absurd (hcap u hu hz).1 h1
          by_cases h2 : H < r
          swap
          · rw [hα, ite_eq_right h2, zero_mul]
            refine sum_eq_zero fun u hu => ?_
            by_cases hz : x u k = 0
            · rw [hz, zero_mul]
            exact absurd (hcap u hu hz).2.1 h2
          have eab : a + b = N - p := by
            have e' : (i : ℤ) + j = M - 1 := by omega
            rw [ha, hb, ← add_mul, e', sub_mul, one_mul, hM]
          have hk2 : k = p - ((r : ℤ) - H) := by omega
          rw [sum_eq_single (r - H.toNat)]
          · have hru : r - (r - H.toNat) = H.toNat := by omega
            have e1 : a + k + ((r - H.toNat : ℕ) : ℤ) = a + p := by omega
            have e2 : y H.toNat (a + p) = -V j := by
              have e : a + p = N + H - (H.toNat : ℕ) - b := by omega
              rw [e, T.y_odd]
              simp only [hV, ite_eq_left h2, ← hb]
            have e3 : y H.toNat a = V i := by simp only [hV, ite_eq_left h2, ← ha]
            rw [hru, e1, e2, e3, hk2, sub_neg_eq_add, hα, ite_eq_left h2]
          · intro u hu hne
            by_cases hz : x u k = 0
            · rw [hz, zero_mul]
            exact absurd (hcap u hu hz).2.2.1 hne
          · intro hn
            exact absurd (mem_range.2 (by omega)) hn
        rw [hC] at h
        exact h
      have zeroleg : ∀ i : ℕ, 0 < i → i ≤ M - 2 → A i * W i = 0 := by
        intro i hi hiM
        have h := legs i 0 hi hiM (by omega)
        rw [ite_eq_right (by omega), add_zero] at h
        simp only [Nat.cast_zero, zero_mul, zero_add] at h
        rw [hxlag 0 hp 0 le_rfl, zero_mul, add_zero] at h
        change x 0 (i * p) * (y r (i * p) - y r 0) = 0
        linear_combination -h
      have split : ∀ i j : ℕ, 0 < i → 0 < j → i + j ≤ M - 1 →
          (A i + A j) * (W i + W j - W (i + j))
            + (if i + j = M - 1 then α * (V i + V j) else 0) = 0 := by
        intro i j hi hj hij
        have h := legs i j hi (by omega) hij
        have zi := zeroleg i hi (by omega)
        have zj := zeroleg j hj (by omega)
        have eij : ((i + j : ℕ) : ℤ) * p = (i : ℤ) * p + j * p := by
          push_cast
          rw [add_mul]
        have o1 : y r (N + H - r - i * p - j * p) = -y r (i * p + j * p) := by
          rw [show N + H - (r : ℤ) - i * p - j * p = N + H - r - (i * p + j * p) by ring,
            T.y_odd]
        have o2 : y r (N + H - r - i * p - j * p + j * p) = -y r (i * p) := by
          rw [show N + H - (r : ℤ) - i * p - j * p + j * p = N + H - r - i * p by ring,
            T.y_odd]
        rw [o1, o2, show (j : ℤ) * p + i * p = i * p + j * p by ring] at h
        have w3 : W (i + j) = y r (i * p + j * p) - y r 0 := by simp only [hW, eij]
        have e1 : x 0 (i * p) = A i := rfl
        have e2 : x 0 (j * p) = A j := rfl
        have w1 : W i = y r (i * p) - y r 0 := rfl
        have w2 : W j = y r (j * p) - y r 0 := rfl
        rw [e1, e2] at h
        rw [w3]
        rw [w1] at zi ⊢
        rw [w2] at zj ⊢
        linear_combination h + zi + zj
      have hW1 : W 1 = 0 :=
        (mul_eq_zero.1 (zeroleg 1 one_pos (by omega))).resolve_left hA1
      have hWz : ∀ i ≤ M - 1, W i = 0 :=
        SkewExistenceAyb.singular_walk (by omega) A V W α hAodd hVodd hA0 hV0 hA1 heqV hW0 hW1
          split
      intro i hpi hi0 hiN hiH
      obtain ⟨e, he⟩ := hpi
      have he0 : 0 ≤ e := by
        by_contra h
        have : p * e ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) hp.le
        omega
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le he0
      have hnM : n + 1 ≤ M := by
        by_contra h
        have : p * (M : ℤ) ≤ p * n := mul_le_mul_of_nonneg_left (by omega) hp.le
        rw [mul_comm] at hM
        omega
      have e1 : i = (n : ℤ) * p := by rw [he, mul_comm]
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
    by_cases hpj : p ∣ j
    · exact zero j hpj hj0 hjN hjH'
    by_cases hpk : p ∣ H - r - j
    swap
    · exact regular j hpj hpk hj0 hjN hjH'
    have hge : H - r ≤ j := by
      by_contra h
      have := hsmall _ hpk (by omega) (by omega)
      omega
    have h := zero (N + H - r - j - p) (by
      have := (hpk.add T.p_dvd_N).sub (dvd_refl p)
      rwa [show H - r - j + N - p = N + H - r - j - p by ring] at this) (by omega) (by omega)
      (by omega)
    rw [show N + H - (r : ℤ) - j - p + p = N + H - r - j by ring, T.y_odd,
      show N + H - (r : ℤ) - j - p = N + H - r - (j + p) by ring, T.y_odd, neg_inj] at h
    exact h.symm

end TopLists

end SkewExistenceAyb.Top
