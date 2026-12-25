/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LagStep
import SkewExistenceAyb.Offsets.LagMeasured

/-!
# The `p`-step of `Y` on the whole box, and the replacement at `H > t`

With the old leading layer alone, the normalized array `Y` of a coequal pair at total `n + v`,
`v < p`, is `p`-periodic in its first exponent wherever both exponents lie in the box, off the
simultaneous `p`-pairs.  It gives the cancellation used in the proof of `lem:lag-slice` when
`H > t`.

* `yStep_regular`: neither exponent on `p`, both at most `N`, pads included.
* `yStep_mixed`: the first exponent a positive multiple of `p`.
* `yCancel`: the two coefficients at a mirrored pair cancel.
* `cyclic_of_fitting`: the equation at `2n + a + t + s` holds with the cycles.
-/

namespace SkewExistenceAyb.Offsets

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification SkewExistenceAyb.Boxes
  SkewExistenceAyb.Induction SkewExistenceAyb.History

variable {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}

/-- **The `p`-step on the regular classes**, on the whole box. -/
theorem yStep_regular (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ m) (pre : Prepared h m Q p X Y)
    (mn : m < n) (nN : n ≤ N) (short : N < m + p) {v : ℕ} (vp : v < p)
    (grid : ∀ u u', u + u' ≤ m + v → X u u' ≠ 0 → p ∣ u ∧ p ∣ u')
    {x x' : ℤ} (cong : (p : ℤ) ∣ x - x') (off : ¬(p : ℤ) ∣ x)
    (off' : ¬(p : ℤ) ∣ (n : ℤ) + v - x)
    (lo : (n : ℤ) + v - N ≤ x) (hi : x ≤ N) (lo' : (n : ℤ) + v - N ≤ x') (hi' : x' ≤ N) :
    atZ Y x ((n : ℤ) + v - x) = atZ Y x' ((n : ℤ) + v - x') := by
  have p0 := LD.p_pos
  have pz : (0 : ℤ) < p := by exact_mod_cast p0
  have mN : m ≤ N := le_trans mn.le nN
  have mp : m / p * p = m := Nat.div_mul_cancel LD.p_dvd
  have mpz : ((m / p : ℕ) : ℤ) * (p : ℤ) = m := by exact_mod_cast mp
  have pp : p / p = 1 := Nat.div_self p0
  have grid' : ∀ u u', u + u' ≤ (m / p + 0) * p + v → X u u' ≠ 0 → p ∣ u ∧ p ∣ u' := by
    rw [Nat.add_zero, mp]; exact grid
  set τ : ℕ := (x % p).toNat with hτ
  set σ : ℕ := (((n : ℤ) + v - x) % p).toNat with hσ
  have τc : (τ : ℤ) = x % p := Int.toNat_of_nonneg (Int.emod_nonneg _ pz.ne')
  have σc : (σ : ℤ) = ((n : ℤ) + v - x) % p := Int.toNat_of_nonneg (Int.emod_nonneg _ pz.ne')
  have τ0 : 0 < τ := by
    have h1 := Int.emod_nonneg x pz.ne'
    have h2 : x % (p : ℤ) ≠ 0 := fun c => off (Int.dvd_of_emod_eq_zero c)
    omega
  have σ0 : 0 < σ := by
    have h1 := Int.emod_nonneg ((n : ℤ) + v - x) pz.ne'
    have h2 : ((n : ℤ) + v - x) % (p : ℤ) ≠ 0 := fun c => off' (Int.dvd_of_emod_eq_zero c)
    omega
  have τs : τ < p := by
    have := Int.emod_lt_of_pos x pz
    omega
  have σs : σ < p := by
    have := Int.emod_lt_of_pos ((n : ℤ) + v - x) pz
    omega
  set l' : ℤ := x / p + ((n : ℤ) + v - x) / p with hl'
  have total : (n : ℤ) + v = l' * p + τ + σ := by
    have e1 := Int.emod_add_mul_ediv x p
    have e2 := Int.emod_add_mul_ediv ((n : ℤ) + v - x) p
    rw [τc, σc, hl']
    linear_combination -e1 - e2
  have split : RegularSplit (p : ℤ) n ((N : ℤ) - n) v l' τ σ ((m / p + 0 : ℕ) : ℤ)
      ((N : ℤ) - m) := by
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by rw [Nat.add_zero, mpz]; ring, total, by omega, by omega, by omega, by omega⟩
  have L := (linked_lists_of_arrays data LD pQ low mN pre (s := p) (v := v) (W := 0)
    (τ := τ) (σ := σ) p0 dvd_rfl split grid' 0 le_rfl).1
  set H₀ : ℤ := l' - ((N : ℤ) - σ) / p with hH
  have value : ∀ a : ℤ, (p : ℤ) ∣ x - a → (n : ℤ) + v - N ≤ a → a ≤ N →
      atZ Y a ((n : ℤ) + v - a) = table Y n v p τ 0 H₀ := by
    intro a ca al ah
    have am : a % (p : ℤ) = τ := by
      rw [τc]
      exact Int.modEq_iff_dvd.2 ca
    have ae : a / p * p + τ = a := by
      rw [← am]
      exact Int.ediv_mul_add_emod a p
    have top : a / p ≤ ((N : ℤ) - τ) / p := by
      rw [Int.le_ediv_iff_mul_le pz]
      omega
    have bot : H₀ ≤ a / p := by
      have e1 := Int.emod_add_mul_ediv ((N : ℤ) - σ) p
      have e2 := Int.emod_lt_of_pos ((N : ℤ) - σ) pz
      have e3 : H₀ * p + τ = (n : ℤ) + v - N + ((N : ℤ) - σ) % p := by
        rw [hH]
        linear_combination -total - e1
      have : H₀ * (p : ℤ) < (a / p + 1) * p := by
        rw [add_mul, one_mul]
        omega
      exact Int.lt_add_one_iff.1 (lt_of_mul_lt_mul_right this pz.le)
    have e := L (a / p) (by rwa [Nat.cast_zero, add_zero]) top
    unfold tableExt at e
    rw [pp] at e
    simp only [Nat.cast_one, Int.emod_one, add_zero, Nat.cast_zero] at e
    rw [e]
    unfold table
    rw [ae]
    congr 1
    push_cast
    ring
  rw [value x (by simp) lo hi, value x' cong lo' hi']

/-- **The `p`-step on a mixed class**: the first exponent a positive multiple of `p`. -/
theorem yStep_mixed (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ m) (pre : Prepared h m Q p X Y)
    (mn : m < n) (nN : n ≤ N) (short : N < m + p) {v : ℕ} (vp : v < p)
    (grid : ∀ u u', u + u' ≤ m + v → X u u' ≠ 0 → p ∣ u ∧ p ∣ u')
    (off : ¬p ∣ n + v) {x x' : ℕ} (px : p ∣ x) (px' : p ∣ x') (x0 : 0 < x) (x'0 : 0 < x')
    (hi : x ≤ N) (hi' : x' ≤ N) :
    atZ Y x ((n : ℤ) + v - x) = atZ Y x' ((n : ℤ) + v - x') := by
  have p0 := LD.p_pos
  have mN : m ≤ N := le_trans mn.le nN
  have mp : m / p * p = m := Nat.div_mul_cancel LD.p_dvd
  have pp : p / p = 1 := Nat.div_self p0
  have grid' : ∀ u u', u + u' ≤ (m / p + 0) * p + v → X u u' ≠ 0 → p ∣ u ∧ p ∣ u' := by
    rw [Nat.add_zero, mp]; exact grid
  set σ := (n + v) % p with hσ
  have σ0 : 0 < σ := Nat.pos_of_ne_zero fun c => off (Nat.dvd_of_mod_eq_zero c)
  have σs : σ < p := Nat.mod_lt _ p0
  have split : n + v = (n + v) / p * p + σ := (Nat.div_add_mod' _ _).symm
  have es : N - n < p := by omega
  have total : n + (N - n) = (m / p + 0) * p + (N - m) := by
    rw [Nat.add_zero, mp]; omega
  have γs : N - m < p := by omega
  have R0 : 0 < m / p := Nat.div_pos (by omega) p0
  have bounds := mixed_bounds (s := p) (n' := n) (e := N - n) (v := v)
    (l' := (n + v) / p) (σ := σ) (R := m / p + 0) (γ := N - m) vp es γs total split σ0 σs
    (by omega)
  have low1 := bounds.2.2
  have eN : n + (N - n) = N := by omega
  rw [eN] at low1
  have L := (mixed_lists_of_arrays data LD pQ low mN pre (s := p) (v := v) (W := 0)
    (e := N - n) (l' := (n + v) / p) (σ := σ) (γ := N - m) p0 dvd_rfl vp es γs (by omega)
    total split σ0 σs (by rw [pp]; exact one_pos) grid' 0 le_rfl).1
  have value : ∀ a : ℕ, p ∣ a → 0 < a → a ≤ N →
      atZ Y a ((n : ℤ) + v - a) = table Y n v p 0 0 1 := by
    intro a pa a0 aN
    have ap : p ≤ a := Nat.le_of_dvd a0 pa
    have am : a ≤ m := by
      by_contra c
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub pa LD.p_dvd)
      omega
    have i1 : 1 ≤ a / p := Nat.div_pos ap p0
    have e := L (a / p) (by omega) (by rw [Nat.add_zero]; exact Nat.div_le_div_right am)
    have one : max 1 (0 + ((n + v) / p - (N - σ) / p)) = 1 := by omega
    unfold mixedExt at e
    rw [pp, one] at e
    simp only [Nat.cast_one, Int.emod_one, add_zero] at e
    rw [e]
    have ap' : ((a / p : ℕ) : ℤ) * (p : ℤ) = a := by exact_mod_cast Nat.div_mul_cancel pa
    unfold table
    rw [ap']
    congr 1
    push_cast; ring
  rw [value x px x0 hi, value x' px' x'0 hi']

/-- **The cancellation at a mirrored pair**: `j ≡ n - t - α - i` mod `p`, all four exponents in
the box. -/
theorem yCancel (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ m) (pre : Prepared h m Q p X Y)
    (mn : m < n) (nN : n ≤ N) (short : N < m + p) {T α : ℕ}
    (Tp : T + α < p) (offN : ¬p ∣ n + (T + α))
    (grid : ∀ u u', u + u' ≤ m + (T + α) → X u u' ≠ 0 → p ∣ u ∧ p ∣ u')
    {i j : ℤ} (cong : (p : ℤ) ∣ j - (n - T - α - i))
    (i0 : 0 < i + T + α) (iN : i + T + α ≤ N) (i0' : 0 < (n : ℤ) - i) (iN' : (n : ℤ) - i ≤ N)
    (j0 : 0 < j + T + α) (jN : j + T + α ≤ N) (j0' : 0 < (n : ℤ) - j)
    (jN' : (n : ℤ) - j ≤ N) :
    atZ Y (n - i) (i + T + α) + atZ Y (n - j) (j + T + α) = 0 := by
  have p0 := LD.p_pos
  set v := T + α with hv
  have vz : (v : ℤ) = T + α := by push_cast [hv]; ring
  have Ysk : ∀ x y : ℤ, atZ Y x y = -atZ Y y x := by
    intro x y
    unfold atZ
    by_cases c : 0 ≤ x ∧ 0 ≤ y
    · rw [ite_eq_left c, ite_eq_left c.symm]
      exact (arrayFacts data pre).Y_skew _ _
    · rw [ite_eq_right c, ite_eq_right fun d => c d.symm, neg_zero]
  have flip : atZ Y (i + T + α) (n - i) = -atZ Y (n - i) (i + T + α) := Ysk _ _
  have cx : (p : ℤ) ∣ ((n : ℤ) - j) - (i + T + α) := by
    rw [show (n : ℤ) - j - (i + T + α) = -(j - (n - T - α - i)) by ring]
    exact dvd_neg.2 cong
  have e1 : (n : ℤ) + v - (n - j) = j + T + α := by rw [vz]; ring
  have e2 : (n : ℤ) + v - (i + T + α) = n - i := by rw [vz]; ring
  -- a mixed class, read at the positive multiple of `p`
  have mixed : ∀ x x' : ℤ, 0 < x → x ≤ N → 0 < x' → x' ≤ N → (p : ℤ) ∣ x → (p : ℤ) ∣ x - x' →
      atZ Y x ((n : ℤ) + v - x) = atZ Y x' ((n : ℤ) + v - x') := by
    intro x x' x0 xN x'0 x'N px pxx
    have px' : (p : ℤ) ∣ x' := by
      have := dvd_sub px pxx
      rwa [sub_sub_cancel] at this
    obtain ⟨a, rfl⟩ : ∃ a : ℕ, x = a := ⟨x.toNat, by omega⟩
    obtain ⟨a', rfl⟩ : ∃ a : ℕ, x' = a := ⟨x'.toNat, by omega⟩
    exact yStep_mixed data LD pQ low pre mn nN short Tp grid offN
      (Int.natCast_dvd_natCast.1 px) (Int.natCast_dvd_natCast.1 px') (by omega) (by omega)
      (by omega) (by omega)
  have step : atZ Y (n - j) (j + T + α) = atZ Y (i + T + α) (n - i) := by
    rw [← e1, ← e2]
    by_cases px : (p : ℤ) ∣ (n : ℤ) - j
    · exact mixed _ _ j0' jN' i0 iN px cx
    by_cases py : (p : ℤ) ∣ j + T + α
    · have cy : (p : ℤ) ∣ (j + T + α) - (n - i) := by
        rw [show j + (T : ℤ) + α - (n - i) = j - (n - T - α - i) by ring]
        exact cong
      rw [Ysk (n - j), Ysk (i + T + α), e1, e2]
      congr 1
      have := mixed _ _ j0 jN i0' iN' py cy
      rwa [show (n : ℤ) + v - (j + T + α) = n - j by rw [vz]; ring,
        show (n : ℤ) + v - (n - i) = i + T + α by rw [vz]; ring] at this
    refine yStep_regular data LD pQ low pre mn nN short Tp grid cx px (by rwa [e1])
      (by rw [vz]; omega) jN' (by rw [vz]; omega) iN
  rw [step, flip, add_neg_cancel]

/-- **Replacement by cycles at `H > t`**: the equation at `2n + a + t + s` holds with the
cycles, if the lists differ from them only at positions whose mirrored date `J = n - a - v - k`
is congruent to `n` mod `p` and fits, and no total `n + T + α` is on `p`. -/
theorem cyclic_of_fitting (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ m) (pre : Prepared h m Q p X Y)
    (mn : m < n) (nN : n ≤ N) (short : N < m + p) {T s b : ℕ} {a : ℤ}
    (T0 : 0 < T) (aT : a < T) (aN : (n : ℤ) + a ≤ N) (Tp : T + s < p)
    (offN : ∀ α ≤ s, ¬p ∣ n + (T + α))
    (grid : ∀ u u', u + u' ≤ m + (T + s) → X u u' ≠ 0 → p ∣ u ∧ p ∣ u')
    {W G : ℕ → ℤ → HField}
    (landing : ∀ v ≤ s, ∀ k, Admitted b n a k → W v k ≠ G v k →
      (p : ℤ) ∣ a + v + k ∧ (n : ℤ) - a - v - k + max a 0 ≤ N)
    {i j k : ℤ} (hi : Admitted b n a i) (hj : Admitted b n a j) (hk : Admitted b n a k)
    (sum : i + j + k = (n : ℤ) - a - T - s)
    (eq : cyclicSum (atZ Y) W n T s i j k = 0) : cyclicSum (atZ Y) G n T s i j k = 0 := by
  refine cyclic_of_cancel (fun x y z e hx hy hz α αs c => ?_) hi hj hk sum eq
  obtain ⟨J, Jf⟩ := landing (s - α) (Nat.sub_le _ _) z hz c
  have cast : ((s - α : ℕ) : ℤ) = s - α := Nat.cast_sub αs
  have Je : (n : ℤ) - a - ((s - α : ℕ) : ℤ) - z = T + x + y + α := by
    rw [cast]; linear_combination -e
  rw [Je] at Jf
  have cong : (p : ℤ) ∣ y - (n - T - α - x) := by
    have := dvd_neg.2 J
    rwa [show -(a + ((s - α : ℕ) : ℤ) + z) = y - (n - T - α - x) by
      rw [cast]; linear_combination -e] at this
  have pos : ∀ u : ℤ, Admitted b n a u → 0 < u + T + α ∧ 0 < (n : ℤ) - u ∧ (n : ℤ) - u ≤ N ∧
      -max a 0 ≤ u := by
    intro u hu
    have := hu.2.1
    rcases hu.1 with c | c <;> omega
  obtain ⟨x1, x2, x3, x4⟩ := pos x hx
  obtain ⟨y1, y2, y3, y4⟩ := pos y hy
  exact yCancel data LD pQ low pre mn nN short (by omega) (offN α αs)
    (fun u u' le => grid u u' (by omega)) cong x1 (by omega) x2 x3 y1 (by omega) y2 y3

end SkewExistenceAyb.Offsets
