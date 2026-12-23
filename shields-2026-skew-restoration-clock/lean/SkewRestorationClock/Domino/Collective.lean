/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Statements.Domino

/-!
# The domino test at semiprime pitch and at pitch eight

Formalizes `shields-2026-skew-restoration-clock.tex`, «The leading levels on the pitch cycle»
(`sec:shifts`, `lem:leading`, `eq:generate`).

At a domino base with both colors present, `lem:leading` and `lem:order-two` give `2 < q < p` and
`q ∣ p`, and the simultaneous row list `θ` is supported on multiples of `q`.  If `p / q` is
prime and `θ` has a positive active shift, that shift generates `q ℤ / p ℤ`, so the test passes.
`prime_quotient_of_semiprime` shows that `p / q` is prime when `p` is semiprime or `p = 8`.

Sorry-free.
-/

namespace SkewRestorationClock

open Classical in
/-- If `p / q` is prime, `q ∣ x` for every active shift `x`, and some positive active shift
exists, then `gcd (p, active shifts) = q` (`eq:generate`). -/
theorem gcd_active_eq_of_prime_quotient {K : Type*} [Zero K] {p q : ℕ} (θ : ℕ → K)
    (hpq : (p / q).Prime) (hq : q ∣ p) (hsupp : ∀ x, 0 < x → x < p → θ x ≠ 0 → q ∣ x)
    (hex : ∃ x, 0 < x ∧ x < p ∧ θ x ≠ 0) :
    Nat.gcd p (((Finset.Ioo 0 p).filter fun x => θ x ≠ 0).gcd id) = q := by
  obtain ⟨x0, hx0, hx0p, hθ0⟩ := hex
  set G := ((Finset.Ioo 0 p).filter fun x => θ x ≠ 0).gcd id with hG
  have hmem : x0 ∈ (Finset.Ioo 0 p).filter fun x => θ x ≠ 0 := by simp [hx0, hx0p, hθ0]
  have hGx : G ∣ x0 := Finset.gcd_dvd (f := id) hmem
  have hqG : q ∣ G := by
    refine Finset.dvd_gcd fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    exact hsupp x (Finset.mem_Ioo.mp hx1).1 (Finset.mem_Ioo.mp hx1).2 hx2
  set g := Nat.gcd p G with hg
  have hgp : g ∣ p := Nat.gcd_dvd_left p G
  have hqg : q ∣ g := Nat.dvd_gcd hq hqG
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h => by
    subst h
    exact Nat.not_prime_zero (by simpa using hpq)
  obtain ⟨c, hc⟩ := hqg
  have hpq' : p = q * (p / q) := (Nat.mul_div_cancel' hq).symm
  have hcdvd : c ∣ p / q := by
    have : q * c ∣ q * (p / q) := by rw [← hc, ← hpq']; exact hgp
    exact Nat.dvd_of_mul_dvd_mul_left hq0 this
  rcases (Nat.dvd_prime hpq).mp hcdvd with h1 | h1
  · rw [hc, h1, mul_one]
  · exfalso
    have : g = p := by rw [hc, h1, ← hpq']
    have hgx : g ∣ x0 := (Nat.gcd_dvd_right p G).trans hGx
    have := Nat.le_of_dvd hx0 hgx
    omega

/-- For a semiprime `p`, or `p = 8`, and `2 < q < p` with `q ∣ p`, the quotient `p / q` is
prime. -/
theorem prime_quotient_of_semiprime {p q : ℕ}
    (hsemi : (∃ a b, a.Prime ∧ b.Prime ∧ p = a * b) ∨ p = 8)
    (hq2 : 2 < q) (hqp : q < p) (hq : q ∣ p) : (p / q).Prime := by
  rcases hsemi with ⟨a, b, ha, hb, rfl⟩ | rfl
  · obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.mp hq
    rcases (Nat.dvd_prime ha).mp hy with rfl | rfl <;>
      rcases (Nat.dvd_prime hb).mp hz with rfl | rfl
    · omega
    · simp only [one_mul] at hq2 hqp ⊢
      rw [Nat.mul_div_cancel _ (by omega)]; exact ha
    · simp only [mul_one] at hq2 hqp ⊢
      rw [Nat.mul_div_cancel_left _ (by omega)]; exact hb
    · omega
  · have : q ∣ 8 := hq
    have hle : q ≤ 8 := Nat.le_of_dvd (by norm_num) this
    interval_cases q <;> first | omega | norm_num

/-- **The semiprime and pitch-eight case of conditional collective generation.**  A domino comparison with
`2 < q < p`, `q ∣ p`, simultaneous row list supported on multiples of `q` and nonzero at some
positive shift passes the test when `p` is semiprime or `p = 8`. -/
theorem DominoTestData.passes_of_semiprime {K : Type*} [Zero K] {p : ℕ} (d : DominoTestData K)
    (hsemi : (∃ a b, a.Prime ∧ b.Prime ∧ p = a * b) ∨ p = 8)
    (hq2 : 2 < d.q) (hqp : d.q < p) (hq : d.q ∣ p)
    (hsupp : ∀ x, 0 < x → x < p → d.θ x ≠ 0 → d.q ∣ x)
    (hex : ∃ x, 0 < x ∧ x < p ∧ d.θ x ≠ 0) : d.Passes p :=
  Or.inr (gcd_active_eq_of_prime_quotient d.θ (prime_quotient_of_semiprime hsemi hq2 hqp hq) hq
    hsupp hex)

end SkewRestorationClock
