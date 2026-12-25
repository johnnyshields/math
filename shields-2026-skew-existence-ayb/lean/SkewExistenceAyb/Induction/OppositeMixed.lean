/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.Nine

/-!
# `subsec:relocation`: both marks mixed, on different labels

On the label carrying its variable slots, a mixed word has two exceptional residues and the other
word is periodic.  Both labels must carry a disagreement; with one each the periodic word has a
single minority residue, which every fixed residue then meets.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words Finset

/-- A `t`-periodic word which is not constant jumps under `+ s` at two residues. -/
private theorem two_jumps {s t : ℕ} (ht : 2 ≤ t) (hco : Nat.Coprime s t) {b : ℕ → ℤ}
    (pb : Function.Periodic b t) (nonconst : ¬ ∀ k, b k = b 0) :
    ∃ ρ1 < t, ∃ ρ2 < t, ρ1 ≠ ρ2 ∧ b (ρ1 + s) ≠ b ρ1 ∧ b (ρ2 + s) ≠ b ρ2 := by
  have ht0 : 0 < t := by omega
  have jump : ∃ ρ, b (ρ + s) ≠ b ρ := by
    by_contra hc
    push Not at hc
    have ps : Function.Periodic b s := hc
    obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hco (by omega : 1 < t)
    have p1 : ∀ k, b (k + 1) = b k := by
      intro k
      have e' : k + s * m = (k + 1) + s * m / t * t := by
        have := Nat.mod_add_div' (s * m) t
        omega
      calc b (k + 1) = b ((k + 1) + s * m / t * t) := (pb.nat_mul _ _).symm
        _ = b (k + s * m) := by rw [e']
        _ = b k := by rw [Nat.mul_comm]; exact ps.nat_mul m k
    exact nonconst fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [p1 k, ih]
  obtain ⟨ρ0, hρ0⟩ := jump
  have jmod : ∀ k, (b (k + s) ≠ b k) ↔ (b (k % t + s) ≠ b (k % t)) := by
    intro k
    have e1 : b (k % t) = b k := pb.map_mod_nat k
    have e2 : b (k % t + s) = b (k + s) := by
      rw [← pb.map_mod_nat (k % t + s), ← pb.map_mod_nat (k + s), Nat.mod_add_mod]
    rw [e1, e2]
  set ρ1 := ρ0 % t with hρ1
  have j1 : b (ρ1 + s) ≠ b ρ1 := (jmod ρ0).mp hρ0
  have h1t : ρ1 < t := Nat.mod_lt _ ht0
  have second : ∃ ρ2 < t, ρ2 ≠ ρ1 ∧ b (ρ2 + s) ≠ b ρ2 := by
    by_contra hc
    push Not at hc
    have shiftne : ∀ j : ℕ, 0 < j → j < t → (ρ1 + j * s) % t ≠ ρ1 := by
      intro j hj hjt e'
      have : (ρ1 + j * s) % t = (ρ1 + 0) % t := by rw [Nat.add_zero, e', Nat.mod_eq_of_lt h1t]
      have h0 : j * s % t = 0 := Nat.ModEq.add_left_cancel' ρ1 this
      have : t ∣ j := (Nat.Coprime.symm hco).dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h0)
      have := Nat.le_of_dvd hj this
      omega
    have chain : ∀ j, 1 ≤ j → j ≤ t → b (ρ1 + j * s) = b (ρ1 + s) := by
      intro j hj1
      induction j, hj1 using Nat.le_induction with
      | base => intro _; rw [Nat.one_mul]
      | succ j hj ih =>
        intro hjt
        have nj : b (ρ1 + j * s + s) = b (ρ1 + j * s) := by
          by_contra hcon
          exact (jmod _).mp hcon (hc _ (Nat.mod_lt _ ht0) (shiftne j hj (by omega)))
        rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, nj, ih (by omega)]
    have h := chain t (by omega) le_rfl
    rw [Nat.mul_comm] at h
    have : b (ρ1 + s * t) = b ρ1 := by
      have := pb.nat_mul s ρ1
      simpa using this
    exact j1 (h.symm.trans this)
  obtain ⟨ρ2, h2t, h21, j2⟩ := second
  exact ⟨ρ1, h1t, ρ2, h2t, h21.symm, j1, j2⟩

/-- **Both mixed, opposite labels**, `s > t`: `a`, `a'` the two labels of the word of pitch `s`,
`b`, `b'` those of the word of pitch `t`; `x`, `y` the only two disagreements. -/
theorem false_of_opposite {s t L u1 u2 v1 v2 : ℕ} (ht : 2 ≤ t) (hts : t < s)
    (hco : Nat.Coprime s t) {a a' b b' : ℕ → ℤ}
    (hb : ∀ k, b k = 0 ∨ b k = 1)
    (hu : u1 < s ∧ u2 < s ∧ u1 ≠ u2) (hv : v1 < t ∧ v2 < t ∧ v1 ≠ v2)
    (uL : u1 ≤ L % s ∧ u2 ≤ L % s) (vL : v1 ≤ L % t ∧ v2 ≤ L % t)
    (u3 : u1 + 3 * s ≤ L ∧ u2 + 3 * s ≤ L)
    (pa : ∀ k ≤ L, k % s ≠ u1 → k % s ≠ u2 → a k = a (k % s))
    (pa' : Function.Periodic a' s) (pb : Function.Periodic b t)
    (pb' : ∀ k ≤ L, k % t ≠ v1 → k % t ≠ v2 → b' k = b' (k % t))
    (var : ∀ u, u = u1 ∨ u = u2 → ∀ z : ℤ, z = 0 ∨ z = 1 →
      ∃ i ≤ L, ∃ j ≤ L, i ≠ j ∧ i % s = u ∧ j % s = u ∧ a i = z ∧ a j = z)
    (a'0 : a' 0 = 1) (a'L : a' L = 0) (b0 : b 0 = 1) (bL : b L = 0)
    (heads : b' v1 = 1 ∧ b' v2 = 1)
    (tails : b' (L / t * t + v1) = 0 ∧ b' (L / t * t + v2) = 0)
    {x y : Bool × ℕ}
    (err : ∀ k ≤ L, a k ≠ b k → (true, k) = x ∨ (true, k) = y)
    (err' : ∀ k ≤ L, a' k ≠ b' k → (false, k) = x ∨ (false, k) = y) : False := by
  have hs0 : 0 < s := by omega
  have ht0 : 0 < t := by omega
  have s3 : 3 ≤ s := by omega
  -- at most two disagreements in all
  have three : ∀ p q r : Bool × ℕ, (p = x ∨ p = y) → (q = x ∨ q = y) → (r = x ∨ r = y) →
      p ≠ q → p ≠ r → q ≠ r → False := by
    intro p q r hp hq hr h1 h2 h3
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
      first | exact h1 rfl | exact h2 rfl | exact h3 rfl
  have modr : ∀ r m : ℕ, r < s → (r + m * s) % s = r := fun r m hr => by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have L3 : 3 * s ≤ L := by omega
  have fixedv : ∀ r m : ℕ, r < s → r ≠ u1 → r ≠ u2 → r + m * s ≤ L → a (r + m * s) = a r := by
    intro r m hr n1 n2 hl
    rw [pa _ hl (by rw [modr r m hr]; exact n1) (by rw [modr r m hr]; exact n2), modr r m hr]
  have nonb : ¬ ∀ k, b k = b 0 := fun h => by
    have := h L
    rw [bL, b0] at this
    exact zero_ne_one this
  rcases eq_or_lt_of_le ht with t2 | t3
  · -- `t = 2`
    subst t2
    have sodd : s % 2 = 1 := Nat.odd_iff.mp (Nat.coprime_two_right.mp hco)
    have bmod : ∀ k, b k = b (k % 2) := fun k => (pb.map_mod_nat k).symm
    have b01 : b 0 ≠ b 1 := by
      intro e
      refine nonb fun k => ?_
      rw [bmod k]
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h]
      exact e.symm
    have alts : ∀ k, b (k + s) ≠ b k := by
      intro k e
      rw [bmod (k + s), bmod k] at e
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · rw [h, show (k + s) % 2 = 1 by omega] at e
        exact b01 e.symm
      · rw [h, show (k + s) % 2 = 0 by omega] at e
        exact b01 e
    -- each fixed residue costs a disagreement in any two consecutive visits
    have cost : ∀ r < s, r ≠ u1 → r ≠ u2 → ∀ m, r + (m + 1) * s ≤ L →
        ∃ k, (k = r + m * s ∨ k = r + (m + 1) * s) ∧ ((true, k) = x ∨ (true, k) = y) := by
      intro r hr n1 n2 m hm
      have e1 : r + (m + 1) * s = r + m * s + s := by ring
      have le : r + m * s ≤ L := by omega
      have a1 := fixedv r m hr n1 n2 le
      have a2 := fixedv r (m + 1) hr n1 n2 hm
      by_cases h : a (r + m * s) = b (r + m * s)
      · refine ⟨r + (m + 1) * s, Or.inr rfl, err _ hm fun h' => ?_⟩
        refine alts (r + m * s) ?_
        rw [← e1, ← h', a2, ← a1, h]
      · exact ⟨r + m * s, Or.inl rfl, err _ le h⟩
    have s3' : s = 3 := by
      by_contra hne
      have s5 : 5 ≤ s := by omega
      obtain ⟨r1, r2, r3, h1, h2, h3, n1, n2, n3, m1, m2, m3, d12, d13, d23⟩ :
          ∃ r1 r2 r3, r1 < s ∧ r2 < s ∧ r3 < s ∧ r1 ≠ u1 ∧ r2 ≠ u1 ∧ r3 ≠ u1 ∧ r1 ≠ u2 ∧
            r2 ≠ u2 ∧ r3 ≠ u2 ∧ r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 := by
        set F := ((range s).erase u1).erase u2 with hF
        have : 2 < F.card := by
          rw [hF, card_erase_of_mem (mem_erase.mpr ⟨hu.2.2.symm, mem_range.mpr hu.2.1⟩),
            card_erase_of_mem (mem_range.mpr hu.1), card_range]
          omega
        obtain ⟨r1, p1, r2, p2, r3, p3, q1, q2, q3⟩ := two_lt_card.mp this
        simp only [hF, mem_erase, mem_range] at p1 p2 p3
        exact ⟨r1, r2, r3, p1.2.2, p2.2.2, p3.2.2, p1.2.1, p2.2.1, p3.2.1, p1.1, p2.1, p3.1,
          q1, q2, q3⟩
      have one : ∀ r < s, r ≠ u1 → r ≠ u2 → ∃ k, k % s = r ∧ ((true, k) = x ∨ (true, k) = y) := by
        intro r hr q1 q2
        obtain ⟨k, hk, e⟩ := cost r hr q1 q2 0 (by omega)
        refine ⟨k, ?_, e⟩
        rcases hk with rfl | rfl <;> exact modr r _ hr
      obtain ⟨k1, a1, e1⟩ := one r1 h1 n1 m1
      obtain ⟨k2, a2, e2⟩ := one r2 h2 n2 m2
      obtain ⟨k3, a3, e3⟩ := one r3 h3 n3 m3
      have ne : ∀ p q : ℕ, p % s ≠ q % s → (true, p) ≠ (true, q) := fun p q h e => by
        rw [(Prod.mk.injEq _ _ _ _).mp e |>.2] at h
        exact h rfl
      exact three _ _ _ e1 e2 e3 (ne _ _ (by rw [a1, a2]; exact d12))
        (ne _ _ (by rw [a1, a3]; exact d13)) (ne _ _ (by rw [a2, a3]; exact d23))
    subst s3'
    obtain ⟨r, hr, n1, n2⟩ : ∃ r < 3, r ≠ u1 ∧ r ≠ u2 := by
      by_cases h0 : u1 ≠ 0 ∧ u2 ≠ 0
      · exact ⟨0, by omega, h0.1.symm, h0.2.symm⟩
      by_cases h1 : u1 ≠ 1 ∧ u2 ≠ 1
      · exact ⟨1, by omega, h1.1.symm, h1.2.symm⟩
      · exact ⟨2, by omega, by omega, by omega⟩
    have Lodd : L % 2 = 1 := by have := vL; omega
    have L11 : 11 ≤ L := by omega
    obtain ⟨k1, a1, e1⟩ := cost r hr n1 n2 0 (by omega)
    obtain ⟨k2, a2, e2⟩ := cost r hr n1 n2 2 (by omega)
    have k12 : k1 ≠ k2 := by omega
    have ne12 : (true, k1) ≠ (true, k2) := fun e => k12 ((Prod.mk.injEq _ _ _ _).mp e).2
    -- so the other label carries none
    have same : ∀ k ≤ L, a' k = b' k := by
      intro k hk
      by_contra h
      have e3 := err' k hk h
      exact three _ _ _ e1 e2 e3 ne12 (fun e => by cases e) (fun e => by cases e)
    have vs : (v1 = 0 ∧ v2 = 1) ∨ (v1 = 1 ∧ v2 = 0) := by omega
    have h01 : b' 0 = 1 ∧ b' 1 = 1 ∧ b' (L - 1) = 0 ∧ b' L = 0 := by
      have e0 : L / 2 * 2 + 0 = L - 1 := by omega
      have e1' : L / 2 * 2 + 1 = L := by omega
      rcases vs with ⟨p, q⟩ | ⟨p, q⟩ <;> rw [p, q] at heads tails <;> rw [e0, e1'] at tails
      · exact ⟨heads.1, heads.2, tails.1, tails.2⟩
      · exact ⟨heads.2, heads.1, tails.2, tails.1⟩
    have m3 : ∀ k, a' k = a' (k % 3) := fun k => (pa'.map_mod_nat k).symm
    have c0 : a' 0 = 1 := by rw [same 0 (by omega), h01.1]
    have c1 : a' 1 = 1 := by rw [same 1 (by omega), h01.2.1]
    have cm : a' (L - 1) = 0 := by rw [same _ (by omega), h01.2.2.1]
    have cL : a' L = 0 := by rw [same L le_rfl, h01.2.2.2]
    have um : L % 3 = 1 ∨ L % 3 = 2 := by have := uL; have := hu.2.2; omega
    rcases um with h | h
    · rw [m3 L, h, c1] at cL
      exact one_ne_zero cL
    · rw [m3 (L - 1), show (L - 1) % 3 = 1 by omega, c1] at cm
      exact one_ne_zero cm
  -- `t > 2`
  have s4 : 4 ≤ s := by omega
  have ndvd2s : 2 * s % t ≠ 0 := by
    intro h
    have : t ∣ 2 := (Nat.Coprime.symm hco).dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h)
    have := Nat.le_of_dvd two_pos this
    omega
  have ndvds : s % t ≠ 0 := by
    intro h
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm hco) (Nat.dvd_of_mod_eq_zero h)
    omega
  -- witnesses on the first label
  have wit : ∀ ρ < t, ∃ k, k % t = ρ ∧ k + s ≤ L ∧ k % s ≠ u1 ∧ k % s ≠ u2 := by
    intro ρ hρ
    have tm : ∀ k : ℕ, k % t = ρ → (k + t) % t = ρ := fun k h => by rw [Nat.add_mod_right, h]
    have shift : ∀ k d : ℕ, 0 < d → d < s → (k + d) % s ≠ k % s := by
      intro k d hd hds e
      have h0 : (k + d) % s = (k + 0) % s := by rw [Nat.add_zero, e]
      have : d % s = 0 := Nat.ModEq.add_left_cancel' k h0
      rw [Nat.mod_eq_of_lt hds] at this
      omega
    have shift2 : ∀ k : ℕ, (k + t + t) % s ≠ k % s := by
      intro k e
      have h0 : (k + 2 * t) % s = (k + 0) % s := by
        rw [Nat.add_zero, show k + 2 * t = k + t + t by ring, e]
      have h1 : 2 * t % s = 0 := Nat.ModEq.add_left_cancel' k h0
      have : s ∣ 2 := hco.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h1)
      have := Nat.le_of_dvd two_pos this
      omega
    have ρm : ρ % t = ρ := Nat.mod_eq_of_lt hρ
    by_cases g1 : ρ % s ≠ u1 ∧ ρ % s ≠ u2
    · exact ⟨ρ, ρm, by omega, g1⟩
    by_cases g2 : (ρ + t) % s ≠ u1 ∧ (ρ + t) % s ≠ u2
    · exact ⟨ρ + t, tm ρ ρm, by omega, g2⟩
    -- both of the first two are exceptional, so `ρ` is a variable residue
    have ρs : ρ % s = ρ := Nat.mod_eq_of_lt (by omega)
    have full : ρ + 3 * s ≤ L := by
      have : ρ = u1 ∨ ρ = u2 := by omega
      rcases this with h | h <;> omega
    have d1 := shift ρ t ht0 hts
    have d2 := shift2 ρ
    have d3 := shift (ρ + t) t ht0 hts
    exact ⟨ρ + t + t, tm _ (tm ρ ρm), by omega, by omega, by omega⟩
  obtain ⟨ρ1, h1, ρ2, h2, h12, j1, j2⟩ := two_jumps ht hco pb nonb
  have need : ∀ ρ < t, b (ρ + s) ≠ b ρ → ∃ k, k % t = ρ ∧ k + s ≤ L ∧
      ((true, k) = x ∨ (true, k) = y ∨ (true, k + s) = x ∨ (true, k + s) = y) ∧
      ∃ m, (m = k ∨ m = k + s) ∧ a m ≠ b m ∧ ((true, m) = x ∨ (true, m) = y) := by
    intro ρ hρ hj
    obtain ⟨k, kt, kL, n1, n2⟩ := wit ρ hρ
    have eq : a (k + s) = a k := by
      rw [pa _ kL (by rwa [Nat.add_mod_right]) (by rwa [Nat.add_mod_right]),
        pa k (by omega) n1 n2, Nat.add_mod_right]
    have jk : b (k + s) ≠ b k := by
      have e1 : b k = b ρ := by rw [← pb.map_mod_nat k, kt]
      have e2 : b (k + s) = b (ρ + s) := by
        rw [← pb.map_mod_nat (k + s), ← pb.map_mod_nat (ρ + s)]
        congr 1
        rw [← Nat.mod_add_mod k, kt]
      rwa [e1, e2]
    by_cases h : a k = b k
    · have h' : a (k + s) ≠ b (k + s) := fun e => jk (by rw [← e, eq, h])
      have := err _ kL h'
      exact ⟨k, kt, kL, this.elim (fun p => Or.inr (Or.inr (Or.inl p)))
        (fun p => Or.inr (Or.inr (Or.inr p))), k + s, Or.inr rfl, h', this⟩
    · have := err k (by omega) h
      exact ⟨k, kt, kL, this.elim Or.inl (fun p => Or.inr (Or.inl p)), k, Or.inl rfl, h, this⟩
  -- the second label carries a disagreement
  have other : ∃ k ≤ L, a' k ≠ b' k := by
    by_contra none
    push Not at none
    -- every step but one between residues modulo `s` is witnessed
    set Miss : ℕ → Prop := fun i => (i % t = v1 ∨ i % t = v2) ∧
      ((i + s) % t = v1 ∨ (i + s) % t = v2) ∧ L < i + 2 * s + t with hMiss
    have step : ∀ i < s, ¬ Miss i → a' ((i + t) % s) = a' i := by
      intro i hi nm
      obtain ⟨k, ks, kL, n1, n2⟩ : ∃ k, k % s = i ∧ k + t ≤ L ∧ k % t ≠ v1 ∧ k % t ≠ v2 := by
        have is' : i % s = i := Nat.mod_eq_of_lt hi
        by_cases g1 : i % t ≠ v1 ∧ i % t ≠ v2
        · exact ⟨i, is', by omega, g1⟩
        by_cases g2 : (i + s) % t ≠ v1 ∧ (i + s) % t ≠ v2
        · exact ⟨i + s, by rw [Nat.add_mod_right, is'], by omega, g2⟩
        have long : i + 2 * s + t ≤ L := by
          by_contra h
          exact nm ⟨by omega, by omega, by omega⟩
        have d1 : (i + s) % t ≠ i % t := by
          intro e
          have h0 : (i + s) % t = (i + 0) % t := by rw [Nat.add_zero, e]
          exact ndvds (Nat.ModEq.add_left_cancel' i h0)
        have d2 : (i + 2 * s) % t ≠ i % t := by
          intro e
          have h0 : (i + 2 * s) % t = (i + 0) % t := by rw [Nat.add_zero, e]
          exact ndvd2s (Nat.ModEq.add_left_cancel' i h0)
        have d3 : (i + 2 * s) % t ≠ (i + s) % t := by
          intro e
          have h0 : (i + s + s) % t = (i + s + 0) % t := by
            rw [Nat.add_zero, show i + s + s = i + 2 * s by ring, e]
          exact ndvds (Nat.ModEq.add_left_cancel' (i + s) h0)
        exact ⟨i + 2 * s, by rw [Nat.add_mul_mod_self_right, is'], long, by omega, by omega⟩
      have tm : (k + t) % t = k % t := Nat.add_mod_right k t
      have e1 : b' (k + t) = b' k := by
        rw [pb' _ kL (by rwa [tm]) (by rwa [tm]), pb' k (by omega) n1 n2, tm]
      have p1 : a' ((i + t) % s) = a' (k + t) := by
        rw [← pa'.map_mod_nat (k + t), ← Nat.mod_add_mod k, ks]
      have p2 : a' i = a' k := by rw [← pa'.map_mod_nat k, ks]
      rw [p1, p2, none _ kL, none k (by omega), e1]
    have unique : ∀ i < s, ∀ j < s, Miss i → Miss j → i = j := by
      intro i hi j hj mi mj
      obtain ⟨p1, p2, p3⟩ := mi
      obtain ⟨q1, q2, q3⟩ := mj
      have same : i % t = j % t := by
        have key : ∀ i j : ℕ, i % t = v1 → (i + s) % t = v2 → j % t = v2 → (j + s) % t = v1 →
            False := by
          intro i j a1 a2 a3 a4
          have e1 : (i + s) % t = j % t := by rw [a2, a3]
          have e2 : (j + s) % t = i % t := by rw [a4, a1]
          have : (i + 2 * s) % t = (i + 0) % t := by
            rw [Nat.add_zero, show i + 2 * s = i + s + s by ring, ← Nat.mod_add_mod, e1,
              Nat.mod_add_mod, e2]
          exact ndvd2s (Nat.ModEq.add_left_cancel' i this)
        have ne : ∀ i : ℕ, (i + s) % t ≠ i % t := by
          intro i e
          have h0 : (i + s) % t = (i + 0) % t := by rw [Nat.add_zero, e]
          exact ndvds (Nat.ModEq.add_left_cancel' i h0)
        have n1 := ne i
        have n2 := ne j
        rcases p1 with a1 | a1 <;> rcases q1 with a3 | a3
        · rw [a1, a3]
        · exfalso
          exact key i j a1 (p2.resolve_left (a1 ▸ n1)) a3 (q2.resolve_right (a3 ▸ n2))
        · exfalso
          exact key j i a3 (q2.resolve_left (a3 ▸ n2)) a1 (p2.resolve_right (a1 ▸ n1))
        · rw [a1, a3]
      have close : i < j + t ∧ j < i + t := by omega
      have := Nat.sub_mod_eq_zero_of_mod_eq (same.symm)
      have := Nat.sub_mod_eq_zero_of_mod_eq same
      rcases Nat.lt_trichotomy i j with h | h | h
      · have d : t ∣ j - i := Nat.dvd_of_mod_eq_zero (by omega)
        have := Nat.le_of_dvd (by omega) d
        omega
      · exact h
      · have d : t ∣ i - j := Nat.dvd_of_mod_eq_zero (by omega)
        have := Nat.le_of_dvd (by omega) d
        omega
    -- hence the second label of the first word is constant
    obtain ⟨i0, hi0, only⟩ : ∃ i0 < s, ∀ i < s, i ≠ i0 → ¬ Miss i := by
      by_cases h : ∃ i < s, Miss i
      · obtain ⟨i, hi, mi⟩ := h
        exact ⟨i, hi, fun j hj ne mj => ne (unique j hj i hi mj mi)⟩
      · push Not at h
        exact ⟨0, hs0, fun j hj _ => h j hj⟩
    set w : ℕ → ℕ := fun j => (i0 + t + j * t) % s with hw
    have next : ∀ j, (w j + t) % s = w (j + 1) := by
      intro j
      change ((i0 + t + j * t) % s + t) % s = (i0 + t + (j + 1) * t) % s
      rw [Nat.mod_add_mod, show i0 + t + j * t + t = i0 + t + (j + 1) * t by ring]
    have inj : ∀ i < s, ∀ j < s, w i = w j → i = j := by
      intro i hi j hj e
      have h0 : i * t % s = j * t % s := Nat.ModEq.add_left_cancel' (i0 + t) e
      exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_right_of_coprime hco h0) hi hj
    have last : w (s - 1) = i0 := by
      change (i0 + t + (s - 1) * t) % s = i0
      have : i0 + t + (s - 1) * t = i0 + t * s := by
        rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm s t]
        have : t ≤ t * s := Nat.le_mul_of_pos_right t hs0
        omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi0]
    have along : ∀ j < s, a' (w j) = a' (w 0) := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        have ne : w j ≠ i0 := fun e => by
          have := inj j (by omega) (s - 1) (by omega) (e.trans last.symm)
          omega
        have := step (w j) (Nat.mod_lt _ hs0) (only _ (Nat.mod_lt _ hs0) ne)
        rw [next] at this
        rw [this, ih (by omega)]
    have all : ∀ r < s, a' r = a' (w 0) := by
      intro r hr
      have sur : (range s).image w = range s := by
        refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
        · obtain ⟨j, -, rfl⟩ := mem_image.mp hy
          exact mem_range.mpr (Nat.mod_lt _ hs0)
        · rw [card_image_of_injOn fun i hi j hj e =>
            inj i (mem_range.mp hi) j (mem_range.mp hj) e]
      have : r ∈ (range s).image w := by rw [sur]; exact mem_range.mpr hr
      obtain ⟨j, hj, rfl⟩ := mem_image.mp this
      exact along j (mem_range.mp hj)
    have e1 := all 0 hs0
    have e2 := all (L % s) (Nat.mod_lt _ hs0)
    rw [pa'.map_mod_nat, a'L] at e2
    rw [a'0] at e1
    rw [← e2] at e1
    exact one_ne_zero e1
  obtain ⟨k', kL', ne'⟩ := other
  have other_err := err' k' kL' ne'
  -- so the first label carries exactly one
  have uniq : ∀ m m' : ℕ, ((true, m) = x ∨ (true, m) = y) → ((true, m') = x ∨ (true, m') = y) →
      m = m' := by
    intro m m' h h'
    by_contra hne
    exact three _ _ _ h h' other_err (fun e => hne ((Prod.mk.injEq _ _ _ _).mp e).2)
      (fun e => by cases e) (fun e => by cases e)
  obtain ⟨k1, m1, l1, -, p, hp1, pne, pxy⟩ := need ρ1 h1 j1
  have errp : ∀ k ≤ L, a k ≠ b k → k = p := fun k hk h => uniq k p (err k hk h) pxy
  have served : ∀ ρ < t, b (ρ + s) ≠ b ρ → ∃ k, k % t = ρ ∧ (k = p ∨ k + s = p) := by
    intro ρ hρ hj
    obtain ⟨k, kt, -, -, m, hm, -, mxy⟩ := need ρ hρ hj
    have := uniq m p mxy pxy
    exact ⟨k, kt, by omega⟩
  obtain ⟨c1, t1, e1⟩ := served ρ1 h1 j1
  obtain ⟨c2, t2, e2⟩ := served ρ2 h2 j2
  have sp : s ≤ p := by
    have : c1 ≠ c2 := fun e => h12 (by rw [← t1, ← t2, e])
    omega
  set μ := p % t with hμ
  have μt : μ < t := Nat.mod_lt _ ht0
  have jumps : ∀ ρ < t, b (ρ + s) ≠ b ρ → ρ = μ ∨ ρ = (p - s) % t := by
    intro ρ hρ hj
    obtain ⟨k, kt, e⟩ := served ρ hρ hj
    rcases e with e | e
    · exact Or.inl (by rw [← kt, e])
    · exact Or.inr (by rw [← kt, show k = p - s by omega])
  have jμ : b (μ + s) ≠ b μ := by
    have h1' := jumps ρ1 h1 j1
    have h2' := jumps ρ2 h2 j2
    rcases h1' with h | h
    · exact h ▸ j1
    rcases h2' with h' | h'
    · exact h' ▸ j2
    · exact absurd (h.trans h'.symm) h12
  -- the minority residue
  have shiftne : ∀ j : ℕ, 0 < j → j < t → (μ + j * s) % t ≠ μ := by
    intro j hj hjt e
    have h0 : (μ + j * s) % t = (μ + 0) % t := by rw [Nat.add_zero, e, Nat.mod_eq_of_lt μt]
    have h1' : j * s % t = 0 := Nat.ModEq.add_left_cancel' μ h0
    have : t ∣ j := (Nat.Coprime.symm hco).dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h1')
    have := Nat.le_of_dvd hj this
    omega
  have jmod : ∀ k, (b (k + s) ≠ b k) ↔ (b (k % t + s) ≠ b (k % t)) := by
    intro k
    have e1 : b (k % t) = b k := pb.map_mod_nat k
    have e2 : b (k % t + s) = b (k + s) := by
      rw [← pb.map_mod_nat (k % t + s), ← pb.map_mod_nat (k + s), Nat.mod_add_mod]
    rw [e1, e2]
  have non : ∀ j, 1 ≤ j → j + 1 < t → b (μ + j * s + s) = b (μ + j * s) := by
    intro j hj hjt
    by_contra hcon
    have h1' := (jmod _).mp hcon
    rcases jumps _ (Nat.mod_lt _ ht0) h1' with e | e
    · exact shiftne j hj (by omega) e
    · have q1 : (μ + j * s) ≡ (p - s) [MOD t] := e
      have q2 := q1.add_right s
      rw [Nat.sub_add_cancel sp] at q2
      have q3 : (μ + (j + 1) * s) % t = μ := by
        rw [show μ + (j + 1) * s = μ + j * s + s by ring]
        exact q2
      exact shiftne (j + 1) (by omega) hjt q3
  set c := b (μ + s) with hc
  have along : ∀ j, 1 ≤ j → j < t → b (μ + j * s) = c := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; rw [Nat.one_mul]
    | succ j hj ih =>
      intro hjt
      rw [show μ + (j + 1) * s = μ + j * s + s by ring, non j hj hjt, ih (by omega)]
  have surj : ∀ z < t, ∀ r : ℕ, ∃ j < t, (r + j * s) % t = z := by
    intro z hz r
    have inj : Set.InjOn (fun j => (r + j * s) % t) (range t) := by
      intro i hi j hj e
      have h0 : i * s % t = j * s % t := Nat.ModEq.add_left_cancel' r e
      exact Nat.ModEq.eq_of_lt_of_lt
        (Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.symm hco) h0) (mem_range.mp hi)
        (mem_range.mp hj)
    have sub : (range t).image (fun j => (r + j * s) % t) = range t := by
      refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
      · obtain ⟨j, -, rfl⟩ := mem_image.mp hy
        exact mem_range.mpr (Nat.mod_lt _ ht0)
      · rw [card_image_of_injOn inj]
    have : z ∈ (range t).image (fun j => (r + j * s) % t) := by rw [sub]; exact mem_range.mpr hz
    obtain ⟨j, hj, e⟩ := mem_image.mp this
    exact ⟨j, mem_range.mp hj, e⟩
  have major : ∀ z < t, z ≠ μ → b z = c := by
    intro z hz hzμ
    obtain ⟨j, hj, e⟩ := surj z hz μ
    have j0 : 1 ≤ j := by
      by_contra y
      have : j = 0 := by omega
      rw [this, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt μt] at e
      exact hzμ e.symm
    rw [← e, pb.map_mod_nat]
    exact along j j0 hj
  have bμ : b μ ≠ c := fun h => jμ (by rw [h])
  have bform : ∀ k, (k % t = μ → b k ≠ c) ∧ (k % t ≠ μ → b k = c) := by
    intro k
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← pb.map_mod_nat k, h]; exact bμ
    · rw [← pb.map_mod_nat k]; exact major _ (Nat.mod_lt _ ht0) h
  -- the fixed residues carry the majority value
  have fixc : ∀ r < s, r ≠ u1 → r ≠ u2 → a r = c := by
    intro r hr n1 n2
    have val : ∀ m ≤ 2, a (r + m * s) = a r ∧ r + m * s ≤ L := fun m hm => by
      have : m * s ≤ 2 * s := Nat.mul_le_mul_right s hm
      exact ⟨fixedv r m hr n1 n2 (by omega), by omega⟩
    have off : ∀ i j : ℕ, i < j → j ≤ 2 → (r + i * s) % t = μ → (r + j * s) % t = μ →
        False := by
      intro i j hij hj ei ej
      have h0 : (r + i * s + (j - i) * s) % t = (r + i * s + 0) % t := by
        rw [show r + i * s + (j - i) * s = r + j * s by
          rw [Nat.add_assoc, ← Nat.add_mul]; congr 2; omega, Nat.add_zero, ej, ei]
      have h1' : (j - i) * s % t = 0 := Nat.ModEq.add_left_cancel' _ h0
      have : t ∣ j - i := (Nat.Coprime.symm hco).dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h1')
      have := Nat.le_of_dvd (by omega) this
      omega
    obtain ⟨i, j, hi, hj, hij, ni, nj⟩ : ∃ i j, i ≤ 2 ∧ j ≤ 2 ∧ i ≠ j ∧ (r + i * s) % t ≠ μ ∧
        (r + j * s) % t ≠ μ := by
      by_cases x0 : (r + 0 * s) % t = μ
      · exact ⟨1, 2, by omega, le_rfl, by omega, fun y => off 0 1 (by omega) (by omega) x0 y,
          fun y => off 0 2 (by omega) le_rfl x0 y⟩
      by_cases x1 : (r + 1 * s) % t = μ
      · exact ⟨0, 2, by omega, le_rfl, by omega, x0, fun y => off 1 2 (by omega) le_rfl x1 y⟩
      · exact ⟨0, 1, by omega, by omega, by omega, x0, x1⟩
    have good : ∀ i ≤ 2, (r + i * s) % t ≠ μ → a (r + i * s) = b (r + i * s) → a r = c := by
      intro i hi ni e
      rw [← (val i hi).1, e, (bform _).2 ni]
    by_cases e1' : a (r + i * s) = b (r + i * s)
    · exact good i hi ni e1'
    by_cases e2' : a (r + j * s) = b (r + j * s)
    · exact good j hj nj e2'
    have z1 := errp _ (val i hi).2 e1'
    have z2 := errp _ (val j hj).2 e2'
    exact absurd (Nat.eq_of_mul_eq_mul_right hs0 (by omega : i * s = j * s)) hij
  -- a variable residue without the disagreement meets the minority twice
  have long : s * t ≤ L := by
    obtain ⟨u, hu', up⟩ : ∃ u, (u = u1 ∨ u = u2) ∧ p % s ≠ u := by
      by_cases h : p % s = u1
      · exact ⟨u2, Or.inr rfl, fun e => hu.2.2 (h.symm.trans e)⟩
      · exact ⟨u1, Or.inl rfl, h⟩
    have cbin : c = 0 ∨ c = 1 := hb _
    obtain ⟨z, hz, zc⟩ : ∃ z : ℤ, (z = 0 ∨ z = 1) ∧ z ≠ c := by
      rcases cbin with h | h
      · exact ⟨1, Or.inr rfl, by omega⟩
      · exact ⟨0, Or.inl rfl, by omega⟩
    obtain ⟨i, iL, j, jL, ij, is', js', ai, aj⟩ := var u hu' z hz
    have at_min : ∀ k ≤ L, k % s = u → a k = z → k % t = μ := by
      intro k hk ks ak
      have e : a k = b k := by
        by_contra h
        exact up (by rw [← errp k hk h, ks])
      by_contra h
      exact zc (by rw [← ak, e, (bform k).2 h])
    have mi := at_min i iL is' ai
    have mj := at_min j jL js' aj
    have key : ∀ i j : ℕ, i < j → i % s = j % s → i % t = j % t → j ≤ L → s * t ≤ L := by
      intro i j h es et hj
      have d1 : s ∣ j - i := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq es.symm)
      have d2 : t ∣ j - i := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq et.symm)
      have := Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hco d1 d2)
      omega
    rcases Nat.lt_or_ge i j with h | h
    · exact key i j h (is'.trans js'.symm) (mi.trans mj.symm) jL
    · exact key j i (by omega) (js'.trans is'.symm) (mj.trans mi.symm) iL
  have meet : ∀ r < s, r ≠ u1 → r ≠ u2 → r = p % s := by
    intro r hr n1 n2
    obtain ⟨j, hj, e⟩ := surj μ μt r
    have le : r + j * s ≤ L := by
      have : (j + 1) * s ≤ t * s := Nat.mul_le_mul_right s hj
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm t] at this
      omega
    have ne : a (r + j * s) ≠ b (r + j * s) := by
      rw [fixedv r j hr n1 n2 le, fixc r hr n1 n2]
      exact ((bform _).1 e).symm
    rw [← errp _ le ne, modr r j hr]
  obtain ⟨r1, r2, p1, p2, p12⟩ : ∃ r1 r2, (r1 < s ∧ r1 ≠ u1 ∧ r1 ≠ u2) ∧
      (r2 < s ∧ r2 ≠ u1 ∧ r2 ≠ u2) ∧ r1 ≠ r2 := by
    set F := ((range s).erase u1).erase u2 with hF
    have : 1 < F.card := by
      rw [hF, card_erase_of_mem (mem_erase.mpr ⟨hu.2.2.symm, mem_range.mpr hu.2.1⟩),
        card_erase_of_mem (mem_range.mpr hu.1), card_range]
      omega
    obtain ⟨r1, q1, r2, q2, q12⟩ := one_lt_card.mp this
    simp only [hF, mem_erase, mem_range] at q1 q2
    exact ⟨r1, r2, ⟨q1.2.2, q1.2.1, q1.1⟩, ⟨q2.2.2, q2.2.1, q2.1⟩, q12⟩
  exact p12 ((meet r1 p1.1 p1.2.1 p1.2.2).trans (meet r2 p2.1 p2.2.1 p2.2.2).symm)

/-- The variable slots of a mixed word, as its pitch data. -/
private theorem mixed_slots (hMC : MixedCommonOuterStatement) {C : Diagram}
    (hC : IsConnectedSkew C) {f : ℕ} (ho : IsOrientedWord C hC f) {m : Label}
    (hm : MixedOn C f m) : ∃ r1 r2, r1 ≠ r2 ∧ PitchData C f (m, r1) (m, r2) ∧
      ∀ r, (m, r) ∈ diagramVariesSet C f → r = r1 ∨ r = r2 := by
  obtain ⟨v1, v2, d⟩ := exists_pitchData_mixed hMC hC ho ⟨m, hm⟩
  obtain ⟨a, b, hab⟩ := hm
  have varies : ∀ v, v = v1 ∨ v = v2 → v ∈ diagramVariesSet C f := by
    intro v hv
    have vs : v.2 < f := by
      rcases hv with h | h <;> rw [h]
      exacts [d.lt1, d.lt2]
    obtain ⟨i1, a1, -, -, -, m1, -, u1, -⟩ := d.two v hv 1 (Or.inr rfl)
    obtain ⟨i0, a0, -, -, -, m0, -, u0, -⟩ := d.two v hv 0 (Or.inl rfl)
    refine mem_variesSet.mpr ⟨vs, ?_⟩
    by_contra hc
    have const := not_varies_iff.mp hc i1 i0 a1 a0 m1 m0
    have e : SkewRestorationClock.Words.support (wordX C) (wordY C) v.1 i1
        = SkewRestorationClock.Words.support (wordX C) (wordY C) v.1 i0 := by
      cases hv1 : v.1 <;> rw [hv1] at const <;> simp only [word] at const <;>
        simp only [SkewRestorationClock.Words.support, const]
    exact one_ne_zero (u1.symm.trans (e.trans u0))
  have v12 : ({v1, v2} : Finset (Label × ℕ)) = diagramVariesSet C f := by
    refine eq_of_subset_of_card_le (fun v hv => ?_) ?_
    · rw [mem_insert, mem_singleton] at hv
      exact varies v hv
    · rw [card_pair d.ne, hab]; exact card_le_two
  have lab : ∀ v, v = v1 ∨ v = v2 → v.1 = m := by
    intro v hv
    have h := varies v hv
    rw [hab, mem_insert, mem_singleton] at h
    rcases h with h | h <;> rw [h]
  have e1 : v1 = (m, v1.2) := Prod.ext (lab v1 (Or.inl rfl)) rfl
  have e2 : v2 = (m, v2.2) := Prod.ext (lab v2 (Or.inr rfl)) rfl
  refine ⟨v1.2, v2.2, fun h => d.ne (e1.trans (h ▸ e2.symm)), e1 ▸ e2 ▸ d, fun r hr => ?_⟩
  rw [← v12, mem_insert, mem_singleton] at hr
  exact hr.imp (congrArg Prod.snd) (congrArg Prod.snd)

/-- **`OppositeMixedStatement`**, given the common outer. -/
theorem oppositeMixed_of (hMC : MixedCommonOuterStatement) : OppositeMixedStatement := by
  intro C C' hC hC' f e hs ho ho' l l' hll hm hm' x y h1 h2 hd hco
  have hf : 2 ≤ f := ho.1
  have he : 2 ≤ e := ho'.1
  wlog hef : e < f generalizing C C' f e l l' x y with H
  · have : f < e := by
      rcases Nat.lt_or_ge f e with h | h
      · exact h
      have : f = e := by omega
      rw [this, Nat.coprime_self] at hco
      omega
    exact H C' C hC' hC e f hs.symm ho' ho l' l hll.symm hm' hm y x h2 h1
      (by rw [Nat.dist_comm, hs]; exact hd) (Nat.Coprime.symm hco) he hf this
  obtain ⟨u1, u2, u12, d, only⟩ := mixed_slots hMC hC ho hm
  obtain ⟨v1, v2, v12, d', only'⟩ := mixed_slots hMC hC' ho' hm'
  set L := span C with hL
  have other : l' = l.swap := by
    cases l <;> cases l' <;> first | rfl | exact absurd rfl hll
  have bin : ∀ (E : Diagram), IsConnectedSkew E → span E = L → ∀ (k : Label), ∀ i ≤ L,
      SkewRestorationClock.Words.support (wordX E) (wordY E) k i = 0 ∨
        SkewRestorationClock.Words.support (wordX E) (wordY E) k i = 1 := fun E hE hsE k i hi =>
    support_binary (closedWord_wordX_wordY hE) k (hsE.symm ▸ hi)
  -- a label without variable residues is periodic
  have per : ∀ (E : Diagram) (p : ℕ), 0 < p → span E = L → ∀ (k : Label),
      (∀ r, (k, r) ∉ diagramVariesSet E p) → ∀ i ≤ L,
      SkewRestorationClock.Words.support (wordX E) (wordY E) k (i % p)
        = SkewRestorationClock.Words.support (wordX E) (wordY E) k i := by
    intro E p hp hsE k nv i hi
    have const := not_varies_iff.mp fun hc => nv (i % p)
      (mem_variesSet.mpr ⟨Nat.mod_lt _ hp, hc⟩)
    have := const (i % p) i ((Nat.mod_le _ _).trans (hsE.symm ▸ hi)) (hsE.symm ▸ hi)
      (Nat.mod_mod _ _) rfl
    cases k <;> simp only [word] at this <;> simp only [SkewRestorationClock.Words.support, this]
  have nvC : ∀ r, (l', r) ∉ diagramVariesSet C f := by
    intro r h
    obtain ⟨a, b, hab⟩ := hm
    rw [hab, mem_insert, mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact hll h.symm
  have nvC' : ∀ r, (l, r) ∉ diagramVariesSet C' e := by
    intro r h
    obtain ⟨a, b, hab⟩ := hm'
    rw [hab, mem_insert, mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact hll h
  have heads : ∀ (E : Diagram) (k : Label),
      SkewRestorationClock.Words.support (wordX E) (wordY E) k 0 = 1 := by
    intro E k
    cases k <;> simp [SkewRestorationClock.Words.support, wordX_zero, wordY_zero]
  have caps : ∀ (E : Diagram), IsConnectedSkew E → span E = L → ∀ (k : Label),
      SkewRestorationClock.Words.support (wordX E) (wordY E) k L = 0 := by
    intro E hE hsE k
    have c := (closedWord_wordX_wordY hE).cap_span
    rw [hsE] at c
    cases k <;> simp [SkewRestorationClock.Words.support, c.1, c.2]
  -- the two disagreements, tagged by their label
  set tag : Label × ℕ → Bool × ℕ := fun v => (decide (v.1 = l), v.2) with htag
  have err : ∀ (k : Label), ∀ i ≤ L,
      SkewRestorationClock.Words.support (wordX C) (wordY C) k i
        ≠ SkewRestorationClock.Words.support (wordX C') (wordY C') k i →
      tag (k, i) = tag x ∨ tag (k, i) = tag y := by
    intro k i hi hne
    have a := bin C hC rfl k i hi
    have b := bin C' hC' hs k i hi
    rcases a with a | a
    · have : (k, i) ∈ losses C' C := mem_losses.mpr ⟨by omega, by omega, a⟩
      exact Or.inr (congrArg tag (mem_singleton.mp (h2 ▸ this)))
    · have : (k, i) ∈ losses C C' := mem_losses.mpr ⟨by omega, a, by omega⟩
      exact Or.inl (congrArg tag (mem_singleton.mp (h1 ▸ this)))
  have e0 : f * 0 = 0 := rfl
  refine false_of_opposite (s := f) (t := e) (L := L) (u1 := u1) (u2 := u2) (v1 := v1)
    (v2 := v2) he hef hco
    (a := fun k => SkewRestorationClock.Words.support (wordX C) (wordY C) l k)
    (a' := fun k => SkewRestorationClock.Words.support (wordX C) (wordY C) l' (k % f))
    (b := fun k => SkewRestorationClock.Words.support (wordX C') (wordY C') l (k % e))
    (b' := fun k => SkewRestorationClock.Words.support (wordX C') (wordY C') l' k)
    (fun k => bin C' hC' hs l _ (by
      have := Nat.mod_lt k (show 0 < e by omega); have := d'.three; omega))
    ⟨d.lt1, d.lt2, u12⟩ ⟨d'.lt1, d'.lt2, v12⟩ ⟨d.le1, d.le2⟩ (hs ▸ ⟨d'.le1, d'.le2⟩)
    ⟨d.full (v := (l, u1)) (Or.inl rfl), d.full (v := (l, u2)) (Or.inr rfl)⟩
    (fun k hk n1 n2 => ?_) (fun k => by simp only [Nat.add_mod_right])
    (fun k => by simp only [Nat.add_mod_right]) (fun k hk n1 n2 => ?_) (fun u hu z hz => ?_)
    (by rw [Nat.zero_mod]; exact heads C l') ?_ (by rw [Nat.zero_mod]; exact heads C' l) ?_
    ⟨d'.head (l', v1) (Or.inl rfl), d'.head (l', v2) (Or.inr rfl)⟩
    (hs ▸ ⟨d'.tail (l', v1) (Or.inl rfl), d'.tail (l', v2) (Or.inr rfl)⟩)
    (x := tag x) (y := tag y) (fun k hk hne => ?_) (fun k hk hne => ?_)
  · have nm : (l, k % f) ∉ diagramVariesSet C f := fun h => (only _ h).elim n1 n2
    have const := not_varies_iff.mp fun hc => nm
      (mem_variesSet.mpr ⟨Nat.mod_lt _ (by omega), hc⟩)
    have := const k (k % f) hk ((Nat.mod_le _ _).trans hk) rfl (Nat.mod_mod _ _)
    cases hl' : l <;> rw [hl'] at this <;> simp only [word] at this <;>
      simp only [SkewRestorationClock.Words.support, this]
  · have nm : (l', k % e) ∉ diagramVariesSet C' e := fun h => (only' _ h).elim n1 n2
    have const := not_varies_iff.mp fun hc => nm
      (mem_variesSet.mpr ⟨Nat.mod_lt _ (by omega), hc⟩)
    have := const k (k % e) (hs.symm ▸ hk) ((Nat.mod_le _ _).trans (hs.symm ▸ hk)) rfl
      (Nat.mod_mod _ _)
    cases hl' : l' <;> rw [hl'] at this <;> simp only [word] at this <;>
      simp only [SkewRestorationClock.Words.support, this]
  · have hv : (l, u) = (l, u1) ∨ (l, u) = (l, u2) := by
      rcases hu with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    exact d.two (l, u) hv z hz
  · change SkewRestorationClock.Words.support (wordX C) (wordY C) l' (L % f) = 0
    rw [per C f (by omega) rfl l' nvC L le_rfl]
    exact caps C hC rfl l'
  · change SkewRestorationClock.Words.support (wordX C') (wordY C') l (L % e) = 0
    rw [per C' e (by omega) hs l nvC' L le_rfl]
    exact caps C' hC' hs l
  · change SkewRestorationClock.Words.support (wordX C) (wordY C) l k
        ≠ SkewRestorationClock.Words.support (wordX C') (wordY C') l (k % e) at hne
    rw [per C' e (by omega) hs l nvC' k hk] at hne
    have := err l k hk hne
    simpa only [htag, decide_true] using this
  · change SkewRestorationClock.Words.support (wordX C) (wordY C) l' (k % f)
        ≠ SkewRestorationClock.Words.support (wordX C') (wordY C') l' k at hne
    rw [per C f (by omega) rfl l' nvC k hk] at hne
    have := err l' k hk hne
    simpa only [htag, decide_eq_false hll.symm] using this

/-- **The relocation claim** from the two cited companion statements. -/
theorem relocationStatement_of_cited (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) (N : ℕ) : RelocationStatement N :=
  relocationStatement_of_sibling hfix hfaith
    (oppositeMixed_of (mixedCommonOuter_of hfix hfaith)) N

end SkewExistenceAyb.Induction
