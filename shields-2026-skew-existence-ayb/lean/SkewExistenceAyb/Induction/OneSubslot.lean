/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.Relocation

/-!
# `subsec:relocation`: a `g`-slot with one variable subslot

A word `s`-periodic except on one residue class, which is variable, against a `t`-periodic word,
with `s`, `t` coprime and at most one disagreement: the disagreement exists, `s = 2`, the
periodic word has one minority residue, and the length is below `4 t`.
-/

namespace SkewExistenceAyb.Induction

/-- **One variable subslot, one error.** -/
theorem one_subslot {s t l h e : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) (hco : Nat.Coprime s t)
    (hsl : 3 * s ≤ l) (htl : 3 * t ≤ l) {a b : ℕ → ℤ}
    (hb : ∀ k, b k = 0 ∨ b k = 1) (pa : ∀ k < l, k % s ≠ h → a k = a (k % s))
    (var : ∀ z : ℤ, z = 0 ∨ z = 1 → ∃ i < l, ∃ j < l, i ≠ j ∧ i % s = h ∧ j % s = h ∧
      a i = z ∧ a j = z)
    (pb : Function.Periodic b t) (err : ∀ k < l, a k ≠ b k → k = e) :
    s = 2 ∧ 2 < t ∧ e < l ∧ a e ≠ b e ∧ ∃ (μ : ℕ) (c : ℤ), μ < t ∧ (c = 0 ∨ c = 1) ∧
      (∀ k, b k = if k % t = μ then 1 - c else c) ∧ μ % 2 = h ∧ e = μ + t ∧ μ + 2 * t < l ∧
      l ≤ μ + 3 * t := by
  have hs0 : 0 < s := by omega
  have ht0 : 0 < t := by omega
  have two : ∀ u v : ℕ, u < l → v < l → u ≠ v → a u ≠ b u → a v ≠ b v → False :=
    fun u v hu hv huv eu ev => huv ((err u hu eu).trans (err v hv ev).symm)
  have modr : ∀ r m : ℕ, r < s → (r + m * s) % s = r := fun r m hr => by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have fixedv : ∀ r m : ℕ, r < s → r ≠ h → r + m * s < l → a (r + m * s) = a r := by
    intro r m hr hrh hl
    rw [pa _ hl (by rw [modr r m hr]; exact hrh), modr r m hr]
  -- `b` is not constant
  have nonconst : ¬ ∀ k, b k = b 0 := by
    intro hc
    obtain ⟨r, hr, hrh⟩ : ∃ r < s, r ≠ h := by
      by_cases hh : h = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, Ne.symm hh⟩
    obtain ⟨z, hz, hzb⟩ : ∃ z : ℤ, (z = 0 ∨ z = 1) ∧ z ≠ b 0 := by
      rcases hb 0 with x | x
      · exact ⟨1, Or.inr rfl, by omega⟩
      · exact ⟨0, Or.inl rfl, by omega⟩
    obtain ⟨i, hi, j, hj, hij, -, -, ei, ej⟩ := var z hz
    exact two i j hi hj hij (by rw [ei, hc i]; exact hzb) (by rw [ej, hc j]; exact hzb)
  have need : ∀ k, k % s ≠ h → k + s < l → b (k + s) ≠ b k → k = e ∨ k + s = e := by
    intro k hk hkl hj
    have eq : a (k + s) = a k := by
      rw [pa _ hkl (by rwa [Nat.add_mod_right]), pa k (by omega) hk, Nat.add_mod_right]
    by_cases h1 : a k = b k
    · exact Or.inr (err _ hkl fun h2 => hj (by rw [← h2, eq, h1]))
    · exact Or.inl (err k (by omega) h1)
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
  have shiftne : ∀ x j : ℕ, x < t → 0 < j → j < t → (x + j * s) % t ≠ x := by
    intro x j hx hj hjt e'
    have : (x + j * s) % t = (x + 0) % t := by rw [Nat.add_zero, e', Nat.mod_eq_of_lt hx]
    have h0 : j * s % t = 0 := Nat.ModEq.add_left_cancel' x this
    have : t ∣ j := (Nat.Coprime.symm hco).dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h0)
    have := Nat.le_of_dvd hj this
    omega
  set ρ1 := ρ0 % t with hρ1
  have j1 : b (ρ1 + s) ≠ b ρ1 := (jmod ρ0).mp hρ0
  have h1t : ρ1 < t := Nat.mod_lt _ ht0
  have second : ∃ ρ2 < t, ρ2 ≠ ρ1 ∧ b (ρ2 + s) ≠ b ρ2 := by
    by_contra hc
    push Not at hc
    have chain : ∀ j, 1 ≤ j → j ≤ t → b (ρ1 + j * s) = b (ρ1 + s) := by
      intro j hj1
      induction j, hj1 using Nat.le_induction with
      | base => intro _; rw [Nat.one_mul]
      | succ j hj ih =>
        intro hjt
        have nj : b (ρ1 + j * s + s) = b (ρ1 + j * s) := by
          by_contra hcon
          exact (jmod _).mp hcon (hc _ (Nat.mod_lt _ ht0) (shiftne ρ1 j h1t hj (by omega)))
        rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, nj, ih (by omega)]
    have h := chain t (by omega) le_rfl
    rw [Nat.mul_comm] at h
    have : b (ρ1 + s * t) = b ρ1 := by
      have := pb.nat_mul s ρ1
      simpa using this
    exact j1 (h.symm.trans this)
  -- each jump residue has a witness date in a fixed class
  have nst : ∀ k, (k + t) % s ≠ k % s := by
    intro k e'
    have : t % s = 0 := by
      have : (k + t) % s = (k + 0) % s := by rw [Nat.add_zero, e']
      exact Nat.ModEq.add_left_cancel' k this
    have := Nat.Coprime.eq_one_of_dvd hco (Nat.dvd_of_mod_eq_zero this)
    omega
  have witness : ∀ ρ < t, b (ρ + s) ≠ b ρ → ∃ k, k % t = ρ ∧ (k = e ∨ k + s = e) := by
    intro ρ hρ hj
    have m1 : (ρ + t) % t = ρ := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hρ]
    have bound : ρ + t + s < l := by omega
    by_cases hh : ρ % s = h
    · have hh' : (ρ + t) % s ≠ h := fun e' => nst ρ (e'.trans hh.symm)
      exact ⟨ρ + t, m1, need _ hh' bound ((jmod _).mpr (by rw [m1]; exact hj))⟩
    · exact ⟨ρ, Nat.mod_eq_of_lt hρ, need _ hh (by omega) hj⟩
  obtain ⟨ρ2, h2t, h21, j2⟩ := second
  obtain ⟨k1, m1, w1⟩ := witness ρ1 h1t j1
  obtain ⟨k2, m2, w2⟩ := witness ρ2 h2t j2
  have k12 : k1 ≠ k2 := fun e' => h21 (by rw [← m1, ← m2, e'])
  have se : s ≤ e := by omega
  set μ := e % t with hμ
  have μt : μ < t := Nat.mod_lt _ ht0
  have jumps : ∀ ρ < t, b (ρ + s) ≠ b ρ → ρ = μ ∨ ρ = (e - s) % t := by
    intro ρ hρ hj
    obtain ⟨k, mk, wk⟩ := witness ρ hρ hj
    rcases wk with x | x
    · exact Or.inl (by rw [← mk, x])
    · exact Or.inr (by rw [← mk, show k = e - s by omega])
  have both : (ρ1 = μ ∧ ρ2 = (e - s) % t) ∨ (ρ2 = μ ∧ ρ1 = (e - s) % t) := by
    rcases jumps ρ1 h1t j1 with x | x <;> rcases jumps ρ2 h2t j2 with y | y <;> omega
  have jμ : b (μ + s) ≠ b μ := by
    rcases both with ⟨x, -⟩ | ⟨x, -⟩
    · rw [← x]; exact j1
    · rw [← x]; exact j2
  have eμ : e % t = μ := rfl
  rcases eq_or_lt_of_le ht with t2 | t3
  · -- at `t = 2` every date jumps
    exfalso
    have all : ∀ k, b (k + s) ≠ b k := by
      intro k
      refine (jmod k).mpr ?_
      have : k % t = ρ1 ∨ k % t = ρ2 := by
        have := Nat.mod_lt k ht0
        omega
      rcases this with x | x <;> rw [x]
      exacts [j1, j2]
    have s3 : 3 ≤ s := by
      rcases Nat.lt_or_ge s 3 with x | x
      · have s2 : s = 2 := by omega
        rw [s2, ← t2] at hco
        exact absurd hco (by decide)
      · exact x
    have bad : ∀ r < s, r ≠ h → ∃ u < l, u % s = r ∧ a u ≠ b u := by
      intro r hr hrh
      have e1 : a (r + s) = a r := by
        have := fixedv r 1 hr hrh (by omega)
        rwa [Nat.one_mul] at this
      by_cases x : a r = b r
      · refine ⟨r + s, by omega, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr], fun y => ?_⟩
        exact all r (by rw [← y, e1, x])
      · exact ⟨r, by omega, Nat.mod_eq_of_lt hr, x⟩
    obtain ⟨r1, r2, a1, a2, n1, n2, n12⟩ : ∃ r1 r2, r1 < s ∧ r2 < s ∧ r1 ≠ h ∧ r2 ≠ h ∧
        r1 ≠ r2 := by
      by_cases x : h = 0
      · exact ⟨1, 2, by omega, by omega, by omega, by omega, by omega⟩
      by_cases y : h = 1
      · exact ⟨0, 2, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨0, 1, by omega, by omega, by omega, by omega, by omega⟩
    obtain ⟨u, hu, mu, eu⟩ := bad r1 a1 n1
    obtain ⟨v, hv, mv, ev⟩ := bad r2 a2 n2
    exact two u v hu hv (fun x => n12 (by rw [← mu, ← mv, x])) eu ev
  -- one minority residue
  have non : ∀ j, 1 ≤ j → j + 1 < t → b (μ + j * s + s) = b (μ + j * s) := by
    intro j hj hjt
    by_contra hcon
    have h1 := (jmod _).mp hcon
    rcases jumps _ (Nat.mod_lt _ ht0) h1 with x | x
    · exact shiftne μ j μt hj (by omega) x
    · have e1 : (μ + j * s) ≡ (e - s) [MOD t] := x
      have e2 := e1.add_right s
      rw [Nat.sub_add_cancel se] at e2
      have e3 : (μ + (j + 1) * s) % t = μ := by
        rw [show μ + (j + 1) * s = μ + j * s + s by ring]
        exact e2.trans eμ
      exact shiftne μ (j + 1) μt (by omega) hjt e3
  set c := b (μ + s) with hc
  have along : ∀ j, 1 ≤ j → j < t → b (μ + j * s) = c := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; rw [Nat.one_mul]
    | succ j hj ih =>
      intro hjt
      rw [show μ + (j + 1) * s = μ + j * s + s by ring, non j hj hjt, ih (by omega)]
  have major : ∀ x < t, x ≠ μ → b x = c := by
    intro x hx hxμ
    have inj : Set.InjOn (fun j => (μ + j * s) % t) (Finset.range t) := by
      intro u hu v hv e'
      have h0 : u * s % t = v * s % t := Nat.ModEq.add_left_cancel' μ e'
      have : u ≡ v [MOD t] :=
        Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.symm hco) h0
      exact Nat.ModEq.eq_of_lt_of_lt this (Finset.mem_range.mp hu) (Finset.mem_range.mp hv)
    have sub : (Finset.range t).image (fun j => (μ + j * s) % t) = Finset.range t := by
      refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_range.mpr (Nat.mod_lt _ ht0)
      · rw [Finset.card_image_of_injOn inj]
    have : x ∈ (Finset.range t).image (fun j => (μ + j * s) % t) := by
      rw [sub]; exact Finset.mem_range.mpr hx
    obtain ⟨j, hj, ej⟩ := Finset.mem_image.mp this
    have hj' := Finset.mem_range.mp hj
    have j0 : 1 ≤ j := by
      by_contra y
      have : j = 0 := by omega
      rw [this, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt μt] at ej
      exact hxμ ej.symm
    rw [← ej, pb.map_mod_nat]
    exact along j j0 hj'
  have cbin : c = 0 ∨ c = 1 := hb _
  have bμ : b μ = 1 - c := by
    have : b μ ≠ c := fun x => jμ (by rw [x])
    rcases hb μ with x | x <;> omega
  have bform : ∀ k, b k = if k % t = μ then 1 - c else c := by
    intro k
    rw [← pb.map_mod_nat k]
    split
    next x => rw [x, bμ]
    next x => exact major _ (Nat.mod_lt _ ht0) x
  have μk : ∀ m, b (μ + m * t) = 1 - c := by
    intro m
    rw [bform, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt μt, ite_eq_left rfl]
  have nμ : 1 - c ≠ c := by omega
  -- the fixed classes carry the majority value
  have fixc : ∀ r < s, r ≠ h → a r = c := by
    intro r hr hrh
    have val : ∀ m ≤ 2, a (r + m * s) = a r := fun m hm => fixedv r m hr hrh (by
      have : m * s ≤ 2 * s := Nat.mul_le_mul_right s hm
      omega)
    have lt : ∀ m ≤ 2, r + m * s < l := fun m hm => by
      have : m * s ≤ 2 * s := Nat.mul_le_mul_right s hm
      omega
    have off : ∀ u v : ℕ, u < v → v ≤ 2 → (r + u * s) % t = μ → (r + v * s) % t = μ → False := by
      intro u v huv hv eu ev
      have h0 : (r + u * s + (v - u) * s) % t = (r + u * s) % t := by
        rw [show r + u * s + (v - u) * s = r + v * s by
          rw [Nat.add_assoc, ← Nat.add_mul]; congr 2; omega, ev, eu]
      have x := shiftne ((r + u * s) % t) (v - u) (Nat.mod_lt _ ht0) (by omega) (by omega)
      exact x (by rw [Nat.mod_add_mod]; exact h0)
    have maj : ∀ m ≤ 2, (r + m * s) % t ≠ μ → a (r + m * s) = b (r + m * s) → a r = c := by
      intro m hm x y
      rw [← val m hm, y, bform, ite_eq_right x]
    have pick : ∃ m1 m2, m1 ≤ 2 ∧ m2 ≤ 2 ∧ m1 ≠ m2 ∧ (r + m1 * s) % t ≠ μ ∧
        (r + m2 * s) % t ≠ μ := by
      by_cases x0 : (r + 0 * s) % t = μ
      · exact ⟨1, 2, by omega, le_rfl, by omega, fun y => off 0 1 (by omega) (by omega) x0 y,
          fun y => off 0 2 (by omega) le_rfl x0 y⟩
      by_cases x1 : (r + 1 * s) % t = μ
      · exact ⟨0, 2, by omega, le_rfl, by omega, x0, fun y => off 1 2 (by omega) le_rfl x1 y⟩
      · exact ⟨0, 1, by omega, by omega, by omega, x0, x1⟩
    obtain ⟨u, v, hu, hv, huv, nu, nv⟩ := pick
    by_cases x : a (r + u * s) = b (r + u * s)
    · exact maj u hu nu x
    by_cases y : a (r + v * s) = b (r + v * s)
    · exact maj v hv nv y
    refine (two _ _ (lt u hu) (lt v hv) (fun z => huv ?_) x y).elim
    exact Nat.eq_of_mul_eq_mul_right hs0 (by omega)
  have fixall : ∀ k < l, k % s ≠ h → a k = c := fun k hk hkh => by
    rw [pa k hk hkh, fixc _ (Nat.mod_lt _ hs0) hkh]
  have minor_err : ∀ m, μ + m * t < l → (μ + m * t) % s ≠ h → a (μ + m * t) ≠ b (μ + m * t) := by
    intro m hl hh x
    rw [fixall _ hl hh, μk] at x
    exact nμ x.symm
  have lt3 : ∀ m ≤ 2, μ + m * t < l := fun m hm => by
    have : m * t ≤ 2 * t := Nat.mul_le_mul_right t hm
    omega
  have s2 : s = 2 := by
    by_contra hne
    have s3 : 3 ≤ s := by omega
    have diffc : ∀ u v : ℕ, u < v → v ≤ 2 → (μ + u * t) % s = h → (μ + v * t) % s = h → False := by
      intro u v huv hv eu ev
      have : (μ + u * t + (v - u) * t) % s = (μ + u * t + 0) % s := by
        rw [show μ + u * t + (v - u) * t = μ + v * t by
          rw [Nat.add_assoc, ← Nat.add_mul]; congr 2; omega, Nat.add_zero, ev, eu]
      have h0 : (v - u) * t % s = 0 := Nat.ModEq.add_left_cancel' _ this
      have : s ∣ v - u := hco.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h0)
      have := Nat.le_of_dvd (by omega) this
      omega
    obtain ⟨u, v, hu, hv, huv, nu, nv⟩ : ∃ u v, u ≤ 2 ∧ v ≤ 2 ∧ u ≠ v ∧ (μ + u * t) % s ≠ h ∧
        (μ + v * t) % s ≠ h := by
      by_cases x0 : (μ + 0 * t) % s = h
      · exact ⟨1, 2, by omega, le_rfl, by omega, fun y => diffc 0 1 (by omega) (by omega) x0 y,
          fun y => diffc 0 2 (by omega) le_rfl x0 y⟩
      by_cases x1 : (μ + 1 * t) % s = h
      · exact ⟨0, 2, by omega, le_rfl, by omega, x0, fun y => diffc 1 2 (by omega) le_rfl x1 y⟩
      · exact ⟨0, 1, by omega, by omega, by omega, x0, x1⟩
    refine two _ _ (lt3 u hu) (lt3 v hv) (fun z => huv ?_) (minor_err u (lt3 u hu) nu)
      (minor_err v (lt3 v hv) nv)
    exact Nat.eq_of_mul_eq_mul_right ht0 (by omega)
  subst s2
  have todd : t % 2 = 1 := by
    have := Nat.coprime_two_left.mp hco
    exact Nat.odd_iff.mp this
  have hh2 : h < 2 := by
    obtain ⟨i, -, -, -, -, m, -, -, -⟩ := var 0 (Or.inl rfl)
    omega
  have par : μ % 2 = h := by
    by_contra x
    refine two _ _ (lt3 0 (by omega)) (lt3 2 le_rfl) (by omega)
      (minor_err 0 (lt3 0 (by omega)) (by omega)) (minor_err 2 (lt3 2 le_rfl) (by omega))
  have mid : a (μ + 1 * t) ≠ b (μ + 1 * t) := minor_err 1 (lt3 1 (by omega)) (by omega)
  have ee : e = μ + t := by
    have := err _ (lt3 1 (by omega)) mid
    omega
  have short : l ≤ μ + 3 * t := by
    by_contra x
    have x' : μ + 3 * t < l := by omega
    refine two _ _ (lt3 1 (by omega)) x' (by omega) mid (minor_err 3 x' (by omega))
  refine ⟨rfl, t3, by omega, ?_, μ, c, μt, cbin, bform, par, ee, lt3 2 le_rfl, short⟩
  rw [ee, show μ + t = μ + 1 * t by ring]
  exact mid

end SkewExistenceAyb.Induction
