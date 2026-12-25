/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.CoprimeMixed

/-!
# `subsec:relocation`: one ordinary and one mixed mark, both disagreements on the fixed label

For an ordinary pitch above a mixed pitch of at least three: every residue of the mixed pitch has
two witnesses avoiding the variable residue of the ordinary word, and the two disagreements cannot
serve the two jumps of the mixed label.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words Finset

/-- **Two witnesses**: for coprime `2 <= m < n` and a residue `v` modulo `n` with `v + 3 n <= L`,
each residue class modulo `m` has two starts `k` with `k + n <= L` off `v` modulo `n`. -/
theorem exists_two_witnesses {m n L v : ℕ} (hm : 2 ≤ m) (hmn : m < n) (hco : Nat.Coprime m n)
    (hL : v + 3 * n ≤ L) {r : ℕ} (hr : r < m) :
    ∃ k1 k2, k1 % m = r ∧ k2 % m = r ∧ k1 + n ≤ L ∧ k2 + n ≤ L ∧ k1 % n ≠ v ∧ k2 % n ≠ v ∧
      k1 ≠ k2 := by
  have hm0 : 0 < m := by omega
  have ndvd : ∀ d, 0 < d → d < n → ∀ k, k % n = v → (k + d) % n ≠ v := by
    intro d hd hdn k hk e'
    have h0 : (k + d) % n = (k + 0) % n := by rw [Nat.add_zero, e', hk]
    have : d % n = 0 := Nat.ModEq.add_left_cancel' k h0
    rw [Nat.mod_eq_of_lt hdn] at this
    omega
  have ndvd2 : ∀ k, k % n = v → (k + 2 * m) % n ≠ v := by
    intro k hk e'
    have h0 : (k + 2 * m) % n = (k + 0) % n := by rw [Nat.add_zero, e', hk]
    have h1 : 2 * m % n = 0 := Nat.ModEq.add_left_cancel' k h0
    have : n ∣ 2 := (Nat.Coprime.symm hco).dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h1)
    have := Nat.le_of_dvd two_pos this
    omega
  have r0 : r % m = r := Nat.mod_eq_of_lt hr
  have r1 : (r + m) % m = r := by rw [Nat.add_mod_right, r0]
  by_cases good : r % n ≠ v ∧ (r + m) % n ≠ v
  · exact ⟨r, r + m, r0, r1, by omega, by omega, good.1, good.2, by omega⟩
  obtain ⟨k0, k0r, k0t, k0b⟩ : ∃ k0, k0 % m = r ∧ k0 % n = v ∧ k0 < 2 * m := by
    by_cases x : r % n = v
    · exact ⟨r, r0, x, by omega⟩
    · exact ⟨r + m, r1, by_contra fun y => good ⟨x, y⟩, by omega⟩
  have vn : v < n := k0t ▸ Nat.mod_lt _ (by omega)
  have k0f : v + n * (k0 / n) = k0 := k0t ▸ Nat.mod_add_div k0 n
  have q2 : k0 / n < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    omega
  rcases Nat.lt_or_ge (k0 / n) 1 with q | q
  · have : k0 / n = 0 := Nat.lt_one_iff.mp q
    rw [this, Nat.mul_zero] at k0f
    refine ⟨k0 + m, k0 + 2 * m, by rw [Nat.add_mod_right, k0r], by
      rw [Nat.add_mul_mod_self_right, k0r], by omega, by omega,
      ndvd m hm0 hmn k0 k0t, ndvd2 k0 k0t, by omega⟩
  · have : k0 / n = 1 := by omega
    rw [this, Nat.mul_one] at k0f
    have sk : m ≤ k0 := by omega
    refine ⟨k0 - m, k0 + m, by rw [← k0r, ← Nat.mod_eq_sub_mod sk], by
      rw [Nat.add_mod_right, k0r], by omega, by omega, ?_, ndvd m hm0 hmn k0 k0t, by omega⟩
    intro e'
    have := ndvd m hm0 hmn (k0 - m) e'
    rw [Nat.sub_add_cancel sk] at this
    exact this k0t

/-- A variable slot is full: its residue admits three whole periods. -/
theorem PitchData.full {C : Diagram} {f : ℕ} {v1 v2 : Label × ℕ} (d : PitchData C f v1 v2)
    {v : Label × ℕ} (hv : v = v1 ∨ v = v2) : v.2 + 3 * f ≤ span C := by
  have vf : v.2 < f := by
    rcases hv with h | h <;> rw [h]
    exacts [d.lt1, d.lt2]
  obtain ⟨i1, a1, j1, b1, n1, m1, m1', u1, u1'⟩ := d.two v hv 1 (Or.inr rfl)
  obtain ⟨i0, a0, j0, b0, n0, m0, m0', u0, u0'⟩ := d.two v hv 0 (Or.inl rfl)
  by_contra hcon
  have site : ∀ i ≤ span C, i % f = v.2 → i = v.2 ∨ i = v.2 + f ∨ i = v.2 + 2 * f := by
    intro i hi hm
    have e := Nat.mod_add_div i f
    rw [hm] at e
    have q : i / f < 3 := by
      refine Nat.lt_of_mul_lt_mul_left (a := f) ?_
      omega
    generalize i / f = n at e q
    have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl | rfl <;> omega
  have d10 : ∀ i j, SkewRestorationClock.Words.support (wordX C) (wordY C) v.1 i = 1 →
      SkewRestorationClock.Words.support (wordX C) (wordY C) v.1 j = 0 → i ≠ j := by
    intro i j h1' h0' h
    rw [h, h0'] at h1'
    exact zero_ne_one h1'
  have := site i1 a1 m1
  have := site j1 b1 m1'
  have := site i0 a0 m0
  have := site j0 b0 m0'
  have := d10 i1 i0 u1 u0
  have := d10 i1 j0 u1 u0'
  have := d10 j1 i0 u1' u0
  have := d10 j1 j0 u1' u0'
  omega

/-- A `t`-periodic word, `t >= 3`, with two witnesses at each residue against an `s`-step of the
other word, and one disagreement of each sign, is constant. -/
theorem eq_const_of_witnesses {s t l p q : ℕ} (ht : 3 ≤ t) (hco : Nat.Coprime s t)
    {a b : ℕ → ℤ} (ha : ∀ k < l, a k = 0 ∨ a k = 1) (hb : ∀ k, b k = 0 ∨ b k = 1)
    (pb : Function.Periodic b t)
    (wit : ∀ r < t, ∃ k1 k2, k1 % t = r ∧ k2 % t = r ∧ k1 + s < l ∧ k2 + s < l ∧
      a (k1 + s) = a k1 ∧ a (k2 + s) = a k2 ∧ k1 ≠ k2)
    (hp : ∀ k < l, a k = 1 → b k = 0 → k = p) (hq : ∀ k < l, a k = 0 → b k = 1 → k = q) :
    ∀ k, b k = b 0 := by
  have ht0 : 0 < t := by omega
  by_contra nonconst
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
  obtain ⟨ρ2, h2t, h21, j2⟩ := second
  obtain ⟨k1, k2, m1, m2, l1, l2, a1, a2, n12⟩ := wit ρ1 h1t
  obtain ⟨k3, k4, m3, m4, l3, l4, a3, a4, n34⟩ := wit ρ2 h2t
  set K : Finset ℕ := {k1, k2, k3, k4} with hK
  have n13 : k1 ≠ k3 := fun e => h21 (by rw [← m1, ← m3, e])
  have n14 : k1 ≠ k4 := fun e => h21 (by rw [← m1, ← m4, e])
  have n23 : k2 ≠ k3 := fun e => h21 (by rw [← m2, ← m3, e])
  have n24 : k2 ≠ k4 := fun e => h21 (by rw [← m2, ← m4, e])
  have Kcard : K.card = 4 := by
    rw [hK, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
      card_singleton] <;> simp only [mem_insert, mem_singleton] <;> omega
  have Kmem : ∀ k ∈ K, b (k + s) ≠ b k ∧ k + s < l ∧ a (k + s) = a k ∧
      (k % t = ρ1 ∨ k % t = ρ2) := by
    intro k hk
    simp only [hK, mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact ⟨(jmod _).mpr (by rw [m1]; exact j1), l1, a1, Or.inl m1⟩
    · exact ⟨(jmod _).mpr (by rw [m2]; exact j1), l2, a2, Or.inl m2⟩
    · exact ⟨(jmod _).mpr (by rw [m3]; exact j2), l3, a3, Or.inr m3⟩
    · exact ⟨(jmod _).mpr (by rw [m4]; exact j2), l4, a4, Or.inr m4⟩
  have err : ∀ m < l, a m ≠ b m → (m = p ∧ a p = 1 ∧ b p = 0) ∨ (m = q ∧ a q = 0 ∧ b q = 1) := by
    intro m hm hne
    rcases ha m hm with h | h <;> rcases hb m with h' | h'
    · exact absurd (h.trans h'.symm) hne
    · have e := hq m hm h h'
      subst e
      exact Or.inr ⟨rfl, h, h'⟩
    · have e := hp m hm h h'
      subst e
      exact Or.inl ⟨rfl, h, h'⟩
    · exact absurd (h.trans h'.symm) hne
  have served : ∀ k ∈ K, ((k = p ∨ k + s = p) ∧ a p = 1 ∧ b p = 0) ∨
      ((k = q ∨ k + s = q) ∧ a q = 0 ∧ b q = 1) := by
    intro k hk
    obtain ⟨hj, hkl, ak, -⟩ := Kmem k hk
    have : a k ≠ b k ∨ a (k + s) ≠ b (k + s) := by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      exact hj (by rw [← hc.2, ← hc.1, ak])
    rcases this with h | h
    · rcases err k (by omega) h with ⟨e, x⟩ | ⟨e, x⟩
      · exact Or.inl ⟨Or.inl e, x⟩
      · exact Or.inr ⟨Or.inl e, x⟩
    · rcases err (k + s) hkl h with ⟨e, x⟩ | ⟨e, x⟩
      · exact Or.inl ⟨Or.inr e, x⟩
      · exact Or.inr ⟨Or.inr e, x⟩
  set T : Finset ℕ := {p, p - s, q, q - s} with hT
  have KT : K ⊆ T := by
    intro k hk
    simp only [hT, mem_insert, mem_singleton]
    rcases served k hk with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have Tcard : T.card ≤ 4 := card_le_four
  have eKT : K = T := eq_of_subset_of_card_le KT (by omega)
  have four : T.card = 4 := eKT ▸ Kcard
  have d : p ≠ p - s ∧ p ≠ q ∧ p ≠ q - s ∧ p - s ≠ q ∧ p - s ≠ q - s ∧ q ≠ q - s := by
    have three : ∀ x y z : ℕ, T = {x, y, z} → False := by
      intro x y z e
      have := card_le_three (a := x) (b := y) (c := z)
      rw [← e] at this
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e
    · exact three p q (q - s) (by ext v; simp only [hT, mem_insert, mem_singleton]; omega)
    · exact three p (p - s) (q - s) (by ext v; simp only [hT, mem_insert, mem_singleton]; omega)
    · exact three p (p - s) q (by ext v; simp only [hT, mem_insert, mem_singleton]; omega)
    · exact three p (p - s) (q - s) (by ext v; simp only [hT, mem_insert, mem_singleton]; omega)
    · exact three p (p - s) q (by ext v; simp only [hT, mem_insert, mem_singleton]; omega)
    · exact three p (p - s) q (by ext v; simp only [hT, mem_insert, mem_singleton]; omega)
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := d
  have mT : ∀ v ∈ T, v ∈ K := fun v hv => eKT ▸ hv
  have m1' : p ∈ T := by simp [hT]
  have m2' : p - s ∈ T := by simp [hT]
  have m3' : q ∈ T := by simp [hT]
  have m4' : q - s ∈ T := by simp [hT]
  have pf : a p = 1 ∧ b p = 0 := by
    by_contra hn
    have : K ⊆ {q, q - s} := by
      intro k hk
      simp only [mem_insert, mem_singleton]
      rcases served k hk with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h hn
      · omega
    have := (card_le_card this).trans card_le_two
    omega
  have qf : a q = 0 ∧ b q = 1 := by
    by_contra hn
    have : K ⊆ {p, p - s} := by
      intro k hk
      simp only [mem_insert, mem_singleton]
      rcases served k hk with ⟨h, -⟩ | ⟨-, h⟩
      · omega
      · exact absurd h hn
    have := (card_le_card this).trans card_le_two
    omega
  have sp : s ≤ p := by
    rcases served _ (mT _ m2') with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have sq : s ≤ q := by
    rcases served _ (mT _ m4') with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have shift : ∀ v, s ≤ v → (v - s) % t ≠ v % t := by
    intro v hv e
    have h : (v - s) ≡ (v - s) + s [MOD t] := by
      rw [Nat.sub_add_cancel hv]; exact e
    have : s ≡ 0 [MOD t] := (Nat.ModEq.add_left_cancel' (v - s) (by simpa using h)).symm
    have h1 : t ∣ s := (Nat.modEq_zero_iff_dvd).mp this
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm hco) h1
    omega
  have r1 := (Kmem _ (mT _ m1')).2.2.2
  have r2 := (Kmem _ (mT _ m2')).2.2.2
  have r3 := (Kmem _ (mT _ m3')).2.2.2
  have r4 := (Kmem _ (mT _ m4')).2.2.2
  have n1 := shift p sp
  have n3 := shift q sq
  have pe : ∀ u v : ℕ, u % t = v % t → b u = b v := fun u v h => by
    rw [← pb.map_mod_nat u, h, pb.map_mod_nat]
  have cases' : q % t = p % t ∨ (q % t = (p - s) % t ∧ (q - s) % t = p % t) := by
    omega
  rcases cases' with h | ⟨h, h'⟩
  · have := pe q p h
    omega
  · have e1 : q ≡ p - s [MOD t] := h
    have e2 : q - s ≡ p [MOD t] := h'
    have e3 := e2.add_right s
    rw [Nat.sub_add_cancel sq] at e3
    have e4 := (e3.symm.trans e1).add_right s
    rw [Nat.sub_add_cancel sp, Nat.add_assoc] at e4
    have e5 : s + s ≡ 0 [MOD t] := Nat.ModEq.add_left_cancel' p (by simpa using e4)
    have h1 : t ∣ 2 * s := by
      rw [Nat.two_mul]; exact (Nat.modEq_zero_iff_dvd).mp e5
    have := Nat.le_of_dvd two_pos ((Nat.Coprime.symm hco).dvd_of_dvd_mul_right h1)
    omega

/-- **One ordinary, one mixed, the ordinary pitch above the mixed one**, at least three: the
pitches are not coprime, when both disagreements lie on the fixed label of the mixed mark. -/
theorem not_coprime_of_ordinary_above {E C : Diagram} (hE : IsConnectedSkew E)
    (hC : IsConnectedSkew C) (hs : span C = span E) {s t : ℕ} (ht : 3 ≤ t) (hts : t < s)
    {v1 v2 : Label × ℕ} (d : PitchData E s v1 v2) {l : Label} {r : ℕ}
    (hr : ∀ v, v = v1 ∨ v = v2 → v.1 = l → v = (l, r)) (hrv : (l, r) = v1 ∨ (l, r) = v2)
    (nv : ∀ r', (l, r') ∉ diagramVariesSet C t) {x y : Label × ℕ}
    (h1 : losses E C ⊆ {x}) (h2 : losses C E ⊆ {y}) : ¬ Nat.Coprime s t := by
  intro hco
  have full := d.full hrv
  set a : ℕ → ℤ := fun k => SkewRestorationClock.Words.support (wordX E) (wordY E) l k with ha
  set b : ℕ → ℤ := fun k => SkewRestorationClock.Words.support (wordX C) (wordY C) l (k % t)
    with hb
  have per : ∀ k ≤ span E, b k = SkewRestorationClock.Words.support (wordX C) (wordY C) l k := by
    intro k hk
    have const := not_varies_iff.mp fun hc => nv (k % t)
      (mem_variesSet.mpr ⟨Nat.mod_lt _ (by omega), hc⟩)
    have := const (k % t) k ((Nat.mod_le _ _).trans (hs ▸ hk)) (hs ▸ hk) (Nat.mod_mod _ _) rfl
    cases l <;> simp only [word] at this <;>
      simp only [hb, SkewRestorationClock.Words.support, this]
  have aa : ∀ k < span E + 1, a k = 0 ∨ a k = 1 := fun k hk =>
    support_binary (closedWord_wordX_wordY hE) l (by omega)
  have bb : ∀ k, b k = 0 ∨ b k = 1 := fun k =>
    support_binary (closedWord_wordX_wordY hC) l (by
      have := Nat.mod_lt k (show 0 < t by omega); have := d.three; omega)
  have pb : Function.Periodic b t := fun k => by rw [hb]; simp only [Nat.add_mod_right]
  have pa : ∀ k ≤ span E, k % s ≠ r → a k = a (k % s) := by
    intro k hk hne
    have n1 : (l, k % s) ≠ v1 := fun e => by
      have := hr v1 (Or.inl rfl) (by rw [← e])
      exact hne (congrArg Prod.snd (e.trans this))
    have n2 : (l, k % s) ≠ v2 := fun e => by
      have := hr v2 (Or.inr rfl) (by rw [← e])
      exact hne (congrArg Prod.snd (e.trans this))
    exact d.const l k hk (k % s) ((Nat.mod_le _ _).trans hk) (Nat.mod_mod _ _).symm n1 n2
  have const := eq_const_of_witnesses (l := span E + 1) (p := x.2) (q := y.2) ht hco aa bb pb
    (fun ρ hρ => by
      obtain ⟨k1, k2, m1, m2, l1, l2, a1, a2, ne⟩ :=
        exists_two_witnesses (m := t) (n := s) (L := span E) (v := r) (by omega) hts hco.symm
          full hρ
      have step : ∀ k, k + s ≤ span E → k % s ≠ r → a (k + s) = a k := by
        intro k hk hne
        rw [pa _ hk (by rwa [Nat.add_mod_right]), pa k (by omega) hne, Nat.add_mod_right]
      exact ⟨k1, k2, m1, m2, by omega, by omega, step k1 l1 a1, step k2 l2 a2, ne⟩)
    (fun k hk e1 e2 => by
      have hk' : k ≤ span E := by omega
      rw [per k hk'] at e2
      have : (l, k) ∈ losses E C := mem_losses.mpr ⟨by omega, e1, e2⟩
      exact congrArg Prod.snd (mem_singleton.mp (h1 this)))
    (fun k hk e1 e2 => by
      have hk' : k ≤ span E := by omega
      rw [per k hk'] at e2
      have : (l, k) ∈ losses C E := mem_losses.mpr ⟨by omega, e2, e1⟩
      exact congrArg Prod.snd (mem_singleton.mp (h2 this)))
  -- the mixed label starts at `1` and ends at `0`
  have c0 : b 0 = 1 := by
    rw [per 0 (Nat.zero_le _)]
    cases l <;> simp [SkewRestorationClock.Words.support, wordX_zero, wordY_zero]
  have cN : b (span E) = 0 := by
    rw [per _ le_rfl, ← hs]
    have c := (closedWord_wordX_wordY hC).cap_span
    cases l <;> simp [SkewRestorationClock.Words.support, c.1, c.2]
  have := const (span E)
  omega

end SkewExistenceAyb.Induction
