/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.CoprimeWitness

/-!
# `subsec:relocation`: one ordinary and one mixed mark, the remaining pitches

Both disagreements on the fixed label of the mixed mark: the ordinary pitch below the mixed one,
and the mixed pitch two away from span nine.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words Finset

/-- **Ordinary pitch below the mixed pitch**: a word `s`-periodic off one residue against a
`t`-periodic word, `3 <= s < t`, with one disagreement of each sign, less than half the length
apart, has a constant fixed part. -/
theorem fixed_const_of_below {s t L h p q : ℕ} (hs : 3 ≤ s) (hst : s < t)
    (hco : Nat.Coprime s t) (hh : h < s) (hL : 3 * t ≤ L) {a b : ℕ → ℤ}
    (ha : ∀ k ≤ L, a k = 0 ∨ a k = 1) (hb : ∀ k, b k = 0 ∨ b k = 1)
    (pa : ∀ k ≤ L, k % s ≠ h → a k = a (k % s)) (pb : Function.Periodic b t)
    (hp : ∀ k ≤ L, a k = 1 → b k = 0 → k = p) (hq : ∀ k ≤ L, a k = 0 → b k = 1 → k = q)
    (hd : 2 * Nat.dist p q < L) : ∃ z, ∀ r < s, r ≠ h → a r = z := by
  have hs0 : 0 < s := by omega
  have nst : t % s ≠ 0 := by
    intro h0
    have := Nat.Coprime.eq_one_of_dvd hco (Nat.dvd_of_mod_eq_zero h0)
    omega
  have mods : ∀ r < s, ∀ m, (r + m * s) % s = r := fun r hr m => by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have pbt : ∀ k, b (k + t) = b k := pb
  -- a jump edge pins the two disagreements
  have jump : ∀ r < s, r ≠ h → (r + t) % s ≠ h → a r ≠ a ((r + t) % s) →
      r + 2 * s + t > L ∧ b r = a r ∧ b (r + s) ≠ a r ∧
        ((p = r + t ∧ q = r + s) ∨ (p = r + s ∧ q = r + t)) := by
    intro r hr hrh hr' hne
    set r' := (r + t) % s with hr'def
    have r's : r' < s := Nat.mod_lt _ hs0
    have val : ∀ k, k % s = r → k + t ≤ L → a k = a r ∧ a (k + t) = a r' := by
      intro k kr kL
      have m2 : (k + t) % s = r' := by rw [← Nat.mod_add_mod, kr]
      exact ⟨by rw [pa k (by omega) (by rw [kr]; exact hrh), kr],
        by rw [pa _ kL (by rw [m2]; exact hr'), m2]⟩
    have ar := ha r (by omega)
    have ar' := ha r' (by omega)
    -- the disagreement of a witness pair
    have pair : ∀ k, k % s = r → k + t ≤ L →
        (b k ≠ a r ∧ ((a r = 1 ∧ k = p) ∨ (a r = 0 ∧ k = q))) ∨
          (b k = a r ∧ ((a r = 1 ∧ k + t = q) ∨ (a r = 0 ∧ k + t = p))) := by
      intro k kr kL
      obtain ⟨v1, v2⟩ := val k kr kL
      have bk := hb k
      by_cases e : b k = a r
      · refine Or.inr ⟨e, ?_⟩
        have e' : b (k + t) = a r := by rw [pbt]; exact e
        rcases ar with z | z
        · refine Or.inr ⟨z, hp _ kL (by rw [v2]; omega) (e'.trans z)⟩
        · exact Or.inl ⟨z, hq _ kL (by rw [v2]; omega) (e'.trans z)⟩
      · refine Or.inl ⟨e, ?_⟩
        rcases ar with z | z
        · exact Or.inr ⟨z, hq k (by omega) (v1.trans z) (by omega)⟩
        · exact Or.inl ⟨z, hp k (by omega) (v1.trans z) (by omega)⟩
    have r1 : r % s = r := Nat.mod_eq_of_lt hr
    have r2 : (r + s) % s = r := by rw [Nat.add_mod_right, r1]
    have r3 : (r + 2 * s) % s = r := mods r hr 2
    have noshift : ∀ u v : ℕ, u % s = r → v % s = r → u + t ≠ v := by
      intro u v hu hv e
      have h0 : (u + t) % s = (u + 0) % s := by rw [Nat.add_zero, e, hu, hv]
      exact nst (Nat.ModEq.add_left_cancel' u h0)
    have short : r + 2 * s + t > L := by
      by_contra c
      have P1 := pair r r1 (by omega)
      have P2 := pair (r + s) r2 (by omega)
      have P3 := pair (r + 2 * s) r3 (by omega)
      have n12 := noshift r (r + s) r1 r2
      have n13 := noshift r (r + 2 * s) r1 r3
      have n23 := noshift (r + s) (r + 2 * s) r2 r3
      have n21 := noshift (r + s) r r2 r1
      have n31 := noshift (r + 2 * s) r r3 r1
      have n32 := noshift (r + 2 * s) (r + s) r3 r2
      omega
    have P1 := pair r r1 (by omega)
    have P2 := pair (r + s) r2 (by omega)
    have n12 := noshift r (r + s) r1 r2
    have n21 := noshift (r + s) r r2 r1
    have far : ¬ 2 * (s + t) < L := by omega
    have br : b r = a r := by
      rcases P1 with ⟨e1, x1⟩ | ⟨e1, x1⟩
      swap
      · exact e1
      exfalso
      rcases P2 with ⟨e2, x2⟩ | ⟨e2, x2⟩
      · omega
      · have : Nat.dist p q = s + t := by
          unfold Nat.dist
          omega
        omega
    have brs : b (r + s) ≠ a r := by
      intro e
      rcases P1 with ⟨e1, -⟩ | ⟨-, x1⟩
      · exact e1 br
      rcases P2 with ⟨e2, -⟩ | ⟨-, x2⟩
      · exact e2 e
      omega
    refine ⟨short, br, brs, ?_⟩
    rcases P1 with ⟨e1, -⟩ | ⟨-, x1⟩
    · exact absurd br e1
    rcases P2 with ⟨-, x2⟩ | ⟨e2, -⟩
    · omega
    · exact absurd e2 brs
  have edge : ∀ r < s, r ≠ h → (r + t) % s ≠ h → a r = a ((r + t) % s) := by
    intro r hr hrh hr'
    by_contra hne
    obtain ⟨short, br, brs, pq⟩ := jump r hr hrh hr' hne
    have rst : t < r + s := by omega
    have ar := ha r (by omega)
    have arb := hb (r + s)
    have v2 : a ((r + t) % s) ≠ a r := Ne.symm hne
    have ar' := ha ((r + t) % s) ((Nat.mod_le _ _).trans (by omega))
    -- the two further dates
    have off : ∀ k ≤ L, k ≠ r + t → k ≠ r + s → a k = b k := by
      intro k hk n1 n2
      have x := ha k hk
      have y := hb k
      by_contra hc
      rcases x with x | x
      · have := hq k hk x (by omega)
        omega
      · have := hp k hk x (by omega)
        omega
    have d1 : a (r + 2 * t) = a r := by
      rw [off _ (by omega) (by omega) (by omega), show r + 2 * t = r + t + t by ring, pbt, pbt, br]
    have d2 : a (r + s - t) = b (r + s) := by
      rw [off _ (by omega) (by omega) (by omega)]
      have := pbt (r + s - t)
      rw [Nat.sub_add_cancel rst.le] at this
      exact this.symm
    have c1 : (r + 2 * t) % s = h := by
      by_contra x
      have e1 : a ((r + 2 * t) % s) = a r := by rw [← pa _ (by omega) x, d1]
      have step : ((r + t) % s + t) % s = (r + 2 * t) % s := by
        rw [Nat.mod_add_mod]; congr 1; ring
      obtain ⟨-, -, -, pq'⟩ := jump ((r + t) % s) (Nat.mod_lt _ hs0) hr' (by rwa [step])
        (by rw [step, e1]; exact v2)
      have : (r + t) % s = r := by omega
      have h0 : (r + t) % s = (r + 0) % s := by rw [Nat.add_zero, this, Nat.mod_eq_of_lt hr]
      exact nst (Nat.ModEq.add_left_cancel' r h0)
    have c2 : (r + s - t) % s = h := by
      by_contra x
      set r0 := (r + s - t) % s with hr0
      have e0 : a r0 = b (r + s) := by rw [hr0, ← pa _ (by omega) x, d2]
      have step : (r0 + t) % s = r := by
        rw [hr0, Nat.mod_add_mod, Nat.sub_add_cancel rst.le, Nat.add_mod_right,
          Nat.mod_eq_of_lt hr]
      obtain ⟨-, -, -, pq'⟩ := jump r0 (Nat.mod_lt _ hs0) x (by rwa [step])
        (by rw [step, e0]; exact brs)
      have : r0 = r := by omega
      rw [this] at step
      have h0 : (r + t) % s = (r + 0) % s := by rw [Nat.add_zero, step, Nat.mod_eq_of_lt hr]
      exact nst (Nat.ModEq.add_left_cancel' r h0)
    have three : 3 * t % s = 0 := by
      have e : (r + s - t + 3 * t) % s = (r + s - t + 0) % s := by
        rw [Nat.add_zero, show r + s - t + 3 * t = r + 2 * t + s by omega, Nat.add_mod_right, c1,
          c2]
      exact Nat.ModEq.add_left_cancel' _ e
    have s3 : s ∣ 3 := hco.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero three)
    have := Nat.le_of_dvd (by omega) s3
    omega
  -- the fixed residues form one path
  set v : ℕ → ℕ := fun j => (h + j * t) % s with hv
  have vlt : ∀ j, v j < s := fun j => Nat.mod_lt _ hs0
  have vh : v 0 = h := by rw [hv]; simp [Nat.mod_eq_of_lt hh]
  have inj : ∀ i < s, ∀ j < s, v i = v j → i = j := by
    intro i hi j hj e'
    have h0 : i * t % s = j * t % s := Nat.ModEq.add_left_cancel' h e'
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_right_of_coprime hco h0) hi hj
  have nh : ∀ j, 0 < j → j < s → v j ≠ h := fun j hj hjs e' => by
    have := inj j hjs 0 hs0 (e'.trans vh.symm)
    omega
  have next : ∀ j, (v j + t) % s = v (j + 1) := by
    intro j
    change ((h + j * t) % s + t) % s = (h + (j + 1) * t) % s
    rw [Nat.mod_add_mod, show h + j * t + t = h + (j + 1) * t by ring]
  have along : ∀ j, 1 ≤ j → j < s → a (v j) = a (v 1) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; rfl
    | succ j hj ih =>
      intro hjs
      have := edge (v j) (vlt j) (nh j hj (by omega)) (by
        rw [next]; exact nh _ (by omega) hjs)
      rw [next] at this
      rw [← this, ih (by omega)]
  refine ⟨a (v 1), fun r hr hrh => ?_⟩
  have sur : (range s).image v = range s := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨j, -, rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (vlt j)
    · rw [card_image_of_injOn fun i hi j hj e' =>
        inj i (mem_range.mp hi) j (mem_range.mp hj) e']
  have : r ∈ (range s).image v := by rw [sur]; exact mem_range.mpr hr
  obtain ⟨j, hj, rfl⟩ := mem_image.mp this
  have j1 : 1 ≤ j := by
    by_contra x
    have : j = 0 := by omega
    exact hrh (by rw [this, vh])
  exact along j j1 (mem_range.mp hj)

/-- **Mixed pitch two**: a word `s`-periodic off one residue, `s >= 3` odd, cannot have one
disagreement of each sign with an alternating word, except at length nine with `s = 3`. -/
theorem false_of_alternating {s L h p q : ℕ} (hs : 3 ≤ s) (hsodd : s % 2 = 1) (hh : h < s)
    (hL : h + 3 * s ≤ L) (hex : ¬ (s = 3 ∧ L = 9)) {a b : ℕ → ℤ}
    (ha : ∀ k ≤ L, a k = 0 ∨ a k = 1) (hb : ∀ k, b k = 0 ∨ b k = 1)
    (pa : ∀ k ≤ L, k % s ≠ h → a k = a (k % s)) (pb : Function.Periodic b 2)
    (hnc : ∃ k, b k ≠ b 0)
    (hp : ∀ k ≤ L, a k = 1 → b k = 0 → k = p) (hq : ∀ k ≤ L, a k = 0 → b k = 1 → k = q) :
    False := by
  have alt : ∀ k, b (k + 1) ≠ b k := by
    intro k e
    obtain ⟨m, hm⟩ := hnc
    have two : ∀ n, b (n % 2) = b n := pb.map_mod_nat
    have e01 : b 0 = b 1 := by
      have h1 := two (k + 1)
      have h0 := two k
      rcases Nat.mod_two_eq_zero_or_one k with x | x
      · rw [x] at h0
        rw [show (k + 1) % 2 = 1 by omega] at h1
        rw [h0, h1, e]
      · rw [x] at h0
        rw [show (k + 1) % 2 = 0 by omega] at h1
        rw [h0, h1, e]
    apply hm
    rw [← two m]
    rcases Nat.mod_two_eq_zero_or_one m with x | x <;> rw [x]
    exact e01.symm
  have alts : ∀ k, b (k + s) ≠ b k := by
    intro k e
    have : b (k + s) = b (k + 1) := by
      rw [← pb.map_mod_nat (k + s), ← pb.map_mod_nat (k + 1)]
      congr 1
      omega
    exact alt k (this ▸ e)
  have served : ∀ k, k + s ≤ L → k % s ≠ h → k = p ∨ k + s = p ∨ k = q ∨ k + s = q := by
    intro k hk hkh
    have eq : a (k + s) = a k := by
      rw [pa _ hk (by rwa [Nat.add_mod_right]), pa k (by omega) hkh, Nat.add_mod_right]
    have err : ∀ m ≤ L, a m ≠ b m → m = p ∨ m = q := by
      intro m hm hne
      rcases ha m hm with x | x <;> rcases hb m with y | y
      · exact absurd (x.trans y.symm) hne
      · exact Or.inr (hq m hm x y)
      · exact Or.inl (hp m hm x y)
      · exact absurd (x.trans y.symm) hne
    by_cases h1 : a k = b k
    · have : a (k + s) ≠ b (k + s) := fun h2 => alts k (by rw [← h2, eq, h1])
      rcases err _ hk this with x | x
      · exact Or.inr (Or.inl x)
      · exact Or.inr (Or.inr (Or.inr x))
    · rcases err k (by omega) h1 with x | x
      · exact Or.inl x
      · exact Or.inr (Or.inr (Or.inl x))
  -- five fixed dates are too many
  have five : ∃ T : Finset ℕ, T.card = 5 ∧ ∀ k ∈ T, k + s ≤ L ∧ k % s ≠ h := by
    have modlt : ∀ r < s, r % s = r := fun r hr => Nat.mod_eq_of_lt hr
    have mods : ∀ r < s, (r + s) % s = r := fun r hr => by rw [Nat.add_mod_right, modlt r hr]
    rcases Nat.lt_or_ge s 5 with s5 | s5
    · have s3 : s = 3 := by omega
      subst s3
      by_cases h0 : h = 0
      · have L10 : 10 ≤ L := by omega
        refine ⟨{1, 2, 4, 5, 7}, by decide, fun k hk => ?_⟩
        simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
      by_cases h1 : h = 1
      · refine ⟨{0, 2, 3, 5, 6}, by decide, fun k hk => ?_⟩
        simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
      · refine ⟨{0, 1, 3, 4, 6}, by decide, fun k hk => ?_⟩
        simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
    · set A := (range s).erase h with hA
      have hcard : A.card = s - 1 := by
        rw [hA, card_erase_of_mem (mem_range.mpr hh), card_range]
      obtain ⟨r, hr⟩ : A.Nonempty := card_pos.mp (by omega)
      rw [hA, mem_erase, mem_range] at hr
      have new : r + s ∉ A := by
        rw [hA, mem_erase, mem_range]; omega
      obtain ⟨T, hT, hTc⟩ : ∃ T ⊆ insert (r + s) A, T.card = 5 :=
        exists_subset_card_eq (by rw [card_insert_of_notMem new]; omega)
      refine ⟨T, hTc, fun k hk => ?_⟩
      rcases mem_insert.mp (hT hk) with rfl | hk'
      · exact ⟨by omega, by rw [mods r hr.2]; exact hr.1⟩
      · rw [hA, mem_erase, mem_range] at hk'
        exact ⟨by omega, by rw [modlt k hk'.2]; exact hk'.1⟩
  obtain ⟨T, hTc, hT⟩ := five
  have sub : T ⊆ {p, p - s, q, q - s} := by
    intro k hk
    obtain ⟨h1, h2⟩ := hT k hk
    simp only [mem_insert, mem_singleton]
    rcases served k h1 h2 with x | x | x | x <;> omega
  have := (card_le_card sub).trans card_le_four
  omega

end SkewExistenceAyb.Induction
