/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.PitchOfOrdinary
import SkewExistenceAyb.Induction.SecondProperty

/-!
# `subsec:relocation`: `g = 1` with both marks ordinary, and the claim for ordinary marks

On a label with at most one disagreement, every step `r -> r + t` between fixed `s`-residues has
two disjoint witnesses, so the fixed part is constant, against the second property.  With the
case `g >= 2` this proves the relocation claim for two words with ordinary slots.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words Finset

/-- **The witness argument**: two words, periodic off one residue class each, with coprime periods
`2 <= s < t` and at most one disagreement, have a constant fixed part of the first. -/
theorem fixed_const_of_coprime {s t L h h' e : ℕ} (hs : 2 ≤ s) (hst : s < t)
    (hco : Nat.Coprime s t) (hh : h < s) (hL : h' + 3 * t ≤ L) {a b : ℕ → ℤ}
    (pa : ∀ k ≤ L, k % s ≠ h → a k = a (k % s)) (pb : ∀ k ≤ L, k % t ≠ h' → b k = b (k % t))
    (err : ∀ k ≤ L, a k ≠ b k → k = e) : ∃ z, ∀ r < s, r ≠ h → a r = z := by
  have hs0 : 0 < s := by omega
  have ndvd : ∀ m, 0 < m → m < t → ∀ k, k % t = h' → (k + m) % t ≠ h' := by
    intro m hm hmt k hk e'
    have h0 : (k + m) % t = (k + 0) % t := by rw [Nat.add_zero, e', hk]
    have : m % t = 0 := Nat.ModEq.add_left_cancel' k h0
    rw [Nat.mod_eq_of_lt hmt] at this
    omega
  have ndvd2 : ∀ k, k % t = h' → (k + 2 * s) % t ≠ h' := by
    intro k hk e'
    have h0 : (k + 2 * s) % t = (k + 0) % t := by rw [Nat.add_zero, e', hk]
    have h1 : 2 * s % t = 0 := Nat.ModEq.add_left_cancel' k h0
    have : t ∣ 2 := (Nat.Coprime.symm hco).dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h1)
    have := Nat.le_of_dvd two_pos this
    omega
  have tmod : ∀ k, (k + t) % t = k % t := fun k => Nat.add_mod_right k t
  have nst : t % s ≠ 0 := by
    intro h0
    have := Nat.Coprime.eq_one_of_dvd hco (Nat.dvd_of_mod_eq_zero h0)
    omega
  -- one witness pair suffices if it avoids the disagreement
  have use_pair : ∀ r < s, r ≠ h → (r + t) % s ≠ h → ∀ k, k % s = r → k + t ≤ L → k % t ≠ h' →
      k ≠ e → k + t ≠ e → a r = a ((r + t) % s) := by
    intro r hr hrh hr' k kr kL kt k1 k2
    have m2 : (k + t) % s = (r + t) % s := by
      rw [← Nat.mod_add_mod, kr]
    have a1 : a k = a r := by rw [pa k (by omega) (by rw [kr]; exact hrh), kr]
    have a2 : a (k + t) = a ((r + t) % s) := by rw [pa _ kL (by rw [m2]; exact hr'), m2]
    have b1 : b (k + t) = b k := by
      rw [pb _ kL (by rwa [tmod]), pb k (by omega) kt, tmod]
    have e1 : a k = b k := by
      by_contra hne; exact k1 (err k (by omega) hne)
    have e2 : a (k + t) = b (k + t) := by
      by_contra hne; exact k2 (err _ kL hne)
    rw [← a1, ← a2, e1, e2, b1]
  have edge : ∀ r < s, r ≠ h → (r + t) % s ≠ h → a r = a ((r + t) % s) := by
    intro r hr hrh hr'
    obtain ⟨k1, k2, r1, r2, L1, L2, t1, t2, ne, far1, far2⟩ : ∃ k1 k2, k1 % s = r ∧
        k2 % s = r ∧ k1 + t ≤ L ∧ k2 + t ≤ L ∧ k1 % t ≠ h' ∧ k2 % t ≠ h' ∧ k1 ≠ k2 ∧
        k1 + t ≠ k2 ∧ k2 + t ≠ k1 := by
      have modr : ∀ m, (r + m * s) % s = r := fun m => by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
      have noshift : ∀ u v : ℕ, u % s = r → v % s = r → u + t ≠ v := by
        intro u v hu hv e'
        have h0 : (u + t) % s = (u + 0) % s := by rw [Nat.add_zero, e', hu, hv]
        exact nst (Nat.ModEq.add_left_cancel' u h0)
      suffices ∃ k1 k2, k1 % s = r ∧ k2 % s = r ∧ k1 + t ≤ L ∧ k2 + t ≤ L ∧ k1 % t ≠ h' ∧
          k2 % t ≠ h' ∧ k1 ≠ k2 by
        obtain ⟨k1, k2, r1, r2, L1, L2, t1, t2, ne⟩ := this
        exact ⟨k1, k2, r1, r2, L1, L2, t1, t2, ne, noshift _ _ r1 r2, noshift _ _ r2 r1⟩
      have r0 : r % s = r := Nat.mod_eq_of_lt hr
      have r1 : (r + s) % s = r := by rw [Nat.add_mod_right, r0]
      by_cases good : r % t ≠ h' ∧ (r + s) % t ≠ h'
      · exact ⟨r, r + s, r0, r1, by omega, by omega, good.1, good.2, by omega⟩
      obtain ⟨k0, k0r, k0t, k0b⟩ : ∃ k0, k0 % s = r ∧ k0 % t = h' ∧ k0 < 2 * s := by
        by_cases x : r % t = h'
        · exact ⟨r, r0, x, by omega⟩
        · exact ⟨r + s, r1, by_contra fun y => good ⟨x, y⟩, by omega⟩
      have h't : h' < t := k0t ▸ Nat.mod_lt _ (by omega)
      have k0f : h' + t * (k0 / t) = k0 := k0t ▸ Nat.mod_add_div k0 t
      have q2 : k0 / t < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        omega
      rcases Nat.lt_or_ge (k0 / t) 1 with q | q
      · have : k0 / t = 0 := Nat.lt_one_iff.mp q
        rw [this, Nat.mul_zero] at k0f
        refine ⟨k0 + s, k0 + 2 * s, by rw [Nat.add_mod_right, k0r], by
          rw [Nat.add_mul_mod_self_right, k0r], by omega, by omega,
          ndvd s hs0 hst k0 k0t, ndvd2 k0 k0t, by omega⟩
      · have : k0 / t = 1 := by omega
        rw [this, Nat.mul_one] at k0f
        have sk : s ≤ k0 := by omega
        refine ⟨k0 - s, k0 + s, by rw [← k0r, ← Nat.mod_eq_sub_mod sk], by
          rw [Nat.add_mod_right, k0r], by omega, by omega, ?_, ndvd s hs0 hst k0 k0t, by omega⟩
        intro e'
        have := ndvd s hs0 hst (k0 - s) e'
        rw [Nat.sub_add_cancel sk] at this
        exact this k0t
    by_cases x : k1 ≠ e ∧ k1 + t ≠ e
    · exact use_pair r hr hrh hr' k1 r1 L1 t1 x.1 x.2
    exact use_pair r hr hrh hr' k2 r2 L2 t2 (by omega) (by omega)
  -- the fixed residues form one path
  set v : ℕ → ℕ := fun j => (h + j * t) % s with hv
  have vlt : ∀ j, v j < s := fun j => Nat.mod_lt _ hs0
  have vh : v 0 = h := by rw [hv]; simp [Nat.mod_eq_of_lt hh]
  have inj : ∀ i < s, ∀ j < s, v i = v j → i = j := by
    intro i hi j hj e'
    have h0 : i * t % s = j * t % s := Nat.ModEq.add_left_cancel' h e'
    have : i ≡ j [MOD s] := Nat.ModEq.cancel_right_of_coprime hco h0
    exact Nat.ModEq.eq_of_lt_of_lt this hi hj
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

/-- **`g = 1` is impossible when both words have ordinary slots.** -/
theorem two_le_gcd_ordinary {C C' : Diagram} (hC : IsConnectedSkew C) (hC' : IsConnectedSkew C')
    (hs : span C' = span C) {f e : ℕ} (ho : IsOrientedWord C hC f)
    (ho' : IsOrientedWord C' hC' e) (hord : OrdinarySlots C f) (hord' : OrdinarySlots C' e)
    {x y : Label × ℕ} (h1 : losses C C' ⊆ {x}) (h2 : losses C' C ⊆ {y}) :
    2 ≤ Nat.gcd f e := by
  have hf3 := three_le_of_ordinary hC ho hord
  have he3 := three_le_of_ordinary hC' ho' hord'
  by_contra hg
  have hco : Nat.Coprime f e := by
    have : 0 < Nat.gcd f e := Nat.gcd_pos_of_pos_left _ (by omega)
    exact Nat.coprime_iff_gcd_eq_one.mpr (by omega)
  -- order the two pitches
  wlog hfe : f < e generalizing C C' f e x y with H
  · have : e < f := by
      rcases Nat.lt_or_ge e f with h | h
      · exact h
      have : f = e := by omega
      rw [this, Nat.coprime_self] at hco
      omega
    exact H hC' hC hs.symm ho' ho hord' hord h2 h1 he3 hf3 (by rwa [Nat.gcd_comm])
      (Nat.Coprime.symm hco) this
  obtain ⟨-, htwo⟩ := two_of_each hC' ho' hord'
  -- a label with at most one disagreement
  obtain ⟨l, p, herr⟩ : ∃ (l : Label) (p : ℕ), ∀ k ≤ span C,
      SkewRestorationClock.Words.support (wordX C) (wordY C) l k
        ≠ SkewRestorationClock.Words.support (wordX C') (wordY C') l k → k = p := by
    have errs : ∀ (l : Label), ∀ k ≤ span C,
        SkewRestorationClock.Words.support (wordX C) (wordY C) l k
          ≠ SkewRestorationClock.Words.support (wordX C') (wordY C') l k →
        (l, k) = x ∨ (l, k) = y := by
      intro l k hk hne
      have a := support_binary (closedWord_wordX_wordY hC) l hk
      have b := support_binary (closedWord_wordX_wordY hC') l (hs.symm ▸ hk)
      rcases a with a | a
      · exact Or.inr (mem_singleton.mp (h2 (mem_losses.mpr ⟨by omega, by omega, a⟩)))
      · exact Or.inl (mem_singleton.mp (h1 (mem_losses.mpr ⟨by omega, a, by omega⟩)))
    by_cases hxy : x.1 = y.1
    · refine ⟨x.1.swap, 0, fun k hk hne => ?_⟩
      have sw : x.1.swap ≠ x.1 := by cases x.1 <;> simp [Label.swap]
      rcases errs _ k hk hne with h | h
      · exact absurd (congrArg Prod.fst h) sw
      · exact absurd (congrArg Prod.fst h) (hxy ▸ sw)
    · refine ⟨x.1, x.2, fun k hk hne => ?_⟩
      rcases errs _ k hk hne with h | h
      · exact congrArg Prod.snd h
      · exact absurd (congrArg Prod.fst h) hxy
  -- the variable residue of that label on each word
  have slot : ∀ (E : Diagram) (q : ℕ), OrdinarySlots E q → ∃ r < q,
      (l, r) ∈ diagramVariesSet E q ∧ ∀ r', (l, r') ∈ diagramVariesSet E q → r' = r := by
    rintro E q ⟨a, b, hab⟩
    have : ∃ r, (l, r) ∈ diagramVariesSet E q ∧
        ∀ r', (l, r') ∈ diagramVariesSet E q → r' = r := by
      cases l
      · exact ⟨a, by rw [hab]; simp, fun r' h => by rw [hab] at h; simpa using h⟩
      · exact ⟨b, by rw [hab]; simp, fun r' h => by rw [hab] at h; simpa using h⟩
    obtain ⟨r, m, u⟩ := this
    exact ⟨r, (mem_variesSet.mp m).1, m, u⟩
  obtain ⟨r, rf, rm, ru⟩ := slot C f hord
  obtain ⟨r', re, rm', ru'⟩ := slot C' e hord'
  have per : ∀ (E : Diagram) (q u : ℕ), 0 < q → span E = span C →
      (∀ r'', (l, r'') ∈ diagramVariesSet E q → r'' = u) → ∀ k ≤ span C, k % q ≠ u →
      SkewRestorationClock.Words.support (wordX E) (wordY E) l k
        = SkewRestorationClock.Words.support (wordX E) (wordY E) l (k % q) := by
    intro E q u hq hsE uniq k hk hne
    have nv : (l, k % q) ∉ diagramVariesSet E q := fun h => hne (uniq _ h)
    have const := not_varies_iff.mp fun hc => nv (mem_variesSet.mpr ⟨Nat.mod_lt _ hq, hc⟩)
    have := const k (k % q) (hsE ▸ hk) (by have := Nat.mod_le k q; omega) rfl (Nat.mod_mod _ _)
    cases l <;> simp only [word] at this <;>
      simp only [SkewRestorationClock.Words.support, this]
  -- three whole periods past the variable residue of the longer pitch
  have long : r' + 3 * e ≤ span C := by
    obtain ⟨i1, a1, j1, b1, n1, m1, m1', u1, u1'⟩ := htwo (l, r') rm' 1 (Or.inr rfl)
    obtain ⟨i0, a0, j0, b0, n0, m0, m0', u0, u0'⟩ := htwo (l, r') rm' 0 (Or.inl rfl)
    by_contra hcon
    have site : ∀ i ≤ span C', i % e = r' → i = r' ∨ i = r' + e ∨ i = r' + 2 * e := by
      intro i hi hm
      have d := Nat.mod_add_div i e
      rw [hm] at d
      have q : i / e < 3 := by
        refine Nat.lt_of_mul_lt_mul_left (a := e) ?_
        omega
      generalize i / e = n at d q
      have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    have d10 : ∀ i j, SkewRestorationClock.Words.support (wordX C') (wordY C') l i = 1 →
        SkewRestorationClock.Words.support (wordX C') (wordY C') l j = 0 → i ≠ j := by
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
  obtain ⟨z, hz⟩ := fixed_const_of_coprime (by omega : 2 ≤ f) hfe hco rf long
    (a := fun k => SkewRestorationClock.Words.support (wordX C) (wordY C) l k)
    (b := fun k => SkewRestorationClock.Words.support (wordX C') (wordY C') l k)
    (fun k hk hne => per C f r (by omega) rfl ru k hk hne)
    (fun k hk hne => per C' e r' (by omega) hs ru' k hk hne) herr
  refine not_constant_fixed hC ho hord l z fun i hi hv => ?_
  have hne : i % f ≠ r := fun h => hv (h ▸ rm)
  change SkewRestorationClock.Words.support (wordX C) (wordY C) l i = z
  rw [per C f r (by omega) rfl ru i hi hne]
  exact hz _ (Nat.mod_lt _ (by omega)) hne

/-- **The relocation claim for ordinary marks**: the single relocation between two oriented words
with ordinary slots has `g = gcd f e >= 2`, and the words have a common template at `g`. -/
theorem relocation_of_ordinary {C C' : Diagram} (hC : IsConnectedSkew C)
    (hC' : IsConnectedSkew C') (hs : span C' = span C) {f e : ℕ} (ho : IsOrientedWord C hC f)
    (ho' : IsOrientedWord C' hC' e) (hord : OrdinarySlots C f) (hord' : OrdinarySlots C' e)
    {x y : Label × ℕ} (h1 : losses C C' ⊆ {x}) (h2 : losses C' C ⊆ {y}) :
    2 ≤ Nat.gcd f e ∧ CommonTemplate (Nat.gcd f e) C C' := by
  have hg := two_le_gcd_ordinary hC hC' hs ho ho' hord hord' h1 h2
  exact ⟨hg, relocation_ordinary hC hC' hs ho ho' hord hord' hg h1 h2⟩

end SkewExistenceAyb.Induction
