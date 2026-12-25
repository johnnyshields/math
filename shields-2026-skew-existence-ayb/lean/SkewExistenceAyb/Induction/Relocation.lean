/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.TurnExclusion

/-!
# `subsec:relocation`: one relocation

The statement of the relocation claim, the case where one pitch divides the other, and the
periodic-word lemma of the case of a `g`-slot without variable subslots.

The hypothesis that each word belongs to a nonrotation pair is needed: the closed words with the
slot and height properties alone admit counterexamples at span nine.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words

/-- A word from an oriented template at pitch `f`: it has a nonrotation mate with a common
template at `f`, the other lag being below `f`. -/
def IsOrientedWord (C : Diagram) (hC : IsConnectedSkew C) (f : ℕ) : Prop :=
  2 ≤ f ∧ f ≤ span C / 2 ∧ ∃ (D : Diagram) (hD : IsConnectedSkew D),
    IsNonrotationPair C D ∧ CommonTemplate f C D ∧ LagLt hC (isConnectedSkew_rotate hD) f

/-- **The relocation claim** (`subsec:relocation`), under `E_{<N}`. -/
def RelocationStatement (N : ℕ) : Prop :=
  OrientedBelow N → ∀ (C C' : Diagram) (hC : IsConnectedSkew C) (hC' : IsConnectedSkew C')
    (f e : ℕ), span C' = span C → span C < N → IsOrientedWord C hC f → IsOrientedWord C' hC' e →
    ∀ x y : Label × ℕ, losses C C' = {x} → losses C' C = {y} →
      2 * Nat.dist x.2 y.2 < span C → 2 ≤ Nat.gcd f e ∧ CommonTemplate (Nat.gcd f e) C C'

/-- Every labeled value of `C` is taken at a second site of its residue class modulo `e`.  This
follows from `3 e <= L` and two zeros and two ones on each variable slot (the first property). -/
def Rich (C : Diagram) (e : ℕ) : Prop :=
  ∀ (l : Label), ∀ i ≤ span C, ∃ j ≤ span C, j ≠ i ∧ j % e = i % e ∧
    SkewRestorationClock.Words.support (wordX C) (wordY C) l j
      = SkewRestorationClock.Words.support (wordX C) (wordY C) l i

/-- **The case `f | e`**: the single relocation lies in the variable slots of pitch `f`, so the two
words have a common template at `f`. -/
theorem commonTemplate_of_dvd {C C' D : Diagram} (hC : IsConnectedSkew C)
    (hC' : IsConnectedSkew C') (hs : span C' = span C) {f e : ℕ} (hfe : f ∣ e)
    (ht : CommonTemplate f C D) (hrich : Rich C' e) {x y : Label × ℕ}
    (h1 : losses C C' ⊆ {x}) (h2 : losses C' C ⊆ {y}) : CommonTemplate f C C' := by
  obtain ⟨-, S, hS, hc⟩ := ht
  refine ⟨hs.symm, S, hS, fun l r hr hv => ?_⟩
  obtain ⟨c, hc⟩ := hc l r hr hv
  have key : ∀ i ≤ span C, i % f = r →
      word (wordX C') (wordY C') l i = word (wordX C) (wordY C) l i := by
    intro i hi hir
    set a := SkewRestorationClock.Words.support (wordX C) (wordY C) l i with ha
    set b := SkewRestorationClock.Words.support (wordX C') (wordY C') l i with hb
    have eq : a = b := by
      by_contra hne
      obtain ⟨j, hj, hji, hje, hjv⟩ := hrich l i (hs ▸ hi)
      rw [hs] at hj
      have hjf : j % f = r := by
        rw [← Nat.mod_mod_of_dvd j hfe, hje, Nat.mod_mod_of_dvd i hfe, hir]
      have hCj : SkewRestorationClock.Words.support (wordX C) (wordY C) l j = a := by
        have w1 := (hc j hj hjf).1
        have w2 := (hc i hi hir).1
        rw [ha]
        cases l <;> simp only [word] at w1 w2 <;>
          simp only [SkewRestorationClock.Words.support, w1, w2]
      have hC'j : SkewRestorationClock.Words.support (wordX C') (wordY C') l j = b := hjv
      have bi : a = 0 ∨ a = 1 :=
        support_binary (closedWord_wordX_wordY hC) l hi
      have bi' : b = 0 ∨ b = 1 :=
        support_binary (closedWord_wordX_wordY hC') l (hs.symm ▸ hi)
      apply hji
      rcases bi with a0 | a1
      · have b1 : b = 1 := by omega
        have m : ∀ k ≤ span C, SkewRestorationClock.Words.support (wordX C) (wordY C) l k = a →
            SkewRestorationClock.Words.support (wordX C') (wordY C') l k = b → (l, k) = y := by
          intro k hk e e'
          exact Finset.mem_singleton.mp (h2 (mem_losses.mpr ⟨by omega, e'.trans b1, e.trans a0⟩))
        have := (m j hj hCj hC'j).trans (m i hi ha.symm hb.symm).symm
        exact congrArg Prod.snd this
      · have b0 : b = 0 := by omega
        have m : ∀ k ≤ span C, SkewRestorationClock.Words.support (wordX C) (wordY C) l k = a →
            SkewRestorationClock.Words.support (wordX C') (wordY C') l k = b → (l, k) = x := by
          intro k hk e e'
          exact Finset.mem_singleton.mp (h1 (mem_losses.mpr ⟨by omega, e.trans a1, e'.trans b0⟩))
        have := (m j hj hCj hC'j).trans (m i hi ha.symm hb.symm).symm
        exact congrArg Prod.snd this
    cases l <;> simp only [word, SkewRestorationClock.Words.support, ha, hb] at eq ⊢ <;> omega
  refine ⟨c, fun i hi hir => ⟨(hc i hi hir).1, ?_⟩⟩
  rw [key i hi hir]
  exact (hc i hi hir).1

private theorem distinct_of_card_eq_four {a b c d : ℕ} (h : ({a, b, c, d} : Finset ℕ).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have three : ∀ x y z : ℕ, ({a, b, c, d} : Finset ℕ) = {x, y, z} → False := by
    intro x y z e
    have := Finset.card_le_three (a := x) (b := y) (c := z)
    rw [← e] at this
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e
  · refine three a c d ?_
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · refine three a b d ?_
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · refine three a b c ?_
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · refine three a b d ?_
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · refine three a b c ?_
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · refine three a b c ?_
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- **The relocation claim when one pitch divides the other**, given that both words take every
value twice on each residue class at both pitches. -/
theorem relocation_of_dvd {C C' D D' : Diagram} (hC : IsConnectedSkew C)
    (hC' : IsConnectedSkew C') (hs : span C' = span C) {f e : ℕ} (hf : 2 ≤ f) (he : 2 ≤ e)
    (hfe : f ∣ e ∨ e ∣ f) (ht : CommonTemplate f C D) (ht' : CommonTemplate e C' D')
    (hrich : Rich C' e) (hrich' : Rich C f) {x y : Label × ℕ}
    (h1 : losses C C' ⊆ {x}) (h2 : losses C' C ⊆ {y}) :
    2 ≤ Nat.gcd f e ∧ CommonTemplate (Nat.gcd f e) C C' := by
  rcases hfe with h | h
  · rw [Nat.gcd_eq_left h]
    exact ⟨hf, commonTemplate_of_dvd hC hC' hs h ht hrich h1 h2⟩
  · rw [Nat.gcd_eq_right h]
    exact ⟨he, (commonTemplate_of_dvd hC' hC hs.symm h ht' hrich' h2 h1).symm⟩

/-- **Two periods, two errors** (`subsec:relocation`, a `g`-slot without variable subslots): a
binary `s`-periodic and a binary `t`-periodic word, `s` and `t` coprime and at least two, of length
at least `3 max s t`, with at most one disagreement of each sign, are the same constant. -/
theorem eq_const_of_two_periods {s t l : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) (hco : Nat.Coprime s t)
    (hsl : 3 * s ≤ l) (htl : 3 * t ≤ l) {a b : ℕ → ℤ} (ha : ∀ k, a k = 0 ∨ a k = 1)
    (hb : ∀ k, b k = 0 ∨ b k = 1) (pa : Function.Periodic a s) (pb : Function.Periodic b t)
    {p q : ℕ} (hp : ∀ k < l, a k = 1 → b k = 0 → k = p)
    (hq : ∀ k < l, a k = 0 → b k = 1 → k = q) : ∃ c, ∀ k < l, a k = c ∧ b k = c := by
  by_cases hconst : ∀ k, b k = b 0
  · refine ⟨b 0, fun k hk => ⟨?_, hconst k⟩⟩
    by_contra hne
    have hs0 : 0 < s := by omega
    set r := k % s with hr
    have hrs : r < s := Nat.mod_lt _ hs0
    have ar : a r = a k := pa.map_mod_nat k
    have ar1 : a (r + s) = a k := (pa r).trans ar
    rcases ha k with h | h <;> rcases hb 0 with h0 | h0
    · exact hne (h.trans h0.symm)
    · have e1 := hq r (by omega) (ar.trans h) ((hconst r).trans h0)
      have e2 := hq (r + s) (by omega) (ar1.trans h) ((hconst _).trans h0)
      omega
    · have e1 := hp r (by omega) (ar.trans h) ((hconst r).trans h0)
      have e2 := hp (r + s) (by omega) (ar1.trans h) ((hconst _).trans h0)
      omega
    · exact hne (h.trans h0.symm)
  exfalso
  have ht0 : 0 < t := by omega
  -- an error sits at one end of every jump
  have need : ∀ k, k + s < l → b (k + s) ≠ b k →
      (a k ≠ b k) ∨ (a (k + s) ≠ b (k + s)) := by
    intro k _ hj
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    exact hj (by rw [← hc.2, ← hc.1, pa k])
  -- there is a jump
  have jump : ∃ ρ, b (ρ + s) ≠ b ρ := by
    by_contra hc
    push Not at hc
    have ps : Function.Periodic b s := hc
    obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hco (by omega : 1 < t)
    have p1 : ∀ k, b (k + 1) = b k := by
      intro k
      have e : k + s * m = (k + 1) + s * m / t * t := by
        have := Nat.mod_add_div' (s * m) t
        omega
      calc b (k + 1) = b ((k + 1) + s * m / t * t) := (pb.nat_mul _ _).symm
        _ = b (k + s * m) := by rw [e]
        _ = b k := by rw [Nat.mul_comm]; exact ps.nat_mul m k
    exact hconst fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [p1 k, ih]
  obtain ⟨ρ, hρ⟩ := jump
  -- jumps only depend on the residue
  have jmod : ∀ k, (b (k + s) ≠ b k) ↔ (b (k % t + s) ≠ b (k % t)) := by
    intro k
    have e1 : b (k % t) = b k := pb.map_mod_nat k
    have e2 : b (k % t + s) = b (k + s) := by
      rw [← pb.map_mod_nat (k % t + s), ← pb.map_mod_nat (k + s), Nat.mod_add_mod]
    rw [e1, e2]
  set ρ1 := ρ % t with hρ1
  have j1 : b (ρ1 + s) ≠ b ρ1 := (jmod ρ).mp hρ
  have h1t : ρ1 < t := Nat.mod_lt _ ht0
  -- and a second one
  have second : ∃ ρ2 < t, ρ2 ≠ ρ1 ∧ b (ρ2 + s) ≠ b ρ2 := by
    by_contra hc
    push Not at hc
    have chain : ∀ j, 1 ≤ j → j ≤ t → b (ρ1 + j * s) = b (ρ1 + s) := by
      intro j hj1
      induction j, hj1 using Nat.le_induction with
      | base => intro _; rw [Nat.one_mul]
      | succ j hj ih =>
        intro hjt
        have ne : (ρ1 + j * s) % t ≠ ρ1 := by
          intro e
          have : (ρ1 + j * s) % t = (ρ1 + 0) % t := by
            rw [Nat.add_zero, e, Nat.mod_eq_of_lt h1t]
          have h0 : j * s % t = 0 := Nat.ModEq.add_left_cancel' ρ1 this
          have : t ∣ j := (Nat.Coprime.symm hco).dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h0)
          have := Nat.le_of_dvd (by omega) this
          omega
        have nj : b (ρ1 + j * s + s) = b (ρ1 + j * s) := by
          by_contra hcon
          exact (jmod _).mp hcon (hc _ (Nat.mod_lt _ ht0) ne)
        rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, nj, ih (by omega)]
    have h := chain t (by omega) le_rfl
    rw [Nat.mul_comm] at h
    have : b (ρ1 + s * t) = b ρ1 := by
      have := pb.nat_mul s ρ1
      simpa using this
    exact j1 (h.symm.trans this)
  obtain ⟨ρ2, h2t, h21, j2⟩ := second
  set K : Finset ℕ := {ρ1, ρ1 + t, ρ2, ρ2 + t} with hK
  have Kcard : K.card = 4 := by
    rw [hK, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega
  have Kmem : ∀ k ∈ K, b (k + s) ≠ b k ∧ k + s < l ∧ (k % t = ρ1 ∨ k % t = ρ2) := by
    intro k hk
    simp only [hK, Finset.mem_insert, Finset.mem_singleton] at hk
    have m1 : (ρ1 + t) % t = ρ1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt h1t]
    have m2 : (ρ2 + t) % t = ρ2 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt h2t]
    refine ⟨?_, by omega, ?_⟩
    · rcases hk with rfl | rfl | rfl | rfl
      · exact j1
      · exact (jmod _).mpr (by rw [m1]; exact j1)
      · exact j2
      · exact (jmod _).mpr (by rw [m2]; exact j2)
    · rcases hk with rfl | rfl | rfl | rfl
      · exact Or.inl (Nat.mod_eq_of_lt h1t)
      · exact Or.inl m1
      · exact Or.inr (Nat.mod_eq_of_lt h2t)
      · exact Or.inr m2
  have err : ∀ m < l, a m ≠ b m → (m = p ∧ a p = 1 ∧ b p = 0) ∨ (m = q ∧ a q = 0 ∧ b q = 1) := by
    intro m hm hne
    rcases ha m with h | h <;> rcases hb m with h' | h'
    · exact absurd (h.trans h'.symm) hne
    · have e := hq m hm h h'
      subst e
      exact Or.inr ⟨rfl, h, h'⟩
    · have e := hp m hm h h'
      subst e
      exact Or.inl ⟨rfl, h, h'⟩
    · exact absurd (h.trans h'.symm) hne
  have served : ∀ k, b (k + s) ≠ b k → k + s < l →
      ((k = p ∨ k + s = p) ∧ a p = 1 ∧ b p = 0) ∨
        ((k = q ∨ k + s = q) ∧ a q = 0 ∧ b q = 1) := by
    intro k hj hkl
    rcases need k hkl hj with h | h
    · rcases err k (by omega) h with ⟨e, x⟩ | ⟨e, x⟩
      · exact Or.inl ⟨Or.inl e, x⟩
      · exact Or.inr ⟨Or.inl e, x⟩
    · rcases err (k + s) hkl h with ⟨e, x⟩ | ⟨e, x⟩
      · exact Or.inl ⟨Or.inr e, x⟩
      · exact Or.inr ⟨Or.inr e, x⟩
  set T : Finset ℕ := {p, p - s, q, q - s} with hT
  have KT : K ⊆ T := by
    intro k hk
    obtain ⟨hj, hkl, -⟩ := Kmem k hk
    simp only [hT, Finset.mem_insert, Finset.mem_singleton]
    rcases served k hj hkl with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have Tcard : T.card ≤ 4 := Finset.card_le_four
  have eKT : K = T := Finset.eq_of_subset_of_card_le KT (by omega)
  rcases eq_or_lt_of_le ht with t2 | t3
  · -- at `t = 2` every date jumps
    have all : ∀ k, b (k + s) ≠ b k := by
      intro k
      refine (jmod k).mpr ?_
      have : k % t = ρ1 ∨ k % t = ρ2 := by
        have := Nat.mod_lt k ht0
        omega
      rcases this with h | h <;> rw [h]
      exacts [j1, j2]
    have s3 : 3 ≤ s := by
      rcases Nat.lt_or_ge s 3 with h | h
      · have s2 : s = 2 := by omega
        rw [s2, ← t2] at hco
        exact absurd hco (by decide)
      · exact h
    have five : Finset.range 5 ⊆ T := by
      intro k hk
      have := Finset.mem_range.mp hk
      simp only [hT, Finset.mem_insert, Finset.mem_singleton]
      rcases served k (all k) (by omega) with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    have := Finset.card_le_card five
    rw [Finset.card_range] at this
    omega
  · have four : T.card = 4 := eKT ▸ Kcard
    have inK : ∀ v ∈ T, b (v + s) ≠ b v ∧ v + s < l ∧ (v % t = ρ1 ∨ v % t = ρ2) :=
      fun v hv => Kmem v (eKT ▸ hv)
    have pf : a p = 1 ∧ b p = 0 := by
      by_contra hn
      have : K ⊆ {q, q - s} := by
        intro k hk
        obtain ⟨hj, hkl, -⟩ := Kmem k hk
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases served k hj hkl with ⟨-, h⟩ | ⟨h, -⟩
        · exact absurd h hn
        · omega
      have := (Finset.card_le_card this).trans Finset.card_le_two
      omega
    have qf : a q = 0 ∧ b q = 1 := by
      by_contra hn
      have : K ⊆ {p, p - s} := by
        intro k hk
        obtain ⟨hj, hkl, -⟩ := Kmem k hk
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases served k hj hkl with ⟨h, -⟩ | ⟨-, h⟩
        · omega
        · exact absurd h hn
      have := (Finset.card_le_card this).trans Finset.card_le_two
      omega
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := distinct_of_card_eq_four (hT ▸ four)
    have m1 : p ∈ T := by simp [hT]
    have m2 : p - s ∈ T := by simp [hT]
    have m3 : q ∈ T := by simp [hT]
    have m4 : q - s ∈ T := by simp [hT]
    obtain ⟨j2', l2, r2⟩ := inK _ m2
    obtain ⟨j4', l4, r4⟩ := inK _ m4
    have sp : s ≤ p := by
      rcases served _ j2' l2 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    have sq : s ≤ q := by
      rcases served _ j4' l4 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    obtain ⟨-, -, r1⟩ := inK _ m1
    obtain ⟨-, -, r3⟩ := inK _ m3
    have shift : ∀ v, s ≤ v → (v - s) % t ≠ v % t := by
      intro v hv e
      have h : (v - s) ≡ (v - s) + s [MOD t] := by
        rw [Nat.sub_add_cancel hv]; exact e
      have : s ≡ 0 [MOD t] := (Nat.ModEq.add_left_cancel' (v - s) (by simpa using h)).symm
      have h1 : t ∣ s := (Nat.modEq_zero_iff_dvd).mp this
      have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm hco) h1
      omega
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
      have := Nat.le_of_dvd (by omega) ((Nat.Coprime.symm hco).dvd_of_dvd_mul_right h1)
      omega

end SkewExistenceAyb.Induction
