/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.Delay

/-!
# The delayed row at positive displacement

`subsec:reverse-masks`: the class summation of `eq:delayed-row` when the lists are reflected about
`δ - u`.  The leading list has a period `d > δ`, which every period of the lower lists is a
multiple of, and it is blank on `0, ..., δ`.
-/

namespace SkewExistenceAyb.Placements

open Finset

variable {b : ℕ} [NeZero b] {K : Type*} [Field K] [CharZero K]

/-- **The class step at positive displacement** (`subsec:reverse-masks`).  `row` is the row of
two cells away from the two omitted classes.  `diag` is the row at `n = δ` on the class of `0`,
where the diagonal term `D` survives only if the destination of the value is zero
(`eq:simultaneous-change`). -/
theorem periodic_of_shifted_row (F : ℕ → ZMod b → K) {δ : ℕ}
    (skew : ∀ v < b, ∀ t : ZMod b, F v (δ - v - t) = -F v t)
    {n : ℕ} (n0 : 0 < n) (nb : n < b) (P : AddSubgroup (ZMod b))
    (hP : ∀ x, x ∈ P ↔ ∀ v < n, Function.Periodic (F v) x)
    (grow : ∀ x ∈ P, x ≠ 0 → n < x.val) {d : ℕ} (db : d ∣ b) (δd : δ < d)
    (low : ∀ x ∈ P, d ∣ x.val) (lead : Function.Periodic (F 0) (d : ZMod b))
    (blank : ∀ j ≤ δ, F 0 (j : ZMod b) = 0)
    {a : ℕ} (a0 : 0 < a) (ab : a < b) (aP : (a : ZMod b) ∈ P)
    (c : ℕ → K) (c0 : c 0 ≠ 0) (cd : ∀ v, 0 < v → v < n → c (n - v) ≠ 0 → d ∣ n - v)
    (row : ∀ t : ℕ, 0 < t → t + n < b → ((t : ZMod b) + n - δ) ∉ P →
      c 0 * (F n (t + a) - F n t)
        + ∑ v ∈ range n, c (n - v) * (F v (t + (n - v : ℕ)) - F v t) = 0)
    (D : ℕ → K)
    (diag : n = δ → ∀ t : ℕ, 0 < t → t < b → (t : ZMod b) ∈ P → (t : ZMod b) + a ≠ 0 →
      c 0 * (F n (t + a) - F n t)
        + ∑ v ∈ range n, c (n - v) * (F v (t + (n - v : ℕ)) - F v t) + F n t * D t = 0)
    (change : n = δ → ∀ t : ℕ, D t ≠ 0 → F n (t + a) = 0)
    (ends : n = δ → F n 0 = 0 ∧ F n a = 0) :
    Function.Periodic (F n) (a : ZMod b) ∧
      ∀ t, ∑ v ∈ range n, c (n - v) * (F v (t + (n - v : ℕ)) - F v t) = 0 := by
  classical
  set Pf : ZMod b → K := fun t => ∑ v ∈ range n, c (n - v) * (F v (t + (n - v : ℕ)) - F v t)
    with hPf
  have aval : (a : ZMod b).val = a := ZMod.val_natCast_of_lt ab
  have a_ne : (a : ZMod b) ≠ 0 := fun h => by
    rw [← aval, h, ZMod.val_zero] at a0
    exact lt_irrefl 0 a0
  have na : n < a := aval ▸ grow _ aP a_ne
  have da : d ∣ a := aval ▸ low _ aP
  have dle : d ≤ a := Nat.le_of_dvd a0 da
  have nab : a + n < b := by
    have h := grow _ (P.neg_mem aP) (neg_ne_zero.2 a_ne)
    have : NeZero (a : ZMod b) := ⟨a_ne⟩
    rw [ZMod.val_neg_of_ne_zero, aval] at h
    omega
  -- membership in the multiples of `d`
  set Dg : AddSubgroup (ZMod b) := (ZMod.castHom db (ZMod d)).toAddMonoidHom.ker with hDg
  have memD : ∀ x : ZMod b, x ∈ Dg ↔ ((x.val : ℕ) : ZMod d) = 0 := fun x => by
    rw [hDg, AddMonoidHom.mem_ker]
    change (ZMod.castHom db (ZMod d)) x = 0 ↔ _
    rw [ZMod.castHom_apply, ← ZMod.natCast_val]
  have castD : ∀ m : ℕ, (m : ZMod b) ∈ Dg ↔ d ∣ m := fun m => by
    rw [hDg, AddMonoidHom.mem_ker]
    change (ZMod.castHom db (ZMod d)) (m : ZMod b) = 0 ↔ _
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
  have PD : ∀ x ∈ P, x ∈ Dg := fun x hx => by
    rw [memD, ZMod.natCast_eq_zero_iff]
    exact low x hx
  have small : ∀ i j : ℕ, i ≤ δ → j ≤ δ → ((i : ZMod b) - j) ∈ Dg → i = j := by
    intro i j hi hj h
    rcases le_total j i with le | le
    · rw [← Nat.cast_sub le, castD] at h
      have := Nat.eq_zero_of_dvd_of_lt h (by omega)
      omega
    · have h' := Dg.neg_mem h
      rw [neg_sub, ← Nat.cast_sub le, castD] at h'
      have := Nat.eq_zero_of_dvd_of_lt h' (by omega)
      omega
  have few : ∀ i j : ℕ, i < n → j < n → ((i : ZMod b) - j) ∈ P → i = j := by
    have key : ∀ i j : ℕ, j ≤ i → i < n → ((i : ZMod b) - j) ∈ P → i = j := by
      intro i j le hi h
      by_contra c'
      rw [← Nat.cast_sub le] at h
      have val : ((i - j : ℕ) : ZMod b).val = i - j := ZMod.val_natCast_of_lt (by omega)
      have ne : ((i - j : ℕ) : ZMod b) ≠ 0 := fun e => by
        rw [e, ZMod.val_zero] at val
        omega
      have := grow _ h ne
      omega
    intro i j hi hj h
    rcases le_total j i with le | le
    · exact key i j le hi h
    · exact (key j i le hj (by simpa using P.neg_mem h)).symm
  have Pper : ∀ x ∈ P, ∀ t, Pf (t + x) = Pf t := by
    intro x hx t
    refine sum_congr rfl fun v hv => ?_
    have p := (hP x).1 hx v (mem_range.1 hv)
    rw [show t + x + ((n - v : ℕ) : ZMod b) = t + (n - v : ℕ) + x by ring, p, p]
  have Psym : ∀ t, Pf (δ - n - t) = Pf t := by
    intro t
    refine sum_congr rfl fun v hv => ?_
    have vn := mem_range.1 hv
    have e1 : (δ : ZMod b) - n - t + ((n - v : ℕ) : ZMod b) = δ - v - t := by
      rw [Nat.cast_sub vn.le]
      ring
    have e2 : (δ : ZMod b) - n - t = δ - v - (t + (n - v : ℕ)) := by
      rw [Nat.cast_sub vn.le]
      ring
    rw [e1, skew v (by omega) t, e2, skew v (by omega)]
    ring
  set G : ZMod b → K := fun t => F n (t + a) - F n t with hG
  have Gsym : ∀ t : ZMod b, G (δ - n - a - t) = G t := by
    intro t
    simp only [hG]
    rw [show (δ : ZMod b) - n - a - t + a = δ - n - t by ring,
      show (δ : ZMod b) - n - a - t = δ - n - (t + a) by ring, skew n nb, skew n nb]
    ring
  set E : ZMod b → K := fun t => c 0 * G t + Pf t with hE
  have Esym : ∀ t, E (δ - n - a - t) = E t := by
    intro t
    have p : Pf (δ - n - a - t) = Pf t := by
      rw [show (δ : ZMod b) - n - a - t = δ - n - t + -a by ring, Pper _ (P.neg_mem aP), Psym]
    simp only [hE, Gsym, p]
  have rowE : ∀ t : ZMod b, t ≠ 0 → t.val + n < b → t + n - δ ∉ P → E t = 0 := by
    intro t t0 tb tq
    have cast : ((t.val : ℕ) : ZMod b) = t := ZMod.natCast_zmod_val t
    have v0 : 0 < t.val := Nat.pos_of_ne_zero fun h => t0 ((ZMod.val_eq_zero t).1 h)
    have := row t.val v0 tb (by rwa [cast])
    rwa [cast] at this
  -- the omitted places: `b - n + j` with `j + a ≤ n + δ`
  set Om : ZMod b → Prop := fun t => ∃ j : ℕ, j + a ≤ n + δ ∧ t = (j : ZMod b) - n with hOm
  have E0 : ∀ t : ZMod b, t ∉ P → t + n - δ ∉ P → ¬Om t → E t = 0 := by
    intro t tP tq om
    have t0 : t ≠ 0 := fun h => tP (h ▸ P.zero_mem)
    by_cases h : t.val + n < b
    · exact rowE t t0 h tq
    have vb := ZMod.val_lt t
    obtain ⟨j, hj⟩ : ∃ j, j + b = t.val + n := ⟨t.val + n - b, by omega⟩
    have tj : t + n = j := by
      have := congrArg (Nat.cast : ℕ → ZMod b) hj
      rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val] at this
      exact this.symm
    have tj' : t = (j : ZMod b) - n := by rw [← tj]; ring
    have far : n + δ < j + a := by
      by_contra c'
      exact om ⟨j, by omega, tj'⟩
    have jn : j < n := by omega
    set τ := b + δ - a - j with hτ
    have τc : (τ : ZMod b) = δ - n - a - t := by
      rw [hτ, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
        tj']
      ring
    have τv : (τ : ZMod b).val = τ := ZMod.val_natCast_of_lt (by omega)
    rw [← Esym, ← τc]
    refine rowE _ (fun e => ?_) (by rw [τv]; omega) ?_
    · rw [e, ZMod.val_zero] at τv
      omega
    · rw [τc, show (δ : ZMod b) - n - a - t + n - δ = -a - t by ring]
      intro hc
      refine tP ?_
      have := P.neg_mem (P.add_mem hc aP)
      rwa [show -(-(a : ZMod b) - t + a) = t by ring] at this
  set S : Finset (ZMod b) := univ.filter (· ∈ P) with hS
  have memS : ∀ x, x ∈ S ↔ x ∈ P := fun x => by simp [hS]
  have S0 : (S.card : K) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_pos.2 ⟨0, (memS 0).2 P.zero_mem⟩).ne'
  have shift : ∀ t : ZMod b, ∑ p ∈ S, G (t + p) = 0 := by
    intro t
    simp only [hG]
    rw [sum_sub_distrib, sub_eq_zero]
    refine sum_equiv (Equiv.addRight (a : ZMod b)) (fun p => ?_) (fun p _ => ?_)
    · rw [memS, memS, Equiv.coe_addRight]
      exact ⟨fun h => P.add_mem h aP, fun h => by simpa using P.sub_mem h aP⟩
    · rw [Equiv.coe_addRight, add_assoc]
  -- a class with no omitted place
  have generic : ∀ t : ZMod b, t ∉ P → t + n - δ ∉ P → (∀ p ∈ P, ¬Om (t + p)) → Pf t = 0 := by
    intro t h1 h2 h3
    have z : ∑ p ∈ S, E (t + p) = 0 := by
      refine sum_eq_zero fun p hp => ?_
      have pP := (memS p).1 hp
      refine E0 _ (fun h => h1 ?_) (fun h => h2 ?_) (h3 p pP)
      · simpa using P.sub_mem h pP
      · have := P.sub_mem h pP
        rwa [show t + p + n - δ - p = t + n - δ by ring] at this
    simp only [hE] at z
    rw [sum_add_distrib, ← mul_sum, shift, mul_zero, zero_add,
      sum_congr rfl fun p hp => Pper p ((memS p).1 hp) t, sum_const, nsmul_eq_mul] at z
    exact (mul_eq_zero.1 z).resolve_left S0
  -- a class with an omitted place: the leading blanks
  have omitted : ∀ s : ZMod b, Om s → Pf s = 0 := by
    rintro s ⟨j, hj, rfl⟩
    have jδ : j < δ := by omega
    set s : ZMod b := (j : ZMod b) - n with hs
    have s' : s = ((a + j - n : ℕ) : ZMod b) - a := by
      rw [hs, Nat.cast_sub (by omega), Nat.cast_add]
      ring
    have aD : (a : ZMod b) ∈ Dg := (castD a).2 da
    have sD : s ∉ Dg := fun h => by
      have := Dg.add_mem h aD
      rw [s', sub_add_cancel, castD] at this
      have := Nat.eq_zero_of_dvd_of_lt this (by omega)
      omega
    set T : Finset (ZMod b) := univ.filter (· ∈ Dg) with hT
    have memT : ∀ x, x ∈ T ↔ x ∈ Dg := fun x => by simp [hT]
    have lead' : ∀ p ∈ Dg, ∀ x, F 0 (x + p) = F 0 x := by
      intro p hp x
      have m : d ∣ p.val := by rwa [← castD, ZMod.natCast_zmod_val]
      obtain ⟨k, hk⟩ := m
      have := (lead.nat_mul k) x
      rwa [show (k : ZMod b) * d = p by
        rw [← ZMod.natCast_zmod_val p, hk, Nat.cast_mul, mul_comm]] at this
    have sum0 : ∑ p ∈ T, Pf (s + p) = 0 := by
      simp only [hPf]
      rw [sum_comm]
      refine sum_eq_zero fun v hv => ?_
      have vn := mem_range.1 hv
      rw [← mul_sum]
      by_cases cz : c (n - v) = 0
      · rw [cz, zero_mul]
      refine mul_eq_zero_of_right _ ?_
      rcases Nat.eq_zero_or_pos v with rfl | v0
      · refine sum_eq_zero fun p hp => ?_
        have pD := (memT p).1 hp
        rw [Nat.sub_zero, show s + p + (n : ZMod b) = j + p by rw [hs]; ring, lead' p pD,
          blank j jδ.le, lead' p pD]
        have : F 0 s = F 0 ((a + j - n : ℕ) : ZMod b) := by
          have := lead' _ (Dg.neg_mem aD) ((a + j - n : ℕ) : ZMod b)
          rwa [← sub_eq_add_neg, ← s'] at this
        rw [this, blank _ (by omega), sub_self]
      · have mD : ((n - v : ℕ) : ZMod b) ∈ Dg := (castD _).2 (cd v v0 vn cz)
        rw [sum_sub_distrib, sub_eq_zero]
        refine sum_equiv (Equiv.addRight ((n - v : ℕ) : ZMod b)) (fun p => ?_) (fun p _ => ?_)
        · rw [memT, memT, Equiv.coe_addRight]
          exact ⟨fun h => Dg.add_mem h mD, fun h => by simpa using Dg.sub_mem h mD⟩
        · rw [Equiv.coe_addRight, add_assoc]
    have other : ∀ p ∈ T, p ∉ S → Pf (s + p) = 0 := by
      intro p hp pn
      have pD := (memT p).1 hp
      have pP : p ∉ P := fun h => pn ((memS p).2 h)
      refine generic _ (fun h => sD ?_) (fun h => ?_) (fun q qP ho => ?_)
      · simpa using Dg.sub_mem (PD _ h) pD
      · have h' := Dg.sub_mem (PD _ h) pD
        rw [show s + p + n - δ - p = (j : ZMod b) - δ by rw [hs]; ring] at h'
        have := small j δ jδ.le le_rfl h'
        omega
      · obtain ⟨j', hj', e⟩ := ho
        have h' : ((j' : ZMod b) - j) ∈ Dg := by
          have : (j' : ZMod b) - j = p + q := by
            have e' := congrArg (· - s) e
            simp only [hs] at e'
            ring_nf at e' ⊢
            exact e'.symm
          rw [this]
          exact Dg.add_mem pD (PD q qP)
        have jj := small j' j (by omega) jδ.le h'
        refine pP ?_
        have : p = -q := by
          rw [jj, ← hs] at e
          rw [add_assoc, add_eq_left] at e
          exact eq_neg_of_add_eq_zero_left e
        rw [this]
        exact P.neg_mem qP
    have sub : S ⊆ T := fun p hp => (memT p).2 (PD p ((memS p).1 hp))
    rw [← sum_subset sub other, sum_congr rfl fun p hp => Pper p ((memS p).1 hp) s, sum_const,
      nsmul_eq_mul] at sum0
    exact (mul_eq_zero.1 sum0).resolve_left S0
  have away : ∀ t : ZMod b, t ∉ P → t + n - δ ∉ P → Pf t = 0 := by
    intro t h1 h2
    by_cases h : ∃ p ∈ P, Om (t + p)
    · obtain ⟨p, pP, om⟩ := h
      rw [← Pper p pP]
      exact omitted _ om
    · exact generic t h1 h2 fun p pP om => h ⟨p, pP, om⟩
  have total : ∑ t, Pf t = 0 := by
    simp only [hPf]
    rw [sum_comm]
    refine sum_eq_zero fun v _ => ?_
    rw [← mul_sum, sum_sub_distrib]
    have : ∑ t : ZMod b, F v (t + (n - v : ℕ)) = ∑ t, F v t :=
      Equiv.sum_comp (Equiv.addRight ((n - v : ℕ) : ZMod b)) (F v)
    rw [this, sub_self, mul_zero]
  -- the two omitted classes coincide only at `n = δ`
  have coincide : (n : ZMod b) - δ ∈ P → n = δ := by
    intro h
    rcases le_total n δ with le | le
    · have h' := PD _ (P.neg_mem h)
      rw [neg_sub, ← Nat.cast_sub le, castD] at h'
      have := Nat.eq_zero_of_dvd_of_lt h' (by omega)
      omega
    · rw [← Nat.cast_sub le] at h
      by_contra c'
      have val : ((n - δ : ℕ) : ZMod b).val = n - δ := ZMod.val_natCast_of_lt (by omega)
      have ne : ((n - δ : ℕ) : ZMod b) ≠ 0 := fun e => by
        rw [e, ZMod.val_zero] at val
        omega
      have := grow _ h ne
      omega
  have s1 : ∀ p ∈ S, Pf p = Pf 0 := fun p hp => by
    have := Pper p ((memS p).1 hp) 0
    rwa [zero_add] at this
  have s2 : ∀ p ∈ S, Pf (δ - n + p) = Pf 0 := fun p hp => by
    rw [Pper p ((memS p).1 hp)]
    have := Psym 0
    rwa [sub_zero] at this
  have Pf0 : Pf 0 = 0 := by
    set S' : Finset (ZMod b) := S.image (fun p => (δ : ZMod b) - n + p) with hS'
    have supp : ∑ t ∈ S ∪ S', Pf t = 0 := by
      rw [← total]
      refine sum_subset (subset_univ _) fun t _ ht => ?_
      rw [mem_union, not_or] at ht
      refine away t (fun h => ht.1 ((memS t).2 h)) fun h => ht.2 (mem_image.2 ⟨_, (memS _).2 h, ?_⟩)
      ring
    by_cases q : (n : ZMod b) - δ ∈ P
    · have nd := coincide q
      have SS : S' ⊆ S := fun x hx => by
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
        rw [nd, sub_self, zero_add]
        exact hp
      rw [union_eq_left.2 SS, sum_congr rfl s1, sum_const, nsmul_eq_mul] at supp
      exact (mul_eq_zero.1 supp).resolve_left S0
    · have dis : Disjoint S S' := by
        rw [disjoint_left]
        intro x hx hx'
        obtain ⟨p, hp, e⟩ := mem_image.1 hx'
        refine q ?_
        have := P.sub_mem ((memS p).1 hp) ((memS x).1 hx)
        rwa [← e, show p - ((δ : ZMod b) - n + p) = n - δ by ring] at this
      rw [sum_union dis, hS', sum_image fun x _ y _ e => add_left_cancel e, sum_congr rfl s1,
        sum_congr rfl s2, sum_const, nsmul_eq_mul, ← two_mul] at supp
      exact (mul_eq_zero.1 ((mul_eq_zero.1 supp).resolve_left two_ne_zero)).resolve_left S0
  have Pz : ∀ t, Pf t = 0 := by
    intro t
    by_cases h1 : t ∈ P
    · have := Pper t h1 0
      rw [zero_add] at this
      rw [this, Pf0]
    by_cases h2 : t + n - δ ∈ P
    · have := Pper _ h2 (δ - n)
      rw [show (δ : ZMod b) - n + (t + n - δ) = t by ring] at this
      rw [this]
      have s := Psym 0
      rw [sub_zero] at s
      rw [s, Pf0]
    exact away t h1 h2
  refine ⟨fun t => ?_, Pz⟩
  refine sub_eq_zero.1 (show G t = 0 from ?_)
  have solve : ∀ x, E x = 0 → G x = 0 := fun x h => by
    simp only [hE, Pz, add_zero] at h
    exact (mul_eq_zero.1 h).resolve_left c0
  -- the classes other than the two omitted ones
  have gen : ∀ x : ZMod b, x ∉ P → x + n - δ ∉ P → G x = 0 := by
    intro x h1 h2
    have inclass : ∀ p ∈ P, x + p ∉ P ∧ x + p + n - δ ∉ P := by
      intro p pP
      refine ⟨fun h => h1 ?_, fun h => h2 ?_⟩
      · simpa using P.sub_mem h pP
      · have := P.sub_mem h pP
        rwa [show x + p + n - δ - p = x + n - δ by ring] at this
    have vanish : ∀ p ∈ P, ¬Om (x + p) → G (x + p) = 0 := fun p pP om =>
      solve _ (E0 _ (inclass p pP).1 (inclass p pP).2 om)
    by_cases h : ∃ p ∈ P, Om (x + p)
    swap
    · have := vanish 0 P.zero_mem fun om => h ⟨0, P.zero_mem, om⟩
      rwa [add_zero] at this
    obtain ⟨p, pP, om⟩ := h
    have one : G (x + p) = 0 := by
      have z := shift x
      rw [sum_eq_single p] at z
      · exact z
      · intro q hq qp
        refine vanish q ((memS q).1 hq) fun om' => qp ?_
        obtain ⟨j, hj, e⟩ := om
        obtain ⟨j', hj', e'⟩ := om'
        have m : ((j' : ZMod b) - j) ∈ P := by
          have : (j' : ZMod b) - j = q - p := by linear_combination e - e'
          rw [this]
          exact P.sub_mem ((memS q).1 hq) pP
        have jj := few j' j (by omega) (by omega) m
        rw [jj, ← e] at e'
        exact add_left_cancel e'
      · exact fun h => absurd ((memS p).2 pP) h
    by_cases om0 : Om x
    swap
    · have := vanish 0 P.zero_mem (by rwa [add_zero])
      rwa [add_zero] at this
    have p0 : p = 0 := by
      obtain ⟨j, hj, e⟩ := om
      obtain ⟨j', hj', e'⟩ := om0
      have m : ((j : ZMod b) - j') ∈ P := by
        have : (j : ZMod b) - j' = p := by linear_combination e' - e
        rwa [this]
      have jj := few j j' (by omega) (by omega) m
      rw [jj, ← e'] at e
      exact add_eq_left.1 e
    rwa [p0, add_zero] at one
  -- the class of `0`
  have zeroClass : ∀ x ∈ P, G x = 0 := by
    by_cases nd : n = δ
    swap
    · have q : (n : ZMod b) - δ ∉ P := fun h => nd (coincide h)
      have nz : ∀ x ∈ P, x ≠ 0 → G x = 0 := by
        intro x xP x0
        refine solve _ (rowE x x0 ?_ fun h => q ?_)
        · have h := grow _ (P.neg_mem xP) (neg_ne_zero.2 x0)
          have : NeZero x := ⟨x0⟩
          rw [ZMod.val_neg_of_ne_zero] at h
          have := ZMod.val_lt x
          omega
        · have := P.sub_mem h xP
          rwa [show x + (n : ZMod b) - δ - x = n - δ by ring] at this
      intro x xP
      rcases eq_or_ne x 0 with rfl | x0
      swap
      · exact nz x xP x0
      have z := shift 0
      rw [sum_eq_single 0] at z
      · simpa only [add_zero] using z
      · intro p hp p0
        rw [zero_add]
        exact nz p ((memS p).1 hp) p0
      · exact fun h => absurd ((memS 0).2 P.zero_mem) h
    · have Fskew : ∀ t : ZMod b, F n (-t) = -F n t := fun t => by
        have := skew n nb t
        rwa [show (δ : ZMod b) - n - t = -t by rw [nd, sub_self, zero_sub]] at this
      have rowD : ∀ x ∈ P, x ≠ 0 → x + a ≠ 0 → c 0 * G x + F n x * D x.val = 0 := by
        intro x xP x0 xa
        have cast : ((x.val : ℕ) : ZMod b) = x := ZMod.natCast_zmod_val x
        have v0 : 0 < x.val := Nat.pos_of_ne_zero fun h => x0 ((ZMod.val_eq_zero x).1 h)
        have := diag nd x.val v0 (ZMod.val_lt x) (by rwa [cast]) (by rwa [cast])
        rw [cast] at this
        have z := Pz x
        simp only [hPf] at z
        rwa [z, add_zero] at this
      set Z : Finset (ZMod b) := S.filter (fun x => F n x = 0) with hZ
      have maps : Set.MapsTo (fun x : ZMod b => x + a) Z Z := by
        intro x hx
        simp only [hZ, mem_coe, mem_filter, memS] at hx ⊢
        refine ⟨P.add_mem hx.1 aP, ?_⟩
        rcases eq_or_ne x 0 with rfl | x0
        · rw [zero_add]
          exact (ends nd).2
        rcases eq_or_ne (x + a) 0 with e | xa
        · rw [e]
          exact (ends nd).1
        have := rowD x hx.1 x0 xa
        rw [hx.2, zero_mul, add_zero] at this
        have g := (mul_eq_zero.1 this).resolve_left c0
        simp only [hG] at g
        rwa [hx.2, sub_zero] at g
      have inj : Set.InjOn (fun x : ZMod b => x + a) Z := fun x _ y _ e => add_right_cancel e
      have onto := surjOn_of_injOn_of_card_le _ maps inj le_rfl
      intro x xP
      simp only [hG]
      rw [sub_eq_zero]
      by_cases fx : F n x = 0
      · have := maps (show x ∈ (Z : Set (ZMod b)) by simp [hZ, memS, xP, fx])
        simp only [hZ, mem_coe, mem_filter] at this
        rw [this.2, fx]
      have dest : F n (x + a) ≠ 0 := fun h => by
        have m : x + a ∈ (Z : Set (ZMod b)) := by
          simp [hZ, memS, P.add_mem xP aP, h]
        obtain ⟨y, hy, e⟩ := onto m
        rw [add_right_cancel e] at hy
        simp only [hZ, mem_coe, mem_filter] at hy
        exact fx hy.2
      have x0 : x ≠ 0 := fun h => fx (by rw [h]; exact (ends nd).1)
      have xa : x + a ≠ 0 := fun h => dest (by rw [h]; exact (ends nd).1)
      have dz : D x.val = 0 := by
        by_contra h
        have := change nd x.val h
        rw [ZMod.natCast_zmod_val] at this
        exact dest this
      have := rowD x xP x0 xa
      rw [dz, mul_zero, add_zero] at this
      have g := (mul_eq_zero.1 this).resolve_left c0
      simpa only [hG, sub_eq_zero] using g
  by_cases h1 : t ∈ P
  · exact zeroClass t h1
  by_cases h2 : t + n - δ ∈ P
  · rw [← Gsym]
    refine zeroClass _ ?_
    have := P.neg_mem (P.add_mem h2 aP)
    rwa [show -(t + (n : ZMod b) - δ + a) = δ - n - a - t by ring] at this
  exact gen t h1 h2

end SkewExistenceAyb.Placements
