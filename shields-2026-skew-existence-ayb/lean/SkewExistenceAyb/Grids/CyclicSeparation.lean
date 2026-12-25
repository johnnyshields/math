/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Algebra.MixedColors
import SkewExistenceAyb.Algebra.CliqueCut
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-!
# Separation of two cyclic lists

`lem:cyclic-separation`: two nonzero lists on `ZMod d`, odd about possibly different centers and
satisfying the cyclic mixed identity, where the second has least period `d`.  Then the first has a
least period `h` with `1 < h < d`, `h ∣ d`, `h ∣ q`, and off the multiples of `h` the second list
equals its average over the lifts modulo `h`.
-/

namespace SkewExistenceAyb

open Finset
open scoped Pointwise

namespace CyclicSep

variable {d : ℕ} [NeZero d] {L : Type*} [Field L] [CharZero L] {ψ : AddChar (ZMod d) L}

/-- The finite Fourier transform with negative exponents. -/
def dft (ψ : AddChar (ZMod d) L) (f : ZMod d → L) (a : ZMod d) : L :=
  ∑ x, ψ (-(a * x)) * f x

omit [CharZero L] in
theorem sum_char (hψ : ∀ c, ψ c = 1 → c = 0) (x : ZMod d) :
    ∑ a, ψ (a * x) = if x = 0 then (d : L) else 0 := by
  split
  · next h => simp [h, ZMod.card]
  · next h =>
    have h1 : AddChar.mulShift ψ x ≠ 1 := fun c => h <| by
      have := DFunLike.congr_fun c 1
      rw [AddChar.mulShift_apply, mul_one, AddChar.one_apply] at this
      exact hψ _ this
    have := AddChar.sum_eq_zero_of_ne_one h1
    simpa only [AddChar.mulShift_apply, mul_comm x] using this

omit [CharZero L] in
theorem dft_inversion (hψ : ∀ c, ψ c = 1 → c = 0) (f : ZMod d → L) (x : ZMod d) :
    ∑ a, dft ψ f a * ψ (a * x) = d * f x := by
  have h1 : ∀ a, dft ψ f a * ψ (a * x) = ∑ y, ψ (a * (x - y)) * f y := fun a => by
    rw [dft, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sub, sub_eq_neg_add, AddChar.map_add_eq_mul]
    ring
  simp_rw [h1]
  rw [sum_comm]
  simp_rw [← sum_mul, sum_char hψ, sub_eq_zero]
  simp

omit [CharZero L] in
theorem dft_shift (f : ZMod d → L) (p a : ZMod d) :
    dft ψ (fun x => f (x + p)) a = ψ (a * p) * dft ψ f a := by
  rw [dft, dft, mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight p) _ _ fun x => ?_
  simp only [Equiv.coe_addRight]
  rw [← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  ring

/-- A list has period `p` exactly when every frequency of its support is killed by `p`. -/
theorem periodic_iff (hψ : ∀ c, ψ c = 1 → c = 0) (f : ZMod d → L) (p : ZMod d) :
    Function.Periodic f p ↔ ∀ a, dft ψ f a ≠ 0 → a * p = 0 := by
  constructor
  · intro h a ha
    apply hψ
    have h1 := dft_shift (ψ := ψ) f p a
    rw [show (fun x => f (x + p)) = f from funext h] at h1
    exact mul_right_cancel₀ ha (by rw [one_mul, ← h1])
  · intro h x
    have hd : (d : L) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
    apply mul_left_cancel₀ hd
    rw [← dft_inversion hψ, ← dft_inversion hψ]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : dft ψ f a = 0
    · simp [ha]
    rw [mul_add, h a ha, add_zero]

omit [CharZero L] in
/-- The transform of a list odd about `t`. -/
theorem dft_neg {f : ZMod d → L} {t : ZMod d} (hf : ∀ x, f (t - x) = -f x) (a : ZMod d) :
    dft ψ f (-a) = -(ψ (a * t) * dft ψ f a) := by
  rw [dft, dft, mul_sum, ← sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.subLeft t) _ _ fun x => ?_
  simp only [Equiv.subLeft_apply]
  rw [hf, ← mul_assoc, ← AddChar.map_add_eq_mul,
    show a * t + -(a * (t - x)) = -(-a * x) by ring]
  ring

theorem sum_eq_zero_of_odd {f : ZMod d → L} {t : ZMod d} (hf : ∀ x, f (t - x) = -f x) :
    ∑ x, f x = 0 := by
  have h : ∑ x, f (t - x) = ∑ x, f x := Equiv.sum_comp (Equiv.subLeft t) f
  simp_rw [hf, sum_neg_distrib] at h
  exact self_eq_neg.1 h.symm

/-! ### Subgroups of `ZMod d` -/

theorem dvd_iff_val {h : ℕ} (hd : h ∣ d) (p : ZMod d) : (h : ZMod d) ∣ p ↔ h ∣ p.val := by
  constructor
  · rintro ⟨c, rfl⟩
    have h1 := congrArg (ZMod.castHom hd (ZMod h)) (ZMod.natCast_zmod_val ((h : ZMod d) * c))
    rw [map_natCast, map_mul, map_natCast, ZMod.natCast_self, zero_mul,
      ZMod.natCast_eq_zero_iff] at h1
    exact h1
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [← Nat.cast_mul, ← hc, ZMod.natCast_zmod_val]⟩

theorem codiv_mul_eq_zero_iff {h : ℕ} (hd : h ∣ d) (p : ZMod d) :
    ((d / h : ℕ) : ZMod d) * p = 0 ↔ (h : ZMod d) ∣ p := by
  have h0 : 0 < d / h := Nat.div_pos (Nat.le_of_dvd (NeZero.pos d) hd)
    (Nat.pos_of_dvd_of_pos hd (NeZero.pos d))
  conv_lhs => rw [← ZMod.natCast_zmod_val p]
  rw [dvd_iff_val hd, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  conv_lhs => lhs; rw [← Nat.div_mul_cancel hd]
  exact Nat.mul_dvd_mul_iff_left h0

/-- A subgroup of `ZMod d` of order `h` consists of the multiples of `d / h`. -/
theorem mem_iff_mul_eq_zero (H : AddSubgroup (ZMod d)) (x : ZMod d) :
    x ∈ H ↔ (Nat.card H : ZMod d) * x = 0 := by
  set n := Nat.card H with hn
  have hnd : n ∣ d := by
    simpa only [Nat.card_zmod] using H.card_addSubgroup_dvd_card
  have hn0 : 0 < n := Nat.card_pos
  set M := AddSubgroup.zmultiples ((d / n : ℕ) : ZMod d) with hM
  have hHM : ∀ y : ZMod d, (n : ZMod d) * y = 0 → y ∈ M := by
    intro y hy
    rw [← ZMod.natCast_zmod_val y, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hy
    have hdn : d / n ∣ y.val := by
      have : n * (d / n) ∣ n * y.val := by rwa [Nat.mul_div_cancel' hnd]
      exact Nat.dvd_of_mul_dvd_mul_left hn0 this
    obtain ⟨c, hc⟩ := hdn
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨c, ?_⟩
    rw [natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, mul_comm, ← hc, ZMod.natCast_zmod_val]
  have hle : H ≤ M := fun y hy => hHM y <| by
    have h1 : n • (⟨y, hy⟩ : H) = 0 := card_nsmul_eq_zero'
    simpa [nsmul_eq_mul] using congrArg Subtype.val h1
  have hcard : Nat.card M = n := by
    have hdiv : d / n ∣ d := Nat.div_dvd_of_dvd hnd
    have h0 : d / n ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (NeZero.pos d) hnd) hn0).ne'
    rw [hM, Nat.card_zmultiples, ZMod.addOrderOf_coe _ (NeZero.ne d), Nat.gcd_eq_right hdiv,
      Nat.div_div_self hnd (NeZero.ne d)]
  have heq : H = M := AddSubgroup.eq_of_le_of_card_ge hle (by rw [hcard])
  constructor
  · intro hx
    have h1 : n • (⟨x, hx⟩ : H) = 0 := card_nsmul_eq_zero'
    simpa [nsmul_eq_mul] using congrArg Subtype.val h1
  · intro hx
    rw [heq]
    exact hHM x hx

/-- A proper subgroup of `ZMod d` is annihilated by a nonzero element. -/
theorem exists_ne_zero_annihilates {H : AddSubgroup (ZMod d)} (hH : H ≠ ⊤) :
    ∃ p : ZMod d, p ≠ 0 ∧ ∀ x ∈ H, x * p = 0 := by
  have hnd : Nat.card H ∣ d := by
    simpa only [Nat.card_zmod] using H.card_addSubgroup_dvd_card
  refine ⟨(Nat.card H : ZMod d), fun c => ?_, fun x hx => by
    rw [mul_comm]; exact (mem_iff_mul_eq_zero H x).1 hx⟩
  rw [ZMod.natCast_eq_zero_iff] at c
  have : Nat.card H = d := Nat.dvd_antisymm hnd c
  exact hH (AddSubgroup.eq_top_of_card_eq H (by rw [this, Nat.card_zmod]))

/-! ### The case in which both frequency supports generate -/

/-- The signed addition rules of the two frequency lists. -/
structure Rules (X Y : ZMod d → L) (t q : ZMod d) : Prop where
  disj : ∀ a, X a = 0 ∨ Y a = 0
  negX : ∀ a, X a ≠ 0 → X (-a) ≠ 0
  negY : ∀ a, Y a ≠ 0 → Y (-a) ≠ 0
  step : ∀ a b, X a ≠ 0 → Y b ≠ 0 →
    (X (a + b) = X a ∧ b * t = 0) ∨ (Y (a + b) = Y b ∧ a * q = 0)

omit [NeZero d] [CharZero L] in
theorem Rules.symm {X Y : ZMod d → L} {t q : ZMod d} (h : Rules X Y t q) : Rules Y X q t :=
  ⟨fun a => (h.disj a).symm, h.negY, h.negX, fun a b ha hb => by
    rw [add_comm]
    exact (h.step b a hb ha).symm⟩

omit [NeZero d] [CharZero L] in
theorem Rules.mixed {X Y : ZMod d → L} {t q : ZMod d} (h : Rules X Y t q) :
    MixedAddition X Y :=
  ⟨h.disj, fun a b ha hb => (h.step a b ha hb).imp And.left And.left⟩

omit [NeZero d] [CharZero L] in
theorem Rules.sum_mem {X Y : ZMod d → L} {t q : ZMod d} (h : Rules X Y t q) {a b : ZMod d}
    (ha : X a ≠ 0) (hb : Y b ≠ 0) : X (a + b) ≠ 0 ∨ Y (a + b) ≠ 0 := by
  rcases h.step a b ha hb with ⟨c, -⟩ | ⟨c, -⟩
  · exact Or.inl (by rwa [c])
  · exact Or.inr (by rwa [c])

/-- If the second center vanishes and the first does not, the supports cannot both generate. -/
theorem Rules.false_of_one_center {X Y : ZMod d → L} {t q : ZMod d} (h : Rules X Y t q)
    (ht : t ≠ 0) (hYodd : ∀ a, Y (-a) = -Y a)
    (hgX : AddSubgroup.closure {a | X a ≠ 0} = ⊤)
    (hgY : AddSubgroup.closure {a | Y a ≠ 0} = ⊤) : False := by
  classical
  -- `J` is the annihilator of `t`
  let J : AddSubgroup (ZMod d) := (AddMonoidHom.mulRight t).ker
  have hJ : ∀ b, b ∈ J ↔ b * t = 0 := fun b => Iff.rfl
  have hJtop : J ≠ ⊤ := fun c => ht <| by
    have : (1 : ZMod d) ∈ J := c ▸ AddSubgroup.mem_top _
    simpa [hJ] using this
  have hnotY : ¬{a | Y a ≠ 0} ⊆ J := fun c =>
    hJtop (top_unique (hgY ▸ (AddSubgroup.closure_le _).2 c))
  have hnotX : ¬{a | X a ≠ 0} ⊆ J := fun c =>
    hJtop (top_unique (hgX ▸ (AddSubgroup.closure_le _).2 c))
  have hdiffJ : ∀ a a', X a ≠ 0 → X a' ≠ 0 → Y (a - a') ≠ 0 → a - a' ∈ J := by
    intro a a' ha ha' hc
    have h1 : a' + (a - a') = a := by abel
    rcases h.step a' (a - a') ha' hc with ⟨-, c⟩ | ⟨c, -⟩
    · exact c
    · rw [h1] at c
      exact absurd (c ▸ hc) (fun k => (h.disj a).elim ha k)
  have : Nontrivial (ZMod d) := by
    refine ⟨⟨t, 0, ht⟩⟩
  obtain ⟨hK, hcoset⟩ := colors (G := ZMod d) (X := {a | X a ≠ 0}) (Y := {a | Y a ≠ 0})
    h.negX h.negY (Set.disjoint_left.2 fun a ha hb => (h.disj a).elim ha hb) hgX hgY
    (fun a ha b hb => h.sum_mem ha hb)
  set K := AddSubgroup.closure ({a | X a ≠ 0} ∪ {a | Y a ≠ 0})ᶜ with hKdef
  have hcol : ∀ g ∉ K, X g ≠ 0 ∨ Y g ≠ 0 := fun g hg =>
    by_contra fun c => hg (AddSubgroup.subset_closure c)
  -- `K` lies in `J`
  have hKJ : K ≤ J := by
    obtain ⟨g, hg, h', hh, hgh⟩ : ∃ g, (g ∈ K ∨ X g ≠ 0) ∧ ∃ h', (h' ∈ K ∨ X h' ≠ 0) ∧
        ¬(g - h' ∈ K ∨ X (g - h') ≠ 0) := by
      by_contra hno
      push Not at hno
      let S : AddSubgroup (ZMod d) := AddSubgroup.ofSub {g | g ∈ K ∨ X g ≠ 0}
        ⟨0, Or.inl K.zero_mem⟩ fun x hx y hy => by
          rw [← sub_eq_add_neg]; exact hno x hx y hy
      have hS : ∀ g, g ∈ S ↔ g ∈ K ∨ X g ≠ 0 := fun g => Iff.rfl
      have hStop : S = ⊤ := top_unique (hgX ▸ (AddSubgroup.closure_le _).2
        fun a ha => (hS a).2 (Or.inr ha))
      obtain ⟨y, hy, hyK⟩ : ∃ y, Y y ≠ 0 ∧ y ∉ K := by
        by_contra c
        push Not at c
        exact hK (top_unique (hgY ▸ (AddSubgroup.closure_le _).2 fun y hy => c y hy))
      rcases (hS y).1 (hStop ▸ AddSubgroup.mem_top y) with c | c
      · exact hyK c
      · exact (h.disj y).elim c hy
    push Not at hgh
    obtain ⟨hghK, hghX⟩ := hgh
    have hgK : g ∉ K := by
      intro c
      rcases hh with hh | hh
      · exact hghK (K.sub_mem c hh)
      have hh' : h' ∉ K := fun e => hghK (K.sub_mem c e)
      have hn : -h' ∉ K := by rwa [neg_mem_iff]
      have h1 := (hcoset (-h') hn g c).1.2 (h.negX _ hh)
      rw [show -h' + g = g - h' by abel] at h1
      exact h1 hghX
    have hhK : h' ∉ K := by
      intro c
      rcases hg with hg | hg
      · exact hgK hg
      have h1 := (hcoset g hgK (-h') (K.neg_mem c)).1.2 hg
      rw [← sub_eq_add_neg] at h1
      exact h1 hghX
    have hXg : X g ≠ 0 := hg.resolve_left hgK
    have hXh : X h' ≠ 0 := hh.resolve_left hhK
    have hYc : Y (g - h') ≠ 0 := (hcol _ hghK).resolve_left (not_not.2 hghX)
    have hcJ := hdiffJ g h' hXg hXh hYc
    intro k hk
    have hXgk : X (g + k) ≠ 0 := (hcoset g hgK k hk).1.2 hXg
    have hYck : Y (g - h' + k) ≠ 0 := (hcoset _ hghK k hk).2.2 hYc
    have e : g + k - h' = g - h' + k := by abel
    have h1 := hdiffJ (g + k) h' hXgk hXh (e ▸ hYck)
    have h2 := J.sub_mem h1 hcJ
    rwa [show g + k - h' - (g - h') = k by abel] at h2
  have hcolJ : ∀ g ∉ J, X g ≠ 0 ∨ Y g ≠ 0 := fun g hg => hcol g fun c => hg (hKJ c)
  have hdiffX : ∀ a a', X a ≠ 0 → X a' ≠ 0 → a - a' ∉ J → X (a - a') ≠ 0 :=
    fun a a' ha ha' hn => (hcolJ _ hn).elim id fun c => absurd (hdiffJ a a' ha ha' c) hn
  -- the red residues modulo `J`, with zero, are the whole quotient
  have hexh : ∀ g, ∃ x, (X x ≠ 0 ∨ x = 0) ∧ g - x ∈ J := by
    let S : AddSubgroup (ZMod d) := AddSubgroup.ofSub {g | ∃ x, (X x ≠ 0 ∨ x = 0) ∧ g - x ∈ J}
      ⟨0, 0, Or.inr rfl, by simp⟩ (by
        rintro g ⟨a, ha, hga⟩ g' ⟨a', ha', hga'⟩
        rw [← sub_eq_add_neg]
        have e : g - g' - (a - a') = g - a - (g' - a') := by abel
        by_cases hn : a - a' ∈ J
        · refine ⟨0, Or.inr rfl, ?_⟩
          have := J.add_mem (J.sub_mem hga hga') hn
          rwa [show g - a - (g' - a') + (a - a') = g - g' - 0 by abel] at this
        · refine ⟨a - a', Or.inl ?_, e ▸ J.sub_mem hga hga'⟩
          rcases ha with ha | rfl
          · rcases ha' with ha' | rfl
            · exact hdiffX a a' ha ha' hn
            · simpa using ha
          · rcases ha' with ha' | rfl
            · simpa using h.negX _ ha'
            · simp at hn)
    have hStop : S = ⊤ := top_unique (hgX ▸ (AddSubgroup.closure_le _).2
      fun a ha => ⟨a, Or.inl ha, by simp⟩)
    intro g
    exact (hStop ▸ AddSubgroup.mem_top g : g ∈ S)
  obtain ⟨x0, hx0, hx0J⟩ := Set.not_subset.1 hnotX
  replace hx0J : x0 ∉ J := hx0J
  have hcard : Nat.card J * J.index = d := by rw [J.card_mul_index, Nat.card_zmod]
  by_cases hidx : J.index = 2
  · -- index two
    set E : Set (ZMod d) := {e | X e ≠ 0 ∧ e ∉ J} with hE
    have hsame : ∀ a b : ZMod d, a ∉ J → b ∉ J → a + b ∈ J := fun a b ha hb => by
      rw [AddSubgroup.add_mem_iff_of_index_two hidx]
      exact iff_of_false ha hb
    have hsubJ : ∀ a b : ZMod d, a ∉ J → b ∉ J → a - b ∈ J := fun a b ha hb => by
      rw [sub_eq_add_neg]
      exact hsame a (-b) ha (by rwa [neg_mem_iff])
    obtain ⟨u, hu⟩ : E.Nonempty := ⟨x0, hx0, hx0J⟩
    set M := AddSubgroup.closure (E - E) with hM
    have hMJ : M ≤ J := (AddSubgroup.closure_le _).2 (by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact hsubJ a b ha.2 hb.2)
    have hEneg : ∀ e ∈ E, -e ∈ E := fun e he => ⟨h.negX _ he.1, by rw [neg_mem_iff]; exact he.2⟩
    have hEM : ∀ e ∈ E, e - u ∈ M := fun e he =>
      AddSubgroup.subset_closure (Set.sub_mem_sub he hu)
    have h2u : -u - u ∈ M := hEM _ (hEneg u hu)
    -- every point of the coset `u + M` outside `E` is blue
    have hvJ : ∀ m ∈ M, u + m ∉ J := fun m hm c => hu.2 (by
      simpa using J.sub_mem c (hMJ hm))
    have hblue : ∀ m ∈ M, u + m ∉ E → Y (u + m) ≠ 0 := fun m hm hne =>
      (hcolJ _ (hvJ m hm)).resolve_left fun c => hne ⟨c, hvJ m hm⟩
    have hsum : ∀ v e, Y v ≠ 0 → v ∉ J → e ∈ E → Y (v + e) = Y v := by
      intro v e hv hvn he
      rcases h.step e v he.1 hv with ⟨c, -⟩ | ⟨c, -⟩
      · have h1 : X (e + v) ≠ 0 := by rw [c]; exact he.1
        have h2 := hdiffJ (e + v) e h1 he.1
        rw [add_sub_cancel_left] at h2
        exact absurd (h2 hv) hvn
      · rwa [add_comm]
    let Γ : SimpleGraph M :=
      { Adj := fun a b => a ≠ b ∧ (b : ZMod d) - a ∈ E - E
        symm := ⟨fun a b hab => ⟨hab.1.symm, by
          obtain ⟨x, hx, y, hy, e⟩ := hab.2
          simp only at e
          exact ⟨y, hy, x, hx, by simp only; rw [← neg_sub x y, e, neg_sub]⟩⟩⟩
        loopless := ⟨fun a ha => ha.1 rfl⟩ }
    have htrans : ∀ v w : M, ∃ φ : Γ ≃g Γ, φ v = w := by
      intro v w
      refine ⟨⟨Equiv.addRight (w - v), fun {a b} => ?_⟩, ?_⟩
      · change (_ ≠ _ ∧ _) ↔ (_ ≠ _ ∧ _)
        simp
      · change v + (w - v) = w
        abel
    have hpre : Γ.Preconnected := by
      have key : ∀ m : ZMod d, m ∈ M → ∀ a : M, ∀ b : M,
          (b : ZMod d) = a + m → Γ.Reachable a b := by
        intro m hm
        induction hm using AddSubgroup.closure_induction with
        | mem z hz =>
          intro a b hab
          by_cases e : a = b
          · rw [e]
          refine SimpleGraph.Adj.reachable ⟨e, ?_⟩
          rwa [hab, add_sub_cancel_left]
        | zero =>
          intro a b hab
          rw [add_zero] at hab
          rw [Subtype.ext hab]
        | add x y hx hy ihx ihy =>
          intro a b hab
          have hx' : x ∈ M := hx
          refine (ihx a ⟨a + x, M.add_mem a.2 hx'⟩ rfl).trans (ihy _ b ?_)
          simp only [hab]
          abel
        | neg x hx ih =>
          intro a b hab
          refine (ih b a ?_).symm
          rw [hab]
          abel
      intro a b
      exact key (b - a) (M.sub_mem b.2 a.2) a b (by abel)
    set C : Set M := {m | u + (m : ZMod d) ∈ E} with hC
    have hclique : Γ.IsClique C := fun a ha b hb hab =>
      ⟨hab, by
        have := Set.sub_mem_sub (show u + (b : ZMod d) ∈ E from hb)
          (show u + (a : ZMod d) ∈ E from ha)
        rwa [add_sub_add_left_eq_sub] at this⟩
    have hEeq : ∀ m ∈ M, u + m ∈ E := by
      by_contra hno
      push Not at hno
      obtain ⟨m, hm, hmE⟩ := hno
      -- the values of `Y` are constant along the edges left after deleting `E`
      have hedge : ∀ a b : M, AvoidStep Γ C a b → Y (u + a) = Y (u + b) := by
        rintro a b ⟨ha, hb, -, e1, he1, e2, he2, e⟩
        simp only at e
        have h1 : u + (a : ZMod d) + e1 = u + b + e2 := by
          have e' : (b : ZMod d) = a + (e1 - e2) := by rw [e]; abel
          rw [e']; abel
        rw [← hsum _ e1 (hblue _ a.2 ha) (hvJ _ a.2) he1, h1,
          hsum _ e2 (hblue _ b.2 hb) (hvJ _ b.2) he2]
      have hm' : -u - u - m ∈ M := M.sub_mem h2u hm
      have e' : u + (-u - u - m) = -(u + m) := by abel
      have hmE' : u + (-u - u - m) ∉ E := fun c => hmE (by
        rw [e'] at c
        simpa using hEneg _ c)
      have hpath := reflTransGen_avoidStep_of_isClique Γ hpre htrans hclique
        (x := ⟨m, hm⟩) (y := ⟨_, hm'⟩) hmE hmE'
      have hconst : ∀ b : M, Relation.ReflTransGen (AvoidStep Γ C) ⟨m, hm⟩ b →
          Y (u + m) = Y (u + b) := by
        intro b hb
        induction hb with
        | refl => rfl
        | tail _ st ih => exact ih.trans (hedge _ _ st)
      have h1 := hconst _ hpath
      simp only [e', hYodd] at h1
      exact hblue m hm hmE (self_eq_neg.1 h1)
    have hXM : ∀ z, X z ≠ 0 → z ∈ J → z ∈ M := by
      intro z hz hzJ
      have h1 : u - z ∉ J := fun c => hu.2 (by simpa using J.add_mem c hzJ)
      have h2 : u - z ∈ E := ⟨hdiffX u z hu.1 hz h1, h1⟩
      have h3 := M.neg_mem (hEM _ h2)
      rwa [show -(u - z - u) = z by abel] at h3
    -- hence `M = J`, and every blue point lies in `J`
    have hgen : AddSubgroup.closure {a | X a ≠ 0} ≤ M ⊔ AddSubgroup.zmultiples u := by
      refine (AddSubgroup.closure_le _).2 fun z hz => ?_
      by_cases hzJ : z ∈ J
      · exact AddSubgroup.mem_sup_left (hXM z hz hzJ)
      · have h1 := AddSubgroup.add_mem_sup (hEM z ⟨hz, hzJ⟩)
          (AddSubgroup.mem_zmultiples u)
        rwa [sub_add_cancel] at h1
    have hEJ : ∀ g ∉ J, X g ≠ 0 := fun g hg => by
      have hMeqJ : J ≤ M := by
        intro j hj
        have h1 : j ∈ M ⊔ AddSubgroup.zmultiples u :=
          hgen (hgX ▸ AddSubgroup.mem_top j)
        obtain ⟨m, hm, z, hz, hmz⟩ := AddSubgroup.mem_sup.1 h1
        obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
        have h2u' : (2 : ℤ) • u ∈ M := by
          have := M.neg_mem h2u
          rwa [show -(-u - u) = (2 : ℤ) • u by rw [two_zsmul]; abel] at this
        rcases Int.even_or_odd k with ⟨i, hi⟩ | ⟨i, hi⟩
        · rw [← hmz, show k = i * 2 by omega, mul_zsmul]
          exact M.add_mem hm (M.zsmul_mem h2u' i)
        · exfalso
          apply hu.2
          have h3 : u = j - m - i • ((2 : ℤ) • u) := by
            rw [← hmz, hi, ← mul_zsmul, add_zsmul, one_zsmul, mul_comm (2 : ℤ) i]
            abel
          rw [h3]
          exact J.sub_mem (J.sub_mem hj (hMJ hm)) (J.zsmul_mem (hMJ h2u') i)
      have h1 : g - u ∈ M := hMeqJ (hsubJ g u hg hu.2)
      have h2 := (hEeq _ h1)
      rw [add_sub_cancel] at h2
      exact h2.1
    exact hnotY fun y hy => by_contra fun c => (h.disj y).elim (hEJ y c) hy
  · -- index at least three
    have hidx2 : 2 ≤ J.index := by
      have h1 : J.index ≠ 1 := fun c => hJtop (AddSubgroup.index_eq_one.1 c)
      have h2 : J.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
      omega
    have hn3 : 3 ≤ J.index := by omega
    set n := J.index with hn
    have hnd : n ∣ d := ⟨Nat.card J, by rw [mul_comm, hcard]⟩
    have hcardJ : Nat.card J = d / n := by
      exact (Nat.div_eq_of_eq_mul_left (by omega : 0 < n) hcard.symm).symm
    have hJmem : ∀ g, g ∈ J ↔ (n : ZMod d) ∣ g := fun g => by
      rw [mem_iff_mul_eq_zero J g, hcardJ, codiv_mul_eq_zero_iff hnd]
    have hJnat : ∀ k : ℕ, (k : ZMod d) ∈ J ↔ n ∣ k := fun k => by
      rw [hJmem, dvd_iff_val hnd, ZMod.val_natCast, Nat.dvd_mod_iff hnd]
    let F : ℕ → Set (ZMod d) := fun k => {g | X g ≠ 0 ∧ g - (k : ZMod d) ∈ J}
    have hadd : ∀ a b : ℕ, ¬n ∣ a + b → ∀ g ∈ F a, ∀ g' ∈ F b, g + g' ∈ F (a + b) := by
      intro a b hab g hg g' hg'
      have h1 : g + g' - ((a + b : ℕ) : ZMod d) ∈ J := by
        have := J.add_mem hg.2 hg'.2
        rwa [show g - (a : ZMod d) + (g' - (b : ZMod d)) = g + g' - ((a + b : ℕ) : ZMod d) by
          push_cast; abel] at this
      refine ⟨?_, h1⟩
      have h2 : g - -g' ∉ J := by
        rw [sub_neg_eq_add]
        intro c
        have := J.sub_mem c h1
        rw [sub_sub_cancel, hJnat] at this
        exact hab this
      have := hdiffX g (-g') hg.1 (h.negX _ hg'.1) h2
      rwa [sub_neg_eq_add] at this
    have hne : ∀ k : ℕ, ¬n ∣ k → (F k).Nonempty := by
      intro k hk
      obtain ⟨x, hx, hkx⟩ := hexh k
      rcases hx with hx | rfl
      · exact ⟨x, hx, by simpa using J.neg_mem hkx⟩
      · rw [sub_zero, hJnat] at hkx
        exact absurd hkx hk
    have hneg : ∀ a b : ℕ, a + b = n → ∀ g ∈ F a, -g ∈ F b := by
      intro a b hab g hg
      refine ⟨h.negX _ hg.1, ?_⟩
      have h1 : ((a + b : ℕ) : ZMod d) ∈ J := by rw [hJnat, hab]
      have := J.neg_mem (J.add_mem hg.2 h1)
      rwa [show -(g - (a : ZMod d) + ((a + b : ℕ) : ZMod d)) = -g - (b : ZMod d) by
        push_cast; abel] at this
    have hsmall : ∀ k, 0 < k → k < n → ¬n ∣ k := fun k h0 h1 c =>
      absurd (Nat.le_of_dvd h0 c) (by omega)
    have hcardF : ∀ (x : ZMod d), x ∈ F 1 → ∀ a, 0 < a → a + 1 < n →
        (fun g => x + g) '' F a ⊆ F (a + 1) := by
      rintro x hx a ha ha' _ ⟨g, hg, rfl⟩
      have := hadd 1 a (hsmall _ (by omega) (by omega)) x hx g hg
      rwa [add_comm 1 a] at this
    obtain ⟨x0, hx0F⟩ := hne 1 (hsmall 1 (by omega) (by omega))
    have hmono : ∀ a b, 0 < a → a ≤ b → b < n → (F a).ncard ≤ (F b).ncard := by
      intro a b ha hab hb
      induction b, hab using Nat.le_induction with
      | base => exact le_rfl
      | succ b hab ih =>
        refine (ih (by omega)).trans ?_
        rw [← Set.ncard_image_of_injective (F b) (add_right_injective x0)]
        exact Set.ncard_le_ncard (hcardF x0 hx0F b (by omega) hb) (Set.toFinite _)
    have hsym : (F (n - 1)).ncard ≤ (F 1).ncard := by
      rw [← Set.ncard_image_of_injective _ (neg_injective (G := ZMod d))]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro _ ⟨g, hg, rfl⟩
      exact hneg (n - 1) 1 (by omega) g hg
    have himg : ∀ x ∈ F 1, ∀ a, 0 < a → a + 1 < n → (fun g => x + g) '' F a = F (a + 1) := by
      intro x hx a ha ha'
      refine Set.eq_of_subset_of_ncard_le (hcardF x hx a ha ha') ?_ (Set.toFinite _)
      rw [Set.ncard_image_of_injective _ (add_right_injective x)]
      exact ((hmono (a + 1) (n - 1) (by omega) (by omega) (by omega)).trans hsym).trans
        (hmono 1 a (by omega) (by omega) (by omega))
    -- translations preserving the first fiber
    set M := AddSubgroup.closure ((fun x => x - x0) '' F 1) with hM
    have hMJ : M ≤ J := (AddSubgroup.closure_le _).2 (by
      rintro _ ⟨x, hx, rfl⟩
      have := J.sub_mem hx.2 hx0F.2
      rwa [sub_sub_sub_cancel_right] at this)
    have hstab : ∀ z ∈ M, ∀ g ∈ F 1, z + g ∈ F 1 := by
      intro z hz
      rw [hM, ← AddSubgroup.mem_toAddSubmonoid,
        AddSubgroup.closure_toAddSubmonoid_of_isOfFinAddOrder fun _ _ =>
          isOfFinAddOrder_of_finite _] at hz
      induction hz using AddSubmonoid.closure_induction with
      | mem z hz =>
        obtain ⟨x, hx, rfl⟩ := hz
        intro g hg
        have h1 : x + g ∈ (fun g => x0 + g) '' F 1 := by
          rw [himg x0 hx0F 1 (by omega) (by omega), ← himg x hx 1 (by omega) (by omega)]
          exact ⟨g, hg, rfl⟩
        obtain ⟨g', hg', e⟩ := h1
        rwa [show x - x0 + g = g' by
          rw [show x - x0 + g = x + g - x0 by abel, ← e, add_sub_cancel_left]]
      | zero => exact fun g hg => by rwa [zero_add]
      | add a b _ _ ha hb =>
        intro g hg
        rw [add_assoc]
        exact ha _ (hb g hg)
    have hF1 : ∀ g, g ∈ F 1 ↔ g - x0 ∈ M := fun g =>
      ⟨fun hg => AddSubgroup.subset_closure ⟨g, hg, rfl⟩, fun hg => by
        simpa using hstab _ hg x0 hx0F⟩
    have hFk : ∀ k, 0 < k → k < n → ∀ g, g - k • x0 ∈ M → g ∈ F k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        intro _ g hg
        rw [show Nat.succ 0 = 1 from rfl, one_nsmul] at hg
        exact (hF1 g).2 hg
      | succ k hk ih =>
        intro hkn g hg
        rw [← himg x0 hx0F k (by omega) hkn]
        refine ⟨g - x0, ih (by omega) _ ?_, add_sub_cancel x0 g⟩
        rwa [show g - x0 - k • x0 = g - (k + 1) • x0 by rw [succ_nsmul]; abel]
    have hFk' : ∀ k, 0 < k → k < n → ∀ g ∈ F k, g - k • x0 ∈ M := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        intro _ g hg
        rw [show Nat.succ 0 = 1 from rfl, one_nsmul]
        exact (hF1 g).1 hg
      | succ k hk ih =>
        intro hkn g hg
        rw [← himg x0 hx0F k (by omega) hkn] at hg
        obtain ⟨g', hg', rfl⟩ := hg
        have := ih (by omega) g' hg'
        rwa [show x0 + g' - (k + 1) • x0 = g' - k • x0 by rw [succ_nsmul]; abel]
    have hnx : n • x0 ∈ M := by
      have h1 := hFk' (n - 1) (by omega) (by omega) _ (hneg 1 (n - 1) (by omega) x0 hx0F)
      have h2 := M.neg_mem h1
      rwa [show -(-x0 - (n - 1) • x0) = n • x0 by
        conv_rhs => rw [show n = n - 1 + 1 by omega, succ_nsmul]
        abel] at h2
    have hXM : ∀ z, X z ≠ 0 → z ∈ J → z ∈ M := by
      intro z hz hzJ
      have h1 : x0 - z ∉ J := fun c => by
        have h2 := J.add_mem c hzJ
        rw [sub_add_cancel] at h2
        have := J.sub_mem h2 hx0F.2
        rw [sub_sub_cancel, hJnat] at this
        exact hsmall 1 (by omega) (by omega) this
      have h2 : x0 - z ∈ F 1 := ⟨hdiffX x0 z hx0F.1 hz h1, by
        have := J.sub_mem hx0F.2 hzJ
        rwa [sub_right_comm] at this⟩
      have h3 := M.neg_mem ((hF1 _).1 h2)
      rwa [show -(x0 - z - x0) = z by abel] at h3
    have hgen : AddSubgroup.closure {a | X a ≠ 0} ≤ M ⊔ AddSubgroup.zmultiples x0 := by
      refine (AddSubgroup.closure_le _).2 fun z hz => ?_
      by_cases hzJ : z ∈ J
      · exact AddSubgroup.mem_sup_left (hXM z hz hzJ)
      · set k := z.val % n with hk
        have hzk : z - (k : ZMod d) ∈ J := by
          have e : z = (k : ZMod d) + ((n * (z.val / n) : ℕ) : ZMod d) := by
            rw [← Nat.cast_add, hk, Nat.mod_add_div, ZMod.natCast_zmod_val]
          have h1 : ((n * (z.val / n) : ℕ) : ZMod d) ∈ J := (hJnat _).2 (dvd_mul_right _ _)
          rwa [← show z - (k : ZMod d) = ((n * (z.val / n) : ℕ) : ZMod d) from
            sub_eq_of_eq_add' e] at h1
        have hk0 : 0 < k := by
          refine Nat.pos_of_ne_zero fun c => hzJ ?_
          rwa [c, Nat.cast_zero, sub_zero] at hzk
        have h1 := hFk' k hk0 (Nat.mod_lt _ (by omega)) z ⟨hz, hzk⟩
        have h2 := AddSubgroup.add_mem_sup h1
          (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples x0) k)
        rwa [sub_add_cancel] at h2
    have hkx : ∀ k : ℕ, k • x0 - (k : ZMod d) ∈ J := fun k => by
      have := J.nsmul_mem hx0F.2 k
      rwa [nsmul_sub, Nat.cast_one, nsmul_one] at this
    have hJM : J ≤ M := by
      intro j hj
      have h1 : j ∈ M ⊔ AddSubgroup.zmultiples x0 := hgen (hgX ▸ AddSubgroup.mem_top j)
      obtain ⟨m, hm, z, hz, hmz⟩ := AddSubgroup.mem_sup.1 h1
      obtain ⟨i, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
      have h2 : i • x0 ∈ J := by
        have := J.sub_mem hj (hMJ hm)
        rwa [← hmz, add_sub_cancel_left] at this
      have h3 : ((i : ℤ) : ZMod d) ∈ J := by
        have h4 := J.sub_mem h2 (J.zsmul_mem hx0F.2 i)
        rwa [smul_sub, sub_sub_cancel, Nat.cast_one, zsmul_one] at h4
      have h5 : (n : ℤ) ∣ i := by
        obtain ⟨c, rfl | rfl⟩ := Int.eq_nat_or_neg i
        · rw [Int.cast_natCast, hJnat] at h3
          exact Int.natCast_dvd_natCast.2 h3
        · rw [Int.cast_neg, neg_mem_iff, Int.cast_natCast, hJnat] at h3
          exact (Int.natCast_dvd_natCast.2 h3).neg_right
      obtain ⟨c, rfl⟩ := h5
      rw [← hmz, mul_comm, mul_zsmul, natCast_zsmul]
      exact M.add_mem hm (M.zsmul_mem hnx c)
    have hXall : ∀ g ∉ J, X g ≠ 0 := fun g hg => by
      set k := g.val % n with hk
      have hgk : g - (k : ZMod d) ∈ J := by
        have e : g = (k : ZMod d) + ((n * (g.val / n) : ℕ) : ZMod d) := by
          rw [← Nat.cast_add, hk, Nat.mod_add_div, ZMod.natCast_zmod_val]
        have h1 : ((n * (g.val / n) : ℕ) : ZMod d) ∈ J := (hJnat _).2 (dvd_mul_right _ _)
        rwa [← show g - (k : ZMod d) = ((n * (g.val / n) : ℕ) : ZMod d) from
          sub_eq_of_eq_add' e] at h1
      have hk0 : 0 < k := by
        refine Nat.pos_of_ne_zero fun c => hg ?_
        rwa [c, Nat.cast_zero, sub_zero] at hgk
      have h1 : g - k • x0 ∈ J := by
        have := J.sub_mem hgk (hkx k)
        rwa [sub_sub_sub_cancel_right] at this
      exact (hFk k hk0 (Nat.mod_lt _ (by omega)) g (hJM h1)).1
    exact hnotY fun y hy => by_contra fun c => (h.disj y).elim (hXall y c) hy

/-! ### The Fourier identities -/

omit [CharZero L] in
/-- `eq:color-products` before normalization: the mixed coefficient of the cyclic identity. -/
theorem mixed_coefficient (A B : ZMod d → L) (t q : ZMod d)
    (hA : ∀ x, A (t - x) = -A x) (hB : ∀ x, B (q - x) = -B x)
    (hcyc : ∀ i j k, i + j + k = t + q →
      A i * (B j + B k) + A j * (B k + B i) + A k * (B i + B j) = 0)
    (a b : ZMod d) (hBa : dft ψ B a = 0) (hAb : dft ψ A b = 0) :
    dft ψ A a * dft ψ B b - ψ (-(b * t)) * (dft ψ A (a - b) * dft ψ B b)
      - ψ (-(a * q)) * (dft ψ A a * dft ψ B (b - a)) = 0 := by
  set w : ZMod d → ZMod d → L := fun i j => ψ (-(a * i)) * ψ (-(b * j)) with hw
  have hsum : ∑ i, ∑ j, w i j *
      (A i * B j + A i * B (t + q - i - j) + A j * B (t + q - i - j) + A j * B i +
        A (t + q - i - j) * B i + A (t + q - i - j) * B j) = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    have h := hcyc i j (t + q - i - j) (by abel)
    rw [show A i * B j + A i * B (t + q - i - j) + A j * B (t + q - i - j) + A j * B i +
        A (t + q - i - j) * B i + A (t + q - i - j) * B j = 0 by rw [← h]; ring, mul_zero]
  simp_rw [mul_add, sum_add_distrib] at hsum
  have h1 : ∑ i, ∑ j, w i j * (A i * B j) = dft ψ A a * dft ψ B b := by
    rw [dft, dft, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hw]
    ring
  have h4 : ∑ i, ∑ j, w i j * (A j * B i) = dft ψ A b * dft ψ B a := by
    rw [sum_comm, dft, dft, sum_mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [hw]
    ring
  -- reindex the second argument by the third one
  have hre : ∀ (c : ZMod d) (f : ZMod d → ZMod d → L),
      ∑ i, ∑ j, f i j = ∑ i, ∑ k, f i (c - i - k) := fun c f =>
    sum_congr rfl fun i _ => (Equiv.sum_comp (Equiv.subLeft (c - i)) (f i)).symm
  have h2 : ∑ i, ∑ j, w i j * (A i * B (t + q - i - j)) =
      ψ (-(b * (t + q))) * (dft ψ A (a - b) * dft ψ B (-b)) := by
    rw [hre (t + q), dft, dft, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [show t + q - i - (t + q - i - k) = k by abel, hw]
    have e : ψ (-(a * i)) * ψ (-(b * (t + q - i - k))) =
        ψ (-(b * (t + q))) * ψ (-((a - b) * i)) * ψ (-(-b * k)) := by
      simp only [← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp only [e]
    ring
  have h3 : ∑ i, ∑ j, w i j * (A j * B (t + q - i - j)) =
      ψ (-(a * (t + q))) * (dft ψ A (b - a) * dft ψ B (-a)) := by
    rw [sum_comm, hre (t + q), dft, dft, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [show t + q - (t + q - j - k) - j = k by abel, hw]
    have e : ψ (-(a * (t + q - j - k))) * ψ (-(b * j)) =
        ψ (-(a * (t + q))) * ψ (-((b - a) * j)) * ψ (-(-a * k)) := by
      simp only [← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp only [e]
    ring
  have h5 : ∑ i, ∑ j, w i j * (A (t + q - i - j) * B i) =
      ψ (-(b * (t + q))) * (dft ψ B (a - b) * dft ψ A (-b)) := by
    rw [hre (t + q), dft, dft, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [show t + q - i - (t + q - i - k) = k by abel, hw]
    have e : ψ (-(a * i)) * ψ (-(b * (t + q - i - k))) =
        ψ (-(b * (t + q))) * ψ (-((a - b) * i)) * ψ (-(-b * k)) := by
      simp only [← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp only [e]
    ring
  have h6 : ∑ i, ∑ j, w i j * (A (t + q - i - j) * B j) =
      ψ (-(a * (t + q))) * (dft ψ B (b - a) * dft ψ A (-a)) := by
    rw [sum_comm, hre (t + q), dft, dft, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [show t + q - (t + q - j - k) - j = k by abel, hw]
    have e : ψ (-(a * (t + q - j - k))) * ψ (-(b * j)) =
        ψ (-(a * (t + q))) * ψ (-((b - a) * j)) * ψ (-(-a * k)) := by
      simp only [← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp only [e]
    ring
  rw [h1, h2, h3, h4, h5, h6, dft_neg hB, dft_neg hB, dft_neg hA, dft_neg hA, hAb, hBa] at hsum
  have eb : ψ (-(b * (t + q))) * ψ (b * q) = ψ (-(b * t)) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  have ea : ψ (-(a * (t + q))) * ψ (a * t) = ψ (-(a * q)) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  linear_combination hsum + (dft ψ A (a - b) * dft ψ B b) * eb +
    (dft ψ B (b - a) * dft ψ A a) * ea

/-- The cyclic identity gives the signed addition rules on the two frequency supports. -/
theorem rules_of_cyclic (hψ : ∀ c, ψ c = 1 → c = 0) (A B : ZMod d → L) (t q : ZMod d)
    (hA : ∀ x, A (t - x) = -A x) (hB : ∀ x, B (q - x) = -B x)
    (hcyc : ∀ i j k, i + j + k = t + q →
      A i * (B j + B k) + A j * (B k + B i) + A k * (B i + B j) = 0)
    (hdisj : ∀ a, dft ψ A a = 0 ∨ dft ψ B a = 0) :
    Rules (fun a => ψ (a * t) * dft ψ A a) (fun b => ψ (b * q) * dft ψ B b) t q := by
  have hu : ∀ c, ψ c ≠ 0 := fun c h => by
    have h1 : ψ c * ψ (-c) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  have hX : ∀ a, ψ (a * t) * dft ψ A a ≠ 0 ↔ dft ψ A a ≠ 0 := fun a => by simp [hu]
  have hY : ∀ a, ψ (a * q) * dft ψ B a ≠ 0 ↔ dft ψ B a ≠ 0 := fun a => by simp [hu]
  have nX : ∀ a, dft ψ A a ≠ 0 → dft ψ A (-a) ≠ 0 := fun a ha => by
    rw [dft_neg hA]; exact neg_ne_zero.2 (mul_ne_zero (hu _) ha)
  have nY : ∀ a, dft ψ B a ≠ 0 → dft ψ B (-a) ≠ 0 := fun a ha => by
    rw [dft_neg hB]; exact neg_ne_zero.2 (mul_ne_zero (hu _) ha)
  -- values at negative frequencies
  have vX : ∀ a, ψ (-a * t) * dft ψ A (-a) = -dft ψ A a := fun a => by
    rw [dft_neg hA, mul_neg, ← mul_assoc, ← AddChar.map_add_eq_mul,
      show -a * t + a * t = 0 by ring, AddChar.map_zero_eq_one, one_mul]
  have vY : ∀ a, ψ (-a * q) * dft ψ B (-a) = -dft ψ B a := fun a => by
    rw [dft_neg hB, mul_neg, ← mul_assoc, ← AddChar.map_add_eq_mul,
      show -a * q + a * q = 0 by ring, AddChar.map_zero_eq_one, one_mul]
  -- the basic rule: exactly one summand survives
  have base : ∀ a b, dft ψ A a ≠ 0 → dft ψ B b ≠ 0 →
      (dft ψ A (a - b) ≠ 0 ∧
          ψ (a * t) * dft ψ A a = ψ ((a - b) * t) * dft ψ A (a - b)) ∨
        (dft ψ B (b - a) ≠ 0 ∧
          ψ (b * q) * dft ψ B b = ψ ((b - a) * q) * dft ψ B (b - a)) := by
    intro a b ha hb
    have h := mixed_coefficient A B t q hA hB hcyc a b ((hdisj a).resolve_left ha)
      ((hdisj b).resolve_right hb)
    by_cases h1 : dft ψ A (a - b) = 0
    · right
      rw [h1] at h
      simp only [zero_mul, mul_zero, sub_zero] at h
      have h2 : dft ψ B b = ψ (-(a * q)) * dft ψ B (b - a) := by
        refine mul_left_cancel₀ ha ?_
        linear_combination h
      refine ⟨fun c => hb (by rw [h2, c, mul_zero]), ?_⟩
      rw [h2, ← mul_assoc, ← AddChar.map_add_eq_mul]
      congr 2
      ring
    · left
      have h2 : dft ψ B (b - a) = 0 := by
        refine (hdisj (b - a)).resolve_left ?_
        have := nX _ h1
        rwa [neg_sub] at this
      rw [h2] at h
      simp only [mul_zero, sub_zero] at h
      have h3 : dft ψ A a = ψ (-(b * t)) * dft ψ A (a - b) := by
        refine mul_right_cancel₀ hb ?_
        linear_combination h
      refine ⟨h1, ?_⟩
      rw [h3, ← mul_assoc, ← AddChar.map_add_eq_mul]
      congr 2
      ring
  have hchar : ∀ c x : L, x ≠ 0 → c * x = x → c = 1 := fun c x hx h =>
    mul_right_cancel₀ hx (by rw [h, one_mul])
  refine ⟨fun a => (hdisj a).imp (fun h => by simp [h]) (fun h => by simp [h]),
    fun a ha => (hX _).2 (nX a ((hX _).1 ha)), fun a ha => (hY _).2 (nY a ((hY _).1 ha)),
    fun a b ha hb => ?_⟩
  rw [hX] at ha
  rw [hY] at hb
  have p := base a (-b) ha (nY b hb)
  have m := base (-a) b (nX a ha) hb
  rw [sub_neg_eq_add, show -b - a = -(a + b) by abel] at p
  rw [show -a - b = -(a + b) by abel, sub_neg_eq_add, add_comm b a] at m
  by_cases hab : dft ψ A (a + b) = 0
  · have hab' : dft ψ A (-(a + b)) = 0 := by
      by_contra c
      have := nX _ c
      rw [neg_neg] at this
      exact this hab
    have m' := m.resolve_left (fun c => c.1 hab')
    have p' := p.resolve_left (fun c => c.1 hab)
    refine Or.inr ⟨m'.2.symm, hψ _ ?_⟩
    -- comparing the two forms of the rule
    have h1 := p'.2
    rw [vY, vY] at h1
    have h2 : dft ψ B (a + b) = dft ψ B b := (neg_inj.1 h1).symm
    have h3 := m'.2
    rw [h2] at h3
    refine hchar _ _ (mul_ne_zero (hu (b * q)) hb) ?_
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, show a * q + b * q = (a + b) * q by ring]
    exact h3.symm
  · have hab' : dft ψ A (-(a + b)) ≠ 0 := nX _ hab
    have hB0 : dft ψ B (a + b) = 0 := (hdisj _).resolve_left hab
    have hB0' : dft ψ B (-(a + b)) = 0 := (hdisj _).resolve_left hab'
    have p' := p.resolve_right (fun c => c.1 hB0')
    have m' := m.resolve_right (fun c => c.1 hB0)
    refine Or.inl ⟨p'.2.symm, hψ _ ?_⟩
    have h1 := m'.2
    rw [vX, vX] at h1
    have h2 : dft ψ A (a + b) = dft ψ A a := (neg_inj.1 h1).symm
    have h3 := p'.2
    rw [h2] at h3
    refine hchar _ _ (mul_ne_zero (hu (a * t)) ha) ?_
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, show b * t + a * t = (a + b) * t by ring]
    exact h3.symm

/-- The separation over a field containing the roots of unity. -/
theorem separation (hψ : ∀ c, ψ c = 1 → c = 0) (A B : ZMod d → L) (t q : ZMod d)
    (hA : ∀ x, A (t - x) = -A x) (hB : ∀ x, B (q - x) = -B x) (hA0 : A ≠ 0)
    (hcyc : ∀ i j k, i + j + k = t + q →
      A i * (B j + B k) + A j * (B k + B i) + A k * (B i + B j) = 0)
    (hper : ∀ p, Function.Periodic B p → p = 0) :
    ∃ h : ℕ, 1 < h ∧ h < d ∧ h ∣ d ∧ (h : ZMod d) ∣ q ∧
      (∀ p, Function.Periodic A p ↔ (h : ZMod d) ∣ p) ∧
      ∀ x, ¬(h : ZMod d) ∣ x → ((d / h : ℕ) : L) * B x = ∑ j ∈ range (d / h), B (x + j * h) := by
  classical
  have hd0 : (d : L) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hAm := sum_eq_zero_of_odd hA
  have hBm := sum_eq_zero_of_odd hB
  -- the convolution vanishes
  have hconv : ∀ n, ∑ j, A j * B (n - j) = 0 := by
    intro n
    set i := t + q - n with hi
    have h0 : ∑ j, (A i * (B j + B (t + q - i - j)) + A j * (B (t + q - i - j) + B i) +
        A (t + q - i - j) * (B i + B j)) = 0 :=
      sum_eq_zero fun j _ => hcyc i j _ (by abel)
    have hn : ∀ j, t + q - i - j = n - j := fun j => by rw [hi]; abel
    simp only [hn, sum_add_distrib, mul_add] at h0
    have e1 : ∑ j, A i * B j = 0 := by rw [← mul_sum, hBm, mul_zero]
    have e2 : ∑ j, A i * B (n - j) = 0 := by
      rw [← mul_sum, show ∑ j, B (n - j) = 0 from
        (Equiv.sum_comp (Equiv.subLeft n) B).trans hBm, mul_zero]
    have e3 : ∑ j, A j * B i = 0 := by rw [← sum_mul, hAm, zero_mul]
    have e4 : ∑ j, A (n - j) * B i = 0 := by
      rw [← sum_mul, show ∑ j, A (n - j) = 0 from
        (Equiv.sum_comp (Equiv.subLeft n) A).trans hAm, zero_mul]
    have e5 : ∑ j, A (n - j) * B j = ∑ j, A j * B (n - j) := by
      refine (Equiv.sum_comp (Equiv.subLeft n) (fun j => A (n - j) * B j)).symm.trans ?_
      exact sum_congr rfl fun j _ => by simp [Equiv.subLeft_apply]
    rw [e1, e2, e3, e4, e5] at h0
    simp only [zero_add, add_zero] at h0
    exact add_self_eq_zero.1 h0
  have hdisj : ∀ a, dft ψ A a = 0 ∨ dft ψ B a = 0 := by
    intro a
    rw [← mul_eq_zero, dft, dft, sum_mul_sum]
    have h1 : ∀ i, ∑ j, ψ (-(a * i)) * A i * (ψ (-(a * j)) * B j) =
        ∑ n, ψ (-(a * n)) * (A i * B (n - i)) := fun i => by
      refine Fintype.sum_equiv (Equiv.addLeft i) _ _ fun j => ?_
      simp only [Equiv.coe_addLeft, add_sub_cancel_left]
      rw [mul_add, neg_add, AddChar.map_add_eq_mul]
      ring
    simp_rw [h1]
    rw [sum_comm]
    exact sum_eq_zero fun n _ => by rw [← mul_sum, hconv, mul_zero]
  have R := rules_of_cyclic hψ A B t q hA hB hcyc hdisj
  set X := fun a => ψ (a * t) * dft ψ A a with hXdef
  set Y := fun b => ψ (b * q) * dft ψ B b with hYdef
  have hu : ∀ c, ψ c ≠ 0 := fun c h => by
    have h1 : ψ c * ψ (-c) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  have hX : ∀ a, X a ≠ 0 ↔ dft ψ A a ≠ 0 := fun a => by simp [hXdef, hu]
  have hY : ∀ a, Y a ≠ 0 ↔ dft ψ B a ≠ 0 := fun a => by simp [hYdef, hu]
  have hX0 : X 0 = 0 := by simp [hXdef, dft, hAm]
  have hY0 : Y 0 = 0 := by simp [hYdef, dft, hBm]
  -- `Y` generates
  have hgY : AddSubgroup.closure {a | Y a ≠ 0} = ⊤ := by
    by_contra hne
    obtain ⟨p, hp, h⟩ := exists_ne_zero_annihilates hne
    exact hp (hper p ((periodic_iff hψ B p).2 fun a ha =>
      h a (AddSubgroup.subset_closure ((hY a).2 ha))))
  obtain ⟨a0, ha0⟩ : ∃ a, X a ≠ 0 := by
    by_contra c
    push Not at c
    refine hA0 (funext fun x => ?_)
    have h := dft_inversion hψ A x
    rw [sum_eq_zero fun a _ => by
      rw [not_not.1 (fun e => (hX a).2 e (c a)), zero_mul]] at h
    exact (mul_eq_zero.1 h.symm).resolve_left hd0
  have hd1 : Nontrivial (ZMod d) := ⟨⟨a0, 0, fun c => ha0 (c ▸ hX0)⟩⟩
  -- `X` does not generate
  have hgX : AddSubgroup.closure {a | X a ≠ 0} ≠ ⊤ := by
    intro hgX
    have oddX : t = 0 → ∀ a, X (-a) = -X a := fun ht a => by
      simp only [hXdef, ht, mul_zero, AddChar.map_zero_eq_one, one_mul]
      rw [dft_neg hA, ht, mul_zero, AddChar.map_zero_eq_one, one_mul]
    have oddY : q = 0 → ∀ a, Y (-a) = -Y a := fun hq a => by
      simp only [hYdef, hq, mul_zero, AddChar.map_zero_eq_one, one_mul]
      rw [dft_neg hB, hq, mul_zero, AddChar.map_zero_eq_one, one_mul]
    by_cases ht : t = 0
    · by_cases hq : q = 0
      · have hXne : X ≠ 0 := fun c => ha0 (congrFun c a0)
        have hYne : Y ≠ 0 := fun c => by
          rw [show {a | Y a ≠ 0} = ∅ by
              ext a; simp [c], AddSubgroup.closure_empty] at hgY
          exact bot_ne_top hgY
        have := mixed_colors (G := ZMod d) (t := 0) (q := 0) R.mixed
          (fun x => by rw [zero_sub]; exact oddX ht x)
          (fun x => by rw [zero_sub]; exact oddY hq x) hXne hYne
        rcases this with ⟨c, -⟩ | ⟨c, -⟩ <;> rw [hgX, hgY] at c <;> exact lt_irrefl _ c
      · exact R.symm.false_of_one_center hq (oddX ht) hgY hgX
    · by_cases hq : q = 0
      · exact R.false_of_one_center ht (oddY hq) hgX hgY
      · obtain ⟨b, hb, hbt⟩ : ∃ b, Y b ≠ 0 ∧ b * t ≠ 0 := by
          by_contra c
          push Not at c
          have : AddSubgroup.closure {a | Y a ≠ 0} ≤ (AddMonoidHom.mulRight t).ker :=
            (AddSubgroup.closure_le _).2 fun y hy => c y hy
          rw [hgY, top_le_iff] at this
          refine ht ?_
          have h1 : (1 : ZMod d) ∈ (AddMonoidHom.mulRight t).ker := this ▸ AddSubgroup.mem_top _
          simpa using h1
        have haq : ∀ a, X a ≠ 0 → a * q = 0 := fun a ha => by
          rcases R.step a b ha hb with ⟨-, c⟩ | ⟨-, c⟩
          · exact absurd c hbt
          · exact c
        have : AddSubgroup.closure {a | X a ≠ 0} ≤ (AddMonoidHom.mulRight q).ker :=
          (AddSubgroup.closure_le _).2 fun x hx => haq x hx
        rw [hgX, top_le_iff] at this
        refine hq ?_
        have h1 : (1 : ZMod d) ∈ (AddMonoidHom.mulRight q).ker := this ▸ AddSubgroup.mem_top _
        simpa using h1
  set H := AddSubgroup.closure {a | X a ≠ 0} with hHdef
  set h := Nat.card H with hh
  have hhd : h ∣ d := by simpa only [Nat.card_zmod] using H.card_addSubgroup_dvd_card
  have hHmem : ∀ x, x ∈ H ↔ (h : ZMod d) * x = 0 := mem_iff_mul_eq_zero H
  have hXH : ∀ a, X a ≠ 0 → a ∈ H := fun a ha => AddSubgroup.subset_closure ha
  have h1h : 1 < h := by
    have h0 : 0 < h := Nat.card_pos
    refine lt_of_le_of_ne h0 fun c => ha0 ?_
    have : a0 = 0 := by simpa [← c] using (hHmem a0).1 (hXH a0 ha0)
    rw [this, hX0]
  have hhlt : h < d := by
    refine lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos d) hhd) fun c => hgX ?_
    exact AddSubgroup.eq_top_of_card_eq H (by rw [← hh, c, Nat.card_zmod])
  -- the codivisor lies in `H`
  have hgen : ((d / h : ℕ) : ZMod d) ∈ H := by
    rw [hHmem, ← Nat.cast_mul, Nat.mul_div_cancel' hhd, ZMod.natCast_self]
  have hdvdH : ∀ p : ZMod d, (∀ a ∈ H, a * p = 0) ↔ (h : ZMod d) ∣ p := by
    intro p
    constructor
    · intro c
      exact (codiv_mul_eq_zero_iff hhd p).1 (c _ hgen)
    · rintro ⟨m, rfl⟩ a ha
      rw [← mul_assoc, mul_comm a, (hHmem a).1 ha, zero_mul]
  -- the blue levels outside `H` are constant on cosets
  have hYshift : ∀ g ∉ H, ∀ k ∈ H, Y (g + k) = Y g := by
    intro g hg k hk
    refine apply_add_eq_of_mem_closure (J := H) (S := {a | X a ≠ 0}) (f := Y)
      (fun a ha => hXH a ha) (fun g hg z hz hfg => ?_) g hg k hk
    rcases R.step z g hz hfg with ⟨c, -⟩ | ⟨c, -⟩
    · have h1 : z + g ∈ H := hXH _ (by rw [c]; exact hz)
      exact absurd (by simpa using H.sub_mem h1 (hXH z hz)) hg
    · rwa [add_comm]
  have hHq : ∀ a ∈ H, a * q = 0 := by
    obtain ⟨y, hy, hyH⟩ : ∃ y, Y y ≠ 0 ∧ y ∉ H := by
      by_contra c
      push Not at c
      exact hgX (top_unique (hgY ▸ (AddSubgroup.closure_le _).2 fun y hy => c y hy))
    have : H ≤ (AddMonoidHom.mulRight q).ker := (AddSubgroup.closure_le _).2 fun a ha => by
      rcases R.step a y ha hy with ⟨c, -⟩ | ⟨-, c⟩
      · have h1 : a + y ∈ H := hXH _ (by rw [c]; exact ha)
        exact absurd (by simpa using H.sub_mem h1 (hXH a ha)) hyH
      · exact c
    exact fun a ha => this ha
  have hBshift : ∀ g ∉ H, ∀ k ∈ H, dft ψ B (g + k) = dft ψ B g := by
    intro g hg k hk
    have h1 := hYshift g hg k hk
    simp only [hYdef] at h1
    rw [add_mul, hHq k hk, add_zero] at h1
    exact mul_left_cancel₀ (hu _) h1
  refine ⟨h, h1h, hhlt, hhd, (hdvdH q).1 hHq, fun p => ?_, fun x hx => ?_⟩
  · rw [periodic_iff hψ, ← hdvdH]
    constructor
    · intro c a ha
      have : H ≤ (AddMonoidHom.mulRight p).ker := (AddSubgroup.closure_le _).2
        fun a ha => c a ((hX a).1 ha)
      exact this ha
    · intro c a ha
      exact c a (hXH a ((hX a).2 ha))
  · -- the average over the lifts keeps the frequencies in `H`
    set n := d / h with hn
    have hmem : ∀ a, a ∈ H ↔ ψ (a * h) = 1 := fun a => by
      rw [hHmem, mul_comm]
      exact ⟨fun c => by rw [c, AddChar.map_zero_eq_one], hψ _⟩
    have hgeom : ∀ a, ∑ j ∈ range n, ψ (a * (x + j * h)) =
        if a ∈ H then (n : L) * ψ (a * x) else 0 := by
      intro a
      have e : ∀ j : ℕ, ψ (a * (x + j * h)) = ψ (a * x) * ψ (a * h) ^ j := fun j => by
        rw [mul_add, AddChar.map_add_eq_mul, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
          mul_left_comm]
      simp_rw [e]
      rw [← mul_sum]
      split
      · next c => simp [(hmem a).1 c, mul_comm]
      · next c =>
        have c1 : ψ (a * h) ≠ 1 := fun e => c ((hmem a).2 e)
        have c2 : ψ (a * h) ^ n = 1 := by
          rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
            show (n : ZMod d) * (a * h) = a * ((h * n : ℕ) : ZMod d) by push_cast; ring,
            hn, Nat.mul_div_cancel' hhd, ZMod.natCast_self, mul_zero, AddChar.map_zero_eq_one]
        rw [geom_sum_eq c1, c2, sub_self, zero_div, mul_zero]
    have hrest : ∑ a ∈ univ.filter (· ∉ H), dft ψ B a * ψ (a * x) = 0 := by
      set k : ZMod d := ((d / h : ℕ) : ZMod d) with hk
      have hkx : ψ (k * x) ≠ 1 := fun e => hx ((codiv_mul_eq_zero_iff hhd x).1 (hψ _ e))
      set S := ∑ a ∈ univ.filter (· ∉ H), dft ψ B a * ψ (a * x) with hS
      have h1 : S = ψ (k * x) * S := by
        conv_lhs => rw [hS]
        rw [hS, mul_sum]
        symm
        refine sum_equiv (Equiv.addRight k) (fun a => ?_) (fun a ha => ?_)
        · simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight]
          rw [H.add_mem_cancel_right hgen]
        · simp only [mem_filter, mem_univ, true_and] at ha
          simp only [Equiv.coe_addRight]
          rw [hBshift a ha k hgen, add_mul, AddChar.map_add_eq_mul]
          ring
      by_contra hS0
      exact hkx (mul_right_cancel₀ hS0 (by rw [one_mul, ← h1]))
    apply mul_left_cancel₀ hd0
    have lhs : (d : L) * ((n : L) * B x) = (n : L) * ∑ a, dft ψ B a * ψ (a * x) := by
      rw [dft_inversion hψ]
      ring
    have rhs : (d : L) * ∑ j ∈ range n, B (x + j * h) =
        (n : L) * ∑ a ∈ univ.filter (· ∈ H), dft ψ B a * ψ (a * x) := by
      rw [mul_sum]
      simp_rw [← dft_inversion hψ B]
      rw [sum_comm]
      simp_rw [← mul_sum, hgeom, mul_ite, mul_zero]
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      split <;> ring
    rw [lhs, rhs, ← sum_filter_add_sum_filter_not univ (· ∈ H), hrest, add_zero]

end CyclicSep

/-- **`lem:cyclic-separation`.**  On `ZMod d`, let `A` be nonzero and odd about `t`, let `B` be odd
about `q` with least period `d`, and assume the cyclic mixed identity on triples summing to
`t + q`.  Then `A` has least period `h` with `1 < h < d`, `h ∣ d`, `h ∣ q`, and off the multiples
of `h` the list `B` equals its average over the lifts modulo `h`.  The coefficient field has
characteristic zero.  Nonvanishing of `B` follows from its least period and is not assumed. -/
theorem cyclic_separation {K : Type*} [Field K] [CharZero K] {d : ℕ} [NeZero d]
    (A B : ZMod d → K) (t q : ZMod d)
    (hA : ∀ x, A (t - x) = -A x) (hB : ∀ x, B (q - x) = -B x) (hA0 : A ≠ 0)
    (hcyc : ∀ i j k, i + j + k = t + q →
      A i * (B j + B k) + A j * (B k + B i) + A k * (B i + B j) = 0)
    (hper : ∀ p, Function.Periodic B p → p = 0) :
    ∃ h : ℕ, 1 < h ∧ h < d ∧ h ∣ d ∧ (h : ZMod d) ∣ q ∧
      (∀ p, Function.Periodic A p ↔ (h : ZMod d) ∣ p) ∧
      ∀ x, ¬(h : ZMod d) ∣ x → ((d / h : ℕ) : K) * B x = ∑ j ∈ range (d / h), B (x + j * h) := by
  set L := AlgebraicClosure K
  set f := algebraMap K L with hf
  have hinj : Function.Injective f := (algebraMap K L).injective
  have : CharZero L := charZero_of_injective_algebraMap hinj
  have : NeZero (d : L) := ⟨Nat.cast_ne_zero.2 (NeZero.ne d)⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L d
  set ψ := AddChar.zmodChar d hξ.pow_eq_one with hψdef
  have hψ : ∀ c, ψ c = 1 → c = 0 := fun c hc => by
    rw [hψdef, AddChar.zmodChar_apply, hξ.pow_eq_one_iff_dvd] at hc
    exact (ZMod.val_eq_zero c).1 (Nat.eq_zero_of_dvd_of_lt hc (ZMod.val_lt c))
  have hfp : ∀ (C : ZMod d → K) p, Function.Periodic (f ∘ C) p ↔ Function.Periodic C p :=
    fun C p => ⟨fun h x => hinj (h x), fun h x => congrArg f (h x)⟩
  obtain ⟨h, h1, h2, h3, h4, h5, h6⟩ := CyclicSep.separation (ψ := ψ) hψ (f ∘ A) (f ∘ B) t q
    (fun x => by simp [hA x]) (fun x => by simp [hB x])
    (fun c => hA0 (funext fun x => hinj (by simpa using congrFun c x)))
    (fun i j k e => by
      have := congrArg f (hcyc i j k e)
      simpa using this)
    (fun p hp => hper p ((hfp B p).1 hp))
  refine ⟨h, h1, h2, h3, h4, fun p => (hfp A p).symm.trans (h5 p), fun x hx => hinj ?_⟩
  have := h6 x hx
  simpa [map_sum] using this

/-- The hypotheses of `cyclic_separation` are satisfiable: an instance on `ZMod 4`. -/
theorem cyclic_separation_witness :
    ∃ (A B : ZMod 4 → ℚ) (t q : ZMod 4), (∀ x, A (t - x) = -A x) ∧ (∀ x, B (q - x) = -B x) ∧
      A ≠ 0 ∧ (∀ i j k, i + j + k = t + q →
        A i * (B j + B k) + A j * (B k + B i) + A k * (B i + B j) = 0) ∧
      ∀ p, Function.Periodic B p → p = 0 := by
  set A : Fin 4 → ℚ := ![-1, 1, -1, 1] with hA
  set B : Fin 4 → ℚ := ![-1, 0, 1, 0] with hB
  refine ⟨A, B, (1 : Fin 4), (2 : Fin 4), ?_, ?_, ?_, ?_, ?_⟩
  · change ∀ x : Fin 4, A (1 - x) = -A x
    intro x
    fin_cases x <;> simp [hA]
  · change ∀ x : Fin 4, B (2 - x) = -B x
    intro x
    fin_cases x <;> simp [hB]
  · intro c
    have : A (1 : Fin 4) = 0 := congrFun c (1 : Fin 4)
    simp [hA] at this
  · change ∀ i j k : Fin 4, i + j + k = 1 + 2 →
      A i * (B j + B k) + A j * (B k + B i) + A k * (B i + B j) = 0
    intro i j k h
    obtain rfl : k = 1 + 2 - i - j := by rw [← h]; abel
    fin_cases i <;> fin_cases j <;> simp [hA, hB]
  · change ∀ p : Fin 4, Function.Periodic B (p : Fin 4) → p = 0
    intro p hp
    have h0 := hp (0 : Fin 4)
    fin_cases p <;> simp [hB] at h0 ⊢ <;> norm_num at h0

end SkewExistenceAyb
