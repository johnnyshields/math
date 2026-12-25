/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CyclicSigns.lean (cited tensor)
import SkewRestorationTensor.CyclicSeparation
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Ring.CharZero
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.LinearCombination

/-!
# Signed support separation on a finite cyclic group (`lem:translation`)
-/

namespace SkewRestorationTensor
namespace CyclicSigns

universe u v
variable {G : Type u} [AddCommGroup G] {K : Type v} [Field K]

/-- Disjoint nonzero lists with negative reflections and the signed addition rule `eq:add`. -/
structure SignedPair (G : Type u) (K : Type v) [AddCommGroup G] [Field K] where
  /-- The first signed list. -/
  red : G → K
  /-- The second signed list. -/
  blue : G → K
  /-- The parameter of the first reflection, `x ↦ redCenter - x`. -/
  redCenter : G
  /-- The parameter of the second reflection, `x ↦ blueCenter - x`. -/
  blueCenter : G
  red_reflect : ∀ x, red (redCenter - x) = -red x
  blue_reflect : ∀ x, blue (blueCenter - x) = -blue x
  red_nonempty : (Function.support red).Nonempty
  blue_nonempty : (Function.support blue).Nonempty
  disjoint_support : ∀ x, red x ≠ 0 → blue x = 0
  mixed_add : ∀ x y, red x ≠ 0 → blue y ≠ 0 → red (x + y) = red x ∨ blue (x + y) = blue y

/-- A subgroup acts by periods of the list on its whole domain. -/
def Preserves (H : AddSubgroup G) (f : G → K) : Prop := ∀ h ∈ H, ∀ x, f (x + h) = f x

private def SignedPair.swap (p : SignedPair G K) : SignedPair G K where
  red := p.blue
  blue := p.red
  redCenter := p.blueCenter
  blueCenter := p.redCenter
  red_reflect := p.blue_reflect
  blue_reflect := p.red_reflect
  red_nonempty := p.blue_nonempty
  blue_nonempty := p.red_nonempty
  disjoint_support := fun x hx ↦ by by_contra hn; exact hx (p.disjoint_support x hn)
  mixed_add := fun x y hx hy ↦ by simpa only [add_comm x y] using (p.mixed_add y x hy hx).symm

private def redGroup (p : SignedPair G K) : AddSubgroup G :=
  AddSubgroup.closure (Function.support p.red)

private def blueGroup (p : SignedPair G K) : AddSubgroup G :=
  AddSubgroup.closure (Function.support p.blue)

private theorem red_zero_off (p : SignedPair G K) {x : G} (hx : x ∉ redGroup p) : p.red x = 0 :=
  by_contra fun h ↦ hx (AddSubgroup.subset_closure h)

private theorem reflect_center_mem {f : G → K} {c : G} (hf : (Function.support f).Nonempty)
    (h : ∀ x, f (c - x) = -f x) : c ∈ AddSubgroup.closure (Function.support f) := by
  obtain ⟨x, hx⟩ := hf
  have hy : c - x ∈ Function.support f := by
    change f (c - x) ≠ 0
    rw [h]
    exact neg_ne_zero.mpr hx
  simpa only [sub_add_cancel] using
    (AddSubgroup.closure (Function.support f)).add_mem
      (AddSubgroup.subset_closure hy) (AddSubgroup.subset_closure hx)

private theorem does_not_preserve_support [CharZero K] {f : G → K} {c : G}
    (hf : (Function.support f).Nonempty) (h : ∀ x, f (c - x) = -f x) :
    ¬ Preserves (AddSubgroup.closure (Function.support f)) f := by
  intro hp
  obtain ⟨x, hx⟩ := hf
  have hy : c - x ∈ Function.support f := by
    change f (c - x) ≠ 0
    rw [h]
    exact neg_ne_zero.mpr hx
  have hd := (AddSubgroup.closure (Function.support f)).sub_mem
    (AddSubgroup.subset_closure hy) (AddSubgroup.subset_closure hx)
  have he := hp ((c - x) - x) hd x
  rw [add_comm x, sub_add_cancel, h] at he
  exact hx (CharZero.neg_eq_self_iff.mp he)

private theorem exists_nonzero_in_redGroup [CharZero K] (p : SignedPair G K) : redGroup p ≠ ⊥ := by
  intro h
  refine does_not_preserve_support p.red_nonempty p.red_reflect ?_
  change Preserves (redGroup p) p.red
  rw [h]
  intro t ht x
  have := AddSubgroup.mem_bot.mp ht
  simp [this]

private theorem translate_mem_iff_of_forward [Finite G] {S : Set G} {a : G}
    (h : ∀ y ∈ S, y + a ∈ S) (y : G) : y + a ∈ S ↔ y ∈ S := by
  let T (x : S) : S := ⟨x + a, h x x.2⟩
  have hT : Function.Injective T := fun x z h ↦
    Subtype.ext (add_right_cancel (congrArg Subtype.val h))
  refine ⟨fun hy ↦ ?_, h y⟩
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hT ⟨y + a, hy⟩
  have he : (x : G) = y := add_right_cancel (congrArg Subtype.val hx)
  exact he ▸ x.2

private theorem step_const_outside [Finite G] (J : AddSubgroup G) (f : G → K) {x : G}
    (hx : x ∈ J) (hstep : ∀ y ∉ J, f y ≠ 0 → f (y + x) = f y) :
    ∀ y ∉ J, f (y + x) = f y := by
  have hout {y : G} (hy : y ∉ J) : y + x ∉ J := fun h ↦ hy (by simpa using J.sub_mem h hx)
  let S := {y | y ∉ J ∧ f y ≠ 0}
  have hfwd : ∀ y ∈ S, y + x ∈ S := fun y ⟨hy, hyf⟩ ↦
    ⟨hout hy, (hstep y hy hyf).symm ▸ hyf⟩
  intro y hy
  by_cases hny : f y = 0
  · rw [hny]
    by_contra hc
    exact ((translate_mem_iff_of_forward hfwd y).mp ⟨hout hy, hc⟩).2 hny
  · exact hstep y hy hny

private theorem const_outside_closure [Finite G] (P : Set G) (f : G → K)
    (hstep : ∀ x ∈ P, ∀ y ∉ AddSubgroup.closure P, f y ≠ 0 → f (y + x) = f y) :
    ∀ h ∈ AddSubgroup.closure P, ∀ y ∉ AddSubgroup.closure P, f (y + h) = f y := by
  let J := AddSubgroup.closure P
  let H : AddSubgroup G :=
    { carrier := {h | h ∈ J ∧ ∀ y, y ∉ J → f (y + h) = f y}
      zero_mem' := ⟨J.zero_mem, fun y _ ↦ by rw [add_zero]⟩
      add_mem' := by
        intro a b ha hb
        refine ⟨J.add_mem ha.1 hb.1, fun y hy ↦ ?_⟩
        have hya : y + a ∉ J := fun hc ↦ hy (by simpa using J.sub_mem hc ha.1)
        rw [← add_assoc, hb.2 _ hya, ha.2 _ hy]
      neg_mem' := by
        intro a ha
        refine ⟨J.neg_mem ha.1, fun y hy ↦ ?_⟩
        have hyb : y + -a ∉ J := fun hc ↦ hy (by simpa [add_assoc] using J.add_mem hc ha.1)
        have he := ha.2 (y + -a) hyb
        simpa [add_assoc] using he.symm }
  have hJ : J ≤ H := by
    change AddSubgroup.closure P ≤ H
    rw [AddSubgroup.closure_le]
    exact fun x hx ↦ ⟨AddSubgroup.subset_closure hx,
      step_const_outside J f (AddSubgroup.subset_closure hx) (hstep x hx)⟩
  exact fun h hh ↦ (hJ hh).2

private theorem blue_const_outside [Finite G] (p : SignedPair G K) :
    ∀ h ∈ redGroup p, ∀ y, y ∉ redGroup p → p.blue (y + h) = p.blue y := by
  apply const_outside_closure
  intro x hx y hy hny
  change y ∉ redGroup p at hy
  have hout : y + x ∉ redGroup p := fun h ↦ hy (by
    simpa using (redGroup p).sub_mem h (AddSubgroup.subset_closure hx))
  have hm := p.mixed_add x y hx hny
  rw [add_comm x y] at hm
  exact hm.resolve_left (by rw [red_zero_off p hout]; exact Ne.symm hx)

private theorem blueCenter_mem_of_inside [Finite G] (p : SignedPair G K)
    (h : ∃ y ∈ redGroup p, p.blue y ≠ 0) : p.blueCenter ∈ redGroup p := by
  obtain ⟨y, hy, hby⟩ := h
  obtain ⟨x, hx⟩ := p.red_nonempty
  have hxJ : x ∈ redGroup p := AddSubgroup.subset_closure hx
  by_contra hc
  have hy' : p.blueCenter - y ∉ redGroup p := fun h ↦ hc (by
    simpa using (redGroup p).add_mem h hy)
  have he := blue_const_outside p (y - x) ((redGroup p).sub_mem hy hxJ)
    (p.blueCenter - y) hy'
  rw [show p.blueCenter - y + (y - x) = p.blueCenter - x by abel,
    p.blue_reflect, p.blue_reflect, p.disjoint_support x hx, neg_zero] at he
  exact hby (neg_eq_zero.mp he.symm)

private def SignedPair.restrict (p : SignedPair G K) (J : AddSubgroup G)
    (hr : p.redCenter ∈ J) (hb : p.blueCenter ∈ J)
    (hr' : ∃ x ∈ J, p.red x ≠ 0) (hb' : ∃ x ∈ J, p.blue x ≠ 0) : SignedPair J K where
  red := fun x ↦ p.red x
  blue := fun x ↦ p.blue x
  redCenter := ⟨p.redCenter, hr⟩
  blueCenter := ⟨p.blueCenter, hb⟩
  red_reflect := fun x ↦ p.red_reflect x
  blue_reflect := fun x ↦ p.blue_reflect x
  red_nonempty := by obtain ⟨x, hx, hr⟩ := hr'; exact ⟨⟨x, hx⟩, hr⟩
  blue_nonempty := by obtain ⟨x, hx, hb⟩ := hb'; exact ⟨⟨x, hx⟩, hb⟩
  disjoint_support := fun x ↦ p.disjoint_support x
  mixed_add := fun x y ↦ p.mixed_add x y

omit [Field K] in
private theorem preserves_map_iff (J : AddSubgroup G) (H : AddSubgroup J) (f : G → K)
    (hout : ∀ h ∈ J, ∀ x, x ∉ J → f (x + h) = f x) :
    Preserves (H.map J.subtype) f ↔ Preserves H (fun x : J ↦ f x) := by
  constructor
  · exact fun hp h hh x ↦ hp h ⟨h, hh, rfl⟩ x
  · intro hp h hh x
    obtain ⟨t, ht, rfl⟩ := AddSubgroup.mem_map.mp hh
    by_cases hx : x ∈ J
    · exact hp t ht ⟨x, hx⟩
    · exact hout t t.2 x hx

private theorem closure_order (p : SignedPair G K) :
    redGroup p ≤ blueGroup p ∨ blueGroup p ≤ redGroup p := by
  apply comparable_closures_of_mixed_add
  intro x hx y hy
  rcases p.mixed_add x y hx hy with h | h
  · left
    change p.red (x + y) ≠ 0
    rwa [h]
  · right
    change p.blue (x + y) ≠ 0
    rwa [h]

/-- The downstream subgroup induction in `lem:translation`. The supplied obstruction must apply
in every finite cyclic group, hence also to each signed pair obtained by restriction. -/
theorem exists_separating_subgroup_of_unequal_closures [CharZero K]
    (obstruction : ∀ (A : Type u) [AddCommGroup A] [Finite A] [IsAddCyclic A] (p : SignedPair A K),
      AddSubgroup.closure (Function.support p.red) ≠ AddSubgroup.closure (Function.support p.blue))
    [Finite G] [IsAddCyclic G] (p : SignedPair G K) :
    ∃ H : AddSubgroup G, H ≠ ⊥ ∧
      ((Preserves H p.red ∧ ¬ Preserves H p.blue) ∨
        (Preserves H p.blue ∧ ¬ Preserves H p.red)) := by
  classical
  suffices aux : ∀ n, ∀ (A : Type u) [AddCommGroup A] [Finite A] [IsAddCyclic A],
      Nat.card A = n → ∀ p : SignedPair A K, ∃ H : AddSubgroup A, H ≠ ⊥ ∧
        ((Preserves H p.red ∧ ¬ Preserves H p.blue) ∨
          (Preserves H p.blue ∧ ¬ Preserves H p.red)) by
    exact aux (Nat.card G) G rfl p
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A _ _ _ hn p
    have ordered (q : SignedPair A K) (hlt : redGroup q < blueGroup q) :
        ∃ H : AddSubgroup A, H ≠ ⊥ ∧
          ((Preserves H q.red ∧ ¬ Preserves H q.blue) ∨
            (Preserves H q.blue ∧ ¬ Preserves H q.red)) := by
      let J := redGroup q
      by_cases hs : ∃ y ∈ J, q.blue y ≠ 0
      · have hred : ∃ x ∈ J, q.red x ≠ 0 := by
          obtain ⟨x, hx⟩ := q.red_nonempty
          exact ⟨x, AddSubgroup.subset_closure hx, hx⟩
        let r := q.restrict J (reflect_center_mem q.red_nonempty q.red_reflect)
          (blueCenter_mem_of_inside q hs) hred hs
        have hcard : Nat.card J < n := by
          rw [← hn]
          exact lt_of_lt_of_le (AddSubgroup.card_lt_of_lt hlt)
            (Nat.card_le_card_of_injective _ Subtype.coe_injective)
        obtain ⟨H, hH, hp⟩ := ih (Nat.card J) hcard J rfl r
        have hr := preserves_map_iff J H q.red (by
          intro h hh x hx
          have hx' : x + h ∉ J := fun hsum ↦ hx (by simpa using J.sub_mem hsum hh)
          rw [red_zero_off q hx', red_zero_off q hx])
        have hb := preserves_map_iff J H q.blue (blue_const_outside q)
        have hmap : H.map J.subtype ≠ ⊥ := by
          intro hm
          exact hH (AddSubgroup.map_injective J.subtype_injective
            (hm.trans (AddSubgroup.map_bot _).symm))
        exact ⟨H.map J.subtype, hmap, hp.imp
          (fun ⟨h₁, h₂⟩ ↦ ⟨hr.mpr h₁, fun h ↦ h₂ (hb.mp h)⟩)
          (fun ⟨h₁, h₂⟩ ↦ ⟨hb.mpr h₁, fun h ↦ h₂ (hr.mp h)⟩)⟩
      · refine ⟨J, exists_nonzero_in_redGroup q, Or.inr ⟨?_,
          does_not_preserve_support q.red_nonempty q.red_reflect⟩⟩
        intro h hh x
        by_cases hx : x ∈ J
        · have h₁ : q.blue x = 0 := by_contra fun hn ↦ hs ⟨x, hx, hn⟩
          have h₂ : q.blue (x + h) = 0 := by_contra fun hn ↦ hs ⟨x + h, J.add_mem hx hh, hn⟩
          rw [h₁, h₂]
        · exact blue_const_outside q h hh x hx
    have hn : redGroup p ≠ blueGroup p := obstruction A p
    rcases closure_order p with h | h
    · exact ordered p (lt_of_le_of_ne h hn)
    · obtain ⟨H, hH, hp⟩ := ordered p.swap (lt_of_le_of_ne h hn.symm)
      exact ⟨H, hH, hp.symm⟩

/-- The last quotient sign argument, written on integer multiples of a lift of residue one.
The red signs need not descend to the quotient. The steps `m` and `k` are the first blue residue
and the first blue residue not divisible by `m`; below `k` every nonmultiple of `m` is red. -/
theorem incompatible_signed_steps {m k : ℕ} (hm : 1 < m) (hmk : m < k) (hki : k % m ≠ 0)
    (red : ℤ → Prop) (sign : ℤ → Bool)
    (hred : ∀ j : ℕ, 0 < j → j < k → j % m ≠ 0 → red j)
    (hneg : ∀ j, red j → red (-j))
    (hsign : ∀ j, red j → sign (-j) = !(sign j))
    (hstepM : ∀ j, red j → red (j - m) → sign j = sign (j - m))
    (hstepK : ∀ j, red j → red (j - k) → sign j = sign (j - k)) : False := by
  let : NeZero m := ⟨by omega⟩
  let rho (a : ZMod m) := sign a.val
  let i : ZMod m := (k : ZMod m)
  have hi : i ≠ 0 := (ZMod.val_eq_zero i).not.mp (by simpa only [i, ZMod.val_natCast] using hki)
  have hsmall (j : ℕ) (hj : 0 < j) (hjm : j < m) : red j :=
    hred j hj (by omega) (by simpa only [Nat.mod_eq_of_lt hjm] using Nat.ne_of_gt hj)
  have hperiod (j : ℕ) (hjk : j < k) (hj : j % m ≠ 0) : sign j = sign (j % m : ℕ) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hmj : j < m
      · rw [Nat.mod_eq_of_lt hmj]
      · have hmj' : m ≤ j := Nat.le_of_not_lt hmj
        have hcast : ((j - m : ℕ) : ZMod m) = (j : ZMod m) := by
          rw [Nat.cast_sub hmj', ZMod.natCast_self, sub_zero]
        have hmod : (j - m) % m = j % m := by
          simpa only [ZMod.val_natCast] using congrArg ZMod.val hcast
        have hp : j - m ≠ 0 := fun hz ↦ hj (by simpa only [hz, Nat.zero_mod] using hmod.symm)
        have hj' : (j - m) % m ≠ 0 := hmod ▸ hj
        have hstep := hstepM (j : ℤ) (hred j (by omega) hjk hj)
          (by simpa only [Nat.cast_sub hmj'] using hred (j - m) (by omega) (by omega) hj')
        rw [← Nat.cast_sub hmj'] at hstep
        exact hstep.trans ((ih (j - m) (by omega) (by omega) hj').trans
          (congrArg (fun z : ℕ ↦ sign z) hmod))
  have hopposite (a : ZMod m) (ha : a ≠ 0) : rho (-a) = !(rho a) := by
    let : NeZero a := ⟨ha⟩
    let j := a.val
    have hj : 0 < j := Nat.pos_of_ne_zero ((ZMod.val_eq_zero a).not.mpr ha)
    have hjm : j < m := ZMod.val_lt a
    have hj' := hsmall j hj hjm
    have hmj' := hsmall (m - j) (by omega) (by omega)
    have he : (j : ℤ) - m = -((m - j : ℕ) : ℤ) := by omega
    have h := hstepM (j : ℤ) hj' (he ▸ hneg _ hmj')
    rw [he, hsign _ hmj'] at h
    simp only [rho, ZMod.val_neg_of_ne_zero]
    rw [h]
    simp [j]
  have hshift (a : ZMod m) (ha : a ≠ 0) (hai : a ≠ i) : rho a = rho (a - i) := by
    let j := a.val
    have hj : 0 < j := Nat.pos_of_ne_zero ((ZMod.val_eq_zero a).not.mpr ha)
    have hjm : j < m := ZMod.val_lt a
    have hcast : ((k - j : ℕ) : ZMod m) = i - a := by
      rw [Nat.cast_sub (by omega : j ≤ k)]
      simp only [i, j, ZMod.natCast_zmod_val]
    have hia : i - a ≠ 0 := sub_ne_zero.mpr hai.symm
    have hmod : (k - j) % m ≠ 0 := by
      rw [← ZMod.val_natCast, hcast]
      exact (ZMod.val_eq_zero _).not.mpr hia
    have hr := hred (k - j) (by omega) (by omega) hmod
    have he : (j : ℤ) - k = -((k - j : ℕ) : ℤ) := by omega
    have hs := hstepK (j : ℤ) (hsmall j hj hjm) (he ▸ hneg _ hr)
    have hrem : (k - j) % m = (i - a).val := by
      rw [← ZMod.val_natCast, hcast]
    rw [he, hsign _ hr, hperiod (k - j) (by omega) hmod, hrem] at hs
    have ho := hopposite (i - a) hia
    rw [neg_sub] at ho
    exact hs.trans ho.symm
  let S := {a : ZMod m // a ≠ 0 ∧ rho a = rho i}
  have hnext (a : S) : (a : ZMod m) + i ≠ 0 := by
    intro hc
    have h : (a : ZMod m) = -i := eq_neg_of_add_eq_zero_left hc
    exact Bool.not_ne_self (rho i) ((hopposite i hi).symm.trans (h ▸ a.2.2))
  let T (a : S) : S := ⟨a + i, hnext a, by
    have ha : (a : ZMod m) + i ≠ i := fun h ↦ a.2.1 (add_right_cancel (h.trans (zero_add i).symm))
    simpa only [add_sub_cancel_right, a.2.2] using hshift (a + i) (hnext a) ha⟩
  have hinj : Function.Injective T := fun a b h ↦
    Subtype.ext (add_right_cancel (congrArg Subtype.val h))
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective hinj ⟨i, hi, rfl⟩
  exact a.2.1 (add_right_cancel ((congrArg Subtype.val ha).trans (zero_add i).symm))

/-- In a colored cyclic quotient, the blue residues cannot generate when residue one is red
and the signs on the lifted red points are opposite under negation and preserved across blue
differences. No descent of signs to quotient residues is required. -/
theorem cyclic_quotient_sign_obstruction {n : ℕ} [NeZero n] (hn : 1 < n)
    (π : G →+ ZMod n) (hπ : Function.Surjective π)
    (blue : Set (ZMod n)) (hzero : 0 ∉ blue) (hone : 1 ∉ blue)
    (hsymm : ∀ z ∈ blue, -z ∈ blue) (hgen : AddSubgroup.closure blue = ⊤)
    (sign : G → Bool)
    (hneg : ∀ x, π x ≠ 0 → π x ∉ blue → sign (-x) = !(sign x))
    (hstep : ∀ x y, π x ≠ 0 → π x ∉ blue → π y ≠ 0 → π y ∉ blue →
      π (x - y) ∈ blue → sign x = sign y) : False := by
  classical
  have nat_nonzero {j : ℕ} (hj : 0 < j) (hjn : j < n) : (j : ZMod n) ≠ 0 := by
    apply (ZMod.val_eq_zero _).not.mp
    rw [ZMod.val_natCast_of_lt hjn]
    omega
  have hb : blue.Nonempty := by
    by_contra h
    have hle : AddSubgroup.closure blue ≤ (⊥ : AddSubgroup (ZMod n)) := by
      rw [AddSubgroup.closure_le]
      exact fun x hx ↦ (h ⟨x, hx⟩).elim
    rw [hgen] at hle
    have h1 : (1 : ZMod n) ≠ 0 := by simpa using nat_nonzero (j := 1) (by decide) hn
    exact h1 (AddSubgroup.mem_bot.mp (hle (AddSubgroup.mem_top 1)))
  have hex : ∃ j : ℕ, j < n ∧ (j : ZMod n) ∈ blue := by
    obtain ⟨z, hz⟩ := hb
    exact ⟨z.val, ZMod.val_lt z, (ZMod.natCast_zmod_val z).symm ▸ hz⟩
  let m := Nat.find hex
  have hmn : m < n := (Nat.find_spec hex).1
  have hmb : (m : ZMod n) ∈ blue := (Nat.find_spec hex).2
  have hm : 1 < m := by
    by_contra! h
    interval_cases m
    · exact hzero (by simpa using hmb)
    · exact hone (by simpa using hmb)
  let : NeZero m := ⟨by omega⟩
  have hnb : ((n - m : ℕ) : ZMod n) ∈ blue := by
    rw [Nat.cast_sub hmn.le, ZMod.natCast_self, zero_sub]
    exact hsymm _ hmb
  have hex' : ∃ j : ℕ, j < n ∧ (j : ZMod n) ∈ blue ∧ j % m ≠ 0 := by
    by_cases hdiv : m ∣ n
    · by_contra h
      let f := (ZMod.castHom hdiv (ZMod m)).toAddMonoidHom
      have hker : AddSubgroup.closure blue ≤ f.ker := by
        rw [AddSubgroup.closure_le]
        intro z hz
        have hdvd : m ∣ z.val := Nat.dvd_of_mod_eq_zero (by
          by_contra hmod
          exact h ⟨z.val, ZMod.val_lt z, (ZMod.natCast_zmod_val z).symm ▸ hz, hmod⟩)
        change f z = 0
        rw [← ZMod.natCast_zmod_val z]
        change ZMod.castHom hdiv (ZMod m) (z.val : ZMod n) = 0
        rw [map_natCast, ← ZMod.natCast_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.cast_zero]
      rw [hgen] at hker
      have hz : f 1 = 0 := hker (AddSubgroup.mem_top 1)
      have he : (1 : ZMod m) = 0 := by
        change ZMod.castHom hdiv (ZMod m) 1 = 0 at hz
        rwa [map_one] at hz
      have hval : (1 : ZMod m).val = 1 := by
        simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt hm
      rw [he, ZMod.val_zero] at hval
      omega
    · refine ⟨n - m, by omega, hnb, ?_⟩
      intro hz
      have h := Nat.dvd_add (Nat.dvd_of_mod_eq_zero hz) (dvd_refl m)
      rw [Nat.sub_add_cancel hmn.le] at h
      exact hdiv h
  let k := Nat.find hex'
  have hkn : k < n := (Nat.find_spec hex').1
  have hkb : (k : ZMod n) ∈ blue := (Nat.find_spec hex').2.1
  have hkm : k % m ≠ 0 := (Nat.find_spec hex').2.2
  have hmk : m < k := lt_of_le_of_ne (Nat.find_min' hex ⟨hkn, hkb⟩)
    (fun h ↦ hkm (by rw [← h, Nat.mod_self]))
  obtain ⟨g, hg⟩ := hπ 1
  let red (j : ℤ) : Prop := (j : ZMod n) ≠ 0 ∧ (j : ZMod n) ∉ blue
  have hπg (j : ℤ) : π (j • g) = (j : ZMod n) := by simp [hg, zsmul_eq_mul]
  have hbridge (b : ℕ) (hbb : (b : ZMod n) ∈ blue) (j : ℤ)
      (hj : red j) (hj' : red (j - b)) : sign (j • g) = sign ((j - b) • g) := by
    apply hstep _ _ (hπg j ▸ hj.1) (hπg j ▸ hj.2)
      (hπg (j - b) ▸ hj'.1) (hπg (j - b) ▸ hj'.2)
    simpa only [map_sub, hπg, Int.cast_sub, Int.cast_natCast, sub_sub_cancel] using hbb
  refine incompatible_signed_steps hm hmk hkm red (fun j ↦ sign (j • g)) ?_ ?_ ?_
    (hbridge m hmb) (hbridge k hkb)
  · intro j hj hjk hmod
    have hjn : j < n := by omega
    change (↑(j : ℤ) : ZMod n) ≠ 0 ∧ (↑(j : ℤ) : ZMod n) ∉ blue
    rw [Int.cast_natCast]
    exact ⟨nat_nonzero hj hjn, fun h ↦ (Nat.not_le_of_lt hjk) (Nat.find_min' hex' ⟨hjn, h, hmod⟩)⟩
  · intro j hj
    change (↑(-j) : ZMod n) ≠ 0 ∧ (↑(-j) : ZMod n) ∉ blue
    rw [Int.cast_neg]
    exact ⟨neg_ne_zero.mpr hj.1, fun h ↦ hj.2 (by simpa using hsymm _ h)⟩
  · intro j hj
    rw [neg_zsmul]
    exact hneg _ (hπg j ▸ hj.1) (hπg j ▸ hj.2)

section ThreeColors

variable {V : Type*}

/-- A path of edges of one color, with vertices in the specified finite set. -/
def Reach (color : V → V → Fin 3) (s : Finset V) (c : Fin 3) : V → V → Prop :=
  Relation.ReflTransGen (fun x y ↦ x ∈ s ∧ y ∈ s ∧ color x y = c)

/-- A color connects the set if all pairs of its vertices are joined by a path of that color. -/
def Connects (color : V → V → Fin 3) (s : Finset V) (c : Fin 3) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, Reach color s c x y

private theorem reach_symm {color : V → V → Fin 3} (hs : ∀ x y, color x y = color y x)
    {s : Finset V} {c : Fin 3} {x y : V} (h : Reach color s c x y) : Reach color s c y x := by
  induction h with
  | refl => exact .refl
  | tail _ hxy ih =>
    exact (Relation.ReflTransGen.single ⟨hxy.2.1, hxy.1, (hs _ _).trans hxy.2.2⟩).trans ih

private theorem color_const_across {color : V → V → Fin 3}
    (hnr : ∀ x y z, color x y ≠ color x z → color x y ≠ color y z → color x z = color y z)
    {s : Finset V} {c : Fin 3} {x x' y : V} (hy : y ∈ s)
    (hpath : Reach color s c x x') (hsep : ¬ Reach color s c x y) :
    color x y = color x' y := by
  induction hpath with
  | refl => rfl
  | @tail z z' hxz hzz' ih =>
    have h₁ : color z y ≠ c := fun hc ↦
      hsep (hxz.tail ⟨hzz'.1, hy, hc⟩)
    have h₂ : color z' y ≠ c := fun hc ↦
      hsep ((hxz.tail hzz').tail ⟨hzz'.2.1, hy, hc⟩)
    exact ih.trans (hnr z z' y (fun h ↦ h₁ (h.symm.trans hzz'.2.2))
      (fun h ↦ h₂ (h.symm.trans hzz'.2.2)))

private theorem neighbor_reaches [DecidableEq V] {color : V → V → Fin 3}
    {s : Finset V} {c : Fin 3} {v y : V} (hyv : y ≠ v)
    (h : Reach color (insert v s) c v y) :
    ∃ z ∈ s, color v z = c ∧ Reach color s c z y := by
  have aux {y' : V} (h' : Reach color (insert v s) c v y') :
      y' = v ∨ ∃ z ∈ s, color v z = c ∧ Reach color s c z y' := by
    induction h' with
    | refl => exact Or.inl rfl
    | @tail x y' _ hxy ih =>
      by_cases hy' : y' = v
      · exact Or.inl hy'
      · right
        have hys := (Finset.mem_insert.mp hxy.2.1).resolve_left hy'
        rcases ih with rfl | ⟨z, hz, hzc, hzy⟩
        · exact ⟨y', hys, hxy.2.2, .refl⟩
        · by_cases hx : x = v
          · exact ⟨y', hys, hx ▸ hxy.2.2, .refl⟩
          · exact ⟨z, hz, hzc, hzy.tail ⟨(Finset.mem_insert.mp hxy.1).resolve_left hx, hys,
              hxy.2.2⟩⟩
  exact (aux h).resolve_left hyv

private theorem color_forced_by_neighbor {color : V → V → Fin 3}
    (hs : ∀ x y, color x y = color y x)
    (hnr : ∀ x y z, color x y ≠ color x z → color x y ≠ color y z → color x z = color y z)
    {s : Finset V} {c d : Fin 3} (hcd : c ≠ d) {v x y : V} (hx : x ∈ s)
    (hvx : color v x = d) (hsep : ¬ Reach color s c x y)
    (hgray : ∃ z ∈ s, color v z = c ∧ Reach color s c z y) : color x y = d := by
  obtain ⟨z, hz, hvz, hzy⟩ := hgray
  have hzsep : ¬ Reach color s c x z := fun h ↦ hsep (h.trans hzy)
  have hxz : color z x ≠ c := fun h ↦
    hzsep (.single ⟨hx, hz, (hs x z).trans h⟩)
  have hyx := color_const_across hnr hx hzy (fun h ↦ hzsep (reach_symm hs h))
  have he := hnr v z x (by rwa [hvz, hvx]) (by rwa [hvz, ne_comm])
  exact (hs x y).trans (hyx.symm.trans (he.symm.trans hvx))

/-- In a three-color complete graph without a rainbow triangle, one color is disconnected
on any set of at least two vertices. -/
theorem disconnected_color {color : V → V → Fin 3} (hs : ∀ x y, color x y = color y x)
    (hnr : ∀ x y z, color x y ≠ color x z → color x y ≠ color y z → color x z = color y z)
    (s : Finset V) : 1 < s.card → ∃ c, ¬ Connects color s c := by
  classical
  refine Finset.strongInductionOn s ?_
  intro s ih hcard
  by_contra! hall
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  let t := s.erase v
  have ht_card : t.card + 1 = s.card := Finset.card_erase_add_one hv
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
  have nbr (c : Fin 3) {y : V} (hy : y ∈ t) :
      ∃ z ∈ t, color v z = c ∧ Reach color t c z y := by
    have hp := hall c v hv y (Finset.mem_of_mem_erase hy)
    have hV : y ≠ v := (Finset.mem_erase.mp hy).1
    apply neighbor_reaches hV
    rwa [Finset.insert_erase hv]
  by_cases hlarge : 1 < t.card
  · obtain ⟨c, hc⟩ := ih t (Finset.erase_ssubset hv) hlarge
    have hcols : ∀ c : Fin 3, ∃ r b : Fin 3, c ≠ r ∧ c ≠ b ∧ r ≠ b := by decide
    obtain ⟨r, b, hcr, hcb, hrb⟩ := hcols c
    obtain ⟨x, hx, hvx, _⟩ := nbr r hw
    obtain ⟨y, hy, hvy, _⟩ := nbr b hw
    by_cases hxy : Reach color t c x y
    · have hother : ∃ z ∈ t, ¬ Reach color t c x z := by
        by_contra! h
        exact hc (fun a ha b hb ↦ (reach_symm hs (h a ha)).trans (h b hb))
      obtain ⟨z, hz, hxz⟩ := hother
      have hyz : ¬ Reach color t c y z := fun h ↦ hxz (hxy.trans h)
      have hr := color_forced_by_neighbor hs hnr hcr hx hvx hxz (nbr c hz)
      have hb := color_forced_by_neighbor hs hnr hcb hy hvy hyz (nbr c hz)
      exact hrb (hr.symm.trans ((color_const_across hnr hz hxy hxz).trans hb))
    · have hr := color_forced_by_neighbor hs hnr hcr hx hvx hxy (nbr c hy)
      have hb := color_forced_by_neighbor hs hnr hcb hy hvy
        (fun h ↦ hxy (reach_symm hs h)) (nbr c hx)
      exact hrb (hr.symm.trans ((hs x y).trans hb))
  · have hcols : ∀ c : Fin 3, ∃ d : Fin 3, c ≠ d := by decide
    obtain ⟨d, hd⟩ := hcols (color v w)
    obtain ⟨z, hz, hvz, _⟩ := nbr d hw
    have he := Finset.card_le_one.mp (Nat.le_of_not_lt hlarge) w hw z hz
    exact hd (he ▸ hvz)

end ThreeColors

section DifferenceColoring

private theorem reach_iff_closure [Fintype G] {color : G → G → Fin 3}
    (hs : ∀ x y, color x y = color y x) {c : Fin 3} {S : Set G}
    (hcolor : ∀ x y, color x y = c ↔ y - x ∈ S) (x y : G) :
    Reach color Finset.univ c x y ↔ y - x ∈ AddSubgroup.closure S := by
  have translate {a b : G} (h : Reach color Finset.univ c a b) (z : G) :
      Reach color Finset.univ c (a + z) (b + z) := by
    induction h with
    | refl => exact .refl
    | @tail d e _ hde ih =>
      refine ih.tail ⟨Finset.mem_univ _, Finset.mem_univ _, (hcolor _ _).mpr ?_⟩
      simpa only [add_sub_add_right_eq_sub] using (hcolor d e).mp hde.2.2
  constructor
  · intro hp
    induction hp with
    | refl => simp
    | @tail d e _ hde ih =>
      have h := (AddSubgroup.closure S).add_mem
        (AddSubgroup.subset_closure ((hcolor d e).mp hde.2.2)) ih
      simpa only [sub_add_sub_cancel] using h
  · let H : AddSubgroup G :=
      { carrier := {d | Reach color Finset.univ c 0 d}
        zero_mem' := .refl
        add_mem' := by
          intro a b ha hb
          have h : Reach color Finset.univ c b (a + b) := by simpa using translate ha b
          exact hb.trans h
        neg_mem' := by
          intro a ha
          have h : Reach color Finset.univ c (-a) 0 := by simpa using translate ha (-a)
          exact reach_symm hs h }
    have hH : AddSubgroup.closure S ≤ H := by
      rw [AddSubgroup.closure_le]
      intro a ha
      exact Relation.ReflTransGen.single ⟨Finset.mem_univ _, Finset.mem_univ _,
        (hcolor 0 a).mpr (by simpa using ha)⟩
    intro h
    have h' : Reach color Finset.univ c 0 (y - x) := hH h
    simpa only [zero_add, sub_add_cancel] using translate h' x

/-- The difference-graph observation of `lem:translation`: the unused steps lie in a proper
subgroup, and the two colors are constant on each coset outside it. -/
theorem symmetric_color_cosets [Finite G] [Nontrivial G] (X Y : Set G)
    (hdisj : Disjoint X Y) (hsX : ∀ x ∈ X, -x ∈ X) (hsY : ∀ y ∈ Y, -y ∈ Y)
    (hadd : ∀ x ∈ X, ∀ y ∈ Y, x + y ∈ X ∪ Y)
    (hX : AddSubgroup.closure X = ⊤) (hY : AddSubgroup.closure Y = ⊤) :
    ∃ J : AddSubgroup G, J ≠ ⊤ ∧ (∀ x ∉ J, x ∈ X ∪ Y) ∧
      (∀ x ∉ J, ∀ t ∈ J, (x + t ∈ X ↔ x ∈ X) ∧ (x + t ∈ Y ↔ x ∈ Y)) := by
  classical
  let := Fintype.ofFinite G
  let C (a b : G) : Fin 3 := if b - a ∈ X then 0 else if b - a ∈ Y then 1 else 2
  have hs (a b : G) : C a b = C b a := by
    have symm_mem {S : Set G} (hsS : ∀ x ∈ S, -x ∈ S) : b - a ∈ S ↔ a - b ∈ S :=
      ⟨fun h ↦ by simpa only [neg_sub] using hsS _ h,
        fun h ↦ by simpa only [neg_sub] using hsS _ h⟩
    simp only [C, symm_mem hsX, symm_mem hsY]
  have red (a b : G) : C a b = 0 ↔ b - a ∈ X := by
    by_cases hx : b - a ∈ X
    · simp [C, hx]
    · by_cases hy : b - a ∈ Y <;> simp [C, hx, hy]
  have blue (a b : G) : C a b = 1 ↔ b - a ∈ Y := by
    by_cases hx : b - a ∈ X
    · have hy : b - a ∉ Y := Set.disjoint_left.mp hdisj hx
      simp [C, hx, hy]
    · by_cases hy : b - a ∈ Y <;> simp [C, hx, hy]
  let S := (X ∪ Y)ᶜ
  have gray (a b : G) : C a b = 2 ↔ b - a ∈ S := by
    by_cases hx : b - a ∈ X <;> by_cases hy : b - a ∈ Y <;> simp [C, S, hx, hy]
  have chain (a b c : G) (h₁ : C a b = 0) (h₂ : C b c = 1) (h₃ : C a c = 2) : False := by
    have h := hadd _ ((red a b).mp h₁) _ ((blue b c).mp h₂)
    rw [show b - a + (c - b) = c - a by abel] at h
    exact (gray a c).mp h₃ h
  have hnr (a b c : G) (h₁ : C a b ≠ C a c) (h₂ : C a b ≠ C b c) : C a c = C b c := by
    by_contra h₃
    have opts : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z →
        (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 0 ∧ y = 2 ∧ z = 1) ∨
        (x = 1 ∧ y = 0 ∧ z = 2) ∨ (x = 1 ∧ y = 2 ∧ z = 0) ∨
        (x = 2 ∧ y = 0 ∧ z = 1) ∨ (x = 2 ∧ y = 1 ∧ z = 0) := by decide
    rcases opts _ _ _ h₁ h₂ h₃ with h | h | h | h | h | h
    · exact chain b a c ((hs b a).trans h.1) h.2.1 h.2.2
    · exact chain a b c h.1 h.2.2 h.2.1
    · exact chain c a b ((hs c a).trans h.2.1) h.1 ((hs c b).trans h.2.2)
    · exact chain c b a ((hs c b).trans h.2.2) ((hs b a).trans h.1) ((hs c a).trans h.2.1)
    · exact chain a c b h.2.1 ((hs c b).trans h.2.2) h.1
    · exact chain b c a h.2.2 ((hs c a).trans h.2.1) ((hs b a).trans h.1)
  obtain ⟨c, hc⟩ := disconnected_color hs hnr Finset.univ (by simpa using Fintype.one_lt_card)
  have h0 : c ≠ 0 := by
    rintro rfl
    exact hc (fun x _ y _ ↦ (reach_iff_closure hs red x y).mpr (by rw [hX]; trivial))
  have h1 : c ≠ 1 := by
    rintro rfl
    exact hc (fun x _ y _ ↦ (reach_iff_closure hs blue x y).mpr (by rw [hY]; trivial))
  have he : c = 2 := (show ∀ c : Fin 3, c ≠ 0 → c ≠ 1 → c = 2 by decide) c h0 h1
  subst c
  let J := AddSubgroup.closure S
  refine ⟨J, ?_, ?_, ?_⟩
  · intro hJ
    exact hc (fun x _ y _ ↦ (reach_iff_closure hs gray x y).mpr (by
      change y - x ∈ J
      rw [hJ]
      trivial))
  · intro x hx
    by_contra h
    exact hx (AddSubgroup.subset_closure (show x ∈ S from h))
  · intro x hx t ht
    have hp : Reach C Finset.univ 2 x (x + t) := (reach_iff_closure hs gray _ _).mpr (by
      change x + t - x ∈ J
      simpa only [add_sub_cancel_left] using ht)
    have hsep : ¬ Reach C Finset.univ 2 x 0 := fun h ↦ hx (by
      have h' : 0 - x ∈ J := (reach_iff_closure hs gray _ _).mp h
      simpa using J.neg_mem h')
    have heq := color_const_across hnr (Finset.mem_univ 0) hp hsep
    have hcol : C 0 (x + t) = C 0 x := (hs _ _).trans (heq.symm.trans (hs _ _))
    constructor
    · simpa only [red, sub_zero] using (show C 0 (x + t) = 0 ↔ C 0 x = 0 by rw [hcol])
    · simpa only [blue, sub_zero] using (show C 0 (x + t) = 1 ↔ C 0 x = 1 by rw [hcol])

/-- The graph and quotient stages together: two symmetric generating colors cannot carry
opposite signs at opposite points and preserve their signs across edges of the other color. -/
theorem symmetric_signed_colors_impossible [Finite G] [Nontrivial G] [IsAddCyclic G] (X Y : Set G)
    (hdisj : Disjoint X Y) (hsX : ∀ x ∈ X, -x ∈ X) (hsY : ∀ y ∈ Y, -y ∈ Y)
    (hadd : ∀ x ∈ X, ∀ y ∈ Y, x + y ∈ X ∪ Y)
    (hX : AddSubgroup.closure X = ⊤) (hY : AddSubgroup.closure Y = ⊤)
    (sx sy : G → Bool)
    (hnX : ∀ x ∈ X, sx (-x) = !(sx x)) (hnY : ∀ y ∈ Y, sy (-y) = !(sy y))
    (hpX : ∀ x ∈ X, ∀ x' ∈ X, x - x' ∈ Y → sx x = sx x')
    (hpY : ∀ y ∈ Y, ∀ y' ∈ Y, y - y' ∈ X → sy y = sy y') : False := by
  classical
  obtain ⟨J, hJ, hcover, hcoset⟩ := symmetric_color_cosets X Y hdisj hsX hsY hadd hX hY
  let Q := G ⧸ J
  let : Nontrivial Q := (QuotientAddGroup.nontrivial_iff).mpr hJ
  let n := Nat.card Q
  have hn : 1 < n := by
    let := Fintype.ofFinite Q
    change 1 < Nat.card Q
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  let : NeZero n := ⟨by omega⟩
  let hCyc : IsAddCyclic Q :=
    isAddCyclic_of_surjective (QuotientAddGroup.mk' J) (QuotientAddGroup.mk'_surjective J)
  let e : Q ≃+ ZMod n := (zmodAddCyclicAddEquiv hCyc).symm
  let π : G →+ ZMod n := e.toAddMonoidHom.comp (QuotientAddGroup.mk' J)
  have hsurj : Function.Surjective π := e.surjective.comp (QuotientAddGroup.mk'_surjective J)
  have hker (x : G) : π x = 0 ↔ x ∈ J := by
    change e (QuotientAddGroup.mk' J x) = 0 ↔ x ∈ J
    rw [← map_zero e, e.injective.eq_iff]
    exact QuotientAddGroup.eq_zero_iff x
  have hone : (1 : ZMod n) ≠ 0 := by
    intro he
    have hv : (1 : ZMod n).val = 1 := by
      simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt hn
    rw [he, ZMod.val_zero] at hv
    omega
  obtain ⟨g, hg⟩ := hsurj 1
  have hgJ : g ∉ J := fun h ↦ hone (hg.symm.trans ((hker g).mpr h))
  have impossible (A B : Set G) (hd : Disjoint A B) (hs : ∀ y ∈ B, -y ∈ B)
      (hB : AddSubgroup.closure B = ⊤) (sgn : G → Bool)
      (hneg : ∀ x ∈ A, sgn (-x) = !(sgn x))
      (hstep : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ B → sgn x = sgn y)
      (hcov : ∀ x ∉ J, x ∈ A ∪ B)
      (hcos : ∀ x ∉ J, ∀ t ∈ J, x + t ∈ B ↔ x ∈ B) (hgA : g ∈ A) : False := by
    let blue := {z : ZMod n | z ≠ 0 ∧ ∃ y ∈ B, π y = z}
    have same (x y : G) (hx : π x ≠ 0) (hxy : π x = π y) : y ∈ B ↔ x ∈ B := by
      have hxJ : x ∉ J := fun h ↦ hx ((hker x).mpr h)
      have hdiff : y - x ∈ J := (hker _).mp (by rw [map_sub, hxy, sub_self])
      have h := hcos x hxJ (y - x) hdiff
      rwa [show x + (y - x) = y by abel] at h
    have oneRed : 1 ∉ blue := by
      rintro ⟨_, y, hy, hπy⟩
      exact (Set.disjoint_left.mp hd hgA) ((same g y (hg.symm ▸ hone) (hg.trans hπy.symm)).mp hy)
    have excl_zero : 0 ∉ blue := fun h ↦ h.1 rfl
    have neg_blue (z : ZMod n) (hz : z ∈ blue) : -z ∈ blue := by
      obtain ⟨hnz, y, hy, hπy⟩ := hz
      exact ⟨neg_ne_zero.mpr hnz, -y, hs y hy, by rw [map_neg, hπy]⟩
    have closure_blue : AddSubgroup.closure blue = ⊤ := by
      apply top_unique
      intro z _
      obtain ⟨y, rfl⟩ := hsurj z
      have hle : AddSubgroup.closure B ≤ (AddSubgroup.closure blue).comap π := by
        rw [AddSubgroup.closure_le]
        intro x hx
        change π x ∈ AddSubgroup.closure blue
        by_cases h : π x = 0
        · rw [h]
          exact AddSubgroup.zero_mem _
        · exact AddSubgroup.subset_closure (show π x ∈ blue from ⟨h, x, hx, rfl⟩)
      rw [hB] at hle
      exact hle (AddSubgroup.mem_top y)
    have inRed (x : G) (hx : π x ≠ 0) (hb : π x ∉ blue) : x ∈ A := by
      rcases hcov x (fun h ↦ hx ((hker x).mpr h)) with ha | hb'
      · exact ha
      · exact (hb ⟨hx, x, hb', rfl⟩).elim
    refine cyclic_quotient_sign_obstruction hn π hsurj blue excl_zero oneRed neg_blue closure_blue
      sgn (fun x hx hb ↦ hneg x (inRed x hx hb)) ?_
    intro x y hx hxb hy hyb hdiff
    obtain ⟨h₀, w, hw, hπw⟩ := hdiff
    exact hstep x (inRed x hx hxb) y (inRed y hy hyb) ((same _ w h₀ hπw.symm).mp hw)
  rcases hcover g hgJ with hgX | hgY
  · exact impossible X Y hdisj hsY hY sx hnX hpX hcover
      (fun x hx t ht ↦ (hcoset x hx t ht).2) hgX
  · exact impossible Y X hdisj.symm hsX hX sy hnY hpY (by simpa only [Set.union_comm] using hcover)
      (fun x hx t ht ↦ (hcoset x hx t ht).1) hgY

/-- Two symmetric red sets that separately satisfy the mixed sum rule with the same symmetric
blue set have a generating intersection, provided all three sets generate. -/
theorem color_intersection_generates [Finite G] [Nontrivial G] (X₁ X₂ Y : Set G)
    (hd₁ : Disjoint X₁ Y) (hd₂ : Disjoint X₂ Y)
    (hs₁ : ∀ x ∈ X₁, -x ∈ X₁) (hs₂ : ∀ x ∈ X₂, -x ∈ X₂) (hsY : ∀ y ∈ Y, -y ∈ Y)
    (ha₁ : ∀ x ∈ X₁, ∀ y ∈ Y, x + y ∈ X₁ ∪ Y)
    (ha₂ : ∀ x ∈ X₂, ∀ y ∈ Y, x + y ∈ X₂ ∪ Y)
    (hX₁ : AddSubgroup.closure X₁ = ⊤) (hX₂ : AddSubgroup.closure X₂ = ⊤)
    (hY : AddSubgroup.closure Y = ⊤) : AddSubgroup.closure (X₁ ∩ X₂) = ⊤ := by
  classical
  obtain ⟨J₁, hJ₁, hcov₁, hc₁⟩ := symmetric_color_cosets X₁ Y hd₁ hs₁ hsY ha₁ hX₁ hY
  obtain ⟨J₂, hJ₂, hcov₂, hc₂⟩ := symmetric_color_cosets X₂ Y hd₂ hs₂ hsY ha₂ hX₂ hY
  let J := J₁ ⊔ J₂
  have jleft {x : G} (hx : x ∈ J₁) : x ∈ J := AddSubgroup.mem_sup_left hx
  have jright {x : G} (hx : x ∈ J₂) : x ∈ J := AddSubgroup.mem_sup_right hx
  have agree {a b : G} (ha : a ∈ J₁) (ha' : a ∉ J₂) (hb : b ∈ J₂) (hb' : b ∉ J₁) :
      a ∈ Y ↔ b ∈ Y :=
    ((hc₂ a ha' b hb).2).symm.trans (by simpa only [add_comm b a] using (hc₁ b hb' a ha).2)
  have hJ : J ≠ ⊤ := by
    intro htop
    have h12 : ¬ J₁ ≤ J₂ := fun h ↦ hJ₂ (by simpa only [J, sup_eq_right.mpr h] using htop)
    have h21 : ¬ J₂ ≤ J₁ := fun h ↦ hJ₁ (by simpa only [J, sup_eq_left.mpr h] using htop)
    obtain ⟨a, ha, ha'⟩ := Set.not_subset.mp h12
    obtain ⟨b, hb, hb'⟩ := Set.not_subset.mp h21
    have same (x : G) (hx : x ∉ J₁ ⊓ J₂) : x ∈ Y ↔ a ∈ Y := by
      by_cases hx₁ : x ∈ J₁
      · have hx₂ : x ∉ J₂ := fun h ↦ hx ⟨hx₁, h⟩
        exact (agree hx₁ hx₂ hb hb').trans (agree ha ha' hb hb').symm
      · by_cases hx₂ : x ∈ J₂
        · exact (agree ha ha' hx₂ hx₁).symm
        · have hxJ : x ∈ J₁ ⊔ J₂ := by change x ∈ J; rw [htop]; trivial
          obtain ⟨d, hd, e, he, hde⟩ := AddSubgroup.mem_sup.mp hxJ
          have hd' : d ∉ J₂ := fun h ↦ hx₂ (hde ▸ J₂.add_mem h he)
          rw [← hde]
          exact ((hc₂ d hd' e he).2).trans ((agree hd hd' hb hb').trans (agree ha ha' hb hb').symm)
    by_cases haY : a ∈ Y
    · have hle : AddSubgroup.closure X₁ ≤ J₁ ⊓ J₂ := by
        rw [AddSubgroup.closure_le]
        intro x hx
        by_contra h
        exact (Set.disjoint_left.mp hd₁ hx) ((same x h).mpr haY)
      rw [hX₁] at hle
      exact hJ₁ (top_unique (hle.trans inf_le_left))
    · have hle : AddSubgroup.closure Y ≤ J₁ ⊓ J₂ := by
        rw [AddSubgroup.closure_le]
        intro x hx
        by_contra h
        exact haY ((same x h).mp hx)
      rw [hY] at hle
      exact hJ₁ (top_unique (hle.trans inf_le_left))
  have outside (x : G) (hx : x ∉ J) (hx₁ : x ∈ X₁) : x ∈ X₂ :=
    (hcov₂ x (fun h ↦ hx (jright h))).resolve_right (Set.disjoint_left.mp hd₁ hx₁)
  have he : ∃ x ∈ X₁, x ∉ J := by
    by_contra! h
    have hle : AddSubgroup.closure X₁ ≤ J := by rw [AddSubgroup.closure_le]; exact h
    rw [hX₁] at hle
    exact hJ (top_unique hle)
  obtain ⟨x, hx, hxJ⟩ := he
  have hJle : J ≤ AddSubgroup.closure (X₁ ∩ X₂) := by
    intro t ht
    obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.mp ht
    have hxa : x + a ∉ J := fun h ↦ hxJ (by simpa using J.sub_mem h (jleft ha))
    have ht' : x + t ∉ J := fun h ↦ hxJ (by simpa using J.sub_mem h ht)
    have hYt : x + t ∈ Y ↔ x ∈ Y := by
      rw [← hab, ← add_assoc]
      exact ((hc₂ (x + a) (fun h ↦ hxa (jright h)) b hb).2).trans
        ((hc₁ x (fun h ↦ hxJ (jleft h)) a ha).2)
    have h₁ : x + t ∈ X₁ := (hcov₁ _ (fun h ↦ ht' (jleft h))).resolve_right
      (fun h ↦ (Set.disjoint_left.mp hd₁ hx) (hYt.mp h))
    have htx : x + t ∈ X₁ ∩ X₂ := ⟨h₁, outside _ ht' h₁⟩
    have hx' : x ∈ X₁ ∩ X₂ := ⟨hx, outside _ hxJ hx⟩
    simpa only [add_sub_cancel_left] using (AddSubgroup.closure (X₁ ∩ X₂)).sub_mem
      (AddSubgroup.subset_closure htx) (AddSubgroup.subset_closure hx')
  apply top_unique
  rw [← hX₁, AddSubgroup.closure_le]
  intro y hy
  by_cases h : y ∈ J
  · exact hJle h
  · exact AddSubgroup.subset_closure ⟨hy, outside _ h hy⟩

end DifferenceColoring

private theorem no_opposite_of_red_zero [Finite G] [CharZero K] (p : SignedPair G K) {x : G}
    (hx : p.red x ≠ 0) (hy : p.blue (-x) ≠ 0) (hz : p.red 0 = p.red x) : False := by
  have hdiff : -p.red x ≠ p.red x := fun h ↦ hx (CharZero.neg_eq_self_iff.mp h)
  let S := {z | p.red z = -p.red x}
  have hs (z : G) (hz' : z ∈ S) : z + -x ∈ S := by
    change p.red z = -p.red x at hz'
    have hnz : p.red z ≠ 0 := by rw [hz']; exact neg_ne_zero.mpr hx
    rcases p.mixed_add z (-x) hnz hy with hr | hb
    · exact hr.trans hz'
    · have he := p.mixed_add x (z + -x) hx (hb.symm ▸ hy)
      rw [show x + (z + -x) = z by abel] at he
      rcases he with he | he
      · exact (hdiff (hz'.symm.trans he)).elim
      · exact (hy (hb.symm.trans (he.symm.trans (p.disjoint_support z hnz)))).elim
  have hc : p.redCenter ∈ S := by
    change p.red p.redCenter = -p.red x
    have h := p.red_reflect 0
    simpa only [sub_zero, hz] using h
  have hcx : p.redCenter + x ∈ S :=
    (translate_mem_iff_of_forward hs _).mp (by simpa [add_assoc] using hc)
  have he := p.red_reflect (p.redCenter + x)
  change p.red (p.redCenter + x) = -p.red x at hcx
  rw [show p.redCenter - (p.redCenter + x) = -x by abel, hcx, neg_neg] at he
  exact hy (p.disjoint_support (-x) (fun h ↦ hx (he.symm.trans h)))

/-- Opposite active steps cannot have different colors. -/
theorem SignedPair.no_opposite [Finite G] [CharZero K] (p : SignedPair G K)
    {x : G} (hx : p.red x ≠ 0) : p.blue (-x) = 0 := by
  by_contra hy
  have h := p.mixed_add x (-x) hx hy
  rw [add_neg_cancel] at h
  rcases h with h | h
  · exact no_opposite_of_red_zero p hx hy h
  · exact no_opposite_of_red_zero p.swap hy (by change p.red (- -x) ≠ 0; rwa [neg_neg]) h

private def colorClass (f : G → K) (tag : K → Bool) (b : Bool) : Set G :=
  {x | f x ≠ 0 ∧ tag (f x) = b}

private theorem reflected_class_mem {f : G → K} {tag : K → Bool} {c x : G} {b : Bool}
    (hf : ∀ z, f (c - z) = -f z) (htag : ∀ a ≠ 0, tag (-a) = !(tag a))
    (hx : x ∈ colorClass f tag b) : c - x ∈ colorClass f tag (!b) :=
  ⟨by rw [hf]; exact neg_ne_zero.mpr hx.1, by rw [hf, htag _ hx.1, hx.2]⟩

private theorem colorClass_nonempty {f : G → K} {tag : K → Bool} {c : G}
    (hf : ∀ z, f (c - z) = -f z) (htag : ∀ a ≠ 0, tag (-a) = !(tag a))
    (hn : (Function.support f).Nonempty) (b : Bool) : (colorClass f tag b).Nonempty := by
  obtain ⟨x, hx⟩ := hn
  by_cases he : tag (f x) = b
  · exact ⟨x, hx, he⟩
  · have h := reflected_class_mem hf htag (show x ∈ colorClass f tag (!b) from
      ⟨hx, Bool.eq_not_iff.mpr he⟩)
    exact ⟨c - x, by simpa only [Bool.not_not] using h⟩

private def setPeriods (S : Set G) : AddSubgroup G where
  carrier := {a | ∀ x, x + a ∈ S ↔ x ∈ S}
  zero_mem' := fun _ ↦ by rw [add_zero]
  add_mem' := by
    intro a b ha hb x
    rw [← add_assoc, hb, ha]
  neg_mem' := by
    intro a ha x
    simpa only [add_assoc, neg_add_cancel, add_zero] using (ha (x + -a)).symm

private theorem colorClass_generates [Finite G] (p : SignedPair G K)
    (hR : redGroup p = ⊤) (hD : blueGroup p = ⊤) (tag : K → Bool)
    (htag : ∀ a ≠ 0, tag (-a) = !(tag a)) (b : Bool) :
    AddSubgroup.closure (colorClass p.red tag b) = ⊤ := by
  classical
  let P := colorClass p.red tag b
  let J := AddSubgroup.closure P
  by_contra hJ
  obtain ⟨z, hz⟩ := colorClass_nonempty p.red_reflect htag p.red_nonempty b
  obtain ⟨a, ha⟩ := colorClass_nonempty p.red_reflect htag p.red_nonempty (!b)
  have ha' := reflected_class_mem p.red_reflect htag ha
  have haJ : p.redCenter - a ∈ J := AddSubgroup.subset_closure (by
    simpa only [P, Bool.not_not] using ha')
  have diff (y : G) (hy : y ∈ colorClass p.red tag (!b)) : y - a ∈ J := by
    have hy' := reflected_class_mem p.red_reflect htag hy
    have hyJ : p.redCenter - y ∈ J := AddSubgroup.subset_closure (by
      simpa only [P, Bool.not_not] using hy')
    simpa only [sub_sub_sub_cancel_left] using J.sub_mem haJ hyJ
  have constJ : ∀ h ∈ J, ∀ y ∉ J, p.blue (y + h) = p.blue y := by
    apply const_outside_closure
    intro x hx y hy hby
    rcases p.mixed_add x y hx.1 hby with h | h
    · exfalso
      have hh : x + y ∈ P := ⟨h.symm ▸ hx.1, by rw [h]; exact hx.2⟩
      have hsumJ : x + y ∈ J := AddSubgroup.subset_closure hh
      have hxJ : x ∈ J := AddSubgroup.subset_closure hx
      have hhJ := J.sub_mem hsumJ hxJ
      rw [add_comm x y, add_sub_cancel_right] at hhJ
      exact hy hhJ
    · simpa only [add_comm x y] using h
  have plus_a (y : G) (hy : y ∉ J) (hby : p.blue y ≠ 0) : p.blue (y + a) = p.blue y := by
    rcases p.mixed_add a y ha.1 hby with h | h
    · exfalso
      have hd := diff (a + y) ⟨h.symm ▸ ha.1, by rw [h]; exact ha.2⟩
      exact hy (by simpa only [add_comm a y, add_sub_cancel_right] using hd)
    · simpa only [add_comm a y] using h
  let B := {y : G | y ∉ J ∧ p.blue y ≠ 0}
  have nonemptyB : B.Nonempty := by
    by_contra h
    have hle : blueGroup p ≤ J := by
      change AddSubgroup.closure (Function.support p.blue) ≤ J
      rw [AddSubgroup.closure_le]
      exact fun y hy ↦ by_contra fun hy' ↦ h ⟨y, hy', hy⟩
    rw [hD] at hle
    exact hJ (top_unique hle)
  have add_into (y : G) (hy : y ∈ B) : y + a ∈ B := by
    refine ⟨?_, (plus_a y hy.1 hy.2).symm ▸ hy.2⟩
    intro hy'
    let d := z - (y + a)
    have hd : d ∈ J := J.sub_mem (AddSubgroup.subset_closure hz) hy'
    have hout : y + d ∉ J := fun h ↦ hy.1 (by simpa using J.sub_mem h hd)
    have hby : p.blue (y + d) ≠ 0 := (constJ d hd y hy.1).symm ▸ hy.2
    have hstep := plus_a (y + d) hout hby
    rw [show y + d + a = z by dsimp [d]; abel, p.disjoint_support z hz.1] at hstep
    exact hby hstep.symm
  let H := setPeriods B
  have hJH : J ≤ H := by
    intro h hh y
    by_cases hy : y ∈ J
    · have hhy : y + h ∈ J := J.add_mem hy hh
      simp [B, hy, hhy]
    · have hout : y + h ∉ J := fun hc ↦ hy (by simpa using J.sub_mem hc hh)
      simp [B, hy, hout, constJ h hh y hy]
  have haH : a ∈ H := translate_mem_iff_of_forward add_into
  have hRH : redGroup p ≤ H := by
    change AddSubgroup.closure (Function.support p.red) ≤ H
    rw [AddSubgroup.closure_le]
    intro y hy
    change y ∈ H
    by_cases hy' : tag (p.red y) = b
    · exact hJH (AddSubgroup.subset_closure (show y ∈ P from ⟨hy, hy'⟩))
    · have hd := diff y ⟨hy, Bool.eq_not_iff.mpr hy'⟩
      simpa only [sub_add_cancel] using H.add_mem (hJH hd) haH
  rw [hR] at hRH
  obtain ⟨y, hy⟩ := nonemptyB
  have hy0 := (hRH (AddSubgroup.mem_top y) 0).mp (by simpa only [zero_add] using hy)
  exact hy0.1 J.zero_mem

private def symmSupport (P : Set G) : Set G :=
  {x | x ≠ 0 ∧ (x ∈ P ∨ -x ∈ P)}

private theorem symmSupport_neg {P : Set G} {x : G} (hx : x ∈ symmSupport P) :
    -x ∈ symmSupport P :=
  ⟨neg_ne_zero.mpr hx.1, by simpa only [neg_neg] using hx.2.symm⟩

private theorem symmSupport_mono {P Q : Set G} (h : P ⊆ Q) :
    symmSupport P ⊆ symmSupport Q := fun _ hx ↦ ⟨hx.1, hx.2.imp (fun hp ↦ h hp) (fun hp ↦ h hp)⟩

private theorem closure_symmSupport (P : Set G) :
    AddSubgroup.closure (symmSupport P) = AddSubgroup.closure P := by
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    intro x hx
    rcases hx.2 with h | h
    · exact AddSubgroup.subset_closure h
    · exact (AddSubgroup.closure P).neg_mem_iff.mp (AddSubgroup.subset_closure h)
  · rw [AddSubgroup.closure_le]
    intro x hx
    by_cases he : x = 0
    · rw [he]; exact AddSubgroup.zero_mem _
    · exact AddSubgroup.subset_closure (show x ∈ symmSupport P from ⟨he, Or.inl hx⟩)

private theorem symmSupport_disjoint [Finite G] [CharZero K] (p : SignedPair G K) :
    Disjoint (symmSupport (Function.support p.red)) (symmSupport (Function.support p.blue)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  rcases hx.2 with hx | hx <;> rcases hy.2 with hy | hy
  · exact hy (p.disjoint_support x hx)
  · exact hy (p.no_opposite hx)
  · exact hy (by simpa only [neg_neg] using p.no_opposite hx)
  · exact hy (p.disjoint_support (-x) hx)

private theorem symmSupport_mixed [Finite G] [CharZero K] (p : SignedPair G K) {P Q : Set G}
    (hP : P ⊆ Function.support p.red) (hQ : Q ⊆ Function.support p.blue)
    (hadd : ∀ x ∈ P, ∀ y ∈ Q, x + y ∈ P ∨ x + y ∈ Q) :
    ∀ x ∈ symmSupport P, ∀ y ∈ symmSupport Q, x + y ∈ symmSupport P ∪ symmSupport Q := by
  have hsub := mixed_subtract_of_mixed_add
    (fun x hx hy ↦ (hQ hy) (p.no_opposite (hP hx))) hadd
  intro x hx y hy
  have hzero : x + y ≠ 0 := by
    intro hz
    have he : y = -x := eq_neg_of_add_eq_zero_right hz
    have hy' : x ∈ symmSupport Q := by
      rw [he] at hy
      simpa only [neg_neg] using symmSupport_neg hy
    exact (Set.disjoint_left.mp (symmSupport_disjoint p) (symmSupport_mono hP hx))
      (symmSupport_mono hQ hy')
  rcases hx.2 with hx | hx <;> rcases hy.2 with hy | hy
  · exact (hadd x hx y hy).imp (fun h ↦ ⟨hzero, Or.inl h⟩) (fun h ↦ ⟨hzero, Or.inl h⟩)
  · have h := hsub x hx (-y) hy
    rw [sub_neg_eq_add, show -y - x = -(x + y) by abel] at h
    exact h.imp (fun h ↦ ⟨hzero, Or.inl h⟩) (fun h ↦ ⟨hzero, Or.inr h⟩)
  · have h := hsub (-x) hx y hy
    rw [sub_neg_eq_add, add_comm y x, show -x - y = -(x + y) by abel] at h
    exact h.imp (fun h ↦ ⟨hzero, Or.inr h⟩) (fun h ↦ ⟨hzero, Or.inl h⟩)
  · have h := hadd (-x) hx (-y) hy
    rw [← neg_add] at h
    exact h.imp (fun h ↦ ⟨hzero, Or.inr h⟩) (fun h ↦ ⟨hzero, Or.inr h⟩)

private theorem values_subtract [Finite G] [CharZero K] (p : SignedPair G K) {x y : G}
    (hx : p.red x ≠ 0) (hy : p.blue y ≠ 0) :
    p.red (x - y) = p.red x ∨ p.blue (y - x) = p.blue y := by
  let P := {z | p.red z = p.red x}
  let Q := {z | p.blue z = p.blue y}
  have hp {z : G} (hz : z ∈ P) : p.red z ≠ 0 := hz.symm ▸ hx
  have hq {z : G} (hz : z ∈ Q) : p.blue z ≠ 0 := hz.symm ▸ hy
  have hA : ∀ a ∈ P, ∀ b ∈ Q, a + b ∈ P ∨ a + b ∈ Q := fun a ha b hb ↦
    (p.mixed_add a b (hp ha) (hq hb)).imp (fun h ↦ h.trans ha) (fun h ↦ h.trans hb)
  exact mixed_subtract_of_mixed_add (fun a ha hb ↦ hq hb (p.no_opposite (hp ha))) hA x rfl y rfl

private def signedOverlap (f : G → K) (tag : K → Bool) : Set G :=
  symmSupport (colorClass f tag false) ∩ symmSupport (colorClass f tag true)

private theorem mem_signedOverlap_iff {f : G → K} {tag : K → Bool} {x : G} :
    x ∈ signedOverlap f tag ↔
      x ≠ 0 ∧ f x ≠ 0 ∧ f (-x) ≠ 0 ∧ tag (f (-x)) = !(tag (f x)) := by
  cases hx : tag (f x) <;> cases hy : tag (f (-x)) <;>
    simp [signedOverlap, symmSupport, colorClass, hx, hy, and_assoc, and_comm, and_left_comm]

private theorem overlap_subset {f : G → K} {tag : K → Bool} :
    signedOverlap f tag ⊆ symmSupport (Function.support f) := fun _ hx ↦
  ⟨(mem_signedOverlap_iff.mp hx).1, Or.inl (mem_signedOverlap_iff.mp hx).2.1⟩

private theorem overlap_neg {f : G → K} {tag : K → Bool} {x : G} (hx : x ∈ signedOverlap f tag) :
    -x ∈ signedOverlap f tag := ⟨symmSupport_neg hx.1, symmSupport_neg hx.2⟩

private theorem red_value_add [Finite G] [CharZero K] (p : SignedPair G K) {x y : G}
    (hx : p.red x ≠ 0) (hy : y ∈ symmSupport (Function.support p.blue))
    (hxy : x + y ∈ symmSupport (Function.support p.red)) : p.red (x + y) = p.red x := by
  have hzero : p.blue (x + y) = 0 ∧ p.blue (-(x + y)) = 0 := by
    rcases hxy.2 with h | h
    · exact ⟨p.disjoint_support _ h, p.no_opposite h⟩
    · exact ⟨by simpa only [neg_neg] using p.no_opposite h, p.disjoint_support _ h⟩
  rcases hy.2 with h | h
  · exact (p.mixed_add x y hx h).resolve_right (fun e ↦ h (e.symm.trans hzero.1))
  · have hs := values_subtract p hx h
    rw [sub_neg_eq_add, show -y - x = -(x + y) by abel] at hs
    exact hs.resolve_right (fun e ↦ h (e.symm.trans hzero.2))

private theorem overlap_value_add [Finite G] [CharZero K] (p : SignedPair G K) (tag : K → Bool)
    {x y : G} (hx : x ∈ signedOverlap p.red tag)
    (hy : y ∈ symmSupport (Function.support p.blue))
    (hxy : x + y ∈ symmSupport (Function.support p.red)) :
    x + y ∈ signedOverlap p.red tag ∧ p.red (x + y) = p.red x := by
  obtain ⟨_, hp, hn, hsign⟩ := mem_signedOverlap_iff.mp hx
  have hplus := red_value_add p hp hy hxy
  have hminus := red_value_add p hn (symmSupport_neg hy)
    (show -x + -y ∈ symmSupport (Function.support p.red) from
      by rw [← neg_add]; exact symmSupport_neg hxy)
  rw [← neg_add] at hminus
  exact ⟨mem_signedOverlap_iff.mpr ⟨hxy.1, hplus.symm ▸ hp, hminus.symm ▸ hn,
    by rw [hplus, hminus, hsign]⟩, hplus⟩

private theorem overlap_generates [Finite G] [Nontrivial G] [CharZero K] (p : SignedPair G K)
    (hR : redGroup p = ⊤) (hD : blueGroup p = ⊤) (tag : K → Bool)
    (htag : ∀ a ≠ 0, tag (-a) = !(tag a)) :
    AddSubgroup.closure (signedOverlap p.red tag) = ⊤ := by
  have subset (b : Bool) : colorClass p.red tag b ⊆ Function.support p.red := fun _ h ↦ h.1
  have hdisj (b : Bool) :
      Disjoint (symmSupport (colorClass p.red tag b)) (symmSupport (Function.support p.blue)) :=
    (symmSupport_disjoint p).mono_left (symmSupport_mono (subset b))
  have hadd (b : Bool) : ∀ x ∈ symmSupport (colorClass p.red tag b),
      ∀ y ∈ symmSupport (Function.support p.blue),
        x + y ∈ symmSupport (colorClass p.red tag b) ∪ symmSupport (Function.support p.blue) := by
    apply symmSupport_mixed p (subset b) (Set.Subset.refl _)
    intro x hx y hy
    rcases p.mixed_add x y hx.1 hy with h | h
    · left
      exact ⟨h.symm ▸ hx.1, by rw [h]; exact hx.2⟩
    · right
      change p.blue (x + y) ≠ 0
      rwa [h]
  have hgen (b : Bool) : AddSubgroup.closure (symmSupport (colorClass p.red tag b)) = ⊤ := by
    rw [closure_symmSupport]
    exact colorClass_generates p hR hD tag htag b
  exact color_intersection_generates _ _ _ (hdisj false) (hdisj true)
    (fun _ ↦ symmSupport_neg) (fun _ ↦ symmSupport_neg) (fun _ ↦ symmSupport_neg)
    (hadd false) (hadd true) (hgen false) (hgen true) ((closure_symmSupport _).trans hD)

/-- A signed pair satisfying `eq:add` cannot have both supports generate the ambient cyclic
group. -/
theorem SignedPair.not_both_generate [Finite G] [IsAddCyclic G] [CharZero K]
    (p : SignedPair G K)
    (hR : AddSubgroup.closure (Function.support p.red) = ⊤)
    (hD : AddSubgroup.closure (Function.support p.blue) = ⊤) : False := by
  classical
  let : Nontrivial G := by
    obtain ⟨x, hx⟩ := p.red_nonempty
    exact ⟨⟨x, p.redCenter - x, fun h ↦ hx
      (CharZero.eq_neg_self_iff.mp ((congrArg p.red h).trans (p.red_reflect x)))⟩⟩
  let : LinearOrder K := linearOrderOfSTO WellOrderingRel
  let tag (a : K) : Bool := decide (a < -a)
  have htag (a : K) (ha : a ≠ 0) : tag (-a) = !(tag a) := by
    by_cases hl : a < -a
    · have hr : ¬ -a < a := not_lt_of_gt hl
      simp [tag, hl, hr]
    · have hr : -a < a := lt_of_le_of_ne (le_of_not_gt hl)
        (fun h ↦ ha (CharZero.neg_eq_self_iff.mp h))
      simp [tag, hl, hr]
  let X := signedOverlap p.red tag
  let Y := signedOverlap p.blue tag
  have hd : Disjoint X Y := (symmSupport_disjoint p).mono overlap_subset overlap_subset
  have raw_add : ∀ x ∈ Function.support p.red, ∀ y ∈ Function.support p.blue,
      x + y ∈ Function.support p.red ∨ x + y ∈ Function.support p.blue := by
    intro x hx y hy
    rcases p.mixed_add x y hx hy with h | h
    · left; change p.red (x + y) ≠ 0; rwa [h]
    · right; change p.blue (x + y) ≠ 0; rwa [h]
  have hadd (x : G) (hx : x ∈ X) (y : G) (hy : y ∈ Y) : x + y ∈ X ∪ Y := by
    have hm := symmSupport_mixed p (Set.Subset.refl _) (Set.Subset.refl _) raw_add
      x (overlap_subset hx) y (overlap_subset hy)
    rcases hm with hm | hm
    · exact Or.inl (overlap_value_add p tag hx (overlap_subset hy) hm).1
    · right
      rw [add_comm x y]
      have hms : x + y ∈ symmSupport (Function.support p.swap.red) := hm
      exact (overlap_value_add p.swap tag hy (overlap_subset hx)
        ((add_comm x y) ▸ hms)).1
  have keep (q : SignedPair G K) (x : G) (hx : x ∈ signedOverlap q.red tag)
      (y : G) (hy : y ∈ signedOverlap q.red tag) (hdiff : x - y ∈ signedOverlap q.blue tag) :
      tag (q.red x) = tag (q.red y) := by
    have he : y + (x - y) = x := by abel
    have hh := overlap_value_add q tag hy (overlap_subset hdiff)
      (show y + (x - y) ∈ symmSupport (Function.support q.red) by rw [he]; exact overlap_subset hx)
    exact congrArg tag (he ▸ hh.2)
  exact symmetric_signed_colors_impossible X Y hd (fun _ ↦ overlap_neg) (fun _ ↦ overlap_neg) hadd
    (overlap_generates p hR hD tag htag) (overlap_generates p.swap hD hR tag htag)
    (tag ∘ p.red) (tag ∘ p.blue) (fun _ h ↦ (mem_signedOverlap_iff.mp h).2.2.2)
    (fun _ h ↦ (mem_signedOverlap_iff.mp h).2.2.2) (keep p) (keep p.swap)

private theorem closure_restriction_top (f : G → K) (J : AddSubgroup G)
    (hJ : AddSubgroup.closure (Function.support f) = J) :
    AddSubgroup.closure (Function.support (fun x : J ↦ f x)) = ⊤ := by
  apply AddSubgroup.map_injective J.subtype_injective
  rw [AddMonoidHom.map_closure]
  have hset : J.subtype '' Function.support (fun x : J ↦ f x) = Function.support f := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hJ ▸ AddSubgroup.subset_closure hx⟩, hx, rfl⟩
  rw [hset, hJ, AddSubgroup.map_top]
  exact J.range_subtype.symm

/-- The two signed supports generate unequal subgroups. -/
theorem SignedPair.unequal_closures [Finite G] [IsAddCyclic G]
    [CharZero K] (p : SignedPair G K) :
    AddSubgroup.closure (Function.support p.red) ≠
      AddSubgroup.closure (Function.support p.blue) := by
  intro he
  let J := redGroup p
  have hr : ∃ x ∈ J, p.red x ≠ 0 := by
    obtain ⟨x, hx⟩ := p.red_nonempty
    exact ⟨x, AddSubgroup.subset_closure hx, hx⟩
  have hb : ∃ x ∈ J, p.blue x ≠ 0 := by
    obtain ⟨x, hx⟩ := p.blue_nonempty
    refine ⟨x, ?_, hx⟩
    change x ∈ AddSubgroup.closure (Function.support p.red)
    rw [he]
    exact AddSubgroup.subset_closure hx
  have hc : p.blueCenter ∈ J := by
    change p.blueCenter ∈ AddSubgroup.closure (Function.support p.red)
    rw [he]
    exact reflect_center_mem p.blue_nonempty p.blue_reflect
  let q := p.restrict J (reflect_center_mem p.red_nonempty p.red_reflect) hc hr hb
  exact q.not_both_generate (closure_restriction_top p.red J rfl)
    (closure_restriction_top p.blue J he.symm)

/-- The disjoint-support branch of `lem:translation`: a nontrivial translation subgroup
preserves exactly one of the negatively reflected lists. -/
theorem SignedPair.exists_separating_subgroup [Finite G] [IsAddCyclic G] [CharZero K]
    (p : SignedPair G K) : ∃ H : AddSubgroup G, H ≠ ⊥ ∧
      ((Preserves H p.red ∧ ¬ Preserves H p.blue) ∨
        (Preserves H p.blue ∧ ¬ Preserves H p.red)) := by
  refine exists_separating_subgroup_of_unequal_closures ?_ p
  intro A _ _ _ q
  exact q.unequal_closures

/-- `eq:leading` after shifting each list by its own leading reach. -/
def ShiftEquation (r s : G → K) (δ : G) : Prop :=
  ∀ x y, r x * s y + r (y - δ) * s (x + δ) =
    r (x + y) * (s (x + δ) + s y) + s (x + y) * (r x + r (y - δ))

/-- The two leading rows and the zero on every forward `δ`-orbit give `eq:overlap`. -/
theorem shifted_overlap {r s : G → K} {δ : G} (hEq : ShiftEquation r s δ)
    (hzero : r (-δ) = 0) (horbit : ∀ y, ∃ n : ℕ, r (y + n • δ) = 0) :
    ∀ y, r y ≠ 0 → s y = -s δ ∧ s (y + δ) = s δ := by
  have hsign (y : G) (hy : r y ≠ 0) : s y = -s (y + δ) := by
    have h := hEq (-δ) (y + δ)
    rw [hzero, neg_add_cancel, add_sub_cancel_right, show -δ + (y + δ) = y by abel] at h
    have he : r y * (s y + s (y + δ)) = 0 := by linear_combination -h
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp he).resolve_left hy)
  have hrow (y : G) :
      r y * (s δ - s (y + δ)) = r (y + δ) * (s δ + s (y + δ)) := by
    have h := hEq 0 (y + δ)
    simp only [zero_add, add_sub_cancel_right] at h
    linear_combination h
  have step (y : G) (hy : r y ≠ 0 ∧ s (y + δ) ≠ s δ) :
      r (y + δ) ≠ 0 ∧ s (y + δ + δ) ≠ s δ := by
    have hprod : r (y + δ) * (s δ + s (y + δ)) ≠ 0 := by
      rw [← hrow y]
      exact mul_ne_zero hy.1 (sub_ne_zero.mpr hy.2.symm)
    have ⟨hr, hs⟩ := mul_ne_zero_iff.mp hprod
    refine ⟨hr, fun h ↦ hs ?_⟩
    rw [hsign (y + δ) hr, h, add_neg_cancel]
  intro y hy
  have ht : s (y + δ) = s δ := by
    by_contra hn
    have hold (n : ℕ) : r (y + n • δ) ≠ 0 ∧ s (y + n • δ + δ) ≠ s δ := by
      induction n with
      | zero => simpa only [zero_nsmul, add_zero] using And.intro hy hn
      | succ n ih => simpa only [succ_nsmul, ← add_assoc] using step (y + n • δ) ih
    obtain ⟨n, hn⟩ := horbit y
    exact (hold n).1 hn
  exact ⟨(hsign y hy).trans (congrArg Neg.neg ht), ht⟩

private def periodGroup (f : G → K) : AddSubgroup G where
  carrier := {a | ∀ x, f (x + a) = f x}
  zero_mem' := fun x ↦ by rw [add_zero]
  add_mem' := by
    intro a b ha hb x
    rw [← add_assoc, hb, ha]
  neg_mem' := by
    intro a ha x
    simpa only [add_assoc, neg_add_cancel, add_zero] using (ha (x + -a)).symm

private theorem overlap_nonzero_preserves [Finite G] [CharZero K] {r s : G → K} {δ c : G}
    (hEq : ShiftEquation r s δ) (ht : s δ ≠ 0)
    (hs : ∀ y, s (c - y) = -s y)
    (hOverlap : ∀ y, r y ≠ 0 → s y = -s δ ∧ s (y + δ) = s δ) :
    Preserves (AddSubgroup.closure (Function.support r)) s := by
  have hneq : -s δ ≠ s δ := fun h ↦ ht (CharZero.neg_eq_self_iff.mp h)
  change AddSubgroup.closure (Function.support r) ≤ periodGroup s
  rw [AddSubgroup.closure_le]
  intro x hx
  have row (z : G) (hz : s z ≠ s δ) :
      r x * (s z - s (x + z)) = (s δ + s z) * r (x + z) := by
    have hz' : r (z - δ) = 0 := by
      by_contra h
      apply hz
      simpa only [sub_add_cancel] using (hOverlap _ h).2
    have h := hEq x z
    rw [hz', (hOverlap x hx).2] at h
    linear_combination h
  have hminus (z : G) : s (z + x) = -s δ ↔ s z = -s δ := by
    refine translate_mem_iff_of_forward (S := {z | s z = -s δ}) (a := x) ?_ z
    intro z hz
    change s z = -s δ at hz
    have he := row z (hz ▸ hneq)
    rw [hz, add_neg_cancel, zero_mul] at he
    have h := (mul_eq_zero.mp he).resolve_left hx
    change s (z + x) = -s δ
    rw [add_comm z x]
    exact (sub_eq_zero.mp h).symm
  have hplus (z : G) : s (z + x) = s δ ↔ s z = s δ := by
    have h := hminus (c - (z + x))
    rw [show c - (z + x) + x = c - z by abel, hs, hs, neg_inj, neg_inj] at h
    exact h.symm
  intro z
  by_cases h : s z = s δ
  · exact ((hplus z).mpr h).trans h.symm
  · by_cases h' : s z = -s δ
    · exact ((hminus z).mpr h').trans h'.symm
    · have hz : r (x + z) = 0 := by
        by_contra hn
        exact h' ((hminus z).mp (by rw [add_comm]; exact (hOverlap _ hn).1))
      have he := row z h
      rw [hz, mul_zero] at he
      exact (by simpa only [add_comm z x] using
        (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hx)).symm)

private theorem separate_shifted_disjoint [Finite G] [IsAddCyclic G] [CharZero K]
    {r s : G → K} {δ a b : G} (hEq : ShiftEquation r s δ)
    (hr : ∀ x, r (a - x) = -r x) (hs : ∀ x, s (b - x) = -s x)
    (hnr : (Function.support r).Nonempty) (hns : (Function.support s).Nonempty)
    (hd : ∀ x, r x ≠ 0 → s x = 0)
    (hcR : ∀ x, r x ≠ 0 → s (x + δ) = 0) (hcS : ∀ y, s y ≠ 0 → r (y - δ) = 0) :
    ∃ H : AddSubgroup G, H ≠ ⊥ ∧
      ((Preserves H r ∧ ¬ Preserves H s) ∨ (Preserves H s ∧ ¬ Preserves H r)) := by
  let p : SignedPair G K :=
    { red := r, blue := s, redCenter := a, blueCenter := b, red_reflect := hr, blue_reflect := hs,
      red_nonempty := hnr, blue_nonempty := hns, disjoint_support := hd
      mixed_add := by
        intro x y hx hy
        have h := hEq x y
        rw [hcR x hx, hcS y hy, zero_mul, add_zero, zero_add, add_zero] at h
        by_cases hz : r (x + y) = 0
        · right
          rw [hz, zero_mul, zero_add] at h
          exact mul_right_cancel₀ hx (by simpa [mul_comm] using h.symm)
        · left
          rw [hd _ hz, zero_mul, add_zero] at h
          exact mul_right_cancel₀ hy h.symm }
  exact p.exists_separating_subgroup

/-- The cyclic separation theorem in shifted coordinates. In the unequal-reach case, the
zero before the smaller reach and a zero on every forward orbit are the needed cut data. -/
theorem separate_shifted [Finite G] [IsAddCyclic G] [CharZero K] {r s : G → K} {δ a b : G}
    (hEq : ShiftEquation r s δ)
    (hr : ∀ x, r (a - x) = -r x) (hs : ∀ x, s (b - x) = -s x)
    (hnr : (Function.support r).Nonempty) (hns : (Function.support s).Nonempty)
    (hcut : δ = 0 ∨ (r (-δ) = 0 ∧ ∀ y, ∃ n : ℕ, r (y + n • δ) = 0)) :
    ∃ H : AddSubgroup G, H ≠ ⊥ ∧
      ((Preserves H r ∧ ¬ Preserves H s) ∨ (Preserves H s ∧ ¬ Preserves H r)) := by
  rcases hcut with rfl | ⟨hz, horbit⟩
  · have hd (x : G) : r x * s x = 0 := by
      have h := hEq 0 x
      simp only [zero_add, add_zero, sub_zero] at h
      have h₂ : (2 : K) * (r x * s x) = 0 := by linear_combination -h
      exact (mul_eq_zero.mp h₂).resolve_left two_ne_zero
    have h₁ (x) (hx : r x ≠ 0) := (mul_eq_zero.mp (hd x)).resolve_left hx
    have h₂ (x) (hx : s x ≠ 0) := (mul_eq_zero.mp (hd x)).resolve_right hx
    exact separate_shifted_disjoint hEq hr hs hnr hns h₁
      (by simpa only [add_zero] using h₁) (by simpa only [sub_zero] using h₂)
  · have ho := shifted_overlap hEq hz horbit
    by_cases ht : s δ = 0
    · have h₁ (x) (hx : r x ≠ 0) : s x = 0 := by rw [(ho x hx).1, ht, neg_zero]
      refine separate_shifted_disjoint hEq hr hs hnr hns h₁ (fun x hx ↦ (ho x hx).2.trans ht) ?_
      intro y hy
      by_contra hx
      exact hy (by simpa only [sub_add_cancel, ht] using (ho (y - δ) hx).2)
    · have hn := does_not_preserve_support hnr hr
      refine ⟨AddSubgroup.closure (Function.support r), ?_, Or.inr
        ⟨overlap_nonzero_preserves hEq ht hs ho, hn⟩⟩
      intro h
      apply hn
      rw [h]
      intro x hx y
      have he := AddSubgroup.mem_bot.mp hx
      simp [he]

/-- `eq:leading` in the original phase coordinates. -/
def LeadingEquation (r s : G → K) (h b : G) : Prop :=
  ∀ i j, r i * s j + r j * s i =
    r (i + j - b) * (s i + s j) + s (i + j - h) * (r i + r j)

private theorem LeadingEquation.shift {r s : G → K} {h b : G} (he : LeadingEquation r s h b) :
    ShiftEquation (fun x ↦ r (h + x)) (fun x ↦ s (b + x)) (h - b) := by
  intro x y
  dsimp only
  rw [show h + (y - (h - b)) = b + y by abel, show b + (x + (h - b)) = h + x by abel,
    show h + (x + y) = (h + x) + (b + y) - b by abel,
    show b + (x + y) = (h + x) + (b + y) - h by abel]
  exact he _ _

omit [Field K] in
private theorem preserves_shift_iff (H : AddSubgroup G) (f : G → K) (a : G) :
    Preserves H (fun x ↦ f (a + x)) ↔ Preserves H f := by
  constructor
  · intro hp h hh x
    have he := hp h hh (x - a)
    change f (a + (x - a + h)) = f (a + (x - a)) at he
    rwa [show a + (x - a + h) = x + h by abel, show a + (x - a) = x by abel] at he
  · intro hp h hh x
    change f (a + (x + h)) = f (a + x)
    rw [← add_assoc, hp h hh]

private theorem hits_left_interval {p d h : ℕ} [NeZero p] (hd : 0 < d) (hdh : d ≤ h)
    (r : ZMod p → K) (hr : ∀ k : ℕ, 0 < k → k ≤ h → r (-(k : ZMod p)) = 0) (y : ZMod p) :
    ∃ n : ℕ, r (y + n • (d : ZMod p)) = 0 := by
  let j := y.val
  let a := j / d + 1
  let k := d - j % d
  let n := a * (p - 1)
  have hjd : j % d < d := Nat.mod_lt j hd
  have hjk : j + k = a * d := by
    dsimp only [k, a]
    rw [Nat.add_mul, one_mul, Nat.mul_comm (j / d) d]
    have he := Nat.mod_add_div j d
    omega
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have he : j + n * d + k = a * p * d := calc
    _ = (j + k) + (a * (p - 1)) * d := by dsimp only [n]; ring
    _ = a * d + (a * (p - 1)) * d := by rw [hjk]
    _ = a * ((p - 1) + 1) * d := by ring
    _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have he' : y + (n : ZMod p) * (d : ZMod p) + (k : ZMod p) = 0 := by
    simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_mul,
      j, ZMod.natCast_zmod_val] using congrArg (fun n : ℕ ↦ (n : ZMod p)) he
  refine ⟨n, ?_⟩
  rw [nsmul_eq_mul, eq_neg_of_add_eq_zero_left he']
  apply hr k <;> dsimp [k] <;> omega

private theorem separate_leading_ordered {p : ℕ} [NeZero p] [CharZero K] {w h b : ℕ}
    (hb : b ≤ h) {r s : ZMod p → K} (he : LeadingEquation r s h b)
    (hr : ∀ i, r ((w : ZMod p) + h - i) = -r i)
    (hs : ∀ i, s ((w : ZMod p) + b - i) = -s i)
    (hnr : (Function.support r).Nonempty) (hns : (Function.support s).Nonempty)
    (hz : ∀ i : ℕ, i < h → r i = 0) :
    ∃ H : AddSubgroup (ZMod p), H ≠ ⊥ ∧
      ((Preserves H r ∧ ¬ Preserves H s) ∨ (Preserves H s ∧ ¬ Preserves H r)) := by
  let R (x : ZMod p) := r (h + x)
  let S (x : ZMod p) := s (b + x)
  let δ : ZMod p := (h : ZMod p) - b
  have shift_nonempty (f : ZMod p → K) (a : ZMod p) (hf : (Function.support f).Nonempty) :
      (Function.support (fun x ↦ f (a + x))).Nonempty := by
    obtain ⟨x, hx⟩ := hf
    refine ⟨x - a, ?_⟩
    change f (a + (x - a)) ≠ 0
    rwa [add_comm a, sub_add_cancel]
  have hr' : ∀ i, R (((w : ZMod p) - h) - i) = -R i := by
    intro i
    change r (_ + _) = -r (h + i)
    rw [show (h : ZMod p) + (w - h - i) = w + h - (h + i) by abel]
    exact hr _
  have hs' : ∀ i, S (((w : ZMod p) - b) - i) = -S i := by
    intro i
    change s (_ + _) = -s (b + i)
    rw [show (b : ZMod p) + (w - b - i) = w + b - (b + i) by abel]
    exact hs _
  have hcut : δ = 0 ∨ (R (-δ) = 0 ∧ ∀ y, ∃ n : ℕ, R (y + n • δ) = 0) := by
    by_cases hbh : b = h
    · left; simp [δ, hbh]
    · have hpos : 0 < h - b := Nat.sub_pos_of_lt (lt_of_le_of_ne hb hbh)
      have hδ : δ = ((h - b : ℕ) : ZMod p) := (Nat.cast_sub hb).symm
      have hzeros (k : ℕ) (hk : 0 < k) (hkh : k ≤ h) : R (-(k : ZMod p)) = 0 := by
        change r (h + -(k : ZMod p)) = 0
        rw [← sub_eq_add_neg, ← Nat.cast_sub hkh]
        exact hz (h - k) (by omega)
      right
      rw [hδ]
      exact ⟨hzeros _ hpos (Nat.sub_le ..), hits_left_interval hpos (Nat.sub_le ..) R hzeros⟩
  obtain ⟨H, hH, ht⟩ := separate_shifted he.shift hr' hs'
    (shift_nonempty r h hnr) (shift_nonempty s b hns) hcut
  have hR := preserves_shift_iff H r (h : ZMod p)
  have hS := preserves_shift_iff H s (b : ZMod p)
  exact ⟨H, hH, ht.imp (fun ⟨h₁, h₂⟩ ↦ ⟨hR.mp h₁, fun h ↦ h₂ (hS.mpr h)⟩)
    (fun ⟨h₁, h₂⟩ ↦ ⟨hS.mp h₁, fun h ↦ h₂ (hR.mpr h)⟩)⟩

/-- Cyclic-group separation (`lem:translation`) from the leading equation, negative reflections,
and the two initial zero intervals. A nontrivial subgroup preserves exactly one list. -/
theorem cyclic_translation_separation {p : ℕ} [NeZero p] [CharZero K] {w h b : ℕ}
    {r s : ZMod p → K} (he : LeadingEquation r s h b)
    (hr : ∀ i, r ((w : ZMod p) + h - i) = -r i)
    (hs : ∀ i, s ((w : ZMod p) + b - i) = -s i)
    (hnr : (Function.support r).Nonempty) (hns : (Function.support s).Nonempty)
    (hzr : ∀ i : ℕ, i < h → r i = 0) (hzs : ∀ i : ℕ, i < b → s i = 0) :
    ∃ H : AddSubgroup (ZMod p), H ≠ ⊥ ∧
      ((Preserves H r ∧ ¬ Preserves H s) ∨ (Preserves H s ∧ ¬ Preserves H r)) := by
  by_cases hb : b ≤ h
  · exact separate_leading_ordered hb he hr hs hnr hns hzr
  · have he' : LeadingEquation s r b h := fun i j ↦ by linear_combination he i j
    obtain ⟨H, hH, hsep⟩ := separate_leading_ordered (by omega : h ≤ b) he' hs hr hns hnr hzs
    exact ⟨H, hH, hsep.symm⟩

end CyclicSigns
end SkewRestorationTensor
