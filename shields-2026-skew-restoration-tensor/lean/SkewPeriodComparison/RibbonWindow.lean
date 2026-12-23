-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/RibbonWindow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/RibbonWindow.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/RibbonWindow.lean (dependency closure of the cell admission)
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.LinearCombination

/-!
# The two-window sum

Formalizes `shields-2026-skew-period-comparison.tex`, «Complete two-window ribbon recognition»
(`sec:recovered-recognition`, `lem:oo-window-construction`, `eq:oo-window-sum`).
Defines the top-normalized ribbon polynomial `P_n(S)` and the window sum `F₀`, regroups `F₀` by
the retained cut subset, and proves the sufficiency identities of all three rows of the table:
`F₀ = (NQ + (1-U-V)θ) P_N(A)` when `A = C`, and the one- and two-minimal-end formulas for
`F` when `A = C ∖ {a}`, respectively `A ∖ {m} = C ∖ {a}`.  The positivity of `D₀`, the
integrality criterion (necessity), the realization by actual ribbons, and the applicability
clause through the outside determinant `eq:oo-outside` are not covered.

Sorry-free.
-/

namespace SkewPeriodComparison

open Finset

variable {R : Type*} [CommRing R]

/-- The complete homogeneous generator `h_k`: `h_0 = 1`, `h_k = X k` for `k > 0`, and `h_k = 0`
for `k < 0`. -/
noncomputable def hh (k : ℤ) : MvPolynomial ℕ R :=
  if k < 0 then 0 else if k = 0 then 1 else MvPolynomial.X k.toNat

@[simp] theorem hh_zero : hh (R := R) 0 = 1 := by simp [hh]

/-- The consecutive pairs `x < y` of a finite set of naturals. -/
def consecPairs (K : Finset ℕ) : Finset (ℕ × ℕ) :=
  (K ×ˢ K).filter fun p => p.1 < p.2 ∧ ∀ x ∈ K, ¬(p.1 < x ∧ x < p.2)

/-- The product of `h_{y-x}` over the consecutive pairs `x < y` of `K`. -/
noncomputable def chainProd (K : Finset ℕ) : MvPolynomial ℕ R :=
  ∏ p ∈ consecPairs K, hh ((p.2 : ℤ) - p.1)

/-- The top-normalized ribbon polynomial `P_n(S)` of a ribbon of size `n` with cut set `S`. -/
noncomputable def ribbonPoly (n : ℕ) (S : Finset ℕ) : MvPolynomial ℕ R :=
  ∑ T ∈ S.powerset, (-1) ^ #T * chainProd (insert 0 (insert n T))

/-- The left endpoints `{0} ∪ A ∪ {N : U}` of the window sum. -/
def leftSet (N : ℕ) (A : Finset ℕ) (U : Bool) : Finset ℕ :=
  insert 0 A ∪ if U then {N} else ∅

/-- The right endpoints `C ∪ {N} ∪ {0 : V}` of the window sum. -/
def rightSet (N : ℕ) (C : Finset ℕ) (V : Bool) : Finset ℕ :=
  insert N C ∪ if V then {0} else ∅

theorem mem_leftSet {N l : ℕ} {A : Finset ℕ} {U : Bool} :
    l ∈ leftSet N A U ↔ l = 0 ∨ l ∈ A ∨ (U = true ∧ l = N) := by
  cases U <;> simp [leftSet]; tauto

theorem mem_rightSet {N z : ℕ} {C : Finset ℕ} {V : Bool} :
    z ∈ rightSet N C V ↔ z = N ∨ z ∈ C ∨ (V = true ∧ z = 0) := by
  cases V <;> simp [rightSet]; tauto

/-- The window sum `F₀` of `eq:oo-window-sum`. -/
noncomputable def windowSum (Q θ : R) (N : ℕ) (A C : Finset ℕ) (U V : Bool) :
    MvPolynomial ℕ R :=
  ∑ l ∈ leftSet N A U, ∑ z ∈ rightSet N C V,
    if l ≤ z then
      (-1) ^ ((if 0 < l then 1 else 0) + (if z < N then 1 else 0)) *
        MvPolynomial.C (Q * ((z - l : ℕ) : R) + θ) * hh ((z : ℤ) - l) *
        ribbonPoly l (A ∩ Ioo 0 l) * ribbonPoly (N - z) ((C ∩ Ioo z N).image (· - z))
    else 0

/-! ### Consecutive pairs -/

theorem consecPairs_insert_top {K : Finset ℕ} {t y : ℕ} (ht : t ∈ K) (hK : ∀ x ∈ K, x ≤ t)
    (hty : t < y) : consecPairs (insert y K) = insert (t, y) (consecPairs K) := by
  ext ⟨u, v⟩
  simp only [consecPairs, mem_filter, mem_product, mem_insert, Prod.mk.injEq, forall_eq_or_imp]
  grind

theorem consecPairs_singleton (a : ℕ) : consecPairs {a} = ∅ := by
  ext ⟨u, v⟩; simp [consecPairs]; omega

/-- Cutting a chain at one of its members. -/
theorem chainProd_split {K : Finset ℕ} {s : ℕ} (hs : s ∈ K) :
    chainProd (R := R) K = chainProd (K.filter (· ≤ s)) * chainProd (K.filter (s ≤ ·)) := by
  have h : consecPairs K = consecPairs (K.filter (· ≤ s)) ∪ consecPairs (K.filter (s ≤ ·)) := by
    ext ⟨u, v⟩
    simp only [consecPairs, mem_filter, mem_product, mem_union]
    grind
  have hd : Disjoint (consecPairs (K.filter (· ≤ s))) (consecPairs (K.filter (s ≤ ·))) := by
    rw [disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    simp only [consecPairs, mem_filter, mem_product] at h1 h2
    omega
  rw [chainProd, h, prod_union hd]
  rfl

theorem chainProd_pair {l z : ℕ} (h : l ≤ z) : chainProd (R := R) {l, z} = hh ((z : ℤ) - l) := by
  rcases h.lt_or_eq with h | rfl
  · have : consecPairs {l, z} = {(l, z)} := by
      ext ⟨u, v⟩; simp only [consecPairs, mem_filter, mem_product, mem_insert, mem_singleton,
        Prod.mk.injEq, forall_eq_or_imp, forall_eq]; omega
    simp [chainProd, this]
  · simp [chainProd, consecPairs_singleton]

/-- A chain is unchanged by a translation to the left. -/
theorem chainProd_image_sub {K : Finset ℕ} {z : ℕ} (hK : ∀ x ∈ K, z ≤ x) :
    chainProd (R := R) (K.image (· - z)) = chainProd K := by
  have h : consecPairs (K.image (· - z)) =
      (consecPairs K).image (fun p => (p.1 - z, p.2 - z)) := by
    ext ⟨u, v⟩
    simp only [consecPairs, mem_filter, mem_product, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, hxy, hb⟩
      refine ⟨(x, y), ⟨⟨hx, hy⟩, ?_, ?_⟩, rfl, rfl⟩
      · have := hK x hx; have := hK y hy; simp only; omega
      · intro w hw hxw
        have := hK x hx; have := hK y hy; have := hK w hw
        exact hb _ ⟨w, hw, rfl⟩ (by simp only at hxw ⊢; omega)
    · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hxy, hb⟩, rfl, rfl⟩
      have := hK x hx; have := hK y hy
      refine ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, by simp only at hxy ⊢; omega, ?_⟩
      rintro _ ⟨w, hw, rfl⟩ hw'
      have := hK w hw
      exact hb w hw (by simp only at hw' ⊢; omega)
  rw [chainProd, h, prod_image, chainProd]
  · refine prod_congr rfl fun p hp => ?_
    simp only [consecPairs, mem_filter, mem_product] at hp
    have := hK _ hp.1.1; have := hK _ hp.1.2
    congr 1; omega
  · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' he
    simp only [coe_filter, consecPairs, mem_product, Set.mem_ofPred_eq, Prod.mk.injEq] at hp hp' he
    have := hK _ hp.1.1; have := hK _ hp.1.2; have := hK _ hp'.1.1; have := hK _ hp'.1.2
    simp only [Prod.mk.injEq]; omega

/-- The block weights telescope over the consecutive pairs of a chain from `a` to `b`. -/
theorem sum_consecPairs (Q θ : R) {K : Finset ℕ} {a b : ℕ} (ha : a ∈ K) (hb : b ∈ K)
    (hK : ∀ x ∈ K, a ≤ x ∧ x ≤ b) :
    ∑ p ∈ consecPairs K, (Q * ((p.2 - p.1 : ℕ) : R) + θ) + θ =
      Q * ((b - a : ℕ) : R) + θ * #K := by
  induction K using Finset.induction_on_max generalizing a b with
  | empty => simp at ha
  | insert y s hy ih =>
    have hby : b = y := by
      rcases mem_insert.1 hb with h | h
      · exact h
      · have := hy b h; have := (hK y (mem_insert_self _ _)).2; omega
    subst hby
    have hys : b ∉ s := fun h => lt_irrefl _ (hy b h)
    rcases s.eq_empty_or_nonempty with rfl | hne
    · have : a = b := by simpa using ha
      subst this; simp [consecPairs_singleton]
    · set t := s.max' hne
      have ht : t ∈ s := max'_mem s hne
      have hts : ∀ x ∈ s, x ≤ t := fun x hx => le_max' s x hx
      have htb : t < b := hy t ht
      have has : a ∈ s := by
        rcases mem_insert.1 ha with h | h
        · have := (hK t (mem_insert_of_mem ht)).1; omega
        · exact h
      have hnot : (t, b) ∉ consecPairs s := by
        simp only [consecPairs, mem_filter, mem_product]; tauto
      rw [consecPairs_insert_top ht hts htb, sum_insert hnot, add_assoc,
        ih has ht (fun x hx => ⟨(hK x (mem_insert_of_mem hx)).1, hts x hx⟩),
        card_insert_of_notMem hys]
      have := (hK t (mem_insert_of_mem ht)).1
      push_cast [Nat.cast_sub htb.le, Nat.cast_sub this, Nat.cast_sub (this.trans htb.le)]
      ring

/-! ### Regrouping by the retained cut subset -/

/-- The cuts contributed by the chosen block `[l, z]` itself. -/
def midSet (N l z : ℕ) : Finset ℕ := ({l, z} : Finset ℕ).filter (fun x => 0 < x ∧ x < N)

/-- `B` is a retained cut set compatible with the chosen block `[l, z]`: its cuts left of the
block lie in `A`, those right of it lie in `C`, none lies strictly inside it, and the block's
endpoints are retained when they are interior. -/
def Adm (N : ℕ) (A C : Finset ℕ) (l z : ℕ) (B : Finset ℕ) : Prop :=
  (∀ x ∈ B, x < l → x ∈ A) ∧ (∀ x ∈ B, z < x → x ∈ C) ∧
    (∀ x ∈ B, l ≤ x → x ≤ z → x = l ∨ x = z) ∧ (0 < l → l < N → l ∈ B) ∧
    (0 < z → z < N → z ∈ B)

instance (N : ℕ) (A C : Finset ℕ) (l z : ℕ) : DecidablePred (Adm N A C l z) := fun _ => by
  unfold Adm; infer_instance

/-- Weight of a block `[l, z]` in the regrouped sum; a zero-length block carries `-θ`. -/
def blockWeight (Q θ : R) (l z : ℕ) : R := if l = z then -θ else Q * ((z - l : ℕ) : R) + θ

theorem sum_reindex {M : Type*} [AddCommMonoid M] {N : ℕ} {A C : Finset ℕ}
    (hA : A ⊆ Ioo 0 N) (hC : C ⊆ Ioo 0 N) {l z : ℕ} (hlz : l ≤ z)
    (hlA : 0 < l → l < N → l ∈ A) (hzC : 0 < z → z < N → z ∈ C)
    (h : Finset ℕ → M) :
    ∑ T₁ ∈ (A ∩ Ioo 0 l).powerset, ∑ T₂ ∈ (C ∩ Ioo z N).powerset,
        h (T₁ ∪ T₂ ∪ midSet N l z) =
      ∑ B ∈ (A ∪ C).powerset.filter (Adm N A C l z), h B := by
  rw [← sum_product']
  simp only [subset_iff, mem_Ioo] at hA hC
  refine sum_nbij' (fun p => p.1 ∪ p.2 ∪ midSet N l z)
    (fun B => (B.filter (· < l), B.filter (z < ·))) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨T₁, T₂⟩ hp
    simp only [mem_product, mem_powerset, subset_iff, mem_inter, mem_Ioo] at hp
    simp only [Adm, midSet, mem_filter, mem_powerset, subset_iff, mem_union, mem_insert,
      mem_singleton]
    grind
  · intro B hB
    simp only [mem_filter, mem_powerset, Adm, subset_iff, mem_union] at hB
    simp only [mem_product, mem_powerset, subset_iff, mem_filter, mem_inter, mem_Ioo]
    grind
  · rintro ⟨T₁, T₂⟩ hp
    simp only [mem_product, mem_powerset, subset_iff, mem_inter, mem_Ioo] at hp
    simp only [Prod.mk.injEq]
    constructor <;> ext x <;> simp only [midSet, mem_filter, mem_union, mem_insert,
      mem_singleton] <;> grind
  · intro B hB
    simp only [mem_filter, mem_powerset, Adm, subset_iff, mem_union] at hB
    ext x
    simp only [midSet, mem_filter, mem_union, mem_insert, mem_singleton]
    grind


/-- The right ribbon factor, with its cuts translated back to `(z, N)`. -/
theorem ribbonPoly_shift {N z : ℕ} {C : Finset ℕ} (hzN : z ≤ N) :
    ribbonPoly (R := R) (N - z) ((C ∩ Ioo z N).image (· - z)) =
      ∑ T ∈ (C ∩ Ioo z N).powerset, (-1) ^ #T * chainProd (insert z (insert N T)) := by
  have hinj : Set.InjOn (· - z) (C ∩ Ioo z N : Finset ℕ) := by
    intro x hx y hy hxy
    simp only [coe_inter, coe_Ioo, Set.mem_inter_iff, Set.mem_Ioo] at hx hy
    simp only at hxy; omega
  rw [ribbonPoly, powerset_image, sum_image (image_injOn_powerset_of_injOn hinj)]
  refine sum_congr rfl fun T hT => ?_
  have hTz : ∀ x ∈ T, z < x := fun x hx => (mem_Ioo.1 (mem_inter.1 (mem_powerset.1 hT hx)).2).1
  rw [card_image_of_injOn (hinj.mono (coe_subset.2 (mem_powerset.1 hT)))]
  congr 1
  have : insert 0 (insert (N - z) (T.image (· - z))) = (insert z (insert N T)).image (· - z) := by
    rw [image_insert, image_insert, Nat.sub_self]
  rw [this, chainProd_image_sub]
  intro x hx
  simp only [mem_insert] at hx
  rcases hx with rfl | rfl | hx
  · exact le_rfl
  · exact hzN
  · exact (hTz x hx).le

theorem sign_weight (Q θ : R) {N l z : ℕ} (hN : 0 < N) (hlz : l ≤ z) (hzN : z ≤ N) :
    (-1 : R) ^ ((if 0 < l then 1 else 0) + (if z < N then 1 else 0)) *
        (Q * ((z - l : ℕ) : R) + θ) =
      (-1 : R) ^ #(midSet N l z) * blockWeight Q θ l z := by
  have hmid : midSet N l z =
      (if 0 < l ∧ l < N then {l} else ∅) ∪ (if 0 < z ∧ z < N ∧ l ≠ z then {z} else ∅) := by
    ext x; simp only [midSet, mem_filter, mem_insert, mem_singleton, mem_union]
    split_ifs <;> simp <;> omega
  rw [hmid]
  rcases hlz.lt_or_eq with h | h
  · have hne : l ≠ z := h.ne
    by_cases hl : 0 < l <;> by_cases hz : z < N <;>
      simp [blockWeight, hne, hl, hz, show 0 < z by omega, show l < N by omega]
  · subst h
    by_cases hl : 0 < l <;> by_cases hz : l < N <;> simp [blockWeight, hl, hz]; omega

/-- One term of the window sum, after expanding both ribbon factors, is the signed chain of the
merged retained cut set. -/
theorem term_merge (Q θ : R) {N l z : ℕ} {T₁ T₂ : Finset ℕ} (hN : 0 < N) (hlz : l ≤ z)
    (hzN : z ≤ N) (hT₁ : T₁ ⊆ Ioo 0 l) (hT₂ : T₂ ⊆ Ioo z N) :
    (-1) ^ ((if 0 < l then 1 else 0) + (if z < N then 1 else 0)) *
        MvPolynomial.C (Q * ((z - l : ℕ) : R) + θ) * hh ((z : ℤ) - l) *
        ((-1) ^ #T₁ * chainProd (insert 0 (insert l T₁))) *
        ((-1) ^ #T₂ * chainProd (insert z (insert N T₂))) =
      (-1) ^ #(T₁ ∪ T₂ ∪ midSet N l z) * MvPolynomial.C (blockWeight Q θ l z) *
        chainProd (insert 0 (insert N (T₁ ∪ T₂ ∪ midSet N l z))) := by
  simp only [subset_iff, mem_Ioo] at hT₁ hT₂
  set K := insert 0 (insert N (T₁ ∪ T₂ ∪ midSet N l z))
  have hlK : l ∈ K := by
    simp only [K, midSet, mem_insert, mem_union, mem_filter, mem_singleton]; grind
  have hzK : z ∈ K.filter (l ≤ ·) := by
    simp only [K, midSet, mem_filter, mem_insert, mem_union, mem_singleton]; grind
  have h1 : K.filter (· ≤ l) = insert 0 (insert l T₁) := by
    ext x; simp only [K, midSet, mem_filter, mem_insert, mem_union, mem_singleton]; grind
  have h2 : (K.filter (l ≤ ·)).filter (· ≤ z) = {l, z} := by
    ext x; simp only [K, midSet, mem_filter, mem_insert, mem_union, mem_singleton]; grind
  have h3 : (K.filter (l ≤ ·)).filter (z ≤ ·) = insert z (insert N T₂) := by
    ext x; simp only [K, midSet, mem_filter, mem_insert, mem_union, mem_singleton]; grind
  have hchain : chainProd (R := R) K = chainProd (insert 0 (insert l T₁)) *
      hh ((z : ℤ) - l) * chainProd (insert z (insert N T₂)) := by
    rw [chainProd_split hlK, chainProd_split hzK, h1, h2, h3, chainProd_pair hlz, mul_assoc]
  have hd₁ : Disjoint T₁ T₂ := by
    rw [disjoint_left]; intro x h1 h2; have := hT₁ h1; have := hT₂ h2; omega
  have hd₂ : Disjoint (T₁ ∪ T₂) (midSet N l z) := by
    rw [disjoint_left]; intro x hx hm
    simp only [midSet, mem_filter, mem_insert, mem_singleton] at hm
    rcases mem_union.1 hx with h | h
    · have := hT₁ h; omega
    · have := hT₂ h; omega
  have hcard : #(T₁ ∪ T₂ ∪ midSet N l z) = #T₁ + #T₂ + #(midSet N l z) := by
    rw [card_union_of_disjoint hd₂, card_union_of_disjoint hd₁]
  have key := congrArg (MvPolynomial.C (σ := ℕ)) (sign_weight Q θ hN hlz hzN)
  simp only [map_mul, map_pow, map_neg, map_one] at key
  rw [hchain, hcard]
  linear_combination ((-1) ^ #T₁ * (-1) ^ #T₂ * hh ((z : ℤ) - l) *
    chainProd (insert 0 (insert l T₁)) * chainProd (R := R) (insert z (insert N T₂))) * key

/-- The total block weight attached to a retained cut set `B`. -/
def retainedCoeff (Q θ : R) (N : ℕ) (A C : Finset ℕ) (U V : Bool) (B : Finset ℕ) : R :=
  ∑ l ∈ leftSet N A U, ∑ z ∈ rightSet N C V,
    if l ≤ z ∧ Adm N A C l z B then blockWeight Q θ l z else 0

/-- `eq:oo-window-sum` regrouped by the retained cut subset `B`. -/
theorem windowSum_eq_sum_retained (Q θ : R) {N : ℕ} (hN : 0 < N) {A C : Finset ℕ}
    (hA : A ⊆ Ioo 0 N) (hC : C ⊆ Ioo 0 N) (U V : Bool) :
    windowSum Q θ N A C U V =
      ∑ B ∈ (A ∪ C).powerset, (-1) ^ #B * MvPolynomial.C (retainedCoeff Q θ N A C U V B) *
        chainProd (insert 0 (insert N B)) := by
  have hterm : ∀ l ∈ leftSet N A U, ∀ z ∈ rightSet N C V,
      (if l ≤ z then
        (-1) ^ ((if 0 < l then 1 else 0) + (if z < N then 1 else 0)) *
          MvPolynomial.C (Q * ((z - l : ℕ) : R) + θ) * hh ((z : ℤ) - l) *
          ribbonPoly l (A ∩ Ioo 0 l) * ribbonPoly (N - z) ((C ∩ Ioo z N).image (· - z))
        else 0) =
      ∑ B ∈ (A ∪ C).powerset, if l ≤ z ∧ Adm N A C l z B then
        (-1) ^ #B * MvPolynomial.C (blockWeight Q θ l z) * chainProd (insert 0 (insert N B))
        else 0 := by
    intro l hl z hz
    by_cases hlz : l ≤ z
    · simp only [hlz, ↓reduceIte]
      have hzN : z ≤ N := by
        rcases mem_rightSet.1 hz with rfl | h | ⟨_, rfl⟩
        · exact le_rfl
        · exact (mem_Ioo.1 (hC h)).2.le
        · exact hN.le
      have hlA : 0 < l → l < N → l ∈ A := by
        intro h1 h2
        rcases mem_leftSet.1 hl with rfl | h | ⟨_, rfl⟩
        · omega
        · exact h
        · omega
      have hzC : 0 < z → z < N → z ∈ C := by
        intro h1 h2
        rcases mem_rightSet.1 hz with rfl | h | ⟨_, rfl⟩
        · omega
        · exact h
        · omega
      simp only [true_and]
      rw [← sum_filter, ← sum_reindex hA hC hlz hlA hzC, ribbonPoly, ribbonPoly_shift hzN,
        mul_assoc, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun T₁ hT₁ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun T₂ hT₂ => ?_
      rw [← term_merge Q θ hN hlz hzN ((mem_powerset.1 hT₁).trans inter_subset_right)
        ((mem_powerset.1 hT₂).trans inter_subset_right)]
      ring
    · simp [hlz]
  rw [windowSum, sum_congr rfl fun l hl => sum_congr rfl fun z hz => hterm l hl z hz,
    sum_congr rfl fun l _ => sum_comm, sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [retainedCoeff, map_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [map_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun z _ => ?_
  split_ifs <;> simp

/-! ### The weight of a retained cut set -/

/-- The weight of a retained cut set `B` ⊆ `A ∪ C`.  Let `σ` be the least cut of `B` outside
`A` (or `N`) and `τ` the largest cut of `B` outside `C` (or `0`).  The positive blocks are the
consecutive blocks of `B` inside `[τ, σ]` and telescope to `(σ - τ)Q + (|B ∩ (τ,σ)| + 1)θ`; the
zero-length blocks are the cuts of `B` inside `(τ, σ)`, together with `N` when `U` and `σ = N`
and `0` when `V` and `τ = 0`. -/
theorem retainedCoeff_eq (Q θ : R) {N : ℕ} (hN : 0 < N) {A C B : Finset ℕ}
    (hA : A ⊆ Ioo 0 N) (hC : C ⊆ Ioo 0 N) (hB : B ⊆ A ∪ C) (U V : Bool) {σ τ : ℕ}
    (hσ : σ = N ∨ (σ ∈ B ∧ σ ∉ A)) (hσmin : ∀ x ∈ B, x ∉ A → σ ≤ x)
    (hτ : τ = 0 ∨ (τ ∈ B ∧ τ ∉ C)) (hτmax : ∀ x ∈ B, x ∉ C → x ≤ τ) :
    retainedCoeff Q θ N A C U V B =
      if τ < σ then
        ((σ - τ : ℕ) : R) * Q +
          (1 - (if U = true ∧ σ = N then 1 else 0) - (if V = true ∧ τ = 0 then 1 else 0)) * θ
      else 0 := by
  simp only [subset_iff, mem_Ioo, mem_union] at hA hC hB
  have hBI : ∀ x ∈ B, 0 < x ∧ x < N := fun x hx =>
    (hB hx).elim (fun h => hA h) (fun h => hC h)
  have hσN : σ ≤ N := by
    rcases hσ with rfl | ⟨h, -⟩
    · exact le_rfl
    · exact (hBI σ h).2.le
  have hσ0 : 0 < σ := by
    rcases hσ with rfl | ⟨h, -⟩
    · exact hN
    · exact (hBI σ h).1
  have hτN : τ < N := by
    rcases hτ with rfl | ⟨h, -⟩
    · exact hN
    · exact (hBI τ h).2
  set K := insert 0 (insert N B)
  set K' := K.filter (fun x => τ ≤ x ∧ x ≤ σ)
  set Bf := B.filter (fun x => τ < x ∧ x < σ)
  set SU : Finset ℕ := if U = true ∧ σ = N then {N} else ∅
  set SV : Finset ℕ := if V = true ∧ τ = 0 then {0} else ∅
  have hsplit : ∀ l z : ℕ, (if l ≤ z ∧ Adm N A C l z B then blockWeight Q θ l z else 0) =
      (if l < z ∧ Adm N A C l z B then Q * ((z - l : ℕ) : R) + θ else 0) +
        (if l = z ∧ Adm N A C l l B then -θ else 0) := by
    intro l z
    by_cases h : l = z
    · subst h; simp [blockWeight]
    · by_cases h' : l < z
      · simp [blockWeight, h, h', h'.le]
      · simp [h, h', show ¬l ≤ z by omega]
  rw [retainedCoeff]
  simp only [hsplit, sum_add_distrib]
  -- positive blocks: the consecutive blocks of `B` inside `[τ, σ]`
  have hpos : ∑ l ∈ leftSet N A U, ∑ z ∈ rightSet N C V,
      (if l < z ∧ Adm N A C l z B then Q * ((z - l : ℕ) : R) + θ else 0) =
      ∑ p ∈ consecPairs K', (Q * ((p.2 - p.1 : ℕ) : R) + θ) := by
    rw [← sum_product' (f := fun l z =>
      if l < z ∧ Adm N A C l z B then Q * ((z - l : ℕ) : R) + θ else 0), ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext ⟨u, v⟩
    rw [mem_filter, mem_product, mem_leftSet, mem_rightSet]
    simp only [K', K, consecPairs, Adm, mem_filter, mem_product, mem_insert]
    have hvN : ∀ v, (v = N ∨ v ∈ C ∨ V = true ∧ v = 0) → v ≤ N := by
      rintro v (rfl | hv | ⟨-, rfl⟩)
      · exact le_rfl
      · exact (hC hv).2.le
      · exact Nat.zero_le _
    constructor
    · rintro ⟨⟨hu, hv⟩, huv, hlo, hhi, hmid, hu', hv'⟩
      have hvN' := hvN v hv
      have huK : u = 0 ∨ u = N ∨ u ∈ B := by
        rcases hu with rfl | hu | ⟨-, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (hu' (hA hu).1 (hA hu).2))
        · omega
      have hvK : v = 0 ∨ v = N ∨ v ∈ B := by
        rcases hv with rfl | hv | ⟨-, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (hv' (hC hv).1 (hC hv).2))
        · omega
      have hτu : τ ≤ u := by
        rcases hτ with rfl | ⟨hτB, hτC⟩
        · exact Nat.zero_le _
        · by_contra hlt
          push Not at hlt
          rcases lt_trichotomy τ v with h | rfl | h
          · rcases hmid τ hτB hlt.le h.le with h' | h' <;> omega
          · rcases hv with rfl | hv | ⟨-, rfl⟩
            · omega
            · exact hτC hv
            · omega
          · exact hτC (hhi τ hτB h)
      have hvσ : v ≤ σ := by
        rcases hσ with rfl | ⟨hσB, hσA⟩
        · exact hvN'
        · by_contra hlt
          push Not at hlt
          rcases lt_trichotomy σ u with h | rfl | h
          · exact hσA (hlo σ hσB h)
          · rcases hu with rfl | hu | ⟨-, rfl⟩
            · omega
            · exact hσA hu
            · omega
          · rcases hmid σ hσB h.le hlt.le with h' | h' <;> omega
      refine ⟨⟨⟨huK, hτu, by omega⟩, hvK, by omega, hvσ⟩, huv, ?_⟩
      rintro x ⟨hx, -, -⟩ ⟨h1, h2⟩
      rcases hx with rfl | rfl | hx
      · omega
      · omega
      · rcases hmid x hx h1.le h2.le with h' | h' <;> omega
    · rintro ⟨⟨⟨huK, hτu, huσ⟩, hvK, hτv, hvσ⟩, huv, hgap⟩
      have huA : u ∈ B → u ∈ A := fun hu => by
        by_contra h; have := hσmin u hu h; omega
      have hvC : v ∈ B → v ∈ C := fun hv => by
        by_contra h; have := hτmax v hv h; omega
      refine ⟨⟨?_, ?_⟩, huv, ?_, ?_, ?_, ?_, ?_⟩
      · rcases huK with h | h | h
        · exact Or.inl h
        · omega
        · exact Or.inr (Or.inl (huA h))
      · rcases hvK with h | h | h
        · omega
        · exact Or.inl h
        · exact Or.inr (Or.inl (hvC h))
      · intro x hx hxu
        by_contra h; have := hσmin x hx h; omega
      · intro x hx hxv
        by_contra h; have := hτmax x hx h; omega
      · intro x hx h1 h2
        by_contra h
        push Not at h
        exact hgap x ⟨Or.inr (Or.inr hx), by omega, by omega⟩ ⟨by omega, by omega⟩
      · intro h1 h2
        rcases huK with h | h | h
        · omega
        · omega
        · exact h
      · intro h1 h2
        rcases hvK with h | h | h
        · omega
        · omega
        · exact h
  -- zero-length blocks: the cuts of `B` inside `(τ, σ)` and the admissible exterior ends
  have hzero : ∑ l ∈ leftSet N A U, ∑ z ∈ rightSet N C V,
      (if l = z ∧ Adm N A C l l B then -θ else 0) = -θ * (#Bf + #SU + #SV) := by
    have hfil : (leftSet N A U).filter (fun l => l ∈ rightSet N C V ∧ Adm N A C l l B) =
        Bf ∪ SU ∪ SV := by
      ext x
      simp only [Adm, Bf, SU, SV, mem_filter, mem_leftSet, mem_rightSet, mem_union]
      have hSU : x ∈ SU ↔ U = true ∧ σ = N ∧ x = N := by
        simp only [SU]; split_ifs with h <;> simp [h]; tauto
      have hSV : x ∈ SV ↔ V = true ∧ τ = 0 ∧ x = 0 := by
        simp only [SV]; split_ifs with h <;> simp [h]; tauto
      rw [hSU, hSV]
      constructor
      · rintro ⟨hl, hr, hlo, hhi, -, hx, -⟩
        rcases Nat.eq_zero_or_pos x with rfl | hx0
        · right
          rcases hr with h | h | h
          · omega
          · exact absurd (hC h).1 (lt_irrefl 0)
          · refine ⟨h.1, ?_, rfl⟩
            rcases hτ with h' | ⟨hτB, hτC⟩
            · exact h'
            · exact absurd (hhi τ hτB (hBI τ hτB).1) hτC
        · rcases (show x < N ∨ x = N by
              rcases hl with h | h | h
              · omega
              · exact Or.inl (hA h).2
              · exact Or.inr h.2) with hxN | rfl
          · have hxB := hx hx0 hxN
            have hxA : x ∈ A := by
              rcases hl with h | h | h
              · omega
              · exact h
              · omega
            have hxC : x ∈ C := by
              rcases hr with h | h | h
              · omega
              · exact h
              · omega
            refine Or.inl (Or.inl ⟨hxB, ?_, ?_⟩)
            · rcases hτ with h' | ⟨hτB, hτC⟩
              · omega
              · rcases lt_trichotomy τ x with h | rfl | h
                · exact h
                · exact absurd hxC hτC
                · exact absurd (hhi τ hτB h) hτC
            · rcases hσ with h' | ⟨hσB, hσA⟩
              · omega
              · rcases lt_trichotomy x σ with h | rfl | h
                · exact h
                · exact absurd hxA hσA
                · exact absurd (hlo σ hσB h) hσA
          · refine Or.inl (Or.inr ⟨?_, ?_, rfl⟩)
            · rcases hl with h | h | h
              · omega
              · exact absurd (hA h).2 (lt_irrefl _)
              · exact h.1
            · rcases hσ with h' | ⟨hσB, hσA⟩
              · exact h'
              · exact absurd (hlo σ hσB (hBI σ hσB).2) hσA
      · rintro ((⟨hxB, hτx, hxσ⟩ | ⟨hU, hσN', rfl⟩) | ⟨hV, hτ0, rfl⟩)
        · have hxA : x ∈ A := by by_contra h; have := hσmin x hxB h; omega
          have hxC : x ∈ C := by by_contra h; have := hτmax x hxB h; omega
          refine ⟨Or.inr (Or.inl hxA), Or.inr (Or.inl hxC), ?_, ?_, fun y _ h1 h2 => Or.inl
            (le_antisymm h2 h1), fun _ _ => hxB, fun _ _ => hxB⟩
          · intro y hy hyx; by_contra h; have := hσmin y hy h; omega
          · intro y hy hyx; by_contra h; have := hτmax y hy h; omega
        · refine ⟨Or.inr (Or.inr ⟨hU, rfl⟩), Or.inl rfl, ?_, ?_, fun y _ h1 h2 => Or.inl
            (le_antisymm h2 h1), fun _ h => absurd h (lt_irrefl _),
            fun _ h => absurd h (lt_irrefl _)⟩
          · intro y hy hyx; by_contra h; have := hσmin y hy h; omega
          · intro y hy hyx; have := hBI y hy; omega
        · refine ⟨Or.inl rfl, Or.inr (Or.inr ⟨hV, rfl⟩), ?_, ?_, fun y _ h1 h2 => Or.inl
            (le_antisymm h2 h1), fun h => absurd h (lt_irrefl _),
            fun h => absurd h (lt_irrefl _)⟩
          · intro y hy hyx; omega
          · intro y hy hyx; by_contra h; have := hτmax y hy h; omega
    have hd₁ : Disjoint Bf SU := by
      rw [disjoint_left]; intro x hx hx'
      simp only [Bf, SU, mem_filter] at hx hx'
      split_ifs at hx' <;> simp at hx'; have := hBI x hx.1; omega
    have hd₂ : Disjoint (Bf ∪ SU) SV := by
      rw [disjoint_left]; intro x hx hx'
      simp only [Bf, SU, SV, mem_filter, mem_union] at hx hx'
      split_ifs at hx hx' <;> simp at hx hx' <;> omega
    simp_rw [ite_and, sum_ite_eq, ← ite_and]
    rw [← sum_filter, hfil, sum_const, card_union_of_disjoint hd₂, card_union_of_disjoint hd₁,
      nsmul_eq_mul]
    push_cast; ring
  rw [hpos, hzero]
  have hτK : τ ∈ K := by
    rcases hτ with rfl | ⟨h, -⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_of_mem h)
  have hσK : σ ∈ K := by
    rcases hσ with rfl | ⟨h, -⟩
    · exact mem_insert_of_mem (mem_insert_self _ _)
    · exact mem_insert_of_mem (mem_insert_of_mem h)
  have hSU : (#SU : R) = if U = true ∧ σ = N then 1 else 0 := by
    simp only [SU]; split_ifs <;> simp
  have hSV : (#SV : R) = if V = true ∧ τ = 0 then 1 else 0 := by
    simp only [SV]; split_ifs <;> simp
  by_cases hτσ : τ < σ
  · simp only [hτσ, ↓reduceIte]
    have htel := sum_consecPairs Q θ (K := K') (mem_filter.2 ⟨hτK, le_rfl, hτσ.le⟩)
      (mem_filter.2 ⟨hσK, hτσ.le, le_rfl⟩) (fun x hx => (mem_filter.1 hx).2)
    have hK' : K' = insert τ (insert σ Bf) := by
      ext x
      simp only [K', K, Bf, mem_filter, mem_insert]
      constructor
      · rintro ⟨hx, h1, h2⟩
        rcases eq_or_lt_of_le h1 with rfl | h1
        · exact Or.inl rfl
        rcases eq_or_lt_of_le h2 with rfl | h2
        · exact Or.inr (Or.inl rfl)
        rcases hx with rfl | rfl | hx
        · omega
        · omega
        · exact Or.inr (Or.inr ⟨hx, h1, h2⟩)
      · rintro (rfl | rfl | ⟨hx, h1, h2⟩)
        · exact ⟨mem_insert.1 hτK |>.imp id (mem_insert.1), le_rfl, hτσ.le⟩
        · exact ⟨mem_insert.1 hσK |>.imp id (mem_insert.1), hτσ.le, le_rfl⟩
        · exact ⟨Or.inr (Or.inr hx), h1.le, h2.le⟩
    have hcard : #K' = #Bf + 2 := by
      rw [hK', card_insert_of_notMem, card_insert_of_notMem]
      · simp [Bf]
      · simp only [mem_insert, Bf, mem_filter, not_or]; omega
    rw [hcard] at htel
    rw [hSU, hSV]
    push_cast at htel
    linear_combination htel
  · have hBf : Bf = ∅ := by
      ext x; simp only [Bf, mem_filter]; simp; omega
    have hcp : consecPairs K' = ∅ := by
      ext ⟨u, v⟩; simp only [consecPairs, K', mem_filter, mem_product]; simp; omega
    have hU' : ¬(U = true ∧ σ = N) := fun h => by omega
    have hV' : ¬(V = true ∧ τ = 0) := fun h => by omega
    rw [hcp, hBf, hSU, hSV]
    simp [hτσ, hU', hV']

/-- A ribbon polynomial as a sum over the subsets of a larger cut set. -/
theorem ribbonPoly_eq_sum_subset {N : ℕ} {X Y : Finset ℕ} (hXY : X ⊆ Y) :
    ribbonPoly (R := R) N X = ∑ B ∈ Y.powerset,
      if B ⊆ X then (-1) ^ #B * chainProd (insert 0 (insert N B)) else 0 := by
  rw [← sum_filter, ribbonPoly]
  congr 1
  ext B
  simp only [mem_filter, mem_powerset]
  exact ⟨fun h => ⟨h.trans hXY, h⟩, fun h => h.2⟩

/-- `F₀` is a combination of three ribbon polynomials as soon as the weight of every retained
cut set is the matching combination of indicators. -/
theorem windowSum_eq_of_retainedCoeff (Q θ : R) {N : ℕ} (hN : 0 < N) {A C : Finset ℕ}
    (hA : A ⊆ Ioo 0 N) (hC : C ⊆ Ioo 0 N) (U V : Bool) {X₁ X₂ X₃ : Finset ℕ}
    (h₁ : X₁ ⊆ A ∪ C) (h₂ : X₂ ⊆ A ∪ C) (h₃ : X₃ ⊆ A ∪ C) (c₁ c₂ c₃ : R)
    (hcoeff : ∀ B ⊆ A ∪ C, retainedCoeff Q θ N A C U V B =
      (if B ⊆ X₁ then c₁ else 0) + (if B ⊆ X₂ then c₂ else 0) + (if B ⊆ X₃ then c₃ else 0)) :
    windowSum Q θ N A C U V =
      c₁ • ribbonPoly N X₁ + c₂ • ribbonPoly N X₂ + c₃ • ribbonPoly N X₃ := by
  rw [windowSum_eq_sum_retained Q θ hN hA hC, ribbonPoly_eq_sum_subset h₁,
    ribbonPoly_eq_sum_subset h₂, ribbonPoly_eq_sum_subset h₃, smul_sum, smul_sum, smul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun B hB => ?_
  rw [hcoeff B (mem_powerset.1 hB)]
  simp only [MvPolynomial.smul_eq_C_mul, map_add]
  split_ifs <;> (try simp only [map_zero, zero_mul, mul_zero, add_zero, zero_add]) <;> ring

/-! ### The three rows -/

/-- `lem:oo-window-construction`, zero-end row (`e = 0`), sufficiency: if `A = C`, then
`F₀ = (NQ + (1 - U - V)θ) P_N(A)`. -/
theorem windowSum_self (Q θ : R) {N : ℕ} (hN : 0 < N) {A : Finset ℕ} (hA : A ⊆ Ioo 0 N)
    (U V : Bool) :
    windowSum Q θ N A A U V =
      (N * Q + (1 - (U.toNat : R) - V.toNat) * θ) • ribbonPoly N A := by
  have h := windowSum_eq_of_retainedCoeff Q θ hN hA hA U V (X₁ := A) (X₂ := ∅) (X₃ := ∅)
    (union_self A).ge (empty_subset _) (empty_subset _) (N * Q + (1 - (U.toNat : R) - V.toNat) * θ)
    0 0 (fun B hB => by
      have hB' : B ⊆ A := union_self A ▸ hB
      rw [retainedCoeff_eq Q θ hN hA hA hB U V (σ := N) (τ := 0) (Or.inl rfl)
        (fun x hx hxA => absurd (hB' hx) hxA) (Or.inl rfl) (fun x hx hxA => absurd (hB' hx) hxA)]
      cases U <;> cases V <;> simp [hN, hB'])
  simpa using h

/-- `lem:oo-window-construction`, one-minimal-end row (`e = 1`), sufficiency: with `N = a + m`,
`U = 0`, `e₀ = [a ∈ C]` and `A = C ∖ {a}`,
`F₀ - (mQ + (1 - e₀)θ) P_N(A) = (aQ + (e₀ - V)θ) P_N(C)`. -/
theorem windowSum_one_end (Q θ : R) {a m : ℕ} (ha : 0 < a) (hm : 0 < m) {A C : Finset ℕ}
    (hC : C ⊆ Ioo 0 (a + m)) (hAC : A = C.erase a) (V : Bool) {e₀ : Bool}
    (he : a ∈ C ↔ e₀ = true) :
    windowSum Q θ (a + m) A C false V -
        (m * Q + (1 - (e₀.toNat : R)) * θ) • ribbonPoly (a + m) A =
      (a * Q + ((e₀.toNat : R) - V.toNat) * θ) • ribbonPoly (a + m) C := by
  have hN : 0 < a + m := by omega
  have hA : A ⊆ Ioo 0 (a + m) := hAC ▸ (erase_subset a C).trans hC
  have hAsub : A ⊆ C := hAC ▸ erase_subset a C
  have hU : A ∪ C = C := union_eq_right.2 hAsub
  have h := windowSum_eq_of_retainedCoeff Q θ hN hA hC false V (X₁ := A) (X₂ := C) (X₃ := ∅)
    subset_union_left subset_union_right (empty_subset _)
    (m * Q + (1 - (e₀.toNat : R)) * θ) (a * Q + ((e₀.toNat : R) - V.toNat) * θ) 0
    (fun B hB' => by
      have hB : B ⊆ C := hU ▸ hB'
      have hout : ∀ x ∈ B, x ∉ A → x = a := fun x hx hxA => by
        by_contra hne; exact hxA (hAC ▸ mem_erase.2 ⟨hne, hB hx⟩)
      have hBA : B ⊆ A ↔ a ∉ B := by
        constructor
        · intro h haB; exact (hAC ▸ notMem_erase a C) (h haB)
        · intro haB x hx; by_contra hxA; exact haB (hout x hx hxA ▸ hx)
      rw [retainedCoeff_eq Q θ hN hA hC hB' false V (σ := if a ∈ B then a else a + m)
        (τ := 0) ?_ ?_ (Or.inl rfl) (fun x hx hxC => absurd (hB hx) hxC)]
      · by_cases haB : a ∈ B
        · have he' : e₀ = true := he.1 (hB haB)
          have hnA : ¬B ⊆ A := fun h => hBA.1 h haB
          simp only [haB, ↓reduceIte, ha, hnA, hB, Nat.sub_zero, he']
          cases V <;> simp
        · have hA' : B ⊆ A := hBA.2 haB
          simp only [haB, ↓reduceIte, hA', hB, Nat.sub_zero, show 0 < a + m by omega]
          cases V <;> cases e₀ <;> simp <;> ring
      · by_cases haB : a ∈ B
        · simp [haB, hAC]
        · simp [haB]
      · intro x hx hxA
        have := hout x hx hxA; subst this
        simp [hx])
  rw [h, zero_smul, add_zero]
  abel

/-- `lem:oo-window-construction`, two-minimal-end row (`e = 2`), sufficiency: with `N = a + m`,
`m < a`, `U = V = 0`, `a ∉ A`, `m ∉ C`, `u = [m ∈ A]`, `v = [a ∈ C]` and `A ∖ {m} = C ∖ {a}`,
`F₀ - (mQ + (1 - v)θ) P_N(A) - (mQ + (1 - u)θ) P_N(C) = ((a - m)Q + (u + v - 1)θ) P_N(A ∪ C)`. -/
theorem windowSum_two_end (Q θ : R) {a m : ℕ} (hm : 0 < m) (hma : m < a) {A C : Finset ℕ}
    (hA : A ⊆ Ioo 0 (a + m)) (hC : C ⊆ Ioo 0 (a + m)) (haA : a ∉ A) (hmC : m ∉ C)
    (hAC : A.erase m = C.erase a) {u v : Bool} (hu : m ∈ A ↔ u = true)
    (hv : a ∈ C ↔ v = true) :
    windowSum Q θ (a + m) A C false false -
        (m * Q + (1 - (v.toNat : R)) * θ) • ribbonPoly (a + m) A -
        (m * Q + (1 - (u.toNat : R)) * θ) • ribbonPoly (a + m) C =
      (((a : R) - m) * Q + ((u.toNat : R) + v.toNat - 1) * θ) • ribbonPoly (a + m) (A ∪ C) := by
  have hN : 0 < a + m := by omega
  have hmA' : ∀ x ∈ A ∪ C, x ∉ A → x = a := fun x hx hxA => by
    rcases mem_union.1 hx with h | h
    · exact absurd h hxA
    · by_contra hne
      have : x ∈ A.erase m := hAC ▸ mem_erase.2 ⟨hne, h⟩
      exact hxA (mem_of_mem_erase this)
  have hmC' : ∀ x ∈ A ∪ C, x ∉ C → x = m := fun x hx hxC => by
    rcases mem_union.1 hx with h | h
    · by_contra hne
      have : x ∈ C.erase a := hAC ▸ mem_erase.2 ⟨hne, h⟩
      exact hxC (mem_of_mem_erase this)
    · exact absurd h hxC
  have h := windowSum_eq_of_retainedCoeff Q θ hN hA hC false false (X₁ := A) (X₂ := C)
    (X₃ := A ∪ C) subset_union_left subset_union_right subset_rfl
    (m * Q + (1 - (v.toNat : R)) * θ) (m * Q + (1 - (u.toNat : R)) * θ)
    (((a : R) - m) * Q + ((u.toNat : R) + v.toNat - 1) * θ)
    (fun B hB => by
      have hBA : B ⊆ A ↔ a ∉ B := by
        constructor
        · intro h haB; exact haA (h haB)
        · intro haB x hx; by_contra hxA; exact haB (hmA' x (hB hx) hxA ▸ hx)
      have hBC : B ⊆ C ↔ m ∉ B := by
        constructor
        · intro h hmB; exact hmC (h hmB)
        · intro hmB x hx; by_contra hxC; exact hmB (hmC' x (hB hx) hxC ▸ hx)
      rw [retainedCoeff_eq Q θ hN hA hC hB false false (σ := if a ∈ B then a else a + m)
        (τ := if m ∈ B then m else 0) ?_ ?_ ?_ ?_]
      · by_cases haB : a ∈ B <;> by_cases hmB : m ∈ B
        · have hu' : u = true := hu.1 (hB hmB |> fun h => (mem_union.1 h).resolve_right hmC)
          have hv' : v = true := hv.1 (hB haB |> fun h => (mem_union.1 h).resolve_left haA)
          simp only [haB, hmB, ↓reduceIte, hma, hB, hu', hv', Nat.cast_sub hma.le]
          simp [hBA, hBC, haB, hmB]
        · have hv' : v = true := hv.1 (hB haB |> fun h => (mem_union.1 h).resolve_left haA)
          simp only [haB, hmB, ↓reduceIte, show 0 < a by omega, hB, hv', Nat.sub_zero]
          simp [hBA, hBC, haB, hmB]
          cases u <;> simp <;> ring
        · have hu' : u = true := hu.1 (hB hmB |> fun h => (mem_union.1 h).resolve_right hmC)
          simp only [haB, hmB, ↓reduceIte, show m < a + m by omega, hB, hu',
            show a + m - m = a by omega]
          simp [hBA, hBC, haB, hmB]
          cases v <;> simp <;> ring
        · simp only [haB, hmB, ↓reduceIte, hN, hB, Nat.sub_zero]
          simp [hBA, hBC, haB, hmB]
          cases u <;> cases v <;> simp <;> ring
      · by_cases haB : a ∈ B
        · simp [haB, haA]
        · simp [haB]
      · intro x hx hxA
        have := hmA' x (hB hx) hxA; subst this
        simp [hx]
      · by_cases hmB : m ∈ B
        · simp [hmB, hmC]
        · simp [hmB]
      · intro x hx hxC
        have := hmC' x (hB hx) hxC; subst this
        simp [hx])
  rw [h]
  abel

end SkewPeriodComparison
