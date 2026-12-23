-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/Leading/Feasible.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Leading/Feasible.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/Leading/Feasible.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.Leading.Sorted
import SkewRibbonPeriod.Contacts.Leading.Sets

/-!
# Weak feasibility of the anchor and numerator boards

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Same-core contact currents"
(`app:contacts`, `lem:contact-leading`, `eq:contact-numerator-boards`).

A connected zero-free diagram `V` of span `m` has full beta lists `X`, `Y` with positive height
`#{y ≥ x} + 1 ≤ #{i ≥ x}` for `1 ≤ x ≤ m`, `X ⊆ [1, m]`, `Y ⊆ [0, m]`.  The anchor board `D`
has height of `V` lowered by one on `(t, r]`; the numerator boards lower it by one on `(z, r]`
and `(t, z]`; hence all three are weakly feasible.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset

/-- The number of members of `S` that are at least `x`. -/
def cnt (S : Finset ℤ) (x : ℤ) : ℕ := (S.filter (fun y => x ≤ y)).card

theorem cnt_insert {S : Finset ℤ} {a : ℤ} (ha : a ∉ S) (x : ℤ) :
    cnt (insert a S) x = cnt S x + if x ≤ a then 1 else 0 := by
  unfold cnt
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [ha])]
  · simp

theorem cnt_erase {S : Finset ℤ} {a : ℤ} (ha : a ∈ S) (x : ℤ) :
    cnt (S.erase a) x + (if x ≤ a then 1 else 0) = cnt S x := by
  unfold cnt
  rw [Finset.filter_erase]
  split_ifs with h
  · rw [card_erase_of_mem (by simp [ha, h])]
    have : 0 < (S.filter (fun s => x ≤ s)).card :=
      card_pos.mpr ⟨a, by simp [ha, h]⟩
    omega
  · rw [Finset.erase_eq_of_notMem (by simp [h])]
    rfl

/-- The height data of a connected zero-free diagram of span `m` with full beta lists `X`, `Y`. -/
structure Heights (X Y : Finset ℤ) (m : ℤ) : Prop where
  card_eq : X.card = Y.card
  X_sub : ∀ x ∈ X, 1 ≤ x ∧ x ≤ m
  Y_sub : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ m
  pos : ∀ x : ℤ, 1 ≤ x → x ≤ m → cnt Y x + 1 ≤ cnt X x

namespace Heights

variable {X Y : Finset ℤ} {m : ℤ} (H : Heights X Y m)

include H in
theorem le (x : ℤ) : cnt Y x ≤ cnt X x := by
  by_cases h0 : x ≤ 0
  · have e1 : cnt X x = X.card := by
      unfold cnt
      rw [Finset.filter_true_of_mem]
      intro y hy
      have := (H.X_sub y hy).1
      omega
    have e2 : cnt Y x = Y.card := by
      unfold cnt
      rw [Finset.filter_true_of_mem]
      intro y hy
      have := (H.Y_sub y hy).1
      omega
    rw [e1, e2, H.card_eq]
  · by_cases hm : x ≤ m
    · have := H.pos x (by omega) hm
      omega
    · have e2 : cnt Y x = 0 := by
        unfold cnt
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y hy
        have := (H.Y_sub y hy).2
        omega
      omega

end Heights

theorem cnt_erase' {S : Finset ℤ} (a x : ℤ) :
    (cnt (S.erase a) x : ℤ) = cnt S x - if a ∈ S ∧ x ≤ a then 1 else 0 := by
  by_cases ha : a ∈ S
  · have := cnt_erase ha x
    by_cases hx : x ≤ a <;> simp [hx, ha] at this ⊢ <;> omega
  · rw [Finset.erase_eq_of_notMem ha]
    simp [ha]

theorem cnt_insert' {S : Finset ℤ} {a : ℤ} (ha : a ∉ S) (x : ℤ) :
    (cnt (insert a S) x : ℤ) = cnt S x + if x ≤ a then 1 else 0 := by
  rw [cnt_insert ha]
  split_ifs <;> simp

/-- The anchor rows of the contact system of `E`. -/
def I0s (X ZE : Finset ℤ) (r t : ℤ) : Finset ℤ :=
  if t ∈ ZE then insert t (X.erase r) else X.erase r

/-- The anchor columns of the contact system of `E`. -/
def C0s (Y ZE : Finset ℤ) (r t : ℤ) : Finset ℤ :=
  if r ∈ ZE then insert r (Y.erase t) else Y.erase t

/-- The standing hypotheses of the contact lemma. -/
structure Standing (X Y ZE : Finset ℤ) (m r t : ℤ) : Prop where
  H : Heights X Y m
  dXY : Disjoint X Y
  dE : Disjoint ZE (X ∪ Y)
  t0 : 0 ≤ t
  tr : t < r
  rm : r ≤ m
  rmem : r ∈ X ∪ ZE
  tmem : t ∈ Y ∪ ZE

variable {X Y ZE : Finset ℤ} {m r t : ℤ}

namespace Standing

variable (S : Standing X Y ZE m r t)

include S in
theorem ZE_not_X {a : ℤ} (h : a ∈ ZE) : a ∉ X := fun h' =>
  Finset.disjoint_left.mp S.dE h (mem_union_left _ h')

include S in
theorem ZE_not_Y {a : ℤ} (h : a ∈ ZE) : a ∉ Y := fun h' =>
  Finset.disjoint_left.mp S.dE h (mem_union_right _ h')

include S in
theorem r_cases : (r ∈ X ∧ r ∉ ZE) ∨ (r ∉ X ∧ r ∈ ZE) := by
  rcases mem_union.mp S.rmem with h | h
  · exact Or.inl ⟨h, fun h' => S.ZE_not_X h' h⟩
  · exact Or.inr ⟨S.ZE_not_X h, h⟩

include S in
theorem t_cases : (t ∈ Y ∧ t ∉ ZE) ∨ (t ∉ Y ∧ t ∈ ZE) := by
  rcases mem_union.mp S.tmem with h | h
  · exact Or.inl ⟨h, fun h' => S.ZE_not_Y h' h⟩
  · exact Or.inr ⟨S.ZE_not_Y h, h⟩

include S in
theorem cnt_I0 (x : ℤ) : (cnt (I0s X ZE r t) x : ℤ) =
    cnt X x - (if r ∈ X ∧ x ≤ r then 1 else 0) + (if t ∈ ZE ∧ x ≤ t then 1 else 0) := by
  unfold I0s
  by_cases ht : t ∈ ZE
  · have hn : t ∉ X.erase r := fun h => S.ZE_not_X ht (mem_of_mem_erase h)
    simp only [ht, ↓reduceIte]
    rw [cnt_insert' hn, cnt_erase']
    simp [ht]
  · simp only [ht, ↓reduceIte]
    rw [cnt_erase']
    simp [ht]

include S in
theorem cnt_C0 (x : ℤ) : (cnt (C0s Y ZE r t) x : ℤ) =
    cnt Y x - (if t ∈ Y ∧ x ≤ t then 1 else 0) + (if r ∈ ZE ∧ x ≤ r then 1 else 0) := by
  unfold C0s
  by_cases hr : r ∈ ZE
  · have hn : r ∉ Y.erase t := fun h => S.ZE_not_Y hr (mem_of_mem_erase h)
    simp only [hr, ↓reduceIte]
    rw [cnt_insert' hn, cnt_erase']
    simp [hr]
  · simp only [hr, ↓reduceIte]
    rw [cnt_erase']
    simp [hr]

include S in
/-- The anchor board has the height of `V` lowered by one on `(t, r]`. -/
theorem cnt_diff_D (x : ℤ) : (cnt (I0s X ZE r t) x : ℤ) - cnt (C0s Y ZE r t) x =
    ((cnt X x : ℤ) - cnt Y x) - (if x ≤ r then 1 else 0) + (if x ≤ t then 1 else 0) := by
  rw [S.cnt_I0, S.cnt_C0]
  rcases S.r_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases S.t_cases with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    simp [h1, h2, h3, h4] <;> split_ifs <;> omega

end Standing

section Numerators

variable {I0 C0 : Finset ℤ} {t r z : ℤ}

theorem cnt_diff_numA (hCt : t ∉ C0) (hz : z ∉ I0) (x : ℤ) :
    (cnt (numA I0 C0 t z).1 x : ℤ) - cnt (numA I0 C0 t z).2 x =
      (cnt I0 x : ℤ) - cnt C0 x + (if x ≤ z then 1 else 0) - (if x ≤ t then 1 else 0) := by
  unfold numA
  by_cases ht : t ∈ I0
  · have hz' : z ∉ I0.erase t := fun h => hz (mem_of_mem_erase h)
    simp only [ht, ↓reduceIte]
    rw [cnt_insert' hz', cnt_erase']
    simp [ht]
    omega
  · simp only [ht, ↓reduceIte]
    rw [cnt_insert' hz, cnt_insert' hCt]
    omega

theorem card_diff_numA (hCt : t ∉ C0) (hz : z ∉ I0) :
    ((numA I0 C0 t z).1.card : ℤ) - (numA I0 C0 t z).2.card = (I0.card : ℤ) - C0.card := by
  unfold numA
  by_cases ht : t ∈ I0
  · have hz' : z ∉ I0.erase t := fun h => hz (mem_of_mem_erase h)
    simp only [ht, ↓reduceIte]
    rw [card_insert_of_notMem hz', card_erase_of_mem ht]
    have := card_pos.mpr ⟨t, ht⟩
    omega
  · simp only [ht, ↓reduceIte]
    rw [card_insert_of_notMem hz, card_insert_of_notMem hCt]
    push_cast
    ring

theorem cnt_diff_numG (hrI : r ∉ I0) (hz : z ∉ C0) (x : ℤ) :
    (cnt (numG I0 C0 r z).1 x : ℤ) - cnt (numG I0 C0 r z).2 x =
      (cnt I0 x : ℤ) - cnt C0 x + (if x ≤ r then 1 else 0) - (if x ≤ z then 1 else 0) := by
  unfold numG
  by_cases hr : r ∈ C0
  · have hz' : z ∉ C0.erase r := fun h => hz (mem_of_mem_erase h)
    simp only [hr, ↓reduceIte]
    rw [cnt_insert' hz', cnt_erase']
    simp [hr]
    omega
  · simp only [hr, ↓reduceIte]
    rw [cnt_insert' hrI, cnt_insert' hz]
    omega

theorem card_diff_numG (hrI : r ∉ I0) (hz : z ∉ C0) :
    ((numG I0 C0 r z).1.card : ℤ) - (numG I0 C0 r z).2.card = (I0.card : ℤ) - C0.card := by
  unfold numG
  by_cases hr : r ∈ C0
  · have hz' : z ∉ C0.erase r := fun h => hz (mem_of_mem_erase h)
    simp only [hr, ↓reduceIte]
    rw [card_insert_of_notMem hz', card_erase_of_mem hr]
    have := card_pos.mpr ⟨r, hr⟩
    omega
  · simp only [hr, ↓reduceIte]
    rw [card_insert_of_notMem hrI, card_insert_of_notMem hz]
    push_cast
    ring

end Numerators

namespace Standing

variable (S : Standing X Y ZE m r t)

include S in
theorem t_notin_C0s : t ∉ C0s Y ZE r t := by
  unfold C0s
  split_ifs
  · simp [mem_insert, mem_erase, S.tr.ne]
  · simp [mem_erase]

include S in
theorem r_notin_I0s : r ∉ I0s X ZE r t := by
  unfold I0s
  split_ifs
  · simp [mem_insert, mem_erase, S.tr.ne']
  · simp [mem_erase]

include S in
theorem card_diff_D : (C0s Y ZE r t).card = (I0s X ZE r t).card := by
  have h1 : ((I0s X ZE r t).card : ℤ) =
      X.card - (if r ∈ X then 1 else 0) + (if t ∈ ZE then 1 else 0) := by
    unfold I0s
    by_cases ht : t ∈ ZE
    · have hn : t ∉ X.erase r := fun h => S.ZE_not_X ht (mem_of_mem_erase h)
      simp only [ht, ↓reduceIte]
      rw [card_insert_of_notMem hn]
      by_cases hr : r ∈ X
      · rw [card_erase_of_mem hr]
        have := card_pos.mpr ⟨r, hr⟩
        simp [hr]
        omega
      · rw [Finset.erase_eq_of_notMem hr]
        simp [hr]
    · simp only [ht, ↓reduceIte]
      by_cases hr : r ∈ X
      · rw [card_erase_of_mem hr]
        have := card_pos.mpr ⟨r, hr⟩
        simp [hr]
        omega
      · rw [Finset.erase_eq_of_notMem hr]
        simp [hr]
  have h2 : ((C0s Y ZE r t).card : ℤ) =
      Y.card - (if t ∈ Y then 1 else 0) + (if r ∈ ZE then 1 else 0) := by
    unfold C0s
    by_cases hr : r ∈ ZE
    · have hn : r ∉ Y.erase t := fun h => S.ZE_not_Y hr (mem_of_mem_erase h)
      simp only [hr, ↓reduceIte]
      rw [card_insert_of_notMem hn]
      by_cases ht : t ∈ Y
      · rw [card_erase_of_mem ht]
        have := card_pos.mpr ⟨t, ht⟩
        simp [ht]
        omega
      · rw [Finset.erase_eq_of_notMem ht]
        simp [ht]
    · simp only [hr, ↓reduceIte]
      by_cases ht : t ∈ Y
      · rw [card_erase_of_mem ht]
        have := card_pos.mpr ⟨t, ht⟩
        simp [ht]
        omega
      · rw [Finset.erase_eq_of_notMem ht]
        simp [ht]
  have hc := S.H.card_eq
  have : ((C0s Y ZE r t).card : ℤ) = (I0s X ZE r t).card := by
    rw [h1, h2]
    rcases S.r_cases with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases S.t_cases with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      simp [a1, a2, b1, b2] <;> omega
  exact_mod_cast this

include S in
theorem feas_D : Feas (I0s X ZE r t) (C0s Y ZE r t) := by
  refine ⟨S.card_diff_D, fun x => ?_⟩
  have e := S.cnt_diff_D x
  have hle := S.H.le x
  have hp : (1 ≤ x → x ≤ r → t < x → cnt Y x + 1 ≤ cnt X x) := fun h1 h2 h3 =>
    S.H.pos x h1 (by have := S.rm; omega)
  have := S.t0
  have := S.tr
  unfold cnt at *
  split_ifs at e <;> omega

include S in
theorem feas_numA {z : ℤ} (htz : t < z) (hzr : z < r) (hz : z ∉ I0s X ZE r t) :
    Feas (numA (I0s X ZE r t) (C0s Y ZE r t) t z).1 (numA (I0s X ZE r t) (C0s Y ZE r t) t z).2 := by
  have hc := card_diff_numA S.t_notin_C0s hz
  have hd := S.card_diff_D
  refine ⟨by omega, fun x => ?_⟩
  have e := cnt_diff_numA S.t_notin_C0s hz x
  have e2 := S.cnt_diff_D x
  have hle := S.H.le x
  have hp : (1 ≤ x → x ≤ r → t < x → cnt Y x + 1 ≤ cnt X x) := fun h1 h2 h3 =>
    S.H.pos x h1 (by have := S.rm; omega)
  have := S.t0
  unfold cnt at *
  split_ifs at e e2 <;> omega

include S in
theorem feas_numG {z : ℤ} (htz : t < z) (hzr : z < r) (hz : z ∉ C0s Y ZE r t) :
    Feas (numG (I0s X ZE r t) (C0s Y ZE r t) r z).1 (numG (I0s X ZE r t) (C0s Y ZE r t) r z).2 := by
  have hc := card_diff_numG S.r_notin_I0s hz
  have hd := S.card_diff_D
  refine ⟨by omega, fun x => ?_⟩
  have e := cnt_diff_numG S.r_notin_I0s hz x
  have e2 := S.cnt_diff_D x
  have hle := S.H.le x
  have hp : (1 ≤ x → x ≤ z → t < x → cnt Y x + 1 ≤ cnt X x) := fun h1 h2 h3 =>
    S.H.pos x h1 (by have := S.rm; omega)
  have := S.t0
  unfold cnt at *
  split_ifs at e e2 <;> omega

include S in
theorem feas_numA' {z : ℤ} (h0 : 0 ≤ z) (hz : z ∉ I0s X ZE r t) :
    Feas (numA (I0s X ZE r t) (C0s Y ZE r t) t z).1 (numA (I0s X ZE r t) (C0s Y ZE r t) t z).2 := by
  have hc := card_diff_numA S.t_notin_C0s hz
  have hd := S.card_diff_D
  refine ⟨by omega, fun x => ?_⟩
  have e := cnt_diff_numA S.t_notin_C0s hz x
  have e2 := S.cnt_diff_D x
  have hle := S.H.le x
  have hp : (1 ≤ x → x ≤ r → z < x → cnt Y x + 1 ≤ cnt X x) := fun h1 h2 h3 =>
    S.H.pos x h1 (by have := S.rm; omega)
  unfold cnt at *
  split_ifs at e e2 <;> omega

include S in
theorem feas_numG' {z : ℤ} (hzm : z ≤ m) (hz : z ∉ C0s Y ZE r t) :
    Feas (numG (I0s X ZE r t) (C0s Y ZE r t) r z).1 (numG (I0s X ZE r t) (C0s Y ZE r t) r z).2 := by
  have hc := card_diff_numG S.r_notin_I0s hz
  have hd := S.card_diff_D
  refine ⟨by omega, fun x => ?_⟩
  have e := cnt_diff_numG S.r_notin_I0s hz x
  have e2 := S.cnt_diff_D x
  have hle := S.H.le x
  have hp : (1 ≤ x → x ≤ z → t < x → cnt Y x + 1 ≤ cnt X x) := fun h1 h2 h3 =>
    S.H.pos x h1 (by omega)
  have := S.t0
  unfold cnt at *
  split_ifs at e e2 <;> omega

end Standing

end Contacts

end SkewRibbonPeriod
