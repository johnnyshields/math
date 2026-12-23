-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/Leading/Counts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Leading/Counts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/Leading/Counts.lean (dependency closure of the cell admission)
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Counting positive entries and the parity of the Cramer signs

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Same-core contact currents"
(`app:contacts`, `lem:contact-leading`, `eq:contact-cramer-signs`).

For row and column label sets `R`, `C`, `Pc R C` counts the pairs `(x, y)` with `y < x`, the
positive entries of the board.  The sign of `A_z G_z` is `(-1)^{E(z)}` with `E(z)` the sum of the
two insertion positions and the two positive-entry counts; `parity_const` shows that `E(z)` has
the same parity for all `z` between the contacts, since the `z`-dependent parts are
`2 #{i > z} + #C₀`.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset

/-- The number of members of `S` above `a`. -/
def cG (S : Finset ℤ) (a : ℤ) : ℕ := (S.filter (fun s => a < s)).card

/-- The number of members of `S` below `a`. -/
def cL (S : Finset ℤ) (a : ℤ) : ℕ := (S.filter (fun s => s < a)).card

/-- The positive entries `(x, y)`, `y < x`, of the board with rows `R` and columns `C`. -/
def Pc (R C : Finset ℤ) : ℕ := ∑ x ∈ R, cL C x

theorem cG_insert {S : Finset ℤ} {x : ℤ} (hx : x ∉ S) (a : ℤ) :
    cG (insert x S) a = cG S a + if a < x then 1 else 0 := by
  unfold cG
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [hx])]
  · simp

theorem cL_insert {S : Finset ℤ} {x : ℤ} (hx : x ∉ S) (a : ℤ) :
    cL (insert x S) a = cL S a + if x < a then 1 else 0 := by
  unfold cL
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [hx])]
  · simp

theorem cG_erase {S : Finset ℤ} {x : ℤ} (hx : x ∈ S) (a : ℤ) :
    cG (S.erase x) a + (if a < x then 1 else 0) = cG S a := by
  unfold cG
  rw [Finset.filter_erase]
  split_ifs with h
  · rw [card_erase_of_mem (by simp [hx, h])]
    have : 0 < (S.filter (fun s => a < s)).card :=
      card_pos.mpr ⟨x, by simp [hx, h]⟩
    omega
  · rw [Finset.erase_eq_of_notMem (by simp [h])]
    rfl

theorem cL_erase {S : Finset ℤ} {x : ℤ} (hx : x ∈ S) (a : ℤ) :
    cL (S.erase x) a + (if x < a then 1 else 0) = cL S a := by
  unfold cL
  rw [Finset.filter_erase]
  split_ifs with h
  · rw [card_erase_of_mem (by simp [hx, h])]
    have : 0 < (S.filter (fun s => s < a)).card :=
      card_pos.mpr ⟨x, by simp [hx, h]⟩
    omega
  · rw [Finset.erase_eq_of_notMem (by simp [h])]
    rfl

theorem cL_add_cG {S : Finset ℤ} {a : ℤ} (ha : a ∉ S) : cL S a + cG S a = S.card := by
  unfold cL cG
  rw [← card_union_of_disjoint]
  · congr 1
    ext s
    simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have : s ≠ a := fun e => ha (e ▸ h)
      rcases lt_or_gt_of_ne this with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
  · rw [Finset.disjoint_left]
    intro s h1 h2
    simp only [mem_filter] at h1 h2
    omega

theorem Pc_insert_left {R : Finset ℤ} {x : ℤ} (hx : x ∉ R) (C : Finset ℤ) :
    Pc (insert x R) C = Pc R C + cL C x := by
  unfold Pc
  rw [sum_insert hx, add_comm]

theorem Pc_erase_left {R : Finset ℤ} {x : ℤ} (hx : x ∈ R) (C : Finset ℤ) :
    Pc (R.erase x) C + cL C x = Pc R C := by
  unfold Pc
  rw [← Finset.add_sum_erase R _ hx, add_comm]

theorem Pc_insert_right (R : Finset ℤ) {C : Finset ℤ} {y : ℤ} (hy : y ∉ C) :
    Pc R (insert y C) = Pc R C + cG R y := by
  unfold Pc cG
  have : ∀ x ∈ R, cL (insert y C) x = cL C x + if y < x then 1 else 0 :=
    fun x _ => cL_insert hy x
  rw [sum_congr rfl this, sum_add_distrib, ← Finset.card_filter]

theorem Pc_erase_right (R : Finset ℤ) {C : Finset ℤ} {y : ℤ} (hy : y ∈ C) :
    Pc R (C.erase y) + cG R y = Pc R C := by
  unfold Pc cG
  have : ∀ x ∈ R, cL (C.erase y) x + (if y < x then 1 else 0) = cL C x :=
    fun x _ => cL_erase hy x
  rw [← sum_congr rfl this, sum_add_distrib, ← Finset.card_filter]

section Parity

variable (I0 C0 : Finset ℤ) (t r z : ℤ)

/-- The Cramer insertion exponent of the numerator of `A_z`. -/
def pA : ℕ := if t ∈ I0 then cG I0 t + 1 + cG (I0.erase t) z else cG I0 z + cG C0 t

/-- The row and column sets of the sorted numerator board of `A_z`. -/
def numA : Finset ℤ × Finset ℤ :=
  if t ∈ I0 then (insert z (I0.erase t), C0) else (insert z I0, insert t C0)

/-- The Cramer insertion exponent of the numerator of `G_z`. -/
def pG : ℕ := if r ∈ C0 then cG C0 r + 1 + cG (C0.erase r) z else cG I0 r + cG C0 z

/-- The row and column sets of the sorted numerator board of `G_z`. -/
def numG : Finset ℤ × Finset ℤ :=
  if r ∈ C0 then (I0, insert z (C0.erase r)) else (insert r I0, insert z C0)

/-- The exponent of `-1` in the sign of `A_z G_z`, up to the triangular numbers of the sizes. -/
def Eexp : ℕ :=
  pA I0 C0 t z + pG I0 C0 r z + Pc (numA I0 C0 t z).1 (numA I0 C0 t z).2 +
    Pc (numG I0 C0 r z).1 (numG I0 C0 r z).2

variable {I0 C0 t r}

theorem exp_A (hCt : t ∉ C0) : ∃ K : ℕ, ∀ z : ℤ, t < z → z ∉ I0 →
    pA I0 C0 t z + Pc (numA I0 C0 t z).1 (numA I0 C0 t z).2 = cG I0 z + cL C0 z + K := by
  by_cases ht : t ∈ I0
  · refine ⟨cG I0 t + 1 + Pc (I0.erase t) C0, fun z htz hz => ?_⟩
    have hz' : z ∉ I0.erase t := fun h => hz (Finset.mem_of_mem_erase h)
    have e1 := cG_erase ht z
    have e2 := Pc_insert_left hz' C0
    simp only [pA, numA, ht, ite_true]
    have : ¬ z < t := by omega
    simp only [this, ite_false] at e1
    omega
  · refine ⟨cG C0 t + Pc I0 C0 + cG I0 t + 1, fun z htz hz => ?_⟩
    have e2 := Pc_insert_right (insert z I0) hCt
    have e3 := Pc_insert_left hz C0
    have e4 := cG_insert hz t
    simp only [pA, numA, ht, ite_false]
    simp only [htz, ite_true] at e4
    omega

theorem exp_G (hrI : r ∉ I0) : ∃ K : ℕ, ∀ z : ℤ, z < r → z ∉ C0 →
    pG I0 C0 r z + Pc (numG I0 C0 r z).1 (numG I0 C0 r z).2 = cG I0 z + cG C0 z + K := by
  by_cases hr : r ∈ C0
  · refine ⟨cG C0 r + Pc I0 (C0.erase r), fun z hzr hz => ?_⟩
    have hz' : z ∉ C0.erase r := fun h => hz (Finset.mem_of_mem_erase h)
    have e1 := cG_erase hr z
    have e2 := Pc_insert_right I0 hz'
    simp only [pG, numG, hr, ite_true]
    simp only [hzr, ite_true] at e1
    omega
  · refine ⟨cG I0 r + Pc I0 C0 + cL C0 r + 1, fun z hzr hz => ?_⟩
    have e1 := Pc_insert_right (insert r I0) hz
    have e2 := Pc_insert_left hrI C0
    have e3 := cG_insert hrI z
    simp only [pG, numG, hr, ite_false]
    simp only [hzr, ite_true] at e3
    omega

/-- The sign exponent of `A_z G_z` has one parity for all `z` between the contacts. -/
theorem Eexp_mod (hCt : t ∉ C0) (hrI : r ∉ I0) : ∃ K : ℕ, ∀ z : ℤ, t < z → z < r → z ∉ I0 →
    z ∉ C0 → Eexp I0 C0 t r z % 2 = K % 2 := by
  obtain ⟨KA, hA⟩ := exp_A hCt
  obtain ⟨KG, hG⟩ := exp_G hrI
  refine ⟨C0.card + KA + KG, fun z htz hzr hzI hzC => ?_⟩
  have h1 := hA z htz hzI
  have h2 := hG z hzr hzC
  have h3 := cL_add_cG hzC
  unfold Eexp
  omega

end Parity

/-- The parity of the sorting sign `(-1)^{[z<t]+[z>r]}` of a label outside the contacts. -/
def sgn2 (r t z : ℤ) : ℕ := (if z < t then 1 else 0) + (if r < z then 1 else 0)

section General

variable {I0 C0 : Finset ℤ} {t r : ℤ}

theorem exp_A' (hCt : t ∉ C0) : ∃ K : ℕ, ∀ z : ℤ, z ≠ t → z ∉ I0 →
    pA I0 C0 t z + Pc (numA I0 C0 t z).1 (numA I0 C0 t z).2 + (if z < t then 1 else 0) =
      cG I0 z + cL C0 z + K := by
  by_cases ht : t ∈ I0
  · refine ⟨cG I0 t + 1 + Pc (I0.erase t) C0, fun z hzt hz => ?_⟩
    have hz' : z ∉ I0.erase t := fun h => hz (Finset.mem_of_mem_erase h)
    have e1 := cG_erase ht z
    have e2 := Pc_insert_left hz' C0
    simp only [pA, numA, ht, ite_true]
    omega
  · refine ⟨cG C0 t + Pc I0 C0 + cG I0 t + 1, fun z hzt hz => ?_⟩
    have e2 := Pc_insert_right (insert z I0) hCt
    have e3 := Pc_insert_left hz C0
    have e4 := cG_insert hz t
    simp only [pA, numA, ht, ite_false]
    by_cases h : z < t
    · have : ¬ t < z := by omega
      simp only [h, this, ite_true, ite_false] at e4 ⊢
      omega
    · have : t < z := by omega
      simp only [h, this, ite_true, ite_false] at e4 ⊢
      omega

theorem exp_G' (hrI : r ∉ I0) : ∃ K : ℕ, ∀ z : ℤ, z ≠ r → z ∉ C0 →
    (pG I0 C0 r z + Pc (numG I0 C0 r z).1 (numG I0 C0 r z).2 + (if z < r then 1 else 0)) % 2 =
      (cG I0 z + cG C0 z + K) % 2 := by
  by_cases hr : r ∈ C0
  · refine ⟨cG C0 r + 1 + Pc I0 (C0.erase r), fun z hzr hz => ?_⟩
    have hz' : z ∉ C0.erase r := fun h => hz (Finset.mem_of_mem_erase h)
    have e1 := cG_erase hr z
    have e2 := Pc_insert_right I0 hz'
    simp only [pG, numG, hr, ite_true]
    by_cases h : z < r
    · simp only [h, ite_true] at e1 ⊢
      omega
    · simp only [h, ite_false] at e1 ⊢
      omega
  · refine ⟨cG I0 r + Pc I0 C0 + cL C0 r, fun z hzr hz => ?_⟩
    have e1 := Pc_insert_right (insert r I0) hz
    have e2 := Pc_insert_left hrI C0
    have e3 := cG_insert hrI z
    simp only [pG, numG, hr, ite_false]
    by_cases h : z < r
    · simp only [h, ite_true] at e3 ⊢
      omega
    · simp only [h, ite_false] at e3 ⊢
      omega

/-- The sign exponent of `A_z G_z` has the parity of `K + sgn2` for all `z` off the contacts. -/
theorem Eexp_mod' (hCt : t ∉ C0) (hrI : r ∉ I0) : ∃ K : ℕ, ∀ z : ℤ, z ≠ t → z ≠ r → z ∉ I0 →
    z ∉ C0 → Eexp I0 C0 t r z % 2 = (K + sgn2 r t z) % 2 := by
  obtain ⟨KA, hA⟩ := exp_A' hCt
  obtain ⟨KG, hG⟩ := exp_G' hrI
  refine ⟨C0.card + KA + KG + 1, fun z hzt hzr hzI hzC => ?_⟩
  have h1 := hA z hzt hzI
  have h2 := hG z hzr hzC
  have h3 := cL_add_cG hzC
  unfold Eexp sgn2
  by_cases a : z < t <;> by_cases b : z < r <;> by_cases c : r < z <;> simp only [a, b, c, ite_true,
    ite_false] at h1 h2 ⊢ <;> omega

end General

end Contacts

end SkewRibbonPeriod
