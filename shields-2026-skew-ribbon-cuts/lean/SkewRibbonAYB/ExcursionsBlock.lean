/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/ExcursionsBlock.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# The cyclic block of length `x + y`

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:excursions`
(`lem:complementary-lengths`, base case: the cyclic difference under the shift `x` on a private
residue class of the block of length `x + y` has zero sum, with constants `-α` on the first
`y/ℓ` points and `β` on the remaining `x/ℓ`).

The statement is about a `{0,1}`-valued function `c` on `ℕ`: if the cut differences `c n - c (x+n)`
(length `y`) and `c n - c (y+n)` (length `x`) are constant on private residue classes modulo `ℓ`,
`ℓ ∣ x`, `ℓ ∣ y`, `x ≠ y`, then both constants vanish (`block_class_zero`).  The residue class of
`r` in `ℤ/(x+y)` is `blockClass`; shifting by `x` permutes it (`sum_blockClass_add`), and it has
`y/ℓ` points below `y` and `x/ℓ` above (`card_blockClass_lt`, `card_blockClass_ge`).  Sorry-free.
-/

namespace SkewRibbonAYB

open Finset

lemma card_range_cast {ℓ L : ℕ} (hℓ : 0 < ℓ) (hL : ℓ ∣ L) (r : ZMod ℓ) :
    ((range L).filter (fun n : ℕ => (n : ZMod ℓ) = r)).card = L / ℓ := by
  have h := Nat.count_modEq_card (b := L) (r := ℓ) hℓ r.val
  rw [Nat.count_eq_card_filter_range] at h
  have h0 : L % ℓ = 0 := Nat.mod_eq_zero_of_dvd hL
  rw [h0] at h
  simp only [Nat.not_lt_zero, ite_false, add_zero] at h
  rw [← h]
  congr 1
  apply Finset.filter_congr
  intro n _
  have : (r.val : ZMod ℓ) = r := by
    have : NeZero ℓ := ⟨hℓ.ne'⟩
    exact ZMod.natCast_zmod_val r
  rw [← ZMod.natCast_eq_natCast_iff, this]

variable {ℓ x y : ℕ}

/-- A natural number whose class modulo `ℓ` is a nonzero `r` is not a multiple of `ℓ`. -/
lemma not_dvd_of_natCast_eq {n : ℕ} {r : ZMod ℓ} (hr : r ≠ 0) (h : (n : ZMod ℓ) = r) :
    ¬ ℓ ∣ n := by
  intro hd
  apply hr
  rw [← h]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hd

/-- A natural number whose class modulo `ℓ` is a nonzero `r` and that is not below the multiple `y`
of `ℓ` lies strictly above `y`. -/
lemma lt_of_natCast_eq_of_not_lt (hℓy : ℓ ∣ y) {n : ℕ} {r : ZMod ℓ} (hr : r ≠ 0)
    (h : (n : ZMod ℓ) = r) (hn : ¬ n < y) : y < n :=
  lt_of_le_of_ne (not_lt.mp hn) fun e => not_dvd_of_natCast_eq hr h (e ▸ hℓy)

/-- Subtracting a multiple `y` of `ℓ` from `n ≥ y` keeps the class modulo `ℓ`. -/
lemma natCast_sub_eq (hℓy : ℓ ∣ y) {n : ℕ} (hyn : y ≤ n) {r : ZMod ℓ} (h : (n : ZMod ℓ) = r) :
    ((n - y : ℕ) : ZMod ℓ) = r := by
  rw [Nat.cast_sub hyn, h, (ZMod.natCast_eq_zero_iff _ _).mpr hℓy, sub_zero]

/-- The reduction `ℤ/n → ℤ/ℓ` reads off the residue of the representative in `[0, n)`. -/
lemma castHom_apply_val {n : ℕ} [NeZero n] (hℓn : ℓ ∣ n) (z : ZMod n) :
    ZMod.castHom hℓn (ZMod ℓ) z = ((z.val : ℕ) : ZMod ℓ) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  exact map_natCast _ _

/-- The residue class of `r` modulo `ℓ` in `ℤ/(x + y)`, read through the representatives in
`[0, x + y)`. -/
noncomputable def blockClass (ℓ x y : ℕ) [NeZero (x + y)] (r : ZMod ℓ) : Finset (ZMod (x + y)) :=
  Finset.univ.filter fun z => ((z.val : ℕ) : ZMod ℓ) = r

lemma mem_blockClass [NeZero (x + y)] {r : ZMod ℓ} {z : ZMod (x + y)} :
    z ∈ blockClass ℓ x y r ↔ ((z.val : ℕ) : ZMod ℓ) = r := by
  simp [blockClass]

/-- Adding `x` to a point of `ℤ/(x + y)` with representative below `y` adds `x` to the
representative. -/
lemma val_add_natCast_of_lt [NeZero (x + y)] {z : ZMod (x + y)} (hz : z.val < y) :
    (z + (x : ZMod (x + y))).val = x + z.val := by
  have hxcast : ((x : ℕ) : ZMod (x + y)).val = x := ZMod.val_natCast_of_lt (by omega)
  rw [ZMod.val_add, hxcast, Nat.mod_eq_of_lt (by omega), add_comm]

/-- Adding `x` to a point of `ℤ/(x + y)` with representative above `y` wraps around and subtracts
`y` from the representative. -/
lemma val_add_natCast_of_gt [NeZero (x + y)] (hy : 0 < y) {z : ZMod (x + y)} (hz : y < z.val) :
    (z + (x : ZMod (x + y))).val = z.val - y := by
  have hxcast : ((x : ℕ) : ZMod (x + y)).val = x := ZMod.val_natCast_of_lt (by omega)
  have hlt := ZMod.val_lt z
  rw [ZMod.val_add, hxcast]
  have : z.val + x = (z.val - y) + (x + y) := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Shifting by a multiple `x` of `ℓ` permutes the residue class of `r` in `ℤ/(x + y)`, so a sum
over the class of any function is unchanged. -/
lemma sum_blockClass_add [NeZero (x + y)] (hℓx : ℓ ∣ x) (hℓy : ℓ ∣ y) (r : ZMod ℓ)
    (g : ZMod (x + y) → ℤ) :
    ∑ z ∈ blockClass ℓ x y r, g (z + (x : ZMod (x + y))) = ∑ z ∈ blockClass ℓ x y r, g z := by
  have hℓm : ℓ ∣ x + y := dvd_add hℓx hℓy
  have hxz : ((x : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hℓx
  refine Finset.sum_nbij' (fun z => z + (x : ZMod (x + y))) (fun z => z - (x : ZMod (x + y)))
    ?_ ?_ ?_ ?_ ?_
  · intro z hz
    rw [mem_blockClass] at hz ⊢
    rw [← castHom_apply_val hℓm, map_add, map_natCast, hxz, add_zero, castHom_apply_val hℓm]
    exact hz
  · intro z hz
    rw [mem_blockClass] at hz ⊢
    rw [← castHom_apply_val hℓm, map_sub, map_natCast, hxz, sub_zero, castHom_apply_val hℓm]
    exact hz
  · intro z _; ring
  · intro z _; ring
  · intro z _; rfl

/-- The residue class of a nonzero `r` has `y / ℓ` points with representative below `y`. -/
lemma card_blockClass_lt [NeZero (x + y)] (hℓ : 0 < ℓ) (hℓy : ℓ ∣ y) (r : ZMod ℓ) :
    ((blockClass ℓ x y r).filter fun z => z.val < y).card = y / ℓ := by
  rw [← card_range_cast hℓ hℓy r]
  refine Finset.card_nbij' (fun z => z.val) (fun n => ((n : ℕ) : ZMod (x + y))) ?_ ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_filter, mem_blockClass] at hz
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨hz.2, hz.1⟩
  · intro n hn
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hn ⊢
    have hv : ((n : ℕ) : ZMod (x + y)).val = n := ZMod.val_natCast_of_lt (by omega)
    refine ⟨?_, by rw [hv]; exact hn.1⟩
    rw [mem_blockClass, hv]
    exact hn.2
  · intro z _; exact ZMod.natCast_zmod_val z
  · intro n hn
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hn
    exact ZMod.val_natCast_of_lt (by omega)

/-- The residue class of a nonzero `r` has `x / ℓ` points with representative at least `y`. -/
lemma card_blockClass_ge [NeZero (x + y)] (hℓ : 0 < ℓ) (hℓx : ℓ ∣ x) (hℓy : ℓ ∣ y) {r : ZMod ℓ}
    (hr : r ≠ 0) : ((blockClass ℓ x y r).filter fun z => ¬ z.val < y).card = x / ℓ := by
  have hyz : ((y : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hℓy
  rw [← card_range_cast hℓ hℓx r]
  refine Finset.card_nbij' (fun z => z.val - y) (fun n => ((y + n : ℕ) : ZMod (x + y)))
    ?_ ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_filter, mem_blockClass] at hz
    have hy' : y < z.val := lt_of_natCast_eq_of_not_lt hℓy hr hz.1 hz.2
    have hlt := ZMod.val_lt z
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨by omega, natCast_sub_eq hℓy hy'.le hz.1⟩
  · intro n hn
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hn ⊢
    have hv : ((y + n : ℕ) : ZMod (x + y)).val = y + n := ZMod.val_natCast_of_lt (by omega)
    refine ⟨?_, by rw [hv]; omega⟩
    rw [mem_blockClass, hv, Nat.cast_add, hn.2, hyz, zero_add]
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_filter, mem_blockClass] at hz
    have hy' : y < z.val := lt_of_natCast_eq_of_not_lt hℓy hr hz.1 hz.2
    change (((y + (z.val - y) : ℕ)) : ZMod (x + y)) = z
    rw [show y + (z.val - y) = z.val by omega]
    exact ZMod.natCast_zmod_val z
  · intro n hn
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hn
    change (((y + n : ℕ) : ZMod (x + y)).val - y) = n
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega

/-- Two unequal positive multiplicities `a, b` of constants `α, β ∈ {-1, 0, 1}` cancel in
`b * (-α) + a * β = 0` only if both constants vanish. -/
lemma eq_zero_of_weighted {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) {α β : ℤ}
    (hα : α = -1 ∨ α = 0 ∨ α = 1) (hβ : β = -1 ∨ β = 0 ∨ β = 1)
    (h : (b : ℤ) * -α + (a : ℤ) * β = 0) : α = 0 ∧ β = 0 := by
  have hne : (a : ℤ) ≠ (b : ℤ) := by exact_mod_cast hab
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  rcases hα with h1 | h1 | h1 <;> rcases hβ with h2 | h2 | h2 <;> rw [h1, h2] at h <;>
    first
    | exact ⟨h1, h2⟩
    | (exfalso; apply hne; linarith)

/-- On a private residue class, the two cut-difference constants vanish. -/
theorem block_class_zero {ℓ x y : ℕ} [NeZero ℓ] (hℓx : ℓ ∣ x) (hℓy : ℓ ∣ y) (hx : 0 < x)
    (hy : 0 < y) (hxy : x ≠ y) (c : ℕ → ℤ) (hc : ∀ n, c n = 0 ∨ c n = 1)
    (H1 : ∀ n n' : ℕ, n < y → ¬ ℓ ∣ n → n' < y → (n : ZMod ℓ) = n' →
      c n - c (x + n) = c n' - c (x + n'))
    (H2 : ∀ n n' : ℕ, n < x → ¬ ℓ ∣ n → n' < x → (n : ZMod ℓ) = n' →
      c n - c (y + n) = c n' - c (y + n'))
    (r : ZMod ℓ) (hr : r ≠ 0) :
    c r.val - c (x + r.val) = 0 ∧ c r.val - c (y + r.val) = 0 := by
  classical
  have : NeZero (x + y) := ⟨by omega⟩
  have hℓ0 : 0 < ℓ := Nat.pos_of_ne_zero (NeZero.ne ℓ)
  have hrv : (r.val : ZMod ℓ) = r := ZMod.natCast_zmod_val r
  have hvx : r.val < x := lt_of_lt_of_le (ZMod.val_lt r) (Nat.le_of_dvd hx hℓx)
  have hvy : r.val < y := lt_of_lt_of_le (ZMod.val_lt r) (Nat.le_of_dvd hy hℓy)
  set α := c r.val - c (x + r.val) with hα
  set β := c r.val - c (y + r.val) with hβ
  have hsum0 : ∑ z ∈ blockClass ℓ x y r, (c (z + (x : ZMod (x + y))).val - c z.val) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact sum_blockClass_add hℓx hℓy r fun z => c z.val
  have hlow : ∀ z ∈ (blockClass ℓ x y r).filter (fun z => z.val < y),
      c (z + (x : ZMod (x + y))).val - c z.val = -α := by
    intro z hz
    rw [Finset.mem_filter, mem_blockClass] at hz
    rw [val_add_natCast_of_lt hz.2]
    have := H1 z.val r.val hz.2 (not_dvd_of_natCast_eq hr hz.1) hvy (by rw [hz.1, hrv])
    linarith
  have hhigh : ∀ z ∈ (blockClass ℓ x y r).filter (fun z => ¬ z.val < y),
      c (z + (x : ZMod (x + y))).val - c z.val = β := by
    intro z hz
    rw [Finset.mem_filter, mem_blockClass] at hz
    have hy' : y < z.val := lt_of_natCast_eq_of_not_lt hℓy hr hz.1 hz.2
    have hlt := ZMod.val_lt z
    rw [val_add_natCast_of_gt hy hy']
    have hcast : (((z.val - y : ℕ)) : ZMod ℓ) = (r.val : ZMod ℓ) :=
      natCast_sub_eq hℓy hy'.le (hz.1.trans hrv.symm)
    have := H2 (z.val - y) r.val (by omega) (not_dvd_of_natCast_eq hr (hcast.trans hrv)) hvx hcast
    rw [show y + (z.val - y) = z.val by omega] at this
    linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not (blockClass ℓ x y r) (fun z => z.val < y)
    (fun z => c (z + (x : ZMod (x + y))).val - c z.val)
  rw [Finset.sum_congr rfl hlow, Finset.sum_congr rfl hhigh, Finset.sum_const, Finset.sum_const,
    hsum0, card_blockClass_lt hℓ0 hℓy r, card_blockClass_ge hℓ0 hℓx hℓy hr] at hsplit
  simp only [nsmul_eq_mul] at hsplit
  have hX : 0 < x / ℓ := Nat.div_pos (Nat.le_of_dvd hx hℓx) hℓ0
  have hY : 0 < y / ℓ := Nat.div_pos (Nat.le_of_dvd hy hℓy) hℓ0
  have hne : x / ℓ ≠ y / ℓ := by
    intro h
    apply hxy
    rw [← Nat.div_mul_cancel hℓx, ← Nat.div_mul_cancel hℓy, h]
  have hαv : α = -1 ∨ α = 0 ∨ α = 1 := by
    have := hc r.val; have := hc (x + r.val); omega
  have hβv : β = -1 ∨ β = 0 ∨ β = 1 := by
    have := hc r.val; have := hc (y + r.val); omega
  exact eq_zero_of_weighted hX hY hne hαv hβv hsplit

end SkewRibbonAYB
