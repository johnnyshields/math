/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/ExcursionsConst.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Constancy of the cut difference on private residue classes

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:excursions`
(`lem:complementary-lengths`: the cubic identity `eq:cubic` makes `e` constant on each private
residue class modulo `ℓ`).

The statement is abstract: `e` is a function on `ℤ/y`, `B` an odd function on `ℤ/ℓ` that has no
nonzero period, `ℓ ∣ y`, and `eq:cubic` holds on every zero-sum triple of private positions
(positions off `ℓℤ`).  Sorry-free.
-/

namespace SkewRibbonAYB

open Finset

variable {y ℓ : ℕ}

/-- `eq:cubic` makes `e` constant on each private residue class: if `e_i B(i) = 0` and the cyclic
sum `∑ e_i (B(j) + B(k))` vanishes on all zero-sum triples of private positions, and `B` is odd
and has no nonzero period, then `e i = e i'` whenever `i ≡ i' ≢ 0 (mod ℓ)`. -/
theorem e_const_abstract [NeZero y] (hℓ : ℓ ∣ y) (B : ZMod ℓ → ℤ)
    (hBodd : ∀ z, B (-z) = -B z) (hB : ∀ r : ZMod ℓ, r ≠ 0 → ∃ s, B s ≠ B (r + s))
    (e : ZMod y → ℤ)
    (heB : ∀ i, ZMod.castHom hℓ (ZMod ℓ) i ≠ 0 → e i * B (ZMod.castHom hℓ (ZMod ℓ) i) = 0)
    (hcub : ∀ i j k : ZMod y, ZMod.castHom hℓ (ZMod ℓ) i ≠ 0 → ZMod.castHom hℓ (ZMod ℓ) j ≠ 0 →
      ZMod.castHom hℓ (ZMod ℓ) k ≠ 0 → i + j + k = 0 →
      e i * (B (ZMod.castHom hℓ (ZMod ℓ) j) + B (ZMod.castHom hℓ (ZMod ℓ) k)) +
        e j * (B (ZMod.castHom hℓ (ZMod ℓ) k) + B (ZMod.castHom hℓ (ZMod ℓ) i)) +
        e k * (B (ZMod.castHom hℓ (ZMod ℓ) i) + B (ZMod.castHom hℓ (ZMod ℓ) j)) = 0)
    {i i' : ZMod y} (hi : ZMod.castHom hℓ (ZMod ℓ) i ≠ 0)
    (hii : ZMod.castHom hℓ (ZMod ℓ) i = ZMod.castHom hℓ (ZMod ℓ) i') : e i = e i' := by
  classical
  have : NeZero ℓ := ⟨fun h => NeZero.ne y (by subst h; simpa using hℓ)⟩
  set π := ZMod.castHom hℓ (ZMod ℓ) with hπ
  have hB0 : B 0 = 0 := by
    have := hBodd 0
    simp at this
    linarith
  by_cases hBr : B (π i) ≠ 0
  · have h1 := heB i hi
    have h2 := heB i' (hii ▸ hi)
    rw [← hii] at h2
    have := mul_right_cancel₀ hBr (h1.trans h2.symm)
    exact this
  · push Not at hBr
    obtain ⟨s, hs⟩ := hB (π i) hi
    have hs0 : s ≠ 0 := by
      rintro rfl
      apply hs
      rw [hB0, add_zero, hBr]
    have hrs0 : π i + s ≠ 0 := by
      intro h0
      apply hs
      have : s = -(π i) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h0
      rw [h0, hB0, this, hBodd, hBr, neg_zero]
    set Cls : Finset (ZMod y) := Finset.univ.filter (fun j => π j = s) with hCls
    have hmem : ∀ j, j ∈ Cls ↔ π j = s := by intro j; simp [hCls]
    -- the identity at `(i, j, -i-j)` for `j` in the class of `s`
    have key : ∀ i₀, π i₀ = π i → ∀ j ∈ Cls,
        e i₀ * (B s - B (π i + s)) - e j * B (π i + s) + e (-i₀ - j) * B s = 0 := by
      intro i₀ hi₀ j hj
      have hπj := (hmem j).mp hj
      have hk : π (-i₀ - j) = -(π i + s) := by
        rw [map_sub, map_neg, hi₀, hπj]; ring
      have hk0 : π (-i₀ - j) ≠ 0 := by
        rw [hk]; exact neg_ne_zero.mpr hrs0
      have := hcub i₀ j (-i₀ - j) (hi₀ ▸ hi) (by rw [hπj]; exact hs0) hk0 (by ring)
      rw [hk, hπj, hi₀, hBodd, hBr] at this
      linarith
    have hsum : ∀ i₀, π i₀ = π i →
        (Cls.card : ℤ) * (e i₀ * (B s - B (π i + s))) - B (π i + s) * ∑ j ∈ Cls, e j +
          B s * ∑ j ∈ Cls, e (-i₀ - j) = 0 := by
      intro i₀ hi₀
      have := Finset.sum_eq_zero (s := Cls) (fun j hj => key i₀ hi₀ j hj)
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.sum_mul] at this
      linarith
    have hperm : ∑ j ∈ Cls, e (-i' - j) = ∑ j ∈ Cls, e (-i - j) := by
      refine Finset.sum_nbij' (fun j => j + (i' - i)) (fun j => j - (i' - i)) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        rw [hmem] at hj ⊢
        rw [map_add, map_sub, hj, hii]; ring
      · intro j hj
        rw [hmem] at hj ⊢
        rw [map_sub, map_sub, hj, hii]; ring
      · intro j _; ring
      · intro j _; ring
      · intro j _; ring_nf
    have hne : 0 < Cls.card := by
      apply Finset.card_pos.mpr
      refine ⟨(s.val : ZMod y), (hmem _).mpr ?_⟩
      rw [map_natCast, ZMod.natCast_zmod_val]
    have h1 := hsum i rfl
    have h2 := hsum i' hii.symm
    rw [hperm] at h2
    have hd : (Cls.card : ℤ) * ((e i - e i') * (B s - B (π i + s))) = 0 := by linarith
    rcases mul_eq_zero.mp hd with h | h
    · exact absurd h (by exact_mod_cast hne.ne')
    · rcases mul_eq_zero.mp h with h | h
      · linarith
      · exact absurd (sub_eq_zero.mp h) hs

end SkewRibbonAYB
