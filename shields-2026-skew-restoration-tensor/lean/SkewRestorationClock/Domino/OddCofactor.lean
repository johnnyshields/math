/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OddCofactor.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.OddFeas
import SkewRestorationClock.Domino.SquareFeasible
import SkewRestorationClock.Domino.PaddedTwist

/-!
# Entries of a padded inverse of the Toeplitz matrix of `exp`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "The complementary minor deleting column `i` and row `y` is
feasible, so `L_{i,y} ≠ 0`", and the vanishing of the entries of `L` beyond a cut of the weak
height.

Let `L` be a padded inverse of `Mq p` on `(C, I)` over `ℚ`.

* `feas_of_padded`: `Feas C I`.
* `L_ne_zero_of_feas`: if deleting column `c` and row `i` leaves a feasible pair, `L c i ≠ 0`.
* `L_eq_zero_of_cut`: if the weak height vanishes at some `x` with `c ≤ x < i`, `L c i = 0`.
* `schur_padded`: the proper inverse `L₁ = L - L_{·r} L_{z·} / L_{zr}` is a padded inverse on
  `(C \ z, I \ r)`.
* `proj_ne_zero`: for a padded inverse `L₁` on `(C₁, I₁)`, `i ∈ C₁`, `j ∉ C₁`, if replacing `i` by `j`
  leaves a feasible pair then `(L₁ Mq)_{ij} ≠ 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Finset Matrix SkewRestorationClock.Operators

variable {p : ℕ}

theorem cnt_filter {S : Finset (Fin p)} (x y : ℕ) :
    cnt (S.filter fun c : Fin p => (c : ℕ) ≤ x) y = cnt S (min x y) := by
  unfold cnt
  rw [Finset.filter_filter]
  congr 1
  exact Finset.filter_congr (fun z _ => by rw [le_min_iff])

theorem feas_of_padded {L : Matrix (Fin p) (Fin p) ℚ} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (Mq p) L C I) : Feas C I := by
  have hcard : I.card = C.card := SkewRestorationClock.Domino.IsPaddedInverse.card_eq hL
  have hs := sorted_le_of_paddedInverse hL (fun i c h => Mq_eq_zero (by exact_mod_cast h)) hcard
  exact ⟨hcard.symm, fun x => feas_of_sorted (rfl : C.card = C.card) hcard hs x⟩

theorem L_ne_zero_of_feas {L : Matrix (Fin p) (Fin p) ℚ} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (Mq p) L C I) {c i : Fin p} (hc : c ∈ C) (hi : i ∈ I)
    (hF : Feas (C.erase c) (I.erase i)) : L c i ≠ 0 := by
  classical
  intro h0
  have hw : ∀ c', c' ∉ C.erase c → (fun c' => L c' i) c' = 0 := by
    intro c' hc'
    by_cases hcc : c' = c
    · subst hcc; exact h0
    · exact hL.row_eq_zero c' (fun hcC => hc' (mem_erase.mpr ⟨hcc, hcC⟩)) i
  have hker : ∀ i' ∈ I.erase i, ∑ c', Mq p i' c' * (fun c' => L c' i) c' = 0 := by
    intro i' hi'
    have := hL.mul_apply_right i' i
    rw [Matrix.mul_apply] at this
    simp only [mem_erase] at hi'
    rw [this, hL.right i' hi'.2 i hi, if_neg hi'.1]
  have := inj_of_feas hF (fun c' => L c' i) hw hker
  have h1 := hL.right i hi i hi
  rw [if_pos rfl] at h1
  have : ∀ c', L c' i = 0 := fun c' => congrFun this c'
  simp [this] at h1

theorem L_eq_zero_of_cut {L : Matrix (Fin p) (Fin p) ℚ} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (Mq p) L C I) {c i : Fin p} (hi : i ∈ I) {x : ℕ}
    (hcx : (c : ℕ) ≤ x) (hxi : x < (i : ℕ)) (hx : cnt I x = cnt C x) : L c i = 0 := by
  classical
  have hF := feas_of_padded hL
  set Cle := C.filter fun c : Fin p => (c : ℕ) ≤ x with hCle
  set Ile := I.filter fun c : Fin p => (c : ℕ) ≤ x with hIle
  have hFle : Feas Cle Ile := by
    refine ⟨?_, fun y => ?_⟩
    · have := hx; unfold cnt at this; exact this.symm
    · rw [hCle, hIle, cnt_filter, cnt_filter]
      by_cases hy : y ≤ x
      · rw [min_eq_right hy]; exact hF.2 y
      · push Not at hy
        rw [min_eq_left hy.le, hx]
  let w : Fin p → ℚ := fun c' => if (c' : ℕ) ≤ x then L c' i else 0
  have hw : ∀ c', c' ∉ Cle → w c' = 0 := by
    intro c' hc'
    simp only [w]
    split_ifs with h
    · exact hL.row_eq_zero c' (fun hc => hc' (by rw [hCle]; exact mem_filter.mpr ⟨hc, h⟩)) i
    · rfl
  have hker : ∀ i' ∈ Ile, ∑ c', Mq p i' c' * w c' = 0 := by
    intro i' hi'
    rw [hIle, mem_filter] at hi'
    have h1 := hL.mul_apply_right i' i
    rw [Matrix.mul_apply] at h1
    have h2 := hL.right i' hi'.1 i hi
    have hne : i' ≠ i := by
      intro h; subst h; omega
    have h3 : ∑ c', Mq p i' c' * w c' = ∑ c', Mq p i' c' * L c' i := by
      refine Finset.sum_congr rfl fun c' _ => ?_
      simp only [w]
      split_ifs with h
      · rfl
      · rw [Mq_eq_zero (by omega), zero_mul, zero_mul]
    rw [h3, h1, h2, if_neg hne]
  have := inj_of_feas hFle w hw hker
  have := congrFun this c
  simpa [w, hcx] using this

/-- **The proper inverse**: deleting column `z` and row `r` of a padded inverse with `L z r ≠ 0`. -/
noncomputable def schurL (L : Matrix (Fin p) (Fin p) ℚ) (z r : Fin p) : Matrix (Fin p) (Fin p) ℚ :=
  Matrix.of fun c i => L c i - L c r * L z i / L z r

theorem schur_padded {L : Matrix (Fin p) (Fin p) ℚ} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (Mq p) L C I) {z r : Fin p} (hzr : L z r ≠ 0) :
    IsPaddedInverse (Mq p) (schurL L z r) (C.erase z) (I.erase r) := by
  classical
  have hz : z ∈ C := by
    by_contra h; exact hzr (hL.row_eq_zero z h r)
  have hr : r ∈ I := by
    by_contra h; exact hzr (hL.col_eq_zero z r h)
  have hrow1 : ∀ i, schurL L z r z i = 0 := by
    intro i; simp only [schurL, Matrix.of_apply]; field_simp; ring
  have hcol1 : ∀ c, schurL L z r c r = 0 := by
    intro c; simp only [schurL, Matrix.of_apply]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc i
    by_cases hcz : c = z
    · subst hcz; exact hrow1 i
    · have hcC : c ∉ C := fun h => hc (mem_erase.mpr ⟨hcz, h⟩)
      simp only [schurL, Matrix.of_apply]
      rw [hL.row_eq_zero c hcC i, hL.row_eq_zero c hcC r]; ring
  · intro c i hi
    by_cases hir : i = r
    · subst hir; exact hcol1 c
    · have hiI : i ∉ I := fun h => hi (mem_erase.mpr ⟨hir, h⟩)
      simp only [schurL, Matrix.of_apply]
      rw [hL.col_eq_zero c i hiI, hL.col_eq_zero z i hiI]; ring
  · intro c hc c' hc'
    rw [mem_erase] at hc hc'
    rw [Finset.sum_erase _ (by rw [hcol1, zero_mul])]
    have e : ∑ i ∈ I, schurL L z r c i * Mq p i c' =
        ∑ i ∈ I, L c i * Mq p i c' - (L c r / L z r) * ∑ i ∈ I, L z i * Mq p i c' := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [schurL, Matrix.of_apply]; ring
    rw [e, hL.left c hc.2 c' hc'.2, hL.left z hz c' hc'.2, if_neg (Ne.symm hc'.1), mul_zero,
      sub_zero]
  · intro i hi i' hi'
    rw [mem_erase] at hi hi'
    rw [Finset.sum_erase _ (by rw [hrow1, mul_zero])]
    have e : ∑ c ∈ C, Mq p i c * schurL L z r c i' =
        ∑ c ∈ C, Mq p i c * L c i' - (L z i' / L z r) * ∑ c ∈ C, Mq p i c * L c r := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [schurL, Matrix.of_apply]; ring
    rw [e, hL.right i hi.2 i' hi'.2, hL.right i hi.2 r hr, if_neg hi.1, mul_zero, sub_zero]

/-- **A nonzero entry of the projection**: for a padded inverse `L₁` on `(C₁, I₁)`, `i ∈ C₁`,
`j ∉ C₁`, if replacing the column `i` by `j` leaves a feasible pair then `(L₁ Mq)_{ij} ≠ 0`. -/
theorem proj_ne_zero {L₁ : Matrix (Fin p) (Fin p) ℚ} {C₁ I₁ : Finset (Fin p)}
    (hL : IsPaddedInverse (Mq p) L₁ C₁ I₁) {i j : Fin p} (hi : i ∈ C₁) (hj : j ∉ C₁)
    (hF : Feas (insert j (C₁.erase i)) I₁) : (L₁ * Mq p) i j ≠ 0 := by
  classical
  intro h0
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  let w : Fin p → ℚ := fun c => (L₁ * Mq p) c j - if c = j then 1 else 0
  have hw : ∀ c, c ∉ insert j (C₁.erase i) → w c = 0 := by
    intro c hc
    simp only [mem_insert, mem_erase, not_or, not_and] at hc
    simp only [w]
    rw [if_neg hc.1]
    by_cases hci : c = i
    · subst hci; rw [h0]; simp
    · have hcC : c ∉ C₁ := fun h => hc.2 hci h
      rw [Matrix.mul_apply]
      simp [hL.row_eq_zero c hcC]
  have hker : ∀ i' ∈ I₁, ∑ c, Mq p i' c * w c = 0 := by
    intro i' hi'
    have e : ∑ c, Mq p i' c * w c =
        ((Mq p * (L₁ * Mq p)) i' j) - Mq p i' j := by
      simp only [w, mul_sub, Finset.sum_sub_distrib, Matrix.mul_apply]
      congr 1
      simp [Finset.sum_ite_eq]
    rw [e, ← Matrix.mul_assoc, Matrix.mul_apply]
    have hM : ∀ i'' : Fin p, (Mq p * L₁) i' i'' = if i' = i'' ∧ i'' ∈ I₁ then 1 else 0 := by
      intro i''
      rw [hL.mul_apply_right]
      by_cases h2 : i'' ∈ I₁
      · rw [hL.right i' hi' i'' h2]; simp [h2]
      · simp [h2, hL.col_eq_zero _ i'' h2]
    simp only [hM]
    rw [Finset.sum_eq_single i' (fun b _ hb => by simp [Ne.symm hb])
      (fun h => absurd (mem_univ _) h)]
    simp [hi']
  have := inj_of_feas hF w hw hker
  have hjj := congrFun this j
  simp only [w, Pi.zero_apply, if_true, Matrix.mul_apply, hL.row_eq_zero j hj, zero_mul,
    Finset.sum_const_zero] at hjj
  norm_num at hjj

end SkewRestorationClock.Domino
