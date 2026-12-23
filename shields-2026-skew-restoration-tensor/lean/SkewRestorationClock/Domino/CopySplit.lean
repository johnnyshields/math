/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CopySplit.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.CopyColumn

/-!
# The border term of a component through the lower gauges

Formalizes `shields-2026-skew-restoration-clock.tex`, «A component enclosing the first active row»
(`lem:ceiling`, `eq:copy`): "On this component the full border term of the normalized two-sided
inverse is `R_V ⊗ rev R_{V'} / χ` ... The remainder is the intrinsic proper two-sided inverse."

For the component `[g, y]` of `L` (`CompData`) and lower triangular gauges `A`, `B`, the block of
`C = A L B` on `[g, y]` is the intrinsic part `I = A (compInv L g y) B` plus a rank one term, and
the rank one term is expressed through the column `y` and the row `g` of `C` itself
(`block_split`):
`C(x, z) = I(x, z) + C(x, y) C(g, z) / C(g, y)`, with `I` vanishing on the row `g` and the
column `y`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators Matrix Finset

variable {K : Type*} [Field K] {n : ℕ} {M L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
  {g y : Fin n}

section Zero

theorem lower_mul_zero_row {A X : Matrix (Fin n) (Fin n) K} (hA : IsLower A) {g x : Fin n}
    (hx : x ≤ g) (hX : ∀ a, a ≤ g → ∀ b, X a b = 0) (b : Fin n) : (A * X) x b = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun a _ => by
    by_cases ha : a ≤ x
    · rw [hX a (le_trans ha hx) b, mul_zero]
    · rw [hA x a (not_le.mp ha), zero_mul]

theorem mul_lower_zero_col {X B : Matrix (Fin n) (Fin n) K} (hB : IsLower B) {y z : Fin n}
    (hz : y ≤ z) (hX : ∀ a b, y ≤ b → X a b = 0) (a : Fin n) : (X * B) a z = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ => by
    by_cases hk : z ≤ k
    · rw [hX a k (le_trans hz hk), zero_mul]
    · rw [hB k z (not_le.mp hk), mul_zero]

theorem CompData.compInv_row_le (h : CompData M L C I g y) {a : Fin n} (ha : a ≤ g)
    (b : Fin n) : compInv L g y a b = 0 := by
  by_cases hlt : a < g
  · exact compInv_apply_of_not_mem_left
      (fun hm => absurd (Finset.mem_Icc.mp hm).1 (not_le.mpr hlt)) b
  · have hag : a = g := le_antisymm ha (not_lt.mp hlt)
    rw [hag]
    by_cases hb : b ∈ Icc g y
    · rw [compInv_apply_of_mem h.g_mem hb]
      have := h.ne
      field_simp
      ring
    · exact compInv_apply_of_not_mem_right hb _

theorem CompData.compInv_col_ge (h : CompData M L C I g y) {b : Fin n} (hb : y ≤ b)
    (a : Fin n) : compInv L g y a b = 0 := by
  by_cases hlt : y < b
  · exact compInv_apply_of_not_mem_right
      (fun hm => absurd (Finset.mem_Icc.mp hm).2 (not_le.mpr hlt)) a
  · have hby : b = y := le_antisymm (not_lt.mp hlt) hb
    rw [hby]
    by_cases ha : a ∈ Icc g y
    · rw [compInv_apply_of_mem ha h.y_mem]
      have := h.ne
      field_simp
      ring
    · exact compInv_apply_of_not_mem_left ha _

end Zero

/-- **The block of `A L B` is the intrinsic part plus a rank one term** expressed by the column `y`
and the row `g` of `A L B`. -/
theorem CompData.block_split (h : CompData M L C I g y) {A B : Matrix (Fin n) (Fin n) K}
    (hA : IsLower A) (hB : IsLower B) (hC : (A * L * B) g y ≠ 0) {x z : Fin n}
    (hx : x ∈ Icc g y) (hz : z ∈ Icc g y) :
    (A * L * B) x z = (A * compInv L g y * B) x z +
      (A * L * B) x y * (A * L * B) g z / (A * L * B) g y := by
  classical
  have hκ := h.ne
  -- the block restriction of `L`
  set L0 : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun a b => if a ∈ Icc g y ∧ b ∈ Icc g y then L a b else 0 with hL0
  -- entries of `L - L0` outside the block rows `≤ x'` and columns `≥ z'` vanish
  have hN : ∀ {x' z' : Fin n}, x' ∈ Icc g y → z' ∈ Icc g y → ∀ a b : Fin n, a ≤ x' → z' ≤ b →
      (L - L0) a b = 0 := by
    intro x' z' hx' hz' a b ha hb
    have hx'y := (Finset.mem_Icc.mp hx').2
    have hz'g := (Finset.mem_Icc.mp hz').1
    simp only [hL0, Matrix.sub_apply, Matrix.of_apply]
    by_cases hab : a ∈ Icc g y ∧ b ∈ Icc g y
    · rw [if_pos hab, sub_self]
    · rw [if_neg hab, sub_zero]
      by_cases hag : a < g
      · exact h.cutL a b hag (le_trans hz'g hb)
      · have hay : a ≤ y := le_trans ha hx'y
        have hamem : a ∈ Icc g y := Finset.mem_Icc.mpr ⟨not_lt.mp hag, hay⟩
        have hbmem : ¬ b ∈ Icc g y := fun hb' => hab ⟨hamem, hb'⟩
        have : y < b := by
          rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hbmem
          rcases hbmem with hlt | hlt
          · exact absurd (le_trans hz'g hb) (not_le.mpr hlt)
          · exact hlt
        exact h.cutR a b hay this
  have hzero : ∀ {x' z' : Fin n}, x' ∈ Icc g y → z' ∈ Icc g y →
      (A * L * B) x' z' = (A * L0 * B) x' z' := by
    intro x' z' hx' hz'
    have h1 : (A * (L - L0) * B) x' z' = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      by_cases hk : z' ≤ k
      · refine Finset.sum_eq_zero fun a _ => ?_
        by_cases ha : a ≤ x'
        · rw [hN hx' hz' a k ha hk]; ring
        · rw [hA x' a (not_le.mp ha)]; ring
      · simp [hB k z' (not_le.mp hk)]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, sub_eq_zero] at h1
    exact h1
  -- the block restriction is the proper inverse plus a rank one matrix
  set u : Fin n → K := fun a => if a ∈ Icc g y then L a y / L g y else 0 with hu
  set w : Fin n → K := fun b => if b ∈ Icc g y then L g b else 0 with hw
  have hdec : L0 = compInv L g y + Matrix.vecMulVec u w := by
    ext a b
    simp only [hL0, Matrix.of_apply, Matrix.add_apply, Matrix.vecMulVec_apply, hu, hw]
    by_cases ha : a ∈ Icc g y
    · by_cases hb : b ∈ Icc g y
      · rw [if_pos ⟨ha, hb⟩, compInv_apply_of_mem ha hb, if_pos ha, if_pos hb]
        field_simp
        ring
      · rw [if_neg (fun hh => hb hh.2), compInv_apply_of_not_mem_right hb, if_neg hb]
        simp
    · rw [if_neg (fun hh => ha hh.1), compInv_apply_of_not_mem_left ha, if_neg ha]
      simp
  have hrank : ∀ x' z' : Fin n, (A * L0 * B) x' z' = (A * compInv L g y * B) x' z' +
      (A *ᵥ u) x' * (w ᵥ* B) z' := by
    intro x' z'
    rw [hdec, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul, Matrix.vecMulVec_apply]
  have hgmem : g ∈ Icc g y := h.g_mem
  have hymem : y ∈ Icc g y := h.y_mem
  -- the intrinsic part vanishes on the row `g` and the column `y`
  have hIg : ∀ b, (A * compInv L g y * B) g b = 0 := by
    intro b
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [lower_mul_zero_row hA le_rfl (fun a ha b' => h.compInv_row_le ha b') k, zero_mul]
  have hIy : ∀ a, (A * compInv L g y * B) a y = 0 :=
    mul_lower_zero_col hB le_rfl (fun a b hb => by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by rw [h.compInv_col_ge hb k, mul_zero])
  rw [hzero hx hz, hrank]
  have e1 : (A * L * B) x y = (A *ᵥ u) x * (w ᵥ* B) y := by
    rw [hzero hx hymem, hrank, hIy, zero_add]
  have e2 : (A * L * B) g z = (A *ᵥ u) g * (w ᵥ* B) z := by
    rw [hzero hgmem hz, hrank, hIg, zero_add]
  have e3 : (A * L * B) g y = (A *ᵥ u) g * (w ᵥ* B) y := by
    rw [hzero hgmem hymem, hrank, hIg, zero_add]
  rw [e1, e2]
  rw [e3] at hC ⊢
  have h1 : (A *ᵥ u) g ≠ 0 := left_ne_zero_of_mul hC
  have h2 : (w ᵥ* B) y ≠ 0 := right_ne_zero_of_mul hC
  field_simp

end SkewRestorationClock.Domino
