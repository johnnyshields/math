/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/LowField.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.Form

/-!
# The low field of `lem:two-starts`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:two-starts`): "Use the derivative denoted by a dot with log input `z^p u`,
`u ∈ R_0` over the low field.  It fixes `χ`, the initial and terminal caps, and `ρ`."

* `constSubfield`: the constants of a derivation form a subfield, so a derivation killing a set of
  elements kills the subfield they generate;
* `two_starts_core_low`: the end of `lem:two-starts` when the dichotomy is only known for the
  drivers `u ∈ R_0` with entries in a subfield `F` containing the coefficients of `ρ`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewGluing

section Const

variable {K : Type*} [Field K]

/-- The constants of a derivation form a subfield. -/
def constSubfield (D : Derivation ℤ K K) : Subfield K where
  carrier := {x | D x = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [Derivation.leibniz, ha, hb]; simp
  one_mem' := D.map_one_eq_zero
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero D
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    rw [map_neg, ha, neg_zero]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    rw [Derivation.leibniz_inv, ha, smul_zero]

/-- A derivation killing a set kills the subfield it generates. -/
theorem D_closure (D : Derivation ℤ K K) (S : Set K) (h : ∀ x ∈ S, D x = 0) :
    ∀ x ∈ Subfield.closure S, D x = 0 := fun x hx =>
  (Subfield.closure_le.mpr (fun y hy => h y hy) : Subfield.closure S ≤ constSubfield D) hx

end Const

section Low

variable {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧}

/-- A vector with all coordinates in `F`. -/
def LowVec (F : Subfield K) (u : Fin (w + 1) → K) : Prop := ∀ i, u i ∈ F

/-- The vectors `u_j = e_j - (ρ_j / ρ_w) e_w`, `j < w`, with `ρ_j` coefficients in `F`, are points
of `R_0` over `F` that span `R_0` over `K`. -/
theorem span_low (F : Subfield K) (hW : constantCoeff W ≠ 0)
    (hρF : ∀ j, rhoRow w W j ∈ F) (a : Fin (w + 1) → K)
    (h : ∀ u, LowVec F u → rhoRow w W ⬝ᵥ u = 0 → a ⬝ᵥ u = 0) {x : Fin (w + 1) → K}
    (hx : rhoRow w W ⬝ᵥ x = 0) : a ⬝ᵥ x = 0 := by
  have hc : rhoRow w W (Fin.last w) = constantCoeff W := by simp [rhoRow]
  set c := constantCoeff W with hcdef
  set uB : Fin (w + 1) → Fin (w + 1) → K := fun j =>
    Pi.single j 1 - (rhoRow w W j / c) • Pi.single (Fin.last w) 1 with huB
  have hF : ∀ j, LowVec F (uB j) := by
    intro j i
    have hρc : rhoRow w W j / c ∈ F := by
      refine F.div_mem (hρF j) ?_
      rw [← hc]; exact hρF _
    simp only [huB, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    refine F.sub_mem ?_ (F.mul_mem hρc ?_) <;> split_ifs <;> simp
  have hρ : ∀ j, rhoRow w W ⬝ᵥ uB j = 0 := by
    intro j
    simp only [huB, dotProduct_sub, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]
    rw [hc]; field_simp; ring
  have e1 : ∀ j, a ⬝ᵥ uB j = a j - (rhoRow w W j / c) * a (Fin.last w) := by
    intro j
    simp only [huB, dotProduct_sub, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]
  have hsum : ∑ j ∈ Finset.univ.erase (Fin.last w),
      x j * (a j - (rhoRow w W j / c) * a (Fin.last w)) = 0 := Finset.sum_eq_zero fun j _ => by
    rw [← e1, h _ (hF j) (hρ j), mul_zero]
  have hs : ∑ j ∈ Finset.univ.erase (Fin.last w), rhoRow w W j * x j +
      c * x (Fin.last w) = 0 := by
    have : ∑ j, rhoRow w W j * x j = 0 := hx
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (Fin.last w)), hc] at this
    exact this
  have hax : a ⬝ᵥ x = ∑ j ∈ Finset.univ.erase (Fin.last w), a j * x j +
      a (Fin.last w) * x (Fin.last w) := by
    rw [dotProduct, ← Finset.sum_erase_add _ _ (Finset.mem_univ (Fin.last w))]
  rw [hax]
  have h1 : ∑ j ∈ Finset.univ.erase (Fin.last w), x j * (a j - (rhoRow w W j / c) * a (Fin.last w))
      = ∑ j ∈ Finset.univ.erase (Fin.last w), a j * x j -
        (∑ j ∈ Finset.univ.erase (Fin.last w), rhoRow w W j * x j) / c * a (Fin.last w) := by
    rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1] at hsum
  have hs' : ∑ j ∈ Finset.univ.erase (Fin.last w), rhoRow w W j * x j = -(c * x (Fin.last w)) := by
    linear_combination hs
  rw [hs'] at hsum
  have hc0 : c ≠ 0 := hW
  field_simp at hsum
  linear_combination hsum

/-- **The end of `lem:two-starts` from the dichotomy on the drivers over a subfield.**  If the
coefficients of `ρ` lie in `F` and for every `u ∈ R_0` with entries in `F` either
`ρ(u Δ_+ u) = 0` or `π Δ_+ u = 0`, then `π Δ_+|_{R_0} = 0`. -/
theorem two_starts_core_low [CharZero K] (F : Subfield K) (hW : constantCoeff W ≠ 0)
    (hρF : ∀ j, rhoRow w W j ∈ F)
    (Dp Dm : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hstar : adj (gram w W) Dp = -Dm)
    (hpair : ∀ x, rhoRow w W ⬝ᵥ x = 0 → InKe w ((Dp + Dm) *ᵥ x))
    (hquad : ∀ u, LowVec F u → rhoRow w W ⬝ᵥ u = 0 → bilG W u (Dp *ᵥ u) ≠ 0 →
      InKe w (Dp *ᵥ u)) :
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → InKe w (Dp *ᵥ x) := by
  have hq : ∀ u, LowVec F u → rhoRow w W ⬝ᵥ u = 0 → bilG W u (Dp *ᵥ u) = 0 := by
    intro u hF hu
    by_contra hne
    obtain ⟨c, hc⟩ := hquad u hF hu hne
    rw [hc, bilG_smul_e0, hu, mul_zero] at hne
    exact hne rfl
  have hbilF : ∀ x y, LowVec F x → LowVec F y → rhoRow w W ⬝ᵥ x = 0 → rhoRow w W ⬝ᵥ y = 0 →
      bilG W x (Dp *ᵥ y) = 0 := by
    intro x y hFx hFy hx hy
    have hxy : rhoRow w W ⬝ᵥ (x + y) = 0 := by rw [dotProduct_add, hx, hy, add_zero]
    have h0 := hq (x + y) (fun i => F.add_mem (hFx i) (hFy i)) hxy
    rw [Matrix.mulVec_add, bilG_add_right, bilG_add_left, bilG_add_left, hq x hFx hx, hq y hFy hy,
      symm_of_paired hW Dp Dm hstar hpair hx hy] at h0
    have h2 : (2 : K) * bilG W y (Dp *ᵥ x) = 0 := by linear_combination h0
    have h3 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [symm_of_paired hW Dp Dm hstar hpair hx hy]
    exact h3
  -- first argument over `K`
  have hbil1 : ∀ x y, rhoRow w W ⬝ᵥ x = 0 → LowVec F y → rhoRow w W ⬝ᵥ y = 0 →
      bilG W x (Dp *ᵥ y) = 0 := by
    intro x y hx hFy hy
    have := span_low F hW hρF ((gram w W) *ᵥ (Dp *ᵥ y)) (fun u hFu hu => by
      rw [dotProduct_comm]; exact hbilF u y hFu hFy hu hy) hx
    unfold bilG
    rw [dotProduct_comm]; exact this
  have hbil : ∀ x y, rhoRow w W ⬝ᵥ x = 0 → rhoRow w W ⬝ᵥ y = 0 →
      bilG W x (Dp *ᵥ y) = 0 := by
    intro x y hx hy
    have := span_low F hW hρF (Matrix.vecMul x ((gram w W) * Dp)) (fun u hFu hu => by
      have h1 := hbil1 x u hx hFu hu
      unfold bilG at h1
      rwa [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec] at h1) hy
    unfold bilG
    rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    exact this
  intro y hy
  exact eq_smul_e0_of_orth hW _ fun x hx => hbil x y hx hy

end Low

end SkewRestorationClock.Cell
