/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwistRows.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.Gridded
import SkewRestorationClock.Operators.Projection
import SkewRestorationClock.Operators.HeadBlocks

/-!
# Positive rows of a head are unchanged by a gridded gauge

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, second sentence: "both triangular multipliers for `P` use the same already
extended ratio") and `lem:strip`.

`twist_rows`: let `P` be a matrix on `Fin (m + 1)` whose rows `1, …, w` of every head window `k' p`,
`k' ≤ k`, have no input beyond the window (`ext P (k' p + i) l = 0` for `l ≥ k' p + w + 1`), and let `r`
be a series with constant term one gridded below `k p + w + 1`.  Then the rows `1, …, w` of the head
block at `k p` of `M_{1/r} P M_r` are those of `P`: every other term of the double sum has a row in the
window of an earlier head and an input beyond it.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewRestorationClock.Operators PowerSeries Matrix

variable {K : Type*} [Field K]

theorem twist_rows {m p w k g : ℕ} {P : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {r : K⟦X⟧}
    (hp : 0 < p) (hwp : w < p) (hr0 : constantCoeff r = 1)
    (hgr : GriddedBelow p (k * p + w + 1) r)
    (hlow : ∀ a b : ℕ, a < g → g ≤ b → Operators.ext P a b = 0)
    (hNL : ∀ k' ≤ k, ∀ i : ℕ, 1 ≤ i → i ≤ w → ∀ l : ℕ, g + k' * p + w + 1 ≤ l →
      Operators.ext P (g + k' * p + i) l = 0)
    (hk : g + k * p + w < m + 1) :
    ∀ i : Fin (w + 1), i ≠ 0 → ∀ i' : Fin (w + 1),
      Operators.blk (mulMat m r⁻¹ * P * mulMat m r) (g + k * p) (g + k * p) (w + 1) i i' =
        Operators.blk P (g + k * p) (g + k * p) (w + 1) i i' := by
  intro i hi i'
  have hi1 : 1 ≤ (i : ℕ) := by
    rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · exact absurd (Fin.ext h) hi
    · exact h
  have hiw := i.2
  have hi'w := i'.2
  have hinv : GriddedBelow p (k * p + w + 1) r⁻¹ := hgr.inv hp.ne' (by rw [hr0]; exact one_ne_zero)
  have hr0' : constantCoeff r⁻¹ = 1 := by rw [PowerSeries.constantCoeff_inv, hr0]; simp
  set X : ℕ := g + k * p + i with hX
  set Z : ℕ := g + k * p + i' with hZ
  have hXm : X < m + 1 := by omega
  have hZm : Z < m + 1 := by omega
  simp only [Operators.blk, Matrix.of_apply]
  rw [Operators.ext_fin (mulMat m r⁻¹ * P * mulMat m r) ⟨X, hXm⟩ ⟨Z, hZm⟩,
    Operators.ext_fin P ⟨X, hXm⟩ ⟨Z, hZm⟩]
  have hP0 : ∀ (a b : Fin (m + 1)) (k' : ℕ), k' ≤ k → ∀ i0 : ℕ, 1 ≤ i0 → i0 ≤ w →
      (a : ℕ) = g + k' * p + i0 → g + k' * p + w + 1 ≤ (b : ℕ) → P a b = 0 := by
    intro a b k' hk' i0 h1 h2 ha hb
    have e := Operators.ext_fin P a b
    rw [ha] at e
    rw [← e]
    exact hNL k' hk' i0 h1 h2 _ hb
  have key : ∀ a b : Fin (m + 1), (mulMat m r⁻¹) ⟨X, hXm⟩ a * P a b * (mulMat m r) b ⟨Z, hZm⟩ =
      if a = ⟨X, hXm⟩ ∧ b = ⟨Z, hZm⟩ then P a b else 0 := by
    intro a b
    by_cases hab : a = ⟨X, hXm⟩ ∧ b = ⟨Z, hZm⟩
    · obtain ⟨rfl, rfl⟩ := hab
      simp only [mulMat_apply, le_refl, if_true, Nat.sub_self, and_self, coeff_zero_eq_constantCoeff_apply,
        hr0', hr0, one_mul, mul_one]
    · rw [if_neg hab]
      simp only [mulMat_apply]
      by_cases ha : (a : ℕ) ≤ X
      · by_cases hb : Z ≤ (b : ℕ)
        · simp only [ha, hb, if_true]
          by_cases hag : (a : ℕ) < g
          · have e := Operators.ext_fin P a b
            have h0 := hlow (a : ℕ) (b : ℕ) hag (by omega)
            rw [← e, h0]; simp
          by_cases hd : (a : ℕ) = X
          · have hae : a = ⟨X, hXm⟩ := Fin.ext hd
            have hbe : (b : ℕ) ≠ Z := fun h => hab ⟨hae, Fin.ext h⟩
            by_cases hbig : g + k * p + w + 1 ≤ (b : ℕ)
            · rw [hP0 a b k le_rfl i hi1 (by omega) (by omega) hbig]; simp
            · have hnd : ¬ p ∣ ((b : ℕ) - Z) := by
                rintro ⟨q, hq⟩
                have hq1 : 1 ≤ q := by
                  rcases Nat.eq_zero_or_pos q with h0 | h0
                  · exfalso; apply hbe; subst h0; omega
                  · exact h0
                have : p ≤ p * q := Nat.le_mul_of_pos_right p hq1
                omega
              rw [hgr ((b : ℕ) - Z) (by omega) hnd]; simp
          · have hdlt : (a : ℕ) < X := by omega
            by_cases hnd : p ∣ (X - (a : ℕ))
            · obtain ⟨s', hs'⟩ := hnd
              have hs1 : 1 ≤ s' := by
                rcases Nat.eq_zero_or_pos s' with h0 | h0
                · exfalso; subst h0; omega
                · exact h0
              by_cases hsk : s' ≤ k
              · have hae : (a : ℕ) = g + (k - s') * p + i := by
                  have : (k - s') * p = k * p - s' * p := Nat.sub_mul k s' p
                  have : s' * p ≤ k * p := Nat.mul_le_mul_right p hsk
                  have : p * s' = s' * p := by ring
                  omega
                by_cases hbig : g + (k - s') * p + w + 1 ≤ (b : ℕ)
                · rw [hP0 a b (k - s') (by omega) i hi1 (by omega) hae hbig]; simp
                · exfalso
                  have : g + (k - s') * p + p ≤ g + k * p := by
                    have : k * p = (k - s') * p + s' * p := by
                      rw [← Nat.add_mul]; congr 1; omega
                    have : p ≤ s' * p := Nat.le_mul_of_pos_left p hs1
                    omega
                  omega
              · have hlt : (a : ℕ) < g := by
                  have : k + 1 ≤ s' := by omega
                  have : (k + 1) * p ≤ s' * p := Nat.mul_le_mul_right p this
                  have : (k + 1) * p = k * p + p := by ring
                  have : p * s' = s' * p := by ring
                  omega
                have e := Operators.ext_fin P a b
                have h0 := hlow (a : ℕ) (b : ℕ) hlt (by omega)
                rw [← e, h0]; simp
            · rw [hinv (X - (a : ℕ)) (by omega) hnd]; simp
        · simp [hb]
      · simp [ha]
  have hsum : ∀ (Q : Fin (m + 1) → Fin (m + 1) → K),
      (∀ a b, Q a b = if a = ⟨X, hXm⟩ ∧ b = ⟨Z, hZm⟩ then P a b else 0) →
      ∑ b, ∑ a, Q a b = P ⟨X, hXm⟩ ⟨Z, hZm⟩ := by
    intro Q hQ
    simp only [hQ]
    rw [Finset.sum_eq_single (⟨Z, hZm⟩ : Fin (m + 1))]
    · rw [Finset.sum_eq_single (⟨X, hXm⟩ : Fin (m + 1))]
      · simp
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  exact hsum (fun a b => (mulMat m r⁻¹) ⟨X, hXm⟩ a * P a b * (mulMat m r) b ⟨Z, hZm⟩) key

end SkewRestorationClock.Grid
