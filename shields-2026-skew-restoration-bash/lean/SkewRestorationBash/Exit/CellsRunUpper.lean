/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsRunEnergy
import SkewRestorationBash.Exit.OneTailBoundaryUpper

/-!
# A run of head windows is strictly lower triangular

If the mate's head windows agree with the constant source windows at the first grid of a free
segment and at its last, no entry on or above the diagonal of any difference in the segment is
nonzero.
The greatest offset `m` of a nonzero entry would be stationary along the segment: zero energy against
the shift by `m` forces the offset-`m` diagonal of every increment to vanish, and the first difference
is zero.  Descending from the offset `w` to the diagonal (the shift by zero, whose self response is
the paired identity at the raw zero), every offset vanishes.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- No entry on or above the diagonal of a difference of head windows in a free run is nonzero. -/
theorem cells_run_upper_zero {F H : Diagram} {n p w b L : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < p) (hb : 1 ≤ b)
    (hsz : (b + L) * p + 0 + (w + 1) ≤ n + 1)
    (hfree : ∀ g, (g = 1 ∨ (b ≤ g ∧ g ≤ b + L)) →
      FreeAt H p w g ∧ FreeAt (rotate H) p w g ∧ FreeAt F p w g ∧ FreeAt (rotate F) p w g)
    (hF₁ : ∀ i ≤ L, headWin hFT p w (b + i) = headWin hFT p w b)
    (hF₂ : ∀ i ≤ L, headWin hFrT p w (b + i) = headWin hFrT p w b)
    (h₀ : headWin hHT p w b = headWin hFT p w b)
    (h₁ : headWin hHT p w (b + L) = headWin hFT p w (b + L)) :
    ∀ i ≤ L, ∀ x y : Fin (w + 1), x.val ≤ y.val →
      (headWin hHT p w (b + i) - headWin hFT p w (b + i)) x y = 0 := by
  haveI : IsFormallyReal CohField := coh_field_isFormallyReal
  let X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
    fun g => headWin hHT p w g - headWin hFT p w g
  have hQ : ∀ k, k ≤ w → ∀ i ≤ L, ∀ x y : Fin (w + 1), x.val + (w - k) < y.val →
      X (b + i) x y = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ i _ x y hxy
      have := y.isLt
      omega
    | succ k ih =>
      intro hk i hi x y hxy
      obtain ⟨m, hmk⟩ : ∃ m, m = w - k := ⟨_, rfl⟩
      have hm1 : 1 ≤ m := by omega
      have hmw : m ≤ w := by omega
      have ihk : ∀ i ≤ L, ∀ x y : Fin (w + 1), x.val + m < y.val → X (b + i) x y = 0 := by
        intro i hi x y h
        exact ih (by omega) i hi x y (by omega)
      let a : Fin (w + 1) := ⟨m, by omega⟩
      have hav : a.val = m := rfl
      have hen := cells_run_energy hF hH hwhole hFT hFrT hHT hHrT a hp hb hsz
        hfree hF₁ hF₂ h₀ h₁
      let T := ordinaryStrideShift CohField (w + 1) a.val
      let Δ : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
        fun i => X (b + i + 1) - X (b + i)
      have hlow : ∀ i < L, ∀ u v : Fin (w + 1), u < v → (T * Δ i) u v = 0 := by
        intro i hi u v huv
        have huv' : u.val < v.val := huv
        rw [bnd_shift_apply_mul]
        by_cases hmu : a.val ≤ u.val
        · rw [dif_pos hmu]
          have h1 : X (b + i + 1) ⟨u.val - a.val, by omega⟩ v = 0 := ihk (i + 1) (by omega) ⟨u.val - a.val, by omega⟩ v
            (by change u.val - a.val + m < v.val; rw [hav] at hmu ⊢; omega)
          have h2 := ihk i (by omega) ⟨u.val - a.val, by omega⟩ v
            (by change u.val - a.val + m < v.val; rw [hav] at hmu ⊢; omega)
          simp only [Δ, Matrix.sub_apply, h1, h2, sub_self]
        · rw [dif_neg hmu]
      have hdiag := shifted_increment_diag_zero T Δ L hlow hen
      have hstep : ∀ i < L, ∀ x y : Fin (w + 1), y.val = x.val + m → Δ i x y = 0 := by
        intro i hi x y hxy
        have h0 := hdiag i hi y
        rw [bnd_shift_apply_mul, dif_pos (by rw [hav]; omega)] at h0
        have e : (⟨y.val - a.val, (Nat.sub_le _ _).trans_lt y.isLt⟩ : Fin (w + 1)) = x := by
          apply Fin.ext; change y.val - a.val = x.val; rw [hav]; omega
        rw [e] at h0
        exact h0
      by_cases hgt : x.val + m < y.val
      · exact ihk i hi x y hgt
      · have hy : y.val = x.val + m := by
          have : x.val + (w - (k + 1)) < y.val := hxy
          omega
        have claim : ∀ j, j ≤ L → X (b + j) x y = 0 := by
          intro j
          induction j with
          | zero =>
            intro _
            simp only [Nat.add_zero, X, h₀, Matrix.sub_apply, sub_self]
          | succ j ihj =>
            intro hj
            have h1 := ihj (by omega)
            have h2 := hstep j (by omega) x y hy
            have e : X (b + (j + 1)) x y = X (b + j) x y + Δ j x y := by
              simp only [Δ, Matrix.sub_apply]
              change X (b + j + 1) x y = _
              simp only [X, Matrix.sub_apply]; ring
            rw [e, h1, h2, add_zero]
        exact claim i hi
  have hstrict : ∀ i ≤ L, ∀ x y : Fin (w + 1), x.val < y.val → X (b + i) x y = 0 :=
    fun i hi x y hxy => hQ w le_rfl i hi x y (by omega)
  -- the diagonal: zero energy against the identity shift
  let a : Fin (w + 1) := ⟨0, by omega⟩
  have hen := cells_run_energy hF hH hwhole hFT hFrT hHT hHrT a hp hb hsz hfree hF₁ hF₂ h₀ h₁
  let T := ordinaryStrideShift CohField (w + 1) a.val
  let Δ : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
    fun i => X (b + i + 1) - X (b + i)
  have hlow : ∀ i < L, ∀ u v : Fin (w + 1), u < v → (T * Δ i) u v = 0 := by
    intro i hi u v huv
    have huv' : u.val < v.val := huv
    rw [bnd_shift_apply_mul]
    have hmu : a.val ≤ u.val := Nat.zero_le _
    rw [dif_pos hmu]
    have h1 : X (b + i + 1) ⟨u.val - a.val, by omega⟩ v = 0 :=
      hstrict (i + 1) (by omega) ⟨u.val - a.val, by omega⟩ v (by change u.val - a.val < v.val; omega)
    have h2 := hstrict i (by omega) ⟨u.val - a.val, by omega⟩ v
      (by change u.val - a.val < v.val; omega)
    simp only [Δ, Matrix.sub_apply, h1, h2, sub_self]
  have hdiag := shifted_increment_diag_zero T Δ L hlow hen
  have hstep : ∀ i < L, ∀ x : Fin (w + 1), Δ i x x = 0 := by
    intro i hi x
    have h0 := hdiag i hi x
    rw [bnd_shift_apply_mul, dif_pos (Nat.zero_le _)] at h0
    exact h0
  have claim : ∀ x : Fin (w + 1), ∀ j, j ≤ L → X (b + j) x x = 0 := by
    intro x j
    induction j with
    | zero =>
      intro _
      simp only [Nat.add_zero, X, h₀, Matrix.sub_apply, sub_self]
    | succ j ihj =>
      intro hj
      have h1 := ihj (by omega)
      have h2 := hstep j (by omega) x
      have e : X (b + (j + 1)) x x = X (b + j) x x + Δ j x x := by
        simp only [Δ, Matrix.sub_apply]
        change X (b + j + 1) x x = _
        simp only [X, Matrix.sub_apply]; ring
      rw [e, h1, h2, add_zero]
  intro i hi x y hxy
  rcases hxy.lt_or_eq with h | h
  · exact hstrict i hi x y h
  · have hxy' : x = y := Fin.ext h
    subst hxy'
    exact claim x i hi

end SkewRestorationBash
