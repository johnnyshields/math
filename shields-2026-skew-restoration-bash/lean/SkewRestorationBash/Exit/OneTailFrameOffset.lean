/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailTerminalFirstRow


/-!
# Offset-\(d\) entries of a frame turn

The frame turn is the half-turn transpose conjugated by lower Toeplitz matrices with constant
coefficient one.  A conjugation of that kind does not change the entries of a matrix on its
greatest offset diagonal, so the offset-\(d\) entry of a matrix whose frame turn has ceiling
\(d\) is the entry of its frame turn at the reflected position.  The frame turn is also linear.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}

theorem ordinaryCapFrameTurn_sub (g h : (PowerSeries CohField)ˣ)
    (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    ordinaryCapFrameTurn g h (A - B) = ordinaryCapFrameTurn g h A - ordinaryCapFrameTurn g h B := by
  have h : ordinaryCapTurn (A - B) = ordinaryCapTurn A - ordinaryCapTurn B := rfl
  unfold ordinaryCapFrameTurn
  rw [h, mul_sub, sub_mul]

/-- A lower Toeplitz conjugation with constant coefficients one does not change the offset-\(d\)
entries of a matrix whose entries lie on or below that diagonal. -/
theorem toeplitz_conj_offset (s u : PowerSeries CohField)
    (hs : PowerSeries.coeff 0 s = 1) (hu : PowerSeries.coeff 0 u = 1)
    (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (d : ℕ)
    (hZ : ∀ a b : Fin (w + 1), a.val + d < b.val → Z a b = 0) (a b : Fin (w + 1))
    (hab : b.val = a.val + d) :
    (powerSeriesToeplitz w s * Z * powerSeriesToeplitz w u) a b = Z a b := by
  have hSZ : ∀ k : Fin (w + 1), a.val + d < k.val →
      (powerSeriesToeplitz w s * Z) a k = 0 := by
    intro k hk
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : m.val ≤ a.val
    · rw [hZ m k (by omega), mul_zero]
    · rw [power_series_toeplitz_apply, if_neg hm, zero_mul]
  have hSZb : (powerSeriesToeplitz w s * Z) a b = Z a b := by
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · rw [power_series_toeplitz_apply, if_pos le_rfl, Nat.sub_self, hs, one_mul]
    · intro m _ hma
      by_cases hm : m.val ≤ a.val
      · have hlt : m.val < a.val := lt_of_le_of_ne hm (fun h => hma (Fin.ext h))
        rw [hZ m b (by omega), mul_zero]
      · rw [power_series_toeplitz_apply, if_neg hm, zero_mul]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · rw [power_series_toeplitz_apply, if_pos le_rfl, Nat.sub_self, hu, mul_one, hSZb]
  · intro k _ hk
    by_cases hkb : b.val ≤ k.val
    · have hlt : b.val < k.val := lt_of_le_of_ne hkb (fun h => hk (Fin.ext h.symm))
      rw [hSZ k (by omega), zero_mul]
    · rw [power_series_toeplitz_apply, if_neg hkb, mul_zero]
  · simp

/-- **The offset-\(d\) entries of a frame-turned matrix.**  If \(\Psi X=Y\) and \(Y\) has no entry
above offset \(d\), then the offset-\(d\) entry of \(X\) at \((a,a+d)\) is \(Y\) at the reflected
position \((w-a-d,\,w-a)\). -/
theorem frame_turn_offset_entry (g h : (PowerSeries CohField)ˣ)
    (hg0 : PowerSeries.coeff 0 (g : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.coeff 0 (h : PowerSeries CohField) = 1)
    (X Y : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hY : ordinaryCapFrameTurn g h X = Y) (d : ℕ)
    (hceil : ∀ a b : Fin (w + 1), a.val + d < b.val → Y a b = 0) (a b : Fin (w + 1))
    (hab : b.val = a.val + d) :
    X a b = Y b.rev a.rev := by
  have hsu : (↑((h * g)⁻¹) : PowerSeries CohField) * ↑(h * g) = 1 := Units.inv_mul (h * g)
  have hu0 : PowerSeries.coeff 0 (↑(h * g) : PowerSeries CohField) = 1 := by
    have : (↑(h * g) : PowerSeries CohField) = ↑h * ↑g := by simp
    rw [this, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hg0, hh0]
    simp
  have hs0 : PowerSeries.coeff 0 (↑((h * g)⁻¹) : PowerSeries CohField) = 1 := by
    have := congrArg (PowerSeries.coeff 0) hsu
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hu0] at this
    simpa using this
  rw [frame_turn_solve g h X Y hY]
  have hT : ∀ a' b' : Fin (w + 1), a'.val + d < b'.val → ordinaryCapTurn Y a' b' = 0 := by
    intro a' b' hb'
    change Y b'.rev a'.rev = 0
    apply hceil
    simp only [Fin.val_rev]
    have := a'.isLt
    have := b'.isLt
    omega
  rw [toeplitz_conj_offset _ _ hs0 hu0 _ d hT a b hab]
  rfl

end SkewRestorationBash
