/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsThreeBandStatement

/-!
# The full symbol and the three-band equation

The full paired symbol of `a18local:three-band` is
`F_a(L,R) = L_m (T_a L_t + M_{L_s e_a}) + R_m (T_a R_t + M_{R_s e_a}) + M_{L_s e_a} R_t
+ M_{R_s e_a} L_t`.  With `S = L + R` and `D = L - R`, twice the full symbol is the sum of the
terms containing only `S` and the three-band expression in `D`.  Equal `S` at the three grids and
equal full symbols therefore give the three-band equation.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Algebra

variable {A : Type*} [Ring A]

/-- The full paired symbol, with the connection matrices `ML`, `MR` supplied. -/
def fullSymbol (T Lm Rm Lt Rt ML MR : A) : A :=
  Lm * (T * Lt + ML) + Rm * (T * Rt + MR) + ML * Rt + MR * Lt

/-- Twice the full symbol splits into its `S`-part and its `D`-part. -/
theorem two_fullSymbol (T Lm Rm Lt Rt ML MR : A) :
    (2 : ℕ) • fullSymbol T Lm Rm Lt Rt ML MR =
      ((Lm + Rm) * T * (Lt + Rt) + (Lm + Rm) * (ML + MR) + (ML + MR) * (Lt + Rt)) +
        ((Lm - Rm) * T * (Lt - Rt) + (Lm - Rm) * (ML - MR) - (ML - MR) * (Lt - Rt)) := by
  unfold fullSymbol
  simp only [two_nsmul]
  noncomm_ring

/-- Equal `S`-parts and equal full symbols give equal `D`-parts. -/
theorem three_band_of_full_symbol (T Lm Rm Lt Rt ML MR Lm' Rm' Lt' Rt' ML' MR' : A)
    (hm : Lm + Rm = Lm' + Rm') (ht : Lt + Rt = Lt' + Rt') (hs : ML + MR = ML' + MR')
    (hF : fullSymbol T Lm Rm Lt Rt ML MR = fullSymbol T Lm' Rm' Lt' Rt' ML' MR') :
    (Lm - Rm) * T * (Lt - Rt) + (Lm - Rm) * (ML - MR) - (ML - MR) * (Lt - Rt) =
      (Lm' - Rm') * T * (Lt' - Rt') + (Lm' - Rm') * (ML' - MR') - (ML' - MR') * (Lt' - Rt') := by
  have h := congrArg (fun x : A => (2 : ℕ) • x) hF
  simp only [two_fullSymbol, hm, ht, hs] at h
  exact add_left_cancel h

end Algebra

theorem connMat_sub {w : ℕ} (v u : Fin (w + 1) → CohField) :
    connMat (v - u) = connMat v - connMat u := by
  ext i j
  simp only [connMat, Shields.toeplitzLower_apply, Matrix.sub_apply, columnCoefficients]
  split_ifs <;> simp

/-- The full paired symbol of the head windows at grids `s`, `t`, `s + t` and the column `a`. -/
noncomputable def headFullSymbol {D : Diagram} {n : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hrT : (cellProfile (rotate D)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (p w s t : ℕ)
    (a : Fin (w + 1)) : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
  fullSymbol (ordinaryStrideShift CohField (w + 1) a.val)
    (headWin hT p w (s + t)) (headWin hrT p w (s + t)) (headWin hT p w t) (headWin hrT p w t)
    (connMat (fun k => headWin hT p w s k a)) (connMat (fun k => headWin hrT p w s k a))

/-- The three-band equation follows from the pair sums at the three grids and the equality of the
full symbols of the mate and the source. -/
theorem three_band_of_headFullSymbol {F H : Diagram} {n : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (p w s t : ℕ)
    (a : Fin (w + 1))
    (hS : ∀ i ∈ [s, t, s + t],
      headWin hHT p w i + headWin hHrT p w i = headWin hFT p w i + headWin hFrT p w i)
    (hF : headFullSymbol hHT hHrT p w s t a = headFullSymbol hFT hFrT p w s t a) :
    ThreeBandEquation hFT hFrT hHT hHrT p w s t a := by
  have hs := hS s (by simp)
  have hs' : connMat (fun k => headWin hHT p w s k a) + connMat (fun k => headWin hHrT p w s k a) =
      connMat (fun k => headWin hFT p w s k a) + connMat (fun k => headWin hFrT p w s k a) := by
    rw [← connMat_add, ← connMat_add]
    refine congrArg connMat (funext fun k => ?_)
    exact congrFun (congrFun hs k) a
  have := three_band_of_full_symbol _ _ _ _ _ _ _ _ _ _ _ _ _ (hS (s + t) (by simp))
    (hS t (by simp)) hs' hF
  unfold ThreeBandEquation
  dsimp only
  have hc : ∀ X Y : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField,
      connMat (fun k => (X - Y) k a) = connMat (fun k => X k a) - connMat (fun k => Y k a) :=
    fun X Y => connMat_sub (fun k => X k a) (fun k => Y k a)
  rw [hc, hc]
  exact this

end SkewRestorationBash
