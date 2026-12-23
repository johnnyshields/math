/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CapGradientPoles
import SkewRestorationBash.Exit.LiveSiteGradient
import SkewRestorationBash.Exit.BalancedOffsetCountsCap

/-!
# The cap log-gradient as the image of the original log-gradient

The physical cap log-gradient `capLogGradient Ca Cb q` is the image under the physical embedding
of the log-gradient `logGradient₀` of the two original rational determinants `capRational`, in the
letter `q`.  The original determinants are free of every letter above the width.

Sorry-free.
-/

open MvPolynomial

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- **The physical image of the original log-gradient.** -/
theorem positive_logGradient₀ {w : ℕ} (K L : MvPolynomial (Fin (w + 1)) ℤ) (i : Fin (w + 1))
    (t : ℕ+) (ht : t.val = i.val) :
    positiveRawEmbedding (logGradient₀ (capRational K) (capRational L) t) =
      biasLogGradient (ordinaryPhysicalBiasEval.comp (biasFixUnit w)) K L i := by
  have hev : ∀ P : MvPolynomial (Fin (w + 1)) ℤ,
      ordinaryPhysicalBiasEval (biasFixUnit w (pderiv i P)) =
        positiveRawEmbedding (originalMap (pderiv t (capRational P))) := by
    intro P
    rw [fixUnit_pderiv P i t ht, capRational, MvPolynomial.pderiv_map, physical_eval_eq_original]
  have hden : ∀ P : MvPolynomial (Fin (w + 1)) ℤ,
      ordinaryPhysicalBiasEval (biasFixUnit w P) =
        positiveRawEmbedding (originalMap (capRational P)) := by
    intro P
    rw [capRational, physical_eval_eq_original]
  unfold logGradient₀ biasLogGradient
  simp only [RingHom.comp_apply, map_sub, map_div₀, hev, hden]

/-- An original cap determinant is free of every letter above the width. -/
theorem pderiv_capRational_of_gt {w : ℕ} (K : MvPolynomial (Fin (w + 1)) ℤ) (t : ℕ+)
    (ht : w < t.val) : pderiv t (capRational K) = 0 := by
  have hfx : ∀ j : Fin (w + 1), pderiv t (biasFixUnit w (X j : MvPolynomial (Fin (w + 1)) ℤ)) =
      0 := by
    intro j
    simp only [biasFixUnit, eval₂Hom_X']
    split_ifs with h
    · refine pderiv_X_of_ne ?_
      intro heq
      have h1 : j.val = t.val := congrArg PNat.val heq
      have := j.isLt
      omega
    · exact pderiv_one
  have key : pderiv t (biasFixUnit w K) = 0 := by
    induction K using MvPolynomial.induction_on with
    | C a => simp only [biasFixUnit, eval₂Hom_C, pderiv_C]
    | add p q hp hq => simp only [map_add, hp, hq, add_zero]
    | mul_X p j hp =>
      rw [map_mul, pderiv_mul, hp, hfx]
      simp
  rw [capRational, MvPolynomial.pderiv_map, key, map_zero]

end SkewRestorationBash
