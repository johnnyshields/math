/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndPaired.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.UniqueEndChange
import SkewRestorationClock.Ribbon.PairedEdge
import SkewRestorationClock.Ribbon.EdgeCommon

/-!
# The energy of an edge in the form of `lem:stationary`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `eq:energy`): the energy sum of the edge, common to the mate and the
source.

`edgeEnergy_eq_energyExpr`: for `T = M_{z^d}` (`shiftMat (w + 1) d`) and a Toeplitz multiplier
`Z = M_ζ`, the energy `edgeEnergy` of the change `B' - B` is the energy expression `energyExpr` of the
edge `B → B'` used in `Ribbon.PairedEdge` (`energy_identity`).  Hence the vanishing of the summed
energy expression of the mate (`Ribbon.energy_zero_of_common`) is the hypothesis `hE` of
`interior_edge_sign_path` with a zero source change (`edgeEnergy_sum_zero`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix

variable {F : Type*} [Field F] {w : ℕ}

theorem shiftMat_eq_mulMat (d : ℕ) :
    (shiftMat (w + 1) d : Matrix (Fin (w + 1)) (Fin (w + 1)) F) =
      mulMat w ((PowerSeries.X : F⟦X⟧) ^ d) :=
  (tmat_X_pow d (w + 1)).symm.trans (tmat_eq_mulMat _ w)

theorem edgeEnergy_eq_energyExpr (d : ℕ) (ζ : F⟦X⟧) (B B' : Matrix (Fin (w + 1)) (Fin (w + 1)) F) :
    edgeEnergy d ζ (B' - B) =
      energyExpr (shiftMat (w + 1) d) B B' (mulMat w ζ) := by
  rw [shiftMat_eq_mulMat]
  have h := energy_identity (mulMat w ((PowerSeries.X : F⟦X⟧) ^ d)) (mulMat w ζ) B B'
    (mulMat_comm _ _)
  unfold energyExpr edgeEnergy
  rw [h]

/-- The summed energy expression of the mate vanishing is `hE` of `interior_edge_sign_path`
(zero source change). -/
theorem edgeEnergy_sum_zero (d : ℕ) (ζP ζM : F⟦X⟧) (BP BP' BM BM' : Matrix (Fin (w + 1)) (Fin (w + 1)) F)
    (h : energyExpr (shiftMat (w + 1) d) BP BP' (mulMat w ζP) +
      energyExpr (shiftMat (w + 1) d) BM BM' (mulMat w ζM) = 0) (ΔS : Matrix (Fin (w + 1)) (Fin (w + 1)) F)
    (ζS : F⟦X⟧) (hS : ΔS = 0) :
    edgeEnergy d ζP (BP' - BP) + edgeEnergy d ζM (BM' - BM) = edgeEnergy d ζS ΔS := by
  rw [hS, edgeEnergy_zero, edgeEnergy_eq_energyExpr, edgeEnergy_eq_energyExpr]
  exact h

/-- **Opposite gauged changes (off the first row) give opposite changes of the start indicators.**
If `ΔB^+ + ΔB^-` vanishes in every row but the first (`opp_of_common`), the changes of the start
indicators at a color of span `b` of the two readings are opposite at every local position `x ≠ 0`. -/
theorem opposite_start_changes (ι : LambdaField →+* LaurentSeries KK) {b : ℕ+}
    {s a₀ R₀ : Lambda} (hs : LinForm b s a₀ R₀) (hirr : Irreducible s)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b (expPoint a₀ R₀) p)
    (H0P H1P H0M H1M : HeadBoard w) (uP vP uM vM : LambdaField⟦X⟧)
    (huP : constantCoeff uP = 1) (hvP : constantCoeff vP = 1)
    (huM : constantCoeff uM = 1) (hvM : constantCoeff vM = 1)
    (hvanP : ∀ a c : Fin (w + 1), (a : ℕ) + b < (c : ℕ) →
      (mulMat w uP * (H1P.L - H0P.L) * mulMat w vP) a c = 0)
    (hvanM : ∀ a c : Fin (w + 1), (a : ℕ) + b < (c : ℕ) →
      (mulMat w uM * (H1M.L - H0M.L) * mulMat w vM) a c = 0)
    (hopp : ∀ a c : Fin (w + 1), a ≠ 0 →
      (mulMat w uP * (H1P.L - H0P.L) * mulMat w vP) a c +
        (mulMat w uM * (H1M.L - H0M.L) * mulMat w vM) a c = 0)
    (x : ℕ) (hx : x ≠ 0) :
    H1M.start s x - H0M.start s x = -(H1P.start s x - H0P.start s x) := by
  have pP := gauge_peel uP vP huP hvP b (H1P.L - H0P.L) _ rfl hvanP
  have pM := gauge_peel uM vM huM hvM b (H1M.L - H0M.L) _ rfl hvanM
  have hdiag : ∀ (H0 H1 : HeadBoard w) (u v : LambdaField⟦X⟧)
      (hD : ∀ x, dDiag (H1.L - H0.L) b x = dDiag (mulMat w u * (H1.L - H0.L) * mulMat w v) b x) x,
      SimplePole (ι (dDiag (mulMat w u * (H1.L - H0.L) * mulMat w v) b x))
        ((H1.start s x - H0.start s x : ℤ) : KK) := by
    intro H0 H1 u v hD x
    rw [← hD, dDiag_sub, map_sub, Int.cast_sub]
    exact (simplePole_dDiag H1 hs hirr ι hι x).sub (simplePole_dDiag H0 hs hirr ι hι x)
  have e : dDiag (mulMat w uP * (H1P.L - H0P.L) * mulMat w vP) b x +
      dDiag (mulMat w uM * (H1M.L - H0M.L) * mulMat w vM) b x = 0 := by
    unfold dDiag
    split_ifs with h
    · exact hopp _ _ (fun h0 => hx (by simpa using congrArg Fin.val h0))
    · simp
  have h1 := (hdiag H0P H1P uP vP pP.2 x).coeff_neg_one
  have h2 := (hdiag H0M H1M uM vM pM.2 x).coeff_neg_one
  have h3 : (ι (dDiag (mulMat w uP * (H1P.L - H0P.L) * mulMat w vP) b x) +
      ι (dDiag (mulMat w uM * (H1M.L - H0M.L) * mulMat w vM) b x)).coeff (-1) = 0 := by
    rw [← map_add, e, map_zero]; simp
  rw [HahnSeries.coeff_add, h1, h2] at h3
  apply Int.cast_injective (α := KK)
  push_cast at h3 ⊢
  linear_combination h3

end SkewRestorationClock.Operators
