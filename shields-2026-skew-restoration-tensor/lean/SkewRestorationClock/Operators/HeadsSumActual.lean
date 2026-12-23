/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsSumActual.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Operators.HeadsSumDeriv
import SkewRestorationClock.Operators.HeadsSumUnit
import SkewRestorationClock.Operators.HeadsMotionActual

/-!
# The references of the mate on the actual boards: the inputs of `transverse_of_derivation`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`, `eq:transverse`): "In the plus direction every `L = A + λ E_0`
satisfies `∂_u L ≡ L T (1 - L) + [M_{A^+ u}, L]`."

`mateRef_data_blk`: for the reference `A = P - c E_0` of a head split, `P` the plus block at the
window `a` of a board with the cuts of `ref_derivatives_blk` and the first-row differences from the
initial blocks, the references `A + μ E_0` and `B + μ E_0`, `B = A^*`, satisfy the low derivative
modulo `K E_0` for every `μ` (`hrefP`, `hrefM` of `transverse_of_derivation`), and the multipliers
`M_{A u}`, `M_{B u}` differ from those of the initial blocks by a scalar (`hZA`, `hZB`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon

theorem mateRef_data_blk {m w a a' M : ℕ} (hwm : w < m) (hmwa : a + (w + 1) + a' = m + 1)
    {C I : Finset (Fin (m + 1))} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I) {D : DerL} {u : LambdaField⟦X⟧}
    (hD : IsVariation D m jtSeries u)
    (c1 : IsCut L a) (c2 : IsCut L (a + (w + 1))) (c0 : IsCut L (w + 1))
    (k1 : IsCut (antiT L) a') (k2 : IsCut (antiT L) (a' + (w + 1)))
    (k0 : IsCut (antiT L) (w + 1)) (r₁ r₂ : Fin (w + 1) → LambdaField)
    (hC : blk (projOp m L jtSeries) a a (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1) =
      Matrix.vecMulVec (e0 w) r₁)
    (hD' : blk (projOp m (antiT L) jtSeries) a' a' (w + 1) -
      blk (projOp m (antiT L) jtSeries) 0 0 (w + 1) = Matrix.vecMulVec (e0 w) r₂)
    (c : LambdaField)
    (S : HeadSplit w (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries) M)
    (hSA : S.A = blk (projOp m L jtSeries) a a (w + 1) -
      c • E0 w (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries)) :
    let W := jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries
    let Ap := blk (projOp m L jtSeries) 0 0 (w + 1)
    let Am := blk (projOp m (antiT L) jtSeries) 0 0 (w + 1)
    (∀ μ : LambdaField, ∃ c' : LambdaField, matD D (S.A + μ • E0 w W) =
      (S.A + μ • E0 w W) * mulMat w u * (1 - (S.A + μ • E0 w W)) +
        (mulMat w (act Ap u) * (S.A + μ • E0 w W) - (S.A + μ • E0 w W) * mulMat w (act Ap u)) +
        c' • E0 w W) ∧
    (∀ μ : LambdaField, ∃ c' : LambdaField, matD D (S.B + μ • E0 w W) =
      (S.B + μ • E0 w W) * mulMat w u * (1 - (S.B + μ • E0 w W)) +
        (mulMat w (act Am u) * (S.B + μ • E0 w W) - (S.B + μ • E0 w W) * mulMat w (act Am u)) +
        c' • E0 w W) ∧
    (∃ a₁ : LambdaField, act S.A u = act Ap u + a₁ • (1 : LambdaField⟦X⟧)) ∧
    (∃ b₁ : LambdaField, act S.B u = act Am u + b₁ • (1 : LambdaField⟦X⟧)) := by
  intro W Ap Am
  obtain ⟨hL', h0', hlast'⟩ := board_antiT hL h0 hlast
  have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero
  have hW : constantCoeff W ≠ 0 := by
    simp only [W]; rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero hH hU) hU'
  have hstar := blk_projOp_antiT_adj (w := w) hmwa (L := L) c1 c2 k1 k2 hU hU'
  have hdual : adj (gram w W) (blk (projOp m L jtSeries) a a (w + 1)) =
      blk (projOp m (antiT L) jtSeries) a' a' (w + 1) := hstar.symm
  have hSB : S.B = adj (gram w W) S.A := rfl
  have hshift : ∀ μ : LambdaField, S.A + μ • E0 w W =
      blk (projOp m L jtSeries) a a (w + 1) - (c - μ) • E0 w W := fun μ => by
    rw [hSA, sub_smul]; abel
  have hshiftB : ∀ μ : LambdaField, S.B + μ • E0 w W =
      adj (gram w W) (blk (projOp m L jtSeries) a a (w + 1) - (c - μ) • E0 w W) := fun μ => by
    rw [hSB, hSA, adj_sub, adj_smul, adj_E0 hW, adj_sub, adj_smul, adj_E0 hW, sub_smul]; abel
  refine ⟨fun μ => ?_, fun μ => ?_, ?_, ?_⟩
  · have := (ref_derivatives_blk hwm hmwa hL h0 hlast hD c1 c2 c0 k1 k2 k0 r₁ r₂ hC hD' (c - μ)).1
    rw [hshift μ]; exact this
  · have := (ref_derivatives_blk hwm hmwa hL h0 hlast hD c1 c2 c0 k1 k2 k0 r₁ r₂ hC hD' (c - μ)).2.1
    rw [hshiftB μ]; exact this
  · have hφ : (blk (projOp m L jtSeries) a a (w + 1) - Ap) *ᵥ coeffVec w u =
        (r₁ ⬝ᵥ coeffVec w u) • e0 w := by
      rw [hC, vecMulVec_e0_mulVec]
    refine ⟨r₁ ⬝ᵥ coeffVec w u - c * (rhoRow w W ⬝ᵥ coeffVec w u), ?_⟩
    have h1 := act_eq_smul_one _ u _ hφ
    rw [act_sub] at h1
    have h2 := (sub_eq_iff_eq_add.mp h1).trans (add_comm _ _)
    rw [hSA, act_sub, act_E0_smul_scalar, h2, sub_smul]
    abel
  · have hφ' : (blk (projOp m (antiT L) jtSeries) a' a' (w + 1) - Am) *ᵥ coeffVec w u =
        (r₂ ⬝ᵥ coeffVec w u) • e0 w := by
      rw [hD', vecMulVec_e0_mulVec]
    refine ⟨r₂ ⬝ᵥ coeffVec w u - c * (rhoRow w W ⬝ᵥ coeffVec w u), ?_⟩
    have h1 := act_eq_smul_one _ u _ hφ'
    rw [act_sub] at h1
    have h2 := (sub_eq_iff_eq_add.mp h1).trans (add_comm _ _)
    rw [hSB, hSA, adj_sub, adj_smul, adj_E0 hW, hdual, act_sub, act_E0_smul_scalar, h2, sub_smul]
    abel

end SkewRestorationClock.Operators
