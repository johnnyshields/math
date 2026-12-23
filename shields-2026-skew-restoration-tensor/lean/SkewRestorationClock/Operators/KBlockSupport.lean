/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/KBlockSupport.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.HeadsCuts
import SkewRestorationClock.Operators.HeadBorder
import SkewRestorationClock.Ribbon.HeadCuts

/-!
# The principal `𝒦`-block differs from the initial one in the first row only

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, after `eq:flags`): "their difference has only the first row, and
multiplying by `M_{1/W}` leaves only the last column".

`kblock_first_row`: if the selection at the window `a` includes the initial rows and its columns lie
in the initial list with `0` restored (`lem:include`), the principal `𝒦`-blocks `kOp (blk L a a) U U'`
and `kOp (blk L 0 0) U U'` agree outside the first row, for a multiplier `U` agreeing with that of
the initial head through degree `w`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix PowerSeries

section KBlock

variable {K : Type*} [Field K] {m : ℕ}

theorem kblock_first_row {H : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m H) L C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) {w a : ℕ} (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a)
    (hc2 : IsCut L (a + (w + 1))) (hc0 : IsCut L (w + 1)) (U U' : K⟦X⟧)
    (hUU : ∀ n ≤ w, coeff n U = coeff n (unitU w (blk L 0 0 (w + 1)) H))
    (hI : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I) ⊆
      Finset.univ.filter fun j => winEmb a w hw j ∈ I)
    (hC : (Finset.univ.filter fun j => winEmb a w hw j ∈ C) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C)) :
    ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      kOp (blk L a a (w + 1)) U U' i j = kOp (blk L 0 0 (w + 1)) U U' i j := by
  have hw0 : 0 + (w + 1) ≤ m + 1 := by omega
  have hcut0 : IsCut L 0 := fun k l hk _ => absurd hk (Nat.not_lt_zero _)
  have hA := isPaddedInverse_blk hL hw0 hcut0 (by simpa using hc0)
  have hB := isPaddedInverse_blk hL hw hc1 hc2
  have h0' : (0 : Fin (w + 1)) ∉ (Finset.univ.filter fun j => winEmb 0 w hw0 j ∈ C) := by
    intro h
    exact h0 (by simpa [winEmb] using (Finset.mem_filter.mp h).2)
  have hU0 : constantCoeff U ≠ 0 := by
    have := hUU 0 (Nat.zero_le _)
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_unitU _ _ (hA.row_eq_zero 0 h0')] at this
    rw [this]; exact one_ne_zero
  have hcore := include_core hA hB hI hC h0'
  have hu : borderU (mulMat w H) (blk L 0 0 (w + 1)) 0 = coeffVec w U := by
    rw [borderU_eq_unitU]
    funext k
    simp only [coeffVec_apply]
    exact (hUU k (by omega)).symm
  rw [hu] at hcore
  intro i hi j
  have hk : kOp (blk L a a (w + 1)) U U' = kOp (blk L 0 0 (w + 1)) U U' +
      Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) (blk L a a (w + 1) 0 ᵥ* mulMat w U'⁻¹) := by
    unfold kOp
    conv_lhs => rw [hcore]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, mulMat_mulVec,
      PowerSeries.inv_mul_cancel _ hU0]
  rw [hk, Matrix.add_apply, Matrix.vecMulVec_apply, coeffVec_apply, PowerSeries.coeff_one,
    if_neg (fun h => hi (Fin.ext (by simpa using h))), zero_mul, add_zero]

/-- **The principal `𝒦`-block differs from the terminal one in the last column only.**  The
reflection of `kblock_first_row` on the board `antiT L`, whose initial window is the terminal window
of `L`; `a'` is the reflected position of the window `[a, a + w]`. -/
theorem kblock_last_col {H : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {C' I' : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m H) (antiT L) C' I')
    (h0 : (0 : Fin (m + 1)) ∉ C') {w a a' : ℕ} (ha : a + (w + 1) + a' = m + 1)
    (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) (hc0 : IsCut (antiT L) (w + 1))
    (U U' : K⟦X⟧)
    (hUU : ∀ n ≤ w, coeff n U' = coeff n (unitU w (blk (antiT L) 0 0 (w + 1)) H))
    (hI : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I') ⊆
      Finset.univ.filter fun j => winEmb a' w (by omega) j ∈ I')
    (hC : (Finset.univ.filter fun j => winEmb a' w (by omega) j ∈ C') ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C')) :
    ∀ (i : Fin (w + 1)) (j : Fin (w + 1)), j ≠ Fin.last w →
      kOp (blk L a a (w + 1)) U U' i j = kOp (blk L (m - w) (m - w) (w + 1)) U U' i j := by
  have hw' : a' + (w + 1) ≤ m + 1 := by omega
  have h1 : IsCut (antiT L) a' :=
    SkewRestorationClock.Ribbon.isCut_antiT_of L (by omega) (by
      rw [show m + 1 - a' = a + (w + 1) by omega]; exact hc2)
  have h2 : IsCut (antiT L) (a' + (w + 1)) :=
    SkewRestorationClock.Ribbon.isCut_antiT_of L (by omega) (by
      rw [show m + 1 - (a' + (w + 1)) = a by omega]; exact hc1)
  have key := kblock_first_row hL h0 hw' h1 h2 hc0 U' U hUU hI hC
  have e1 := blk_antiT L (a := a) (a' := a') (ℓ := w + 1) ha
  have e2 := blk_antiT L (a := m - w) (a' := 0) (ℓ := w + 1) (by omega)
  intro i j hj
  have hp : j.rev ≠ 0 := by
    intro h
    apply hj
    rw [← Fin.rev_rev j, h]
    rfl
  have := key j.rev hp i.rev
  rw [e1, e2, ← antiT_kOp, ← antiT_kOp] at this
  simpa [antiT_apply] using this

end KBlock

end SkewRestorationClock.Operators
