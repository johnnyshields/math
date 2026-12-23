/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndTop.lean (adjoint of the principal block: blk_projOp_antiT_adj for the source-end action)
import SkewRestorationClock.Operators.UniqueEndChange

/-!
# The top square and the first edge

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `eq:top-square`, `eq:sign-path`): "On the first edge use
`eq:polar` with `x = u = e_d`; its last term vanishes since `X` has zero first row" and "At each
internal index `eq:polar` gives `∑_l X_{l,l+d}² = r(e_d) ∑_l X_{l,l+d}`."

`top_square`: for `X` with zero first row and no entry above displacement `d > 0`, and `D` whose first
row `r` has no entry above `d`, the polarized identity `eq:polar` at `u = x = z^d` is
`∑_l X_{l,l+d}² = D_{0,d} ∑_l X_{l,l+d}`.  `first_edge_sign_path`: when the `d`-diagonal of `X` has
simple poles of residues `z_l` and `D_{0,d}` a simple pole of residue `ρ`, the residues satisfy
`∑ z_l² = ρ ∑ z_l`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix HahnSeries Finset

section Top

variable {K : Type*} [Field K] {w : ℕ}

theorem fapp_top_zero (r : Fin (w + 1) → K) (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (d : ℕ)
    (hrz : ∀ k : Fin (w + 1), d < (k : ℕ) → r k = 0) (hX0 : ∀ j, X 0 j = 0) :
    fapp r ((PowerSeries.X : K⟦X⟧) ^ d * act X ((PowerSeries.X : K⟦X⟧) ^ d)) = 0 := by
  rw [fapp_eq_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : d < (k : ℕ)
  · rw [hrz k hk, zero_mul]
  · rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with h
    · rw [coeff_act_X_pow X d ((k : ℕ) - d) (by omega) (by omega)]
      have : (⟨(k : ℕ) - d, by omega⟩ : Fin (w + 1)) = 0 := Fin.ext (by simp; omega)
      rw [this, hX0, mul_zero]
    · rw [mul_zero]

/-- **`eq:top-square`.** -/
theorem top_square [CharZero K] (D X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (d : ℕ) (hd : 0 < d)
    (hdw : d ≤ w) (hrz : ∀ k : Fin (w + 1), d < (k : ℕ) → D 0 k = 0)
    (hX0 : ∀ j, X 0 j = 0)
    (hup : ∀ a b : Fin (w + 1), (a : ℕ) + d < (b : ℕ) → X a b = 0)
    (hpolar : 2 * Matrix.trace (mulMat w ((PowerSeries.X : K⟦X⟧) ^ d) * X *
          mulMat w ((PowerSeries.X : K⟦X⟧) ^ d) * X) =
        Matrix.trace ((mulMat w ((PowerSeries.X : K⟦X⟧) ^ d) *
            mulMat w (act D ((PowerSeries.X : K⟦X⟧) ^ d)) +
          mulMat w ((PowerSeries.X : K⟦X⟧) ^ d) *
            mulMat w (act D ((PowerSeries.X : K⟦X⟧) ^ d))) * X) -
          fapp (D 0) ((PowerSeries.X : K⟦X⟧) ^ d * act X ((PowerSeries.X : K⟦X⟧) ^ d))) :
    ∑ x ∈ range (w + 1), dDiag X d x ^ 2 =
      D ⟨0, by omega⟩ ⟨d, by omega⟩ * ∑ x ∈ range (w + 1), dDiag X d x := by
  rw [fapp_top_zero (D 0) X d hrz hX0, sub_zero] at hpolar
  have h1 : mulMat w ((PowerSeries.X : K⟦X⟧) ^ d) * X * mulMat w ((PowerSeries.X : K⟦X⟧) ^ d) * X =
      (mulMat w ((PowerSeries.X : K⟦X⟧) ^ d) * X) * (mulMat w ((PowerSeries.X : K⟦X⟧) ^ d) * X) := by
    simp only [Matrix.mul_assoc]
  have hc : PowerSeries.constantCoeff (act D ((PowerSeries.X : K⟦X⟧) ^ d)) =
      D ⟨0, by omega⟩ ⟨d, by omega⟩ := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_act_X_pow D d 0 (by omega) (by omega)]
  rw [h1, trace_shift_sq d hd X hup _ rfl, Matrix.add_mul, Matrix.trace_add,
    trace_shift_mul d hd X hup, hc] at hpolar
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  apply mul_left_cancel₀ h2
  linear_combination hpolar

end Top

section FirstEdge

variable {F : Type*} [Field F] {w : ℕ}

/-- **The residues of the top square.**  If `∑_x X_{x,x+d}² = c ∑_x X_{x,x+d}` with the `d`-diagonal
of `X` of simple poles with residues `z_x` and `c` a simple pole of residue `σ`, then
`∑ z_x² = σ ∑ z_x`. -/
theorem top_square_sign_path (ι : F →+* LaurentSeries KK) (X : Matrix (Fin (w + 1)) (Fin (w + 1)) F)
    (d : ℕ) (c : F) (hid : ∑ x ∈ range (w + 1), dDiag X d x ^ 2 = c * ∑ x ∈ range (w + 1), dDiag X d x)
    (z : ℕ → ℤ) (σ : ℤ) (hz : ∀ x, SimplePole (ι (dDiag X d x)) (z x : KK))
    (hc : SimplePole (ι c) (σ : KK)) : SignPath (range (w + 1)) z σ := by
  have hid' : ∑ x ∈ range (w + 1), dDiag X d x ^ 2 = ∑ x ∈ range (w + 1), c * dDiag X d x := by
    rw [hid, Finset.mul_sum]
  have h := congrArg (fun f : F => (ι f).coeff (-2)) hid'
  simp only [map_sum, map_mul, map_pow, HahnSeries.coeff_sum] at h
  have e1 : ∀ x, (ι (dDiag X d x) ^ 2).coeff (-2) = (z x : KK) * z x := fun x => by
    rw [sq]; exact (hz x).mul_coeff_neg_two (hz x)
  have e2 : ∀ x, (ι c * ι (dDiag X d x)).coeff (-2) = (σ : KK) * z x := fun x =>
    hc.mul_coeff_neg_two (hz x)
  rw [Finset.sum_congr rfl fun x _ => e1 x, Finset.sum_congr rfl fun x _ => e2 x,
    ← Finset.mul_sum] at h
  unfold SignPath
  apply Int.cast_injective (α := KK)
  push_cast
  simp only [sq]
  exact h

theorem signPath_fill_zero {z z' : ℕ → ℤ} (S : Finset ℕ) (h0 : 0 ∈ S) (σ : ℤ)
    (hz : ∀ x, x ≠ 0 → z x = z' x) (hz' : z' 0 = 0) (hp : SignPath S z' σ)
    (hz0 : z 0 ^ 2 = σ * z 0) : SignPath S z σ := by
  unfold SignPath at *
  have e1 : ∑ x ∈ S, z x ^ 2 = z 0 ^ 2 + ∑ x ∈ S.erase 0, z' x ^ 2 := by
    rw [← Finset.add_sum_erase S _ h0]
    congr 1
    exact Finset.sum_congr rfl fun x hx => by rw [hz x (Finset.ne_of_mem_erase hx)]
  have e2 : ∑ x ∈ S, z x = z 0 + ∑ x ∈ S.erase 0, z' x := by
    rw [← Finset.add_sum_erase S _ h0]
    congr 1
    exact Finset.sum_congr rfl fun x hx => by rw [hz x (Finset.ne_of_mem_erase hx)]
  have e3 : ∑ x ∈ S, z' x ^ 2 = ∑ x ∈ S.erase 0, z' x ^ 2 := by
    rw [← Finset.add_sum_erase S _ h0, hz']; simp
  have e4 : ∑ x ∈ S, z' x = ∑ x ∈ S.erase 0, z' x := by
    rw [← Finset.add_sum_erase S _ h0, hz']; simp
  rw [e3, e4] at hp
  rw [e1, e2]
  linear_combination hz0 + hp

/-- **`eq:sign-path` on the first edge.**  `X` is the change of the gauged head from the initial head
with the first row deleted; the top square `∑ X_{l,l+d}² = c ∑ X_{l,l+d}` (`top_square`) with `c` a
simple pole of residue `σ`, and the omitted first coordinate satisfying the equation itself, give
`eq:sign-path` for the changes of the start indicators. -/
theorem first_edge_sign_path {w : ℕ} (ι : LambdaField →+* LaurentSeries KK) {b : ℕ+}
    {s a₀ R₀ : Lambda} (hs : LinForm b s a₀ R₀) (hirr : Irreducible s)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b (expPoint a₀ R₀) p)
    (H0 H1 : HeadBoard w) (u v : LambdaField⟦X⟧) (hu : constantCoeff u = 1)
    (hv : constantCoeff v = 1)
    (hvan : ∀ a c : Fin (w + 1), (a : ℕ) + b < (c : ℕ) →
      (mulMat w u * (H1.L - H0.L) * mulMat w v) a c = 0)
    (X : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hXa : ∀ a c : Fin (w + 1), a ≠ 0 → X a c = (mulMat w u * (H1.L - H0.L) * mulMat w v) a c)
    (hX0 : ∀ c : Fin (w + 1), X 0 c = 0) (c : LambdaField)
    (hid : ∑ x ∈ range (w + 1), dDiag X b x ^ 2 = c * ∑ x ∈ range (w + 1), dDiag X b x)
    (σ : ℤ) (hc : SimplePole (ι c) (σ : KK))
    (hz0 : (H1.start s 0 - H0.start s 0) ^ 2 = σ * (H1.start s 0 - H0.start s 0)) :
    SignPath (range (w + 1)) (fun x => H1.start s x - H0.start s x) σ := by
  have pP := gauge_peel u v hu hv b (H1.L - H0.L) _ rfl hvan
  have hD : ∀ x, x ≠ 0 → dDiag X b x = dDiag (mulMat w u * (H1.L - H0.L) * mulMat w v) b x := by
    intro x hx
    unfold dDiag
    split_ifs with h
    · exact hXa _ _ (fun h0 => hx (by simpa using congrArg Fin.val h0))
    · rfl
  have hD0 : dDiag X b 0 = 0 := by
    unfold dDiag
    split_ifs with h
    · exact hX0 _
    · rfl
  refine signPath_fill_zero (z' := fun x => if x = 0 then 0 else H1.start s x - H0.start s x) (range (w + 1))
    (Finset.mem_range.mpr (Nat.succ_pos w)) σ (fun x hx => by simp [hx]) (by simp) ?_ hz0
  refine top_square_sign_path ι X b c hid _ σ ?_ hc
  intro x
  by_cases hx : x = 0
  · subst hx
    simp only [if_true, hD0, map_zero, Int.cast_zero]
    exact SimplePole.zero
  · simp only [hx, if_false]
    rw [hD x hx, ← pP.2 x, dDiag_sub, map_sub, Int.cast_sub]
    exact (simplePole_dDiag H1 hs hirr ι hι x).sub (simplePole_dDiag H0 hs hirr ι hι x)

end FirstEdge

end SkewRestorationClock.Operators
