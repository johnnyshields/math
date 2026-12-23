/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleGamma
import SkewRestorationBash.Exit.SingleFaithfulBeta
import SkewRestorationBash.Exit.SingleFaithfulDegree

/-!
# The top derivative of a board determinant

For strictly increasing lists with `c 0 = 0` and a positive top row `k = r (last)`, the determinant
`s = det (h_{r i - c j})` over `Λ = ℚ[h_1, h_2, …]` is affine in the top raw `h_k`, and
`∂_{h_k} s = (-1)^N · det(corner)`, the signed corner determinant with the top row and the zero
column removed.  Nonvanishing of the corner (the paper's `κ_B ≠ 0`) then gives nonvanishing of the
top derivative, hence positive degree in `h_k`.
-/

namespace SkewRestorationBash

namespace Faithful

open MvPolynomial CornerGluing PeriodBand

theorem hh_pos {d : ℤ} (hd : 0 < d) : hh d = (X (d.toNat.toPNat') : Lambda) := by
  have h1 : ¬ d < 0 := by omega
  have h2 : 0 < d.toNat := by omega
  unfold hh hPos
  rw [if_neg h1, dif_pos h2]
  congr 1
  apply PNat.eq
  simp [Nat.toPNat'_coe, h2]

theorem toPNat_val {d : ℤ} (hd : 0 < d) : ((d.toNat.toPNat' : ℕ+) : ℕ) = d.toNat := by
  have h2 : 0 < d.toNat := by omega
  simp [Nat.toPNat'_coe, h2]

theorem pderiv_top_det {N : ℕ} (r c : Fin (N + 1) → ℤ) (hr : StrictMono r) (hc : StrictMono c)
    (hc0 : c 0 = 0) (hk : 0 < r (Fin.last N)) :
    pderiv ((r (Fin.last N)).toNat.toPNat') (rawMatrix hh r c).det =
      ((-1 : Lambda) ^ N) * ((rawMatrix hh r c).submatrix Fin.castSucc Fin.succ).det := by
  classical
  set k : ℤ := r (Fin.last N) with hkdef
  set ζ : ℕ+ := k.toNat.toPNat' with hζ
  have hrle : ∀ i, r i ≤ k := fun i => hr.monotone (Fin.le_last i)
  have hcge : ∀ j, 0 ≤ c j := fun j => by
    have := hc.monotone (Fin.zero_le j)
    rwa [hc0] at this
  have hhk : hh k = X ζ := hh_pos hk
  have hupd : Function.update hh k (X ζ) = hh := by
    rw [← hhk]; exact Function.update_eq_self k hh
  have hcof := det_rawMatrix_top_cofactor hh r c k hrle hcge rfl hc0
    (fun i hi => hr.injective hi) (fun j hj => hc.injective (hj.trans hc0.symm)) (X ζ)
  rw [hupd] at hcof
  set h0 : ℤ → Lambda := Function.update hh k 0 with hh0
  let S : Finset ℕ+ := (Finset.Icc 1 (k.toNat - 1)).image Nat.toPNat'
  have hζS : ζ ∉ S := by
    intro hmem
    obtain ⟨n, hn, hnz⟩ := Finset.mem_image.mp hmem
    have h1 := Finset.mem_Icc.mp hn
    have h2 := congrArg PNat.val hnz
    have h3 : (ζ : ℕ) = k.toNat := toPNat_val hk
    have h4 : (n.toPNat' : ℕ) = n := by simp [Nat.toPNat'_coe]; omega
    rw [h4] at h2
    omega
  have hent : ∀ d : ℤ, d ≤ k → d ≠ k → (h0 d).vars ⊆ S := by
    intro d hd hne
    rw [hh0, Function.update_of_ne hne]
    by_cases h1 : d < 0
    · have : hh d = 0 := by simp [hh, h1]
      rw [this]; simp
    · by_cases h2 : d = 0
      · subst h2; simp
      · have h3 : 0 < d := by omega
        rw [hh_pos h3, vars_X]
        intro x hx
        simp only [Finset.mem_singleton] at hx
        subst hx
        exact Finset.mem_image.mpr ⟨d.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  have hM : ∀ i j, (rawMatrix h0 r c i j).vars ⊆ S := by
    intro i j
    simp only [rawMatrix, Matrix.of_apply]
    by_cases h : r i - c j = k
    · rw [hh0, h, Function.update_self]; simp
    · exact hent _ (by have := hrle i; have := hcge j; omega) h
  have hz0 : pderiv ζ (rawMatrix h0 r c).det = 0 :=
    pderiv_eq_zero_of_notMem_vars (fun hm => hζS (Gamma.vars_det_subset _ S hM hm))
  have hz1 : pderiv ζ ((rawMatrix h0 r c).submatrix Fin.castSucc Fin.succ).det = 0 :=
    pderiv_eq_zero_of_notMem_vars (fun hm => hζS
      (Gamma.vars_det_subset _ S (fun i j => hM _ _) hm))
  have hsub : (rawMatrix h0 r c).submatrix Fin.castSucc Fin.succ =
      (rawMatrix hh r c).submatrix Fin.castSucc Fin.succ := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.submatrix_apply, rawMatrix, Matrix.of_apply]
    have : r (Fin.castSucc i) - c (Fin.succ j) ≠ k := by
      have h1 : r (Fin.castSucc i) < r (Fin.last N) := hr (Fin.castSucc_lt_last i)
      have h2 : 0 < c (Fin.succ j) := by
        have := hc (Fin.succ_pos j)
        rwa [hc0] at this
      omega
    rw [hh0, Function.update_of_ne this]
  have hc1 : pderiv ζ ((-1 : Lambda) ^ N) = 0 := by
    rw [show ((-1 : Lambda) ^ N) = C ((-1 : ℚ) ^ N) by simp]
    exact pderiv_C
  rw [hcof, map_add, hz0, Derivation.leibniz, Derivation.leibniz, hc1, hz1, pderiv_X_self, ← hsub]
  simp

/-- A board with nonzero corner (the paper's `κ ≠ 0`) has positive degree in its top raw. -/
theorem one_le_degreeOf_top {N : ℕ} (r c : Fin (N + 1) → ℤ) (hr : StrictMono r)
    (hc : StrictMono c) (hc0 : c 0 = 0) (hk : 0 < r (Fin.last N))
    (hcorner : ((rawMatrix hh r c).submatrix Fin.castSucc Fin.succ).det ≠ 0) :
    1 ≤ (rawMatrix hh r c).det.degreeOf ((r (Fin.last N)).toNat.toPNat') := by
  apply one_le_degreeOf_of_pderiv_ne_zero
  rw [pderiv_top_det r c hr hc hc0 hk]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hcorner


end Faithful

end SkewRestorationBash
