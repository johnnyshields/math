/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleHprodVars
import SkewRestorationBash.Exit.SingleSpliceGradient

/-!
# Raws below a bound

The coframe coefficients of a board whose rows are all below `d` involve only the raws
`h_1, …, h_{d-1}`.  The forward coframe of a splice agrees below the seam with that of its
prefix, so the coefficients of the forward coframe of `Q = Y ⋆ W` in degrees at most the span of
`Y` involve only raws below `d`.
-/

namespace SkewRestorationBash

namespace Hprod

open SkewGluing SkewRibbonPeriod.Response MvPolynomial SkewCofactorIndependence SkewCoframeRigidity

/-- The raws `h_1, …, h_{d-1}`. -/
def rawsBelow (d : ℕ) : Finset ℕ+ := (Finset.Icc 1 (d - 1)).image Nat.toPNat'

theorem notMem_rawsBelow (d : ℕ+) (v : ℕ) (hv : v ≤ d) : d ∉ rawsBelow v := by
  intro hmem
  obtain ⟨n, hn, hnz⟩ := Finset.mem_image.mp hmem
  have h1 := Finset.mem_Icc.mp hn
  have h2 := congrArg PNat.val hnz
  have h4 : (n.toPNat' : ℕ) = n := by simp [Nat.toPNat'_coe]; omega
  rw [h4] at h2
  omega

theorem hh_vars_rawsBelow (d : ℕ) (z : ℤ) (hz : z < d) : (hh z).vars ⊆ rawsBelow d := by
  by_cases h1 : z < 0
  · rw [hh_of_neg h1]; simp
  · by_cases h2 : z = 0
    · subst h2; simp
    · have h3 : 0 < z := by omega
      obtain ⟨k, rfl⟩ : ∃ k : ℕ+, ((k : ℕ) : ℤ) = z := ⟨⟨z.toNat, by omega⟩, by simp; omega⟩
      rw [hh_pnat, MvPolynomial.vars_X]
      intro x hx
      simp only [Finset.mem_singleton] at hx
      subst hx
      exact Finset.mem_image.mpr ⟨(x : ℕ), Finset.mem_Icc.mpr ⟨x.pos, by omega⟩, by simp⟩

/-- Forward coframe coefficients of a list with all rows below `d` and columns nonnegative. -/
theorem srcR_coeff_below {n : ℕ} (I C : Fin n → ℤ) (d : ℕ) (hκ : (jtMatrix I C).det ≠ 0)
    (hI : ∀ i, I i < d) (hC : ∀ j, 0 ≤ C j) (k : ℕ) :
    InVars (rawsBelow d) ((srcR I C).coeff k) :=
  srcR_coeff_inVars I C _ hκ (fun i j => hh_vars_rawsBelow d _ (by have := hI i; have := hC j; omega))
    (fun i => hh_vars_rawsBelow d _ (hI i)) k

/-- Reflected coframe coefficients, with `N ≤ d` and columns positive. -/
theorem srcL_coeff_below {n : ℕ} (I C : Fin n → ℤ) (N : ℤ) (d : ℕ) (hκ : (jtMatrix I C).det ≠ 0)
    (hI : ∀ i, I i < d) (hC : ∀ j, 0 < C j) (hN : N ≤ d) (k : ℕ) :
    InVars (rawsBelow d) ((srcL I C N).coeff k) :=
  srcL_coeff_inVars I C N _ hκ
    (fun i j => hh_vars_rawsBelow d _ (by have := hI i; have := hC j; omega))
    (fun j => hh_vars_rawsBelow d _ (by have := hC j; omega)) k

theorem col_nonneg_of_norm {n : ℕ} (D : BetaDiagram (n + 1)) (hD : IsNorm D) (j : Fin n) :
    0 ≤ D.col j.castSucc := (col_pos_of_norm D hD j).le

/-- The forward coframe of the splice `Y ⋆ W` agrees, through degree `d = span Y`, with that of
`Y`, and those coefficients involve only the raws below `d`. -/
theorem forward_coeff_of_splice_inVars {w y : ℕ} (W : BetaDiagram (w + 1)) (Y : BetaDiagram (y + 1))
    (hW : IsNorm W) (hY : IsNorm Y)
    (PY : Profile y) (P : Profile (w + y))
    (hxY : PY.xi = Y.row) (hzY : PY.zeta = Y.col)
    (hxU : P.xi = (splice W Y hW hY).row) (hzU : P.zeta = (splice W Y hW hY).col)
    (hκ : (jtMatrix (wholeProperRowFlags P) (wholeProperColFlags P)).det ≠ 0)
    (hκY : (jtMatrix (wholeProperRowFlags PY) (wholeProperColFlags PY)).det ≠ 0)
    (k : ℕ) (hk : (k : ℤ) ≤ Y.row 0) :
    InVars (rawsBelow (Y.row 0).toNat) ((profileForwardCoframe P).coeff k) := by
  have hrY : ∀ i : Fin y, Y.row i.succ < Y.row 0 := fun i => Y.row_strictAnti (Fin.succ_pos i)
  have hcW : ∀ j : Fin w, 0 < W.col j.castSucc := col_pos_of_norm W hW
  have hz : ∀ (i : Fin y) (j : Fin w), Y.row i.succ - (Y.row 0 + W.col j.castSucc) < 0 :=
    fun i j => by have := hrY i; have := hcW j; omega
  unfold profileForwardCoframe at *
  rw [profile_proper_rows _ P hxU, profile_proper_cols _ P hzU, splice_proper_rows,
    splice_proper_cols] at hκ ⊢
  rw [profile_proper_rows Y PY hxY, profile_proper_cols Y PY hzY] at hκY
  rw [SpliceCoframe.splice_forward_coframe_prefix' (fun i : Fin w => W.row i.succ)
    (fun j : Fin w => W.col j.castSucc) (fun i : Fin y => Y.row i.succ)
    (fun j : Fin y => Y.col j.castSucc) (Y.row 0) hκ hκY hz hcW k hk]
  have hd : (Y.row 0 : ℤ) = ((Y.row 0).toNat : ℤ) := by
    have : 0 < Y.row 0 := by
      have := Y.row_nonempty 0
      have h2 : 0 ≤ Y.col 0 := by
        have := Y.col_strictAnti.antitone (Fin.le_last 0)
        have h3 : Y.col (Fin.last y) = 0 := hY
        omega
      omega
    omega
  refine srcR_coeff_below _ _ _ hκY (fun i => ?_) (fun j => col_nonneg_of_norm Y hY j) k
  have := hrY i; omega

end Hprod

end SkewRestorationBash
