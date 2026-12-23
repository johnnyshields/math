-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Core/Gaps.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Core/Gaps.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Core/Gaps.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.TopComponent
import SkewRibbonPeriod.CellCut.Saturation.Core.GapCoarsening

/-!
# Gaps in `{0, 1}` and the Hessenberg shape

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the first paragraph of the proof: for a connected
profile with `κ = ∂_{h_R} Q = h_1^c`, the adjacent gaps `g_i` are zero or one, and the interior row
inequalities `r_i > g_{i-1} + g_i` make the Jacobi--Trudi matrix upper Hessenberg.

The minor `κ` is the determinant of the board with beta lists `(ξ_{i+1})`, `(ζ_i)`, whose diagonal
is the gap list; its diagonal monomial has coefficient one, so the monomial of `h_1^c` is the
diagonal one.

**Differs from the paper's route.**  The paper reads the gaps off the components of `C^-`
(positive components are cells by irreducibility); here the diagonal monomial of the minor is
compared directly with `h_1^c`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative SkewGluing MvPolynomial

/-- If the minor `κ` of a connected profile is `h_1^c`, every adjacent gap is `0` or `1`. -/
theorem gaps_zero_one {n : ℕ} (P : Profile n) (c : ℕ)
    (h : betaDet (fun i : Fin n => P.xi i.succ) (fun i : Fin n => P.zeta i.castSucc) =
      (X 1 : Lam) ^ c) (j : Fin n) : P.g j = 0 ∨ P.g j = 1 := by
  have hξ : StrictAnti (fun i : Fin n => P.xi i.succ) :=
    P.xi_strictAnti.comp_strictMono (Fin.strictMono_succ)
  have hζ : StrictAnti (fun i : Fin n => P.zeta i.castSucc) :=
    P.zeta_strictAnti.comp_strictMono (Fin.strictMono_castSucc)
  have hext := (betaDet_extremal hξ hζ (fun i => P.zeta_le_xi_succ i)).1
  rw [h, coeff_X_pow] at hext
  have hmon : Finsupp.single (1 : ℕ+) c = betaMon (fun i : Fin n => P.xi i.succ)
      (fun i : Fin n => P.zeta i.castSucc) := by
    by_contra hne
    rw [if_neg hne] at hext
    exact zero_ne_one hext
  by_contra hj
  have hge : 2 ≤ P.g j := by omega
  have := congrArg (fun m : ℕ+ →₀ ℕ => m (Nat.toPNat' (P.g j))) hmon
  simp only [betaMon, Finsupp.coe_finset_sum, Finset.sum_apply, hExp_apply,
    Finsupp.single_apply] at this
  have hpos : (0 : ℕ) < P.g j := by omega
  have hne1 : (1 : ℕ+) ≠ Nat.toPNat' (P.g j) := by
    intro e
    have := congrArg PNat.val e
    simp [Nat.toPNat'] at this
    omega
  rw [if_neg hne1] at this
  have h0 := (Finset.sum_eq_zero_iff.mp this.symm) j (Finset.mem_univ _)
  rw [if_pos] at h0
  · exact one_ne_zero h0
  · rw [P.xi_succ_sub_zeta_castSucc j]
    simp only [Nat.toPNat', Nat.succPNat_coe, Nat.succ_pred_eq_of_pos hpos]
    omega

/-- The interior row inequalities `r_k > g_{k-1} + g_k` make the Jacobi--Trudi matrix of a
connected profile upper Hessenberg. -/
theorem profile_hessenberg {n : ℕ} (P : Profile n)
    (hint : ∀ (a b : Fin n) (hb : (b : ℕ) = a + 1), P.g a + P.g b < P.r b.castSucc) :
    ∀ i j : Fin (n + 1), (j : ℕ) + 1 < i → P.xi i < P.zeta j := by
  intro i j hij
  have hj2 : (j : ℕ) + 2 < n + 2 := by have := i.isLt; omega
  let a : Fin n := ⟨j, by have := i.isLt; omega⟩
  let b : Fin n := ⟨j + 1, by have := i.isLt; omega⟩
  have hk := hint a b rfl
  have h1 := P.zeta_castSucc a
  have h2 := P.zeta_castSucc b
  have e1 : a.castSucc = j := Fin.ext rfl
  have e2 : a.succ = b.castSucc := Fin.ext rfl
  have e3 : b.succ = (⟨j + 2, by have := i.isLt; omega⟩ : Fin (n + 1)) := Fin.ext rfl
  rw [e1, e2] at h1
  rw [e3] at h2
  have h3 := P.xi_sub_zeta (⟨j + 2, by have := i.isLt; omega⟩ : Fin (n + 1))
  have h4 : P.xi i ≤ P.xi ⟨j + 2, by have := i.isLt; omega⟩ :=
    P.xi_strictAnti.antitone (by rw [Fin.le_def]; simp; omega)
  omega

/-- **Interval-cycle expansion of a cell-interior connected profile** (`eq:cell-coarsenings`):
if `κ = h_1^c` and the interior row inequalities hold, the Schur function of the profile is the
signed sum over contiguous partitions of its rows of the products of
`h_{q_B} h_1^{(gap-one edges in B)}`. -/
theorem profile_gapForm {n : ℕ} (P : Profile n) (c : ℕ)
    (h : betaDet (fun i : Fin n => P.xi i.succ) (fun i : Fin n => P.zeta i.castSucc) =
      (X 1 : Lam) ^ c)
    (hint : ∀ (a b : Fin n) (hb : (b : ℕ) = a + 1), P.g a + P.g b < P.r b.castSucc) :
    P.schur = ∑ K ∈ (Finset.Ioo 0 (n + 1)).powerset,
      (-1 : CompleteRing) ^ (n + 1 - 1 - K.card) *
        (((cutList K (n + 1)).zip (cutList K (n + 1)).tail).map
          fun p => gapWt (extX P.xi) (extY P.zeta) p.2 p.1).prod := by
  rw [← boardDet_profile]
  refine boardDet_gapForm (Nat.succ_pos n) P.xi P.zeta P.zeta_nonneg (profile_hessenberg P hint) ?_
  intro k hk
  have hk' : k < n := by omega
  have e1 : extX P.xi (k + 1) = P.xi ⟨k + 1, hk⟩ := by simp [extX, hk]
  have e2 : extY P.zeta k = P.zeta ⟨k, by omega⟩ := by simp [extY, show k < n + 1 by omega]
  rw [e1, e2]
  have := P.xi_succ_sub_zeta_castSucc ⟨k, hk'⟩
  have e3 : (⟨k, hk'⟩ : Fin n).succ = ⟨k + 1, hk⟩ := Fin.ext rfl
  have e4 : (⟨k, hk'⟩ : Fin n).castSucc = ⟨k, by omega⟩ := Fin.ext rfl
  rw [e3, e4] at this
  rw [this]
  have hg := gaps_zero_one P c h ⟨k, hk'⟩
  omega

end SkewRibbonPeriod
