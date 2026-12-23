/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleContext
import SkewRestorationBash.Exit.SingleHprodRaws

/-!
# Coframes of a profile involve only the raws below its top label

Every coefficient of the forward and the reflected coframe of a profile of top label `N` is a
quotient of polynomials in `h_1, …, h_{N-1}`.  Applied to the context of the preceding complete
bands, whose top label is the grid `j p`, this puts the earlier coframe coordinates in
`ℚ(h_1, …, h_{jp-1})`.
-/

namespace SkewRestorationBash

open SkewGluing SkewRibbonPeriod.Response Hprod

theorem proper_row_lt_top' {r : ℕ} (P : Profile r) (i : Fin r) :
    wholeProperRowFlags P i < P.xi 0 := P.xi_strictAnti (Fin.succ_pos i)

theorem proper_col_pos' {r : ℕ} (P : Profile r) (i : Fin r) : 0 < wholeProperColFlags P i := by
  change 0 < P.zeta i.castSucc
  have h : P.zeta (Fin.last r) < P.zeta i.castSucc :=
    P.zeta_strictAnti (Fin.castSucc_lt_last i)
  rwa [P.zeta_last] at h

/-- The forward coframe of a profile of top label at most `d` involves only the raws below `d`. -/
theorem profile_forward_inVars {r : ℕ} (P : Profile r) (d : ℕ) (hd : P.xi 0 ≤ d) (k : ℕ) :
    InVars (rawsBelow d) ((profileForwardCoframe P).coeff k) := by
  unfold profileForwardCoframe
  exact srcR_coeff_below _ _ d (SkewRibbonPeriod.kappa_ne_zero_profile P)
    (fun i => by
      have h1 := proper_row_lt_top' P i
      have h2 : wholeProperRowFlags P i = (P.xi ∘ Fin.succ) i := rfl
      omega)
    (fun j => (proper_col_pos' P j).le) k

/-- The reflected coframe of a profile of top label at most `d` involves only the raws below `d`. -/
theorem profile_reflected_inVars {r : ℕ} (P : Profile r) (d : ℕ) (hd : P.xi 0 ≤ d) (k : ℕ) :
    InVars (rawsBelow d) ((profileReflectedCoframe P).coeff k) := by
  rw [profile_reflected_coframe_eq]
  exact srcL_coeff_below _ _ _ d (SkewRibbonPeriod.kappa_ne_zero_profile P)
    (fun i => by
      have h1 := proper_row_lt_top' P i
      have h2 : wholeProperRowFlags P i = (P.xi ∘ Fin.succ) i := rfl
      omega)
    (fun j => proper_col_pos' P j) hd k

theorem contextProfile_xi_zero {p : ℕ} (hp : 0 < p) {H : Diagram} {j : ℕ} (hj : 0 < j)
    (hadm : BandsFeasible p H j) : (contextProfile hp hj hadm).xi 0 = (j * p : ℕ) := by
  unfold contextProfile
  exact flagProfile_xi_zero _ _ _ _ _ _ _ _ _ _ _

/-- The context of the preceding complete bands has all its forward coframe coordinates below
`h_{jp}`. -/
theorem context_forward_inVars {p : ℕ} (hp : 0 < p) {H : Diagram} {j : ℕ} (hj : 0 < j)
    (hadm : BandsFeasible p H j) (k : ℕ) :
    InVars (rawsBelow (j * p)) ((profileForwardCoframe (contextProfile hp hj hadm)).coeff k) :=
  profile_forward_inVars _ _ (by rw [contextProfile_xi_zero]) k

/-- The same for the reflected coframe. -/
theorem context_reflected_inVars {p : ℕ} (hp : 0 < p) {H : Diagram} {j : ℕ} (hj : 0 < j)
    (hadm : BandsFeasible p H j) (k : ℕ) :
    InVars (rawsBelow (j * p)) ((profileReflectedCoframe (contextProfile hp hj hadm)).coeff k) :=
  profile_reflected_inVars _ _ (by rw [contextProfile_xi_zero]) k

end SkewRestorationBash
