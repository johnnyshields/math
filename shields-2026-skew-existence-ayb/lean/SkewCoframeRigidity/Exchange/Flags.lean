/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Exchange/Flags.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Exchange.Natural

/-!
# Supports and vanishing of the physical coframes

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Periodic refinements of coframe exchange»
(`sec:periodic-exchange`): the coframe `U_D` is supported on the column flags `Y_D`, and `V_D`
vanishes at the row flags `X_D`, including the top flag `M` (by the graph equation).  Sorry-free.
-/

namespace SkewCoframeRigidity.Exchange

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Polynomial
open scoped Polynomial Matrix

variable {n : ℕ} {S : Setting n} {E : Type*} [Field E] [CharZero E]

namespace Point

variable (p : Point S E)

theorem V_row_eq_zero {D : BetaDiagram (n + 1)} (hD : S.IsMember D) (i : Fin (n + 1)) :
    (p.V D).coeff (D.row i).toNat = 0 := by
  have hM := hD.span_eq
  have hDn := hD.normalized
  have hrow0 := Coframe.row_zero_eq D hDn
  have hmem : (D.row i).toNat ≤ S.M := by
    have := D.row_strictAnti.antitone (Fin.zero_le i)
    omega
  unfold Point.V
  rw [PowerSeries.coeff_trunc, ite_eq_left (by omega)]
  unfold Point.U
  refine Fin.cases ?_ (fun k => ?_) i
  · have h1 : (D.row 0).toNat = span D := by omega
    have hT := p.properDet_ne_zero hD
    have h2 := schurOf_eq_cornerOf_mul_topQuotientOf p.h D hT
    rw [p.graph_member hD] at h2
    have h3 := (mul_eq_zero.mp h2.symm).resolve_left (p.corner_ne_zero hD)
    rw [h1]
    unfold topQuotientOf at h3
    exact h3
  · have h1 : (D.row k.succ).toNat = rowPos D k := by
      unfold rowPos; rw [hDn]; simp
    rw [h1, coframeOf_eq_uniPoly]
    exact coeff_rowPos_eq_zero p.h D _ (properMatrix_mulVec_coframeVecOf p.h D
      (p.properDet_ne_zero hD)) k

end Point

section Rearrange

variable {K : Type*} [CommRing K]

theorem sum_col_eq (D : BetaDiagram (n + 1)) (hDn : D.col (Fin.last n) = 0) (Lx : ℕ → K)
    (kv : Fin (n + 1) → K) :
    ∑ j, Lx (D.col j).toNat * kv j =
      ∑ y ∈ Finset.range (span D + 1), Lx y * ∑ b, if D.col b = (y : ℤ) then kv b else 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h0 : 0 ≤ D.col b := hDn ▸ D.col_strictAnti.antitone (Fin.le_last b)
  have h1 : D.col b ≤ (span D : ℤ) := by
    have := D.col_strictAnti.antitone (Fin.zero_le b)
    have := D.row_nonempty 0
    have := Coframe.row_zero_eq D hDn
    omega
  rw [Finset.sum_eq_single (D.col b).toNat]
  · rw [ite_eq_left (by omega)]
  · intro y _ hy
    rw [ite_eq_right (by omega), mul_zero]
  · intro hn
    exfalso; apply hn
    rw [Finset.mem_range]; omega

end Rearrange

namespace Point

variable (p : Point S E)

theorem sum_col_U {D : BetaDiagram (n + 1)} (hD : S.IsMember D) (Lx : ℕ → E) :
    ∑ j, Lx (D.col j).toNat * kerVec p.h D j =
      ∑ y ∈ Finset.range (S.M + 1), Lx y * (p.U D).coeff y := by
  rw [sum_col_eq D hD.normalized, hD.span_eq]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold Point.U
  rw [coeff_coframeOf_eq_sum p.h D hD.normalized y]

/-- `U_D` is supported on the column flags: `[U_D]_y = 0` for `y ∉ Y_D`. -/
theorem U_coeff_eq_zero_of_notMem {D : BetaDiagram (n + 1)} (hD : S.IsMember D) {y : ℕ}
    (hy : y ∉ flagY D) : (p.U D).coeff y = 0 := by
  unfold Point.U
  rw [coeff_coframeOf_eq_sum p.h D hD.normalized y]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [ite_eq_right]
  intro hb
  apply hy
  unfold flagY
  exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, by rw [hb]; simp⟩

/-- `V_D` vanishes on the row flags: `[V_D]_x = 0` for `x ∈ X_D`, including the top flag `M`. -/
theorem V_coeff_eq_zero_of_mem {D : BetaDiagram (n + 1)} (hD : S.IsMember D) {x : ℕ}
    (hx : x ∈ flagX D) : (p.V D).coeff x = 0 := by
  unfold flagX at hx
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  exact p.V_row_eq_zero hD i

end Point

end SkewCoframeRigidity.Exchange
