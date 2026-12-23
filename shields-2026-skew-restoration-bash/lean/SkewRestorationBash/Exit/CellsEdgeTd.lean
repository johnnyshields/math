/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsEdgeExact
import SkewRestorationBash.Exit.CellsEnterTd
import SkewRestorationBash.Exit.CellsEnterFinal
import SkewRestorationBash.Exit.CellsThreeBandProof

/-!
# The three-band equation on the tangent `t_d`

The three-band equation is linear in the raw index through the stride shift and the connection column.
The equations at `a = d` and `a = w`, combined as `E_d - ρ_d E_w`, give the equation with the shift
`T_d - ρ_d T_w` and the connection columns of the tangent.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

theorem three_band_comb_algebra {w : ℕ}
    (Dm Dt Dbm Dbt D1 Db1 Td Tw : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (ρ : Fin (w + 1) → CohField) (d : ℕ) (hd : d < w + 1)
    (hEd : Dm * Td * Dt + Dm * connMat (fun j => D1 j ⟨d, hd⟩) -
        connMat (fun j => D1 j ⟨d, hd⟩) * Dt =
      Dbm * Td * Dbt + Dbm * connMat (fun j => Db1 j ⟨d, hd⟩) -
        connMat (fun j => Db1 j ⟨d, hd⟩) * Dbt)
    (hEw : Dm * Tw * Dt + Dm * connMat (fun j => D1 j (Fin.last w)) -
        connMat (fun j => D1 j (Fin.last w)) * Dt =
      Dbm * Tw * Dbt + Dbm * connMat (fun j => Db1 j (Fin.last w)) -
        connMat (fun j => Db1 j (Fin.last w)) * Dbt) :
    Dm * (Td - ρ ⟨d, hd⟩ • Tw) * Dt + Dm * connMat (D1 *ᵥ tdVec w d hd ρ) -
        connMat (D1 *ᵥ tdVec w d hd ρ) * Dt =
      Dbm * (Td - ρ ⟨d, hd⟩ • Tw) * Dbt + Dbm * connMat (Db1 *ᵥ tdVec w d hd ρ) -
        connMat (Db1 *ᵥ tdVec w d hd ρ) * Dbt := by
  have hcol (M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
      M *ᵥ tdVec w d hd ρ = (fun j => M j ⟨d, hd⟩) - ρ ⟨d, hd⟩ • (fun j => M j (Fin.last w)) := by
    funext j
    simp only [tdVec, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
      Matrix.mulVec_single_one, smul_eq_mul]
    rfl
  rw [hcol D1, hcol Db1, connMat_sub, connMat_sub, connMat_smul, connMat_smul]
  have h := congrArg₂ (fun a b => a - ρ ⟨d, hd⟩ • b) hEd hEw
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add] at h ⊢
  rw [← sub_eq_zero] at h ⊢
  rw [← h]
  abel

/-- **The adjacent equation of a run.**  Two grids `t`, `1 + t` of a run, with the cut at the first grid
`p` (a free grid or the start of a cell) and the cuts at `t p`, `(1 + t) p + w + 1`, the source windows
equal to the native zero models at both, give `R(X_{1+t}, X_t) = 0` in the field omitting the selected
raw, with the connection `Ω_0 = M_{D_0 t_d}` and `T = T_d - ρ_d T_w`. -/
theorem cells_edge_exact {F H : Diagram} {n p w t S : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < p)
    (hs : 1 * p + 0 + (w + 1) ≤ n + 1) (htw : t * p + 0 + (w + 1) ≤ n + 1)
    (hm : (1 + t) * p + 0 + (w + 1) ≤ n + 1)
    (cH : ∀ c ∈ ({1 * p, t * p, (1 + t) * p + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore H c)
    (cHr : ∀ c ∈ ({1 * p, t * p, (1 + t) * p + w + 1} : Finset ℕ),
      HasPhysicalSquareCutBefore (rotate H) c)
    (cF : ∀ c ∈ ({1 * p, t * p, (1 + t) * p + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore F c)
    (cFr : ∀ c ∈ ({1 * p, t * p, (1 + t) * p + w + 1} : Finset ℕ),
      HasPhysicalSquareCutBefore (rotate F) c)
    (d : ℕ) (hd : d < w + 1) (N O : H8NativeRead w) (ρ : Fin (w + 1) → CohField)
    (hρd : ρ ⟨d, hd⟩ ∈ centralOtherRaws S)
    (hXm : ∀ i j, (headWin hHT p w (1 + t) - headWin hFT p w (1 + t)) i j ∈ centralOtherRaws S)
    (hXt : ∀ i j, (headWin hHT p w t - headWin hFT p w t) i j ∈ centralOtherRaws S)
    (hD0K : ∀ i j, (N.zeroModel - O.zeroModel) i j ∈ centralOtherRaws S)
    (hFt : headWin hFT p w t = N.zeroModel) (hFrt : headWin hFrT p w t = O.zeroModel)
    (hFm : headWin hFT p w (1 + t) = N.zeroModel) (hFrm : headWin hFrT p w (1 + t) = O.zeroModel)
    (hcal : ∀ i, centralInfinity S ((((N.zeroModel - O.zeroModel) -
      (headWin hFT p w 1 - headWin hFrT p w 1)) *ᵥ tdVec w d hd ρ) i) < 1)
    (hΔ : ∀ i, centralInfinity S (((headWin hHT p w 1 - headWin hFT p w 1) *ᵥ tdVec w d hd ρ) i) < 1) :
    let T' := ordinaryStrideShift CohField (w + 1) d -
      ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w
    let D0 := N.zeroModel - O.zeroModel
    pairedRiccati (T' * D0 + connMat (D0 *ᵥ tdVec w d hd ρ))
      (D0 * T' - connMat (D0 *ᵥ tdVec w d hd ρ)) T'
      (headWin hHT p w (1 + t) - headWin hFT p w (1 + t))
      (headWin hHT p w t - headWin hFT p w t) = 0 := by
  intro T' D0
  have h3 (a : Fin (w + 1)) := cells_three_band hF hH hwhole hFT hFrT hHT hHrT (s := 1) (t := t) a
    (by simpa using hp) hs htw hm cH cHr cF cFr
  have hEd := h3 ⟨d, hd⟩
  have hEw := h3 (Fin.last w)
  unfold ThreeBandEquation at hEd hEw
  dsimp only at hEd hEw
  have hcomb := three_band_comb_algebra
    (headWin hHT p w (1 + t) - headWin hHrT p w (1 + t)) (headWin hHT p w t - headWin hHrT p w t)
    (headWin hFT p w (1 + t) - headWin hFrT p w (1 + t)) (headWin hFT p w t - headWin hFrT p w t)
    (headWin hHT p w 1 - headWin hHrT p w 1) (headWin hFT p w 1 - headWin hFrT p w 1)
    (ordinaryStrideShift CohField (w + 1) d) (ordinaryStrideShift CohField (w + 1) w) ρ d hd hEd hEw
  have hpair (g : ℕ) (hg : g * p + 0 + (w + 1) ≤ n + 1) :
      headWin hHT p w g - headWin hHrT p w g =
        (headWin hFT p w g - headWin hFrT p w g) + (2 : ℕ) • (headWin hHT p w g - headWin hFT p w g) := by
    have h := cells_head_pair_sum hF hH hwhole hFT hFrT hHT hHrT hg
    have hR : headWin hHrT p w g = headWin hFT p w g + headWin hFrT p w g - headWin hHT p w g :=
      eq_sub_of_add_eq' h
    rw [hR, two_nsmul]
    abel
  rw [hpair _ hm, hpair _ htw, hpair _ hs] at hcomb
  have hDm : headWin hFT p w (1 + t) - headWin hFrT p w (1 + t) = D0 := by rw [hFm, hFrm]
  have hDt : headWin hFT p w t - headWin hFrT p w t = D0 := by rw [hFt, hFrt]
  rw [hDm, hDt] at hcomb
  let tt := tdVec w d hd ρ
  let Δ := (headWin hHT p w 1 - headWin hFT p w 1) *ᵥ tt
  let e := (headWin hFT p w 1 - headWin hFrT p w 1) *ᵥ tt - D0 *ᵥ tt
  have hv1 : ((headWin hFT p w 1 - headWin hFrT p w 1) +
      (2 : ℕ) • (headWin hHT p w 1 - headWin hFT p w 1)) *ᵥ tt = (D0 *ᵥ tt + e) + (2 : ℕ) • Δ := by
    simp only [e, Δ, two_nsmul, Matrix.add_mulVec]
    abel
  have hv2 : (headWin hFT p w 1 - headWin hFrT p w 1) *ᵥ tt = D0 *ᵥ tt + e := by
    simp only [e]; abel
  rw [hv1, hv2, connMat_add, connMat_two_smul] at hcomb
  have htt : ∀ j, tt j ∈ centralOtherRaws S := by
    intro j
    simp only [tt, tdVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine (centralOtherRaws S).sub_mem ?_ ((centralOtherRaws S).mul_mem hρd ?_)
    · rw [Pi.single_apply]; split_ifs
      · exact (centralOtherRaws S).one_mem
      · exact (centralOtherRaws S).zero_mem
    · rw [Pi.single_apply]; split_ifs
      · exact (centralOtherRaws S).one_mem
      · exact (centralOtherRaws S).zero_mem
  have hT' : ∀ i j, T' i j ∈ centralOtherRaws S := by
    intro i j
    simp only [T', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (centralOtherRaws S).sub_mem (stride_mem_other _ _ i j)
      ((centralOtherRaws S).mul_mem hρd (stride_mem_other _ _ i j))
  refine edge_exact_abstract S _ _ D0 T' tt Δ e hXm hXt hD0K hT' htt hΔ ?_
    (fun M hM => matrix_two_torsion_free M hM) hcomb
  intro j
  rw [← Valuation.map_neg]
  have := hcal j
  convert this using 2
  simp only [e, D0, Pi.sub_apply, Matrix.sub_mulVec, Pi.neg_apply]
  ring

end SkewRestorationBash
