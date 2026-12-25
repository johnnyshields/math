/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CellFreeRun.lean (cited tensor)
import SkewRestorationTensor.ClosedPath
import SkewRestorationTensor.GaugedHeadFlags
import SkewRestorationTensor.NonribbonChainStep
import SkewRestorationClock.Cell.AdmCellFacts
import SkewRestorationClock.Cell.AdmCellSetup
import SkewRestorationClock.Cell.PropAdmissionOfFinal

/-!
# Admission by the two-free-first trace

For the two-free-first run of `lem:cell`, the response discrepancy is its first deviation.
The self identity supplies the entrance; the full-driver projected stop supplies the exit.
Recovering the first padded inverse from the upper entries then gives `eq:admission`.
-/

namespace SkewRestorationTensor

open Matrix SkewRestorationClock.Operators PowerSeries
open scoped Matrix

variable {K : Type*} [Field K] [IsFormallyReal K] {w n : ℕ}

namespace ClosedPath

/-- The cell run with response discrepancy `X₁` has zero upper entries. The two extra slots in
`X` are the zero endpoints and are not measured. -/
theorem cell_run_upper_zero {weight : Coeff K w} {G : Block K w}
    (hw : weight (Fin.last w) = 1) (X : Fin (n + 3) → Block K w)
    (hfirst : X 0 = 0) (hlast : X (Fin.last (n + 2)) = 0)
    (hD : G + (2 : K) • X (Fin.succ 0) = -adjoint weight G)
    (hcorner : ∀ i, X i 0 (Fin.last w) = 0)
    (hself : ∀ i, i ≠ 0 → i ≠ Fin.last (n + 2) → ∀ u, selfError G (X i) u = 0)
    (hinterior : ∀ (i : Fin (n + 2)), i ≠ 0 → i ≠ Fin.last (n + 1) → ∀ u,
      edgeError G (X (Fin.succ 0)) (X i.castSucc) (X i.succ) u = 0)
    (hexit : ∀ u, HasScalarImage (edgeError G (X (Fin.succ 0))
      (X (Fin.last (n + 1)).castSucc) 0 u)) : ∀ i r c, r ≤ c → X i r c = 0 := by
  have hs (i : Fin (n + 3)) (u : Coeff K w) :
      ∃ a : K, selfError G (X i) u = a • scalarOutput weight := by
    refine ⟨0, ?_⟩
    rw [zero_smul]
    by_cases hi : i = 0
    · rw [hi, hfirst]
      simp [selfError]
    by_cases hj : i = Fin.last (n + 2)
    · rw [hj, hlast]
      simp [selfError]
    exact hself i hi hj u
  refine closed_path (J := X (Fin.succ 0)) X hfirst hlast hw hcorner hs ?_
  intro i u hu
  by_cases hi : i = 0
  · subst i
    rw [show X (0 : Fin (n + 2)).castSucc = 0 from hfirst,
      entrance_zero hu (hs (Fin.succ 0)), Matrix.mul_zero, trace_zero]
  by_cases hj : i = Fin.last (n + 1)
  · subst i
    rw [Fin.succ_last, hlast, full_driver_exit_zero hw hD (hs (Fin.succ 0)) hexit hu,
      Matrix.mul_zero, trace_zero]
  rw [hinterior i hi hj u, Matrix.mul_zero, trace_zero]

end ClosedPath

open ClosedPath
open SkewGluing SkewRestorationClock SkewRestorationClock.Cell SkewRestorationClock.Compensation
  SkewRestorationClock.Grid SkewRestorationClock.Words SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon

/-- In the all-cell case with both first heads free, the first actual start supplies a later
stop candidate. The border comparison gives the free-first identity in both readings. -/
theorem cell_free_first_observations {r s p : ℕ} {P Q : Profile (r + 1)} (K : Profile s)
    {χ : Chart} (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf P.cells)
    (hS : P.schur = Q.schur) (e : Prof.span Q = Prof.span P)
    (hK : Prof.span K = p + χ.ω.width) (hwin : WindowsAgree p K.cells Q.cells)
    (hcells : AllLargeAreCells Q p χ.ω.width)
    (hlarge : ∃ a l, LargeComp Q p χ.ω.width a l)
    (hfree : ¬ ((∃ l, LargeComp Q p χ.ω.width 1 l) ∨
      ∃ a l, LargeComp Q p χ.ω.width a l ∧ a + l = span χ.D - 1)) :
    let m := Prof.span P
    let L := castBoard Q e
    let w := χ.ω.width
    let W := boardW m L jtSeries
    ∃ k, 2 ≤ k ∧ k < span χ.D ∧
      (∀ j, 1 ≤ j → j < k →
        ¬ CoverHead Q p w j ∧ ¬ CoverHead Q p w (span χ.D - j)) ∧
      (CellStartY p w (k * p) L ∨ CellStartY p w (k * p) (antiT L)) ∧
      FreeHeadCuts L p w (span χ.D) (CoverHead Q p w) ∧ IsCut L (span χ.D * p) ∧
      (∀ x, rhoRow w W ⬝ᵥ x = 0 →
        headT m w p L jtSeries *ᵥ x = headT m w (span χ.D * p) L jtSeries *ᵥ x) ∧
      (∀ x, rhoRow w W ⬝ᵥ x = 0 →
        headT m w p (antiT L) jtSeries *ᵥ x = headT m w (span χ.D * p) (antiT L) jtSeries *ᵥ x) := by
  obtain ⟨hsP, _, hM, hp, hw⟩ := hχ.span_data hch
  have hs : Prof.span Q = span χ.D * p + χ.ω.width := e.trans (Prof.span_cells.symm.trans hsP)
  have hsKQ : p + χ.ω.width ≤ Prof.span Q := by
    have := Nat.mul_le_mul_right p (show 1 ≤ span χ.D by omega)
    omega
  have hc (A B : ℕ) (h : IsPosComp (profRows Q, profCols Q) A B) (hl : p ≤ B - A) :
      B = A + (p + χ.ω.width) := by
    have := hcells A B h hl
    have := h.1
    omega
  obtain ⟨hini, hterm⟩ := words_of_WA Q K hw hK (by omega) hwin
  have hkwin := kwin_of_windows Q K hw hK hwin (fun g h =>
    compWindows_of_chart hS hχ.1 hch hχ.2 rfl hM hp hw rfl hsP h (by omega) (by omega))
  obtain ⟨k, hk, hkM, hP, hT, hat⟩ := earliest_start Q (by omega) hs hlarge
  have hk2 : 2 ≤ k := by
    by_contra! h
    obtain rfl : k = 1 := by omega
    exact hfree hat
  obtain ⟨hcuts, cM, _, hplus, hminus⟩ := cellSetting_facts K hS hχ.1 hch hχ.2 rfl rfl e
    hk2 hkM hK hini hterm hc hkwin hP hT hat
  have hstart := cellStart_of_setting K hS hχ.1 hch hχ.2 rfl rfl e hk2 hkM hK hini hterm
    hc hkwin hP hT hat
  exact ⟨k, hk2, hkM, fun j hj hjk => free_before_start hP hT j hj hjk, hstart, hcuts, cM,
    by simpa only [headT, one_mul] using hplus, by simpa only [headT, one_mul] using hminus⟩

/-- The two-free-first run yields projected admission from the paired observations and the
free-first comparison. The two inverses model the first free head and the terminal reference
at the last internal head, in the same low gauge. -/
theorem cell_projected_admission_of_free_run {weight : Coeff K w} {H U : K⟦X⟧}
    {L L' A T Tminus Cminus : Block K w} {C I C' I' : Finset (Fin (w + 1))}
    (hH : constantCoeff H ≠ 0) (hU : constantCoeff U ≠ 0)
    (hL : IsPaddedInverse (mulMat w H) L C I) (hL' : IsPaddedInverse (mulMat w H) L' C' I')
    (hw : weight (Fin.last w) = 1) (X : Fin (n + 3) → Block K w)
    (hfirst : X 0 = 0) (hlast : X (Fin.last (n + 2)) = 0)
    (hx1 : X (Fin.succ 0) = projOpOf L H U - projOpOf L' H U)
    (hfirstPlus : projOpOf L H U = adjoint weight Cminus)
    (hfirstMinus : Cminus - X (Fin.succ 0) = adjoint weight (projOpOf L' H U))
    (hA : A = adjoint weight Tminus)
    (hcorner : ∀ i, X i 0 (Fin.last w) = 0)
    (hself : ∀ i, i ≠ 0 → i ≠ Fin.last (n + 2) → ∀ u, ∃ a b : K,
      let Cplus := projOpOf L' H U
      edge (Cplus + X i) (Cplus + X i) u (Cplus *ᵥ u + a • Pi.single 0 1) +
        edge (Cminus - X i) (Cminus - X i) u (Cminus *ᵥ u + b • Pi.single 0 1) =
          edge Cplus Cplus u (Cplus *ᵥ u) + edge Cminus Cminus u (Cminus *ᵥ u))
    (hinterior : ∀ (i : Fin (n + 2)), i ≠ 0 → i ≠ Fin.last (n + 1) → ∀ u,
      edgeError (projOpOf L' H U - Cminus) (X (Fin.succ 0)) (X i.castSucc) (X i.succ) u = 0)
    (hexit : ∀ u, HasScalarImage (edgeError (projOpOf L' H U - Cminus) (X (Fin.succ 0))
      (X (Fin.last (n + 1)).castSucc) 0 u))
    (hfree : ∀ u, rho weight u = 0 → projOpOf L H U *ᵥ u = T *ᵥ u)
    (hfreeTurned : ∀ u, rho weight u = 0 → (Cminus - X (Fin.succ 0)) *ᵥ u = Tminus *ᵥ u) :
    ∀ u, rho weight u = 0 → ∃ a : K, (A - T) *ᵥ u = a • (Pi.single 0 1 : Coeff K w) := by
  have hD := first_pair_contrast (weight := weight) (P := projOpOf L' H U) (Q := Cminus)
    (J := X (Fin.succ 0)) (by rw [← hfirstPlus, hx1]; abel) hfirstMinus
  have href : HasScalarImage (A - projOpOf L' H U) := by
    have hz : ∀ u, rho weight u = 0 → (Tminus - (Cminus - X (Fin.succ 0))) *ᵥ u = 0 := by
      intro u hu
      rw [Matrix.sub_mulVec, hfreeTurned u hu, sub_self]
    have h := adjoint_has_scalar_image_of_ker_zero hw hz
    rwa [adjoint_sub, hfirstMinus, adjoint_adjoint hw, ← hA] at h
  have hupper := cell_run_upper_zero hw X hfirst hlast hD hcorner
    (fun i hi hi' u => by
      obtain ⟨_, _, h⟩ := hself i hi hi' u
      exact self_error_of_paired_observation h) hinterior hexit
  have hL_eq := padded_inverse_eq_of_gauged_upper hH hU hL hL' (fun i j hij => by
    have h := hupper (Fin.succ 0) i j hij
    rw [hx1, Matrix.sub_apply, sub_eq_zero] at h
    exact h)
  intro u hu
  obtain ⟨a, ha⟩ := href u
  have he := hfree u hu
  rw [hL_eq] at he
  rw [Matrix.sub_mulVec, he] at ha
  exact ⟨a, by rwa [Matrix.sub_mulVec]⟩

end SkewRestorationTensor
