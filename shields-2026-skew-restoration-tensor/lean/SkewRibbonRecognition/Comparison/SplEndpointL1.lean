-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplEndpointL1.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplEndpointL1.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplEndpointL1.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplEndpointLv
import SkewRibbonRecognition.Comparison.SplMateCol

/-!
# The low rows and columns of the endpoint zero equation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`:
* `endpointL1_of_mates`: a surviving low row \(i < v\) would be a missing row with
  \(i - \delta\) a row; the mate \(r + i\) of that row is a row, so \(i\) is a row by periodicity
  and \([z^i] H G_J = 0\).
* `endpointL2_of_mates`: a surviving low column \(j\) with \(\delta < j \le v\) has the mate
  \(j - \delta\) a column, so \([z^{N-(j-\delta)}] H C_J = 0\).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

variable {L : LandingData}

set_option maxHeartbeats 1600000 in
/-- **The low rows vanish.** -/
theorem endpointL1_of_mates (o : OriginalMark L) (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases (L.μ.width : ℤ) 0) (hwv : L.w < L.μ.width) : EndpointL1 L := by
  classical
  unfold EndpointL1
  set P := (cellProfile L.μ.E).2 with hP
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  have hNx : P.xi 0 = (SkewGluing.span L.μ.E : ℤ) := (span_eq_xi_zero hl.1.1).symm
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hδnn : (L.δ.toNat : ℤ) = L.δ := Int.toNat_of_nonneg (by omega)
  have hwr : (L.w : ℤ) < L.μ.period := L.w_lt
  have hQ0 : P.rotate.xi 0 = P.xi 0 := by rw [Profile.xi_rotate]; simp [Profile.zeta_last]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  by_cases hiδ : (i : ℤ) ≤ L.δ
  · rw [leftCoframeOf_fracLetters_eq, coframeOf_coeff_eq_zero P.rotate _ (by
      rw [hQ0, hNx]; omega), mul_zero]
  · rw [coeff_leftCoframeOf_eq_gfullK]
    have hC : gfullK hΛK P.rotate (((SkewGluing.span L.μ.E + L.δ.toNat - i : ℕ)) : ℤ)
        = cfK hΛK P ((i : ℤ) - L.δ) := by
      rw [cfK_eq_gfullK_rotate]; congr 1; omega
    rw [hC]
    by_cases hX : ((i : ℤ) - L.δ) ∈ betaX L.μ.E
    · have hmem := mate_row_mem L (mates_of_originalMark o) hX (by omega) (by omega)
      have hiX : (i : ℤ) ∈ betaX L.μ.E := by
        have hper := (ordinary_period hl hc hph hW (x := (i : ℤ)) (by omega) (by omega)).1
          (by omega)
        have hm1 := ((mem_betaX_iff_Xw hl.1.1 _).1 (show (L.μ.period : ℤ) + i ∈ betaX L.μ.E by
          convert hmem using 1; omega)).2.2
        exact (mem_betaX_iff_Xw hl.1.1 _).2 ⟨by omega, by omega, by rw [hper]; exact hm1⟩
      obtain ⟨j, hj⟩ := Endpoints.mem_betaX_iff.mp hiX
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exfalso; rw [hNx] at hj; omega
      · have h0 := coeff_HG_vanishes_at_rows P j'
        rw [hj, Int.toNat_natCast] at h0
        rw [h0, zero_mul]
    · rw [cfK_eq_zero_of_not_mem hΛK P _ (fun j hj => hX (Endpoints.mem_betaX_iff.mpr ⟨j, hj⟩)),
        mul_zero]

set_option maxHeartbeats 1600000 in
/-- **The low columns vanish.** -/
theorem endpointL2_of_mates (o : OriginalMark L) (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases (L.μ.width : ℤ) 0) (hwv : L.w < L.μ.width) : EndpointL2 L := by
  classical
  unfold EndpointL2
  set P := (cellProfile L.μ.E).2 with hP
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -, -, -, -, -, -, -, hYv, -⟩ :=
    ordWords hl hW hc hph
  have hNx : P.xi 0 = (SkewGluing.span L.μ.E : ℤ) := (span_eq_xi_zero hl.1.1).symm
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hδnn : (L.δ.toNat : ℤ) = L.δ := Int.toNat_of_nonneg (by omega)
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Finset.mem_Ico] at hm
  rw [coeff_coframeOf_eq_gfullK]
  by_cases hcol : ∃ i, P.zeta i = (((SkewGluing.span L.μ.E + L.δ.toNat - m : ℕ)) : ℤ)
  · obtain ⟨i, hi⟩ := hcol
    have hjY : (((SkewGluing.span L.μ.E + L.δ.toNat - m : ℕ)) : ℤ) ∈ betaY L.μ.E :=
      Endpoints.mem_betaY_iff.mpr ⟨i, hi⟩
    have hjv : (((SkewGluing.span L.μ.E + L.δ.toNat - m : ℕ)) : ℤ) < L.μ.width := by
      rcases lt_or_eq_of_le (show (((SkewGluing.span L.μ.E + L.δ.toNat - m : ℕ)) : ℤ)
          ≤ L.μ.width by omega) with h | h
      · exact h
      · exfalso
        have := ((mem_betaY_iff_Yw hl.1.1 _).1 hjY).2.2
        rw [h] at this
        omega
    have hmate := mate_col_mem L (mates_of_originalMark o) hW hc hph hwv hjY (by omega) hjv
    obtain ⟨i', hi'⟩ := Endpoints.mem_betaY_iff.mp hmate
    by_cases hlast : i' = Fin.last _
    · exfalso; rw [hlast, Profile.zeta_last] at hi'; omega
    · obtain ⟨c, rfl⟩ := Fin.exists_castSucc_eq.2 hlast
      have h0 := coeff_HC_vanishes_at_cols P c
      have e : (P.xi 0 - P.zeta c.castSucc).toNat = m := by rw [hi', hNx]; omega
      rw [e] at h0
      rw [h0, zero_mul]
  · rw [gfullK_eq_zero_of_not_col hΛK P _ (fun i hi => hcol ⟨i, hi⟩), mul_zero]

end SkewRibbonRecognition
