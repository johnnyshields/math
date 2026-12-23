-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/DualCfChart.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/DualCfChart.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/DualCfChart.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CofacePKTransfer
import SkewRibbonRecognition.Endpoints.ChartZeroOrd
import SkewRibbonRecognition.Cofaces.CofaceSupport

/-!
# The numerator coefficient of the rotation at the chart alphabet is nonzero

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`, `ph:P-borders`.  For a
case-(a) finer `J`, `N = r + v` and the dual clock row `r + t`, the numerator coefficient
`P^{rot}_{N - (r+t)}` of the rotation of `J`, read at the letters of `J`'s chart, is nonzero.  Over
`Λ` it is `cofaceP` of the rotation, nonzero since `r + t` is not a column of `J`
(`Yw(r+t) = 0`).  The chart letters specialize `Λ` below `2r`, so
`cofacePKl_ne_zero_of_spec` carries it to the chart.

* `dual_cf_numerator_ne_zero_chart`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison Endpoints Matrix

theorem cofacePKl_hΛK_eq {n : ℕ} (Q : Profile n) (a : ℤ) :
    cofacePKl hΛK (properRows Q) (properCols Q) a = cofaceP Q a := by
  have e : jtK hΛK (properRows Q) (properCols Q) = jtF (properRows Q) (properCols Q) := by
    ext i j; simp [jtK, jtF, SkewGluing.jtMatrix, hΛK]
  unfold cofacePKl cofaceP
  rw [e]
  simp only [hΛK, rowVecF, zeroCol, dotProduct]
  rfl

section Chart

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

set_option maxHeartbeats 800000 in
/-- **`hcfJ`.**  The numerator coefficient of the rotation of `J` at index `N - (r + t)` is nonzero
over `J`'s chart alphabet. -/
theorem dual_cf_numerator_ne_zero_chart :
    (numeratorOfProfile (fun m : ℕ => landingAlphabet L s.toNat t.toNat m)
      (cellProfile L.μ.E).2.rotate).coeff
        ((span L.μ.E : ℤ) - (L.μ.period + t)).toNat ≠ 0 := by
  classical
  obtain ⟨R, _, f, φ, hR, hf, hfR, hφ⟩ := ordinary_chart_specialization hc hW hph
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  set P := (cellProfile L.μ.E).2 with hPdef
  have hN : P.xi 0 = (span L.μ.E : ℤ) := (span_eq_xi_zero hl.1.1).symm
  set a : ℤ := (span L.μ.E : ℤ) - (L.μ.period + t) with ha
  have ha0 : 0 < a := by omega
  have haN : a < P.xi 0 := by omega
  have hQ0 : P.rotate.xi 0 = P.xi 0 := by rw [Profile.xi_rotate]; simp [Profile.zeta_last]
  have hat : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha0.le
  have hnum := coeff_numeratorOfProfile_cofacePK
    (fun n : ℤ => landingAlphabet L s.toNat t.toNat n) P.rotate
    (fun m hm => by
      unfold landingAlphabet chartAlphabet; simp [hm]) a.toNat (by rw [hat, hQ0]; exact haN)
  rw [hnum, cofacePK_eq_cofacePKl, hat, ← hfR]
  have hrow : ∀ i : Fin (cellProfile L.μ.E).1, properRows P.rotate i < 2 * L.μ.period := fun i => by
    have := P.rotate.xi_strictAnti.antitone (Fin.zero_le i.succ)
    simp only [properRows]; omega
  have hcol : ∀ j : Fin (cellProfile L.μ.E).1, 0 ≤ properCols P.rotate j := fun j => by
    simp only [properCols]
    have := P.rotate.zeta_strictAnti.antitone (Fin.le_last j.castSucc)
    rw [Profile.zeta_last] at this; exact this
  have hΛ : cofacePKl hΛK (properRows P.rotate) (properCols P.rotate) a ≠ 0 := by
    rw [cofacePKl_hΛK_eq]
    refine (cofaceP_ne_zero_iff P.rotate a ha0 (by rw [hQ0]; exact haN)).mpr fun i hi => ?_
    rw [Profile.xi_rotate] at hi
    have hz : P.zeta i.rev = L.μ.period + t := by omega
    have hmem : ((L.μ.period + t : ℤ)) ∈ betaY L.μ.E := Endpoints.mem_betaY_iff.mpr ⟨i.rev, hz⟩
    have := ((mem_betaY_iff_Yw hl.1.1 _).mp hmem).2.2
    have h2 := (ordinary_slots hl hc hph hW).2.2.2
    omega
  refine cofacePKl_ne_zero_of_spec f hf φ hR hΛK (2 * L.μ.period) (fun n hn => hφ n hn)
    (properRows P.rotate) (properCols P.rotate) a (fun i j => ?_) (fun i => hrow i) (fun j => ?_)
    (by omega) ?_ hΛ
  · have := hrow i; have := hcol j; omega
  · have := hcol j; omega
  · rw [show jtK hΛK (properRows P.rotate) (properCols P.rotate) =
        jtF (properRows P.rotate) (properCols P.rotate) by
      ext i j; simp [jtK, jtF, SkewGluing.jtMatrix, hΛK]]
    exact det_jtF_ne_zero (properRows_strictAnti _) (properCols_strictAnti _)
      (properCols_le_rows _)


/-- The same, stated for the profile of the rotated diagram `rotate J`. -/
theorem dual_cf_numerator_ne_zero_chart_rotate :
    (numeratorOfProfile (fun m : ℕ => landingAlphabet L s.toNat t.toNat m)
      (cellProfile (SkewGluing.rotate L.μ.E)).2).coeff
        ((span L.μ.E : ℤ) - (L.μ.period + t)).toNat ≠ 0 := by
  have h := cellProfile_rotate L.legal.1.1
  rw [h]
  exact dual_cf_numerator_ne_zero_chart hc hW hph

end Chart

end SkewRibbonRecognition
