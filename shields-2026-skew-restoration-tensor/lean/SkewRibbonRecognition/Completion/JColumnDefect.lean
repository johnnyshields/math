-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/JColumnDefect.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/JColumnDefect.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/JColumnDefect.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ChartRowRelation
import SkewRibbonRecognition.Completion.ColumnZeroRelation
import SkewRibbonRecognition.Cofaces.ChartTransferOrd
import SkewRibbonRecognition.Endpoints.ChartZeroOrd

/-!
# The column-`0` defect of `J`'s chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`, `ph:P-borders`.  For a
case-(a) landing the left coframe `cf` of `J` over the wave-free chart alphabet `h` kills every
column `y ≠ 0` of `J`, and the row relation of `J_row_relation` carries the returned shift `e`.
Then the column `0` carries the defect

* `J_column_zero_defect`: `G_0 · ∑_{x ∈ X_J} cf_x h_x = ∑_{x ∈ X_J} cf_x e_x`, with
  `e_x = [returnedShift]_x`, that is `∑_j R_j cf_{s + j r}` over the shift positions that are rows.
* `baseGZ_zero_ne_zero`: `G_0 ≠ 0`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison Endpoints

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

theorem baseGZ_zero_ne_zero : baseGZ L s.toNat t.toNat 0 ≠ 0 := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  simp only [baseGZ, le_refl, if_true, Int.toNat_zero]
  by_cases h0 : t = 0
  · subst h0
    have := coeff_landingBaseG_t hc hW hph
    simp only [Int.toNat_zero] at this ⊢
    rw [this]; exact one_ne_zero
  · have h0Y : ((0 : ℕ) : ℤ) ∈ betaY L.μ.E := by exact_mod_cast zero_mem_betaY L.μ.E
    exact coeff_landingBaseG_ne_zero_of_col hc hW hph 0 h0Y (by simp) (by
      intro h; apply h0; exact_mod_cast h.symm)

/-- The Jacobi-Trudi determinant of the rotated profile at the wave-free chart alphabet. -/
theorem chartBase_detT :
    (jtK (landingBaseAlphabet L s.toNat t.toNat) (properRows (cellProfile L.μ.E).2.rotate)
      (properCols (cellProfile L.μ.E).2.rotate)).det ≠ 0 := by
  classical
  obtain ⟨R, _, f, φ, hR, hf, hfR, hφ⟩ := ordinary_chart_specialization hc hW hph
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  set P := (cellProfile L.μ.E).2 with hPdef
  have hN : P.xi 0 = (L.μ.period : ℤ) + L.μ.width := by
    have := span_eq_xi_zero hl.1.1
    rw [← this]; exact hsp
  have hQ0 : P.rotate.xi 0 = P.xi 0 := by rw [Profile.xi_rotate]; simp [Profile.zeta_last]
  have hrow : ∀ i : Fin (cellProfile L.μ.E).1, properRows P.rotate i < 2 * L.μ.period := fun i => by
    have := P.rotate.xi_strictAnti.antitone (Fin.zero_le i.succ)
    simp only [properRows]; omega
  have hrow2 : ∀ i : Fin (cellProfile L.μ.E).1, properRows P.rotate i ≤ P.xi 0 := fun i => by
    have := P.rotate.xi_strictAnti.antitone (Fin.zero_le i.succ)
    simp only [properRows]; omega
  have hcol : ∀ j : Fin (cellProfile L.μ.E).1, 0 ≤ properCols P.rotate j := fun j => by
    simp only [properCols]
    have := P.rotate.zeta_strictAnti.antitone (Fin.le_last j.castSucc)
    rw [Profile.zeta_last] at this; exact this
  have hdet : (jtK (fun n => f (hR n)) (properRows P.rotate) (properCols P.rotate)).det ≠ 0 :=
    jtK_det_ne_zero_of_spec f hf φ hR (2 * L.μ.period) (fun n hn => hφ n hn) _ _
      (fun i j => by have := hrow i; have := hcol j; omega)
      (by
        have := hΛK_detK (properRows_strictAnti P.rotate) (properCols_strictAnti P.rotate)
          (fun i => P.rotate.zeta_le_xi_succ i)
        have e : jtK hΛK (properRows P.rotate) (properCols P.rotate) =
            jtF (properRows P.rotate) (properCols P.rotate) := by
          ext i j; simp [jtK, jtF, SkewGluing.jtMatrix, hΛK]
        rwa [e] at this)
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have e : jtK (landingBaseAlphabet L s.toNat t.toNat) (properRows P.rotate)
      (properCols P.rotate) = jtK (fun n => f (hR n)) (properRows P.rotate) (properCols P.rotate) := by
    ext i j; simp only [jtK, Matrix.of_apply]
    have hf1 : f (hR (properRows P.rotate i - properCols P.rotate j)) =
        landingAlphabet L s.toNat t.toNat (properRows P.rotate i - properCols P.rotate j) :=
      congrFun hfR _
    rw [hf1]
    exact (landingAlphabet_eq_base_low L _ _ _ (by
      have := hrow2 i; have := hcol j; rw [hrz]; omega)).symm
  rw [e]; exact hdet


/-- **The column-`0` defect of `J`.**  The left coframe of `J` at the wave-free chart alphabet kills
every column `y ≠ 0`, and the returned shift gives the defect at the column `0`. -/
theorem J_column_zero_defect :
    baseGZ L s.toNat t.toNat 0 * ∑ x ∈ betaX L.μ.E,
        cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 x *
          landingBaseAlphabet L s.toNat t.toNat (x - 0) =
      ∑ x ∈ betaX L.μ.E, cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 x *
        (returnedShift L.M L.μ.period.toNat s.toNat (landingR L)).coeff x.toNat := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  refine column_defect_of_right_vector (landingBaseAlphabet L s.toNat t.toNat) (betaX L.μ.E)
    (betaY L.μ.E) _ (baseGZ L s.toNat t.toNat)
    (fun x => (returnedShift L.M L.μ.period.toNat s.toNat (landingR L)).coeff x.toNat) 0
    (zero_mem_betaY _) ?_ ?_
  · intro x hx
    have hx0 : 0 ≤ x := by have := ((mem_betaX_iff_Xw hJ x).mp hx).1; omega
    have := J_row_relation hc hW hph x.toNat (by rw [Int.toNat_of_nonneg hx0]; exact hx)
    rw [Int.toNat_of_nonneg hx0] at this
    exact this
  · intro y hy hy0
    obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hy
    have hk' : k' ≠ Fin.last _ := fun h => hy0 (by rw [h, Profile.zeta_last])
    obtain ⟨k'', rfl⟩ := Fin.exists_castSucc_eq.2 hk'
    have := cfK_relation_det (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2
      (chartBase_detT hc hW hph) k''
    exact this


/-- **`chartBase_detT` for the antitranspose.**  The Jacobi-Trudi determinant of the rotated proper
corner of the antitranspose `J†`, read at the wave-free chart alphabet of `J`, is nonzero. -/
theorem chartBase_detT_anti :
    (jtK (landingBaseAlphabet L s.toNat t.toNat)
      (properRows (cellProfile (antitranspose L.μ.E)).2.rotate)
      (properCols (cellProfile (antitranspose L.μ.E)).2.rotate)).det ≠ 0 := by
  classical
  obtain ⟨R, _, f, φ, hR, hf, hfR, hφ⟩ := ordinary_chart_specialization hc hW hph
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  set Q := (cellProfile (antitranspose L.μ.E)).2 with hQdef
  have hA : IsConnectedSkew (antitranspose L.μ.E) := isConnectedSkew_antitranspose hl.1.1
  have hN : Q.xi 0 = (L.μ.period : ℤ) + L.μ.width := by
    have := span_eq_xi_zero hA
    rw [← this, span_antitranspose]; exact hsp
  have hQ0 : Q.rotate.xi 0 = Q.xi 0 := by rw [Profile.xi_rotate]; simp [Profile.zeta_last]
  have hrow : ∀ i : Fin (cellProfile (antitranspose L.μ.E)).1,
      properRows Q.rotate i ≤ Q.xi 0 := fun i => by
    have := Q.rotate.xi_strictAnti.antitone (Fin.zero_le i.succ)
    simp only [properRows]; omega
  have hcol : ∀ j : Fin (cellProfile (antitranspose L.μ.E)).1, 0 ≤ properCols Q.rotate j := fun j => by
    simp only [properCols]
    have := Q.rotate.zeta_strictAnti.antitone (Fin.le_last j.castSucc)
    rw [Profile.zeta_last] at this; exact this
  have hdet : (jtK (fun n => f (hR n)) (properRows Q.rotate) (properCols Q.rotate)).det ≠ 0 :=
    jtK_det_ne_zero_of_spec f hf φ hR (2 * L.μ.period) (fun n hn => hφ n hn) _ _
      (fun i j => by have := hrow i; have := hcol j; omega)
      (by
        have := hΛK_detK (properRows_strictAnti Q.rotate) (properCols_strictAnti Q.rotate)
          (fun i => Q.rotate.zeta_le_xi_succ i)
        have e : jtK hΛK (properRows Q.rotate) (properCols Q.rotate) =
            jtF (properRows Q.rotate) (properCols Q.rotate) := by
          ext i j; simp [jtK, jtF, SkewGluing.jtMatrix, hΛK]
        rwa [e] at this)
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have e : jtK (landingBaseAlphabet L s.toNat t.toNat) (properRows Q.rotate)
      (properCols Q.rotate) = jtK (fun n => f (hR n)) (properRows Q.rotate) (properCols Q.rotate) := by
    ext i j; simp only [jtK, Matrix.of_apply]
    have hf1 : f (hR (properRows Q.rotate i - properCols Q.rotate j)) =
        landingAlphabet L s.toNat t.toNat (properRows Q.rotate i - properCols Q.rotate j) :=
      congrFun hfR _
    rw [hf1]
    exact (landingAlphabet_eq_base_low L _ _ _ (by
      have := hrow i; have := hcol j; rw [hrz]; omega)).symm
  rw [e]; exact hdet

end SkewRibbonRecognition
