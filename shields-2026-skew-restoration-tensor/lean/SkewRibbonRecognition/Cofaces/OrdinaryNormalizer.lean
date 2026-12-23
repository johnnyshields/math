-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryNormalizer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryNormalizer.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryNormalizer.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryPairNormalizerEq
import SkewRibbonRecognition.Cofaces.OrdinaryPairSign
import SkewRibbonRecognition.Cofaces.OrdinaryLandingRows
import SkewRibbonRecognition.Cofaces.MixedNormalizationActual

/-!
# The normalizer identity `cf_{r+s} = G_t` from the cofactor equality

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-pair`, `ph:transpose`: the left
coframe of `J` at the row `r + s` is the right coframe of `J*` at its column `v - s`, and under
`OrdinaryMarkCofactorEq` that equals the right coframe of `J` at the column `t`.

* `cfK_rs_eq_gfullK_of_cofactorEq`: `cfK hΛ J (r + s) = gfullK hΛ J t`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

/-- The coframe coordinate at the column of value `y`, and `1` when there is none. -/
noncomputable def mixedGtP {n : ℕ} (P : Profile n) (y : ℤ) : FractionRing Lambda := by
  classical
  exact if h : ∃ j, properCols P j = y then cofaceG P h.choose else 1

theorem mixedGt_eq_P (D : Diagram) (y : ℤ) :
    mixedGt D y = mixedGtP (cellProfile D).2 y := rfl

theorem mixedGt_rotate_eq_P {D : Diagram} (hD : IsConnectedSkew D) (y : ℤ) :
    mixedGt (SkewGluing.rotate D) y = mixedGtP (cellProfile D).2.rotate y := by
  have key : ∀ Q : AnyProfile, Q = ⟨(cellProfile D).1, (cellProfile D).2.rotate⟩ →
      (by classical exact if h : ∃ j, properCols Q.2 j = y then cofaceG Q.2 h.choose else 1 :
        FractionRing Lambda) = mixedGtP (cellProfile D).2.rotate y := by
    rintro _ rfl; rfl
  exact key _ (cellProfile_rotate hD)

theorem mixedGtP_castSucc {n : ℕ} (P : Profile n) (j : Fin n) :
    mixedGtP P (properCols P j) = cofaceG P j := by
  classical
  have hex : ∃ j', properCols P j' = properCols P j := ⟨j, rfl⟩
  unfold mixedGtP
  rw [dif_pos hex]
  have := hex.choose_spec
  rw [(properCols_strictAnti P).injective this]


section Main

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

theorem gfullK_eq_mixedGt : gfullK hΛ (cellProfile L.μ.E).2 t = mixedGt L.μ.E t := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -, -, -, -, -, -, hYt, -⟩ := ordWords hl hW hc hph
  set P := (cellProfile L.μ.E).2
  rw [mixedGt_eq_P]
  by_cases ht : t = 0
  · rw [ht, gfullK_zero]
    unfold mixedGtP
    rw [dif_neg]
    rintro ⟨j, hj⟩
    exact zeta_castSucc_ne_zero P j hj
  · have htY : t ∈ betaY L.μ.E := (mem_betaY_iff_Yw hJ t).mpr ⟨ht0, by omega, hYt⟩
    obtain ⟨i, hi⟩ := Endpoints.mem_betaY_iff.mp htY
    have hne : i ≠ Fin.last _ := fun h => ht (by rw [← hi, h, Profile.zeta_last])
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hne
    rw [← hi, gfullK_castSucc]
    have := mixedGtP_castSucc P j
    simp only [properCols] at this
    rw [this, cofaceGK_hΛ_eq]

theorem cfK_rs_eq_mixedGt_rotate :
    cfK hΛ (cellProfile L.μ.E).2 (L.μ.period + s) =
      mixedGt L.μ.rotate.E (L.μ.widthZ - s) := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  set P := (cellProfile L.μ.E).2 with hP
  have hN : (span L.μ.E : ℤ) = P.xi 0 := span_eq_xi_zero hJ
  rw [MarkedInner.rotate_E, mixedGt_rotate_eq_P hJ]
  have hwz : L.μ.widthZ = (L.μ.width : ℤ) := rfl
  have hX : L.μ.period + s ∈ betaX L.μ.E := rowSucc_mem_betaX hc hph hW
  by_cases hsv' : s = L.μ.width
  · have h0 : L.μ.period + s = P.xi 0 := by omega
    rw [h0, cfK_xi_zero]
    have hno : ¬ ∃ j, properCols P.rotate j = L.μ.widthZ - s := by
      rintro ⟨j, hj⟩
      have : 0 < properCols P.rotate j := by
        simp only [properCols]
        have := P.rotate.zeta_strictAnti (Fin.castSucc_lt_last j)
        rw [Profile.zeta_last] at this
        exact this
      omega
    unfold mixedGtP
    rw [dif_neg hno]
  · obtain ⟨m, hm⟩ := Endpoints.mem_betaX_iff.mp hX
    have hm0 : m ≠ 0 := by
      rintro rfl
      have : P.xi 0 = L.μ.period + s := hm
      omega
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hm0
    have hcol : properCols P.rotate k.rev = L.μ.widthZ - s := by
      simp only [properCols]
      rw [Profile.zeta_rotate, Fin.rev_castSucc, Fin.rev_rev, hm]
      omega
    rw [← hm, cfK_xi_succ, ← hcol, mixedGtP_castSucc, cofaceGK_hΛ_eq]

/-- **The normalizer identity** from `OrdinaryMarkCofactorEq` at the mark. -/
theorem hnorm_of_cofactorEq
    (hΨ : markCofactor L.μ.W s 0 = markCofactor L.μ.W L.μ.width t) :
    cfK hΛ (cellProfile L.μ.E).2 (L.μ.period + s) = gfullK hΛ (cellProfile L.μ.E).2 t := by
  rw [cfK_rs_eq_mixedGt_rotate hc hW hph,
    normalizers_eq_of_cofactorEq L.legal hc hph hW hΨ, ← gfullK_eq_mixedGt hc hW hph]

end Main

end SkewRibbonRecognition
