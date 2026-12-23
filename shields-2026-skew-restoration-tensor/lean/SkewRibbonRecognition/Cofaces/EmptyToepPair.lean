-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/EmptyToepPair.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/EmptyToepPair.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/EmptyToepPair.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.EmptyToepRight
import SkewRibbonRecognition.Cofaces.EmptyToepPoint
import SkewRibbonRecognition.Cofaces.TwoCopyPairHelpers
import SkewRibbonRecognition.Children.AmplifiedExitCur

/-!
# The `G`-equation of the two-copy diagram at an empty finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`, empty finer
(`v = s = t = ε = 0`): at an active empty pair with `i + c = r - w`, the cofaces of
`Z = Row₂ ∘_μ J` and of `Z*` at the proper columns `r + c` are equal up to the sign `σ` of the
pair.

* `empty_twoCopy_pair_cur`: `EmptyTwoCopyPairCur`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison Matrix

section Sets

variable {μ : MarkedInner} (hμ : μ.IsLegal) (hW : μ.W = ∅)
include hμ hW

theorem empty_ordBm_mem_iff (x : ℤ) :
    x ∈ ordBm μ ↔ x ∈ betaX μ.E ∧ 0 < x ∧ x < μ.period := by
  obtain ⟨hca, hw0, hph, hsp, hr⟩ := empty_words hμ hW
  rw [mem_ordBm, mem_betaX_iff_Xw hμ.1.1, hw0]
  push_cast
  omega

theorem empty_ordCm_mem_iff (x : ℤ) :
    x ∈ ordCm μ ↔ x ∈ betaY μ.E ∧ 0 ≤ x ∧ x < μ.period ∧ x ≠ 0 := by
  obtain ⟨hca, hw0, hph, hsp, hr⟩ := empty_words hμ hW
  rw [mem_ordCm, mem_betaY_iff_Yw hμ.1.1, hw0]
  push_cast
  omega

end Sets

/-- **`ph:ordinary-two-copy`, the `G`-equation, empty finer.** -/
theorem empty_twoCopy_pair_cur : EmptyTwoCopyPairCur := by
  intro n F H χ ψ L jk jk' i hb hcurE hsh hW hjk' hine hine' hσ hi0 hj0 hir hjr hrel
  classical
  obtain ⟨σ', hσ'1, hGpair, -⟩ := hσ
  have hμ := L.legal
  have he : L.μ.IsLegalEmpty := ⟨hμ, hW⟩
  have hca := he.case_a
  obtain ⟨-, hw0, -, hsp, hr1⟩ := empty_words hμ hW
  have hJ : IsConnectedSkew L.μ.E := hμ.1.1
  have hZ := isConnectedSkew_twoCopy hμ (μ := L.μ)
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hw : (0 : ℤ) ≤ L.w := Int.natCast_nonneg L.w
  set P := (cellProfile L.μ.E).2 with hP
  have hN : P.xi 0 = L.μ.period := by rw [← span_eq_xi_zero hJ]; exact hsp
  -- the column `c` and the target row `r - c`
  obtain ⟨jr, hj1, hj2⟩ := rot_col_fwd hJ jk'
  set c := properCols P jk with hc
  have hcrot : properCols P.rotate jr = c := by rw [← hj1]; exact hjk'
  have hbX : L.μ.period - c ∈ betaX L.μ.E := by
    have : properCols P.rotate jr = P.xi 0 - P.xi (Fin.rev (jr.castSucc)) := by
      simp only [properCols]; rw [Profile.zeta_rotate]
    rw [Endpoints.mem_betaX_iff]
    refine ⟨Fin.rev jr.castSucc, ?_⟩
    show P.xi (Fin.rev jr.castSucc) = _
    omega
  have hcY : c ∈ betaY L.μ.E := Endpoints.mem_betaY_iff.mpr ⟨jk.castSucc, rfl⟩
  have hrow : (L.μ.period : ℤ) = L.μ.period := rfl
  -- the outside indices
  have hiX : i ∉ betaX L.μ.E := fun h => by
    obtain ⟨m, hm⟩ := Endpoints.mem_betaX_iff.mp h
    exact hine m hm
  have hp : i ∈ availableRows L.μ.E (L.μ.width : ℤ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hiX⟩
  have hg : c ∈ availableCols L.μ.E (L.μ.width : ℤ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hcY⟩
  set p : OutsideP L.μ.E L.μ.width := ⟨i, hp⟩ with hpdef
  set g : OutsideG L.μ.E L.μ.width := ⟨c, hg⟩ with hgdef
  have hpv : p.val = i := rfl
  have hgv : g.val = c := rfl
  have hcpos : 0 < c := hj0
  have hcr : c < L.μ.period := hjr
  have hrel' : i + c = L.μ.period - L.w := hrel
  -- the active entry
  have hb2 : p.val - L.δ < L.μ.period := by
    show i - L.δ < L.μ.period
    omega
  have hxX : p.val - L.δ ∈ betaX L.μ.E := by
    have : p.val - L.δ = L.μ.period - c := by show i - L.δ = _; omega
    rw [this]; exact hbX
  have hline : (p.val.toNat : ℤ) + g.val.toNat = ((0 : ℕ) : ℤ) + L.μ.period.toNat + L.δ +
      ((0 : ℕ) : ℤ) := by
    show ((i.toNat : ℕ) : ℤ) + ((c.toNat : ℕ) : ℤ) = _
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), hrz]
    push_cast
    omega
  have hpair : cofaceG P.rotate jr = (σ' : FractionRing Lambda) * cofaceG P jk := by
    rw [← hj2]; exact hGpair
  have hjk'' : properCols P.rotate jr = P.xi 0 - (p.val - L.δ) := by
    rw [hcrot, hN, hpv]
    omega
  -- an index `σ`
  have hσne : 0 < (landingRows L).card := by
    refine Finset.card_pos.mpr ⟨L.μ.period - c, ?_⟩
    obtain ⟨-, -, hB, -⟩ := landing_listingsE (L := L) hca hW
    have := (hB (L.μ.period - c)).mpr ⟨hbX, by omega, by omega⟩
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp this
    rw [← hx]
    unfold listOf
    split_ifs with hh
    · exact Finset.orderEmbOfFin_mem _ _ _
    · exact absurd rfl hh
  set σ : Fin (landingRows L).card := ⟨0, hσne⟩ with hσdef
  have hA := empty_active_eq_neg_sigma_branch (s := 0) (t := 0) hb hcurE hW hca rfl rfl σ
    (hsh σ) p g hb2 hxX hline jk jr σ' rfl hjk'' hpair
  -- the point
  have hneg : ∀ m < 0, hΛ m = 0 := fun m hm => by simp [hΛ, hh_of_neg hm]
  have hdetK : ∀ {k : ℕ} {ξ ζ : Fin k → ℤ}, StrictAnti ξ → StrictAnti ζ → (∀ i, ζ i ≤ ξ i) →
      (jtK hΛ ξ ζ).det ≠ 0 := fun {k} {ξ ζ} hξ hζ hle => by
    rw [jtK_hΛ_eq_jtF]; exact det_jtF_ne_zero hξ hζ hle
  obtain ⟨gs, cZ, hg0, hrow0, hGc, hcpt, -, -, -, -, hout, hwave⟩ :=
    lambda_point_ord_spec2H hΛ hneg hdetK hca (s := ((0 : ℕ) : ℤ)) (t := ((0 : ℕ) : ℤ))
      (emptyPhases (L := L) hW)
  have hagree : ∀ m : ℤ, m < 2 * L.μ.period → pointAlphabetW L cZ 0 0 m = hΛ m := by
    intro m hm
    unfold pointAlphabetW
    by_cases hm0 : m < 0
    · rw [if_pos hm0, hneg m hm0]
    · rw [if_neg hm0]
      obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hm0)
      simpa using hcpt m' (by omega)
  have h2nd := empty_second_response_pointZ hb hcurE hW hca rfl rfl σ (hsh σ) p g hb2 hline
    (-σ') hA cZ hGc (fun m hm => hagree m (by omega))
  -- the listings and the left coframe
  obtain ⟨hBinj, hCinj, hB, hC⟩ := landing_listingsE (L := L) hca hW
  have hBr : Finset.univ.image (listOf (landingRows L) (landingRows L).card) = ordBm L.μ := by
    ext x; rw [hB x, empty_ordBm_mem_iff hμ hW x]
  have hCr : Finset.univ.image (listOf (landingColsOrd L 0) (landingRows L).card) =
      ordCm L.μ := by
    ext x; rw [hC x, empty_ordCm_mem_iff hμ hW x]
  have hbm : L.μ.period - c ∈ ordBm L.μ :=
    (empty_ordBm_mem_iff hμ hW _).mpr ⟨hbX, by omega, by omega⟩
  have hToep := empty_toep_left_coframe hμ hW (pointAlphabetW L cZ 0 0) hagree _ _ hBinj hBr
    hCr hbm
  have hpb : (p.val.toNat : ℤ) - L.δ = L.μ.period - c := by
    rw [show (p.val.toNat : ℤ) = i from by show ((i.toNat : ℕ) : ℤ) = i; omega]
    omega
  have hlink := coeffZ_kindF_ordinary (pointAlphabetW L cZ 0 0) L.μ.period.toNat 0 L.δ
    (listOf (landingRows L) (landingRows L).card)
    (listOf (landingColsOrd L 0) (landingRows L).card) (p.val.toNat : ℤ)
    (by rw [hpb]; omega) (by rw [hpb, hrz]; omega) (by rw [hpb]; omega) 2
  rw [hpb] at hlink
  -- the right coframe
  have hrow0' : ∀ x ∈ fixedRowsA L.μ 0, hΛ (x - 0) +
      ∑ y ∈ fixedColsA L.μ 0, gs y * hΛ (x - y) = 0 := by simpa using hrow0
  have hrY : L.μ.period + c ∈ betaY (twoCopy L.μ) :=
    (empty_betaY_twoCopy hμ hW _).mpr (Or.inr (Or.inr (by
      simpa using (empty_ordCm_mem_iff hμ hW c).mpr ⟨hcY, by omega, hcr, by omega⟩)))
  obtain ⟨lZ, hlZ⟩ := Endpoints.mem_betaY_iff.mp hrY
  have hlZne : lZ ≠ Fin.last _ := fun h => by
    rw [h, Profile.zeta_last] at hlZ; omega
  obtain ⟨jZ, rfl⟩ := Fin.exists_castSucc_eq.mpr hlZne
  have hGZ := empty_g_cofaceZ hμ hW hrow0' jZ
  rw [hlZ] at hGZ
  -- the rotated column
  have hbZ : L.μ.period - c ∈ betaX (twoCopy L.μ) :=
    (empty_betaX_twoCopy hμ hW _).mpr (Or.inl hbm)
  obtain ⟨m, hm⟩ := Endpoints.mem_betaX_iff.mp hbZ
  have hNZ : (cellProfile (twoCopy L.μ)).2.xi 0 = 2 * L.μ.period := by
    have h1 := span_twoCopy hμ (μ := L.μ)
    have h2 := span_eq_xi_zero hZ
    omega
  have hm0 : m ≠ 0 := by
    rintro rfl; omega
  obtain ⟨i0, rfl⟩ := Fin.exists_succ_eq.mpr hm0
  have hcolv : properCols (cellProfile (twoCopy L.μ)).2.rotate (Fin.rev i0) =
      L.μ.period + c := by
    simp only [properCols]
    rw [Profile.zeta_rotate, Fin.rev_castSucc, Fin.rev_rev, hm, hNZ]
    omega
  obtain ⟨jZ', hjZ1, hjZ2⟩ := rot_col_bwd hZ (Fin.rev i0)
  have hmg : mixedGt (SkewGluing.rotate (twoCopy L.μ)) (2 * L.μ.period - (L.μ.period - c)) =
      cofaceG (cellProfile (twoCopy L.μ)).2.rotate (Fin.rev i0) := by
    rw [mixedGt_rotate_eq_P hZ, show 2 * L.μ.period - (L.μ.period - c) = properCols
      (cellProfile (twoCopy L.μ)).2.rotate (Fin.rev i0) by rw [hcolv]; omega,
      mixedGtP_castSucc]
  refine ⟨jZ, jZ', σ', hσ'1, ?_, ?_, ?_⟩
  · rw [hjZ2, ← hmg, hToep, hGZ]
    have h3 : toepEllH (pointAlphabetW L cZ 0 0) L.μ 0
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L 0) (landingRows L).card) (L.μ.period - c) 2 =
        PowerSeries.coeff 2 (rowRecordAt (pointAlphabetW L cZ 0 0) L.μ.period.toNat 0
          (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsOrd L 0) (landingRows L).card) (L.μ.period - c)) := rfl
    have h4 : coeffZ ((2 : ℕ) : ℤ) (kindF true (pointAlphabetW L cZ 0 0) L.μ.period.toNat 0 L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L 0) (landingRows L).card) (p.val.toNat : ℤ)) =
        (-σ' : FractionRing Lambda) * gs (L.μ.period.toNat + c) := by
      refine h2nd.trans ?_
      rw [hwave g, hgv]
      push_cast; ring
    rw [h3, ← hlink, h4, hrz]
    ring
  · rw [← hlZ]; rfl
  · rw [hjZ1, hcolv]

end SkewRibbonRecognition
