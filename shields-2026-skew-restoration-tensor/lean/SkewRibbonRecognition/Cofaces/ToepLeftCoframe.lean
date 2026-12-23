-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepLeftCoframe.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepLeftCoframe.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepLeftCoframe.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepCoframe
import SkewRibbonRecognition.Cofaces.OrdinaryNormalizer

/-!
# The left coframe of `Z` at a private row, from the left record

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: at a private row
`b ∈ B₋` of the first period, the left coframe of `Z = Row₂ ∘_μ J` is
`(w₀)_b / (w₀)_τ = -ℓ b 2 / N`, where `ℓ b m = [u^m] rowRecordAt b` and
`N = (w₀)_τ` is `1` when `s = v` and `-ℓ v 0` otherwise.  Read through the half-turn, this is the
right coframe of the rotation of `Z` at the column `2r + v - b`.

* `toepNorm`: the normalizer `N`.
* `toep_left_coframe`: the identity, with `N ≠ 0` and `N · cf* = 1` at the column `v - s`.
* `toep_cofaceG_rotate`: the same, stated for `cofaceG` of the rotation's profile.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCofactorIndependence
  SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap Matrix

variable {μ : MarkedInner} {s t : ℤ}

/-- The normalizer `N = (w₀)_τ` of a coefficient family `ℓ`: `1` when `s = v`, and `-ℓ v 0`
otherwise. -/
noncomputable def toepNormOf (μ : MarkedInner) (s : ℤ) (ℓ : ℤ → ℕ → FractionRing Lambda) :
    FractionRing Lambda :=
  open Classical in
  if (μ.width : ℤ) = s then 1 else -ℓ μ.width 0

/-- The normalizer `N = (w₀)_τ` of the left record of the fixed block. -/
noncomputable def toepNorm (μ : MarkedInner) (s : ℤ) {k : ℕ} (B₀ C₀ : Fin k → ℤ) :
    FractionRing Lambda :=
  toepNormOf μ s (toepEll μ s B₀ C₀)

section Main

variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph

/-- **The left coframe of `Z` at a private row, for any coefficient family solving the system.**  For any listings `B₀`,
`C₀` of the native rows `B₊ ⊔ B₋` and columns `C₊ ⊔ C₋`: `N ≠ 0`, `N · cf*_{v - s} = 1`, and at a
private row `b` the right coframe of the rotation of `Z` at the column `2r + v - b` is
`-ℓ b 2 / N`. -/
theorem toep_left_coframe_gen (ℓ : ℤ → ℕ → FractionRing Lambda)
    (hsys : ∀ y ∈ toeplitzCols μ.period (ordCp μ t ∪ ordCm μ) (ordCp μ t),
      ∑ x ∈ toeplitzRows μ.period (ordBp μ) (ordBp μ ∪ ordBm μ),
        toeplitzW ℓ μ.period x * letterOf Endpoints.fracLetters (x - y) =
          -letterOf Endpoints.fracLetters (2 * μ.period + s - y)) :
    toepNormOf μ s ℓ ≠ 0 ∧
      toepNormOf μ s ℓ * mixedGt (SkewGluing.rotate (twoCopy μ)) (μ.widthZ - s) = 1 ∧
      ∀ b ∈ ordBm μ, mixedGt (SkewGluing.rotate (twoCopy μ)) (2 * μ.period + μ.width - b) =
        -ℓ b 2 / toepNormOf μ s ℓ := by
  classical
  obtain ⟨er, ec, her, hec, hsub, uA, uB, uK, o, τ, ho0, hτN, ho', hτ', hvo, hwτ, hR, hL,
    hnR, hnL⟩ := ordinary_twoCopy_coframes_norm hμ hW hca hph
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, -⟩ := ordWords hμ hW hca hph
  obtain ⟨hp, hm, -, -⟩ := ordLists_bounds hμ hW hca hph
  set P := (cellProfile (twoCopy μ)).2 with hPdef
  set ρ := tcRow μ s with hρ
  set κ := tcCol μ t with hκ
  set Dm := twoCopyBlocks (fromBlocks (valA Endpoints.fracLetters ρ κ) 0
      (valX Endpoints.fracLetters ρ κ) (valB Endpoints.fracLetters ρ κ))
      (valD₁ Endpoints.fracLetters ρ κ) (valE₂ Endpoints.fracLetters ρ κ)
      (valE₁ Endpoints.fracLetters ρ κ) (valK₀ Endpoints.fracLetters ρ κ) with hDm
  set cc := valc Endpoints.fracLetters ρ κ with hcc
  have hunit : IsUnit Dm.det := by
    rw [hDm, det_two_copy_blocks, det_fromBlocks_zero₁₂]
    exact ((uA.mul uB).pow 2).mul uK
  have hentry : ∀ x y, Dm x y = letterOf Endpoints.fracLetters (ρ (Sum.inl x) - κ (Sum.inl y)) := by
    intro x y
    have := congrFun (congrFun hsub (Sum.inl x)) (Sum.inl y)
    simp only [Matrix.submatrix_apply, fullMatrixOf, Matrix.of_apply, betaDiagramOf, her, hec,
      bordered, fromBlocks_apply₁₁] at this
    exact this.symm
  -- the Toeplitz vector solves `w Dm = -cc`
  set w : (((Fin (ordBp μ).card ⊕ Fin (ordBm μ).card) ⊕ (Fin (ordBp μ).card ⊕
      Fin (ordBm μ).card)) ⊕ Fin (ordBp μ).card) → FractionRing Lambda :=
    fun x => toeplitzW ℓ μ.period (ρ (Sum.inl x)) with hw
  have hinj : Function.Injective fun x => ρ (Sum.inl x) := fun a b hab =>
    Sum.inl_injective (tcRow_injective hμ hW hca hph hab)
  have hvec : w ᵥ* Dm = -cc := by
    funext y
    have hsys := hsys _ (tcCol_mem hμ hW hca hph y)
    simp only [Matrix.vecMul, dotProduct, hentry, hw, Pi.neg_apply, hcc, valc]
    rw [← tcRow_image hμ hW hca hph, Finset.sum_image (fun a _ b _ hab => hinj hab)] at hsys
    rw [hsys]
    rfl
  have hLeft := borderLeft_inl_eq hunit cc w hvec
  -- the normalizer
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hτv : borderLeft Dm cc τ = toepNormOf μ s ℓ := by
    unfold toepNormOf
    rcases hτ' with rfl | ⟨e, rfl⟩
    · have : (μ.width : ℤ) = s := by
        have := hτN
        simp only [hρ, tcRow, Sum.elim_inr] at this; omega
      rw [if_pos this]; simp [borderLeft]
    · have h1 : decList (ordBp μ) (ordBp μ).card e = μ.width := by
        have : 2 * μ.period + decList (ordBp μ) (ordBp μ).card e =
          2 * μ.period + μ.width := hτN
        omega
      have h2 : (μ.width : ℤ) ≠ s := by rw [← h1]; exact (hp e).2.2
      rw [if_neg h2]
      show borderLeft Dm cc (Sum.inl (Sum.inr e)) = _
      rw [hLeft]
      have h3 : ρ (Sum.inl (Sum.inr e)) = 2 * μ.period + μ.width := hτN
      change toeplitzW _ _ (ρ (Sum.inl (Sum.inr e))) = _
      rw [h3]
      unfold toeplitzW
      rw [if_neg (by omega), if_neg (by omega), show 2 * μ.period + μ.width - 2 * μ.period =
        μ.width by ring]
  have hne : toepNormOf μ s ℓ ≠ 0 := hτv ▸ hwτ
  refine ⟨hne, hτv ▸ hnL, fun b hb => ?_⟩
  -- the row
  obtain ⟨i, hi⟩ := exists_decList (ordBm μ) rfl hb
  have hbm := (mem_ordBm.mp hb).1
  have hZ := isConnectedSkew_twoCopy hμ
  have hN : (2 * μ.period + μ.width : ℤ) = P.xi 0 := by
    rw [← span_twoCopy hμ]; exact span_eq_xi_zero hZ
  set y : OrdIdx μ := firstIdx (Sum.inr i) with hy
  have hρy : ρ y = b := by simp only [hρ, hy, tcRow, firstIdx, Sum.elim_inl, Sum.elim_inr, hi]
  have hne0 : er y ≠ 0 := fun h0 => by
    have := her y
    rw [h0, ← hN, hρy] at this; omega
  obtain ⟨i', hi'⟩ := Fin.exists_succ_eq.mpr hne0
  have hl := hL i' y hi'.symm (fun a => by simp [hy, firstIdx])
  have hwy : borderLeft Dm cc y = -ℓ b 2 := by
    show borderLeft Dm cc (Sum.inl _) = _
    rw [hLeft]
    simp only [hw]
    show toeplitzW _ _ (ρ y) = _
    rw [hρy]
    unfold toeplitzW
    rw [if_pos (by omega)]
  rw [hwy, hτv] at hl
  have hT := Endpoints.properDet_frac_isUnit (Endpoints.betaDiagramOf_connected P)
  rw [leftVecOf_eq_coframeVec_rotate Endpoints.fracLetters P hT i', coframeVec_frac_eq] at hl
  have hcol : properCols P.rotate (Fin.rev i') = 2 * μ.period + μ.width - b := by
    simp only [properCols]
    rw [Profile.zeta_rotate, Fin.rev_castSucc, Fin.rev_rev, hi', her y, hρy, hN]
  rw [mixedGt_rotate_eq_P hZ, ← hcol, mixedGtP_castSucc]
  exact hl

/-- **The left coframe of `Z` at a private row, from the left record.**  For any listings `B₀`,
`C₀` of the native rows `B₊ ⊔ B₋` and columns `C₊ ⊔ C₋`: `N ≠ 0`, `N · cf*_{v - s} = 1`, and at a
private row `b` the right coframe of the rotation of `Z` at the column `2r + v - b` is
`-ℓ b 2 / N`. -/
theorem toep_left_coframe {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hB : Function.Injective B₀)
    (hBr : Finset.univ.image B₀ = ordBp μ ∪ ordBm μ)
    (hCr : Finset.univ.image C₀ = ordCp μ t ∪ ordCm μ) :
    toepNorm μ s B₀ C₀ ≠ 0 ∧
      toepNorm μ s B₀ C₀ * mixedGt (SkewGluing.rotate (twoCopy μ)) (μ.widthZ - s) = 1 ∧
      ∀ b ∈ ordBm μ, mixedGt (SkewGluing.rotate (twoCopy μ)) (2 * μ.period + μ.width - b) =
        -toepEll μ s B₀ C₀ b 2 / toepNorm μ s B₀ C₀ :=
  toep_left_coframe_gen hμ hW hca hph (toepEll μ s B₀ C₀)
    (toep_system hμ hW hca hph B₀ C₀ hB hBr hCr)

/-- **The same, stated for `cofaceG` of the profile of the rotation of `Z`.** -/
theorem toep_cofaceG_rotate {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hB : Function.Injective B₀)
    (hBr : Finset.univ.image B₀ = ordBp μ ∪ ordBm μ)
    (hCr : Finset.univ.image C₀ = ordCp μ t ∪ ordCm μ) {b : ℤ} (hb : b ∈ ordBm μ)
    (j' : Fin (cellProfile (SkewGluing.rotate (twoCopy μ))).1)
    (hj : properCols (cellProfile (SkewGluing.rotate (twoCopy μ))).2 j' =
      2 * μ.period + μ.width - b) :
    cofaceG (cellProfile (SkewGluing.rotate (twoCopy μ))).2 j' =
      -toepEll μ s B₀ C₀ b 2 / toepNorm μ s B₀ C₀ := by
  have := (toep_left_coframe hμ hW hca hph B₀ C₀ hB hBr hCr).2.2 b hb
  rw [mixedGt_eq_P, ← hj, mixedGtP_castSucc] at this
  exact this

end Main

end SkewRibbonRecognition
