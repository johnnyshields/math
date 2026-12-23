-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/LandingFirstOrd.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/LandingFirstOrd.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/LandingFirstOrd.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.BaseSpec
import SkewRibbonRecognition.Cofaces.RowRecordGen
import SkewRibbonRecognition.Cofaces.RowRecordCofaceF
import SkewRibbonRecognition.Cofaces.OrdinaryHsupp

/-!
# The first response of an ordinary landing at a private row

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:first-response`, `ph:row-value`): the nonvanishing
inputs of the left record of the wave-free ordinary chart over the coordinate field, transferred
from `Λ` along the point of `lambda_point_base`, and the value of `landingF₁` at a private
outside numerator.

* `base_blockZero_det_ne_zero`, `base_rotate_det_ne_zero`, `base_cfK_ne_zero`: the constant block,
  the Jacobi-Trudi matrix of the rotated profile and the left coframe of `J` for the wave-free
  alphabet.
* `landingF₁_private`: at a numerator `p` with `p - δ` a private native row,
  `F₁(p) = -cf_{p - δ} / cf_{r + s}`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison Matrix

section Rotate

variable {n : ℕ}

theorem properRows_rotate_eq (P : Profile n) (i : Fin n) :
    properRows P.rotate i = P.xi 0 - P.zeta i.rev.castSucc := by
  simp only [properRows, Profile.xi_rotate, Fin.rev_succ]

theorem properCols_rotate_eq (P : Profile n) (j : Fin n) :
    properCols P.rotate j = P.xi 0 - P.xi j.rev.succ := by
  simp only [properCols, Profile.zeta_rotate, Fin.rev_castSucc]

/-- The entries of the rotated proper matrix of a profile with rows `≤ N` and columns `≥ 0`. -/
theorem rotate_bounds (P : Profile n) {N : ℤ} (hX : ∀ i, P.xi i ≤ N) (hZ : ∀ j, 0 ≤ P.zeta j) :
    (∀ i, properRows P.rotate i ≤ N) ∧ ∀ j, 0 ≤ properCols P.rotate j := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [properRows_rotate_eq]; have := hZ i.rev.castSucc; have := hX 0; omega
  · rw [properCols_rotate_eq]
    have := (P.xi_strictAnti (Fin.succ_pos j.rev)).le
    omega

end Rotate

section Facts

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)

omit hc hW hph in
theorem landingBaseAlphabet_neg (a b : ℕ) {m : ℤ} (hm : m < 0) :
    landingBaseAlphabet L a b m = 0 := by
  simp [landingBaseAlphabet, chartAlphabet, hm]

include hc hW hph

/-- **The constant block of the wave-free alphabet is invertible.** -/
theorem base_blockZero_det_ne_zero {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ t) :
    (blockZero (landingBaseAlphabet L s.toNat t.toNat) B₀ C₀).det ≠ 0 := by
  obtain ⟨R, _, f, φ, hR, hf, hfR, hφ⟩ := base_spec hc hW hph
  have hl := L.legal
  obtain ⟨-, -, -, -, -, hvr, hsp, -⟩ := ordWords hl hW hc hph
  have hBr : ∀ b, 0 < B₀ b ∧ B₀ b < L.μ.period := fun b =>
    let h := (hB (B₀ b)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ b))
    ⟨h.2.1, h.2.2⟩
  have hC0 : ∀ c, 0 ≤ C₀ c := fun c =>
    ((hC (C₀ c)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ c))).2.1
  set A : Matrix (Fin k) (Fin k) R := Matrix.of fun b c => hR (B₀ b - C₀ c)
  have e1 : blockZero (landingBaseAlphabet L s.toNat t.toNat) B₀ C₀ = A.map f := by
    ext b c; simp [blockZero, A, hfR]
  have e2 : A.map φ = blockZero hF B₀ C₀ := by
    ext b c
    simp only [A, Matrix.map_apply, Matrix.of_apply, blockZero]
    rw [hφ _ (by have := hBr b; have := hC0 c; omega)]
    rfl
  rw [e1]
  refine det_ne_zero_of_spec f hf φ A ?_
  rw [e2]
  exact ordinary_blockZero_det_ne_zero hl hW hc hph B₀ C₀ hBi hCi hB hC

/-- **The rotated proper matrix of `J` is invertible for the wave-free alphabet.** -/
theorem base_rotate_det_ne_zero :
    (jtK (landingBaseAlphabet L s.toNat t.toNat) (properRows (cellProfile L.μ.E).2.rotate)
      (properCols (cellProfile L.μ.E).2.rotate)).det ≠ 0 := by
  obtain ⟨R, _, f, φ, hR, hf, hfR, hφ⟩ := base_spec hc hW hph
  have hl := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  set P := (cellProfile L.μ.E).2
  have hX : ∀ i, P.xi i ≤ span L.μ.E := fun i =>
    ((mem_betaX_iff_Xw hJ _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ i))).2.1
  have hZ : ∀ j, 0 ≤ P.zeta j := fun j =>
    ((mem_betaY_iff_Yw hJ _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ j))).1
  obtain ⟨hrow, hcol⟩ := rotate_bounds P hX hZ
  set A : Matrix (Fin _) (Fin _) R :=
    Matrix.of fun i j => hR (properRows P.rotate i - properCols P.rotate j)
  have e1 : jtK (landingBaseAlphabet L s.toNat t.toNat) (properRows P.rotate)
      (properCols P.rotate) = A.map f := by
    ext i j; simp [jtK, A, hfR]
  have e2 : A.map φ = jtF (properRows P.rotate) (properCols P.rotate) := by
    rw [← jtK_hΛ_eq_jtF]
    ext i j
    simp only [A, Matrix.map_apply, Matrix.of_apply, jtK]
    exact hφ _ (by have := hrow i; have := hcol j; omega)
  rw [e1]
  refine det_ne_zero_of_spec f hf φ A ?_
  rw [e2]
  exact det_jtF_ne_zero (properRows_strictAnti _) (properCols_strictAnti _)
    (fun i => P.rotate.zeta_le_xi_succ i)

/-- **The left coframe of `J` is nonzero at every row, for the wave-free alphabet.** -/
theorem base_cfK_ne_zero {x : ℤ} (hx : x ∈ betaX L.μ.E) :
    cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 x ≠ 0 := by
  obtain ⟨R, _, f, φ, hR, hf, hfR, hφ⟩ := base_spec hc hW hph
  have hl := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  set P := (cellProfile L.μ.E).2
  have hX : ∀ i, P.xi i ≤ span L.μ.E := fun i =>
    ((mem_betaX_iff_Xw hJ _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ i))).2.1
  have hZ : ∀ j, 0 ≤ P.zeta j := fun j =>
    ((mem_betaY_iff_Yw hJ _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ j))).1
  obtain ⟨hrow, hcol⟩ := rotate_bounds P hX hZ
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
  induction k using Fin.cases with
  | zero => rw [cfK_xi_zero]; exact one_ne_zero
  | succ j =>
    rw [cfK_xi_succ]
    unfold cofaceGK
    rw [neg_ne_zero]
    set A : Matrix (Fin _) (Fin _) R :=
      Matrix.of fun i j => hR (properRows P.rotate i - properCols P.rotate j)
    have e1 : jtK (landingBaseAlphabet L s.toNat t.toNat) (properRows P.rotate)
        (properCols P.rotate) = A.map f := by
      ext i j; simp [jtK, A, hfR]
    have e2 : A.map φ = jtF (properRows P.rotate) (properCols P.rotate) := by
      rw [← jtK_hΛ_eq_jtF]
      ext i j
      simp only [A, Matrix.map_apply, Matrix.of_apply, jtK]
      exact hφ _ (by have := hrow i; have := hcol j; omega)
    have hb : (fun i => φ (hR (properRows P.rotate i))) = zeroCol (properRows P.rotate) := by
      funext i; exact hφ _ (by have := hrow i; have := hcol i; omega)
    have hbf : (fun i => landingBaseAlphabet L s.toNat t.toNat (properRows P.rotate i)) =
        fun i => f (hR (properRows P.rotate i)) := by
      funext i; rw [hfR]
    rw [e1, hbf]
    refine mulVec_inv_ne_zero_of_spec f hf φ A (fun i => hR (properRows P.rotate i)) _ ?_
    rw [e2, hb]
    have := cofaceG_ne_zero P.rotate j.rev
    unfold cofaceG at this
    rwa [neg_ne_zero] at this

/-- **The first response of an ordinary landing at a private outside numerator.**  If `p - δ` is a
private native row (`v < p - δ`), then `F₁(p) = -cf_{p - δ} / cf_{r + s}` for the wave-free
alphabet over the coordinate field. -/
theorem landingF₁_private (σ : Fin (landingRows L).card) (p : OutsideP L.μ.E L.μ.width)
    (hb : (L.μ.width : ℤ) < p.val - L.δ) (hbm : p.val - L.δ ∈ landingRows L) :
    landingF₁ L s.toNat t.toNat σ (.inl p) =
      -cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 (p.val - L.δ) /
        cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 (L.μ.period + s) := by
  classical
  have hl := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, -⟩ := ordWords hl hW hc hph
  obtain ⟨hXlow, hXr, hsX, hXhigh, hWX⟩ := ordinary_row_flag hl hW hc hph
  have hsz : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hrows : landingRows L = nativeRows L.μ := landingRows_eq L
  have hcard : (landingColsOrd L t.toNat).card = (landingRows L).card := by
    rw [landingColsOrd_eq hc hph hW, landingRows_eq L]
    exact (ordinary_native_counts hl hc hph hW).1.symm
  set B₀ := listOf (landingRows L) (landingRows L).card with hB₀
  set C₀ := listOf (landingColsOrd L t.toNat) (landingRows L).card with hC₀
  have hBi : Function.Injective B₀ := listOf_injective _ rfl
  have hCi : Function.Injective C₀ := listOf_injective _ hcard
  have hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period := by
    intro x
    rw [hB₀, mem_image_listOf _ rfl, hrows]
    unfold nativeRows
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hxr⟩
      exact ⟨hx, by have := ((mem_betaX_iff_Xw hJ x).1 hx).1; omega, hxr⟩
    · rintro ⟨hx, -, hxr⟩
      exact ⟨hx, hxr⟩
  have hC : ∀ y, y ∈ Finset.univ.image C₀ ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ t := by
    intro y
    rw [hC₀, mem_image_listOf _ hcard, landingColsOrd_eq hc hph hW]
    unfold nativeCols
    rw [Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hyt, hy, hyr⟩
      exact ⟨hy, ((mem_betaY_iff_Yw hJ y).1 hy).1, hyr, hyt⟩
    · rintro ⟨hy, -, hyr, hyt⟩
      exact ⟨hyt, hy, hyr⟩
  obtain ⟨b', -, hb'⟩ := Finset.mem_image.1 ((mem_image_listOf _ rfl _).2 hbm)
  replace hb' : B₀ b' = p.val - L.δ := hb'
  have hsW : s ∈ ordMarkRows L.μ s := mem_ordMarkRows.2 (Or.inl rfl)
  have key := leftRecord_private_ordinary_det (landingBaseAlphabet L s.toNat t.toNat)
    (fun m hm => landingBaseAlphabet_neg _ _ hm) hl hW hc hph B₀ C₀ hBi hCi hB hC
    (base_blockZero_det_ne_zero hc hW hph B₀ C₀ hBi hCi hB hC) (base_rotate_det_ne_zero hc hW hph)
    (base_cfK_ne_zero hc hW hph (hWX s hsW)) b' (by rw [hb']; exact hb)
  rw [hb'] at key
  have hbr : p.val - L.δ < L.μ.period := by
    have h : p.val - L.δ ∈ nativeRows L.μ := hrows ▸ hbm
    unfold nativeRows at h
    exact (Finset.mem_filter.1 h).2
  have hb0 : 0 ≤ p.val - L.δ := by omega
  unfold landingF₁
  dsimp only
  rw [if_neg (not_isMixed_of_a hc)]
  change PowerSeries.coeff 1 (ordinaryFP _ _ _ _ _ _ p.val) = _
  unfold ordinaryFP lambdaSeries
  rw [hsz, if_neg (by omega), hrz, Int.ediv_eq_zero_of_lt hb0 hbr,
    Int.emod_eq_of_lt hb0 hbr]
  simp only [Int.toNat_zero, pow_zero, one_mul]
  unfold lambdaBase rowRecordAt
  rw [if_neg (by omega), dif_pos ⟨b', hb'⟩]
  have : (⟨b', hb'⟩ : ∃ b, B₀ b = p.val - L.δ).choose = b' :=
    hBi ((⟨b', hb'⟩ : ∃ b, B₀ b = p.val - L.δ).choose_spec.trans hb'.symm)
  rw [this]
  exact key

end Facts

end SkewRibbonRecognition
