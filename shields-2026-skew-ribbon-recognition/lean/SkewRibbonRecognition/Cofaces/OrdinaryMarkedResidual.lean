/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.OrdinaryResidualConvolution

/-!
# The marked ordinary second residual, including returned and terminal rows.

Formalizes `ph:ordinary-two-copy` in `shields-2026-skew-ribbon-recognition.tex`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison SkewCofactorIndependence
  SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap Matrix

set_option maxHeartbeats 800000 in
/-- At an omitted column beyond the width, the compensating row of the bordered adjugate has
zero contraction, since its support is in the initial mark. -/
theorem ordinary_marked_theta_two {μ : MarkedInner} (hl : μ.IsLegal) (hW : μ.W.Nonempty)
    (hc : μ.case = .a) {s t d : ℤ} (hp : μ.IsPhases s t) (hd : (μ.width : ℤ) < d)
    (h : ℤ → FractionRing Lambda) (hag : ∀ m ≤ 2 * μ.period + μ.width, h m = hΛ m)
    {k : ℕ} (B C : Fin k → ℤ) (hB : Function.Injective B)
    (hBr : Finset.univ.image B = ordBp μ ∪ ordBm μ)
    (hCr : Finset.univ.image C = ordCp μ t ∪ ordCm μ) :
    PowerSeries.coeff 2 (thetaSeries h μ.period.toNat s B C d) =
      mixedQ (twoCopy μ) (2 * μ.period + μ.width - d) /
        upperNormalizer μ.W s t μ.width := by
  classical
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, -⟩ := ordWords hl hW hc hp
  have hrz := hl.period_toNat_cast
  have hZ := isConnectedSkew_twoCopy hl
  have hNZ := span_twoCopy hl
  let P := (cellProfile (twoCopy μ)).2
  have hN : P.xi 0 = 2 * μ.period + μ.width := (span_eq_xi_zero hZ).symm.trans hNZ
  set ρ := tcRow μ s with hρ
  set κ := tcCol μ t with hκ
  obtain ⟨er, ec, her, hec, hsub, uA, uB, uK, o, τ, ho0, hτN, ho', hτ', hvo, hwτ,
    hR, hL, hnR, hnL⟩ := ordinary_twoCopy_coframes_norm hl hW hc hp
  set D := twoCopyBlocks (fromBlocks (valA Endpoints.fracLetters ρ κ) 0
      (valX Endpoints.fracLetters ρ κ) (valB Endpoints.fracLetters ρ κ))
      (valD₁ Endpoints.fracLetters ρ κ) (valE₂ Endpoints.fracLetters ρ κ)
      (valE₁ Endpoints.fracLetters ρ κ) (valK₀ Endpoints.fracLetters ρ κ) with hD
  set c := valc Endpoints.fracLetters ρ κ with hcdef
  set N := borderLeft D c τ with hNdef
  let ℓ := toepEllH h μ s B C
  have hU : IsUnit D.det := by
    rw [hD, det_two_copy_blocks, det_fromBlocks_zero₁₂]
    exact ((uA.mul uB).pow 2).mul uK
  have hentry : ∀ x y, D x y = letterOf Endpoints.fracLetters (ρ (Sum.inl x) - κ (Sum.inl y)) := by
    intro x y
    have := congrFun (congrFun hsub (Sum.inl x)) (Sum.inl y)
    simp only [Matrix.submatrix_apply, fullMatrixOf, Matrix.of_apply, betaDiagramOf, her, hec,
      bordered, fromBlocks_apply₁₁] at this
    exact this.symm
  have hag' : ∀ m ≤ 2 * μ.period + μ.width, h m = letterOf Endpoints.fracLetters m :=
    fun m hm => (hag m hm).trans (hΛ_eq_letterOf m)
  have hsys := toep_system_h hl hW hc hp h hag' B C hB hBr hCr
  have hLeft (x) : borderLeft D c (Sum.inl x) = toeplitzW ℓ μ.period (ρ (Sum.inl x)) :=
    toep_borderLeft_inl_gen hl hW hc hp ℓ hsys D hU hentry x
  have hflags : betaX (twoCopy μ) =
      insert (2 * μ.period + s) (toeplitzRows μ.period (ordBp μ) (ordBp μ ∪ ordBm μ)) := by
    rw [← tcRow_image hl hW hc hp]
    ext x
    rw [← tcRow_range hl hW hc hp, Finset.mem_insert, Finset.mem_image]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨(a | a), ha⟩
      · exact Or.inr ⟨a, ha⟩
      · exact Or.inl ha.symm
    · rintro (rfl | ⟨a, rfl⟩)
      · exact ⟨Sum.inr (), rfl⟩
      · exact ⟨Sum.inl a, rfl⟩
  have hport : 2 * μ.period + s ∉ toeplitzRows μ.period (ordBp μ) (ordBp μ ∪ ordBm μ) := by
    rw [← tcRow_image hl hW hc hp]
    intro hx
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hx
    have e : tcRow μ s (Sum.inl a) = tcRow μ s portIdx := ha
    exact Sum.inl_ne_inr (tcRow_injective hl hW hc hp e)
  have hbds : ∀ b ∈ ordBp μ ∪ ordBm μ, 1 ≤ b ∧ b < μ.period := by
    intro b hb
    rcases Finset.mem_union.mp hb with hb | hb
    · rw [mem_ordBp] at hb; omega
    · rw [mem_ordBm] at hb; omega
  have hcbds : ∀ y ∈ ordCp μ t ∪ ordCm μ, 0 ≤ y := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · rw [mem_ordCp] at hy; omega
    · rw [mem_ordCm] at hy; omega
  have hLetters : ∀ b ∈ ordBp μ ∪ ordBm μ, ∀ y ∈ ordCp μ t ∪ ordCm μ,
      h (b - y) = letterOf Endpoints.fracLetters (b - y) := by
    intro b hb y hy
    exact hag' _ (by have := hbds b hb; have := hcbds y hy; omega)
  have hC : ∀ y, y ∈ ordCp μ t ∪ ordCm μ ↔ ∃ j, C j = y := by
    intro y; rw [← hCr]; simp
  have hdet : (Matrix.of fun i j => h (B i - C j)).det ≠ 0 := by
    apply det_valueMatrix_ne_zero h B C hB _ hC
    rw [hBr]
    exact kerTriv_congr hLetters (ordKerTriv hl hW hc hp)
  have hunit := isUnit_det_fixedBlock h μ.period.toNat B C hdet
  have hzero : ∀ b ∈ ordBp μ ∪ ordBm μ, b ∉ ordBp μ → ℓ b 0 = 0 := by
    intro b hb hnot
    have hbm := (Finset.mem_union.mp hb).resolve_left hnot
    refine rowRecordAt_coeff_zero_private h μ.period.toNat s B C hB hunit _ _ _ hBr ?_
      (fun y hy => (hC y).mp (Finset.mem_union_right _ hy)) ?_ ?_
      (kerTriv_congr (fun x hx y hy => hLetters x (Finset.mem_union_right _ hx) y
        (Finset.mem_union_right _ hy)) (ordKerTriv_m hl hW hc hp)) b hbm
    · rw [Finset.disjoint_left]
      intro x hx hx'
      rw [mem_ordBp] at hx; rw [mem_ordBm] at hx'; omega
    · intro x hx y hy
      rw [hLetters x (Finset.mem_union_left _ hx) y (Finset.mem_union_right _ hy)]
      apply letterOf_of_neg
      rw [mem_ordBp] at hx; rw [mem_ordCm] at hy
      omega
    · intro y hy
      rw [mem_ordCm] at hy
      rw [hag (s - y) (by omega)]
      exact hΛ_of_neg (by omega)
  have hrow : ∀ x ∈ betaX (twoCopy μ), (μ.width : ℤ) < x →
      (if x = 2 * μ.period + s then 1 else toeplitzW ℓ μ.period x) = N * cfK hΛ P x := by
    intro x hx hvx
    obtain ⟨y, rfl⟩ := (tcRow_range hl hW hc hp x).mpr hx
    have hv (a) : y ≠ firstIdx (Sum.inl a) := by
      intro e
      rw [e] at hvx
      exact not_lt_of_ge ((ordLists_bounds hl hW hc hp).1 a).2.1 hvx
    have hb : (if ρ y = 2 * μ.period + s then 1 else toeplitzW ℓ μ.period (ρ y)) = borderLeft D c y := by
      rcases y with y | y
      · have hne : ρ (Sum.inl y) ≠ 2 * μ.period + s := fun e =>
          Sum.inl_ne_inr (tcRow_injective hl hW hc hp (show ρ (Sum.inl y) = ρ portIdx from e))
        rw [ite_eq_right hne, hLeft]
      · cases y
        simp [hρ, tcRow, borderLeft]
    change (if ρ y = 2 * μ.period + s then 1 else toeplitzW ℓ μ.period (ρ y)) = N * cfK hΛ P (ρ y)
    have heq : P.xi (er y) = ρ y := her y
    rw [hb, ← heq]
    rcases Fin.eq_zero_or_eq_succ (er y) with hy | ⟨i, hy⟩
    · have hτzero : er τ = 0 := P.xi_strictAnti.injective (by rw [her, hτN]; exact hN.symm)
      have hyτ := er.injective (hy.trans hτzero.symm)
      rw [hyτ, hτzero, cfK_xi_zero, mul_one]
    · have e := hL i y hy hv
      have hu := Endpoints.properDet_frac_isUnit (Endpoints.betaDiagramOf_connected P)
      rw [leftVecOf_eq_coframeVec_rotate Endpoints.fracLetters P hu i, coframeVec_frac_eq,
        ← cofaceGK_hΛ_eq, ← cfK_xi_succ] at e
      rw [hy, e]
      field_simp [show N ≠ 0 from hwτ]
  have hcon := theta_two_physical_of_row hZ h μ.period.toNat s d μ.width B C hB (ordBp μ)
    (ordBp μ ∪ ordBm μ) hBr (by simpa only [hrz] using hbds) Finset.subset_union_left hzero
    (by simpa only [hrz] using hflags) (by simpa only [hrz] using hport) hd
    (fun x hx => hag _ (by have := (mem_betaX_iff_Xw hZ x).mp hx; omega))
    (fun x hx hvx => by
      have e := hrow x hx hvx
      by_cases hx' : x = 2 * μ.period + s
      · simpa only [hrz, ite_eq_left hx'] using e
      · rw [hrz, ite_eq_right hx']
        rw [ite_eq_right hx'] at e
        have hℓ : ℓ = fun b m => PowerSeries.coeff m (rowRecordAt h μ.period.toNat s B C b) := by
          funext b m
          rfl
        rw [hℓ] at e
        exact e)
  rw [hNZ] at hcon
  have hZu := ordinary_mark_solve_star_Z hl hc hp hW
  change N * mixedGt (SkewGluing.rotate (twoCopy μ)) (μ.widthZ - s) = 1 at hnL
  rw [hZu] at hnL
  rw [hcon, eq_div_iff (right_ne_zero_of_mul (hnL ▸ one_ne_zero))]
  calc
    N * mixedQ (twoCopy μ) (2 * μ.period + μ.width - d) * upperNormalizer μ.W s t μ.width =
        (N * upperNormalizer μ.W s t μ.width) * mixedQ (twoCopy μ) (2 * μ.period + μ.width - d) := by ring
    _ = _ := by rw [hnL, one_mul]

end SkewRibbonRecognition
