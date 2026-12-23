/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.OrdinaryResidualConvolution

/-!
# The genuine empty-finer second residual.

Formalizes `ph:ordinary-two-copy` in `shields-2026-skew-ribbon-recognition.tex`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison SkewCoframeRigidity.Coframe

/-- Both extreme ports are returned at an empty finer. The full theta residual therefore
has the global numerator coefficient without a mark factor or a compensating term. -/
theorem ordinary_empty_theta_two {μ : MarkedInner} (hμ : μ.IsLegal) (hW : μ.W = ∅)
    (h : ℤ → FractionRing Lambda) (hag : ∀ m, m < 2 * μ.period → h m = hΛ m)
    {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hB : Function.Injective B₀)
    (hBr : Finset.univ.image B₀ = ordBm μ) (hCr : Finset.univ.image C₀ = ordCm μ)
    {d : ℤ} (hd : 0 < d) :
    PowerSeries.coeff 2 (thetaSeries h μ.period.toNat 0 B₀ C₀ d) =
      mixedQ (twoCopy μ) (2 * μ.period - d) := by
  classical
  obtain ⟨hca, hw0, hph, hsp, hr⟩ := empty_words hμ hW
  have hZ := isConnectedSkew_twoCopy hμ
  have hrz := hμ.period_toNat_cast
  have hN : (cellProfile (twoCopy μ)).2.xi 0 = 2 * μ.period := by
    have h1 := span_twoCopy hμ (μ := μ)
    have h2 := span_eq_xi_zero hZ
    omega
  have hrows : Finset.univ.image (cellProfile (twoCopy μ)).2.xi =
      insert (2 * μ.period) (toeplitzRows μ.period ∅ (ordBm μ)) := by
    ext x
    rw [Finset.mem_image, Finset.mem_insert]
    have := empty_betaX_twoCopy hμ hW x
    rw [Endpoints.mem_betaX_iff] at this
    simp only [Finset.mem_univ, true_and]
    rw [this]
    simp only [toeplitzRows, Finset.mem_union, Finset.mem_image, Finset.image_empty,
      Finset.notMem_empty, or_false]
    constructor
    · rintro (h1 | h1 | h1)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨_, h1, by ring⟩)
      · exact Or.inl h1
    · rintro (h1 | h1 | ⟨a, ha, rfl⟩)
      · exact Or.inr (Or.inr h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inl (by simpa using ha))
  have h2r : 2 * μ.period ∉ toeplitzRows μ.period ∅ (ordBm μ) := by
    simp only [toeplitzRows, Finset.mem_union, Finset.mem_image, Finset.image_empty,
      Finset.notMem_empty, or_false, not_or, not_exists, not_and]
    refine ⟨fun h1 => ?_, fun a ha => ?_⟩
    · rw [mem_ordBm] at h1; omega
    · rw [mem_ordBm] at ha; omega
  set ℓ := toepEllH h μ 0 B₀ C₀ with hℓ
  set Wz : ℤ → FractionRing Lambda := fun x =>
    if x = 2 * μ.period then 1 else toeplitzW ℓ μ.period x with hWz
  have hcol : ∀ i : Fin (cellProfile (twoCopy μ)).1,
      (cellProfile (twoCopy μ)).2.zeta i.castSucc ∈ toeplitzCols μ.period (ordCm μ) ∅ := by
    intro i
    have h1 : (cellProfile (twoCopy μ)).2.zeta i.castSucc ∈ betaY (twoCopy μ) :=
      Endpoints.mem_betaY_iff.mpr ⟨_, rfl⟩
    rw [empty_betaY_twoCopy hμ hW] at h1
    simp only [toeplitzCols, Finset.mem_union, Finset.mem_image, Finset.image_empty,
      Finset.notMem_empty, or_false]
    rcases h1 with h1 | h1 | h1
    · exact absurd h1 (zeta_castSucc_ne_zero _ i)
    · exact Or.inl h1
    · exact Or.inr ⟨_, h1, by ring⟩
  have hsol : ∀ ζ ∈ toeplitzCols μ.period (ordCm μ) ∅,
      ∑ x ∈ insert (2 * μ.period) (toeplitzRows μ.period ∅ (ordBm μ)), Wz x * hΛ (x - ζ) = 0 := by
    intro ζ hζ
    have hsys := empty_toep_system hμ hW h hag B₀ C₀ hB hBr hCr ζ hζ
    rw [Finset.sum_insert h2r]
    have hrw : ∑ x ∈ toeplitzRows μ.period ∅ (ordBm μ), Wz x * hΛ (x - ζ) =
        ∑ x ∈ toeplitzRows μ.period ∅ (ordBm μ), toeplitzW ℓ μ.period x * hΛ (x - ζ) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have : x ≠ 2 * μ.period := fun e => h2r (e ▸ hx)
      simp only [hWz, ite_eq_right this]
    rw [hrw, hsys]
    simp [hWz]
  have hflags : betaX (twoCopy μ) = insert (2 * μ.period) (toeplitzRows μ.period ∅ (ordBm μ)) := hrows
  have hrow (x : ℤ) (hx : x ∈ betaX (twoCopy μ)) : Wz x = cfK hΛ (cellProfile (twoCopy μ)).2 x := by
    obtain ⟨i, hi⟩ := Endpoints.mem_betaX_iff.mp hx
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [← hi, cfK_xi_zero, hN]
      simp [hWz]
    · have he := cofaceG_rotate_of_rows (cellProfile (twoCopy μ)).2 (toeplitzRows μ.period ∅ (ordBm μ))
        (2 * μ.period) hN hrows h2r Wz (by simp [hWz]) _ hcol hsol j
      rw [← hi, cfK_xi_succ, cofaceGK_hΛ_eq, he]
  have hRb (b : ℤ) (hb : b ∈ ordBm μ) : 1 ≤ b ∧ b < μ.period := by
    rw [mem_ordBm] at hb; omega
  have hC : ∀ y, y ∈ ordCm μ ↔ ∃ j, C₀ j = y := by
    intro y; rw [← hCr]; simp
  have hLetters (b : ℤ) (hb : b ∈ ordBm μ) (y : ℤ) (hy : y ∈ ordCm μ) :
      h (b - y) = letterOf Endpoints.fracLetters (b - y) := by
    rw [hag (b - y) (by have := hRb b hb; rw [mem_ordCm] at hy; omega), hΛ_eq_letterOf]
  have hker : KerTriv h (ordBm μ) (ordCm μ) := kerTriv_congr hLetters (empty_kerTriv hμ hW)
  have hdet : (Matrix.of fun i j => h (B₀ i - C₀ j)).det ≠ 0 := by
    apply det_valueMatrix_ne_zero h B₀ C₀ hB _ hC
    rw [hBr]; exact hker
  have hU := isUnit_det_fixedBlock h μ.period.toNat B₀ C₀ hdet
  have hz : ∀ b ∈ ordBm μ, b ∉ (∅ : Finset ℤ) → ℓ b 0 = 0 := by
    intro b hb _
    refine rowRecordAt_coeff_zero_private h μ.period.toNat 0 B₀ C₀ hB hU ∅ (ordBm μ)
      (ordCm μ) (by simpa using hBr) (Finset.disjoint_empty_left _)
      (fun y hy => (hC y).mp hy) (by simp) ?_ hker b hb
    intro y hy
    rw [mem_ordCm] at hy
    rw [hag (0 - y) (by omega)]
    exact hΛ_of_neg (by omega)
  have hs := span_twoCopy hμ
  have e := theta_two_physical_of_row hZ h μ.period.toNat 0 d 0 B₀ C₀ hB ∅ (ordBm μ) hBr
    (by simpa only [hrz] using hRb) (Finset.empty_subset _) hz
    (by simpa only [hrz, add_zero] using hflags) (by simpa only [hrz, add_zero] using h2r) hd
    (fun x hx => hag _ (by have := (mem_betaX_iff_Xw hZ x).mp hx; omega)) (N := 1)
    (fun x hx _ => by
      have e := hrow x hx
      by_cases hx' : x = 2 * μ.period
      · simpa only [hrz, add_zero, one_mul, hWz, ite_eq_left hx'] using e
      · rw [hrz, add_zero, one_mul, ite_eq_right hx']
        change (if x = 2 * μ.period then (1 : FractionRing Lambda) else toeplitzW ℓ μ.period x) = _ at e
        rw [ite_eq_right hx'] at e
        have hℓ : ℓ = fun b m => PowerSeries.coeff m (rowRecordAt h μ.period.toNat 0 B₀ C₀ b) := by
          funext b m
          rfl
        rw [hℓ] at e
        exact e)
  simpa only [hs, hw0, Nat.cast_zero, add_zero, one_mul] using e

end SkewRibbonRecognition
