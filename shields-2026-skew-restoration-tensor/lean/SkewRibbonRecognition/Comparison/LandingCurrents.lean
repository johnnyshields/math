-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingCurrents.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingCurrents.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingCurrents.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.KindWaves
import SkewRibbonRecognition.Comparison.FineChart
import SkewRibbonRecognition.Comparison.LandingRaise
import SkewRibbonRecognition.Comparison.OrdinaryPoint
import SkewRibbonRecognition.Comparison.OrdinaryFlags

/-!
# The keyed wave currents of the landing, read in the fine field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, proof of `ph:finite-block`, `ph:one`, `ph:two`), at an
ordinary finer on the grade-zero chart `(landingNeutralP, landingBaseG)`.

An outside input is an available numerator row or an available denominator column of `J`
(`OutIn`), with its kind, its position and its coordinate.  Its fine response
`F_{n,i} = [u^n] F_i` (`fineF`) is read from the fine series `fineH`: `F_{P_i} = Λ_{i - δ}` and
`F_{G_j} = Θ_{j - δ}`.  Every premise of `base_keyed_one_wave_kind` and `base_keyed_two_wave_kind`
on the landing chart is discharged from the ordinary flags in list form and the original mark:
the support premises by `neutral_hcoarse`, `neutral_hY`, `neutral_hnull`, `neutral_hoff`,
`neutral_hneutral` with `landing_hraise`, the units by `ordinary_fixed_units`, the distinct
source columns by `colVal_injective`, the wrapped row by `wrap_excluded`.  What remains is the
effective current `hcur` on each wave chart.

* `landing_one_wave_fine`: the keyed one-wave current, `∑ A_{jk} [a ≤ k] F_{j - k + a, i} = 0`.
* `landing_two_wave_fine`: the keyed two-wave current,
  `∑ A_{jk} ([a ≤ k] ∂_{i'} F_{n,i} + [a' ≤ k] ∂_i F_{n,i'}) = 0`, `n = j - k + a + a' - M`,
  with `∂` the fine partial derivations, for every pair of outside inputs.

Both are stated in the chart field through `fineMap`, the algebra map of `fineAlgebra`, as the
inputs `hone` and `htwo` of `finite_block_of_keyed` consume them.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial SkewGluing

variable (L : LandingData)

/-- The outside inputs: available numerator rows and available denominator columns. -/
abbrev OutIn : Type := OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width

/-- The kind of an outside input: `true` for a numerator row. -/
def inKind : OutIn L → Bool := Sum.elim (fun _ => true) (fun _ => false)

/-- The position of an outside input. -/
def inPos : OutIn L → ℕ := Sum.elim (fun p => p.val.toNat) (fun g => g.val.toNat)

/-- The chart coordinate of an outside input. -/
def inCoord : OutIn L → LandingCoords L := Sum.elim (landingPC L) (landingGC L)

/-- The fine coordinate of an outside input. -/
def inFine : OutIn L → FineCoords L := Sum.elim (fun p => .inl (.inl p)) (fun g => .inl (.inr g))

theorem fineEmb_inFine (o : OutIn L) : fineEmb L (inFine L o) = inCoord L o := by
  cases o <;> rfl

/-- The fine response `F_{n, i}` of an outside input `i`. -/
noncomputable def fineF (t r : ℕ) (s δ : ℤ) {k : ℕ} (B₀ C₀ : Fin k → ℤ) (n : ℤ) (o : OutIn L) :
    CoordField (FineCoords L) :=
  coeffZ n (kindF (inKind L o) (alphabet (fineH L t)) r s δ B₀ C₀ (inPos L o))

variable {L}

theorem inDer_neutralP (o : OutIn L) (n : ℕ) :
    partialField (inCoord L o) ((landingNeutralP L).coeff n)
      = if n = inPos L o then (if inKind L o then 1 else 0) else 0 := by
  rcases o with p | g
  · rw [show inCoord L (.inl p) = landingPC L p from rfl, landingOutDer_neutralP]
    simp [inPos, inKind]
  · unfold landingNeutralP
    rw [coeff_add, map_add, der_coeff_lowP _ (fun _ h => by simp [inCoord, landingGC] at h),
      der_coeff_outP _ (fun _ h => by simp [inCoord, landingGC, landingPC] at h), add_zero]
    simp [inKind]

theorem inDer_baseG (s t : ℕ) (hmix : ¬ L.μ.case.IsMixed) (o : OutIn L) (n : ℕ) :
    partialField (inCoord L o) ((landingBaseG L s t).coeff n)
      = if n = inPos L o then (if inKind L o then 0 else 1) else 0 := by
  rcases o with p | g
  · rw [show inCoord L (.inl p) = landingPC L p from rfl, landingOutDer_baseG]
    simp [inKind]
  · classical
    rw [landingBaseG_eq_base L s t hmix]
    unfold baseGPoly
    rw [coeff_add, coeff_add, map_add, map_add, coeff_X_pow,
      der_coeff_lowG t _ (fun _ h => by simp [inCoord, landingGC] at h)]
    have h2 := der_coeff_sum_single L (Finset.univ : Finset (OutsideG L.μ.E L.μ.width))
      (landingGC L) (fun q => q.val.toNat) g (Finset.mem_univ _)
      (fun q _ h => by simpa [landingGC] using h) n
    rw [show inCoord L (.inr g) = landingGC L g from rfl, h2]
    have h0 : partialField (landingGC L g) (if n = t then (1 : CoordField (LandingCoords L))
        else 0) = 0 := by
      split_ifs
      · rw [← map_one (algebraMap (MvPolynomial (LandingCoords L) ℚ)
          (CoordField (LandingCoords L))), partialField_algebraMap,
          Derivation.map_one_eq_zero, map_zero]
      · exact map_zero _
    rw [h0, zero_add]
    simp [inPos, inKind]

/-- The grade-zero responses of either kind are images of fine responses. -/
theorem fine_coeffZ_kindF (s₀ t r : ℕ) (hmix : ¬ L.μ.case.IsMixed) {k : ℕ} (s δ : ℤ)
    (B₀ C₀ : Fin k → ℤ) (hD : IsUnit (fixedBlock (alphabet (fineH L t)) r B₀ C₀).det)
    (κ : Bool) (i n : ℤ) :
    coeffZ n (kindF κ (alphabet ((landingNeutralP L : PowerSeries
      (CoordField (LandingCoords L))) * landingBaseGinv (L := L) s₀ t)) r s δ B₀ C₀ i)
      = fineMap L (coeffZ n (kindF κ (alphabet (fineH L t)) r s δ B₀ C₀ i)) := by
  rw [← map_fineH L s₀ t hmix]
  cases κ
  · simp only [kindF, Bool.false_eq_true, ite_false]
    rw [map_coeffZ_ordinaryFG _ _ r s δ B₀ C₀ hD]
  · simp only [kindF, ite_true]
    rw [map_coeffZ_ordinaryFP _ _ r s δ B₀ C₀ hD]

/-- A fine derivation of a grade-zero response of either kind is the image of the fine
derivation. -/
theorem fine_der_coeffZ_kindF (s₀ t r : ℕ) (hmix : ¬ L.μ.case.IsMixed) {k : ℕ} (s δ : ℤ)
    (B₀ C₀ : Fin k → ℤ) (hD : IsUnit (fixedBlock (alphabet (fineH L t)) r B₀ C₀).det)
    (c : FineCoords L) (κ : Bool) (i n : ℤ) :
    partialField (fineEmb L c) (coeffZ n (kindF κ (alphabet ((landingNeutralP L :
      PowerSeries (CoordField (LandingCoords L))) * landingBaseGinv (L := L) s₀ t))
        r s δ B₀ C₀ i))
      = fineMap L (partialField c (coeffZ n (kindF κ (alphabet (fineH L t)) r s δ B₀ C₀ i))) := by
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  let _ : Algebra ℚ (CoordField (FineCoords L)) := OreLocalization.instAlgebra
  have hφ : ∀ x, fineMap L (partialField c x) = partialField (fineEmb L c) (fineMap L x) :=
    fun x => (partialField_coordMap _ _ c x).symm
  have h := map_coeffZ_serDer_kindF (fineMap L) (partialField c) (partialField (fineEmb L c))
    hφ κ (fineH L t) r s δ B₀ C₀ hD i n
  rw [map_fineH L s₀ t hmix] at h
  rw [← h, der_coeffZ]

/-! ### The ordinary flags from the native listings -/

/-- **The ordinary flags from listings of the native rows and columns.** -/
theorem ordinary_flags_of_lists {μ : MarkedInner} (hμ : μ.IsLegal) {s t : ℕ}
    (hph : μ.HasPhases s t) (hc : μ.case = .a) {r v : ℕ} (hr : (r : ℤ) = μ.period)
    (hv : (v : ℤ) = μ.width) {k : ℕ} (B₀ C₀ : Fin k → ℕ)
    (hρ : ∀ y, y ∈ nativeRows μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y) :
    (∀ b, B₀ b < r) ∧ (∀ c, C₀ c < r) ∧ (∀ c, C₀ c ≠ t) ∧ (∀ b, B₀ b ≠ s) ∧
    (∀ b, ((B₀ b : ℕ) : ℤ) ∈ betaX μ.E) ∧
    (∀ b, B₀ b ≤ v → ((r + B₀ b : ℕ) : ℤ) ∈ betaX μ.E) ∧
    (∀ y : ℕ, y < r → y ≠ t → (y : ℤ) ∈ betaY μ.E → ∃ c, C₀ c = y) ∧
    (∀ y : ℕ, y < v → ((r + y : ℕ) : ℤ) ∈ betaY μ.E → ∃ c, C₀ c = y ∧ C₀ c ≤ v) ∧
    ((r + t : ℕ) : ℤ) ∉ betaY μ.E := by
  obtain ⟨hr1, hsp⟩ := period_span hμ
  have hnar := hμ.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hs0, hsw, ht0, htw⟩ := hasPhases_bounds hph
  have hE := hμ.1.1
  have hrow : ∀ b, ((B₀ b : ℕ) : ℤ) ∈ betaX μ.E ∧ ((B₀ b : ℕ) : ℤ) < μ.period := fun b =>
    Finset.mem_filter.mp ((hρ _).mpr ⟨b, rfl⟩)
  have hcol : ∀ c, ((C₀ c : ℕ) : ℤ) ≠ t ∧ ((C₀ c : ℕ) : ℤ) ∈ betaY μ.E ∧
      ((C₀ c : ℕ) : ℤ) < μ.period := fun c => by
    have h := Finset.mem_erase.mp ((hκ _).mpr ⟨c, rfl⟩)
    exact ⟨h.1, (Finset.mem_filter.mp h.2).1, (Finset.mem_filter.mp h.2).2⟩
  have hrt : ((r + t : ℕ) : ℤ) ∉ betaY μ.E := by
    push_cast; rw [hr]; exact ordinary_rt_not_mem_betaY hμ hph hc
  have hcolmem : ∀ y : ℕ, y < r → y ≠ t → (y : ℤ) ∈ betaY μ.E → ∃ c, C₀ c = y := by
    intro y hy hyt hY
    obtain ⟨c, hc'⟩ := (hκ (y : ℤ)).mp (Finset.mem_erase.mpr ⟨by exact_mod_cast hyt,
      Finset.mem_filter.mpr ⟨hY, by omega⟩⟩)
    exact ⟨c, by exact_mod_cast hc'⟩
  refine ⟨fun b => by have := (hrow b).2; omega, fun c => by have := (hcol c).2.2; omega,
    fun c h => (hcol c).1 (by exact_mod_cast h),
    fun b h => ordinary_s_not_mem_betaX hμ hph hc (by rw [← h]; exact (hrow b).1),
    fun b => (hrow b).1, fun b hb => ?_, hcolmem, fun y hy hY => ?_, hrt⟩
  · obtain ⟨h3, -⟩ := hrow b
    have h1 : 1 ≤ ((B₀ b : ℕ) : ℤ) := by
      have := ((mem_betaX_iff_Xw hE _).mp h3).1; exact this
    push_cast; rw [hr]
    rcases (show B₀ b < v ∨ B₀ b = v by omega) with hbv | hbv
    · by_cases hbs : (B₀ b : ℤ) = s
      · rw [hbs]; exact ordinary_rs_mem_betaX hμ hph hc
      · exact (ordinary_row_mate hμ hph hc h1 (by omega) hbs).mp h3
    · rw [hbv, hv, ← hsp]; exact Endpoints.mem_betaX_iff.mpr ⟨0, (span_eq_xi_zero hE).symm⟩
  · have hyt : y ≠ t := by rintro rfl; exact hrt hY
    have hYy : (y : ℤ) ∈ betaY μ.E := by
      rcases Nat.eq_zero_or_pos y with h0 | h0
      · rw [h0]; exact_mod_cast Endpoints.mem_betaY_iff.mpr ⟨Fin.last _, Profile.zeta_last _⟩
      · refine (ordinary_col_mate hμ hph hc (by exact_mod_cast h0) (by omega)
          (by exact_mod_cast hyt)).mpr ?_
        push_cast at hY; rwa [hr] at hY
    obtain ⟨c, hc'⟩ := hcolmem y (by omega) hyt hYy
    exact ⟨c, hc', by omega⟩

/-! ### The outside inputs are admissible -/

/-- **Every outside input is admissible** for its kind: a numerator row meets no wrapped row, and a
denominator column has a native column phase. -/
theorem outIn_kindInput (o : OriginalMark L) {s t : ℕ} (hph : L.μ.HasPhases s t)
    (hc : L.μ.case = .a) (M r v : ℕ) (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width)
    {k : ℕ} (B₀ C₀ : Fin k → ℕ) (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y) (i : OutIn L) :
    KindInput (inKind L i) M r v B₀ C₀ L.δ (inPos L i) := by
  have hl := L.legal
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hwr := L.w_lt
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  obtain ⟨hB, hC, -, -, hBX, -, hCY, hCY1, -⟩ := ordinary_flags_of_lists hl hph hc hr hv B₀ C₀ hρ hκ
  obtain ⟨-, -, ht0, htw⟩ := hasPhases_bounds hph
  rcases i with p | g
  · have hp := p.2
    simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo] at hp
    have hp0 : (0 : ℤ) ≤ p.val := by omega
    simp only [KindInput, inKind, inPos, Sum.elim_inl, ite_true, Int.toNat_of_nonneg hp0]
    refine ⟨by omega, by omega, fun b h => ?_⟩
    have := wrap_excluded L (mates_of_originalMark o) p.2 (hBX b) (by have := hB b; omega)
    exact this (by rw [h, hr])
  · have hg := g.2
    simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
    have hg0 : (0 : ℤ) ≤ g.val := by omega
    simp only [KindInput, inKind, inPos, Sum.elim_inr, Bool.false_eq_true, ite_false,
      Int.toNat_of_nonneg hg0]
    refine ⟨by omega, by omega, ?_⟩
    by_cases hgr : g.val < r
    · have hgY : ((g.val.toNat : ℕ) : ℤ) ∈ betaY L.μ.E := by
        rw [Int.toNat_of_nonneg hg0]; exact hg.2
      obtain ⟨c, hc'⟩ := hCY g.val.toNat (by omega) (by omega) hgY
      exact ⟨c, Or.inl hc'.symm⟩
    · obtain ⟨c, hc', hcv⟩ := hCY1 (g.val.toNat - r) (by omega) (by
        rw [show ((r + (g.val.toNat - r) : ℕ) : ℤ) = g.val by omega]; exact hg.2)
      exact ⟨c, Or.inr ⟨by omega, hcv⟩⟩

/-! ### The keyed wave currents of the landing -/

section Currents

variable {m : Type*} [Fintype m]

/-- **The keyed two-wave current of the landing, in the fine field.**  At an ordinary finer, on
the grade-zero chart with the waves of `i` and `i'` inserted at cutoffs `a`, `a'`, the effective
current `hcur` on the wave chart gives
`∑ A_{jk} ([a ≤ k] ∂_{i'} F_{n,i} + [a' ≤ k] ∂_i F_{n,i'}) = 0`, `n = j - k + a + a' - M`, with
`F` the fine responses (`fineF`) and `∂` the fine partial derivations. -/
theorem landing_two_wave_fine (o : OriginalMark L) {s t : ℕ} (hph : L.μ.HasPhases s t)
    (hc : L.μ.case = .a) (s₀ M r v : ℕ) (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width)
    {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (hBinj : Function.Injective B₀)
    (hCinj : Function.Injective C₀) (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M)
    (hky : ∀ k, ky k + 1 ≤ M) (hkyinj : Function.Injective ky) (Q : ℕ)
    (hQ : (Q : ℤ) = M * r + L.δ) (a a' : ℕ) (ha : 1 ≤ a) (haM : a ≤ M) (ha' : 1 ≤ a')
    (haM' : a' ≤ M) (i i' : OutIn L) (A : m → m → CoordField (LandingCoords L))
    (Ginv : PowerSeries (WaveRing (CoordField (LandingCoords L))))
    (hGinv : Ginv * waveGK ((landingBaseG L s₀ t : (CoordField (LandingCoords L))[X]) :
      PowerSeries (CoordField (LandingCoords L))) (inKind L i) (inKind L i')
        ((M - a) * r + inPos L i) ((M - a') * r + inPos L i') = 1)
    (hcur : ∑ j, ∑ k, waveC (A j k) * actualCompress
      (wavePK ((landingNeutralP L : (CoordField (LandingCoords L))[X]) :
        PowerSeries (CoordField (LandingCoords L))) (inKind L i) (inKind L i')
          ((M - a) * r + inPos L i) ((M - a') * r + inPos L i') * Ginv)
        M r v s t B₀ C₀ jx ky Q j k = 0) :
    ∑ j, ∑ k, A j k *
      ((if a ≤ ky k then fineMap L (partialField (inFine L i')
          (fineF L t r s L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
            ((jx j : ℤ) + a + a' - M - ky k) i)) else 0)
      + (if a' ≤ ky k then fineMap L (partialField (inFine L i)
          (fineF L t r s L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
            ((jx j : ℤ) + a + a' - M - ky k) i')) else 0)) = 0 := by
  classical
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  have hl := L.legal
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hs0, hsw, ht0, htw⟩ := hasPhases_bounds hph
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  obtain ⟨hB, hC, hCt, hsB, hBX, hBX1, hCY, hCY1, hrt⟩ :=
    ordinary_flags_of_lists hl hph hc hr hv B₀ C₀ hρ hκ
  obtain ⟨hDu₀, hD₀⟩ := ordinary_fixed_units hc hph s₀ M r v hr hv B₀ C₀ hBinj hCinj hρ hκ hlo
  have hvr : v < r := by omega
  have hDf := isUnit_fine_fixedBlock L s₀ t r hmix _ _ hDu₀
  have key : ∀ (c : OutIn L) (κ : Bool) (x n : ℤ),
      partialField (inCoord L c) (coeffZ n (kindF κ (alphabet ((landingNeutralP L :
        PowerSeries (CoordField (LandingCoords L))) * landingBaseGinv (L := L) s₀ t)) r s L.δ
          (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) x))
        = fineMap L (partialField (inFine L c) (coeffZ n (kindF κ (alphabet (fineH L t)) r s
          L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) x))) := by
    intro c κ x n
    rw [← fineEmb_inFine]
    exact fine_der_coeffZ_kindF s₀ t r hmix _ _ _ _ hDf _ κ x n
  have hoff : ∀ (c : OutIn L) (a'' : ℕ) k₀ (q : FixIdx M v B₀),
      ky k₀ * r ≤ q.1.1.val * r + B₀ q.1.2 → inKind L c = true →
        q.1.1.val * r + B₀ q.1.2 - ky k₀ * r ≠ (M - a'') * r + inPos L c := by
    intro c a'' k₀ q hq hk
    rcases c with p | g
    · exact neutral_hoff r v M a'' hr hv hvr B₀ hB hBX hBX1 ky k₀ p q hq
    · simp [inKind] at hk
  have h := base_keyed_two_wave_kind (partialField (inCoord L i)) (partialField (inCoord L i'))
    (inKind L i) (inKind L i') _ _ _ (landingBaseGinv_mul (L := L) s₀ t) M r v s t B₀ C₀ hB hC
    (by omega) hvr (by omega) hCt hlo hBinj hsB jx ky hjx hky Q L.δ hQ a (inPos L i) a'
    (inPos L i') ha haM ha' haM'
    (outIn_kindInput o hph hc M r v hr hv B₀ C₀ hρ hκ i)
    (outIn_kindInput o hph hc M r v hr hv B₀ C₀ hρ hκ i')
    (fun n => by rw [Polynomial.coeff_coe]; exact inDer_neutralP i n)
    (fun n => by rw [Polynomial.coeff_coe]; exact inDer_baseG s₀ t hmix i n)
    (fun n => by rw [Polynomial.coeff_coe]; exact inDer_neutralP i' n)
    (fun n => by rw [Polynomial.coeff_coe]; exact inDer_baseG s₀ t hmix i' n)
    (colVal_injective M r v t B₀ C₀ hC (by omega) hCt hCinj ky hkyinj)
    (fun k₀ k => neutral_hcoarse s₀ t r v hmix hr hv hvr (by omega) hrt ky hkyinj k₀ k)
    (fun k₀ n' hn => neutral_hY s₀ t r v M hmix hr hv hvr B₀ C₀ hlo hCY hCY1 ky hky k₀ n'
      (by rwa [Polynomial.coeff_coe] at hn))
    (fun k₀ q hq => by
      rw [Polynomial.coeff_coe]; exact neutral_hnull r v M hr hv hvr B₀ hB hBX hBX1 ky k₀ q hq)
    (fun k₀ q hq => ⟨hoff i a k₀ q hq, hoff i' a' k₀ q hq⟩)
    (fun k₀ q hq => by
      rw [Polynomial.coeff_coe]
      exact neutral_hneutral r v M Q L.δ hQ hr hv hvr B₀
        (landing_hraise L o r v hr hv B₀ hB hBX) ky hky k₀ q hq)
    hDu₀ hD₀ A Ginv hGinv hcur
  simp only [key] at h
  exact h

/-- **The keyed one-wave current of the landing, in the fine field.**  At an ordinary finer, on the
grade-zero chart with the wave of `i` inserted at cutoff `a` (and a second wave `i'` at `a'`, held
at its base value), the effective current `hcur` on the wave chart gives
`∑ A_{jk} [a ≤ k] F_{j - k + a, i} = 0`, with `F` the fine responses (`fineF`). -/
theorem landing_one_wave_fine (o : OriginalMark L) {s t : ℕ} (hph : L.μ.HasPhases s t)
    (hc : L.μ.case = .a) (s₀ M r v : ℕ) (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width)
    {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (hBinj : Function.Injective B₀)
    (hCinj : Function.Injective C₀) (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M) (hjx1 : ∀ j, 1 ≤ jx j)
    (hky : ∀ k, ky k + 1 ≤ M) (hkyinj : Function.Injective ky) (Q : ℕ)
    (hQ : (Q : ℤ) = M * r + L.δ) (a a' : ℕ) (ha : 1 ≤ a) (haM : a ≤ M) (ha' : 1 ≤ a')
    (haM' : a' ≤ M) (i i' : OutIn L) (A : m → m → CoordField (LandingCoords L))
    (Ginv : PowerSeries (WaveRing (CoordField (LandingCoords L))))
    (hGinv : Ginv * waveGK ((landingBaseG L s₀ t : (CoordField (LandingCoords L))[X]) :
      PowerSeries (CoordField (LandingCoords L))) (inKind L i) (inKind L i')
        ((M - a) * r + inPos L i) ((M - a') * r + inPos L i') = 1)
    (hcur : ∑ j, ∑ k, waveC (A j k) * actualCompress
      (wavePK ((landingNeutralP L : (CoordField (LandingCoords L))[X]) :
        PowerSeries (CoordField (LandingCoords L))) (inKind L i) (inKind L i')
          ((M - a) * r + inPos L i) ((M - a') * r + inPos L i') * Ginv)
        M r v s t B₀ C₀ jx ky Q j k = 0) :
    ∑ j, ∑ k, A j k * (if a ≤ ky k then fineMap L
      (fineF L t r s L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) ((jx j : ℤ) + a - ky k) i)
        else 0) = 0 := by
  classical
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  have hl := L.legal
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hs0, hsw, ht0, htw⟩ := hasPhases_bounds hph
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  obtain ⟨hB, hC, hCt, hsB, hBX, hBX1, hCY, hCY1, hrt⟩ :=
    ordinary_flags_of_lists hl hph hc hr hv B₀ C₀ hρ hκ
  obtain ⟨hDu₀, hD₀⟩ := ordinary_fixed_units hc hph s₀ M r v hr hv B₀ C₀ hBinj hCinj hρ hκ hlo
  have hvr : v < r := by omega
  have hDf := isUnit_fine_fixedBlock L s₀ t r hmix _ _ hDu₀
  have key : ∀ (κ : Bool) (x n : ℤ),
      coeffZ n (kindF κ (alphabet ((landingNeutralP L :
        PowerSeries (CoordField (LandingCoords L))) * landingBaseGinv (L := L) s₀ t)) r s L.δ
          (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) x)
        = fineMap L (coeffZ n (kindF κ (alphabet (fineH L t)) r s
          L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) x)) := fun κ x n =>
    fine_coeffZ_kindF s₀ t r hmix _ _ _ _ hDf κ x n
  have hoff : ∀ (c : OutIn L) (a'' : ℕ) k₀ (q : FixIdx M v B₀),
      ky k₀ * r ≤ q.1.1.val * r + B₀ q.1.2 → inKind L c = true →
        q.1.1.val * r + B₀ q.1.2 - ky k₀ * r ≠ (M - a'') * r + inPos L c := by
    intro c a'' k₀ q hq hk
    rcases c with p | g
    · exact neutral_hoff r v M a'' hr hv hvr B₀ hB hBX hBX1 ky k₀ p q hq
    · simp [inKind] at hk
  have h := base_keyed_one_wave_kind
    (inKind L i) (inKind L i') _ _ _ (landingBaseGinv_mul (L := L) s₀ t) M r v s t B₀ C₀ hB hC
    (by omega) hvr (by omega) hCt hlo hBinj hsB jx ky hjx hjx1 hky Q L.δ hQ a (inPos L i) a'
    (inPos L i') ha haM ha' haM'
    (outIn_kindInput o hph hc M r v hr hv B₀ C₀ hρ hκ i)
    (outIn_kindInput o hph hc M r v hr hv B₀ C₀ hρ hκ i')
    (colVal_injective M r v t B₀ C₀ hC (by omega) hCt hCinj ky hkyinj)
    (fun k₀ k => neutral_hcoarse s₀ t r v hmix hr hv hvr (by omega) hrt ky hkyinj k₀ k)
    (fun k₀ n' hn => neutral_hY s₀ t r v M hmix hr hv hvr B₀ C₀ hlo hCY hCY1 ky hky k₀ n'
      (by rwa [Polynomial.coeff_coe] at hn))
    (fun k₀ q hq => by
      rw [Polynomial.coeff_coe]; exact neutral_hnull r v M hr hv hvr B₀ hB hBX hBX1 ky k₀ q hq)
    (fun k₀ q hq => ⟨hoff i a k₀ q hq, hoff i' a' k₀ q hq⟩)
    (fun k₀ q hq => by
      rw [Polynomial.coeff_coe]
      exact neutral_hneutral r v M Q L.δ hQ hr hv hvr B₀
        (landing_hraise L o r v hr hv B₀ hB hBX) ky hky k₀ q hq)
    hDu₀ hD₀ A Ginv hGinv hcur
  simp only [key] at h
  exact h

end Currents

end SkewRibbonRecognition.Comparison
