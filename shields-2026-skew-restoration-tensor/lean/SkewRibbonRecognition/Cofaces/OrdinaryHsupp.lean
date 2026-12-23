-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryHsupp.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryHsupp.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryHsupp.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinarySwapMinor
import SkewRibbonRecognition.Cofaces.OrdinaryHighRow
import SkewRibbonRecognition.Cofaces.BaseSupport
import SkewRibbonRecognition.Comparison.LandingWaves
import SkewRibbonRecognition.Comparison.LandingBaselineCore

/-!
# The high-row response of the ordinary chart is nonzero

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`: on the wave-free
alphabet of an ordinary finer, the response `[u]Λ_{r+b} = [u^0] L_b` at a marked row `b ≠ s` of the
finer is nonzero.

* `landingColsOrd_eq`: the ordinary native column list of the chart is `nativeCols`.
* `landingBaseAlphabet_eq_neutral_low`: below `r` the wave-free alphabet of an ordinary chart is
  the alphabet of the grade-zero numerator over the base denominator.
* `ordinary_high_row_ne_zero`: the constant coefficient of the left record of the chart is nonzero
  at every row of the marked cut, on the chart's own listings.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Finset

noncomputable local instance (priority := 2000) oreAlgHsupp {ι : Type*} :
    Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra

section Hsupp

variable {L : LandingData} (hc : L.μ.case = .a) {s t : ℤ} (hph : L.μ.IsPhases s t)
  (hW : L.μ.W.Nonempty)
include hc hph hW

theorem landingColsOrd_eq : landingColsOrd L t.toNat = nativeCols L.μ t := by
  have hl := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  have hY := mem_betaY_iff_Yw hJ
  ext y
  simp only [landingColsOrd, nativeCols, SkewGluing.FoldSupplied.mixColSet,
    SkewGluing.FoldSupplied.nativeColSet, Finset.mem_image, Finset.mem_erase, Finset.mem_filter,
    Finset.mem_insert, Finset.mem_range]
  constructor
  · rintro ⟨k, ⟨hkt, rfl | ⟨hk, hk1, hA⟩⟩, rfl⟩
    · refine ⟨by omega, ⟨(hY _).mpr ⟨le_rfl, by omega, Yw_zero _⟩, by omega⟩⟩
    · refine ⟨by omega, ⟨(mem_betaY_iff_wordA hJ (by omega) (by omega)).mpr hA, by omega⟩⟩
  · rintro ⟨hyt, hy, hyr⟩
    have hy0 := ((hY y).mp hy).1
    refine ⟨y.toNat, ⟨by omega, ?_⟩, by omega⟩
    rcases hy0.lt_or_eq with h | h
    · refine Or.inr ⟨by omega, by omega, ?_⟩
      have := (mem_betaY_iff_wordA hJ (k := y) (by omega) (by omega)).mp hy
      rwa [Int.toNat_of_nonneg (by omega)]
    · exact Or.inl (by omega)

omit hph hW in
theorem landingBaseAlphabet_eq_neutral_low (s₀ : ℕ) {n : ℤ} (hn : n < L.μ.period) :
    landingBaseAlphabet L s₀ t.toNat n = alphabet ((landingNeutralP L : PowerSeries
      (CoordField (LandingCoords L))) * landingBaseGinv (L := L) s₀ t.toNat) n := by
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  obtain ⟨hr1, -⟩ := period_span L.legal
  unfold landingBaseAlphabet chartAlphabet alphabet landingBaseGinv
  by_cases h : n < 0
  · rw [ite_eq_left h, ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_left (by omega)]
    refine coeff_mul_inv_congr (m := L.μ.period.toNat) (fun e he => ?_) (fun e _ => rfl) _
      (by omega)
    rw [Polynomial.coeff_coe, Polynomial.coeff_coe, landingBaseP_eq_neutral L s₀ hmix,
      Polynomial.coeff_add]
    have := coeff_returnedShift_lt L.M L.μ.period.toNat s₀ (landingR L) (n := e) (by omega)
    rw [Polynomial.coeff_coe] at this
    rw [this, add_zero]

/-- **`[u^0] L_b ≠ 0` on the chart's own listings.**  For a row `B₀ β` of the marked cut, the
constant coefficient of the left record of the wave-free ordinary chart is nonzero. -/
theorem ordinary_high_row_ne_zero {β : Fin (landingRows L).card}
    (hβ : listOf (landingRows L) (landingRows L).card β ∈ cutBp L.μ) :
    PowerSeries.constantCoeff (SkewRibbonRecognition.Comparison.leftRecord
      (landingBaseAlphabet L s.toNat t.toNat) L.μ.period.toNat s
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t.toNat) (landingRows L).card) β) ≠ 0 := by
  classical
  have hl := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨-, hY1, -, -⟩ := ordinary_slots hl hc hph hW
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hcard : (landingColsOrd L t.toNat).card = (landingRows L).card := by
    rw [landingColsOrd_eq hc hph hW, landingRows_eq L]
    exact (ordinary_native_counts hl hc hph hW).1.symm
  set ρ := listOf (landingRows L) (landingRows L).card with hρdef
  set κ := listOf (landingColsOrd L t.toNat) (landingRows L).card with hκdef
  have lρ : ρ = fun i => (landingRows L).orderEmbOfFin rfl i := by
    rw [hρdef]; unfold listOf; rw [dite_eq_left rfl]
  have lκ : κ = fun i => (landingColsOrd L t.toNat).orderEmbOfFin hcard i := by
    rw [hκdef]; unfold listOf; rw [dite_eq_left hcard]
  have hρi : Function.Injective ρ := by rw [lρ]; exact (Finset.orderEmbOfFin _ _).injective
  have hκi : Function.Injective κ := by rw [lκ]; exact (Finset.orderEmbOfFin _ _).injective
  have hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, ρ i = y := fun y => by
    rw [← landingRows_eq L, lρ]
    constructor
    · intro hy
      have : y ∈ Set.range ((landingRows L).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hy
      exact this
    · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem _ _ i
  have hκ : ∀ y, y ∈ nativeCols L.μ t ↔ ∃ j, κ j = y := fun y => by
    rw [← landingColsOrd_eq hc hph hW, lκ]
    constructor
    · intro hy
      have : y ∈ Set.range ((landingColsOrd L t.toNat).orderEmbOfFin hcard) := by
        rw [Finset.range_orderEmbOfFin]; exact hy
      exact this
    · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem _ _ i
  have hρr : ∀ i, ρ i < L.μ.period := fun i =>
    (Finset.mem_filter.1 ((hρ (ρ i)).2 ⟨i, rfl⟩)).2
  have hρ1 : ∀ i, 1 ≤ ρ i := fun i =>
    ((mem_betaX_iff_Xw hJ _).1 (Finset.mem_filter.1 ((hρ (ρ i)).2 ⟨i, rfl⟩)).1).1
  have hκ0 : ∀ j, 0 ≤ κ j := fun j =>
    ((mem_betaY_iff_Yw hJ _).1 (Finset.mem_filter.1 (Finset.mem_of_mem_erase
      ((hκ (κ j)).2 ⟨j, rfl⟩))).1).1
  have htY : ((t.toNat : ℕ) : ℤ) ∈ betaY L.μ.E := by
    rw [Int.toNat_of_nonneg ht0]; exact (mem_betaY_iff_Yw hJ t).2 ⟨ht0, by omega, hY1⟩
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  have hrr : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := hrz
  -- the determinants of the chart letters
  have hdet : ∀ (ρ' : Fin (landingRows L).card → ℤ) {R : Finset ℤ}, Function.Injective ρ' →
      (∀ i, ρ' i < L.μ.period) → (∀ y, y ∈ R ↔ ∃ i, ρ' i = y) →
      (∀ θ, ((nativeCols L.μ t).filter (θ ≤ ·)).card ≤ (R.filter (θ ≤ ·)).card) →
      (Matrix.of fun i j => landingBaseAlphabet L s.toNat t.toNat (ρ' i - κ j)).det ≠ 0 := by
    intro ρ' R hinj hr hR hcnt
    have := neutral_jt_det_ne_zero (L := L) hrr (t := t.toNat) htY (by omega) s.toNat hmix ρ' κ
      (fun i => by have := hr i; omega) hκ0 hinj hκi hR hκ hcnt
    have hm : (Matrix.of fun i j => landingBaseAlphabet L s.toNat t.toNat (ρ' i - κ j)) =
        Matrix.of fun i j => alphabet ((landingNeutralP L : PowerSeries
          (CoordField (LandingCoords L))) * landingBaseGinv (L := L) s.toNat t.toNat)
          (ρ' i - κ j) := by
      ext i j
      exact landingBaseAlphabet_eq_neutral_low (t := t) hc s.toNat
        (by have := hr i; have := hκ0 j; omega)
    rw [hm]; exact this
  refine coeff_zero_leftRecord_ne_zero _ _ _ _ _ _ (hdet ρ hρi hρr hρ
    (ordinary_native_counts hl hc hph hW).2) ?_
  have hβ' : ρ β ∈ cutBp L.μ := hβ
  have hsX : s ∉ betaX L.μ.E := fun hm => by
    have := ((mem_betaX_iff_Xw hJ s).1 hm).2.2
    obtain ⟨hX1, -, -, -⟩ := ordinary_slots hl hc hph hW
    omega
  have hsρ : ∀ i, ρ i ≠ s := fun i h => hsX (by
    have := (Finset.mem_filter.1 ((hρ (ρ i)).2 ⟨i, rfl⟩)).1; rw [h] at this; exact this)
  have hinj : Function.Injective (Function.update ρ β s) := by
    intro i j hij
    by_cases hi : i = β <;> by_cases hj : j = β
    · rw [hi, hj]
    · rw [hi, Function.update_self, Function.update_of_ne hj] at hij
      exact absurd hij.symm (hsρ j)
    · rw [hj, Function.update_self, Function.update_of_ne hi] at hij
      exact absurd hij (hsρ i)
    · rw [Function.update_of_ne hi, Function.update_of_ne hj] at hij; exact hρi hij
  refine hdet _ hinj (R := insert s ((nativeRows L.μ).erase (ρ β))) ?_ ?_
    (ordinary_swap_counts_full hl hc hph hW hβ').2
  · intro i
    by_cases hi : i = β
    · subst hi; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hi]; exact hρr i
  · intro y
    rw [Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨hy, hyN⟩)
      · exact ⟨β, Function.update_self ..⟩
      · obtain ⟨i, rfl⟩ := (hρ y).1 hyN
        refine ⟨i, ?_⟩
        rw [Function.update_of_ne]
        rintro rfl; exact hy rfl
    · rintro ⟨i, rfl⟩
      by_cases hi : i = β
      · subst hi; rw [Function.update_self]; exact Or.inl rfl
      · rw [Function.update_of_ne hi]
        exact Or.inr ⟨fun h => hi (hρi h), (hρ _).2 ⟨i, rfl⟩⟩

end Hsupp

end SkewRibbonRecognition
