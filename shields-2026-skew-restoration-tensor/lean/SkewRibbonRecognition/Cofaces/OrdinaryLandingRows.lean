-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryLandingRows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryLandingRows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryLandingRows.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryHsupp
import SkewRibbonRecognition.Cofaces.OrdinaryResponseRows
import SkewRibbonRecognition.Cofaces.ResponseCoface

/-!
# The first response of an ordinary landing at a high mark row and at the protected row

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`: at a case-(a) finer with
phases `(s, t)`, the first response `F₁` of the actual chart (`landingF₁`) at an outside numerator
input `p` reads the extended row record at `p - δ`.

* `landingF₁_high_row_ne_zero`: at an available input `p = r + b + δ` over a mark row `b` of the
  marked cut, `F₁(P_p) = [u^0] L_b ≠ 0`.  The response is nonzero there.
* `landingF₁_protected_row`: at an available input `p = r + s + δ` the response is the constant
  `-1`, so it is independent of every outside coordinate (`outsideConstant_protected_row`).
* `rowSucc_mem_betaX`: the row `r + s` is a row of the finer.  A row reader that concluded
  `i - δ ∉ X_J` at every available `i` would therefore have to exclude the protected input
  `i = r + s + δ`, where the response gives no contradiction: the reader of the paper concerns
  the nonreturned rows `b ≠ s`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Finset

noncomputable local instance (priority := 2000) oreAlgLRows {ι : Type*} :
    Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra

section LandingRows

variable {L : LandingData} (hc : L.μ.case = .a) {s t : ℤ} (hph : L.μ.IsPhases s t)
  (hW : L.μ.W.Nonempty)
include hc hph hW

/-- The returned phase `s` is not a row of the finer. -/
theorem phase_s_notMem_betaX : s ∉ betaX L.μ.E := by
  have hl := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hX1, -, -, -⟩ := ordinary_slots hl hc hph hW
  intro hm
  have := ((mem_betaX_iff_Xw hJ s).1 hm).2.2
  omega

/-- The row `r + s` is a row of the finer. -/
theorem rowSucc_mem_betaX : L.μ.period + s ∈ betaX L.μ.E := by
  have hl := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hs1, hsv, -, -⟩ := ordinary_phases hl hc hph hW
  obtain ⟨-, -, hX1, -⟩ := ordinary_slots hl hc hph hW
  exact (mem_betaX_iff_Xw hJ _).2 ⟨by omega, by omega, hX1⟩

/-- **The response at the protected input is the constant `-1`.** -/
theorem landingF₁_protected_row {σ : Fin (landingRows L).card}
    (p : OutsideP L.μ.E L.μ.width) (hp : p.val = L.μ.period + s + L.δ) :
    landingF₁ L s.toNat t.toNat σ (.inl p) = -1 := by
  have hl := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hs1, hsv, -, -⟩ := ordinary_phases hl hc hph hW
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hsz : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  unfold landingF₁ firstResponse
  rw [ite_eq_right hmix]
  simp only [Sum.elim_inl, outsidePosP]
  have e : p.val = (L.μ.period.toNat : ℤ) + (s.toNat : ℤ) + L.δ := by rw [hp, hrz, hsz]
  rw [e]
  exact coeff_one_ordinaryFP_protected_row (landingBaseAlphabet L s.toNat t.toNat)
    L.μ.period.toNat (s.toNat : ℤ) L.δ (listOf (landingRows L) (landingRows L).card)
    (listOf (landingColsOrd L t.toNat) (landingRows L).card) (by omega) (by omega)

/-- The protected response is independent of every outside coordinate. -/
theorem outsideConstant_protected_row {σ : Fin (landingRows L).card}
    (p : OutsideP L.μ.E L.μ.width) (hp : p.val = L.μ.period + s + L.δ) :
    OutsideConstant L s.toNat t.toNat σ (.inl p) := by
  intro k
  rw [landingF₁_protected_row hc hph hW p hp]
  rcases k with k | k <;> simp [outsideDer]

/-- **The response at an available high mark input is nonzero.**  For a row `ρ β` of the marked
cut and an outside numerator `p = r + ρ β + δ`, the first response is `[u^0] L_{ρ β} ≠ 0`. -/
theorem landingF₁_high_row_ne_zero {σ : Fin (landingRows L).card}
    {β : Fin (landingRows L).card}
    (hβ : listOf (landingRows L) (landingRows L).card β ∈ cutBp L.μ)
    (p : OutsideP L.μ.E L.μ.width)
    (hp : p.val = L.μ.period + listOf (landingRows L) (landingRows L).card β + L.δ) :
    landingF₁ L s.toNat t.toNat σ (.inl p) ≠ 0 := by
  have hl := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hs1, hsv, -, -⟩ := ordinary_phases hl hc hph hW
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hsz : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  set ρ := listOf (landingRows L) (landingRows L).card with hρdef
  have lρ : ρ = fun i => (landingRows L).orderEmbOfFin rfl i := by
    rw [hρdef]; unfold listOf; rw [dite_eq_left rfl]
  have hρi : Function.Injective ρ := by rw [lρ]; exact (Finset.orderEmbOfFin _ _).injective
  have hmem : ρ β ∈ nativeRows L.μ := by
    rw [← landingRows_eq L, lρ]; exact Finset.orderEmbOfFin_mem _ _ β
  have hX : ρ β ∈ betaX L.μ.E := (Finset.mem_filter.1 hmem).1
  have hlt : ρ β < L.μ.period := (Finset.mem_filter.1 hmem).2
  have h1 : 1 ≤ ρ β := ((mem_betaX_iff_Xw hJ _).1 hX).1
  have hne : ρ β ≠ s := fun h => phase_s_notMem_betaX hc hph hW (h ▸ hX)
  unfold landingF₁ firstResponse
  rw [ite_eq_right hmix]
  simp only [Sum.elim_inl, outsidePosP]
  have e : p.val = (L.μ.period.toNat : ℤ) + ρ β + L.δ := by rw [hp, hrz]
  rw [e, coeff_one_ordinaryFP_high_row _ _ _ _ _ _ hρi β (by omega) (by omega)
    (by rw [hsz]; exact hne)]
  have := ordinary_high_row_ne_zero hc hph hW hβ
  rwa [hsz]

end LandingRows

end SkewRibbonRecognition
