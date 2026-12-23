-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBNatLists.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBNatLists.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBNatLists.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBLists

/-!
# `natListFacts` for a case-(b) landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-flags`, `ph:finite-block` for a
landing whose finer mark is of case `(b)`.  Source: `landingColsOrd_eq`, `card_landingColsOrd`,
`landing_hlo` and `natListFacts` of `Comparison/LandingFirstRespLists.lean`.  Their proofs read the
case only through the native counts; in case `(b)` the erased column of the square system is the
phase `s` (`caseB_native_counts`), so the column listing is `natCols L s` and the facts are those of
`NatListFacts L s s`.

* `caseB_landingColsOrd_eq`: `landingColsOrd L s = nativeCols L.μ s`.
* `caseB_card_landingColsOrd`, `caseB_landing_hlo`.
* `natListFactsB`: `NatListFacts L s s`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

section ListsB2

variable {L : LandingData} {s t : ℕ}

theorem caseB_landingColsOrd_eq : landingColsOrd L s = nativeCols L.μ (s : ℤ) := by
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hY := mem_betaY_iff_Yw hJ
  ext y
  simp only [landingColsOrd, nativeCols, SkewGluing.FoldSupplied.mixColSet,
    SkewGluing.FoldSupplied.nativeColSet, Finset.mem_image, Finset.mem_erase, Finset.mem_filter,
    Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro ⟨k, ⟨hkt, rfl | ⟨hk, hk1, hA⟩⟩, rfl⟩
    · exact ⟨by omega, (hY 0).mpr ⟨le_rfl, by omega, Yw_zero _⟩, by omega⟩
    · exact ⟨by omega, (mem_betaY_iff_wordA hJ (by omega) (by omega)).mpr hA, by omega⟩
  · rintro ⟨hyt, hy, hyr⟩
    have hy0 := ((hY y).mp hy).1
    refine ⟨y.toNat, ⟨by omega, ?_⟩, by omega⟩
    rcases hy0.lt_or_eq with h | h
    · refine Or.inr ⟨by omega, by omega, ?_⟩
      have := (mem_betaY_iff_wordA hJ (k := y) (by omega) (by omega)).mp hy
      rwa [Int.toNat_of_nonneg (by omega)]
    · exact Or.inl (by omega)

variable (hc : L.μ.case = .b) (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hW : L.μ.W.Nonempty)
include hc hph hW

theorem caseB_card_landingColsOrd : (landingColsOrd L s).card = (landingRows L).card := by
  rw [caseB_landingColsOrd_eq, landingRows_eq L]
  exact (caseB_native_counts L.legal hc hph hW).1

theorem caseB_landing_hlo (hcard : (landingColsOrd L s).card = (landingRows L).card)
    (b : Fin (landingRows L).card) :
    listOf (landingRows L) (landingRows L).card b ≤ L.μ.width ↔
      listOf (landingColsOrd L s) (landingRows L).card b ≤ L.μ.width := by
  obtain ⟨h1, h2⟩ := caseB_native_counts L.legal hc hph hW
  have hcols : nativeColsB L.μ (s : ℤ) = nativeCols L.μ (s : ℤ) := rfl
  rw [hcols, ← caseB_landingColsOrd_eq, ← landingRows_eq L] at h1 h2
  rw [listOf_le_iff _ _ rfl, listOf_le_iff _ _ hcard]
  have e1 := Finset.card_filter_add_card_filter_not (s := landingRows L)
    (fun y => y ≤ (L.μ.width : ℤ))
  have e2 := Finset.card_filter_add_card_filter_not (s := landingColsOrd L s)
    (fun y => y ≤ (L.μ.width : ℤ))
  have f1 : (landingRows L).filter (fun y => ¬ y ≤ (L.μ.width : ℤ))
      = (landingRows L).filter (fun y => (L.μ.width : ℤ) + 1 ≤ y) :=
    Finset.filter_congr fun y _ => by omega
  have f2 : (landingColsOrd L s).filter (fun y => ¬ y ≤ (L.μ.width : ℤ))
      = (landingColsOrd L s).filter (fun y => (L.μ.width : ℤ) + 1 ≤ y) :=
    Finset.filter_congr fun y _ => by omega
  rw [f1] at e1
  rw [f2] at e2
  have : ((landingColsOrd L s).filter (· ≤ (L.μ.width : ℤ))).card
      = ((landingRows L).filter (· ≤ (L.μ.width : ℤ))).card := by omega
  rw [this]

theorem natListFactsB : NatListFacts L s s := by
  have hcard := caseB_card_landingColsOrd hc hph hW
  have hRc : ((SkewGluing.FoldSupplied.mixRowSet L.μ.E L.μ.period.toNat).image
      (Nat.cast : ℕ → ℤ)).card = (landingRows L).card := rfl
  have hCc : ((SkewGluing.FoldSupplied.mixColSet L.μ.E L.μ.period.toNat s).image
      (Nat.cast : ℕ → ℤ)).card = (landingRows L).card := hcard
  refine ⟨natListOf_cast _ _ hRc, natListOf_cast _ _ hCc, natListOf_injective _ _ hRc,
    natListOf_injective _ _ hCc, fun y => ?_, fun y => ?_,
    natListOf_mem_iff _ _ hRc, natListOf_mem_iff _ _ hCc, fun b => ?_⟩
  · rw [← landingRows_eq L]
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨i, hi⟩ := (natListOf_mem_iff _ _ hRc x).mp hx
      exact ⟨i, by rw [natRows, hi]⟩
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨_, (natListOf_mem_iff _ _ hRc _).mpr ⟨i, rfl⟩, rfl⟩
  · rw [← caseB_landingColsOrd_eq]
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨i, hi⟩ := (natListOf_mem_iff _ _ hCc x).mp hx
      exact ⟨i, by rw [natCols, hi]⟩
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨_, (natListOf_mem_iff _ _ hCc _).mpr ⟨i, rfl⟩, rfl⟩
  · have h := caseB_landing_hlo hc hph hW hcard b
    have e1 : listOf (landingRows L) (landingRows L).card b = ((natRows L b : ℕ) : ℤ) :=
      (natListOf_cast _ _ hRc b).symm
    have e2 : listOf (landingColsOrd L s) (landingRows L).card b = ((natCols L s b : ℕ) : ℤ) :=
      (natListOf_cast _ _ hCc b).symm
    rw [e1, e2] at h
    exact_mod_cast h

end ListsB2

end SkewRibbonRecognition.Comparison
