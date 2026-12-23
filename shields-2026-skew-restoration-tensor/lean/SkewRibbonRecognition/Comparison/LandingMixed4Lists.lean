-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixed4Lists.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixed4Lists.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixed4Lists.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingFirstRespLists

/-!
# The native lists of a mixed landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-flags` and `ph:finite-block`: the
increasing listings of the native rows and of the square baseline columns `C₀ ∪ {s}` of a mixed
finer have the same length and the same number of entries at most the width `v`.

* `mixed_tail_counts`: the native rows and columns have the same number of entries beyond `v`.
* `mixed_hlo`: the listings agree on the entries at most the width.
* `MixedListFacts`, `mixedListFacts`: the natural-number listings of the mixed landing in the form
  consumed by the keyed currents.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

section Lists

variable {L : LandingData} {s t : ℕ}

/-- The native rows and columns of a mixed finer have the same number of entries beyond the
width. -/
theorem mixed_tail_counts (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) :
    ((nativeCols L.μ (t : ℤ)).filter (fun y => (L.μ.width : ℤ) + 1 ≤ y)).card
      = ((nativeRows L.μ).filter (fun y => (L.μ.width : ℤ) + 1 ≤ y)).card := by
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hmid := legal_mid_card L.legal
  have hcols : (nativeCols L.μ (t : ℤ)).filter (fun y => (L.μ.width : ℤ) + 1 ≤ y)
      = (Finset.Ioo (L.μ.width : ℤ) L.μ.period).filter (fun i => Yw L.μ.E i = 1) := by
    ext y
    simp only [nativeCols, Finset.mem_filter, Finset.mem_erase, Finset.mem_Ioo,
      mem_betaY_iff_Yw hJ]
    omega
  have hrows : (nativeRows L.μ).filter (fun y => (L.μ.width : ℤ) + 1 ≤ y)
      = (Finset.Ioo (L.μ.width : ℤ) L.μ.period).filter (fun i => Xw L.μ.E i = 1) := by
    ext y
    simp only [nativeRows, Finset.mem_filter, Finset.mem_Ioo, mem_betaX_iff_Xw hJ]
    omega
  rw [hcols, hrows]
  exact_mod_cast hmid

/-- The square baseline column set has the size of the row set. -/
theorem card_landingColsMix (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) :
    (landingColsMix L s t).card = (landingRows L).card := by
  have h := landingColsMix_eq (L := L) hc hph
  simp only [Int.toNat_natCast] at h
  rw [h, landingRows_eq L]
  exact (native_counts L.legal hc hph).1

/-- **`hlo` at a mixed landing**: the increasing listings of the native rows and of the square
baseline columns have the same entries at most the width. -/
theorem mixed_hlo (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (b : Fin (landingRows L).card) :
    listOf (landingRows L) (landingRows L).card b ≤ L.μ.width ↔
      listOf (landingColsMix L s t) (landingRows L).card b ≤ L.μ.width := by
  have hcard := card_landingColsMix hc hph
  have h2 := mixed_tail_counts hc hph
  have h1 := (native_counts L.legal hc hph).1
  have hm := landingColsMix_eq (L := L) hc hph
  simp only [Int.toNat_natCast] at hm
  rw [← hm, ← landingRows_eq L] at h2 h1
  rw [listOf_le_iff _ _ rfl, listOf_le_iff _ _ hcard]
  have e1 := Finset.card_filter_add_card_filter_not (s := landingRows L)
    (fun y => y ≤ (L.μ.width : ℤ))
  have e2 := Finset.card_filter_add_card_filter_not (s := landingColsMix L s t)
    (fun y => y ≤ (L.μ.width : ℤ))
  have f1 : (landingRows L).filter (fun y => ¬ y ≤ (L.μ.width : ℤ))
      = (landingRows L).filter (fun y => (L.μ.width : ℤ) + 1 ≤ y) :=
    Finset.filter_congr fun y _ => by omega
  have f2 : (landingColsMix L s t).filter (fun y => ¬ y ≤ (L.μ.width : ℤ))
      = (landingColsMix L s t).filter (fun y => (L.μ.width : ℤ) + 1 ≤ y) :=
    Finset.filter_congr fun y _ => by omega
  rw [f1] at e1
  rw [f2] at e2
  have : ((landingColsMix L s t).filter (· ≤ (L.μ.width : ℤ))).card
      = ((landingRows L).filter (· ≤ (L.μ.width : ℤ))).card := by omega
  rw [this]

/-- The square baseline column listing of a mixed landing, in `ℕ`. -/
noncomputable def natColsMix (L : LandingData) (s t : ℕ) : Fin (landingRows L).card → ℕ :=
  natListOf (insert s (SkewGluing.FoldSupplied.mixColSet L.μ.E L.μ.period.toNat t))
    (landingRows L).card

/-- **The native lists of a mixed landing**, in the form consumed by the keyed currents. -/
structure MixedListFacts (L : LandingData) (s t : ℕ) : Prop where
  hB : ∀ b, ((natRows L b : ℕ) : ℤ) = listOf (landingRows L) (landingRows L).card b
  hC : ∀ c, ((natColsMix L s t c : ℕ) : ℤ) = listOf (landingColsMix L s t) (landingRows L).card c
  hBinj : Function.Injective (natRows L)
  hCinj : Function.Injective (natColsMix L s t)
  hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, ((natRows L i : ℕ) : ℤ) = y
  hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, ((natColsMix L s t j : ℕ) : ℤ) = y
  hlo : ∀ b, natRows L b ≤ L.μ.width ↔ natColsMix L s t b ≤ L.μ.width

theorem mixedListFacts (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) :
    MixedListFacts L s t := by
  have hcard := card_landingColsMix hc hph
  have hRc : ((SkewGluing.FoldSupplied.mixRowSet L.μ.E L.μ.period.toNat).image
      (Nat.cast : ℕ → ℤ)).card = (landingRows L).card := rfl
  have himg : (insert s (SkewGluing.FoldSupplied.mixColSet L.μ.E L.μ.period.toNat t)).image
      (Nat.cast : ℕ → ℤ) = landingColsMix L s t := by
    unfold landingColsMix landingColsOrd
    rw [Finset.image_insert]
  have hCc : ((insert s (SkewGluing.FoldSupplied.mixColSet L.μ.E L.μ.period.toNat t)).image
      (Nat.cast : ℕ → ℤ)).card = (landingRows L).card := by rw [himg]; exact hcard
  have hm := landingColsMix_eq (L := L) hc hph
  simp only [Int.toNat_natCast] at hm
  refine ⟨natListOf_cast _ _ hRc, ?_, natListOf_injective _ _ hRc,
    natListOf_injective _ _ hCc, fun y => ?_, fun y => ?_, fun b => ?_⟩
  · intro c
    rw [natColsMix, natListOf_cast _ _ hCc c, himg]
  · rw [← landingRows_eq L]
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨i, hi⟩ := (natListOf_mem_iff _ _ hRc x).mp hx
      exact ⟨i, by rw [natRows, hi]⟩
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨_, (natListOf_mem_iff _ _ hRc _).mpr ⟨i, rfl⟩, rfl⟩
  · rw [← hm, ← himg]
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨i, hi⟩ := (natListOf_mem_iff _ _ hCc x).mp hx
      exact ⟨i, by rw [natColsMix, hi]⟩
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨_, (natListOf_mem_iff _ _ hCc _).mpr ⟨i, rfl⟩, rfl⟩
  · have h := mixed_hlo hc hph b
    have e1 : listOf (landingRows L) (landingRows L).card b = ((natRows L b : ℕ) : ℤ) :=
      (natListOf_cast _ _ hRc b).symm
    have e2 : listOf (landingColsMix L s t) (landingRows L).card b
        = ((natColsMix L s t b : ℕ) : ℤ) := by
      rw [natColsMix, natListOf_cast _ _ hCc b, himg]
    rw [e1, e2] at h
    exact_mod_cast h

end Lists

end SkewRibbonRecognition.Comparison
