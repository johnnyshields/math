-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingFirstRespLists.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingFirstRespLists.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingFirstRespLists.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingFirstRespShape
import SkewRibbonRecognition.Comparison.OrdinaryPoint
import SkewRibbonRecognition.Comparison.OrdinaryFlags
import SkewRibbonRecognition.Cofaces.LandingSupport
import SkewRibbonRecognition.Cofaces.OrdinaryBlocks
import SkewRibbonRecognition.Comparison.MixedFlags

/-!
# The native lists of an ordinary landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-flags` and
`ph:finite-block`: the increasing listings `listOf` of the native rows and columns of an ordinary
finer have the same length, the columns are the native columns, and the row and column listings
have the same number of entries at most the width `v` (the hypothesis `hlo` of
`ordinary_list_flags` and `landing_finite_block`).

* `landingColsOrd_eq`: the ordinary column set is `nativeCols`.
* `card_landingColsOrd`: its size is that of the rows.
* `listOf_le_iff`: an increasing listing is `≤ v` exactly on an initial segment.
* `landing_hlo`: the lists agree on the entries at most the width.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

section Lists

variable {L : LandingData} {s t : ℕ}

theorem landingColsOrd_eq (hc : L.μ.case = .a) (hph : L.μ.HasPhases s t) :
    landingColsOrd L t = nativeCols L.μ (t : ℤ) := by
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

/-- An increasing listing is at most `v` exactly on an initial segment. -/
theorem listOf_le_iff (S : Finset ℤ) (k : ℕ) (h : S.card = k) (v : ℤ) (i : Fin k) :
    listOf S k i ≤ v ↔ i.val < (S.filter (· ≤ v)).card := by
  classical
  have hl : listOf S k = fun i => S.orderEmbOfFin h i := by
    unfold listOf; rw [dite_eq_left h]
  rw [hl]
  set f := S.orderEmbOfFin h with hf
  have hcard : (S.filter (· ≤ v)).card = (Finset.univ.filter (fun j : Fin k => f j ≤ v)).card := by
    have : S.filter (· ≤ v) = (Finset.univ.filter (fun j : Fin k => f j ≤ v)).image f := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hy, hyv⟩
        have : y ∈ Set.range f := by rw [hf, Finset.range_orderEmbOfFin]; exact hy
        obtain ⟨j, rfl⟩ := this
        exact ⟨j, hyv, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem _ _ j, hj⟩
    rw [this, Finset.card_image_of_injective _ f.injective]
  rw [hcard]
  set T := Finset.univ.filter (fun j : Fin k => f j ≤ v) with hT
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ T := fun j hj => by
      rw [hT, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (f.monotone (Finset.mem_Iic.mp hj)).trans hi⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro hi
    by_contra hn
    have hsub : T ⊆ Finset.Iio i := fun j hj => by
      rw [hT, Finset.mem_filter] at hj
      rw [Finset.mem_Iio]
      by_contra hji
      exact hn ((f.monotone (not_lt.mp hji)).trans hj.2)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

theorem phase_mem_betaY (hc : L.μ.case = .a) (hph : L.μ.HasPhases s t) :
    (t : ℤ) ∈ betaY L.μ.E := by
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  rcases hph with ⟨-, -, ht⟩ | ⟨hW, hph'⟩
  · rw [mem_betaY_iff_Yw hJ]
    have : (t : ℤ) = 0 := by exact_mod_cast ht
    rw [this]
    exact ⟨le_rfl, by have := span_pos hJ; omega, Yw_zero _⟩
  · obtain ⟨-, -, -, ht⟩ := ordinary_phases L.legal hc hph' hW
    obtain ⟨-, hY, -, -⟩ := ordinary_slots L.legal hc hph' hW
    rw [mem_betaY_iff_Yw hJ]
    have hnar := L.legal.2.2.1
    unfold MarkedInner.IsNarrow at hnar
    obtain ⟨-, -, ht0, -⟩ := hasPhases_bounds (Or.inr ⟨hW, hph'⟩ : L.μ.HasPhases _ _)
    exact ⟨ht0, by omega, hY⟩

/-- **The native counts of an ordinary landing.**  The native rows and columns have the same size,
and the same number of entries beyond the width. -/
theorem landing_native_counts (hc : L.μ.case = .a) (hph : L.μ.HasPhases s t) :
    (nativeCols L.μ (t : ℤ)).card = (nativeRows L.μ).card ∧
      ((nativeCols L.μ (t : ℤ)).filter (fun y => (L.μ.width : ℤ) + 1 ≤ y)).card
        = ((nativeRows L.μ).filter (fun y => (L.μ.width : ℤ) + 1 ≤ y)).card := by
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hv1, hq, -⟩ := mixed_heights L.legal
  obtain ⟨-, hsv, ht0, htv⟩ := hasPhases_bounds hph
  have hcnt := ordinary_counts hJ hr1 (by omega) hq (phase_mem_betaY hc hph) (by omega)
  refine ⟨hcnt.1, ?_⟩
  have htail := tail_count hJ (r := L.μ.period) (θ := (L.μ.width : ℤ) + 1) (by omega) (by omega)
    (by omega)
  rw [show (L.μ.width : ℤ) + 1 - 1 = L.μ.width by ring, hv1, hq, sub_self] at htail
  have hX : ((nativeRows L.μ).filter (fun y => (L.μ.width : ℤ) + 1 ≤ y)).card
      = ((((betaX L.μ.E).filter (· < L.μ.period)).filter (fun x => (L.μ.width : ℤ) + 1 ≤ x))).card :=
    rfl
  have hY : ((nativeCols L.μ (t : ℤ)).filter (fun y => (L.μ.width : ℤ) + 1 ≤ y))
      = (((betaY L.μ.E).filter (· < L.μ.period)).filter (fun x => (L.μ.width : ℤ) + 1 ≤ x)) := by
    ext y
    simp only [nativeCols, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨-, h⟩, h2⟩; exact ⟨h, h2⟩
    · rintro ⟨h, h2⟩; exact ⟨⟨by omega, h⟩, h2⟩
  rw [hY, hX]
  omega

/-- **`hlo` at an ordinary landing**: the increasing listings of the native rows and columns have
the same entries at most the width. -/
theorem landing_hlo (hc : L.μ.case = .a) (hph : L.μ.HasPhases s t)
    (hcard : (landingColsOrd L t).card = (landingRows L).card) (b : Fin (landingRows L).card) :
    listOf (landingRows L) (landingRows L).card b ≤ L.μ.width ↔
      listOf (landingColsOrd L t) (landingRows L).card b ≤ L.μ.width := by
  obtain ⟨h1, h2⟩ := landing_native_counts hc hph
  rw [← landingColsOrd_eq hc hph, ← landingRows_eq L] at h1 h2
  rw [listOf_le_iff _ _ rfl, listOf_le_iff _ _ hcard]
  have e1 := Finset.card_filter_add_card_filter_not (s := landingRows L)
    (fun y => y ≤ (L.μ.width : ℤ))
  have e2 := Finset.card_filter_add_card_filter_not (s := landingColsOrd L t)
    (fun y => y ≤ (L.μ.width : ℤ))
  have f1 : (landingRows L).filter (fun y => ¬ y ≤ (L.μ.width : ℤ))
      = (landingRows L).filter (fun y => (L.μ.width : ℤ) + 1 ≤ y) :=
    Finset.filter_congr fun y _ => by omega
  have f2 : (landingColsOrd L t).filter (fun y => ¬ y ≤ (L.μ.width : ℤ))
      = (landingColsOrd L t).filter (fun y => (L.μ.width : ℤ) + 1 ≤ y) :=
    Finset.filter_congr fun y _ => by omega
  rw [f1] at e1
  rw [f2] at e2
  have : ((landingColsOrd L t).filter (· ≤ (L.μ.width : ℤ))).card
      = ((landingRows L).filter (· ≤ (L.μ.width : ℤ))).card := by omega
  rw [this]

/-! ### The natural-number listings -/

/-- The increasing listing in `ℕ` of a finite set of naturals whose integer image has `k`
elements. -/
noncomputable def natListOf (S : Finset ℕ) (k : ℕ) : Fin k → ℕ :=
  fun i => (listOf (S.image (Nat.cast : ℕ → ℤ)) k i).toNat

theorem natListOf_cast (S : Finset ℕ) (k : ℕ) (h : (S.image (Nat.cast : ℕ → ℤ)).card = k)
    (i : Fin k) : ((natListOf S k i : ℕ) : ℤ) = listOf (S.image (Nat.cast : ℕ → ℤ)) k i := by
  have hl : listOf (S.image (Nat.cast : ℕ → ℤ)) k i
      = (S.image (Nat.cast : ℕ → ℤ)).orderEmbOfFin h i := by
    unfold listOf; rw [dif_pos h]
  have hm := Finset.orderEmbOfFin_mem (S.image (Nat.cast : ℕ → ℤ)) h i
  rw [← hl] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hm
  rw [natListOf, ← hx]
  simp

theorem natListOf_injective (S : Finset ℕ) (k : ℕ) (h : (S.image (Nat.cast : ℕ → ℤ)).card = k) :
    Function.Injective (natListOf S k) := fun a b hab => by
  have := congrArg (fun n : ℕ => (n : ℤ)) hab
  simp only [natListOf_cast S k h] at this
  have hl : listOf (S.image (Nat.cast : ℕ → ℤ)) k
      = fun i => (S.image (Nat.cast : ℕ → ℤ)).orderEmbOfFin h i := by
    unfold listOf; rw [dif_pos h]
  rw [hl] at this
  exact (Finset.orderEmbOfFin _ h).injective this

theorem natListOf_mem_iff (S : Finset ℕ) (k : ℕ) (h : (S.image (Nat.cast : ℕ → ℤ)).card = k)
    (x : ℕ) : x ∈ S ↔ ∃ i, natListOf S k i = x := by
  have hl : listOf (S.image (Nat.cast : ℕ → ℤ)) k
      = fun i => (S.image (Nat.cast : ℕ → ℤ)).orderEmbOfFin h i := by
    unfold listOf; rw [dif_pos h]
  constructor
  · intro hx
    have : (x : ℤ) ∈ Set.range ((S.image (Nat.cast : ℕ → ℤ)).orderEmbOfFin h) := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := this
    refine ⟨i, ?_⟩
    have := natListOf_cast S k h i
    rw [hl] at this
    exact_mod_cast this.trans hi
  · rintro ⟨i, rfl⟩
    have hm := Finset.orderEmbOfFin_mem (S.image (Nat.cast : ℕ → ℤ)) h i
    obtain ⟨y, hy, hyi⟩ := Finset.mem_image.mp hm
    have := natListOf_cast S k h i
    rw [hl] at this
    have : y = natListOf S k i := by exact_mod_cast hyi.trans this.symm
    rwa [← this]

/-- The native row listing of the landing, in `ℕ`. -/
noncomputable def natRows (L : LandingData) : Fin (landingRows L).card → ℕ :=
  natListOf (SkewGluing.FoldSupplied.mixRowSet L.μ.E L.μ.period.toNat) (landingRows L).card

/-- The ordinary native column listing of the landing, in `ℕ`. -/
noncomputable def natCols (L : LandingData) (t : ℕ) : Fin (landingRows L).card → ℕ :=
  natListOf (SkewGluing.FoldSupplied.mixColSet L.μ.E L.μ.period.toNat t) (landingRows L).card

theorem card_landingColsOrd (hc : L.μ.case = .a) (hph : L.μ.HasPhases s t) :
    (landingColsOrd L t).card = (landingRows L).card := by
  rw [landingColsOrd_eq hc hph, landingRows_eq L]
  exact (landing_native_counts hc hph).1

/-- **The native lists of an ordinary landing**, in the form consumed by `landing_finite_block`. -/
structure NatListFacts (L : LandingData) (s t : ℕ) : Prop where
  hB : ∀ b, ((natRows L b : ℕ) : ℤ) = listOf (landingRows L) (landingRows L).card b
  hC : ∀ c, ((natCols L t c : ℕ) : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c
  hBinj : Function.Injective (natRows L)
  hCinj : Function.Injective (natCols L t)
  hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, ((natRows L i : ℕ) : ℤ) = y
  hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, ((natCols L t j : ℕ) : ℤ) = y
  hBset : ∀ x, x ∈ SkewGluing.FoldSupplied.mixRowSet L.μ.E L.μ.period.toNat ↔
    ∃ b, natRows L b = x
  hCset : ∀ y, y ∈ (SkewGluing.FoldSupplied.nativeColSet L.μ.E L.μ.period.toNat).erase t ↔
    ∃ c, natCols L t c = y
  hlo : ∀ b, natRows L b ≤ L.μ.width ↔ natCols L t b ≤ L.μ.width

theorem natListFacts (hc : L.μ.case = .a) (hph : L.μ.HasPhases s t) : NatListFacts L s t := by
  have hcard := card_landingColsOrd hc hph
  have hRc : ((SkewGluing.FoldSupplied.mixRowSet L.μ.E L.μ.period.toNat).image
      (Nat.cast : ℕ → ℤ)).card = (landingRows L).card := rfl
  have hCc : ((SkewGluing.FoldSupplied.mixColSet L.μ.E L.μ.period.toNat t).image
      (Nat.cast : ℕ → ℤ)).card = (landingRows L).card := hcard
  have mem_img : ∀ (S : Finset ℕ) (y : ℤ), y ∈ S.image (Nat.cast : ℕ → ℤ) ↔
      ∃ x ∈ S, (x : ℤ) = y := fun S y => Finset.mem_image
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
  · rw [← landingColsOrd_eq hc hph]
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨i, hi⟩ := (natListOf_mem_iff _ _ hCc x).mp hx
      exact ⟨i, by rw [natCols, hi]⟩
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨_, (natListOf_mem_iff _ _ hCc _).mpr ⟨i, rfl⟩, rfl⟩
  · have h := landing_hlo hc hph hcard b
    have e1 : listOf (landingRows L) (landingRows L).card b = ((natRows L b : ℕ) : ℤ) :=
      (natListOf_cast _ _ hRc b).symm
    have e2 : listOf (landingColsOrd L t) (landingRows L).card b = ((natCols L t b : ℕ) : ℤ) :=
      (natListOf_cast _ _ hCc b).symm
    rw [e1, e2] at h
    exact_mod_cast h

end Lists

end SkewRibbonRecognition.Comparison
