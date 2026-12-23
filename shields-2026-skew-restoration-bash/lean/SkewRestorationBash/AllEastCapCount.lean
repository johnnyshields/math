/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedCalibratedPositiveBirth
import SkewRestorationBash.AllEastProductCutoff
import SkewRestorationBash.BirthCount

/-!
# The mate's minus cap count is at most the source's forward count

For an all-east source with forward starts `A ++ (cs :: T₂)` and turned starts `reflect_cs A ++ T₁`
(`A` the `n` earlier starts below the terminal start `cs`, all other starts at or above `cs`), a mate
of the same cell function whose turned reading has `n + 1` starts at or below a degree `d < cs`
would have an original product coefficient of pole order `n + 1` at a degree below `cs`, while the
source product has pole order at most `n` there.  So the mate's turned reading has at most `n`
starts before `cs`: with the starts at `cs` itself, at most `n + 1` in the cap window.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewAreaInduction SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

private theorem birth_minimum_of_split {xs ys : List ℤ} {k d : ℕ}
    (hx : MixedBirthStartsStrict xs) (hy : MixedBirthStartsStrict ys)
    {i j : ℕ} (hi : i ≤ xs.length) (hj : j ≤ ys.length) (hij : i + j = k)
    (hdeg : mixedBirthAt xs i + mixedBirthAt ys j ≤ (d : ℤ)) :
    ∃ T ≤ d, MixedBirthMinimum xs ys k T := by
  let S := ((Finset.Iic xs.length) ×ˢ (Finset.Iic ys.length)).filter (fun z => z.1 + z.2 = k)
  let deg (z : ℕ × ℕ) := mixedBirthAt xs z.1 + mixedBirthAt ys z.2
  have hS : (i, j) ∈ S := by simp [S, hi, hj, hij]
  let m := (S.image deg).min' ⟨deg (i, j), Finset.mem_image_of_mem _ hS⟩
  have hm : m ∈ S.image deg := Finset.min'_mem _ _
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hm
  have hz' : z.1 ≤ xs.length ∧ z.2 ≤ ys.length ∧ z.1 + z.2 = k := by
    simpa only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, and_assoc] using hz
  have hnonneg (zs : List ℤ) (hs : MixedBirthStartsStrict zs) {a : ℕ} (ha : a ≤ zs.length) :
      0 ≤ mixedBirthAt zs a := by
    by_cases h : a = 0
    · simp [h, mixedBirthAt]
    · exact (hs (Nat.pos_of_ne_zero h) ha).le
  have hd₁ := hnonneg xs hx hz'.1
  have hd₂ := hnonneg ys hy hz'.2.1
  have hm0 : 0 ≤ m := by rw [← he]; dsimp [deg]; omega
  have hmd : m ≤ (d : ℤ) :=
    (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hS)).trans hdeg
  refine ⟨m.toNat, by omega, ⟨?_, ?_⟩⟩
  · exact ⟨z.1, z.2, hz'.1, hz'.2.1, hz'.2.2, by
      rw [Int.toNat_of_nonneg hm0, ← he]⟩
  · intro a b ha hb hab
    have hmb : (a, b) ∈ S := by simp [S, ha, hb, hab]
    rw [Int.toNat_of_nonneg hm0]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmb)

/-- **The mate cannot have more than `n` turned starts below a degree under the terminal start.** -/
theorem all_east_mate_turned_count_le {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D} (c : SelectedCoordinate D hD)
    {F H : SkewGluing.Diagram} (hF : SkewGluing.IsConnectedSkew F)
    (hH : SkewGluing.IsConnectedSkew H) (hwhole : SkewGluing.cellSchur F = SkewGluing.cellSchur H)
    {cs : ℤ} {A T₁ T₂ : List ℤ} (hA : A.Pairwise (· ≤ ·))
    (hT₁ : ∀ a ∈ T₁, cs ≤ a) (hT₂ : ∀ a ∈ T₂, cs ≤ a)
    (hMinus : selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (SkewGluing.cellProfile (SkewGluing.rotate F)).2) =
        mixedBirthReflect cs A ++ T₁)
    (hPlus : selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (SkewGluing.cellProfile F).2) = A ++ (cs :: T₂))
    {i d : ℕ}
    (hi : i ≤ (selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (SkewGluing.cellProfile (SkewGluing.rotate H)).2)).length)
    (hover : A.length < i)
    (hdeg : mixedBirthAt (selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (SkewGluing.cellProfile (SkewGluing.rotate H)).2)) i ≤
        (d : ℤ))
    (hbelow : (d : ℤ) < cs) (hdN : d < SkewGluing.span F) : False := by
  classical
  let cP (G : SkewGluing.Diagram) :=
    SkewRibbonPeriod.toCornerProfile (SkewGluing.cellProfile G).2
  let v := selectedCoframeValuation c
  have hSource (G : SkewGluing.Diagram) :
      MixedCoefficientOccurrenceCut (coframePoleOrder v) (cellPhysicalCoframe G)
        (selectedNativeBirthStarts (hD := hD) (cP G)) := by
    rw [selected_native_birth_starts_eq_sort]
    exact selected_physical_coframe_occurrence_cut c (cP G)
  have hMinus' := hSource (SkewGluing.rotate F)
  have hPlus' := hSource F
  rw [hMinus] at hMinus'
  rw [hPlus] at hPlus'
  obtain ⟨T, hTd, hT⟩ := birth_minimum_of_split (j := 0) (k := i + 0)
    (selected_native_birth_starts_strict (hD := hD) (cP (SkewGluing.rotate H)))
    (selected_native_birth_starts_strict (hD := hD) (cP H)) hi (Nat.zero_le _) rfl
    (by simpa [mixedBirthAt] using hdeg)
  have hT' : coframePoleOrder v
      ((cellPhysicalCoframe (SkewGluing.rotate H) * cellPhysicalCoframe H).coeff T) = i + 0 :=
    (selected_native_first_product_order c (cP (SkewGluing.rotate H)) (cP H) hT).2
  have hSource' := all_east_source_product_pole_cutoff (coframePoleOrder v)
    (coframe_pole_order_zero v) (coframe_pole_order_add v) (coframe_pole_order_mul v)
    _ _ hA hT₁ hT₂ hMinus' hPlus' (d := T) (by omega)
  rw [cell_coframe_product_band_of_cellSchur_eq hF hH hwhole (hTd.trans_lt hdN), hT'] at hSource'
  omega

/-- **The count form.**  The turned reading of the mate has at most `n = |A|` starts at or below
`cs - 1`, for a degree `cs - 1 < span F`. -/
theorem all_east_mate_turned_filter_le {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D} (c : SelectedCoordinate D hD)
    {F H : SkewGluing.Diagram} (hF : SkewGluing.IsConnectedSkew F)
    (hH : SkewGluing.IsConnectedSkew H) (hwhole : SkewGluing.cellSchur F = SkewGluing.cellSchur H)
    {cs : ℤ} {A T₁ T₂ : List ℤ} (hA : A.Pairwise (· ≤ ·))
    (hT₁ : ∀ a ∈ T₁, cs ≤ a) (hT₂ : ∀ a ∈ T₂, cs ≤ a)
    (hMinus : selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (SkewGluing.cellProfile (SkewGluing.rotate F)).2) =
        mixedBirthReflect cs A ++ T₁)
    (hPlus : selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (SkewGluing.cellProfile F).2) = A ++ (cs :: T₂))
    (hcs : 0 < cs) (hcsN : cs ≤ (SkewGluing.span F : ℤ)) :
    ((selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (SkewGluing.cellProfile (SkewGluing.rotate H)).2)).filter
        fun x => decide (x ≤ cs - 1)).length ≤ A.length := by
  classical
  by_contra hgt
  push Not at hgt
  set L := selectedNativeBirthStarts (hD := hD)
    (SkewRibbonPeriod.toCornerProfile (SkewGluing.cellProfile (SkewGluing.rotate H)).2) with hL
  have hlen : A.length + 1 ≤ L.length :=
    hgt.trans_le (List.length_filter_le _ _)
  have hat : mixedBirthAt L (A.length + 1) ≤ cs - 1 :=
    mixedBirthAt_le_of_count (selected_native_birth_starts_strict (hD := hD) _) (by omega) hlen
      hgt
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = cs - 1 := ⟨(cs - 1).toNat, by omega⟩
  exact all_east_mate_turned_count_le c hF hH hwhole hA hT₁ hT₂ hMinus hPlus hlen
    (Nat.lt_succ_self _) (by rw [hd]; exact hat) (by omega) (by omega)

end SkewRestorationBash
