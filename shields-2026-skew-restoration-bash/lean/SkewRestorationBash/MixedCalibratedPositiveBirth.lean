/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedProductNative
import SkewRibbonPeriod.Aligned.CornerBridge

/-!
# The balanced positive mixed birth exclusion

At a fixed positive prime the true source surgery supplies positioned cap
and private lists.  Compare the source's upper cutoff with the attained first
coefficient in the original mate.  Scalar-unit homogenization is not used here.
-/

namespace SkewRestorationBash

open SkewAreaInduction
open SkewCornerDescent.Matrix

private theorem mixed_birth_minimum_of_split {xs ys : List ℤ} {k d : ℕ}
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

private noncomputable def originalPositiveStarts {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D} (F : SkewGluing.Diagram) : List ℤ :=
  selectedNativeBirthStarts (hD := hD) (SkewRibbonPeriod.toCornerProfile (SkewGluing.cellProfile F).2)

/-- An excessive split of actual mate starts is impossible below the source's mixed
cutoff. The two source list identities have to name the literal full original lists,
not just the two first-window lengths. The first attainable mate degree and the
absence of tied-field cancellation are derived from the actual native profiles. -/
theorem mixed_positive_excess_split_false {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D} (c : SelectedCoordinate D hD)
    {F H : SkewGluing.Diagram} (hF : SkewGluing.IsConnectedSkew F)
    (hH : SkewGluing.IsConnectedSkew H) (hwhole : SkewGluing.cellSchur F = SkewGluing.cellSchur H)
    {p w B : ℤ} (W : MixedSourceBirthWindows p w B) (hw : 0 ≤ w) (hp : w < p) (hB : 0 < B)
    (hMinus : originalPositiveStarts (hD := hD) (SkewGluing.rotate F) = W.minus)
    (hPlus : originalPositiveStarts (hD := hD) F = W.plus)
    {i j d : ℕ} (hi : i ≤ (originalPositiveStarts (hD := hD) (SkewGluing.rotate H)).length)
    (hj : j ≤ (originalPositiveStarts (hD := hD) H).length)
    (hover : W.capMinus.length + W.capPlus.length + W.privateMinus.length < i + j)
    (hdeg : mixedBirthAt (originalPositiveStarts (hD := hD) (SkewGluing.rotate H)) i +
      mixedBirthAt (originalPositiveStarts (hD := hD) H) j ≤ (d : ℤ))
    (hbelow : (d : ℤ) < p + w - B) (hdN : d < SkewGluing.span F) : False := by
  classical
  let cP (G : SkewGluing.Diagram) := SkewRibbonPeriod.toCornerProfile (SkewGluing.cellProfile G).2
  let v := selectedCoframeValuation c
  have hSource (G : SkewGluing.Diagram) :
      MixedCoefficientOccurrenceCut (coframePoleOrder v) (cellPhysicalCoframe G)
        (originalPositiveStarts (hD := hD) G) := by
    unfold originalPositiveStarts
    rw [selected_native_birth_starts_eq_sort]
    exact selected_physical_coframe_occurrence_cut c (cP G)
  have hMinus' := hSource (SkewGluing.rotate F)
  have hPlus' := hSource F
  rw [hMinus] at hMinus'
  rw [hPlus] at hPlus'
  obtain ⟨T, hTd, hT⟩ := mixed_birth_minimum_of_split
    (selected_native_birth_starts_strict (hD := hD) (cP (SkewGluing.rotate H)))
    (selected_native_birth_starts_strict (hD := hD) (cP H)) hi hj rfl hdeg
  have hT' : coframePoleOrder v
      ((cellPhysicalCoframe (SkewGluing.rotate H) * cellPhysicalCoframe H).coeff T) = i + j :=
    (selected_native_first_product_order c (cP (SkewGluing.rotate H)) (cP H) hT).2
  have hSource' := mixed_source_product_pole_cutoff W hw hp hB.le (coframePoleOrder v)
    (coframe_pole_order_zero v) (coframe_pole_order_add v) (coframe_pole_order_mul v)
    _ _ hMinus' hPlus' (d := T) (by omega)
  rw [cell_coframe_product_band_of_cellSchur_eq hF hH hwhole (hTd.trans_lt hdN), hT'] at hSource'
  omega

end SkewRestorationBash
