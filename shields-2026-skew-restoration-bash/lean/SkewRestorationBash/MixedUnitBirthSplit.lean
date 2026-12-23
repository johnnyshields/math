/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonMixedBalancedGaps
import SkewRestorationBash.MixedUnitFirstOrder
import SkewRestorationBash.MixedCalibratedPositiveBirth
import SkewRestorationBash.BirthCount



/-!
# The product-birth contradiction for scalar units

The scalar-unit counterpart of `mixed_positive_excess_split_false` (`B = 0`).  The unit starts of a
diagram are those of the actual coherent coframe at the coherent unit valuation
(`coherent_physical_coframe_occurrence_cut`), whose homogeneous unit `h₀` is an independent
variable.  The coherent coframe is the image of the physical coframe under the faithful inclusion
`physicalEmbed`, so the physical band equality for equal wholes transports to the coherent product
(`coh_cell_coframe_product_band`).  The mate's first product order at a minimizing split is
`mixed_unit_first_product_order`, and the source's cutoff is `mixed_source_product_pole_cutoff` for
the windows of offset zero.

* `mixedUnitStarts`, `cohCellCoframe`: the unit inventory and the coherent coframe of a diagram.
* `mixed_unit_excess_split_false`: an excessive split below `p + w` is impossible.
* `mixed_unit_excess_false_of_counts`: the same from counts of unit starts below two bounds.

Sorry-free.
-/

namespace SkewRestorationBash

open CornerGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe SkewAreaInduction SkewCofactorIndependence

attribute [local instance] Classical.propDecidable

/-- The corner profile of the translation-normalized profile of a connected diagram. -/
noncomputable def cornerOfDiagram (G : SkewGluing.Diagram) :
    CornerGluing.Profile (SkewGluing.cellProfile G).1 :=
  SkewRibbonPeriod.toCornerProfile (SkewGluing.cellProfile G).2

/-- The sorted scalar-unit starts of the actual coherent coframe of a diagram. -/
noncomputable def mixedUnitStarts (G : SkewGluing.Diagram) : List ℤ :=
  (coframeBirthStartSet (actualBirthPlacement (cornerOfDiagram G))
    (coherentUnitBirthBlock (cornerOfDiagram G))).sort

/-- The coherent coframe of a diagram, with the unit `h₀` an independent variable. -/
noncomputable def cohCellCoframe (G : SkewGluing.Diagram) : Polynomial CohField :=
  coframe (profileBetaDiagram (SkewGluing.cellProfile G).2)

theorem cohCellCoframe_eq (G : SkewGluing.Diagram) :
    cohCellCoframe G = (cellPhysicalCoframe G).map physicalEmbed :=
  (physicalCoframe_map _).symm

/-- Whole equality gives the complete product of the two directed coherent coframes below the
span: the physical band equality transports through the faithful inclusion of the physical field
into the coherent one. -/
theorem coh_cell_coframe_product_band {F H : SkewGluing.Diagram}
    (hF : SkewGluing.IsConnectedSkew F) (hH : SkewGluing.IsConnectedSkew H)
    (hwhole : SkewGluing.cellSchur F = SkewGluing.cellSchur H) {k : ℕ}
    (hk : k < SkewGluing.span F) :
    (cohCellCoframe (SkewGluing.rotate F) * cohCellCoframe F).coeff k =
      (cohCellCoframe (SkewGluing.rotate H) * cohCellCoframe H).coeff k := by
  rw [cohCellCoframe_eq, cohCellCoframe_eq, cohCellCoframe_eq, cohCellCoframe_eq,
    ← Polynomial.map_mul, ← Polynomial.map_mul, Polynomial.coeff_map, Polynomial.coeff_map,
    cell_coframe_product_band_of_cellSchur_eq hF hH hwhole hk]

theorem mixed_unit_start_pos {n : ℕ} (P : CornerGluing.Profile n) :
    ∀ a ∈ (coframeBirthStartSet (actualBirthPlacement P) (coherentUnitBirthBlock P)).sort,
      0 < a := by
  intro a ha
  have hmem := (Finset.mem_sort _).mp ha
  simp only [coframeBirthStartSet, Finset.mem_image] at hmem
  obtain ⟨b, _, rfl⟩ := hmem
  exact_mod_cast colPos_pos (profileBetaDiagram
    (⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩ : SkewGluing.Profile n)) b.rev

theorem mixedUnitStarts_pos (G : SkewGluing.Diagram) : ∀ a ∈ mixedUnitStarts G, 1 ≤ a :=
  fun a ha => mixed_unit_start_pos _ a ha

/-- The scalar-unit starts are strictly increasing and positive. -/
theorem mixed_unit_starts_strict {n : ℕ} (P : CornerGluing.Profile n) :
    MixedBirthStartsStrict
      (coframeBirthStartSet (actualBirthPlacement P) (coherentUnitBirthBlock P)).sort := by
  set xs := (coframeBirthStartSet (actualBirthPlacement P) (coherentUnitBirthBlock P)).sort
    with hxs
  have hsorted : xs.SortedLT := Finset.sortedLT_sort _
  have hpos := mixed_unit_start_pos P
  intro i j hij hj
  cases j with
  | zero => omega
  | succ j =>
    have hjl : j < xs.length := by omega
    have hget : mixedBirthAt xs (j + 1) = xs[j] := by
      change xs.getD j 0 = _
      rw [List.getD_eq_getElem _ _ hjl]
    cases i with
    | zero =>
      rw [hget]
      exact hpos _ (List.getElem_mem hjl)
    | succ i =>
      have hil : i < xs.length := by omega
      have hget' : mixedBirthAt xs (i + 1) = xs[i] := by
        change xs.getD i 0 = _
        rw [List.getD_eq_getElem _ _ hil]
      rw [hget, hget']
      exact hsorted.pairwise.rel_get_of_lt (a := ⟨i, hil⟩) (b := ⟨j, hjl⟩) (by
        change i < j
        omega)

/-- The unit-start list of a diagram satisfies the source occurrence cutoff in the coherent
coframe at the unit valuation. -/
theorem mixed_unit_source_cut (G : SkewGluing.Diagram) :
    MixedCoefficientOccurrenceCut (coframePoleOrder coherentUnitValuation) (cohCellCoframe G)
      (mixedUnitStarts G) :=
  coherent_physical_coframe_occurrence_cut (cornerOfDiagram G)

-- TODO-COPIED: `mixed_birth_minimum_of_split` of `MixedCalibratedPositiveBirth.lean`, where it is
-- private.
private theorem unit_birth_minimum_of_split {xs ys : List ℤ} {k d : ℕ}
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

/-- **An excessive split of the scalar-unit starts of the mate is impossible below the cutoff
`p + w`.**  The unit counterpart of `mixed_positive_excess_split_false` at `B = 0`: the source
lists are the cap, private, reflected head and later segments of a `MixedSourceBirthWindows` of
offset zero, the mate's first coefficient of unit pole order `i + j` in the intact coherent product
is at most `d`, and the source's coherent product has pole order at most the cap and private
multiplicity below `p + w`. -/
theorem mixed_unit_excess_split_false {F H : SkewGluing.Diagram}
    (hF : SkewGluing.IsConnectedSkew F) (hH : SkewGluing.IsConnectedSkew H)
    (hwhole : SkewGluing.cellSchur F = SkewGluing.cellSchur H)
    {p w : ℤ} (W : MixedSourceBirthWindows p w 0) (hw : 0 ≤ w) (hp : w < p)
    (hMinus : mixedUnitStarts (SkewGluing.rotate F) = W.minus)
    (hPlus : mixedUnitStarts F = W.plus)
    {i j d : ℕ} (hi : i ≤ (mixedUnitStarts (SkewGluing.rotate H)).length)
    (hj : j ≤ (mixedUnitStarts H).length)
    (hover : W.capMinus.length + W.capPlus.length + W.privateMinus.length < i + j)
    (hdeg : mixedBirthAt (mixedUnitStarts (SkewGluing.rotate H)) i +
      mixedBirthAt (mixedUnitStarts H) j ≤ (d : ℤ))
    (hbelow : (d : ℤ) < p + w) (hdN : d < SkewGluing.span F) : False := by
  classical
  have hMinus' := mixed_unit_source_cut (SkewGluing.rotate F)
  have hPlus' := mixed_unit_source_cut F
  rw [hMinus] at hMinus'
  rw [hPlus] at hPlus'
  obtain ⟨T, hTd, hT⟩ := unit_birth_minimum_of_split
    (mixed_unit_starts_strict (cornerOfDiagram (SkewGluing.rotate H)))
    (mixed_unit_starts_strict (cornerOfDiagram H)) hi hj rfl hdeg
  have hT' : coframePoleOrder coherentUnitValuation
      ((cohCellCoframe (SkewGluing.rotate H) * cohCellCoframe H).coeff T) = i + j :=
    (mixed_unit_first_product_order (cornerOfDiagram (SkewGluing.rotate H))
      (cornerOfDiagram H) hT).2
  have hSource := mixed_source_product_pole_cutoff W hw hp (le_refl (0 : ℤ))
    (coframePoleOrder coherentUnitValuation) (coframe_pole_order_zero _)
    (coframe_pole_order_add _) (coframe_pole_order_mul _) _ _ hMinus' hPlus' (d := T)
    (by omega)
  rw [coh_cell_coframe_product_band hF hH hwhole (hTd.trans_lt hdN), hT'] at hSource
  omega

/-- **The excess split is impossible, from counts of unit starts.**  At least `i` unit starts of
the reflected reading of the mate at most `x`, at least `j` of the other at most `y`, with `i + j`
more than the source's cap and private multiplicity and `x + y` below the cutoff `p + w`. -/
theorem mixed_unit_excess_false_of_counts {F H : SkewGluing.Diagram}
    (hF : SkewGluing.IsConnectedSkew F) (hH : SkewGluing.IsConnectedSkew H)
    (hwhole : SkewGluing.cellSchur F = SkewGluing.cellSchur H)
    {p w : ℤ} (W : MixedSourceBirthWindows p w 0) (hw : 0 ≤ w) (hp : w < p)
    (hMinus : mixedUnitStarts (SkewGluing.rotate F) = W.minus)
    (hPlus : mixedUnitStarts F = W.plus) {i j x y : ℕ} (hi1 : 1 ≤ i)
    (hover : W.capMinus.length + W.capPlus.length + W.privateMinus.length < i + j)
    (hpm : i ≤ ((mixedUnitStarts (SkewGluing.rotate H)).filter
      (fun a => decide (a ≤ (x : ℤ)))).length)
    (hpp : j = 0 ∨ j ≤ ((mixedUnitStarts H).filter (fun a => decide (a ≤ (y : ℤ)))).length)
    (hxy : (x : ℤ) + y < p + w) (hdN : x + y < SkewGluing.span F) : False := by
  classical
  have hi : i ≤ (mixedUnitStarts (SkewGluing.rotate H)).length :=
    hpm.trans (List.length_filter_le _ _)
  have hxm : mixedBirthAt (mixedUnitStarts (SkewGluing.rotate H)) i ≤ (x : ℤ) :=
    mixedBirthAt_le_of_count (mixed_unit_starts_strict (cornerOfDiagram (SkewGluing.rotate H)))
      hi1 hi hpm
  have hym : j ≤ (mixedUnitStarts H).length ∧
      mixedBirthAt (mixedUnitStarts H) j ≤ (y : ℤ) := by
    rcases hpp with h0 | hc
    · subst h0
      exact ⟨Nat.zero_le _, by simp [mixedBirthAt]⟩
    · by_cases hj0 : j = 0
      · subst hj0
        exact ⟨Nat.zero_le _, by simp [mixedBirthAt]⟩
      · have hjl : j ≤ (mixedUnitStarts H).length := hc.trans (List.length_filter_le _ _)
        exact ⟨hjl, mixedBirthAt_le_of_count (mixed_unit_starts_strict (cornerOfDiagram H))
          (Nat.pos_of_ne_zero hj0) hjl hc⟩
  exact mixed_unit_excess_split_false hF hH hwhole W hw hp hMinus hPlus hi hym.1 hover
    (d := x + y) (by push_cast; exact add_le_add hxm hym.2) (by exact_mod_cast hxy) hdN

end SkewRestorationBash
