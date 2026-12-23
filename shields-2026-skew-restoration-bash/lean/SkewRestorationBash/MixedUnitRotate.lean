/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedUnitBirthSplit
import SkewRestorationBash.OrdinaryWindowGate

/-!
# Rotation reflects the scalar-unit starts

A scalar unit of a profile is a proper row `i` with `ξ_{i+1} = ζ_i`: the row is then isolated in
its interior block (`interior_empty_row_isolated`), so the actual unit blocks are exactly these
rows and their starts are the values `ζ_i`.  Rotation reverses the flag lists,
`ξ*_i = ξ_0 - ζ_{n-i}` and `ζ*_i = ξ_0 - ξ_{n-i}`, which sends the unit rows to the unit rows at
the reflected coordinates `ξ_0 - ζ_i`.

* `unit_start_set_eq`: the unit starts as the values `ζ_i` of the empty rows.
* `mixedUnitStarts_rotate`: the unit starts of the rotated diagram are the reflection about the
  span of those of the diagram.
* `unit_rotate_window_count`: for the span `M p + w`, the unit count of the rotated diagram in the
  first private window `[w + 1, p - 1]` is that of the diagram in the last window.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

attribute [local instance] Classical.propDecidable

theorem unit_start_set_eq {n : ℕ} (P : CornerGluing.Profile n) :
    coframeBirthStartSet (actualBirthPlacement P) (coherentUnitBirthBlock P) =
      (Finset.univ.filter fun i : Fin n => P.xi i.succ = P.zeta i.castSucc).image
        (fun i => P.zeta i.castSucc) := by
  have hstart (b : Fin n) : (((actualBirthPlacement P).start b : ℕ) : ℤ) =
      P.zeta b.rev.castSucc := by
    change ((P.zeta b.rev.castSucc - P.zeta (Fin.last n)).toNat : ℤ) = _
    rw [P.zeta_last, sub_zero, Int.toNat_of_nonneg (P.zeta_nonneg _)]
  ext x
  simp only [coframeBirthStartSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b.rev, hb.2, (hstart b).symm⟩
  · rintro ⟨i, hi, rfl⟩
    have hlast : interiorBlockLast P i = i :=
      interior_empty_row_isolated P i hi _
        ((mem_interiorBlockFiber P i _).mp (interiorBlockLast_mem P i))
    refine ⟨i.rev, ⟨?_, by rwa [Fin.rev_rev]⟩, ?_⟩
    · change (interiorBlockLast P i.rev.rev).rev = i.rev
      rw [Fin.rev_rev, hlast]
    · rw [hstart, Fin.rev_rev]

/-- Rotation reflects the unit starts about the span: the empty rows of the rotated profile are
the reversed empty rows, at the reflected coordinates. -/
theorem unit_start_set_rotate {n : ℕ} (P : CornerGluing.Profile n) :
    coframeBirthStartSet (actualBirthPlacement P.rotate) (coherentUnitBirthBlock P.rotate) =
      (coframeBirthStartSet (actualBirthPlacement P) (coherentUnitBirthBlock P)).image
        (fun x => P.xi 0 - x) := by
  rw [unit_start_set_eq, unit_start_set_eq, Finset.image_image]
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp,
    CornerGluing.Profile.xi_rotate, CornerGluing.Profile.zeta_rotate]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [Fin.rev_succ] at hj
    rw [Fin.rev_castSucc] at hj
    refine ⟨j.rev, by omega, ?_⟩
    rw [Fin.rev_castSucc]
    omega
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i.rev, ?_, ?_⟩
    · rw [Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev]
      omega
    · rw [Fin.rev_castSucc, Fin.rev_rev]
      omega

/-- A list of integers counted in a window of length `dd` starting at `a`. -/
def windowListCount (L : List ℤ) (a dd : ℕ) : ℕ :=
  (L.filter (fun x => decide ((a : ℤ) ≤ x ∧ x < (a : ℤ) + dd))).length

theorem window_count_reflect (L : List ℤ) (E : ℤ) (a dd b : ℕ)
    (hb : (b : ℤ) = E - a - dd + 1) :
    windowListCount (mixedBirthReflect E L) a dd = windowListCount L b dd := by
  unfold windowListCount mixedBirthReflect
  rw [List.filter_map, List.length_map, List.filter_reverse, List.length_reverse]
  congr 1
  apply List.filter_congr
  intro x _
  simp only [Function.comp, decide_eq_decide]
  omega

theorem unit_start_sort_rotate {n : ℕ} (P : CornerGluing.Profile n) :
    (coframeBirthStartSet (actualBirthPlacement P.rotate) (coherentUnitBirthBlock P.rotate)).sort =
      mixedBirthReflect (P.xi 0)
        (coframeBirthStartSet (actualBirthPlacement P) (coherentUnitBirthBlock P)).sort := by
  apply list_eq_of_mem_iff (Finset.sortedLT_sort _).pairwise
    (mixedBirthReflect_pairwise (Finset.sortedLT_sort _).pairwise)
  intro a
  rw [Finset.mem_sort, mem_mixedBirthReflect, Finset.mem_sort, unit_start_set_rotate]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro h
    exact ⟨P.xi 0 - a, h, by ring⟩

private theorem cell_profile_top {D : SkewGluing.Diagram} (hD : SkewGluing.IsConnectedSkew D) :
    (SkewGluing.cellProfile D).2.xi 0 = (SkewGluing.span D : ℤ) := by
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  have hs : SkewGluing.span D = SkewGluing.span (SkewGluing.cellProfile D).2.cells :=
    (congrArg SkewGluing.span hv).trans (SkewGluing.span_translate v)
  exact (SkewGluing.Profile.span_cells (SkewGluing.cellProfile D).2).symm.trans
    (congrArg (fun k : ℕ => (k : ℤ)) hs.symm)

/-- **Rotation reflects the scalar-unit starts of a diagram about its span.** -/
theorem mixedUnitStarts_rotate {G : SkewGluing.Diagram} (hG : SkewGluing.IsConnectedSkew G) :
    mixedUnitStarts (SkewGluing.rotate G) =
      mixedBirthReflect (SkewGluing.span G : ℤ) (mixedUnitStarts G) := by
  unfold mixedUnitStarts cornerOfDiagram
  rw [SkewGluing.cellProfile_rotate hG]
  have h := unit_start_sort_rotate
    (SkewRibbonPeriod.toCornerProfile (SkewGluing.cellProfile G).2)
  rw [← cell_profile_top hG]
  exact h

/-- **The last window of a reading is the first window of the reflected reading.**  With the span
`M p + w`, the unit starts of the rotated diagram in the first private window `[w + 1, p - 1]`
are the reflections of the unit starts of the diagram in the last window. -/
theorem unit_rotate_window_count {H : SkewGluing.Diagram} (hH : SkewGluing.IsConnectedSkew H)
    {M P w : ℕ} (hM : 1 ≤ M) (hwp : w < P) (hS : SkewGluing.span H = M * P + w) :
    windowListCount (mixedUnitStarts (SkewGluing.rotate H)) (w + 1 + 0 * P) (P - w - 1) =
      windowListCount (mixedUnitStarts H) (w + 1 + (M - 1) * P) (P - w - 1) := by
  rw [mixedUnitStarts_rotate hH]
  apply window_count_reflect
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  rw [hS]
  have h1 : ((P - w - 1 : ℕ) : ℤ) = (P : ℤ) - w - 1 := by omega
  push_cast [Nat.add_sub_cancel]
  rw [h1]
  ring

end SkewRestorationBash
