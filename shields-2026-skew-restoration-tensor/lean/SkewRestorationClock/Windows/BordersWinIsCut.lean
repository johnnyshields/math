/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinIsCut.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Windows.BordersWinFreeForm
import SkewRestorationClock.Windows.BordersWinWeak
import SkewRestorationClock.Ribbon.WindowLink

/-!
# A cut of the proper board balances the flags

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "The cuts before `p` from each end hold in the parent."

`bal_of_isCut_profile`: if the proper padded inverse of a profile `P` has a cut at `t`
(`Operators.IsCut`), the proper flags of `P` balance at `t`: as many selected columns as selected
rows lie below `t`.  The increasing weak pairing of the selection (`exists_sorted_weak_pairing`)
maps the columns below `t` onto the rows below `t` (`Ribbon.balanced_of_isCut` and `c ≤ e c`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon Finset

theorem card_below_of_pairing {m t : ℕ} {C I : Finset (Fin (m + 1))} (e : C ≃ I)
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hbal : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < t → ((e c : Fin (m + 1)) : ℕ) < t) :
    (C.filter fun c => ((c : Fin (m + 1)) : ℕ) < t).card =
      (I.filter fun i => ((i : Fin (m + 1)) : ℕ) < t).card := by
  classical
  refine Finset.card_bij (fun c hc' => ((e ⟨c, (Finset.mem_filter.1 hc').1⟩ : I) :
      Fin (m + 1))) (fun c hc' => ?_) (fun c hc' d hd' h => ?_) (fun i hi => ?_)
  · exact Finset.mem_filter.2 ⟨(e _).2, hbal ⟨c, (Finset.mem_filter.1 hc').1⟩
      (Finset.mem_filter.1 hc').2⟩
  · have := e.injective (Subtype.ext h)
    exact congrArg Subtype.val this
  · have hi' := Finset.mem_filter.1 hi
    refine ⟨((e.symm ⟨i, hi'.1⟩ : C) : Fin (m + 1)), ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨(e.symm _).2, ?_⟩
      have h1 := hweak (e.symm ⟨i, hi'.1⟩)
      simp only [Equiv.apply_symm_apply] at h1
      omega
    · simp

theorem bal_of_isCut_profile {n : ℕ} (P : Profile n) {t : ℕ}
    (hc : IsCut (Prof.properPaddedInverse P) t) : Bal (profRows P) (profCols P) t := by
  classical
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  obtain ⟨e, he, hweak⟩ := exists_sorted_weak_pairing hL
  have hcard := card_below_of_pairing e hweak
    (fun c hcd => balanced_of_isCut he hweak hL hc c hcd)
  have hrow : below (profRows P) t =
      ((Finset.univ.image (Prof.properRow P)).filter
        fun i => ((i : Fin (Prof.span P + 1)) : ℕ) < t).image (fun i : Fin (Prof.span P + 1) => (i : ℕ)) := by
    ext x
    constructor
    · intro hx
      rw [below, Finset.mem_filter] at hx
      obtain ⟨j, hj⟩ := (mem_profRows_iff P x).1 hx.1
      exact Finset.mem_image.2 ⟨Prof.properRow P j,
        Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩,
          by rw [hj]; exact hx.2⟩, hj⟩
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi1
      rw [below, Finset.mem_filter]
      exact ⟨(mem_profRows_iff P _).2 ⟨j, rfl⟩, hi2⟩
  have hcol : below (profCols P) t =
      ((Finset.univ.image (Prof.properCol P)).filter
        fun i => ((i : Fin (Prof.span P + 1)) : ℕ) < t).image (fun i : Fin (Prof.span P + 1) => (i : ℕ)) := by
    ext x
    constructor
    · intro hx
      rw [below, Finset.mem_filter] at hx
      obtain ⟨j, hj⟩ := (mem_profCols_iff P x).1 hx.1
      exact Finset.mem_image.2 ⟨Prof.properCol P j,
        Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩,
          by rw [hj]; exact hx.2⟩, hj⟩
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi1
      rw [below, Finset.mem_filter]
      exact ⟨(mem_profCols_iff P _).2 ⟨j, rfl⟩, hi2⟩
  unfold Bal
  rw [hrow, hcol, Finset.card_image_of_injective _ Fin.val_injective,
    Finset.card_image_of_injective _ Fin.val_injective]
  exact hcard.symm

end SkewRestorationClock.Windows
