/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/ProfileWindow.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.HeadProfile
import SkewRestorationClock.Operators.ProfileSupport
import SkewRestorationClock.Operators.ChiPole

/-!
# A profile of span `w` as data on the window `Fin (w + 1)`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`).

A profile `P` with `span P = w` only propositionally has its proper inverse and selected columns over
`Fin (span P + 1)`.  `selC P w`, `selI P w` are the selected columns and rows as sets of
`Fin (w + 1)` defined through their values, so no cast of `Finset`s is needed; every statement is
proved by `subst` of `hs : span P = w` and then used with `w` the window length
(`window_data`, `head_sets_window`, `quotient_form`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix HahnSeries

namespace Prof

variable {n : ℕ}

/-- The selected columns `ζ_j` of the proper square, as a subset of the window `Fin (w + 1)`. -/
noncomputable def selC (P : Profile n) (w : ℕ) : Finset (Fin (w + 1)) :=
  open Classical in
  Finset.univ.filter fun x => ∃ j : Fin n, ((properCol P j : Fin (span P + 1)) : ℕ) = (x : ℕ)

/-- The selected rows `ξ_{i+1}` of the proper square, as a subset of the window. -/
noncomputable def selI (P : Profile n) (w : ℕ) : Finset (Fin (w + 1)) :=
  open Classical in
  Finset.univ.filter fun x => ∃ j : Fin n, ((properRow P j : Fin (span P + 1)) : ℕ) = (x : ℕ)

theorem mem_selC (P : Profile n) {w : ℕ} (x : Fin (w + 1)) :
    x ∈ selC P w ↔ ∃ j : Fin n, ((properCol P j : Fin (span P + 1)) : ℕ) = (x : ℕ) := by
  classical
  simp [selC]

theorem mem_selI (P : Profile n) {w : ℕ} (x : Fin (w + 1)) :
    x ∈ selI P w ↔ ∃ j : Fin n, ((properRow P j : Fin (span P + 1)) : ℕ) = (x : ℕ) := by
  classical
  simp [selI]

theorem selC_self (P : Profile n) : selC P (span P) = Finset.univ.image (properCol P) := by
  ext x
  rw [mem_selC]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact exists_congr fun j => ⟨fun h => Fin.ext h, fun h => by rw [h]⟩

theorem selI_self (P : Profile n) : selI P (span P) = Finset.univ.image (properRow P) := by
  ext x
  rw [mem_selI]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact exists_congr fun j => ⟨fun h => Fin.ext h, fun h => by rw [h]⟩

/-- **The proper board of `P` as a padded inverse on the window.** -/
theorem window_data (P : Profile n) {w : ℕ} (hs : span P = w) :
    IsPaddedInverse (mulMat w jtSeries) (hs ▸ properPaddedInverse P) (selC P w) (selI P w) ∧
      (0 : Fin (w + 1)) ∉ selC P w ∧ Fin.last w ∉ selI P w := by
  subst hs
  have hC : selC P (span P) = Finset.univ.image (properCol P) := by
    ext x
    rw [mem_selC]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact exists_congr fun j => ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
  have hI : selI P (span P) = Finset.univ.image (properRow P) := by
    ext x
    rw [mem_selI]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact exists_congr fun j => ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
  rw [hC, hI]
  exact ⟨isPaddedInverse_properPaddedInverse P, properPadded_zero_notMem P,
    properPadded_last_notMem P⟩

/-- The selected columns of a head with the profile `P` are `0` and the columns of the proper
square. -/
theorem head_sets_window (P : Profile n) {w : ℕ} (hs : span P = w) (C I : Finset (Fin (w + 1)))
    (hC : ∀ x : Fin (w + 1), x ∈ C ↔ ∃ i, ((colIdx P i : Fin (span P + 1)) : ℕ) = (x : ℕ))
    (hI : ∀ x : Fin (w + 1), x ∈ I ↔ ∃ i, ((rowIdx P i : Fin (span P + 1)) : ℕ) = (x : ℕ)) :
    C = insert 0 (selC P w) ∧ I = insert (Fin.last w) (selI P w) := by
  subst hs
  constructor
  · ext x
    rw [hC, Finset.mem_insert, mem_selC]
    constructor
    · rintro ⟨i, hi⟩
      revert hi
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro h
        left
        apply Fin.ext
        rw [← h, colIdx_last]
      · intro h
        right
        exact ⟨j, h⟩
    · rintro (h | ⟨j, hj⟩)
      · exact ⟨Fin.last n, by rw [h, colIdx_last]⟩
      · exact ⟨j.castSucc, hj⟩
  · ext x
    rw [hI, Finset.mem_insert, mem_selI]
    constructor
    · rintro ⟨i, hi⟩
      revert hi
      refine Fin.cases ?_ (fun j => ?_) i
      · intro h
        left
        apply Fin.ext
        rw [← h, rowIdx_zero]
      · intro h
        right
        exact ⟨j, h⟩
    · rintro (h | ⟨j, hj⟩)
      · exact ⟨0, by rw [h, rowIdx_zero]⟩
      · exact ⟨j.succ, hj⟩

/-- **The support inclusion for a profile board on a window of length `w`.**  If a board `L₀` has,
at the pole of the top letter, the value of `U` at each selected column of the proper square of `P`,
then these columns are selected columns of `L₀`. -/
theorem profile_support_inclusion_window (P : Profile n) {w : ℕ} (hs : span P = w)
    (hw0 : 0 < w) (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨w, hw0⟩ c p)
    {L₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {C₀ I₀ : Finset (Fin (w + 1))}
    (hL₀ : IsPaddedInverse (mulMat w jtSeries) L₀ C₀ I₀)
    (hpole : ∀ x ∈ selC P w,
      (ι (coeff (x : ℕ) (unitU w (hs ▸ properPaddedInverse P) jtSeries))).coeff 0 =
        (ι (coeff (x : ℕ) (unitU w L₀ jtSeries))).coeff 0) :
    ∀ x ∈ selC P w, x ∈ C₀ := by
  subst hs
  intro x hx
  obtain ⟨j, hj⟩ := (mem_selC P x).mp hx
  have hxj : x = properCol P j := Fin.ext hj.symm
  have := profile_support_inclusion P ι c hι hL₀ (fun j =>
    hpole _ ((mem_selC P _).mpr ⟨j, rfl⟩)) j
  rwa [← hxj] at this

end Prof

end SkewRestorationClock.Operators
