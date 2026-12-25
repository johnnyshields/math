/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.ExactGrid
import SkewExistenceAyb.Classification.TwoCorners
import SkewExistenceAyb.CoreA.SignInstance

/-!
# An instance of the setting of the exact support divisor

The composites of the three-cell hook and of its turn through the empty mark on an `L`: a connected
nonrotation arrow of span `9` whose divisor is divisible by `3`.  It meets every hypothesis of
`lem:smaller-grid` at `N = 10` except `E_{<10}` itself, which is not decided here.
-/

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
open SkewExistenceAyb.Induction

namespace Witness

/-- The first composite. -/
def A : Diagram := cornerMark.compose SignInstance.D

/-- The composite of the turned outer. -/
def B : Diagram := cornerMark.compose (rotate SignInstance.D)

theorem isConnectedSkew_A : IsConnectedSkew A := by decide +kernel

theorem isConnectedSkew_B : IsConnectedSkew B := by decide +kernel

theorem cellSchur_eq : cellSchur A = cellSchur B :=
  cellSchur_compose_eq isLegal_cornerMark SignInstance.hD
    (isConnectedSkew_rotate SignInstance.hD) (cellSchur_rotate _).symm

private theorem not_isTranslate {F G : Diagram} {a : ℤ × ℤ} (ha : a ∈ F)
    (h : ∀ g ∈ G, G ≠ translate (g - a) F) : ¬IsTranslate F G := by
  rintro ⟨t, ht⟩
  have hg : a + t ∈ G := by
    rw [ht]
    exact Finset.mem_image_of_mem _ ha
  refine h _ hg ?_
  rwa [add_sub_cancel_left]

theorem isNonrotationPair : IsNonrotationPair A B where
  left := isConnectedSkew_A
  right := isConnectedSkew_B
  coequal := cellSchur_eq
  not_same := by
    obtain ⟨a, ha⟩ := isConnectedSkew_A.2.1
    have key : ∀ a ∈ A, ∀ g ∈ B, B ≠ translate (g - a) A := by decide +kernel
    exact not_isTranslate ha (key a ha)
  not_turn := by
    obtain ⟨a, ha⟩ := (isConnectedSkew_rotate isConnectedSkew_A).2.1
    have key : ∀ a ∈ rotate A, ∀ g ∈ B, B ≠ translate (g - a) (rotate A) := by decide +kernel
    exact not_isTranslate ha (key a ha)

theorem span_A : span A = 9 := by decide +kernel

private theorem chart (C : Diagram) (hC : IsConnectedSkew C) (h2 : 2 ≤ C.card) :
    (⟨C, cornerMark⟩ : Chart).IsProperLegal ∧
      (⟨C, cornerMark⟩ : Chart).IsChartOf (cornerMark.compose C) :=
  ⟨⟨hC, h2, show 2 ≤ cornerL.card by decide +kernel, isLegal_cornerMark⟩, ⟨0, by
    change _ = SkewGluing.translate 0 (cornerMark.compose C)
    simp [SkewGluing.translate]⟩⟩

/-- The two composites have a common template at `3`.  Conditional on the reconstruction
statement of the companion paper. -/
theorem commonTemplate (hP : PitchStatement) : CommonTemplate 3 A B := by
  obtain ⟨h1, h2⟩ := chart _ SignInstance.hD (by decide +kernel)
  obtain ⟨h3, h4⟩ := chart _ (isConnectedSkew_rotate SignInstance.hD) (by decide +kernel)
  exact commonTemplate_of_charts hP h1 h3 rfl h2 h4
    (show cornerMark.period = ((3 : ℕ) : ℤ) by decide +kernel) isConnectedSkew_A
    isConnectedSkew_B cellSchur_eq.symm

/-- The divisor of the arrow is divisible by `3`, so it exceeds `1`.  Conditional on three
statements of the companion paper. -/
theorem three_dvd_gridDivisor (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) :
    3 ∣ gridDivisor isConnectedSkew_A isConnectedSkew_B ∧
      1 < gridDivisor isConnectedSkew_A isConnectedSkew_B := by
  have h := dvd_gridDivisor_of_commonTemplate hP hfix hfaith isConnectedSkew_A isConnectedSkew_B
    cellSchur_eq (f := 3) (by norm_num) (by rw [span_A]; norm_num) (commonTemplate hP)
  refine ⟨h, ?_⟩
  obtain ⟨D, D0, DN, hD, -⟩ := exists_first_coeff_ratio isConnectedSkew_A isConnectedSkew_B
    cellSchur_eq isNonrotationPair.not_same
  have p0 := Nat.pos_of_dvd_of_pos (gridDivisor_dvd D0 DN.le hD) D0
  exact lt_of_lt_of_le (by norm_num) (Nat.le_of_dvd p0 h)

end Witness

end SkewExistenceAyb.Grids
