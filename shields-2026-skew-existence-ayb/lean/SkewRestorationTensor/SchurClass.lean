/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/SchurClass.lean (cited tensor)
import SkewRestorationTensor.FiberReadouts
import SkewRestorationClock.Words.Chart
import Mathlib.Data.Set.Card

/-!
# Counting the normalized marked fiber

Formalizes the cardinality calculation of `cor:fiber` in `sec:fiber` for the actual normalized
outer Schur class. Finiteness follows from the binary boundary-word encoding at fixed span.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words

/-- The connected class read up to translation using southwest-normalized representatives. -/
def normalizedSchurClass (D : Diagram) : Set Diagram :=
  {B | IsConnectedSkew B ∧ cellSchur B = cellSchur D ∧ sw B = 0}

/-- Homogeneity of the nonzero common function fixes the area. -/
theorem cellSchur_areas_eq {D B : Diagram} (hD : IsConnectedSkew D) (hB : IsConnectedSkew B)
    (h : cellSchur B = cellSchur D) : B.card = D.card := by
  have hDhom := isWeightedHomogeneous_cellSchur hD.1
  have hBhom := isWeightedHomogeneous_cellSchur hB.1
  rw [h] at hBhom
  have hn : cellSchur D ≠ 0 := by
    rw [cellSchur_of_isConnectedSkew hD]
    exact (barekatIrreducibility _ _).ne_zero
  exact MvPolynomial.IsWeightedHomogeneous.inj_right hn hBhom hDhom

/-- There are finitely many normalized connected diagrams in a fixed Schur class. -/
theorem normalizedSchurClass_finite {D : Diagram} (hD : IsConnectedSkew D) :
    (normalizedSchurClass D).Finite := by
  let code (B : Diagram) (j : Fin (span D)) : Bool × Bool :=
    (decide (wordX B j = 1), decide (wordY B j = 1))
  apply Set.Finite.of_finite_image (f := code) (Set.toFinite _)
  rintro A ⟨hA, hAD, ha⟩ B ⟨hB, hBD, hb⟩ hab
  have hAs := span_eq_of_cellSchur_eq hA hD hAD
  have hBs := span_eq_of_cellSchur_eq hB hD hBD
  have hspan := hAs.trans hBs.symm
  have same (j : ℕ) (hj : j < span A) : wordX A j = wordX B j ∧ wordY A j = wordY B j := by
    have hjD : j < span D := hAs ▸ hj
    have hk := congrFun hab ⟨j, hjD⟩
    change (decide (wordX A j = 1), decide (wordY A j = 1)) =
      (decide (wordX B j = 1), decide (wordY B j = 1)) at hk
    have hA01 := (closedWord_wordX_wordY hA).binary_le (k := j) (by omega)
    have hB01 := (closedWord_wordX_wordY hB).binary_le (k := j) (by omega)
    have bit {a b : ℤ} (ha' : a = 0 ∨ a = 1) (hb' : b = 0 ∨ b = 1)
        (h : decide (a = 1) = decide (b = 1)) : a = b := by
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp_all
    exact ⟨bit hA01.1 hB01.1 (congrArg Prod.fst hk), bit hA01.2 hB01.2 (congrArg Prod.snd hk)⟩
  obtain ⟨t, ht⟩ := eq_translate_of_bits hA hB hspan
    (fun k hk hk' => by
      have h := (same k hk').2
      rw [wordY_internal hk hk', wordY_internal hk (by omega)] at h
      exact h)
    (fun k hk hk' => by
      have h := (same k hk').1
      rw [wordX_internal hk hk', wordX_internal hk (by omega)] at h
      exact h)
  rw [ht, sw_translate hA.2.1, ha, zero_add] at hb
  rw [ht, hb, translate_zero]

/-- The normalized representatives of the prescribed marked fiber. -/
def normalizedMarkedFiber (ω : MarkedInner) (D : Diagram) : Set Diagram :=
  {H ∈ fiberClass cellSchur ω (cellSchur D) | sw H = 0}

/-- Down to translation, the marked fiber is precisely the union of the two readout images of the
actual normalized outer Schur class. -/
theorem normalized_marked_fiber_eq_readouts {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegal) (hD : IsConnectedSkew D) (hcard : 2 ≤ D.card) :
    normalizedMarkedFiber ω D =
      (fun B => normalize (ω.compose B)) '' normalizedSchurClass D ∪
        (fun B => normalize (ω.rotate.compose B)) '' normalizedSchurClass D := by
  have imagenormal {η : MarkedInner} (hη : η.IsLegal) {B H : Diagram}
      (hB : IsConnectedSkew B) (hH : sw H = 0) {t : ℤ × ℤ}
      (he : H = translate t (η.compose B)) : normalize (η.compose B) = H := by
    have e := normalize_translate (hη.isConnectedSkew_compose hB).2.1 t
    rwa [← he, SkewGluing.normalize, hH, neg_zero, translate_zero, eq_comm] at e
  have imageisnormal {η : MarkedInner} (hη : η.IsLegal) {B : Diagram}
      (hB : IsConnectedSkew B) : sw (normalize (η.compose B)) = 0 := by
    rw [SkewGluing.normalize, sw_translate (hη.isConnectedSkew_compose hB).2.1, add_neg_cancel]
  ext H
  have hΩ := MarkedInner.isLegal_rotate hω
  constructor
  · rintro ⟨hH, hnorm⟩
    rw [fiberClass_cellSchur_eq_normalized] at hH
    obtain ⟨B, hB, _, hBD, hsw, ⟨t, ht⟩ | ⟨t, ht⟩⟩ := hH
    · exact Or.inl ⟨B, ⟨hB, hBD, hsw⟩, imagenormal hω hB hnorm ht⟩
    · exact Or.inr ⟨B, ⟨hB, hBD, hsw⟩, imagenormal hΩ hB hnorm ht⟩
  · rintro (⟨B, ⟨hB, hBD, hsw⟩, rfl⟩ | ⟨B, ⟨hB, hBD, hsw⟩, rfl⟩)
    · refine ⟨?_, imageisnormal hω hB⟩
      exact ⟨ω.compose B, ⟨B, hB, (cellSchur_areas_eq hD hB hBD).symm ▸ hcard, hBD,
        Or.inl rfl⟩, -sw (ω.compose B), rfl⟩
    · refine ⟨?_, imageisnormal hΩ hB⟩
      exact ⟨ω.rotate.compose B, ⟨B, hB, (cellSchur_areas_eq hD hB hBD).symm ▸ hcard, hBD,
        Or.inr rfl⟩, -sw (ω.rotate.compose B), rfl⟩

open scoped Classical in
/-- The prescribed marked fiber has once or twice the size of the connected outer class,
according as the inner is or is not a translate of its half-turn (`cor:fiber`). -/
theorem normalized_marked_fiber_ncard {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegal) (hD : IsConnectedSkew D) (hcard : 2 ≤ D.card) :
    (normalizedMarkedFiber ω D).ncard = if (∃ t, rotate ω.E = translate t ω.E)
      then (normalizedSchurClass D).ncard else 2 * (normalizedSchurClass D).ncard := by
  classical
  let hfin := normalizedSchurClass_finite hD
  let S := hfin.toFinset
  have hS : (S : Set Diagram) = normalizedSchurClass D := hfin.coe_toFinset
  have hc : ∀ B ∈ S, IsConnectedSkew B := fun B hB =>
    (show B ∈ normalizedSchurClass D by rw [← hS]; exact hB).1
  have hn : ∀ B ∈ S, normalize B = B := fun B hB => by
    have hsw := (show B ∈ normalizedSchurClass D by rw [← hS]; exact hB).2.2
    rw [SkewGluing.normalize, hsw, neg_zero, translate_zero]
  rw [normalized_marked_fiber_eq_readouts hω hD hcard, ← hS, ← Finset.coe_image,
    ← Finset.coe_image, ← Finset.coe_union]
  simp only [Set.ncard_coe_finset]
  split_ifs with h
  · exact card_self_turned_fiberReadouts hω hc hn h
  · exact card_two_fiberReadouts hω hc hn h

end SkewRestorationTensor
