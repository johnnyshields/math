-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionTopEntry.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionTopEntry.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionTopEntry.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionWeightRow
import SkewRibbonRecognition.Completion.SourceReductionWeightTop
import SkewRibbonRecognition.Completion.SourceReductionTopBlock

/-!
# The leading form of a sorted determinant is a sorted determinant of leading entries

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "Moving pivots and their
weighted budget"): "at weight exactly `k`, every used entry must attain its cost".  For the sorted
Jacobi--Trudi determinant of two label sets, the weight-`(∑ pot I - ∑ pot C)` part is the sorted
determinant of the entry function `x, y ↦ ztop (pot x - pot y) (h_{x-y})` (`ztop_jtDet`).  This file
also records that the leading entry of `h_{x-y}` between vertices of equal potential is `h_{x-y}`
itself (`topEntry_same`), and that a pivot letter's weight is even, so an odd cost admits no leading
entry (`topEntry_odd`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset SkewGluing

section generic

variable {σ : Type*} {K : Type*} [CommRing K] {w : σ → ℕ}

theorem ztop_zero_self {p : MvPolynomial σ K} (hp : ZDeg w 0 p) : ztop w 0 p = p := by
  ext d
  rw [coeff_ztop]
  split_ifs with h
  · rfl
  · by_cases hc : p.coeff d = 0
    · simp [hc]
    · exact absurd (le_antisymm (hp d (MvPolynomial.mem_support_iff.2 hc)) (by positivity)) h

/-- The leading form of a sorted determinant is the sorted determinant of the leading entries. -/
theorem ztop_jtDet (h : ℤ → MvPolynomial σ K) (pt : ℤ → ℤ) (I C : Finset ℤ)
    (hc : I.card = C.card)
    (hZ : ∀ x ∈ I, ∀ y ∈ C, ZDeg w (pt x - pt y) (h (x - y))) :
    ztop w (∑ x ∈ I, pt x - ∑ y ∈ C, pt y) (jtDet h I C) =
      jtDetGen (fun x y => ztop w (pt x - pt y) (h (x - y))) I C := by
  unfold jtDet jtDetGen
  rw [dif_pos hc, dif_pos hc]
  unfold jtDetK jtGen
  have := ztop_det (w := w) (Matrix.of fun i j : Fin I.card =>
      h (I.orderEmbOfFin rfl i - C.orderEmbOfFin hc.symm j))
    (fun i => pt (I.orderEmbOfFin rfl i)) (fun j => pt (C.orderEmbOfFin hc.symm j))
    (fun a b => hZ _ (Finset.orderEmbOfFin_mem _ _ _) _ (Finset.orderEmbOfFin_mem _ _ _))
  rw [sum_fin_orderEmb I rfl pt, sum_fin_orderEmb C hc.symm pt] at this
  rw [this]
  rfl

end generic

section entry

/-- The leading entry: the weight-`(pot x - pot y)` part of `h_{x-y}` for the pivot weight. -/
noncomputable def topEntry (r v : ℤ) (x y : ℤ) : Lambda :=
  ztop (pivW r v) (pot r v x - pot r v y) (hh (x - y))

theorem pivW_even (r v : ℤ) (n : ℕ+) : Even (pivW r v n) := by
  unfold pivW; split_ifs
  · exact ⟨_, by ring⟩
  · exact ⟨0, rfl⟩

theorem hh_weight_even (r v : ℤ) (n : ℤ) :
    ∀ d ∈ (hh n).support, Even (Finsupp.weight (pivW r v) d) := by
  intro d hd
  by_cases hneg : n < 0
  · rw [hh_of_neg hneg] at hd; simp at hd
  by_cases hz : n = 0
  · rw [hz, hh_zero] at hd
    have : d = 0 := by
      classical
      have h1 : (1 : Lambda) = MvPolynomial.monomial 0 1 := rfl
      rw [h1, MvPolynomial.support_monomial] at hd
      simpa using hd
    simp [this]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ+, (m : ℤ) = n := ⟨⟨n.toNat, by omega⟩, by simp; omega⟩
    rw [← hm, hh_pnat] at hd
    classical
    rw [MvPolynomial.X, MvPolynomial.support_monomial, if_neg one_ne_zero,
      Finset.mem_singleton] at hd
    subst hd
    simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using pivW_even r v m

theorem topEntry_odd (r v x y : ℤ) (h : (pot r v x - pot r v y) % 2 = 1) :
    topEntry r v x y = 0 := by
  unfold topEntry
  ext d
  rw [coeff_ztop]
  split_ifs with hw
  · by_cases hc : (hh (x - y)).coeff d = 0
    · simp [hc]
    · exfalso
      obtain ⟨j, hj⟩ := hh_weight_even r v (x - y) d (MvPolynomial.mem_support_iff.2 hc)
      omega
  · simp

theorem topEntry_neg (r v x y : ℤ) (h : x < y) : topEntry r v x y = 0 := by
  unfold topEntry
  rw [hh_of_neg (by omega), ztop_zero]

theorem topEntry_same {r v : ℤ} (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r) {x y : ℤ}
    (h : pot r v x = pot r v y) : topEntry r v x y = hh (x - y) := by
  unfold topEntry
  rw [h, sub_self]
  have := entry_zdeg hr hv0 hv x y
  rw [h, sub_self] at this
  exact ztop_zero_self this

end entry

end SkewRibbonRecognition
