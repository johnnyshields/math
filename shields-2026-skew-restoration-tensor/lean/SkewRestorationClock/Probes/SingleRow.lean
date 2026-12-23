/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/SingleRow.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Probes.Pitch

/-!
# `thm:pitch` for a parent in one row

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`): "A line parent has a singleton class", with `thm:pitch`.

For a parent in one row of length `N = M p + w`, every connected Schur mate is a translate of the
parent.  The closed words of a row are the indicators of `{0}` (label `Y`) and `{N}` (label `X`), so
the varying labeled residues modulo `p ≤ N` are exactly `(Y, 0)` and `(X, N mod p)`.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock

/-- The varying labeled residues of a row of length `N ≥ p`: `(Y, 0)` and `(X, N mod p)`. -/
theorem variesSet_row {P : Profile 0} {p : ℕ} (hp : 0 < p) (hN : p ≤ (P.xi 0).toNat) :
    diagramVariesSet P.cells p = {(Label.Y, 0), (Label.X, (P.xi 0).toNat % p)} := by
  set N := (P.xi 0).toNat with hNdef
  have hxi : P.xi 0 = (N : ℤ) := by
    have := P.xi_pos 0
    omega
  have hz : P.zeta 0 = 0 := P.zeta_last
  have hY : ∀ k, wordY P.cells k = if k = 0 then 1 else 0 := by
    intro k
    rw [Prof.wordY_cells]
    have : (∃ i : Fin (0 + 1), P.zeta i = k) ↔ k = 0 := by
      constructor
      · rintro ⟨i, hi⟩
        have : i = 0 := Fin.ext (by have := i.isLt; show i.val = 0; omega)
        subst this
        rw [hz] at hi
        exact_mod_cast hi.symm
      · rintro rfl
        exact ⟨0, hz⟩
    simp only [this]
  have hX : ∀ k, wordX P.cells k = if k = N then 1 else 0 := by
    intro k
    rw [Prof.wordX_cells]
    have : (∃ i : Fin (0 + 1), P.xi i = k) ↔ k = N := by
      constructor
      · rintro ⟨i, hi⟩
        have : i = 0 := Fin.ext (by have := i.isLt; show i.val = 0; omega)
        subst this
        rw [hxi] at hi
        exact_mod_cast hi.symm
      · rintro rfl
        exact ⟨0, hxi⟩
    simp only [this]
  have hspan : span P.cells = N := by
    have := Prof.span_cells (P := P)
    omega
  unfold diagramVariesSet
  rw [hspan]
  ext ⟨ℓ, r⟩
  rw [mem_variesSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
  cases ℓ
  · -- label `X`
    simp only [Varies, Finset.mem_range, word, hX]
    constructor
    · rintro ⟨hr, i, hi, j, hj, hir, hjr, hne⟩
      right
      refine ⟨trivial, ?_⟩
      by_cases h1 : i = N
      · rw [← hir, h1]
      · have h2 : j = N := by
          by_contra h2
          simp [h1, h2] at hne
        rw [← hjr, h2]
    · rintro (⟨h, -⟩ | ⟨-, rfl⟩)
      · cases h
      · refine ⟨Nat.mod_lt _ hp, N, by omega, N - p, by omega, rfl, ?_, ?_⟩
        · have : N = (N - p) + p := by omega
          conv_rhs => rw [this, Nat.add_mod_right]
        · have : N - p ≠ N := by omega
          simp [this]
  · -- label `Y`
    simp only [Varies, Finset.mem_range, word, hY]
    constructor
    · rintro ⟨hr, i, hi, j, hj, hir, hjr, hne⟩
      left
      refine ⟨trivial, ?_⟩
      by_cases h1 : i = 0
      · rw [← hir, h1]; simp
      · have h2 : j = 0 := by
          by_contra h2
          simp [h1, h2] at hne
        rw [← hjr, h2]; simp
    · rintro (⟨-, rfl⟩ | ⟨h, -⟩)
      · refine ⟨hp, 0, by omega, p, by omega, by simp, by simp, ?_⟩
        have : p ≠ 0 := hp.ne'
        simp [this]
      · cases h

/-- The outer and the inner of a proper legal chart of pitch `p` have fewer cells than the
parent. -/
theorem chart_areas_lt {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p) :
    χ.D.card < χ.parent.card ∧ χ.ω.E.card < χ.parent.card := by
  have hω : χ.ω.IsLegal := hχ.1.2.2.2
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hch : χ.IsChartOf χ.parent := ⟨0, translate_zero.symm⟩
  obtain ⟨-, -, -, hp2, -⟩ := hχ.span_data hch
  have hper : χ.ω.period.toNat = p := by
    have h1 : χ.ω.period = (p : ℤ) := hχ.2
    omega
  unfold Chart.parent
  rw [SkewMarkedFactor.readout_compose_area hω.readoutLegal hD]
  rw [SkewMarkedFactor.readout_inner_area hω.readoutLegal]
  have hne : χ.D.Nonempty := hD.2.1
  have h1 : 1 ≤ numRows χ.D :=
    Finset.card_pos.mpr (hne.image Prod.fst)
  have h2 : 1 ≤ numCols χ.D :=
    Finset.card_pos.mpr ((hne.image Prod.swap).image Prod.fst)
  have h3 : 2 ≤ span χ.D := SkewGluing.two_le_span_of_two_le_card hD hχ.1.2.1
  have h8 : 2 * χ.D.card ≤ p * χ.D.card := Nat.mul_le_mul_right _ hp2
  have h4 : p * 2 ≤ p * χ.D.card := Nat.mul_le_mul_left p hχ.1.2.1
  have h5 := Nat.mul_le_mul_left χ.ω.W.card h1
  have h6 := Nat.mul_le_mul_left (Plan.hatMarkFin χ.ω).card h2
  have h7 := Nat.mul_le_mul_left (Plan.hatMiddleFin χ.ω).card h3
  rw [hper]
  constructor <;> omega

/-- **`thm:pitch` for a parent in one row.**  A connected Schur mate of a row is a translate of it,
so the chart is carried over; the closed words of a row vary at exactly two labeled residues. -/
theorem singleRowPitch : SingleRowPitch := by
  intro F χ p hχ hF hrow H hH hS
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
  obtain ⟨t, ht⟩ := eq_translate_of_cellSchur_eq_of_isLine hFc
    (Or.inl (isRowDiagram_of_numRows_eq_one hrow)) hH.1 hS
  obtain ⟨hN, hEs, hM, hp2, hw⟩ := hχ.span_data hF
  obtain ⟨m, P, v, hFeq⟩ := hFc.exists_profile
  have hm : numRows F = m + 1 := by rw [hFeq]; exact numRows_translate_cells P v
  obtain rfl : m = 0 := by omega
  have hspanF : span F = (P.xi 0).toNat := by
    rw [hFeq, SkewGluing.span_translate]
    have := Prof.span_cells (P := P)
    omega
  have hpN : p ≤ (P.xi 0).toNat := by
    rw [← hspanF, hN]
    have : 2 * p ≤ span χ.D * p := by nlinarith
    omega
  have hvar : diagramVariesSet H p = {(Label.Y, 0), (Label.X, (P.xi 0).toNat % p)} := by
    rw [ht, diagramVariesSet_translate hFc t p, hFeq,
      diagramVariesSet_translate P.isConnectedSkew_cells v p]
    exact variesSet_row (by omega) hpN
  have hcard : F.card = χ.parent.card := by
    obtain ⟨s, hs⟩ := hF
    rw [hs, card_translate]
  obtain ⟨hlt1, hlt2⟩ := chart_areas_lt hχ
  refine ⟨?_, χ, hχ, ?_, rfl, rfl, hEs, hχ.1.2.1, by omega, hχ.1.2.2.1, by omega⟩
  · rw [hvar, Finset.card_pair]
    simp
  · rw [ht]; exact (Chart.isChartOf_translate_iff χ F t).mpr hF

end SkewRestorationClock.Ribbon
