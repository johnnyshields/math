-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/LeastCost.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/LeastCost.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/LeastCost.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Transport.LiveVertices

/-!
# The least-cost non-divisibility step

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the squared-row-cost argument closing
`eq:vertex-saturation`.

If a sum of `m` ribbon polynomials of the same area has every coefficient divisible by `m`, then
all the ribbons have the same squared row cost: a diagonal monomial of globally least cost has
coefficient `(-1)^{|E|}` times the number of ribbons that realize it, since all its aliases have
the same number of factors and every strict coarsening costs more.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset MvPolynomial

theorem equal_cost_of_dvd {d : ℕ} (hd : 1 ≤ d) (Lv : Finset ℕ) (E : ℕ → Finset ℕ)
    (hE : ∀ p, ∀ k ∈ E p, 0 < k ∧ k < d) {m : ℕ} (hm : 0 < m) (hcard : Lv.card = m)
    (hdiv : ∀ e, ∃ z : ℤ, (∑ p ∈ Lv, ribQ (E p) d).coeff e = (m : ℚ) * z) :
    ∀ p ∈ Lv, ∀ q ∈ Lv, ribCost d (E p) = ribCost d (E q) := by
  have hne : Lv.Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨p0, hp0, hmin⟩ := Finset.exists_min_image Lv (fun p => ribCost d (E p)) hne
  set e0 := ribExpo d (E p0) with he0
  have hc0 : costExpo e0 = ribCost d (E p0) := costExpo_ribExpo _ d hd (hE p0)
  have hco : ∀ p ∈ Lv, (ribQ (E p) d).coeff e0 =
      (-1 : ℚ) ^ (E p).card * (if ribExpo d (E p) = e0 then 1 else 0) := by
    intro p hp
    exact coeff_ribQ_min (E p) hd (hE p) e0 (by rw [hc0]; exact hmin p hp)
  set T := Lv.filter (fun p => ribExpo d (E p) = e0) with hT
  have hsum : (∑ p ∈ Lv, ribQ (E p) d).coeff e0 = (T.card : ℚ) * (-1 : ℚ) ^ (E p0).card := by
    rw [MvPolynomial.coeff_sum, Finset.sum_congr rfl hco]
    have : ∀ p ∈ Lv, (-1 : ℚ) ^ (E p).card * (if ribExpo d (E p) = e0 then 1 else 0) =
        if ribExpo d (E p) = e0 then (-1 : ℚ) ^ (E p0).card else 0 := by
      intro p hp
      by_cases h : ribExpo d (E p) = e0
      · have hdeg1 := degExpo_ribExpo (E p) d hd (hE p)
        have hdeg2 := degExpo_ribExpo (E p0) d hd (hE p0)
        rw [h] at hdeg1
        rw [← he0] at hdeg2
        have : (E p).card = (E p0).card := by omega
        simp [h, this]
      · simp [h]
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  obtain ⟨z, hz⟩ := hdiv e0
  rw [hsum] at hz
  have hpos : 0 < T.card := by
    rw [Finset.card_pos]; exact ⟨p0, Finset.mem_filter.mpr ⟨hp0, rfl⟩⟩
  have hle : T.card ≤ m := by rw [← hcard]; exact Finset.card_le_card (Finset.filter_subset _ _)
  have hsq : ((-1 : ℚ) ^ (E p0).card) * ((-1 : ℚ) ^ (E p0).card) = 1 := by
    rw [← mul_pow]; simp
  have hint : (T.card : ℤ) = (m : ℤ) * (z * (-1) ^ (E p0).card) := by
    have : (T.card : ℚ) = (m : ℚ) * (z * (-1 : ℚ) ^ (E p0).card) := by
      calc (T.card : ℚ) = (T.card : ℚ) * (((-1 : ℚ) ^ (E p0).card) * ((-1 : ℚ) ^ (E p0).card)) := by
            rw [hsq, mul_one]
        _ = ((T.card : ℚ) * (-1 : ℚ) ^ (E p0).card) * (-1 : ℚ) ^ (E p0).card := by ring
        _ = _ := by rw [hz]; ring
    exact_mod_cast this
  have hdvd : m ∣ T.card := by
    have : (m : ℤ) ∣ (T.card : ℤ) := ⟨_, hint⟩
    exact_mod_cast this
  have hmT : m ≤ T.card := Nat.le_of_dvd hpos hdvd
  have hTeq : T = Lv := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have hall : ∀ p ∈ Lv, ribCost d (E p) = ribCost d (E p0) := by
    intro p hp
    have : p ∈ T := by rw [hTeq]; exact hp
    have h := (Finset.mem_filter.mp this).2
    rw [← costExpo_ribExpo _ d hd (hE p), h, hc0]
  intro p hp q hq
  rw [hall p hp, hall q hq]

end SkewRibbonPeriod
