-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/TransportLeastCost.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/TransportLeastCost.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/TransportLeastCost.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Core.DegreeBound

/-!
# The least-cost step of unit transport

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the argument preceding `eq:physical-unit-transport`.

Let `S` be the `m` live cuts, `N_t` their physical cuts of ordinary degree at most `D_t`, with
`D_* = max D_t`.  Suppose each cut attaining `D_*` has a least-cost diagonal monomial `μ_t` of
degree `D_*` and coefficient `ε = ±1` (one sign for all cuts, `eq:all-cut-sign`), every other
monomial of degree `D_*` in it costing strictly more.  If `m` divides every coefficient of
`∑ N_t`, then every cut attains `D_*`: the globally least-cost `μ_t` has coefficient `ε` times the
number of cuts realizing it, between one and `|{t : D_t = D_*}|`.

The hypotheses on `μ_t` are the output of the board-level analysis of the shaved board `B_t`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset MvPolynomial

theorem unit_transport_least_cost {ι : Type*} [DecidableEq ι] (S : Finset ι) {m : ℕ}
    (hm : S.card = m) (N : ι → CompleteRing) (D : ι → ℕ)
    (hdeg : ∀ t ∈ S, OrdDegLe (N t) (D t))
    (κ : (ℕ+ →₀ ℕ) → ℕ) (μ : ι → ℕ+ →₀ ℕ) (ε : ℚ) (hε : ε = 1 ∨ ε = -1)
    (hne : S.Nonempty)
    (hμdeg : ∀ t ∈ S, D t = S.sup' hne D → (μ t).degree = S.sup' hne D)
    (hμcoeff : ∀ t ∈ S, D t = S.sup' hne D → (N t).coeff (μ t) = ε)
    (hμmin : ∀ t ∈ S, D t = S.sup' hne D → ∀ e : ℕ+ →₀ ℕ, e ≠ μ t →
      e.degree = S.sup' hne D → (N t).coeff e ≠ 0 → κ (μ t) < κ e)
    (hdiv : ∀ e, ∃ z : ℤ, (∑ t ∈ S, N t).coeff e = (m : ℚ) * z) :
    ∀ t ∈ S, D t = S.sup' hne D := by
  classical
  set Ds := S.sup' hne D with hDs
  set T := S.filter (fun t => D t = Ds) with hT
  have hTne : T.Nonempty := by
    obtain ⟨t, ht, hmax⟩ := Finset.exists_mem_eq_sup' hne D
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, hmax.symm⟩⟩
  obtain ⟨t0, ht0, hmin⟩ := Finset.exists_min_image T (fun t => κ (μ t)) hTne
  have ht0S : t0 ∈ S := (Finset.mem_filter.mp ht0).1
  have ht0D : D t0 = Ds := (Finset.mem_filter.mp ht0).2
  set e0 := μ t0 with he0
  have hcoeff : ∀ t ∈ S, (N t).coeff e0 = if t ∈ T ∧ μ t = e0 then ε else 0 := by
    intro t ht
    by_cases htT : t ∈ T
    · have htD := (Finset.mem_filter.mp htT).2
      by_cases hμ : μ t = e0
      · rw [if_pos ⟨htT, hμ⟩, ← hμ]; exact hμcoeff t ht htD
      · rw [if_neg (fun h => hμ h.2)]
        by_contra hc
        have := hμmin t ht htD e0 (fun h => hμ h.symm) (hμdeg t0 ht0S ht0D) hc
        have h2 := hmin t htT
        omega
    · rw [if_neg (fun h => htT h.1)]
      by_contra hc
      have hle := hdeg t ht e0 hc
      have hlt : D t < Ds := by
        have : D t ≤ Ds := Finset.le_sup' D ht
        have hne' : D t ≠ Ds := fun h => htT (Finset.mem_filter.mpr ⟨ht, h⟩)
        omega
      rw [hμdeg t0 ht0S ht0D] at hle
      omega
  obtain ⟨z, hz⟩ := hdiv e0
  rw [MvPolynomial.coeff_sum, Finset.sum_congr rfl hcoeff, ← Finset.sum_filter] at hz
  have hz2 : (∑ t ∈ S.filter (fun t => t ∈ T ∧ μ t = e0), ε) = ε * (T.filter (fun t => μ t = e0)).card := by
    have : S.filter (fun t => t ∈ T ∧ μ t = e0) = T.filter (fun t => μ t = e0) := by
      ext t
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨(Finset.mem_filter.mp h1).1, h1, h2⟩
    rw [this, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hz2] at hz
  set n := (T.filter (fun t => μ t = e0)).card with hn
  have hnpos : 0 < n := Finset.card_pos.mpr ⟨t0, Finset.mem_filter.mpr ⟨ht0, rfl⟩⟩
  have hnT : n ≤ T.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hTS : T.card ≤ m := by rw [← hm]; exact Finset.card_le_card (Finset.filter_subset _ _)
  have hint : (n : ℤ) = (m : ℤ) * (z * (if ε = 1 then 1 else -1)) := by
    have hq : (n : ℚ) = (m : ℚ) * (z * (if ε = 1 then 1 else -1)) := by
      rcases hε with rfl | rfl
      · simp at hz ⊢; linarith
      · simp at hz ⊢
        norm_num at hz ⊢
        linarith
    exact_mod_cast hq
  have hdvd : m ∣ n := by
    have : (m : ℤ) ∣ (n : ℤ) := ⟨_, hint⟩
    exact_mod_cast this
  have hmn : m ≤ n := Nat.le_of_dvd hnpos hdvd
  have hTeq : T = S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  intro t ht
  have : t ∈ T := by rw [hTeq]; exact ht
  exact (Finset.mem_filter.mp this).2

end SkewRibbonPeriod
