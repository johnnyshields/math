-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/TransportFamilies.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.CellCut.Saturation.Core.DegreeBound

/-!
# The least-cost step of unit transport for signed families of summands

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the argument preceding `eq:physical-unit-transport`,
for cuts whose top-degree part is a signed sum of monomials (the products of ribbon determinants).

Let `A` be the signed monomials `(t, k)` of the degree-`D_*` parts of the cuts attaining
`D_*`.  If all least-cost entries of `A` have the same sign and each cut carries at most one
least-cost entry, the coefficient of a least-cost monomial in `∑ N_t` is `ε` times a number between
one and the number of cuts attaining `D_*`; divisibility by the number `m` of live cuts forces every
cut to attain `D_*`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset MvPolynomial

theorem unit_transport_families {ι β : Type*} [DecidableEq ι] [DecidableEq β] (S : Finset ι)
    {m : ℕ} (hm : S.card = m) (N : ι → CompleteRing) (D : ι → ℕ)
    (hdeg : ∀ t ∈ S, OrdDegLe (N t) (D t)) (hne : S.Nonempty)
    (κ : (ℕ+ →₀ ℕ) → ℕ) (A : Finset (ι × β)) (μ : ι × β → ℕ+ →₀ ℕ) (ε : ι × β → ℚ)
    (hA : A.Nonempty)
    (hAS : ∀ p ∈ A, p.1 ∈ S ∧ D p.1 = S.sup' hne D ∧ (μ p).degree = S.sup' hne D ∧
      (ε p = 1 ∨ ε p = -1))
    (hcoef : ∀ t ∈ S, D t = S.sup' hne D → ∀ e : ℕ+ →₀ ℕ, e.degree = S.sup' hne D →
      (N t).coeff e = ∑ p ∈ A.filter (fun p => p.1 = t), if μ p = e then ε p else 0)
    (hsign : ∀ p ∈ A, ∀ q ∈ A, (∀ r ∈ A, κ (μ p) ≤ κ (μ r)) → (∀ r ∈ A, κ (μ q) ≤ κ (μ r)) →
      ε p = ε q)
    (huniq : ∀ p ∈ A, ∀ q ∈ A, p.1 = q.1 → (∀ r ∈ A, κ (μ p) ≤ κ (μ r)) →
      κ (μ q) = κ (μ p) → p = q)
    (hdiv : ∀ e, ∃ z : ℤ, (∑ t ∈ S, N t).coeff e = (m : ℚ) * z) :
    ∀ t ∈ S, D t = S.sup' hne D := by
  classical
  set Ds := S.sup' hne D with hDs
  obtain ⟨p0, hp0, hmin⟩ := Finset.exists_min_image A (fun p => κ (μ p)) hA
  have hmin' : ∀ r ∈ A, κ (μ p0) ≤ κ (μ r) := fun r hr => hmin r hr
  set e0 := μ p0 with he0
  set T := S.filter (fun t => D t = Ds) with hT
  set T' := T.filter (fun t => ∃ p ∈ A, p.1 = t ∧ μ p = e0) with hT'
  have hcoeff : ∀ t ∈ S, (N t).coeff e0 = if t ∈ T' then ε p0 else 0 := by
    intro t ht
    by_cases htT : t ∈ T
    · have htD := (Finset.mem_filter.mp htT).2
      rw [hcoef t ht htD e0 (hAS p0 hp0).2.2.1]
      -- the filter of entries with monomial e0
      by_cases hex : ∃ p ∈ A, p.1 = t ∧ μ p = e0
      · obtain ⟨p, hpA, hpt, hpμ⟩ := hex
        have hpmin : ∀ r ∈ A, κ (μ p) ≤ κ (μ r) := by rw [hpμ]; exact hmin'
        have hsum : ∑ q ∈ A.filter (fun q => q.1 = t), (if μ q = e0 then ε q else 0) = ε p := by
          rw [Finset.sum_eq_single p]
          · rw [if_pos hpμ]
          · intro q hq hqp
            rw [Finset.mem_filter] at hq
            rw [if_neg]
            intro hqμ
            apply hqp
            exact (huniq p hpA q hq.1 (by rw [hq.2, hpt]) hpmin (by rw [hqμ, hpμ])).symm
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨hpA, hpt⟩) h
        rw [hsum, if_pos (Finset.mem_filter.mpr ⟨htT, p, hpA, hpt, hpμ⟩)]
        exact hsign p hpA p0 hp0 hpmin hmin'
      · have hnot : t ∉ T' := fun h => hex (Finset.mem_filter.mp h).2
        rw [if_neg hnot]
        apply Finset.sum_eq_zero
        intro q hq
        rw [Finset.mem_filter] at hq
        rw [if_neg]
        intro hqμ
        exact hex ⟨q, hq.1, hq.2, hqμ⟩
    · have hnot : t ∉ T' := fun h => htT (Finset.mem_filter.mp h).1
      rw [if_neg hnot]
      by_contra hc
      have hle := hdeg t ht e0 hc
      have hlt : D t < Ds := by
        have : D t ≤ Ds := Finset.le_sup' D ht
        have hne' : D t ≠ Ds := fun h => htT (Finset.mem_filter.mpr ⟨ht, h⟩)
        omega
      rw [(hAS p0 hp0).2.2.1] at hle
      omega
  obtain ⟨z, hz⟩ := hdiv e0
  rw [MvPolynomial.coeff_sum, Finset.sum_congr rfl hcoeff] at hz
  have hz2 : (∑ t ∈ S, if t ∈ T' then ε p0 else 0) = ε p0 * T'.card := by
    rw [← Finset.sum_filter]
    have : S.filter (fun t => t ∈ T') = T' := by
      ext t
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1, h⟩
    rw [this, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hz2] at hz
  have hT'pos : 0 < T'.card := by
    refine Finset.card_pos.mpr ⟨p0.1, ?_⟩
    obtain ⟨h1, h2, _, _⟩ := hAS p0 hp0
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h1, h2⟩, p0, hp0, rfl, rfl⟩
  have hT'S : T'.card ≤ m := by
    rw [← hm]
    exact Finset.card_le_card (fun t ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1)
  have hε := (hAS p0 hp0).2.2.2
  have hint : (T'.card : ℤ) = (m : ℤ) * (z * (if ε p0 = 1 then 1 else -1)) := by
    have hq : (T'.card : ℚ) = (m : ℚ) * (z * (if ε p0 = 1 then 1 else -1)) := by
      rcases hε with h | h
      · rw [h] at hz ⊢; simp at hz ⊢; linarith
      · rw [h] at hz ⊢; simp at hz ⊢; norm_num at hz ⊢; linarith
    exact_mod_cast hq
  have hdvd : m ∣ T'.card := by
    have : (m : ℤ) ∣ (T'.card : ℤ) := ⟨_, hint⟩
    exact_mod_cast this
  have hmn : m ≤ T'.card := Nat.le_of_dvd hT'pos hdvd
  have hT'eq : T' = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht; exact (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
    · omega
  intro t ht
  have : t ∈ T' := by rw [hT'eq]; exact ht
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp this).1).2

end SkewRibbonPeriod
