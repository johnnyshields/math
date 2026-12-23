/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCoarsenings.MainTheorems
import SkewRibbonCoarsenings.LocalAlternativeProof
import SkewRibbonCoarsenings.DepthFamilies

/-!
# The modular depth `dep_q` and `C_q(N)`

Formalizes `shields-2026-skew-ribbon-coarsenings.tex`, section `sec:depth`
(`eq:modular-depth-defs`, and `eq:modular-frontier` of `thm:main-depth`).

`depMod q n β γ` is the least number of parts of a partition `λ ⊢ n` with
`m_β(λ) ≢ m_γ(λ) (mod q)`; `depthEqMod q n` and `cumDepthMod q N` are the maxima over unequal pairs,
as in `DepthDefs`.  The theorem `cumDepthMod_eq_cumDepth` is `C_q(N) = C(N)` for every `q ≥ 3` and
`N ≥ 1`, including the empty maximum at `N = 1`.  It does not assert that the depths `dep` and
`depMod` agree pairwise.  Sorry-free.
-/

namespace SkewRibbonCoarsenings

open Finset

/-- `eq:modular-depth-defs`: `dep_q(β,γ) = min {ℓ(λ) : λ ⊢ n, m_β(λ) ≢ m_γ(λ) (mod q)}`; it is `0`
when no partition qualifies. -/
noncomputable def depMod (q n : ℕ) (S S' : Finset ℕ) : ℕ :=
  sInf {k | ∃ P : n.Partition, ¬ (q : ℤ) ∣ (mult n S P.parts : ℤ) - (mult n S' P.parts : ℤ) ∧
    Multiset.card P.parts = k}

open Classical in
/-- `eq:modular-depth-defs`: the maximum of `dep_q(β,γ)` over compositions of weight `n` with
`G_β ≠ G_γ`; the empty maximum is `0`. -/
noncomputable def depthEqMod (q n : ℕ) : ℕ :=
  (((Finset.Ioo 0 n).powerset ×ˢ (Finset.Ioo 0 n).powerset).filter
    fun p => G n p.1 ≠ G n p.2).sup fun p => depMod q n p.1 p.2

/-- `eq:modular-depth-defs`: `C_q(N) = max_{1 ≤ n ≤ N} (maximum of dep_q at weight n)`. -/
noncomputable def cumDepthMod (q N : ℕ) : ℕ := (Finset.Icc 1 N).sup (depthEqMod q)

/-- `depMod` is at most the part count of any partition whose multiplicities differ mod `q`. -/
theorem depMod_le_card {q n : ℕ} {S S' : Finset ℕ} (P : n.Partition)
    (h : ¬ (q : ℤ) ∣ (mult n S P.parts : ℤ) - (mult n S' P.parts : ℤ)) :
    depMod q n S S' ≤ Multiset.card P.parts :=
  Nat.sInf_le ⟨P, h, rfl⟩

/-- A modular discrepancy yields an ordinary one. -/
theorem mult_ne_of_not_dvd {q n : ℕ} {S S' : Finset ℕ} {lam : Multiset ℕ}
    (h : ¬ (q : ℤ) ∣ (mult n S lam : ℤ) - (mult n S' lam : ℤ)) : mult n S lam ≠ mult n S' lam := by
  intro he
  exact h (by rw [he]; simp)

/-- Unequal inventories that are not congruent in the truncation through degree `s` have a
partition with at most `s` parts at which the multiplicities differ modulo `q`. -/
theorem exists_modular_witness {q n s : ℕ} (hn : 0 < n) {S S' : Finset ℕ} (hS : IsCutSet n S)
    (hS' : IsCutSet n S')
    (h : ¬ PolyCongr q (truncLT (s + 1) (G n S)) (truncLT (s + 1) (G n S'))) :
    ∃ P : n.Partition, ¬ (q : ℤ) ∣ (mult n S P.parts : ℤ) - (mult n S' P.parts : ℤ) ∧
      Multiset.card P.parts ≤ s := by
  unfold PolyCongr at h
  push Not at h
  obtain ⟨d, hd⟩ := h
  rw [coeff_truncLT, coeff_truncLT] at hd
  by_cases hlt : Finsupp.degree d < s + 1
  swap
  · simp [hlt] at hd
  simp only [hlt, ↓reduceIte] at hd
  by_cases hw : Finsupp.weight hgenWeight d = n
  swap
  · exfalso
    apply hd
    rw [(G_isWeightedHomogeneous hS).coeff_eq_zero d hw,
      (G_isWeightedHomogeneous hS').coeff_eq_zero d hw]
    simp
  obtain ⟨P, rfl, hcard⟩ := exists_partition_of_weight hw
  have hpos : ∀ x ∈ P.parts, 0 < x := fun x hx => P.parts_pos hx
  rw [coeff_G hn hS _ hpos, coeff_G hn hS' _ hpos] at hd
  exact ⟨P, hd, by omega⟩

/-- `dep ≤ depMod` whenever some partition distinguishes modulo `q`: a modular discrepancy is an
ordinary one. -/
theorem dep_le_depMod {q n : ℕ} {S S' : Finset ℕ}
    (h : ∃ P : n.Partition, ¬ (q : ℤ) ∣ (mult n S P.parts : ℤ) - (mult n S' P.parts : ℤ)) :
    dep n S S' ≤ depMod q n S S' := by
  obtain ⟨Q, hQ, hQc⟩ := Nat.sInf_mem (s := {k | ∃ P : n.Partition,
    ¬ (q : ℤ) ∣ (mult n S P.parts : ℤ) - (mult n S' P.parts : ℤ) ∧
      Multiset.card P.parts = k}) (by obtain ⟨P, hP⟩ := h; exact ⟨_, P, hP, rfl⟩)
  have := dep_le_card (S := S) (S' := S') Q (mult_ne_of_not_dvd hQ)
  unfold depMod
  omega

/-- `dep_q(β,γ) ≤ C(N)` for unequal compositions of weight `1 ≤ n ≤ N` and `q ≥ 3`. -/
theorem depMod_le_cumDepth {q : ℕ} (hq : 3 ≤ q) {n N : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N)
    {S S' : Finset ℕ} (hS : IsCutSet n S) (hS' : IsCutSet n S') (hne : G n S ≠ G n S') :
    depMod q n S S' ≤ cumDepth N := by
  have hmf := modular_frontier localAlternativeB hq hn hnN hS hS'
  have hnc : ¬ PolyCongr q (truncLT (uBound N + 1) (G n S)) (truncLT (uBound N + 1) (G n S')) :=
    fun hc => hne (hmf.mp hc)
  obtain ⟨P, hP, hcard⟩ := exists_modular_witness (by omega) hS hS' hnc
  exact (depMod_le_card P hP).trans (hcard.trans (cumDepth_eq_uBound' localAlternativeB
    (by omega) |>.ge))

/-- Every unequal pair of weight `1 ≤ n ≤ N` has a modular discrepancy, `q ≥ 3`. -/
theorem exists_modular_discrepancy {q : ℕ} (hq : 3 ≤ q) {n N : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N)
    {S S' : Finset ℕ} (hS : IsCutSet n S) (hS' : IsCutSet n S') (hne : G n S ≠ G n S') :
    ∃ P : n.Partition, ¬ (q : ℤ) ∣ (mult n S P.parts : ℤ) - (mult n S' P.parts : ℤ) := by
  have hmf := modular_frontier localAlternativeB hq hn hnN hS hS'
  have hnc : ¬ PolyCongr q (truncLT (uBound N + 1) (G n S)) (truncLT (uBound N + 1) (G n S')) :=
    fun hc => hne (hmf.mp hc)
  obtain ⟨P, hP, _⟩ := exists_modular_witness (by omega) hS hS' hnc
  exact ⟨P, hP⟩

/-- `eq:modular-depth-defs`, the empty maximum: `C_q(1) = 0`. -/
theorem cumDepthMod_one (q : ℕ) : cumDepthMod q 1 = 0 := by
  classical
  unfold cumDepthMod depthEqMod
  have : (Finset.Ioo 0 1 : Finset ℕ) = ∅ := by decide
  simp [this]

/-- `eq:modular-frontier` (`thm:main-depth`): `C_q(N) = C(N)` for every `q ≥ 3` and `N ≥ 1`.
This is an equality of the cumulative maxima, not of the depths of individual pairs. -/
theorem cumDepthMod_eq_cumDepth {q : ℕ} (hq : 3 ≤ q) {N : ℕ} (_hN : 1 ≤ N) :
    cumDepthMod q N = cumDepth N := by
  classical
  apply le_antisymm
  · unfold cumDepthMod
    refine Finset.sup_le fun n hn => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    unfold depthEqMod
    refine Finset.sup_le fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
    exact depMod_le_cumDepth hq h1 h2 hp.1.1 hp.1.2 hp.2
  · refine cumDepth_le_of_forall fun n h1 hnN S S' hS hS' hne => ?_
    refine (dep_le_depMod (q := q)
      (exists_modular_discrepancy hq h1 hnN hS hS' hne)).trans ?_
    have hmem : depMod q n S S' ≤ depthEqMod q n := by
      unfold depthEqMod
      exact Finset.le_sup (f := fun p : Finset ℕ × Finset ℕ => depMod q n p.1 p.2) (b := (S, S'))
        (by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
            exact ⟨⟨hS, hS'⟩, hne⟩)
    exact hmem.trans (Finset.le_sup (f := depthEqMod q) (Finset.mem_Icc.mpr ⟨h1, hnN⟩))

end SkewRibbonCoarsenings
