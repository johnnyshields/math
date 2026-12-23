-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/RibbonRows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/RibbonRows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/RibbonRows.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RibbonProfile
import SkewRibbonPeriod.Reduction.RowAxis

/-!
# Row lengths of a nonline ribbon outer at terminal row-line actions

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `prop:line-entry`(iii)): "for a nonline source ribbon there is at least one gap,
and the same comparison gives `v = Qh + t`, `Pr_i + v = Q s_{π(i)} + t`.  Thus `B ∣ r_i`".

`dvd_of_period_ratio`: `Q ∣ P r` and `P B = Q A` with `gcd(A, B) = 1` give `B ∣ r`.
`terminal_ribbon_rows`: at terminal row-line actions with periods in the ratio `A / B`, every row
length of a ribbon outer with at least two rows is divisible by `B`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

theorem dvd_of_period_ratio {P Q A B r : ℕ} (hQ : 0 < Q) (h : P * B = Q * A)
    (hc : Nat.Coprime A B) (hdiv : Q ∣ P * r) : B ∣ r := by
  obtain ⟨m, hm⟩ := hdiv
  have h1 : Q * (A * r) = Q * (B * m) := by
    calc Q * (A * r) = (Q * A) * r := by ring
      _ = (P * B) * r := by rw [h]
      _ = B * (P * r) := by ring
      _ = B * (Q * m) := by rw [hm]
      _ = Q * (B * m) := by ring
  have h2 : A * r = B * m := Nat.eq_of_mul_eq_mul_left hQ h1
  have : B ∣ A * r := ⟨m, h2⟩
  exact (Nat.Coprime.dvd_of_dvd_mul_left hc.symm this)

theorem terminal_ribbon_rows {ρ ρ' : Chart} {Ft Ht : Diagram} (hρ : ρ.IsProperLegal)
    (hρ' : ρ'.IsProperLegal) (hF : ρ.IsChartOf Ft) (hH : ρ'.IsChartOf Ht)
    (hs : cellSchur Ft = cellSchur Ht) (hr : IsRowDiagram ρ.ω.E) (hr' : IsRowDiagram ρ'.ω.E)
    (hribbon : interior ρ.D = ∅) (hnl : ¬ IsRowDiagram ρ.D) {A B : ℕ} (hc : Nat.Coprime A B)
    (hper : ρ.period.toNat * B = ρ'.period.toNat * A) :
    ∃ (n : ℕ) (P : Profile n), cellProfile ρ.D = ⟨n, P⟩ ∧ 1 ≤ n ∧ ∀ i, B ∣ P.r i := by
  obtain ⟨s, u, h⟩ := exists_rowMark_of_row hρ.2.2.2 hρ.2.2.1 hr
  obtain ⟨s', u', h'⟩ := exists_rowMark_of_row hρ'.2.2.2 hρ'.2.2.1 hr'
  have hs' : cellSchur (ρ.ω.compose ρ.D) = cellSchur (ρ'.ω.compose ρ'.D) := by
    rw [← chart_schur_of_isChartOf hF, ← chart_schur_of_isChartOf hH]; exact hs
  obtain ⟨n, P, hP, hg⟩ := ribbon_profile hρ.1 hribbon
  obtain ⟨n', P', hP'⟩ : ∃ (n' : ℕ) (P' : Profile n'), cellProfile ρ'.D = ⟨n', P'⟩ :=
    ⟨_, (cellProfile ρ'.D).2, rfl⟩
  have hn1 : 1 ≤ n := by
    by_contra hn
    apply hnl
    exact (profile_rows_zero_iff_row hρ.1).1 (by rw [hP]; simp only; omega)
  obtain ⟨hn, hrow, hgap⟩ := rowLayer_eq h h' hρ.1 hρ'.1 hs' hP hP'
  subst hn
  have hgap' := hgap rfl rfl
  simp only at hgap'
  refine ⟨n, P, hP, hn1, fun i => ?_⟩
  -- a gap of P' equals the common gap value of the composite
  have j0 : Fin n := ⟨0, by omega⟩
  have e2 : s'.q * P'.g j0 + s'.w ∈ (P.gapMultiset.map fun x => s.q * x + s.w) := by
    rw [hgap']
    exact Multiset.mem_map.mpr ⟨P'.g j0, Profile.mem_gapMultiset.mpr ⟨j0, rfl⟩, rfl⟩
  obtain ⟨y, hy, hye⟩ := Multiset.mem_map.mp e2
  obtain ⟨j, rfl⟩ := Profile.mem_gapMultiset.mp hy
  rw [hg j] at hye
  -- a row of P
  have e1 : s.q * P.r i + s.w ∈ (P'.rowMultiset.map fun x => s'.q * x + s'.w) := by
    rw [← hrow]
    exact Multiset.mem_map.mpr ⟨P.r i, Profile.mem_rowMultiset.mpr ⟨i, rfl⟩, rfl⟩
  obtain ⟨x, hx, hxe⟩ := Multiset.mem_map.mp e1
  obtain ⟨k, rfl⟩ := Profile.mem_rowMultiset.mp hx
  have hq : s'.q * P'.r k + s'.w = s.q * P.r i + s.w := hxe
  have hq' : s'.q * P'.g j0 + s'.w = s.w := by omega
  have hdvd : s'.q ∣ s.q * P.r i := by
    have : s.q * P.r i = s'.q * P'.r k - s'.q * P'.g j0 := by omega
    rw [this]
    exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  have e1' : ρ.period.toNat = s.q := by
    have : ρ.period = (s.q : ℤ) := h.period
    rw [this]; simp
  have e2' : ρ'.period.toNat = s'.q := by
    have : ρ'.period = (s'.q : ℤ) := h'.period
    rw [this]; simp
  rw [e1', e2'] at hper
  exact dvd_of_period_ratio (by have := s'.two_le_q; omega) hper hc hdvd

end SkewRibbonPeriod
