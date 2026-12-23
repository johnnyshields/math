/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonFourier.Grid.RowGrid
import SkewRibbonFourier.Grid.MarkedSeries

/-!
# The grid lemma

Formalizes `shields-2026-skew-ribbon-fourier.tex`, section `sec:joins` (`lem:grid`, `eq:stable`).

`ratio_eq` (`eq:ratio`) gives the rows of `F` as `R = Rcoef d F H` times the rows of `H`, and the
rows of `revCuts N H` as `R` times the rows of `revCuts N F`.  `lem_grid` derives the bit
comparison `d j ∈ F ↔ d (j + i) ∈ F` for every supported row `i < m - T` and every row `j` off
`Tℤ`, from `row_grid_lemma` applied to `(F, H)` when `j + i ≤ m - T` and to
`(revCuts N H, revCuts N F)` at the reflected row `m - (j + i)` otherwise.  Sorry-free.
-/

namespace SkewRibbonFourier

namespace Grid

open SkewRibbonCoarsenings Finset

/-- A grid position in the range `d j`, `j < m`, is its own residue in `ZMod (d m)`. -/
theorem val_grid {N d m j : ℕ} (hN : N = d * m) (hd : 0 < d) (hj : j < m) :
    ((d * j : ℕ) : ZMod N).val = d * j := by
  apply ZMod.val_natCast_of_lt
  rw [hN]
  exact Nat.mul_lt_mul_of_pos_left hj hd

/-- Reflection of a grid bit: `d j ∈ revCuts N S ↔ d (m - j) ∈ S` for `0 < j < m`. -/
theorem gridBit_revCuts {N d m : ℕ} {S : Finset ℕ} (hN : N = d * m) (hS : IsCutSet N S)
    {j : ℕ} (hj : j < m) :
    gridBit d (revCuts N S) j ↔ gridBit d S (m - j) := by
  unfold gridBit revCuts
  have hsum : d * j + d * (m - j) = N := by
    rw [← Nat.mul_add, hN]; congr 1; omega
  rw [Finset.mem_image]
  constructor
  · rintro ⟨s, hs, hsj⟩
    have hsN := (Finset.mem_Ioo.mp (hS hs)).2
    have : s = d * (m - j) := by omega
    rwa [← this]
  · intro h
    exact ⟨_, h, by omega⟩

private theorem not_dvd_add {T i j : ℕ} (hTi : T ∣ i) (hTj : ¬ T ∣ j) : ¬ T ∣ j + i := by
  intro h
  apply hTj
  have := Nat.dvd_sub h hTi
  rwa [Nat.add_sub_cancel] at this

private theorem not_dvd_sub {T m x : ℕ} (hTm : T ∣ m) (hx : x ≤ m) (hTx : ¬ T ∣ x) :
    ¬ T ∣ m - x := by
  intro h
  apply hTx
  have := Nat.dvd_sub hTm h
  rwa [show m - (m - x) = x by omega] at this

/-- `lem:grid`.  For a supported row `i < m - T` and a row `j` off `Tℤ` with `j + i < m`, the bits
of `F` at `d j` and `d (j + i)` agree.  Every row where `F` and `H` differ is divisible
by `T` (`hTS`), and `eq:stable` gives `T ∣ i` (`hstab`).  Thus the reflected comparison
in `H` transfers to `F` at both endpoints.  Reflection uses `T ∣ m`, not `3 T ≤ m`. -/
theorem lem_grid {N d m : ℕ} {F H : Finset ℕ} {bt : ZMod N → ℤ} (hg : GridData N d m F H bt)
    {T : ℕ} (hT : 0 < T) (hTm : T ∣ m) (_h3 : 3 * T ≤ m)
    (hTS : ∀ i ∈ Sset N d m F H, T ∣ i)
    (hstab : ∀ i, 1 ≤ i → i ≤ m - T → ¬ T ∣ i → Rcoef d F H i = 0)
    {i j : ℕ} (hi : 0 < i) (hiT : i < m - T) (hRi : Rcoef d F H i ≠ 0)
    (hj : 0 < j) (hTj : ¬ T ∣ j) (hij : j + i < m) :
    (d * j ∈ F ↔ d * (j + i) ∈ F) := by
  have hd : 0 < d := by have := hg.three_d; omega
  have hN := hg.N_eq
  have hTi : T ∣ i := by
    by_contra h
    exact hRi (hstab i hi (by omega) h)
  -- `F` and `H` agree on the rows off `Tℤ`
  have hcfFH : ∀ k, 0 < k → k < m → ¬ T ∣ k → (gridBit d F k ↔ gridBit d H k) := by
    intro k hk0 hkm hTk
    have hk : k ∉ Sset N d m F H := fun hmem => hTk (hTS k hmem)
    have hv : vFun N F H ((d * k : ℕ) : ZMod N) = 0 := by
      by_contra hne
      exact hk (by
        unfold Sset
        simp only [Finset.mem_filter, Finset.mem_Ioo]
        exact ⟨⟨hk0, hkm⟩, hne⟩)
    unfold vFun cutInd at hv
    rw [val_grid hN hd hkm] at hv
    unfold gridBit
    by_cases h1 : d * k ∈ F <;> by_cases h2 : d * k ∈ H <;> simp_all
  have hR0 := Rcoef_zero d F H
  have hTji : ¬ T ∣ j + i := not_dvd_add hTi hTj
  by_cases hcase : j + i ≤ m - T
  · have := row_grid_lemma hT hTm (gridBit d F) (gridBit d H) (Rcoef d F H) (ratio_eq hg).1 hR0
      hcfFH hstab hi hRi hj hTj hcase
    exact this.symm
  · have hmi : T ∣ m - i := Nat.dvd_sub hTm hTi
    have hle : T ≤ m - i - T := Nat.le_of_dvd (by omega) (Nat.dvd_sub hmi (dvd_refl T))
    have hjT : T ≤ j := by omega
    have hj' : 0 < m - (j + i) := by omega
    have hTj' : ¬ T ∣ m - (j + i) := not_dvd_sub hTm hij.le hTji
    have hij' : m - (j + i) + i ≤ m - T := by omega
    have hcf' : ∀ k, 0 < k → k < m → ¬ T ∣ k →
        (gridBit d (revCuts N H) k ↔ gridBit d (revCuts N F) k) := by
      intro k hk0 hkm hTk
      rw [gridBit_revCuts hN hg.hH hkm, gridBit_revCuts hN hg.hF hkm]
      exact (hcfFH (m - k) (by omega) (by omega) (not_dvd_sub hTm hkm.le hTk)).symm
    have key := row_grid_lemma hT hTm (gridBit d (revCuts N H)) (gridBit d (revCuts N F))
      (Rcoef d F H) (ratio_eq hg).2 hR0 hcf' hstab hi hRi hj' hTj' hij'
    rw [gridBit_revCuts hN hg.hH (by omega), gridBit_revCuts hN hg.hH (by omega),
      show m - (m - (j + i) + i) = j by omega, show m - (m - (j + i)) = j + i by omega] at key
    have h1 := hcfFH j hj (by omega) hTj
    have h2 := hcfFH (j + i) (by omega) hij hTji
    unfold gridBit at key h1 h2
    unfold gridBit at hcfFH
    tauto

end Grid

end SkewRibbonFourier
