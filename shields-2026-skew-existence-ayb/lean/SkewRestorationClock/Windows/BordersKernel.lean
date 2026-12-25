/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersKernel.lean (cited clock)
import SkewRestorationClock.Windows.BordersLocality
import SkewRestorationClock.Windows.BordersTop

/-!
# The prefix system has only the trivial solution

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, border comparison): the solve before the first selected opening is determined by the
proper square of the prefix.

`hker_of_minor`: if the rows `R` and columns `Cc` below `p` have equally many positions and the
sorted minor `bd toep R Cc` of the array `h_{ρ-c}` is nonzero, then a vector supported on `Cc` that
solves the equations at the rows `R` of the truncated Toeplitz system of `jtSeries` vanishes.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators Matrix PowerSeries

theorem hker_of_minor {p : ℕ} (R Cc : Finset ℕ) (hC : ∀ x ∈ Cc, x < p) (hcard : R.card = Cc.card)
    (hne : bd toep R Cc ≠ 0) (z : ℕ → LambdaField) (hz : ∀ c < p, c ∉ Cc → z c = 0)
    (hρ : ∀ ρ ∈ R, ∑ c ∈ Finset.range p,
      (if c ≤ ρ then coeff (ρ - c) (jtSeries : PowerSeries LambdaField) else 0) * z c = 0) :
    ∀ c < p, z c = 0 := by
  classical
  set n := Cc.card with hn
  have hRn : R.card = n := hcard
  let rW := R.orderEmbOfFin hRn
  let cW := Cc.orderEmbOfFin hn.symm
  let A : Matrix (Fin n) (Fin n) LambdaField :=
    Matrix.of fun i j => algebraMap Lambda LambdaField (toep (rW i) (cW j))
  have hdetA : A.det = algebraMap Lambda LambdaField (bd toep R Cc) := by
    rw [bd_eq_det toep hRn hn.symm, RingHom.map_det]
    rfl
  have hA : A.det ≠ 0 := by
    rw [hdetA]
    exact fun h => hne ((IsFractionRing.injective Lambda LambdaField) (h.trans (map_zero _).symm))
  have hentry : ∀ ρ c : ℕ, (if c ≤ ρ then coeff (ρ - c) (jtSeries : PowerSeries LambdaField)
      else 0) = algebraMap Lambda LambdaField (toep ρ c) := by
    intro ρ c
    by_cases h : c ≤ ρ
    · simp only [h, ↓reduceIte, jtSeries, coeff_mk, toep]
      congr 2
      omega
    · simp only [h, ↓reduceIte, toep]
      rw [hh_of_neg (by omega), map_zero]
  set y : Fin n → LambdaField := fun j => z (cW j) with hy
  have hsum : ∀ i, ∑ j, A i j * y j = 0 := by
    intro i
    have := hρ (rW i) (Finset.orderEmbOfFin_mem R hRn i)
    have e1 : ∑ c ∈ Finset.range p,
        (if c ≤ rW i then coeff (rW i - c) (jtSeries : PowerSeries LambdaField) else 0) * z c =
        ∑ c ∈ Cc, (if c ≤ rW i then coeff (rW i - c) (jtSeries : PowerSeries LambdaField)
          else 0) * z c := by
      symm
      refine Finset.sum_subset (fun x hx => Finset.mem_range.2 (hC x hx)) fun c hc hcC => ?_
      rw [hz c (Finset.mem_range.1 hc) hcC, mul_zero]
    rw [e1] at this
    have e2 : ∑ c ∈ Cc, (if c ≤ rW i then coeff (rW i - c) (jtSeries : PowerSeries LambdaField)
        else 0) * z c = ∑ j, A i j * y j := by
      rw [← Finset.image_orderEmbOfFin_univ Cc hn.symm, Finset.sum_image]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [hentry]
        rfl
      · intro a _ b _ hab
        exact (Cc.orderEmbOfFin hn.symm).injective hab
    rw [← e2]; exact this
  have hy0 : y = 0 := Matrix.eq_zero_of_mulVec_eq_zero hA (funext hsum)
  intro c hc
  by_cases hcC : c ∈ Cc
  · have : c ∈ Set.range (Cc.orderEmbOfFin hn.symm) := by
      rw [Finset.range_orderEmbOfFin]; exact hcC
    obtain ⟨j, rfl⟩ := this
    exact congrFun hy0 j
  · exact hz c hc hcC

end SkewRestorationClock.Windows
