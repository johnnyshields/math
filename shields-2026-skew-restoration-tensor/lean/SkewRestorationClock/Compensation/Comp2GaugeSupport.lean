/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2GaugeSupport.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2SpanningCorner
import SkewRestorationClock.Operators.SourceResidue
import SkewRestorationClock.Compensation.Comp2SingleCellHead

/-!
# The evaluated gauge is supported on the initial column flags

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:span-head`, last paragraph): "Thus the initial input evaluated at the pole agrees with
\(U_C\) through \(w\). [...] Every initial hole remains zero under evaluation, whereas the coframe
coordinates on the monic graph are nonzero at every allowed seat of \(Y_C\). This gives [the]
support inclusion", the column half of `Operators.Incl`: `C_b ⊆ C_0 ∪ {0}`.

* `unitU_coeff_eq_zero_of_not_mem`: the coefficient of `U = unitU m L jtSeries` of degree `n ≥ 1` is
  zero at a seat `n ∉ C`.
* `evaluated_gauge_zero`: a unit series `g` over the polynomial ring that agrees with `U` through
  degree `w` evaluates to zero at every pole `α`, in degrees `1 ≤ k ≤ w`, outside `C`.
* `incl_cols_of_coframe`: if the creation column `r` of a head at the window `b` is the evaluated
  gauge (`hN`) and is nonzero at the head's column seats after `0` (`hnz`), then
  `winSel b C ⊆ insert 0 (winSel 0 C)`.  `hN` and `hnz` are the inputs the paper takes from the
  residue and from the monic graph; they are not derived here.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewAreaInduction SkewRestorationClock.Operators PowerSeries

theorem unitU_coeff_eq_zero_of_not_mem {m : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {n : ℕ} (hn0 : n ≠ 0) (hn : n < m + 1)
    (hnC : (⟨n, hn⟩ : Fin (m + 1)) ∉ C) : coeff n (unitU m L jtSeries) = 0 := by
  have hcoef : coeff n (unitU m L jtSeries) =
      coeff n (1 : LambdaField⟦X⟧) -
        ∑ j : Fin (m + 1), L ⟨n, hn⟩ j * coeff (j : ℕ) jtSeries := by
    unfold unitU
    rw [map_sub, coeff_ofVec_of_lt _ hn]
    simp [Matrix.mulVec, dotProduct, coeffVec]
  rw [hcoef, coeff_one]
  simp [hn0, hL.row_eq_zero _ hnC]

/-- **An initial hole stays zero under evaluation.** -/
theorem evaluated_gauge_zero {w m : ℕ} (hw : 0 < w)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (g : (PowerSeries (Polynomial (markedCapLowerField w)))ˣ)
    (hg : ∀ n ≤ w, markedCapRawEval w (coeff n (g : PowerSeries _)) =
      coeff n (unitU m L jtSeries))
    (α : markedCapLowerField w) {k : ℕ} (hk0 : k ≠ 0) (hkw : k ≤ w) (hkm : k < m + 1)
    (hkC : (⟨k, hkm⟩ : Fin (m + 1)) ∉ C) :
    Polynomial.eval α (coeff k (g : PowerSeries _)) = 0 := by
  have he : Function.Injective (markedCapRawEval w) := marked_cap_raw_eval_injective hw
  have h0 : coeff k (g : PowerSeries (Polynomial (markedCapLowerField w))) = 0 := by
    apply he
    rw [hg k hkw, unitU_coeff_eq_zero_of_not_mem hL hk0 hkm hkC, map_zero]
  rw [h0, Polynomial.eval_zero]

/-- **The column half of `Incl` from the evaluated coframe.**  `r` is the creation column of the
head at the window `b`; `hN` says it is the evaluated gauge of some `g` agreeing with `U` through
`w`; `hnz` says it is nonzero at the head's column seats after `0`. -/
theorem incl_cols_of_coframe {w m b : ℕ} (hw : 0 < w)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hw0 : 0 + (w + 1) ≤ m + 1) (hb : b + (w + 1) ≤ m + 1)
    (α : markedCapLowerField w) (r : Fin (w + 1) → markedCapLowerField w)
    (hN : ∃ g : (PowerSeries (Polynomial (markedCapLowerField w)))ˣ,
      (∀ n ≤ w, markedCapRawEval w (coeff n (g : PowerSeries _)) =
        coeff n (unitU m L jtSeries)) ∧
      ∀ k : Fin (w + 1), Polynomial.eval α (coeff (k : ℕ) (g : PowerSeries _)) = r k)
    (hnz : ∀ k : Fin (w + 1), k ≠ 0 → winEmb b w hb k ∈ C → r k ≠ 0) :
    winSel b w hb C ⊆ insert 0 (winSel 0 w hw0 C) := by
  obtain ⟨g, hg, hr⟩ := hN
  intro k hk
  rw [Finset.mem_insert]
  by_cases hk0 : k = 0
  · exact Or.inl hk0
  · right
    unfold winSel at hk ⊢
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hnot
    have hkm : (k : ℕ) < m + 1 := by have := k.isLt; omega
    have hkC : (⟨k, hkm⟩ : Fin (m + 1)) ∉ C := by
      have : winEmb 0 w hw0 k = ⟨k, hkm⟩ := Fin.ext (by simp [winEmb])
      rw [← this]; exact hnot
    have hz := evaluated_gauge_zero hw hL g hg α (fun h => hk0 (Fin.ext h)) (by
      have := k.isLt; omega) hkm hkC
    exact hnz k hk0 hk.2 (by rw [← hr k]; exact hz)

/-- **A gauge with the pole value `e_0`**: for a board with no input flag below `w` in its first
window, a unit series `g` agreeing with `U` through `w` evaluates at the pole `0` to `e_0`. -/
theorem exists_gauge_pole_zero {w m : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hwm : w + 1 ≤ m + 1) (hcut : IsCut L (w + 1))
    (hI : ∀ x y : Fin (m + 1), (x : ℕ) ≤ w → (y : ℕ) < w → L x y = 0) :
    ∃ g : (PowerSeries (Polynomial (markedCapLowerField w)))ˣ,
      (∀ n ≤ w, markedCapRawEval w (coeff n (g : PowerSeries _)) = coeff n (unitU m L jtSeries)) ∧
      ∀ k : Fin (w + 1), Polynomial.eval (0 : markedCapLowerField w)
        (coeff (k : ℕ) (g : PowerSeries _)) = if k = 0 then 1 else 0 := by
  classical
  let S := markedCapLowerField w
  have hX : markedCapRawEval w Polynomial.X = physicalCoframeLetters w := by
    simp [markedCapRawEval]
  have hCe : ∀ x : S, markedCapRawEval w (Polynomial.C x) = (x : PhysicalCoframeField) := by
    intro x; simp [markedCapRawEval]
  have hU0 : PowerSeries.constantCoeff (unitU m L jtSeries) = 1 := unitU_const hL h0
  have hb : ∀ n : ℕ, ∃ b : S, 1 ≤ n → n ≤ w →
      coeff n (unitU m L jtSeries) = (b : PhysicalCoframeField) * physicalCoframeLetters w := by
    intro n
    by_cases hn : 1 ≤ n ∧ n ≤ w
    · obtain ⟨b, hbm, hbe⟩ := gauge_coeff_single_input hL h0 hwm hcut hI hn.1 hn.2
      exact ⟨⟨b, hbm⟩, fun _ _ => hbe⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hn⟩
  choose bn hbn using hb
  let pn : ℕ → Polynomial S := fun n =>
    if n = 0 then 1 else if n ≤ w then Polynomial.C (bn n) * Polynomial.X else 0
  let g0 : PowerSeries (Polynomial S) := PowerSeries.mk pn
  have hg00 : PowerSeries.constantCoeff g0 = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [g0, pn]
  have hunit : IsUnit g0 :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hg00]; exact isUnit_one)
  have hgc : ∀ n, coeff n (hunit.unit : PowerSeries (Polynomial S)) = pn n := fun n => by
    change coeff n g0 = _
    simp [g0]
  refine ⟨hunit.unit, fun n hn => ?_, fun k => ?_⟩
  · rw [hgc]
    by_cases h : n = 0
    · subst h
      simp only [pn, ↓reduceIte, map_one]
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hU0]
    · simp only [pn, h, ↓reduceIte, hn, map_mul, hCe, hX]
      exact (hbn n (by omega) hn).symm
  · rw [hgc]
    by_cases h : (k : ℕ) = 0
    · have hk : k = 0 := Fin.ext h
      simp [pn, hk]
    · have hk : k ≠ 0 := fun hk => h (by rw [hk]; rfl)
      by_cases hn : (k : ℕ) ≤ w <;> simp [pn, h, hk, hn]

end SkewRestorationClock.Compensation
