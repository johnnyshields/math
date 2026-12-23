/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsZeroFlags
import SkewRestorationBash.PureCellHeadWords

/-!
# Zero tables from native words

A native read whose zero table is the port-erased native table of a mark `ω` has a zero table that
depends only on the case, the closed words of the lower copy on `[0, w]`, and the phases of `ω`,
and on the gauge prefix.  Two marks with the same case, `W`-words and phases therefore give the
same zero table.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

/-- The phases of a legal nonempty mark are unique. -/
theorem isPhases_unique {ω : MarkedInner} {s t s' t' : ℤ} (h : ω.IsPhases s t)
    (h' : ω.IsPhases s' t') : s = s' ∧ t = t' := by
  obtain ⟨hs1, hs2, ht1, ht2, hl, hu⟩ := h
  obtain ⟨hs1', hs2', ht1', ht2', hl', hu'⟩ := h'
  constructor
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := (hl' s (by omega) (by omega)).mp ((hl s (by omega) (by omega)).mpr le_rfl)
      omega
    · have := (hl s' (by omega) (by omega)).mp ((hl' s' (by omega) (by omega)).mpr le_rfl)
      omega
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := (hu' t (by omega) (by omega)).mpr hlt
      have := (hu t (by omega) (by omega)).mp h1
      omega
    · have h1 := (hu t' (by omega) (by omega)).mpr hgt
      have := (hu' t' (by omega) (by omega)).mp h1
      omega

/-- The native port-erased words of two marks with the same case, lower-copy words on `[0, w]`
and phases agree. -/
theorem nativeGridWords_eq {ω ω' : MarkedInner} {s t : ℤ} (hc : ω'.case = ω.case)
    {w : ℕ} (hX : ∀ x : ℤ, 0 ≤ x → x ≤ w → Xw ω'.W x = Xw ω.W x)
    (hY : ∀ x : ℤ, 0 ≤ x → x ≤ w → Yw ω'.W x = Yw ω.W x) {x a b : ℤ} (h0 : 0 ≤ x)
    (h1 : x ≤ w) :
    nativeGridRowWord ω' s t x a b = nativeGridRowWord ω s t x a b ∧
      nativeGridColWord ω' s t x a b = nativeGridColWord ω s t x a b := by
  unfold nativeGridRowWord nativeGridColWord
  rw [hc, hX x h0 h1, hY x h0 h1]
  exact ⟨rfl, rfl⟩


theorem gauge_eq_of_prefix {w : ℕ} (g g' : (PowerSeries CohField)ˣ)
    (h : ∀ k ≤ w, PowerSeries.coeff k (g : PowerSeries CohField) =
      PowerSeries.coeff k (g' : PowerSeries CohField)) :
    capSeriesGauge w g = capSeriesGauge w g' := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change Shields.toeplitzLower (fun n => PowerSeries.coeff n (g : PowerSeries CohField)) (w + 1) i j =
    Shields.toeplitzLower (fun n => PowerSeries.coeff n (g' : PowerSeries CohField)) (w + 1) i j
  by_cases he : j.val ≤ i.val
  · rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply, ite_eq_left he, ite_eq_left he]
    exact h _ (by have := i.isLt; omega)
  · rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply, ite_eq_right he, ite_eq_right he]

/-- Two native reads whose zero tables are the port-erased native words of marks with the same
words, and whose gauges agree on the prefix, have the same zero table. -/
theorem zeroModel_eq_of_native_words {ω ω' : MarkedInner} {s t : ℤ} {N N' : H8NativeRead ω.width}
    (hN : ∀ i : Fin (ω.width + 1),
      (i ∈ N.zero.rows ↔ nativeGridRowWord ω s t i.val 0 0 = 1) ∧
      (i ∈ N.zero.cols ↔ nativeGridColWord ω s t i.val 0 0 = 1))
    (hN' : ∀ i : Fin (ω.width + 1),
      (i ∈ N'.zero.rows ↔ nativeGridRowWord ω' s t i.val 0 0 = 1) ∧
      (i ∈ N'.zero.cols ↔ nativeGridColWord ω' s t i.val 0 0 = 1))
    (hc : ω'.case = ω.case)
    (hX : ∀ x : ℤ, 0 ≤ x → x ≤ ω.width → Xw ω'.W x = Xw ω.W x)
    (hY : ∀ x : ℤ, 0 ≤ x → x ≤ ω.width → Yw ω'.W x = Yw ω.W x)
    (hg : ∀ k ≤ ω.width, PowerSeries.coeff k (N'.gauge : PowerSeries CohField) =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField)) :
    N'.zeroModel = N.zeroModel := by
  apply zeroModel_eq_of_flags
  · exact gauge_eq_of_prefix _ _ hg
  · ext i
    have e := nativeGridWords_eq (s := s) (t := t) (a := 0) (b := 0) hc hX hY
      (x := i.val) (Int.natCast_nonneg _) (by exact_mod_cast Nat.le_of_lt_succ i.isLt)
    rw [(hN' i).1, (hN i).1, e.1]
  · ext i
    have e := nativeGridWords_eq (s := s) (t := t) (a := 0) (b := 0) hc hX hY
      (x := i.val) (Int.natCast_nonneg _) (by exact_mod_cast Nat.le_of_lt_succ i.isLt)
    rw [(hN' i).2, (hN i).2, e.2]

/-- The zero table of a native read is the port-erased native table of `ω` at phases `s`, `t`. -/
def NativeZeroTable (ω : MarkedInner) (s t : ℤ) {w : ℕ} (N : H8NativeRead w) : Prop :=
  ∀ i : Fin (w + 1),
    (i ∈ N.zero.rows ↔ nativeGridRowWord ω s t i.val 0 0 = 1) ∧
    (i ∈ N.zero.cols ↔ nativeGridColWord ω s t i.val 0 0 = 1)

/-- Two native reads with the same native zero table and the same gauge prefix have the same
zero model. -/
theorem zeroModel_eq_of_tables {ω : MarkedInner} {s t : ℤ} {w : ℕ} {N N' : H8NativeRead w}
    (hN' : NativeZeroTable ω s t N') (hN : NativeZeroTable ω s t N)
    (hg : capSeriesGauge w N'.gauge = capSeriesGauge w N.gauge) :
    N'.zeroModel = N.zeroModel := by
  apply zeroModel_eq_of_flags _ _ hg
  · ext i; rw [(hN' i).1, (hN i).1]
  · ext i; rw [(hN' i).2, (hN i).2]

end SkewRestorationBash
