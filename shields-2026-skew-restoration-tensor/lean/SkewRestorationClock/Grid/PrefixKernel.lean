/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/PrefixKernel.lean (incident-end signal or its nonvanishing support)
import SkewRestorationClock.Windows.BordersLocality
import SkewRestorationClock.Windows.BordersTop
import SkewRestorationClock.Windows.BordersCuts
import SkewRestorationClock.Windows.BordersMinor
import SkewRestorationClock.Operators.Diagram

/-!
# The prefix system has only the trivial solution

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, border comparison): "At a parent end the solve before the first selected opening
retains all intervening blocks, regular on this normal."

`Windows.borderU_prefix` assumes that the homogeneous prefix system
`∑_{c < n} [c ≤ ρ] h_{ρ - c} z_c = 0` (`ρ ∈ I`, `ρ < n`), `z` supported on the selected columns
below `n`, has only the trivial solution (`hker`).  `hker_of_bd` derives it from the nonvanishing of
the sorted minor `bd toep R Cc` of the selected rows `R` and columns `Cc` below `n`, of equal
cardinality: the system is the Jacobi--Trudi matrix of that selection.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows PowerSeries

theorem algebraMap_toep (ρ c : ℕ) :
    algebraMap Lambda LambdaField (toep ρ c) =
      if c ≤ ρ then coeff (ρ - c) jtSeries else 0 := by
  unfold toep
  by_cases h : c ≤ ρ
  · rw [if_pos h]
    have : ((ρ : ℤ) - (c : ℤ)) = ((ρ - c : ℕ) : ℤ) := by push_cast [Nat.cast_sub h]; ring
    rw [this, hh_natCast, jtSeries, coeff_mk]
    rfl
  · rw [if_neg h, hh_of_neg (by omega), map_zero]

/-- **The prefix system has only the trivial solution when the sorted minor is nonzero.**  For
selected rows `R` and columns `Cc` (equal cardinality, `Cc ⊆ [0, n)`) with `bd toep R Cc ≠ 0`, a
vector `z` supported on `Cc` with `∑_{c < n} [c ≤ ρ] h_{ρ-c} z_c = 0` for `ρ ∈ R` vanishes. -/
theorem hker_of_bd {R Cc : Finset ℕ} {n : ℕ} (hcard : R.card = Cc.card) (hCn : ∀ c ∈ Cc, c < n)
    (hne : bd toep R Cc ≠ 0) (z : ℕ → LambdaField) (hz : ∀ c, c ∉ Cc → z c = 0)
    (heq : ∀ ρ ∈ R, ∑ c ∈ Finset.range n, (if c ≤ ρ then coeff (ρ - c) jtSeries else 0) * z c = 0) :
    ∀ c, z c = 0 := by
  classical
  intro c
  by_cases hc : c ∈ Cc
  · set k := R.card with hk
    have hT : Cc.card = k := hcard.symm
    set rW := R.orderEmbOfFin (rfl : R.card = k) with hrW
    set cW := Cc.orderEmbOfFin hT with hcW
    set N : Matrix (Fin k) (Fin k) LambdaField :=
      Matrix.of fun i j => algebraMap Lambda LambdaField (toep (rW i) (cW j)) with hN
    have hdet : N.det ≠ 0 := by
      have h1 : bd toep R Cc = (Matrix.of fun (i j : Fin k) => toep (rW i) (cW j)).det :=
        bd_eq_det toep rfl hT
      intro h0
      apply hne
      apply (IsFractionRing.injective Lambda LambdaField)
      have hmap : (algebraMap Lambda LambdaField).mapMatrix
          (Matrix.of fun (i j : Fin k) => toep (rW i) (cW j)) = N := by
        ext i j; simp [hN]
      rw [map_zero, h1, RingHom.map_det, hmap]
      exact h0
    have hmul : N.mulVec (fun j => z (cW j)) = 0 := by
      funext i
      have h1 := heq (rW i) (Finset.orderEmbOfFin_mem R rfl i)
      have h2 : ∑ c ∈ Finset.range n, (if c ≤ rW i then coeff (rW i - c) jtSeries else 0) * z c =
          ∑ j : Fin k, (if cW j ≤ rW i then coeff (rW i - cW j) jtSeries else 0) * z (cW j) := by
        rw [← Finset.sum_subset (s₁ := Cc) (fun c hc' => Finset.mem_range.2 (hCn c hc'))
          (fun c _ hc' => by rw [hz c hc', mul_zero])]
        rw [← Finset.sum_image (f := fun c => (if c ≤ rW i then coeff (rW i - c) jtSeries else 0) *
          z c) (s := Finset.univ) (g := cW) (fun a _ b _ h => cW.injective h)]
        congr 1
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro hx
          have : x ∈ Cc := hx
          obtain ⟨j, hj⟩ : ∃ j, cW j = x := by
            have := (Cc.range_orderEmbOfFin hT)
            have hx' : x ∈ Set.range cW := by rw [hcW, this]; exact hx
            exact hx'
          exact ⟨j, hj⟩
        · rintro ⟨j, rfl⟩
          exact Finset.orderEmbOfFin_mem Cc hT j
      rw [h2] at h1
      simp only [Matrix.mulVec, dotProduct, hN, Matrix.of_apply, algebraMap_toep, Pi.zero_apply]
      exact h1
    have := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
    obtain ⟨j, rfl⟩ : ∃ j, cW j = c := by
      have hx' : c ∈ Set.range cW := by rw [hcW, Cc.range_orderEmbOfFin hT]; exact hc
      exact hx'
    exact congrFun this j
  · exact hz c hc

/-- **A balanced prefix of a nonzero sorted minor is nonzero.** -/
theorem bd_below_ne_zero {S T : Finset ℕ} {t : ℕ} (hST : S.card = T.card) (hb : Bal S T t)
    (hne : bd toep S T ≠ 0) : bd toep (below S t) (below T t) ≠ 0 := by
  intro h0
  apply hne
  rw [bd_cut_ba toep (fun ρ c h => toep_lower ρ c h) S T t hST hb, h0, zero_mul]

/-- **`hker` of `Windows.borderU_prefix` from a nonzero prefix minor.**  Let `(C, I)` be the
selection of a board of span `m`, and suppose that its positions below `n` are the sets `Cc`, `R`
(`hC`, `hI`; both inside `[0, n)`) with equal cardinality and `bd toep R Cc ≠ 0`.  Then the prefix
system of `borderU_prefix` has only the trivial solution. -/
theorem hker_of_prefix {m n : ℕ} {C I : Finset (Fin (m + 1))} {R Cc : Finset ℕ}
    (hcard : R.card = Cc.card) (hCn : ∀ c ∈ Cc, c < n) (hRn : ∀ ρ ∈ R, ρ < n)
    (hC : ∀ c < n, c ∈ posSet C ↔ c ∈ Cc) (hI : ∀ ρ < n, ρ ∈ posSet I ↔ ρ ∈ R)
    (hne : bd toep R Cc ≠ 0) :
    ∀ z : ℕ → LambdaField, (∀ c < n, c ∉ posSet C → z c = 0) →
      (∀ ρ < n, ρ ∈ posSet I →
        ∑ c ∈ Finset.range n, (if c ≤ ρ then coeff (ρ - c) jtSeries else 0) * z c = 0) →
      ∀ c < n, z c = 0 := by
  classical
  intro z hz heq c hc
  have := hker_of_bd (n := n) hcard hCn hne (fun c' => if c' < n then z c' else 0)
    (fun c' hc' => by
      by_cases h : c' < n
      · simp only [h, ↓reduceIte]
        exact hz c' h (fun hp => hc' ((hC c' h).1 hp))
      · simp [h])
    (fun ρ hρ =>
      (Finset.sum_congr rfl fun c' hc' => by
        simp only [Finset.mem_range.1 hc', ↓reduceIte]).trans
        (heq ρ (hRn ρ hρ) ((hI ρ (hRn ρ hρ)).2 hρ)))
    c
  simpa [hc] using this

end SkewRestorationClock.Grid
