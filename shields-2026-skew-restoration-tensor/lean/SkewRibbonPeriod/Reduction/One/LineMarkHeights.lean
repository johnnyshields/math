-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/One/LineMarkHeights.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/One/LineMarkHeights.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/One/LineMarkHeights.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.HeightCompose
import SkewRibbonPeriod.Reduction.RibbonComposite

/-!
# Heights of an ordinary composite over a ribbon, between the two phases

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:one-coincident-entry`).

For a legal nonempty ordinary mark with phases `s, t` and a ribbon outer `D`, the height of the
composite on the class `(j, a)` of a residue `a` with `min(s, t) ≤ a < max(s, t)` is the
`j`-independent height of the mark plus `1 - δ_j` (if `a < t`) or `δ_j` (otherwise), where
`δ_j = diagLo D (c + j - 1) - diagLo D (c + j) ∈ {0, 1}` is the step of the ribbon into the
diagonal `j`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

variable {ω : MarkedInner} {D : Diagram}

/-- **Heights between the two phases.** -/
theorem height_compose_strip (hl : ω.IsLegalNonempty) (hmix : ¬ ω.case.IsMixed) {s t : ℤ}
    (hph : ω.IsPhases s t) (hD : IsConnectedSkew D) (hDi : interior D = ∅) {j a : ℤ}
    (ha0 : 0 ≤ a) (haq : a < ω.period) (hj1 : 1 ≤ j) (hj : j < (span D : ℤ))
    (hst : (s ≤ a ∧ a < t) ∨ (t ≤ a ∧ a < s)) :
    height (ω.compose D) (minContent (ω.compose D) + (j * ω.period + a)) =
      (ω.hi a - ω.lo a + 1) +
        (if a < t then 1 - (diagLo D (minContent D + j - 1) - diagLo D (minContent D + j))
         else diagLo D (minContent D + j - 1) - diagLo D (minContent D + j)) := by
  have hmin := hl.1.minContent_compose hD
  have hsp := span_eq_of_isConnectedSkew hD
  have hv := validClass_of_lt hD (a := a) (by omega) hj ω.widthZ
  have hpos : minContent (ω.compose D) + (j * ω.period + a) =
      minContent ω.E + ((minContent D + j) * ω.period + a) := by
    rw [hmin]; ring
  have hcl := ord_classRows hl hD hmix
  have haw : a < ω.widthZ := by
    have := hph.2.1; have := hph.2.2.2.1; omega
  have hJ : minContent D + j ≤ maxContent D := by omega
  have r1 := diag_singleton_of_ribbon' hD hDi (k := minContent D + j) (by omega) hJ
  have r2 := diag_singleton_of_ribbon' hD hDi (k := minContent D + j - 1) (by omega) (by omega)
  unfold height
  rw [hpos, hcl.diagLo_eq ha0 haq hv, hcl.diagHi_eq ha0 haq hv,
    ordLo_formula hl hD hmix hph ha0 hv, ordHi_formula hl hD hmix hph ha0 hv]
  unfold ordGLo ordGHi
  have hlt : minContent D < minContent D + j := by omega
  rcases ordT_cases hmix with ht | ht <;> simp only [ht, hJ, hlt, haw, true_and, if_true,
    one_ne_zero, if_false, ← r1, ← r2] <;> split_ifs <;> omega


/-- Iterating the period clause of `𝒫` `n` times. -/
theorem HasPHeights.height_shift {S : Diagram} {g v : ℕ} (h : HasPHeights S g v) {k : ℕ}
    (hk : v < k) (n : ℕ) (hkn : k + n * g < (span S / g) * g) :
    height S (minContent S + ((k + n * g : ℕ) : ℤ)) = height S (minContent S + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : k + n * g + g < (span S / g) * g := by
      have : (n + 1) * g = n * g + g := by ring
      omega
    have e := h.2.2.2.1 (k + n * g) (by omega) h1
    have e2 : k + (n + 1) * g = k + n * g + g := by ring
    rw [e2, e, ih (by omega)]

/-- **The step of the ribbon is `P`-periodic in the middle.**  If a composite of an ordinary mark of
two distinct phases over a ribbon has `𝒫(g, v)` with `g` dividing the period, the steps of the
ribbon at consecutive interior diagonals agree. -/
theorem step_eq_of_hasP (hl : ω.IsLegalNonempty) (hmix : ¬ ω.case.IsMixed) {s t : ℤ}
    (hph : ω.IsPhases s t) (hne : s ≠ t) (hD : IsConnectedSkew D) (hDi : interior D = ∅)
    {g v : ℕ} (hP : HasPHeights (ω.compose D) g v) (hg : (g : ℤ) ∣ ω.period) {j : ℤ}
    (hj1 : 1 ≤ j) (hj2 : j + 1 < (span D : ℤ)) :
    diagLo D (minContent D + j - 1) - diagLo D (minContent D + j) =
      diagLo D (minContent D + (j + 1) - 1) - diagLo D (minContent D + (j + 1)) := by
  have hq := hl.1.period_pos
  have hwq := hl.1.2.2.1.2
  have hspan := span_compose hD hl.1
  obtain ⟨n, hn⟩ := hg
  have hg0 : 0 < g := by
    by_contra h0
    have : g = 0 := by omega
    rw [this] at hn; simp at hn; omega
  have hn0 : 0 ≤ n := by
    by_contra h0
    have : (g : ℤ) * n < 0 := Int.mul_neg_of_pos_of_neg (by exact_mod_cast hg0) (by omega)
    omega
  lift n to ℕ using hn0
  have hn1 : 1 ≤ n := by
    by_contra h0
    have : n = 0 := by omega
    rw [this] at hn; simp at hn; omega
  have hgP : (g : ℤ) ≤ ω.period := by
    rw [hn]; have : (1 : ℤ) ≤ n := by exact_mod_cast hn1
    nlinarith
  obtain ⟨-, hv, hsp, -, -⟩ := id hP
  have hmin := hl.1.minContent_compose hD
  set a : ℤ := min s t with ha
  have hs0 := hph.1
  have ht0 := hph.2.2.1
  have hsw := hph.2.1
  have htw := hph.2.2.2.1
  have hwP : (ω.width : ℤ) < ω.period := hwq
  have hst : (s ≤ a ∧ a < t) ∨ (t ≤ a ∧ a < s) := by
    rcases lt_or_gt_of_ne hne with h | h
    · left; rw [ha]; omega
    · right; rw [ha]; omega
  have ha0 : 0 ≤ a := by rw [ha]; omega
  have haq : a < ω.period := by rw [ha]; have : ω.widthZ = (ω.width : ℤ) := rfl; omega
  have e1 := height_compose_strip hl hmix hph hD hDi ha0 haq hj1 (by omega) hst
  have e2 := height_compose_strip hl hmix hph hD hDi (j := j + 1) ha0 haq (by omega) hj2 hst
  have hgt : height (ω.compose D) (minContent (ω.compose D) + ((j + 1) * ω.period + a)) =
      height (ω.compose D) (minContent (ω.compose D) + (j * ω.period + a)) := by
    have hP2 : (n * g : ℕ) = ((ω.period : ℤ)).toNat := by
      have : ((n * g : ℕ) : ℤ) = ω.period := by push_cast; rw [hn]; ring
      omega
    have hnn : 0 ≤ j * ω.period + a := by
      have := mul_nonneg (by omega : (0:ℤ) ≤ j) hq.le
      omega
    set kN := (j * ω.period + a).toNat with hkN
    have hkc : (kN : ℤ) = j * ω.period + a := Int.toNat_of_nonneg hnn
    have hmP : ((n * g : ℕ) : ℤ) = ω.period := by push_cast; rw [hn]; ring
    have hv' : v < kN := by
      have : (1 : ℤ) * ω.period ≤ j * ω.period := mul_le_mul_of_nonneg_right hj1 hq.le
      have : (v : ℤ) < g := by exact_mod_cast hv
      omega
    have hq' : (span (ω.compose D) / g) * g + v = span (ω.compose D) := hsp.symm
    have hkn : kN + n * g < (span (ω.compose D) / g) * g := by
      have h3 : ((j + 1) * ω.period : ℤ) ≤ ((span D : ℤ) - 1) * ω.period :=
        mul_le_mul_of_nonneg_right (by omega) hq.le
      have h4 : (v : ℤ) < g := by exact_mod_cast hv
      have h5 : ((span (ω.compose D) / g) * g : ℕ) + v = span (ω.compose D) := hq'
      have h6 : (((span (ω.compose D) / g) * g : ℕ) : ℤ) + v = span (ω.compose D) := by
        exact_mod_cast h5
      have h7 : (kN : ℤ) + ((n * g : ℕ) : ℤ) < (((span (ω.compose D) / g) * g : ℕ) : ℤ) := by
        rw [hkc, hmP]
        have hwa : a < (ω.width : ℤ) := by
          have : ω.widthZ = (ω.width : ℤ) := rfl
          rw [ha]; omega
        have h8 : (j + 1) * ω.period + a + ω.period = (j + 1) * ω.period + ω.period + a := by ring
        have h9 : ((span D : ℤ) - 1) * ω.period = (span D : ℤ) * ω.period - ω.period := by ring
        have h10 : (span D : ℤ) * ω.period = ω.period * (span D : ℤ) := by ring
        have h11 : j * ω.period + a + ω.period = (j + 1) * ω.period + a := by ring
        linarith
      exact_mod_cast h7
    have key := hP.height_shift hv' n hkn
    have e : ((kN + n * g : ℕ) : ℤ) = (j + 1) * ω.period + a := by
      rw [Nat.cast_add, hkc, hmP]; ring
    rw [e] at key
    rw [key, hkc]
  rw [e1, e2] at hgt
  split_ifs at hgt <;> omega

end SkewRibbonPeriod
