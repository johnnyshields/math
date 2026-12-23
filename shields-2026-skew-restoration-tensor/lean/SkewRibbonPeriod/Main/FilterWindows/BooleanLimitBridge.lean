-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/BooleanLimitBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/BooleanLimitBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/BooleanLimitBridge.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.BooleanLimitReading

/-!
# The cap vector and its residuals on a general cap setup

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:base-residuals`, `eq:cap-high`).

The projection problem of a cap setup depends on the setup only through the sets of rows and
columns it carries.  For a setup `P` whose rows are the upper window `I_+` and whose columns are the
upper cap columns `C_+` of the connected source `S`, the head of the left source solution solves the
cap problem (`leftCapVec_isProj_of`), and its full and weighted residuals on the relative columns
`[0, c]`, the top column included, are the readings of the first-window left coframe
(`fullResidual_leftCap_of`, `weightedResidual_leftCap_of`).  The lower end is the same statement for
the reflected sets and the right coframe.  These are the statements of `TemplateBridge` and
`BooleanLimitReading` without the top row being a core row of a template, and with the top column
admitted.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

section Left

variable {S : Diagram} (hS : IsConnectedSkew S)

include hS

theorem leftCapVec_isProj_of (P : ProjSetup) (c : ℤ) (hE : P.I₀ ∪ P.Z = Iplus S c)
    (hF : P.C₀ ∪ P.Z = Cplus S c) (hcS : c ≤ span S) (a : ℤ) (hca : c < a) :
    P.IsProj (ProjSetup.capRhs c) (leftCapVec S c) := by
  refine ⟨fun i hi => leftCapVec_eq_zero hS c (by rw [← hE]; exact hi) hcS, fun j hj => ?_⟩
  rw [hF] at hj
  rw [hE]
  obtain ⟨h1, h2, h3⟩ := mem_window.mp hj
  rw [flagC_eq_image hS, Finset.mem_image] at h1
  obtain ⟨j', -, hj'⟩ := h1
  have hjc : j < c := (Cplus_range hcS hj).2
  have hsys := nu_system_of_phys_left (srcRows S) (srcCols S)
    (fun i => (span S : ℤ) - a < srcRows S i)
    (srcV (srcRows S) (srcCols S) (span S : ℤ)) (srcW (srcCols S) (span S : ℤ))
    (fun j => hnu ((span S : ℤ) - srcCols S j))
    (fun j => by rw [nuScaleK_srcW]) j'
    (srcV_base (srcRows S) (srcCols S) (span S : ℤ) (srcDet_ne_zero hS) a j' (by omega))
  have hsub : ∑ i ∈ Finset.univ.filter (fun i => (span S : ℤ) - a < srcRows S i),
        hnu (srcRows S i - srcCols S j') * nuScaleK (srcV (srcRows S) (srcCols S) (span S : ℤ) i) =
      ∑ i ∈ Finset.univ.filter (fun i => (span S : ℤ) - c ≤ srcRows S i),
        hnu (srcRows S i - srcCols S j') * nuScaleK (srcV (srcRows S) (srcCols S) (span S : ℤ) i) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    · intro i hi hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi hn
      rw [hnu_of_neg (by omega), zero_mul]
  rw [hsub] at hsys
  rw [sum_Iplus_eq hS]
  have hrhs : hnu ((span S : ℤ) - srcCols S j') = cK (hK (c - j)) := by
    rw [hj', show (span S : ℤ) - ((span S : ℤ) - c + j) = c - j by ring,
      hnu_of_ne (by omega)]
  rw [hrhs] at hsys
  unfold ProjSetup.capRhs
  rw [← neg_inj, neg_neg, ← hsys, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := (Finset.mem_filter.mp hi).2
  rw [leftCapVec_of_row hS c i hi, show srcRows S i - ((span S : ℤ) - c) - j =
    srcRows S i - srcCols S j' by rw [hj']; ring]
  ring

/-- The full residual of the left cap vector, the top column included, is the reading of the
first-window left coframe. -/
theorem fullResidual_leftCap_of (P : ProjSetup) (c : ℤ) (hE : P.I₀ ∪ P.Z = Iplus S c)
    (hcS : c ≤ span S) (a : ℤ) (hca : c < a) {j : ℤ} (hj0 : 0 ≤ j) (hjc : j ≤ c) :
    P.fullResidual c (leftCapVec S c) j =
      readNu ((leftBase (srcRows S) (srcCols S) (span S : ℤ) a).map nuScaleK) (c - j) := by
  unfold ProjSetup.fullResidual readNu
  rw [hE, sum_Iplus_eq hS c,
    readGen_leftBase (srcRows S) (srcCols S) (span S : ℤ) (fun _ => 1)
      (fun i => (srcRows_lt_span hS i).le) a (by omega : 0 ≤ c - j)]
  simp only [one_mul]
  have key : ∑ i ∈ Finset.univ.filter (fun i => (span S : ℤ) - c ≤ srcRows S i),
        leftCapVec S c (srcRows S i - ((span S : ℤ) - c)) *
          hnu (srcRows S i - ((span S : ℤ) - c) - j) =
      -∑ i ∈ Finset.univ.filter
        (fun i => (span S : ℤ) - a < srcRows S i ∧ (span S : ℤ) - srcRows S i ≤ c - j),
        hnu (c - j - ((span S : ℤ) - srcRows S i)) *
          nuScaleK (srcV (srcRows S) (srcCols S) (span S : ℤ) i) := by
    rw [← Finset.sum_neg_distrib]
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter
        (fun i => (span S : ℤ) - a < srcRows S i ∧ (span S : ℤ) - srcRows S i ≤ c - j))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := (Finset.mem_filter.mp hi).2
      rw [leftCapVec_of_row hS c i (by omega), show srcRows S i - ((span S : ℤ) - c) - j =
        c - j - ((span S : ℤ) - srcRows S i) by ring]
      ring
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    · intro i hi hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hi hn
      rw [leftCapVec_of_row hS c i hi, hnu_of_neg (by have := hn (by omega); omega)]
      ring
  rw [key]
  ring

omit hS in
theorem cK_top (k : ℤ) :
    cK (((k : ℤ) : LamK) * hK k) = ((k : ℤ) : HahnSeries ℤ LamK) * hnu k := by
  by_cases h : k = 0
  · subst h; simp
  · rw [hnu_of_ne h, map_mul, cK_intCast]

/-- The weighted residual of the left cap vector, the top column included, is the clocked reading
at `λ = 0`. -/
theorem weightedResidual_leftCap_of (P : ProjSetup) (c : ℤ) (hE : P.I₀ ∪ P.Z = Iplus S c)
    (hcS : c ≤ span S) (a : ℤ) (hca : c < a) {j : ℤ} (hj0 : 0 ≤ j) (hjc : j ≤ c) :
    P.weightedResidual c (leftCapVec S c) j =
      obsReadNu 0 ((leftBase (srcRows S) (srcCols S) (span S : ℤ) a).map nuScaleK) (c - j) := by
  unfold ProjSetup.weightedResidual
  rw [hE, sum_Iplus_eq hS c, obsReadNu_zero_eq,
    readGen_leftBase (srcRows S) (srcCols S) (span S : ℤ) (fun z => ((z : ℤ) : HahnSeries ℤ LamK))
      (fun i => (srcRows_lt_span hS i).le) a (by omega : 0 ≤ c - j),
    cK_top]
  have key : ∑ i ∈ Finset.univ.filter (fun i => (span S : ℤ) - c ≤ srcRows S i),
        cK (((srcRows S i - ((span S : ℤ) - c) - j : ℤ) : LamK)) *
          (leftCapVec S c (srcRows S i - ((span S : ℤ) - c)) *
            hnu (srcRows S i - ((span S : ℤ) - c) - j)) =
      -∑ i ∈ Finset.univ.filter
        (fun i => (span S : ℤ) - a < srcRows S i ∧ (span S : ℤ) - srcRows S i ≤ c - j),
        (((c - j - ((span S : ℤ) - srcRows S i) : ℤ) : HahnSeries ℤ LamK) *
          hnu (c - j - ((span S : ℤ) - srcRows S i))) *
          nuScaleK (srcV (srcRows S) (srcCols S) (span S : ℤ) i) := by
    rw [← Finset.sum_neg_distrib]
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter
        (fun i => (span S : ℤ) - a < srcRows S i ∧ (span S : ℤ) - srcRows S i ≤ c - j))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := (Finset.mem_filter.mp hi).2
      rw [leftCapVec_of_row hS c i (by omega), cK_intCast,
        show srcRows S i - ((span S : ℤ) - c) - j =
          c - j - ((span S : ℤ) - srcRows S i) by ring]
      ring
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    · intro i hi hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hi hn
      rw [leftCapVec_of_row hS c i hi, hnu_of_neg (by have := hn (by omega); omega)]
      ring
  rw [key]
  ring

end Left

section Right

variable {S : Diagram} (hS : IsConnectedSkew S)

include hS

theorem rightCapVec_isProj_of (P : ProjSetup) (c : ℤ)
    (hE : P.I₀ ∪ P.Z = (Cminus S c).map (ProjSetup.refl c))
    (hF : P.C₀ ∪ P.Z = (Iminus S c).map (ProjSetup.refl c)) (a : ℤ) (hca : c < a) :
    P.IsProj (ProjSetup.capRhs c) (rightCapVec S c) := by
  refine ⟨fun i hi => rightCapVec_eq_zero hS c (by rw [← hE]; exact hi), fun j hj => ?_⟩
  rw [hF, ProjSetup.mem_map_refl] at hj
  rw [hE]
  obtain ⟨h1, h2, h3⟩ := mem_window.mp hj
  rw [zero_add] at h1 h2 h3
  rw [flagI_eq_image hS, Finset.mem_image] at h1
  obtain ⟨i', -, hi'⟩ := h1
  have hsys := nu_system_of_phys (srcRows S) (srcCols S)
    (fun _ => True) (fun j => srcCols S j < a)
    (srcU (srcRows S) (srcCols S)) (srcB (srcRows S))
    (fun i => hnu (srcRows S i))
    (fun i => by rw [nuScaleK_srcB]) i'
    (srcU_base (srcRows S) (srcCols S) (srcDet_ne_zero hS) a i' (by omega))
  have hsub : ∑ j ∈ Finset.univ.filter (fun j => srcCols S j < a),
        hnu (srcRows S i' - srcCols S j) * nuScaleK (srcU (srcRows S) (srcCols S) j) =
      ∑ j ∈ Finset.univ.filter (fun j => srcCols S j ≤ c),
        hnu (srcRows S i' - srcCols S j) * nuScaleK (srcU (srcRows S) (srcCols S) j) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      omega
    · intro j hj hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj hn
      rw [hnu_of_neg (by omega), zero_mul]
  rw [hsub] at hsys
  rw [sum_Cminus_eq hS]
  have hrhs : hnu (srcRows S i') = cK (hK (c - j)) := by
    rw [hi', hnu_of_ne (by omega)]
  rw [hrhs] at hsys
  unfold ProjSetup.capRhs
  rw [← neg_inj, neg_neg, ← hsys, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j' hj' => ?_
  have hj' := (Finset.mem_filter.mp hj').2
  rw [rightCapVec_of_col hS c j' hj', show c - srcCols S j' - j =
    srcRows S i' - srcCols S j' by rw [hi']; ring]
  ring

/-- The full residual of the right cap vector, the top column included, is the reading of the
first-window right coframe. -/
theorem fullResidual_rightCap_of (P : ProjSetup) (c : ℤ)
    (hE : P.I₀ ∪ P.Z = (Cminus S c).map (ProjSetup.refl c)) (a : ℤ) (hca : c < a) {j : ℤ}
    (hj0 : 0 ≤ j) (hjc : j ≤ c) :
    P.fullResidual c (rightCapVec S c) j =
      readNu ((rightBase (srcRows S) (srcCols S) a).map nuScaleK) (c - j) := by
  unfold ProjSetup.fullResidual readNu
  rw [hE, sum_Cminus_eq hS c,
    readGen_rightBase (srcRows S) (srcCols S) (fun _ => 1)
      (fun j => (srcCols_pos hS j).trans' (by norm_num)) a (by omega : 0 ≤ c - j)]
  simp only [one_mul]
  have key : ∑ i ∈ Finset.univ.filter (fun i => srcCols S i ≤ c),
        rightCapVec S c (c - srcCols S i) * hnu (c - srcCols S i - j) =
      -∑ i ∈ Finset.univ.filter (fun i => srcCols S i < a ∧ srcCols S i ≤ c - j),
        hnu (c - j - srcCols S i) * nuScaleK (srcU (srcRows S) (srcCols S) i) := by
    rw [← Finset.sum_neg_distrib]
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter
        (fun i => srcCols S i < a ∧ srcCols S i ≤ c - j))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := (Finset.mem_filter.mp hi).2
      rw [rightCapVec_of_col hS c i (by omega), show c - srcCols S i - j =
        c - j - srcCols S i by ring]
      ring
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    · intro i hi hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hi hn
      rw [rightCapVec_of_col hS c i hi, hnu_of_neg (by have := hn (by omega); omega)]
      ring
  rw [key]
  ring

/-- The weighted residual of the right cap vector, the top column included, is the clocked reading
at `λ = 0`. -/
theorem weightedResidual_rightCap_of (P : ProjSetup) (c : ℤ)
    (hE : P.I₀ ∪ P.Z = (Cminus S c).map (ProjSetup.refl c)) (a : ℤ) (hca : c < a) {j : ℤ}
    (hj0 : 0 ≤ j) (hjc : j ≤ c) :
    P.weightedResidual c (rightCapVec S c) j =
      obsReadNu 0 ((rightBase (srcRows S) (srcCols S) a).map nuScaleK) (c - j) := by
  unfold ProjSetup.weightedResidual
  rw [hE, sum_Cminus_eq hS c, obsReadNu_zero_eq,
    readGen_rightBase (srcRows S) (srcCols S) (fun z => ((z : ℤ) : HahnSeries ℤ LamK))
      (fun j => (srcCols_pos hS j).trans' (by norm_num)) a (by omega : 0 ≤ c - j),
    cK_top]
  have key : ∑ i ∈ Finset.univ.filter (fun i => srcCols S i ≤ c),
        cK (((c - srcCols S i - j : ℤ) : LamK)) *
          (rightCapVec S c (c - srcCols S i) * hnu (c - srcCols S i - j)) =
      -∑ i ∈ Finset.univ.filter (fun i => srcCols S i < a ∧ srcCols S i ≤ c - j),
        (((c - j - srcCols S i : ℤ) : HahnSeries ℤ LamK) * hnu (c - j - srcCols S i)) *
          nuScaleK (srcU (srcRows S) (srcCols S) i) := by
    rw [← Finset.sum_neg_distrib]
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter
        (fun i => srcCols S i < a ∧ srcCols S i ≤ c - j))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := (Finset.mem_filter.mp hi).2
      rw [rightCapVec_of_col hS c i (by omega), cK_intCast,
        show c - srcCols S i - j = c - j - srcCols S i by ring]
      ring
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    · intro i hi hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hi hn
      rw [rightCapVec_of_col hS c i hi, hnu_of_neg (by have := hn (by omega); omega)]
      ring
  rw [key]
  ring

end Right

end SkewRibbonPeriod
