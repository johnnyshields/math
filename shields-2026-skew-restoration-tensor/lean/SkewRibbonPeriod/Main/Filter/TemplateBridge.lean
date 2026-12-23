-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/TemplateBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/TemplateBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/TemplateBridge.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.CapFilter
import SkewRibbonPeriod.Main.Filter.SourceSolutions
import SkewRibbonPeriod.Response.CapBridge
import SkewRibbonPeriod.Main.Filter.HighBridge
import SkewRibbonPeriod.Main.Filter.AnchoredCap
import SkewRibbonPeriod.Main.Filter.LowerEnd

/-!
# The return windows of a template are windows of the source Jacobi--Trudi system

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:base-residuals`, `eq:source-truncations`, `eq:cap-high`) and section
"Endpoint poles and outward boundary defects" (`sec:poles`, `eq:vacancy-template`).

The cap template `capTemplate_of_comparison` and its return setups `coreSetup`, `capSetup` are
stated on relative lists in `[0, c]`: the row and column lists are translates of windows of the beta
lists `ξ`, `ζ` of the source.  The Jacobi--Trudi system of the source (`srcMat`, `srcU`, `srcV`)
is indexed by the beta lists themselves.  This module ties the two.

* `srcRows`, `srcCols`: the row list `I = ξ ∘ succ` and column list `C = ζ ∘ castSucc` of the
  source system of a connected diagram, with `N = span`.
* `flagI_eq_image`, `flagC_eq_image`: the proper flags are exactly the ranges of `srcRows` and
  `srcCols`.
* `srcDet_ne_zero`: the source determinant is nonzero.
* `leftCapVec_isProj`: the cap vector of the anchored upper cap setup of a template whose cap
  lists are `U_cap`, `C_+` of the source is the scaled left source solution `-ν-scale(srcV)` on
  the rows `[N - c, N)` (the head `l` of the coframe `L⁰`, `eq:cap-high`).
* `rightCapVec_isProj`: the same for the reflected template, with the right source solution
  `srcU` on the columns `[1, c]` (the head `r` of `R⁰`).

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing Finset

/-- The row list `I = ξ ∘ succ` of the source Jacobi--Trudi system of a diagram. -/
noncomputable def srcRows (S : Diagram) : Fin (cellProfile S).1 → ℤ :=
  fun i => (cellProfile S).2.xi i.succ

/-- The column list `C = ζ ∘ castSucc` of the source Jacobi--Trudi system of a diagram. -/
noncomputable def srcCols (S : Diagram) : Fin (cellProfile S).1 → ℤ :=
  fun j => (cellProfile S).2.zeta j.castSucc

section Flags

variable {S : Diagram} (hS : IsConnectedSkew S)

include hS

/-- **The proper row flag is the range of the source row list.** -/
theorem flagI_eq_image : flagI S = Finset.univ.image (srcRows S) := by
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := SkewRibbonPeriod.exists_xi_of_flagI hS h
    obtain ⟨h1, h2, -⟩ := mem_flagI.mp h
    have hi0 : i ≠ 0 := by
      rintro rfl
      rw [← SkewRibbonPeriod.span_eq_xi_zero hS] at hi
      omega
    obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi0
    exact ⟨i', hi⟩
  · rintro ⟨i, rfl⟩
    refine SkewRibbonPeriod.mem_flagI_of_xi hS i.succ (by have := (cellProfile S).2.xi_pos i.succ; omega)
      ?_
    rw [SkewRibbonPeriod.span_eq_xi_zero hS]
    exact (cellProfile S).2.xi_strictAnti (Fin.succ_pos i)

/-- **The proper column flag is the range of the source column list.** -/
theorem flagC_eq_image : flagC S = Finset.univ.image (srcCols S) := by
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := SkewRibbonPeriod.exists_zeta_of_flagC hS h
    obtain ⟨h1, h2, -⟩ := mem_flagC.mp h
    have hj0 : j ≠ Fin.last _ := by
      rintro rfl
      rw [(cellProfile S).2.zeta_last] at hj
      omega
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj0
    exact ⟨j', hj⟩
  · rintro ⟨j, rfl⟩
    have hpos : 1 ≤ (cellProfile S).2.zeta j.castSucc := by
      have := (cellProfile S).2.zeta_strictAnti (Fin.castSucc_lt_last j)
      rw [(cellProfile S).2.zeta_last] at this
      omega
    refine SkewRibbonPeriod.mem_flagC_of_zeta hS j.castSucc hpos ?_
    have h1 := SkewRibbonPeriod.xi_le_span hS j.castSucc
    have h2 : (cellProfile S).2.zeta j.castSucc < (cellProfile S).2.xi j.castSucc := by
      have := (cellProfile S).2.r_pos j.castSucc
      have e : (cellProfile S).2.xi j.castSucc = (cellProfile S).2.zeta j.castSucc + (cellProfile S).2.r j.castSucc := rfl
      omega
    omega

end Flags

section LeftCap

variable {S : Diagram} (hS : IsConnectedSkew S)

include hS

theorem srcRows_lt_span (i : Fin (cellProfile S).1) : srcRows S i < (span S : ℤ) := by
  rw [SkewRibbonPeriod.span_eq_xi_zero hS]
  exact (cellProfile S).2.xi_strictAnti (Fin.succ_pos i)

theorem srcRows_injective : Function.Injective (srcRows S) := fun i j h =>
  Fin.succ_injective _ ((cellProfile S).2.xi_strictAnti.injective h)

theorem srcCols_injective : Function.Injective (srcCols S) := fun i j h =>
  Fin.castSucc_injective _ ((cellProfile S).2.zeta_strictAnti.injective h)


/-- **The source Jacobi--Trudi determinant is nonzero.** -/
theorem srcDet_ne_zero : (jtMatrix (srcRows S) (srcCols S)).det ≠ 0 :=
  det_jtMatrix_ne_zero (cellProfile S).2.minor_strictAnti.1 (cellProfile S).2.minor_strictAnti.2
    (fun i => (cellProfile S).2.zeta_le_xi_succ i)

/-- The left source solution at the diagonal value `ν`, as a function of the relative row
`x = I_i - (N - c)`, on the rows of the upper window `[N - c, N)`. -/
noncomputable def leftCapVec (S : Diagram) (c : ℤ) (x : ℤ) : HahnSeries ℤ LamK :=
  if 0 ≤ x ∧ x < c then
    -∑ i, if srcRows S i = (span S : ℤ) - c + x then
      nuScaleK (srcV (srcRows S) (srcCols S) (span S : ℤ) i) else 0
  else 0

theorem leftCapVec_of_row (c : ℤ) (i : Fin (cellProfile S).1)
    (h1 : (span S : ℤ) - c ≤ srcRows S i) :
    leftCapVec S c (srcRows S i - ((span S : ℤ) - c)) =
      -nuScaleK (srcV (srcRows S) (srcCols S) (span S : ℤ) i) := by
  have h2 := srcRows_lt_span hS i
  unfold leftCapVec
  rw [if_pos ⟨by omega, by omega⟩, neg_inj]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [if_pos (by ring)]
  · intro i' _ hne
    rw [if_neg]
    intro h
    exact hne (srcRows_injective hS (by rw [h]; ring))

theorem leftCapVec_eq_zero (c : ℤ) {x : ℤ} (hx : x ∉ Iplus S c) (hcS : c ≤ span S) :
    leftCapVec S c x = 0 := by
  unfold leftCapVec
  split_ifs with h
  · rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    intro hi
    apply hx
    refine mem_window.mpr ⟨?_, by omega, ?_⟩
    · rw [flagI_eq_image hS, Finset.mem_image]
      exact ⟨i, Finset.mem_univ _, by rw [hi]⟩
    · have := srcRows_lt_span hS i
      omega
  · rfl

/-- Reindexing a sum over the upper window by the source rows. -/
theorem sum_Iplus_eq (c : ℤ) {M : Type*} [AddCommMonoid M] (G : ℤ → M) :
    ∑ x ∈ Iplus S c, G x =
      ∑ i ∈ Finset.univ.filter (fun i => (span S : ℤ) - c ≤ srcRows S i),
        G (srcRows S i - ((span S : ℤ) - c)) := by
  have e : Iplus S c = (Finset.univ.filter (fun i => (span S : ℤ) - c ≤ srcRows S i)).image
      (fun i => srcRows S i - ((span S : ℤ) - c)) := by
    ext x
    rw [Finset.mem_image]
    constructor
    · intro hx
      obtain ⟨h1, h2, h3⟩ := mem_window.mp hx
      rw [flagI_eq_image hS, Finset.mem_image] at h1
      obtain ⟨i, -, hi⟩ := h1
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      have hi := (Finset.mem_filter.mp hi).2
      have := srcRows_lt_span hS i
      refine mem_window.mpr ⟨?_, by omega, by omega⟩
      rw [flagI_eq_image hS, Finset.mem_image]
      exact ⟨i, Finset.mem_univ _, by ring⟩
  rw [e, Finset.sum_image]
  intro i _ j _ h
  exact srcRows_injective hS (by simpa using h)

open CapTemplate in
/-- **The cap vector of the template is the head of the left source solution** (`eq:cap-high`,
`eq:source-truncations`).  For a template whose upper cap lists are the windows `U_cap`, `C_+` of
the connected source `S`, and any `a > c`, the scaled left source solution `-ν-scale(srcV)`
restricted to the rows `[N - c, N)`, in relative coordinates, solves the projection problem of the
anchored cap setup with right-hand side `capRhs`. -/
theorem leftCapVec_isProj (T : CapTemplate) (hA : T.ActiveUp) (hc : T.c ∈ T.I₀)
    (hrows : T.capRows = Ucap S T.c) (hcols : T.capCols = Cplus S T.c)
    (hcS : T.c ≤ span S) (a : ℤ)
    (hca : T.c < a) :
    (capSetup T hA hc).IsProj (ProjSetup.capRhs T.c) (leftCapVec S T.c) := by
  have hcI : T.c ∉ Iplus S T.c := fun h => absurd (Iplus_range hcS h).2 (lt_irrefl _)
  have hE : T.capCoreRows ∪ T.unitSet = Iplus S T.c := by
    have h1 := capRows_eq hc
    rw [hrows, Ucap] at h1
    have h2 := top_not_mem hc
    ext x
    by_cases hx : x = T.c
    · subst hx; simp only [h2, hcI]
    · have := congrArg (fun A => x ∈ A) h1
      simp only [Finset.mem_insert, hx, false_or, eq_iff_iff] at this
      exact this.symm
  have hF : T.capCoreCols ∪ T.unitSet = Cplus S T.c := (capCols_eq).symm.trans hcols
  refine ⟨fun i hi => leftCapVec_eq_zero hS T.c (by rw [← hE]; exact hi) hcS, fun j hj => ?_⟩
  change j ∈ T.capCoreCols ∪ T.unitSet at hj
  change ∑ i ∈ T.capCoreRows ∪ T.unitSet, leftCapVec S T.c i * hnu (i - j) = _
  rw [hF] at hj
  rw [hE]
  obtain ⟨h1, h2, h3⟩ := mem_window.mp hj
  rw [flagC_eq_image hS, Finset.mem_image] at h1
  obtain ⟨j', -, hj'⟩ := h1
  have hjc : j < T.c := (Cplus_range hcS (by rw [← hF] at *; exact hj)).2
  have hsys := nu_system_of_phys_left (srcRows S) (srcCols S)
    (fun i => (span S : ℤ) - a < srcRows S i)
    (srcV (srcRows S) (srcCols S) (span S : ℤ)) (srcW (srcCols S) (span S : ℤ))
    (fun j => hnu ((span S : ℤ) - srcCols S j))
    (fun j => by rw [nuScaleK_srcW]) j'
    (srcV_base (srcRows S) (srcCols S) (span S : ℤ) (srcDet_ne_zero hS) a j' (by omega))
  have hsub : ∑ i ∈ Finset.univ.filter (fun i => (span S : ℤ) - a < srcRows S i),
        hnu (srcRows S i - srcCols S j') * nuScaleK (srcV (srcRows S) (srcCols S) (span S : ℤ) i) =
      ∑ i ∈ Finset.univ.filter (fun i => (span S : ℤ) - T.c ≤ srcRows S i),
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
  have hrhs : hnu ((span S : ℤ) - srcCols S j') = cK (hK (T.c - j)) := by
    rw [hj', show (span S : ℤ) - ((span S : ℤ) - T.c + j) = T.c - j by ring,
      hnu_of_ne (by omega)]
  rw [hrhs] at hsys
  unfold ProjSetup.capRhs
  rw [← neg_inj, neg_neg, ← hsys, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := (Finset.mem_filter.mp hi).2
  rw [leftCapVec_of_row hS T.c i hi, show srcRows S i - ((span S : ℤ) - T.c) - j =
    srcRows S i - srcCols S j' by rw [hj']; ring]
  ring

theorem srcCols_pos (j : Fin (cellProfile S).1) : 1 ≤ srcCols S j := by
  have : srcCols S j ∈ flagC S := by
    rw [flagC_eq_image hS]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  exact (mem_flagC.mp this).1

/-- The right source solution at the diagonal value `ν`, as a function of the reflected relative
row `x = c - C_j`, on the columns of the lower window `[1, c]`. -/
noncomputable def rightCapVec (S : Diagram) (c : ℤ) (x : ℤ) : HahnSeries ℤ LamK :=
  if 0 ≤ x ∧ x < c then
    -∑ j, if c - srcCols S j = x then
      nuScaleK (srcU (srcRows S) (srcCols S) j) else 0
  else 0

theorem rightCapVec_of_col (c : ℤ) (j : Fin (cellProfile S).1) (h1 : srcCols S j ≤ c) :
    rightCapVec S c (c - srcCols S j) =
      -nuScaleK (srcU (srcRows S) (srcCols S) j) := by
  have h2 := srcCols_pos hS j
  unfold rightCapVec
  rw [if_pos ⟨by omega, by omega⟩, neg_inj]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [if_pos rfl]
  · intro j' _ hne
    rw [if_neg]
    intro h
    exact hne (srcCols_injective hS (by omega))

theorem rightCapVec_eq_zero (c : ℤ) {x : ℤ} (hx : x ∉ (Cminus S c).map (ProjSetup.refl c)) :
    rightCapVec S c x = 0 := by
  unfold rightCapVec
  split_ifs with h
  · rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    intro hj
    apply hx
    rw [ProjSetup.mem_map_refl]
    refine mem_window.mpr ⟨?_, by omega, ?_⟩
    · rw [flagC_eq_image hS, Finset.mem_image]
      exact ⟨j, Finset.mem_univ _, by omega⟩
    · omega
  · rfl

/-- Reindexing a sum over the reflected lower window by the source columns. -/
theorem sum_Cminus_eq (c : ℤ) {M : Type*} [AddCommMonoid M] (G : ℤ → M) :
    ∑ x ∈ (Cminus S c).map (ProjSetup.refl c), G x =
      ∑ j ∈ Finset.univ.filter (fun j => srcCols S j ≤ c), G (c - srcCols S j) := by
  rw [Finset.sum_map]
  have e : Cminus S c = (Finset.univ.filter (fun j => srcCols S j ≤ c)).image (srcCols S) := by
    ext x
    rw [Finset.mem_image]
    constructor
    · intro hx
      obtain ⟨h1, h2, h3⟩ := mem_window.mp hx
      rw [flagC_eq_image hS, Finset.mem_image] at h1
      obtain ⟨j, -, hj⟩ := h1
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      have hj := (Finset.mem_filter.mp hj).2
      have := srcCols_pos hS j
      refine mem_window.mpr ⟨?_, by omega, by omega⟩
      rw [flagC_eq_image hS, Finset.mem_image]
      exact ⟨j, Finset.mem_univ _, by omega⟩
  rw [e, Finset.sum_image]
  · rfl
  · intro i _ j _ h
    exact srcCols_injective hS h

open CapTemplate in
/-- **The cap vector of the reflected template is the head of the right source solution.**  For a
template whose lower cap lists are the windows `V_cap`, `I_-` of the connected source `S`, and any
`a > c`, the scaled right source solution `-ν-scale(srcU)` on the columns `[1, c]`, reflected by
`x ↦ c - x`, solves the projection problem of the anchored cap setup of the reflected template. -/
theorem rightCapVec_isProj (T : CapTemplate) (hA : T.reflectT.ActiveUp)
    (hc : T.reflectT.c ∈ T.reflectT.I₀)
    (hcols : T.lowCapCols = Vcap S T.c) (hrows : T.lowCapRows = Iminus S T.c)
    (a : ℤ) (hca : T.c < a) :
    (capSetup T.reflectT hA hc).IsProj (ProjSetup.capRhs T.c) (rightCapVec S T.c) := by
  have hcc : T.reflectT.c = T.c := rfl
  have hcI : T.c ∉ (Cminus S T.c).map (ProjSetup.refl T.c) := by
    rw [ProjSetup.mem_map_refl]
    intro h
    have := (mem_flagC.mp (mem_window.mp h).1).1
    simp at this
  have hE : T.reflectT.capCoreRows ∪ T.reflectT.unitSet = (Cminus S T.c).map (ProjSetup.refl T.c) := by
    have h1 := capRows_eq hc
    rw [reflectT_capRows, hcols, Vcap, Finset.map_insert, ProjSetup.refl_apply, sub_zero] at h1
    have h2 := top_not_mem hc
    rw [hcc] at h2
    rw [hcc] at h1
    ext x
    by_cases hx : x = T.c
    · subst hx; simp only [h2, hcI]
    · have := congrArg (fun A => x ∈ A) h1
      simp only [Finset.mem_insert, hx, false_or, eq_iff_iff] at this
      exact this.symm
  have hF : T.reflectT.capCoreCols ∪ T.reflectT.unitSet = (Iminus S T.c).map (ProjSetup.refl T.c) :=
    (capCols_eq).symm.trans (by rw [reflectT_capCols, hrows])
  refine ⟨fun i hi => rightCapVec_eq_zero hS T.c (by rw [← hE]; exact hi), fun j hj => ?_⟩
  change j ∈ T.reflectT.capCoreCols ∪ T.reflectT.unitSet at hj
  change ∑ i ∈ T.reflectT.capCoreRows ∪ T.reflectT.unitSet, rightCapVec S T.c i * hnu (i - j) = _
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
      ∑ j ∈ Finset.univ.filter (fun j => srcCols S j ≤ T.c),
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
  have hrhs : hnu (srcRows S i') = cK (hK (T.c - j)) := by
    rw [hi', hnu_of_ne (by omega)]
  rw [hrhs] at hsys
  unfold ProjSetup.capRhs
  rw [← neg_inj, neg_neg, ← hsys, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j' hj' => ?_
  have hj' := (Finset.mem_filter.mp hj').2
  rw [rightCapVec_of_col hS T.c j' hj', show T.c - srcCols S j' - j =
    srcRows S i' - srcCols S j' by rw [hi']; ring]
  ring

end LeftCap

end SkewRibbonPeriod.Response
