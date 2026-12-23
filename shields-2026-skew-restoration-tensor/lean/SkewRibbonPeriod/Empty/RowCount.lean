-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/RowCount.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/RowCount.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/RowCount.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.AreaLaw
import SkewGluing.CellProfile

/-!
# Rows of a connected skew diagram

Supports `lem:weighted-peeling` in `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps
and zero span remainder" (`app:empty`): the row-count law of an empty composition over a ribbon.

The rows of a connected skew diagram `D` are exactly the interval from `diagLo D (maxContent D)`
(the row of the northeast cell) to `diagHi D (minContent D)` (the row of the southwest cell).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

theorem mem_rowSet_iff {D : Diagram} {a : ℤ} : a ∈ rowSet D ↔ ∃ y, (a, y) ∈ D := by
  simp only [rowSet, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨x, y, h, rfl⟩; exact ⟨y, h⟩
  · rintro ⟨y, h⟩; exact ⟨a, y, h, rfl⟩

/-- Rows of a connected skew diagram form the interval between its northeast and southwest rows. -/
theorem rowSet_eq_Icc {D : Diagram} (hD : IsConnectedSkew D) :
    rowSet D = Finset.Icc (diagLo D (maxContent D)) (diagHi D (minContent D)) := by
  have hsh := isConnectedSkew_iff_diagonal.mp hD
  have hne := hD.2.1
  have hmax := maxContent_mem hne
  have hmin := minContent_mem hne
  obtain ⟨t, n, ht⟩ := hD.exists_rows
  have hrow : ∀ a, a ∈ rowSet D ↔ t ≤ a ∧ a ≤ t + n := fun a => by
    rw [mem_rowSet]; exact ht a
  ext a
  rw [Finset.mem_Icc]
  constructor
  · intro ha
    obtain ⟨y, hy⟩ := mem_rowSet_iff.mp ha
    have hk : y - a ∈ contents D := mem_contents_iff.mpr ⟨a, by simpa using hy⟩
    have h1 := (hsh.diagLo_anti hk hmax (le_maxContent hk)).1
    have h2 := (hsh.diagHi_anti hmin hk (minContent_le hk)).1
    have h3 := diagLo_le hy rfl
    have h4 := le_diagHi hy rfl
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    have e1 : diagLo D (maxContent D) ∈ rowSet D := mem_rowSet_iff.mpr ⟨_, diagLo_mem hmax⟩
    have e2 : diagHi D (minContent D) ∈ rowSet D := mem_rowSet_iff.mpr ⟨_, diagHi_mem hmin⟩
    rw [hrow] at e1 e2 ⊢
    omega

/-- The number of rows of a connected skew diagram. -/
theorem numRows_eq {D : Diagram} (hD : IsConnectedSkew D) :
    (numRows D : ℤ) = diagHi D (minContent D) - diagLo D (maxContent D) + 1 := by
  have hsh := isConnectedSkew_iff_diagonal.mp hD
  have hne := hD.2.1
  have hle : diagLo D (maxContent D) ≤ diagHi D (minContent D) := by
    have h1 := (hsh.diagLo_anti (minContent_mem hne) (maxContent_mem hne)
      (minContent_le (maxContent_mem hne))).1
    have := diagLo_le_diagHi (minContent_mem hne)
    omega
  unfold numRows
  rw [rowSet_eq_Icc hD, Int.card_Icc]
  omega

open Finset in
/-- A chain of windows of length `h + 1` whose starts decrease by at most `h + 1` per step covers
the whole interval between the extreme starts. -/
theorem biUnion_windows (s : ℤ → ℤ) (c0 cl h : ℤ) (hc : c0 ≤ cl)
    (hstep : ∀ c, c0 ≤ c → c < cl → s (c + 1) ≤ s c ∧ s c ≤ s (c + 1) + h + 1) :
    (Icc c0 cl).biUnion (fun c => Icc (s c) (s c + h)) = Icc (s cl) (s c0 + h) := by
  have hmono : ∀ n : ℕ, ∀ c, c0 ≤ c → c + n ≤ cl → s (c + n) ≤ s c := by
    intro n
    induction n with
    | zero => intro c _ _; simp
    | succ n ih =>
      intro c hc0 hcn
      have h1 := ih c hc0 (by push_cast at hcn; omega)
      have h2 := (hstep (c + n) (by omega) (by push_cast at hcn; omega)).1
      have : c + ((n + 1 : ℕ) : ℤ) = c + n + 1 := by push_cast; ring
      rw [this]; omega
  have hup : ∀ c, c0 ≤ c → c ≤ cl → s c ≤ s c0 := by
    intro c hc0 hcl
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c - c0 by omega)
    have := hmono n c0 le_rfl (by omega)
    have e : c0 + (n : ℤ) = c := by omega
    rwa [e] at this
  have hdown : ∀ c, c0 ≤ c → c ≤ cl → s cl ≤ s c := by
    intro c hc0 hcl
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ cl - c by omega)
    have := hmono n c hc0 (by omega)
    have e : c + (n : ℤ) = cl := by omega
    rwa [e] at this
  have hcover : ∀ n : ℕ, c0 + n ≤ cl → ∀ x, s (c0 + n) ≤ x → x ≤ s c0 + h →
      x ∈ (Icc c0 cl).biUnion (fun c => Icc (s c) (s c + h)) := by
    intro n
    induction n with
    | zero =>
      intro _ x h1 h2
      simp only [Nat.cast_zero, add_zero] at h1
      exact mem_biUnion.mpr ⟨c0, mem_Icc.mpr ⟨le_rfl, hc⟩, mem_Icc.mpr ⟨h1, by omega⟩⟩
    | succ n ih =>
      intro hn x h1 h2
      have e : c0 + ((n + 1 : ℕ) : ℤ) = c0 + n + 1 := by push_cast; ring
      rw [e] at h1 hn
      have hst := hstep (c0 + n) (by omega) (by omega)
      by_cases hx : s (c0 + n) ≤ x
      · exact ih (by omega) x hx h2
      · exact mem_biUnion.mpr ⟨c0 + n + 1, mem_Icc.mpr ⟨by omega, hn⟩,
          mem_Icc.mpr ⟨h1, by omega⟩⟩
  ext x
  simp only [mem_biUnion, mem_Icc]
  constructor
  · rintro ⟨c, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨(hdown c h1 h2).trans h3, by have := hup c h1 h2; omega⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ cl - c0 by omega)
    have e : c0 + (n : ℤ) = cl := by omega
    have := hcover n (by omega) x (by rw [e]; exact h1) h2
    simpa using this

/-- Cells of a ribbon sit in the row recorded by `diagLo` of their content. -/
theorem IsRibbon.row_eq {T : Diagram} (hT : GaugeExample.IsRibbon T) {d : ℤ × ℤ} (hd : d ∈ T) :
    d.1 = diagLo T (content d) := by
  have hk : content d ∈ contents T := content_mem_contents hd
  have h1 := diagLo_mem hk
  have h2 : (diagLo T (content d), diagLo T (content d) + content d).2 -
      (diagLo T (content d), diagLo T (content d) + content d).1 = content d := by simp
  have := IsRibbon.content_injOn hT h1 hd (by simp [content])
  have e := congrArg Prod.fst this
  exact e.symm

theorem IsRibbon.diagHi_eq {T : Diagram} (hT : GaugeExample.IsRibbon T) {k : ℤ}
    (hk : k ∈ contents T) : diagHi T k = diagLo T k := by
  have h := IsRibbon.row_eq hT (diagHi_mem hk)
  simpa [content] using h

theorem compose_empty_eq {ω : MarkedInner} (hω : ω.IsEmptyMark) {T : Diagram} (hT : T.Nonempty) :
    ω.compose T = T.biUnion (fun d => translate (ω.origin T d) ω.E) := by
  have hcase : ω.case = .a := hω.2.2
  unfold MarkedInner.compose
  rw [if_neg hT.ne_empty]
  have : T.filter (ω.SameRibbon T) = ∅ := by
    apply Finset.filter_false_of_mem
    intro d _ h
    have := h.2
    simp only [hcase] at this
  rw [this]; simp

/-- **Row-count law.**  For an empty mark on a connected inner `E` and a ribbon outer `T` of `m`
cells, the composite has `m (rows E - 1) + rows T` rows. -/
theorem numRows_compose_empty_ribbon {ω : MarkedInner} (hE : IsConnectedSkew ω.E)
    (hω : ω.IsEmptyMark) {T : Diagram} (hT : GaugeExample.IsRibbon T) :
    (numRows (ω.compose T) : ℤ) = (T.card : ℤ) * ((numRows ω.E : ℤ) - 1) + numRows T := by
  have hcase : ω.case = .a := hω.2.2
  have hTc := hT.1
  have hTne := hTc.2.1
  have hshE := isConnectedSkew_iff_diagonal.mp hE
  have hshT := isConnectedSkew_iff_diagonal.mp hTc
  have hEne := hE.2.1
  set L := diagLo ω.E (maxContent ω.E) with hL
  set h := diagHi ω.E (minContent ω.E) - L with hh
  have hnE := numRows_eq hE
  have hnT := numRows_eq hTc
  have hh0 : 0 ≤ h := by
    have := numRows_eq hE
    have h2 : (0 : ℤ) ≤ numRows ω.E := Int.natCast_nonneg _
    have hpos : 0 < numRows ω.E := by
      unfold numRows; exact Finset.card_pos.mpr (hEne.image _)
    omega
  have hmin1 : minContent ω.E - 1 ∉ contents ω.E := fun hm => by
    have := minContent_le hm; omega
  have hlo : diagLo ω.E (minContent ω.E) = diagHi ω.E (minContent ω.E) :=
    hshE.2.2.2.2 _ (minContent_mem hEne) (Or.inl hmin1)
  have hv1 : ω.v.1 = -h := by
    rw [hω.2.1]
    simp only [vH, Prod.fst_add, Prod.fst_sub, SkewGluing.ne, SkewGluing.sw]
    rw [hlo]; simp [hh, hL]
  have hor : ∀ d, (ω.origin T d).1 = content d * (-h) + d.1 := by
    intro d
    simp only [MarkedInner.origin, hcase, Prod.fst_add, Prod.smul_fst, eCell, smul_eq_mul, hv1]
    ring
  -- rows of the composite
  set c0 := minContent T
  set cl := maxContent T
  set ρ : ℤ → ℤ := fun c => diagLo T c with hρ
  set sfun : ℤ → ℤ := fun c => L + ρ c - c * h with hs
  have hcont : ∀ c, c ∈ contents T ↔ c0 ≤ c ∧ c ≤ cl := by
    intro c
    constructor
    · intro hc; exact ⟨minContent_le hc, le_maxContent hc⟩
    · rintro ⟨h1, h2⟩
      exact hshT.between (minContent_mem hTne) (maxContent_mem hTne) h1 h2
  have hrows : rowSet (ω.compose T) = (Finset.Icc c0 cl).biUnion
      (fun c => Finset.Icc (sfun c) (sfun c + h)) := by
    have hEr : ∀ r, r ∈ rowSet ω.E ↔ L ≤ r ∧ r ≤ L + h := by
      intro r
      rw [rowSet_eq_Icc hE, Finset.mem_Icc]
      simp only [hh]; constructor <;> intro hh' <;> constructor <;> linarith [hh'.1, hh'.2]
    ext x
    rw [mem_rowSet_iff, compose_empty_eq hω hTne, Finset.mem_biUnion]
    constructor
    · rintro ⟨y, hy⟩
      rw [Finset.mem_biUnion] at hy
      obtain ⟨d, hd, hmem⟩ := hy
      rw [SkewGluing.mem_translate] at hmem
      have hr : x - (ω.origin T d).1 ∈ rowSet ω.E := mem_rowSet_iff.mpr ⟨_, hmem⟩
      rw [hEr, hor] at hr
      have hdr := IsRibbon.row_eq hT hd
      refine ⟨content d, Finset.mem_Icc.mpr ?_, ?_⟩
      · exact ⟨minContent_le (content_mem_contents hd), le_maxContent (content_mem_contents hd)⟩
      · rw [Finset.mem_Icc]
        simp only [hs, hρ]
        rw [← hdr]
        constructor <;> nlinarith [hr.1, hr.2]
    · rintro ⟨c, hc, hx⟩
      rw [Finset.mem_Icc] at hc hx
      have hcT : c ∈ contents T := (hcont c).mpr hc
      have hd : (diagLo T c, diagLo T c + c) ∈ T := diagLo_mem hcT
      have hcd : content (diagLo T c, diagLo T c + c) = c := by simp [content]
      have hr : x - (ω.origin T (diagLo T c, diagLo T c + c)).1 ∈ rowSet ω.E := by
        rw [hEr, hor, hcd]
        simp only [hs, hρ] at hx
        constructor <;> nlinarith [hx.1, hx.2]
      obtain ⟨y', hy'⟩ := mem_rowSet_iff.mp hr
      refine ⟨y' + (ω.origin T (diagLo T c, diagLo T c + c)).2, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨_, hd, ?_⟩
      rw [SkewGluing.mem_translate]
      convert hy' using 1
      ext <;> simp
  have hstep : ∀ c, c0 ≤ c → c < cl → sfun (c + 1) ≤ sfun c ∧ sfun c ≤ sfun (c + 1) + h + 1 := by
    intro c h1 h2
    have hc : c ∈ contents T := (hcont c).mpr ⟨h1, by omega⟩
    have hc1 : c + 1 ∈ contents T := (hcont _).mpr ⟨by omega, h2⟩
    have hb := (hshT.2.2.2.1 (c + 1) hc1 (by simpa using hc)).1
    simp only [bitA, Finset.mem_insert, Finset.mem_singleton, add_sub_cancel_right] at hb
    have e : (c + 1) * h = c * h + h := by ring
    simp only [hs, hρ]
    rcases hb with hb | hb <;> constructor <;> nlinarith [hh0]
  have hle : c0 ≤ cl := minContent_le (maxContent_mem hTne)
  have hU := biUnion_windows sfun c0 cl h hle hstep
  have hspan := span_eq_of_isConnectedSkew hTc
  have hcardT : (T.card : ℤ) = cl - c0 + 1 := by
    have : T.card = span T := by
      unfold span contents
      exact (Finset.card_image_of_injOn (fun a ha b hb h => IsRibbon.content_injOn hT ha hb h)).symm
    rw [this]; exact hspan
  have hlo0 : diagHi T c0 = diagLo T c0 := IsRibbon.diagHi_eq hT (minContent_mem hTne)
  unfold numRows
  rw [hrows, hU, Int.card_Icc]
  unfold numRows at hnT hnE
  have e1 : (diagHi T (minContent T)) = diagLo T c0 := hlo0
  simp only [hs, hρ]
  have hnE' : ((rowSet ω.E).card : ℤ) = h + 1 := by rw [hnE]
  rw [hnE']
  rw [hnT, e1]
  have e2 : cl * h = c0 * h + (cl - c0) * h := by ring
  have e3 : (T.card : ℤ) * (h + 1 - 1) = (cl - c0 + 1) * h := by rw [hcardT]; ring
  rw [e3]
  have e4 : (cl - c0 + 1) * h = (cl - c0) * h + h := by ring
  push_cast
  have hanti := (hshT.diagLo_anti (minContent_mem hTne) (maxContent_mem hTne) hle).1
  have hval : L + diagLo T c0 - c0 * h + h + 1 - (L + diagLo T cl - cl * h) =
      (cl - c0 + 1) * h + (diagLo T c0 - diagLo T cl + 1) := by ring
  rw [hval, Int.toNat_of_nonneg]
  nlinarith

end SkewRibbonPeriod
