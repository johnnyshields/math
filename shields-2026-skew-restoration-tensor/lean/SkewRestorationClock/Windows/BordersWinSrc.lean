/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinSrc.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Windows.BordersWinCommon
import SkewRestorationClock.Windows.BordersWinFinal

/-!
# `ChainSource` from the ends of the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Every such source product is `U_E U_{E^*}` to this order by the extreme windows of
the composition.  This is also the intrinsic product of each matched child by function equality."

`Setting.SourceEnds` is the input: through degree `p - 1` all the forward ends of the source (the
parent and the boards of its occurrences) have the coefficients of one series `UF`, and all the
turned ends those of one series `UT` (the extreme windows of the composition).  Then
`Setting.chainSource_of_ends` produces `ChainSource` with `P = (UF UT)` truncated below `p`:

* (6a) a source border has the product `U_L U_R` of its two ends (`border_ends_idx` for the source),
  which is `UF UT` below `p`;
* (6b) a child of the mate has the same Schur function `± f` and the same `χ = f / ∂_{h_s} f` as a
  child of the source (`chi_eq_of_occ`), hence the same product `G` through degree `s`
  (`gOf_profile_eq`, `Ribbon.common_G`), which is `UF UT` below `p`;
* (6c) the coefficients of `UF`, `UT` below `p` are those of the ends of a source child, which are
  quotients of polynomials in `h_k`, `k < s`, by a nonzero denominator (`unitU_free_full`), so
  integral at `f`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  PowerSeries

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

/-- The inputs of the board of an occurrence of a profile: those of the board of the component. -/
theorem childBoard_unitU {n : ℕ} {P : Profile n} (O : ProfileOcc P f s) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (h : IsChildBoard O.mate k LY CY IY) :
    unitU s LY jtSeries =
        unitU (Prof.span (compProfile (O.flags.comp k hk)))
          (Prof.properPaddedInverse (compProfile (O.flags.comp k hk))) jtSeries ∧
      unitU s (antiT LY) jtSeries =
        unitU (Prof.span (compProfile (O.flags.comp k hk)).rotate)
          (Prof.properPaddedInverse (compProfile (O.flags.comp k hk)).rotate) jtSeries := by
  obtain ⟨hY, hCY, hIY⟩ := h
  have hs := O.e_eq k hk
  have hbQr : ∀ x ∈ window (OccFlags.Qr (profRows P) O.r O.e) (O.a (k + 1)) (O.e k + 1),
      O.a (k + 1) ≤ x ∧ x ≤ O.a (k + 1) + s := by
    intro x hx
    simp only [window, above, Finset.mem_filter] at hx
    omega
  have hbQc : ∀ x ∈ window (OccFlags.Qc (profCols P) O.r O.a) (O.a (k + 1)) (O.e k + 1),
      O.a (k + 1) ≤ x ∧ x ≤ O.a (k + 1) + s := by
    intro x hx
    simp only [window, above, Finset.mem_filter] at hx
    omega
  have hLY := winInv_eq_of_padded hY hbQr hbQc hIY hCY
  constructor
  · rw [← winFwd_child_eq O.flags hk hs]
    unfold winFwd
    rw [hLY]
  · rw [← winTurn_child_eq O.flags hk hs]
    unfold winTurn
    rw [hLY]

namespace Setting

variable (S : Setting p w s f P₁ P₂)

/-- **The ends of the source**: through degree `p - 1` every forward end of the source (the parent
and the boards of the occurrences) has the coefficients of `UF`, every turned end those of `UT`. -/
def SourceEnds : Prop :=
  ∃ UF UT : PowerSeries LambdaField,
    (∀ n < p, coeff n (unitU (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) = coeff n UF) ∧
    (∀ n < p, coeff n (unitU (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries) =
      coeff n UT) ∧
    ∀ k < S.O₁.r, ∀ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
      (CY IY : Finset (Fin (s + 1))), IsChildBoard S.O₁.mate k LY CY IY →
        ∀ n < p, coeff n (unitU s LY jtSeries) = coeff n UF ∧
          coeff n (unitU s (antiT LY) jtSeries) = coeff n UT

theorem exists_childBoard₁ {k : ℕ} (hk : k < S.O₁.r) :
    ∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
      IsChildBoard S.O₁.mate k LY CY IY := by
  obtain ⟨LY, CY, IY, hY, hC, hI⟩ := child_board_sel S.O₁.mate S.hs hk S.hd
    (S.O₁.mate_occ_eq hk)
  exact ⟨LY, CY, IY, hY, hC, hI⟩

theorem span_comp₁ {k : ℕ} (hk : k < S.O₁.r) :
    Prof.span (compProfile (S.O₁.flags.comp k hk)) = s := by
  have := span_compProfile (S.O₁.flags.comp k hk)
  have := S.O₁.e_eq k hk
  omega

theorem span_comp₂ {k : ℕ} (hk : k < S.O₂.r) :
    Prof.span (compProfile (S.O₂.flags.comp k hk)) = s := by
  have := span_compProfile (S.O₂.flags.comp k hk)
  have := S.O₂.e_eq k hk
  omega

/-- **`UF` and `UT` have integral coefficients below `p`** (6c). -/
theorem ends_loc (hps : p ≤ s) {UF UT : PowerSeries LambdaField}
    (hE : ∀ k < S.O₁.r, ∀ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
      (CY IY : Finset (Fin (s + 1))), IsChildBoard S.O₁.mate k LY CY IY →
        ∀ n < p, coeff n (unitU s LY jtSeries) = coeff n UF ∧
          coeff n (unitU s (antiT LY) jtSeries) = coeff n UT) :
    (∀ n < p, FLoc f (coeff n UF)) ∧ ∀ n < p, FLoc f (coeff n UT) := by
  have hr := S.O₁.r_pos
  obtain ⟨LY, CY, IY, hY⟩ := S.exists_childBoard₁ hr
  obtain ⟨hU, hT⟩ := childBoard_unitU S.O₁ hr hY
  have hsp := S.span_comp₁ hr
  have hsp' : Prof.span (compProfile (S.O₁.flags.comp 0 hr)).rotate = s := by
    rw [Domino.span_rotate_eq]; exact hsp
  constructor
  · intro n hn
    rw [← (hE 0 hr LY CY IY hY n hn).1, hU]
    obtain ⟨a, b, hb, ha, hb', h⟩ := unitU_free_full (compProfile (S.O₁.flags.comp 0 hr))
      (j := n) (by omega)
    rw [hsp] at ha hb'
    exact S.fLoc_of_free ⟨a, b, hb, ha, hb', h⟩
  · intro n hn
    rw [← (hE 0 hr LY CY IY hY n hn).2, hT]
    obtain ⟨a, b, hb, ha, hb', h⟩ := unitU_free_full (compProfile (S.O₁.flags.comp 0 hr)).rotate
      (j := n) (by omega)
    rw [hsp'] at ha hb'
    exact S.fLoc_of_free ⟨a, b, hb, ha, hb', h⟩

/-- **`ChainSource` from the ends of the source.** -/
theorem chainSource_of_ends (hps : p ≤ s) (hends : S.SourceEnds) : S.ChainSource := by
  obtain ⟨UF, UT, hF0, hT0, hE⟩ := hends
  obtain ⟨hLF, hLT⟩ := S.ends_loc hps hE
  refine ⟨truncP p (UF * UT), ?_, ?_, ?_⟩
  · -- (6c)
    intro n
    rw [coeff_truncP]
    split_ifs with hn
    · rw [coeff_mul]
      refine Subring.sum_mem (Sloc S.hf) fun x hx => ?_
      have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      exact (Sloc S.hf).mul_mem (hLF x.1 (by omega)) (hLT x.2 (by omega))
    · exact FLoc.zero S.hf
  · -- (6a)
    intro i hi m hm hgap L C I hZ hC hI n hn
    have hε := fun k (hk : k < S.O₁.r) => S.O₁.mate_occ_eq hk
    obtain ⟨hF, hFk, hTr, hTk⟩ := border_ends_idx S.O₁ S.hs S.hd hε hi hm hZ hC hI
    have hB : p ≤ min (m - s) (s + 1) := by omega
    have e1 : AgreeBelow p (unitU m L jtSeries) UF := by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · intro k hk
        rw [← hF0 k hk]; exact (hF rfl k (lt_of_lt_of_le hk hB)).symm
      · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        obtain ⟨LY, CY, IY, hY, hag⟩ := hFk k rfl
        intro j hj
        rw [← (hE k (by omega) LY CY IY hY j hj).1]
        exact (hag j (lt_of_lt_of_le hj hB)).symm
    have e2 : AgreeBelow p (unitU m (antiT L) jtSeries) UT := by
      rcases lt_or_eq_of_le hi with hlt | rfl
      · obtain ⟨LY, CY, IY, hY, hag⟩ := hTk hlt
        intro j hj
        rw [← (hE i hlt LY CY IY hY j hj).2]
        exact (hag j (lt_of_lt_of_le hj hB)).symm
      · intro k hk
        rw [← hT0 k hk]; exact (hTr rfl k (lt_of_lt_of_le hk hB)).symm
    have e3 : AgreeBelow p (gOf m jtSeries L) (UT * UF) := by
      unfold gOf; exact e2.mul e1
    rw [coeff_truncP, if_pos hn, mul_comm UF UT, e3 n hn, sub_self]
    exact FSmall.zero S.hf
  · -- (6b)
    intro k hk L C I hY n hn
    obtain ⟨LYs, CYs, IYs, hYs⟩ := S.exists_childBoard₁ S.O₁.r_pos
    obtain ⟨hUm, hTm⟩ := childBoard_unitU S.O₂ hk hY
    obtain ⟨hUs, hTs⟩ := childBoard_unitU S.O₁ S.O₁.r_pos hYs
    set Qm := compProfile (S.O₂.flags.comp k hk) with hQm
    set Qs := compProfile (S.O₁.flags.comp 0 S.O₁.r_pos) with hQs
    have hsm : Prof.span Qm = s := S.span_comp₂ hk
    have hss : Prof.span Qs = s := S.span_comp₁ S.O₁.r_pos
    have hmm : Prof.span Qm = Prof.span Qs := hsm.trans hss.symm
    have hw0 : 0 < Prof.span Qs := by rw [hss]; exact S.hs
    have hχ := chi_eq_of_occ Qm Qs (f := f) hmm hw0 (compProfile_schur_occ S.O₁ S.O₁.r_pos)
      (compProfile_schur_occ S.O₂ hk)
    have hG := gOf_profile_eq Qm Qs hmm hχ n (by omega)
    have hrotm : unitU (Prof.span Qm.rotate) (Prof.properPaddedInverse Qm.rotate) jtSeries =
        unitU (Prof.span Qm) (antiT (Prof.properPaddedInverse Qm)) jtSeries :=
      Domino.unitU_rotate Qm
    have hrots : unitU (Prof.span Qs.rotate) (Prof.properPaddedInverse Qs.rotate) jtSeries =
        unitU (Prof.span Qs) (antiT (Prof.properPaddedInverse Qs)) jtSeries :=
      Domino.unitU_rotate Qs
    have hgm : gOf s jtSeries L = gOf (Prof.span Qm) jtSeries (Prof.properPaddedInverse Qm) := by
      unfold gOf; rw [hUm, hTm, hrotm]
    have hgs : gOf s jtSeries LYs = gOf (Prof.span Qs) jtSeries (Prof.properPaddedInverse Qs) := by
      unfold gOf; rw [hUs, hTs, hrots]
    have e3 : AgreeBelow p (gOf s jtSeries LYs) (UT * UF) := by
      unfold gOf
      refine AgreeBelow.mul (fun j hj => (hE 0 S.O₁.r_pos LYs CYs IYs hYs j hj).2)
        (fun j hj => (hE 0 S.O₁.r_pos LYs CYs IYs hYs j hj).1)
    rw [coeff_truncP, if_pos hn, mul_comm UF UT, ← e3 n hn, hgs, ← hG, ← hgm, sub_self]
    exact FSmall.zero S.hf

/-- **`lem:windows`, second clause**, from the cut hypotheses and the ends of the source. -/
theorem windows_of_ends (h : S.ParentCuts) (hends : S.SourceEnds) :
    ∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells :=
  S.windows_of_parentCuts h (S.chainSource_of_ends h.1 hends)

end Setting

end SkewRestorationClock.Windows
