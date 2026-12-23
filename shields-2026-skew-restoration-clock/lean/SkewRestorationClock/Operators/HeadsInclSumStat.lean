/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.HeadsCornerStat
import SkewRestorationClock.Operators.SpanHeadInclMinus
import SkewRestorationClock.Operators.ConjFromCorner
import SkewRestorationClock.Operators.EnterHyps

/-!
# The inclusions at every internal head from one spanning head and a stationary source sum

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`).  **An alternative route, conditional on `SourceSumStat`; not the
argument of the paper.**

`SourceSumStat PF M p w`: the paired principal sum `F_i^+ + F_i^-` of the source (the principal
projection blocks of the two readings at the window `i p`) is the same at all internal windows `1 ≤
i < M`
(the paper: "the paired principal sums agree and are stationary by the source strip").

`incl_all_of_sumstat`: if the corner of the mate's plus window block at one internal index `s₀` is
nonzero (a spanning head), then, given `SourceSumStat`, the unordered pair of corners of the two
readings is the same at every internal index (the corner sums agree, `corner_projOp_blk`, and the
corners satisfy `∂ x = -x²`, `source_pair_stat`; the mate pair is the source pair,
`mate_corner_pair`).
So every internal head has a nonzero corner in some reading, and `lem_span_head_incl`,
`lem_span_head_incl_minus` give both inclusions `Incl` of `RibbonSelIncl` at every internal head,
with
the plus and the turned reading.  The conjugate hypotheses are discharged by `conj_of_corner`.

`SourceSumStat` is not true of every source: at sources whose slot bits at the internal windows are
not
constant it fails (the corner sum of the two readings changes from one window to the next, e.g. the
source
with columns `0,1,2,3,4,5,7`, rows `1,2,3,4,5,7,8`, `p = 2`, `M = 4`, `w = 0`).  What holds on every
source
tested is the weaker statement that the paired sum is constant modulo the multiples of `E_0`.  The
theorem
below therefore applies to sources satisfying `SourceSumStat` only.

Bins.  Proved: the statement below from its hypotheses.  Conditional on `SourceSumStat`, on the
heights of
the source word at the window boundaries, and on the source inclusions `hsrcIncl` at every internal
index in both readings.  Missing: `SourceSumStat` itself, and the case that no internal head spans.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- The paired principal sum of the source is the same at all internal windows. -/
def SourceSumStat {r : ℕ} (PF : Profile (r + 1)) (M p w : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i < M →
    blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (i * p) (i * p) (w + 1) +
        blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) (i * p) (i * p)
          (w + 1) =
      blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) p p (w + 1) +
        blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) p p (w + 1)

theorem pair_ne_zero_iff {a b c d : LambdaField} (h : (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :
    (a ≠ 0 ∨ b ≠ 0) ↔ (c ≠ 0 ∨ d ≠ 0) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Iff.rfl
  · tauto

set_option maxHeartbeats 1600000 in
/-- **The inclusions at every internal head, from one spanning head and `SourceSumStat`.** -/
theorem incl_all_of_sumstat {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (h1 : ∀ j, j < M → heightB PF.cells (j * p + w) = 1)
    (h2 : ∀ j, j < M → heightB PF.cells ((j + 1) * p - 1) = 1)
    (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < w)
    (hwin : ∀ i, i < M → i * p + (w + 1) ≤ Prof.span PF + 1)
    (hsrcIncl : ∀ i, 1 ≤ i → ∀ hi : i < M, ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w (i * p) (by have := hwin i hi; omega) (hwin i hi) CF IF ∧
      Incl w (Prof.span PF + 1 - (i * p + (w + 1))) (by omega) (by omega) CF IF ∧
      Incl w (i * p) (by have := hwin i hi; omega) (hwin i hi)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - (i * p + (w + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding))
    (hstat : SourceSumStat PF M p w) {s₀ : ℕ} (hs1 : 1 ≤ s₀) (hs2 : s₀ < M)
    (hcor : blk (hm ▸ Prof.properPaddedInverse PH) (s₀ * p) (s₀ * p) (w + 1) 0 (Fin.last w) ≠ 0) :
    ∀ i, 1 ≤ i → ∀ hi : i < M, ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      Incl w (i * p) (by have := hwin i hi; omega) (hwin i hi) CH IH ∧
      Incl w (i * p) (by have := hwin i hi; omega) (hwin i hi)
        (IH.map Fin.revPerm.toEmbedding) (CH.map Fin.revPerm.toEmbedding) := by
  intro i hi1 hi2
  have hi := hi2
  obtain ⟨hconjF, hconjH⟩ := conj_of_corner PF PH hS hm hw0 (hwin s₀ hs2) hcor
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨hF2, h0F2, hlF2⟩ := board_antiT hF h0F hlF
  have hcuts : ∀ j, j < M →
      (IsCut (Prof.properPaddedInverse PF) (j * p) ∧
        IsCut (Prof.properPaddedInverse PF) (j * p + (w + 1)) ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (j * p) ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (j * p + (w + 1))) ∧
      (IsCut (hm ▸ Prof.properPaddedInverse PH) (j * p) ∧
        IsCut (hm ▸ Prof.properPaddedInverse PH) (j * p + (w + 1)) ∧
        IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (j * p) ∧
        IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (j * p + (w + 1))) := by
    intro j hj
    obtain ⟨_, hF', hH'⟩ := head_cuts_of_heights PF PH hS hp hspan h1 h2 hj
    have e : j * p + w + 1 = j * p + (w + 1) := by omega
    rw [e] at hF' hH'
    exact ⟨hF', hH'⟩
  -- the mate pair is the source pair at every internal index
  have hmp : ∀ j, 1 ≤ j → j < M →
      ((blk (Prof.properPaddedInverse PF) (j * p) (j * p) (w + 1) 0 (Fin.last w) =
          blk (hm ▸ Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) ∧
        blk (antiT (Prof.properPaddedInverse PF)) (j * p) (j * p) (w + 1) 0 (Fin.last w) =
          blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (j * p) (j * p) (w + 1) 0 (Fin.last w)) ∨
      (blk (Prof.properPaddedInverse PF) (j * p) (j * p) (w + 1) 0 (Fin.last w) =
          blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (j * p) (j * p) (w + 1) 0 (Fin.last w) ∧
        blk (antiT (Prof.properPaddedInverse PF)) (j * p) (j * p) (w + 1) 0 (Fin.last w) =
          blk (hm ▸ Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w))) := by
    intro j hj1 hj2
    obtain ⟨⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ := hcuts j hj2
    exact mate_corner_pair hw0 (hwin j hj2) hF hH h0F h0H hlF hlH hK cF cF' cFa cFa' cH cH' cHa cHa'
  -- the source corner sums agree, hence the source pairs
  have hsp : ((blk (Prof.properPaddedInverse PF) (i * p) (i * p) (w + 1) 0 (Fin.last w) =
          blk (Prof.properPaddedInverse PF) (s₀ * p) (s₀ * p) (w + 1) 0 (Fin.last w) ∧
        blk (antiT (Prof.properPaddedInverse PF)) (i * p) (i * p) (w + 1) 0 (Fin.last w) =
          blk (antiT (Prof.properPaddedInverse PF)) (s₀ * p) (s₀ * p) (w + 1) 0 (Fin.last w)) ∨
      (blk (Prof.properPaddedInverse PF) (i * p) (i * p) (w + 1) 0 (Fin.last w) =
          blk (antiT (Prof.properPaddedInverse PF)) (s₀ * p) (s₀ * p) (w + 1) 0 (Fin.last w) ∧
        blk (antiT (Prof.properPaddedInverse PF)) (i * p) (i * p) (w + 1) 0 (Fin.last w) =
          blk (Prof.properPaddedInverse PF) (s₀ * p) (s₀ * p) (w + 1) 0 (Fin.last w))) := by
    obtain ⟨⟨cF, cF', cFa, cFa'⟩, -⟩ := hcuts i hi2
    obtain ⟨⟨dF, dF', dFa, dFa'⟩, -⟩ := hcuts s₀ hs2
    have hsum : ∀ j, 1 ≤ j → j < M →
        blk (Prof.properPaddedInverse PF) (j * p) (j * p) (w + 1) 0 (Fin.last w) +
          blk (antiT (Prof.properPaddedInverse PF)) (j * p) (j * p) (w + 1) 0 (Fin.last w) =
        blk (Prof.properPaddedInverse PF) p p (w + 1) 0 (Fin.last w) +
          blk (antiT (Prof.properPaddedInverse PF)) p p (w + 1) 0 (Fin.last w) := by
      intro j hj1 hj2
      obtain ⟨⟨c1, c2, c3, c4⟩, -⟩ := hcuts j hj2
      obtain ⟨⟨e1, e2, e3, e4⟩, -⟩ := hcuts 1 (by omega)
      have := congrFun (congrFun (hstat j hj1 hj2) 0) (Fin.last w)
      simp only [Matrix.add_apply] at this
      rw [corner_projOp_blk hF h0F (hwin j hj2) c1 c2, corner_projOp_blk hF2 h0F2 (hwin j hj2) c3
        c4,
        corner_projOp_blk hF h0F (by simpa using hwin 1 (by omega)) (by simpa using e1)
          (by simpa using e2),
        corner_projOp_blk hF2 h0F2 (by simpa using hwin 1 (by omega)) (by simpa using e3)
          (by simpa using e4)] at this
      exact this
    exact source_pair_stat hw0 (hwin i hi2) (hwin s₀ hs2) hF h0F hlF cF cF' cFa cFa' dF dF' dFa dFa'
      ((hsum i hi1 hi2).trans (hsum s₀ hs1 hs2).symm)
  -- a nonzero corner at `s₀` gives one at `i`
  have hne : blk (hm ▸ Prof.properPaddedInverse PH) (i * p) (i * p) (w + 1) 0 (Fin.last w) ≠ 0 ∨
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (i * p) (i * p) (w + 1) 0 (Fin.last w) ≠ 0 :=
        by
    have a0 := (pair_ne_zero_iff (hmp s₀ hs1 hs2)).mpr (Or.inl hcor)
    have a1 := (pair_ne_zero_iff hsp).mpr a0
    exact (pair_ne_zero_iff (hmp i hi1 hi2)).mp a1
  rcases hne with hc | hc
  · obtain ⟨CH₂, IH₂, hH₂, i1, i3, -⟩ := lem_span_head_incl PF PH hS hp hspan h1 h2 hi1 hi2 hm hw0
      (hwin i hi2) hconjF hconjH hc (hsrcIncl i hi1 hi2)
    exact ⟨CH₂, IH₂, hH₂, i1, i3⟩
  · obtain ⟨CH₂, IH₂, hH₂, i1, i3, -⟩ := lem_span_head_incl_minus PF PH hS hp hspan h1 h2 hi1 hi2 hm
      hw0 (hwin i hi2) hconjF hconjH hc (hsrcIncl i hi1 hi2)
    exact ⟨CH₂, IH₂, hH₂, i1, i3⟩

/-- **`SourceSumStat` from the first rows.**  The rows `≥ 1` of the principal projection blocks of
the source
at an internal window are those of the initial window in both readings (`proj_blk_row_eq`, from the
source inclusions `hsrcIncl`), so the paired sum is stationary as soon as its first row is.  The
strip
(`ext_proj_row_agree`: nongrid rows of two boards at the same coordinates) is not needed for the
rows. -/
theorem sourceSumStat_of_firstRow {r : ℕ} (PF : Profile (r + 1)) {M p w : ℕ} (hp : 1 ≤ p)
    (hspan : Prof.span PF = M * p + w)
    (h1 : ∀ j, j < M → heightB PF.cells (j * p + w) = 1)
    (h2 : ∀ j, j < M → heightB PF.cells ((j + 1) * p - 1) = 1)
    (hwin : ∀ i, i < M → i * p + (w + 1) ≤ Prof.span PF + 1)
    (hsrcIncl : ∀ i, 1 ≤ i → ∀ hi : i < M, ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w (i * p) (by have := hwin i hi; omega) (hwin i hi) CF IF ∧
      Incl w (Prof.span PF + 1 - (i * p + (w + 1))) (by omega) (by omega) CF IF ∧
      Incl w (i * p) (by have := hwin i hi; omega) (hwin i hi)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - (i * p + (w + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding))
    (hM : 2 ≤ M)
    (hfirst : ∀ i, 1 ≤ i → i < M → ∀ j : Fin (w + 1),
      (blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (i * p) (i * p) (w + 1) +
        blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) (i * p) (i * p)
          (w + 1)) 0 j =
      (blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) p p (w + 1) +
        blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) p p (w + 1)) 0 j)
          :
    SourceSumStat PF M p w := by
  have hF := Prof.isPaddedInverse_properPaddedInverse PF
  have h0F := Prof.properPadded_zero_notMem PF
  have hlF := Prof.properPadded_last_notMem PF
  obtain ⟨hF2, h0F2, hlF2⟩ := board_antiT hF h0F hlF
  have hcut : ∀ j, j < M →
      IsCut (Prof.properPaddedInverse PF) (j * p) ∧
      IsCut (Prof.properPaddedInverse PF) (j * p + w + 1) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (j * p) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (j * p + w + 1) := fun j hj =>
    head_cuts_source PF hp hspan h1 h2 hj
  have hc0 := hcut 0 (by omega)
  simp only [zero_mul, zero_add] at hc0
  have hrows : ∀ i, 1 ≤ i → ∀ (hi : i < M), ∀ i' : Fin (w + 1), i' ≠ 0 → ∀ j,
      (blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (i * p) (i * p) (w + 1) +
        blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) (i * p) (i * p)
          (w + 1)) i' j =
      (blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) 0 0 (w + 1) +
        blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) 0 0 (w + 1))
        i' j := by
    intro i hi1 hi i' hi' j
    obtain ⟨c1, c2, k1, k2⟩ := hcut i hi
    have e : i * p + w + 1 = i * p + (w + 1) := by omega
    rw [e] at c2 k2
    obtain ⟨s1, s2, s3, s4⟩ := hsrcIncl i hi1 hi _ _ hF
    have r1 := proj_blk_row_eq hF hF2 h0F h0F2 (hwin i hi) c1 c2 hc0.2.1 s1.1 s1.2 i' hi' j
    have hF3 : IsPaddedInverse (mulMat (Prof.span PF) jtSeries)
        (antiT (antiT (Prof.properPaddedInverse PF))) (Finset.univ.image (Prof.properCol PF))
        (Finset.univ.image (Prof.properRow PF)) := by rw [antiT_antiT]; exact hF
    have r2 := proj_blk_row_eq (L := antiT (Prof.properPaddedInverse PF)) hF2 hF3 h0F2
      h0F (hwin i hi) k1 k2 hc0.2.2.2 s3.1 s3.2 i' hi' j
    rw [Matrix.add_apply, Matrix.add_apply, r1, r2]
  intro i hi1 hi2
  have hi' := hi2
  ext a b
  by_cases ha : a = 0
  · subst ha; exact hfirst i hi1 hi2 b
  · have := hrows i hi1 hi' a ha b
    have h1' := hrows 1 le_rfl (by omega) a ha b
    simp only [one_mul] at h1'
    exact this.trans h1'.symm

end SkewRestorationClock.Operators
