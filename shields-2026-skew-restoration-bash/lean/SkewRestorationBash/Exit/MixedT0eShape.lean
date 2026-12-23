/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedShapeBalanced
import SkewRestorationBash.Exit.MixedMarkedReturnFinal
import SkewRestorationBash.Exit.MixedSourceCapFlags
import SkewRestorationBash.Exit.RibbonMixedCovered

/-!
# The mixed exit at the extreme contacts, all-east (`rs:extreme-mixed-contacts`)

The class is a case-(c) chart with empty interior, three or more grids, no live interior step, and
middle phases \(t=0\), \(s=w\) (no lower tail and no upper tail on the marked residues): the largest
class of case-(c) marks, and outside the covered shape, which requires \(0<t\). `MixedT0eShape` is
the shape, and `ribbon_mixed_exit_t0e` is the chart exit from three named statements,
`MixedT0eUpper`, `MixedT0eMarked` and `MixedT0ePrivate`, each carrying the steps of the paper that
do not transfer.

## The smallest literal instance (checked by `scripts/check_mixed_t0e_shape.py`)

\(E=\{(0,1),(1,1),(2,0),(2,1),(3,0)\}\), \(W=\{(2,0),(3,0)\}\), \(v=(-2,1)\): \(p=3\), \(w=2\),
phases \((s,t)=(2,0)\), closed mark flags \(\beta_X(W)=\{1,2\}\), \(\beta_Y(W)=\{0,1\}\). With the
horizontal row of \(M=3\) cells, \(F=D\circ E\) has span \(Mp+w=11\), and its zero board has rows
equal to columns, both \(\{1,3,4,6,7,9,10\}\) (every flag a double). The forward first cap has rows
and columns \(\{1\}\) (the mark's flags with row \(s=2\) and column \(0\) deleted, so no row at
\(w\)); the turned first cap has rows and columns \(\{1,2\}\) (a row and a column at \(w\)). Both
square cuts before \(w+1\) hold, and neither cap has a reader start. A board with positive
components: \(p=4\), \(w=3\), nine cells, zero board rows \(\{2,4,6,8,10,12,14\}\) and columns
\(\{1,4,5,8,9,12,13\}\), forward cap \((\{2\},\{1\})\), turned cap \((\{2,3\},\{1,3\})\).

On the source read as its own mate and as its own half-turn, the interior bands agree in each
reading, the band at site 1 differs from that at site 0 only in row 0, the sum of the two
outer-stride first-row connection differences is \(0\) at every positive offset and \(-2\) at offset
zero (the gradient \(-1\) of the paper, \(+1\) for the half-turn), and the average of the strides
\(1\) and \(M-1\) is \(0\) at every positive offset and \(-1\) at offset zero.

## The paper's steps for this class, and what each reuses or lacks

1. *Physical cuts and the paired whole.* Square cuts before \(jp+w+1\) and \((j+1)p\) in both
   readings, and \(Q_H^-+Q_H^+=Q_F^-+Q_F^+\). **Reused**: `ordinary_one_tail_original_grid`,
   `no_tail_q_pair`. Neither reads the phases.
2. *True caps.* The first forward cap is the mark's closed flags with row \(s\) and column \(0\)
   deleted; the first turned cap is the reflection of the column flags in its rows and of the row
   flags with \(t\) adjoined and row \(w\) deleted in its columns. **Reused**:
   `mixed_c_source_cap_flags` (premise `hph` only). **Fails at the extreme contacts**: \(s=w\)
   deletes the terminal row from the forward cap, and \(t=0\) puts a column at \(w\) beside the row
   at \(w\) in the turned cap, so neither cap has a `BlockCorner.ReaderStart`
   (`mixed_t0e_no_forward_readerStart`, `mixed_t0e_no_turned_readerStart`), `MixedCoveredReaders` is
   false, and a chart of the shape is not covered (`mixedT0e_not_covered`). Every lemma of the owner
   chain with a premise `hcf`, `hct`, `htf`, `hst`, `hlt` or `0 < t` is therefore unavailable:
   `BlockCorner.source_terminal_prime`, `mixed_owner_spec`, `mixed_cap_head_starts_*`,
   `mixed_hexact_of_lists_*`, `mixed_owner_package_*`, `mixed_c_hupper_*`, `mixed_corner_regular_*`,
   `mixed_marked_exclusion`, `mixed_c_marked_gradient_of_excluded_*` and `mixed_private_excluded_*`.
   The owner order \(c_f<c_t\) has no content, both starts being absent, and there is no terminal
   prime of span \(w-c\) whose residue could carry a gradient: the argument of the paper is
   pole-free here.
3. *Endpoint choices.* "The cap row equation gives \(\partial_{h_w}c=-z^w\)"; the actual \((w,w)\)
   derivative at \(h_p\) alone gives the regular sum with every live bit zero, and the endpoint
   allocations are native. The content used downstream is the upper agreement: the band at site 1
   differs from that at site 0 only in row 0. **Named premise** `MixedT0eUpper`. The covered chain
   obtains it from the compensated trace, which needs the reader starts.
4. *Marked interiors, all-east longest Hall strip.* The scalar connection is zero at positive
   offsets and \(-1\) at zero; positive components are stationary and detached units do not
   decrease, and the paired rank sums \(m_j+m_{M-j}=2m_F\) with the unweighted and weighted Hall
   comparisons exclude every drift, so the units are stationary. **Reused**:
   `mixed_c_marked_stationary_of_gradient` and `mixed_c_stationary_inputs_of_gradient`, which read
   only `hph`, the all-east bits and \(3\le M\); the greatest index of the gradient is \(0\), so the
   owner-offset exclusion becomes the exclusion at offset \(0\). **Named premise** `MixedT0eMarked`:
   vanishing of the connection sum at positive offsets (first conjunct) and the exclusion at offset
   \(0\) (second conjunct, the Hall strip).
5. *Marked return.* **Reused**: `mixed_marked_return_of_upper` (no `0 < t`, no reader start),
   assembled in `mixedT0eReturn_of_upper_marked`.
6. *Private unit return.* "The two extreme spacings cancel the positive connections because physical
   reflection gives \(\delta_{M-t}=-\delta_t\)"; at zero only binary detached units vary, and the
   fixed-unit trace with the bias \(-1\) and the polarized identity make them stationary.
   **Reused**: `mixedShapeBalanced_of_excluded`; the asymmetric branch is
   `mixed_private_stationary_of_asymmetric_seats`, which needs neither a phase nor a reader start.
   **Named premise** `MixedT0ePrivate`: vanishing of `privateAvgGradient` at positive offsets and
   the exclusion at offset \(0\) on the private bands.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The extreme all-east shape of a case-(c) chart**: three or more grids, no live interior step,
and every middle phase pair of the mark is \(t=0\), \(s=w\).  The charts of this shape are the
class T0e of case (c) outside the covered shape. -/
def MixedT0eShape (χ : Chart) : Prop :=
  χ.ω.case = .c ∧ 3 ≤ span χ.D ∧
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false) ∧
    ∀ s t : ℤ, χ.ω.IsPhases s t → t = 0 ∧ s = (χ.ω.width : ℤ)

/-- **The upper agreement at the extreme contacts** (step 3).  For a chart of the shape and any mate
\(H\) of the same whole, the actual band at site 1 of the forward reading differs from the band at
site 0 only in row 0 on and above the diagonal.  True of the source (script
`check_mixed_t0e_shape.py`); the paper's route is the \((w,w)\) derivative at \(h_p\) and the cap
equation, in place of the compensated trace of the covered chain. -/
def MixedT0eUpper : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → RibbonMixedCase χ →
    MixedT0eShape χ →
    ∀ {N : ℕ} (hH : IsConnectedSkew H) (hNH : span H = N + 1),
      ∀ i k : Fin (χ.ω.width + 1), i ≠ 0 → i ≤ k →
        (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
          oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) i k = 0

/-- **The marked gradient at the extreme contacts** (step 4).  The sum of the first-row connection
differences of the two readings at the two outer interior strides vanishes at every positive offset
(it is \(-2\) at offset zero for the source), and a change of the interior marked windows at offset
zero is excluded: if every adjacent difference is supported on the diagonal, none changes there. 
The
second conjunct is the all-east longest Hall strip of the paper. -/
def MixedT0eMarked : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → RibbonMixedCase χ →
    MixedT0eShape χ →
    ∀ {N : ℕ} (hH : IsConnectedSkew H) (hNH : span H = N + 1),
      (∀ q : ℕ, 0 < q →
        (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) q 0) +
          (noTailConnection (oneTailOriginalRead H hH hNH false)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0) = 0) ∧
      BalancedOffsetExcluded
        (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
          (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) (span χ.D - 1) 0

/-- **The private gradient at the extreme contacts** (step 6).  The average of the first-row
connection
differences at the strides \(1\) and \(M-1\) vanishes at every positive offset (it is \(-1\) at
offset zero for the source), and a change of the private windows at offset zero is excluded. -/
def MixedT0ePrivate : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → RibbonMixedCase χ →
    MixedT0eShape χ →
    ∀ {N : ℕ} (hH : IsConnectedSkew H) (hNH : span H = N + 1),
      (∀ q : Fin (χ.ω.width + 1), 0 < q.val → privateAvgGradient χ H hH hNH q = 0) ∧
      BalancedOffsetExcluded
        (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
          (χ.ω.width + 1 + j * χ.ω.period.toNat) (χ.ω.period.toNat - χ.ω.width - 1))
        (span χ.D) 0

/-- The exclusion of the private gradient on the extreme shape from `MixedT0ePrivate`. -/
theorem mixedT0eExcluded_of_private (hP : MixedT0ePrivate) :
    MixedShapeExcluded MixedT0eShape := by
  intro F H χ hχ hH hs hI hmix hshape N hH' hNH
  obtain ⟨hpos, hex⟩ := hP F H χ hχ hH hs hI hmix hshape hH' hNH
  intro B hB hne habove
  have hB0 : B = 0 := by
    by_contra hB0
    exact hne (hpos ⟨B, by omega⟩ (Nat.pos_of_ne_zero hB0))
  subst hB0
  exact hex

/-- The balanced private stationarity on the extreme shape. -/
theorem mixedT0eBalanced_of_private (hP : MixedT0ePrivate) :
    MixedShapeBalanced MixedT0eShape :=
  mixedShapeBalanced_of_excluded (mixedT0eExcluded_of_private hP)

set_option maxHeartbeats 3200000 in
-- The chart-level facts are rederived in one proof, as for the covered shape.
/-- **The marked return on the extreme shape**, from the upper agreement and the marked gradient. -/
theorem mixedT0eReturn_of_upper_marked (hU : MixedT0eUpper) (hG : MixedT0eMarked) :
    MixedShapeReturn MixedT0eShape := by
  classical
  intro F H χ hχ hH hs hI hmix hP
  obtain ⟨hc, hM3, hAE, hph0⟩ := hP
  have hωn : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hmix.1⟩
  obtain ⟨s, t, hph⟩ := hωn.exists_phases
  obtain ⟨v, hv⟩ := hχ.2.1
  have hv' : F = translate v (χ.ω.compose χ.D) := hv
  have hχ₀ : χ.IsSourceMinimal (χ.ω.compose χ.D) :=
    isSourceMinimal_of_translate (v := v) (by rwa [← hv'])
  have hF₀ : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ₀
  have hEq₀ : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    have h := hs
    rw [hv', cellSchur_translate] at h
    exact h
  obtain ⟨N, hNF⟩ : ∃ N, span (χ.ω.compose χ.D) = N + 1 :=
    ⟨span (χ.ω.compose χ.D) - 1, by have := span_pos hF₀; omega⟩
  have hNH : span H = N + 1 := (span_eq_of_cellSchur_eq hF₀ hH hEq₀).symm.trans hNF
  have hFTop := cells_top_of_span hF₀ hNF
  have hshape : MixedT0eShape χ := ⟨hc, hM3, hAE, hph0⟩
  have hupper := hU F H χ hχ hH hs hI hmix hshape hH hNH
  obtain ⟨hpos, hex0⟩ := hG F H χ hχ hH hs hI hmix hshape hH hNH
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ₀ hmix.1 hI hH hEq₀
  have hgrid : ∀ τ : Bool,
      OrdinaryRibbonGridCuts (oneTailOriginalRead H hH hNH τ).diagram (span χ.D)
        χ.ω.period.toNat χ.ω.width := by
    intro τ; cases τ
    · exact cH
    · exact cHr
  let grad : ℕ → CohField := fun q =>
    ((noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) q 0) +
      (noTailConnection (oneTailOriginalRead H hH hNH false)
          ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true)
          ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0)) / 2
  have hBias : ∀ q, (noTailConnection (oneTailOriginalRead H hH hNH false)
        (1 * χ.ω.period.toNat) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) q 0) +
      (noTailConnection (oneTailOriginalRead H hH hNH false)
          ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true)
          ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0) = 2 * grad q := by
    intro q
    simp only [grad]
    field_simp
  have hgz : ∀ q, χ.ω.width < q → grad q = 0 := by
    intro q hq
    have hz : ∀ (e : ℕ), (∀ τ : Bool, HasPhysicalSquareCutBefore
        (oneTailOriginalRead H hH hNH τ).diagram (e + χ.ω.width + 1)) →
        noTailConnection (oneTailOriginalRead H hH hNH false) e q 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) e q 0 = 0 := by
      intro e he
      rw [noTailConnection_zero_of_cut _ hq (he false), noTailConnection_zero_of_cut _ hq (he true),
        sub_zero]
    simp only [grad]
    rw [hz (1 * χ.ω.period.toNat) (fun τ => by simpa using (hgrid τ).2 1 (by omega)),
      hz ((span χ.D - 1 - 1) * χ.ω.period.toNat)
        (fun τ => (hgrid τ).2 (span χ.D - 1 - 1) (by omega))]
    simp
  have hex : ∀ B, B ≤ χ.ω.width → grad B ≠ 0 → (∀ q, B < q → grad q = 0) →
      BalancedOffsetExcluded
        (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
          (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) (span χ.D - 1) B := by
    intro B hB hne habove
    have hB0 : B = 0 := by
      by_contra hB0
      apply hne
      have := hpos B (Nat.pos_of_ne_zero hB0)
      simp only [grad]
      rw [this]
      simp
    subst hB0
    exact hex0
  obtain ⟨-, hstat⟩ := mixed_c_stationary_inputs_of_gradient hχ₀ hmix.1 hc hI hph hF₀ hNF hH hEq₀
    hNH hAE hM3 grad hBias hgz hex
  have hAll := mixed_c_marked_stationary_of_gradient hχ₀ hmix.1 hc hI hph hF₀ hNF hH hEq₀ hNH hAE
    grad hBias hgz hex
  exact mixed_marked_return_of_upper hχ₀ hmix.1 hc hI hph hF₀ hNF hFTop hH hEq₀ hNH hAE
    (by omega) hstat hAll hupper

/-- **The mixed exit on the extreme all-east shape**, from the three named statements. -/
theorem ribbon_mixed_exit_t0e (hU : MixedT0eUpper) (hG : MixedT0eMarked) (hP : MixedT0ePrivate)
    {F H : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hmix : RibbonMixedCase χ) (hshape : MixedT0eShape χ) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H :=
  ribbon_mixed_exit_of_shape (mixedT0eReturn_of_upper_marked hU hG) (mixedT0eBalanced_of_private hP)
    hχ hH hs hI hmix hshape

/-- The balance of a cap at its terminal position is zero when both lists carry it. -/
theorem mixed_t0e_bal_last {w : ℕ} (S T : Finset (Fin (w + 1))) (hS : Fin.last w ∈ S)
    (hT : Fin.last w ∈ T) :
    LastComponent.bal (S.map Fin.valEmbedding) (T.map Fin.valEmbedding) w = 0 := by
  have key : ∀ U : Finset (Fin (w + 1)), Fin.last w ∈ U →
      (U.map Fin.valEmbedding).filter (fun x => w ≤ x) = {w} := by
    intro U hU
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Fin.valEmbedding_apply, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, h⟩
      have := i.isLt
      omega
    · intro hx
      exact ⟨⟨Fin.last w, hU, by simp [hx]⟩, by omega⟩
  unfold LastComponent.bal
  rw [key S hS, key T hT]
  simp

/-- At the extreme contacts the forward cap has no row at the terminal position, so it has no
reader start. -/
theorem mixed_t0e_no_forward_readerStart {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (hsw : s = (χ.ω.width : ℤ))
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hwN : χ.ω.width < N + 1)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    (cf : Fin (χ.ω.width + 1)) :
    ¬ BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf := by
  intro h
  obtain ⟨h1, -, -, -⟩ := mixed_c_source_cap_flags hχ hW hc hph hF hNF hFTop hwN hcut hcutr
  have hm : ((χ.ω.width : ℕ) : ℤ) ∈
      (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut).rows.image
        (fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) :=
    Finset.mem_image.mpr ⟨Fin.last _, h.row, by simp⟩
  beta_reduce at h1
  rw [h1] at hm
  have := (Finset.mem_erase.mp hm).1
  exact this hsw.symm

/-- At the extreme contacts the turned cap carries a unit at the terminal position, so it has no
reader start. -/
theorem mixed_t0e_no_turned_readerStart {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht : t = 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hwN : χ.ω.width < N + 1)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    (ct : Fin (χ.ω.width + 1)) :
    ¬ BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct := by
  intro h
  obtain ⟨-, -, -, h4⟩ := mixed_c_source_cap_flags hχ hW hc hph hF hNF hFTop hwN hcut hcutr
  have hw0 : 0 < χ.ω.width := by
    have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
    exact hω.1.width_pos_of_nonempty hW
  have hcol : Fin.last χ.ω.width ∈
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr).cols := by
    have hm : ((χ.ω.width : ℕ) : ℤ) ∈
        (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr).cols.image
          (fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) := by
      beta_reduce at h4
      rw [h4, mem_mixedReflectFlags]
      simp only [sub_self]
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_insert.mpr (Or.inl ?_)⟩
      · have : ((χ.ω.width : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hw0.ne'
        omega
      · omega
    obtain ⟨i, hi, hiv⟩ := Finset.mem_image.mp hm
    have : i = Fin.last _ := Fin.ext (by exact_mod_cast hiv)
    rwa [this] at hi
  have hb := h.balpos χ.ω.width h.lt le_rfl
  rw [mixed_t0e_bal_last _ _ h.row hcol] at hb
  exact lt_irrefl _ hb

/-- A chart of the extreme shape is not covered: the covered shape requires a positive lower phase.
-/
theorem mixedT0e_not_covered {χ : Chart} (hω : χ.ω.IsLegalNonempty) (hshape : MixedT0eShape χ) :
    ¬ MixedCovered χ := by
  obtain ⟨s, t, hph⟩ := hω.exists_phases
  obtain ⟨ht, -⟩ := hshape.2.2.2 s t hph
  rintro (hcov | hcov)
  · rcases hcov with ⟨-, -, -, hr⟩ | ⟨-, -, -, hr⟩
    · have := (hr hph).1
      omega
    · have := (hr hph).1
      omega
  · have hd : χ.rotate.ω.case = .d := by
      change χ.ω.case.rotate = .d
      rw [hshape.1]; rfl
    rcases hcov with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [hd] at h1 <;> exact absurd h1 (by decide)

end SkewRestorationBash
