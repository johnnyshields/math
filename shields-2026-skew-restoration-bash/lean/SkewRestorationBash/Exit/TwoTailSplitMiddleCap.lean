/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MarkedStationary
import SkewRestorationBash.Exit.BalancedPrivateExclusion
import SkewRestorationBash.Exit.TwoTailSplitMiddleBand
import SkewRestorationBash.Exit.TwoTailSplitEqMarkedWide
import SkewRestorationBash.Exit.TwoTailSplitEqMarkedDistinct
import SkewRestorationBash.Exit.TwoTailSplitEqMarkedSame

/-!
# The middle band at the cap against the first pin

The paper's middle-window response treats the cap as the endpoint `0` of the grid `0 ≤ j ≤ M` of
middle blocks `J_j = jp + J`, `J = [B + 1, c - 1]`, `B = w - cf`, `c = cf`.  The interior bands
(`tts_SplitZeroMarkEqual`, pins `1 ≤ j < M`) are one family of full windows of width `w + 1`; this
file adds the one missing step, the cap against the first pin on the middle block alone, so that
`TtsSplitZeroMarkEqualWide` follows (`tts_SplitZeroMarkEqualWide_of_cap`).

## How the middle band at the cap is derived

* **Not by adding the cap to the full-width family.**  The double-residue machinery
  (`private_local_double_residue`, `window_diag_locals`) takes a window start `0 < a`, and the cap
  window has start `0`: it contains the unit raw `h_0 = 1`, which is not a free letter.  The cap
  window of the source is also not constant against the pin window at full width, because the pin
  window has the contacts `t` (leading block) and `s` (trailing block) removed.
* **Not by the pair identity alone.**  The sum of the two readings of the mate is the sum of the two
  readings of the source in every window; with the source middle window the same at the cap and at
  the pin, the two mate readings have opposite changes there, and one reading still has to vanish.
* **By the pair of middle windows.**  The middle block `J_j` of the window at pin `j` is the window
  of start `B + 1 + jp` and width `|J| = c - (B + 1)`, so every start is positive and the cap is
  admitted without a unit raw.  Two windows (`j = 0, 1`) are the family `A j`, `j < 2`, of the
  private-window engine `ordinary_balanced_private_traces_of_original_windows`, with `a = B + 1`,
  `d = |J|`, one stride (`s = 1`), and the crossed-trace bound `w := B` (the engine asks `w < a`;
  the first-row connection difference of the first pin vanishes above `B`, so no crossed trace above
  `B` is needed).  With `M = 2` the outer strides `1` and `M - 1` coincide, so the bias identity is
  `c 1 q + c 1 q = 2 · c 1 q`, and the gradient is the first-row connection difference itself.
  `balanced_difference_zero_of_gradient` then gives the vanishing of the change `A 1 - A 0` on and
  above the diagonal in three cases:
    1. the gradient vanishes on `[0, B]`: no exclusion is used;
    2. its greatest nonzero index `b` is at least `|J|`: the offset `b` does not occur in a window
       of width `|J|`, so the exclusion at `b` is vacuous (proved here, not assumed);
    3. otherwise `b < |J|` and the exclusion of a change at offset `b` is the premise
       `TtsMiddleCapExcluded` (the paper's pole birth at the greatest middle offset, for the pair of
       grid points `0, 1`).
* **The second reading** follows from the first by the pair identity and the source middle window.
* **The interior pins** (`j, k ≥ 1`) are `tts_SplitZeroMarkEqual`.

The cuts of the four reads before `B + 1` and before `c`, at the cap and at the first pin, and the
cuts before `p` for the driver, are the cuts of the end components that
`tts_EqMiddleFlags_of_wide` already uses, together with their source counterparts
(`tts_split_forward_cut`, `tts_split_turned_cut`); none is assumed.

## What is proved, and what is premised

Proved, with the standard axioms only: the engine on the pair of middle windows
(`mid_cap_pair_upper_zero`, `mid_cap_band_eq`), the passage to the bands of each reading on the
middle triangle, the assembly from an entrance (`tts_middleCapStep_of_data`), and the wide mark from
the cap step and the interior stationarity.

Premised, each with its paper sentence:

* `TtsMiddleCapSource`: the source windows at the cap and at the first pin agree on `J` ("the source
  sequence in each direction, including its actual two true caps, is a constant literal native
  square board in its own fixed cap gauge").  A statement about the source alone; it is the equality
  of the flags of the source on `J` at the two grid points together with the cuts that isolate `J`.
* `TtsMiddleCapShape`: the first-row connection difference of the first pin vanishes above `B`
  ("the scalar difference at every physical stride is `d_q = ∂ log (K⁻ / K⁺)`", whose active spans
  are those of the lead caps, below `B`, or the end primes, of span `B`).  For distinct end primes
  and `M ≥ 3` it follows from `tts_eq_marked_shape` (the sum of the outer strides `1` and `M - 2`)
  once the interior bands are stationary, since the two strides then have the same first row; that
  derivation is not carried out here.
* `TtsMiddleCapExcluded`: the exclusion at the greatest nonzero index, in the range `b < |J|` only.

The three premises are checked in `scripts/check_middle_cap_band.py` on the 14 literal
equal-start entrances (`B = 1`, `|J| = 2`, or `B = 2` with `J` empty), on the 63 literal entrances
with `B = 2` and `|J| ∈ {1, 2}`, and on synthetic periodic word patterns reaching `B ≤ 4` and
`|J| ≤ 6`.  The mate there is the source or its half-turn, so the premise `TtsMiddleCapExcluded`
is exercised (its hypotheses hold) but its conclusion is not independently tested: no changing
mate is known.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section CapPair

variable {N p a d w : ℕ}

/-- The first-row connection difference of the mate at the first pin. -/
noncomputable def midConn (H : Bool → NoTailRead N) (p q : ℕ) : CohField :=
  noTailConnection (H false) (1 * p) q 0 - noTailConnection (H true) (1 * p) q 0

theorem mid_cap_pair_upper_zero
    (H F : Bool → NoTailRead N) (hN : 1 < N + 1) (hp : 0 < p) (hwa : w < a)
    (hEq : (H false).Q + (H true).Q = (F false).Q + (F true).Q)
    (hB : ∀ j < 2, a + j * p + d ≤ N + 1)
    (hCuts : ∀ j < 2, ∀ D ∈ ({H false, H true, F false, F true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram (a + j * p) ∧
        HasPhysicalSquareCutBefore D.diagram (a + j * p + d))
    (hDriver : ∀ D ∈ ({H false, H true, F false, F true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram (1 * p))
    (hSource : ∀ σ j, j < 2 → noTailWindow (F σ) (a + j * p) d = noTailWindow (F σ) a d)
    (hgz : ∀ q, w < q → midConn H p q = 0)
    (hex : ∀ b, b ≤ w → midConn H p b ≠ 0 → (∀ q, b < q → midConn H p q = 0) →
      BalancedOffsetExcluded (fun j => noTailWindow (H false) (a + j * p) d) 2 b) :
    ∀ i k : Fin d, i ≤ k →
      (noTailWindow (H false) (a + p) d - noTailWindow (H false) a d) i k = 0 := by
  have obs := ordinary_balanced_private_traces_of_original_windows (N := N) (M := 2) (p := p)
    (w := w) (a := a) (d := d) H F hN hp hwa hEq hB hCuts
    (fun s hs hs2 D hD => by
      have : s = 1 := by omega
      subst this; exact hDriver D hD) hSource
  have h := balanced_difference_zero_of_gradient (M := 2) (w := w) le_rfl
    (fun j => noTailWindow (H false) (a + j * p) d)
    (fun s q => noTailConnection (H false) (s * p) q 0 - noTailConnection (H true) (s * p) q 0)
    (fun q => midConn H p q) obs (fun q => by simp only [midConn]; ring) hgz hex 0 (by omega)
  intro i k hik
  have := h i k hik
  simpa [Nat.one_mul, Nat.zero_mul, Nat.add_comm] using this


/-- An entry of the middle block of the band at pin `j` is an entry of the window of the
middle block alone. -/
theorem mid_band_eq_window (R : NoTailRead N) {p W B c j : ℕ}
    (hfit : j * p + (W + 1) ≤ N + 1) (hfit' : B + 1 + j * p + (c - (B + 1)) ≤ N + 1)
    (x y : Fin (W + 1)) (hx : B < x.val) (hxc : x.val < c) (hy0 : B < y.val) (hy : y.val < c) :
    oneTailBand R p W j x y =
      noTailWindow R (B + 1 + j * p) (c - (B + 1)) ⟨x.val - (B + 1), by omega⟩
        ⟨y.val - (B + 1), by omega⟩ := by
  unfold oneTailBand
  rw [noTailWindow_apply' R hfit, noTailWindow_apply' R hfit']
  congr 1 <;> apply Fin.ext <;> simp only [strideWindow] <;> omega

/-- **The middle band at the cap against the first pin, from the pair of middle windows.**  For the
reads `H` of the mate and `F` of the source of one whole, with the cuts of the four reads before
`B + 1` and before `c` at the cap and at the first pin, the source middle window the same at the
cap and at the pin, the first-row connection difference zero above `B`, and the exclusion of a
change at its greatest index, the band of each reading of the mate at the cap and at the first pin
agree on the upper triangle of the middle block `{B < x ≤ y < c}`. -/
theorem mid_cap_band_eq
    (H F : Bool → NoTailRead N) {p W B c : ℕ} (hN : 1 < N + 1) (hp : 0 < p) (hBc : B < c)
    (hcW : c ≤ W) (hfit : p + (W + 1) ≤ N + 1)
    (hEq : (H false).Q + (H true).Q = (F false).Q + (F true).Q)
    (hCuts : ∀ j < 2, ∀ D ∈ ({H false, H true, F false, F true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram (j * p + (B + 1)) ∧
        HasPhysicalSquareCutBefore D.diagram (j * p + c))
    (hDriver : ∀ D ∈ ({H false, H true, F false, F true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram (1 * p))
    (hSource : ∀ σ, noTailWindow (F σ) (B + 1 + p) (c - (B + 1)) =
      noTailWindow (F σ) (B + 1) (c - (B + 1)))
    (hgz : ∀ q, B < q → midConn H p q = 0)
    (hex : ∀ b, b ≤ B → b < c - (B + 1) → midConn H p b ≠ 0 →
      (∀ q, b < q → midConn H p q = 0) →
      BalancedOffsetExcluded (fun j => noTailWindow (H false) (B + 1 + j * p) (c - (B + 1))) 2 b) :
    ∀ (σ : Bool) (x y : Fin (W + 1)), B < x.val → x ≤ y → y.val < c →
      oneTailBand (H σ) p W 0 x y = oneTailBand (H σ) p W 1 x y := by
  have hfit0 : 0 * p + (W + 1) ≤ N + 1 := by omega
  have hB : ∀ j < 2, B + 1 + j * p + (c - (B + 1)) ≤ N + 1 := by
    intro j hj
    have : j * p ≤ 1 * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hup := mid_cap_pair_upper_zero (N := N) (p := p) (a := B + 1) (d := c - (B + 1)) (w := B)
    H F hN hp (by omega) hEq hB
    (fun j hj D hD => by
      obtain ⟨h1, h2⟩ := hCuts j hj D hD
      refine ⟨by rwa [Nat.add_comm (B + 1)] , ?_⟩
      have e : B + 1 + j * p + (c - (B + 1)) = j * p + c := by omega
      rw [e]; exact h2)
    hDriver (fun σ j hj => by
      interval_cases j
      · simp only [Nat.zero_mul, Nat.add_zero]
      · simpa only [Nat.one_mul] using hSource σ) hgz
    (fun b hb hne hab => by
      by_cases hbd : b < c - (B + 1)
      · exact hex b hb hbd hne hab
      · intro _ j _ i k hik
        have := k.isLt
        omega)
  have hpair : ∀ j < 2, ∀ i k : Fin (c - (B + 1)),
      noTailWindow (H false) (B + 1 + j * p) (c - (B + 1)) i k +
        noTailWindow (H true) (B + 1 + j * p) (c - (B + 1)) i k =
      noTailWindow (F false) (B + 1 + j * p) (c - (B + 1)) i k +
        noTailWindow (F true) (B + 1 + j * p) (c - (B + 1)) i k := by
    intro j hj i k
    rw [noTailWindow_apply' _ (hB j hj), noTailWindow_apply' _ (hB j hj),
      noTailWindow_apply' _ (hB j hj), noTailWindow_apply' _ (hB j hj)]
    have := congrFun (congrFun hEq (strideWindow (hB j hj) i)) (strideWindow (hB j hj) k)
    simpa only [Matrix.add_apply] using this
  intro σ x y hx hxy hy
  have hi : x.val - (B + 1) < c - (B + 1) := by omega
  rw [mid_band_eq_window (c := c) (B := B) (H σ) hfit0 (by simpa using hB 0 (by omega)) x y hx
      (by omega) (by omega) hy,
    mid_band_eq_window (c := c) (B := B) (H σ) (by simpa only [Nat.one_mul] using hfit)
      (hB 1 (by omega)) x y hx (by omega) (by omega) hy]
  have hik : (⟨x.val - (B + 1), by omega⟩ : Fin (c - (B + 1))) ≤ ⟨y.val - (B + 1), by omega⟩ := by
    rw [Fin.le_def]; have := Fin.le_def.mp hxy; simp only; omega
  have hf := hup _ _ hik
  rw [Matrix.sub_apply, sub_eq_zero] at hf
  cases σ
  · simpa only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] using hf.symm
  · have h0 := hpair 0 (by omega) ⟨x.val - (B + 1), by omega⟩ ⟨y.val - (B + 1), by omega⟩
    have h1 := hpair 1 (by omega) ⟨x.val - (B + 1), by omega⟩ ⟨y.val - (B + 1), by omega⟩
    have s := hSource false
    have s' := hSource true
    have e1 := congrFun (congrFun s ⟨x.val - (B + 1), by omega⟩) ⟨y.val - (B + 1), by omega⟩
    have e2 := congrFun (congrFun s' ⟨x.val - (B + 1), by omega⟩) ⟨y.val - (B + 1), by omega⟩
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1 hf ⊢
    linear_combination h0 - h1 + hf - e1 - e2
end CapPair

/-- **The source windows of the middle block at the cap and at the first pin.**  At an equal-start
split-zero entrance the middle block `J = [B + 1, c - 1]`, `B = w - cf`, `c = cf`, of the window of
each source reading at the first pin is the one at the cap: the rows and columns of the two windows
agree on `J` and the cuts at `B + 1` and `c` isolate it.  This is the paper's "constant literal
native square board in its own fixed cap gauge" for the source, at the two grid points `0`
and `1`. -/
def TtsMiddleCapSource : Prop :=
  ∀ (χ : Chart) (N : ℕ) (s t : ℤ),
    χ.IsSourceMinimal (χ.ω.compose χ.D) → χ.ω.W.Nonempty → χ.ω.case = .a →
    SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.IsPhases s t → TwoTailSector χ.ω s t →
    span (χ.ω.compose χ.D) = N + 1 →
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false) →
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit (rotate χ.D) j = false) →
    ∀ (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
      (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
      (cf ct : Fin (χ.ω.width + 1)),
    BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf →
    BlockCorner.ReaderStart (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr)
      ct →
    t < (cf.val : ℤ) → (χ.ω.width : ℤ) - s < ct.val → cf.val = ct.val →
    TtsSplitCuts χ cf ct →
    ∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
      (σ : Bool),
      noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ)
          (χ.ω.width - cf.val + 1 + χ.ω.period.toNat) (cf.val - (χ.ω.width - cf.val + 1)) =
        noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ)
          (χ.ω.width - cf.val + 1) (cf.val - (χ.ω.width - cf.val + 1))

/-- **The first-row connection difference of the first pin vanishes above the end span.**  At an
equal-start split-zero entrance the stride-one connection difference of the mate, forward minus
turned, vanishes at every index `q > B = w - cf`: the shape of the marked gradient, whose
greatest nonzero index is the end span (different end primes) or lies below it (a common end
prime). -/
def TtsMiddleCapShape : Prop :=
  ∀ (H : Diagram) (χ : Chart) (N : ℕ) (s t : ℤ),
    χ.IsSourceMinimal (χ.ω.compose χ.D) → χ.ω.W.Nonempty → χ.ω.case = .a →
    SkewRibbonPeriod.interior χ.D = ∅ → ∀ (hH : IsConnectedSkew H),
    cellSchur (χ.ω.compose χ.D) = cellSchur H → χ.ω.IsPhases s t → TwoTailSector χ.ω s t →
    span (χ.ω.compose χ.D) = N + 1 → ∀ (hNH : span H = N + 1),
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false) →
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit (rotate χ.D) j = false) →
    ∀ (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
      (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
      (cf ct : Fin (χ.ω.width + 1)),
    BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf →
    BlockCorner.ReaderStart (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr)
      ct →
    t < (cf.val : ℤ) → (χ.ω.width : ℤ) - s < ct.val → cf.val = ct.val →
    TtsSplitCuts χ cf ct →
    ∀ q : ℕ, χ.ω.width - cf.val < q →
      midConn (fun σ => oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat q = 0

/-- **The exclusion of a change of the middle block at the cap, at the greatest nonzero index.**  At
an equal-start split-zero entrance, if the first-row connection difference of the first pin has
greatest nonzero index `b`, and the middle windows at the cap and at the first pin of the forward
reading of the mate differ by a matrix with no entry above offset `b` of the middle block, then
that matrix has no entry at offset exactly `b`.  The paper's pole birth at the greatest middle
offset, for the pair of grid points `0` and `1`. -/
def TtsMiddleCapExcluded : Prop :=
  ∀ (H : Diagram) (χ : Chart) (N : ℕ) (s t : ℤ),
    χ.IsSourceMinimal (χ.ω.compose χ.D) → χ.ω.W.Nonempty → χ.ω.case = .a →
    SkewRibbonPeriod.interior χ.D = ∅ → ∀ (hH : IsConnectedSkew H),
    cellSchur (χ.ω.compose χ.D) = cellSchur H → χ.ω.IsPhases s t → TwoTailSector χ.ω s t →
    span (χ.ω.compose χ.D) = N + 1 → ∀ (hNH : span H = N + 1),
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false) →
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit (rotate χ.D) j = false) →
    ∀ (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
      (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
      (cf ct : Fin (χ.ω.width + 1)),
    BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf →
    BlockCorner.ReaderStart (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr)
      ct →
    t < (cf.val : ℤ) → (χ.ω.width : ℤ) - s < ct.val → cf.val = ct.val →
    TtsSplitCuts χ cf ct →
    ∀ b : ℕ, b ≤ χ.ω.width - cf.val → b < cf.val - (χ.ω.width - cf.val + 1) →
      midConn (fun σ => oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat b ≠ 0 →
      (∀ q, b < q → midConn (fun σ => oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat q = 0) →
      BalancedOffsetExcluded
        (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
          (χ.ω.width - cf.val + 1 + j * χ.ω.period.toNat) (cf.val - (χ.ω.width - cf.val + 1)))
        2 b

/-- **The middle band at the cap against the first pin.**  At an equal-start split-zero
entrance, the bands of each reading of the mate at the cap and at the first pin agree on the upper
triangle of the middle block `{B < x ≤ y < c}`. -/
def TtsMiddleCapStep : Prop :=
  ∀ (H : Diagram) (χ : Chart) (N : ℕ) (s t : ℤ),
    χ.IsSourceMinimal (χ.ω.compose χ.D) → χ.ω.W.Nonempty → χ.ω.case = .a →
    SkewRibbonPeriod.interior χ.D = ∅ → ∀ (hH : IsConnectedSkew H),
    cellSchur (χ.ω.compose χ.D) = cellSchur H → χ.ω.IsPhases s t → TwoTailSector χ.ω s t →
    span (χ.ω.compose χ.D) = N + 1 → ∀ (hNH : span H = N + 1),
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false) →
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit (rotate χ.D) j = false) →
    ∀ (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
      (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
      (cf ct : Fin (χ.ω.width + 1)),
    BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf →
    BlockCorner.ReaderStart (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr)
      ct →
    t < (cf.val : ℤ) → (χ.ω.width : ℤ) - s < ct.val → cf.val = ct.val →
    TtsSplitCuts χ cf ct →
    ∀ (σ : Bool) (x y : Fin (χ.ω.width + 1)), χ.ω.width - cf.val < x.val → x ≤ y →
      y.val < cf.val →
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 0 x y =
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 x y

set_option maxHeartbeats 3200000 in
-- The proof opens the end components, the reader starts and the cuts in one context.
/-- **The middle band at the cap against the first pin, from the pair of middle windows.**  The
cuts of the four reads at the cap and at the first pin are those of the end components (the mate
cuts of the wide mark's flags theorem and their source counterparts); the engine is the traces of
the pair of middle windows, with the source window constant on the middle block, the shape of the
first-row connection difference, and the exclusion at its greatest nonzero index. -/
theorem tts_middleCapStep_of_data (hS : TtsMiddleCapSource) (hSh : TtsMiddleCapShape)
    (hE : TtsMiddleCapExcluded) : TtsMiddleCapStep := by
  intro H χ N s t hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1 hcut hcutr cf ct hcf hct htf hst hcc
    hcuts σ x y hx hxy hy
  classical
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨hs0, ht0, hnon⟩ := hTT
  obtain ⟨b, a, hf, hl, htb, hbs, hba, haw, -⟩ := tts_end_beta_flags hχ hW hHH hph ht0 hs0 hnon
  let A := OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut
  let Bc := OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr
  obtain ⟨b1, a1, hf1, hl1, -, -, -, c1, hc1, hR1⟩ :=
    tts_split_readerStart hχ hW hHH hph ht0 hs0 hnon hNF A Bc
  obtain ⟨b2, a2, hf2, hl2, -, -, -, -, c2, hc2, hR2⟩ :=
    tts_split_readerStart_turned hχ hW hHH hph ht0 hs0 hnon hNF A Bc
  have ec1 : c1 = cf := readerStart_unique hR1 hcf
  have ec2 : c2 = ct := readerStart_unique hR2 hct
  have ea : a1 = a := placedWeak_first_unique hl1 hl
  have eb : b2 = b := placedWeak_last_unique hf2 hf
  have hcfa : (cf.val : ℤ) = a := by rw [← ec1, hc1, ea]
  have hctb : (ct.val : ℤ) = (span χ.ω.W : ℤ) - b := by rw [← ec2, hc2, eb]; rfl
  have hwspan : (span χ.ω.W : ℤ) = (χ.ω.width : ℤ) := rfl
  have hab : a = (χ.ω.width : ℤ) - b := by omega
  have hb0 : 0 ≤ b := hf.ordered
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  obtain ⟨b', a', hf', hl', -, -, -, hmc⟩ :=
    tts_split_mate_cuts hχ hW hHH hph ht0 hs0 hnon hNF hF hH hs hcut hcutr
  have e1 : b' = b := placedWeak_last_unique hf' hf
  have e2 : a' = a := placedWeak_first_unique hl' hl
  rw [e1, e2] at hmc
  obtain ⟨hd₀, hd₁⟩ := hmc hab
  obtain ⟨b5, a5, hf5, hl5, -, -, -, hcF5⟩ :=
    tts_split_forward_cut hχ hW hHH hph ht0 hs0 hnon hNF A Bc hcut
  obtain ⟨b6, a6, hf6, hl6, -, -, -, hcT6⟩ :=
    tts_split_turned_cut hχ hW hHH hph ht0 hs0 hnon hNF A Bc hcutr
  have e5 : b5 = b := placedWeak_last_unique hf5 hf
  have e6 : a6 = a := placedWeak_first_unique hl6 hl
  rw [e5] at hcF5
  rw [e6] at hcT6
  have hcT6' : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (b.toNat + 1) := by
    have e : ((χ.ω.width : ℤ) - a).toNat = b.toNat := by omega
    rwa [e] at hcT6
  have hp0 : 0 < χ.ω.period.toNat := by omega
  have hMp : 2 * χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat := Nat.mul_le_mul_right _ hM
  have haN : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have hbN : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
  have hcfN : cf.val = a.toNat := by omega
  have hBcf : χ.ω.width - cf.val = b.toNat := by omega
  have hNsp : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hSF
  have cutAF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) a.toNat := by
    rw [← hcfN]
    exact physical_cut_of_bal A hcut (by omega) hcf.bal0
  have cutAT : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) a.toNat := by
    have hctN : ct.val = a.toNat := by omega
    rw [← hctN]
    exact physical_cut_of_bal Bc hcutr (by omega) hct.bal0
  obtain ⟨b3, a3, hf3, hl3, -, -, -, hpa⟩ :=
    tts_split_trail_cuts hχ hW hHH hI hph ht0 hs0 hnon hz0 hM hSF
  have e3 : b3 = b := placedWeak_last_unique hf3 hf
  have e4 : a3 = a := placedWeak_first_unique hl3 hl
  rw [e3, e4] at hpa
  obtain ⟨cutPAF, cutPAT⟩ := hpa hab
  obtain ⟨b4, a4, hf4, hl4, -, -, -, hpb⟩ :=
    tts_split_pin_cuts hχ hW hHH hI hph ht0 hs0 hnon hz0 hM hSF
  have e7 : b4 = b := placedWeak_last_unique hf4 hf
  have e8 : a4 = a := placedWeak_first_unique hl4 hl
  rw [e7, e8] at hpb
  obtain ⟨cutPBF, cutPBT⟩ := hpb hab
  have hLa : a.toNat ≤ span (χ.ω.compose χ.D) := by omega
  have hLpa : χ.ω.period.toNat + a.toNat ≤ span (χ.ω.compose χ.D) := by omega
  have hLpb : χ.ω.period.toNat + b.toNat + 1 ≤ span (χ.ω.compose χ.D) := by omega
  obtain ⟨cutAH, cutAHr⟩ := paired_physical_square_cut_of_whole hF hH hs hLa cutAF cutAT
  obtain ⟨cutPAH, cutPAHr⟩ := paired_physical_square_cut_of_whole hF hH hs hLpa cutPAF cutPAT
  obtain ⟨cutPBH, cutPBHr⟩ := paired_physical_square_cut_of_whole hF hH hs hLpb cutPBF cutPBT
  have hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
  have hEq : (oneTailOriginalRead H hH hNH false).Q + (oneTailOriginalRead H hH hNH true).Q =
      (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).Q +
        (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).Q :=
    no_tail_q_pair hF hH hs _ _ _ _
  have hN1 : 1 < N + 1 := by omega
  have hBlt : χ.ω.width - cf.val < cf.val := by omega
  have hcW : cf.val ≤ χ.ω.width := by have := cf.isLt; omega
  have hfit : χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by omega
  have hsrcS := hS χ N s t hχ hW hHH hI hph ⟨hs0, ht0, hnon⟩ hNF hz0 hz1 hcut hcutr cf ct hcf hct
    htf hst hcc hcuts hF hNF
  have hshape := hSh H χ N s t hχ hW hHH hI hH hs hph ⟨hs0, ht0, hnon⟩ hNF hNH hz0 hz1 hcut hcutr
    cf ct hcf hct htf hst hcc hcuts
  have hexcl := hE H χ N s t hχ hW hHH hI hH hs hph ⟨hs0, ht0, hnon⟩ hNF hNH hz0 hz1 hcut hcutr
    cf ct hcf hct htf hst hcc hcuts
  refine mid_cap_band_eq (fun τ => oneTailOriginalRead H hH hNH τ)
    (fun τ => oneTailOriginalRead (χ.ω.compose χ.D) hF hNF τ) (p := χ.ω.period.toNat)
    (W := χ.ω.width) (B := χ.ω.width - cf.val) (c := cf.val) hN1 hp0 hBlt hcW hfit hEq ?_ ?_
    hsrcS hshape hexcl σ x y hx hxy hy
  · intro j hj D hD
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    have hB1 : χ.ω.width - cf.val + 1 = b.toNat + 1 := by omega
    have hc : cf.val = a.toNat := hcfN
    interval_cases j
    · rw [Nat.zero_mul, Nat.zero_add, Nat.zero_add, hB1, hc]
      rcases hD with rfl | rfl | rfl | rfl
      · exact ⟨hd₀, cutAH⟩
      · exact ⟨hd₁, cutAHr⟩
      · exact ⟨hcF5, cutAF⟩
      · exact ⟨hcT6', cutAT⟩
    · rw [Nat.one_mul, hB1, hc]
      rcases hD with rfl | rfl | rfl | rfl
      · exact ⟨by rw [Nat.add_assoc] at cutPBH; exact cutPBH, cutPAH⟩
      · exact ⟨by rw [Nat.add_assoc] at cutPBHr; exact cutPBHr, cutPAHr⟩
      · exact ⟨by rw [Nat.add_assoc] at cutPBF; exact cutPBF, cutPAF⟩
      · exact ⟨by rw [Nat.add_assoc] at cutPBT; exact cutPBT, cutPAT⟩
  · intro D hD
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    rcases hD with rfl | rfl | rfl | rfl
    · exact cH.1 1 one_pos (by omega)
    · exact cHr.1 1 one_pos (by omega)
    · exact cF.1 1 one_pos (by omega)
    · exact cFr.1 1 one_pos (by omega)


/-- **The wide mark from the cap step and the interior stationarity.**  The pairs `j, k ≥ 1` are
the interior stationarity; a pair involving the cap goes through the first pin, whose band the
cap step identifies on the middle block. -/
theorem tts_SplitZeroMarkEqualWide_of_cap (hint : tts_SplitZeroMarkEqual)
    (hcap : TtsMiddleCapStep) : TtsSplitZeroMarkEqualWide := by
  intro H χ N s t hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1 hcut hcutr cf ct hcf hct htf hst hcc
    hcuts σ j k hj hk x y hx hxy hy
  obtain ⟨hM, -⟩ := ordinary_one_tail_original_grid hχ hW hI hH hs
  have key : ∀ i : ℕ, i < span χ.D →
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width i x y =
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 x y := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0
      exact hcap H χ N s t hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1 hcut hcutr cf ct hcf hct htf
        hst hcc hcuts σ x y hx hxy hy
    · exact hint H χ N s t hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1 hcut hcutr cf ct hcf hct htf
        hst hcc hcuts σ i 1 (Nat.pos_of_ne_zero h0) hi one_pos (by omega) x y hxy
  exact (key j hj).trans (key k hk).symm

/-- **The middle flags of the pin window against the cap, from the interior stationarity and the
three premises of the cap step.** -/
theorem tts_EqMiddleFlags_of_cap_data (hint : tts_SplitZeroMarkEqual) (hS : TtsMiddleCapSource)
    (hSh : TtsMiddleCapShape) (hE : TtsMiddleCapExcluded) : TtsEqMiddleFlags :=
  tts_EqMiddleFlags_of_wide
    (tts_SplitZeroMarkEqualWide_of_cap hint (tts_middleCapStep_of_data hS hSh hE))

/-- **The flag moves of the equal-start, equal-prime split zero, from the interior stationarity at
a common end prime and the three premises of the cap step.** -/
theorem tts_SplitZeroFlagsEqualSame_of_cap_data (hsame : TtsEqMarkedSameData)
    (hS : TtsMiddleCapSource) (hSh : TtsMiddleCapShape) (hE : TtsMiddleCapExcluded) :
    tts_SplitZeroFlagsEqualSame :=
  tts_SplitZeroFlagsEqualSame_of_middle
    (tts_EqMiddleFlags_of_cap_data
      (tts_splitZeroMarkEqual_of_cases tts_splitZeroMarkEqualDistinct
        (tts_splitZeroMarkEqualSame_of_sameData hsame)) hS hSh hE)

end SkewRestorationBash
