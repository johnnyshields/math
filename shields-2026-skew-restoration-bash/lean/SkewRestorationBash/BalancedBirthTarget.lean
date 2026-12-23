/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.BalancedPrivateExclusion
import SkewRestorationBash.BirthCount

/-!
# The exclusion at the active span, as the first product birth of a changing prime

`BalancedGradientExcluded` follows from one statement about the actual mate: an entry of an adjacent
private difference that changes at the greatest active offset `B` produces a changing span-`B` prime
`π`, with the following data in the two readings of the mate: the source birth windows of `π`, the
placed copies of `π` below the first private block, and a split of the total pole order that exceeds
the source's cap and private multiplicity at a degree below the cutoff `p + w - B`.  That data is
`BalancedChangingPrimeBirth`.  Given it, the product-birth contradiction
`balanced_excess_false_of_placed` shows the entry vanishes.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- **One orientation of the product-birth data.**  For a source `F` and a mate `H` with the
birth windows of `F`, the placed counts of the two readings of `H`, and a split exceeding the
source multiplicity below the cutoff `p + w - B`. -/
def BalancedBirthSide {N : ℕ} (F H : Diagram) (hH : IsConnectedSkew H) (hNH : span H = N + 1)
    (p w B : ℤ) : Prop :=
  ∃ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P) (_ : SelectedCoordinate P hP)
    (W : MixedSourceBirthWindows p w B) (i j x y : ℕ),
    CornerGluing.span P = B ∧ 1 ≤ i ∧
    selectedNativeBirthStarts (hD := hP)
      (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate F)).2) = W.minus ∧
    selectedNativeBirthStarts (hD := hP)
      (SkewRibbonPeriod.toCornerProfile (cellProfile F).2) = W.plus ∧
    W.capMinus.length + W.capPlus.length + W.privateMinus.length < i + j ∧
    i ≤ placedCount (oneTailOriginalRead H hH hNH true) (CornerGluing.cellSchur P hP.1) x ∧
    (j = 0 ∨ j ≤ placedCount (oneTailOriginalRead H hH hNH false)
      (CornerGluing.cellSchur P hP.1) y) ∧
    (x : ℤ) + y < p + w - B ∧ x + y < span F

/-- **The grid data of the source.**  The span `N + 1` of the source is `M p + w` with `2 ≤ M` and
`w < p`, the grid cuts hold for the source and its half-turn, and the private windows of both
original readings of the source repeat: their closed words and their normalized squares agree with
those of the first private window.  The exit obtains all of this from the source-minimal chart. -/
structure OrdinarySourceGrid {N : ℕ} (ω : MarkedInner) (D : Diagram) : Prop where
  hN : N + 1 = span D * ω.period.toNat + ω.width
  hp : ω.width < ω.period.toNat
  hM : 2 ≤ span D
  hNF : span (ω.compose D) = N + 1
  cF : OrdinaryRibbonGridCuts (ω.compose D) (span D) ω.period.toNat ω.width
  cFr : OrdinaryRibbonGridCuts (rotate (ω.compose D)) (span D) ω.period.toNat ω.width
  hWordsF : ∀ j, j < span D → ∀ i, i < ω.period.toNat - ω.width - 1 →
    Xw (ω.compose D) ((ω.width + 1 + j * ω.period.toNat + i : ℕ) : ℤ) =
        Xw (ω.compose D) ((ω.width + 1 + i : ℕ) : ℤ) ∧
      Yw (ω.compose D) ((ω.width + 1 + j * ω.period.toNat + i : ℕ) : ℤ) =
        Yw (ω.compose D) ((ω.width + 1 + i : ℕ) : ℤ)
  hWordsR : ∀ j, j < span D → ∀ i, i < ω.period.toNat - ω.width - 1 →
    Xw (rotate (ω.compose D)) ((ω.width + 1 + j * ω.period.toNat + i : ℕ) : ℤ) =
        Xw (rotate (ω.compose D)) ((ω.width + 1 + i : ℕ) : ℤ) ∧
      Yw (rotate (ω.compose D)) ((ω.width + 1 + j * ω.period.toNat + i : ℕ) : ℤ) =
        Yw (rotate (ω.compose D)) ((ω.width + 1 + i : ℕ) : ℤ)
  hSource : ∀ (hF : IsConnectedSkew (ω.compose D)) (σ : Bool) (j : ℕ), j < span D →
    noTailWindow (oneTailOriginalRead (ω.compose D) hF hNF σ)
        (ω.width + 1 + j * ω.period.toNat) (ω.period.toNat - ω.width - 1) =
      noTailWindow (oneTailOriginalRead (ω.compose D) hF hNF σ)
        (ω.width + 1) (ω.period.toNat - ω.width - 1)

/-- **The grid data of the source and the mate.**  The source grid, and the grid cuts of the mate
and its half-turn. -/
structure BalancedGridData {N : ℕ} (ω : MarkedInner) (D H : Diagram) (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) : Prop extends OrdinarySourceGrid (N := N) ω D where
  cH : OrdinaryRibbonGridCuts H (span D) ω.period.toNat ω.width
  cHr : OrdinaryRibbonGridCuts (rotate H) (span D) ω.period.toNat ω.width

/-- **The product-birth data of a changing prime.**  For the prescribed first-row gradient `d`
with greatest nonzero index `B`, and every adjacent private difference supported at offset at most
`B`, a nonzero entry at offset exactly `B` yields a connected irreducible prime of span `B`, the
birth windows of the source, and the placed counts of the two readings of the mate that make the
split exceed the source multiplicity below the cutoff.  Either orientation may occur: the reflected
reading of `H` carries the larger cap count, or that of `rotate H` does.  The first premise is the grid data of the source and the mate.  The link premise ties `d` to the
mate at the active index only: the difference of the two original scalar connections at stride one
and index `B` is the prescribed gradient at `B`. -/
def BalancedChangingPrimeBirth {N : ℕ} (ω : MarkedInner) (D H : Diagram) (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (d : Fin (ω.width + 1) → CohField) : Prop :=
  BalancedGridData ω D H hH hNH →
  IsConnectedSkew (ω.compose D) → cellSchur (ω.compose D) = cellSchur H →
  ∀ B (hB : B ≤ ω.width), 0 < B → d ⟨B, by omega⟩ ≠ 0 →
    (∀ q (hq : q ≤ ω.width), B < q → d ⟨q, by omega⟩ = 0) →
    noTailConnection (oneTailOriginalRead H hH hNH false) (1 * ω.period.toNat) B 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) (1 * ω.period.toNat) B 0 =
      d ⟨B, by omega⟩ →
    ∀ (hUpper : ∀ j, j + 1 < span D → BalancedPrivateUpperCut B
        (noTailWindow (oneTailOriginalRead H hH hNH false)
            (ω.width + 1 + (j + 1) * ω.period.toNat) (ω.period.toNat - ω.width - 1) -
          noTailWindow (oneTailOriginalRead H hH hNH false)
            (ω.width + 1 + j * ω.period.toNat) (ω.period.toNat - ω.width - 1)))
      (j : ℕ) (_ : j + 1 < span D) (i k : Fin (ω.period.toNat - ω.width - 1)),
      k.val = i.val + B →
      (noTailWindow (oneTailOriginalRead H hH hNH false)
            (ω.width + 1 + (j + 1) * ω.period.toNat) (ω.period.toNat - ω.width - 1) -
          noTailWindow (oneTailOriginalRead H hH hNH false)
            (ω.width + 1 + j * ω.period.toNat) (ω.period.toNat - ω.width - 1)) i k ≠ 0 →
      BalancedBirthSide (ω.compose D) H hH hNH (ω.period : ℤ) (ω.width : ℤ) (B : ℤ) ∨
        BalancedBirthSide (rotate (ω.compose D)) (rotate H) (isConnectedSkew_rotate hH)
          (span_rotate.trans hNH) (ω.period : ℤ) (ω.width : ℤ) (B : ℤ)

/-- Each orientation of the data gives the contradiction. -/
theorem balanced_birth_side_false {N : ℕ} {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H) (hNH : span H = N + 1)
    {p w B : ℤ} (hw : 0 ≤ w) (hp : w < p) (hB : 0 < B)
    (h : BalancedBirthSide F H hH hNH p w B) : False := by
  obtain ⟨P, hP, c, W, i', j', x, y, hspan, hi1, hMinus, hPlus, hover, hpm, hpp, hxy, hdN⟩ := h
  exact balanced_excess_false_of_placed c hF hH hwhole hNH W hw hp hB hMinus hPlus hi1 hover hpm hpp
    hxy hdN

/-- **The exclusion at the active span from the product birth of a changing prime.**  The
greatest nonzero index `B = 0` does not occur: `hd0` says that a gradient with `d 0 ≠ 0` and
`d q = 0` for `q > 0` is impossible (for the cap log-gradient of two caps of equal rank this is
Euler's identity, `capLogGradient_zero_of_pos_zero`). -/
theorem balanced_gradient_excluded_of_birth {N : ℕ} {ω : MarkedInner} {D H : Diagram}
    (hH : IsConnectedSkew H) (hNH : span H = N + 1) (d : Fin (ω.width + 1) → CohField)
    (hF : IsConnectedSkew (ω.compose D)) (hwhole : cellSchur (ω.compose D) = cellSchur H)
    (hwp : (ω.width : ℤ) < ω.period)
    (hlink : ∀ B (hB : B ≤ ω.width), 0 < B → d ⟨B, by omega⟩ ≠ 0 →
      (∀ q (hq : q ≤ ω.width), B < q → d ⟨q, by omega⟩ = 0) →
      noTailConnection (oneTailOriginalRead H hH hNH false) (1 * ω.period.toNat) B 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (1 * ω.period.toNat) B 0 =
        d ⟨B, by omega⟩)
    (hgrid : BalancedGridData ω D H hH hNH)
    (hbirth : BalancedChangingPrimeBirth ω D H hH hNH d)
    (hd0 : d ⟨0, by omega⟩ ≠ 0 → (∀ q (hq : q ≤ ω.width), 0 < q → d ⟨q, by omega⟩ = 0) →
      False) :
    BalancedGradientExcluded ω D H hH hNH d := by
  intro B hB hdB hab hUpper j hj i k hik
  by_cases hB0 : B = 0
  · subst hB0
    exact (hd0 hdB hab).elim
  by_contra hne
  have hBz : (0 : ℤ) < (B : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hB0
  have hw0 : (0 : ℤ) ≤ (ω.width : ℤ) := by positivity
  rcases hbirth hgrid hF hwhole B hB (Nat.pos_of_ne_zero hB0) hdB hab
    (hlink B hB (Nat.pos_of_ne_zero hB0) hdB hab) hUpper j hj i k hik hne with h | h
  · exact balanced_birth_side_false hF hH hwhole hNH hw0 hwp hBz h
  · exact balanced_birth_side_false (isConnectedSkew_rotate hF) (isConnectedSkew_rotate hH)
      (by rw [cellSchur_rotate, cellSchur_rotate]; exact hwhole) (span_rotate.trans hNH) hw0 hwp hBz h

end SkewRestorationBash
