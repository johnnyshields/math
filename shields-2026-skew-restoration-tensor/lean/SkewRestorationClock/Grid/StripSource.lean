/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/StripSource.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Grid.FreeCutsInputs
import SkewRestorationClock.Strip.Bounds
import SkewRestorationClock.Strip.Band
import SkewRestorationClock.Grid.StripCut
import SkewRestorationClock.Ribbon.HeadCuts

/-!
# The source crossing entries at the start of a head vanish

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "A cross-band upper entry of reach below `p` cannot run from a grid
opening to a phase-`w` close.  Thus the paired source `𝒦` vanishes there by at least one of the two
restrictions."

For the source composite `B = A ∘_ω E` and the boundary `i p` at the start of the head `J_i`,
`i ≤ M`, every upper entry across the boundary of reach below `p` starts at a row `a` with
`(i - 1) p < a < i p`, a nongrid row; by the row bound of `lem:strip` (`Strip.rowP_plus`,
`Strip.rowP_minus`) it has no entry at columns `≥ bandEnd ≤ i p`.  Hence `SourceCrossZero` holds at
`i p` (`sourceCrossZero_headStart`).  At the end `i p + w + 1` of a head the grid row `i p` is not
covered by these bounds and `SourceCrossZero` there stays an input.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Strip PowerSeries

variable {ω : MarkedInner} {p : ℕ}

/-- **`SourceCrossZero` at the start `i p` of a head.** -/
theorem sourceCrossZero_headStart (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) {M N : ℕ}
    (hspA : span A = M) (hspR : span R = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {l l' : LambdaField⟦X⟧} (hl0 : coeff 0 l = 1)
    (hl0' : coeff 0 l' = 1)
    (hstrip : ∀ n, n < M * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l))
    (hstrip' : ∀ n, n < M * p →
      coeff n (unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
        jtSeries) = coeff n (unitU (Prof.span (cellProfile (ω.compose R)).2)
        (antiT (bdL (ω.compose R))) jtSeries * gridExpand p l'))
    {i : ℕ} (hi : i ≤ M) :
    SourceCrossZero (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries)
      (projOp (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A))) jtSeries)
      (i * p) p := by
  have hp0 : 0 < p := by omega
  have hw : ω.width < p := by
    have := hω.2.2.1.2
    have : (ω.width : ℤ) < p := by rw [← hp]; exact this
    exact_mod_cast this
  have rP := rowP_plus hω hp hf hA hR hspA hspR hMN hRrow hl0 hstrip
  have rM := rowP_minus hω hp hf hA hR hspA hspR hMN hRrow hl0' hstrip'
  intro a b ha hb hd
  have hip : i * p ≤ M * p := Nat.mul_le_mul_right p hi
  have hlt : (a : ℕ) < M * p := by omega
  -- the row is not a grid row, and its band ends at or before `i p`
  have hnp : ¬ p ∣ (a : ℕ) := by
    intro ⟨c, hc⟩
    have h1 : c < i := by
      by_contra hno
      have : i * p ≤ p * c := by rw [mul_comm p c]; exact Nat.mul_le_mul_right p (by omega)
      omega
    have h2 : (c + 1) * p ≤ i * p := Nat.mul_le_mul_right p h1
    rw [Nat.add_mul, one_mul] at h2
    have : p * c + p ≤ (b : ℕ) := by rw [mul_comm p c] at *; omega
    omega
  have hbe : bandEnd p ω.width a ≤ b := by
    have h1 := bandEnd_le (p := p) (w := ω.width) (i := (a : ℕ)) hp0 hw
    have h2 : ((a : ℕ) / p + 1) * p ≤ i * p := by
      apply Nat.mul_le_mul_right
      have : (a : ℕ) / p < i := by
        rw [Nat.div_lt_iff_lt_mul hp0]; exact ha
      omega
    omega
  have e1 := rP a hlt hnp b hbe
  have e2 := rM a hlt hnp b hbe
  rw [Operators.ext_fin] at e1 e2
  exact ⟨e1, e2⟩

open SkewRestorationClock.Ribbon in
/-- **`SourceCrossZero` at the end `i p + w + 1` of a head when the source is cut there.**  If the
outer `A` has height one at `i` and at `M - 1 - i` (`i < M`), the board of `A ∘_ω E` and its turn are
cut at `i p + w + 1` (`heightB_compose_head`, `heightB_compose_private` and the reflection of the
cut), so all upper entries of both projections across it vanish, whatever their reach.  Without
these heights the entries from the grid row `i p` into the private interval can be nonzero and
`SourceCrossZero` at head ends stays an input. -/
theorem sourceCrossZero_headEnd_of_heights (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {A : Diagram} (hA : IsConnectedSkew A) {M i : ℕ} (hspA : span A = M) (hi : i < M)
    (h1 : heightB A i = 1) (h2 : heightB A (M - 1 - i) = 1) :
    SourceCrossZero (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries)
      (projOp (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A))) jtSeries)
      (i * p + ω.width + 1) p := by
  have hC := hω.isConnectedSkew_compose hA
  have hsA := span_compose_nat hω hp hA
  rw [hspA] at hsA
  have hspan : Prof.span (cellProfile (ω.compose A)).2 = M * p + ω.width := by
    rw [span_cellProfile hC, hsA]
  have hw : ω.width < p := by
    have := hω.2.2.1.2
    have : (ω.width : ℤ) < p := by rw [← hp]; exact this
    exact_mod_cast this
  have hp0 : 0 < p := by omega
  have hMp : (i + 1) * p ≤ M * p := Nat.mul_le_mul_right p hi
  rw [Nat.add_mul, one_mul] at hMp
  have hcut : IsCut (bdL (ω.compose A)) (i * p + ω.width + 1) := by
    have := isCut_compose_end hω hp hf hA (a := i) (l := 0) (by omega) h1
    simpa using this
  have hcut' : IsCut (antiT (bdL (ω.compose A))) (i * p + ω.width + 1) := by
    refine isCut_antiT_of (bdL (ω.compose A)) (by omega) ?_
    have hdd : Prof.span (cellProfile (ω.compose A)).2 + 1 - (i * p + ω.width + 1) = (M - i) * p := by
      rw [hspan]
      have : (M - i) * p + i * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
      omega
    rw [hdd]
    have hMi : M - i = (M - 1 - i) + 1 := by omega
    have hle : (M - i) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    have hpos : 1 ≤ (M - i) * p := Nat.mul_pos (by omega) hp0
    have hlt : (M - i) * p - 1 ≤ span (ω.compose A) := by omega
    have hh : heightB (cellProfile (ω.compose A)).2.cells ((M - i) * p - 1) = 1 := by
      rw [heightB_cellProfile hC hlt, hMi, heightB_compose_private hω hp hf hA (by omega), h2]
    exact isCut_properPadded_generic (cellProfile (ω.compose A)).2 hpos (by omega) hh
  intro a b ha hb _
  have e1 := cutAt_projOp_of_isCut (bdL (ω.compose A)) jtSeries hcut a b ha hb
  have e2 := cutAt_projOp_of_isCut (antiT (bdL (ω.compose A))) jtSeries hcut' a b ha hb
  exact ⟨e1, e2⟩

end SkewRestorationClock.Grid
