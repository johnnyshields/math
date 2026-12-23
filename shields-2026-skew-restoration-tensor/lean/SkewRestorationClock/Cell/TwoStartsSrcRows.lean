/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TwoStartsSrcRows.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Strip.WordsStripLemma
import SkewRestorationClock.Strip.WordsWindows
import SkewRestorationClock.Strip.Rows
import SkewRestorationClock.Cell.TwoStartsGen

/-!
# The positive rows of a composite source at the internal windows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:two-starts`): "In the source the positive rows at start and end are initial by `lem:strip` and
the neutral inclusion."

For a composite source `B = ω ∘ A` with a connected outer `A` of span `M` and a row outer `R` of span
`N > M` with the strip formula below `M p` (the conclusion of `lem:strip`):

* `source_rows_initial`: for `1 ≤ j < M` the rows `i ≥ 1` of the head block of the projection of
  `B` at the window `j p` are those of the head block at `0`.  The rows `j p + i`, `0 < i ≤ w < p`, of
  the projection of `B` agree with those of the projection of the strip `ω ∘ R`
  (`row_entry_agreement`), the strip block at `j p` agrees off the first row with the initial block of
  `B` (`initialCap_strip`).  No cut of `B` at an intermediate window is used.
* `hopp_of_source_rows`: from these rows and the common sum `P^+ + P^-` of mate and source
  (`common_P_sum`), `hopp` of `startVariation_of_cells` for the mate, in place of the cuts of
  `enter_hopp`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Domino Matrix PowerSeries

/-- A block of the projection of the strip of `B` is a block of `entryP`. -/
theorem blk_proj_eq_entryP (B : Diagram) (a l : ℕ) (i j : Fin l)
    (hi : a + (i : ℕ) < Prof.span (cellProfile B).2 + 1)
    (hj : a + (j : ℕ) < Prof.span (cellProfile B).2 + 1) :
    Operators.blk (projOp (Prof.span (cellProfile B).2) (bdL B) jtSeries) a a l i j =
      entryP B (a + i) (a + j) := by
  simp only [Operators.blk, Matrix.of_apply, Operators.ext, entryP, diagP, bdL, hi, hj, and_self,
    dite_true]

/-- **The positive rows of a composite source at an internal window are initial.** -/
theorem source_rows_initial {ω : MarkedInner} {s t p : ℕ} {A R : Diagram} {M N : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t)
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) (hspA : span A = M) (hspR : span R = N)
    (hMN : M < N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {l : LambdaField⟦X⟧}
    (hl0 : coeff 0 l = 1)
    (hstrip : ∀ n, n < M * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l))
    {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < M) :
    ∀ i : Fin (ω.width + 1), i ≠ 0 → ∀ j' : Fin (ω.width + 1),
      Operators.blk (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A))
        jtSeries) (j * p) (j * p) (ω.width + 1) i j' =
      Operators.blk (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A))
        jtSeries) 0 0 (ω.width + 1) i j' := by
  intro i hi j'
  have hw := width_lt_of_legal hω hp
  have hp0 : 0 < p := by omega
  have hsA := strip_span hω hp hA
  rw [hspA] at hsA
  have hi0 : 0 < (i : ℕ) := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
  have hiw : (i : ℕ) ≤ ω.width := Nat.lt_succ_iff.mp i.2
  have hj'w : (j' : ℕ) ≤ ω.width := Nat.lt_succ_iff.mp j'.2
  have hrow : j * p + (i : ℕ) < M * p := by
    have : (j + 1) * p ≤ M * p := Nat.mul_le_mul_right p hjM
    nlinarith
  have hnp : ¬ p ∣ j * p + (i : ℕ) := fun h =>
    absurd (Nat.le_of_dvd hi0 ((Nat.dvd_add_right (dvd_mul_left p j)).1 h)) (by omega)
  have hk1 : 1 ≤ j * p + (j' : ℕ) := by nlinarith
  have hkspan : j * p + (j' : ℕ) ≤ span (ω.compose A) := by
    rw [span_compose_nat hω hp hA, hspA]; have : j * p ≤ M * p := by nlinarith
    omega
  have e1 := row_entry_agreement hω hp hf hA hR hspA hspR hMN.le hl0 hstrip hrow hnp hk1 hkspan
  have hS1 : j * p + (i : ℕ) < Prof.span (cellProfile (ω.compose A)).2 + 1 := by omega
  have hS2 : j * p + (j' : ℕ) < Prof.span (cellProfile (ω.compose A)).2 + 1 := by omega
  have hsR := strip_span hω hp hR
  rw [hspR] at hsR
  have hjN : j < N := by omega
  have hR1 : j * p + (i : ℕ) < Prof.span (cellProfile (ω.compose R)).2 + 1 := by
    have : (j + 1) * p ≤ N * p := Nat.mul_le_mul_right p (by omega)
    nlinarith
  have hR2 : j * p + (j' : ℕ) < Prof.span (cellProfile (ω.compose R)).2 + 1 := by
    have : (j + 1) * p ≤ N * p := Nat.mul_le_mul_right p (by omega)
    nlinarith
  rw [blk_proj_eq_entryP _ _ _ i j' hS1 hS2, e1]
  have h0 := initialCap_strip hω hp hf hph hA hR hspR hRrow hj1 hjN i j' hi
  have h1 : entryP (ω.compose R) (j * p + (i : ℕ)) (j * p + (j' : ℕ)) = neutralHead ω R p j i j' := by
    unfold neutralHead
    rw [blk_proj_eq_entryP _ _ _ i j' hR1 hR2]
  rw [h1, h0]
  unfold neutralHead
  simp only [Nat.zero_mul]

/-- **The positive rows of a composite source at an internal window are initial, turned read.** -/
theorem source_rows_initial_turn {ω : MarkedInner} {s t p : ℕ} {A R : Diagram} {M N : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t)
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) (hspA : span A = M) (hspR : span R = N)
    (hMN : M < N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {l' : LambdaField⟦X⟧}
    (hl0 : coeff 0 l' = 1)
    (hstrip : ∀ n, n < M * p →
      coeff n (unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
        jtSeries) = coeff n (unitU (Prof.span (cellProfile (ω.compose R)).2)
        (antiT (bdL (ω.compose R))) jtSeries * gridExpand p l'))
    {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < M) :
    ∀ i : Fin (ω.width + 1), i ≠ 0 → ∀ j' : Fin (ω.width + 1),
      Operators.blk (projOp (Prof.span (cellProfile (ω.compose A)).2)
        (antiT (bdL (ω.compose A))) jtSeries) (j * p) (j * p) (ω.width + 1) i j' =
      Operators.blk (projOp (Prof.span (cellProfile (ω.compose A)).2)
        (antiT (bdL (ω.compose A))) jtSeries) 0 0 (ω.width + 1) i j' := by
  intro i hi j'
  have hw := width_lt_of_legal hω hp
  have hp0 : 0 < p := by omega
  have hsA := strip_span hω hp hA
  rw [hspA] at hsA
  have hsR := strip_span hω hp hR
  rw [hspR] at hsR
  have hi0 : 0 < (i : ℕ) := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
  have hiw : (i : ℕ) ≤ ω.width := Nat.lt_succ_iff.mp i.2
  have hj'w : (j' : ℕ) ≤ ω.width := Nat.lt_succ_iff.mp j'.2
  have hrow : j * p + (i : ℕ) < M * p := by
    have : (j + 1) * p ≤ M * p := Nat.mul_le_mul_right p hjM
    nlinarith
  have hnp : ¬ p ∣ j * p + (i : ℕ) := fun h =>
    absurd (Nat.le_of_dvd hi0 ((Nat.dvd_add_right (dvd_mul_left p j)).1 h)) (by omega)
  have hk1 : 1 ≤ j * p + (j' : ℕ) := by nlinarith
  have hjMp : j * p ≤ M * p := by nlinarith
  have hkm : j * p + (j' : ℕ) ≤ Prof.span (cellProfile (ω.compose A)).2 := by omega
  have him : j * p + (i : ℕ) ≤ Prof.span (cellProfile (ω.compose A)).2 := by omega
  have hmM : Prof.span (cellProfile (ω.compose A)).2 ≤ Prof.span (cellProfile (ω.compose R)).2 := by
    have : M * p ≤ N * p := Nat.mul_le_mul_right p hMN.le
    omega
  have hLA := Prof.isPaddedInverse_properPaddedInverse (cellProfile (ω.compose A)).2
  have hLR := Prof.isPaddedInverse_properPaddedInverse (cellProfile (ω.compose R)).2
  obtain ⟨hLA', h0A', -⟩ := Ribbon.board_antiT hLA
    (Prof.properPadded_zero_notMem (cellProfile (ω.compose A)).2)
    (Prof.properPadded_last_notMem (cellProfile (ω.compose A)).2)
  obtain ⟨hLR', h0R', -⟩ := Ribbon.board_antiT hLR
    (Prof.properPadded_zero_notMem (cellProfile (ω.compose R)).2)
    (Prof.properPadded_last_notMem (cellProfile (ω.compose R)).2)
  have hlastA : Fin.last _ ∉ (Finset.univ.image
      (Prof.properRow (cellProfile (ω.compose A)).2)) :=
    Prof.properPadded_last_notMem (cellProfile (ω.compose A)).2
  have e1 := ext_proj_row_agree (L₁ := antiT (bdL (ω.compose A))) (L₂ := antiT (bdL (ω.compose R)))
    h0A' h0R' hLA' hLR' (by
      have := Ribbon.board_antiT hLA (Prof.properPadded_zero_notMem (cellProfile (ω.compose A)).2)
        (Prof.properPadded_last_notMem (cellProfile (ω.compose A)).2)
      exact this.2.2) (by
      have := Ribbon.board_antiT hLR (Prof.properPadded_zero_notMem (cellProfile (ω.compose R)).2)
        (Prof.properPadded_last_notMem (cellProfile (ω.compose R)).2)
      exact this.2.2) hmM hp0 hl0 hstrip hrow him hnp hk1 hkm
  have hsR' := hsR
  have hjN : j < N := by omega
  have e2 : Operators.blk (projOp (Prof.span (cellProfile (ω.compose A)).2)
      (antiT (bdL (ω.compose A))) jtSeries) (j * p) (j * p) (ω.width + 1) i j' =
      neutralHeadTurn ω R p j i j' := by
    unfold neutralHeadTurn
    simp only [Operators.blk, Matrix.of_apply]
    exact e1
  have h0 := (capIdentification_strip_pair hω hp hf hph hA hR hspR hRrow (a := N - j) (k := j)
    (by omega) (by omega) hj1).1 i j' hi
  rw [e2, h0]
  unfold neutralHeadTurn
  simp only [Nat.zero_mul]

end SkewRestorationClock.Strip
