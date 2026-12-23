/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.PackOfTrial

/-!
# The layout of a reading from cuts and covered packs, without the strip rows of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof, l. 777-785): "On a whole large interval the bare inverse is that of
`T_K`.  The outside cuts localize both triangular multiplications."

`Probes.readingLayout_of_packLate` builds the `ReadingLayout` of a reading from `StripHyp` of that
reading, the cuts of its uncovered windows and a `CoveredPackLate` per large interval.  The rows
of the private windows (`RowsOK`) are the only field it takes from the strip hypothesis of the
mate.  Here they are produced from the data already at hand:

* a window not inside a large interval has the cut at its end `(j + 1) p` (the next head is free, or
  a large interval starts there);
* a window inside a large interval `[a p, (a + l) p + w]` has its rows equal to those of the trial
  (`CoveredPackLate`), and the trial rows vanish after the band (`StripRows` of the trial).

`rowsOK_of_cuts_pack`: `RowsOK` at every window.  `readingLayout_of_cuts_pack`: the `ReadingLayout`
of the reading `projOp L` from the cuts at the free heads, at the ends of the large intervals and at
`p`, and a `CoveredPackLate` per large interval; the unit, idempotence, and zero first row are those
of the padded inverse.

Hypotheses that stay named (nothing is produced for them here):

* `FreeHeadCuts L p w Mw covered`, with `covered i` the head `i` lying in a large interval: the
  cuts of the board at both ends `i p` and `i p + w + 1` of every head not covered (the bounded
  crossing assertion of `lem:paired` with `d = p`; `Grid.isCut_of_free_head` produces them from the
  layout of the free head and the vanishing of the source's short crossings);
* `IsCut L p`, and the cuts of the board at both ends of each large interval (a positive component
  of the profile gives them: `Windows.isCut_before_comp`, `isCut_after_comp`);
* a `CoveredPackLate` of the reading for each large interval: a trial board, the equal window
  selections, and the gridded ratio of the gauges, from which the block formulas on the interval
  follow (`coveredPackLate_of_trial`).

The edge at the end of an interval whose after-window lies beyond the trial (a late or maximum
interval) is not produced: `edge_of_packLate` requires `(a + l + 1) p ≤ M_t p`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Domino PowerSeries

/-- A private row of the window `j` is a nongrid row of the band `j`. -/
theorem priv_row_nongrid {p w j i' : ℕ} (hi' : i' < p - (w + 1)) (hw : w + 1 ≤ p) :
    ¬ p ∣ j * p + (w + 1) + i' ∧ (j * p + (w + 1) + i') / p = j := by
  have e : (j + 1) * p = j * p + p := by ring
  have hq : (j * p + (w + 1) + i') / p = j := Nat.div_eq_of_lt_le (by omega) (by omega)
  refine ⟨?_, hq⟩
  intro h
  have h' : p ∣ (w + 1) + i' :=
    (Nat.dvd_add_right (dvd_mul_left p j)).1 (by rwa [Nat.add_assoc] at h)
  have := Nat.le_of_dvd (by omega) h'
  omega

/-- **`RowsOK` at every window** of a reading, from the cuts at the ends of the windows outside the
large intervals and the covered packs of the large intervals. -/
theorem rowsOK_of_cuts_pack {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {n : LambdaField⟦X⟧} {p w Mw : ℕ} (large : ℕ → ℕ → Prop) (hw : w + 1 ≤ p)
    (hfree : ∀ j ≤ Mw, (¬ ∃ a l, large a l ∧ a ≤ j ∧ j ≤ a + l) → IsCut L (j * p))
    (hint : ∀ a l, large a l → IsCut L (a * p))
    (hpackL : ∀ a l, large a l → CoveredPackLate (projOp m L jtSeries) n p a l w) :
    ∀ j, j + 1 ≤ Mw → RowsOK (projOp m L jtSeries) p w j := by
  intro j hj i' k hi' hk
  obtain ⟨hnd, hq⟩ := priv_row_nongrid (j := j) hi' hw
  by_cases hin : ∃ a l, large a l ∧ a ≤ j ∧ j < a + l
  · obtain ⟨a, l, hl, h1, h2⟩ := hin
    obtain ⟨T, KT, S, R, R2, Mt, hC, hK, hag, hMt⟩ := hpackL a l hl
    have hlt : j * p + (w + 1) + i' < (a + l + 1) * p := by
      have : (j + 1) * p ≤ (a + l) * p := Nat.mul_le_mul_right p (by omega)
      have e1 : (j + 1) * p = j * p + p := by ring
      have e2 : (a + l + 1) * p = (a + l) * p + p := by ring
      omega
    rw [hag _ hnd hlt k (by nlinarith)]
    have hltM : j * p + (w + 1) + i' < Mt * p := by omega
    exact hC.H1 _ k hltM hnd (by rw [hq]; exact hk)
  · push Not at hin
    have hcut : IsCut L ((j + 1) * p) := by
      by_cases hf : ∃ a l, large a l ∧ a ≤ j + 1 ∧ j + 1 ≤ a + l
      · obtain ⟨a, l, hl, h1, h2⟩ := hf
        have : a = j + 1 := by
          by_contra hne
          have haj : a ≤ j := by omega
          have := hin a l hl haj
          omega
        rw [← this]; exact hint a l hl
      · exact hfree (j + 1) hj hf
    exact ext_cut_proj L jtSeries hcut _ k (by
      have e : (j + 1) * p = j * p + p := by ring
      omega) hk

/-- **The `ReadingLayout` of the reading `projOp L`** from the cuts at the free heads, at `p` and at
the ends of the large intervals, and a covered pack per large interval. -/
theorem readingLayout_of_cuts_pack {m : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : 0 ∉ C) (hlast : Fin.last m ∉ I)
    {p w Mw : ℕ} (hp : 0 < p) (hw : w + 2 ≤ p) (hm : m = Mw * p + w)
    (large : ℕ → ℕ → Prop) (hcutp : IsCut L p)
    (hfree : FreeHeadCuts L p w Mw (fun i => ∃ a l, large a l ∧ a ≤ i ∧ i ≤ a + l))
    (hint : ∀ a l, large a l → IsCut L (a * p) ∧ IsCut L (a * p + (l * p + w + 1)))
    (hpackL : ∀ a l, large a l → CoveredPackLate (projOp m L jtSeries) (compN L) p a l w) :
    ReadingLayout (projOp m L jtSeries) (compN L) p w Mw large := by
  obtain ⟨hL', h0', -⟩ := board_antiT hL h0 hlast
  have hH : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero
  have hn : constantCoeff (compN L) ≠ 0 := by
    unfold compN
    rw [PowerSeries.constantCoeff_inv]
    exact inv_ne_zero (constantCoeff_wOf hH hU hU')
  have hrows : ∀ j, j + 1 ≤ Mw → RowsOK (projOp m L jtSeries) p w j :=
    rowsOK_of_cuts_pack large (by omega) (fun j hj hf => (hfree j hj hf).1)
      (fun a l hl => (hint a l hl).1) hpackL
  have hrowsp : ∀ d q, d < p → p ≤ q → ext (projOp m L jtSeries) d q = 0 := by
    intro d q hd hq
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · exact projOp_row_zero hL h0 q
    · exact ext_cut_proj L jtSeries hcutp d q hd hq
  refine
    { hrows := hrows, hrowsp := hrowsp, hn := hn, hcut := ?_
      hpack := fun a l hl => (hpackL a l hl).toPack
      hbdry := fun v hv a l hl i0 h1 h2 hi =>
        edge_of_packLate _ (compN L) hp (by omega) hi (by nlinarith) hrows hrowsp hn
          (hpackL a l hl) h1 h2 hv
      hPP := projOp_idem hL h0 }
  intro j hj hnc
  have hcj : ∀ a l, large a l → ¬ (a ≤ j ∧ j < a + l) := hnc
  by_cases hf : ∃ a l, large a l ∧ a ≤ j ∧ j ≤ a + l
  · obtain ⟨a, l, hl, h1, h2⟩ := hf
    have : j = a + l := by
      by_contra hne
      exact hcj a l hl ⟨h1, by omega⟩
    have hc := (hint a l hl).2
    have e : a * p + (l * p + w + 1) = j * p + (w + 1) := by
      rw [this]; ring
    rw [e] at hc
    exact fun k l' hk hl' => ext_cut_proj L jtSeries hc k l' hk hl'
  · have hc := (hfree j (by omega) hf).2
    exact fun k l' hk hl' => ext_cut_proj L jtSeries hc k l' hk hl'

end SkewRestorationClock.Probes
