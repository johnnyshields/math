-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/MateImplications.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/MateImplications.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/MateImplications.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.TwoCopyWords
import SkewGluing.Decoder.Native
import SkewGluing.Lines.FirstWindow

/-!
# The open mate implications of a legal upper mark

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:activation`, the mate implications `ph:UM`).

Let `ω` be a legal marked inner on a connected source `A = ω.E` of span `S`, with width `w` and
period `Q = S - w`.  In the two-copy diagram `F = Row₂ ∘_ω A` the first `Q` diagonals are those
of `A` (`wordB_compose_first`), and the last ones are those of `A` shifted by `Q`
(`words_compose_last`).  Away from the variable residues both words of `F` have period `Q`
(`periodExcept_both`), so the bit of `A` at a position `0 < x < w` and at `Q + x` agree.  At a
variable residue the port table (`compose_ports`) reads the cell row `Row₂`: in every attachment
case a row slot carries `0` at block zero and a column slot carries `0` at block two.  So a low row
is never lost and a high column is never new:

* `mates_of_legal`: `x ∈ X_A, 0 < x < w ⟹ Q + x ∈ X_A` and `y ∈ Y_A, Q < y < S ⟹ y - Q ∈ Y_A`,
  the open mate implications `ph:UM` (`Mates`), including endpoint contacts by the strict ranges.
* `mates_of_originalMark`: the mate implications of the source `E` of a landing at its original
  upper width.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

variable {ω : MarkedInner}

/-- At a variable residue the port table reads the cell row: a row slot carries `0` at block zero
and a column slot carries `0` at block two. -/
theorem twoCopy_hole_values (hl : ω.IsLegal) {s t : ℤ} (hph : ω.HasPhases s t) :
    (∀ x ∈ holesB ω.case s t, Xw (twoCopy ω) x = 0) ∧
      ∀ x ∈ holesA ω.case s t, Yw (twoCopy ω) (2 * ω.period + x) = 0 := by
  have h0 := hl.compose_ports hph row2_connected 0 le_rfl (by rw [span_row2]; omega)
  have h2 := hl.compose_ports hph row2_connected 2 (by omega) (by rw [span_row2])
  have hX2 : Xw row2 2 = 1 := by
    have := Xw_span (P := row2) (by rw [span_row2]; omega); rwa [span_row2] at this
  have hY2 : Yw row2 2 = 0 := by
    have := Yw_span (P := row2) (by rw [span_row2]; omega); rwa [span_row2] at this
  rw [Xw_zero, Yw_zero] at h0
  rw [hX2, hY2] at h2
  change portDecode ω.case s t ω.period (twoCopy ω) 0 = _ at h0
  change portDecode ω.case s t ω.period (twoCopy ω) 2 = _ at h2
  cases hc : ω.case <;> rw [hc] at h0 h2 <;>
    simp only [portDecode, Prod.mk.injEq, zero_mul, zero_add] at h0 h2 <;>
    simp only [holesA, holesB, Finset.mem_singleton, Finset.mem_insert, Finset.notMem_empty,
      false_implies, implies_true, forall_eq, forall_eq_or_imp, true_and, and_true] <;>
    omega

/-- **The bits of a legal inner at `x` and `Q + x`, `0 < x < w`.**  Off the variable residues they
agree; at a row slot the low bit is `0`, and at a column slot the high bit is `0`. -/
theorem mate_bits (hl : ω.IsLegal) {x : ℤ} (hx0 : 0 < x) (hxw : x < ω.width) :
    (Xw ω.E x = 1 → Xw ω.E (ω.period + x) = 1) ∧
      (Yw ω.E (ω.period + x) = 1 → Yw ω.E x = 1) := by
  obtain ⟨s, t, hph⟩ := hl.exists_hasPhases
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hQ : 0 < ω.period := by omega
  have hspC : (span (ω.compose row2) : ℤ) = 2 * ω.period + ω.width := by
    rw [MarkedInner.span_compose row2_connected hl, span_row2]
  -- the first window, the last window and the period
  have fB : Xw (twoCopy ω) x = Xw ω.E x := by
    unfold twoCopy
    rw [Xw_of_mem (by omega) (by omega), Xw_of_mem (by omega) (by omega),
      hl.wordB_compose_first row2_connected (by omega) (by omega)]
  have fA : Yw (twoCopy ω) x = Yw ω.E x := by
    unfold twoCopy
    rw [Yw_of_mem (by omega) (by omega), Yw_of_mem (by omega) (by omega),
      hl.wordA_compose_first row2_connected (by omega) (by omega)]
  have last := hl.words_compose_last row2_connected (k := 2 * ω.period + x)
    (by rw [span_row2]; omega) (by omega)
  rw [span_row2, show 2 * ω.period + x - ((2 : ℤ) - 1) * ω.period = ω.period + x by ring] at last
  have lB : Xw (twoCopy ω) (2 * ω.period + x) = Xw ω.E (ω.period + x) := by
    unfold twoCopy
    rw [Xw_of_mem (by omega) (by omega), Xw_of_mem (by omega) (by omega), last.2]
  have lA : Yw (twoCopy ω) (2 * ω.period + x) = Yw ω.E (ω.period + x) := by
    unfold twoCopy
    rw [Yw_of_mem (by omega) (by omega), Yw_of_mem (by omega) (by omega), last.1]
  obtain ⟨pA, pB⟩ := hl.periodExcept_both hph row2_connected
  have hp : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hQ.le
  have hL : (((span (ω.compose row2) - 1 : ℕ)) : ℤ) = 2 * ω.period + ω.width - 1 := by omega
  have hxm : x % ω.period = x := Int.emod_eq_of_lt hx0.le (by omega)
  have hxm' : (x + ω.period) % ω.period = x := by rw [Int.add_emod_right, hxm]
  have mem1 : x ∈ Finset.Icc (1 : ℤ) (((span (ω.compose row2) - 1 : ℕ) : ℤ) -
      ((ω.period.toNat : ℕ) : ℤ)) := by rw [Finset.mem_Icc, hL, hp]; omega
  have mem2 : x + ω.period ∈ Finset.Icc (1 : ℤ) (((span (ω.compose row2) - 1 : ℕ) : ℤ) -
      ((ω.period.toNat : ℕ) : ℤ)) := by rw [Finset.mem_Icc, hL, hp]; omega
  obtain ⟨hB, hA⟩ := twoCopy_hole_values hl hph
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases hh : x ∈ holesB ω.case s t
    · rw [← fB, hB x hh] at h; omega
    · have e1 := pB x mem1 (by rw [hp, hxm]; exact hh)
      have e2 := pB (x + ω.period) mem2 (by rw [hp, hxm']; exact hh)
      rw [hp] at e1 e2
      rw [← lB, ← h, ← fB]
      unfold twoCopy
      rw [Xw_of_mem (by omega) (by omega), Xw_of_mem (by omega) (by omega), e1, e2]
      congr 1; ring
  · by_cases hh : x ∈ holesA ω.case s t
    · rw [← lA, hA x hh] at h; omega
    · have e1 := pA x mem1 (by rw [hp, hxm]; exact hh)
      have e2 := pA (x + ω.period) mem2 (by rw [hp, hxm']; exact hh)
      rw [hp] at e1 e2
      rw [← fA, ← h, ← lA]
      unfold twoCopy
      rw [Yw_of_mem (by omega) (by omega), Yw_of_mem (by omega) (by omega), e1, e2]
      congr 1; ring

/-- **`ph:UM`: the open mate implications of a legal upper mark.**  On a source `A = ω.E` of span
`S` with upper width `w` and `Q = S - w`, a low row `0 < x < w` has the row mate `Q + x`, and a
high column `Q < y < S` has the column mate `y - Q`. -/
theorem mates_of_legal (hl : ω.IsLegal) :
    Mates ω.E ω.width ((span ω.E : ℤ) - ω.width) := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hA := hl.1.1
  have hQ : (span ω.E : ℤ) - ω.width = ω.period := by omega
  rw [hQ]
  refine ⟨fun x hx h0 hw => ?_, fun y hy h1 h2 => ?_⟩
  · rw [mem_betaX_iff_Xw hA] at hx ⊢
    exact ⟨by omega, by omega, (mate_bits hl h0 hw).1 hx.2.2⟩
  · rw [mem_betaY_iff_Yw hA] at hy ⊢
    have h := (mate_bits hl (x := y - ω.period) (by omega) (by omega)).2
    rw [show ω.period + (y - ω.period) = y by ring] at h
    exact ⟨by omega, by omega, h hy.2.2⟩

/-- **`ph:UM` at a landing.**  The source `E` of a landing satisfies the open mate implications at
its original upper width. -/
theorem mates_of_originalMark {L : LandingData} (o : OriginalMark L) : Mates L.E L.w L.Q := by
  have h := mates_of_legal o.legal
  rw [o.inner, o.width_eq] at h
  exact h

end SkewRibbonRecognition.Comparison
