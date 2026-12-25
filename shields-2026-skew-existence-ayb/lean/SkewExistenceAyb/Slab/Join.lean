/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.RowData
import SkewExistenceAyb.Slab.Chart
import SkewExistenceAyb.Boundary.PairedInput

/-!
# Common units, and the slab comparisons joined to the chart

* `commonUnits_of_coequal`, `commonUnits_of_lag`: for a coequal pair the common lower units on
  both headings follow from the agreement of one heading below the lag.
* `isTranslate_of_commonUnits`: common units through the whole span force a translate, so the
  units can only be common on windows narrower than the word.
* `chart_of_short_slab`: windows of one word, one period apart, each compared with a reference
  window by the subtracted rows of `lem:short-slab`, give a chart.
-/

namespace SkewExistenceAyb.Slab

open SkewGluing SkewRestorationClock.Words Finset

variable {N b c d e n r m : ℕ} {A B F : Diagram}

/-- Two windows of one word have common units. -/
lemma commonUnits_self (hA : IsConnectedSkew A) (n : ℕ) : CommonUnits hA hA n :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- **Common units from one heading.**  For a coequal pair the turned units agree as far as the
direct ones do, by `eq:paired`. -/
theorem commonUnits_of_coequal (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : cellSchur A = cellSchur B) (hn : n ≤ span A + 1) (hU : ∀ k < n, uA hA k = uA hB k) :
    CommonUnits hA hB n := by
  refine ⟨hU, fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hp := paired_input hA hB h (m := k) (by omega)
    unfold pairedW at hp
    rw [sum_range_succ', sum_range_succ', uA_zero, uA_zero, one_mul, one_mul, Nat.sub_zero] at hp
    have hrest : ∑ j ∈ range k, uA hA (j + 1) * uA (isConnectedSkew_rotate hA) (k - (j + 1))
        = ∑ j ∈ range k, uA hB (j + 1) * uA (isConnectedSkew_rotate hB) (k - (j + 1)) := by
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.1 hj
      rw [hU (j + 1) (by omega), ih (k - (j + 1)) (by omega) (by omega)]
    rw [hrest] at hp
    exact add_left_cancel hp

/-- **Common units below the lag.** -/
theorem commonUnits_of_lag (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : cellSchur A = cellSchur B) {D : ℕ} (hD : D ≤ span A + 1)
    (hlag : ∀ i < D, uA hA i = uA hB i) (hn : n ≤ D) : CommonUnits hA hB n :=
  commonUnits_of_coequal hA hB h (hn.trans hD) fun k hk => hlag k (by omega)

/-- Common units through the span of two words of equal span force a translate. -/
theorem isTranslate_of_commonUnits (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hspan : span A = span B) (hU : CommonUnits hA hB (span A)) : IsTranslate A B := by
  refine eq_translate_of_uA_eq hA hB hspan (funext fun k => ?_)
  rcases lt_or_ge k (span A) with hk | hk
  · exact hU.left k hk
  have zero : ∀ {E : Diagram} (hE : IsConnectedSkew E), span E ≤ k → uA hE k = 0 := by
    intro E hE hk
    by_contra h
    have h1 := (uA_ne_zero_iff hE).1 h
    rw [boundaryY, mem_filter, mem_range] at h1
    obtain rfl : k = span E := by omega
    have hcw := (closedWord_wordX_wordY hE).cap_span.1
    omega
  rw [zero hA hk, zero hB (hspan ▸ hk)]

/-- A window `w` compared with a reference window `wr` of the same word: the data of
`lem:short-slab` other than the lists. -/
def Compared [NeZero b] {hF : IsConnectedSkew F} {s s₀ : ℕ} (c d e : ℕ)
    (Q : ℕ → ZMod b → HField) (w : Window hF rfl s n) (wr : Window hF rfl s₀ n) : Prop :=
  ∃ φ, CornersOnly w wr c d φ ∧
    (∀ x : Corner n c d φ, 0 < φ + x.1.val ∧ φ + x.1.val < b) ∧
    ∀ D D', SlabStep b d c e Q D → IsSucc c e Q D D' →
      (∀ x y : Fin n, y.val = x.val + c → (wK w - wK wr) x y ≠ 0 → D ∣ φ + x.val) →
      SubtractedRows e D' Q w wr d c φ D

/-- **The slab windows give a chart.**  If the proper positions are covered by pairs of windows
one period apart, each window compared with a reference, and the two head cuts hold, the word has
a chart at `b`. -/
theorem chart_of_short_slab [NeZero b] {Q : ℕ → ZMod b → HField} (hQ : SlabLists b d c e Q)
    (hreach : SlabStep b d c e Q b) (hcd : c < d) (hF : IsConnectedSkew F) (hb : 2 ≤ b)
    (hm : 2 ≤ m) (hr : r < b) (hN : span F = m * b + r)
    (hcov : ∀ i, 1 ≤ i → i + b < span F → ∃ (s s₀ n : ℕ) (w : Window hF rfl s n)
      (w' : Window hF rfl (s + b) n) (wr : Window hF rfl s₀ n), s < i ∧ i ≤ s + n ∧
        Compared c d e Q w wr ∧ Compared c d e Q w' wr)
    (cut1 : heightB F (b - 1) = 1) (cut2 : heightB F (span F - b) = 1) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = b := by
  refine chart_of_windows hF hb hm hr hN (fun i h1 h2 => ?_) cut1 cut2
  obtain ⟨s, s₀, n, w, w', wr, hs, hsn, ⟨φ, vis, range, rows⟩, ⟨ψ, vis', range', rows'⟩⟩ :=
    hcov i h1 h2
  have h := (short_slab_of_rows hQ w wr (commonUnits_self hF n) hcd vis range hreach rows).1
  have h' := (short_slab_of_rows hQ w' wr (commonUnits_self hF n) hcd vis' range' hreach rows').1
  exact ⟨s, n, w, w', hs, hsn, h.trans h'.symm⟩

end SkewExistenceAyb.Slab
