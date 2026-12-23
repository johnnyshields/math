/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.GeneralMarkSolution
import SkewRestorationBash.Exit.CellsHeadsSplit
import SkewRestorationBash.Exit.CellsRunWords

/-!
# The head words of the source, and the translation of node words to `CellsHeadWordsAt`

The composite source `ω.compose D` reads, at the head positions `j p + r`, `0 < r ≤ w`, of any grid
`j < span D`, the word of the inner `ω.E` at `r` off the variable slots (`Xw_residue` and the first
period, `native_words_first_period` with the single cell).  A node of a run that has the source's
words at the positions of its head interval therefore has the head words of `CellsHeadWordsAt`.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- **The head words of the composite source.** -/
theorem source_head_words {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ} (hph : ω.HasPhases s t)
    (hp : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D) {j : ℕ} (hj : j < span D)
    {r : ℤ} (hr0 : 0 < r) (hrw : r ≤ ω.widthZ) :
    (r ∉ holesB ω.case s t → Xw (ω.compose D) ((j : ℤ) * ω.period + r) = Xw ω.E r) ∧
    (r ∉ holesA ω.case s t → Yw (ω.compose D) ((j : ℤ) * ω.period + r) = Yw ω.E r) := by
  have hpos := hω.period_pos
  have hwp : ω.widthZ < ω.period := hω.2.2.1.2
  have hmod : ((j : ℤ) * ω.period + r) % ω.period = r := by
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hr0.le (by omega)]
  have hk0 : 0 < (j : ℤ) * ω.period + r := by
    have : (0 : ℤ) ≤ (j : ℤ) * ω.period := by positivity
    omega
  have hkm : (j : ℤ) * ω.period + r ≤ (span D : ℤ) * ω.period := by
    have hj' : (j : ℤ) + 1 ≤ span D := by exact_mod_cast hj
    nlinarith
  have hU : IsConnectedSkew ({(0, 0)} : Diagram) := isConnectedSkew_singleton _
  have hfirst := native_words_first_period hω hph hp hD hU (k := r) hr0.le (by omega)
  rw [compose_zero_cell] at hfirst
  have hrr : r % ω.period = r := Int.emod_eq_of_lt hr0.le (by omega)
  constructor
  · intro hs
    rw [Xw_residue hω hph hp hD hk0 hkm (by rw [hmod]; exact hr0) (by rw [hmod]; exact hs), hmod]
    exact hfirst.1 (by rw [hrr]; exact hs)
  · intro hs
    rw [Yw_residue hω hph hp hD hk0 hkm (by rw [hmod]; exact hr0) (by rw [hmod]; exact hs), hmod]
    exact hfirst.2 (by rw [hrr]; exact hs)

/-- **`CellsHeadWordsAt` from the source's words.**  If the mate's words at the positions of the
head interval of grid `j` are those of the composite source, the mate has the head words of the
chart's inner. -/
theorem cellsHeadWordsAt_of_source {H : Diagram} {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D) {j : ℕ}
    (hj : j < span D)
    (hX : ∀ r : ℤ, 0 < r → r ≤ ω.widthZ →
      Xw H ((j : ℤ) * ω.period + r) = Xw (ω.compose D) ((j : ℤ) * ω.period + r))
    (hY : ∀ r : ℤ, 0 < r → r ≤ ω.widthZ →
      Yw H ((j : ℤ) * ω.period + r) = Yw (ω.compose D) ((j : ℤ) * ω.period + r)) :
    CellsHeadWordsAt H ω s t j := by
  intro r hr0 hrw
  have h := source_head_words hω hph hp hD hj hr0 hrw
  exact ⟨fun hs => (hX r hr0 hrw).trans (h.1 hs), fun hs => (hY r hr0 hrw).trans (h.2 hs)⟩

/-- **Node words give `CellsHeadWordsAt`.**  The word equalities at the positions `g p + x`,
`x ≤ w`, of a node (the conclusion of `node_words_eq_of_upper` and `run_words_of_ingredients`) for the
composite source `F = ω.compose D` are the head words of the chart's inner at the grid `g`.  The
node-word conclusion of `cells_run_eq` (a fully free run) has this exact form at the grid `b + i`, so
this statement closes both kinds of run. -/
theorem cellsHeadWordsAt_of_node {H : Diagram} {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D) {g : ℕ}
    (hg : g < span D)
    (hnode : ∀ x : Fin (ω.width + 1),
      Xw H ((g * ω.period.toNat + 0 + x.val : ℕ) : ℤ) =
        Xw (ω.compose D) ((g * ω.period.toNat + 0 + x.val : ℕ) : ℤ) ∧
      Yw H ((g * ω.period.toNat + 0 + x.val : ℕ) : ℤ) =
        Yw (ω.compose D) ((g * ω.period.toNat + 0 + x.val : ℕ) : ℤ)) :
    CellsHeadWordsAt H ω s t g := by
  have hpZ : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg (hω.period_pos.le)
  have hwZ : ω.widthZ = (ω.width : ℤ) := rfl
  have key : ∀ r : ℤ, 0 < r → r ≤ ω.widthZ → ∃ x : Fin (ω.width + 1), (x.val : ℤ) = r ∧
      ((g * ω.period.toNat + 0 + x.val : ℕ) : ℤ) = (g : ℤ) * ω.period + r := by
    intro r hr0 hrw
    refine ⟨⟨r.toNat, by omega⟩, by simp; omega, ?_⟩
    push_cast
    rw [hpZ]
    have : ((r.toNat : ℕ) : ℤ) = r := by omega
    simp only [this]; ring
  refine cellsHeadWordsAt_of_source hω hph hp hD hg ?_ ?_
  · intro r hr0 hrw
    obtain ⟨x, hx, he⟩ := key r hr0 hrw
    rw [← he]; exact (hnode x).1
  · intro r hr0 hrw
    obtain ⟨x, hx, he⟩ := key r hr0 hrw
    rw [← he]; exact (hnode x).2

end SkewRestorationBash
