/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TerminalSpectrumActual

/-!
# The terminal weak-board spectrum for actual caps (`a12terminal:spectrum`)

One statement carrying the three parts of the theorem for actual caps `T` and `L` with
`P_L = P_T + a r`: the literal possibilities with their rank and area table, the count `n + 2` of
candidate boards, and weak feasibility and determination by rank and area within the list.
-/

namespace SkewRestorationBash

open scoped BigOperators
open SkewCoframeRigidity.Coframe (CohField)

theorem terminal_spectrum_complete {n : ℕ} (T L : PhysicalCoframeCap n)
    (a r : Fin (n + 1) → CohField)
    (hL : ∀ x y, L.negativeInverse x y = T.negativeInverse x y + a x * r y)
    (hr : r (Fin.last n) = 1) (hrs : ∀ y, r y ≠ 0 → y = Fin.last n ∨ y ∈ T.rows)
    (hTlast : Fin.last n ∉ T.rows) (hlc : Fin.last n ∉ T.cols)
    (hT : ∀ x, 0 ≤ PeriodBand.height (T.rows.map Fin.valEmbedding) (T.cols.map Fin.valEmbedding) x) :
    -- the literal possibilities with rank and area
    ((L.rows = T.rows ∧ L.cols = T.cols ∧ L.rows.card = T.rows.card ∧ capArea L = capArea T) ∨
      (∃ i ∈ T.rows, L.rows = insert (Fin.last n) (T.rows.erase i) ∧ L.cols = T.cols ∧
        L.rows.card = T.rows.card ∧ capArea L = capArea T + n - i.val) ∨
      (∃ c ∉ T.cols, L.rows = insert (Fin.last n) T.rows ∧ L.cols = insert c T.cols ∧
        L.rows.card = T.rows.card + 1 ∧ capArea L = capArea T + n - c.val)) ∧
    -- exactly `n + 2` candidate boards
    (terminalCandidates n (T.rows.map Fin.valEmbedding)
      (T.cols.map Fin.valEmbedding)).card = n + 2 ∧
    -- every candidate is a weakly feasible square board
    (∀ B ∈ terminalCandidates n (T.rows.map Fin.valEmbedding) (T.cols.map Fin.valEmbedding),
      B.1.card = B.2.card ∧ ∀ x, 0 ≤ PeriodBand.height B.1 B.2 x) ∧
    -- rank and area determine the board within the list
    (∀ B ∈ terminalCandidates n (T.rows.map Fin.valEmbedding) (T.cols.map Fin.valEmbedding),
      ∀ B' ∈ terminalCandidates n (T.rows.map Fin.valEmbedding) (T.cols.map Fin.valEmbedding),
        B.1.card = B'.1.card → weakArea B.1 B.2 = weakArea B'.1 B'.2 → B = B') := by
  have hlt : ∀ x : Fin (n + 1), x ≠ Fin.last n → x.val < n := fun x hx => by
    have := x.isLt
    have h2 : x.val ≠ n := fun h => hx (Fin.ext (by simpa using h))
    omega
  have hI : (T.rows.map Fin.valEmbedding) ⊆ Finset.range n := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact Finset.mem_range.mpr (hlt x fun h => hTlast (h ▸ hx))
  have hcard : (T.rows.map Fin.valEmbedding).card = (T.cols.map Fin.valEmbedding).card := by
    rw [Finset.card_map, Finset.card_map]
    exact cap_card_eq T
  refine ⟨terminal_spectrum_table T L a r hL hr hrs hTlast, cap_candidates_card T hTlast hlc,
    terminalCandidates_feasible hI hT hcard, ?_⟩
  intro B hB B' hB' hr' ha
  exact terminalCandidates_determined hI hB hB' hr' ha

end SkewRestorationBash
