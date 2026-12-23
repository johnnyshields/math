/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Words/Signals.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Words.Ports

/-!
# The ports of a strip and the flags of a closed word

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`sec:windows`, `eq:signals`) and the combinatorial part of «Calibration on the pitch grid»
(`lem:extension`: the port masks at `a + j` are `[j ∈ Y_c]`, `[j ∉ X_c]`, and the coarse square
has as many rows as columns).

The two signals of a strip are the two support labels of its words: `U` is the label `Y` and `V`
is the label `X` (whose support is `1 - X`).  The two ports of the block `j` are ordered by the
support bits `y_j`, `1 - x_j` of the outer, not by phase.  `portLabels` gives the label carrying
`y_j` (at phase `t`) and the label carrying `1 - x_j` (at phase `s`) for each type:

| | `y_j` | `1 - x_j` |
|---|---|---|
| HH | `(U, t)` | `(V, s)` |
| VV | `(V, t)` | `(U, s)` |
| HV | `(V, t)` | `(V, s)` |
| VH | `(U, t)` | `(U, s)` |
| empty | `(U, 0)` | `(V, 0)` |

* `portEquations_support`, `compose_signals`: the support bit at each port is the outer support
  bit (`eq:signals`);
* `portSlots_eq_labels`: the two ports are the two variable slots, and they are distinct
  (`ports_distinct`: "even at equal phases the two labeled positions are distinct");
* `flags_balanced`: a closed word has as many `Y` flags as `X` flags (`lem:extension`: the full
  coarse Jacobi--Trudi square is square).

Sorry-free.
-/

namespace SkewRestorationClock.Words

open SkewGluing

/-- The label carrying the support bit `y_j` of the outer (`U = Y`, `V = X`). -/
def yPortLabel : AttachCase → Label
  | .a => .Y
  | .b => .X
  | .c => .X
  | .d => .Y

/-- The label carrying the support bit `1 - x_j` of the outer. -/
def xPortLabel : AttachCase → Label
  | .a => .X
  | .b => .Y
  | .c => .X
  | .d => .Y

/-- **`eq:signals`, word level.**  The support bit of the port at phase `t` with label
`yPortLabel` is `y`, and that of the port at phase `s` with label `xPortLabel` is `1 - x`. -/
theorem portEquations_support {cs : AttachCase} {X Y : ℕ → ℤ} {p s t j : ℕ} {x y : ℤ}
    (h : PortEquations cs X Y p s t j x y) :
    support X Y (yPortLabel cs) (j * p + t) = y ∧
      support X Y (xPortLabel cs) (j * p + s) = 1 - x := by
  cases cs <;> simp only [PortEquations, yPortLabel, xPortLabel, support] at h ⊢ <;>
    omega

/-- **`eq:signals`.**  For a legal mark with phases `(s, t)` and a connected outer, the support
bits of the two ports of the block `j` are the support bits `y_j`, `1 - x_j` of the outer. -/
theorem compose_signals {ω : MarkedInner} {A : Diagram} {p : ℕ} (hω : ω.IsLegal)
    (hp : ω.period = p) {s t : ℕ} (hph : ω.HasPhases s t) (hA : IsConnectedSkew A) {j : ℕ}
    (hj : j ≤ span A) :
    support (wordX (ω.compose A)) (wordY (ω.compose A)) (yPortLabel ω.case) (j * p + t) =
        wordY A j ∧
      support (wordX (ω.compose A)) (wordY (ω.compose A)) (xPortLabel ω.case) (j * p + s) =
        1 - wordX A j :=
  portEquations_support (compose_ports_words hω hp hph hA hj)

/-- The variable slots of the table are the two ports. -/
theorem portSlots_eq_labels (cs : AttachCase) (s t : ℕ) :
    portSlots cs s t = {(yPortLabel cs, t), (xPortLabel cs, s)} := by
  cases cs <;> simp only [portSlots, yPortLabel, xPortLabel]
  all_goals first | rfl | exact Finset.pair_comm _ _

/-- The two labeled positions of the ports are distinct, also at equal phases (and at the empty
overlap), provided `s ≠ t` in the mixed cases. -/
theorem ports_distinct {cs : AttachCase} {s t : ℕ} (h : cs.IsMixed → s ≠ t) :
    (yPortLabel cs, t) ≠ (xPortLabel cs, s) := by
  cases cs
  · simp [yPortLabel, xPortLabel]
  · simp [yPortLabel, xPortLabel]
  · have := h (Or.inl rfl)
    simpa [yPortLabel, xPortLabel] using fun e => this e.symm
  · have := h (Or.inr rfl)
    simpa [yPortLabel, xPortLabel] using fun e => this e.symm

/-- **The flags of a closed word balance.**  A closed word of span `m` has as many positions in
`[0, m]` with `Y = 1` as with `X = 1`: the full flags `Y_c`, `X_c` of a connected outer have equal
cardinality, so the coarse Jacobi--Trudi square of `lem:extension` is square. -/
theorem flags_balanced {N : ℕ} {X Y : ℕ → ℤ} (h : ClosedWord N X Y) :
    ((Finset.range (N + 1)).filter fun i => Y i = 1).card =
      ((Finset.range (N + 1)).filter fun i => X i = 1).card := by
  have hs := h.height_span
  have hY : ∑ i ∈ Finset.range (N + 1), Y i =
      (((Finset.range (N + 1)).filter fun i => Y i = 1).card : ℤ) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := (h.binary_le (k := i) (by have := Finset.mem_range.mp hi; omega)).2
    split_ifs with h1 <;> omega
  have hX : ∑ i ∈ Finset.range (N + 1), X i =
      (((Finset.range (N + 1)).filter fun i => X i = 1).card : ℤ) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := (h.binary_le (k := i) (by have := Finset.mem_range.mp hi; omega)).1
    split_ifs with h1 <;> omega
  unfold wordHeight at hs
  rw [Finset.sum_sub_distrib, hY, hX] at hs
  omega

end SkewRestorationClock.Words
