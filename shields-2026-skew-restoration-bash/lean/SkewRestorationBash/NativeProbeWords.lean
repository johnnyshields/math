/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.NativeSelectedStarts
import CornerGluing.HorizontalRow

/-!
# Closed words of the native row probe at every legal mark

The literal row probe is the composite of an actual horizontal row with a legal marked inner.  At
every position whose residue is not a variable slot its closed words repeat the native word of the
inner, and the variable slots read the closed words of the row: the pair `(x_j, y_j)` is `(0, 1)`
at `j = 0`, `(1, 0)` at the last block and `(0, 0)` in between.  No bound on the width, no
attachment case and no phase value is assumed.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing

/-- The closed words of a horizontal row of span `m` at its block coordinates: `(x_j, y_j)` is
`(0, 1)` at `0`, `(1, 0)` at `m` and `(0, 0)` strictly between. -/
theorem rowCells_closed_words {m : ℕ} (hm : 0 < m) {j : ℤ} (hj0 : 0 ≤ j) (hjm : j ≤ (m : ℤ)) :
    Xw (rowCells 0 (m : ℤ)) j = (if j = (m : ℤ) then 1 else 0) ∧
      Yw (rowCells 0 (m : ℤ)) j = (if j = 0 then 1 else 0) := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hspan : span (rowCells 0 (m : ℤ)) = m := by
    rw [span_rowCells, sub_zero, Int.toNat_natCast]
  have hpos : 1 ≤ (span (rowCells 0 (m : ℤ)) : ℤ) := by rw [hspan]; omega
  have hm0 : (m : ℤ) ≠ 0 := by omega
  by_cases h0 : j = 0
  · subst h0
    rw [Xw_zero, Yw_zero]
    simp [hm0.symm]
  by_cases hmj : j = (m : ℤ)
  · have e : j = (span (rowCells 0 (m : ℤ)) : ℤ) := by rw [hspan]; exact hmj
    rw [e, Xw_span hpos, Yw_span hpos]
    simp [hspan, hm.ne']
  have hj : 0 < j := by omega
  have hjm' : j < (m : ℤ) := by omega
  rw [Xw_of_mem (by omega) (by rwa [hspan]), Yw_of_mem (by omega) (by rwa [hspan]),
    wordA, wordB, minContent_rowCells hm', zero_add]
  unfold bitA bitB
  have hl : diagLo (rowCells 0 (m : ℤ)) (j - 1) = 0 := diagLo_rowCells (by omega) (by omega)
  have hl' : diagLo (rowCells 0 (m : ℤ)) j = 0 := diagLo_rowCells hj.le hjm'
  have hh : diagHi (rowCells 0 (m : ℤ)) (j - 1) = 0 :=
    CornerGluing.horizontalRow_diagHi (m := m) (by omega) (by omega)
  have hh' : diagHi (rowCells 0 (m : ℤ)) j = 0 :=
    CornerGluing.horizontalRow_diagHi (m := m) hj.le hjm'
  rw [hl, hl', hh, hh', sub_self]
  simp [hmj, h0]

/-- The closed words of the literal row probe of a legal marked inner at any phases: native word off
the variable slots, and the row's own bits on them. -/
theorem native_row_probe_words {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) {m : ℕ} (hm : 0 < m) :
    (∀ k : ℤ, 0 ≤ k → k ≤ (span (ω.compose (rowCells 0 (m : ℤ))) : ℤ) →
      (k % ω.period ∉ holesB ω.case s t →
        Xw (ω.compose (rowCells 0 (m : ℤ))) k =
          Xw ω.E (natPos ω.period (m : ℤ) k)) ∧
      (k % ω.period ∉ holesA ω.case s t →
        Yw (ω.compose (rowCells 0 (m : ℤ))) k =
          Yw ω.E (natPos ω.period (m : ℤ) k))) ∧
    ∀ j : ℤ, 0 ≤ j → j ≤ (m : ℤ) →
      portDecode ω.case s t ω.period (ω.compose (rowCells 0 (m : ℤ))) j =
        ((if j = (m : ℤ) then 1 else 0), (if j = 0 then 1 else 0)) := by
  have hD : IsConnectedSkew (rowCells 0 (m : ℤ)) := isConnectedSkew_rowCells (by exact_mod_cast hm)
  have hDs : span (rowCells 0 (m : ℤ)) = m := by
    rw [span_rowCells, sub_zero, Int.toNat_natCast]
  refine ⟨fun k hk0 hkN => ?_, fun j hj0 hjm => ?_⟩
  · have := hω.compose_native hph hp hD k hk0 hkN
    rwa [hDs] at this
  · have h := hω.compose_ports hph hD j hj0 (by rw [hDs]; exact hjm)
    rw [h]
    have := rowCells_closed_words hm hj0 hjm
    rw [this.1, this.2]

end SkewRestorationBash
