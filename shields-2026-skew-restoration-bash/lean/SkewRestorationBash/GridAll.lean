/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.GridGeneral
import SkewRestorationBash.SlotColProbe
import SkewRestorationBash.ProbeContactGeneral

/-!
# Phases and the probe row at the terminal phase

The column phase bound and the long probe's row at the phase `t`, used by the grid unknowns on a
grid board and a larger probe board (`Rational.grid_unknowns_general_der₀`).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate MvPolynomial
  Finset

namespace Rational

open PeriodicModule

/-- The column phase of a mark lies in `[0, w]`. -/
theorem phases_col_le {ω : MarkedInner} {s t : ℤ} (hph : ω.HasPhases s t) :
    0 ≤ t ∧ t ≤ ω.widthZ := by
  rcases hph with ⟨-, rfl, rfl⟩ | ⟨-, hp⟩
  · exact ⟨le_rfl, by unfold MarkedInner.widthZ; positivity⟩
  · exact ⟨hp.2.2.1, by have := hp.2.2.2.1; omega⟩

/-- In attachments (b), (c) the long probe retains a row at the column phase of every interior
grid. -/
theorem probe_row_at_t {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ} (hph : ω.HasPhases s t)
    (hp : 2 ≤ ω.period) (hbc : ω.case = .b ∨ ω.case = .c) {M : ℕ} (hM : 0 < M) {m : ℕ}
    (hm : 0 < m) (hmM : m < M) :
    Xw (nativeRowProbe ω M) ((m : ℤ) * ω.period + t) = 1 := by
  have hmM' : (m : ℤ) < M := by exact_mod_cast hmM
  have h := probe_ports hω hph hp hM (j := (m : ℤ)) (by positivity) hmM'.le
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  rcases hbc with hc | hc <;> simp only [portDecode, hc, Prod.mk.injEq] at h <;>
    rw [ite_eq_right hm0] at h <;> linarith [h.2]

end Rational

end SkewRestorationBash
