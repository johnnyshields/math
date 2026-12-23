/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinGauge.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Windows.BordersLocality
import SkewRestorationClock.Grid.PrefixKernel
import SkewRestorationClock.Grid.PaddedMinor

/-!
# The low gauge of a board is that of the board of its first window

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`): "Its projection is then the corresponding neutral projection with the actual
low gauges, by `lem:windows`."

`unitU_gauge_prefix`: let `L` be a padded inverse of `M_H` of span `m`, `H = jtSeries`, with
`0` not selected as a column, and `LA` a padded inverse of span `w ≤ m` with `0` not selected as a
column, whose selection `(CA, IA)` is the selection `(C, I)` of `L` in the positions `≤ w`.  Then
`U_L` and `U_{LA}` agree through degree `w`.  No cut and no further hypothesis is needed: the
prefix system of `L` below `w + 1` is that of `LA`, whose kernel is trivial because the sorted minor
of the selection of a padded inverse is nonzero (`Grid.bd_ne_zero_of_padded`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators PowerSeries

/-- **The low gauge of a board is that of the board on the selection of its first window.** -/
theorem unitU_gauge_prefix {m w : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} {LA : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {CA IA : Finset (Fin (w + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hA : IsPaddedInverse (mulMat w jtSeries) LA CA IA) (h0 : (0 : Fin (m + 1)) ∉ C)
    (h0A : (0 : Fin (w + 1)) ∉ CA) (hw : w ≤ m)
    (hC : ∀ c < w + 1, c ∈ posSet C ↔ c ∈ posSet CA)
    (hI : ∀ ρ < w + 1, ρ ∈ posSet I ↔ ρ ∈ posSet IA) :
    ∀ n ≤ w, coeff n (unitU m L jtSeries) = coeff n (unitU w LA jtSeries) := by
  intro n hn
  have hcard : (Grid.valSet IA).card = (Grid.valSet CA).card := by
    have := Ribbon.padded_card_eq hA
    unfold Grid.valSet
    rw [Finset.card_image_of_injective _ (fun x y h => Fin.ext h),
      Finset.card_image_of_injective _ (fun x y h => Fin.ext h)]
    simpa using this.symm
  have hker := Grid.hker_of_prefix (C := C) (I := I) (n := w + 1) hcard
    (fun c hc => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hc; exact x.2)
    (fun c hc => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hc; exact x.2)
    (fun c hc => by rw [hC c hc, Grid.mem_valSet])
    (fun c hc => by rw [hI c hc, Grid.mem_valSet])
    (Grid.bd_ne_zero_of_padded hA)
  have := borderU_prefix (H := jtSeries) hL hA h0 h0A (by omega) le_rfl hC hI hker
    (j := n) (by omega)
  rw [borderU_eq_unitU, borderU_eq_unitU] at this
  exact this
end SkewRestorationClock.Windows
