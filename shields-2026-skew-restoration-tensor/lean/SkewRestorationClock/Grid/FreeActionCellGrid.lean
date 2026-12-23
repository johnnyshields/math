/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionCellGrid.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionGridQ
import SkewRestorationClock.Grid.FreeActionCellEnds

/-!
# The board of a one-cell occurrence over the row strip of the same mark is gridded

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = t = 1`).

`gridded_G_cell`: for a profile `Q` whose cells are a translate of `ω ∘ D` with `D` a one-cell outer,
`G_Q Γ_{ω ∘ R}⁻¹` is gridded below `n ≤ p`.  It is `Strip.gridded_G_composite` with `M = 1` and the
coarse inputs `l = l' = 1`: the conditions on the flags of `D` are empty below `M = 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

theorem gridded_G_cell {p N : ℕ} {ω : MarkedInner} (hω : ω.IsLegal) (hp : ω.period = p)
    (hf2 : 2 ≤ p) {D R : Diagram} (hD : IsConnectedSkew D) (hR : IsConnectedSkew R)
    (hspD : span D = 1) (hspR : span R = N) (hN : 1 ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {q : ℕ} (Q : Profile q) {v : ℤ × ℤ}
    (hcells : Q.cells = translate v (ω.compose D)) {n : ℕ} (hn : n ≤ p) :
    GriddedBelow p n (gOf (Prof.span Q) jtSeries (Prof.properPaddedInverse Q) *
      (gammaPair (ω.compose R))⁻¹) := by
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hω' : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hp' : ω.rotate.period = p := (MarkedInner.period_rotate ω).trans hp
  obtain ⟨s0', t0', hph'⟩ := MarkedInner.IsLegal.exists_hasPhases hω'
  obtain ⟨⟨hs0', -, ht0', -⟩, -⟩ := MarkedInner.HasPhases.facts hω' hph'
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0'
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0'
  have hRr : IsConnectedSkew (rotate R) := SkewGluing.isConnectedSkew_rotate hR
  have hσ := sigma_port_ne_zero hω hp hph hR
  have hσ' := sigma_port_ne_zero hω' hp' hph' hRr
  set c : LambdaField⟦X⟧ := PowerSeries.mk fun i =>
    coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) with hcdef
  set c' : LambdaField⟦X⟧ := PowerSeries.mk fun i =>
    coeff (i * p + s') (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) /
      coeff s' (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) with hc'def
  have hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) := fun i => by
    rw [hcdef, coeff_mk]
  have hHc' : ∀ i, coeff i c' = coeff (i * p + s')
      (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) /
      coeff s' (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) :=
    fun i => by rw [hc'def, coeff_mk]
  have h := gridded_G_composite hω hp hf2 hph hph' hD hR hspD hspR (by omega) hRrow
    (l := 1) (Hc := c) (l' := 1) (Hc' := c') hσ hHc (by simp)
    (fun j h1 hj _ => by omega)
    (fun j hj hx => by
      have : j = 0 := by omega
      subst this
      rw [wordX_zero] at hx
      exact absurd hx (by norm_num))
    hσ' hHc' (by simp) (fun j h1 hj _ => by omega)
    (fun j hj hx => by
      have : j = 0 := by omega
      subst this
      rw [wordX_zero] at hx
      exact absurd hx (by norm_num))
    (n := n) (by omega)
  have e : gOf (Prof.span Q) jtSeries (Prof.properPaddedInverse Q) =
      gOf (Prof.span (cellProfile (ω.compose D)).2) jtSeries (bdL (ω.compose D)) := by
    unfold gOf
    rw [forwardEnd_eq hcells, turnedEnd_eq hcells]
    rfl
  rw [e]; exact h

end SkewRestorationClock.Grid
