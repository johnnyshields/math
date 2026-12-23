/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionEndData.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionChartLf
import SkewRestorationClock.Grid.CoarseIndependence
import SkewRestorationClock.Grid.CoarseDet
import SkewRestorationClock.Grid.SigmaPort
import SkewRestorationClock.Strip.RowOuter
import SkewRestorationClock.Strip.WordsTerm

/-!
# End data of a strip from the marked inner and the outer alone

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid» (`lem:strip`,
`lem:extension`): the signal of a source end `ω ∘ A` and the coarse board of `A`.

`exists_endData`: for a legal marked inner `ω` of period `p ≥ 2`, a connected outer `A` and a window
`1 ≤ a < span A`, there is an `EndData p a` with inner `ω` and outer `A`.  The row outer is
`rowOuter (span A + 1)`; the phases are those of `ω` and of its half-turn; `σ_s ≠ 0` is
`sigma_port_ne_zero`; the coarse series `c`, `c'` are the ratios of the port signal of the row strip
and of its half-turn; the padded inverses of the coarse boards of `A` exist because the coarse
letters are algebraically independent (`coarse_aeval_injective`, `exists_paddedInverse_of_aeval`).

`EndData.exists_turn_inverse`: for every `E : EndData p a` the coarse board of the half-turned outer
has a padded inverse, the input `hLc'` of `EndData.turn`.

Nothing else is needed from a chart source to have the left end data of
`actionR0_of_free_action_strip_lf`: the legal mark of the chart and the outer `DL` of the source
end.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Compensation SkewRestorationClock.Strip SkewRestorationClock.Windows PowerSeries

/-- **A padded inverse of the coarse board of the half-turned outer exists.** -/
theorem EndData.exists_turn_inverse {p a : ℕ} (E : EndData p a) :
    ∃ Lc' : Matrix (Fin (Prof.span (cellProfile (rotate E.A)).2 + 1))
      (Fin (Prof.span (cellProfile (rotate E.A)).2 + 1)) LambdaField,
      IsPaddedInverse (mulMat (Prof.span (cellProfile (rotate E.A)).2) E.c') Lc'
        (Finset.univ.image (Prof.properCol (cellProfile (rotate E.A)).2))
        (Finset.univ.image (Prof.properRow (cellProfile (rotate E.A)).2)) := by
  have hω' : E.ω.rotate.IsLegal := MarkedInner.isLegal_rotate E.hω
  have hp' : E.ω.rotate.period = p := (MarkedInner.period_rotate E.ω).trans E.hp
  have hRr : IsConnectedSkew (rotate E.R) := SkewGluing.isConnectedSkew_rotate E.hR
  have hspRr : span (rotate E.R) = E.N := by rw [SkewGluing.span_rotate]; exact E.hspR
  have hinj := coarse_aeval_injective hω' hp' E.hf2 E.hph' hRr hspRr
    (wordY_rotate_row E.hR E.hspR E.hRrow) E.hσ' E.hHc'
  have hAr : IsConnectedSkew (rotate E.A) := SkewGluing.isConnectedSkew_rotate E.hA
  have h0 : coeff 0 E.c' = 1 := by
    rw [E.hHc', Nat.zero_mul, Nat.zero_add]
    exact div_self E.hσ'
  refine exists_paddedInverse_of_aeval (cellProfile (rotate E.A)).2 h0 (m := E.N - 1) ?_ hinj
  rw [span_bd hAr, SkewGluing.span_rotate, E.hspA]
  have := E.hMN
  omega

/-- **End data from a marked inner and an outer.** -/
theorem exists_endData {p a : ℕ} {ω : MarkedInner} (hω : ω.IsLegal) (hp : ω.period = p)
    (hf2 : 2 ≤ p) {A : Diagram} (hA : IsConnectedSkew A) (ha1 : 1 ≤ a) (haM : a < span A) :
    ∃ E : EndData p a, E.ω = ω ∧ E.A = A := by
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
  set N := span A + 1 with hN
  have hNpos : 0 < N := by omega
  set R := rowOuter N hNpos with hRdef
  have hR : IsConnectedSkew R := rowOuter_connected N hNpos
  have hspR : span R = N := span_rowOuter N hNpos
  have hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0 := fun i hi _ => wordY_rowOuter N hNpos i hi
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
  have hinj := coarse_aeval_injective hω hp hf2 hph hR hspR hRrow hσ hHc
  have h0 : coeff 0 c = 1 := by
    rw [hHc, Nat.zero_mul, Nat.zero_add]; exact div_self hσ
  have hspA : Prof.span (cellProfile A).2 ≤ N - 1 := by
    rw [span_bd hA]; omega
  obtain ⟨Lc, hLc⟩ := exists_paddedInverse_of_aeval (cellProfile A).2 h0 hspA hinj
  exact ⟨⟨ω, s, t, s', t', A, R, span A, N, c, c', hω, hp, hf2, hph, hph', hA, hR, rfl, hspR,
    by omega, hRrow, hσ, hHc, hσ', hHc', Lc, hLc, ha1, haM⟩, rfl, rfl⟩
/-- **Terminal child data from a marked inner and an outer.**  For a legal `ω` with phases `s, t`, a
connected outer `A` and `1 ≤ a ≤ span A` (the head `a` may be the last), a `TermDataStrip` with inner
`ω` and outer `A` exists once the terminal monic is small at the prime: `hκ`, stated for the coarse
series `c` of the row strip `rowOuter (span A + 1)` and the padded inverse `Lc` of the coarse board
of `A` (`l = U_A(c)` is `unitU _ Lc c`).  Every other field is derived: the coarse square
`Lc`, `hσ`, the cuts of the row strip (`strip_cuts`), the window bound.  `hκ` and `Prime fpr` are the
chart and prime data of a terminal child. -/
theorem exists_termDataStrip {p a : ℕ} {fpr : Lambda} {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf2 : 2 ≤ p) {s t : ℕ} (hph : ω.HasPhases s t) {A : Diagram}
    (hA : IsConnectedSkew A) (ha1 : 1 ≤ a) (haM : a ≤ span A) (hfpr : Prime fpr)
    (hκ : ∀ (c : LambdaField⟦X⟧)
      (Lc : Matrix (Fin (Prof.span (cellProfile A).2 + 1)) (Fin (Prof.span (cellProfile A).2 + 1))
        LambdaField),
      (∀ i, coeff i c =
        coeff (i * p + s) (diagSignal (ω.compose (rowOuter (span A + 1) (by omega)))
          (xPortLabel ω.case)) /
        coeff s (diagSignal (ω.compose (rowOuter (span A + 1) (by omega))) (xPortLabel ω.case))) →
      IsPaddedInverse (mulMat (Prof.span (cellProfile A).2) c) Lc
        (Finset.univ.image (Prof.properCol (cellProfile A).2))
        (Finset.univ.image (Prof.properRow (cellProfile A).2)) →
      FSmall fpr (algebraMap Lambda LambdaField 1 *
        (coeff (span A) (c * unitU (Prof.span (cellProfile A).2) Lc c) / coeff 1 c))) :
    ∃ T : TermDataStrip fpr p a, T.ω = ω ∧ T.A = A := by
  have hω' : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hp' : ω.rotate.period = p := (MarkedInner.period_rotate ω).trans hp
  obtain ⟨s0', t0', hph'⟩ := MarkedInner.IsLegal.exists_hasPhases hω'
  obtain ⟨⟨hs0', -, ht0', -⟩, -⟩ := MarkedInner.HasPhases.facts hω' hph'
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0'
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0'
  have hspos := Words.span_pos hA
  set N := span A + 1 with hN
  have hNpos : 0 < N := by omega
  set R := rowOuter N hNpos with hRdef
  have hR : IsConnectedSkew R := rowOuter_connected N hNpos
  have hspR : span R = N := span_rowOuter N hNpos
  have hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0 := fun i hi _ => wordY_rowOuter N hNpos i hi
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
  have hinj := coarse_aeval_injective hω hp hf2 hph hR hspR hRrow hσ hHc
  have h0 : coeff 0 c = 1 := by
    rw [hHc, Nat.zero_mul, Nat.zero_add]; exact div_self hσ
  have hspA : Prof.span (cellProfile A).2 ≤ N - 1 := by
    rw [span_bd hA]; omega
  obtain ⟨Lc, hLc⟩ := exists_paddedInverse_of_aeval (cellProfile A).2 h0 hspA hinj
  have hw := width_lt_of_legal hω hp
  have hp0 : 0 < p := by omega
  have hsp := strip_span hω hp hR
  rw [hspR] at hsp
  have haN : a < N := by omega
  have hmul : a * p ≤ span A * p := Nat.mul_le_mul_right p haM
  have hNp : N * p = span A * p + p := by rw [hN]; ring
  obtain ⟨-, hcut⟩ := strip_cuts hω hp hf2 hR hspR hRrow ha1 haN
  exact ⟨⟨ω, s, t, s', t', A, R, span A, N, c, c', hω, hp, hf2, hph, hph', hA, hR, rfl, hspR,
    by omega, hRrow, hσ, hHc, hσ', hHc', Lc, hLc, hfpr, hκ c Lc hHc hLc, ha1, by omega,
    by rw [hsp]; omega, hcut⟩, rfl, rfl⟩

end SkewRestorationClock.Grid
