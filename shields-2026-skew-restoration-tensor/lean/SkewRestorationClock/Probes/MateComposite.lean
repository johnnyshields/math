/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/MateComposite.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Probes.MateStrip
import SkewRestorationClock.Probes.StripComposite
import SkewRestorationClock.Strip.Turned
import SkewRestorationClock.Operators.HeadsHalfTurn

/-!
# `MateStrip` of a board that is a composite

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`): "Every
nongrid row of `P` below `mp` agrees with the corresponding strip row and sees no input beyond its
band", and «Calibration on the pitch grid» (`lem:private-return`) for the mate.

If the mate is a composite `B = ω ∘ A` (the conclusion of `thm:pitch`: `H = translate t (ω ∘ A)`), the
strip restrictions of its two readings follow from the strip formulas of `B` and of its half-turn
`B* = ω* ∘ A*` (`Strip.rotate_compose`): the plus reading by `stripRows_composite`,
`stripPeriodic_composite`; the minus reading is the plus reading of `B*`, transported along
`Prof.span P* = Prof.span P` and `properPaddedInverse_rotate`.  `mateStrip_of_composite` is the result;
its inputs are the named inputs of the strip formulas for `(ω, A)` and `(ω*, A*)`.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Domino SkewRestorationClock.Strip PowerSeries

/-- Strip restrictions transport along an equality of spans. -/
theorem strip_cast {K : Type*} [Field K] {m' m : ℕ} (h : m' = m)
    {X' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) K} {X : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (e : h ▸ X' = X) {p M y0 : ℕ}
    (H : StripRows X' p M ∧ StripPeriodicFrom X' p M y0) :
    StripRows X p M ∧ StripPeriodicFrom X p M y0 := by
  subst h
  subst e
  exact H

theorem projOp_cast {m' m : ℕ} (h : m' = m)
    (L' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField) :
    h ▸ projOp m' L' jtSeries = projOp m (h ▸ L') jtSeries := by
  subst h; rfl

/-- **The turned reading of a board from the plus reading of its half-turn.** -/
theorem strip_turned_of_rotate {B : Diagram} (hB : IsConnectedSkew B) {p M y0 : ℕ}
    (H : StripRows (Pplus (rotate B)) p M ∧ StripPeriodicFrom (Pplus (rotate B)) p M y0) :
    StripRows (projOp (Prof.span (cellProfile B).2) (antiT (bdL B)) jtSeries) p M ∧
      StripPeriodicFrom (projOp (Prof.span (cellProfile B).2) (antiT (bdL B)) jtSeries) p M y0 := by
  have hr := cellProfile_rotate hB
  unfold Pplus bdL at H
  unfold bdL
  rw [hr] at H
  generalize cellProfile B = Pq at H hr ⊢
  obtain ⟨n, P⟩ := Pq
  dsimp only at H hr ⊢
  refine strip_cast (SkewRestorationClock.Domino.span_rotate_eq P) ?_ H
  rw [projOp_cast, properPaddedInverse_rotate]

variable {ω : MarkedInner} {p s t s' t' : ℕ} {A R : Diagram} {M N : ℕ} {l l' : LambdaField⟦X⟧}

/-- **`MateStrip` of a composite board.**  For `B = ω ∘ A` with the strip formulas of `B` (`hstrip`) and
of its half-turn `ω* ∘ A*` (`hstrip'`) over the row outers `R`, `R*`: both readings of the proper
padded inverse of `B` have the row bound and the band periodicity for the columns `y ≥ p`. -/
theorem mateStrip_of_composite (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hph' : ω.rotate.HasPhases s' t')
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hspA : span A = M) (hspR : span R = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hl0 : coeff 0 l = 1) (hl0' : coeff 0 l' = 1)
    (hstrip : ∀ n, n < M * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l))
    (hstrip' : ∀ n, n < M * p →
      coeff n (diagU (ω.rotate.compose (rotate A))) =
        coeff n (diagU (ω.rotate.compose (rotate R)) * gridExpand p l')) :
    MateStrip (bdL (ω.compose A)) p M := by
  have hωr : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hpr : ω.rotate.period = p := by rw [MarkedInner.period_rotate]; exact hp
  have hAr : IsConnectedSkew (rotate A) := isConnectedSkew_rotate hA
  have hRr : IsConnectedSkew (rotate R) := isConnectedSkew_rotate hR
  have hB : IsConnectedSkew (ω.compose A) := hω.isConnectedSkew_compose hA
  have r1 := stripRows_composite hω hp hf hA hR hspA hspR hMN hRrow hl0 hstrip
  have p1 := stripPeriodic_composite hω hp hf hph hA hR hspA hspR hMN hRrow hl0 hstrip
  have r2 := stripRows_composite hωr hpr hf hAr hRr (by rw [span_rotate]; exact hspA)
    (by rw [span_rotate]; exact hspR) hMN (wordY_rotate_row hR hspR hRrow) hl0' hstrip'
  have p2 := stripPeriodic_composite hωr hpr hf hph' hAr hRr (by rw [span_rotate]; exact hspA)
    (by rw [span_rotate]; exact hspR) hMN (wordY_rotate_row hR hspR hRrow) hl0' hstrip'
  rw [MarkedInner.rotate_compose hA.2.1 ω] at r2 p2
  obtain ⟨r2', p2'⟩ := strip_turned_of_rotate hB ⟨r2, p2⟩
  exact ⟨r1, r2', p1, p2'⟩

/-- **`MateStrip` of the mate profile, when the mate is the composite `ω ∘ A`** (`cellProfile (ω ∘ A) = ⟨n, PH⟩`,
as given by `Chart.IsChartOf` up to translation). -/
theorem mateStrip_of_composite_profile {n : ℕ} {PH : Profile n} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t) (hph' : ω.rotate.HasPhases s' t')
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hspA : span A = M) (hspR : span R = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hl0 : coeff 0 l = 1) (hl0' : coeff 0 l' = 1)
    (hstrip : ∀ n, n < M * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l))
    (hstrip' : ∀ n, n < M * p →
      coeff n (diagU (ω.rotate.compose (rotate A))) =
        coeff n (diagU (ω.rotate.compose (rotate R)) * gridExpand p l'))
    (hcell : cellProfile (ω.compose A) = ⟨n, PH⟩) :
    MateStrip (Prof.properPaddedInverse PH) p M := by
  have := mateStrip_of_composite hω hp hf hph hph' hA hR hspA hspR hMN hRrow hl0 hl0' hstrip hstrip'
  unfold MateStrip bdL at this
  rw [hcell] at this
  exact this

end SkewRestorationClock.Probes
