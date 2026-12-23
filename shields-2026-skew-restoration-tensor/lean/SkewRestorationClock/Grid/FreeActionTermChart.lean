/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionTermChart.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionTermAction
import SkewRestorationClock.Grid.FreeActionTermDir
import SkewRestorationClock.Grid.FreeActionChartAssembly
import SkewRestorationClock.Grid.FreeActionTurnedLoc

/-!
# `lem:free-action` at a free head of a chart source, `a = t`: ends of either kind

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = t`): "In either read, if `J_a` is free with `a = 1` or `a = t`, its principal
projection agrees on `R_0` with a native neutral projection."

For `a = t` the incident child and every source end that is an occurrence component have outer of
span `t = a`: they are terminal at the head.

* `exists_termDataStrip_row`: terminal data over a given long row outer `R` of span `N > span A`
  (`exists_termDataStrip` fixes `R = rowOuter (span A + 1)`), so that the three ends and the child can
  share one row outer, as `exists_endData_row` provides for the non-terminal data.
* `exists_end_row`: the end of either kind over `ω`, `A` and `R`: `EndData` if `a < span A`,
  `TermData` if `a = span A`.
* `hnb_of_ends_tm`: the normal-border congruence for ends of either kind.
* `actionR0_of_chart_free_head_tm`: `actionR0_of_chart_free_head` with `EL`, `E`, `ER` of either kind
  and no cut bound `a p + w < S`: the regularity of the four signals through the head is the
  input `hloc` (`locSeries_prefix`, `locSeries_prefix_turn`, `locSeries_diagU_prefix`,
  `locSeries_diagU_prefix_turn`, `locSeries_diagU_comp`, `locSeries_diagU_comp_turn` supply it).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

/-- **Terminal data over a given long row outer.** -/
theorem exists_termDataStrip_row {p a N : ℕ} {fpr : Lambda} {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf2 : 2 ≤ p) {s t : ℕ} (hph : ω.HasPhases s t) {A R : Diagram}
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hMN : span A < N) (ha1 : 1 ≤ a)
    (haM : a ≤ span A) (hfpr : Prime fpr)
    (hκ : ∀ (c : LambdaField⟦X⟧)
      (Lc : Matrix (Fin (Prof.span (cellProfile A).2 + 1)) (Fin (Prof.span (cellProfile A).2 + 1))
        LambdaField),
      (∀ i, coeff i c =
        coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
        coeff s (diagSignal (ω.compose R) (xPortLabel ω.case))) →
      IsPaddedInverse (mulMat (Prof.span (cellProfile A).2) c) Lc
        (Finset.univ.image (Prof.properCol (cellProfile A).2))
        (Finset.univ.image (Prof.properRow (cellProfile A).2)) →
      FSmall fpr (algebraMap Lambda LambdaField 1 *
        (coeff (span A) (c * unitU (Prof.span (cellProfile A).2) Lc c) / coeff 1 c))) :
    ∃ T : TermDataStrip fpr p a, T.ω = ω ∧ T.A = A ∧ T.R = R ∧ T.N = N := by
  have hω' : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hp' : ω.rotate.period = p := (MarkedInner.period_rotate ω).trans hp
  obtain ⟨s0', t0', hph'⟩ := MarkedInner.IsLegal.exists_hasPhases hω'
  obtain ⟨⟨hs0', -, ht0', -⟩, -⟩ := MarkedInner.HasPhases.facts hω' hph'
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0'
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0'
  have hspos := Words.span_pos hA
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
  have hNp : span A * p + p ≤ N * p := by
    have := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hMN)
    rwa [Nat.succ_mul] at this
  obtain ⟨-, hcut⟩ := strip_cuts hω hp hf2 hR hspR hRrow ha1 haN
  exact ⟨⟨ω, s, t, s', t', A, R, span A, N, c, c', hω, hp, hf2, hph, hph', hA, hR, rfl, hspR,
    hMN, hRrow, hσ, hHc, hσ', hHc', Lc, hLc, hfpr, hκ c Lc hHc hLc, ha1, by omega,
    by rw [hsp]; omega, hcut⟩, rfl, rfl, rfl, rfl⟩

/-- **The end of either kind over a given mark, outer and long row outer.**  An `EndData` when
`a < span A`; the terminal data when `a = span A`, whose terminal monic `hκ` is then an input. -/
theorem exists_end_row {p a N : ℕ} {fpr : Lambda} {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf2 : 2 ≤ p) {A R : Diagram} (hA : IsConnectedSkew A)
    (hR : IsConnectedSkew R) (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hMN : span A < N) (ha1 : 1 ≤ a) (haM : a ≤ span A) (hfpr : Prime fpr)
    (hκ : a = span A → ∀ {s t : ℕ}, ω.HasPhases s t → ∀ (c : LambdaField⟦X⟧)
      (Lc : Matrix (Fin (Prof.span (cellProfile A).2 + 1)) (Fin (Prof.span (cellProfile A).2 + 1))
        LambdaField),
      (∀ i, coeff i c =
        coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
        coeff s (diagSignal (ω.compose R) (xPortLabel ω.case))) →
      IsPaddedInverse (mulMat (Prof.span (cellProfile A).2) c) Lc
        (Finset.univ.image (Prof.properCol (cellProfile A).2))
        (Finset.univ.image (Prof.properRow (cellProfile A).2)) →
      FSmall fpr (algebraMap Lambda LambdaField 1 *
        (coeff (span A) (c * unitU (Prof.span (cellProfile A).2) Lc c) / coeff 1 c))) :
    ∃ E : EndData p a ⊕ TermData fpr p a, childω E = ω ∧ childA E = A ∧ childR E = R ∧
      span R = N := by
  rcases lt_or_eq_of_le haM with h | h
  · obtain ⟨E, h1, h2, h3, -⟩ := exists_endData_row hω hp hf2 hA hR hspR hRrow hMN ha1 h
    exact ⟨Sum.inl E, h1, h2, h3, hspR⟩
  · obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
    obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
    obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
    obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
    obtain ⟨T, h1, h2, h3, -⟩ := exists_termDataStrip_row hω hp hf2 hph hA hR hspR hRrow hMN ha1
      haM hfpr (hκ h hph)
    exact ⟨Sum.inr T.toTermData, h1, h2, h3, hspR⟩

/-- **The normal-border congruence for ends of either kind.** -/
theorem hnb_of_ends_tm {p a : ℕ} {fpr : Lambda} (hf : Prime fpr) {m' : ℕ} {U : LambdaField⟦X⟧}
    {ω ωK : MarkedInner} {DL DR AK : Diagram} (EL ER E : EndData p a ⊕ TermData fpr p a)
    (h1 : childω EL = ω) (h2 : childA EL = DL) (h3 : childω ER = ω.rotate)
    (h4 : childA ER = rotate DR) (h5 : childω E = ωK.rotate) (h6 : childA E = rotate AK)
    (h : SmallSeries fpr m'
      (U * diagU (ωK.rotate.compose (rotate AK)) -
        diagU (ω.compose DL) * diagU (ω.rotate.compose (rotate DR)))) :
    SmallSeries fpr m'
      (U * (childOf hf E).U - (childOf hf EL).U * (childOf hf ER).U) := by
  rw [childOf_U_eq, childOf_U_eq, childOf_U_eq, h1, h2, h3, h4, h5, h6]
  exact h

/-- **`hloc` of the chart theorem from the four signals in the form `diagU (ω ∘ A)`.**  The board
of the mate is regular through the head before the first occurrence (`locSeries_prefix_le`); the
signal of an end that is the whole chart is regular before the first occurrence (forward:
`locSeries_diagU_prefix`; half-turned: `locSeries_diagU_prefix_turn`) and that of an occurrence
component through the span of `f` (`locSeries_diagU_comp`, `locSeries_diagU_comp_turn`). -/
theorem hloc_of_signals_tm {p a : ℕ} {fpr : Lambda} (hf : Prime fpr)
    (EL E ER : EndData p a ⊕ TermData fpr p a) {d : ℕ} {U : LambdaField⟦X⟧}
    (hU : LocSeries fpr d U)
    (hE : LocSeries fpr d (diagU ((childω E).compose (childA E))))
    (hL : LocSeries fpr d (diagU ((childω EL).compose (childA EL))))
    (hR : LocSeries fpr d (diagU ((childω ER).compose (childA ER)))) :
    LocSeries fpr d U ∧ LocSeries fpr d (childOf hf E).U ∧ LocSeries fpr d (childOf hf EL).U ∧
      LocSeries fpr d (childOf hf ER).U := by
  rw [childOf_U_eq, childOf_U_eq, childOf_U_eq]
  exact ⟨hU, hE, hL, hR⟩

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

/-- **The action of a free head on `R_0`, of a chart source and any Schur mate, with source ends
and incident child of either kind.**  The normal-border input is the congruence `hsm` that
`normalBorder_chart_source` produces; `hloc` is the regularity of the board of the mate and of the
three signals through degree `a p + w`. -/
theorem actionR0_of_chart_free_head_tm {p a l mv : ℕ} {fpr : Lambda} {S : ℕ+} {c r : Lambda}
    {ν M : ℕ} (P : Profile (ν + 1))
    (hf : Prime fpr) (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars)
    (hr : S ∉ r.vars) (hSf : S ∈ fpr.vars) (hmv : Prof.span P ≤ mv) (EL E ER : EndData p a ⊕ TermData fpr p a)
    (hK : (childOf hf E).n = (childω EL).width)
    (hERω : childω ER = (childω EL).rotate) (hERR : childR ER = rotate (childR EL))
    (hR : (childω ER).width = (childω EL).width)
    {ωK : MarkedInner} {AK DR : Diagram} (hEω : childω E = ωK.rotate)
    (hEA : childA E = rotate AK) (hERA : childA ER = rotate DR)
    (hw : a * p + ((childω EL).width + 1) ≤ (Prof.span P) + 1)
    (haS : a * p ≤ (S : ℕ)) (haM : a ≤ M)
    (hloc : LocSeries fpr (a * p + (childω EL).width)
        (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) ∧
      LocSeries fpr (a * p + (childω EL).width) (childOf hf E).U ∧
      LocSeries fpr (a * p + (childω EL).width) (childOf hf EL).U ∧
      LocSeries fpr (a * p + (childω EL).width) (childOf hf ER).U)
    (hwinL : WindowsAgree p (childω EL).E P.cells)
    (hwinK : WindowsAgree p ωK.E P.cells)
    (hsm : SmallSeries fpr (a * p + (childω EL).width)
      (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
          diagU (ωK.rotate.compose (rotate AK)) -
        diagU ((childω EL).compose (childA EL)) *
          diagU ((childω EL).rotate.compose (rotate DR))))
    (hl : 1 ≤ l) (hlN : l ≤ span (childR EL)) (hS1 : l * p ≤ (S : ℕ))
    (hreg : StripGammaReg fpr (childω EL) (childR EL) p l a mv)
    (hχdef : coeff (Prof.span P) (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
      algebraMap Lambda LambdaField fpr / algebraMap Lambda LambdaField c)
    (hG : GriddedBelow p (Prof.span P - a * p + 1)
      (gOf (Prof.span P) jtSeries (Prof.properPaddedInverse P) *
        (gammaPair ((childω E).compose (childR E)))⁻¹))
    (hgrid : GriddedBelow p (Prof.span P - a * p + 1)
      (gammaPair ((childω E).compose (childR E)) *
        (gammaPair ((childω EL).compose (childR EL)))⁻¹))
    (hY : ∀ x : Fin ((childω EL).width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow (childω EL).width (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
        unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) ⬝ᵥ lamVec x = 0 →
      ∀ D : DerOn LambdaField,
        IsVariation D mv jtSeries
          (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
            (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
              unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
            (childω EL).width a p (lamVec x)) →
        (childOf hf EL).Dir D
          (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
            (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
              unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
            (childω EL).width a p (lamVec x)) ∧
        (childOf hf E).Dir D
          (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
            (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
              unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
            (childω EL).width a p (lamVec x)) ∧
        (childOf hf ER).Dir D
          (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
            (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
              unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
            (childω EL).width a p (lamVec x)))
    {cs : AttachCase} {s₀ t₀ : ℕ} {R₀ C₀ : Finset ℕ}
    (hbase : IsBase cs s₀ t₀ R₀ C₀)
    (hspanP : M * p + (childω EL).width = Prof.span P) (hpos : 0 < M * p)
    (hcut1 : IsCut (Prof.properPaddedInverse P) ((childω EL).width + 1))
    (hcut2 : IsCut (Prof.properPaddedInverse P) (M * p))
    (c1 : IsCut (Prof.properPaddedInverse P) (a * p))
    (cH : IsCut (Prof.properPaddedInverse P) (a * p + ((childω EL).width + 1)))
    (hI : headLists (wordX P.cells) (wordY P.cells) p (childω EL).width 0 =
      slotHead cs s₀ t₀ R₀ C₀ 0 1)
    (hT : headLists (wordX P.cells) (wordY P.cells) p (childω EL).width M =
      slotHead cs s₀ t₀ R₀ C₀ 1 0)
    (L₀ : Matrix (Fin ((childω EL).width + 1)) (Fin ((childω EL).width + 1)) LambdaField)
    (h₀ : IsPaddedInverse (mulMat (childω EL).width jtSeries) L₀
      (Finset.univ.filter fun c : Fin ((childω EL).width + 1) =>
        (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
      (Finset.univ.filter fun r : Fin ((childω EL).width + 1) =>
        (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1)) :
    ∀ x, rhoRow (childω EL).width (endGram P (childω EL).width M p) ⬝ᵥ x = 0 →
      projOpOf (Operators.blk (Prof.properPaddedInverse P) (a * p) (a * p)
          ((childω EL).width + 1))
        jtSeries (unitU (childω EL).width (endBoardInit P (childω EL).width) jtSeries) *ᵥ x =
      projOpOf L₀ jtSeries
        (unitU (childω EL).width (endBoardInit P (childω EL).width) jtSeries) *ᵥ x := by
  have hnb := hnb_of_ends_tm hf EL ER E rfl rfl hERω hERA hEω hEA hsm
  have hrr : (childω E).rotate = ωK := by rw [hEω, MarkedInner.rotate_rotate]
  have hwinK' : WindowsAgree p (childω E).rotate.E P.cells := by
    rw [hrr]; exact hwinK
  exact actionR0_of_free_action_strip_tm P hf hfe hc hcS hr hSf hmv EL E ER hK hERω hERR hR hw haS haM
    hloc hwinL hwinK' hnb hl hlN hS1 hreg hχdef hG hgrid hY hbase hspanP hpos hcut1 hcut2 c1 cH
    hI hT L₀ h₀

end SkewRestorationClock.Grid
