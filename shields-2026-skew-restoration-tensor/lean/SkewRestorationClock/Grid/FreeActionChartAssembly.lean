/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionChartAssembly.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionChildEr
import SkewRestorationClock.Grid.FreeActionEndData
import SkewRestorationClock.Grid.FreeActionNbChart

/-!
# `lem:free-action` at a free head of a chart source: assembly for a non-terminal child

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = 1` or `a = t`).

`exists_endData_row`: `exists_endData` for a given long row outer `R` of span `N > span A`.

`actionR0_of_chart_free_head` is `actionR0_of_free_action_strip_child_er` for a non-terminal
child `E` with the normal-border input replaced by the congruence `hsm` that
`normalBorder_chart_source` produces for the ends `D_L`, `D_R` and the outer `A_K` of the first
occurrence over the mark `ωK` (`EL.A = D_L`, `ER.A = rotate D_R`, `E.ω = ωK.rotate`,
`E.A = rotate A_K`): `hnb_of_ends` turns it into `hnb`.  Every remaining hypothesis is a named fact
about the chart, the mate and the head `a`:

* layout of the head: `hw`, `haS`, `hlt` (`a p + w < S`), `haM`, `hspanP`, `hpos`, the cuts `hcut1`,
  `hcut2`, `c1`, `cH` of the mate board, the base heights `hbL`, `hbR`;
* windows: `hwinL` (the mate has the end windows of the mark of the chart), `hwinK` (of `ωK`);
* the slot of the cap table: `hbase`, `hI`, `hT`;
* the strip data: `hspan` (the long row strip fits in the mate), `hl`, `hlN`, `hS1`, `hreg`,
  `hχdef`, `hG`, `hgrid`, `hY`;
* the regularity of the signal of the child through the head: `hlocY`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

/-- **End data over a given long row outer.** -/
theorem exists_endData_row {p a N : ℕ} {ω : MarkedInner} (hω : ω.IsLegal) (hp : ω.period = p)
    (hf2 : 2 ≤ p) {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hMN : span A < N)
    (ha1 : 1 ≤ a) (haM : a < span A) :
    ∃ E : EndData p a, E.ω = ω ∧ E.A = A ∧ E.R = R ∧ E.N = N := by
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
  have hinj := coarse_aeval_injective hω hp hf2 hph hR hspR hRrow hσ hHc
  have h0 : coeff 0 c = 1 := by
    rw [hHc, Nat.zero_mul, Nat.zero_add]; exact div_self hσ
  have hspA : Prof.span (cellProfile A).2 ≤ N - 1 := by
    rw [span_bd hA]; omega
  obtain ⟨Lc, hLc⟩ := exists_paddedInverse_of_aeval (cellProfile A).2 h0 hspA hinj
  exact ⟨⟨ω, s, t, s', t', A, R, span A, N, c, c', hω, hp, hf2, hph, hph', hA, hR, rfl, hspR,
    hMN, hRrow, hσ, hHc, hσ', hHc', Lc, hLc, ha1, haM⟩, rfl, rfl, rfl, rfl⟩

/-- **The action of a free head on `R_0`, of a chart source and any Schur mate, non-terminal incident child, independent source ends.** -/
theorem actionR0_of_chart_free_head {p a l : ℕ} {fpr : Lambda} {S : ℕ+} {c r : Lambda}
    {ν M : ℕ} (P : Profile (ν + 1))
    (hf : Prime fpr) (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars)
    (hr : S ∉ r.vars) (hSf : S ∈ fpr.vars) (EL : EndData p a)
    (E : EndData p a) (hK : (childOf hf (Sum.inl E : EndData p a ⊕ TermData fpr p a)).n = EL.ω.width)
    (ER : EndData p a) (hERω : ER.ω = EL.ω.rotate) (hERR : ER.R = rotate EL.R)
    (hR : ER.ω.width = EL.ω.width)
    {ωK : MarkedInner} {AK DR : Diagram} (hEω : E.ω = ωK.rotate) (hEA : E.A = rotate AK)
    (hERA : ER.A = rotate DR)
    (hw : a * p + (EL.ω.width + 1) ≤ (Prof.span P) + 1)
    (haS : a * p ≤ (S : ℕ)) (hlt : a * p + EL.ω.width < (S : ℕ)) (haM : a ≤ M)
    (hbL : heightB EL.A a = 1) (hbR : heightB ER.A a = 1)
    (hlocY : LocSeries fpr (a * p + EL.ω.width) (childOf hf (Sum.inl E : EndData p a ⊕ TermData fpr p a)).U)
    (hwinL : WindowsAgree p EL.ω.E P.cells)
    (hwinK : WindowsAgree p ωK.E P.cells)
    (hspan : Prof.span (cellProfile (EL.ω.compose EL.R)).2 ≤ (Prof.span P))
    (hsm : SmallSeries fpr (a * p + EL.ω.width)
      (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
          diagU (ωK.rotate.compose (rotate AK)) -
        diagU (EL.ω.compose EL.A) * diagU (EL.ω.rotate.compose (rotate DR))))
    (hl : 1 ≤ l) (hlN : l ≤ EL.N) (hS1 : l * p ≤ (S : ℕ))
    (hreg : StripGammaReg fpr EL.ω EL.R p l a (Prof.span P))
    (hχdef : coeff (Prof.span P) (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
      algebraMap Lambda LambdaField fpr / algebraMap Lambda LambdaField c)
    (hG : GriddedBelow p (Prof.span P - a * p + 1)
      (gOf (Prof.span P) jtSeries (Prof.properPaddedInverse P) *
        (gammaPair ((childω (Sum.inl E : EndData p a ⊕ TermData fpr p a)).compose (childR (Sum.inl E : EndData p a ⊕ TermData fpr p a))))⁻¹))
    (hgrid : GriddedBelow p (Prof.span P - a * p + 1)
      (gammaPair ((childω (Sum.inl E : EndData p a ⊕ TermData fpr p a)).compose (childR (Sum.inl E : EndData p a ⊕ TermData fpr p a))) * (gammaPair (EL.ω.compose EL.R))⁻¹))
    (hY : ∀ x : Fin (EL.ω.width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow EL.ω.width (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
        unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) ⬝ᵥ lamVec x = 0 →
      ∀ D : DerOn LambdaField,
        IsVariation D (Prof.span P) jtSeries
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R))
            (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
              unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
            EL.ω.width a p (lamVec x)) →
        (childOf hf (Sum.inl E : EndData p a ⊕ TermData fpr p a)).Dir D
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R))
            (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
              unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
            EL.ω.width a p (lamVec x)))
    {cs : AttachCase} {s₀ t₀ : ℕ} {R₀ C₀ : Finset ℕ}
    (hbase : IsBase cs s₀ t₀ R₀ C₀)
    (hspanP : M * p + EL.ω.width = Prof.span P) (hpos : 0 < M * p)
    (hcut1 : IsCut (Prof.properPaddedInverse P) (EL.ω.width + 1))
    (hcut2 : IsCut (Prof.properPaddedInverse P) (M * p))
    (c1 : IsCut (Prof.properPaddedInverse P) (a * p))
    (cH : IsCut (Prof.properPaddedInverse P) (a * p + (EL.ω.width + 1)))
    (hI : headLists (wordX P.cells) (wordY P.cells) p EL.ω.width 0 =
      slotHead cs s₀ t₀ R₀ C₀ 0 1)
    (hT : headLists (wordX P.cells) (wordY P.cells) p EL.ω.width M =
      slotHead cs s₀ t₀ R₀ C₀ 1 0)
    (L₀ : Matrix (Fin (EL.ω.width + 1)) (Fin (EL.ω.width + 1)) LambdaField)
    (h₀ : IsPaddedInverse (mulMat EL.ω.width jtSeries) L₀
      (Finset.univ.filter fun c : Fin (EL.ω.width + 1) =>
        (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
      (Finset.univ.filter fun r : Fin (EL.ω.width + 1) =>
        (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1)) :
    ∀ x, rhoRow EL.ω.width (endGram P EL.ω.width M p) ⬝ᵥ x = 0 →
      projOpOf (Operators.blk (Prof.properPaddedInverse P) (a * p) (a * p) (EL.ω.width + 1))
        jtSeries (unitU EL.ω.width (endBoardInit P EL.ω.width) jtSeries) *ᵥ x =
      projOpOf L₀ jtSeries (unitU EL.ω.width (endBoardInit P EL.ω.width) jtSeries) *ᵥ x
  := by
  have hnb := hnb_of_ends hf EL ER E rfl rfl hERω hERA hEω hEA hsm
  have hrr : E.ω.rotate = ωK := by rw [hEω, MarkedInner.rotate_rotate]
  have hwinK' : WindowsAgree p (childω (Sum.inl E : EndData p a ⊕ TermData fpr p a)).rotate.E
      P.cells := by
    show WindowsAgree p E.ω.rotate.E P.cells
    rw [hrr]; exact hwinK
  exact actionR0_of_free_action_strip_child_er P hf hfe hc hcS hr hSf EL
    (Sum.inl E : EndData p a ⊕ TermData fpr p a) hK ER hERω hERR hR hw haS hlt haM hbL hbR hlocY
    hwinL hwinK' hspan hnb hl hlN hS1 hreg hχdef hG hgrid hY hbase hspanP hpos hcut1 hcut2 c1 cH
    hI hT L₀ h₀

/-- **`hlocY` of a non-terminal child from its base height**, for `a p + w < S`: for `a = 1` this
holds as soon as `t ≥ 2` (`S = t p + w`), and then the child is automatically non-terminal
(`span A_K ≥ t`). -/
theorem hlocY_of_heights {p a : ℕ} {fpr : Lambda} {S : ℕ+} {c r : Lambda} (hf : Prime fpr)
    (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    (E : EndData p a) (hbY : heightB E.A a = 1) (hlt : a * p + E.ω.width < (S : ℕ)) :
    LocSeries fpr (a * p + E.ω.width)
      (childOf hf (Sum.inl E : EndData p a ⊕ TermData fpr p a)).U := by
  rw [childOf_U_eq]
  exact locSeries_diagU_head hf hfe hc hcS hr E.hω E.hp E.hf2 E.hA
    (by have := E.haM; rw [E.hspA]; exact this) hbY hlt

end SkewRestorationClock.Grid
