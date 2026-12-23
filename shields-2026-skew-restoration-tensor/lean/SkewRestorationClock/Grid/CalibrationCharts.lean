/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CalibrationCharts.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.BorderDataAssembly
import SkewRestorationClock.Windows.BordersWinStripEndsN
import SkewRestorationClock.Windows.BordersWinChildStrip
import SkewRestorationClock.Windows.BordersWinCommon

/-!
# `lem:calibration` from the charts of the ends

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
and the calibration of «Heads on a grid»: `lem_calibration_of_strips` with its two strip
hypotheses `hends` (the shapes of the source ends) and `hchild` (the shape of the first mate child)
produced by `Windows.Setting.stripEndsBelow_of_charts` and `Windows.Setting.childTurned_strip`.

* `lem_calibration_of_charts`: the calibration with `hends` taken as
  `S.StripEndsBelow (t p) RE` (producible by `stripEndsBelow_of_charts`) and `hchild` produced from
  the chart of the first mate child (`childTurned_strip`, `k = 0`, `n = t p ≤ m p`).

The chart identifications (`hcp` for the mate child, the ends' charts in `stripEndsBelow_of_charts`),
the phases and the nonvanishing of the signals remain hypotheses.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Strip
  SkewRestorationClock.Words SkewRestorationClock.Windows PowerSeries

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

/-- **`lem:calibration` from `StripEndsBelow` and the chart of the first mate child.**  The row
strip of the mate is `RK = ω.compose R`; `A` is the outer of the child (`m ≤ N`, `t p ≤ m p`). -/
theorem lem_calibration_of_charts (S : Windows.Setting p w s f P₁ P₂) {t : ℕ}
    {largeP largeM : ℕ → ℕ → Prop} (hposP : ∀ a l, largeP a l → 0 < a)
    (hposM : ∀ a l, largeM a l → 0 < a) {Rp Rm : PowerSeries LambdaField}
    (hp0 : constantCoeff Rp = 1) (hm0 : constantCoeff Rm = 1)
    (hprod : GriddedBelow p (t * p) (Rp * Rm)) (hextp : ExtendsThrough p w largeP Rp)
    (hextm : ExtendsThrough p w largeM Rm)
    (hbounds : ∀ m, m < t * p → m < s ∧ m < S.O₂.a 1)
    (hbal : ∀ m, m < t * p → ∃ q, m < q ∧ 0 < q ∧ Bal (profRows P₂) (profCols P₂) q ∧
      q ≤ Prof.span P₂ + 1 ∧ q ≤ s)
    {BT RE : Diagram} {ω : MarkedInner} {R A : Diagram} {N m s₁ t₁ : ℕ} {Hc' l' : LambdaField⟦X⟧}
    (hRE : S.StripEndsBelow (t * p) RE)
    (hRp : Rp = unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries * (diagU BT)⁻¹)
    (hRm : Rm = unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries *
      (unitU (Prof.span (cellProfile BT).2) (antiT (bdL BT)) jtSeries)⁻¹)
    {lT : LambdaField⟦X⟧} (hlT : coeff 0 lT = 1)
    (sT : ∀ k, k < t * p → coeff k (diagU BT) = coeff k (diagU (ω.compose R) * gridExpand p lT))
    (hlowT : ∀ m, m < t * p → LowCoeffs s.toPNat' m (diagU (ω.compose R) * gridExpand p lT))
    (hω : ω.IsLegal) (hper : ω.period = p) (hf2 : 2 ≤ p) (hR : IsConnectedSkew R)
    (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hph' : ω.rotate.HasPhases s₁ t₁)
    (hσ' : coeff s₁ (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) ≠ 0)
    (hHc' : ∀ i, coeff i Hc' = coeff (i * p + s₁)
        (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) /
      coeff s₁ (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)))
    (hA : IsConnectedSkew A) (hspA : span A = m) (hmN : m ≤ N) (hnm : t * p ≤ m * p)
    (hl0 : coeff 0 l' = 1)
    (hlY : ∀ j, 1 ≤ j → j < m → wordY (rotate A) j = 0 → coeff j l' = 0)
    (hlX : ∀ j, j < m → wordX (rotate A) j = 1 → coeff j (Hc' * l') = 0)
    (hk : 0 < S.O₂.r)
    (hcp : cellProfile (ω.compose A) = ⟨_, compProfile (S.O₂.flags.comp 0 hk)⟩)
    (hratio : GriddedBelow p (t * p) (pairedG RE * (pairedG (ω.compose R))⁻¹)) :
    GriddedBelow p (t * p + 1) Rp ∧ GriddedBelow p (t * p + 1) Rm :=
  lem_calibration_of_strips S.hf S.hfs S.hs S.hd S.O₁ S.O₂ S.hM S.hMne S.hP (w := w) (t := t)
    S.hp.ne' hposP hposM hp0 hm0 hprod hextp hextm hbounds hbal (BT := BT) (RK := ω.compose R)
    (RE := RE) (hω.isConnectedSkew_compose hR) hRE.1 hRp hlT hl0 sT hlowT
    (fun _ _ _ hY =>
      Windows.Setting.childTurned_strip S hω hper hf2 hR hspR hRrow hph' hσ' hHc' hA hspA hmN hnm
        hl0 hlY hlX hk hcp hY) hRE.2 hratio

/-- **The same with `hratio` produced by `gammaRatio_gridded`**: the maximum wholes `BY` (mate over
`RK = ω.compose R`) and `BY'` (source over `RE`) have the strip shapes `sY, sY', sZ, sZ'` below
`t p` and agree there in the paired products (`hG`). -/
theorem lem_calibration_of_charts_gamma (S : Windows.Setting p w s f P₁ P₂) {t : ℕ}
    {largeP largeM : ℕ → ℕ → Prop} (hposP : ∀ a l, largeP a l → 0 < a)
    (hposM : ∀ a l, largeM a l → 0 < a) {Rp Rm : PowerSeries LambdaField}
    (hp0 : constantCoeff Rp = 1) (hm0 : constantCoeff Rm = 1)
    (hprod : GriddedBelow p (t * p) (Rp * Rm)) (hextp : ExtendsThrough p w largeP Rp)
    (hextm : ExtendsThrough p w largeM Rm)
    (hbounds : ∀ m, m < t * p → m < s ∧ m < S.O₂.a 1)
    (hbal : ∀ m, m < t * p → ∃ q, m < q ∧ 0 < q ∧ Bal (profRows P₂) (profCols P₂) q ∧
      q ≤ Prof.span P₂ + 1 ∧ q ≤ s)
    {BT RE : Diagram} {ω : MarkedInner} {R A : Diagram} {N m s₁ t₁ : ℕ} {Hc' l' : LambdaField⟦X⟧}
    (hRE : S.StripEndsBelow (t * p) RE)
    (hRp : Rp = unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries * (diagU BT)⁻¹)
    (hRm : Rm = unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries *
      (unitU (Prof.span (cellProfile BT).2) (antiT (bdL BT)) jtSeries)⁻¹)
    {lT : LambdaField⟦X⟧} (hlT : coeff 0 lT = 1)
    (sT : ∀ k, k < t * p → coeff k (diagU BT) = coeff k (diagU (ω.compose R) * gridExpand p lT))
    (hlowT : ∀ m, m < t * p → LowCoeffs s.toPNat' m (diagU (ω.compose R) * gridExpand p lT))
    (hω : ω.IsLegal) (hper : ω.period = p) (hf2 : 2 ≤ p) (hR : IsConnectedSkew R)
    (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hph' : ω.rotate.HasPhases s₁ t₁)
    (hσ' : coeff s₁ (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) ≠ 0)
    (hHc' : ∀ i, coeff i Hc' = coeff (i * p + s₁)
        (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) /
      coeff s₁ (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)))
    (hA : IsConnectedSkew A) (hspA : span A = m) (hmN : m ≤ N) (hnm : t * p ≤ m * p)
    (hl0 : coeff 0 l' = 1)
    (hlY : ∀ j, 1 ≤ j → j < m → wordY (rotate A) j = 0 → coeff j l' = 0)
    (hlX : ∀ j, j < m → wordX (rotate A) j = 1 → coeff j (Hc' * l') = 0)
    (hk : 0 < S.O₂.r)
    (hcp : cellProfile (ω.compose A) = ⟨_, compProfile (S.O₂.flags.comp 0 hk)⟩)
    {BY BY' : Diagram} {lY lY2 lY2' : LambdaField⟦X⟧} (hlYc : coeff 0 lY = 1)
    (hlY2 : coeff 0 lY2 = 1) (hlY2' : coeff 0 lY2' = 1)
    (sY : ∀ k, k < t * p → coeff k (diagU BY) = coeff k (diagU (ω.compose R) * gridExpand p lY))
    (sY' : ∀ k, k < t * p →
      coeff k (unitU (Prof.span (cellProfile BY).2) (antiT (bdL BY)) jtSeries) =
        coeff k (unitU (Prof.span (cellProfile (ω.compose R)).2) (antiT (bdL (ω.compose R)))
          jtSeries * gridExpand p l'))
    (sZ : ∀ k, k < t * p → coeff k (diagU BY') = coeff k (diagU RE * gridExpand p lY2))
    (sZ' : ∀ k, k < t * p →
      coeff k (unitU (Prof.span (cellProfile BY').2) (antiT (bdL BY')) jtSeries) =
        coeff k (unitU (Prof.span (cellProfile RE).2) (antiT (bdL RE)) jtSeries *
          gridExpand p lY2'))
    (hG : AgreeBelow (t * p) (pairedG BY) (pairedG BY')) :
    GriddedBelow p (t * p + 1) Rp ∧ GriddedBelow p (t * p + 1) Rm :=
  lem_calibration_of_charts S hposP hposM hp0 hm0 hprod hextp hextm hbounds hbal hRE hRp hRm hlT sT
    hlowT hω hper hf2 hR hspR hRrow hph' hσ' hHc' hA hspA hmN hnm hl0 hlY hlX hk hcp
    (gammaRatio_gridded S.hp.ne' hRE.1 (hω.isConnectedSkew_compose hR) hlYc hl0 hlY2 hlY2' sY sY'
      sZ sZ' hG)

/-- **The maximum whole and its equal-function counterpart have equal paired products below `n`.**
`BY` and `BY'` are whole components with Schur functions `ε f`, `ε' f` (`ε, ε' = ±1`) of the same
positive span; their intrinsic products agree through degree `span` (`gOf_profile_eq`). -/
theorem agreeBelow_pairedG_of_schur {BY BY' : Diagram} {f : Lambda} {n : ℕ}
    (hm : Prof.span (cellProfile BY).2 = Prof.span (cellProfile BY').2)
    (hw0 : 0 < Prof.span (cellProfile BY').2)
    (h1 : ∃ ε : ℤˣ, (cellProfile BY').2.schur = ((ε : ℤ) : Lambda) * f)
    (h2 : ∃ ε : ℤˣ, (cellProfile BY).2.schur = ((ε : ℤ) : Lambda) * f)
    (hn : n ≤ Prof.span (cellProfile BY').2 + 1) :
    AgreeBelow n (pairedG BY) (pairedG BY') := by
  have hχ := Windows.chi_eq_of_occ (cellProfile BY).2 (cellProfile BY').2 hm hw0 h1 h2
  have := Windows.gOf_profile_eq (cellProfile BY).2 (cellProfile BY').2 hm hχ
  intro k hk
  exact this k (by omega)

/-- **The same with `hG` produced from the Schur functions**: the maximum whole `BY` is the profile
of the component `k` of the mate, `BY'` that of the component `0` of the source; both have Schur
function `±f` and span `s` (`agreeBelow_pairedG_of_schur`). -/
theorem lem_calibration_of_charts_schur (S : Windows.Setting p w s f P₁ P₂) {t : ℕ}
    {largeP largeM : ℕ → ℕ → Prop} (hposP : ∀ a l, largeP a l → 0 < a)
    (hposM : ∀ a l, largeM a l → 0 < a) {Rp Rm : PowerSeries LambdaField}
    (hp0 : constantCoeff Rp = 1) (hm0 : constantCoeff Rm = 1)
    (hprod : GriddedBelow p (t * p) (Rp * Rm)) (hextp : ExtendsThrough p w largeP Rp)
    (hextm : ExtendsThrough p w largeM Rm)
    (hbounds : ∀ m, m < t * p → m < s ∧ m < S.O₂.a 1)
    (hbal : ∀ m, m < t * p → ∃ q, m < q ∧ 0 < q ∧ Bal (profRows P₂) (profCols P₂) q ∧
      q ≤ Prof.span P₂ + 1 ∧ q ≤ s)
    {BT RE : Diagram} {ω : MarkedInner} {R A : Diagram} {N m s₁ t₁ : ℕ} {Hc' l' : LambdaField⟦X⟧}
    (hRE : S.StripEndsBelow (t * p) RE)
    (hRp : Rp = unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries * (diagU BT)⁻¹)
    (hRm : Rm = unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries *
      (unitU (Prof.span (cellProfile BT).2) (antiT (bdL BT)) jtSeries)⁻¹)
    {lT : LambdaField⟦X⟧} (hlT : coeff 0 lT = 1)
    (sT : ∀ k, k < t * p → coeff k (diagU BT) = coeff k (diagU (ω.compose R) * gridExpand p lT))
    (hlowT : ∀ m, m < t * p → LowCoeffs s.toPNat' m (diagU (ω.compose R) * gridExpand p lT))
    (hω : ω.IsLegal) (hper : ω.period = p) (hf2 : 2 ≤ p) (hR : IsConnectedSkew R)
    (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hph' : ω.rotate.HasPhases s₁ t₁)
    (hσ' : coeff s₁ (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) ≠ 0)
    (hHc' : ∀ i, coeff i Hc' = coeff (i * p + s₁)
        (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) /
      coeff s₁ (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)))
    (hA : IsConnectedSkew A) (hspA : span A = m) (hmN : m ≤ N) (hnm : t * p ≤ m * p)
    (hl0 : coeff 0 l' = 1)
    (hlY : ∀ j, 1 ≤ j → j < m → wordY (rotate A) j = 0 → coeff j l' = 0)
    (hlX : ∀ j, j < m → wordX (rotate A) j = 1 → coeff j (Hc' * l') = 0)
    (hk : 0 < S.O₂.r)
    (hcp : cellProfile (ω.compose A) = ⟨_, compProfile (S.O₂.flags.comp 0 hk)⟩)
    {BY BY' : Diagram} {lY lY2 lY2' : LambdaField⟦X⟧} (hlYc : coeff 0 lY = 1)
    (hlY2 : coeff 0 lY2 = 1) (hlY2' : coeff 0 lY2' = 1)
    (sY : ∀ k, k < t * p → coeff k (diagU BY) = coeff k (diagU (ω.compose R) * gridExpand p lY))
    (sY' : ∀ k, k < t * p →
      coeff k (unitU (Prof.span (cellProfile BY).2) (antiT (bdL BY)) jtSeries) =
        coeff k (unitU (Prof.span (cellProfile (ω.compose R)).2) (antiT (bdL (ω.compose R)))
          jtSeries * gridExpand p l'))
    (sZ : ∀ k, k < t * p → coeff k (diagU BY') = coeff k (diagU RE * gridExpand p lY2))
    (sZ' : ∀ k, k < t * p →
      coeff k (unitU (Prof.span (cellProfile BY').2) (antiT (bdL BY')) jtSeries) =
        coeff k (unitU (Prof.span (cellProfile RE).2) (antiT (bdL RE)) jtSeries *
          gridExpand p lY2'))
    {k : ℕ} (hkY : k < S.O₂.r)
    (hcpY : cellProfile BY = ⟨_, compProfile (S.O₂.flags.comp k hkY)⟩)
    (hcpY' : cellProfile BY' = ⟨_, compProfile (S.O₁.flags.comp 0 S.O₁.r_pos)⟩) :
    GriddedBelow p (t * p + 1) Rp ∧ GriddedBelow p (t * p + 1) Rm :=
  by
    have hsm : Prof.span (cellProfile BY).2 = s := by
      have := congrArg (fun c : (n : ℕ) × Profile n => Prof.span c.2) hcpY
      exact this.trans (S.span_comp₂ hkY)
    have hss : Prof.span (cellProfile BY').2 = s := by
      have := congrArg (fun c : (n : ℕ) × Profile n => Prof.span c.2) hcpY'
      exact this.trans (S.span_comp₁ S.O₁.r_pos)
    have hts : t * p ≤ s + 1 := by
      rcases Nat.eq_zero_or_pos (t * p) with h0 | h0
      · omega
      · have := (hbounds (t * p - 1) (by omega)).1; omega
    have h1 : ∃ ε : ℤˣ, (cellProfile BY').2.schur = ((ε : ℤ) : Lambda) * f := by
      obtain ⟨ε, he⟩ := Windows.compProfile_schur_occ S.O₁ S.O₁.r_pos
      exact ⟨ε, (congrArg (fun c : (n : ℕ) × Profile n => c.2.schur) hcpY').trans he⟩
    have h2 : ∃ ε : ℤˣ, (cellProfile BY).2.schur = ((ε : ℤ) : Lambda) * f := by
      obtain ⟨ε, he⟩ := Windows.compProfile_schur_occ S.O₂ hkY
      exact ⟨ε, (congrArg (fun c : (n : ℕ) × Profile n => c.2.schur) hcpY).trans he⟩
    exact lem_calibration_of_charts S hposP hposM hp0 hm0 hprod hextp hextm hbounds hbal hRE hRp hRm hlT
      sT hlowT hω hper hf2 hR hspR hRrow hph' hσ' hHc' hA hspA hmN hnm hl0 hlY hlX hk hcp
      (gammaRatio_gridded S.hp.ne' hRE.1 (hω.isConnectedSkew_compose hR) hlYc hl0 hlY2 hlY2' sY sY'
        sZ sZ' (agreeBelow_pairedG_of_schur (f := f) (hsm.trans hss.symm) (by rw [hss]; exact S.hs)
          h1 h2 (by omega)))

end SkewRestorationClock.Grid
