/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/StrictComposites.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Grid.PairedFromSchur
import SkewRestorationClock.Strip.WordsStripBelow

/-!
# `eq:strict-product` for composite boards, from `lem:strip`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`eq:strict-product`): "Applying `lem:strip` separately to them and using equality of their
intrinsic paired products gives `Γ_K / Γ_E` gridded strictly below `t p`.  The same holds for
`R_+ R_-` by the original paired identity and `lem:strip` on the source and trial."

When the source `BF`, the counterpart `BY'` and the row strip `RE` are composites over a legal mark
`ωE`, and the trial `BT`, the maximum whole `BY` and the row strip `RK` are composites over a legal
mark `ωK` of the same period, `Strip.lem_strip` supplies the eight strip shapes of
`strict_product_of_schur` (forward and turned) from the lengths of the outers.  The conclusion
`strict_product_of_composites` then needs only the Schur data of the mate and the source, the Schur
functions `± f` of the maximum whole and its counterpart, and the lengths.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Strip SkewRestorationClock.Ribbon PowerSeries

theorem strict_product_of_composites {p : ℕ} (hf2 : 2 ≤ p) {n : ℕ} {f : Lambda} {n₁ n₂ : ℕ}
    {P₁ : Profile n₁} {P₂ : Profile n₂} (hS : P₁.schur = P₂.schur) (hn2 : n ≤ Prof.span P₂ + 1)
    {ωK ωE : MarkedInner} (hωK : ωK.IsLegal) (hωE : ωE.IsLegal) (hpK : ωK.period = p)
    (hpE : ωE.period = p) {RK RE AF AT AY AZ : Diagram} {NK NE MF MT MY MZ : ℕ}
    (hRK : IsConnectedSkew RK) (hRE : IsConnectedSkew RE) (hAF : IsConnectedSkew AF)
    (hAT : IsConnectedSkew AT) (hAY : IsConnectedSkew AY) (hAZ : IsConnectedSkew AZ)
    (hsRK : span RK = NK) (hsRE : span RE = NE) (hsF : span AF = MF) (hsT : span AT = MT)
    (hsY : span AY = MY) (hsZ : span AZ = MZ) (hFN : MF < NE) (hTN : MT < NK) (hYN : MY < NK)
    (hZN : MZ < NE) (hrK : ∀ i, 1 ≤ i → i ≤ NK → wordY RK i = 0)
    (hrE : ∀ i, 1 ≤ i → i ≤ NE → wordY RE i = 0)
    (hnF : n ≤ MF * p) (hnT : n ≤ MT * p) (hnY : n ≤ MY * p) (hnZ : n ≤ MZ * p)
    (hcp : cellProfile (ωE.compose AF) = ⟨n₁, P₁⟩)
    (hm : Prof.span (cellProfile (ωK.compose AY)).2 = Prof.span (cellProfile (ωE.compose AZ)).2)
    (hw0 : 0 < Prof.span (cellProfile (ωE.compose AZ)).2)
    (h1 : ∃ ε : ℤˣ, (cellProfile (ωE.compose AZ)).2.schur = ((ε : ℤ) : Lambda) * f)
    (h2 : ∃ ε : ℤˣ, (cellProfile (ωK.compose AY)).2.schur = ((ε : ℤ) : Lambda) * f)
    (hn : n ≤ Prof.span (cellProfile (ωE.compose AZ)).2 + 1) :
    GriddedBelow p n
      ((unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
          (diagU (ωK.compose AT))⁻¹) *
        (unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries *
          (unitU (Prof.span (cellProfile (ωK.compose AT)).2) (antiT (bdL (ωK.compose AT)))
            jtSeries)⁻¹)) := by
  obtain ⟨lF, lF', -, hlF, hlF', sF, sF', -⟩ := lem_strip hωE hpE hf2 hAF hRE hsF hsRE hFN hrE
  obtain ⟨lT, lT', -, hlT, hlT', sT, sT', -⟩ := lem_strip hωK hpK hf2 hAT hRK hsT hsRK hTN hrK
  obtain ⟨lY, lY', -, hlY, hlY', sY, sY', -⟩ := lem_strip hωK hpK hf2 hAY hRK hsY hsRK hYN hrK
  obtain ⟨lZ, lZ', -, hlZ, hlZ', sZ, sZ', -⟩ := lem_strip hωE hpE hf2 hAZ hRE hsZ hsRE hZN hrE
  exact strict_product_of_schur (by omega) hS hn2 hcp (hωE.isConnectedSkew_compose hAF)
    (hωK.isConnectedSkew_compose hAT) (hωE.isConnectedSkew_compose hRE)
    (hωK.isConnectedSkew_compose hRK) hlF hlF' hlT hlT' hlY hlY' hlZ hlZ'
    (fun k hk => sF k (by omega)) (fun k hk => sF' k (by omega))
    (fun k hk => sT k (by omega)) (fun k hk => sT' k (by omega))
    (fun k hk => sY k (by omega)) (fun k hk => sY' k (by omega))
    (fun k hk => sZ k (by omega)) (fun k hk => sZ' k (by omega)) hm hw0 h1 h2 hn

end SkewRestorationClock.Grid
