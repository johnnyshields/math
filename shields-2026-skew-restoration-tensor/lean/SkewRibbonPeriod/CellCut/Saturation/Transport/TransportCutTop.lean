-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/TransportCutTop.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/TransportCutTop.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/TransportCutTop.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Transport.TransportLeastCost
import SkewRibbonPeriod.CellCut.Saturation.Transport.CutTopSigned

/-!
# Unit transport from the top-degree statement of the physical cuts

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the argument ending in `eq:physical-unit-transport`.

The live cuts `t ∈ S` (`m` of them) have ordinary degree at most `D_t = s - c_t`, where `c_t` is the
number of window rows.  Assume `CutTopSigned` for every live cut with a common slot loss `r'`
(the degree-`D_t` part is nonzero, its unique least-cost monomial has coefficient
`(-1)^(c_t + r')`; proved by `signed_live`).
The sign is the same for all live cuts of maximal degree, because `c_t = s - D_*` there, and
divisibility of every coefficient of `∑ N_t` by `m` forces every live cut to attain `D_*`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset MvPolynomial

theorem unit_transport_cut_top {s : ℕ} {L : ℕ} (X Y : Fin s → ℤ) (S : Finset ℤ) {m : ℕ}
    (hm : S.card = m) (hne : S.Nonempty)
    (hdeg : ∀ t ∈ S, OrdDegLe (physCut L X Y t) (s - (windowRows L X Y t).card))
    (r' : ℕ) (hsigned : ∀ t ∈ S, CutTopSigned L X Y t r')
    (hdiv : ∀ e, ∃ z : ℤ, (∑ t ∈ S, physCut L X Y t).coeff e = (m : ℚ) * z) :
    ∀ t ∈ S, s - (windowRows L X Y t).card =
      S.sup' hne (fun t => s - (windowRows L X Y t).card) := by
  classical
  set D : ℤ → ℕ := fun t => s - (windowRows L X Y t).card with hD
  set Ds := S.sup' hne D with hDs
  have hcard : ∀ t, (windowRows L X Y t).card ≤ s := fun t => by
    simpa using Finset.card_le_univ (windowRows L X Y t)
  have hex : ∀ t : ℤ, ∃ μ : ℕ+ →₀ ℕ, t ∈ S → D t = Ds →
      μ.degree = Ds ∧ (physCut L X Y t).coeff μ = (-1 : ℚ) ^ (s - Ds + r') ∧
        ∀ e : ℕ+ →₀ ℕ, e.degree = Ds → (physCut L X Y t).coeff e ≠ 0 → e ≠ μ →
          costExpo μ < costExpo e := by
    intro t
    by_cases h : t ∈ S ∧ D t = Ds
    · obtain ⟨_, μ, hμ1, hμ2, hμ3⟩ := hsigned t h.1
      refine ⟨μ, fun _ _ => ⟨hμ1.trans h.2, ?_, fun e he hc hne' => hμ3 e (he.trans h.2.symm) hc hne'⟩⟩
      rw [hμ2]
      congr 1
      have h1 := hcard t
      have h2 : s - (windowRows L X Y t).card = Ds := h.2
      omega
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose μ hμ using hex
  have hμdeg : ∀ t ∈ S, D t = Ds → (μ t).degree = Ds := fun t ht h => (hμ t ht h).1
  have hμmin : ∀ t ∈ S, D t = Ds → ∀ e : ℕ+ →₀ ℕ, e ≠ μ t → e.degree = Ds →
      (physCut L X Y t).coeff e ≠ 0 → costExpo (μ t) < costExpo e :=
    fun t ht h e hne' hd hc => (hμ t ht h).2.2 e hd hc hne'
  exact unit_transport_least_cost S hm (fun t => physCut L X Y t) D hdeg costExpo μ
    ((-1 : ℚ) ^ (s - Ds + r')) (neg_one_pow_eq_or ℚ _) hne hμdeg
    (fun t ht h => (hμ t ht h).2.1) hμmin hdiv

end SkewRibbonPeriod
