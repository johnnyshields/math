-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/PositiveOrdinary.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/PositiveOrdinary.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/PositiveOrdinary.lean (dependency closure of the cell admission)
import SkewPeriodComparison.OrdinaryAlphaProbes
import SkewPeriodComparison.OrdinaryBetaFinish
import SkewPeriodComparison.OrdinaryNarrowFinish
import SkewPeriodComparison.OrdinaryWideResidue
import SkewRibbonPeriod.Reduction.RibbonNatives

/-!
# Positive ordinary comparison

`thm:positive-oo` uses strict ancestry and section entry for the actual supplied charts.
The lower hypothesis is rooted-key invariance strictly below the original area; no chartless
restoration or rooted existence assertion is used to exclude the smaller probes.
-/

namespace SkewPeriodComparison.PositiveOrdinary

open Finset MvPolynomial SkewGluing SkewRibbonPeriod

/-- Source minimum for the given placement, in the common-factor gluing API. -/
abbrev SuppliedMinimum (ω : MarkedInner) (D : Diagram) : Prop :=
  (GluingCore.Chart.mk D (toCornerMark ω).toGluing).IsSourceMinimal
    ((toCornerMark ω).toGluing.compose D)

/-- The part of `def:lower-package` consumed by the ordinary exclusions. -/
abbrev LowerRootedKeys (n : ℕ) : Prop :=
  ∀ G : Diagram, GluingCore.IsConnectedSkew G → G.card < n →
    GluingCore.RootedKeyInvariance (GluingCore.cellSchur G)

/-- The beta section entry on the actual discrete-source board. The candidate span uses the
same total increment as the source, without any assertion about the candidate inventory. -/
structure BetaSections (D C V : Diagram) (t a b : ℕ) where
  board : ProbeOutsideBoard D (t + 1)
  band : ∀ i : Fin t, board.entry i.succ i.castSucc = X 1
  step : Fin (t + 1) → ℕ
  step_spec : ∀ i, 0 < step i ∧ (board.length i : ℕ) = 1 + b * step i
  candidate_span : span C = span V + a * (∑ i, step i)

/-- The supplied strict ancestry and section-entry contract. The ancestry is a Schur equality
for an actual component of `C⁻`. It does not require the source inner to land in a chart. -/
def StrictEntry (ω η : MarkedInner) (D C : Diagram) : Prop :=
  SuppliedMinimum ω D → SuppliedMinimum η C →
    ∀ {a b d : ℕ}, ω.period.toNat = a * d → η.period.toNat = b * d → Nat.Coprime a b →
      ∃ V ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
        cellSchur (η.compose V) = cellSchur ω.E ∧
        (2 ≤ span V → Nonempty (BetaSections D C V (CornerGluing.diagramInterior D).card a b))

private theorem source_nonline {ω : MarkedInner} (hω : ω.IsLegal)
    (hnr : ¬ Plan.IsRibbon ω.E) : ¬ GluingCore.LineInner (toCornerMark ω).toGluing := by
  intro h
  exact hnr ⟨hω.1.1, card_eq_span_of_line h⟩

private theorem selected_component_connected {C V : Diagram} (hC : IsConnectedSkew C)
    (hVmem : V ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C)) :
    IsConnectedSkew V :=
  CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hC.1) hVmem

private theorem inherited_alpha {ω η : MarkedInner} {V : Diagram}
    (hV : IsConnectedSkew V) (hm : ¬ 2 ≤ span V)
    (hinner : cellSchur (η.compose V) = cellSchur ω.E) : cellSchur ω.E = cellSchur η.E := by
  have hp : 0 < V.card := card_pos.mpr hV.2.1
  have hc : V.card = 1 := by
    by_contra he
    exact hm (CornerGluing.two_le_span_of_two_le_card hV (by omega))
  obtain ⟨z, hz⟩ := card_eq_one.mp hc
  rw [hz, SkewMarkedFactor.cellSchur_compose_single] at hinner
  exact hinner.symm

private theorem period_grid {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    (hlt : η.period < ω.period) (hnd : ¬ η.period ∣ ω.period) :
    ∃ a b d : ℕ, ω.period.toNat = a * d ∧ η.period.toNat = b * d ∧
      Nat.Coprime a b ∧ 2 ≤ b ∧ b < a ∧ 0 < d := by
  have hp : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hω.period_pos.le
  have hq : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  apply gcd_data (by have := hη.period_pos; omega) (by omega)
  intro h
  exact hnd (by simpa only [hp, hq] using Int.natCast_dvd_natCast.mpr h)

private theorem beta_contradiction {ω η : MarkedInner} {D C V : Diagram} {n a b d : ℕ}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hmin : SuppliedMinimum ω D) (hnr : ¬ Plan.IsRibbon ω.E)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hdis : CornerGluing.HasDiscreteInterior D) (ht : 0 < (CornerGluing.diagramInterior D).card)
    (hVmem : V ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C))
    (hm : 2 ≤ span V) (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hcop : Nat.Coprime a b) (hd : 0 < d) (hb : 2 ≤ b)
    (hp : ω.period.toNat = a * d) (hq : η.period.toNat = b * d)
    (hlt : η.period < ω.period) (harea : (ω.compose D).card = n) (hlower : LowerRootedKeys n)
    (hV : Plan.IsRibbon V)
    (hκ : cellSchur (CornerGluing.diagramInterior C) =
      cellSchur V ^ (CornerGluing.diagramInterior D).card) : False := by
  have hp' : ω.period = (a : ℤ) * d :=
    (Int.toNat_of_nonneg hω.2.2.2.period_pos.le).symm.trans (by exact_mod_cast hp)
  have hq' : η.period = (b : ℤ) * d :=
    (Int.toNat_of_nonneg hη.2.2.2.period_pos.le).symm.trans (by exact_mod_cast hq)
  have hdiv := OrdinaryBetaFinish.ordinary_beta_finish hω hη hmin (source_nonline hω.2.2.2 hnr)
    hoω hoη hPar hdis ht hV hVmem hm hκ hinner hcop.isCoprime (by exact_mod_cast hd)
    hb hp' hq' (by simpa only [harea] using hlower)
  exact (not_lt_of_ge (Int.le_of_dvd hη.2.2.2.period_pos hdiv)) hlt

private theorem alpha_contradiction {ω η : MarkedInner} {D C V : Diagram} {n : ℕ}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hmin : SuppliedMinimum ω D) (hnr : ¬ Plan.IsRibbon ω.E)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hdis : CornerGluing.HasDiscreteInterior D) (ht : 0 < (CornerGluing.diagramInterior D).card)
    (hV : IsConnectedSkew V) (hm : ¬ 2 ≤ span V) (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hlt : η.period < ω.period) (hnd : ¬ η.period ∣ ω.period)
    (harea : (ω.compose D).card = n) (hlower : LowerRootedKeys n) : False :=
  OrdinaryAlphaProbes.ordinary_alpha_not_lt hω hη hmin (source_nonline hω.2.2.2 hnr)
    hoω hoη hPar (inherited_alpha hV hm hinner) hdis ht hnd
    (by simpa only [harea] using hlower) hlt

/-- The narrow-width instance of `thm:positive-oo`, including the one-cell branch. -/
theorem positive_oo_narrow {ω η : MarkedInner} {D C : Diagram} {n : ℕ}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hminω : SuppliedMinimum ω D) (hminη : SuppliedMinimum η C)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary) (hnr : ¬ Plan.IsRibbon ω.E)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C)) (harea : (ω.compose D).card = n)
    (hdis : CornerGluing.HasDiscreteInterior D) (ht : 0 < (CornerGluing.diagramInterior D).card)
    (hlt : η.period < ω.period) (hnd : ¬ η.period ∣ ω.period) (hu : 0 < η.width)
    (hw : ω.width < η.period.toNat) (hentry : StrictEntry ω η D C)
    (hlower : LowerRootedKeys n) : False := by
  obtain ⟨a, b, d, hp, hq, hcop, hb, _, hd⟩ := period_grid hω.2.2.2 hη.2.2.2 hlt hnd
  obtain ⟨V, hVmem, hinner, hsection⟩ := hentry hminω hminη hp hq hcop
  have hV := selected_component_connected hη.1 hVmem
  by_cases hm : 2 ≤ span V
  · obtain ⟨S⟩ := hsection hm
    obtain ⟨hRibbon, hκ⟩ := OrdinaryNarrowFinish.narrow_inventory_of_board_entry
      hω.2.2.2 hη.2.2.2 hoω hoη hη.1 hV hPar hinner hdis hw hu hm ht rfl
      hb hcop.isCoprime hp hq S.board S.band S.step S.step_spec rfl S.candidate_span
    exact beta_contradiction hω hη hminω hnr hoω hoη hPar hdis ht hVmem hm hinner hcop hd hb
      hp hq hlt harea hlower hRibbon hκ
  · exact alpha_contradiction hω hη hminω hnr hoω hoη hPar hdis ht hV hm hinner hlt hnd harea hlower

private theorem actual_compose_span {ω : MarkedInner} (hω : ω.IsLegal)
    {S : Diagram} (hS : IsConnectedSkew S) :
    span (ω.compose S) = span S * ω.period.toNat + ω.width := by
  have h := MarkedInner.span_compose hS hω
  rw [← Int.toNat_of_nonneg hω.period_pos.le] at h
  exact_mod_cast h

private theorem source_span_from_entry {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {D C V : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C) (hV : IsConnectedSkew V)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E) {a b K : ℕ}
    (hclock : b * ω.period.toNat = a * η.period.toNat)
    (hCspan : span C = span V + a * K) : span D = 1 + b * K := by
  have hspan := span_eq_of_cellSchur_eq (hω.isConnectedSkew_compose hD)
    (hη.isConnectedSkew_compose hC) hPar
  rw [actual_compose_span hω hD, actual_compose_span hη hC, hCspan] at hspan
  have hVspan := span_eq_of_cellSchur_eq (hη.isConnectedSkew_compose hV) hω.1.1 hinner
  rw [actual_compose_span hη hV] at hVspan
  have hbase : span ω.E = ω.period.toNat + ω.width := by
    have h := hω.1.span_eq
    rw [← Int.toNat_of_nonneg hω.period_pos.le] at h
    exact_mod_cast h
  have hp : 0 < ω.period.toNat := by have := hω.period_pos; omega
  apply Nat.eq_of_mul_eq_mul_right hp
  apply Nat.add_right_cancel (m := ω.width)
  calc
    _ = (span V + a * K) * η.period.toNat + η.width := hspan
    _ = (span V * η.period.toNat + η.width) + K * (a * η.period.toNat) := by ring
    _ = _ := by rw [hVspan, hbase, ← hclock]; ring

private theorem wide_inventory_of_sections {ω η : MarkedInner} {D C V : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary) (hV : IsConnectedSkew V)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E) (hm : 2 ≤ span V)
    (hdis : CornerGluing.HasDiscreteInterior D) (ht : 0 < (CornerGluing.diagramInterior D).card)
    (hw : η.period.toNat ≤ ω.width) (hnd : ¬ η.period ∣ ω.period)
    {a b d : ℕ} (hba : b < a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b)
    (hp : ω.period.toNat = a * d) (hq : η.period.toNat = b * d)
    (S : BetaSections D C V (CornerGluing.diagramInterior D).card a b) :
    Plan.IsRibbon V ∧ cellSchur (CornerGluing.diagramInterior C) =
      cellSchur V ^ (CornerGluing.diagramInterior D).card := by
  let t := (CornerGluing.diagramInterior D).card
  let K := ∑ i, S.step i
  let B : OutsideHighRay.BandLattice :=
    { t := t
      a := b
      m := 1
      k := fun i => if hi : i < t + 1 then S.step ⟨i, hi⟩ else 1
      t_pos := ht
      m_pos := by decide
      spacing := by omega
      k_pos := by
        intro i
        split_ifs
        · exact (S.step_spec _).1
        · decide }
  have hik (i : Fin (t + 1)) : B.k i = S.step i := by simp [B, i.isLt]
  have hG : ProbeHighRayRealization.SectionGrid B S.board :=
    ProbeHighRayRealization.SectionGrid.of_singletons B S.board rfl (fun i => by
      change (S.board.length i : ℕ) = 1 + b * B.k i
      rw [hik]
      exact (S.step_spec i).2) S.band
  have hTot : ∑ i ∈ range (B.t + 1), B.k i = K := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => hik i
  have hK : B.t + 1 ≤ K := by
    rw [← hTot]
    simpa using (Finset.sum_le_sum (s := range (B.t + 1))
      (f := fun _ => 1) (g := B.k) (fun i _ => B.k_pos i))
  have hclock : b * ω.period.toNat = a * η.period.toNat := by rw [hp, hq]; ring
  have hDspan := source_span_from_entry hω.2.2.2 hη.2.2.2 hω.1 hη.1 hV hPar hinner hclock
    S.candidate_span
  have hV₂ : 2 ≤ V.card := hm.trans Finset.card_image_le
  exact OrdinaryWideResidue.wide_inventory hω.2.2.2 hη.2.2.2 hoω hoη hω.1 hη.1 hV
    hω.2.1 hη.2.1 hV₂ hPar hinner hdis hw hnd (by omega) hb hcop.isCoprime
    B S.board hG rfl rfl rfl hK hTot hDspan S.candidate_span hclock

/-- `thm:positive-oo`. Strict entry is applied to the two supplied source minima; the
smaller probes used afterward need only the source minimum. No candidate nonlinearity or
rootedness-restoration hypothesis is required. -/
theorem positive_oo {ω η : MarkedInner} {D C : Diagram} {n : ℕ}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hminω : SuppliedMinimum ω D) (hminη : SuppliedMinimum η C)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary) (hnr : ¬ Plan.IsRibbon ω.E)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C)) (harea : (ω.compose D).card = n)
    (hdis : CornerGluing.HasDiscreteInterior D) (ht : 0 < (CornerGluing.diagramInterior D).card)
    (hlt : η.period < ω.period) (hnd : ¬ η.period ∣ ω.period) (hu : 0 < η.width)
    (hentry : StrictEntry ω η D C) (hlower : LowerRootedKeys n) : False := by
  by_cases hw : ω.width < η.period.toNat
  · exact positive_oo_narrow hω hη hminω hminη hoω hoη hnr hPar harea hdis ht hlt hnd hu
      hw hentry hlower
  obtain ⟨a, b, d, hp, hq, hcop, hb, hba, hd⟩ := period_grid hω.2.2.2 hη.2.2.2 hlt hnd
  obtain ⟨V, hVmem, hinner, hsection⟩ := hentry hminω hminη hp hq hcop
  have hV := selected_component_connected hη.1 hVmem
  by_cases hm : 2 ≤ span V
  · obtain ⟨S⟩ := hsection hm
    obtain ⟨hRibbon, hκ⟩ := wide_inventory_of_sections hω hη hoω hoη hV hPar hinner hm
      hdis ht (Nat.le_of_not_gt hw) hnd hba hb hcop hp hq S
    exact beta_contradiction hω hη hminω hnr hoω hoη hPar hdis ht hVmem hm hinner hcop hd hb
      hp hq hlt harea hlower hRibbon hκ
  · exact alpha_contradiction hω hη hminω hnr hoω hoη hPar hdis ht hV hm hinner hlt hnd harea hlower

end SkewPeriodComparison.PositiveOrdinary
