/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.NativeNonvanishing
import SkewRestorationBash.Exit.HeadInventoryGlobal

/-!
# The actual period-grid series of a connected parent

For a connected parent `D` whose first `k` bands are admitted, with the band labels read off its own
band flags (`labelOf`), the coefficients `u_j` of the forward coframe of `D` at the grid seats
`j p` satisfy `u₀ = 1` and `u_j = ∑_{i<j} C^{λ_j}_{j-i} u_i`, where `C^λ` are the kernels of the labels
over the baseline coframe (`actual_series_recurrence`), and `u_j` is
* `Ψ_{K_j}(E)` at a positive current head `E` (`actual_u_head`),
* `-χ_{K_j}` with no head and a genuine unit (`actual_u_unit`),
* `0` with no head and no unit (`actual_u_absent`).

Nothing is assumed on the denominators of the kernels (`ext_nonvanishing`).

Sorry-free.
-/

namespace SkewRestorationBash

namespace Recurrence

open SkewGluing SkewRibbonPeriod SkewRibbonPeriod.Response SkewCoframeRigidity
  SkewCofactorIndependence SkewAreaInduction Bridge PeriodBand BandUnion Hprod HeadCoeff
  PowerSeries

/-- The baseline coframe of the exterior of an admitted parent. -/
noncomputable def actualBase {p k : ℕ} (hp : 0 < p) {H : Diagram} (hadm : BandsAdmitted p H k)
    (hk : 0 < k) : ℕ → LamK :=
  baseCoframe (exists_labeled_exterior hp hadm).1 hk

/-- **The coefficient of the actual forward coframe at the grid seat is the series of the labels.** -/
theorem actual_u_eq_gridU {p k : ℕ} (hp : 0 < p) {H : Diagram} (hD : IsConnectedSkew H)
    (hadm : BandsAdmitted p H k) (hk : 0 < k) {N0 : ℕ}
    (hN : (cellProfile H).2.xi 0 = ((N0 + 1 : ℕ) : ℤ)) (hkN : k * p ≤ N0 + 1) {j : ℕ} (hj : j < k) :
    (profileForwardCoframe (cellProfile H).2).coeff (j * p) =
      gridU p iotaLetters (actualBase hp hadm hk) (labelOf p H) j :=
  actual_grid_coeff hD hN hkN (exists_labeled_exterior hp hadm).1 hk
    (exists_labeled_exterior hp hadm).2 (ext_nonvanishing _ hk) hj

/-- **The recurrence of the actual coefficients.**  The coefficient at the grid `j` is the sum over
the earlier grids of the coefficients of the kernel of the band label at `j` against the earlier
coefficients. -/
theorem actual_series_recurrence {p k : ℕ} (hp : 0 < p) {H : Diagram} (hD : IsConnectedSkew H)
    (hadm : BandsAdmitted p H k) (hk : 0 < k) {N0 : ℕ}
    (hN : (cellProfile H).2.xi 0 = ((N0 + 1 : ℕ) : ℤ)) (hkN : k * p ≤ N0 + 1) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j < k) :
    (profileForwardCoframe (cellProfile H).2).coeff (j * p) =
      ∑ i ∈ Finset.range j,
        coeff (j - i) (kernSeries p iotaLetters (actualBase hp hadm hk) (labelOf p H j)) *
          (profileForwardCoframe (cellProfile H).2).coeff (i * p) := by
  have hrec := gridSeries_recurrence p iotaLetters (actualBase hp hadm hk) (labelOf p H) j hj1
  simp only [gridSeries, coeff_mk] at hrec
  rw [actual_u_eq_gridU hp hD hadm hk hN hkN hj, hrec]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [actual_u_eq_gridU hp hD hadm hk hN hkN (by have := Finset.mem_range.mp hi; omega)]

/-- **The coefficient at a positive current head is `Ψ_{K_j}(E)`.** -/
theorem actual_u_head {p k : ℕ} (hp : 0 < p) {H : Diagram} (hD : IsConnectedSkew H)
    (hadm : BandsAdmitted p H k) (hk : 0 < k) {N0 : ℕ}
    (hN : (cellProfile H).2.xi 0 = ((N0 + 1 : ℕ) : ℤ)) (hkN : k * p ≤ N0 + 1) {j : ℕ} (hj0 : 0 < j)
    (hj : j < k) {Y : Diagram} (hY : Y ∈ edgeComponents (interior H))
    (hq : minContent Y - minContent H = ((j * p : ℕ) : ℤ)) :
    ∃ (m : ℕ) (E : BetaDiagram (m + 1)) (hE : IsNorm E),
      E.Connected ∧ cellSchur Y = E.schur ∧
      gridU p iotaLetters (actualBase hp hadm hk) (labelOf p H) j =
        -((-1) ^ (unionAt p j (rowsBlock p H j)).card *
          iota (splice E (profileBetaDiagram (contextProfile hp hj0
              (hadm.mono hj.le).feasible)) hE
            (contextProfile hp hj0 (hadm.mono hj.le).feasible).zeta_last).schur /
          (iota (rawMatrix hh
              (fun i : Fin (unionAt p j (rowsBlock p H j)).card =>
                rowSeq (profileBetaDiagram (contextProfile hp hj0 (hadm.mono hj.le).feasible)) i)
              (fun i : Fin (unionAt p j (rowsBlock p H j)).card =>
                colSeq (profileBetaDiagram (contextProfile hp hj0 (hadm.mono hj.le).feasible))
                  (i + 1))).det *
            iota E.schur)) := by
  obtain ⟨m, E, hE, hc, hs, hcoef⟩ :=
    forward_coeff_at_head hp hD hj0 (hadm.mono hj.le).feasible hY hq hN
  refine ⟨m, E, hE, hc, hs, ?_⟩
  rw [← actual_u_eq_gridU hp hD hadm hk hN hkN hj]
  exact hcoef

/-- **A genuine unit and no head at the grid:** the coefficient is `-χ_{K_j}`. -/
theorem actual_u_unit {ω : MarkedInner} (hper : 0 < ω.period) {k : ℕ} {H : Diagram}
    (hD : IsConnectedSkew H) (hadm : BandsAdmitted ω.period.toNat H k) (hk : 0 < k) {N0 : ℕ}
    (hN : (cellProfile H).2.xi 0 = ((N0 + 1 : ℕ) : ℤ)) (hkN : k * ω.period.toNat ≤ N0 + 1) {j : ℕ}
    (hj0 : 0 < j) (hj : j < k) (hnone : currentHeads ω H j = ∅) (L : ℕ+)
    (hL : (L : ℕ) = j * ω.period.toNat) (hu : HasUnit ω H j) :
    ∃ (pr n : ℕ) (hn : pr + (1 + n) = (cellProfile H).1),
      gridU ω.period.toNat iotaLetters
          (actualBase (by omega) hadm hk) (labelOf ω.period.toNat H) j =
        -(iota (hh ((L : ℕ) : ℤ)) -
          ∑ i : Fin n, iota (hh (((L : ℕ) : ℤ) -
              (cellProfile H).2.zeta (Fin.cast hn (Fin.natAdd pr (Fin.natAdd 1 i))).castSucc)) *
            srcU (fun i' : Fin n =>
                (cellProfile H).2.xi (Fin.cast hn (Fin.natAdd pr (Fin.natAdd 1 i'))).succ)
              (fun i' : Fin n =>
                (cellProfile H).2.zeta (Fin.cast hn (Fin.natAdd pr (Fin.natAdd 1 i'))).castSucc)
              i) := by
  have hp : 0 < ω.period.toNat := by omega
  have hjn : j * ω.period.toNat ≤ N0 := by
    have : (j + 1) * ω.period.toNat ≤ k * ω.period.toNat := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul] at this
    omega
  obtain ⟨pr, n, hn, hcoef⟩ := forward_coeff_unit_case hper hD hj0 (hadm.mono hj.le).feasible hN
    hjn hnone L hL hu
  refine ⟨pr, n, hn, ?_⟩
  rw [← actual_u_eq_gridU hp hD hadm hk hN hkN hj]
  exact hcoef

/-- **No head and no unit at the grid:** the coefficient is zero. -/
theorem actual_u_absent {ω : MarkedInner} (hper : 0 < ω.period) {k : ℕ} {H : Diagram}
    (hD : IsConnectedSkew H) (hadm : BandsAdmitted ω.period.toNat H k) (hk : 0 < k) {N0 : ℕ}
    (hN : (cellProfile H).2.xi 0 = ((N0 + 1 : ℕ) : ℤ)) (hkN : k * ω.period.toNat ≤ N0 + 1) {j : ℕ}
    (hj0 : 0 < j) (hj : j < k) (hnone : currentHeads ω H j = ∅) (L : ℕ+)
    (hL : (L : ℕ) = j * ω.period.toNat) (hu : ¬ HasUnit ω H j) :
    gridU ω.period.toNat iotaLetters (actualBase (by omega) hadm hk) (labelOf ω.period.toNat H) j =
      0 := by
  have hp : 0 < ω.period.toNat := by omega
  have hjn : j * ω.period.toNat ≤ N0 := by
    have : (j + 1) * ω.period.toNat ≤ k * ω.period.toNat := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul] at this
    omega
  rw [← actual_u_eq_gridU hp hD hadm hk hN hkN hj]
  exact forward_coeff_absent_case hper hD hj0 (hadm.mono hj.le).feasible hN hjn hnone L hL hu

end Recurrence

end SkewRestorationBash
