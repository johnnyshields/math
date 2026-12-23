/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.NativeActualPaired
import SkewRestorationBash.Exit.NativeExtHead

/-!
# The relative form: the response difference against the native `M` response

For a connected parent `H` with admitted bands, a grid `0 < j < k` and a native label `M` valid for
the baseline, the coefficient of `V = (1 - C^M) U` at `x^j` is the response of the actual forward
coframe of `H` at `j p` minus the response of the *virtual* exterior with the same preceding bands
and the label `M` at the band `j` (`actual_relative`).  Each response is identified with the skew
Schur response `Ψ_{K_j}`: a positive head `Ψ_K(B)`, a genuine unit `-χ_K`, absence `0`
(`virtual_response_head`, `virtual_response_unit`, `virtual_response_absent`).

Sorry-free.
-/

namespace SkewRestorationBash

namespace Recurrence

open SkewGluing SkewRibbonPeriod SkewRibbonPeriod.Response SkewCoframeRigidity
  SkewCofactorIndependence SkewAreaInduction Bridge PeriodBand BandUnion Hprod HeadCoeff
  PowerSeries

variable {p k : ℕ} {I C : Finset ℕ}

/-- The labels with the label at `j` replaced. -/
def relabel (lab : ℕ → Band) (j : ℕ) (L : Band) : ℕ → Band := Function.update lab j L

theorem ExtOK.relabeled {lab : ℕ → Band} (h : ExtOK p I C lab k) {j : ℕ} {L : Band}
    (hL : L.Valid p I C) : ExtOK p I C (relabel lab j L) k where
  hp := h.hp
  hI := h.hI
  hC := h.hC
  hcard := h.hcard
  hbase := h.hbase
  hlab := fun m hm1 hmk => by
    by_cases hmj : m = j
    · subst hmj; simpa [relabel] using hL
    · simpa [relabel, Function.update_of_ne hmj] using h.hlab m hm1 hmk

theorem gridU_relabel_lt (p : ℕ) (h γ : ℕ → LamK) (lab : ℕ → Band) (j : ℕ) (L : Band) :
    ∀ i, i < j → gridU p h γ (relabel lab j L) i = gridU p h γ lab i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hij
    cases i with
    | zero => simp [gridU]
    | succ i =>
      rw [gridU_succ, gridU_succ]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := Finset.mem_range.mp hr
      rw [ih r (by omega) (by omega)]
      simp [relabel, Function.update_of_ne (show i + 1 ≠ j by omega)]

theorem gridU_relabel_at (p : ℕ) (h γ : ℕ → LamK) (lab : ℕ → Band) {j : ℕ} (hj : 0 < j)
    (L : Band) :
    gridU p h γ (relabel lab j L) j =
      ∑ i ∈ Finset.range j, kern p h γ L (j - i) * gridU p h γ lab i := by
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [gridU_succ]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := Finset.mem_range.mp hr
  rw [gridU_relabel_lt p h γ lab (j' + 1) L r (by omega)]
  simp [relabel]

/-- **The relative form** (`a7kernels:relative`).  The coefficient of `V = (1 - C^M) U` at `x^j` is
the response of the actual forward coframe of `H` at `j p` minus the response, at `j p`, of the
virtual exterior with the same preceding bands and the label `M` at the band `j`. -/
theorem actual_relative {p k : ℕ} (hp : 0 < p) {H : Diagram} (hD : IsConnectedSkew H)
    (hadm : BandsAdmitted p H k) (hk : 0 < k) {N0 : ℕ}
    (hN : (cellProfile H).2.xi 0 = ((N0 + 1 : ℕ) : ℤ)) (hkN : k * p ≤ N0 + 1) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j < k) {labM : Band}
    (hM : labM.Valid p (baselineBoard p H).1 (baselineBoard p H).2) :
    ∃ hext : ExtOK p (baselineBoard p H).1 (baselineBoard p H).2
        (relabel (labelOf p H) j labM) k,
      coeff j ((1 - kernSeries p iotaLetters (actualBase hp hadm hk) labM) * actualGrid p H) =
        (profileForwardCoframe (cellProfile H).2).coeff (j * p) -
          (profileForwardCoframe (extProfile hext hk)).coeff (j * p) := by
  have hext := (exists_labeled_exterior hp hadm).1.relabeled (j := j) hM
  refine ⟨hext, ?_⟩
  have hnv := ext_nonvanishing hext hk
  have hbase : baseCoframe hext hk = actualBase hp hadm hk :=
    baseCoframe_congr hext (exists_labeled_exterior hp hadm).1 rfl rfl hk
  rw [extCoframe_grid_coeff hext hk hnv hj, hbase,
    gridU_relabel_at p _ _ _ (by omega) _, sub_mul, one_mul, map_sub,
    coeff_mul_range _ _ (by simp [kernSeries_const]) j]
  have e1 : coeff j (actualGrid p H) =
      (profileForwardCoframe (cellProfile H).2).coeff (j * p) := by simp [actualGrid]
  rw [e1]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have e2 : coeff i (actualGrid p H) = gridU p iotaLetters (actualBase hp hadm hk) (labelOf p H) i := by
    simp only [actualGrid, coeff_mk]
    exact actual_u_eq_gridU hp hD hadm hk hN hkN (by omega)
  rw [e2]
  simp only [kernSeries, coeff_mk]
  rw [if_neg (by omega)]

/-- **The virtual exterior has the same preceding context.**  Relabeling the band `j` changes
neither the rows nor the columns of the bands before `j`. -/
theorem relabel_context (lab : ℕ → Band) (j : ℕ) (L : Band) :
    unionAt p j (rowsB I (relabel lab j L) k) = unionAt p j (rowsB I lab k) ∧
      unionAt p j (colsB C (relabel lab j L) k) = unionAt p j (colsB C lab k) := by
  have hrow : ∀ m, m < j → rowsB I (relabel lab j L) k m = rowsB I lab k m := by
    intro m hm
    unfold rowsB bandOf relabel
    simp [Function.update_of_ne (show m ≠ j by omega)]
  have hcol : ∀ m, m < j → colsB C (relabel lab j L) k m = colsB C lab k m := by
    intro m hm
    unfold colsB bandOf relabel
    simp [Function.update_of_ne (show m ≠ j by omega)]
  constructor
  · ext x
    rw [mem_unionAt_iff, mem_unionAt_iff]
    constructor
    · rintro ⟨m, hm, z, hz, hx⟩; exact ⟨m, hm, z, by rwa [← hrow m hm], hx⟩
    · rintro ⟨m, hm, z, hz, hx⟩; exact ⟨m, hm, z, by rwa [hrow m hm], hx⟩
  · ext x
    rw [mem_unionAt_iff, mem_unionAt_iff]
    constructor
    · rintro ⟨m, hm, z, hz, hx⟩; exact ⟨m, hm, z, by rwa [← hcol m hm], hx⟩
    · rintro ⟨m, hm, z, hz, hx⟩; exact ⟨m, hm, z, by rwa [hcol m hm], hx⟩

variable {lab : ℕ → Band}

/-- **An absent band has response zero.** -/
theorem ext_response_absent (h : ExtOK p I C lab k) (hk : 0 < k) {j : ℕ} (hj : 0 < j)
    (hjk : j < k) (hab : lab j = Band.absent) :
    (profileForwardCoframe (extProfile h hk)).coeff (j * p) = 0 := by
  rw [extCoframe_grid_coeff h hk (ext_nonvanishing h hk) hjk]
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [gridU_succ]
  apply Finset.sum_eq_zero
  intro i _
  rw [hab]
  simp [kern]

/-- **A genuine unit has response `-χ_K`**, minus the Schur complement of the lower part. -/
theorem ext_response_unit (h : ExtOK p I C lab k) (hk : 0 < k) {j : ℕ} (hj : 0 < j)
    (hjk : j < k) (hu : lab j = Band.add 0) :
    ∃ (pr n : ℕ) (hn : pr + (1 + n) = (unionAt p k (rowsB I lab k)).card),
      (profileForwardCoframe (extProfile h hk)).coeff (j * p) =
        -(iota (hh ((j * p : ℕ) : ℤ)) -
          ∑ i : Fin n, iota (hh (((j * p : ℕ) : ℤ) -
              (extProfile h hk).zeta (Fin.cast hn (Fin.natAdd pr (Fin.natAdd 1 i))).castSucc)) *
            srcU (fun i' : Fin n =>
                (extProfile h hk).xi (Fin.cast hn (Fin.natAdd pr (Fin.natAdd 1 i'))).succ)
              (fun i' : Fin n =>
                (extProfile h hk).zeta (Fin.cast hn (Fin.natAdd pr (Fin.natAdd 1 i'))).castSucc)
              i) := by
  obtain ⟨pr, n, hn, hcoef⟩ := extCoframe_unit h hk (ext_nonvanishing h hk) hj hjk hu
  refine ⟨pr, n, hn, ?_⟩
  rw [extCoframe_grid_coeff h hk (ext_nonvanishing h hk) hjk]
  exact hcoef

end Recurrence

end SkewRestorationBash
