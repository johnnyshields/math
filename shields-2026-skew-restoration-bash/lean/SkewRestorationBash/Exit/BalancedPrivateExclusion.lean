/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryBalancedPrivate
import SkewRestorationBash.OrdinaryBalancedPrivateSource
import SkewRestorationBash.Exit.RibbonOrdinaryAsymOneTail
import SkewRestorationBash.OrdinaryAsymmetricOriginalPrivate
import SkewRestorationBash.Exit.ConnectionBias

/-!
# The balanced private increments vanish, given the exclusion at the active span

Intermediate form.  The greatest changing private offset of the actual adjacent differences is the
largest active span `B` of the reduced cap ratio (`ordinary_balanced_greatest_private_offset`).
What remains is that no change occurs at that offset.  That statement is the content of the
two-window pole birth (`rs:two-window-cutoff`): a changing span-`B` prime would give the intact mate
product a coefficient of pole order above the source bound.  It is isolated here in the single
`Prop` `BalancedOffsetExcluded`, and every theorem below is **conditional on it**.

Sorry-free; the conditional theorems are not the delivered closer.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

section Exclusion

variable {d : ℕ}
local notation "Priv" => Matrix (Fin d) (Fin d) CohField

/-- **The exclusion at the active span.**  If every adjacent private difference has upper support at
most `B`, then none of them changes at offset exactly `B`.  This is the conclusion of the
two-window pole birth for the span-`B` primes: the offset-`B` entries are the residues at the
span-`B` factors of the reduced cap ratio. -/
def BalancedOffsetExcluded (A : ℕ → Priv) (M B : ℕ) : Prop :=
  (∀ j, j + 1 < M → BalancedPrivateUpperCut B (A (j + 1) - A j)) →
    ∀ j, j + 1 < M → ∀ i k : Fin d, k.val = i.val + B → (A (j + 1) - A j) i k = 0

/-- **No adjacent private difference changes, on or above the diagonal.**  Conditional on
`BalancedOffsetExcluded`. -/
theorem balanced_private_difference_zero_of_exclusion {M w B : ℕ} (hM : 2 ≤ M)
    (A : ℕ → Priv) (c : ℕ → ℕ → CohField) (grad : ℕ → CohField)
    (obs : BalancedPrivateTraces A c M w)
    (hBias : ∀ q, c 1 q + c (M - 1) q = 2 * grad q)
    (hBw : B ≤ w) (hB : grad B ≠ 0) (hAbove : ∀ q, B < q → grad q = 0)
    (hex : BalancedOffsetExcluded A M B) :
    ∀ j, j + 1 < M → ∀ i k : Fin d, i ≤ k → (A (j + 1) - A j) i k = 0 := by
  classical
  intro j hj i k hik
  by_contra hne
  let X (j : ℕ) := A (j + 1) - A j
  let S := (Finset.range d).filter fun q => ∃ j, j + 1 < M ∧ ∃ i k : Fin d,
    k.val = i.val + q ∧ X j i k ≠ 0
  have hk := k.isLt
  have hS : k.val - i.val ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), j, hj, i, k, by change i.val ≤ k.val at hik; omega, hne⟩
  let v := S.max' ⟨_, hS⟩
  have hv := Finset.mem_filter.mp (Finset.max'_mem S (show S.Nonempty from ⟨_, hS⟩))
  change v ∈ Finset.range d ∧ _ at hv
  have hUpper : ∀ a, a + 1 < M → BalancedPrivateUpperCut v (X a) := by
    intro a ha b e h
    by_contra he
    have heN := e.isLt
    have hm : e.val - b.val ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), a, ha, b, e, by omega, he⟩
    have hm' : e.val - b.val ≤ v := Finset.le_max' S _ hm
    omega
  have hvB := ordinary_balanced_greatest_private_offset hM A c grad obs hBias hBw hB hAbove v
    (Finset.mem_range.mp hv.1) hUpper hv.2
  obtain ⟨a, ha, b, e, hbe, hne'⟩ := hv.2
  subst hvB
  exact hne' (hex hUpper a ha b e hbe)

-- TODO-COPIED: `balanced_private_not_zero_energy` of `OrdinaryBalancedPrivate.lean`, where it is
-- private.
theorem balanced_private_energy_ne_zero {d M : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) CohField) (v : ℕ)
    (hEntry : ∃ j, j + 1 < M ∧ ∃ i k : Fin d,
      k.val = i.val + v ∧ (A (j + 1) - A j) i k ≠ 0) :
    (∑ j : Fin (M - 1), ∑ i : Fin d,
        ((ordinaryStrideShift CohField d v * (A (j.val + 1) - A j.val)) i i) ^ 2) +
      (∑ i : Fin d, ((ordinaryStrideShift CohField d v * (A (M - 1) - A 0)) i i) ^ 2) ≠ 0 := by
  classical
  intro hz
  let I := (Fin (M - 1) × Fin d) ⊕ Fin d
  let f : I → CohField := Sum.elim
    (fun z => (ordinaryStrideShift CohField d v * (A (z.1.val + 1) - A z.1.val)) z.2 z.2)
    (fun i => (ordinaryStrideShift CohField d v * (A (M - 1) - A 0)) i i)
  have he : ∑ i : I, f i ^ 2 = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    exact hz
  obtain ⟨j, hj, i, k, hSlot, hne⟩ := hEntry
  have hk := empty_eq_zero_of_sum_squares f he (Sum.inl (⟨j, by omega⟩, k))
  change (ordinaryStrideShift CohField d v * (A (j + 1) - A j)) k k = 0 at hk
  have hshift : (ordinaryStrideShift CohField d v * (A (j + 1) - A j)) k k =
      (A (j + 1) - A j) i k := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [ordinaryStrideShift, hSlot]
    · intro b _ hb
      have hb' : k.val ≠ b.val + v := by
        intro h'
        apply hb
        exact Fin.ext (by omega)
      simp [ordinaryStrideShift, hb']
    · simp
  rw [hshift] at hk
  exact hne hk

/-- **A constant cap ratio: no adjacent private difference changes, on or above the diagonal.**
The dynamic terms of the two outer strides cancel, so the energy at the greatest changing offset is
zero.  No exclusion is needed. -/
theorem balanced_private_difference_zero_of_constant {M w : ℕ} (hM : 2 ≤ M)
    (A : ℕ → Priv) (c : ℕ → ℕ → CohField)
    (obs : BalancedPrivateTraces A c M w) (hBias : ∀ q, c 1 q + c (M - 1) q = 0) :
    ∀ j, j + 1 < M → ∀ i k : Fin d, i ≤ k → (A (j + 1) - A j) i k = 0 := by
  classical
  intro j hj i k hik
  by_contra hne
  let X (j : ℕ) := A (j + 1) - A j
  let S := (Finset.range d).filter fun q => ∃ j, j + 1 < M ∧ ∃ i k : Fin d,
    k.val = i.val + q ∧ X j i k ≠ 0
  have hk := k.isLt
  have hS : k.val - i.val ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), j, hj, i, k, by change i.val ≤ k.val at hik; omega, hne⟩
  let v := S.max' ⟨_, hS⟩
  have hv := Finset.mem_filter.mp (Finset.max'_mem S (show S.Nonempty from ⟨_, hS⟩))
  change v ∈ Finset.range d ∧ _ at hv
  have hUpper (a : ℕ) (ha : a + 1 < M) (b e : Fin d) (h : b.val + v < e.val) : X a b e = 0 := by
    by_contra he
    have heN := e.isLt
    have hm : e.val - b.val ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), a, ha, b, e, by omega, he⟩
    have hm' : e.val - b.val ≤ v := Finset.le_max' S _ hm
    omega
  have he := ordinary_balanced_two_stride_energy hM A c (fun _ => 0) obs
    (by simpa only [mul_zero] using hBias) v (Finset.mem_range.mp hv.1) hUpper
  simp only [mul_zero, zero_mul] at he
  exact balanced_private_energy_ne_zero A v hv.2 he

end Exclusion


section Stationary

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction

-- TODO-COPIED: the second half of `ordinary_asymmetric_private_residue_words_of_original`
-- (`OrdinaryAsymmetricOriginalPrivate.lean`), which reads the stationary blocks at every residue.

/-- **Private stationarity of the unchanged mate from vanishing adjacent private differences.**
The adjacent differences of the private windows of the first reading vanish on and above the
diagonal; the actual private words repeat at every residue. -/
theorem ordinary_private_stationary_of_difference_zero {ω : MarkedInner} {D H : Diagram}
    {s t : ℤ} {N : ℕ} (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (_hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅) (hM : 2 ≤ span D)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (ω.compose D) = cellSchur H)
    (hNF : span (ω.compose D) = N + 1) (hNH : span H = N + 1) :
    let w := ω.width
    let p := ω.period.toNat
    let h := oneTailOriginalRead H hH hNH
    let A := fun j => noTailWindow (h false) (w + 1 + j * p) (p - w - 1)
    (∀ j, j + 1 < span D → ∀ i k : Fin (p - w - 1), i ≤ k → (A (j + 1) - A j) i k = 0) →
    OrdinaryPrivateStationary H p w := by
  intro w p h A hdiff
  have hF := hω.1.isConnectedSkew_compose hD
  have hpZ := hω.1.period_toNat_cast
  have hpN : 0 < p := by omega
  have hwp : w < p := by
    have h' := hω.width_lt_period
    change (w : ℤ) < ω.period at h'
    omega
  obtain ⟨hg, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  obtain ⟨ch, chr⟩ := ordinary_ribbon_mate_grid_cuts hF hH hwhole hg hwp cf cfr
  have hN : N + 1 = span D * p + w := hNF.symm.trans hg
  have hSpH : span H = span D * p + w := hNH.trans hN
  have hUp : ∀ j, j < span D → ∀ i k : Fin (p - w - 1), i ≤ k → A j i k = A 0 i k := by
    intro j
    induction j with
    | zero => intro _ i k _; rfl
    | succ j ih =>
      intro hj i k hik
      have h1 := hdiff j hj i k hik
      have h2 := ih (by omega) i k hik
      change A (j + 1) i k - A j i k = 0 at h1
      exact (sub_eq_zero.mp h1).trans h2
  have hright (j : ℕ) : w + 1 + j * p + (p - w - 1) = (j + 1) * p := by
    rw [Nat.add_mul, one_mul]
    omega
  have hBd (j : ℕ) (hj : j < span D) : w + 1 + j * p + (p - w - 1) ≤ N + 1 := by
    rw [hright, hN]
    exact (Nat.mul_le_mul_right p (Nat.succ_le_of_lt hj)).trans (Nat.le_add_right _ _)
  have hCuts (j : ℕ) (hj : j < span D) :
      HasPhysicalSquareCutBefore (h false).diagram (w + 1 + j * p) ∧
        HasPhysicalSquareCutBefore (h false).diagram (w + 1 + j * p + (p - w - 1)) := by
    constructor
    · rw [add_comm (w + 1) (j * p), ← Nat.add_assoc]
      exact ch.2 j hj
    · rw [hright]
      exact ch.1 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_le_of_lt hj)
  have hBlocks := ordinary_asymmetric_private_words_of_windows (h false) hH (by omega)
    (by omega) hBd hCuts (fun j hj i k hik => by
      have e := hUp j hj i k hik
      simpa only [A, zero_mul, add_zero] using e)
  intro k hk0 hkSpan hkW
  have hp₀ : 0 < ω.period := by omega
  have hspan : (span H : ℤ) = (span D : ℤ) * ω.period + ω.width := by
    rw [hSpH]; push_cast; rw [hpZ]
  rw [hpZ] at hkW ⊢
  let j := k / ω.period
  let cc := k % ω.period
  have hDecomp : j * ω.period + cc = k := by
    have he : ω.period * j + cc = k := Int.mul_ediv_add_emod k ω.period
    rwa [mul_comm] at he
  have hj₀ : 0 ≤ j := Int.ediv_nonneg hk0 hp₀.le
  have hjM : j < (span D : ℤ) := by
    by_contra! hn
    have hmul := mul_le_mul_of_nonneg_right hn hp₀.le
    change (ω.width : ℤ) < cc at hkW
    omega
  have hc₀ : 0 ≤ cc := Int.emod_nonneg _ hp₀.ne'
  have hcP : cc < ω.period := Int.emod_lt_of_pos _ hp₀
  let J := j.toNat
  let C := cc.toNat
  have hJ : (J : ℤ) = j := Int.toNat_of_nonneg hj₀
  have hC : (C : ℤ) = cc := Int.toNat_of_nonneg hc₀
  have hJN : J < span D := by omega
  have hCW : w < C := by change (w : ℤ) < cc at hkW; omega
  have hCN : C < p := by omega
  let i : Fin (p - w - 1) := ⟨C - (w + 1), by omega⟩
  have hLocal : w + 1 + i.val = C := by
    change w + 1 + (C - (w + 1)) = C
    omega
  have hGlobal : w + 1 + J * p + i.val = J * p + C := by omega
  have hArg : ((w + 1 + J * p + i.val : ℕ) : ℤ) = k := by
    rw [hGlobal, Nat.cast_add, Nat.cast_mul, hpZ, hJ, hC, hDecomp]
  have hRes : ((w + 1 + i.val : ℕ) : ℤ) = cc := by rw [hLocal, hC]
  change Xw H k = Xw H cc ∧ Yw H k = Yw H cc
  have e := hBlocks J hJN i
  simp only [hArg, hRes] at e
  exact e

/-- **Private stationarity of the unchanged mate, conditional on `BalancedOffsetExcluded`.**
The cap-gradient data are the reduced cap log-gradient `grad` of the two native heads with its
greatest active span `B`; the dynamic terms of the two outer strides are opposite, so
`c 1 q + c (M-1) q = 2 grad q`.  Conditional on the exclusion at the active span `B`
(`BalancedOffsetExcluded`), whose proof is the two-window pole birth; this theorem is an
intermediate form and not the delivered closer. -/
theorem ordinary_private_stationary_of_exclusion {ω : MarkedInner} {D H : Diagram} {s t : ℤ}
    {N : ℕ} (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅) (hM : 2 ≤ span D)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (ω.compose D) = cellSchur H)
    (hNF : span (ω.compose D) = N + 1) (hNH : span H = N + 1)
    (grad : ℕ → CohField) (B : ℕ) :
    let w := ω.width
    let p := ω.period.toNat
    let h := oneTailOriginalRead H hH hNH
    let A := fun j => noTailWindow (h false) (w + 1 + j * p) (p - w - 1)
    let c := fun u q => noTailConnection (h false) (u * p) q 0 -
      noTailConnection (h true) (u * p) q 0
    (∀ q, c 1 q + c (span D - 1) q = 2 * grad q) → B ≤ w → grad B ≠ 0 →
    (∀ q, B < q → grad q = 0) → BalancedOffsetExcluded A (span D) B →
    OrdinaryPrivateStationary H p w := by
  intro w p h A c hBias hBw hB hAbove hex
  have obs := ordinary_balanced_private_traces_of_compiler hω hp hph hD hI hM hH hwhole hNF hNH
  exact ordinary_private_stationary_of_difference_zero hω hp hph hD hI hM hH hwhole hNF hNH
    (balanced_private_difference_zero_of_exclusion hM A c grad obs hBias hBw hB hAbove hex)

/-- **Private stationarity when the reduced cap ratio is constant.**  Unconditional on any
pole-birth statement. -/
theorem ordinary_private_stationary_of_constant_cap {ω : MarkedInner} {D H : Diagram} {s t : ℤ}
    {N : ℕ} (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅) (hM : 2 ≤ span D)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (ω.compose D) = cellSchur H)
    (hNF : span (ω.compose D) = N + 1) (hNH : span H = N + 1) :
    let w := ω.width
    let p := ω.period.toNat
    let h := oneTailOriginalRead H hH hNH
    let c := fun u q => noTailConnection (h false) (u * p) q 0 -
      noTailConnection (h true) (u * p) q 0
    (∀ q, c 1 q + c (span D - 1) q = 0) → OrdinaryPrivateStationary H p w := by
  intro w p h c hBias
  have obs := ordinary_balanced_private_traces_of_compiler hω hp hph hD hI hM hH hwhole hNF hNH
  exact ordinary_private_stationary_of_difference_zero hω hp hph hD hI hM hH hwhole hNF hNH
    (balanced_private_difference_zero_of_constant hM _ c obs hBias)

end Stationary

section FromBands

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction

/-- **The exclusion for the marked bands of the mate.**  For marked bands `Z - e • U + X`,
`Z' - e • U - X` of the mate with `X` vanishing on and above the diagonal, and `B` the greatest
offset `≤ w` where the first rows of `Z` and `Z'` differ, `BalancedOffsetExcluded` holds for the
actual private windows.  This is the single input of the balanced private stationarity: the
conclusion of the two-window pole birth. -/
def BalancedBandsExcluded {N : ℕ} (ω : MarkedInner) (D H : Diagram) (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) : Prop :=
  ∀ (Z Z' Ucor : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) CohField)
    (X : ℕ → Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) CohField) (e : ℕ → CohField),
    (∀ k, 0 < k → k < span D →
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width k =
          Z - e k • Ucor + X k ∧
        oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width k =
          Z' - e k • Ucor - X k) →
    (∀ j ≤ span D, ∀ x y : Fin (ω.width + 1), x ≤ y → X j x y = 0) →
    ∀ B (hB : B ≤ ω.width), (Z - Z') 0 ⟨B, by omega⟩ ≠ 0 →
      (∀ q (hq : q ≤ ω.width), B < q → (Z - Z') 0 ⟨q, by omega⟩ = 0) →
      BalancedOffsetExcluded
        (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
          (ω.width + 1 + j * ω.period.toNat) (ω.period.toNat - ω.width - 1)) (span D) B

/-- **Private stationarity from the marked bands of the mate, conditional on the exclusion at the
active span, for the given zero references.**  The marked bands of the mate at the interior pins
are `Z - e • U + X` and `Z' - e • U - X` with `X` vanishing on and above the diagonal.  The cap
gradient is then the first-row difference of the zero references, `grad q = (Z - Z')_{0,q}` for
`q ≤ w` and `0` beyond:
`connection_bias_of_bands` gives `c 1 q + c (M-1) q = 2 grad q`.  When that difference vanishes
identically the conclusion is unconditional; otherwise `B` is the greatest `q ≤ w` where it does
not, and the conclusion rests on `BalancedOffsetExcluded A M B`.  Intermediate form. -/
theorem ordinary_private_stationary_of_marked_bands_at {ω : MarkedInner} {D H : Diagram} {s t : ℤ}
    {N : ℕ} (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅) (hM : 2 ≤ span D)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (ω.compose D) = cellSchur H)
    (hNF : span (ω.compose D) = N + 1) (hNH : span H = N + 1)
    (Z Z' Ucor : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) CohField)
    (X : ℕ → Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) CohField) (e : ℕ → CohField) :
    let w := ω.width
    let p := ω.period.toNat
    let h := oneTailOriginalRead H hH hNH
    (∀ k, 0 < k → k < span D →
      oneTailBand (h false) p w k = Z - e k • Ucor + X k ∧
        oneTailBand (h true) p w k = Z' - e k • Ucor - X k) →
    (∀ j ≤ span D, ∀ x y : Fin (w + 1), x ≤ y → X j x y = 0) →
    (∀ B (hB : B ≤ ω.width), (Z - Z') 0 ⟨B, by omega⟩ ≠ 0 →
      (∀ q (hq : q ≤ ω.width), B < q → (Z - Z') 0 ⟨q, by omega⟩ = 0) →
      BalancedOffsetExcluded
        (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
          (ω.width + 1 + j * ω.period.toNat) (ω.period.toNat - ω.width - 1)) (span D) B) →
    OrdinaryPrivateStationary H p w := by
  intro w p h hband hup hex
  have hF := hω.1.isConnectedSkew_compose hD
  have hpZ := hω.1.period_toNat_cast
  have hwp : w < p := by
    have h' := hω.width_lt_period
    change (w : ℤ) < ω.period at h'
    omega
  obtain ⟨hg, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  obtain ⟨ch, chr⟩ := ordinary_ribbon_mate_grid_cuts hF hH hwhole hg hwp cf cfr
  have hN : N + 1 = span D * p + w := hNF.symm.trans hg
  have hfit : ∀ k, 0 < k → k < span D → k * p + (w + 1) ≤ N + 1 := by
    intro k hk hkM
    have := Nat.mul_le_mul_right p (show k + 1 ≤ span D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hcut : ∀ k, 0 < k → k < span D →
      HasPhysicalSquareCutBefore (h false).diagram (k * p + w + 1) ∧
        HasPhysicalSquareCutBefore (h true).diagram (k * p + w + 1) :=
    fun k hk hkM => ⟨ch.2 k hkM, chr.2 k hkM⟩
  have hbias := connection_bias_of_bands (p := p) (w := w) hM (h false) (h true) Z Z' Ucor X e
    hfit hcut hband hup
  let c := fun u q => noTailConnection (h false) (u * p) q 0 -
    noTailConnection (h true) (u * p) q 0
  let grad : ℕ → CohField := fun q => if hq : q ≤ w then (Z - Z') 0 ⟨q, by omega⟩ else 0
  have hBias : ∀ q, c 1 q + c (span D - 1) q = 2 * grad q := fun q => hbias q
  by_cases hall : ∀ q (hq : q ≤ w), (Z - Z') 0 ⟨q, by omega⟩ = 0
  · refine ordinary_private_stationary_of_constant_cap hω hp hph hD hI hM hH hwhole hNF hNH ?_
    intro q
    have : grad q = 0 := by
      by_cases hq : q ≤ w
      · simp only [grad, hq, ↓reduceDIte]; exact hall q hq
      · simp only [grad, hq, ↓reduceDIte]
    rw [hBias q, this, mul_zero]
  · classical
    let S := (Finset.range (w + 1)).filter fun q => ∃ hq : q ≤ w, (Z - Z') 0 ⟨q, by omega⟩ ≠ 0
    obtain ⟨q₀, hq₀, hq₀ne⟩ : ∃ q, ∃ hq : q ≤ w, (Z - Z') 0 ⟨q, by omega⟩ ≠ 0 := by
      by_contra h'
      apply hall
      intro q hq
      by_contra hne
      exact h' ⟨q, hq, hne⟩
    have hS : q₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq₀, hq₀ne⟩
    let B := S.max' ⟨_, hS⟩
    have hBS := Finset.max'_mem S ⟨_, hS⟩
    have hBf := Finset.mem_filter.mp hBS
    have hBr := hBf.1
    obtain ⟨hBw', hBne⟩ := hBf.2
    have hBle : B ≤ w := by have := Finset.mem_range.mp hBr; omega
    have hAbove' : ∀ q (hq : q ≤ w), B < q → (Z - Z') 0 ⟨q, by omega⟩ = 0 := by
      intro q hq hBq
      by_contra hne
      have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq, hne⟩
      have := Finset.le_max' S q hqS
      omega
    have hgradB : grad B ≠ 0 := by
      simp only [grad, hBle, ↓reduceDIte]
      exact hBne
    have hgradAbove : ∀ q, B < q → grad q = 0 := by
      intro q hBq
      by_cases hq : q ≤ w
      · simp only [grad, hq, ↓reduceDIte]; exact hAbove' q hq hBq
      · simp only [grad, hq, ↓reduceDIte]
    exact ordinary_private_stationary_of_exclusion hω hp hph hD hI hM hH hwhole hNF hNH grad B
      hBias hBle hgradB hgradAbove (hex B hBle hBne hAbove')



/-- **The exclusion for every marked band decomposition.**  Private stationarity from the marked
bands of the mate and `BalancedBandsExcluded`.  Intermediate form. -/
theorem ordinary_private_stationary_of_marked_bands {ω : MarkedInner} {D H : Diagram} {s t : ℤ}
    {N : ℕ} (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅) (hM : 2 ≤ span D)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (ω.compose D) = cellSchur H)
    (hNF : span (ω.compose D) = N + 1) (hNH : span H = N + 1)
    (Z Z' Ucor : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) CohField)
    (X : ℕ → Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) CohField) (e : ℕ → CohField) :
    let w := ω.width
    let p := ω.period.toNat
    let h := oneTailOriginalRead H hH hNH
    (∀ k, 0 < k → k < span D →
      oneTailBand (h false) p w k = Z - e k • Ucor + X k ∧
        oneTailBand (h true) p w k = Z' - e k • Ucor - X k) →
    (∀ j ≤ span D, ∀ x y : Fin (w + 1), x ≤ y → X j x y = 0) →
    BalancedBandsExcluded ω D H hH hNH →
    OrdinaryPrivateStationary H p w := by
  intro w p h hband hup hexc
  exact ordinary_private_stationary_of_marked_bands_at hω hp hph hD hI hM hH hwhole hNF hNH Z Z'
    Ucor X e hband hup (hexc Z Z' Ucor X e hband hup)

/-- **The exclusion at the active span, stated for a prescribed first-row gradient.**  `d` is the
first-row difference of the two zero references.  If `d` has a greatest nonzero index `B`, then no
adjacent private difference changes at offset `B` once none changes above it. -/
def BalancedGradientExcluded {N : ℕ} (ω : MarkedInner) (D H : Diagram) (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (d : Fin (ω.width + 1) → CohField) : Prop :=
  ∀ B (hB : B ≤ ω.width), d ⟨B, by omega⟩ ≠ 0 →
    (∀ q (hq : q ≤ ω.width), B < q → d ⟨q, by omega⟩ = 0) →
    BalancedOffsetExcluded
      (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
        (ω.width + 1 + j * ω.period.toNat) (ω.period.toNat - ω.width - 1)) (span D) B

/-- **Private stationarity from the marked bands, with the exclusion stated for the gradient.**
When the first row of `Z - Z'` is the prescribed `d`, the exclusion at the greatest nonzero index
of `d` is all that is needed.  Intermediate form. -/
theorem ordinary_private_stationary_of_marked_bands_gradient {ω : MarkedInner} {D H : Diagram}
    {s t : ℤ} {N : ℕ} (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅) (hM : 2 ≤ span D)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (ω.compose D) = cellSchur H)
    (hNF : span (ω.compose D) = N + 1) (hNH : span H = N + 1)
    (Z Z' Ucor : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) CohField)
    (X : ℕ → Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) CohField) (e : ℕ → CohField)
    (d : Fin (ω.width + 1) → CohField) (hd : ∀ q, (Z - Z') 0 q = d q) :
    let w := ω.width
    let p := ω.period.toNat
    let h := oneTailOriginalRead H hH hNH
    (∀ k, 0 < k → k < span D →
      oneTailBand (h false) p w k = Z - e k • Ucor + X k ∧
        oneTailBand (h true) p w k = Z' - e k • Ucor - X k) →
    (∀ j ≤ span D, ∀ x y : Fin (w + 1), x ≤ y → X j x y = 0) →
    BalancedGradientExcluded ω D H hH hNH d →
    OrdinaryPrivateStationary H p w := by
  intro w p h hband hup hex
  refine ordinary_private_stationary_of_marked_bands_at hω hp hph hD hI hM hH hwhole hNF hNH Z Z'
    Ucor X e hband hup (fun B hB hne hab => hex B hB ?_ ?_)
  · rw [← hd]; exact hne
  · intro q hq hBq
    rw [← hd]; exact hab q hq hBq

end FromBands

end SkewRestorationBash
