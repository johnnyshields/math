/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.OrdinaryAsymmetricPrivateGeometry

/-!
# The closed words of a composite on its cap, head and end windows

For a legal nonempty marked inner `ω` of period `p` and width `w` and a connected outer `D` of span
`M`, the closed words of `F = ω.compose D` at a position `k p + r`, `0 ≤ k < M`, `1 ≤ r < p`, away
from the variable residues equal the closed words of the inner at `r`.  At the end block they equal
those of the inner at `p + r`, and at a junction `k p`, `1 ≤ k ≤ M`, those of the inner at `p`.  The
cap window `[0, w]` and every head window `[k p, k p + w]` therefore carry the same words except at
the junction and at the variable residues, where the outer words `X_D(k)`, `Y_D(k)` are read by the
port table.

Sorry-free.
-/

namespace SkewRestorationClock

open SkewGluing SkewGluing.MarkedInner

/-- The inner position read by the composite at `k p + r`, `0 ≤ k < M`, `0 < r ≤ p`. -/
theorem natPos_block {p M k r : ℤ} (hp : 0 < p) (hk0 : 0 ≤ k) (hkM : k < M) (hr0 : 0 < r)
    (hrp : r ≤ p) : natPos p M (k * p + r) = r := by
  have h1 : 0 < k * p + r := by nlinarith
  have hdiv : (k * p + r - 1) / p = k := by
    have : k * p + r - 1 = (r - 1) + k * p := by ring
    rw [this, Int.add_mul_ediv_right _ _ hp.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega),
      zero_add]
  unfold natPos
  rw [if_neg (by omega), hdiv, min_eq_left (by omega)]
  ring

/-- The inner position read by the composite in the end block: `M p + r` reads `p + r`. -/
theorem natPos_end {p M r : ℤ} (hp : 0 < p) (hM : 0 < M) (hr0 : 0 < r) (hrp : r ≤ p) :
    natPos p M (M * p + r) = p + r := by
  have h1 : 0 < M * p + r := by nlinarith
  have hdiv : (M * p + r - 1) / p = M := by
    have : M * p + r - 1 = (r - 1) + M * p := by ring
    rw [this, Int.add_mul_ediv_right _ _ hp.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega),
      zero_add]
  unfold natPos
  rw [if_neg (by omega), hdiv, min_eq_right (by omega)]
  ring

/-- The inner position read by the composite at a junction `k p`, `1 ≤ k ≤ M`. -/
theorem natPos_junction {p M k : ℤ} (hp : 0 < p) (hk0 : 1 ≤ k) (hkM : k ≤ M) :
    natPos p M (k * p) = p := by
  have h1 : 0 < k * p := by nlinarith
  have hdiv : (k * p - 1) / p = k - 1 := by
    have : k * p - 1 = (p - 1) + (k - 1) * p := by ring
    rw [this, Int.add_mul_ediv_right _ _ hp.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega),
      zero_add]
  unfold natPos
  rw [if_neg (by omega), hdiv, min_eq_left (by omega)]
  ring

section Words

variable {ω : MarkedInner} {D : Diagram} {s t : ℤ}

private theorem period_cast (hω : ω.IsLegalNonempty) : ((ω.period.toNat : ℕ) : ℤ) = ω.period :=
  hω.1.period_toNat_cast

/-- **The words of a block away from the variable residues.**  At `k p + r`, `0 ≤ k < M`,
`1 ≤ r < p`, the closed words of the composite are those of the inner at `r`. -/
theorem compose_words_block (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) {k r : ℕ} (hk : k < span D) (hr0 : 1 ≤ r)
    (hrp : r < ω.period.toNat) :
    ((r : ℤ) ∉ holesB ω.case s t →
      Xw (ω.compose D) ((k * ω.period.toNat + r : ℕ) : ℤ) = Xw ω.E r) ∧
    ((r : ℤ) ∉ holesA ω.case s t →
      Yw (ω.compose D) ((k * ω.period.toNat + r : ℕ) : ℤ) = Yw ω.E r) := by
  have hpZ := period_cast hω
  have hP : 0 < ω.period := by omega
  have hs : (span (ω.compose D) : ℤ) = (span D : ℤ) * ω.period + ω.widthZ :=
    span_compose_Z hω.1 hD
  have hw : ω.widthZ < ω.period := hω.width_lt_period
  have hW : (0 : ℤ) ≤ ω.widthZ := by unfold MarkedInner.widthZ; positivity
  have hkz : (k : ℤ) < span D := by exact_mod_cast hk
  have hbd : (((k * ω.period.toNat + r : ℕ) : ℤ)) ≤ (span (ω.compose D) : ℤ) := by
    rw [hs]
    push_cast
    rw [hpZ]
    nlinarith
  have hpos : (0 : ℤ) ≤ (((k * ω.period.toNat + r : ℕ) : ℤ)) := by positivity
  obtain ⟨hx, hy⟩ := hω.1.compose_native (Or.inr ⟨hω.2, hph⟩) hp hD _ hpos hbd
  have hrz : (r : ℤ) < ω.period := by rw [← hpZ]; exact_mod_cast hrp
  have hrem : (((k * ω.period.toNat + r : ℕ) : ℤ)) % ω.period = r := by
    push_cast
    rw [hpZ, add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) hrz]
  have hread : natPos ω.period (span D) (((k * ω.period.toNat + r : ℕ) : ℤ)) = r := by
    push_cast
    rw [hpZ]
    exact natPos_block hP (by positivity) hkz (by exact_mod_cast hr0) hrz.le
  rw [hrem, hread] at hx hy
  exact ⟨hx, hy⟩

/-- **The words of the end block away from the variable residues.**  At `M p + r`,
`1 ≤ r ≤ w`, the closed words of the composite are those of the inner at `p + r`. -/
theorem compose_words_end (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) {r : ℕ} (hr0 : 1 ≤ r) (hrw : r ≤ ω.width) :
    ((r : ℤ) ∉ holesB ω.case s t →
      Xw (ω.compose D) ((span D * ω.period.toNat + r : ℕ) : ℤ) = Xw ω.E (ω.period + r)) ∧
    ((r : ℤ) ∉ holesA ω.case s t →
      Yw (ω.compose D) ((span D * ω.period.toNat + r : ℕ) : ℤ) = Yw ω.E (ω.period + r)) := by
  have hpZ := period_cast hω
  have hP : 0 < ω.period := by omega
  have hs : (span (ω.compose D) : ℤ) = (span D : ℤ) * ω.period + ω.widthZ :=
    span_compose_Z hω.1 hD
  have hw : ω.widthZ < ω.period := hω.width_lt_period
  have hwr : (r : ℤ) ≤ ω.widthZ := by
    have : (r : ℤ) ≤ (ω.width : ℤ) := by exact_mod_cast hrw
    exact this
  have hMpos : 0 < (span D : ℤ) := by exact_mod_cast span_pos hD
  have hbd : (((span D * ω.period.toNat + r : ℕ) : ℤ)) ≤ (span (ω.compose D) : ℤ) := by
    rw [hs]; push_cast; rw [hpZ]; omega
  have hpos : (0 : ℤ) ≤ (((span D * ω.period.toNat + r : ℕ) : ℤ)) := by positivity
  obtain ⟨hx, hy⟩ := hω.1.compose_native (Or.inr ⟨hω.2, hph⟩) hp hD _ hpos hbd
  have hrz : (r : ℤ) < ω.period := by omega
  have hrem : (((span D * ω.period.toNat + r : ℕ) : ℤ)) % ω.period = r := by
    push_cast
    rw [hpZ, add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) hrz]
  have hread : natPos ω.period (span D) (((span D * ω.period.toNat + r : ℕ) : ℤ)) =
      ω.period + r := by
    push_cast
    rw [hpZ]
    exact natPos_end hP hMpos (by exact_mod_cast hr0) hrz.le
  rw [hrem, hread] at hx hy
  exact ⟨hx, hy⟩

/-- **The words at a junction.**  At `k p`, `1 ≤ k ≤ M`, the closed words of the composite are
those of the inner at `p` unless the residue zero is variable. -/
theorem compose_words_junction (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases s t) (hD : IsConnectedSkew D) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ span D) :
    ((0 : ℤ) ∉ holesB ω.case s t →
      Xw (ω.compose D) ((k * ω.period.toNat : ℕ) : ℤ) = Xw ω.E ω.period) ∧
    ((0 : ℤ) ∉ holesA ω.case s t →
      Yw (ω.compose D) ((k * ω.period.toNat : ℕ) : ℤ) = Yw ω.E ω.period) := by
  have hpZ := period_cast hω
  have hP : 0 < ω.period := by omega
  have hs : (span (ω.compose D) : ℤ) = (span D : ℤ) * ω.period + ω.widthZ :=
    span_compose_Z hω.1 hD
  have hW : (0 : ℤ) ≤ ω.widthZ := by unfold MarkedInner.widthZ; positivity
  have hkz : (k : ℤ) ≤ span D := by exact_mod_cast hk
  have hbd : (((k * ω.period.toNat : ℕ) : ℤ)) ≤ (span (ω.compose D) : ℤ) := by
    rw [hs]; push_cast; rw [hpZ]; nlinarith
  have hpos : (0 : ℤ) ≤ (((k * ω.period.toNat : ℕ) : ℤ)) := by positivity
  obtain ⟨hx, hy⟩ := hω.1.compose_native (Or.inr ⟨hω.2, hph⟩) hp hD _ hpos hbd
  have hrem : (((k * ω.period.toNat : ℕ) : ℤ)) % ω.period = 0 := by
    push_cast; rw [hpZ]; exact Int.mul_emod_left _ _
  have hread : natPos ω.period (span D) (((k * ω.period.toNat : ℕ) : ℤ)) = ω.period := by
    push_cast
    rw [hpZ]
    exact natPos_junction hP (by exact_mod_cast hk1) hkz
  rw [hrem, hread] at hx hy
  exact ⟨hx, hy⟩

/-- **A head window carries the words of the cap window away from the variable residues.** -/
theorem compose_head_words_eq_cap (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases s t) (hD : IsConnectedSkew D) {k r : ℕ} (hk : k < span D) (hr0 : 1 ≤ r)
    (hrp : r < ω.period.toNat) :
    ((r : ℤ) ∉ holesB ω.case s t →
      Xw (ω.compose D) ((k * ω.period.toNat + r : ℕ) : ℤ) = Xw (ω.compose D) (r : ℤ)) ∧
    ((r : ℤ) ∉ holesA ω.case s t →
      Yw (ω.compose D) ((k * ω.period.toNat + r : ℕ) : ℤ) = Yw (ω.compose D) (r : ℤ)) := by
  have hD0 : 0 < span D := by have := span_pos hD; omega
  have h0 := compose_words_block hω hp hph hD (k := 0) hD0 hr0 hrp
  have h1 := compose_words_block hω hp hph hD hk hr0 hrp
  simp only [zero_mul, zero_add] at h0
  exact ⟨fun h => (h1.1 h).trans (h0.1 h).symm, fun h => (h1.2 h).trans (h0.2 h).symm⟩

end Words

end SkewRestorationClock
