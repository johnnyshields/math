/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewAreaInduction.NativeFlagIntervals

/-!
# Physical fixed flags of the directional module

Away from the grid the first window gives every compulsory row and every
allowed column of a native composition. At a variable port the true initial
outer words forbid an initial variable row and require the corresponding
initial column. This uses all four literal port polarities, including EMPTY.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

private theorem natPos_eq_residue_before_full_end {f m x : ℤ} (hf : 0 < f)
    (hx : 0 ≤ x) (hxM : x < m * f) (hxR : 0 < x % f) : natPos f m x = x % f := by
  have hq : 0 ≤ x / f := Int.ediv_nonneg hx hf.le
  have hqM : x / f < m := (Int.ediv_lt_iff_lt_mul hf).mpr hxM
  have hr : x % f < f := Int.emod_lt_of_pos _ hf
  have hxEq : x % f + x / f * f = x := by
    rw [mul_comm (x / f) f]
    exact Int.emod_add_mul_ediv x f
  have hm : x / f + (m - x / f) = m := by omega
  have hshift := natPos_suffix_of_pos (a := x / f) (b := m - x / f) hf hq hxR
  rw [hm, hxEq] at hshift
  have hv : (x % f - 1) / f = 0 := by
    apply ediv_eq_of_bounds hf <;> simp <;> omega
  rw [hshift, natPos, ite_eq_right (not_le.mpr hxR), hv,
    min_eq_left (by omega : (0 : ℤ) ≤ m - x / f - 1), mul_zero, sub_zero]

private theorem initial_native_port_polarity {ω : MarkedInner} (hω : ω.IsLegal)
    {s t : ℤ} (hph : ω.HasPhases s t) {A : Diagram} (hA : IsConnectedSkew A) :
    (∀ x ∈ holesB ω.case s t, Xw (ω.compose A) x = 0) ∧
    (∀ x ∈ holesA ω.case s t, Yw (ω.compose A) x = 1) := by
  have hz := hω.compose_ports hph hA 0 le_rfl (by positivity)
  cases hc : ω.case
  · simp only [portDecode, hc, zero_mul, zero_add, Xw_zero, Yw_zero, Prod.mk.injEq] at hz
    simpa only [hc, holesB, holesA, Finset.mem_singleton, forall_eq] using hz
  · simp only [portDecode, hc, zero_mul, zero_add, Xw_zero, Yw_zero, Prod.mk.injEq] at hz
    have hx : Xw (ω.compose A) t = 0 := by omega
    have hy : Yw (ω.compose A) s = 1 := by omega
    simpa only [hc, holesB, holesA, Finset.mem_singleton, forall_eq] using And.intro hx hy
  · simp only [portDecode, hc, zero_mul, zero_add, Xw_zero, Yw_zero, Prod.mk.injEq] at hz
    have ht : Xw (ω.compose A) t = 0 := by omega
    constructor
    · intro x hx
      simp only [hc, holesB, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · first | exact hz.1 | exact ht
      · first | exact hz.1 | exact ht
    · simp [hc, holesA]
  · simp only [portDecode, hc, zero_mul, zero_add, Xw_zero, Yw_zero, Prod.mk.injEq] at hz
    have hs : Yw (ω.compose A) s = 1 := by omega
    constructor
    · simp [hc, holesB]
    · intro x hx
      simp only [hc, holesA, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · first | exact hz.2 | exact hs
      · first | exact hz.2 | exact hs

/-- The actual complete native fixed rows and positive-residue column support.
The initial word may be read on any actual reference chart with the same full
mark. At the grid no column exclusion or row equation is asserted. -/
theorem periodic_native_fixed_flags {ω : MarkedInner} (hω : ω.IsLegal)
    {s t : ℤ} (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period)
    {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    {x : ℤ} (hx : 0 ≤ x) (hxM : x < (span A : ℤ) * ω.period)
    (hr : 0 < x % ω.period) :
    (Xw (ω.compose B) (x % ω.period) = 1 → Xw (ω.compose A) x = 1) ∧
      (Yw (ω.compose A) x = 1 → Yw (ω.compose B) (x % ω.period) = 1) := by
  let r := x % ω.period
  have hPeriod := hω.period_pos
  have hR : r < ω.period := Int.emod_lt_of_pos _ hPeriod
  have hw : 0 ≤ ω.widthZ := Int.natCast_nonneg _
  have hSA := MarkedInner.span_compose_Z hω hA
  have hSB := MarkedInner.span_compose_Z hω hB
  have hBmul := mul_le_mul_of_nonneg_right (span_pos hB) hPeriod.le
  rw [one_mul] at hBmul
  have hxA : x ≤ (span (ω.compose A) : ℤ) := by omega
  have hrB : r ≤ (span (ω.compose B) : ℤ) := by omega
  obtain ⟨hXA, hYA⟩ := hω.compose_native hph hp hA x hx hxA
  obtain ⟨hXB, hYB⟩ := hω.compose_native hph hp hB r hr.le hrB
  have hnA : natPos ω.period (span A) x = r := natPos_eq_residue_before_full_end hPeriod hx hxM hr
  have hnB : natPos ω.period (span B) r = r := by
    have e := natPos_eq_residue_before_full_end (m := (span B : ℤ)) hPeriod hr.le
      (hR.trans_le hBmul) (by rwa [Int.emod_eq_of_lt hr.le hR])
    simpa only [Int.emod_eq_of_lt hr.le hR] using e
  rw [hnA] at hXA hYA
  rw [hnB, Int.emod_eq_of_lt hr.le hR] at hXB hYB
  obtain ⟨hRowPort, hColPort⟩ := initial_native_port_polarity hω hph hB
  constructor
  · intro hX
    have h : r ∉ holesB ω.case s t := fun he => zero_ne_one ((hRowPort r he).symm.trans hX)
    exact (hXA h).trans ((hXB h).symm.trans hX)
  · intro hY
    by_cases h : r ∈ holesA ω.case s t
    · exact hColPort r h
    · exact (hYB h).trans ((hYA h).symm.trans hY)

end SkewRestorationBash
