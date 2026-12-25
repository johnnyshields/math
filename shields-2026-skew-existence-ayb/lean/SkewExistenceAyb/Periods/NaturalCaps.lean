/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.LagMarker.Tests
import SkewExistenceAyb.LagMarker.Witness
import SkewExistenceAyb.Boundary.NativeSupport

/-!
# The natural heads: `eq:real-caps` and the first and last slabs

The part of `subsec:natural-references` and of the proof of `lem:narrow-reference` which follows
from the lag row.  With the lag `D`, the last input of row `D` at `m = D + ρ < 2D` and the second
test of `eq:lag-prices` through `b - 1`, the two end pieces `P`, `Z` are coequal with
`U_Z / U_P = 1 (mod z^b)`; they carry the same words below `b`; hence on the positions
`ρ < k < b` each of `F`, `G` carries the same labels as at `N - m + k`; and either `P` and `Z`
differ by a translation or their forward lag is at least `b`.
-/

namespace SkewExistenceAyb

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Layers SkewExistenceAyb.LagMarker
open PowerSeries (coeff)

/-- Connected diagrams of span `m` whose inputs agree below `b ≤ m` carry the same words
below `b`. -/
theorem words_eq_of_uA_eq_below {P Z : Diagram} (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z)
    {m b : ℕ} (sP : span P = m) (sZ : span Z = m) (hb : b ≤ m)
    (h : ∀ j < b, uA hP j = uA hZ j) :
    ∀ k < b, wordX P k = wordX Z k ∧ wordY P k = wordY Z k := by
  intro k hk
  have cP := closedWord_wordX_wordY hP
  have cZ := closedWord_wordX_wordY hZ
  rw [sP] at cP
  rw [sZ] at cZ
  have kP : k < span P := by omega
  have kZ : k < span Z := by omega
  have hv : vA hP k = vA hZ k := by
    unfold vA heat
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [h j (by omega)]
  have bits : ∀ {a c : ℤ}, a = 0 ∨ a = 1 → c = 0 ∨ c = 1 → (a = 1 ↔ c = 1) → a = c := by
    intro a c ha hc hac
    rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> simp at hac ⊢
  have hX : k ∈ boundaryX P ↔ k ∈ boundaryX Z := by
    rw [← vA_eq_zero_iff hP kP, ← vA_eq_zero_iff hZ kZ, hv]
  have hY : k ∈ boundaryY P ↔ k ∈ boundaryY Z := by
    rw [← uA_ne_zero_iff hP, ← uA_ne_zero_iff hZ, h k hk]
  have km : k ≤ m := by omega
  constructor
  · simp only [boundaryX, Finset.mem_filter, Finset.mem_range, sP, sZ] at hX
    exact bits (cP.binary_le km).1 (cZ.binary_le km).1
      (by simpa [Nat.lt_succ_of_le km] using hX)
  · simp only [boundaryY, Finset.mem_filter, Finset.mem_range, sP, sZ] at hY
    exact bits (cP.binary_le km).2 (cZ.binary_le km).2
      (by simpa [Nat.lt_succ_of_le km] using hY)

/-- **The natural heads.**  `eq:real-caps` from the lag row, with its consequences for the words.
Here `ρ = m - D`, `[X]_{D, m-j}` is `ent h.xM D (N - m + j)`, and `test` is the second test of
`eq:lag-prices`. -/
theorem natural_caps {F G : Diagram} {N D m b : ℕ} (h : Coequal F G N) (hD : 0 < D)
    (hDm : D ≤ m) (h2 : m < 2 * D) (low : ∀ i < D, uA h.left i = uA h.right i)
    (ne : uA h.left D ≠ uA h.right D)
    (visible : ∀ i j, D < i → i ≤ m → i ≤ j → j ≤ N → ent h.xM i (N - j) = 0)
    (input : ent h.xM D (N - m) ≠ 0) (last : ∀ a < N - m, ent h.xM D a = 0)
    (hbD : b ≤ D) (test : ∀ j, 0 < j → j < b → ent h.xM D (N - m + j) = 0) :
    ∃ (P Z : Diagram) (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z),
      span P = m ∧ span Z = m ∧ cellSchur P = cellSchur Z ∧
      (∀ j, j < b → coeff j (uS hZ * (uS hP)⁻¹) = coeff j (1 : PowerSeries HField)) ∧
      (∀ k, k < b → wordX P k = wordX Z k ∧ wordY P k = wordY Z k) ∧
      (∀ k, m - D < k → k < b →
        (wordX F k = wordX F (N - m + k) ∧ wordY F k = wordY F (N - m + k)) ∧
        (wordX G k = wordX G (N - m + k) ∧ wordY G k = wordY G (N - m + k))) ∧
      ((∃ v, Z = SkewGluing.translate v P) ∨
        ∃ τ, b ≤ τ ∧ uA hP τ ≠ uA hZ τ ∧ ∀ j < τ, uA hP j = uA hZ j) := by
  have E := endData h hD hDm h2 low ne visible input last
  obtain ⟨P, Zs, C⟩ := cap_input_words h E.room E.lag E.heads E.turned
  obtain ⟨coeq, α, α0, -, sval, -, amp⟩ := cap_input C
  have eq_c : D + (m - D) = m := by omega
  have hZ : IsConnectedSkew (rotate Zs) := isConnectedSkew_rotate C.right
  have sP : span P = m := C.capF.span_P.trans eq_c
  have sZs : span Zs = m := C.capFs.span_P.trans eq_c
  have sZ : span (rotate Zs) = m := span_rotate.trans sZs
  obtain ⟨-, row⟩ := amp (by rw [eq_c]; exact last)
  rw [eq_c] at row
  have mN : m < N := by
    have := C.capF.span_F
    rw [h.span_left] at this
    omega
  -- the ratio is one below `z^b`
  have α_eq : α = ent h.xM D (N - m) := by
    have := row 0 hD
    rw [Nat.add_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_inv, uS, uS, PowerSeries.constantCoeff_mk,
      PowerSeries.constantCoeff_mk, uA_zero, uA_zero, inv_one, mul_one, mul_one] at this
    exact this.symm
  have ratio : ∀ j, j < b → coeff j (uS hZ * (uS C.left)⁻¹)
      = coeff j (1 : PowerSeries HField) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | j0
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv,
        uS, uS, PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero, uA_zero,
        inv_one, mul_one, map_one]
    have := row j (by omega)
    rw [test j j0 hj] at this
    rw [PowerSeries.coeff_one, ite_eq_right (by omega)]
    exact (mul_eq_zero.1 this.symm).resolve_left α0
  have agree : ∀ j < b, uA C.left j = uA hZ j := by
    have dv : (PowerSeries.X : PowerSeries HField) ^ b ∣ uS hZ - uS C.left := by
      have e : uS hZ - uS C.left = (uS hZ * (uS C.left)⁻¹ - 1) * uS C.left := by
        rw [sub_mul, one_mul, mul_assoc,
          PowerSeries.inv_mul_cancel _ (constantCoeff_uS C.left), mul_one]
      rw [e]
      refine Dvd.dvd.mul_right (PowerSeries.X_pow_dvd_iff.mpr fun k hk => ?_) _
      rw [map_sub, ratio k hk, sub_self]
    intro j hj
    have := PowerSeries.X_pow_dvd_iff.mp dv j hj
    rw [map_sub, sub_eq_zero, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at this
    exact this.symm
  have words := words_eq_of_uA_eq_below C.left hZ sP sZ (by omega) agree
  refine ⟨P, rotate Zs, C.left, hZ, sP, sZ, coeq.schur, ratio, words, fun k hk hkb => ?_, ?_⟩
  · have PF := C.capF.agree k (by omega)
    have PG := C.capG.agree k (by omega)
    have far : ∀ (A : Diagram) (hA : IsConnectedSkew A), span A = N →
        Cap (rotate A) Zs D (m - D) →
        wordX (rotate Zs) k = wordX A (N - m + k) ∧
          wordY (rotate Zs) k = wordY A (N - m + k) := by
      intro A hA sA cap
      have ag := cap.agree (m - k) (by omega)
      have kZ : k ≤ span Zs := by omega
      have kA : m - k ≤ span A := by omega
      rw [wordX_rotate C.right kZ, wordY_rotate C.right kZ, sZs, ag.1, ag.2,
        wordX_rotate hA kA, wordY_rotate hA kA, sA, show N - (m - k) = N - m + k by omega]
      exact ⟨rfl, rfl⟩
    have fF := far F h.left h.span_left C.capFs
    have fG := far G h.right h.span_right C.capGs
    have w := words k hkb
    exact ⟨⟨by rw [← PF.1, w.1, fF.1], by rw [← PF.2, w.2, fF.2]⟩,
      ⟨by rw [← PG.1, w.1, fG.1], by rw [← PG.2, w.2, fG.2]⟩⟩
  · by_cases hu : uA C.left = uA hZ
    · exact Or.inl (eq_translate_of_uA_eq C.left hZ (sP.trans sZ.symm) hu)
    refine Or.inr ?_
    classical
    have ex : ∃ τ, uA C.left τ ≠ uA hZ τ := Function.ne_iff.1 hu
    refine ⟨Nat.find ex, ?_, Nat.find_spec ex, fun j hj => not_not.1 (Nat.find_min ex hj)⟩
    by_contra c
    exact Nat.find_spec ex (agree _ (by omega))

/-- The hypotheses of `natural_caps` hold on a coequal pair of span `7` with `D = b = 2`,
`m = 3`. -/
example : ∃ (F : Diagram) (h : Coequal F (SkewGluing.rotate F) 7),
    (∀ i < 2, uA h.left i = uA h.right i) ∧ uA h.left 2 ≠ uA h.right 2 ∧
    (∀ i j, 2 < i → i ≤ 3 → i ≤ j → j ≤ 7 → ent h.xM i (7 - j) = 0) ∧
    ent h.xM 2 (7 - 3) ≠ 0 ∧ (∀ a < 7 - 3, ent h.xM 2 a = 0) ∧
    ∀ j, 0 < j → j < 2 → ent h.xM 2 (7 - 3 + j) = 0 := by
  obtain ⟨F, h, low, ne, -, visible, input, last, -, transverse⟩ := LagMarker.Witness.data
  have x0 : PowerSeries.constantCoeff (PowerSeries.X : PowerSeries HField) = 0 :=
    PowerSeries.constantCoeff_X
  have x1 : coeff 1 (PowerSeries.X : PowerSeries HField) = 1 := PowerSeries.coeff_one_X
  have flat : ∀ t, 2 ≤ t → coeff t (PowerSeries.X : PowerSeries HField) = 0 := fun t ht => by
    rw [PowerSeries.coeff_X, ite_eq_right (by omega)]
  refine ⟨F, h, low, ne, visible, input, last, fun j j0 j2 => ?_⟩
  obtain rfl : j = 1 := by omega
  have t := transverse 1 one_pos le_rfl
  rwa [Coefficient.transverse_entry h (D := 2) (m := 2 + 1) (by omega) (by omega) one_pos low last
    x0 x1 (fun t a _ => flat t a), flat 2 le_rfl, mul_zero, zero_mul, add_zero] at t

end SkewExistenceAyb
