/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CoreA.SignLift
import SkewExistenceAyb.Components.HallPairing

/-!
# The first insertion: an instance with a nonzero list

The erasure is the row of three cells and the signed list is `(+1, -1)` on its two neutral
positions; `D` and `F` are the two ribbons of three cells with two rows.  Every hypothesis of
`eq:sign-opposite` and `eq:sign-direct` holds, and the motion is nonzero.
-/

namespace SkewExistenceAyb

open Finset Matrix SkewGluing Components
open PowerSeries (coeff)

namespace SignInstance

/-- The row of three cells. -/
def E : Diagram := ribbonDiagram 3 ∅
/-- The installation of the positive part. -/
def D : Diagram := ribbonDiagram 3 {1}
/-- The installation of the negative part. -/
def F : Diagram := ribbonDiagram 3 {2}

/-- The neutral positions. -/
def S : Finset (Fin 4) := {1, 2}

/-- The signed list. -/
def Z (j : Fin 4) : ℤ := if j = 1 then 1 else -1

private theorem connected (T : Finset ℕ) (hs : IsSkew (ribbonDiagram 3 T))
    (adj : ∀ i : Fin 2, CellAdj (ribbonPos (n := 3) T i.castSucc) (ribbonPos T i.succ) ∧
      CellAdj (ribbonPos (n := 3) T i.succ) (ribbonPos T i.castSucc)) :
    IsConnectedSkew (ribbonDiagram 3 T) := by
  refine ⟨hs, ⟨⟨ribbonPos (n := 3) T 0, mem_image_of_mem _ (mem_univ _)⟩, ?_⟩⟩
  set R := fun a b => a ∈ ribbonDiagram 3 T ∧ b ∈ ribbonDiagram 3 T ∧ CellAdj a b with hR
  have m : ∀ i, ribbonPos (n := 3) T i ∈ ribbonDiagram 3 T := fun i =>
    mem_image_of_mem _ (mem_univ _)
  have both : ∀ i : Fin 3,
      Relation.ReflTransGen R (ribbonPos (n := 3) T 0) (ribbonPos (n := 3) T i) ∧
      Relation.ReflTransGen R (ribbonPos (n := 3) T i) (ribbonPos (n := 3) T 0) := by
    intro i
    induction i using Fin.induction with
    | zero => exact ⟨.refl, .refl⟩
    | succ i ih => exact ⟨ih.1.tail ⟨m _, m _, (adj i).1⟩, .head ⟨m _, m _, (adj i).2⟩ ih.2⟩
  intro x hx y hy
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  obtain ⟨j, -, rfl⟩ := mem_image.1 hy
  exact (both i).2.trans (both j).1

theorem hE : IsConnectedSkew E := connected _ (by decide) (by unfold CellAdj; decide)
theorem hD : IsConnectedSkew D := connected _ (by decide) (by unfold CellAdj; decide)
theorem hF : IsConnectedSkew F := connected _ (by decide) (by unfold CellAdj; decide)

theorem spanE : span E = 3 := by decide
theorem spanD : span D = 3 := by decide
theorem spanF : span F = 3 := by decide
theorem XE : boundaryX E = {3} := by decide
theorem YE : boundaryY E = {0} := by decide
theorem XD : boundaryX D = {1, 3} := by decide
theorem YD : boundaryY D = {0, 1} := by decide
theorem XF : boundaryX F = {2, 3} := by decide
theorem YF : boundaryY F = {0, 2} := by decide

theorem hAB : Disjoint (boundaryY E) (boundaryX E) := by
  rw [XE, YE]
  decide

theorem hSm (j : Fin (3 + 1)) : j ∈ S ↔ j.val ∉ boundaryY E ∧ j.val ∉ boundaryX E := by
  rw [XE, YE]
  revert j
  decide

theorem hZ : ∀ j ∈ S, Z j = 0 ∨ Z j = 1 ∨ Z j = -1 := by decide

/-- The supports of the two installations. -/
theorem supports : (∀ k, k ∈ boundaryX D ↔ k ∈ boundaryX E ∨ ∃ j ∈ S, Z j = 1 ∧ j.val = k)
    ∧ (∀ k, k ∈ boundaryY D ↔ k ∈ boundaryY E ∨ ∃ j ∈ S, Z j = 1 ∧ j.val = k)
    ∧ (∀ k, k ∈ boundaryX F ↔ k ∈ boundaryX E ∨ ∃ j ∈ S, Z j = -1 ∧ j.val = k)
    ∧ (∀ k, k ∈ boundaryY F ↔ k ∈ boundaryY E ∨ ∃ j ∈ S, Z j = -1 ∧ j.val = k) := by
  rw [XD, YD, XF, YF, XE, YE]
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩ <;>
    simp [S, Z, or_comm, eq_comm]

private theorem uS_E : uS hE = 1 := by
  ext1 k
  rw [coeff_uS, PowerSeries.coeff_one]
  split_ifs with h
  · rw [h, uA_zero]
  · refine (isInput_uA hE).support k fun hk => h ?_
    rwa [YE, mem_singleton] at hk

private theorem c_eq : reflectedRatio hE = 1 := by
  have h : uS (isConnectedSkew_rotate hE) = 1 := by
    ext1 k
    rw [coeff_uS, PowerSeries.coeff_one]
    split_ifs with h
    · rw [h, uA_zero]
    · refine (isInput_uA _).support k fun hk => h ?_
      rw [mem_boundaryY_rotate hE, spanE, XE, mem_singleton] at hk
      omega
  have := reflectedRatio_mul hE
  rwa [uS_E, mul_one, h] at this

private theorem strict (k : ℕ) (hk : k < 3) : coeff k (strictHead hE 3) = hK k := by
  rw [coeff_strictHead, ite_eq_left hk, vA, heat, sum_eq_single 0]
  · rw [uA_zero, mul_one, Nat.sub_zero]
  · intro j _ hj
    rw [(isInput_uA hE).support j (fun h => hj (by rwa [YE, mem_singleton] at h)), mul_zero]
  · exact fun h => absurd (mem_range.2 (Nat.succ_pos k)) h

/-- **`eq:first-insertion` holds with a nonzero list.** -/
theorem firstInsertion : FirstInsertion hE 3 S fun s => (Z s.1 : ℚ) := by
  have sig : ∀ k, 0 < k → k < 3 → coeff k (signal hE 3) = hK k := by
    intro k h0 h3
    rw [signal, map_sub, strict k h3, uS_E, PowerSeries.coeff_one, ite_eq_right h0.ne', sub_zero]
  have board : ∀ j : Fin (3 + 1),
      (antiBoard 3 (reflectedRatio hE) *ᵥ fun i => coeff i.val (signal hE 3)) j
        = coeff (3 - j.val) (signal hE 3) := by
    intro j
    rw [antiBoard_mulVec_series, c_eq, one_mul]
  unfold FirstInsertion
  simp only [board]
  rw [sum_coe_sort S fun j => algebraMap ℚ HField (Z j : ℚ) * coeff j.val (signal hE 3)
    * coeff (3 - j.val) (signal hE 3)]
  rw [S, sum_pair (by decide)]
  have z1 : Z 1 = 1 := by decide
  have z2 : Z 2 = -1 := by decide
  have v1 : (1 : Fin (3 + 1)).val = 1 := rfl
  have v2 : (2 : Fin (3 + 1)).val = 2 := rfl
  rw [z1, z2, v1, v2, show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl,
    sig 1 one_pos (by omega), sig 2 two_pos (by omega)]
  push_cast
  ring

/-- `eq:sign-opposite` on the instance. -/
theorem opposite : cellSchur D = cellSchur F :=
  (sign_opposite_of_firstInsertion hE hD hF spanE (by omega) spanD spanF hAB
    (univ.filter fun j : Fin (3 + 1) => j.val ∈ boundaryY E) S (fun j => by simp) hSm Z hZ
    supports.1 supports.2.1 supports.2.2.1 supports.2.2.2 firstInsertion).1

/-- `eq:sign-direct` on the instance, with a nonzero motion. -/
theorem direct : ∃ x : PowerSeries HField, IsMotion hE 3 (signAt S Z) x ∧ coeff 1 x ≠ 0
    ∧ coeff 1 (uS hF * (uS hD)⁻¹) ≠ 0 := by
  obtain ⟨x, hx, lower, -⟩ := sign_direct hE hD hF spanE spanD spanF hAB hSm Z hZ
    supports.1 supports.2.1 supports.2.2.1 supports.2.2.2 (by omega) firstInsertion
  have h1 : coeff 1 x ≠ 0 := by
    have h := hx.first 1 (by omega) (by rw [YE]; decide)
    have z1 : signAt S Z 1 = 1 := by decide
    rw [uS_E, mul_one, coeff_signDiag, strict 1 (by omega), z1, Int.cast_one, one_mul] at h
    rw [h, hK, Ne, map_eq_zero_iff _ (IsFractionRing.injective Lambda HField), hPos,
      dite_eq_left one_pos]
    exact MvPolynomial.X_ne_zero _
  exact ⟨x, hx, h1, lower 1 (by omega) h1⟩

end SignInstance

end SkewExistenceAyb
