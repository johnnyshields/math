/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Departures.Installed

/-!
# Common colors

The closing sentence of `lem:sign-installations`: the first inclusion of `eq:sign-direct` holds
for any two coequal installations `E + C₁`, `E + C₂` on one erasure, with `Z = 1_{C₁} - 1_{C₂}`,
whether or not the two color lists have positions in common.
-/

namespace SkewExistenceAyb.Closeout

open Finset SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

variable {E : Diagram} {N : ℕ} {S : Finset (Fin (N + 1))}

/-- The difference of two color lists at a position. -/
def installedDifference (C1 C2 : Finset ℕ) (k : ℕ) : ℤ :=
  (if k ∈ C1 then 1 else 0) - (if k ∈ C2 then 1 else 0)

/-- **`lem:sign-installations`, common colors.**  If the installations `E + C₁` and `E + C₂` are
coequal, their color difference `Z` satisfies `eq:first-insertion`, and
`supp v_Z ⊆ supp (U_F / U_D - 1)` with `D = E + C₁`, `F = E + C₂`. -/
theorem sign_direct_installed_common (hE : IsConnectedSkew E) (hNE : span E = N) (hN0 : 0 < N)
    (hAB : Disjoint (boundaryY E) (boundaryX E))
    (hSm : ∀ j, j ∈ S ↔ j.val ∉ boundaryY E ∧ j.val ∉ boundaryX E)
    {C1 C2 : Finset ℕ} (n1 : Neutral E C1) (n2 : Neutral E C2)
    (hco : cellSchur (installed E C1) = cellSchur (installed E C2)) :
    ∃ (hD : IsConnectedSkew (installed E C1)) (hF : IsConnectedSkew (installed E C2)),
      FirstInsertion hE N S (fun s => (installedDifference C1 C2 s.1.val : ℚ)) ∧
      ∃ x : PowerSeries HField,
        IsMotion hE N (signAt S fun j => installedDifference C1 C2 j.val) x ∧
        ∀ m ≤ N, coeff m x ≠ 0 → coeff m (uS hF * (uS hD)⁻¹) ≠ 0 := by
  have mem : ∀ (C : Finset ℕ), Neutral E C → ∀ k,
      k ∈ C ↔ ∃ s : S, s.1.val ∈ C ∧ s.1.val = k := by
    refine fun C hC k => ⟨fun h => ?_, fun ⟨s, h, e⟩ => e ▸ h⟩
    obtain ⟨hle, hn⟩ := hC k h
    exact ⟨⟨⟨k, Nat.lt_succ_of_le (hNE ▸ hle)⟩, (hSm _).2 hn⟩, h, rfl⟩
  have e : colorDifference (S := S) (fun s => s.1.val ∈ C1) (fun s => s.1.val ∈ C2)
      = fun j => if j ∈ S then installedDifference C1 C2 j.val else 0 := by
    funext j
    by_cases h : j ∈ S <;> simp [colorDifference, installedDifference, h]
  have e' : signAt S (colorDifference (S := S) (fun s => s.1.val ∈ C1) (fun s => s.1.val ∈ C2))
      = signAt S fun j => installedDifference C1 C2 j.val := by
    funext k
    rw [e]
    unfold signAt
    split_ifs with h1 h2
    exacts [ite_eq_left h2, rfl, rfl]
  refine ⟨isConnectedSkew_installed hE n1, isConnectedSkew_installed hE n2, ?_⟩
  have h := sign_direct_common_colors hE (isConnectedSkew_installed hE n1)
    (isConnectedSkew_installed hE n2) hNE ((span_installed hE n1).trans hNE)
    ((span_installed hE n2).trans hNE) hAB hSm hN0 (fun s => s.1.val ∈ C1)
    (fun s => s.1.val ∈ C2)
    (fun k => (mem_boundaryX_installed hE n1 k).trans (or_congr_right (mem C1 n1 k)))
    (fun k => (mem_boundaryY_installed hE n1 k).trans (or_congr_right (mem C1 n1 k)))
    (fun k => (mem_boundaryX_installed hE n2 k).trans (or_congr_right (mem C2 n2 k)))
    (fun k => (mem_boundaryY_installed hE n2 k).trans (or_congr_right (mem C2 n2 k))) hco
  rw [e', e] at h
  have e'' : (fun s : S => ((if s.1 ∈ S then installedDifference C1 C2 s.1.val else 0 : ℤ) : ℚ))
      = fun s : S => (installedDifference C1 C2 s.1.val : ℚ) := by
    funext s
    rw [ite_eq_left s.2]
  rw [e''] at h
  exact h

end SkewExistenceAyb.Closeout
