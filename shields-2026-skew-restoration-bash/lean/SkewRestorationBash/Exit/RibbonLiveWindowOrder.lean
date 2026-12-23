/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-!
# Strictness and adjacent overlap of sorted paired flags without a cut

For sorted paired flag lists `c i ≤ r i`, a pair with `c i = r i`, or a gap `c j > r (j-1)`,
produces a square cut at some position `L` with `0 < L ≤ w`.  Hence the absence of every interior
cut gives strict pairs and adjacent overlap, the two conditions of a connected beta diagram.
-/

namespace SkewRestorationBash

/-- A square cut of paired position lists at `L`: both flags of every pair are below `L`, or
neither is. -/
def PairCut {k : ℕ} (r c : Fin k → ℕ) (L : ℕ) : Prop := ∀ i, r i < L ↔ c i < L

variable {k w : ℕ} {r c : Fin k → ℕ}

/-- A unit pair `c j = r j` gives a cut at `c j` or at `c j + 1`. -/
theorem pairCut_of_unit (hr : StrictMono r) (hc : StrictMono c) (hle : ∀ i, c i ≤ r i)
    (hw : ∀ i, r i ≤ w) (hw0 : 0 < w) (j : Fin k) (hj : c j = r j) :
    ∃ L, 0 < L ∧ L ≤ w ∧ PairCut r c L := by
  by_cases hx : 0 < c j
  · refine ⟨c j, hx, hj ▸ hw j, fun i => ?_⟩
    rcases lt_trichotomy i j with h | h | h
    · have h1 := hr h
      have h2 := hc h
      exact ⟨fun _ => by omega, fun _ => by omega⟩
    · subst h; exact ⟨fun h => by omega, fun h => by omega⟩
    · have h1 := hc h
      have h2 := hle i
      exact ⟨fun _ => by omega, fun _ => by omega⟩
  · have h0 : c j = 0 := by omega
    refine ⟨1, one_pos, hw0, fun i => ?_⟩
    rcases lt_trichotomy i j with h | h | h
    · have h1 := hc h
      omega
    · subst h; omega
    · have h1 := hc h
      have h2 := hle i
      exact ⟨fun _ => by omega, fun _ => by omega⟩

/-- A gap `c j > r (j-1)` gives a cut at `c j`. -/
theorem pairCut_of_gap (hr : StrictMono r) (hc : StrictMono c) (hle : ∀ i, c i ≤ r i)
    (hw : ∀ i, r i ≤ w) (j i₀ : Fin k) (hij : i₀.val + 1 = j.val) (hgap : r i₀ < c j) :
    ∃ L, 0 < L ∧ L ≤ w ∧ PairCut r c L := by
  refine ⟨c j, by omega, (hle j).trans (hw j), fun i => ?_⟩
  by_cases h : i.val ≤ i₀.val
  · have h1 : r i ≤ r i₀ := hr.monotone (Fin.le_def.mpr h)
    have h2 : c i < c j := hc (by rw [Fin.lt_def]; omega)
    exact ⟨fun _ => h2, fun _ => by omega⟩
  · have h1 : c j ≤ c i := hc.monotone (Fin.le_def.mpr (by omega))
    have h2 := hle i
    exact ⟨fun h => by omega, fun h => by omega⟩

/-- With no interior cut, the pairs are strict and adjacent pairs overlap. -/
theorem strict_overlap_of_no_cut (hr : StrictMono r) (hc : StrictMono c)
    (hle : ∀ i, c i ≤ r i) (hw : ∀ i, r i ≤ w) (hw0 : 0 < w)
    (hno : ∀ L, 0 < L → L ≤ w → ¬ PairCut r c L) :
    (∀ j, c j < r j) ∧ (∀ i₀ j : Fin k, i₀.val + 1 = j.val → c j ≤ r i₀) := by
  refine ⟨fun j => ?_, fun i₀ j hij => ?_⟩
  · refine lt_of_le_of_ne (hle j) fun h => ?_
    obtain ⟨L, h0, h1, hcut⟩ := pairCut_of_unit hr hc hle hw hw0 j h
    exact hno L h0 h1 hcut
  · by_contra hgap
    obtain ⟨L, h0, h1, hcut⟩ := pairCut_of_gap hr hc hle hw j i₀ hij (not_le.mp hgap)
    exact hno L h0 h1 hcut

/-- Co-monotone injective position lists admit a common increasing enumeration. -/
theorem exists_sorted' {s : Type*} [Fintype s] {k : ℕ} (hk : Fintype.card s = k)
    (r c : s → ℕ) (hr : Function.Injective r)
    (hmono : ∀ i j, r i < r j ↔ c i < c j) :
    ∃ σ : Fin k ≃ s, StrictMono (fun j => r (σ j)) ∧ StrictMono (fun j => c (σ j)) := by
  classical
  letI : LinearOrder s := LinearOrder.lift' r hr
  let σ : Fin k ≃o s := Fintype.orderIsoFinOfCardEq s hk
  refine ⟨σ.toEquiv, ?_, ?_⟩
  · intro a b hab
    have : σ a < σ b := σ.strictMono hab
    exact this
  · intro a b hab
    have : σ a < σ b := σ.strictMono hab
    exact (hmono _ _).mp this

/-- Co-monotone injective position lists admit a common increasing enumeration. -/
theorem exists_sorted {s : Type*} [Fintype s] (r c : s → ℕ) (hr : Function.Injective r)
    (hmono : ∀ i j, r i < r j ↔ c i < c j) :
    ∃ σ : Fin (Fintype.card s) ≃ s,
      StrictMono (fun j => r (σ j)) ∧ StrictMono (fun j => c (σ j)) :=
  exists_sorted' rfl r c hr hmono

end SkewRestorationBash
