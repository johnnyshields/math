/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PlacedPrimeStart

/-!
# A square cut separates the interior blocks of a profile

A square cut before `L` of a profile splits the proper flag indices at one threshold: the indices
whose row and column are below `L` form a final segment.  At a threshold strictly between the two
ends it is an interior cut of the profile, so no interior block has indices on both sides.  A block
with one index in a window between two square cuts lies wholly in that window, and the start of a
selected block is the least column of its block.

Sorry-free.
-/

namespace SkewRestorationBash

open CornerGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- **The threshold of a square cut.**  The proper indices whose column lies below `L` are exactly
those from a threshold `k₀` on, and so are those whose row lies below `L`. -/
theorem cut_threshold {n : ℕ} (P : CornerGluing.Profile n) (L : ℤ)
    (h : ∀ k : Fin n, P.xi k.succ < L ↔ P.zeta k.castSucc < L) :
    ∃ k₀ : ℕ, k₀ ≤ n ∧ (∀ k : Fin n, P.zeta k.castSucc < L ↔ k₀ ≤ k.val) ∧
      ∀ k : Fin n, P.xi k.succ < L ↔ k₀ ≤ k.val := by
  classical
  have hmono : ∀ a b : Fin n, a ≤ b → P.zeta a.castSucc < L → P.zeta b.castSucc < L := by
    intro a b hab ha
    rcases hab.lt_or_eq with hlt | rfl
    · exact (P.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.mpr hlt)).trans ha
    · exact ha
  by_cases hex : ∃ k : Fin n, P.zeta k.castSucc < L
  · have hex' : ∃ m : ℕ, ∃ hm : m < n, P.zeta (⟨m, hm⟩ : Fin n).castSucc < L := by
      obtain ⟨k, hk⟩ := hex
      exact ⟨k.val, k.isLt, hk⟩
    let k₀ := Nat.find hex'
    have hk₀ := Nat.find_spec hex'
    have hk₀n : k₀ < n := hk₀.1
    have key : ∀ k : Fin n, P.zeta k.castSucc < L ↔ k₀ ≤ k.val := by
      intro k
      constructor
      · intro hk
        exact Nat.find_min' hex' ⟨k.isLt, hk⟩
      · intro hk
        exact hmono ⟨k₀, hk₀n⟩ k hk hk₀.2
    exact ⟨k₀, hk₀n.le, key, fun k => (h k).trans (key k)⟩
  · push Not at hex
    refine ⟨n, le_rfl, fun k => ?_, fun k => ?_⟩
    · exact ⟨fun hk => absurd hk (not_lt.mpr (hex k)), fun hk => absurd k.isLt (not_lt.mpr hk)⟩
    · exact ⟨fun hk => absurd ((h k).mp hk) (not_lt.mpr (hex k)),
        fun hk => absurd k.isLt (not_lt.mpr hk)⟩

/-- A threshold strictly inside the index range is an interior cut of the profile. -/
theorem cut_threshold_mem_interiorCuts {n : ℕ} (P : CornerGluing.Profile n) (L : ℤ) {k₀ : ℕ}
    (hz : ∀ k : Fin n, P.zeta k.castSucc < L ↔ k₀ ≤ k.val)
    (hx : ∀ k : Fin n, P.xi k.succ < L ↔ k₀ ≤ k.val) (h0 : 0 < k₀) (hn : k₀ < n) :
    (⟨k₀, hn⟩ : Fin n) ∈ interiorCuts P := by
  classical
  unfold interiorCuts
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, h0, ?_⟩
  have h1 : P.xi (⟨k₀, hn⟩ : Fin n).succ < L := (hx ⟨k₀, hn⟩).mpr le_rfl
  have h2 : ¬ P.zeta (previousIndex (⟨k₀, hn⟩ : Fin n)).castSucc < L := by
    rw [hz]
    change ¬ k₀ ≤ k₀ - 1
    omega
  exact lt_of_lt_of_le h1 (not_lt.mp h2)

/-- **A square cut is a block boundary.**  Two indices in one interior block lie on the same side
of every square cut of the profile. -/
theorem same_block_same_side {n : ℕ} (P : CornerGluing.Profile n) (L : ℤ)
    (h : ∀ k : Fin n, P.xi k.succ < L ↔ P.zeta k.castSucc < L) {i j : Fin n}
    (hij : interiorBlock P i = interiorBlock P j) :
    P.zeta i.castSucc < L ↔ P.zeta j.castSucc < L := by
  obtain ⟨k₀, hk₀, hz, hx⟩ := cut_threshold P L h
  rw [hz, hz]
  by_contra hne
  -- one index below the threshold, the other at or above it
  have hcut : 0 < k₀ ∧ k₀ < n := by
    constructor
    · by_contra h0
      have h0' : k₀ = 0 := by omega
      exact hne ⟨fun _ => by omega, fun _ => by omega⟩
    · by_contra hn
      have hn' : n ≤ k₀ := by omega
      exact hne (by constructor <;> intro hh <;> have := i.isLt <;> have := j.isLt <;> omega)
  have hmem := cut_threshold_mem_interiorCuts P L hz hx hcut.1 hcut.2
  rcases le_or_gt k₀ i.val with hi | hi
  · have hj : j.val < k₀ := by
      by_contra hj; exact hne ⟨fun _ => by omega, fun _ => hi⟩
    have := interiorBlock_lt_of_cut P hmem (j := j) (i := i) (Fin.lt_def.mpr hj) hi
    omega
  · have hj : k₀ ≤ j.val := by
      by_contra hj; exact hne ⟨fun hh => by omega, fun hh => by omega⟩
    have := interiorBlock_lt_of_cut P hmem (j := i) (i := j) (Fin.lt_def.mpr hi) hj
    omega

/-- **A block lies wholly in a window between two square cuts.**  If one index of a block has its
column in `[L₁, L₂)`, then every index of the block has. -/
theorem block_column_window {n : ℕ} (P : CornerGluing.Profile n) {L₁ L₂ : ℤ}
    (h₁ : ∀ k : Fin n, P.xi k.succ < L₁ ↔ P.zeta k.castSucc < L₁)
    (h₂ : ∀ k : Fin n, P.xi k.succ < L₂ ↔ P.zeta k.castSucc < L₂) {i j : Fin n}
    (hij : interiorBlock P i = interiorBlock P j)
    (hi : L₁ ≤ P.zeta i.castSucc ∧ P.zeta i.castSucc < L₂) :
    L₁ ≤ P.zeta j.castSucc ∧ P.zeta j.castSucc < L₂ := by
  have e₁ := same_block_same_side P L₁ h₁ hij
  have e₂ := same_block_same_side P L₂ h₂ hij
  exact ⟨not_lt.mp (fun hh => (not_lt.mpr hi.1) (e₁.mpr hh)), e₂.mp hi.2⟩

/-- Every start of the native birth list is the least column of a selected interior block. -/
theorem mem_selectedNativeBirthStarts_iff {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D} {n : ℕ} (P : CornerGluing.Profile n) (a : ℤ) :
    a ∈ selectedNativeBirthStarts (hD := hD) P ↔
      ∃ b : OriginalSelectedBlocks (hD := hD) P,
        P.zeta (interiorBlockLast P b.val.val).castSucc = a := by
  classical
  unfold selectedNativeBirthStarts
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨originalSelectedEnumeration (hD := hD) P i.rev, hi⟩
  · rintro ⟨b, hb⟩
    refine ⟨((originalSelectedEnumeration (hD := hD) P).symm b).rev, ?_⟩
    change P.zeta (interiorBlockLast P (originalSelectedEnumeration (hD := hD) P
      ((originalSelectedEnumeration (hD := hD) P).symm b).rev.rev).val.val).castSucc = a
    rw [Fin.rev_rev, (originalSelectedEnumeration (hD := hD) P).apply_symm_apply]
    exact hb

end SkewRestorationBash
