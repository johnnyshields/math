-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Geometry/Propagation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Geometry/Propagation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Geometry/Propagation.lean (dependency closure of the cell admission)
import SkewGluing.Coding.Reversal
import SkewRibbonPeriod.Geometry.Arithmetic

/-!
# The periodic-core property of a diagram

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`, `lem:propagation`).

`HasT S D v` is the property `𝒯(D, v)` of a connected diagram `S` of span `N = L D + v`,
`0 ≤ v < D`: both full boundary words are `D`-periodic on the open middle `v < k < L D`, and the
diagonals `v + j D` and `(j + 1) D - 1` are singletons for `0 ≤ j < L`.  `hasT_rotate` is the
rotation clause of `lem:propagation`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- The diagonal of index `k` (content `minContent S + k`) is a singleton. -/
def IsSingletonAt (S : Diagram) (k : ℤ) : Prop :=
  diagLo S (minContent S + k) = diagHi S (minContent S + k)

/-- The property `𝒯(D, v)` of `lem:propagation`. -/
def HasT (S : Diagram) (D v : ℕ) : Prop :=
  IsConnectedSkew S ∧ v < D ∧ span S = (span S / D) * D + v ∧
    (∀ k : ℕ, v < k → k + D < (span S / D) * D →
      wordA S ((k + D : ℕ) : ℤ) = wordA S k ∧ wordB S ((k + D : ℕ) : ℤ) = wordB S k) ∧
    ∀ j : ℕ, j < span S / D →
      IsSingletonAt S ((v + j * D : ℕ) : ℤ) ∧ IsSingletonAt S ((((j + 1) * D - 1 : ℕ)) : ℤ)

theorem isSingletonAt_rotate {S : Diagram} (hS : IsConnectedSkew S) {k : ℤ} (_hk : k < span S) :
    IsSingletonAt (rotate S) k ↔ IsSingletonAt S ((span S : ℤ) - 1 - k) := by
  have hne := hS.2.1
  have hsp := span_eq_of_isConnectedSkew hS
  unfold IsSingletonAt
  rw [minContent_rotate hne]
  have e : -maxContent S + k = -(minContent S + ((span S : ℤ) - 1 - k)) := by omega
  rw [e, diagLo_rotate, show -(minContent S + ((span S : ℤ) - 1 - k)) =
    -(minContent S + ((span S : ℤ) - 1 - k)) from rfl, diagHi_rotate, neg_neg]
  constructor <;> intro h <;> omega

/-- **`lem:propagation`, rotation clause.**  `𝒯(D, v)` is invariant under rotation. -/
theorem hasT_rotate {S : Diagram} {D v : ℕ} (h : HasT S D v) : HasT (rotate S) D v := by
  obtain ⟨hS, hvD, hN, hper, hsing⟩ := h
  have hspan : span (rotate S) = span S := span_rotate
  have hD : 0 < D := by omega
  refine ⟨isConnectedSkew_rotate hS, hvD, by rw [hspan]; exact hN, ?_, ?_⟩
  · intro k hk1 hk2
    rw [hspan] at hk2
    set L := span S / D with hL
    have hk' := hper (L * D + v - k - D) (by omega) (by omega)
    have e1 : ((L * D + v - k - D + D : ℕ) : ℤ) = (span S : ℤ) - k := by
      have : L * D + v - k - D + D = span S - k := by omega
      rw [this]; omega
    have e2 : ((L * D + v - k - D : ℕ) : ℤ) = (span S : ℤ) - ((k + D : ℕ) : ℤ) := by
      push_cast; omega
    rw [e1, e2] at hk'
    rw [wordA_rotate hS, wordA_rotate hS, wordB_rotate hS, wordB_rotate hS]
    constructor
    · have := hk'.2; push_cast at this ⊢; linarith
    · have := hk'.1; push_cast at this ⊢; linarith
  · intro j hj
    rw [hspan] at hj
    set L := span S / D with hL
    have hLD : L * D ≤ span S := by omega
    have hjD : (j + 1) * D ≤ L * D := Nat.mul_le_mul_right _ hj
    have hpos : 0 < (j + 1) * D := Nat.mul_pos (by omega) hD
    have hj' : L - 1 - j < L := by omega
    obtain ⟨s1, s2⟩ := hsing (L - 1 - j) hj'
    have hlt1 : ((v + j * D : ℕ) : ℤ) < span (rotate S) := by rw [hspan]; push_cast; nlinarith
    have hlt2 : ((((j + 1) * D - 1 : ℕ)) : ℤ) < span (rotate S) := by
      rw [hspan]; push_cast [Nat.cast_sub (by omega : 1 ≤ (j + 1) * D)]; nlinarith
    constructor
    · rw [isSingletonAt_rotate hS (by rw [← hspan] at *; exact hlt1)]
      have : (span S : ℤ) - 1 - ((v + j * D : ℕ) : ℤ) = (((L - 1 - j + 1) * D - 1 : ℕ) : ℤ) := by
        have : (L - 1 - j + 1) * D = L * D - j * D := by
          rw [show L - 1 - j + 1 = L - j by omega, Nat.sub_mul]
        rw [this, Nat.cast_sub (by omega)]
        push_cast [Nat.cast_sub (by nlinarith : j * D ≤ L * D)]
        omega
      rw [this]; exact s2
    · rw [isSingletonAt_rotate hS (by rw [← hspan] at *; exact hlt2)]
      have : (span S : ℤ) - 1 - (((j + 1) * D - 1 : ℕ) : ℤ) = ((v + (L - 1 - j) * D : ℕ) : ℤ) := by
        have : (L - 1 - j) * D = L * D - (j + 1) * D := by
          rw [show L - 1 - j = L - (j + 1) by omega, Nat.sub_mul]
        rw [this]
        push_cast [Nat.cast_sub (by omega : 1 ≤ (j + 1) * D),
          Nat.cast_sub hjD]
        omega
      rw [this]; exact s1

/-- **`lem:propagation`, grouping clause.**  `𝒯(D, v)` implies `𝒯(h D, N mod h D)`. -/
theorem hasT_group {S : Diagram} {D v h : ℕ} (hT : HasT S D v) (hh : 0 < h) :
    HasT S (h * D) (span S % (h * D)) := by
  obtain ⟨hS, hvD, hN, hper, hsing⟩ := hT
  have hD : 0 < D := by omega
  have hv : v = span S % D := by
    have := Nat.div_add_mod (span S) D
    have h2 := Nat.mod_lt (span S) hD
    nlinarith [Nat.div_add_mod (span S) D, Nat.mod_lt (span S) hD,
      Nat.mod_eq_of_lt hvD]
  have hP : Periodic D v (span S) (fun k : ℕ => wordA S (k : ℤ)) (fun k : ℕ => wordB S (k : ℤ))
      (fun k : ℕ => IsSingletonAt S (k : ℤ)) := by
    refine ⟨fun k hk1 hk2 => hper k hk1 hk2, fun j hj => hsing j hj⟩
  have hG := hP.group hD hh hv
  have hmod : span S % (h * D) < h * D := Nat.mod_lt _ (Nat.mul_pos hh hD)
  exact ⟨hS, hmod, (Nat.div_add_mod' (span S) (h * D)).symm, hG.1, hG.2⟩

/-! ### Antitransposition -/

theorem diagLo_antitranspose {S : Diagram} {k : ℤ} (hk : k ∈ contents S) :
    diagLo (antitranspose S) k = -diagHi S k - k := by
  apply diagLo_eq_of
  · rw [mem_antitranspose]
    have := diagHi_mem hk
    convert this using 2 <;> ring
  · intro i hi
    rw [mem_antitranspose] at hi
    have := le_diagHi (D := S) (k := k) (i := -(i + k)) (j := -i) (by
      convert hi using 2) (by ring)
    omega

theorem diagHi_antitranspose {S : Diagram} {k : ℤ} (hk : k ∈ contents S) :
    diagHi (antitranspose S) k = -diagLo S k - k := by
  have hk' : k ∈ contents (antitranspose S) := by rw [contents_antitranspose]; exact hk
  have := diagLo_antitranspose (S := antitranspose S) (k := k) hk'
  rw [antitranspose_antitranspose] at this
  omega

theorem wordA_antitranspose {S : Diagram} (hS : IsConnectedSkew S) {k : ℤ} (h1 : 1 ≤ k)
    (h2 : k < span S) : wordA (antitranspose S) k = 1 - wordB S k := by
  have hne := hS.2.1
  have hsp := span_eq_of_isConnectedSkew hS
  have hc : ∀ {j : ℤ}, j ∈ contents S ↔ minContent S ≤ j ∧ j ≤ maxContent S :=
    fun {j} => (isConnectedSkew_iff_diagonal.mp hS).mem_contents_iff (k := j)
  have hm : minContent (antitranspose S) = minContent S := by
    unfold minContent; rw [contents_antitranspose]
  unfold wordA wordB bitA bitB
  rw [hm, diagLo_antitranspose (hc.mpr ⟨by omega, by omega⟩),
    diagLo_antitranspose (hc.mpr ⟨by omega, by omega⟩)]
  ring

theorem wordB_antitranspose {S : Diagram} (hS : IsConnectedSkew S) {k : ℤ} (h1 : 1 ≤ k)
    (h2 : k < span S) : wordB (antitranspose S) k = 1 - wordA S k := by
  have hne := hS.2.1
  have hsp := span_eq_of_isConnectedSkew hS
  have hc : ∀ {j : ℤ}, j ∈ contents S ↔ minContent S ≤ j ∧ j ≤ maxContent S :=
    fun {j} => (isConnectedSkew_iff_diagonal.mp hS).mem_contents_iff (k := j)
  have hm : minContent (antitranspose S) = minContent S := by
    unfold minContent; rw [contents_antitranspose]
  unfold wordA wordB bitA bitB
  rw [hm, diagHi_antitranspose (hc.mpr ⟨by omega, by omega⟩),
    diagHi_antitranspose (hc.mpr ⟨by omega, by omega⟩)]
  ring

theorem isSingletonAt_antitranspose {S : Diagram} (hS : IsConnectedSkew S) {k : ℤ} (h1 : 0 ≤ k)
    (h2 : k < span S) : IsSingletonAt (antitranspose S) k ↔ IsSingletonAt S k := by
  have hne := hS.2.1
  have hsp := span_eq_of_isConnectedSkew hS
  have hc : ∀ {j : ℤ}, j ∈ contents S ↔ minContent S ≤ j ∧ j ≤ maxContent S :=
    fun {j} => (isConnectedSkew_iff_diagonal.mp hS).mem_contents_iff (k := j)
  have hm : minContent (antitranspose S) = minContent S := by
    unfold minContent; rw [contents_antitranspose]
  unfold IsSingletonAt
  have hk : minContent S + k ∈ contents S := hc.mpr ⟨by omega, by omega⟩
  rw [hm, diagLo_antitranspose hk, diagHi_antitranspose hk]
  omega

/-- **`lem:propagation`, antitransposition clause.**  `𝒯(D, v)` is invariant under
antitransposition. -/
theorem hasT_antitranspose {S : Diagram} {D v : ℕ} (h : HasT S D v) :
    HasT (antitranspose S) D v := by
  obtain ⟨hS, hvD, hN, hper, hsing⟩ := h
  have hspan : span (antitranspose S) = span S := span_antitranspose
  have hD : 0 < D := by omega
  refine ⟨isConnectedSkew_antitranspose hS, hvD, by rw [hspan]; exact hN, ?_, ?_⟩
  · intro k hk1 hk2
    rw [hspan] at hk2
    have hk := hper k hk1 hk2
    have hL : (span S / D) * D ≤ span S := by omega
    have a1 : (1 : ℤ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have a2 : (k : ℤ) < span S := by exact_mod_cast (by omega : k < span S)
    have b1 : (1 : ℤ) ≤ ((k + D : ℕ) : ℤ) := by exact_mod_cast (by omega : 1 ≤ k + D)
    have b2 : ((k + D : ℕ) : ℤ) < span S := by exact_mod_cast (by omega : k + D < span S)
    rw [wordA_antitranspose hS a1 a2, wordA_antitranspose hS b1 b2,
      wordB_antitranspose hS a1 a2, wordB_antitranspose hS b1 b2, hk.1, hk.2]
    exact ⟨rfl, rfl⟩
  · intro j hj
    rw [hspan] at hj
    obtain ⟨s1, s2⟩ := hsing j hj
    have hjD : (j + 1) * D ≤ (span S / D) * D := Nat.mul_le_mul_right _ hj
    have hL : (span S / D) * D ≤ span S := by omega
    have hpos : 0 < (j + 1) * D := Nat.mul_pos (by omega) hD
    have c1 : v + j * D < span S := by nlinarith
    have c2 : (j + 1) * D - 1 < span S := by omega
    exact ⟨(isSingletonAt_antitranspose hS (by positivity)
      (by exact_mod_cast c1)).mpr s1, (isSingletonAt_antitranspose hS (by positivity)
      (by exact_mod_cast c2)).mpr s2⟩

end SkewRibbonPeriod
