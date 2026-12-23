/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.UnitPositive

/-!
# Canonical blocks of a weak forest

For a weak forest read in decreasing order and a cut at `k`, the lowest block above the cut starts
at the greatest separation point below `k`, and is linked inside.  A block of more than one entry
is positive; a block of one entry is positive or a genuine unit, according as its row exceeds its
column or equals it.
-/

namespace SkewRestorationBash

open SkewRibbonPeriod SkewGluing

/-- The block `[p, k)` of a forest: separated above at `p` and below at `k`, and linked inside. -/
structure BlockAt {n : ℕ} (I C : Fin n → ℤ) (p k : ℕ) : Prop where
  lt : p < k
  le : k ≤ n
  sep_top : SeparatedAt I C p
  sep_bot : SeparatedAt I C k
  linked : ∀ j : ℕ, ∀ hj : j + 1 < n, p ≤ j → j + 1 < k → C ⟨j, by omega⟩ ≤ I ⟨j + 1, hj⟩

/-- The lowest block above a cut: its start is the greatest separation point below the cut. -/
theorem exists_block {n : ℕ} {I C : Fin n → ℤ} (hI : StrictAnti I) (hC : StrictAnti C)
    {k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (hsep : SeparatedAt I C k) : ∃ p, BlockAt I C p k := by
  classical
  have P0 : SeparatedAt I C 0 := fun i j hj _ => absurd hj (Nat.not_lt_zero _)
  have hp : SeparatedAt I C (Nat.findGreatest (fun p => SeparatedAt I C p) (k - 1)) :=
    Nat.findGreatest_spec (P := fun p => SeparatedAt I C p) (Nat.zero_le _) P0
  have hpk : Nat.findGreatest (fun p => SeparatedAt I C p) (k - 1) ≤ k - 1 :=
    Nat.findGreatest_le _
  refine ⟨Nat.findGreatest (fun p => SeparatedAt I C p) (k - 1), ⟨by omega, hkn, hp, hsep, ?_⟩⟩
  intro j hjn hpj hjk
  by_contra hcon
  have hlt : I ⟨j + 1, hjn⟩ < C ⟨j, by omega⟩ := not_le.mp hcon
  have hsepj : SeparatedAt I C (j + 1) := by
    intro i j' hj' hi
    have h1 : C ⟨j, by omega⟩ ≤ C j' := hC.antitone (Fin.mk_le_mk.mpr (by omega))
    have h2 : I i ≤ I ⟨j + 1, hjn⟩ := hI.antitone (Fin.mk_le_mk.mpr hi)
    omega
  have := Nat.le_findGreatest (P := fun p => SeparatedAt I C p) (by omega : j + 1 ≤ k - 1) hsepj
  omega

/-- A block of more than one entry is positive. -/
theorem BlockAt.strict_of_pos {n p b : ℕ} {I C : Fin n → ℤ} (hI : StrictAnti I)
    (hC : StrictAnti C) (hb : BlockAt I C p (p + (b + 1))) (hb0 : 0 < b) (j : ℕ) (hpj : p ≤ j)
    (hj : j < p + (b + 1)) : C ⟨j, by have := hb.le; omega⟩ < I ⟨j, by have := hb.le; omega⟩ := by
  have hn := hb.le
  by_cases hjb : j + 1 < p + (b + 1)
  · have := hb.linked j (by omega) hpj hjb
    have h2 : I ⟨j + 1, by omega⟩ < I ⟨j, by omega⟩ := hI (Fin.mk_lt_mk.mpr (by omega))
    omega
  · have hj' : j = p + b := by omega
    have := hb.linked (j - 1) (by omega) (by omega) (by omega)
    have h2 : C ⟨j, by omega⟩ < C ⟨j - 1, by omega⟩ := hC (Fin.mk_lt_mk.mpr (by omega))
    have h3 : (⟨j - 1 + 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ := Fin.ext (by simp; omega)
    rw [h3] at this
    omega

/-- A block with a positive row at each entry is a split of the forest. -/
theorem BlockAt.toSplit {p m b : ℕ} {I C : Fin (p + (m + (b + 1))) → ℤ} (hI : StrictAnti I)
    (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i) (hpos : ∀ j, 0 < C j)
    (hb : BlockAt I C p (p + (b + 1)))
    (hs : ∀ j : Fin (b + 1), C ⟨p + j, by have := j.isLt; omega⟩ <
      I ⟨p + j, by have := j.isLt; omega⟩) : Split I C where
  anti_I := hI
  anti_C := hC
  le := hle
  pos := hpos
  sep_top := hb.sep_top
  sep_bot := hb.sep_bot
  linked := fun j hj => hb.linked (p + j) (by omega) (by omega) (by omega)
  strict := hs

/-- A one-entry block with equal row and column is a unit split. -/
theorem BlockAt.toUSplit {p m : ℕ} {I C : Fin (p + (m + (0 + 1))) → ℤ} (hI : StrictAnti I)
    (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i) (hpos : ∀ j, 0 < C j)
    (hb : BlockAt I C p (p + 1)) (hu : I ⟨p, by omega⟩ = C ⟨p, by omega⟩) : USplit I C where
  anti_I := hI
  anti_C := hC
  le := hle
  pos := hpos
  sep_top := hb.sep_top
  sep_bot := hb.sep_bot
  unit := hu

end SkewRestorationBash
