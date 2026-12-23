-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/TailCaps.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/TailCaps.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/TailCaps.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.TailCompare

/-!
# The window caps of a profile

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): the
"complete windows" `g_{F,±}`, `g_{V,±}` as weak caps.

Below a square cut at `q - 1` the lower coframe of a profile is the lower coframe of the tail of
its proper lists, the entries with column below `q`, which is a weak cap of degree below `q`
(`winR`, `winR_facts`).  The upper coframe is the lower coframe of the reflected lists, so it has
the same window.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Polynomial Response SkewGluing SkewCoframeRigidity.CapRecognition

/-- The index of the first column below `q`. -/
noncomputable def cutIdx {n : ℕ} (C : Fin n → ℤ) (q : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin n => (q : ℤ) ≤ C j).card

theorem cutIdx_le {n : ℕ} (C : Fin n → ℤ) (q : ℕ) : cutIdx C q ≤ n := by
  unfold cutIdx
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := Finset.card_fin n

theorem cutIdx_iff {n : ℕ} {C : Fin n → ℤ} (hC : StrictAnti C) (q : ℕ) (j : Fin n) :
    C j < q ↔ cutIdx C q ≤ j := by
  unfold cutIdx
  constructor
  · intro h
    have : (Finset.univ.filter fun i : Fin n => (q : ℤ) ≤ C i) ⊆ Finset.Iio j := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_Iio]
      by_contra hij
      push Not at hij
      have := hC.antitone hij
      omega
    have h1 := Finset.card_le_card this
    rw [Fin.card_Iio] at h1
    exact h1
  · intro h
    by_contra hj
    push Not at hj
    have : Finset.Iic j ⊆ Finset.univ.filter fun i : Fin n => (q : ℤ) ≤ C i := by
      intro i hi
      simp only [Finset.mem_Iic] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hC.antitone hi
      omega
    have h1 := Finset.card_le_card this
    rw [Fin.card_Iic] at h1
    omega

/-- The lower coframe of the tail of the lists, from the first column below `q`. -/
noncomputable def winR {n : ℕ} (I C : Fin n → ℤ) (q : ℕ) : LamK[X] :=
  srcR (I ∘ tailIdx n (cutIdx C q) (cutIdx_le C q)) (C ∘ tailIdx n (cutIdx C q) (cutIdx_le C q))

/-- The lower window of a pair of lists. -/
theorem winR_facts {n q : ℕ} {I C : Fin n → ℤ} (hI : StrictAnti I) (hC : StrictAnti C)
    (hle : ∀ i, C i ≤ I i) (hpos : ∀ j, 0 < C j) (hq : 0 < q)
    (hsq : ∀ i, I i < q ↔ C i < q) :
    TruncEq q (srcR I C) (winR I C q) ∧ (winR I C q).natDegree < q ∧
      (winR I C q).coeff 0 = 1 := by
  have hcut := cutIdx_iff hC q
  have hsep : SeparatedAt I C (cutIdx C q) := by
    intro i j hj hi
    have h1 : ¬ C j < q := fun h => by have := (hcut j).1 h; omega
    have h2 : I i < q := (hsq i).2 ((hcut i).2 hi)
    omega
  obtain ⟨h1, h2⟩ := srcR_truncEq_tail hI hC hle hpos (cutIdx_le C q) hsep hq hcut
  refine ⟨h1, h2, ?_⟩
  refine srcR_coeff_zero (fun j => ?_)
  exact hpos _

/-- The window of a weak cap given by `winR`. -/
noncomputable def winCap {n q : ℕ} (I C : Fin n → ℤ) (hI : StrictAnti I) (hC : StrictAnti C)
    (hle : ∀ i, C i ≤ I i) (hpos : ∀ j, 0 < C j) : WeakCap (n - cutIdx C q) where
  X := I ∘ tailIdx n (cutIdx C q) (cutIdx_le C q)
  Y := C ∘ tailIdx n (cutIdx C q) (cutIdx_le C q)
  X_anti := hI.comp_strictMono (tailIdx_strictMono _)
  Y_anti := hC.comp_strictMono (tailIdx_strictMono _)
  Y_pos := fun j => hpos _
  Y_le := fun j => hle _

theorem srcR_winCap {n q : ℕ} (I C : Fin n → ℤ) (hI : StrictAnti I) (hC : StrictAnti C)
    (hle : ∀ i, C i ≤ I i) (hpos : ∀ j, 0 < C j) :
    srcR (winCap (q := q) I C hI hC hle hpos).X (winCap (q := q) I C hI hC hle hpos).Y =
      winR I C q := rfl

/-- The reflected lists, whose lower coframe is the upper coframe. -/
def reflI {n : ℕ} (C : Fin n → ℤ) (N : ℤ) : Fin n → ℤ := fun i => N - C (Fin.rev i)

/-- The reflected lists, whose lower coframe is the upper coframe. -/
def reflC {n : ℕ} (I : Fin n → ℤ) (N : ℤ) : Fin n → ℤ := fun j => N - I (Fin.rev j)

/-- The upper window of a pair of lists, as a lower window of the reflected lists. -/
noncomputable def winL {n : ℕ} (I C : Fin n → ℤ) (N : ℤ) (q : ℕ) : LamK[X] :=
  winR (reflI C N) (reflC I N) q

theorem reflI_anti {n : ℕ} {C : Fin n → ℤ} (hC : StrictAnti C) (N : ℤ) :
    StrictAnti (reflI C N) := by
  intro i j hij
  have : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.2 hij
  have := hC this
  unfold reflI
  omega

theorem reflC_anti {n : ℕ} {I : Fin n → ℤ} (hI : StrictAnti I) (N : ℤ) :
    StrictAnti (reflC I N) := by
  intro i j hij
  have : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.2 hij
  have := hI this
  unfold reflC
  omega

theorem refl_le {n : ℕ} {I C : Fin n → ℤ} (hle : ∀ i, C i ≤ I i) (N : ℤ) (i : Fin n) :
    reflC I N i ≤ reflI C N i := by
  have := hle (Fin.rev i)
  unfold reflC reflI
  omega

theorem refl_pos {n : ℕ} {I : Fin n → ℤ} {N : ℤ} (hIN : ∀ i, I i < N) (j : Fin n) :
    0 < reflC I N j := by
  have := hIN (Fin.rev j)
  unfold reflC
  omega

/-- **The upper window.** -/
theorem winL_facts {n q : ℕ} {I C : Fin n → ℤ} {N : ℤ} (hI : StrictAnti I) (hC : StrictAnti C)
    (hle : ∀ i, C i ≤ I i) (hIN : ∀ i, I i < N) (hq : 0 < q)
    (hsq : ∀ i, N - C i < q ↔ N - I i < q) :
    TruncEq q (srcL I C N) (winL I C N q) ∧ (winL I C N q).natDegree < q ∧
      (winL I C N q).coeff 0 = 1 := by
  rw [srcL_eq_srcR_rev]
  exact winR_facts (reflI_anti hC N) (reflC_anti hI N) (refl_le hle N) (refl_pos hIN) hq
    (fun i => hsq (Fin.rev i))

end SkewRibbonPeriod
