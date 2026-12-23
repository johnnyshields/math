-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastLettersZ.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastLettersZ.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastLettersZ.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsLastAlg

/-!
# Letters with a prescribed normalized series, with integer phases

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the paragraph "A cyclic translation with delay at
most two", in the integer-phase conventions of the enumerations of the elimination.

* `exists_letters_Z`: `exists_letters` for integer-valued phases, with the pivot of the
  annihilator discharged from the Cramer determinant at the phase zero.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix Finset

section LettersZ

variable {K : Type*} [Field K] {q : ℕ}

theorem exists_letters_Z {r : ℤ} (hr0 : 0 < r) (h : ℤ → K) (hneg : ∀ m, m < 0 → h m = 0)
    (bph cph : Fin q → ℤ) (hb0 : ∀ i, 0 ≤ bph i) (hc0 : ∀ i, 0 ≤ cph i) (v : ℕ) (t0 s0 : ℤ)
    (ht0 : 0 ≤ t0) (hts : t0 < s0) (hbr : ∀ i, bph i < r) (hcr : ∀ i, cph i < r)
    (hvr : (v : ℤ) < r) (hs0 : s0 < r)
    (hD : (constBlock h bph cph).det ≠ 0)
    (hGA : ∀ β' : ℤ, 0 ≤ β' → β' < r →
      coeff 0 (elimSchur h r bph cph (v : ℤ) t0 s0 β' 0 0 1) ≠ 0 ∧
      coeff 0 (elimSchur h r bph cph (v : ℤ) t0 s0 β' 0 0 0) ≠ 0)
    (hci : Function.Injective cph) (hcne : ∀ j, cph j ≠ t0 ∧ cph j ≠ s0)
    (hpiv : t0 = 0 ∨ ∃ j0, cph j0 = 0 ∧
      (Matrix.of fun (i k : Fin q ⊕ Unit) =>
        h (Sum.elim bph (fun _ => (v : ℤ)) i -
          Sum.elim (fun j => if j = j0 then t0 else cph j) (fun _ => s0) k)).det ≠ 0)
    {β : ℤ} (hβ0 : 0 ≤ β) (hβ : β < r) (hβB : (∀ i, bph i ≠ β) ∧ (v : ℤ) ≠ β) :
    ∃ Fs : ℤ → K⟦X⟧, ∀ (Tst : K⟦X⟧) (_ : coeff 0 Tst = 1) (Z : K⟦X⟧),
      ∃ h' : ℤ → K, (∀ m, m < 0 → h' m = 0) ∧ (∀ j : ℤ, j < r → h' j = h j) ∧
        (∀ β' : ℤ, 0 ≤ β' → β' < r → ∀ d : ℕ,
          constMat (elimSchur h' r bph cph (v : ℤ) t0 s0 β' d) =
            constMat (elimSchur h r bph cph (v : ℤ) t0 s0 β' d)) ∧
        (∀ β' : ℤ, 0 ≤ β' → β' < r → ∀ d : ℕ,
          tOf (elimSchur h' r bph cph (v : ℤ) t0 s0 β' d) = Tst) ∧
        (∀ β' : ℤ, 0 ≤ β' → β' < r → ∀ d M y : ℕ,
          residual (elimSchur h' r bph cph (v : ℤ) t0 s0 β' d) M y =
            coeff (M - y) (X ^ d * (Fs β' + if β' = β then X * Z else 0) +
              C (tauOf (elimSchur h r bph cph (v : ℤ) t0 s0 β' 0) *
                coeff 0 (X ^ d * elimSchur h r bph cph (v : ℤ) t0 s0 β' 0 1 1)) * Tst)) := by
  classical
  obtain ⟨rN, rfl⟩ : ∃ rN : ℕ, r = rN := ⟨r.toNat, (Int.toNat_of_nonneg hr0.le).symm⟩
  obtain ⟨tN, rfl⟩ : ∃ tN : ℕ, t0 = tN := ⟨t0.toNat, (Int.toNat_of_nonneg ht0).symm⟩
  obtain ⟨sN, rfl⟩ : ∃ sN : ℕ, s0 = sN :=
    ⟨s0.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  obtain ⟨βN, rfl⟩ : ∃ βN : ℕ, β = βN := ⟨β.toNat, (Int.toNat_of_nonneg hβ0).symm⟩
  obtain ⟨bN, rfl⟩ : ∃ bN : Fin q → ℕ, bph = fun i => (bN i : ℤ) :=
    ⟨fun i => (bph i).toNat, funext fun i => (Int.toNat_of_nonneg (hb0 i)).symm⟩
  obtain ⟨cN, rfl⟩ : ∃ cN : Fin q → ℕ, cph = fun i => (cN i : ℤ) :=
    ⟨fun i => (cph i).toNat, funext fun i => (Int.toNat_of_nonneg (hc0 i)).symm⟩
  have hr : rN ≠ 0 := by omega
  have hpiv' : ∀ (gC : Fin q → K⟦X⟧) (gt gs : K⟦X⟧), gt = 1 →
      (∀ i, cycRow h (rN : ℤ) (fun j => (cN j : ℤ)) (tN : ℤ) (sN : ℤ) gC gt gs
        ((bN i : ℕ) : ℤ) = 0) →
      cycRow h (rN : ℤ) (fun j => (cN j : ℤ)) (tN : ℤ) (sN : ℤ) gC gt gs (v : ℤ) = 0 →
      constantCoeff (Gz rN hr cN tN sN gC gt gs) ≠ 0 := by
    intro gC gt gs hgt hB hv0
    refine Gz_const_ne_zero hr h bN cN v tN sN (by exact_mod_cast hts)
      (fun j => ⟨fun e => (hcne j).1 (by simp [e]), fun e => (hcne j).2 (by simp [e])⟩) gC gt gs
      hB hv0 (by rw [hgt]; simp) (fun a b hab => hci (by simpa using congrArg (Nat.cast : ℕ → ℤ) hab)
        |> fun e => by exact_mod_cast e) ?_
    rcases hpiv with h0 | ⟨j0, hj0, hdet⟩
    · left; exact_mod_cast h0
    · right
      exact ⟨j0, by have := hj0; simp only at this; exact_mod_cast this, hdet⟩
  obtain ⟨Fs, hFs⟩ := exists_letters (r := rN) hr h hneg bN cN v tN sN (by exact_mod_cast hts)
    (fun i => by have := hbr i; simp only at this; exact_mod_cast this)
    (fun i => by have := hcr i; simp only at this; exact_mod_cast this)
    (by exact_mod_cast hvr) (by exact_mod_cast (hts.trans hs0)) (by exact_mod_cast hs0) hD
    (fun β' hβ' => hGA β' (by positivity) (by exact_mod_cast hβ')) hpiv'
    (β := βN) (by exact_mod_cast hβ)
    ⟨fun i e => hβB.1 i (by simp [e]), fun e => hβB.2 (by simp [e])⟩
  refine ⟨fun β' => Fs β'.toNat, fun Tst hT Z => ?_⟩
  obtain ⟨h', hneg', hag, hconst, htT, hres⟩ := hFs Tst hT Z
  refine ⟨h', hneg', hag, fun β' hβ0' hβ' d => ?_, fun β' hβ0' hβ' d => ?_,
    fun β' hβ0' hβ' d M y => ?_⟩
  · have e : (((β'.toNat : ℕ)) : ℤ) = β' := Int.toNat_of_nonneg hβ0'
    have := hconst β'.toNat (by omega) d
    rw [e] at this; exact this
  · have e : (((β'.toNat : ℕ)) : ℤ) = β' := Int.toNat_of_nonneg hβ0'
    have := htT β'.toNat (by omega) d
    rw [e] at this; exact this
  · have e : (((β'.toNat : ℕ)) : ℤ) = β' := Int.toNat_of_nonneg hβ0'
    have := hres β'.toNat (by omega) d M y
    unfold SchN at this
    rw [e] at this
    have hiff : (β'.toNat = βN) ↔ β' = (βN : ℤ) := by omega
    have hite : (if β'.toNat = βN then (X * Z : K⟦X⟧) else 0) =
        if β' = (βN : ℤ) then X * Z else 0 := by
      by_cases hh : β' = (βN : ℤ)
      · rw [if_pos hh, if_pos (hiff.mpr hh)]
      · rw [if_neg hh, if_neg (fun h => hh (hiff.mp h))]
    rw [hite] at this
    exact this

end LettersZ

end SkewRibbonRecognition
