-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastPivot.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastPivot.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastPivot.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsFinalAnn

/-!
# The constant pivot of the cyclic annihilator

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the paragraph "A cyclic translation with delay at
most two": the annihilator `g` with `g_t = 1` has `G(0) ≠ 0`, because its constant component at
the phase zero is a Cramer pivot.

* `constantCoeff_Gz`: the constant coefficient of `G(z) = ∑_c z^c g_c(z^r)` is the sum of the
  constants of the components sitting at phase zero.
* `Gz_const_ne_zero`: a vector annihilated at the fixed rows and the carrier row, with `g_t = 1`,
  has `G(0) ≠ 0` as soon as the square matrix of letters obtained by replacing the column at the
  phase zero by the column at `t_0` is invertible.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix Finset

section Pivot

variable {K : Type*} [Field K] {q : ℕ}

theorem constantCoeff_expand {r : ℕ} (hr : r ≠ 0) (f : K⟦X⟧) :
    constantCoeff (expand r hr f) = constantCoeff f := by
  have := coeff_expand_mul r hr f 0
  rw [Nat.mul_zero] at this
  simpa [coeff_zero_eq_constantCoeff] using this

theorem constantCoeff_Gz {r : ℕ} (hr : r ≠ 0) (cph : Fin q → ℕ) (t0 s0 : ℕ) (gC : Fin q → K⟦X⟧)
    (gt gs : K⟦X⟧) :
    constantCoeff (Gz r hr cph t0 s0 gC gt gs) =
      (∑ j, if cph j = 0 then constantCoeff (gC j) else 0) +
        (if t0 = 0 then constantCoeff gt else 0) + (if s0 = 0 then constantCoeff gs else 0) := by
  have e : ∀ (c : ℕ) (f : K⟦X⟧), constantCoeff ((X : K⟦X⟧) ^ c * expand r hr f) =
      if c = 0 then constantCoeff f else 0 := by
    intro c f
    rw [map_mul, map_pow, constantCoeff_X, constantCoeff_expand]
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    · simp [hc.ne', zero_pow hc.ne']
  unfold Gz
  rw [map_add, map_add, map_sum, e, e]
  simp only [e]

/-- The constant coefficient of the series row functional at a phase is the letter sum. -/
theorem constantCoeff_cycRow (h : ℤ → K) (r : ℤ) (cph : Fin q → ℤ) (t0 s0 : ℤ)
    (gC : Fin q → K⟦X⟧) (gt gs : K⟦X⟧) (b : ℤ) :
    constantCoeff (cycRow h r cph t0 s0 gC gt gs b) =
      (∑ j, h (b - cph j) * constantCoeff (gC j)) + h (b - t0) * constantCoeff gt +
        h (b - s0) * constantCoeff gs := by
  have e : ∀ (c : ℤ) (f : K⟦X⟧), constantCoeff (Lser h r b c * f) = h (b - c) * constantCoeff f := by
    intro c f
    rw [map_mul]
    congr 1
    have := coeff_mk (R := K) 0 (fun m => h (r * (m : ℤ) + b - c))
    rw [← coeff_zero_eq_constantCoeff, Lser, this]
    simp
  unfold cycRow
  rw [map_add, map_add, map_sum]
  simp only [e]

/-- **The constant pivot.**  A vector `(g_C, g_t, g_s)` with `g_t(0) ≠ 0`, annihilated at the fixed
rows and the carrier row, has `G(0) ≠ 0`, provided that, when `t_0 > 0`, some fixed phase sits at
zero and the square matrix of letters obtained by replacing that column by the column at `t_0`
(the columns `(C_0 ∖ {0}) ∪ {t_0, s_0}`) is invertible. -/
theorem Gz_const_ne_zero {r : ℕ} (hr : r ≠ 0) (h : ℤ → K) (bph cph : Fin q → ℕ) (v t0 s0 : ℕ)
    (hts : t0 < s0) (hcph : ∀ j, cph j ≠ t0 ∧ cph j ≠ s0)
    (gC : Fin q → K⟦X⟧) (gt gs : K⟦X⟧)
    (hB : ∀ i, cycRow h (r : ℤ) (fun j => (cph j : ℤ)) (t0 : ℤ) (s0 : ℤ) gC gt gs
      ((bph i : ℕ) : ℤ) = 0)
    (hv0 : cycRow h (r : ℤ) (fun j => (cph j : ℤ)) (t0 : ℤ) (s0 : ℤ) gC gt gs (v : ℤ) = 0)
    (hgt : constantCoeff gt ≠ 0)
    (hinj : Function.Injective cph)
    (hpiv : t0 = 0 ∨ ∃ j0, cph j0 = 0 ∧
      (Matrix.of fun (i : Fin q ⊕ Unit) (k : Fin q ⊕ Unit) =>
        h (((Sum.elim (fun i => (bph i : ℤ)) (fun _ => (v : ℤ)) i)) -
          (Sum.elim (fun j => if j = j0 then (t0 : ℤ) else (cph j : ℤ)) (fun _ => (s0 : ℤ)) k))
        ).det ≠ 0) :
    constantCoeff (Gz r hr cph t0 s0 gC gt gs) ≠ 0 := by
  classical
  rw [constantCoeff_Gz]
  have hs0 : s0 ≠ 0 := by omega
  rcases hpiv with ht | ⟨j0, hj0, hdet⟩
  · have hc0 : ∀ j, cph j ≠ 0 := fun j => by have := (hcph j).1; omega
    simp only [hc0, if_false, Finset.sum_const_zero, ht, if_true, hs0, zero_add, add_zero]
    exact hgt
  · have ht0 : t0 ≠ 0 := by
      intro h0; exact (hcph j0).1 (by omega)
    have hsum : (∑ j, if cph j = 0 then constantCoeff (gC j) else 0) = constantCoeff (gC j0) := by
      rw [Finset.sum_eq_single j0]
      · simp [hj0]
      · intro j _ hj
        have : cph j ≠ 0 := fun h0 => hj (hinj (h0.trans hj0.symm))
        simp [this]
      · simp
    rw [hsum]
    simp only [ht0, hs0, if_false, add_zero]
    intro hz
    -- the restricted vector is annihilated by the pivot matrix
    set ℓ : Fin q ⊕ Unit → K := Sum.elim (fun j => if j = j0 then constantCoeff gt
      else constantCoeff (gC j)) (fun _ => constantCoeff gs) with hℓ
    have hker : (Matrix.of fun (i : Fin q ⊕ Unit) (k : Fin q ⊕ Unit) =>
        h (((Sum.elim (fun i => (bph i : ℤ)) (fun _ => (v : ℤ)) i)) -
          (Sum.elim (fun j => if j = j0 then (t0 : ℤ) else (cph j : ℤ)) (fun _ => (s0 : ℤ)) k))
        ).mulVec ℓ = 0 := by
      have row : ∀ b : ℤ, constantCoeff (cycRow h (r : ℤ) (fun j => (cph j : ℤ)) (t0 : ℤ)
          (s0 : ℤ) gC gt gs b) = 0 →
          ∑ k : Fin q ⊕ Unit, h (b - (Sum.elim (fun j => if j = j0 then (t0 : ℤ) else (cph j : ℤ))
            (fun _ => (s0 : ℤ)) k)) * ℓ k = 0 := by
        intro b hb
        rw [constantCoeff_cycRow] at hb
        rw [Fintype.sum_sum_type]
        simp only [hℓ, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_const,
          Finset.card_singleton, one_smul]
        have hsplit : ∑ j : Fin q, h (b - (cph j : ℤ)) * constantCoeff (gC j) =
            h (b - (cph j0 : ℤ)) * constantCoeff (gC j0) +
              ∑ j ∈ Finset.univ.erase j0, h (b - (cph j : ℤ)) * constantCoeff (gC j) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ j0)).symm
        have hsplit2 : ∑ j : Fin q, h (b - (if j = j0 then (t0 : ℤ) else (cph j : ℤ))) *
            (if j = j0 then constantCoeff gt else constantCoeff (gC j)) =
            h (b - (t0 : ℤ)) * constantCoeff gt +
              ∑ j ∈ Finset.univ.erase j0, h (b - (cph j : ℤ)) * constantCoeff (gC j) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
          congr 1
          · simp
          · refine Finset.sum_congr rfl fun j hj => ?_
            have := (Finset.mem_erase.mp hj).1
            simp [this]
        rw [hsplit2]
        rw [hsplit, hz, mul_zero, zero_add] at hb
        convert hb using 2
        ring
      funext i
      rcases i with i | _
      · simpa [Matrix.mulVec, dotProduct] using row _ (by rw [hB i, map_zero])
      · simpa [Matrix.mulVec, dotProduct] using row _ (by rw [hv0, map_zero])
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hker
    have := congrFun h0 (Sum.inl j0)
    simp [hℓ] at this
    exact hgt this

end Pivot

end SkewRibbonRecognition
