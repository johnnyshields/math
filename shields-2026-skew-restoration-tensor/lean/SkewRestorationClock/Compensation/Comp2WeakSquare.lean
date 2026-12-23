/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2WeakSquare.lean (dependency closure of the cell admission)
import SkewRestorationClock.Operators.UpperWitnesses
import SkewRestorationClock.Operators.Selection
import SkewRestorationClock.Operators.LogDet

/-!
# A feasible selection of the Jacobi--Trudi matrix has a padded inverse

For selections `Cc` (columns) and `Rr` (rows) of `M_𝓗` (`𝓗 = jtSeries`, over the field of the generic
letters) of equal size, the following are equivalent to the sorted lists satisfying `c_t ≤ r_t`:
for every `x`, the number of selected rows `≤ x` is at most the number of selected columns `≤ x`
(`feasible_of_counts`).  Then the selected square has a nonzero determinant (a skew Schur function with
the diagonal monomial of coefficient one: `jt_det_ne_zero_of_feasible`) and `M_𝓗` has a padded inverse
on `(Cc, Rr)` (`exists_padded_of_counts`).

`rises_card_le`: for a walk `W` with steps of size at most one, `W ≥ 1` after the start, the number of
permanent rises below `n` is at most `W n`.  (The permanent rises of the union walk.)

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries Matrix Finset

section Feasible

variable {m : ℕ}

theorem exists_padded_of_counts (Cc Rr : Finset (Fin (m + 1))) (hcard : Cc.card = Rr.card)
    (hfeas : ∀ x : ℕ, (Rr.filter fun r : Fin (m + 1) => (r : ℕ) ≤ x).card ≤
      (Cc.filter fun c : Fin (m + 1) => (c : ℕ) ≤ x).card) :
    ∃ L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField,
      IsPaddedInverse (mulMat m jtSeries) L Cc Rr := by
  classical
  set k := Cc.card with hk
  let kE := Cc.orderEmbOfFin (rfl : Cc.card = k)
  let rE := Rr.orderEmbOfFin (hcard.symm : Rr.card = k)
  have hCc : Finset.univ.image kE = Cc := by
    ext c; simp [kE]
  have hRr : Finset.univ.image rE = Rr := by
    ext c; simp [rE]
  have hinjK : Function.Injective (fun i => kE i) := kE.injective
  have hinjR : Function.Injective (fun i => rE i) := rE.injective
  -- feasibility of the sorted lists
  have hle : ∀ t : Fin k, ((kE t : Fin (m + 1)) : ℕ) ≤ ((rE t : Fin (m + 1)) : ℕ) := by
    intro t
    by_contra hgt
    push_neg at hgt
    have h1 := hfeas ((rE t : Fin (m + 1)) : ℕ)
    have hr : t.1 + 1 ≤ (Rr.filter fun r : Fin (m + 1) => (r : ℕ) ≤ ((rE t : Fin (m + 1)) : ℕ)).card := by
      have : (Finset.univ.filter fun i : Fin k => i ≤ t).image rE ⊆
          Rr.filter fun r : Fin (m + 1) => (r : ℕ) ≤ ((rE t : Fin (m + 1)) : ℕ) := by
        intro r hr
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        obtain ⟨i, hi, rfl⟩ := hr
        exact ⟨Finset.orderEmbOfFin_mem _ _ _, by
          have := rE.monotone hi
          exact_mod_cast this⟩
      have h2 := Finset.card_le_card this
      rw [Finset.card_image_of_injective _ rE.injective] at h2
      have : (Finset.univ.filter fun i : Fin k => i ≤ t).card = t.1 + 1 := by
        have : (Finset.univ.filter fun i : Fin k => i ≤ t) = Finset.Iic t := by ext; simp
        rw [this, Fin.card_Iic]
      omega
    have hc : (Cc.filter fun c : Fin (m + 1) => (c : ℕ) ≤ ((rE t : Fin (m + 1)) : ℕ)).card ≤ t.1 := by
      have : Cc.filter (fun c : Fin (m + 1) => (c : ℕ) ≤ ((rE t : Fin (m + 1)) : ℕ)) ⊆
          (Finset.univ.filter fun i : Fin k => i < t).image kE := by
        intro c hc
        simp only [Finset.mem_filter] at hc
        have hcm : c ∈ Set.range kE := by rw [Finset.range_orderEmbOfFin]; exact hc.1
        obtain ⟨i, rfl⟩ := hcm
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨i, ?_, rfl⟩
        by_contra hit
        push_neg at hit
        have := kE.monotone hit
        have h3 : ((kE t : Fin (m + 1)) : ℕ) ≤ ((kE i : Fin (m + 1)) : ℕ) := by exact_mod_cast this
        omega
      have h2 := Finset.card_le_card this
      rw [Finset.card_image_of_injective _ kE.injective] at h2
      have : (Finset.univ.filter fun i : Fin k => i < t).card = t.1 := by
        have : (Finset.univ.filter fun i : Fin k => i < t) = Finset.Iio t := by ext; simp
        rw [this, Fin.card_Iio]
      omega
    omega
  have hdet : (squareOf (mulMat m jtSeries) (selectEquiv (fun i => rE i) (fun i => kE i) hinjR hinjK)).det
      ≠ 0 := by
    rw [det_squareOf_selectEquiv]
    have e : (Matrix.of fun i j => mulMat m jtSeries (rE i) (kE j)) =
        (Matrix.of fun i j : Fin k => hh ((((rE i : Fin (m + 1)) : ℕ) : ℤ) -
          (((kE j : Fin (m + 1)) : ℕ) : ℤ)) : Matrix (Fin k) (Fin k) Lambda).map
          (algebraMap Lambda LambdaField) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.map_apply]
      exact mulMat_jt_apply _ _
    rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    intro h
    have := (IsFractionRing.injective Lambda LambdaField) (h.trans (map_zero _).symm)
    exact jt_det_ne_zero_of_feasible (fun i => (((rE i : Fin (m + 1)) : ℕ) : ℤ))
      (fun i => (((kE i : Fin (m + 1)) : ℕ) : ℤ))
      (fun a b hab => by
        show (((rE a : Fin (m + 1)) : ℕ) : ℤ) < (((rE b : Fin (m + 1)) : ℕ) : ℤ)
        exact_mod_cast rE.strictMono hab)
      (fun a b hab => by
        show (((kE a : Fin (m + 1)) : ℕ) : ℤ) < (((kE b : Fin (m + 1)) : ℕ) : ℤ)
        exact_mod_cast kE.strictMono hab)
      (fun t => by exact_mod_cast hle t) this
  have := (exists_isPaddedInverse_iff (M := mulMat m jtSeries)
    (selectEquiv (fun i => rE i) (fun i => kE i) hinjR hinjK)).mpr hdet
  rw [hCc, hRr] at this
  exact this

end Feasible

section Rises

open Classical in
/-- **Permanent rises are bounded by the walk.**  A rise is a step `+1` after which the walk never
returns below the new level.  If `W ≥ 1` for all `n ≥ 1`, the number of rises below `n` is at most
`W n`. -/
theorem rises_card_le (W : ℕ → ℤ) (hpos : ∀ n, 1 ≤ n → 1 ≤ W n) (n : ℕ) :
    ((Finset.range n).filter fun k => W (k + 1) = W k + 1 ∧ ∀ j, k + 1 ≤ j → W (k + 1) ≤ W j).card
      ≤ (W n).toNat := by
  classical
  set S := (Finset.range n).filter fun k => W (k + 1) = W k + 1 ∧ ∀ j, k + 1 ≤ j → W (k + 1) ≤ W j
    with hS
  have hinj : Set.InjOn (fun k => W (k + 1)) S := by
    intro k hk k' hk' he
    simp only [hS, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_range] at hk hk'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hk.2.2 k' (by omega)
      have := hk'.2.1
      simp only at he
      omega
    · have h1 := hk'.2.2 k (by omega)
      have := hk.2.1
      simp only at he
      omega
  have hmap : S.image (fun k => W (k + 1)) ⊆ Finset.Icc 1 (W n).toNat := by
    intro v hv
    simp only [Finset.mem_image] at hv
    obtain ⟨k, hk, rfl⟩ := hv
    simp only [hS, Finset.mem_filter, Finset.mem_range] at hk
    have h1 := hpos (k + 1) (by omega)
    have h2 := hk.2.2 n (by omega)
    simp only [Finset.mem_Icc]
    omega
  have := Finset.card_le_card hmap
  rw [Finset.card_image_of_injOn hinj, Int.card_Icc] at this
  omega

end Rises

end SkewRestorationClock.Compensation
