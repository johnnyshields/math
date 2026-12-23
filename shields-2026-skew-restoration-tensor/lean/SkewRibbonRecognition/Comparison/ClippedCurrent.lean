-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/ClippedCurrent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/ClippedCurrent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/ClippedCurrent.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.KeyedChart

/-!
# The keyed effective current with a clipped record

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`,
equation `ph:ordinary-gradient`, the paragraph on a denominator wave: "Clipping the record to the
source therefore gives ... At unraised source rows the omitted term is zero, so the clipped records
still give the same coarse Schur complement."

The coarse Schur complement of the source is read off the unraised rows alone, so it needs the
support of the record of `G` on the source columns only below the largest unraised row `R`.  The
declarations here are `schur_record`, `source_trace` and `keyed_field_current` with the support
hypothesis `hY` restricted to the columns `y_{k} r + m' ≤ R`; the raised rows enter only through the
profile identity `T_Q(E) = T_Q(U)` and the invertible fixed block.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix SkewGluing PowerSeries

section Record

variable {K : Type*} [CommRing K] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

omit [Fintype m] in
/-- **The Schur complement with a clipped record.**  `schur_record` with the support hypothesis
restricted to the columns at most `R`, the largest unraised row. -/
theorem schur_record_clip [Finite m] (G H P : K⟦X⟧) (hP : G * H = P) (xc : m → ℕ) (xf : n → ℕ)
    (yc : m → ℕ) (yf : n → ℕ) (hinj : Function.Injective (colVal yc yf)) (c : m → ℕ)
    (hcoarse : ∀ k₀ k, shiftCoeff G (c k₀) (yc k) = if k = k₀ then 1 else 0)
    (R : ℕ) (hRc : ∀ j, xc j ≤ R) (hRf : ∀ p, xf p ≤ R)
    (hY : ∀ k₀ m', coeff m' G ≠ 0 → c k₀ + m' ≤ R → ∃ z, colVal yc yf z = c k₀ + m')
    (hfix : ∀ k₀ p, c k₀ ≤ xf p → coeff (xf p - c k₀) P = 0)
    (D' : Matrix n n K) (hD : (Matrix.of fun p q => hEntry H (xf p) (yf q)) * D' = 1) (j k : m) :
    ((Matrix.of fun j k => hEntry H (xc j) (yc k)) -
        (Matrix.of fun j q => hEntry H (xc j) (yf q)) * D' *
          (Matrix.of fun p k => hEntry H (xf p) (yc k))) j k
      = if c k ≤ xc j then coeff (xc j - c k) P else 0 := by
  have := Fintype.ofFinite m
  have hrow : ∀ N, N ≤ R → hEntry H N (yc k) + ∑ q, hEntry H N (yf q) * shiftCoeff G (c k) (yf q)
      = if c k ≤ N then coeff (N - c k) P else 0 := fun N hN => by
    rw [← hP]
    exact sum_columns_shift G H yc yf hinj (c k) N k (hcoarse k) fun m' h1 h2 =>
      hY k m' h2 (by omega)
  have h : compress (Matrix.of fun j q => hEntry H (xc j) (yf q))
        (Matrix.of fun p k => hEntry H (xf p) (yc k)) D'
        (Matrix.of fun j k => hEntry H (xc j) (yc k))
        (Matrix.of fun j q => hEntry H (xc j) (yf q))
        (Matrix.of fun p k => hEntry H (xf p) (yc k))
        (Matrix.of fun p q => hEntry H (xf p) (yf q)) j k
      = (if c k ≤ xc j then coeff (xc j - c k) P else 0)
        - ∑ p, ((Matrix.of fun j q => hEntry H (xc j) (yf q)) * D') j p
            * (if c k ≤ xf p then coeff (xf p - c k) P else 0) := by
    refine compress_record _ _ _ D' hD _ _ _ _ j k (fun q => shiftCoeff G (c k) (yf q)) ?_ _ _ ?_ ?_
    · intro p
      simp only [Matrix.of_apply]
      rw [hrow _ (hRf p)]
      split_ifs with h
      · exact hfix k p h
      · rfl
    · simp only [Matrix.of_apply]
      exact hrow _ (hRc j)
    · intro p
      simp only [Matrix.of_apply]
      exact hrow _ (hRf p)
  rw [compress_self _ _ _ _ D' hD] at h
  rw [h, sub_eq_self]
  refine Finset.sum_eq_zero fun p _ => ?_
  split_ifs with hp
  · rw [hfix k p hp, mul_zero]
  · rw [mul_zero]

end Record

section Field

variable {K : Type*} [Field K] [CharZero K] {k' : ℕ}

open Endpoints

/-- **The normalized coarse current of one source, keyed.**  On a source of `H = P / G` whose
coarse Schur complement is the image `ψ(A_V)` of the coherent matrix of the first factor, with an
invertible fixed block, the normalized trace of the source is
`det(ψ A_V)⁻¹ ∑_{l, i} ψ(adj A_V)_{l i} (W K_Q U)_{i l} + tr (D⁻¹ K₂₂)`. -/
theorem source_trace_clip {n : ℕ} (H G P : K⟦X⟧) (hP : G * H = P) (ψ : GradedRing →+* K)
    (V : Profile n) (M r v s t Q : ℕ) (B₀ C₀ : Fin k' → ℕ) (hst : s < r)
    (xN yN : Fin (n + 1) → ℕ) (hxN : ∀ i, (xN i : ℤ) = V.xi i) (hyN : ∀ l, (yN l : ℤ) = V.zeta l)
    (hxM : ∀ i, xN i ≤ M) (hinj : Function.Injective (colVal (fun l => yN l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse : ∀ k₀ k, shiftCoeff G (yN k₀ * r) (yN k * r + t) = if k = k₀ then 1 else 0)
    (R : ℕ) (hRc : ∀ i, xN i * r + s ≤ R)
    (hRf : ∀ p : FixIdx M v B₀, p.1.1.val * r + B₀ p.1.2 ≤ R)
    (hY : ∀ k₀ m', coeff m' G ≠ 0 → yN k₀ * r + m' ≤ R → ∃ z, colVal (fun l => yN l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = yN k₀ * r + m')
    (hfix : ∀ k₀ (p : FixIdx M v B₀), yN k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - yN k₀ * r) P = 0)
    (hlet : ∀ x y : ℕ, y ≤ x → x ≤ M →
      coeff ((x - y) * r + s) P = ψ (coherentLetter ((x : ℤ) - y)))
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det)
    (hS : ψ (coherentMatrix V).det ≠ 0) :
    trace ((Matrix.of fun a b => hEntry H (0 + Sum.elim (fun i => xN i * r + s)
        (fun p : FixIdx M v B₀ => p.1.1.val * r + B₀ p.1.2) a) (Sum.elim (fun l => yN l * r + t)
          (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) b))⁻¹ *
      Matrix.of fun a b => hEntry H (Q + Sum.elim (fun i => xN i * r + s)
        (fun p : FixIdx M v B₀ => p.1.1.val * r + B₀ p.1.2) a) (Sum.elim (fun l => yN l * r + t)
          (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) b))
      = (ψ (coherentMatrix V).det)⁻¹ * ∑ i, ∑ l, ψ (adjugate (coherentMatrix V) l i) *
          actualCompress H M r v s t B₀ C₀ xN yN Q i l
        + trace ((actualFixed H M r v B₀ C₀)⁻¹ * Matrix.of fun (p q : FixIdx M v B₀) =>
            hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) (q.1.1.val * r + C₀ q.1.2)) := by
  set D := actualFixed H M r v B₀ C₀
  have hDD : D * D⁻¹ = 1 := mul_nonsing_inv D hD
  -- the Schur complement is the image of the coherent matrix
  have hSψ : (Matrix.of fun i l => hEntry H (xN i * r + s) (yN l * r + t)) -
      (Matrix.of fun i (q : FixIdx M v B₀) => hEntry H (xN i * r + s) (q.1.1.val * r + C₀ q.1.2))
        * D⁻¹ * (Matrix.of fun (p : FixIdx M v B₀) l =>
          hEntry H (p.1.1.val * r + B₀ p.1.2) (yN l * r + t)) = (coherentMatrix V).map ψ := by
    ext i l
    rw [schur_record_clip G H P hP (fun i => xN i * r + s) (fun p : FixIdx M v B₀ =>
      p.1.1.val * r + B₀ p.1.2) (fun l => yN l * r + t) (fun q : FixIdx M v B₀ =>
        q.1.1.val * r + C₀ q.1.2) hinj (fun l => yN l * r) hcoarse R hRc hRf hY hfix D⁻¹ hDD i l]
    simp only [map_apply, coherentMatrix, of_apply]
    by_cases hyx : yN l ≤ xN i
    · rw [ite_eq_left (by nlinarith), show xN i * r + s - yN l * r = (xN i - yN l) * r + s by
        rw [Nat.sub_mul]; have : yN l * r ≤ xN i * r := Nat.mul_le_mul_right r hyx; omega,
        hlet _ _ hyx (hxM i), ← hxN, ← hyN]
    · rw [ite_eq_right_iff.mpr fun h => absurd (by
          by_contra hh
          have : (xN i + 1) * r ≤ yN l * r := Nat.mul_le_mul_right r (by omega)
          rw [add_mul] at this; omega) hyx]
      rw [← hxN, ← hyN, coherentLetter, dite_eq_left (by omega), map_zero]
  have hSu : IsUnit ((coherentMatrix V).map ψ).det := by
    rw [show ((coherentMatrix V).map ψ).det = ψ (coherentMatrix V).det from
      (RingHom.map_det ψ _).symm]; exact hS.isUnit
  rw [← hSψ] at hSu
  rw [source_fromBlocks, source_fromBlocks]
  simp only [zero_add]
  rw [show (Matrix.of fun (p q : FixIdx M v B₀) => hEntry H (p.1.1.val * r + B₀ p.1.2)
      (q.1.1.val * r + C₀ q.1.2)) = D from rfl, trace_inv_fromBlocks _ _ _ D D⁻¹ hDD hSu]
  congr 1
  rw [hSψ, inv_def, show ((coherentMatrix V).map ψ).det = ψ (coherentMatrix V).det from
      (RingHom.map_det ψ _).symm, show adjugate ((coherentMatrix V).map ψ) =
        (adjugate (coherentMatrix V)).map ψ from (RingHom.map_adjugate ψ _).symm,
    Ring.inverse_eq_inv',
    smul_mul_assoc, trace_smul, smul_eq_mul]
  congr 1
  simp only [trace, diag, mul_apply, map_apply]
  rw [Finset.sum_comm]
  rfl

/-- **The keyed effective current on a chart.**  Two sources `E`, `U` of equal whole function and
equal raised currents, read at a point `H = P / G` of a field, whose flags are the coarse flags of
`V`, `V'` at `x r + s`, `y r + t` together with common fixed flags, and whose coarse Schur
complements are the images `ψ(A_V)`, `ψ(A_{V'})` of the coherent matrices, give
`∑_{j,k} ψ(𝒜_V - 𝒜_{V'})(x_j, y_k) (W K_Q U)_{j k} = 0` over any injective candidate lists
covering the flags of both. -/
theorem keyed_field_current_clip {n nE nU : ℕ} (H G P : K⟦X⟧) (hP : G * H = P)
    (h0 : coeff 0 H ≠ 0) (ψ : GradedRing →+* K) (V V' : Profile n) (hs : V.schur = V'.schur)
    (PE : Profile nE) (PU : Profile nU) (Q : ℕ) (hT : raisedTrace PE Q = raisedTrace PU Q)
    (hsEU : PE.schur = PU.schur) (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hst : s < r)
    (xN yN xN' yN' : Fin (n + 1) → ℕ) (hxN : ∀ i, (xN i : ℤ) = V.xi i)
    (hyN : ∀ l, (yN l : ℤ) = V.zeta l) (hxN' : ∀ i, (xN' i : ℤ) = V'.xi i)
    (hyN' : ∀ l, (yN' l : ℤ) = V'.zeta l) (hxM : ∀ i, xN i ≤ M) (hxM' : ∀ i, xN' i ≤ M)
    (eR eC : Fin (nE + 1) ≃ Fin (n + 1) ⊕ FixIdx M v B₀)
    (hER : ∀ i, ((Sum.elim (fun i => xN i * r + s) (fun p : FixIdx M v B₀ =>
      p.1.1.val * r + B₀ p.1.2) (eR i) : ℕ) : ℤ) = PE.xi i)
    (hEC : ∀ j, ((Sum.elim (fun l => yN l * r + t) (fun q : FixIdx M v B₀ =>
      q.1.1.val * r + C₀ q.1.2) (eC j) : ℕ) : ℤ) = PE.zeta j)
    (eR' eC' : Fin (nU + 1) ≃ Fin (n + 1) ⊕ FixIdx M v B₀)
    (hER' : ∀ i, ((Sum.elim (fun i => xN' i * r + s) (fun p : FixIdx M v B₀ =>
      p.1.1.val * r + B₀ p.1.2) (eR' i) : ℕ) : ℤ) = PU.xi i)
    (hEC' : ∀ j, ((Sum.elim (fun l => yN' l * r + t) (fun q : FixIdx M v B₀ =>
      q.1.1.val * r + C₀ q.1.2) (eC' j) : ℕ) : ℤ) = PU.zeta j)
    (hinj : Function.Injective (colVal (fun l => yN l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hinj' : Function.Injective (colVal (fun l => yN' l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse : ∀ k₀ k, shiftCoeff G (yN k₀ * r) (yN k * r + t) = if k = k₀ then 1 else 0)
    (hcoarse' : ∀ k₀ k, shiftCoeff G (yN' k₀ * r) (yN' k * r + t) = if k = k₀ then 1 else 0)
    (R : ℕ) (hRc : ∀ i, xN i * r + s ≤ R) (hRc' : ∀ i, xN' i * r + s ≤ R)
    (hRf : ∀ p : FixIdx M v B₀, p.1.1.val * r + B₀ p.1.2 ≤ R)
    (hY : ∀ k₀ m', coeff m' G ≠ 0 → yN k₀ * r + m' ≤ R → ∃ z, colVal (fun l => yN l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = yN k₀ * r + m')
    (hY' : ∀ k₀ m', coeff m' G ≠ 0 → yN' k₀ * r + m' ≤ R → ∃ z, colVal (fun l => yN' l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = yN' k₀ * r + m')
    (hfix : ∀ k₀ (p : FixIdx M v B₀), yN k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - yN k₀ * r) P = 0)
    (hfix' : ∀ k₀ (p : FixIdx M v B₀), yN' k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - yN' k₀ * r) P = 0)
    (hlet : ∀ x y : ℕ, y ≤ x → x ≤ M →
      coeff ((x - y) * r + s) P = ψ (coherentLetter ((x : ℤ) - y)))
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (hS : ψ (coherentMatrix V).det ≠ 0)
    {m : Type*} [Fintype m] (jx ky : m → ℕ) (hjx : Function.Injective jx)
    (hky : Function.Injective ky) (hjxV : ∀ i, ∃ j, jx j = xN i)
    (hkyV : ∀ l, ∃ k, ky k = yN l) (hjxV' : ∀ i, ∃ j, jx j = xN' i)
    (hkyV' : ∀ l, ∃ k, ky k = yN' l) :
    ∑ j, ∑ k, ψ (absAdj V (jx j) (ky k) - absAdj V' (jx j) (ky k)) *
      actualCompress H M r v s t B₀ C₀ jx ky Q j k = 0 := by
  have hdet : ψ (coherentMatrix V).det = ψ (coherentMatrix V').det := by
    rw [det_coherent_eq hs]
  have hS' : ψ (coherentMatrix V').det ≠ 0 := hdet ▸ hS
  have h := letter_trace_eq H h0 PE PU Q hT hsEU
  rw [letter_trace_reindex H PE Q _ _ eR eC hER hEC,
    letter_trace_reindex H PU Q _ _ eR' eC' hER' hEC',
    source_trace_clip H G P hP ψ V M r v s t Q B₀ C₀ hst xN yN hxN hyN hxM hinj hcoarse R hRc hRf
      hY hfix hlet hD hS,
    source_trace_clip H G P hP ψ V' M r v s t Q B₀ C₀ hst xN' yN' hxN' hyN' hxM' hinj'
      hcoarse' R hRc' hRf hY' hfix' hlet hD hS', ← hdet] at h
  have h2 := mul_left_cancel₀ (inv_ne_zero hS) (add_right_cancel h)
  rw [coarse_sum_keyed ψ V H M r v s t Q B₀ C₀ xN yN hxN hyN jx ky hjx hky hjxV hkyV,
    coarse_sum_keyed ψ V' H M r v s t Q B₀ C₀ xN' yN' hxN' hyN' jx ky hjx hky hjxV' hkyV'] at h2
  simp only [map_sub, sub_mul, Finset.sum_sub_distrib, h2, sub_self]

end Field

end SkewRibbonRecognition.Comparison
