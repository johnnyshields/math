-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/DenominatorCrossing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/DenominatorCrossing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/DenominatorCrossing.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.DenominatorPulse
import SkewRibbonRecognition.Comparison.KeyedWaves

/-!
# The denominator pulse on the actual ordinary source

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, the live crossing in the proof of `ph:finite-block`): "A
denominator pulse lies beyond the source exactly for `k ≥ a` and gives the complete omitted-column
residual."

On the actual ordinary source (fixed rows `j' r + b`, fixed columns `j' r + c` with the partial end
block, coarse rows `j r + s`, coarse columns `k r + t`), a denominator pulse `β_{a,j}` at
`e = (M - a) r + j`, with `j` an available outside column of the finer, moves the record
`z^{k r} G` to the column `(k + M - a) r + j`.  For `k < a` that is a source column, since the
phase of `j` is a native column; for `k ≥ a` it lies beyond the source, and the compression varies
by the omitted-column residual, which the row record identifies with the coefficient
`[u^{j - k + a}] Θ_{j - δ}` of the denominator response `F_{G_j} = Θ_{j - δ}` (`ordinaryFG`).

* `mul_inv_apply_eq_zero_of_not`: the row record of a block triangular source vanishes at a dropped
  row.
* `leftRecord_coeff_zero_of_high`: the constant term of the left record vanishes at a native row
  above the width, `L_b(0) = 0` for `b > v`; this is the dropped partial end block.
* `actual_den_crossing`: the live crossing of a denominator pulse at the base point,
  `ev ∂ (W K_Q U)_{j,k} = -[k ≥ a] F_{G, j - k + a}`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

section Block

variable {α : Type*} [CommRing α] {m ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The row record vanishes at a dropped row.**  If the full matrix `D` and the row block `B`
vanish at every retained row and dropped column, the full row record `B D⁻¹` vanishes at every
dropped column. -/
theorem mul_inv_apply_eq_zero_of_not (P : ι → Prop) [DecidablePred P] (B : Matrix m ι α)
    (D : Matrix ι ι α) (hD : ∀ p q, P p → ¬P q → D p q = 0) (hB : ∀ j q, ¬P q → B j q = 0)
    (hDu : IsUnit D.det)
    (hDp : IsUnit (D.submatrix (Subtype.val : {p // P p} → ι) Subtype.val).det) (j : m)
    (q : ι) (hq : ¬P q) : (B * D⁻¹) j q = 0 := by
  classical
  set Bp : Matrix m {p // P p} α := B.submatrix id Subtype.val with hBp
  set Dp : Matrix {p // P p} {p // P p} α := D.submatrix Subtype.val Subtype.val with hDp'
  set Xp : Matrix m {p // P p} α := Bp * Dp⁻¹ with hXp
  let Xe : Matrix m ι α := fun j q => if h : P q then Xp j ⟨q, h⟩ else 0
  have hXpD : Xp * Dp = Bp := by
    rw [hXp, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hDp, Matrix.mul_one]
  have hXe : Xe * D = B := by
    ext j q
    rw [mul_apply, ← Fintype.sum_subtype_add_sum_subtype P]
    have h2 : ∑ x : {x // ¬P x}, Xe j x * D x q = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [Xe, x.2]
    rw [h2, add_zero]
    have h1 : ∀ x : {x // P x}, Xe j x * D x q = Xp j x * D x q := fun x => by simp [Xe, x.2]
    simp only [h1]
    by_cases hq : P q
    · have := congrFun (congrFun hXpD j) ⟨q, hq⟩
      simpa [mul_apply, Dp, Bp] using this
    · rw [hB j q hq]
      exact Finset.sum_eq_zero fun x _ => by rw [hD x q x.2 hq, mul_zero]
  have : Xe = B * D⁻¹ := by
    rw [← hXe, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hDu, Matrix.mul_one]
  rw [← this]
  simp [Xe, hq]

end Block

section Actual

variable {K : Type*} [CommRing K] {k : ℕ}

/-- **The left record vanishes at `u = 0` above the width.**  With `det D(u)` a unit and the
actual fixed block invertible, `[u⁰] L_b = 0` at every native row `b > v`: the dropped rows of the
partial end block carry no record. -/
theorem leftRecord_coeff_zero_of_high (H : K⟦X⟧) (M r v s : ℕ) (B₀ C₀ : Fin k → ℕ)
    (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hs : s ≤ v) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det)
    (hDp : IsUnit (actualFixed H M r v B₀ C₀).det) (b : Fin k) (hb : v < B₀ b) :
    coeff 0 (leftRecord (alphabet H) r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) b) = 0 := by
  classical
  set h := alphabet H
  have hneg : ∀ m, m < 0 → h m = 0 := fun m hm => alphabet_neg H hm
  set D := fixedBlock h r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
  set ρ := coarseSymbol h r s C₀
  set Bf : Matrix (Fin (M + 1)) (Fin (M + 1) × Fin k) K :=
    (toeplitzSection (M + 1) ρ).submatrix (fun j => (j, ())) id
  set Df := toeplitzSection (M + 1) D
  have hDp' : actualFixed H M r v B₀ C₀ = Df.submatrix Subtype.val Subtype.val := by
    ext ⟨⟨j₁, b⟩, hp⟩ ⟨⟨j₂, c⟩, hq⟩
    simp only [actualFixed, Df, D, submatrix_apply, toeplitzSection_apply, fixedBlock, of_apply]
    rw [section_entry h hneg _ r ((B₀ b : ℤ) - C₀ c)
      (by have := hC c; have := hB b; omega), hEntry_eq_alphabet]
    congr 1; push_cast; ring
  have hDfu : IsUnit Df.det := by
    have hinv : Df * toeplitzSection (M + 1) D⁻¹ = 1 := by
      rw [← toeplitzSection_mul, Matrix.mul_nonsing_inv _ hDu, toeplitzSection_one]
    exact (Matrix.isUnit_det_of_right_inverse hinv)
  have hzeroD : ∀ p q, Retained M v B₀ p → ¬Retained M v B₀ q → Df p q = 0 := by
    rintro ⟨j₁, b⟩ ⟨j₂, c⟩ hp hq
    simp only [Retained, not_or, not_lt, not_le] at hp hq
    simp only [Df, D, toeplitzSection_apply, fixedBlock, of_apply]
    split_ifs with hle
    · rw [Fin.le_def] at hle
      have hj₁ : j₁.val = M := by have := j₁.isLt; omega
      have hj₂ : j₂.val = M := by have := j₂.isLt; omega
      rw [show j₁.val - j₂.val = 0 by omega, coeff_zero_eq_constantCoeff_apply]
      simp only [respSeries, PowerSeries.constantCoeff_mk, Nat.cast_zero, zero_mul, zero_add]
      refine hneg _ ?_
      have hc : v < C₀ c := by
        by_contra hh; have := (hlo c).mpr (by omega); omega
      rcases hp with hp | hp
      · omega
      · omega
    · rfl
  have hzeroB : ∀ j q, ¬Retained M v B₀ q → Bf j q = 0 := by
    rintro j ⟨j₂, c⟩ hq
    simp only [Retained, not_or, not_lt, not_le] at hq
    simp only [Bf, ρ, coarseSymbol, submatrix_apply, id]
    rw [toeplitzSection_apply]
    split_ifs with hle
    · rw [Fin.le_def] at hle
      have hj : j.val = M := by have := j.isLt; omega
      rw [show j.val - j₂.val = 0 by omega]
      simp only [of_apply, respSeries, coeff_mk, Nat.cast_zero, zero_mul, zero_add]
      refine hneg _ ?_
      have hc : v < C₀ c := by
        by_contra hh; have := (hlo c).mpr (by omega); omega
      omega
    · rfl
  have hz := mul_inv_apply_eq_zero_of_not (Retained M v B₀) Bf Df hzeroD hzeroB hDfu
    (hDp' ▸ hDp) (Fin.last M) (Fin.last M, b)
    (by simp only [Retained, Fin.val_last, lt_self_iff_false, false_or, not_le]; exact hb)
  simp only [Bf, Df] at hz
  rw [← Matrix.submatrix_id_id (toeplitzSection (M + 1) D)⁻¹, ← Matrix.submatrix_mul _ _ _ id
    _ Function.bijective_id, toeplitzSection_rowRecord (M + 1) ρ D hDu, submatrix_apply,
    toeplitzSection_apply] at hz
  simp only [id, le_refl, ite_true, Nat.sub_self] at hz
  simpa only [id, ρ, coarseSymbol, leftRecord, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    of_apply] using hz

end Actual

variable {Kc K : Type*} [CommRing Kc] [Algebra ℚ Kc] [CommRing K] {k' : ℕ}
  {m : Type*} [DecidableEq m]

omit [Algebra ℚ Kc] in
/-- The residual of the omitted column read through the row record: for `a ≤ k`, the raised
entries at the column `(k + M - a) r + j` against the coarse row `j_x` and the row record give the
coefficient `[u^{j_x - k + a}] Θ_{j - δ}`. -/
theorem actual_omitted_residual (H : Kc⟦X⟧) (M r v s : ℕ) (B₀ C₀ : Fin k' → ℕ)
    (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hs : s ≤ v) (hvr : v < r)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det)
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (jx kk : ℕ) (hjx : jx ≤ M) (Q : ℕ) (δ : ℤ)
    (hQ : (Q : ℤ) = M * r + δ) (a jp : ℕ) (haM : a ≤ M) (hak : a ≤ kk)
    (hj0 : 0 ≤ (jp : ℤ) - δ) :
    hEntry H (Q + (jx * r + s)) (kk * r + ((M - a) * r + jp))
      - ∑ p : FixIdx M v B₀, (actualCoarseRow H M r v s B₀ C₀ * (actualFixed H M r v B₀ C₀)⁻¹)
          ⟨jx, by omega⟩ p * hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) (kk * r + ((M - a) * r + jp))
      = coeffZ ((jx : ℤ) + a - kk) (ordinaryFG (alphabet H) r s δ (fun b => (B₀ b : ℤ))
          (fun c => (C₀ c : ℤ)) jp) := by
  classical
  set h := alphabet H with hh
  set L := leftRecord h r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
  set d' : ℤ := (jp : ℤ) - δ with hd'
  have hr : (0 : ℤ) < r := by omega
  have hneg : ∀ m, m < 0 → h m = 0 := fun m hm => alphabet_neg H hm
  have hMa : ((M - a : ℕ) : ℤ) = M - a := by omega
  -- the raised entries as letters
  have hidx : ∀ x : ℕ, hEntry H (Q + x) (kk * r + ((M - a) * r + jp))
      = h ((x : ℤ) - ((kk : ℤ) - a) * r - d') := by
    intro x
    rw [hEntry_eq_alphabet]
    congr 1
    push_cast [hMa]
    rw [hQ, hd']
    ring
  simp only [hidx]
  -- the row record
  have hX : ∀ p : FixIdx M v B₀,
      (actualCoarseRow H M r v s B₀ C₀ * (actualFixed H M r v B₀ C₀)⁻¹) ⟨jx, by omega⟩ p
        = if p.1.1.val ≤ jx then coeff (jx - p.1.1.val) (L p.1.2) else 0 := by
    intro p
    rw [actual_rowRecord H M r v s B₀ C₀ hB hC hs hvr hlo hDu hD]
    simp only [Fin.le_def]
    rfl
  simp only [hX]
  set f : ℕ → Fin k' → Kc := fun p₁ b =>
    (if p₁ ≤ jx then coeff (jx - p₁) (L b) else 0)
      * h (((p₁ * r + B₀ b : ℕ) : ℤ) - ((kk : ℤ) - a) * r - d') with hf
  -- the sum over the retained blocks is the sum over all blocks
  have hS1 : ∑ p : FixIdx M v B₀,
      (if p.1.1.val ≤ jx then coeff (jx - p.1.1.val) (L p.1.2) else 0)
        * h (((p.1.1.val * r + B₀ p.1.2 : ℕ) : ℤ) - ((kk : ℤ) - a) * r - d')
      = ∑ b : Fin k', ∑ p₁ ∈ Finset.range (M + 1), f p₁ b := by
    rw [Finset.sum_comm]
    rw [← Fin.sum_univ_eq_sum_range (fun p₁ => ∑ b : Fin k', f p₁ b)]
    rw [← Fintype.sum_prod_type' (fun (p₁ : Fin (M + 1)) (b : Fin k') => f p₁ b)]
    rw [← Fintype.sum_subtype_add_sum_subtype (Retained M v B₀)]
    have hdrop : ∑ q : {q : Fin (M + 1) × Fin k' // ¬Retained M v B₀ q}, f q.1.1.val q.1.2 = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      have hq := q.2
      simp only [Retained, not_or, not_lt, not_le] at hq
      simp only [hf]
      split_ifs with hle
      · have : jx = M := by have := q.1.1.isLt; omega
        rw [show jx - q.1.1.val = 0 by omega, leftRecord_coeff_zero_of_high H M r v s B₀ C₀ hB hC
          hs hlo hDu hD q.1.2 hq.2, zero_mul]
      · rw [zero_mul]
    rw [hdrop, add_zero]
  rw [hS1]
  unfold coeffZ ordinaryFG thetaSeries
  by_cases hn : (jx : ℤ) + a - kk < 0
  · -- the coefficient lies below zero: every letter has a negative index
    rw [ite_eq_left hn]
    have hc : h (((Q + (jx * r + s) : ℕ) : ℤ) - Q + 0 - 0 + ((jx : ℤ) * r + s) - (jx * r + s)
        - ((kk : ℤ) - a) * r - d' + 0) = 0 := by
      refine hneg _ ?_
      have : ((jx : ℤ) + a - kk) * r ≤ -r := by nlinarith
      push_cast
      nlinarith
    have hfz : ∀ b, ∀ p₁ ∈ Finset.range (M + 1), f p₁ b = 0 := by
      intro b p₁ _
      simp only [hf]
      split_ifs with hle
      · rw [hneg _ ?_, mul_zero]
        have h1 : ((p₁ : ℤ) - kk + a) * r ≤ -r := by
          have : (p₁ : ℤ) - kk + a ≤ -1 := by omega
          nlinarith
        have := hB b
        push_cast
        nlinarith
      · rw [zero_mul]
    rw [Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero (hfz b), sub_zero]
    refine hneg _ ?_
    have : ((jx : ℤ) + a - kk) * r ≤ -r := by
      have : (jx : ℤ) + a - kk ≤ -1 := by omega
      nlinarith
    push_cast
    nlinarith
  · rw [ite_eq_right hn]
    set n := ((jx : ℤ) + a - kk).toNat with hndef
    have hnn : (n : ℤ) = (jx : ℤ) + a - kk := by omega
    rw [map_sub, map_sum]
    congr 1
    · simp only [respSeries, coeff_mk]
      congr 1
      push_cast
      rw [hnn]
      ring
    · refine Finset.sum_congr rfl fun b _ => ?_
      -- restrict the blocks to `k - a ≤ p₁ ≤ j_x`
      have hsub : Finset.Ico (kk - a) (jx + 1) ⊆ Finset.range (M + 1) := by
        intro x hx
        simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
        omega
      rw [← Finset.sum_subset hsub (fun p₁ _ hp => ?_)]
      · rw [Finset.sum_Ico_eq_sum_range, show jx + 1 - (kk - a) = n + 1 by omega, coeff_mul,
          ← Finset.Nat.sum_antidiagonal_swap]
        simp only [Prod.fst_swap, Prod.snd_swap]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun l i => coeff i (L b) *
            coeff l (respSeries h r ((B₀ b : ℤ) - d')))]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hl' := Finset.mem_range.mp hl
        simp only [hf, respSeries, coeff_mk]
        rw [ite_eq_left (by omega), show jx - (kk - a + l) = n - l by omega]
        congr 2
        push_cast [show kk - a + l = (kk - a) + l from rfl, Nat.cast_sub hak]
        ring
      · simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hp
        simp only [hf]
        rcases hp with hp | hp
        · split_ifs
          · rw [hneg _ ?_, mul_zero]
            have h1 : ((p₁ : ℤ) - kk + a) * r ≤ -r := by
              have : (p₁ : ℤ) - kk + a ≤ -1 := by omega
              nlinarith
            have := hB b
            push_cast
            nlinarith
          · rw [zero_mul]
        · rw [ite_eq_right (by omega), zero_mul]

/-- **The live crossing of a denominator pulse on the actual ordinary source.**  At the base point
`ev`, a denominator pulse `∂G = z^{(M - a) r + j}` with `∂P = 0`, at an available outside column
`j > v` whose phase is a native column, varies the entry `(j_x, k)` of the compression of the
actual source by `-[k ≥ a] F_{G, j_x - k + a}` with `F_{G_j} = Θ_{j - δ}`. -/
theorem actual_den_crossing [Finite m] (ev : Kc →+* K) (d : Derivation ℚ Kc Kc) (P G Ginv : Kc⟦X⟧)
    (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hs : s ≤ v)
    (hvr : v < r) (ht : t < r) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (jx ky : m → ℕ)
    (hjx : ∀ j, jx j ≤ M) (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ) (hQ : (Q : ℤ) = M * r + δ)
    (a jp : ℕ) (haM : a ≤ M) (hj0 : 0 ≤ (jp : ℤ) - δ) (hjv : v < jp)
    (hjc : ∃ c, jp = C₀ c ∨ (jp = r + C₀ c ∧ C₀ c ≤ v))
    (hP : ∀ n, d (coeff n P) = 0)
    (hG : ∀ n, d (coeff n G) = if n = (M - a) * r + jp then 1 else 0) (hGinv : Ginv * G = 1)
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2))) (k₀ : m)
    (hcoarse : ∀ k, shiftCoeff G (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hYsrc : ∀ (p : FixIdx M v B₀) n', ky k₀ * r + n' ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff n' G ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hnull : ∀ p : FixIdx M v B₀, ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r) (G * (P * Ginv)) = 0)
    (hY : ∀ n', coeff n' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hneutral : ∀ p : FixIdx M v B₀, ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      ev (coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P) = 0)
    (hDu : IsUnit (fixedBlock (alphabet (P * Ginv)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hD : IsUnit (actualFixed (P * Ginv) M r v B₀ C₀).det) (j : m) :
    ev (d (actualCompress (P * Ginv) M r v s t B₀ C₀ jx ky Q j k₀))
      = -(if a ≤ ky k₀ then
          ev (coeffZ ((jx j : ℤ) + a - ky k₀) (ordinaryFG (alphabet (P * Ginv)) r s δ
            (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) jp))
          else 0) := by
  classical
  have := Fintype.ofFinite m
  have hGH : G * (P * Ginv) = P := by rw [mul_left_comm, mul_comm G, hGinv, mul_one]
  have hpe := den_pulse_entry ev d P G (P * Ginv) hGH ((M - a) * r + jp) hP hG
    (fun j => jx j * r + s) (fun p : FixIdx M v B₀ => p.1.1.val * r + B₀ p.1.2)
    (fun k => ky k * r + t) (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) hinj Q
    (ky k₀ * r) k₀ hcoarse hYsrc (fun p h => by rw [← hGH]; exact hnull p h) hY hneutral hD j
  refine (Eq.trans ?_ hpe).trans ?_
  · rfl
  by_cases hk : a ≤ ky k₀
  · have hnc : ¬ ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z
          = ky k₀ * r + ((M - a) * r + jp) := by
      have h2 : M * r ≤ ky k₀ * r + (M - a) * r := by
        rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      rintro ⟨z, hz⟩
      rcases z with k | q
      · simp only [colVal, Sum.elim_inl] at hz
        have h1 : ky k * r + r ≤ M * r := by
          have := Nat.mul_le_mul_right r (hky k); rwa [add_mul, one_mul] at this
        omega
      · simp only [colVal, Sum.elim_inr] at hz
        have hc := hC q.1.2
        rcases Nat.lt_or_ge q.1.1.val M with hq | hq
        · have h1 : q.1.1.val * r + r ≤ M * r := by
            have := Nat.mul_le_mul_right r (show q.1.1.val + 1 ≤ M by omega)
            rwa [add_mul, one_mul] at this
          omega
        · have hqM : q.1.1.val = M := by have := q.1.1.isLt; omega
          have hret := q.2
          simp only [Retained, hqM, lt_self_iff_false, false_or] at hret
          have := (hlo q.1.2).mp hret
          rw [hqM] at hz
          omega
    rw [ite_eq_right hnc, ite_eq_left hk]
    congr 1
    have key := congrArg ev (actual_omitted_residual (P * Ginv) M r v s B₀ C₀ hB hC hs hvr hlo
      hDu hD (jx j) (ky k₀) (hjx j) Q δ hQ a jp haM hk hj0)
    rw [map_sub, map_sum] at key
    simp only [map_mul] at key
    exact key
  · have hcol : ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z
          = ky k₀ * r + ((M - a) * r + jp) := by
      obtain ⟨c, hc | ⟨hc, hcv⟩⟩ := hjc
      · refine ⟨.inr ⟨(⟨ky k₀ + (M - a), by omega⟩, c), Or.inl (by simp; omega)⟩, ?_⟩
        simp only [colVal, Sum.elim_inr]
        rw [hc]; ring
      · refine ⟨.inr ⟨(⟨ky k₀ + (M - a) + 1, by omega⟩, c), ?_⟩, ?_⟩
        · rcases Nat.lt_or_ge (ky k₀ + (M - a) + 1) M with h | h
          · exact Or.inl h
          · exact Or.inr ((hlo c).mpr hcv)
        · simp only [colVal, Sum.elim_inr]
          rw [hc]; ring
    rw [ite_eq_left hcol, ite_eq_right hk, neg_zero]

end SkewRibbonRecognition.Comparison
