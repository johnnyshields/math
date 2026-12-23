-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/RowRecordSection.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/RowRecordSection.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/RowRecordSection.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LiveCrossing

/-!
# The row record of the actual source is the section of the left record

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, the response series before `ph:finite-block`: "set
`Λ_b = L_b` at an actual fixed row", and "the fixed block `D` retains both partial end blocks").

The fixed rows of the actual ordinary source are `j r + b` for `b ∈ B₀`, `0 ≤ j < M`, together
with the partial end block `M r + b` for `b ≤ v`; the fixed columns likewise with `C₀`.  The
coarse rows are `j r + s`.  On `M + 1` full blocks the source would be the section `T_{M+1}` of the
fixed symbol, whose row record is the section of `L = ℋ_{s - C₀} D⁻¹`.  The partial end block is a
leading principal block of it: the end-block entries at a row `b ≤ v` and a column `c > v` are
`h_{b - c} = 0`, and so are the coarse entries `h_{s - c}`.

* `mul_inv_submatrix_of_zero`: if `D_{p q} = 0` and `B_{j q} = 0` whenever `p` is retained and `q`
  is not, the row record of the retained block is the restriction of the full row record.
* `alphabet`, `hEntry_eq_alphabet`: the source entries `h_{x - y}` of a power series as an
  alphabet on `ℤ`, zero at negative indices.
* `actual_rowRecord`: the row record `B D⁻¹` of the actual source, at the coarse row `j` and the
  fixed row `j' r + b`, is `[u^{j - j'}] L_b` for `j' ≤ j`, and zero otherwise.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

section Block

variable {α : Type*} [CommRing α] {m ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The row record of a retained block.**  If the full matrix `D` and the row block `B` vanish
at every retained row and dropped column, the row record of the retained block is the
restriction of the full row record. -/
theorem mul_inv_submatrix_of_zero (P : ι → Prop) [DecidablePred P] (B : Matrix m ι α)
    (D : Matrix ι ι α) (hD : ∀ p q, P p → ¬P q → D p q = 0) (hB : ∀ j q, ¬P q → B j q = 0)
    (hDu : IsUnit D.det)
    (hDp : IsUnit (D.submatrix (Subtype.val : {p // P p} → ι) Subtype.val).det) (j : m)
    (p : {p // P p}) :
    (B.submatrix id (Subtype.val : {p // P p} → ι) *
        (D.submatrix (Subtype.val : {p // P p} → ι) Subtype.val)⁻¹) j p
      = (B * D⁻¹) j p := by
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
  simp [Xe, p.2, Xp, Bp, Dp]

end Block

section Alphabet

variable {K : Type*} [CommRing K]

/-- The coefficients of a power series as an alphabet on `ℤ`, zero at negative indices. -/
noncomputable def alphabet (H : K⟦X⟧) (m : ℤ) : K := if 0 ≤ m then coeff m.toNat H else 0

theorem alphabet_neg (H : K⟦X⟧) {m : ℤ} (hm : m < 0) : alphabet H m = 0 := by
  simp [alphabet, not_le.mpr hm]

theorem hEntry_eq_alphabet (H : K⟦X⟧) (x y : ℕ) : hEntry H x y = alphabet H ((x : ℤ) - y) := by
  unfold hEntry alphabet
  by_cases h1 : y ≤ x
  · rw [ite_eq_left h1, ite_eq_left (by omega), show ((x : ℤ) - y).toNat = x - y by omega]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
      ite_eq_right_iff.mpr (fun h => absurd h (by omega))]

end Alphabet

section Actual

variable {K : Type*} [CommRing K] {k : ℕ}

/-- The row and column values of the actual source: block `j`, phase `b`. -/
def blockVal (r : ℕ) (B : Fin k → ℕ) (p : ℕ × Fin k) : ℕ := p.1 * r + B p.2

/-- A position of the `M + 1` blocks is retained when it lies in a full block `j < M` or in the
partial end block at a phase `≤ v`. -/
def Retained (M v : ℕ) (B : Fin k → ℕ) (p : Fin (M + 1) × Fin k) : Prop := p.1.val < M ∨ B p.2 ≤ v

instance (M v : ℕ) (B : Fin k → ℕ) : DecidablePred (Retained M v B) :=
  fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The fixed index of the actual source.  The phases are indexed so that a row phase and a
column phase of the same index lie on the same side of `v`. -/
abbrev FixIdx (M v : ℕ) (B : Fin k → ℕ) := {p : Fin (M + 1) × Fin k // Retained M v B p}

/-- The fixed block `D` of the actual source. -/
noncomputable def actualFixed (H : K⟦X⟧) (M r v : ℕ) (B₀ C₀ : Fin k → ℕ) :
    Matrix (FixIdx M v B₀) (FixIdx M v B₀) K :=
  Matrix.of fun p q => hEntry H (p.1.1.val * r + B₀ p.1.2) (q.1.1.val * r + C₀ q.1.2)

/-- The coarse-row block `B` of the actual source: the coarse row `j r + s`. -/
noncomputable def actualCoarseRow (H : K⟦X⟧) (M r v s : ℕ) (B₀ C₀ : Fin k → ℕ) :
    Matrix (Fin (M + 1)) (FixIdx M v B₀) K :=
  Matrix.of fun j q => hEntry H (j.val * r + s) (q.1.1.val * r + C₀ q.1.2)

/-- The coarse-row symbol `ρ = ℋ_{s - C₀}`, one row. -/
noncomputable def coarseSymbol (h : ℤ → K) (r s : ℕ) (C₀ : Fin k → ℕ) :
    Matrix Unit (Fin k) K⟦X⟧ :=
  Matrix.of fun _ c => respSeries h r ((s : ℤ) - C₀ c)

theorem section_entry (h : ℤ → K) (hneg : ∀ m, m < 0 → h m = 0) (N r : ℕ) (d : ℤ) (hd : d < r)
    (j k' : Fin N) :
    (if k' ≤ j then coeff (j.val - k'.val) (respSeries h r d) else 0)
      = h ((j : ℤ) * r - (k' : ℤ) * r + d) := by
  split_ifs with hkj
  · simp only [respSeries, coeff_mk]
    rw [Fin.le_def] at hkj
    congr 1
    push_cast [Nat.cast_sub hkj]
    ring
  · rw [Fin.le_def] at hkj
    refine (hneg _ ?_).symm
    have h1 : ((j : ℕ) : ℤ) + 1 ≤ (k' : ℕ) := by exact_mod_cast (by omega : (j : ℕ) + 1 ≤ k')
    nlinarith

/-- **The row record of the actual source.**  With `det D(u)` a unit and the actual fixed block
invertible, the row record `B D⁻¹` at the coarse row `j` and the fixed row `j' r + b` is
`[u^{j - j'}] L_b` for `j' ≤ j` and zero otherwise, `L = ℋ_{s - C₀} D⁻¹` the left record. -/
theorem actual_rowRecord (H : K⟦X⟧) (M r v s : ℕ) (B₀ C₀ : Fin k → ℕ) (hB : ∀ b, B₀ b < r)
    (hC : ∀ c, C₀ c < r) (hs : s ≤ v) (hvr : v < r) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det)
    (hDp : IsUnit (actualFixed H M r v B₀ C₀).det) (j : Fin (M + 1)) (p : FixIdx M v B₀) :
    (actualCoarseRow H M r v s B₀ C₀ * (actualFixed H M r v B₀ C₀)⁻¹) j p
      = if p.1.1 ≤ j then
          coeff (j.val - p.1.1.val) (leftRecord (alphabet H) r s (fun b => (B₀ b : ℤ))
            (fun c => (C₀ c : ℤ)) p.1.2)
        else 0 := by
  classical
  set h := alphabet H
  have hneg : ∀ m, m < 0 → h m = 0 := fun m hm => alphabet_neg H hm
  set D := fixedBlock h r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
  set ρ := coarseSymbol h r s C₀
  set Bf : Matrix (Fin (M + 1)) (Fin (M + 1) × Fin k) K :=
    (toeplitzSection (M + 1) ρ).submatrix (fun j => (j, ())) id
  set Df := toeplitzSection (M + 1) D
  have hBp : actualCoarseRow H M r v s B₀ C₀ = Bf.submatrix id Subtype.val := by
    ext j ⟨⟨j₂, c⟩, hq⟩
    simp only [actualCoarseRow, Bf, ρ, coarseSymbol, submatrix_apply, id,
      toeplitzSection_apply, of_apply]
    rw [section_entry h hneg _ r ((s : ℤ) - C₀ c) (by omega), hEntry_eq_alphabet]
    congr 1; push_cast; ring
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
  rw [hBp, hDp', mul_inv_submatrix_of_zero (Retained M v B₀) Bf Df hzeroD hzeroB hDfu
    (hDp' ▸ hDp) j p]
  simp only [Bf, Df]
  rw [← Matrix.submatrix_id_id (toeplitzSection (M + 1) D)⁻¹, ← Matrix.submatrix_mul _ _ _ id
    _ Function.bijective_id, toeplitzSection_rowRecord (M + 1) ρ D hDu, submatrix_apply,
    toeplitzSection_apply]
  simp only [id, ρ, coarseSymbol, leftRecord, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    of_apply]
  rfl

end Actual

end SkewRibbonRecognition.Comparison
