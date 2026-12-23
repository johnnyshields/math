/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsXZero.lean (dependency closure of the cell admission)
import SkewRestorationClock.Operators.HeadsPairChart
import SkewRestorationClock.Operators.LowDerivative

/-!
# The deviation vanishes at a spanning head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `eq:head-split`): "`X_i = 0` when either corner is nonzero"; "Any included head whose
reflection is included differs from its reference by a multiple of `E_0`, by the two axes."

`xzero_of_first_row`: if `B_i^+ - A^+`, `A - A^+`, and the star duals `B_{M-i}^- - A^-`, `A^* - A^-`
are first-row only, then the deviation `B_i^+ - A - λ E_0` with `λ = [B_i^+ - A]_{0,w} / W(0)` is
zero (`firstRow_adj_E0`, then the corner).  `xzero_chartfree`: for the boards of a profile pair and
the reference `A = B_{s₀}^+ - c E_0`, this holds at every internal index with a nonzero corner in
either reading.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

variable {K : Type*} [Field K] {w : ℕ}

theorem xzero_of_first_row {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (A Bp Bm' Ap Am : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (r r' ra rb : Fin (w + 1) → K)
    (hstar : Bm' = adj (gram w W) Bp)
    (h1 : Bp - Ap = Matrix.vecMulVec (e0 w) r) (h2 : Bm' - Am = Matrix.vecMulVec (e0 w) r')
    (h3 : A - Ap = Matrix.vecMulVec (e0 w) ra)
    (h4 : adj (gram w W) A - Am = Matrix.vecMulVec (e0 w) rb) :
    Bp - A - (corner (Bp - A) / constantCoeff W) • E0 w W = 0 := by
  have hφ : Bp - A = Matrix.vecMulVec (e0 w) (r - ra) := by
    have : Bp - A = (Bp - Ap) - (A - Ap) := by abel
    rw [this, h1, h3]; ext i j; simp [Matrix.vecMulVec_apply, mul_sub]
  have hψ : adj (gram w W) (Matrix.vecMulVec (e0 w) (r - ra)) =
      Matrix.vecMulVec (e0 w) (r' - rb) := by
    rw [← hφ, adj_sub, ← hstar]
    have : Bm' - adj (gram w W) A = (Bm' - Am) - (adj (gram w W) A - Am) := by abel
    rw [this, h2, h4]; ext i j; simp [Matrix.vecMulVec_apply, mul_sub]
  obtain ⟨c, hc⟩ := firstRow_adj_E0 hW _ _ hψ
  rw [hφ, hc]
  have hcor : corner (c • E0 w W) = c * constantCoeff W := by
    unfold corner; rw [Matrix.smul_apply]; exact congrArg (c • ·) (corner_E0 W) |>.trans (by simp)
  rw [hcor, mul_div_assoc, div_self hW, mul_one, sub_self]

theorem fr_of_coeffVec_one {B A : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {r : Fin (w + 1) → K}
    (h : B - A = Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) r) :
    B - A = Matrix.vecMulVec (e0 w) r := by
  have he : coeffVec w (1 : K⟦X⟧) = e0 w := e0_eq_coeffVec.symm
  rwa [he] at h

set_option maxHeartbeats 1600000 in
/-- **The deviation vanishes at an internal index with a nonzero corner in either reading.** -/
theorem xzero_chartfree {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (h1 : ∀ j, j < M → heightB PF.cells (j * p + w) = 1)
    (h2 : ∀ j, j < M → heightB PF.cells ((j + 1) * p - 1) = 1)
    (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < w)
    (hwin : ∀ i, i < M → i * p + (w + 1) ≤ Prof.span PF + 1)
    (hconjF : ∃ s, conjN PF = s + 1) (hconjH : ∃ s, conjN PH = s + 1)
    (hsrcIncl : ∀ i, 1 ≤ i → ∀ hi : i < M, ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w (i * p) (by have := hwin i hi; omega) (hwin i hi) CF IF ∧
      Incl w (Prof.span PF + 1 - (i * p + (w + 1))) (by omega) (by omega) CF IF ∧
      Incl w (i * p) (by have := hwin i hi; omega) (hwin i hi)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - (i * p + (w + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding))
    {s₀ : ℕ} (hs1 : 1 ≤ s₀) (hs2 : s₀ < M)
    (hcorner : blk (hm ▸ Prof.properPaddedInverse PH) (s₀ * p) (s₀ * p) (w + 1) 0
      (Fin.last w) ≠ 0) (c : LambdaField)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < M)
    (hci : blk (hm ▸ Prof.properPaddedInverse PH) (i * p) (i * p) (w + 1) 0 (Fin.last w) ≠ 0 ∨
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (i * p) (i * p) (w + 1) 0 (Fin.last w) ≠ 0) :
    let L := hm ▸ Prof.properPaddedInverse PH
    let m := Prof.span PF
    let W := jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries
    let Bp : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
      fun j => blk (projOp m L jtSeries) (j * p) (j * p) (w + 1)
    let A := Bp s₀ - c • E0 w W
    Bp i - A - (corner (Bp i - A) / constantCoeff W) • E0 w W = 0 := by
  intro L m W Bp A
  have hjp : ∀ j, j < M → j * p + p ≤ M * p := fun j hj => by
    have := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    exact this
  have hmwa : ∀ j, j < M → j * p + (w + 1) + (M - j) * p = m + 1 := fun j hj => by
    have : (M - j) * p + j * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
    show _ = Prof.span PF + 1
    omega
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlH
  have hcuts : ∀ j, j < M →
      (IsCut L (j * p) ∧ IsCut L (j * p + (w + 1)) ∧ IsCut (antiT L) (j * p) ∧
        IsCut (antiT L) (j * p + (w + 1))) := by
    intro j hj
    obtain ⟨_, -, hH'⟩ := head_cuts_of_heights PF PH hS hp hspan h1 h2 hj
    have e : j * p + w + 1 = j * p + (w + 1) := by omega
    rw [e] at hH'
    exact hH'
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')]; exact one_ne_zero
  have hW : constantCoeff W ≠ 0 := by
    simp only [W]; rw [map_mul, map_mul, constantCoeff_jtSeries]
    exact mul_ne_zero (mul_ne_zero one_ne_zero hU) hU'
  -- the star duality at an index `j`
  have hstar : ∀ j, 1 ≤ j → j < M →
      blk (projOp m (antiT L) jtSeries) ((M - j) * p) ((M - j) * p) (w + 1) =
        adj (gram w W) (Bp j) := by
    intro j hj1 hj2
    obtain ⟨c1, c2, -, -⟩ := hcuts j hj2
    obtain ⟨-, -, k1, k2⟩ := hcuts (M - j) (by omega)
    exact blk_projOp_antiT_adj (hmwa j hj2) c1 c2 k1 k2 hU hU'
  have hcorK : ∀ j, j < M →
      blk (antiT L) ((M - j) * p) ((M - j) * p) (w + 1) 0 (Fin.last w) =
        blk L (j * p) (j * p) (w + 1) 0 (Fin.last w) := fun j hj =>
    corner_blk_antiT (hmwa j hj) L
  have hcorK' : ∀ j, j < M →
      blk (antiT L) (j * p) (j * p) (w + 1) 0 (Fin.last w) =
        blk L ((M - j) * p) ((M - j) * p) (w + 1) 0 (Fin.last w) := fun j hj => by
    have h : (M - j) * p + (w + 1) + j * p = m + 1 := by have := hmwa j hj; omega
    exact corner_blk_antiT h L
  have he : ∀ {B A' : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {r : Fin (w + 1) →
    LambdaField},
      B - A' = Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧)) r →
      B - A' = Matrix.vecMulVec (e0 w) r := fun h => fr_of_coeffVec_one h
  -- the first-row differences at the spanning index
  have hp0 := lem_span_head_incl PF PH hS hp hspan h1 h2 hs1 hs2 hm hw0 (hwin s₀ hs2) hconjF
    hconjH hcorner (hsrcIncl s₀ hs1 hs2)
  have hcorM : blk (antiT L) ((M - s₀) * p) ((M - s₀) * p) (w + 1) 0 (Fin.last w) ≠ 0 := by
    rw [hcorK s₀ hs2]; exact hcorner
  have hp0' := lem_span_head_incl_minus PF PH hS hp hspan h1 h2 (by omega : 1 ≤ M - s₀)
    (by omega : M - s₀ < M) hm hw0 (hwin _ (by omega)) hconjF hconjH hcorM
    (hsrcIncl (M - s₀) (by omega) (by omega))
  obtain ⟨-, -, -, -, -, hC0, -⟩ := hp0
  obtain ⟨-, -, -, -, -, -, hD0⟩ := hp0'
  have e1 := he hC0
  have e2 := he hD0
  -- the first-row differences at the index `i`
  have hWi : (M - i) < M := by omega
  have hmain : ∃ ri ri' : Fin (w + 1) → LambdaField,
      Bp i - blk (projOp m L jtSeries) 0 0 (w + 1) = Matrix.vecMulVec (e0 w) ri ∧
      blk (projOp m (antiT L) jtSeries) ((M - i) * p) ((M - i) * p) (w + 1) -
        blk (projOp m (antiT L) jtSeries) 0 0 (w + 1) = Matrix.vecMulVec (e0 w) ri' := by
    rcases hci with hc | hc
    · have q1 := lem_span_head_incl PF PH hS hp hspan h1 h2 hi1 hi2 hm hw0 (hwin i hi2) hconjF
        hconjH hc (hsrcIncl i hi1 hi2)
      have hcM : blk (antiT L) ((M - i) * p) ((M - i) * p) (w + 1) 0 (Fin.last w) ≠ 0 := by
        rw [hcorK i hi2]; exact hc
      have q2 := lem_span_head_incl_minus PF PH hS hp hspan h1 h2 (by omega : 1 ≤ M - i) hWi hm hw0
        (hwin _ hWi) hconjF hconjH hcM (hsrcIncl (M - i) (by omega) hWi)
      obtain ⟨-, -, -, -, -, q1c, -⟩ := q1
      obtain ⟨-, -, -, -, -, -, q2d⟩ := q2
      exact ⟨_, _, he q1c, he q2d⟩
    · have q1 := lem_span_head_incl_minus PF PH hS hp hspan h1 h2 hi1 hi2 hm hw0 (hwin i hi2)
        hconjF hconjH hc (hsrcIncl i hi1 hi2)
      have hcM : blk L ((M - i) * p) ((M - i) * p) (w + 1) 0 (Fin.last w) ≠ 0 := by
        rw [← hcorK' i hi2]; exact hc
      have q2 := lem_span_head_incl PF PH hS hp hspan h1 h2 (by omega : 1 ≤ M - i) hWi hm hw0
        (hwin _ hWi) hconjF hconjH hcM (hsrcIncl (M - i) (by omega) hWi)
      obtain ⟨-, -, -, -, -, q1c, -⟩ := q1
      obtain ⟨-, -, -, -, -, -, q2d⟩ := q2
      exact ⟨_, _, he q1c, he q2d⟩
  obtain ⟨ri, ri', hri, hri'⟩ := hmain
  have hstar0 := hstar s₀ hs1 hs2
  have hra : ∃ ra : Fin (w + 1) → LambdaField,
      A - blk (projOp m L jtSeries) 0 0 (w + 1) = Matrix.vecMulVec (e0 w) ra := by
    refine ⟨fun b => blk (projOp m L jtSeries) (s₀ * p) (s₀ * p) (w + 1) 0 b - c * rhoRow w W b, ?_⟩
    have : A - blk (projOp m L jtSeries) 0 0 (w + 1) =
        (Bp s₀ - blk (projOp m L jtSeries) 0 0 (w + 1)) - c • E0 w W := by
      simp only [A]; abel
    rw [this]
    have e1' : Bp s₀ - blk (projOp m L jtSeries) 0 0 (w + 1) =
        Matrix.vecMulVec (e0 w) (blk (projOp m L jtSeries) (s₀ * p) (s₀ * p) (w + 1) 0) := e1
    rw [e1']
    ext i j
    simp [E0, Matrix.vecMulVec_apply, mul_sub]
    ring
  have hrb : ∃ rb : Fin (w + 1) → LambdaField,
      adj (gram w W) A - blk (projOp m (antiT L) jtSeries) 0 0 (w + 1) =
        Matrix.vecMulVec (e0 w) rb := by
    refine ⟨fun b => blk (projOp m (antiT L) jtSeries) ((M - s₀) * p) ((M - s₀) * p) (w + 1) 0 b -
      c * rhoRow w W b, ?_⟩
    have : adj (gram w W) A - blk (projOp m (antiT L) jtSeries) 0 0 (w + 1) =
        (blk (projOp m (antiT L) jtSeries) ((M - s₀) * p) ((M - s₀) * p) (w + 1) -
          blk (projOp m (antiT L) jtSeries) 0 0 (w + 1)) - c • E0 w W := by
      simp only [A]
      rw [adj_sub, adj_smul, adj_E0 hW, ← hstar0]; abel
    rw [this, e2]
    ext i j
    simp [E0, Matrix.vecMulVec_apply, mul_sub]
    ring
  obtain ⟨ra, hra⟩ := hra
  obtain ⟨rb, hrb⟩ := hrb
  exact xzero_of_first_row hW A (Bp i) _ _ _ ri ri' ra rb (hstar i hi1 hi2) hri hri' hra hrb

end SkewRestorationClock.Operators
