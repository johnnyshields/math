/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymBlockInverse
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLowerBoard

/-!
# Boards with a zero cut have a polynomial physical inverse

A gap board of the raw matrix with a square cut is block triangular in the cut order.  The only
entry involving the pole letter lies in the off-diagonal block, so the diagonal blocks are
lower-field matrices and the inverse is a polynomial matrix in the pole variable.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial
open SkewAreaInduction (PhysicalCoframeField physicalCoframeLetters)

variable {w : ℕ}
local notation "Kp" => PhysicalCoframeField
local notation "Low" => markedCapLowerField w

theorem board_physicalInverse_polynomial_of_cut
    (B : OrdinaryGapBoard (rawBeforePole w : Matrix (Fin (w + 1)) (Fin (w + 1)) Kp))
    (hcut : B.HasZeroCut) :
    ∃ Ph : Matrix (Fin (w + 1)) (Fin (w + 1)) Low[X],
      B.physicalInverse = Ph.map (markedCapRawEval w) := by
  classical
  obtain ⟨Lc, hL0, hLw, e, hc⟩ := hcut
  let ev := markedCapRawEval w
  let φ : Low →+* Kp := algebraMap Low Kp
  have hφ : ∀ l, ev (C l) = φ l := fun l => by simp [ev, markedCapRawEval, φ]
  have hX : ev X = physicalCoframeLetters w := by simp [ev, markedCapRawEval]
  let pos : B.rows → ℕ := fun i => (i.1 : Fin (w + 1)).val
  let M : Matrix B.rows B.rows Low[X] := Matrix.of fun i k =>
    if (i.1 = Fin.last w ∧ (e k).1 = 0) then X
    else C (markedCapLowerRaw w ((i.1 : ℤ) - (e k).1))
  have hMmap : M.map ev = ((rawBeforePole w : Matrix (Fin (w + 1)) (Fin (w + 1)) Kp).submatrix
      (Function.Embedding.subtype _) (Function.Embedding.subtype _)).submatrix id e := by
    apply Matrix.ext
    intro i k
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply, M]
    by_cases hcorner : (i.1 = Fin.last w ∧ (e k).1 = 0)
    · rw [if_pos hcorner, hX]
      obtain ⟨h1, h2⟩ := hcorner
      change _ = (rawBeforePole w : Matrix (Fin (w + 1)) (Fin (w + 1)) Kp) i.1 (e k).1
      rw [h1, h2]
      unfold rawBeforePole
      rw [Shields.toeplitzLower_apply]
      simp
    · rw [if_neg hcorner, hφ]
      exact (rawBeforePole_entry_lower i.1 (e k).1 hcorner).symm
  let b : B.rows → ℕ := fun i => if pos i < Lc then 1 else 0
  have hbt : M.BlockTriangular b := by
    intro i k hlt
    have hk : ¬ pos k < Lc := by
      by_contra hh
      have : b k = 1 := if_pos hh
      have : b i ≤ 1 := by simp only [b]; split_ifs <;> omega
      simp only [b] at hlt
      split_ifs at hlt <;> omega
    have hi : pos i < Lc := by
      by_contra hh
      simp only [b] at hlt
      split_ifs at hlt <;> omega
    have hek : ¬ (e k).1.val < Lc := fun h' => hk ((hc k).mpr h')
    have hne : ¬ (i.1 = Fin.last w ∧ (e k).1 = 0) := by
      rintro ⟨h1, -⟩
      have : pos i = w := by simp only [pos, h1, Fin.val_last]
      omega
    simp only [M, Matrix.of_apply, if_neg hne]
    have hneg : ((i.1 : ℤ) - (e k).1) < 0 := by
      have : (i.1 : Fin (w + 1)).val < (e k).1.val := by simp only [pos] at hi; omega
      omega
    rw [markedCapLowerRaw, dif_neg (by omega), if_neg (by omega), map_zero]
  have hblock : ∀ a, ∃ M₀ : Matrix {i // b i = a} {i // b i = a} Low,
      M.toSquareBlock b a = M₀.map (C : Low →+* Low[X]) := by
    intro a
    refine ⟨Matrix.of fun i k => markedCapLowerRaw w ((i.1.1.1 : ℤ) - (e k.1).1), ?_⟩
    apply Matrix.ext
    intro i k
    simp only [Matrix.toSquareBlock_def, Matrix.submatrix_apply, Matrix.map_apply, Matrix.of_apply,
      M]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have hi := i.2
    have hk := k.2
    have hpi : pos i.1 = w := by simp only [pos, h1, Fin.val_last]
    have hpk : pos k.1 < Lc := by
      rw [show pos k.1 = (k.1.1 : Fin (w + 1)).val from rfl]
      have h0 : ((e k.1).1 : Fin (w + 1)).val = 0 := by rw [h2]; rfl
      exact (hc k.1).mpr (show ((e k.1).1 : Fin (w + 1)).val < Lc by omega)
    simp only [b] at hi hk
    split_ifs at hi hk <;> omega
  have hprod : M.map ev * B.inverse.submatrix e id = 1 := by
    rw [hMmap]
    apply Matrix.ext
    intro i j
    have h1 := congrArg (fun A : Matrix B.rows B.rows Kp => A i j) B.raw_mul_inverse
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id] at h1 ⊢
    rw [Equiv.sum_comp e (fun c => (rawBeforePole w : Matrix (Fin (w + 1)) (Fin (w + 1)) Kp)
      ((Function.Embedding.subtype _) i) ((Function.Embedding.subtype _) c) * B.inverse c j)]
    exact h1
  obtain ⟨N, hN⟩ := polynomial_inverse_of_blockTriangular ev φ hφ M b hbt hblock _ hprod
  have hInv : B.inverse = (N.submatrix e.symm id).map ev := by
    apply Matrix.ext
    intro c j
    have := congrFun (congrFun hN (e.symm c)) j
    simpa using this
  refine ⟨embeddedNegativeInverse (Function.Embedding.subtype _) (Function.Embedding.subtype _)
    (N.submatrix e.symm id), ?_⟩
  rw [embeddedNegativeInverse_map', ← hInv]
  rfl

end SkewRestorationBash
