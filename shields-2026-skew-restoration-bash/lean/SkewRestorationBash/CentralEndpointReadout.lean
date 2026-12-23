/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CentralNativeDiagonals

/-!
# Native end windows in the original direction

The reflected prefix measures the far central flags in the original
reading by swapping rows and columns. It does not assert a reflection
identity for the two own `Q` operators.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewAreaInduction (profileBetaDiagram)
open SkewCoframeRigidity.Coframe (CohField rowPos colPos rowPos_cast colPos_cast)

private theorem proper_row_mem_rotate {r : ℕ} (P : Profile r) (k : ℤ) :
    k ∈ Set.range (P.rotate.xi ∘ Fin.succ) ↔
      P.xi 0 - k ∈ Set.range (P.zeta ∘ Fin.castSucc) := by
  constructor
  · rintro ⟨i, hi⟩
    change P.rotate.xi i.succ = k at hi
    rw [P.xi_rotate, Fin.rev_succ] at hi
    refine ⟨i.rev, ?_⟩
    change P.zeta i.rev.castSucc = _
    omega
  · rintro ⟨i, hi⟩
    change P.zeta i.castSucc = P.xi 0 - k at hi
    refine ⟨i.rev, ?_⟩
    change P.rotate.xi i.rev.succ = k
    rw [P.xi_rotate, Fin.rev_succ, Fin.rev_rev]
    omega

private theorem proper_col_mem_rotate {r : ℕ} (P : Profile r) (k : ℤ) :
    k ∈ Set.range (P.rotate.zeta ∘ Fin.castSucc) ↔
      P.xi 0 - k ∈ Set.range (P.xi ∘ Fin.succ) := by
  constructor
  · rintro ⟨i, hi⟩
    change P.rotate.zeta i.castSucc = k at hi
    rw [P.zeta_rotate, Fin.rev_castSucc] at hi
    refine ⟨i.rev, ?_⟩
    change P.xi i.rev.succ = _
    omega
  · rintro ⟨i, hi⟩
    change P.xi i.succ = P.xi 0 - k at hi
    refine ⟨i.rev, ?_⟩
    change P.rotate.zeta i.rev.castSucc = k
    rw [P.zeta_rotate, Fin.rev_castSucc, Fin.rev_rev]
    omega

private theorem row_pos_int_mem {r : ℕ} (P : Profile r) (k : ℕ) :
    k ∈ Set.range (rowPos (profileBetaDiagram P)) ↔
      (k : ℤ) ∈ Set.range (P.xi ∘ Fin.succ) := by
  have he (i : Fin r) : (rowPos (profileBetaDiagram P) i : ℤ) = P.xi i.succ := by
    have h := rowPos_cast (profileBetaDiagram P) i
    change _ = P.xi i.succ - P.zeta (Fin.last r) at h
    rwa [P.zeta_last, sub_zero] at h
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (he i).symm.trans (congrArg (fun n : ℕ => (n : ℤ)) hi)⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Int.ofNat_injective ((he i).trans hi)⟩

private theorem col_pos_int_mem {r : ℕ} (P : Profile r) (k : ℕ) :
    k ∈ Set.range (colPos (profileBetaDiagram P)) ↔
      (k : ℤ) ∈ Set.range (P.zeta ∘ Fin.castSucc) := by
  have he (i : Fin r) : (colPos (profileBetaDiagram P) i : ℤ) = P.zeta i.castSucc := by
    have h := colPos_cast (profileBetaDiagram P) i
    change _ = P.zeta i.castSucc - P.zeta (Fin.last r) at h
    rwa [P.zeta_last, sub_zero] at h
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (he i).symm.trans (congrArg (fun n : ℕ => (n : ℤ)) hi)⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Int.ofNat_injective ((he i).trans hi)⟩

/-- Reflect the same complete native prefix back to the actual far central
window. Both returned flag equalities are at the original absolute positions;
no equality of coframes in opposite directions is used. -/
theorem central_terminal_original_flags {r s M p w : ℕ} (hM : 0 < M)
    (P : Profile r) (Y : Profile s)
    (hP : P.xi 0 = ((M * p + w : ℕ) : ℤ)) (hY : Y.xi 0 = ((p + w : ℕ) : ℤ))
    (hsync : ∀ k < p,
      (k ∈ Set.range (rowPos (profileBetaDiagram P.rotate)) ↔
        k ∈ Set.range (rowPos (profileBetaDiagram Y.rotate))) ∧
      (k ∈ Set.range (colPos (profileBetaDiagram P.rotate)) ↔
        k ∈ Set.range (colPos (profileBetaDiagram Y.rotate)))) :
    ∀ x : ℕ, w < x → x < p →
      ((((M - 1) * p + x : ℕ) : ℤ) ∈ Set.range (P.xi ∘ Fin.succ) ↔
        (x : ℤ) ∈ Set.range (Y.xi ∘ Fin.succ)) ∧
      ((((M - 1) * p + x : ℕ) : ℤ) ∈ Set.range (P.zeta ∘ Fin.castSucc) ↔
        (x : ℤ) ∈ Set.range (Y.zeta ∘ Fin.castSucc)) := by
  intro x hx hxp
  let k := p + w - x
  have hk : k < p := by dsimp [k]; omega
  have hfac : (M - 1) * p + p = M * p := by
    calc
      _ = (M - 1 + 1) * p := by rw [Nat.add_mul, one_mul]
      _ = _ := by rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hM)]
  have hfar : P.xi 0 - (k : ℤ) = (((M - 1) * p + x : ℕ) : ℤ) := by
    rw [hP]
    have hbase : k + x = p + w := by dsimp [k]; omega
    have hcast := congrArg (fun n : ℕ => (n : ℤ)) hfac
    have hcast' := congrArg (fun n : ℕ => (n : ℤ)) hbase
    push_cast at hcast hcast' ⊢
    omega
  have hnear : Y.xi 0 - (k : ℤ) = (x : ℤ) := by
    rw [hY]
    have hbase : k + x = p + w := by dsimp [k]; omega
    have hcast := congrArg (fun n : ℕ => (n : ℤ)) hbase
    push_cast at hcast ⊢
    omega
  have hrow := (hsync k hk).1
  have hcol := (hsync k hk).2
  rw [row_pos_int_mem, row_pos_int_mem, proper_row_mem_rotate, proper_row_mem_rotate,
    hfar, hnear] at hrow
  rw [col_pos_int_mem, col_pos_int_mem, proper_col_mem_rotate, proper_col_mem_rotate,
    hfar, hnear] at hcol
  exact ⟨hcol, hrow⟩

end SkewRestorationBash
