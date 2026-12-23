-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CofacePlacement.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CofacePlacement.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CofacePlacement.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.CofaceP

/-!
# Cell placement of the coface numerators

The cut profiles in `ph:coface-data` embed into the original diagram by explicit diagonal
translations, not just by a comparison of their areas.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

private theorem placed_cells {n m c : ℕ} (P : Profile n) (S : Profile m) (f : Fin (m + 1) → Fin (n + 1))
    (hf : ∀ i, (f i).val = c + i.val) (hx : ∀ i, S.xi i ≤ P.xi (f i))
    (hy : ∀ i, P.zeta (f i) ≤ S.zeta i) :
    translate ((c : ℤ), (c : ℤ)) S.cells ⊆ P.cells := by
  intro z hz
  rw [mem_translate] at hz
  obtain ⟨i, hi, hlo, hhi⟩ := Profile.mem_cells.mp hz
  have hix : (f i : ℤ) = (c : ℤ) + i.val := by exact_mod_cast hf i
  rcases z with ⟨x, y⟩
  change (i : ℤ) = x - c at hi
  change _ ≤ y - (c : ℤ) at hlo
  change y - (c : ℤ) < _ at hhi
  exact Profile.mem_cells.mpr ⟨f i, by omega, by have := hy i; omega, by have := hx i; omega⟩

/-- The column-deletion child is the actual cut on the rows below the starting cut. -/
theorem cofaceG_placed {c m : ℕ} (P : Profile (c + (m + 1))) (S : Profile m) (k : Fin (m + 1))
    (hx : S.xi = fun i => properRows P (Fin.natAdd c i))
    (hy : S.zeta = dropAppendZero (fun j => properCols P (Fin.natAdd c j)) k) :
    translate ((c : ℤ) + 1, (c : ℤ) + 1) S.cells ⊆ P.cells := by
  have h := placed_cells (c := c+1) P S (fun i => (Fin.natAdd c i).succ) (by intro i; simp; omega)
  apply h
  · intro i
    rw [hx]; rfl
  · intro i
    rw [hy, dropAppendZero]
    split_ifs with hi
    · have hle : (Fin.natAdd c (k.succAbove ⟨i.val, hi⟩)).castSucc ≤ (Fin.natAdd c i).succ := by
        rw [Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.val_natAdd, Fin.val_natAdd]
        by_cases hlt : (⟨i.val, hi⟩ : Fin m).castSucc < k
        · rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.val_castSucc]
          simp
        · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hlt), Fin.val_succ]
          rw [← Nat.add_assoc]
      change P.zeta _ ≤ P.zeta _
      exact P.zeta_strictAnti.antitone hle
    · have e : (Fin.natAdd c i).succ = Fin.last (c + (m + 1)) := Fin.ext (by simp; omega)
      rw [e, P.zeta_last]

/-- The row-insertion coface is cut on the actual retained rows of the parent. -/
theorem cofaceP_placed {c m : ℕ} (P : Profile (c + m)) (S : Profile m) (a : ℤ) (p : Fin (m + 1))
    (hx : S.xi = sortedRows (fun i => properRows P (Fin.natAdd c i)) a p)
    (hy : S.zeta = borderedCols (fun j => properCols P (Fin.natAdd c j)))
    (ha : a < P.xi 0) (hc : ∀ i : Fin (c + m), i.val < c → a < properCols P i)
    (hp : ∀ i : Fin m, i.val < p.val ↔ a < properRows P (Fin.natAdd c i)) :
    translate ((c : ℤ), (c : ℤ)) S.cells ⊆ P.cells := by
  apply placed_cells (c := c) P S (Fin.natAdd c) (by intro i; simp)
  · intro i
    rw [hx]
    by_cases hi : i.val < p.val
    · rw [sortedRows_of_lt _ _ _ _ hi (by omega)]
      apply P.xi_strictAnti.antitone
      simp [Fin.le_def]
    · by_cases he : i = p
      · rw [he, sortedRows_self]
        by_cases hp0 : p.val = 0
        · by_cases hc0 : c = 0
          · have e : Fin.natAdd c p = 0 := Fin.ext (by simp [hc0, hp0])
            rw [e]; exact ha.le
          · let j : Fin (c + m) := ⟨c-1, by omega⟩
            have e : j.succ = Fin.natAdd c p := Fin.ext (by simp [j, hp0]; omega)
            exact ((hc j (by dsimp [j]; omega)).le.trans (properCols_le_rows P j)).trans_eq
              (congrArg P.xi e)
        · let j : Fin m := ⟨p.val-1, by omega⟩
          have e : (Fin.natAdd c j).succ = Fin.natAdd c p := Fin.ext (by simp [j]; omega)
          exact ((hp j).mp (by dsimp [j]; omega)).le.trans_eq (congrArg P.xi e)
      · have hi' : p.val < i.val := by have ne : i.val ≠ p.val := fun h => he (Fin.ext h); omega
        rw [sortedRows_of_gt _ _ _ _ hi' (by omega)]
        let j : Fin m := ⟨i.val - 1, by omega⟩
        have e : (Fin.natAdd c j).succ = Fin.natAdd c i := Fin.ext (by simp [j]; omega)
        exact (congrArg P.xi e).le
  · intro i
    rw [hy, borderedCols_apply]
    split_ifs with hi
    · let j : Fin m := ⟨i.val, hi⟩
      have e : Fin.natAdd c i = (Fin.natAdd c j).castSucc := Fin.ext (by simp [j])
      exact (congrArg P.zeta e).le
    · have e : Fin.natAdd c i = Fin.last (c + m) := Fin.ext (by simp; omega)
      rw [e, P.zeta_last]

end SkewRibbonRecognition
