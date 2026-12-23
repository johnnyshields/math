/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyChild.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.CopyHeads

/-!
# The proper inverse of a component is the child board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:cell-blocks`) with `Grid.firstBorder_block` / `IsChildBoard`: the proper inverse
`compInv L g y` of the component `[g, y]`, `y = g + s`, of the padded inverse `L` of a selection of
`toep n H`, shifted by `g`, is the padded inverse `LY` of the child board of span `s` with the
selection of the proper cell square (`compInv_eq_child`); hence the intrinsic input `U_A`
(`compU`) is the input `unitU s LY H` of the child board (`compU_eq_child`, coefficients through
`s`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Operators SkewRestorationClock.Domino Matrix Finset PowerSeries

variable {K : Type*} [Field K] {n s : ℕ}

theorem compInv_shift_inv {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
    {g y : Fin n} (h : CompData (toep n H) L C I g y) (hy : (y : ℕ) = g + s)
    {CY IY : Finset (Fin (s + 1))}
    (hCY : ∀ x : Fin (s + 1), x ∈ CY ↔
      (⟨g + x, by have := y.2; omega⟩ : Fin n) ∈ (C ∩ Icc g y).erase g)
    (hIY : ∀ x : Fin (s + 1), x ∈ IY ↔
      (⟨g + x, by have := y.2; omega⟩ : Fin n) ∈ (I ∩ Icc g y).erase y) :
    IsPaddedInverse (toep (s + 1) H)
      (Matrix.of fun x z : Fin (s + 1) =>
        compInv L g y ⟨g + x, by have := y.2; omega⟩ ⟨g + z, by have := y.2; omega⟩) CY IY := by
  have hp := h.compInv_isPaddedInverse
  have hM : ∀ k c : Fin (s + 1), toep n H ⟨g + k, by have := y.2; omega⟩
      ⟨g + c, by have := y.2; omega⟩ = toep (s + 1) H k c := by
    intro k c
    rw [toep_apply, toep_apply]
    simp only
    by_cases hc : (c : ℕ) ≤ k
    · rw [if_pos (show (g : ℕ) + (c : ℕ) ≤ (g : ℕ) + (k : ℕ) by omega), if_pos hc]; congr 2; show (g : ℕ) + (k : ℕ) - ((g : ℕ) + (c : ℕ)) = (k : ℕ) - c; omega
    · rw [if_neg (show ¬ ((g : ℕ) + (c : ℕ) ≤ (g : ℕ) + (k : ℕ)) by omega), if_neg hc]
  have hsum : ∀ (T : Finset (Fin n)) (TY : Finset (Fin (s + 1))),
      (∀ x : Fin (s + 1), x ∈ TY ↔ (⟨g + x, by have := y.2; omega⟩ : Fin n) ∈ T) →
      (∀ z ∈ T, g ≤ (z : ℕ) ∧ (z : ℕ) ≤ g + s) → ∀ F : Fin n → K,
      ∑ z ∈ T, F z = ∑ k ∈ TY, F ⟨g + k, by have := y.2; omega⟩ := by
    intro T TY hT hbd F
    symm
    refine Finset.sum_bij (fun k _ => (⟨g + k, by have := y.2; omega⟩ : Fin n)) (fun k hk => (hT k).1 hk)
      (fun a _ b _ hab => Fin.ext (by have := congrArg Fin.val hab; simp only at this; omega))
      (fun z hz => ?_) (fun _ _ => rfl)
    obtain ⟨h1, h2⟩ := hbd z hz
    refine ⟨⟨(z : ℕ) - g, by omega⟩, (hT _).2 ?_, Fin.ext (by simp only; omega)⟩
    have : (⟨g + ((z : ℕ) - g), by omega⟩ : Fin n) = z := Fin.ext (by simp only; omega)
    rw [this]; exact hz
  have hbdI : ∀ z ∈ (I ∩ Icc g y).erase y, g ≤ (z : ℕ) ∧ (z : ℕ) ≤ g + s := by
    intro z hz
    obtain ⟨_, hz2⟩ := Finset.mem_erase.mp hz
    obtain ⟨_, hz3⟩ := Finset.mem_inter.mp hz2
    obtain ⟨a, b⟩ := Finset.mem_Icc.mp hz3
    exact ⟨Fin.le_def.mp a, by have := Fin.le_def.mp b; omega⟩
  have hbdC : ∀ z ∈ (C ∩ Icc g y).erase g, g ≤ (z : ℕ) ∧ (z : ℕ) ≤ g + s := by
    intro z hz
    obtain ⟨_, hz2⟩ := Finset.mem_erase.mp hz
    obtain ⟨_, hz3⟩ := Finset.mem_inter.mp hz2
    obtain ⟨a, b⟩ := Finset.mem_Icc.mp hz3
    exact ⟨Fin.le_def.mp a, by have := Fin.le_def.mp b; omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc i
    exact hp.row_eq_zero _ (fun hm => hc ((hCY c).2 hm)) _
  · intro c i hi
    exact hp.col_eq_zero _ _ (fun hm => hi ((hIY i).2 hm))
  · intro c hc c' hc'
    have := hp.left _ ((hCY c).1 hc) _ ((hCY c').1 hc')
    rw [hsum _ IY hIY hbdI] at this
    simp only [hM] at this
    simp only [Matrix.of_apply]
    refine this.trans ?_
    simp [Fin.ext_iff]
  · intro i hi i' hi'
    have := hp.right _ ((hIY i).1 hi) _ ((hIY i').1 hi')
    rw [hsum _ CY hCY hbdC] at this
    simp only [hM] at this
    simp only [Matrix.of_apply]
    refine this.trans ?_
    simp [Fin.ext_iff]

/-- **The proper inverse of the component, shifted by `g`, is the child board.** -/
theorem compInv_eq_child {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
    {g y : Fin n} (h : CompData (toep n H) L C I g y) (hy : (y : ℕ) = g + s)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) K} {CY IY : Finset (Fin (s + 1))}
    (hY : IsPaddedInverse (toep (s + 1) H) LY CY IY)
    (hCY : ∀ x : Fin (s + 1), x ∈ CY ↔
      (⟨g + x, by have := y.2; omega⟩ : Fin n) ∈ (C ∩ Icc g y).erase g)
    (hIY : ∀ x : Fin (s + 1), x ∈ IY ↔
      (⟨g + x, by have := y.2; omega⟩ : Fin n) ∈ (I ∩ Icc g y).erase y) (x z : Fin (s + 1)) :
    LY x z = compInv L g y ⟨g + x, by have := y.2; omega⟩ ⟨g + z, by have := y.2; omega⟩ := by
  have := hY.unique (compInv_shift_inv h hy hCY hIY)
  exact congrFun (congrFun this x) z

end SkewRestorationClock.Cell
