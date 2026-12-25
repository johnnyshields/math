/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.Histories

/-!
# A nonzero instance of the first failure on each side

Tables on the cycle of length `4` with nonzero ages `3`, `2` satisfying every hypothesis of
`completion_of_histories`, so that its hypotheses are consistent with nonzero profiles.
-/

namespace SkewExistenceAyb.ChangeWords

open Finset

/-- The unknown list of the instance. -/
private def A : Fin 4 → ℚ := ![-1, 1, -1, 1]

/-- The known profile of the instance. -/
private def B : Fin 4 → ℚ := ![-1, 0, 1, 0]

theorem completion_of_histories_witness :
    ∃ F P : ZMod 4 → ℚ, F ≠ 0 ∧ P ≠ 0 ∧ ∃ Fc : ZMod 4 → ℚ,
        (∀ x : ZMod 4, ¬(ZMod.castHom (dvd_refl 4) (ZMod 4) x = 0 ∧
            ZMod.castHom (dvd_refl 4) (ZMod 4) x + ((3 : ℤ) : ZMod 4) = 0) →
          F x = Fc (ZMod.castHom (dvd_refl 4) (ZMod 4) x)) ∧
        (∀ y, Fc y = -Fc (-((3 : ℤ) : ZMod 4) - y)) ∧
        ∀ x y z, x + y + z = -((3 : ℤ) : ZMod 4) - ((2 : ℤ) : ZMod 4) → cyc Fc P x y z = 0 := by
  set F : ZMod 4 → ℚ := (A : Fin 4 → ℚ) with hF
  set P : ZMod 4 → ℚ := (B : Fin 4 → ℚ) with hP
  set U : ℤ → ℤ → ℚ := fun u x => if u = 3 then F x else 0 with hU
  set V : ℤ → ℤ → ℚ := fun v x => if v = 2 then P x else 0 with hV
  have Fodd : ∀ x : ZMod 4, F x = -F (1 - x) := by
    change ∀ x : Fin 4, A x = -A (1 - x)
    intro x
    fin_cases x <;> simp [A]
  have Podd : ∀ x : ZMod 4, P x = -P (2 - x) := by
    change ∀ x : Fin 4, B x = -B (2 - x)
    intro x
    fin_cases x <;> simp [B]
  have eqn : ∀ i j l : ZMod 4, i + j + l = 3 → cyc F P i j l = 0 := by
    change ∀ i j l : Fin 4, i + j + l = 3 →
      A i * (B j + B l) + A j * (B l + B i) + A l * (B i + B j) = 0
    intro i j l e
    have : l = 3 - i - j := by rw [← e]; abel
    subst this
    fin_cases i <;> fin_cases j <;> simp [A, B]
  have least : ∀ s : ZMod 4, (∀ y, P (y + s) = P y) → s = 0 := by
    change ∀ p : Fin 4, (∀ y : Fin 4, B (y + p) = B y) → p = 0
    intro p hp
    have h0 := hp 0
    rw [zero_add] at h0
    fin_cases p <;> simp [B] at h0 ⊢
    norm_num at h0
  have F0 : F ≠ 0 := by
    intro z
    have : F 1 = 0 := congrFun z 1
    change A 1 = 0 at this
    simp [A] at this
  have P0 : P ≠ 0 := by
    intro z
    have : P 2 = 0 := congrFun z 2
    change B 2 = 0 at this
    simp [B] at this
  refine ⟨F, P, F0, P0, ?_⟩
  refine completion_of_histories (n := 4) (g := 4) (dvd_refl 4) U V (M₀ := 0) (hU := 0)
    (hV := 0) (α := 3) (β := 2) (HX := 0) (B := 0) (lo := -20) (hi := 20) (by omega) (by omega)
    (dvd_zero _) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
    ?_ F (fun _ _ => 0) (fun _ _ => 0) P ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ least
  · intro u i
    simp only [hU]
    split_ifs with h
    · subst h
      rw [Fodd]
      congr 2
      push_cast
      rw [show (-3 : ZMod 4) = 1 by decide]
    · rw [neg_zero]
  · intro v i
    simp only [hV]
    split_ifs with h
    · subst h
      rw [Podd]
      congr 2
      push_cast
      rw [show (-2 : ZMod 4) = 2 by decide]
    · rw [neg_zero]
  · intro i j l _ _ _ _ _ _ sum S
    have val : ∀ i j : ℤ, S i j = F i * P j := by
      intro i j
      simp only [S, pairSum]
      rw [sum_eq_single_of_mem (3 : ℤ) (by rw [mem_Icc]; omega)]
      · simp [hU, hV]
      · intro u _ ne
        simp [hU, ne]
    have s : (i : ZMod 4) + j + l = 3 := by
      have := congrArg (fun t : ℤ => (t : ZMod 4)) sum
      push_cast at this
      rw [this]
      decide
    have := eqn _ _ _ s
    unfold cyc at this
    simp only [val]
    linear_combination this
  · intro u hu x nz
    exact absurd (by simp [hU, hu.ne]) nz
  · intro v hv x nz
    exact absurd (by simp [hV, hv.ne]) nz
  · intro x _ _ _
    simp [hU]
  · intro x _ _ _
    simp [hV]
  · intro w hw x _ _ _
    simp [hU, hw.ne']
  · intro w hw x _ _ _
    simp [hV, hw.ne']
  · intro w x _
    exact neg_zero.symm
  · intro w x _
    exact neg_zero.symm
  · intro x _
    rw [Fodd]
    congr 2
  · intro y
    rw [Podd]
    congr 2

end SkewExistenceAyb.ChangeWords
