-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckAllJ.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckAllJ.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckAllJ.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckUnfurled
import SkewRibbonRecognition.Comparison.LandingStageC3Bridge

/-!
# The cutoff family `J_a` of `ph:all-J` at a landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:all-J` and `ph:gradient`: the family
`J_a = ∑_D C_{a,D} R_{D+a-1}` of `ph:all-J` includes the term `D + a = 1`, whose coefficient is
`K_a` and whose letter is `R_0`.  At the returned coordinates of a landing,
`genMap (allJ V V' a) = J_a^{unf} + K_a R_0`, where `J_a^{unf}` is the unfurled current in the
positive letters.

* `sum_Icc_int`, `sum_Icc_zero`: the integer flag windows as natural-number ranges.
* `absAdj_zero_row`, `absAdj_top_col`: the absent flags `j = 0` and `k = M` carry zero entries.
* `genMap_allJ`: `genMap (allJ V V' a) = unfJ + K_a R_0` for `1 ≤ a`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Endpoints Comparison SkewCoframeRigidity.Coframe Matrix

namespace LineTail

theorem sum_Icc_int {G : Type*} [AddCommMonoid G] (g : ℤ → G) (a M : ℕ) (hg : g M = 0) :
    ∑ k ∈ Finset.Icc (a : ℤ) M, g k = ∑ k ∈ Finset.range M, if a ≤ k then g (k : ℤ) else 0 := by
  have himg : Finset.Icc (a : ℤ) M =
      (Finset.filter (fun k => a ≤ k) (Finset.range (M + 1))).image (Nat.cast : ℕ → ℤ) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      omega
  rw [himg, Finset.sum_image (fun x _ y _ h => by exact_mod_cast h), Finset.sum_filter,
    Finset.sum_range_succ]
  simp only [hg]
  by_cases h : a ≤ M <;> simp [h]

theorem sum_Icc_zero {G : Type*} [AddCommMonoid G] (g : ℤ → G) (M : ℕ) (hg : g 0 = 0) :
    ∑ j ∈ Finset.Icc (0 : ℤ) M, g j = ∑ j ∈ Finset.Icc 1 M, g (j : ℤ) := by
  have himg : Finset.Icc (0 : ℤ) M = (Finset.range (M + 1)).image (Nat.cast : ℕ → ℤ) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨z.toNat, by omega, by omega⟩
    · rintro ⟨k, h1, rfl⟩
      omega
  rw [himg, Finset.sum_image (fun x _ y _ h => by exact_mod_cast h), Finset.sum_range_succ']
  have h0 : g ((0 : ℕ) : ℤ) = 0 := by simpa using hg
  rw [h0, add_zero]
  have := Finset.sum_Ico_eq_sum_range (fun j : ℕ => g (j : ℤ)) 1 (M + 1)
  rw [show Finset.Icc 1 M = Finset.Ico 1 (M + 1) from rfl, this]
  simp [add_comm]

variable (L : LandingData) (s : ℕ)

theorem absAdj_zero_row {n : ℕ} (P : Profile n) (k : ℤ) : absAdj P 0 k = 0 :=
  absAdj_eq_zero_of_not_xi P _ (fun ⟨i, hi⟩ => by have := P.xi_pos i; omega)

theorem absAdj_top_col {n : ℕ} (P : Profile n) (j : ℤ) : absAdj P j (P.xi 0) = 0 :=
  absAdj_eq_zero_of_not_zeta P _ (fun ⟨l, hl⟩ => by
    have h1 := P.xi_sub_zeta 0
    have h2 := P.r_pos 0
    have h3 := P.zeta_strictAnti.antitone (Fin.zero_le l)
    have h4 := P.xi_sub_zeta l
    have h5 := P.r_pos l
    have h6 := P.xi_strictAnti.antitone (Fin.zero_le l)
    omega)

theorem landingLetter_split (l : ℤ) :
    landingLetter L s l = (if 1 ≤ l then landingR L l.toNat else 0) +
      (if l = 0 then landingR0 L s else 0) := by
  by_cases h1 : 1 ≤ l
  · rw [landingLetter_pos L s h1, if_pos h1, if_neg (by omega), add_zero]
  · by_cases h0 : l = 0
    · subst h0
      simp [landingLetter, coherentLetter, landingR0]
    · have hn : l < 0 := by omega
      simp [landingLetter, coherentLetter, hn, h1, h0]

theorem allJ_core {F : Type*} [CommRing F] (D : ℕ → ℕ → F) (R : ℤ → F) (R0 : F) (M a : ℕ) :
    -∑ k ∈ Finset.range M, (if a ≤ k then ∑ j ∈ Finset.Icc 1 M,
        D j k * (R ((j : ℤ) - k + a - 1) + (if (j : ℤ) - k + a - 1 = 0 then R0 else 0)) else 0)
      = unfJ D R M a + (-∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
          (if (j : ℤ) - k = 1 - (a : ℤ) then D j k else 0)) * R0 := by
  unfold unfJ
  have e1 : ∀ k ∈ Finset.range M, (if a ≤ k then ∑ j ∈ Finset.Icc 1 M,
        D j k * (R ((j : ℤ) - k + a - 1) + (if (j : ℤ) - k + a - 1 = 0 then R0 else 0)) else 0)
      = (∑ j ∈ Finset.Icc 1 M, (if a ≤ k then D j k * R ((j : ℤ) - k + a - 1) else 0)) +
        (∑ j ∈ Finset.Icc 1 M, (if (j : ℤ) - k = 1 - (a : ℤ) then D j k else 0)) * R0 := by
    intro k _
    by_cases hk : a ≤ k
    · simp only [hk, if_true, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      by_cases h : (j : ℤ) - k = 1 - (a : ℤ)
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]; simp
    · simp only [hk, if_false]
      have : ∀ j ∈ Finset.Icc 1 M, (if (j : ℤ) - k = 1 - (a : ℤ) then D j k else 0) = 0 := by
        intro j hj
        have := Finset.mem_Icc.mp hj
        rw [if_neg (by omega)]
      rw [Finset.sum_eq_zero this]; simp
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_comm (f := fun (k j : ℕ) => if a ≤ k then D j k * R ((j : ℤ) - k + a - 1) else 0),
    Finset.sum_comm (f := fun (k j : ℕ) => if (j : ℤ) - k = 1 - (a : ℤ) then D j k else 0)]
  ring

/-- **`J_a` of `ph:all-J` at a landing** is the unfurled current in the positive letters plus the
`D + a = 1` term `K_a R_0`. -/
theorem genMap_allJ (a : ℕ) :
    genMap L s (allJ (cellProfile L.V).2 (cellProfile L.V').2 (a : ℤ)) =
      unfJ (landingArray L s) (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M a
        + landingK L s a * landingR0 L s := by
  have h1 := span_eq_xi_zero L.connV
  set P := (cellProfile L.V).2
  set P' := (cellProfile L.V').2
  have hM : P.xi 0 = L.M := h1.symm
  have hM' : P'.xi 0 = L.M := by
    have h2 := span_eq_xi_zero L.connV'
    rw [← h2]; have := L.span_eq; unfold LandingData.M; exact_mod_cast this.symm
  unfold allJ
  rw [hM]
  rw [map_neg]
  simp only [map_sum, map_mul]
  have hD : ∀ j k : ℤ, genMap L s (adjDiff P P' j k) =
      evalOne (landingEv L s) (absAdj P j k - absAdj P' j k) := fun j k => genMap_adjDiffZ L s j k
  simp only [hD, genMap_letterOf]
  have hLL : ∀ l, evalOne (landingEv L s) (coherentLetter l) = landingLetter L s l := fun l => rfl
  simp only [hLL]
  have hg0 : ∀ j : ℤ, evalOne (landingEv L s) (absAdj P j (L.M : ℤ) - absAdj P' j (L.M : ℤ)) = 0 := by
    intro j
    have e1 := absAdj_top_col P j
    have e2 := absAdj_top_col P' j
    rw [hM] at e1; rw [hM'] at e2
    rw [e1, e2]; simp
  rw [sum_Icc_int (fun k : ℤ => ∑ j ∈ Finset.Icc (0 : ℤ) L.M,
      evalOne (landingEv L s) (absAdj P j k - absAdj P' j k) *
        landingLetter L s (j - k + a - 1)) a L.M (by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hg0, zero_mul])]
  have hj : ∀ k : ℤ, ∑ j ∈ Finset.Icc (0 : ℤ) L.M,
      evalOne (landingEv L s) (absAdj P j k - absAdj P' j k) *
        landingLetter L s (j - k + a - 1) =
      ∑ j ∈ Finset.Icc 1 L.M, evalOne (landingEv L s) (absAdj P j k - absAdj P' j k) *
        landingLetter L s (j - k + a - 1) := fun k => by
    rw [sum_Icc_zero (fun j : ℤ => evalOne (landingEv L s) (absAdj P j k - absAdj P' j k) *
      landingLetter L s (j - k + a - 1)) L.M (by simp [absAdj_zero_row])]
  simp only [hj]
  simp only [landingLetter_split]
  have h := allJ_core (landingArray L s) (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0)
    (landingR0 L s) L.M a
  unfold landingK
  refine Eq.trans ?_ h
  refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
  split_ifs
  · refine Finset.sum_congr rfl fun j _ => ?_
    rfl
  · rfl

end LineTail

end SkewRibbonRecognition
