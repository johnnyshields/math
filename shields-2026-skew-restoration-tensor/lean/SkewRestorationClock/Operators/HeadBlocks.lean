/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadBlocks.lean (prime occurrences)
import SkewRestorationClock.Operators.HeadsPolar
import SkewRestorationClock.Operators.Edge
import SkewRestorationClock.Operators.Border

/-!
# Heads and `lem:include`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:include`) and the head blocks of `sec:ribbon-outer`.

**Inclusion of support pairs.**  Let `L_A`, `L_B` be padded inverses of the selections `(I_A, C_A)`,
`(I_B, C_B)` of one matrix `M`, with `a ∉ C_A`.  If `I_A ⊆ I_B` ("the internal rows include the
proper initial rows") and `C_B ⊆ C_A ∪ {a}` ("the internal columns belong to the initial list with
`a` restored"), then the difference of the two solves is a multiple of the initial creation column
`u_A = e_a - L_A M[·, a]`: `L_B = L_A + u_A ⊗ (e_a^T L_B)` (`include_core`).

**`lem:include`.**  With the global multipliers `U = 1 - L_A H`, `V = H U` (`U` is the initial head's
own `U`), the heads `B = M_{1/U} L_B M_V` and `A = M_{1/U} L_A M_V` of the Toeplitz matrix
`M = M_H` satisfy `B - A = e f`, `f = e_0^T B` (`lem_include`), `e = coeffVec 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix Finset

section Core

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
  {M : Matrix n n K} {LA LB : Matrix n n K} {CA IA CB IB : Finset n} {a : n}

theorem mul_right_delta {L : Matrix n n K} {C I : Finset n} (h : IsPaddedInverse M L C I)
    {i' : n} (hi' : i' ∈ I) (i : n) : (M * L) i' i = if i' = i then 1 else 0 := by
  by_cases hi : i ∈ I
  · rw [h.mul_apply_right, h.right i' hi' i hi]
  · rw [h.mul_apply_right, Finset.sum_eq_zero, if_neg]
    · exact fun e => hi (e ▸ hi')
    · intro c _; rw [h.col_eq_zero c i hi, mul_zero]

/-- The difference of the two solves is a multiple of the initial creation column. -/
theorem include_core (hA : IsPaddedInverse M LA CA IA) (hB : IsPaddedInverse M LB CB IB)
    (hI : IA ⊆ IB) (hC : CB ⊆ insert a CA) (ha : a ∉ CA) :
    LB = LA + Matrix.vecMulVec (borderU M LA a) (LB a) := by
  ext c i
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply]
  set u := borderU M LA a with hu
  set w : n → K := fun c => (LB c i - LA c i) - LB a i * u c with hw
  have hLAa : LA a i = 0 := hA.row_eq_zero a ha i
  have hs : ∀ c ∉ insert a CA, w c = 0 := by
    intro c hc
    rw [Finset.mem_insert, not_or] at hc
    have hcB : c ∉ CB := fun h => by
      rcases Finset.mem_insert.mp (hC h) with e | e
      · exact hc.1 e
      · exact hc.2 e
    simp [hw, hu, hB.row_eq_zero c hcB i, hA.row_eq_zero c hc.2 i,
      borderU_eq_zero a hA.row_eq_zero hc.2 hc.1]
  have hwa : w a = 0 := by
    simp [hw, hLAa, hu, borderU_a a hA.row_eq_zero ha]
  have hwC : ∀ c ∉ CA, w c = 0 := by
    intro c hc
    by_cases hca : c = a
    · rw [hca]; exact hwa
    · exact hs c (by rw [Finset.mem_insert, not_or]; exact ⟨hca, hc⟩)
  have hMw : ∀ i' ∈ IA, ∑ c, M i' c * w c = 0 := by
    intro i' hi'
    have e1 : ∑ c, M i' c * w c = ∑ c, M i' c * LB c i - ∑ c, M i' c * LA c i -
        LB a i * ∑ c, M i' c * u c := by
      simp only [hw, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      refine congrArg₂ _ rfl ?_
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [e1, sum_mul_borderU_of_mem a hA hi', mul_zero, sub_zero]
    have h1 := mul_right_delta hB (hI hi') i
    have h2 := mul_right_delta hA hi' i
    simp only [Matrix.mul_apply] at h1 h2
    rw [h1, h2, sub_self]
  have hwz : ∀ c, w c = 0 := by
    intro c
    by_cases hc : c ∈ CA
    · have e : w c = ∑ c', (LA * M) c c' * w c' := by
        rw [Finset.sum_eq_single c]
        · rw [hA.mul_apply_left, hA.left c hc c hc, if_pos rfl, one_mul]
        · intro c' _ hne
          by_cases hc' : c' ∈ CA
          · rw [hA.mul_apply_left, hA.left c hc c' hc', if_neg (Ne.symm hne), zero_mul]
          · rw [hwC c' hc', mul_zero]
        · exact fun h => absurd (Finset.mem_univ c) h
      rw [e]
      have e2 : ∑ c', (LA * M) c c' * w c' = ∑ i', LA c i' * ∑ c', M i' c' * w c' := by
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun i' _ => by ring
      rw [e2]
      refine Finset.sum_eq_zero fun i' _ => ?_
      by_cases hi' : i' ∈ IA
      · rw [hMw i' hi', mul_zero]
      · rw [hA.col_eq_zero c i' hi', zero_mul]
    · exact hwC c hc
  have := hwz c
  simp only [hw] at this
  linear_combination this

end Core

section Include

variable {K : Type*} [Field K] {w : ℕ}

/-- The first row of `M_g L` vanishes when the first row of `L` does. -/
theorem first_row_projOpOf (L : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (H U : K⟦X⟧)
    (h : ∀ j, L 0 j = 0) (j : Fin (w + 1)) : projOpOf L H U 0 j = 0 := by
  unfold projOpOf
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : (mulMat w U⁻¹ * L) 0 k = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l = 0
    · subst hl; simp [h]
    · have : ¬ ((l : ℕ) ≤ ((0 : Fin (w + 1)) : ℕ)) := by
        intro hh; exact hl (Fin.ext (by simpa using hh))
      simp [mulMat_apply, this, hl]
  rw [this, zero_mul]

/-- **`lem:include`**: if the internal selection includes the initial rows and its columns lie in
the initial list with `0` restored, the internal head differs from the initial head by `e f`,
`f` the first row of the internal head. -/
theorem lem_include {H : K⟦X⟧} {LA LB : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    {CA IA CB IB : Finset (Fin (w + 1))} (hA : IsPaddedInverse (mulMat w H) LA CA IA)
    (hB : IsPaddedInverse (mulMat w H) LB CB IB) (hI : IA ⊆ IB) (hC : CB ⊆ insert 0 CA)
    (h0 : 0 ∉ CA) :
    projOpOf LB H (unitU w LA H) - projOpOf LA H (unitU w LA H) =
      Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) (projOpOf LB H (unitU w LA H) 0) := by
  have hU0 : constantCoeff (unitU w LA H) ≠ 0 := by
    rw [constantCoeff_unitU LA H (hA.row_eq_zero 0 h0)]; exact one_ne_zero
  have hcore := include_core hA hB hI hC h0
  rw [borderU_eq_unitU] at hcore
  have hdiff : projOpOf LB H (unitU w LA H) - projOpOf LA H (unitU w LA H) =
      Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧))
        (LB 0 ᵥ* mulMat w (H * unitU w LA H)) := by
    unfold projOpOf
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, show LB - LA = Matrix.vecMulVec
      (coeffVec w (unitU w LA H)) (LB 0) from sub_eq_iff_eq_add'.mpr hcore, Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul, mulMat_mulVec, PowerSeries.inv_mul_cancel _ hU0]
  have hA0 : ∀ j, projOpOf LA H (unitU w LA H) 0 j = 0 :=
    first_row_projOpOf LA H _ (fun j => hA.row_eq_zero 0 h0 j)
  have hrow : (LB 0 ᵥ* mulMat w (H * unitU w LA H)) = projOpOf LB H (unitU w LA H) 0 := by
    ext j
    have := congrFun (congrFun hdiff 0) j
    simp only [Matrix.sub_apply, hA0, sub_zero, Matrix.vecMulVec_apply] at this
    rw [coeffVec_one_eq_single] at this
    simpa using this.symm
  rw [hdiff, hrow]

end Include

section Blocks

variable {K : Type*} [Field K] {m : ℕ}

/-- **A cut at `d`** for a matrix `L` on `Fin (m + 1)` (`L k l`: output `k`, input `l`): no entry
from an input at or after `d` to an output before `d`.  This is the block triangularity of a padded
inverse at a cut of the selection. -/
def IsCut (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (d : ℕ) : Prop :=
  ∀ k l : ℕ, k < d → d ≤ l → ext L k l = 0

/-- The diagonal block of a Toeplitz matrix on a window is the Toeplitz matrix of the window. -/
theorem blk_mulMat_diag (g : K⟦X⟧) {a w : ℕ} (hw : a + (w + 1) ≤ m + 1) :
    blk (mulMat m g) a a (w + 1) = mulMat w g := by
  ext i j
  simp only [blk, Matrix.of_apply, ext_mulMat, mulMat_apply]
  have hi := i.2
  by_cases h : (j : ℕ) ≤ i
  · simp only [show a + (j : ℕ) ≤ a + i ∧ a + (i : ℕ) < m + 1 by omega, and_self, h, ↓reduceIte,
      show a + (i : ℕ) - (a + j) = (i : ℕ) - j by omega]
  · simp only [h, ↓reduceIte, show ¬ (a + (j : ℕ) ≤ a + i ∧ a + (i : ℕ) < m + 1) by omega]

/-- **The head block of `P = M_{1/U} L M_V` at a window with cuts on both sides** is
`M^{(w)}_{1/U} L[J,J] M^{(w)}_V`: the principal block `B_i = P[J_i, J_i]` uses the local block of
`L` and the original multipliers truncated to the window length. -/
theorem blk_projOpOf (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H U : K⟦X⟧) {a w : ℕ}
    (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) :
    blk (projOpOf L H U) a a (w + 1) =
      mulMat w U⁻¹ * blk L a a (w + 1) * mulMat w (H * U) := by
  unfold projOpOf
  have e1 : blk (mulMat m U⁻¹ * L * mulMat m (H * U)) a a (w + 1) =
      blk (mulMat m U⁻¹ * L) a a (w + 1) * blk (mulMat m (H * U)) a a (w + 1) := by
    refine block_mul _ _ _ _ _ _ hw fun i j k hk => ?_
    rcases hk with hk | hk
    · rw [ext_mulMat (g := H * U) k (a + j)]
      have : ¬ (a + (j : ℕ) ≤ k ∧ k < m + 1) := by omega
      rw [if_neg this, mul_zero]
    · have : ext (mulMat m U⁻¹ * L) (a + i) k = 0 := by
        rw [ext_mul]
        refine Finset.sum_eq_zero fun l hl => ?_
        by_cases hlk : l ≤ a + i
        · rw [hc2 l k (by omega) (by omega), mul_zero]
        · rw [ext_mulMat (g := U⁻¹) (a + i) l]
          have : ¬ (l ≤ a + (i : ℕ) ∧ a + (i : ℕ) < m + 1) := fun h => hlk h.1
          rw [if_neg this, zero_mul]
      rw [this, zero_mul]
  have e2 : blk (mulMat m U⁻¹ * L) a a (w + 1) =
      blk (mulMat m U⁻¹) a a (w + 1) * blk L a a (w + 1) := by
    refine block_mul _ _ _ _ _ _ hw fun i j k hk => ?_
    rcases hk with hk | hk
    · rw [hc1 k (a + j) hk (by omega), mul_zero]
    · rw [ext_mulMat (g := U⁻¹) (a + i) k]
      have : ¬ (k ≤ a + (i : ℕ) ∧ a + (i : ℕ) < m + 1) := by omega
      rw [if_neg this, zero_mul]
  rw [e1, e2, blk_mulMat_diag _ hw, blk_mulMat_diag _ hw]

/-- The window embedding `j ↦ a + j`. -/
def winEmb (a w : ℕ) (hw : a + (w + 1) ≤ m + 1) (j : Fin (w + 1)) : Fin (m + 1) :=
  ⟨a + j, by have := j.2; omega⟩

theorem winEmb_injective (a w : ℕ) (hw : a + (w + 1) ≤ m + 1) :
    Function.Injective (winEmb (m := m) a w hw) := fun i j h => by
  have := congrArg Fin.val h
  simp only [winEmb] at this
  exact Fin.ext (by omega)

theorem blk_apply_win (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {a w : ℕ}
    (hw : a + (w + 1) ≤ m + 1) (i j : Fin (w + 1)) :
    blk L a a (w + 1) i j = L (winEmb a w hw i) (winEmb a w hw j) := by
  simp only [blk, Matrix.of_apply]
  exact ext_fin L (winEmb a w hw i) (winEmb a w hw j)

/-- Sums over a selection restricted to the window. -/
theorem sum_window {a w : ℕ} (hw : a + (w + 1) ≤ m + 1) (S : Finset (Fin (m + 1)))
    (f : Fin (m + 1) → K) (hf : ∀ i ∈ S, i ∉ Set.range (winEmb a w hw) → f i = 0) :
    ∑ i ∈ S, f i = ∑ j ∈ Finset.univ.filter (fun j => winEmb a w hw j ∈ S), f (winEmb a w hw j) := by
  rw [← Finset.sum_image (f := f) (s := Finset.univ.filter (fun j => winEmb a w hw j ∈ S))
    (g := winEmb a w hw) (fun x _ y _ h => winEmb_injective a w hw h)]
  symm
  apply Finset.sum_subset
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp hj).2
  · intro i hiS hi
    refine hf i hiS fun ⟨j, hj⟩ => hi (Finset.mem_image.mpr ⟨j, ?_, hj⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hj]; exact hiS

/-- **The principal block of a padded inverse with cuts on both sides is the padded inverse of the
local square**: the selected columns and rows of the window, shifted to `[0, w]`. -/
theorem isPaddedInverse_blk {H : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m H) L C I) {a w : ℕ}
    (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) :
    IsPaddedInverse (mulMat w H) (blk L a a (w + 1))
      (Finset.univ.filter fun j => winEmb a w hw j ∈ C)
      (Finset.univ.filter fun j => winEmb a w hw j ∈ I) where
  row_eq_zero c hc i := by
    rw [blk_apply_win]
    exact hL.row_eq_zero _ (by simpa using hc) _
  col_eq_zero c i hi := by
    rw [blk_apply_win]
    exact hL.col_eq_zero _ _ (by simpa using hi)
  left c hc c' hc' := by
    have hM : ∀ j c', mulMat m H (winEmb a w hw j) (winEmb a w hw c') = mulMat w H j c' := by
      intro j c'
      have := congrFun (congrFun (blk_mulMat_diag H hw) j) c'
      rwa [blk_apply_win] at this
    have hc0 := (Finset.mem_filter.mp hc).2
    have hc0' := (Finset.mem_filter.mp hc').2
    have g := hL.left _ hc0 _ hc0'
    rw [sum_window hw I (fun i => L (winEmb a w hw c) i * mulMat m H i (winEmb a w hw c'))
      (fun i _ hi => by
        by_cases hlt : (i : ℕ) < a
        · have : ¬ ((winEmb a w hw c' : Fin (m + 1)) : ℕ) ≤ (i : ℕ) := by
            simp only [winEmb]; omega
          simp [mulMat_apply, this]
        · have hge : a + (w + 1) ≤ (i : ℕ) := by
            by_contra hh
            exact hi ⟨⟨(i : ℕ) - a, by omega⟩, Fin.ext (by simp [winEmb]; omega)⟩
          have := hc2 ((winEmb a w hw c : Fin (m + 1)) : ℕ) i
            (by simp only [winEmb]; have := c.2; omega) hge
          rw [ext_fin] at this
          simp [this])] at g
    simp only [hM, (winEmb_injective a w hw).eq_iff] at g
    simpa only [blk_apply_win L hw] using g
  right i hi i' hi' := by
    have hM : ∀ j c', mulMat m H (winEmb a w hw j) (winEmb a w hw c') = mulMat w H j c' := by
      intro j c'
      have := congrFun (congrFun (blk_mulMat_diag H hw) j) c'
      rwa [blk_apply_win] at this
    have hi0 := (Finset.mem_filter.mp hi).2
    have hi0' := (Finset.mem_filter.mp hi').2
    have g := hL.right _ hi0 _ hi0'
    rw [sum_window hw C (fun c => mulMat m H (winEmb a w hw i) c * L c (winEmb a w hw i'))
      (fun c _ hc => by
        by_cases hlt : (c : ℕ) < a
        · have := hc1 c (winEmb a w hw i' : Fin (m + 1)) hlt (by simp only [winEmb]; omega)
          rw [ext_fin] at this
          simp [this]
        · have hge : a + (w + 1) ≤ (c : ℕ) := by
            by_contra hh
            exact hc ⟨⟨(c : ℕ) - a, by omega⟩, Fin.ext (by simp [winEmb]; omega)⟩
          have : ¬ ((c : Fin (m + 1)) : ℕ) ≤ ((winEmb a w hw i : Fin (m + 1)) : ℕ) := by
            simp only [winEmb]; have := i.2; omega
          simp [mulMat_apply, this])] at g
    simp only [hM, (winEmb_injective a w hw).eq_iff] at g
    simpa only [blk_apply_win L hw] using g

/-- Inverses of series agreeing through degree `w` agree through degree `w`. -/
theorem inv_coeff_congr {w : ℕ} {U U' : K⟦X⟧} (h : ∀ n ≤ w, coeff n U = coeff n U')
    (hU : constantCoeff U ≠ 0) : ∀ n ≤ w, coeff n U⁻¹ = coeff n U'⁻¹ := by
  have hU' : constantCoeff U' ≠ 0 := by
    have := h 0 (Nat.zero_le _)
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply] at this
    rw [← this]; exact hU
  have hid : U⁻¹ - U'⁻¹ = U⁻¹ * U'⁻¹ * (U' - U) := by
    have h1 : U * U⁻¹ = 1 := PowerSeries.mul_inv_cancel U hU
    have h2 : U' * U'⁻¹ = 1 := PowerSeries.mul_inv_cancel U' hU'
    linear_combination (-(U⁻¹)) * h2 + U'⁻¹ * h1
  intro n hn
  have : coeff n (U⁻¹ - U'⁻¹) = 0 := by
    rw [hid, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [map_sub, h p.2 (by omega), sub_self, mul_zero]
  rw [map_sub, sub_eq_zero] at this
  exact this

/-- The head block of the global projection is the projection of the local block with the head's
own multipliers, when the global `U` agrees with the initial local `U` through degree `w`. -/
theorem blk_projOpOf_local (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H U : K⟦X⟧) {a w : ℕ}
    (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1)))
    (Uloc : K⟦X⟧) (hU : ∀ n ≤ w, coeff n U = coeff n Uloc) (hU0 : constantCoeff U ≠ 0) :
    blk (projOpOf L H U) a a (w + 1) = projOpOf (blk L a a (w + 1)) H Uloc := by
  rw [blk_projOpOf L H U hw hc1 hc2]
  unfold projOpOf
  have e1 : mulMat w U⁻¹ = mulMat w Uloc⁻¹ := mulMat_congr (inv_coeff_congr hU hU0)
  have e2 : mulMat w (H * U) = mulMat w (H * Uloc) := mulMat_congr fun n hn =>
    coeff_mul_congr (B := w + 1) (fun _ _ => rfl) (fun k hk => hU k (by omega)) (by omega)
  rw [e1, e2]

/-- **`lem:include` for the head blocks of a board.**  `L` is a padded inverse of the proper
square (`0 ∉ C`), with cuts at the window boundaries; the global multiplier `U` agrees with the
initial head's own `U` through degree `w`.  If the internal selection includes the initial rows and
its columns lie in the initial list with `0` restored, then `B_a - B_0 = e f`, `f = e_0^T B_a`. -/
theorem lem_include_blocks {H : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m H) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    {w a : ℕ} (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1)))
    (hc0 : IsCut L (w + 1)) (U : K⟦X⟧)
    (hUU : ∀ n ≤ w, coeff n U = coeff n (unitU w (blk L 0 0 (w + 1)) H))
    (hI : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I) ⊆
      Finset.univ.filter fun j => winEmb a w hw j ∈ I)
    (hC : (Finset.univ.filter fun j => winEmb a w hw j ∈ C) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C)) :
    blk (projOpOf L H U) a a (w + 1) - blk (projOpOf L H U) 0 0 (w + 1) =
      Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) (blk (projOpOf L H U) a a (w + 1) 0) := by
  have hw0 : 0 + (w + 1) ≤ m + 1 := by omega
  have hcut0 : IsCut L 0 := fun k l hk _ => absurd hk (Nat.not_lt_zero _)
  have hA := isPaddedInverse_blk hL hw0 hcut0 (by simpa using hc0)
  have hB := isPaddedInverse_blk hL hw hc1 hc2
  have h0' : (0 : Fin (w + 1)) ∉ (Finset.univ.filter fun j => winEmb 0 w hw0 j ∈ C) := by
    intro h
    exact h0 (by simpa [winEmb] using (Finset.mem_filter.mp h).2)
  have hU0 : constantCoeff U ≠ 0 := by
    have := hUU 0 (Nat.zero_le _)
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_unitU _ _ (hA.row_eq_zero 0 h0')] at this
    rw [this]; exact one_ne_zero
  rw [blk_projOpOf_local L H U hw hc1 hc2 _ hUU hU0,
    blk_projOpOf_local L H U hw0 hcut0 (by simpa using hc0) _ hUU hU0]
  exact lem_include hA hB hI hC h0'

end Blocks

end SkewRestorationClock.Operators
