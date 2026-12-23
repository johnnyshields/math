/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.MvPolynomial.Eval
import SkewRestorationBash.EmbeddedInverse

/-!
# Terminal residuals and ordered incidence

For `a12terminal:terminal-row` and `a12terminal:spectrum`, the last residual is
computed using the actual square inverse. Equality of the two weak solves on the
terminal hyperplane gives the full rank-one identity and classifies the actual
row and column flags. This is the local consumer; it does not assert the original
parent has supplied the inclusive physical coframe packet or its terminal cuts.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

section Terminal

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

private def flagInclusion (s : Finset ι) : (s : Type _) ↪ ι :=
  ⟨Subtype.val, Subtype.val_injective⟩

private abbrev select (s : Finset ι) : Matrix s ι K :=
  (1 : Matrix ι ι K).submatrix Subtype.val id

private abbrev includeFlags (s : Finset ι) : Matrix ι s K :=
  (1 : Matrix ι ι K).submatrix id Subtype.val

/-- The complete negative inverse on the retained physical rows `I` and columns `C`. -/
def terminalWeakInverse (I C : Finset ι) (B : Matrix C I K) : Matrix ι ι K :=
  embeddedNegativeInverse (flagInclusion I) (flagInclusion C) B

omit [Fintype ι] in
private theorem terminalWeakInverse_eq (I C : Finset ι) (B : Matrix C I K) :
    terminalWeakInverse I C B = -(includeFlags C * B * select I) := by
  change -((select C).transpose * B * select I) = _
  rw [Matrix.transpose_submatrix, Matrix.transpose_one]

private theorem select_mul_terminal {J : Type*} (s : Finset ι) (A : Matrix ι J K) :
    select s * A = A.submatrix Subtype.val id := by
  simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
    Matrix.one_submatrix_mul (fun i : s => i.val) (Equiv.refl ι) A

private theorem mul_include_terminal {J : Type*} (s : Finset ι) (A : Matrix J ι K) :
    A * includeFlags s = A.submatrix id Subtype.val := by
  simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
    Matrix.mul_submatrix_one (Equiv.refl ι) (fun i : s => i.val) A

private theorem terminal_restricted_raw (H : Matrix ι ι K) (I C : Finset ι) :
    select I * H * includeFlags C = H.submatrix Subtype.val Subtype.val := by
  simp only [select_mul_terminal, mul_include_terminal, Matrix.submatrix_submatrix,
    Function.comp_id, Function.id_comp]

omit [Fintype ι] in
private theorem terminal_input_zero (I C : Finset ι) (B : Matrix C I K)
    {j : ι} (hj : j ∉ I) (i : ι) : terminalWeakInverse I C B i j = 0 := by
  rw [terminalWeakInverse_eq, Matrix.neg_apply]
  suffices (includeFlags C * B * select I : Matrix ι ι K) i j = 0 by rw [this, neg_zero]
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  have h : (select I : Matrix I ι K) l j = 0 :=
    Matrix.one_apply_ne (fun he => hj (by
      change (l : ι) = j at he
      rw [← he]
      exact l.property))
  rw [h, mul_zero]

omit [Fintype ι] in
private theorem terminal_output_zero (I C : Finset ι) (B : Matrix C I K)
    {i : ι} (hi : i ∉ C) (j : ι) : terminalWeakInverse I C B i j = 0 := by
  rw [terminalWeakInverse_eq, Matrix.mul_assoc, Matrix.neg_apply]
  suffices (includeFlags C * (B * select I) : Matrix ι ι K) i j = 0 by rw [this, neg_zero]
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  have h : (includeFlags C : Matrix ι C K) i l = 0 :=
    Matrix.one_apply_ne (fun he => hi (by
      change i = (l : ι) at he
      rw [he]
      exact l.property))
  rw [h, zero_mul]

private theorem raw_mul_terminal_at_row (H : Matrix ι ι K) (I C : Finset ι)
    (B : Matrix C I K)
    (hB : H.submatrix (Subtype.val : I → ι) (Subtype.val : C → ι) * B = (1 : Matrix I I K))
    (i : I) (j : ι) :
    (H * terminalWeakInverse I C B) i.val j = -(1 : Matrix ι ι K) i.val j := by
  have h : select I * (H * terminalWeakInverse I C B) = -select I := by
    rw [terminalWeakInverse_eq, Matrix.mul_neg, Matrix.mul_neg]
    congr 1
    calc
      _ = ((select I * H * includeFlags C) * B) * select I := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [terminal_restricted_raw, hB, Matrix.one_mul]
  rw [select_mul_terminal] at h
  exact congrArg (fun (A : Matrix I ι K) => A i j) h

private theorem terminal_mul_raw_at_col (H : Matrix ι ι K) (I C : Finset ι)
    (B : Matrix C I K)
    (hB : B * H.submatrix (Subtype.val : I → ι) (Subtype.val : C → ι) = (1 : Matrix C C K))
    (i : ι) (j : C) :
    (terminalWeakInverse I C B * H) i j.val = -(1 : Matrix ι ι K) i j.val := by
  have h : (terminalWeakInverse I C B * H) * includeFlags C = -includeFlags C := by
    rw [terminalWeakInverse_eq, Matrix.neg_mul, Matrix.neg_mul]
    congr 1
    calc
      _ = includeFlags C * (B * (select I * H * includeFlags C)) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [terminal_restricted_raw, hB, Matrix.mul_one]
  rw [mul_include_terminal] at h
  exact congrArg (fun (A : Matrix ι C K) => A i j) h

omit [Fintype ι] in
private theorem terminal_input_mem [Finite ι] (H : Matrix ι ι K) (I C : Finset ι)
    (B : Matrix C I K)
    (hB : H.submatrix (Subtype.val : I → ι) (Subtype.val : C → ι) * B = (1 : Matrix I I K))
    {j : ι} (hj : j ∈ I) : ∃ i, terminalWeakInverse I C B i j ≠ 0 := by
  let := Fintype.ofFinite ι
  by_contra! hz
  have he := raw_mul_terminal_at_row H I C B hB (⟨j, hj⟩ : I) j
  change (H * terminalWeakInverse I C B) j j = -(1 : Matrix ι ι K) j j at he
  rw [Matrix.one_apply_eq, Matrix.mul_apply, Finset.sum_eq_zero (fun i _ => by rw [hz i, mul_zero])]
    at he
  exact (neg_ne_zero.mpr one_ne_zero) he.symm

omit [Fintype ι] in
private theorem terminal_output_mem [Finite ι] (H : Matrix ι ι K) (I C : Finset ι)
    (B : Matrix C I K)
    (hB : B * H.submatrix (Subtype.val : I → ι) (Subtype.val : C → ι) = (1 : Matrix C C K))
    {i : ι} (hi : i ∈ C) : ∃ j, terminalWeakInverse I C B i j ≠ 0 := by
  let := Fintype.ofFinite ι
  by_contra! hz
  have he := terminal_mul_raw_at_col H I C B hB i (⟨i, hi⟩ : C)
  change (terminalWeakInverse I C B * H) i i = -(1 : Matrix ι ι K) i i at he
  rw [Matrix.one_apply_eq, Matrix.mul_apply, Finset.sum_eq_zero (fun j _ => by rw [hz j, zero_mul])]
    at he
  exact (neg_ne_zero.mpr one_ne_zero) he.symm

/-- The terminal residual row `e_wᵀ + e_wᵀ H P`, with the entire weak solution `P`. -/
def terminalResidual (H P : Matrix ι ι K) (w : ι) : ι → K :=
  (1 + H * P).row w

/-- The full terminal row applies to the actual incoming column plus its entire weak solve. -/
theorem terminalResidual_apply (H P : Matrix ι ι K) (w : ι) (v : ι → K) :
    terminalResidual H P w ⬝ᵥ v = v w + (H *ᵥ (P *ᵥ v)) w := by
  change ((1 + H * P) *ᵥ v) w = _
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Pi.add_apply]

/-- The true terminal entry is one; all other entries outside the old input rows vanish.
The old input row set includes all genuine coincident flags. -/
theorem terminalResidual_support (H : Matrix ι ι K) (I C : Finset ι) (B : Matrix C I K)
    {w : ι} (hw : w ∉ I) :
    terminalResidual H (terminalWeakInverse I C B) w w = 1 ∧
      ∀ j ∉ insert w I, terminalResidual H (terminalWeakInverse I C B) w j = 0 := by
  have hzero (j : ι) (hj : j ∉ I) : (H * terminalWeakInverse I C B) w j = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [terminal_input_zero I C B hj, mul_zero]
  constructor
  · change (1 : Matrix ι ι K) w w + (H * terminalWeakInverse I C B) w w = 1
    rw [Matrix.one_apply_eq, hzero w hw, add_zero]
  · intro j hj
    have hne : w ≠ j := fun h => hj (h ▸ Finset.mem_insert_self w I)
    have hnot : j ∉ I := fun h => hj (Finset.mem_insert_of_mem h)
    change (1 : Matrix ι ι K) w j + (H * terminalWeakInverse I C B) w j = 0
    rw [Matrix.one_apply_ne hne, hzero j hnot, zero_add]

omit [DecidableEq ι] in
/-- A modular equality of the two solves, expressed on the hyperplane of the complete
terminal residual, gives the actual rank-one difference. The column is unique. -/
theorem terminal_rank_one_of_hyperplane (P Q : Matrix ι ι K) (r : ι → K) {w : ι}
    (hrw : r w = 1) (hPw : ∀ i, P i w = 0)
    (h : ∀ v : ι → K, r ⬝ᵥ v = 0 → Q *ᵥ v = P *ᵥ v) :
    (∀ i j, Q i j = P i j + Q i w * r j) ∧
      ∀ u : ι → K, (∀ i j, Q i j = P i j + u i * r j) → u = Q.col w := by
  classical
  have hs (j : ι) : r ⬝ᵥ Pi.single j (1 : K) = r j := by
    simp [dotProduct, Pi.single_apply, mul_ite]
  constructor
  · intro i j
    have he := h (Pi.single j 1 - r j • Pi.single w 1) (by
      rw [dotProduct_sub, dotProduct_smul, hs, hs, hrw, smul_eq_mul, mul_one, sub_self])
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_single_one, Matrix.mulVec_single_one, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one] at he
    have hi := congrFun he i
    change Q i j - r j * Q i w = P i j - r j * P i w at hi
    rw [hPw i, mul_zero, sub_zero] at hi
    rw [sub_eq_iff_eq_add] at hi
    simpa only [mul_comm] using hi
  · intro u hu
    funext i
    have hi := hu i w
    rw [hPw i, hrw, mul_one, zero_add] at hi
    exact hi.symm

/-- Local forward incidence in `a12terminal:spectrum`. The actual observed weak squares
are the unchanged lists, replacement of one old input row by the true terminal row,
or addition of that row and exactly one new output column. No rank-one or incidence
conclusion is an assumption: the input is equality on the terminal hyperplane. -/
theorem terminal_incidence_of_hyperplane (H : Matrix ι ι K) (I C I' C' : Finset ι)
    (B : Matrix C I K) (B' : Matrix C' I' K) {w : ι} (hw : w ∉ I)
    (hsq : I.card = C.card) (hsq' : I'.card = C'.card)
    (hAB : H.submatrix (Subtype.val : I → ι) (Subtype.val : C → ι) * B = (1 : Matrix I I K))
    (hBA : B * H.submatrix (Subtype.val : I → ι) (Subtype.val : C → ι) = (1 : Matrix C C K))
    (hAB' : H.submatrix (Subtype.val : I' → ι) (Subtype.val : C' → ι) * B' = (1 : Matrix I' I' K))
    (hBA' : B' * H.submatrix (Subtype.val : I' → ι) (Subtype.val : C' → ι) = (1 : Matrix C' C' K))
    (h : ∀ v : ι → K,
      terminalResidual H (terminalWeakInverse I C B) w ⬝ᵥ v = 0 →
      terminalWeakInverse I' C' B' *ᵥ v = terminalWeakInverse I C B *ᵥ v) :
    (I' = I ∧ C' = C) ∨
      (∃ i ∈ I, I' = insert w (I.erase i) ∧ C' = C) ∨
      ∃ c ∉ C, I' = insert w I ∧ C' = insert c C := by
  let P := terminalWeakInverse I C B
  let Q := terminalWeakInverse I' C' B'
  let r := terminalResidual H P w
  obtain ⟨hrw, hrs⟩ := terminalResidual_support H I C B hw
  have hu := (terminal_rank_one_of_hyperplane P Q r hrw (terminal_input_zero I C B hw) h).1
  have hir : I' ⊆ insert w I := by
    intro j hj
    by_contra ha
    obtain ⟨i, hi⟩ := terminal_input_mem H I' C' B' hAB' hj
    have hP : P i j = 0 := terminal_input_zero I C B
      (fun hj => ha (Finset.mem_insert_of_mem hj)) i
    have hrzero : r j = 0 := hrs j ha
    apply hi
    change Q i j = 0
    rw [hu, hP, hrzero, mul_zero, add_zero]
  have hcr : C ⊆ C' := by
    intro i hi
    by_contra ha
    obtain ⟨j, hj⟩ := terminal_output_mem H I C B hBA hi
    have hQ (j : ι) : Q i j = 0 := terminal_output_zero I' C' B' ha j
    have he := hu i j
    rw [hQ j, hQ w, zero_mul, add_zero] at he
    exact hj he.symm
  by_cases hw' : w ∈ I'
  · by_cases hi : I ⊆ I'
    · have hI : I' = insert w I :=
        Finset.Subset.antisymm hir (Finset.insert_subset_iff.mpr ⟨hw', hi⟩)
      have hcsize : C'.card = C.card + 1 := by
        rw [← hsq', hI, Finset.card_insert_of_notMem hw, hsq]
      obtain ⟨c, hc', hc⟩ : ∃ c, c ∈ C' ∧ c ∉ C := by
        by_contra! hnone
        have := Finset.card_le_card (show C' ⊆ C from fun x hx => hnone x hx)
        omega
      exact Or.inr (Or.inr ⟨c, hc, hI, (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hc', hcr⟩)
        (by rw [Finset.card_insert_of_notMem hc, hcsize])).symm⟩)
    · obtain ⟨i, hiI, hi'⟩ : ∃ i, i ∈ I ∧ i ∉ I' := by
        by_contra! hnone
        exact hi (fun x hx => hnone x hx)
      obtain ⟨j, hj⟩ := terminal_input_mem H I C B hAB hiI
      have hri : r i ≠ 0 := by
        intro hz
        have he := hu j i
        have hQi : Q j i = 0 := terminal_input_zero I' C' B' hi' j
        rw [hQi, hz, mul_zero, add_zero] at he
        exact hj he.symm
      have hC : C' = C := by
        apply Finset.Subset.antisymm _ hcr
        intro x hx
        by_contra hxc
        have hP (j : ι) : P x j = 0 := terminal_output_zero I C B hxc j
        have hQ : Q x i = 0 := terminal_input_zero I' C' B' hi' x
        have he := hu x i
        rw [hQ, hP, zero_add] at he
        have hz := (mul_eq_zero.mp he.symm).resolve_right hri
        obtain ⟨j, hj⟩ := terminal_output_mem H I' C' B' hBA' hx
        apply hj
        change Q x j = 0
        rw [hu, hP, hz, zero_mul, add_zero]
      have hIsub : I' ⊆ insert w (I.erase i) := by
        intro x hx
        rcases Finset.mem_insert.mp (hir hx) with rfl | hxi
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨fun he => hi' (he ▸ hx), hxi⟩)
      have hIcard : (insert w (I.erase i)).card = I'.card := by
        rw [Finset.card_insert_of_notMem (fun hx => hw (Finset.mem_of_mem_erase hx)),
          Finset.card_erase_of_mem hiI, hsq', hC, ← hsq]
        have := Finset.card_pos.mpr ⟨i, hiI⟩
        omega
      exact Or.inr (Or.inl ⟨i, hiI,
        Finset.eq_of_subset_of_card_le hIsub hIcard.le, hC⟩)
  · have he (i j : ι) : Q i j = P i j := by
      have hz : Q i w = 0 := terminal_input_zero I' C' B' hw' i
      rw [hu, hz, zero_mul, add_zero]
    have hi : I ⊆ I' := by
      intro j hj
      by_contra hn
      obtain ⟨i, hi⟩ := terminal_input_mem H I C B hAB hj
      exact hi ((he i j).symm.trans (terminal_input_zero I' C' B' hn i))
    have hi' : I' ⊆ I := by
      intro j hj
      exact (Finset.mem_insert.mp (hir hj)).resolve_left (fun h => hw' (h ▸ hj))
    have hc' : C' ⊆ C := by
      intro i hi
      by_contra hn
      obtain ⟨j, hj⟩ := terminal_output_mem H I' C' B' hBA' hi
      exact hj ((he i j).trans (terminal_output_zero I C B hn j))
    exact Or.inl ⟨Finset.Subset.antisymm hi' hi, Finset.Subset.antisymm hc' hcr⟩

/-- A linear response written in independent coordinates of the effective incoming
column. In the physical proof these are affine coordinates obtained from the
preceding constant-one coframe. -/
noncomputable def terminalLinearForm (a : ι → K) : MvPolynomial ι K :=
  ∑ i, MvPolynomial.C (a i) * MvPolynomial.X i

omit [DecidableEq ι] in
private theorem terminalLinearForm_eval (a v : ι → K) :
    MvPolynomial.eval v (terminalLinearForm a) = a ⬝ᵥ v := by
  simp [terminalLinearForm, dotProduct]

omit [DecidableEq ι] in
/-- A rowwise linear divisibility receipt in the effective creation variables
implies equality on the terminal hyperplane. No nonzero pivot is canceled at the
physical selected prime. -/
theorem terminal_hyperplane_of_linear_dvd (P Q : Matrix ι ι K) (r : ι → K)
    (h : ∀ i, terminalLinearForm r ∣ terminalLinearForm (fun j => Q i j - P i j))
    (v : ι → K) (hv : r ⬝ᵥ v = 0) : Q *ᵥ v = P *ᵥ v := by
  funext i
  obtain ⟨f, hf⟩ := h i
  have hzero := congrArg (MvPolynomial.eval v) hf
  rw [map_mul, terminalLinearForm_eval, terminalLinearForm_eval, hv, zero_mul] at hzero
  apply sub_eq_zero.mp
  simpa only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib] using hzero

/-- The rank-one identity in `a12terminal:spectrum` follows directly from the
linear-polynomial divisibility receipt, using the actual weak baseline inverse. -/
theorem terminal_rank_one_of_linear_dvd (H : Matrix ι ι K) (I C : Finset ι)
    (B : Matrix C I K) (Q : Matrix ι ι K) {w : ι} (hw : w ∉ I)
    (h : let P := terminalWeakInverse I C B
         let r := terminalResidual H P w
         ∀ i, terminalLinearForm r ∣ terminalLinearForm (fun j => Q i j - P i j)) :
    let P := terminalWeakInverse I C B
    let r := terminalResidual H P w
    ∃! u : ι → K, ∀ i j, Q i j = P i j + u i * r j := by
  dsimp only at h ⊢
  have hrw := (terminalResidual_support H I C B hw).1
  obtain ⟨he, hu⟩ := terminal_rank_one_of_hyperplane (terminalWeakInverse I C B) Q
    (terminalResidual H (terminalWeakInverse I C B) w) hrw (terminal_input_zero I C B hw)
    (terminal_hyperplane_of_linear_dvd _ _ _ h)
  exact ⟨Q.col w, he, hu⟩

/-- A linear response in the original selected raws, including the full affine
incoming column from the preceding coframe. -/
noncomputable def terminalAffineForm (G : Matrix ι ι K) (b a : ι → K) : MvPolynomial ι K :=
  ∑ i, MvPolynomial.C (a i) *
    (MvPolynomial.C (b i) + terminalLinearForm (G.row i))

omit [DecidableEq ι] in
private theorem terminalAffineForm_eval (G : Matrix ι ι K) (b a x : ι → K) :
    MvPolynomial.eval x (terminalAffineForm G b a) = a ⬝ᵥ (b + G *ᵥ x) := by
  simp only [terminalAffineForm, map_sum, map_mul, map_add, MvPolynomial.eval_C,
    terminalLinearForm_eval, dotProduct, Pi.add_apply, Matrix.mulVec, Matrix.row]

/-- The affine modular packet is sufficient before changing coordinates. The inverse
of the preceding coframe multiplier tests every effective vector, not just the axes
of the original raw alphabet. -/
theorem terminal_hyperplane_of_affine_dvd (G : (Matrix ι ι K)ˣ)
    (b r : ι → K) (P Q : Matrix ι ι K)
    (h : ∀ i, terminalAffineForm (↑G : Matrix ι ι K) b r ∣
      terminalAffineForm (↑G : Matrix ι ι K) b (fun j => Q i j - P i j))
    (v : ι → K) (hv : r ⬝ᵥ v = 0) : Q *ᵥ v = P *ᵥ v := by
  let x := (↑G⁻¹ : Matrix ι ι K) *ᵥ (v - b)
  have hmap : b + (↑G : Matrix ι ι K) *ᵥ x = v := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    abel
  funext i
  obtain ⟨f, hf⟩ := h i
  have hzero := congrArg (MvPolynomial.eval x) hf
  rw [map_mul, terminalAffineForm_eval, terminalAffineForm_eval, hmap, hv, zero_mul] at hzero
  apply sub_eq_zero.mp
  simpa only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib] using hzero

/-- Consume the affine modular observation on the two actual weak squares. The
conclusion identifies their ordered incidence sets, not just a combined rank. -/
theorem terminal_incidence_of_affine_dvd (H : Matrix ι ι K) (I C I' C' : Finset ι)
    (B : Matrix C I K) (B' : Matrix C' I' K) {w : ι} (hw : w ∉ I)
    (hsq : I.card = C.card) (hsq' : I'.card = C'.card)
    (hAB : H.submatrix (Subtype.val : I → ι) (Subtype.val : C → ι) * B = (1 : Matrix I I K))
    (hBA : B * H.submatrix (Subtype.val : I → ι) (Subtype.val : C → ι) = (1 : Matrix C C K))
    (hAB' : H.submatrix (Subtype.val : I' → ι) (Subtype.val : C' → ι) * B' = (1 : Matrix I' I' K))
    (hBA' : B' * H.submatrix (Subtype.val : I' → ι) (Subtype.val : C' → ι) = (1 : Matrix C' C' K))
    (G : (Matrix ι ι K)ˣ) (b : ι → K)
    (h : let P := terminalWeakInverse I C B
         let Q := terminalWeakInverse I' C' B'
         let r := terminalResidual H P w
         ∀ i, terminalAffineForm (↑G : Matrix ι ι K) b r ∣
           terminalAffineForm (↑G : Matrix ι ι K) b (fun j => Q i j - P i j)) :
    (I' = I ∧ C' = C) ∨
      (∃ i ∈ I, I' = insert w (I.erase i) ∧ C' = C) ∨
      ∃ c ∉ C, I' = insert w I ∧ C' = insert c C := by
  exact terminal_incidence_of_hyperplane H I C I' C' B B' hw hsq hsq'
    hAB hBA hAB' hBA' (terminal_hyperplane_of_affine_dvd G b _ _ _ h)

end Terminal

end SkewRestorationBash
