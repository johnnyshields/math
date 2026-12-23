-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Poles/WeakSign.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Poles/WeakSign.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Poles/WeakSign.lean (dependency closure of the cell admission)
import Mathlib.Tactic.IntervalCases
import SkewRibbonPeriod.Poles.WeakSignBlocks
import SkewRibbonPeriod.Poles.WeakSignCorner

/-!
# Simultaneous negative-lex sign of weak Jacobi--Trudi determinants

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:weak-sign`).

For strictly decreasing lists `X`, `Y` with `X_i ≥ Y_i` the weak determinant `det(h_{X_i-Y_j})` at
`h₀ = 1` has, at the specialization `h_z = -T^{B^z}` with `T` large and `B` exceeding the matrix
size, absolute value at least one and sign `(-1)^{η(X,Y)}`.  The threshold `T₀` depends on the pair
and every larger `T` works, so finitely many determinants share one specialization.

**Differs from the paper's route.**  The paper states the sign of the lexicographically leading
monomial of the polynomial; the content consumed downstream, nonvanishing and simultaneous signs
at one specialization with all denominators nonzero, is proved here directly on the real
specialization.  The lex-leading-monomial clause itself is not formalized.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix

private theorem sq_neg_one_pow (m : ℕ) : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; simp

/-- Dominance of the top-right corner in a connected board. -/
theorem connected_step (B : ℕ) {m : ℕ} (hmB : m + 1 < B) (hm : 1 ≤ m)
    (X Y : Fin (m + 1) → ℤ) (hX : StrictAnti X) (hY : StrictAnti Y)
    (hdiag : ∀ i, Y i < X i)
    (ih : ∃ T₁ : ℝ, 1 ≤ T₁ ∧ ∀ T : ℝ, T₁ ≤ T →
      1 ≤ |(wMat T B (fun i : Fin m => X i.succ) (fun j : Fin m => Y j.castSucc)).det| ∧
      0 < (-1 : ℝ) ^ etaSum (fun i : Fin m => X i.succ) (fun j : Fin m => Y j.castSucc)
        * (wMat T B (fun i : Fin m => X i.succ) (fun j : Fin m => Y j.castSucc)).det) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      1 ≤ |(wMat T B X Y).det| ∧ 0 < (-1 : ℝ) ^ etaSum X Y * (wMat T B X Y).det := by
  obtain ⟨T₁, hT₁, ih⟩ := ih
  refine ⟨max T₁ ((m * m.factorial : ℕ) + 1), le_trans hT₁ (le_max_left _ _), fun T hT => ?_⟩
  have hTa : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hTb : ((m * m.factorial : ℕ) : ℝ) + 1 ≤ T := le_trans (le_max_right _ _) hT
  have hT1 : 1 ≤ T := le_trans hT₁ hTa
  have hT0 : 0 < T := by linarith
  have hB1 : 1 ≤ B := by omega
  obtain ⟨hdet1, hdet2⟩ := ih T hTa
  set A := wMat T B X Y with hA
  set X' : Fin m → ℤ := fun i => X i.succ
  set Y' : Fin m → ℤ := fun j => Y j.castSucc
  set d' := (wMat T B X' Y').det with hd'
  -- the corner label
  set z0 : ℤ := X 0 - Y (Fin.last m) with hz0
  have hz0pos : 0 < z0 := by
    have := hdiag 0
    have h2 : Y (Fin.last m) ≤ Y 0 := hY.antitone (Fin.zero_le _)
    omega
  set e : ℕ := z0.toNat with he
  have he1 : 1 ≤ e := by omega
  have hez : (e : ℤ) = z0 := by omega
  set w : ℕ := e - 1 with hw
  set E : ℝ := T ^ (B ^ w) with hE
  have hE1 : 1 ≤ E := one_le_pow₀ hT1
  have hE0 : 0 < E := by linarith
  -- entry bounds
  have hrow : ∀ j : Fin m, |A 0 j.castSucc| ≤ E := by
    intro j
    apply abs_hR_le hT1 hB1
    have h1 : Y (Fin.last m) < Y j.castSucc := hY (Fin.castSucc_lt_last j)
    change X 0 - Y j.castSucc ≤ ((e - 1 : ℕ) : ℤ)
    omega
  have hminor : ∀ j : Fin (m + 1), ∀ r c : Fin m,
      |(A.submatrix Fin.succ j.succAbove) r c| ≤ E := by
    intro j r c
    apply abs_hR_le hT1 hB1
    have h1 : X r.succ < X 0 := hX (Fin.succ_pos r)
    have h2 : Y (Fin.last m) ≤ Y (j.succAbove c) := hY.antitone (Fin.le_last _)
    change X r.succ - Y (j.succAbove c) ≤ ((e - 1 : ℕ) : ℤ)
    omega
  have hminor_det : ∀ j : Fin (m + 1),
      |(A.submatrix Fin.succ j.succAbove).det| ≤ m.factorial * E ^ m := by
    intro j
    have := Matrix.det_le (abv := AbsoluteValue.abs) (A := A.submatrix Fin.succ j.succAbove)
      (x := E) (hminor j)
    simpa using this
  -- expansion
  have hexp := Matrix.det_succ_row A 0
  rw [Fin.sum_univ_castSucc] at hexp
  set R : ℝ := ∑ j : Fin m, (-1) ^ ((0 : Fin (m + 1)) + j.castSucc : ℕ) * A 0 j.castSucc *
      (A.submatrix Fin.succ j.castSucc.succAbove).det with hRdef
  set S : ℝ := (-1) ^ ((0 : Fin (m + 1)) + Fin.last m : ℕ) * A 0 (Fin.last m) *
      (A.submatrix Fin.succ (Fin.last m).succAbove).det with hSdef
  have hdet : A.det = R + S := hexp
  -- remainder bound
  have hRle : |R| ≤ (m * m.factorial : ℕ) * E ^ (m + 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ j : Fin m, |(-1 : ℝ) ^ ((0 : Fin (m + 1)) + j.castSucc : ℕ) * A 0 j.castSucc *
        (A.submatrix Fin.succ j.castSucc.succAbove).det| ≤ m.factorial * E ^ (m + 1) := by
      intro j
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      calc |A 0 j.castSucc| * |(A.submatrix Fin.succ j.castSucc.succAbove).det|
          ≤ E * (m.factorial * E ^ m) :=
            mul_le_mul (hrow j) (hminor_det _) (abs_nonneg _) hE0.le
        _ = m.factorial * E ^ (m + 1) := by ring
    refine (Finset.sum_le_sum fun j _ => this j).trans ?_
    simp [Finset.sum_const]
    nlinarith
  -- the corner term
  have hsub : A.submatrix Fin.succ (Fin.last m).succAbove = wMat T B X' Y' := by
    ext r c
    simp [hA, wMat, X', Y', Fin.succAbove_last]
  have hA0 : A 0 (Fin.last m) = -(T ^ (B ^ e)) := by
    change hR T B (X 0 - Y (Fin.last m)) = _
    rw [hR_of_pos hz0pos]
  have hSabs : T ^ (B ^ e) ≤ |S| := by
    rw [hSdef, hsub, hA0, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_neg,
      abs_of_pos (by positivity)]
    exact le_mul_of_one_le_right (by positivity) hdet1
  -- comparison of the exponents
  have hexp_le : T * E ^ (m + 1) ≤ T ^ (B ^ e) := by
    have hBw : 1 ≤ B ^ w := Nat.one_le_pow _ _ (by omega)
    have hBe : B ^ e = B * B ^ w := by
      rw [hw, ← pow_succ']; congr 1; omega
    have : 1 + (m + 1) * B ^ w ≤ B ^ e := by
      rw [hBe]
      nlinarith
    calc T * E ^ (m + 1) = T ^ (1 + (m + 1) * B ^ w) := by
          rw [hE, ← pow_mul, pow_add, pow_one, mul_comm (m + 1)]
      _ ≤ T ^ (B ^ e) := pow_le_pow_right₀ hT1 this
  have hgap : 1 ≤ |S| - |R| := by
    have h1 : (m * m.factorial : ℕ) * E ^ (m + 1) + E ^ (m + 1) ≤ T * E ^ (m + 1) := by
      have := mul_le_mul_of_nonneg_right hTb (pow_nonneg hE0.le (m + 1))
      nlinarith
    have h2 : 1 ≤ E ^ (m + 1) := one_le_pow₀ hE1
    linarith
  refine ⟨?_, ?_⟩
  · rw [hdet]
    have := abs_sub_abs_le_abs_sub S (-R)
    rw [abs_neg] at this
    have h3 : |S| - |R| ≤ |S - -R| := this
    rw [sub_neg_eq_add, add_comm] at h3
    linarith
  · -- sign
    have hη := etaSum_succ_of_diag X Y hdiag
    have hsignS : 0 < (-1 : ℝ) ^ etaSum X Y * S := by
      rw [hη, hSdef, hsub, hA0]
      have e0 : ((0 : Fin (m + 1)) + Fin.last m : ℕ) = m := by simp
      rw [e0]
      have key : (-1 : ℝ) ^ ((m + 1) + etaSum X' Y') *
          ((-1) ^ m * -(T ^ (B ^ e)) * d')
          = T ^ (B ^ e) * ((-1 : ℝ) ^ etaSum X' Y' * d') := by
        have := sq_neg_one_pow m
        calc (-1 : ℝ) ^ ((m + 1) + etaSum X' Y') * ((-1) ^ m * -(T ^ (B ^ e)) * d')
            = ((-1) ^ m * (-1) ^ m) * T ^ (B ^ e) * ((-1 : ℝ) ^ etaSum X' Y' * d') := by
              rw [pow_add, pow_succ]; ring
          _ = _ := by rw [this]; ring
      rw [key]
      exact mul_pos (by positivity) hdet2
    have habs : |(-1 : ℝ) ^ etaSum X Y * R| < (-1 : ℝ) ^ etaSum X Y * S := by
      have h1 : |(-1 : ℝ) ^ etaSum X Y * S| = |S| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have h2 : |(-1 : ℝ) ^ etaSum X Y * R| = |R| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [h2, ← abs_of_pos hsignS, h1]
      linarith
    rw [hdet, mul_add]
    have := neg_abs_le ((-1 : ℝ) ^ etaSum X Y * R)
    linarith

theorem weak_sign_real (B : ℕ) : ∀ n : ℕ, n < B → ∀ (X Y : Fin n → ℤ), StrictAnti X →
    StrictAnti Y → (∀ i, Y i ≤ X i) → ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      1 ≤ |(wMat T B X Y).det| ∧ 0 < (-1 : ℝ) ^ etaSum X Y * (wMat T B X Y).det := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih hnB X Y hX hY hXY
  by_cases hn : n < 2
  · interval_cases n
    · exact ⟨1, le_rfl, fun T _ => ⟨by simp, by simp [etaSum]⟩⟩
    · rcases (hXY 0).eq_or_lt with h | h
      · refine ⟨1, le_rfl, fun T hT => ?_⟩
        have e1 : (wMat T B X Y).det = 1 := by
          rw [Matrix.det_unique]; simp [wMat, h, hR_zero]
        have e2 : etaSum X Y = 0 := by simp [etaSum, h]
        rw [e1, e2]; simp
      · refine ⟨1, le_rfl, fun T hT => ?_⟩
        have e1 : (wMat T B X Y).det = -(T ^ (B ^ (X 0 - Y 0).toNat)) := by
          simp only [Matrix.det_unique, wMat, Matrix.of_apply]
          rw [show (default : Fin 1) = 0 from rfl]
          exact hR_of_pos (by omega)
        have e2 : etaSum X Y = 1 := by
          unfold etaSum
          rw [Fin.sum_univ_one, Fin.sum_univ_one]
          simp [h]
        have hT0 : 0 < T := by linarith
        rw [e1, e2]
        refine ⟨?_, ?_⟩
        · rw [abs_neg, abs_of_pos (by positivity)]; exact one_le_pow₀ hT
        · simp; positivity
  · by_cases hA : ∃ (a b : ℕ) (h : a + b = n), 0 < a ∧ 0 < b ∧ ∀ (i : Fin b) (j : Fin a),
        X (Fin.cast h (Fin.natAdd a i)) < Y (Fin.cast h (Fin.castAdd b j))
    · obtain ⟨a, b, rfl, ha, hb, hlt⟩ := hA
      simp only [Fin.cast_eq_self] at hlt
      obtain ⟨T₁, hT₁, h1⟩ := ih a (by omega) (by omega) (leftL X) (leftL Y)
        (hX.comp_strictMono (Fin.strictMono_castAdd b))
        (hY.comp_strictMono (Fin.strictMono_castAdd b))
        (fun i => hXY _)
      obtain ⟨T₂, hT₂, h2⟩ := ih b (by omega) (by omega) (rightL X) (rightL Y)
        (hX.comp_strictMono (Fin.strictMono_natAdd a))
        (hY.comp_strictMono (Fin.strictMono_natAdd a))
        (fun i => hXY _)
      refine ⟨max T₁ T₂, le_trans hT₁ (le_max_left _ _), fun T hT => ?_⟩
      obtain ⟨h1a, h1b⟩ := h1 T (le_trans (le_max_left _ _) hT)
      obtain ⟨h2a, h2b⟩ := h2 T (le_trans (le_max_right _ _) hT)
      rw [det_wMat_split X Y T B hlt, etaSum_split X Y (fun i j => not_lt_of_gt (hlt i j)),
        abs_mul, pow_add]
      refine ⟨?_, ?_⟩
      · nlinarith
      · have := mul_pos h1b h2b
        calc (0 : ℝ) < (-1 : ℝ) ^ etaSum (leftL X) (leftL Y) * (wMat T B (leftL X) (leftL Y)).det *
              ((-1 : ℝ) ^ etaSum (rightL X) (rightL Y) * (wMat T B (rightL X) (rightL Y)).det) :=
              this
          _ = _ := by ring
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm : 1 ≤ m := by omega
      have hcol : ∀ k : Fin m, Y k.castSucc ≤ X k.succ := by
        intro k
        by_contra hk
        push Not at hk
        apply hA
        refine ⟨k.val + 1, m - k.val, by omega, by omega, by omega, fun i j => ?_⟩
        have h1 : X (Fin.cast (by omega) (Fin.natAdd (k.val + 1) i)) ≤ X k.succ :=
          hX.antitone (by simp [Fin.le_def])
        have h2 : Y k.castSucc ≤ Y (Fin.cast (by omega) (Fin.castAdd (m - k.val) j)) :=
          hY.antitone (by simp [Fin.le_def]; omega)
        omega
      have hdiag : ∀ i, Y i < X i := by
        intro i
        induction i using Fin.cases with
        | zero =>
          have h1 := hcol ⟨0, hm⟩
          have h2 : X (Fin.succ (⟨0, hm⟩ : Fin m)) < X 0 := hX (Fin.succ_pos _)
          exact lt_of_le_of_lt h1 h2
        | succ k =>
          exact lt_of_lt_of_le (hY Fin.castSucc_lt_succ) (hcol k)
      refine connected_step B hnB hm X Y hX hY hdiag ?_
      exact ih m (by omega) (by omega) _ _ (hX.comp_strictMono Fin.strictMono_succ)
        (hY.comp_strictMono Fin.strictMono_castSucc) hcol

end SkewRibbonPeriod
