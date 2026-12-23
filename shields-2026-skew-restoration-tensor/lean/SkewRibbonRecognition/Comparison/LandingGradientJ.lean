-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingGradientJ.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingGradientJ.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingGradientJ.lean (dependency closure of the cell admission)
import Mathlib

/-!
# The two coarse orientations of the baseline sum to the cutoff current

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, equation
`ph:ordinary-baseline`: after summing the two coarse orientations, the coefficient of `T_n` in the
whole baseline is the Jacobi current `J_{M-n+1+τ}`.

The statement is a finite identity.  The difference `a = ΔA` of the two adjugate arrays lives on
`1 ≤ j ≤ M`, `0 ≤ k < M`, and `R` vanishes at negative indices.  The baseline form `baselineForm`
reads `j ≥ n`, the rotated one `rotBaselineForm` reads `k ≤ M - n`, both with the returned index
`ℓ = j - k + M + τ - n ∈ [1, M]` and `j - k ≤ n - τ`; the current `jacobiForm` is
`∑ C_{b,D} R_{D+b-1}` with `C_{b,D} = ∑_{j-k=D} a(j,k) ([k<b] - [j>M-b])`.  For `τ = 0` the
identity `B_n - B'_n = -J_b` is pointwise; for `τ = 1` two boundary terms remain, the replacement of
column `M - n + 1` by column zero and of row `n - 1` by row `M`, which are the duplicate
determinants.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

section Certificate

variable {K : Type*} [CommRing K]

/-- The baseline form of one orientation, coefficient of `T_n`: `j ≥ n`, `j - k ≤ n - τ`,
`ℓ = j - k + M + τ - n ∈ [1, M]`. -/
def baselineForm (a : ℕ → ℕ → K) (R : ℤ → K) (M τ n : ℕ) : K :=
  ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
    a j k * (if n ≤ j ∧ (j : ℤ) - k ≤ (n : ℤ) - τ ∧ 1 ≤ (j : ℤ) - k + M + τ - n ∧
      (j : ℤ) - k + M + τ - n ≤ M then R ((j : ℤ) - k + M + τ - n) else 0)

/-- The baseline form of the half-turn rotated landing, written in the original indices. -/
def rotBaselineForm (a : ℕ → ℕ → K) (R : ℤ → K) (M τ n : ℕ) : K :=
  ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
    a j k * (if k + n ≤ M ∧ (j : ℤ) - k ≤ (n : ℤ) - τ ∧ 1 ≤ (j : ℤ) - k + M + τ - n ∧
      (j : ℤ) - k + M + τ - n ≤ M then R ((j : ℤ) - k + M + τ - n) else 0)

/-- The Jacobi current `J_b = ∑_D C_{b,D} R_{D+b-1}` of the difference array. -/
def jacobiForm (a : ℕ → ℕ → K) (R : ℤ → K) (M b : ℕ) : K :=
  ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
    a j k * (((if k < b then 1 else 0) - (if (M : ℤ) - b < j then 1 else 0)) *
      R ((j : ℤ) - k + b - 1))

/-- The orientation identity before the duplicate determinants are used: for `τ = 0` it is
`B - B' + J = 0`, for `τ = 1` the two boundary terms remain. -/
theorem baseline_sub_rot_add_jacobi (a : ℕ → ℕ → K) (R : ℤ → K) (hR : ∀ l < 0, R l = 0)
    (M τ n : ℕ) (hτ : τ ≤ 1) (hn : n ≤ M) :
    baselineForm a R M τ n - rotBaselineForm a R M τ n + jacobiForm a R M (M - n + 1 + τ) =
      ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
        a j k * ((if τ = 1 ∧ k + n = M + 1 then R j else 0) -
          (if τ = 1 ∧ j + 1 = n then R ((M : ℤ) - k) else 0)) := by
  unfold baselineForm rotBaselineForm jacobiForm
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [← mul_sub, ← mul_add]
  congr 1
  rw [Finset.mem_Icc] at hj
  rw [Finset.mem_range] at hk
  have hb : ((M - n + 1 + τ : ℕ) : ℤ) = (M : ℤ) - n + 1 + τ := by omega
  rw [hb]
  have e : ((j : ℤ) - k + ((M : ℤ) - n + 1 + τ) - 1) = (j : ℤ) - k + M + τ - n := by ring
  rw [e]
  have hτ' : τ = 0 ∨ τ = 1 := by omega
  by_cases hA : τ = 1 ∧ k + n = M + 1
  · obtain ⟨h1, h2⟩ := hA
    subst h1
    have el : (j : ℤ) - k + M + (1 : ℕ) - n = j := by push_cast; omega
    rw [el]
    split_ifs <;> first | (exfalso; omega) | ring1 |
      (rw [show (M : ℤ) - k = j by omega]; ring1)
  · by_cases hB : τ = 1 ∧ j + 1 = n
    · obtain ⟨h1, h2⟩ := hB
      subst h1
      have el : (j : ℤ) - k + M + (1 : ℕ) - n = (M : ℤ) - k := by push_cast; omega
      rw [el]
      split_ifs <;> first | (exfalso; omega) | ring1
    · by_cases hl : 0 ≤ (j : ℤ) - k + M + τ - n
      · split_ifs <;> first | (exfalso; omega) | ring1
      · rw [hR _ (by omega)]
        split_ifs <;> first | (exfalso; omega) | ring1

/-- Duplicate determinants kill the boundary terms: the orientation identity
`B_n - B'_n = -J_{M-n+1+τ}`.  The relations used are the replacement of the column `M - n + 1` by
column zero and of the row `n - 1` by row `M`. -/
theorem baseline_sub_rot_eq_neg_jacobi (a : ℕ → ℕ → K) (R : ℤ → K) (hR : ∀ l < 0, R l = 0)
    (M τ n : ℕ) (hτ : τ ≤ 1) (hn : n ≤ M)
    (hcol : ∀ k₀ < M, ∑ j ∈ Finset.Icc 1 M, a j k₀ * R j = 0)
    (hrow : ∀ j₀ ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M, a j₀ k * R ((M : ℤ) - k) = 0) :
    baselineForm a R M τ n - rotBaselineForm a R M τ n =
      -jacobiForm a R M (M - n + 1 + τ) := by
  have h := baseline_sub_rot_add_jacobi a R hR M τ n hτ hn
  have hX : ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
      a j k * (if τ = 1 ∧ k + n = M + 1 then R j else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    by_cases c : τ = 1 ∧ k + n = M + 1
    · simp only [c, and_self, if_true, ← Finset.sum_mul]
      exact hcol k (Finset.mem_range.mp hk)
    · simp [c]
  have hY : ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
      a j k * (if τ = 1 ∧ j + 1 = n then R ((M : ℤ) - k) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    by_cases c : τ = 1 ∧ j + 1 = n
    · simp only [c, and_self, if_true]
      exact hrow j hj
    · simp [c]
  rw [eq_neg_iff_add_eq_zero, h]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hX, hY, sub_zero]

/-- `J_M = 0` from the supports alone. -/
theorem jacobiForm_span (a : ℕ → ℕ → K) (R : ℤ → K) (M : ℕ) : jacobiForm a R M M = 0 := by
  unfold jacobiForm
  refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k hk => ?_
  rw [Finset.mem_Icc] at hj
  rw [Finset.mem_range] at hk
  rw [if_pos hk, if_pos (by omega)]
  simp

/-- `J_1 = 0`: the column-zero and top-row duplicate determinants. -/
theorem jacobiForm_one (a : ℕ → ℕ → K) (R : ℤ → K) (M : ℕ) (hM : 1 ≤ M)
    (hcol : ∑ j ∈ Finset.Icc 1 M, a j 0 * R j = 0)
    (hrow : ∑ k ∈ Finset.range M, a M k * R ((M : ℤ) - k) = 0) : jacobiForm a R M 1 = 0 := by
  have e : jacobiForm a R M 1 =
      ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
        ((if k = 0 then a j k * R j else 0) -
          (if j = M then a j k * R ((M : ℤ) - k) else 0)) := by
    unfold jacobiForm
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range] at hk
    by_cases h0 : k = 0
    · subst h0
      by_cases hjM : j = M
      · subst hjM
        simp
      · rw [if_pos (by omega), if_neg (by omega), if_neg hjM]
        simp
    · by_cases hjM : j = M
      · subst hjM
        rw [if_neg (by omega), if_pos (by omega), if_neg h0]
        simp
      · rw [if_neg (by omega), if_neg (by omega), if_neg hjM, if_neg h0]
        simp
  rw [e]
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun j k => if j = M then a j k * R ((M : ℤ) - k) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_range, Finset.mem_Icc]
  rw [Finset.sum_congr rfl (fun x _ => if_pos (show 0 < M by omega)),
    Finset.sum_congr rfl (fun x _ => if_pos (show 1 ≤ M ∧ M ≤ M from ⟨hM, le_rfl⟩)), hcol, hrow,
    sub_zero]

/-- The whole comparison of one orientation, in the form of `landing_full_baseline`: the sum over
`ℓ ∈ [1, M]` of `R_ℓ` against the record coefficient at `j - (ℓ + k - (M + τ))`.  The second
orientation (`rot = true`) carries the extra condition `j + τ ≤ ℓ` of the half-turn rotated
landing written in the original indices. -/
def orientationSum (a : ℕ → ℕ → K) (R : ℕ → K) (T : ℕ → K) (M τ : ℕ) (rot : Bool) : K :=
  ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
    a j k * ∑ ℓ ∈ Finset.Icc 1 M, R ℓ *
      (if ℓ + k ≤ j + M + τ ∧ (rot = false → M + τ ≤ ℓ + k) ∧ (rot = true → j + τ ≤ ℓ) then
        T (j + M + τ - (ℓ + k)) else 0)

/-- The baseline form of either orientation, `rot = false` the baseline and `rot = true` the
half-turn rotated one. -/
def orientForm (a : ℕ → ℕ → K) (R : ℤ → K) (M τ : ℕ) (rot : Bool) (n : ℕ) : K :=
  ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
    a j k * (if (rot = true → k + n ≤ M) ∧ (rot = false → n ≤ j) ∧ (j : ℤ) - k ≤ (n : ℤ) - τ ∧
      1 ≤ (j : ℤ) - k + M + τ - n ∧ (j : ℤ) - k + M + τ - n ≤ M then
        R ((j : ℤ) - k + M + τ - n) else 0)

theorem orientForm_false (a : ℕ → ℕ → K) (R : ℤ → K) (M τ n : ℕ) :
    orientForm a R M τ false n = baselineForm a R M τ n := by
  simp [orientForm, baselineForm]

theorem orientForm_true (a : ℕ → ℕ → K) (R : ℤ → K) (M τ n : ℕ) :
    orientForm a R M τ true n = rotBaselineForm a R M τ n := by
  simp [orientForm, rotBaselineForm]

/-- Reading the orientation sum by the record index `n`. -/
theorem orientationSum_eq (a : ℕ → ℕ → K) (R : ℕ → K) (T : ℕ → K) (M τ : ℕ) (rot : Bool) :
    orientationSum a R T M τ rot = ∑ n ∈ Finset.range (M + 1), T n *
      orientForm a (fun l => if 1 ≤ l then R l.toNat else 0) M τ rot n := by
  classical
  unfold orientationSum orientForm
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]; enter [2, j]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hj
  rw [Finset.mem_range] at hk
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun ℓ => j + M + τ - (ℓ + k)) (fun n => j + M + τ - n - k)
    ?_ ?_ ?_ ?_ ?_
  · intro ℓ hℓ
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hℓ ⊢
    cases rot <;> simp at hℓ ⊢ <;> omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
    cases rot <;> simp at hn ⊢ <;> omega
  · intro ℓ hℓ
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hℓ
    cases rot <;> simp at hℓ <;> omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn
    cases rot <;> simp at hn <;> omega
  · intro ℓ hℓ
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hℓ
    have e1 : (j : ℤ) - k + M + τ - ((j + M + τ - (ℓ + k) : ℕ) : ℤ) = ℓ := by
      cases rot <;> simp at hℓ <;> omega
    rw [e1]
    have h1 : 1 ≤ (ℓ : ℤ) := by omega
    simp only [h1, if_true, Int.toNat_natCast]
    ring


/-- **`ph:ordinary-baseline`.**  The two orientations of the whole comparison sum to
`∑_n J_{M-n+1+τ} T_n = 0`, where `R` is read through `R_0 ↦ 0` (the `ℓ = 0` term of the current
has the zero coefficient `C_{b,1-b} = 0`), and the hypotheses are the duplicate determinants
`hcol`, `hrow` of the difference of the two adjugate arrays. -/
theorem jacobi_sum_of_orientations (a : ℕ → ℕ → K) (R : ℕ → K) (T : ℕ → K) (M τ : ℕ)
    (hτ : τ ≤ 1)
    (hcol : ∀ k₀ < M, ∑ j ∈ Finset.Icc 1 M,
      a j k₀ * (fun l : ℤ => if 1 ≤ l then R l.toNat else 0) j = 0)
    (hrow : ∀ j₀ ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
      a j₀ k * (fun l : ℤ => if 1 ≤ l then R l.toNat else 0) ((M : ℤ) - k) = 0)
    (E1 : orientationSum a R T M τ false = 0) (E2 : orientationSum a R T M τ true = 0) :
    ∑ n ∈ Finset.range (M + 1), T n *
      jacobiForm a (fun l : ℤ => if 1 ≤ l then R l.toNat else 0) M (M - n + 1 + τ) = 0 := by
  have hR : ∀ l < 0, (fun l : ℤ => if 1 ≤ l then R l.toNat else 0) l = 0 := by
    intro l hl
    simp only [show ¬ 1 ≤ l by omega, if_false]
  have h1 := orientationSum_eq a R T M τ false
  have h2 := orientationSum_eq a R T M τ true
  rw [E1] at h1
  rw [E2] at h2
  have h3 := h1.symm.trans h2
  simp only [orientForm_false, orientForm_true] at h3
  have h4 : ∀ n ∈ Finset.range (M + 1), T n *
      (baselineForm a (fun l : ℤ => if 1 ≤ l then R l.toNat else 0) M τ n -
        rotBaselineForm a (fun l : ℤ => if 1 ≤ l then R l.toNat else 0) M τ n) =
      -(T n * jacobiForm a (fun l : ℤ => if 1 ≤ l then R l.toNat else 0) M (M - n + 1 + τ)) := by
    intro n hn
    rw [baseline_sub_rot_eq_neg_jacobi a _ hR M τ n hτ (by simpa [Nat.lt_succ_iff] using hn)
      hcol hrow]
    ring
  have h5 : ∑ n ∈ Finset.range (M + 1), T n *
      (baselineForm a (fun l : ℤ => if 1 ≤ l then R l.toNat else 0) M τ n -
        rotBaselineForm a (fun l : ℤ => if 1 ≤ l then R l.toNat else 0) M τ n) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, h3, sub_self]
  rw [Finset.sum_congr rfl h4, Finset.sum_neg_distrib, neg_eq_zero] at h5
  exact h5

/-- The form of the conclusion of `landing_full_baseline` is the orientation sum: the double sum
over the index type `m` of the two coarse lists is the sum over `j ∈ [1, M]`, `k ∈ [0, M)` when
the lists enumerate those ranges. -/
theorem orientationSum_false_of_indexed {m : Type*} [Fintype m] (a : ℕ → ℕ → K) (R : ℕ → K)
    (T : ℕ → K) (M τ : ℕ) (jx ky : m → ℕ) (hjx : Function.Injective jx)
    (hky : Function.Injective ky) (hjxM : ∀ i, 1 ≤ jx i ∧ jx i ≤ M) (hkyM : ∀ i, ky i < M)
    (hjxS : ∀ j, 1 ≤ j → j ≤ M → ∃ i, jx i = j) (hkyS : ∀ k, k < M → ∃ i, ky i = k)
    (h : ∑ i, ∑ i', a (jx i) (ky i') *
      (-∑ ℓ ∈ Finset.Icc 1 M, R ℓ *
        (if M + τ ≤ ℓ + ky i' ∧ ℓ + ky i' - (M + τ) ≤ jx i then
          T (jx i - (ℓ + ky i' - (M + τ))) else 0)) = 0) :
    orientationSum a R T M τ false = 0 := by
  classical
  have hJ : (Finset.univ.image jx) = Finset.Icc 1 M := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨i, rfl⟩
      exact hjxM i
    · rintro ⟨h1, h2⟩
      exact hjxS j h1 h2
  have hK : (Finset.univ.image ky) = Finset.range M := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact hkyM i
    · intro h1
      exact hkyS k h1
  have e : orientationSum a R T M τ false = -∑ i, ∑ i', a (jx i) (ky i') *
      (-∑ ℓ ∈ Finset.Icc 1 M, R ℓ *
        (if M + τ ≤ ℓ + ky i' ∧ ℓ + ky i' - (M + τ) ≤ jx i then
          T (jx i - (ℓ + ky i' - (M + τ))) else 0)) := by
    have hA : ∀ F : ℕ → K, ∑ j ∈ Finset.Icc 1 M, F j = ∑ i, F (jx i) := by
      intro F
      rw [← hJ, Finset.sum_image (fun x _ y _ h => hjx h)]
    have hB : ∀ F : ℕ → K, ∑ k ∈ Finset.range M, F k = ∑ i, F (ky i) := by
      intro F
      rw [← hK, Finset.sum_image (fun x _ y _ h => hky h)]
    unfold orientationSum
    rw [hA, ← neg_eq_iff_eq_neg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hB, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i' _ => ?_
    have : ∀ ℓ ∈ Finset.Icc 1 M, R ℓ *
        (if ℓ + ky i' ≤ jx i + M + τ ∧ (false = false → M + τ ≤ ℓ + ky i') ∧
          (false = true → jx i + τ ≤ ℓ) then T (jx i + M + τ - (ℓ + ky i')) else 0) =
        R ℓ * (if M + τ ≤ ℓ + ky i' ∧ ℓ + ky i' - (M + τ) ≤ jx i then
          T (jx i - (ℓ + ky i' - (M + τ))) else 0) := by
      intro ℓ _
      congr 1
      by_cases c : M + τ ≤ ℓ + ky i' ∧ ℓ + ky i' - (M + τ) ≤ jx i
      · rw [if_pos c, if_pos (by simp; omega)]
        congr 1
        omega
      · rw [if_neg c, if_neg (by simp; omega)]
    rw [Finset.sum_congr rfl this]
    ring
  rw [e, h, neg_zero]

end Certificate

end SkewRibbonRecognition.Comparison
