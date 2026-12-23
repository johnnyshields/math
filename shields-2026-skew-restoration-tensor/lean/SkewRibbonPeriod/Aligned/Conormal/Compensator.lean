-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Conormal/Compensator.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/Compensator.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Conormal/Compensator.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.GradientProduct

/-!
# The spectator compensator of a triangular pivot system

Supports `lem:conormal-caps` in `shields-2026-skew-ribbon-period.tex`, "Aligned reconstruction
before minimality" (`app:aligned`).

A *pivot system* is a family `y_j = c_j h_{x_j} + d_j` (`j ≥ 1`) in `Λ` with `c_j ≠ 0` using only
generators below `q`, `d_j` using only generators below `x_j`, and `q ≤ x_1 < x_2 < ⋯`.  For a
generator `h_s` that is not a pivot, the partial compensators
`Δ_s^{<j} = ∂_{h_s} + ∑_{i<j} a_{si} ∂_{h_{x_i}}` over `Λ`'s fraction field are defined by the
recursion `a_{sj} = -c_j⁻¹ ((Δ_s^{<j} c_j) h_{x_j} + Δ_s^{<j} d_j)`.

* `compensator_kills_pivot`: `Δ_s^{<j+1} y_j = 0`.
* `compensator_kills_later`: `Δ_s^{<J} y_j = 0` for every `j < J`.
* `aCoef_eq_zero_of_lt`: `a_{sj} = 0` when `x_j < s`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing MvPolynomial

/-- A triangular pivot system. -/
structure PivotSystem where
  q : ℕ
  x : ℕ → ℕ+
  c : ℕ → Lambda
  d : ℕ → Lambda
  x_mono : ∀ i j, 1 ≤ i → i < j → (x i : ℕ) < x j
  q_le : ∀ j, 1 ≤ j → q ≤ (x j : ℕ)
  c_ne : ∀ j, 1 ≤ j → c j ≠ 0
  c_vars : ∀ j, 1 ≤ j → ∀ k ∈ (c j).vars, (k : ℕ) < q
  d_vars : ∀ j, 1 ≤ j → ∀ k ∈ (d j).vars, (k : ℕ) < x j

namespace PivotSystem

variable (P : PivotSystem)

/-- The pivot polynomial `y_j = c_j h_{x_j} + d_j`. -/
noncomputable def y (j : ℕ) : Lambda := P.c j * X (P.x j) + P.d j

/-- The partial compensator `∂_s + ∑_{1 ≤ i < j} a_i ∂_{x_i}` for a coefficient sequence `a`. -/
noncomputable def DltAux (s : ℕ+) (a : ℕ → LamK) (j : ℕ) (g : Lambda) : LamK :=
  gradK s (iota g) + ∑ i ∈ Finset.Ico 1 j, a i * gradK (P.x i) (iota g)

/-- The compensating coefficients `a_{sj}`. -/
noncomputable def aCoef (s : ℕ+) (j : ℕ) : LamK :=
  if _hj : 1 ≤ j then
    -(iota (P.c j))⁻¹ *
      (P.DltAux s (fun i => if _h : i < j then aCoef s i else 0) j (P.c j) * iota (X (P.x j)) +
        P.DltAux s (fun i => if _h : i < j then aCoef s i else 0) j (P.d j))
  else 0
termination_by j
decreasing_by all_goals assumption

/-- The partial compensator `Δ_s^{<j}` on the fraction field, applied to the image of a
polynomial. -/
noncomputable def Dlt (s : ℕ+) (j : ℕ) (g : Lambda) : LamK :=
  gradK s (iota g) + ∑ i ∈ Finset.Ico 1 j, P.aCoef s i * gradK (P.x i) (iota g)

theorem gradK_iota (m : ℕ+) (g : Lambda) : gradK m (iota g) = iota (pderiv m g) :=
  fracDer_algebraMap _ g

theorem aCoef_eq {s : ℕ+} {j : ℕ} (hj : 1 ≤ j) :
    P.aCoef s j = -(iota (P.c j))⁻¹ *
      (P.Dlt s j (P.c j) * iota (X (P.x j)) + P.Dlt s j (P.d j)) := by
  rw [aCoef]
  simp only [hj, dite_true]
  have hD : ∀ g, P.DltAux s (fun i => if _h : i < j then P.aCoef s i else 0) j g = P.Dlt s j g := by
    intro g
    unfold DltAux Dlt
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have : i < j := (Finset.mem_Ico.mp hi).2
    simp [this]
  rw [hD, hD]

variable {P}

theorem Dlt_succ (s : ℕ+) (j : ℕ) (hj : 1 ≤ j) (g : Lambda) :
    P.Dlt s (j + 1) g = P.Dlt s j g + P.aCoef s j * gradK (P.x j) (iota g) := by
  unfold Dlt
  rw [Finset.sum_Ico_succ_top hj, add_assoc]

/-- A polynomial using only generators below `n` has zero derivative in `h_m` for `m ≥ n`. -/
theorem pderiv_eq_zero_of_lt {n : ℕ} {f : Lambda} (hf : ∀ k ∈ f.vars, (k : ℕ) < n) {m : ℕ+}
    (hm : n ≤ (m : ℕ)) : pderiv m f = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  have := hf m h
  omega

theorem gradK_X (m k : ℕ+) : gradK m (iota (X k : Lambda)) = if k = m then 1 else 0 := by
  rw [gradK_iota, pderiv_X]
  simp [Pi.single_apply]

theorem Dlt_add (s : ℕ+) (j : ℕ) (f g : Lambda) :
    P.Dlt s j (f + g) = P.Dlt s j f + P.Dlt s j g := by
  unfold Dlt
  simp only [map_add, mul_add, Finset.sum_add_distrib]
  ring

theorem Dlt_mul (s : ℕ+) (j : ℕ) (f g : Lambda) :
    P.Dlt s j (f * g) = P.Dlt s j f * iota g + iota f * P.Dlt s j g := by
  unfold Dlt
  have h : ∀ m : ℕ+, gradK m (iota (f * g)) = gradK m (iota f) * iota g + iota f * gradK m (iota g) := by
    intro m
    rw [map_mul, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  have hs : ∑ i ∈ Finset.Ico 1 j, P.aCoef s i * gradK (P.x i) (iota (f * g)) =
      (∑ i ∈ Finset.Ico 1 j, P.aCoef s i * gradK (P.x i) (iota f)) * iota g +
        iota f * ∑ i ∈ Finset.Ico 1 j, P.aCoef s i * gradK (P.x i) (iota g) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h]; ring
  rw [h, hs]
  ring

theorem Dlt_X_pivot {s : ℕ+} {j : ℕ} (hs : s ≠ P.x j) :
    P.Dlt s j (X (P.x j)) = 0 := by
  unfold Dlt
  rw [gradK_X, ite_eq_right_iff.mpr (fun h => absurd h.symm hs), zero_add]
  refine Finset.sum_eq_zero fun i hi => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
  rw [gradK_X, ite_eq_right_iff.mpr, mul_zero]
  intro h
  have := P.x_mono i j h1 h2
  rw [h] at this
  exact absurd this (lt_irrefl _)

/-- **The compensator kills the current pivot.**  If `s` is not the pivot index of `j`, then
`Δ_s^{<j+1} y_j = 0`. -/
theorem compensator_kills_pivot {s : ℕ+} {j : ℕ} (hj : 1 ≤ j)
    (hs : s ≠ P.x j) :
    P.Dlt s (j + 1) (P.y j) = 0 := by
  have hdc : pderiv (P.x j) (P.c j) = 0 :=
    pderiv_eq_zero_of_lt (P.c_vars j hj) (P.q_le j hj)
  have hdd : pderiv (P.x j) (P.d j) = 0 :=
    pderiv_eq_zero_of_lt (P.d_vars j hj) le_rfl
  have hg : gradK (P.x j) (iota (P.y j)) = iota (P.c j) := by
    rw [gradK_iota]
    unfold y
    rw [map_add, Derivation.leibniz, hdc, hdd, pderiv_X_self]
    simp
  rw [Dlt_succ s j hj, aCoef_eq P hj, hg]
  unfold y
  rw [Dlt_add, Dlt_mul, Dlt_X_pivot hs]
  have hc0 : iota (P.c j) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).mpr (P.c_ne j hj)
  field_simp
  ring

/-- A later pivot derivative does not see an earlier pivot polynomial. -/
theorem gradK_later {i j : ℕ} (hj : 1 ≤ j) (hji : j < i) :
    gradK (P.x i) (iota (P.y j)) = 0 := by
  have hxi : (P.x j : ℕ) < P.x i := P.x_mono j i hj hji
  rw [gradK_iota]
  unfold y
  have h1 : pderiv (P.x i) (P.c j) = 0 :=
    pderiv_eq_zero_of_lt (P.c_vars j hj) (by have := P.q_le j hj; omega)
  have h2 : pderiv (P.x i) (P.d j) = 0 :=
    pderiv_eq_zero_of_lt (P.d_vars j hj) hxi.le
  have h3 : pderiv (P.x i) (X (P.x j) : Lambda) = 0 := by
    rw [pderiv_X]
    have : P.x j ≠ P.x i := fun h => by rw [h] at hxi; exact lt_irrefl _ hxi
    simp [this]
  rw [map_add, Derivation.leibniz, h1, h2, h3]
  simp

/-- **The compensator kills every pivot polynomial below its cutoff.** -/
theorem compensator_kills_below {s : ℕ+} (hs : ∀ i, 1 ≤ i → s ≠ P.x i) {j : ℕ} (hj : 1 ≤ j) :
    ∀ J, j < J → P.Dlt s J (P.y j) = 0 := by
  intro J
  induction J with
  | zero => intro h; omega
  | succ J ih =>
    intro hJ
    by_cases hjJ : j = J
    · subst hjJ
      exact compensator_kills_pivot hj (hs j hj)
    · have hlt : j < J := by omega
      rw [Dlt_succ s J (by omega), ih hlt, gradK_later hj hlt]
      simp

/-- **High spectators do not move.**  If `x_j < s`, then `a_{sj} = 0`. -/
theorem aCoef_eq_zero_of_lt {s : ℕ+} : ∀ j, 1 ≤ j → (P.x j : ℕ) < s → P.aCoef s j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj hxs
  have hzero : ∀ g : Lambda, (∀ k ∈ g.vars, (k : ℕ) < P.x j) → P.Dlt s j g = 0 := by
    intro g hg
    unfold Dlt
    rw [gradK_iota, pderiv_eq_zero_of_lt hg hxs.le, map_zero, zero_add]
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
    rw [ih i h2 h1 (lt_trans (P.x_mono i j h1 h2) hxs), zero_mul]
  have hc : P.Dlt s j (P.c j) = 0 := hzero _ fun k hk => by
    have := P.c_vars j hj k hk; have := P.q_le j hj; omega
  have hd : P.Dlt s j (P.d j) = 0 := hzero _ (P.d_vars j hj)
  rw [aCoef_eq P hj, hc, hd]
  simp

/-- The algebra generated by the low generators (indices below `q`) and the pivot polynomials
`y_1, …, y_{J-1}`. -/
noncomputable def flatAlg (P : PivotSystem) (J : ℕ) : Subalgebra ℚ Lambda :=
  Algebra.adjoin ℚ ({f | ∃ k : ℕ+, (k : ℕ) < P.q ∧ f = X k} ∪
    {f | ∃ j, 1 ≤ j ∧ j < J ∧ f = P.y j})

theorem Dlt_C (s : ℕ+) (j : ℕ) (a : ℚ) : P.Dlt s j (C a) = 0 := by
  unfold Dlt
  simp [gradK_iota]

/-- **The spectator-flat identity.**  A high generator `h_s` (`q ≤ s`) that is not a pivot is
killed, as `Δ_s^{<J}`, on every polynomial in the low generators and the pivot polynomials below
`J`. -/
theorem Dlt_flat {s : ℕ+} (hsq : P.q ≤ (s : ℕ)) (hs : ∀ i, 1 ≤ i → s ≠ P.x i) (J : ℕ)
    {F : Lambda} (hF : F ∈ P.flatAlg J) : P.Dlt s J F = 0 := by
  induction hF using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨k, hk, rfl⟩ | ⟨j, hj1, hjJ, rfl⟩
    · unfold Dlt
      rw [gradK_X, ite_eq_right_iff.mpr (fun h => by rw [h] at hk; omega), zero_add]
      refine Finset.sum_eq_zero fun i hi => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
      rw [gradK_X, ite_eq_right_iff.mpr (fun h => by
        have := P.q_le i h1; rw [h] at hk; omega), mul_zero]
    · exact compensator_kills_below hs hj1 J hjJ
  | algebraMap a =>
    have : algebraMap ℚ Lambda a = C a := rfl
    rw [this]; exact Dlt_C _ _ _
  | add f g _ _ hf hg => rw [Dlt_add, hf, hg, add_zero]
  | mul f g _ _ hf hg => rw [Dlt_mul, hf, hg]; simp

/-- **Last-band conormal equation.**  If `F` is flat, involves no generator above the pivot `x_K`,
and `s` lies strictly between `x_{K-1}` and `x_K`, then `∂_s F = - a_{sK} ∂_{x_K} F`: only the
last pivot compensates. -/
theorem pderiv_last_band {s : ℕ+} (hsq : P.q ≤ (s : ℕ)) (hs : ∀ i, 1 ≤ i → s ≠ P.x i) {K J : ℕ}
    (hK : 1 ≤ K) (hKJ : K < J) (hlow : ∀ i, 1 ≤ i → i < K → (P.x i : ℕ) < s)
    {F : Lambda} (hF : F ∈ P.flatAlg J) (hvars : ∀ k ∈ F.vars, (k : ℕ) ≤ P.x K) :
    gradK s (iota F) = - (P.aCoef s K * gradK (P.x K) (iota F)) := by
  have h := Dlt_flat hsq hs J hF
  unfold Dlt at h
  have hsplit : ∑ i ∈ Finset.Ico 1 J, P.aCoef s i * gradK (P.x i) (iota F) =
      P.aCoef s K * gradK (P.x K) (iota F) := by
    rw [Finset.sum_eq_single K]
    · intro i hi hne
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [aCoef_eq_zero_of_lt i h1 (hlow i h1 hlt), zero_mul]
      · rw [gradK_iota, pderiv_eq_zero_of_lt (n := (P.x K : ℕ) + 1) (fun k hk => by
            have := hvars k hk; omega) (by have := P.x_mono K i hK hgt; omega), map_zero, mul_zero]
    · intro hK'; exact absurd (Finset.mem_Ico.mpr ⟨hK, hKJ⟩) hK'
  rw [hsplit] at h
  exact eq_neg_of_add_eq_zero_left h

end PivotSystem

end SkewRibbonPeriod.Response
