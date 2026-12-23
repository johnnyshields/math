-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/FirstGradeCoupling.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/FirstGradeCoupling.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/FirstGradeCoupling.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.FirstGradeStatement

/-!
# The coupling of the two boundaries at the first grade

Formalizes `shields-2026-skew-ribbon-recognition.tex`, the coupling step in the proof of
`ph:first-grade` (`ord:coupled-product`, `ord:extreme-boundaries`).

Write `g_i = 𝒜(M, i)` for the right boundary and `c_l = 𝒜(M - l, 0)` for the left boundary of the
adjugate, so that `g_0 = c_0 = κ`.  The coupled product says that `∑_{i + l = s} g_i c_l` is a class
invariant for `s < M`.  At the first grade `μ` of the whole adjugate difference, and at the least
index `a` where a boundary difference is nonzero in grade `μ`, the two boundary differences are
opposite (`coupling_coeff`): every internal product term has too large a grade, because `κ` carries
the least grade `t` of the boundary.

`firstGradeConclusion_of_boundary` derives the whole of `FirstGradeConclusion` from four inputs:
the coupled product, the vanishing of the positive diagonal sums of the difference, the least grade
of the boundary carried by `κ`, and a nonzero boundary difference at grade `μ` with index at most
`⌊M / 2⌋`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing Polynomial Finset

section Coupling

variable {R : Type*} [CommRing R]

/-- The coefficient of `X^{u+v}` of a product whose factors vanish below `X^u` and `X^v`. -/
theorem coeff_mul_of_low (p q : R[X]) (u v : ℕ) (hp : ∀ e < u, p.coeff e = 0)
    (hq : ∀ f < v, q.coeff f = 0) : (p * q).coeff (u + v) = p.coeff u * q.coeff v := by
  rw [coeff_mul, Finset.sum_eq_single (u, v)]
  · rintro ⟨e, f⟩ hef hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hef
    rcases lt_or_ge e u with h | h
    · simp [hp e h]
    · have hf : f < v := by
        by_contra hf
        exact hne (Prod.ext (by simp; omega) (by simp; omega))
      simp [hq f hf]
  · intro h
    simp at h

variable [IsDomain R]

/-- **The coupling at the least index.**  If the coupled products of two pairs of boundaries agree
at index `a ≥ 1`, all four boundaries vanish below the grade `t` of the common corner `κ`, the
differences vanish below grade `μ`, and at grade `μ` they vanish at every index `0 < i < a`, then at
index `a` the two differences are opposite in grade `μ`. -/
theorem coupling_coeff (κ : R[X]) {t μ a : ℕ} (g c g' c' : ℕ → R[X]) (ha : 1 ≤ a)
    (hκt : κ.coeff t ≠ 0) (hg0 : g 0 = κ) (hc0 : c 0 = κ) (hg'0 : g' 0 = κ) (hc'0 : c' 0 = κ)
    (hc : ∀ l, ∀ e < t, (c l).coeff e = 0) (hg' : ∀ i, ∀ e < t, (g' i).coeff e = 0)
    (hδg : ∀ i, ∀ e < μ, (g i - g' i).coeff e = 0) (hδc : ∀ l, ∀ e < μ, (c l - c' l).coeff e = 0)
    (hlow : ∀ i, 0 < i → i < a → (g i - g' i).coeff μ = 0 ∧ (c i - c' i).coeff μ = 0)
    (hsum : ∑ i ∈ range (a + 1), g i * c (a - i) = ∑ i ∈ range (a + 1), g' i * c' (a - i)) :
    (g a - g' a).coeff μ + (c a - c' a).coeff μ = 0 := by
  have hκ : ∀ e < t, κ.coeff e = 0 := fun e he => by rw [← hc0]; exact hc 0 e he
  have hsplit : ∀ i, g i * c (a - i) - g' i * c' (a - i) =
      (g i - g' i) * c (a - i) + g' i * (c (a - i) - c' (a - i)) := fun i => by ring
  have hzero : ∑ i ∈ range (a + 1),
      ((g i - g' i) * c (a - i) + g' i * (c (a - i) - c' (a - i))) = 0 := by
    rw [← Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_sub_distrib, hsum, sub_self]
  have hcoeff := congrArg (fun p : R[X] => p.coeff (μ + t)) hzero
  simp only [finsetSum_coeff, coeff_zero, coeff_add] at hcoeff
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hcoeff
  have hmid : ∀ i ∈ range b, ((g (i + 1) - g' (i + 1)) * c (b + 1 - (i + 1))).coeff (μ + t) +
      (g' (i + 1) * (c (b + 1 - (i + 1)) - c' (b + 1 - (i + 1)))).coeff (μ + t) = 0 := by
    intro i hi
    rw [mem_range] at hi
    have hl : 0 < b + 1 - (i + 1) ∧ b + 1 - (i + 1) < b + 1 := by omega
    rw [coeff_mul_of_low _ _ μ t (hδg _) (hc _), (hlow (i + 1) (by omega) (by omega)).1, zero_mul,
      add_comm μ t, coeff_mul_of_low _ _ t μ (hg' _) (hδc _),
      (hlow _ hl.1 hl.2).2, mul_zero, add_zero]
  rw [Finset.sum_eq_zero hmid, zero_add] at hcoeff
  simp only [Nat.sub_self, Nat.sub_zero, hg0, hg'0, hc0, hc'0, sub_self, zero_mul, mul_zero,
    coeff_zero, zero_add, add_zero] at hcoeff
  rw [coeff_mul_of_low _ _ μ t (hδg _) hκ, add_comm μ t,
    coeff_mul_of_low _ _ t μ hκ (hδc _)] at hcoeff
  have : κ.coeff t * ((g (b + 1) - g' (b + 1)).coeff μ + (c (b + 1) - c' (b + 1)).coeff μ) = 0 := by
    linear_combination hcoeff
  exact (mul_eq_zero.mp this).resolve_left hκt

end Coupling

section Assembly

variable {n n' : ℕ}

/-- The right boundary `g_i = 𝒜(M, i)`. -/
noncomputable def rightBd (P : Profile n) (i : ℕ) : GradedRing := absAdj P (P.xi 0) i

/-- The left boundary `c_l = 𝒜(M - l, 0)`. -/
noncomputable def leftBd (P : Profile n) (l : ℕ) : GradedRing := absAdj P (P.xi 0 - l) 0

/-- The coupled product: `∑_{i + l = s} g_i c_l` agrees for `s < M`. -/
def CoupledEq (V : Profile n) (V' : Profile n') : Prop :=
  ∀ s : ℕ, (s : ℤ) < V.xi 0 →
    ∑ i ∈ range (s + 1), rightBd V i * leftBd V (s - i) =
      ∑ i ∈ range (s + 1), rightBd V' i * leftBd V' (s - i)

/-- The positive diagonal sums of the adjugate difference vanish. -/
def DiagonalEq (V : Profile n) (V' : Profile n') : Prop :=
  ∀ D : ℤ, 1 ≤ D → D ≤ V.xi 0 →
    ∑ k ∈ Icc 0 (V.xi 0 - D), (absAdj V (k + D) k - absAdj V' (k + D) k) = 0

/-- The common corner `κ = 𝒜(M, 0)` carries the least grade `t` of both boundaries. -/
def CornerGrade (V : Profile n) (V' : Profile n') (t : ℕ) : Prop :=
  rightBd V 0 = rightBd V' 0 ∧ (rightBd V 0).coeff t ≠ 0 ∧
    (∀ i, ∀ e < t, (rightBd V i).coeff e = 0 ∧ (rightBd V' i).coeff e = 0) ∧
    ∀ l, ∀ e < t, (leftBd V l).coeff e = 0 ∧ (leftBd V' l).coeff e = 0

/-- The half-window input: at grade `μ` a boundary difference is nonzero at an index
`1 ≤ b ≤ ⌊M / 2⌋`. -/
def HalfWindow (μ : ℕ) (V : Profile n) (V' : Profile n') : Prop :=
  ∃ b : ℕ, 1 ≤ b ∧ (b : ℤ) ≤ V.xi 0 / 2 ∧
    ((rightBd V b - rightBd V' b).coeff μ ≠ 0 ∨ (leftBd V b - leftBd V' b).coeff μ ≠ 0)

theorem leftBd_zero (P : Profile n) : leftBd P 0 = rightBd P 0 := by
  simp [leftBd, rightBd]

theorem gradeDiff_right (μ : ℕ) (V : Profile n) (V' : Profile n') (i : ℕ) (hM : V.xi 0 = V'.xi 0) :
    gradeDiff μ V V' (V.xi 0) i = (rightBd V i - rightBd V' i).coeff μ := by
  simp [gradeDiff, gradeAdj, rightBd, hM, coeff_sub]

theorem gradeDiff_left (μ : ℕ) (V : Profile n) (V' : Profile n') (l : ℕ) (hM : V.xi 0 = V'.xi 0) :
    gradeDiff μ V V' (V.xi 0 - l) 0 = (leftBd V l - leftBd V' l).coeff μ := by
  simp [gradeDiff, gradeAdj, leftBd, hM, coeff_sub]

/-- **`ph:first-grade` from its boundary inputs.** -/
theorem firstGradeConclusion_of_boundary {μ t : ℕ} (V : Profile n) (V' : Profile n')
    (hM : V.xi 0 = V'.xi 0) (h3 : 3 ≤ V.xi 0)
    (hfirst : ∀ g < μ, ∀ j k, gradeDiff g V V' j k = 0)
    (hcp : CoupledEq V V') (hdg : DiagonalEq V V') (hκ : CornerGrade V V' t)
    (hw : HalfWindow μ V V') : FirstGradeConclusion μ V V' := by
  classical
  obtain ⟨hκeq, hκt, hgt, hct⟩ := hκ
  set M := V.xi 0 with hMdef
  -- the least index with a nonzero boundary difference in grade `μ`
  let Pbad : ℕ → Prop := fun i => 1 ≤ i ∧
    ((rightBd V i - rightBd V' i).coeff μ ≠ 0 ∨ (leftBd V i - leftBd V' i).coeff μ ≠ 0)
  have hex : ∃ i, Pbad i := by
    obtain ⟨b, hb1, -, hb⟩ := hw; exact ⟨b, hb1, hb⟩
  set a := Nat.find hex with ha
  have haP : Pbad a := Nat.find_spec hex
  have hamin : ∀ i < a, ¬ Pbad i := fun i hi => Nat.find_min hex hi
  have hale : (a : ℤ) ≤ M / 2 := by
    obtain ⟨b, hb1, hb2, hb⟩ := hw
    have : a ≤ b := Nat.find_min' hex ⟨hb1, hb⟩
    omega
  have ha1 : 1 ≤ a := haP.1
  have hlow : ∀ i, 0 < i → i < a → (rightBd V i - rightBd V' i).coeff μ = 0 ∧
      (leftBd V i - leftBd V' i).coeff μ = 0 := by
    intro i hi hia
    have := hamin i hia
    simp only [Pbad, not_and, not_or, not_not] at this
    exact this (by omega)
  have hδg : ∀ i, ∀ e < μ, (rightBd V i - rightBd V' i).coeff e = 0 := fun i e he => by
    rw [← gradeDiff_right e V V' i hM]; exact hfirst e he _ _
  have hδc : ∀ l, ∀ e < μ, (leftBd V l - leftBd V' l).coeff e = 0 := fun l e he => by
    rw [← gradeDiff_left e V V' l hM]; exact hfirst e he _ _
  have hopp := coupling_coeff (rightBd V 0) (rightBd V) (leftBd V) (rightBd V') (leftBd V') ha1
    hκt rfl (leftBd_zero V) hκeq.symm (by rw [leftBd_zero]; exact hκeq.symm)
    (fun l e he => (hct l e he).1) (fun i e he => (hgt i e he).2) hδg hδc hlow
    (hcp a (by omega))
  have hU : (leftBd V a - leftBd V' a).coeff μ ≠ 0 := by
    rcases haP.2 with h | h
    · intro h'; apply h; linear_combination hopp - h'
    · exact h
  -- the diagonal sum at distance `d = M - a`, in grade `μ`
  set d : ℤ := M - a with hd
  have hdiag : ∑ k ∈ Icc 0 (M - d), gradeDiff μ V V' (k + d) k = 0 := by
    have := congrArg (fun p : GradedRing => p.coeff μ) (hdg d (by omega) (by omega))
    simpa [finsetSum_coeff, gradeDiff, gradeAdj, coeff_sub] using this
  have hMd : M - d = (a : ℤ) := by omega
  have hleft : gradeDiff μ V V' d 0 = (leftBd V a - leftBd V' a).coeff μ := by
    rw [hd, gradeDiff_left μ V V' a hM]
  have hright : gradeDiff μ V V' M (M - d) = (rightBd V a - rightBd V' a).coeff μ := by
    rw [hMd, gradeDiff_right μ V V' a hM]
  have hsplit : ∑ k ∈ Icc 0 (M - d), gradeDiff μ V V' (k + d) k =
      gradeDiff μ V V' d 0 + ∑ k ∈ Icc 1 (M - d), gradeDiff μ V V' (k + d) k := by
    rw [show Icc (0 : ℤ) (M - d) = insert 0 (Icc 1 (M - d)) by
      ext x; simp only [mem_Icc, mem_insert]; omega, sum_insert (by simp)]
    simp
  refine ⟨d, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hleft]; exact hU
  · rw [hleft, hright]; linear_combination hopp
  · intro D hD1 hD2
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = M - D := ⟨(M - D).toNat, by omega⟩
    have hDj : D = M - j := by omega
    subst hDj
    rw [gradeDiff_left μ V V' j hM, show M - (M - (j : ℤ)) = (j : ℤ) by ring,
      gradeDiff_right μ V V' j hM]
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      simp [leftBd_zero, hκeq]
    · exact ⟨(hlow j hj0 (by omega)).2, (hlow j hj0 (by omega)).1⟩
  · unfold prefixSum
    rw [show Icc (M - d) (M - d) = {M - d} from Icc_self _, sum_singleton,
      show M - d + d = M by ring, hright]
    have h1 : ∑ k ∈ Icc 1 (M - d), gradeDiff μ V V' (k + d) k = - gradeDiff μ V V' d 0 := by
      linear_combination hdiag - hsplit
    rw [h1, hleft]
    linear_combination hopp
  · unfold prefixSum
    have h1 : ∑ k ∈ Icc 1 (M - d), gradeDiff μ V V' (k + d) k = - gradeDiff μ V V' d 0 := by
      linear_combination hdiag - hsplit
    rw [h1, neg_neg, hleft]; exact hU
  · intro b hb
    unfold prefixSum
    rw [Icc_eq_empty (by omega), sum_empty, neg_zero]

end Assembly

end SkewRibbonRecognition.Endpoints
