/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersFree.lean (cited clock)
import SkewRestorationClock.Windows.BordersKernel
import SkewRestorationClock.Windows.BordersLift
import SkewRestorationClock.Operators.Border

/-!
# The end input below `p` is a quotient in the letters below `p`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "the products use only `h_1, …, h_{p-1}`".

For a board of `M_H` whose rows `R` and columns `Cc` below `p` (as position sets, `0 ∉ Cc`) have a
nonzero sorted minor, each coefficient `j < p` of the forward input is `a / b` with `a, b ∈ Λ`,
`b ≠ 0`, and every letter of `a` and `b` below `p` (`borderU_free`), by solving the prefix system
`A x = -β`, `x = -adj(A) β / det A`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators Matrix PowerSeries MvPolynomial Finset

/-- The elements of `Λ` in the letters below `p`. -/
noncomputable def LowLetters (p : ℕ) : Subalgebra ℚ Lambda := supported ℚ (LeSet ((p : ℤ) - 1))

theorem toep_mem_low {p ρ c : ℕ} (hρ : ρ < p) : toep ρ c ∈ LowLetters p :=
  hh_mem_le _ _ (by omega)

/-- **Cramer's rule for the prefix system.**  A vector `z` supported on `Cc` below `p` solving the
truncated Toeplitz equations at the rows `R` with right-hand side `g` satisfies
`det · z (cW k) = (adj A · g) k`, `A` the sorted prefix square. -/
theorem cramer_prefix {p n : ℕ} (R Cc : Finset ℕ) (hn : Cc.card = n) (hC : ∀ x ∈ Cc, x < p)
    (hcard : R.card = n)
    (g : ℕ → Lambda) (z : ℕ → LambdaField) (hz : ∀ c < p, c ∉ Cc → z c = 0)
    (hρ : ∀ ρ ∈ R, ∑ c ∈ Finset.range p,
      (if c ≤ ρ then coeff (ρ - c) (jtSeries : PowerSeries LambdaField) else 0) * z c =
        algebraMap Lambda LambdaField (g ρ)) (k : Fin n) :
    algebraMap Lambda LambdaField (bd toep R Cc) * z (Cc.orderEmbOfFin hn k) =
      algebraMap Lambda LambdaField
        ((Matrix.of fun i j : Fin n => toep (R.orderEmbOfFin hcard i)
          (Cc.orderEmbOfFin hn j)).adjugate.mulVec
          (fun i => g (R.orderEmbOfFin hcard i)) k) := by
  classical
  let rW := R.orderEmbOfFin hcard
  let cW := Cc.orderEmbOfFin hn
  let A : Matrix (Fin n) (Fin n) Lambda := Matrix.of fun i j => toep (rW i) (cW j)
  let y : Fin n → LambdaField := fun j => z (cW j)
  have hentry : ∀ ρ c : ℕ, (if c ≤ ρ then coeff (ρ - c) (jtSeries : PowerSeries LambdaField)
      else 0) = algebraMap Lambda LambdaField (toep ρ c) := by
    intro ρ c
    by_cases h : c ≤ ρ
    · simp only [h, ↓reduceIte, jtSeries, coeff_mk, toep]
      congr 2
      omega
    · simp only [h, ↓reduceIte, toep]
      rw [hh_of_neg (by omega), map_zero]
  have hsum : ∀ i, ∑ j, (A.map (algebraMap Lambda LambdaField)) i j * y j =
      algebraMap Lambda LambdaField (g (rW i)) := by
    intro i
    have := hρ (rW i) (Finset.orderEmbOfFin_mem R hcard i)
    have e1 : ∑ c ∈ Finset.range p, (if c ≤ rW i then coeff (rW i - c)
        (jtSeries : PowerSeries LambdaField) else 0) * z c =
        ∑ c ∈ Cc, (if c ≤ rW i then coeff (rW i - c) (jtSeries : PowerSeries LambdaField)
          else 0) * z c := by
      symm
      refine Finset.sum_subset (fun x hx => Finset.mem_range.2 (hC x hx)) fun c hc hcC => ?_
      rw [hz c (Finset.mem_range.1 hc) hcC, mul_zero]
    rw [e1] at this
    have e2 : ∑ c ∈ Cc, (if c ≤ rW i then coeff (rW i - c) (jtSeries : PowerSeries LambdaField)
        else 0) * z c = ∑ j, (A.map (algebraMap Lambda LambdaField)) i j * y j := by
      rw [← Finset.image_orderEmbOfFin_univ Cc hn, Finset.sum_image]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [hentry]
        rfl
      · intro a _ b _ hab
        exact (Cc.orderEmbOfFin hn).injective hab
    rw [← e2]; exact this
  have hmv : (A.map (algebraMap Lambda LambdaField)) *ᵥ y =
      fun i => algebraMap Lambda LambdaField (g (rW i)) := funext hsum
  have h1 := congrArg (fun v => (A.map (algebraMap Lambda LambdaField)).adjugate *ᵥ v) hmv
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec] at h1
  have h2 := congrFun h1 k
  have hdet : (A.map (algebraMap Lambda LambdaField)).det =
      algebraMap Lambda LambdaField (bd toep R Cc) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, bd_eq_det toep hcard hn]
  rw [hdet] at h2
  have hadj : (A.map (algebraMap Lambda LambdaField)).adjugate =
      A.adjugate.map (algebraMap Lambda LambdaField) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
  rw [hadj] at h2
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  rw [h2]
  simp [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
  rfl

theorem vars_lt_of_low {p : ℕ} {x : Lambda} (hx : x ∈ LowLetters p) :
    ∀ t ∈ x.vars, (t : ℕ) < p := by
  intro t ht
  have := (mem_supported.1 hx) (Finset.mem_coe.2 ht)
  simp only [LeSet, Set.mem_ofPred_eq] at this
  omega

theorem low_adj_mulVec {p n : ℕ} (A : Matrix (Fin n) (Fin n) Lambda) (g : Fin n → Lambda)
    (hA : ∀ i j, A i j ∈ LowLetters p) (hg : ∀ i, g i ∈ LowLetters p) (k : Fin n) :
    (A.adjugate *ᵥ g) k ∈ LowLetters p := by
  simp only [Matrix.mulVec, dotProduct]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_ (hg i)
  rw [Matrix.adjugate_apply]
  refine det_mem_subalgebra _ _ fun a b => ?_
  by_cases h : a = i
  · subst h
    simp only [Matrix.updateRow_self, Pi.single_apply]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  · simp only [Matrix.updateRow_ne h]
    exact hA a b

/-- **The forward input below `p` is a quotient in the letters below `p`.** -/
theorem borderU_free {m p : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hp : p ≤ m + 1) (R Cc : Finset ℕ)
    (hR : ∀ ρ, ρ ∈ R ↔ ρ < p ∧ ρ ∈ posSet I) (hCc : ∀ c, c ∈ Cc ↔ c < p ∧ c ∈ posSet C)
    (hcard : R.card = Cc.card) (hne : bd toep R Cc ≠ 0) {j : ℕ} (hj : j < p) :
    ∃ a b : Lambda, b ≠ 0 ∧ (∀ t ∈ a.vars, (t : ℕ) < p) ∧ (∀ t ∈ b.vars, (t : ℕ) < p) ∧
      borderU (mulMat m jtSeries) L 0 ⟨j, by omega⟩ * algebraMap Lambda LambdaField b =
        algebraMap Lambda LambdaField a := by
  classical
  set u := borderU (mulMat m jtSeries) L 0 with hu
  have hjm : j < m + 1 := by omega
  by_cases hjC : j ∈ Cc
  swap
  · -- not a selected column: the coefficient is 1 at 0 and 0 elsewhere
    by_cases hj0 : j = 0
    · subst hj0
      have e1 : u ⟨0, hjm⟩ = 1 := borderU_a (M := mulMat m jtSeries) (L := L) 0 hL.row_eq_zero h0
      exact ⟨1, 1, one_ne_zero, by simp, by simp, by rw [e1]; simp⟩
    · have e1 : u ⟨j, hjm⟩ = 0 :=
        borderU_eq_zero (M := mulMat m jtSeries) (L := L) 0 hL.row_eq_zero
          (fun h => hjC ((hCc j).2 ⟨hj, hjm, h⟩)) (fun h => hj0 (by simpa using congrArg Fin.val h))
      exact ⟨0, 1, one_ne_zero, by simp, by simp, by rw [e1]; simp⟩
  · set n := Cc.card with hn
    have hRn : R.card = n := hcard
    let rW := R.orderEmbOfFin hRn
    let cW := Cc.orderEmbOfFin hn.symm
    let z : ℕ → LambdaField := fun c => if c = 0 then 0 else extVec u c
    let g : ℕ → Lambda := fun ρ => -toep ρ 0
    have hCcp : ∀ x ∈ Cc, x < p := fun x hx => ((hCc x).1 hx).1
    have hz : ∀ c < p, c ∉ Cc → z c = 0 := by
      intro c hc hcC
      by_cases hc0 : c = 0
      · simp [z, hc0]
      · have hcm : c < m + 1 := by omega
        simp only [z, hc0, ite_false, extVec, hcm, ↓reduceDIte]
        exact borderU_eq_zero (M := mulMat m jtSeries) (L := L) 0 hL.row_eq_zero
          (fun h => hcC ((hCc c).2 ⟨hc, by omega, h⟩)) (fun h => hc0 (by simpa using congrArg Fin.val h))
    have hρ : ∀ ρ ∈ R, ∑ c ∈ Finset.range p,
        (if c ≤ ρ then coeff (ρ - c) (jtSeries : PowerSeries LambdaField) else 0) * z c =
          algebraMap Lambda LambdaField (g ρ) := by
      intro ρ hρR
      obtain ⟨hρp, hρI⟩ := (hR ρ).1 hρR
      obtain ⟨hρm, hρI'⟩ := hρI
      have e1 := sum_mul_borderU_of_mem (M := mulMat m jtSeries) (0 : Fin (m + 1)) hL hρI'
      rw [sum_mulMat_prefix u ⟨ρ, hρm⟩ hρp hp] at e1
      have hu0 : extVec u 0 = 1 := by
        have hm0 : 0 < m + 1 := by omega
        simp only [extVec, hm0, ↓reduceDIte]
        exact borderU_a (M := mulMat m jtSeries) (L := L) 0 hL.row_eq_zero h0
      have hsplit : ∀ c, (if c ≤ ρ then coeff (ρ - c) (jtSeries : PowerSeries LambdaField)
          else 0) * extVec u c = (if c ≤ ρ then coeff (ρ - c) (jtSeries : PowerSeries LambdaField)
          else 0) * z c + (if c = 0 then (if c ≤ ρ then coeff (ρ - c)
            (jtSeries : PowerSeries LambdaField) else 0) else 0) := by
        intro c
        by_cases hc : c = 0
        · subst hc; simp [z, hu0]
        · simp [z, hc]
      simp only [hsplit, Finset.sum_add_distrib] at e1
      have e2 : ∑ c ∈ Finset.range p, (if c = 0 then (if c ≤ ρ then coeff (ρ - c)
          (jtSeries : PowerSeries LambdaField) else 0) else 0) =
          algebraMap Lambda LambdaField (toep ρ 0) := by
        rw [Finset.sum_ite_eq' (Finset.range p) 0]
        rw [if_pos (Finset.mem_range.2 (by omega))]
        simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, jtSeries, coeff_mk, toep]
        simp [hh_natCast, hPos]
      have : ∑ c ∈ Finset.range p, (if c ≤ ρ then coeff (ρ - c)
          (jtSeries : PowerSeries LambdaField) else 0) * z c =
          -algebraMap Lambda LambdaField (toep ρ 0) := by
        rw [e2] at e1
        exact eq_neg_of_add_eq_zero_left e1
      rw [this]
      simp [g]
    obtain ⟨k, hk⟩ : ∃ k : Fin n, cW k = j := by
      have : j ∈ Set.range cW := by rw [Finset.range_orderEmbOfFin]; exact hjC
      exact this
    have key := cramer_prefix R Cc hn.symm hCcp hRn g z hz hρ k
    set A : Matrix (Fin n) (Fin n) Lambda :=
      Matrix.of fun i j : Fin n => toep (R.orderEmbOfFin hRn i) (Cc.orderEmbOfFin hn.symm j) with hA
    have hAlow : ∀ i j, A i j ∈ LowLetters p := fun i j => toep_mem_low
      (((hR _).1 (Finset.orderEmbOfFin_mem R hRn i)).1)
    have hglow : ∀ i, (fun i => g (R.orderEmbOfFin hRn i)) i ∈ LowLetters p := fun i => by
      have := toep_mem_low (c := 0) (((hR _).1 (Finset.orderEmbOfFin_mem R hRn i)).1)
      exact Subalgebra.neg_mem _ this
    refine ⟨(A.adjugate.mulVec fun i => g (R.orderEmbOfFin hRn i)) k, bd toep R Cc, hne, ?_, ?_, ?_⟩
    · exact vars_lt_of_low (low_adj_mulVec A _ hAlow hglow k)
    · rw [bd_eq_det toep hRn hn.symm]
      exact vars_lt_of_low (det_mem_subalgebra _ _ hAlow)
    · have hzj : z j = u ⟨j, hjm⟩ := by
        by_cases hj0 : j = 0
        · exfalso
          exact h0 (by
            have := (hCc j).1 hjC
            obtain ⟨hh, hm⟩ := this.2
            subst hj0
            exact hm)
        · have hjm' : j ≤ m := by omega
          simp only [z, hj0, if_false, extVec, dite_eq_ite]
          simp [hjm']
      have hzj' : z (cW k) = u ⟨j, hjm⟩ := by rw [hk]; exact hzj
      rw [mul_comm, ← hzj', ← key]

end SkewRestorationClock.Windows
