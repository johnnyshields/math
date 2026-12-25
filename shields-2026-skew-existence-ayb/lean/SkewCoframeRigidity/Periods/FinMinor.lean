/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Periods/FinMinor.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Periods.Periodic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Finset.Sort

/-!
# Minors indexed by sets of positions, and the coefficient of a repeated diagonal variable

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Erasing common flags»
(`sc:componentwise-erasure`, the diagonal-degree calculation).

`minorFS L X Y` is the minor of `L : ℕ → ℕ → R` with row set `X` and column set `Y`, both listed
increasingly.  If `J ⊆ X ∩ Y` and the diagonal entries `L j j`, `j ∈ J`, are one indeterminate `δ`
while all other entries are constants, then `minorFS L X Y` has degree at most `|J|` in `δ` and
its coefficient of `δ^{|J|}` is, up to a sign, the complementary minor `minorFS L (X ∖ J) (Y ∖ J)`.

Sorry-free.
-/


namespace SkewCoframeRigidity.Periods

open Matrix Finset

variable {R : Type*} [CommRing R]

/-- The minor of `L` with row set `X` and column set `Y` (both listed increasingly); zero when the
two sets have different cardinality. -/
noncomputable def minorFS (L : ℕ → ℕ → R) (X Y : Finset ℕ) : R :=
  if h : X.card = Y.card then
    (Matrix.of fun i j : Fin X.card => L (X.orderEmbOfFin rfl i) (Y.orderEmbOfFin h.symm j)).det
  else 0

theorem minorFS_of_card_eq (L : ℕ → ℕ → R) {X Y : Finset ℕ} (h : X.card = Y.card) :
    minorFS L X Y =
      (Matrix.of fun i j : Fin X.card => L (X.orderEmbOfFin rfl i) (Y.orderEmbOfFin h.symm j)).det := by
  unfold minorFS; rw [dif_pos h]

/-- Removing the element `j` from the increasing enumeration of `X`. -/
theorem orderEmbOfFin_erase {X : Finset ℕ} {k : ℕ} (hX : X.card = k + 1) {j : ℕ} (hj : j ∈ X)
    (a : Fin (k + 1)) (ha : X.orderEmbOfFin hX a = j) (i : Fin k) :
    (X.erase j).orderEmbOfFin (by rw [Finset.card_erase_of_mem hj, hX]; rfl) i =
      X.orderEmbOfFin hX (a.succAbove i) := by
  symm
  have := Finset.orderEmbOfFin_unique (s := X.erase j)
    (h := (by rw [Finset.card_erase_of_mem hj, hX]; rfl : (X.erase j).card = k))
    (f := fun i => X.orderEmbOfFin hX (a.succAbove i)) ?_ ?_
  · exact congrFun this i
  · intro i
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.orderEmbOfFin_mem _ _ _⟩
    rw [← ha]
    intro h
    exact (Fin.succAbove_ne a i) ((X.orderEmbOfFin hX).injective h)
  · intro i i' hii'
    exact (X.orderEmbOfFin hX).strictMono (a.strictMono_succAbove hii')

theorem minorFS_eq_det (L : ℕ → ℕ → R) {X Y : Finset ℕ} {k : ℕ} (hX : X.card = k)
    (hY : Y.card = k) :
    minorFS L X Y =
      (Matrix.of fun i j : Fin k => L (X.orderEmbOfFin hX i) (Y.orderEmbOfFin hY j)).det := by
  subst hX
  rw [minorFS_of_card_eq L hY.symm]

theorem minorFS_split (L : ℕ → ℕ → R) {X Y : Finset ℕ} (hc : X.card = Y.card) {j : ℕ}
    (hjX : j ∈ X) (hjY : j ∈ Y) :
    ∃ ε : R, (ε = 1 ∨ ε = -1) ∧
      minorFS L X Y = ε * L j j * minorFS L (X.erase j) (Y.erase j) +
        minorFS (fun x y => if x = j ∧ y = j then 0 else L x y) X Y := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, X.card = k + 1 :=
    ⟨X.card - 1, by have := Finset.card_pos.2 ⟨j, hjX⟩; omega⟩
  have hkY : Y.card = k + 1 := hc ▸ hk
  have hXe : (X.erase j).card = k := by rw [Finset.card_erase_of_mem hjX, hk]; rfl
  have hYe : (Y.erase j).card = k := by rw [Finset.card_erase_of_mem hjY, hkY]; rfl
  obtain ⟨a, ha⟩ : ∃ a : Fin (k + 1), X.orderEmbOfFin hk a = j := by
    have := Finset.range_orderEmbOfFin X hk
    have hj : j ∈ Set.range (X.orderEmbOfFin hk) := by rw [this]; exact hjX
    exact hj
  obtain ⟨b, hb⟩ : ∃ b : Fin (k + 1), Y.orderEmbOfFin hkY b = j := by
    have := Finset.range_orderEmbOfFin Y hkY
    have hj : j ∈ Set.range (Y.orderEmbOfFin hkY) := by rw [this]; exact hjY
    exact hj
  set A : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    Matrix.of fun i i' => L (X.orderEmbOfFin hk i) (Y.orderEmbOfFin hkY i') with hA
  set A' : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    Matrix.updateRow A a (Function.update (A a) b 0) with hA'
  have hrow : A a = Function.update (A a) b 0 + (A a b) • (Pi.single b 1 : Fin (k + 1) → R) := by
    funext i'
    by_cases h : i' = b
    · subst h; simp
    · simp [Function.update_of_ne h, Pi.single_apply, h]
  have hdetA : A.det = A'.det + A a b * (A.adjugate b a) := by
    have h1 : A = Matrix.updateRow A a
        (Function.update (A a) b 0 + (A a b) • (Pi.single b 1 : Fin (k + 1) → R)) := by
      rw [← hrow]; simp
    conv_lhs => rw [h1]
    rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.adjugate_apply]
  have hsub : A.submatrix a.succAbove b.succAbove =
      Matrix.of fun i i' : Fin k => L ((X.erase j).orderEmbOfFin hXe i)
        ((Y.erase j).orderEmbOfFin hYe i') := by
    refine Matrix.ext fun i i' => ?_
    simp only [hA, Matrix.submatrix_apply, Matrix.of_apply]
    rw [orderEmbOfFin_erase hk hjX a ha i, orderEmbOfFin_erase hkY hjY b hb i']
  have hdetA' : A'.det = minorFS (fun x y => if x = j ∧ y = j then 0 else L x y) X Y := by
    rw [minorFS_eq_det _ hk hkY]
    congr 1
    refine Matrix.ext fun i i' => ?_
    simp only [hA', hA, Matrix.updateRow_apply, Matrix.of_apply]
    by_cases hi : i = a
    · subst hi
      by_cases hi' : i' = b
      · subst hi'; simp [ha, hb]
      · have : ¬ (X.orderEmbOfFin hk i = j ∧ Y.orderEmbOfFin hkY i' = j) := by
          rintro ⟨-, h2⟩; exact hi' ((Y.orderEmbOfFin hkY).injective (h2.trans hb.symm))
        simp [Function.update_of_ne hi', this]
    · have : ¬ (X.orderEmbOfFin hk i = j ∧ Y.orderEmbOfFin hkY i' = j) := by
        rintro ⟨h1, -⟩; exact hi ((X.orderEmbOfFin hk).injective (h1.trans ha.symm))
      simp [hi, this]
  refine ⟨(-1) ^ (a + b : ℕ), ?_, ?_⟩
  · rcases neg_one_pow_eq_or R (a + b : ℕ) with h | h
    · exact Or.inl h
    · exact Or.inr h
  · rw [minorFS_eq_det L hk hkY, hdetA, hdetA', Matrix.adjugate_fin_succ_eq_det_submatrix, hsub,
      ← minorFS_eq_det L hXe hYe]
    have hAab : A a b = L j j := by simp [hA, ha, hb]
    rw [hAab]
    ring

section Degree

open Polynomial

variable {S : Type*} [CommRing S] [Nontrivial S]

theorem natDegree_minorFS_le (L : ℕ → ℕ → S[X]) (X Y J : Finset ℕ)
    (hL : ∀ x ∈ X, ∀ y ∈ Y, (L x y).natDegree ≤ if x = y ∧ x ∈ J then 1 else 0) :
    (minorFS L X Y).natDegree ≤ J.card := by
  classical
  unfold minorFS
  split_ifs with hc
  swap
  · simp
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  set M : Matrix (Fin X.card) (Fin X.card) S[X] :=
    Matrix.of fun i j : Fin X.card => L (X.orderEmbOfFin rfl i) (Y.orderEmbOfFin hc.symm j) with hM
  calc ∑ i : Fin X.card, (M (σ i) i).natDegree
      ≤ ∑ i : Fin X.card, (if X.orderEmbOfFin rfl (σ i) = Y.orderEmbOfFin hc.symm i ∧
          X.orderEmbOfFin rfl (σ i) ∈ J then 1 else 0) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact hL _ (Finset.orderEmbOfFin_mem _ _ _) _ (Finset.orderEmbOfFin_mem _ _ _)
    _ = (Finset.univ.filter fun i : Fin X.card => X.orderEmbOfFin rfl (σ i) =
          Y.orderEmbOfFin hc.symm i ∧ X.orderEmbOfFin rfl (σ i) ∈ J).card := by
        rw [Finset.card_filter]
    _ ≤ J.card := by
        refine Finset.card_le_card_of_injOn (fun i => X.orderEmbOfFin rfl (σ i)) ?_ ?_
        · intro i hi
          exact (Finset.mem_filter.1 hi).2.2
        · intro i _ i' _ h
          exact σ.injective ((X.orderEmbOfFin rfl).injective h)

theorem minorFS_const (L : ℕ → ℕ → S[X]) (X Y : Finset ℕ)
    (hL : ∀ x ∈ X, ∀ y ∈ Y, (L x y).natDegree = 0) :
    minorFS L X Y = Polynomial.C (minorFS (fun x y => (L x y).coeff 0) X Y) := by
  unfold minorFS
  split_ifs with hc
  · have hmat : (Matrix.of fun i j : Fin X.card =>
          L (X.orderEmbOfFin rfl i) (Y.orderEmbOfFin hc.symm j)) =
        (Polynomial.C : S →+* S[X]).mapMatrix (Matrix.of fun i j : Fin X.card =>
          (L (X.orderEmbOfFin rfl i) (Y.orderEmbOfFin hc.symm j)).coeff 0) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
      exact Polynomial.eq_C_of_natDegree_eq_zero
        (hL _ (Finset.orderEmbOfFin_mem _ _ _) _ (Finset.orderEmbOfFin_mem _ _ _))
    rw [hmat, ← RingHom.map_det]
  · simp

/-- The coefficient of `δ^{|J|}` of a minor in which the diagonal entries on `J` are the
indeterminate `δ` and all other entries are constants is, up to a sign, the complementary
minor. -/
theorem topCoeff_minorFS : ∀ (m : ℕ) (X Y J : Finset ℕ) (L : ℕ → ℕ → S[X]), J.card = m →
    X.card = Y.card → J ⊆ X → J ⊆ Y → (∀ j ∈ J, L j j = Polynomial.X) →
    (∀ x ∈ X, ∀ y ∈ Y, ¬ (x = y ∧ x ∈ J) → (L x y).natDegree = 0) →
    (minorFS L X Y).natDegree ≤ m ∧ ∃ ε : S, (ε = 1 ∨ ε = -1) ∧
      (minorFS L X Y).coeff m = ε * minorFS (fun x y => (L x y).coeff 0) (X \ J) (Y \ J) := by
  classical
  intro m
  induction m with
  | zero =>
    intro X Y J L hJ hc hJX hJY hdiag hoff
    have hJe : J = ∅ := Finset.card_eq_zero.1 hJ
    subst hJe
    have := minorFS_const L X Y (fun x hx y hy => hoff x hx y hy (by simp))
    refine ⟨by rw [this]; exact (Polynomial.natDegree_C _).le, 1, Or.inl rfl, ?_⟩
    rw [this, Polynomial.coeff_C_zero, one_mul]
    simp
  | succ m ih =>
    intro X Y J L hJ hc hJX hJY hdiag hoff
    obtain ⟨j, hj⟩ : J.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨ε₁, hε₁, hsplit⟩ := minorFS_split L hc (hJX hj) (hJY hj)
    have hJe : (J.erase j).card = m := by rw [Finset.card_erase_of_mem hj, hJ]; rfl
    have hih := ih (X.erase j) (Y.erase j) (J.erase j) L hJe
      (by rw [Finset.card_erase_of_mem (hJX hj), Finset.card_erase_of_mem (hJY hj), hc])
      (Finset.erase_subset_erase j hJX) (Finset.erase_subset_erase j hJY)
      (fun j' hj' => hdiag j' (Finset.mem_of_mem_erase hj'))
      (fun x hx y hy hnot => hoff x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
        (by
          rintro ⟨h1, h2⟩
          exact hnot ⟨h1, Finset.mem_erase.2 ⟨by
            rintro rfl
            exact (Finset.mem_erase.1 hx).1 rfl, h2⟩⟩))
    obtain ⟨hdeg1, ε', hε', hcoef1⟩ := hih
    -- the second term has degree below `m + 1`
    have hdeg2 : (minorFS (fun x y => if x = j ∧ y = j then 0 else L x y) X Y).natDegree ≤ m := by
      rw [← hJe]
      apply natDegree_minorFS_le
      intro x hx y hy
      by_cases hxy : x = j ∧ y = j
      · simp [hxy]
      · simp only [hxy, if_false]
        by_cases hmark : x = y ∧ x ∈ J.erase j
        · obtain ⟨hxy', hmem⟩ := hmark
          subst hxy'
          rw [if_pos ⟨rfl, hmem⟩, hdiag x (Finset.mem_of_mem_erase hmem)]
          simp
        · rw [if_neg hmark]
          have : ¬ (x = y ∧ x ∈ J) := by
            rintro ⟨h1, h2⟩
            apply hmark
            refine ⟨h1, Finset.mem_erase.2 ⟨?_, h2⟩⟩
            rintro rfl
            exact hxy ⟨rfl, h1 ▸ rfl⟩
          rw [hoff x hx y hy this]
    have hsets1 : (X.erase j) \ (J.erase j) = X \ J := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h2, fun h => h3 ⟨h1, h⟩⟩
      · rintro ⟨h2, h3⟩
        exact ⟨⟨fun h => h3 (h ▸ hj), h2⟩, fun h => h3 h.2⟩
    have hsets2 : (Y.erase j) \ (J.erase j) = Y \ J := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h2, fun h => h3 ⟨h1, h⟩⟩
      · rintro ⟨h2, h3⟩
        exact ⟨⟨fun h => h3 (h ▸ hj), h2⟩, fun h => h3 h.2⟩
    rw [hsets1, hsets2] at hcoef1
    have hLjj := hdiag j hj
    rw [hsplit, hLjj]
    set Mn := minorFS L (X.erase j) (Y.erase j) with hMn
    have hcoefX : ∀ ε : S[X], (ε = 1 ∨ ε = -1) →
        (ε * Polynomial.X * Mn).natDegree ≤ m + 1 ∧
        (ε * Polynomial.X * Mn).coeff (m + 1) = ε.coeff 0 * Mn.coeff m := by
      intro ε hε
      rcases hε with h | h <;> subst h
      · refine ⟨?_, ?_⟩
        · rw [one_mul]
          refine (Polynomial.natDegree_mul_le).trans ?_
          rw [Polynomial.natDegree_X]; omega
        · rw [one_mul, Polynomial.coeff_X_mul]; simp
      · refine ⟨?_, ?_⟩
        · rw [show (-1 : S[X]) * Polynomial.X * Mn = -(Polynomial.X * Mn) by ring,
            Polynomial.natDegree_neg]
          refine (Polynomial.natDegree_mul_le).trans ?_
          rw [Polynomial.natDegree_X]; omega
        · rw [show (-1 : S[X]) * Polynomial.X * Mn = -(Polynomial.X * Mn) by ring,
            Polynomial.coeff_neg, Polynomial.coeff_X_mul]; simp
    obtain ⟨hd1, hc1⟩ := hcoefX ε₁ hε₁
    refine ⟨(Polynomial.natDegree_add_le _ _).trans (max_le hd1 (by omega)), ?_⟩
    have h0 : (minorFS (fun x y => if x = j ∧ y = j then 0 else L x y) X Y).coeff (m + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [Polynomial.coeff_add, h0, add_zero, hc1, hcoef1]
    rcases hε₁ with h | h
    · subst h
      rcases hε' with h' | h'
      · exact ⟨1, Or.inl rfl, by simp [h']⟩
      · exact ⟨-1, Or.inr rfl, by simp [h']⟩
    · subst h
      rcases hε' with h' | h'
      · exact ⟨-1, Or.inr rfl, by simp [h']⟩
      · exact ⟨1, Or.inl rfl, by simp [h']⟩

end Degree

end SkewCoframeRigidity.Periods
