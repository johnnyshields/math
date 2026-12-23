-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/AtomInventory.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/AtomInventory.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/AtomInventory.lean (dependency closure of the cell admission)
import SkewClassInflation.ProfileMergeReadings
import SkewClassInflation.RibbonCellChains
import SkewClassInflation.ZeroJoinRecurrence
import SkewClassInflation.FactorMatching
import SkewJacobiNegative.HomogeneousIrreducibility

/-!
# Atoms and the zero-seam cluster expansion

Formalizes `shields-2026-skew-period-comparison.tex`, «Primitive least-common-multiple
comparison» (`sec:lcm`, the paragraph defining atoms and the first sentence of
`lem:atom-inventory`, with the consecutive-cluster expansion of its proof).

A connected profile is cut at every zero gap into maximal positive-gap blocks, its atoms; the
profile is the zero join of its atom word (`exists_atom_word`).  Covered:

* `schur_zero_seam`: at a zero seam the Jacobi--Trudi board is block lower-triangular except for
  one unit entry, so `s_P = s_L s_R - s_{P/c}` holds for every profile, with no thickness premise.
* `schur_atomFold`: the consecutive-cluster expansion of a zero-join word, in its recursive form
  `clusterSum`, and `clusterSum_eq_sum_masks`, the explicit signed sum over consecutive partitions.
* `topPoly_atomFold`: the top ordinary homogeneous component is the product of the atoms' top
  polynomials.
* `topPoly_irreducible`: the top polynomial of a positive-gap block is irreducible; for at least two
  rows it is the homogenized Schur function of the decrement, renamed `h̃_j ↦ h_{j+1}`.
* `atom_inventory`: Schur equality determines the multiset of atom row counts, spans and top
  polynomials, singleton atoms included.

Not covered here: the window maxima `M_j` and the selected span-count multiplicity (second sentence
of `lem:atom-inventory`), and the atom word of an empty ribbon composition.

Sorry-free.
-/

namespace SkewPeriodComparison.AtomInventory

open SkewJacobiNegative SkewJacobiNegative.GeneralHessenberg MvPolynomial
open SkewClassInflation (ConnectedProfile)

/-! ### The zero-seam recurrence without thickness -/

/-- **Zero-seam recurrence.**  At a zero gap every lower-left entry of the Jacobi--Trudi board has
negative index except the single unit at the seam, so clearing that unit leaves a block-triangular
board.  No thickness hypothesis is used. -/
theorem schur_zero_seam {n : ℕ} (P : Gluing.Profile (n + 1)) (c : Fin (n + 1))
    (hc : P.g c = 0) :
    P.toBetaDiagram.schur =
      (leftOfSeam P c).toBetaDiagram.schur * (rightOfSeam P c).toBetaDiagram.schur -
        (contract P c).toBetaDiagram.schur := by
  classical
  have hg := P.xi_succ_sub_zeta_castSucc c
  rw [hc, Nat.cast_zero] at hg
  have ht : ∀ i : Fin (n + 2), ¬ i.val ≤ c.val → ∀ j : Fin (n + 2), j.val ≤ c.val →
      clearEntry P.toBetaDiagram.matrix c.succ c.castSucc i j = 0 := by
    intro i hi j hj
    rw [clearEntry_apply]
    split_ifs with h
    · rfl
    · have hx : P.xi i ≤ P.xi c.succ :=
        P.xi_strictAnti.antitone (show c.succ ≤ i by
          rw [Fin.le_def, Fin.val_succ]; omega)
      have hz : P.zeta c.castSucc ≤ P.zeta j :=
        P.zeta_strictAnti.antitone (show j ≤ c.castSucc by
          rw [Fin.le_def, Fin.val_castSucc]; omega)
      have hne : P.xi i - P.zeta j ≠ 0 := by
        intro h0
        apply h
        exact ⟨P.xi_strictAnti.injective (by omega), P.zeta_strictAnti.injective (by omega)⟩
      change complete (P.xi i - P.zeta j) = 0
      exact complete_of_neg (by omega)
  have hs : (-1 : CompleteRing) ^ (c.succ.val + c.castSucc.val) = -1 := by
    simp only [Fin.val_succ, Fin.val_castSucc]
    rw [show c.val + 1 + c.val = 2 * c.val + 1 by omega, pow_add, pow_mul]
    simp
  have he : P.toBetaDiagram.matrix c.succ c.castSucc = 1 := by
    change complete (P.xi c.succ - P.zeta c.castSucc) = 1
    rw [hg]
    exact complete_zero
  change P.toBetaDiagram.matrix.det = _
  rw [det_clearEntry P.toBetaDiagram.matrix c.succ c.castSucc,
    Matrix.twoBlockTriangular_det _ (fun i => i.val ≤ c.val) ht, hs, he,
    leftOfSeam_block, rightOfSeam_block, ← contract_schur]
  ring

/-- The zero join of two arbitrary profiles is their product minus their merger. -/
theorem zeroJoin_schur {n m : ℕ} (P : Gluing.Profile n) (Q : Gluing.Profile m) :
    (SkewClassInflation.Profile.zeroJoin P Q).toBetaDiagram.schur =
      P.toBetaDiagram.schur * Q.toBetaDiagram.schur -
        (SkewClassInflation.Profile.merge P Q 0 (P.r_pos _) (Q.r_pos _)).toBetaDiagram.schur := by
  have h := schur_zero_seam (SkewClassInflation.Profile.join P Q 0 (P.r_pos _) (Q.r_pos _))
    (⟨n, by omega⟩ : Fin (n + m + 1))
    (by exact SkewClassInflation.Profile.joinGaps_middle P Q 0)
  rw [SkewClassInflation.Profile.join_left_function,
    SkewClassInflation.Profile.join_right_function] at h
  exact h

/-! ### Row and gap words of joins and mergers -/

section Words

variable {n m : ℕ}

theorem join_gap_word (P : Gluing.Profile n) (Q : Gluing.Profile m) (d : ℕ)
    (hP : d < P.r (Fin.last n)) (hQ : d < Q.r 0) :
    List.ofFn (SkewClassInflation.Profile.join P Q d hP hQ).g =
      List.ofFn P.g ++ d :: List.ofFn Q.g := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_cons]
    omega
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, List.getElem_cons]
    change SkewClassInflation.Profile.joinGaps P Q d ⟨i, by simpa using hi⟩ = _
    unfold SkewClassInflation.Profile.joinGaps
    by_cases h1 : i < n
    · simp only [h1, dite_true]
    · by_cases h2 : i = n
      · subst h2
        simp
      · simp only [h1, h2, dite_false, show i - n ≠ 0 by omega]
        exact congrArg Q.g (Fin.ext (by simp only; omega))

theorem merge_row_word (P : Gluing.Profile n) (Q : Gluing.Profile m) (d : ℕ)
    (hP : d < P.r (Fin.last n)) (hQ : d < Q.r 0) :
    List.ofFn (SkewClassInflation.Profile.merge P Q d hP hQ).r =
      List.ofFn (fun i : Fin n => P.r i.castSucc) ++
        (P.r (Fin.last n) + Q.r 0 - d) :: List.ofFn (fun i : Fin m => Q.r i.succ) := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_cons]
    omega
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, List.getElem_cons]
    by_cases h1 : i < n
    · simp only [h1, dite_true]
      exact SkewClassInflation.Profile.merge_r_left P Q d hP hQ ⟨i, h1⟩
    · by_cases h2 : i = n
      · subst h2
        simp only [lt_irrefl, dite_false, Nat.sub_self, dite_true]
        have h := SkewClassInflation.Profile.merge_joined_row P Q d hP hQ
        omega
      · simp only [h1, dite_false, show i - n ≠ 0 by omega]
        have h := SkewClassInflation.Profile.merge_r_right P Q d hP hQ
          ⟨i - n - 1, by simp only [List.length_ofFn] at hi; omega⟩
        have e : (⟨n + 1 + (i - n - 1), by simp only [List.length_ofFn] at hi; omega⟩ :
            Fin (n + m + 1)) = ⟨i, by simpa using hi⟩ := Fin.ext (by simp only; omega)
        rw [e] at h
        exact h

theorem merge_gap_word (P : Gluing.Profile n) (Q : Gluing.Profile m) (d : ℕ)
    (hP : d < P.r (Fin.last n)) (hQ : d < Q.r 0) :
    List.ofFn (SkewClassInflation.Profile.merge P Q d hP hQ).g =
      List.ofFn P.g ++ List.ofFn Q.g := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append]
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    by_cases h1 : i < n
    · simp only [h1, dite_true]
      exact SkewClassInflation.Profile.merge_g_left P Q d hP hQ ⟨i, h1⟩
    · simp only [h1, dite_false]
      have h := SkewClassInflation.Profile.merge_g_right P Q d hP hQ
        ⟨i - n, by simp only [List.length_ofFn] at hi; omega⟩
      have e : (⟨n + (i - n), by simp only [List.length_ofFn] at hi; omega⟩ :
          Fin (n + m)) = ⟨i, by simpa using hi⟩ := Fin.ext (by simp only; omega)
      rw [e] at h
      exact h

end Words

/-! ### Atom words -/

/-- The Schur function of a connected profile of any row count. -/
noncomputable def atomSchur (X : ConnectedProfile) : CompleteRing := X.2.toBetaDiagram.schur

/-- The zero join of two connected profiles. -/
def atomJoin (X Y : ConnectedProfile) : ConnectedProfile :=
  ⟨X.1 + Y.1 + 1, SkewClassInflation.Profile.zeroJoin X.2 Y.2⟩

/-- The merger of two connected profiles across a zero seam: the incident rows are merged. -/
def atomMerge (X Y : ConnectedProfile) : ConnectedProfile :=
  ⟨X.1 + Y.1, SkewClassInflation.Profile.merge X.2 Y.2 0 (X.2.r_pos _) (Y.2.r_pos _)⟩

/-- The zero-join word `T₁ ⋯ T_s`, with first letter `X`. -/
def atomFold : ConnectedProfile → List ConnectedProfile → ConnectedProfile
  | X, [] => X
  | X, Y :: L => atomJoin X (atomFold Y L)

/-- An atom: every gap of the block is positive. -/
def PositiveBlock (X : ConnectedProfile) : Prop := ∀ j, 0 < X.2.g j

theorem atomSchur_atomJoin (X Y : ConnectedProfile) :
    atomSchur (atomJoin X Y) = atomSchur X * atomSchur Y - atomSchur (atomMerge X Y) :=
  zeroJoin_schur X.2 Y.2

/-- Merging across the first seam of a zero join is the zero join of the merger, read on
the full row word. -/
theorem merge_zeroJoin_row_word {a b c : ℕ} (X : Gluing.Profile a) (Y : Gluing.Profile b)
    (Z : Gluing.Profile c) (h₁ : 0 < X.r (Fin.last a))
    (h₂ : 0 < (SkewClassInflation.Profile.zeroJoin Y Z).r 0)
    (h₃ : 0 < (SkewClassInflation.Profile.merge X Y 0 h₁ (Y.r_pos 0)).r (Fin.last (a + b))) :
    List.ofFn (SkewClassInflation.Profile.merge X (SkewClassInflation.Profile.zeroJoin Y Z)
        0 h₁ h₂).r =
      List.ofFn (SkewClassInflation.Profile.join
        (SkewClassInflation.Profile.merge X Y 0 h₁ (Y.r_pos 0)) Z 0 h₃ (Z.r_pos 0)).r := by
  have hYZ : List.ofFn (SkewClassInflation.Profile.zeroJoin Y Z).r =
      List.ofFn Y.r ++ List.ofFn Z.r :=
    SkewClassInflation.join_row_word _ _ _ _ _
  rw [List.ofFn_succ, List.ofFn_succ (f := Y.r), List.cons_append, List.cons.injEq] at hYZ
  rw [merge_row_word, SkewClassInflation.join_row_word, merge_row_word, hYZ.1, hYZ.2]
  simp only [List.append_assoc, List.cons_append]

theorem merge_zeroJoin_gap_word {a b c : ℕ} (X : Gluing.Profile a) (Y : Gluing.Profile b)
    (Z : Gluing.Profile c) (h₁ : 0 < X.r (Fin.last a))
    (h₂ : 0 < (SkewClassInflation.Profile.zeroJoin Y Z).r 0)
    (h₃ : 0 < (SkewClassInflation.Profile.merge X Y 0 h₁ (Y.r_pos 0)).r (Fin.last (a + b))) :
    List.ofFn (SkewClassInflation.Profile.merge X (SkewClassInflation.Profile.zeroJoin Y Z)
        0 h₁ h₂).g =
      List.ofFn (SkewClassInflation.Profile.join
        (SkewClassInflation.Profile.merge X Y 0 h₁ (Y.r_pos 0)) Z 0 h₃ (Z.r_pos 0)).g := by
  have hYZ : List.ofFn (SkewClassInflation.Profile.zeroJoin Y Z).g =
      List.ofFn Y.g ++ 0 :: List.ofFn Z.g :=
    join_gap_word Y Z 0 (Y.r_pos _) (Z.r_pos _)
  rw [merge_gap_word, hYZ, join_gap_word, merge_gap_word]
  simp only [List.append_assoc]

/-- Merging across the first seam of a zero join is the zero join of the merger. -/
theorem atomMerge_atomJoin (X Y Z : ConnectedProfile) :
    atomMerge X (atomJoin Y Z) = atomJoin (atomMerge X Y) Z :=
  SkewClassInflation.profileSigma_eq_of_words _ _
    (merge_zeroJoin_row_word X.2 Y.2 Z.2 _ _ _) (merge_zeroJoin_gap_word X.2 Y.2 Z.2 _ _ _)

theorem atomMerge_atomFold (X Y : ConnectedProfile) (L : List ConnectedProfile) :
    atomMerge X (atomFold Y L) = atomFold (atomMerge X Y) L := by
  cases L with
  | nil => rfl
  | cons Z L => exact atomMerge_atomJoin X Y (atomFold Z L)

/-! ### The consecutive-cluster expansion -/

/-- The recursive consecutive-cluster sum: either the first seam is a cluster boundary, or the
first two letters are merged. -/
noncomputable def clusterSum : ConnectedProfile → List ConnectedProfile → CompleteRing
  | X, [] => atomSchur X
  | X, Y :: L => atomSchur X * clusterSum Y L - clusterSum (atomMerge X Y) L

/-- **Consecutive-cluster expansion** of a zero-join word, for arbitrary letters. -/
theorem schur_atomFold (X : ConnectedProfile) (L : List ConnectedProfile) :
    atomSchur (atomFold X L) = clusterSum X L := by
  induction L generalizing X with
  | nil => rfl
  | cons Y L ih =>
    rw [atomFold, clusterSum, atomSchur_atomJoin, atomMerge_atomFold, ih, ih]

/-! ### Top homogeneous components -/

/-- The top homogeneous component of a product, when both factors have bounded total degree. -/
theorem homogeneousComponent_add_mul {σ : Type*} (p q : MvPolynomial σ ℚ) {a b : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) :
    homogeneousComponent (a + b) (p * q) =
      homogeneousComponent a p * homogeneousComponent b q := by
  classical
  ext d
  by_cases hd : d.degree = a + b
  · rw [coeff_homogeneousComponent, ite_eq_left hd, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hsum : x.1.degree + x.2.degree = a + b := by rw [← hd, ← hx, map_add]
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : x.1.degree = a
    · rw [ite_eq_left h1, ite_eq_left (show x.2.degree = b by omega)]
    · rw [ite_eq_right h1]
      rcases Nat.lt_or_gt_of_ne h1 with h | h
      · have h0 : q.coeff x.2 = 0 :=
          coeff_eq_zero_of_totalDegree_lt (by rw [← Finsupp.degree_apply]; omega)
        simp [h0]
      · have h0 : p.coeff x.1 = 0 :=
          coeff_eq_zero_of_totalDegree_lt (by rw [← Finsupp.degree_apply]; omega)
        simp [h0]
  · rw [coeff_homogeneousComponent, ite_eq_right hd,
      ((homogeneousComponent_isHomogeneous a p).mul
        (homogeneousComponent_isHomogeneous b q)).coeff_eq_zero hd]

/-- The top polynomial of a connected profile: its homogeneous component of ordinary degree equal
to its row count. -/
noncomputable def topPoly (A : ConnectedProfile) : CompleteRing :=
  homogeneousComponent (A.1 + 1) (atomSchur A)

theorem atomSchur_totalDegree (A : ConnectedProfile) : (atomSchur A).totalDegree = A.1 + 1 :=
  A.2.toBetaDiagram.schur_totalDegree

theorem topPoly_isHomogeneous (A : ConnectedProfile) : (topPoly A).IsHomogeneous (A.1 + 1) :=
  homogeneousComponent_isHomogeneous _ _

/-- The diagonal monomial survives in the top polynomial with coefficient one. -/
theorem topPoly_coeff_diagonal (A : ConnectedProfile) :
    (topPoly A).coeff A.2.toBetaDiagram.diagonalExponent = 1 := by
  rw [topPoly, coeff_homogeneousComponent,
    ite_eq_left (BetaDiagram.diagonalExponent_degree _)]
  exact BetaDiagram.diagonal_coefficient_one _

theorem topPoly_ne_zero (A : ConnectedProfile) : topPoly A ≠ 0 := by
  intro h
  have hc := topPoly_coeff_diagonal A
  rw [h, AddMonoidAlgebra.coeff_zero] at hc
  exact zero_ne_one hc

theorem topPoly_totalDegree (A : ConnectedProfile) : (topPoly A).totalDegree = A.1 + 1 :=
  (topPoly_isHomogeneous A).totalDegree (topPoly_ne_zero A)

/-- The top polynomial of a zero join is the product of the top polynomials: the merger has one
row fewer. -/
theorem topPoly_atomJoin (X Y : ConnectedProfile) :
    topPoly (atomJoin X Y) = topPoly X * topPoly Y := by
  unfold topPoly
  rw [atomSchur_atomJoin, map_sub,
    homogeneousComponent_eq_zero _ (atomSchur (atomMerge X Y)) (by
      rw [atomSchur_totalDegree]
      change X.1 + Y.1 + 1 < X.1 + Y.1 + 1 + 1
      omega), sub_zero,
    show (atomJoin X Y).1 + 1 = (X.1 + 1) + (Y.1 + 1) by
      change X.1 + Y.1 + 1 + 1 = _
      omega]
  exact homogeneousComponent_add_mul _ _ (atomSchur_totalDegree X).le
    (atomSchur_totalDegree Y).le

/-- **The top polynomial of a zero-join word** is the product of its letters' top polynomials. -/
theorem topPoly_atomFold (X : ConnectedProfile) (L : List ConnectedProfile) :
    topPoly (atomFold X L) = ((X :: L).map topPoly).prod := by
  induction L generalizing X with
  | nil => simp [atomFold]
  | cons Y L ih =>
    rw [atomFold, topPoly_atomJoin, ih]
    simp only [List.map_cons, List.prod_cons]

/-! ### The decrement and irreducibility -/

/-- Renaming `h_k ↦ h̃_{k-1}`, an isomorphism onto the homogenized ring. -/
noncomputable def pnatRename : CompleteRing ≃ₐ[ℚ] Gluing.HomLambda :=
  renameEquiv ℚ Equiv.pnatEquivNat

/-- The lowering substitution `h_k ↦ h_{k-1}` factors through the renaming and `h̃₀ ↦ 1`. -/
theorem dehom_pnatRename (p : CompleteRing) :
    Gluing.dehom (pnatRename p) = SkewClassInflation.lowerSubstitution 1 p := by
  have h : Gluing.dehom.comp (pnatRename : CompleteRing →ₐ[ℚ] Gluing.HomLambda) =
      SkewClassInflation.lowerSubstitution 1 := by
    apply MvPolynomial.algHom_ext
    intro k
    change Gluing.dehom (rename Equiv.pnatEquivNat (X k)) =
      aeval (fun k : ℕ+ => complete ((k : ℕ) - ((1 : ℕ) : ℤ))) (X k)
    rw [rename_X, aeval_X, Gluing.dehom, aeval_X, Equiv.pnatEquivNat_apply,
      ← Gluing.hh_natCast, complete_eq_hh, show ((k : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = ((k.natPred : ℕ) : ℤ) by
      have := k.pos
      simp only [PNat.natPred]
      omega]
  exact congrArg (fun f : CompleteRing →ₐ[ℚ] CompleteRing => f p) h

/-- A positive-gap block with at least two rows has every row longer than one. -/
theorem canDeflate_of_pos {k : ℕ} (P : Gluing.Profile (k + 1)) (hP : ∀ j, 0 < P.g j) :
    SkewClassInflation.Profile.CanDeflate 1 P := by
  refine ⟨fun i => ?_, fun j => hP j⟩
  induction i using Fin.lastCases with
  | last =>
    have h := P.g_lt_succ (Fin.last k)
    change P.g (Fin.last k) < P.r (Fin.last (k + 1)) at h
    have := hP (Fin.last k)
    omega
  | cast j =>
    have := P.g_lt_castSucc j
    have := hP j
    omega

/-- **The top polynomial is the homogenized Schur function of the decrement**, renamed by
`h̃_j ↦ h_{j+1}`.  Substituting `h_i ↦ h_{i-1}` gives the decrement's Schur function. -/
theorem pnatRename_topPoly {k : ℕ} (P : Gluing.Profile (k + 1))
    (h : SkewClassInflation.Profile.CanDeflate 1 P) :
    pnatRename (topPoly ⟨k + 1, P⟩) =
      (SkewClassInflation.Profile.deflate 1 P h).toBetaDiagram.homSchur := by
  apply Gluing.dehom_injOn_isHomogeneous (N := k + 2)
  · exact (homogeneousComponent_isHomogeneous _ _).rename_isHomogeneous
  · exact BetaDiagram.homSchur_isHomogeneous _
  · rw [dehom_pnatRename, BetaDiagram.dehom_homSchur]
    have hl := SkewClassInflation.lowering_inflated_profile
      (SkewClassInflation.Profile.deflate 1 P h) 1 one_pos
    rw [SkewClassInflation.Profile.inflate_deflate] at hl
    exact hl

/-- The Schur function, and top polynomial, of a single row. -/
theorem atomSchur_singleton (P : Gluing.Profile 0) :
    atomSchur ⟨0, P⟩ = X (⟨P.r 0, P.r_pos 0⟩ : ℕ+) := by
  unfold atomSchur
  rw [BetaDiagram.schur, Matrix.det_fin_one]
  change complete (P.xi 0 - P.zeta 0) = _
  rw [P.xi_sub_zeta, complete_of_pos (by exact_mod_cast P.r_pos 0)]
  congr 1

theorem topPoly_singleton (P : Gluing.Profile 0) :
    topPoly ⟨0, P⟩ = X (⟨P.r 0, P.r_pos 0⟩ : ℕ+) := by
  rw [topPoly, atomSchur_singleton]
  exact homogeneousComponent_eq_self (isHomogeneous_X ℚ _)

/-- **The top polynomial of a positive-gap block is irreducible**, singletons included. -/
theorem topPoly_irreducible (A : ConnectedProfile) (hA : PositiveBlock A) :
    Irreducible (topPoly A) := by
  obtain ⟨k, P⟩ := A
  cases k with
  | zero =>
    rw [topPoly_singleton]
    exact X_prime.irreducible
  | succ k =>
    rw [← MulEquiv.irreducible_iff pnatRename, pnatRename_topPoly P (canDeflate_of_pos P hA)]
    exact BetaDiagram.homSchur_irreducible _ (Gluing.Profile.toBetaDiagram_connected _)

/-! ### Atom inventory -/

/-- The data of an atom: row count, span, and top polynomial. -/
noncomputable def atomData (A : ConnectedProfile) : ℕ × ℤ × CompleteRing :=
  (A.1 + 1, A.2.xi 0, topPoly A)

/-- Associated top polynomials of positive-gap blocks are equal, and the blocks have the same row
count and span. -/
theorem atomData_eq_of_associated (A B : ConnectedProfile) (hA : PositiveBlock A)
    (hB : PositiveBlock B) (h : Associated (topPoly A) (topPoly B)) :
    atomData A = atomData B := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨c, hc, hcu⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have hc0 : c ≠ 0 := hc.ne_zero
  have hdeg : A.1 = B.1 := by
    have h1 := congrArg MvPolynomial.totalDegree hu
    rw [hcu, totalDegree_mul_of_isDomain (topPoly_ne_zero A) (by simpa using hc0),
      totalDegree_C, topPoly_totalDegree, topPoly_totalDegree] at h1
    omega
  obtain ⟨a, P⟩ := A
  obtain ⟨b, Q⟩ := B
  change a = b at hdeg
  subst hdeg
  cases a with
  | zero =>
    have hx : ∀ R : Gluing.Profile 0, R.xi 0 = R.r 0 := fun R => by
      have := R.xi_sub_zeta 0
      have hz := R.zeta_last
      change R.zeta 0 = 0 at hz
      omega
    obtain ⟨p, hp, hpv⟩ : ∃ p : ℕ+, topPoly ⟨0, P⟩ = X p ∧ (p : ℕ) = P.r 0 :=
      ⟨_, topPoly_singleton P, rfl⟩
    obtain ⟨q, hq, hqv⟩ : ∃ q : ℕ+, topPoly ⟨0, Q⟩ = X q ∧ (q : ℕ) = Q.r 0 :=
      ⟨_, topPoly_singleton Q, rfl⟩
    rw [hp, hq, hcu, mul_comm] at hu
    classical
    have h1 := congrArg (fun f : CompleteRing => f.coeff (Finsupp.single p 1)) hu
    rw [coeff_C_mul, coeff_X_same, mul_one, coeff_X] at h1
    by_cases hs : Finsupp.single q 1 = Finsupp.single p 1
    · have hv : q = p := Finsupp.single_left_injective one_ne_zero hs
      subst hv
      simp only [atomData, hx, hp, hq, ← hpv, ← hqv]
    · rw [ite_eq_right hs] at h1
      exact absurd h1 hc0
  | succ k =>
    have hP := canDeflate_of_pos P hA
    have hQ := canDeflate_of_pos Q hB
    set DP := SkewClassInflation.Profile.deflate 1 P hP
    set DQ := SkewClassInflation.Profile.deflate 1 Q hQ
    have hs : DP.toBetaDiagram.schur * C c = DQ.toBetaDiagram.schur := by
      have h1 := congrArg (fun p => Gluing.dehom (pnatRename p)) hu
      simp only [map_mul, pnatRename_topPoly P hP, pnatRename_topPoly Q hQ, hcu,
        BetaDiagram.dehom_homSchur] at h1
      simpa [pnatRename] using h1
    have heq : DQ.toBetaDiagram.schur = DP.toBetaDiagram.schur :=
      BetaDiagram.schur_eq_of_proportional _ _ c (by rw [← hs, smul_eq_C_mul, mul_comm])
    have hC : (C c : CompleteRing) = 1 := by
      rw [heq] at hs
      exact mul_left_cancel₀ (BetaDiagram.schur_ne_zero _) (hs.trans (mul_one _).symm)
    have hspan : DP.xi 0 = DQ.xi 0 := by
      have hl := BetaDiagram.largestLabel_eq_of_schur_eq DP.toBetaDiagram DQ.toBetaDiagram
        (Gluing.Profile.toBetaDiagram_connected _) (Gluing.Profile.toBetaDiagram_connected _)
        heq.symm
      simp only [BetaDiagram.largestLabel, Gluing.Profile.toBetaDiagram, DP.zeta_last,
        DQ.zeta_last] at hl
      simpa using hl
    have hxP := SkewClassInflation.Profile.xi_inflate 1 DP 0
    have hxQ := SkewClassInflation.Profile.xi_inflate 1 DQ 0
    rw [SkewClassInflation.Profile.inflate_deflate] at hxP hxQ
    rw [hcu, hC, mul_one] at hu
    simp only [atomData, hu, hxP, hxQ, hspan]

/-- **Atom inventory** (`lem:atom-inventory`, first sentence).  If two zero-join words of
positive-gap blocks have equal Schur functions, they have the same multiset of atom row counts,
spans and top polynomials, singleton atoms included. -/
theorem atom_inventory (X Y : ConnectedProfile) (L M : List ConnectedProfile)
    (hX : ∀ A ∈ X :: L, PositiveBlock A) (hY : ∀ B ∈ Y :: M, PositiveBlock B)
    (he : atomSchur (atomFold X L) = atomSchur (atomFold Y M)) :
    (↑((X :: L).map atomData) : Multiset (ℕ × ℤ × CompleteRing)) =
      ↑((Y :: M).map atomData) := by
  have hrows : (atomFold X L).1 = (atomFold Y M).1 :=
    Nat.succ.inj (BetaDiagram.row_count_of_schur_eq _ _ he)
  have htop : ((X :: L).map topPoly).prod = ((Y :: M).map topPoly).prod := by
    rw [← topPoly_atomFold, ← topPoly_atomFold]
    simp only [topPoly]
    rw [hrows, he]
  have hf : ∀ a ∈ (((X :: L).map topPoly : List _) : Multiset CompleteRing), Irreducible a := by
    intro a ha
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp ha)
    exact topPoly_irreducible A (hX A hA)
  have hg : ∀ a ∈ (((Y :: M).map topPoly : List _) : Multiset CompleteRing), Irreducible a := by
    intro a ha
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp ha)
    exact topPoly_irreducible A (hY A hA)
  have hrel := UniqueFactorizationMonoid.factors_unique hf hg
    (by rw [Multiset.prod_coe, Multiset.prod_coe, htop]; exact Associated.refl _)
  rw [← Multiset.map_coe, ← Multiset.map_coe, Multiset.rel_map] at hrel
  rw [← Multiset.map_coe, ← Multiset.map_coe]
  apply Multiset.rel_eq.mp
  rw [Multiset.rel_map]
  exact hrel.mono fun A hA B hB h => atomData_eq_of_associated A B
    (hX A (Multiset.mem_coe.mp hA)) (hY B (Multiset.mem_coe.mp hB)) h

/-! ### Every profile is the zero join of its atoms -/

theorem split_row_word {n : ℕ} (P : Gluing.Profile (n + 1)) (c : Fin (n + 1)) :
    List.ofFn P.r = List.ofFn (leftOfSeam P c).r ++ List.ofFn (rightOfSeam P c).r := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append]
    omega
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with h
    · exact congrArg P.r (Fin.ext (by simp [sliceEmbedding]))
    · have h' : ¬ i < c.val + 1 := by simpa using h
      exact congrArg P.r (Fin.ext (by change i = c.val + 1 + (i - (c.val + 1)); omega))

theorem split_gap_word {n : ℕ} (P : Gluing.Profile (n + 1)) (c : Fin (n + 1)) :
    List.ofFn P.g = List.ofFn (leftOfSeam P c).g ++ P.g c :: List.ofFn (rightOfSeam P c).g := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_cons]
    omega
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, List.getElem_cons]
    split_ifs with h1 h2
    · exact congrArg P.g (Fin.ext (by simp))
    · exact congrArg P.g (Fin.ext (by simp only; omega))
    · exact congrArg P.g (Fin.ext (by simp; omega))

/-- Cutting at a zero seam and rejoining recovers the profile. -/
theorem atomJoin_split {n : ℕ} (P : Gluing.Profile (n + 1)) (c : Fin (n + 1))
    (hc : P.g c = 0) :
    atomJoin ⟨c.val, leftOfSeam P c⟩ ⟨n - c.val, rightOfSeam P c⟩ = ⟨n + 1, P⟩ := by
  apply SkewClassInflation.profileSigma_eq_of_words
  · change List.ofFn (SkewClassInflation.Profile.join _ _ 0 _ _).r = _
    rw [SkewClassInflation.join_row_word, split_row_word P c]
  · change List.ofFn (SkewClassInflation.Profile.join _ _ 0 _ _).g = _
    rw [join_gap_word, split_gap_word P c, hc]

/-- **Atom decomposition.**  Every connected profile is the zero join of a word of positive-gap
blocks, cut at every zero gap. -/
theorem exists_atom_word (P : ConnectedProfile) :
    ∃ (X : ConnectedProfile) (L : List ConnectedProfile),
      (∀ A ∈ X :: L, PositiveBlock A) ∧ atomFold X L = P := by
  obtain ⟨n, P⟩ := P
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hpos : ∀ j, 0 < P.g j
    · refine ⟨⟨n, P⟩, [], fun A hA => ?_, rfl⟩
      rw [List.mem_singleton] at hA
      subst hA
      exact hpos
    push Not at hpos
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
      obtain ⟨j, _⟩ := hpos
      exact ⟨n - 1, by have := j.isLt; omega⟩
    classical
    have hex : ∃ j : ℕ, ∃ h : j < m + 1, P.g ⟨j, h⟩ = 0 := by
      obtain ⟨j, hj⟩ := hpos
      exact ⟨j.val, j.isLt, by simpa using hj⟩
    let c : Fin (m + 1) := ⟨Nat.find hex, (Nat.find_spec hex).1⟩
    have hc : P.g c = 0 := (Nat.find_spec hex).2
    obtain ⟨Y, M, hYM, hfold⟩ := ih (m - c.val) (by omega) (rightOfSeam P c)
    refine ⟨⟨c.val, leftOfSeam P c⟩, Y :: M, ?_, ?_⟩
    · intro A hA
      rcases List.mem_cons.mp hA with rfl | hA
      · intro j
        change 0 < P.g ⟨0 + j.val, _⟩
        have hj : j.val < Nat.find hex := j.isLt
        have hn := Nat.find_min hex hj
        push Not at hn
        have := hn (by have := (Nat.find_spec hex).1; omega)
        simp only [zero_add]
        omega
      · exact hYM A hA
    · rw [atomFold, hfold]
      exact atomJoin_split P c hc

/-! ### The explicit signed sum over consecutive partitions -/

/-- The product `∏_{I ∈ π} s_{+_{i∈I} T_i}` of the consecutive partition selected by a seam mask:
a true seam merges its two letters into one cluster, a false seam ends the current cluster. -/
noncomputable def clusterProduct :
    ConnectedProfile → (L : List ConnectedProfile) → (Fin L.length → Bool) → CompleteRing
  | X, [], _ => atomSchur X
  | X, Y :: L, S =>
      if S 0 then clusterProduct (atomMerge X Y) L (fun j => S j.succ)
      else atomSchur X * clusterProduct Y L (fun j => S j.succ)

/-- **Consecutive-cluster expansion, explicit form**: the signed sum over all consecutive
partitions of the zero seams, the sign `(-1)^{s - |π|}` counting merged seams. -/
theorem clusterSum_eq_sum_masks (X : ConnectedProfile) (L : List ConnectedProfile) :
    clusterSum X L =
      ∑ S : Fin L.length → Bool,
        (-1 : CompleteRing) ^ selectedSeams S * clusterProduct X L S := by
  classical
  induction L generalizing X with
  | nil =>
    simp [clusterSum, clusterProduct, selectedSeams]
  | cons Y L ih =>
    rw [clusterSum, ih, ih]
    change _ = ∑ S : Fin (L.length + 1) → Bool,
      (-1 : CompleteRing) ^ selectedSeams S * clusterProduct X (Y :: L) S
    rw [← (Fin.consEquiv (fun _ : Fin (L.length + 1) => Bool)).sum_comp]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    have hs : ∀ (b : Bool) (S : Fin L.length → Bool),
        selectedSeams (Fin.cons b S : Fin (L.length + 1) → Bool) =
          selectedSeams S + if b then 1 else 0 := by
      intro b S
      simp only [selectedSeams, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      omega
    have hp : ∀ (b : Bool) (S : Fin L.length → Bool),
        clusterProduct X (Y :: L) (Fin.cons b S) =
          if b then clusterProduct (atomMerge X Y) L S
          else atomSchur X * clusterProduct Y L S := by
      intro b S
      cases b <;> rfl
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, hs, hp, ite_true, Bool.false_eq_true,
      ite_false, add_zero, pow_succ, Finset.mul_sum]
    rw [sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun S _ => by ring
    · exact Finset.sum_congr rfl fun S _ => by ring

end SkewPeriodComparison.AtomInventory
