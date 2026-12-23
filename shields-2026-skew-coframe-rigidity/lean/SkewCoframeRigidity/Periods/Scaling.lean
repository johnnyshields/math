/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Periods.GenericAlphabet

/-!
# Row and column scaling on a union of components

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Erasing common flags»
(`sc:componentwise-erasure`, the counts of flags in a component).

For a union `O` of components of the gap-zero graph, left or right multiplication of the generic
causal matrix by `1 + (u - 1) P_O` preserves the entries constant on the gap components.  It
multiplies the minor of a diagram by `u^{|X ∩ O|}` (rows) or `u^{|Y ∩ O|}` (columns).  Since the
two minors of a setting coincide and are nonzero, the numbers of row flags and of column flags in
`O` agree.

Sorry-free.
-/

namespace SkewCoframeRigidity.Periods

open SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity.Exchange Polynomial

section ScaleMinor

variable {R R' : Type*} [CommRing R] [CommRing R']

theorem prod_orderEmbOfFin {X : Finset ℕ} {k : ℕ} (hX : X.card = k) (g : ℕ → R') :
    ∏ i : Fin k, g (X.orderEmbOfFin hX i) = ∏ x ∈ X, g x := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ X hX]
  rw [Finset.prod_map]
  rfl

/-- Row scaling multiplies the minor by the product of the scale factors of the row set. -/
theorem minorFS_rowScale (f : R →+* R') (r : ℕ → R') (L : ℕ → ℕ → R) (X Y : Finset ℕ) :
    minorFS (fun x y => r x * f (L x y)) X Y = (∏ x ∈ X, r x) * f (minorFS L X Y) := by
  unfold minorFS
  split_ifs with h
  · have hmat : (Matrix.of fun i j : Fin X.card =>
          r (X.orderEmbOfFin rfl i) * f (L (X.orderEmbOfFin rfl i) (Y.orderEmbOfFin h.symm j))) =
        Matrix.diagonal (fun i : Fin X.card => r (X.orderEmbOfFin rfl i)) *
          f.mapMatrix (Matrix.of fun i j : Fin X.card =>
            L (X.orderEmbOfFin rfl i) (Y.orderEmbOfFin h.symm j)) := by
      refine Matrix.ext fun i j => ?_
      simp [Matrix.diagonal_mul]
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det, prod_orderEmbOfFin rfl]
  · simp

/-- Column scaling multiplies the minor by the product of the scale factors of the column set. -/
theorem minorFS_colScale (f : R →+* R') (c : ℕ → R') (L : ℕ → ℕ → R) (X Y : Finset ℕ) :
    minorFS (fun x y => c y * f (L x y)) X Y = (∏ y ∈ Y, c y) * f (minorFS L X Y) := by
  unfold minorFS
  split_ifs with h
  · have hmat : (Matrix.of fun i j : Fin X.card =>
          c (Y.orderEmbOfFin h.symm j) * f (L (X.orderEmbOfFin rfl i) (Y.orderEmbOfFin h.symm j))) =
        f.mapMatrix (Matrix.of fun i j : Fin X.card =>
            L (X.orderEmbOfFin rfl i) (Y.orderEmbOfFin h.symm j)) *
          Matrix.diagonal (fun j : Fin X.card => c (Y.orderEmbOfFin h.symm j)) := by
      refine Matrix.ext fun i j => ?_
      simp [Matrix.mul_diagonal, mul_comm]
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det,
      prod_orderEmbOfFin h.symm, mul_comm]
  · simp

end ScaleMinor

section Variables

variable {Sg : Finset ℕ} {M : ℕ} {O : Finset ℕ}

/-- The row `y + k` of the variable `(y + k, y)` lies in `O`; constant on gap-`k` components. -/
def RowIn (hO : IsGapZeroUnion Sg M O) : CompVar Sg M → Prop := fun v =>
  Quot.lift (fun y : ℕ => y + v.1 ∈ O) (by
    intro y y' h
    obtain ⟨h1, h2, j, hj, rfl⟩ := h
    by_cases hk : v.1 ≤ M
    · exact propext (hO.2 (y + v.1) (y + j + v.1) (by omega) (by omega)
        (Quot.sound ⟨by omega, by omega, j, hj, by ring⟩))
    · have : j = 0 := by omega
      subst this; rfl) v.2

/-- The start `y` of the variable `(y + k, y)` lies in `O`. -/
def ColIn (hO : IsGapZeroUnion Sg M O) : CompVar Sg M → Prop := fun v =>
  Quot.lift (fun y : ℕ => y ∈ O) (by
    intro y y' h
    obtain ⟨h1, h2, j, hj, rfl⟩ := h
    exact propext (hO.2 y (y + j) (by omega) (by omega) (Quot.sound ⟨by omega, by omega, j, hj, rfl⟩)))
    v.2

theorem rowIn_mk (hO : IsGapZeroUnion Sg M O) (k y : ℕ) :
    RowIn hO ⟨k, Quot.mk _ y⟩ ↔ y + k ∈ O := Iff.rfl

theorem colIn_mk (hO : IsGapZeroUnion Sg M O) (k y : ℕ) :
    ColIn hO ⟨k, Quot.mk _ y⟩ ↔ y ∈ O := Iff.rfl

/-- Left multiplication by `1 + (u - 1) P_O`. -/
noncomputable def psiRow (hO : IsGapZeroUnion Sg M O) :
    MvPolynomial (CompVar Sg M) ℚ →ₐ[ℚ] Polynomial (MvPolynomial (CompVar Sg M) ℚ) :=
  open Classical in
  MvPolynomial.aeval fun v =>
    if RowIn hO v then Polynomial.X * Polynomial.C (MvPolynomial.X v)
    else Polynomial.C (MvPolynomial.X v)

/-- Right multiplication by `1 + (u - 1) P_O`. -/
noncomputable def psiCol (hO : IsGapZeroUnion Sg M O) :
    MvPolynomial (CompVar Sg M) ℚ →ₐ[ℚ] Polynomial (MvPolynomial (CompVar Sg M) ℚ) :=
  open Classical in
  MvPolynomial.aeval fun v =>
    if ColIn hO v then Polynomial.X * Polynomial.C (MvPolynomial.X v)
    else Polynomial.C (MvPolynomial.X v)

theorem psiRow_genericL (hO : IsGapZeroUnion Sg M O) (x y : ℕ) :
    psiRow hO (genericL Sg M x y) =
      (open Classical in if x ∈ O then Polynomial.X else 1) *
        Polynomial.C (genericL Sg M x y) := by
  classical
  unfold genericL
  by_cases hxy : y ≤ x ∧ x ≤ M
  · rw [if_pos hxy]
    refine (MvPolynomial.aeval_X _ _).trans ?_
    have h : RowIn hO ⟨x - y, Quot.mk _ y⟩ ↔ x ∈ O := by
      rw [rowIn_mk]; rw [show y + (x - y) = x by omega]
    by_cases hx : x ∈ O
    · rw [if_pos (h.2 hx), if_pos hx]
    · rw [if_neg (fun h' => hx (h.1 h')), if_neg hx, one_mul]
  · rw [if_neg hxy]; simp

theorem psiCol_genericL (hO : IsGapZeroUnion Sg M O) (x y : ℕ) :
    psiCol hO (genericL Sg M x y) =
      (open Classical in if y ∈ O then Polynomial.X else 1) *
        Polynomial.C (genericL Sg M x y) := by
  classical
  unfold genericL
  by_cases hxy : y ≤ x ∧ x ≤ M
  · rw [if_pos hxy]
    refine (MvPolynomial.aeval_X _ _).trans ?_
    have h : ColIn hO ⟨x - y, Quot.mk _ y⟩ ↔ y ∈ O := colIn_mk hO _ _
    by_cases hx : y ∈ O
    · rw [if_pos (h.2 hx), if_pos hx]
    · rw [if_neg (fun h' => hx (h.1 h')), if_neg hx, one_mul]
  · rw [if_neg hxy]; simp

theorem prod_ite_X (O X : Finset ℕ) {R : Type*} [CommRing R] [Nontrivial R] :
    (∏ x ∈ X, (open Classical in if x ∈ O then (Polynomial.X : R[X]) else 1)) =
      Polynomial.X ^ (X ∩ O).card := by
  classical
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_mem_eq_inter]

theorem psiRow_minorOf (hO : IsGapZeroUnion Sg M O) {n : ℕ} (D : BetaDiagram (n + 1))
    (hr : ∀ i, 0 ≤ D.row i) (hc : ∀ i, 0 ≤ D.col i) :
    psiRow hO (minorOf (genericL Sg M) D) =
      Polynomial.X ^ (flagX D ∩ O).card * Polynomial.C (minorOf (genericL Sg M) D) := by
  classical
  rw [minorOf_eq_minorFS _ D hr hc]
  rw [show psiRow hO (minorFS (genericL Sg M) (flagX D) (flagY D)) =
    (psiRow hO : MvPolynomial (CompVar Sg M) ℚ →+* Polynomial (MvPolynomial (CompVar Sg M) ℚ))
      (minorFS (genericL Sg M) (flagX D) (flagY D)) from rfl, minorFS_map]
  have := minorFS_rowScale (Polynomial.C : MvPolynomial (CompVar Sg M) ℚ →+* _)
    (fun x => if x ∈ O then Polynomial.X else 1) (genericL Sg M) (flagX D) (flagY D)
  rw [show (fun x y => (psiRow hO : MvPolynomial (CompVar Sg M) ℚ →+* _) (genericL Sg M x y)) =
    (fun x y => (if x ∈ O then Polynomial.X else 1) *
      (Polynomial.C : MvPolynomial (CompVar Sg M) ℚ →+* _) (genericL Sg M x y)) from
      funext fun x => funext fun y => psiRow_genericL hO x y, this, prod_ite_X]

theorem psiCol_minorOf (hO : IsGapZeroUnion Sg M O) {n : ℕ} (D : BetaDiagram (n + 1))
    (hr : ∀ i, 0 ≤ D.row i) (hc : ∀ i, 0 ≤ D.col i) :
    psiCol hO (minorOf (genericL Sg M) D) =
      Polynomial.X ^ (flagY D ∩ O).card * Polynomial.C (minorOf (genericL Sg M) D) := by
  classical
  rw [minorOf_eq_minorFS _ D hr hc]
  rw [show psiCol hO (minorFS (genericL Sg M) (flagX D) (flagY D)) =
    (psiCol hO : MvPolynomial (CompVar Sg M) ℚ →+* Polynomial (MvPolynomial (CompVar Sg M) ℚ))
      (minorFS (genericL Sg M) (flagX D) (flagY D)) from rfl, minorFS_map]
  have := minorFS_colScale (Polynomial.C : MvPolynomial (CompVar Sg M) ℚ →+* _)
    (fun x => if x ∈ O then Polynomial.X else 1) (genericL Sg M) (flagX D) (flagY D)
  rw [show (fun x y => (psiCol hO : MvPolynomial (CompVar Sg M) ℚ →+* _) (genericL Sg M x y)) =
    (fun x y => (if y ∈ O then Polynomial.X else 1) *
      (Polynomial.C : MvPolynomial (CompVar Sg M) ℚ →+* _) (genericL Sg M x y)) from
      funext fun x => funext fun y => psiCol_genericL hO x y, this, prod_ite_X]

end Variables

section Counts

variable {n : ℕ} {S : Setting n} {E : Type*} [Field E] [CharZero E] (p : Point S E)

/-- The numbers of row flags and of column flags in a union `O` of gap-zero components agree for
the two diagrams of a setting. -/
theorem flag_counts_eq {O : Finset ℕ} (hO : IsGapZeroUnion p.sigma S.M O) :
    (flagX S.A ∩ O).card = (flagX S.B ∩ O).card ∧ (flagY S.A ∩ O).card = (flagY S.B ∩ O).card := by
  classical
  have hAr := fun i => member_row_nonneg (S := S) (Or.inl rfl) i
  have hBr := fun i => member_row_nonneg (S := S) (Or.inr rfl) i
  have hAc := fun i => col_nonneg_of_member (S := S) (Or.inl rfl) i
  have hBc := fun i => col_nonneg_of_member (S := S) (Or.inr rfl) i
  have hAM : S.A.row 0 ≤ S.M := row_le_of_member' (S := S) (Or.inl rfl) 0
  have hfne : minorOf (genericL p.sigma S.M) S.A ≠ 0 := by
    intro h0
    have := toeplitzC_minorOf S.A (fun i => row_le_of_member' (S := S) (Or.inl rfl) i) hAr hAc
      (Sg := p.sigma) (M := S.M)
    rw [h0, map_zero] at this
    exact S.A.schur_ne_zero this.symm
  have hfAB : minorOf (genericL p.sigma S.M) S.A = minorOf (genericL p.sigma S.M) S.B :=
    finite_exchange_minors p
  have hC : Polynomial.C (minorOf (genericL p.sigma S.M) S.A) ≠ 0 :=
    fun h => hfne (Polynomial.C_eq_zero.1 h)
  have cancel : ∀ a b : ℕ, (Polynomial.X : Polynomial (MvPolynomial (CompVar p.sigma S.M) ℚ)) ^ a *
      Polynomial.C (minorOf (genericL p.sigma S.M) S.A) =
      Polynomial.X ^ b * Polynomial.C (minorOf (genericL p.sigma S.M) S.A) → a = b := by
    intro a b h
    have := mul_right_cancel₀ hC h
    have h2 := congrArg Polynomial.natDegree this
    simpa using h2
  constructor
  · apply cancel
    rw [← psiRow_minorOf hO S.A hAr hAc, hfAB, psiRow_minorOf hO S.B hBr hBc, ← hfAB]
  · apply cancel
    rw [← psiCol_minorOf hO S.A hAr hAc, hfAB, psiCol_minorOf hO S.B hBr hBc, ← hfAB]

end Counts

end SkewCoframeRigidity.Periods
