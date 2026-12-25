/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Periods/GenericAlphabet.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Periods.FinMinor
import SkewCoframeRigidity.Periods.Erase
import SkewCoframeRigidity.Periods.PeriodicIff
import SkewCoframeRigidity.UnitRestoration.UnitExpansionRest

/-!
# Minors of the generic causal alphabet by flag sets

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Erasing common flags»
(`sc:componentwise-erasure`).

The minor `minorOf L D` of a diagram (rows and columns listed decreasingly) is the set-indexed
minor `minorFS L X_D Y_D`.  A ring homomorphism commutes with `minorFS`.  The Toeplitz
specialization of the generic causal alphabet sends the minor of a diagram to its Schur polynomial.

Sorry-free.
-/

namespace SkewCoframeRigidity.Periods

open SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity.Exchange

section FlagSets

variable {n : ℕ}

theorem flagX_card (D : BetaDiagram (n + 1)) (hr : ∀ i, 0 ≤ D.row i) : (flagX D).card = n + 1 := by
  unfold flagX
  rw [Finset.card_image_of_injective _ (fun a b h => D.row_strictAnti.injective (by
    have := hr a; have := hr b; omega)), Finset.card_univ, Fintype.card_fin]

theorem flagY_card (D : BetaDiagram (n + 1)) (hc : ∀ i, 0 ≤ D.col i) : (flagY D).card = n + 1 := by
  unfold flagY
  rw [Finset.card_image_of_injective _ (fun a b h => D.col_strictAnti.injective (by
    have := hc a; have := hc b; omega)), Finset.card_univ, Fintype.card_fin]

theorem orderEmbOfFin_flagX (D : BetaDiagram (n + 1)) (hr : ∀ i, 0 ≤ D.row i)
    (i : Fin (n + 1)) :
    (flagX D).orderEmbOfFin (flagX_card D hr) i = (D.row i.rev).toNat := by
  symm
  have := Finset.orderEmbOfFin_unique (s := flagX D) (h := flagX_card D hr)
    (f := fun i => (D.row i.rev).toNat) (fun i => Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩)
    (fun a b hab => by
      have h1 := D.row_strictAnti (Fin.rev_lt_rev.2 hab)
      have := hr a.rev; have := hr b.rev
      show (D.row a.rev).toNat < (D.row b.rev).toNat
      omega)
  exact congrFun this i |>.symm ▸ rfl

theorem orderEmbOfFin_flagY (D : BetaDiagram (n + 1)) (hc : ∀ i, 0 ≤ D.col i)
    (i : Fin (n + 1)) :
    (flagY D).orderEmbOfFin (flagY_card D hc) i = (D.col i.rev).toNat := by
  symm
  have := Finset.orderEmbOfFin_unique (s := flagY D) (h := flagY_card D hc)
    (f := fun i => (D.col i.rev).toNat) (fun i => Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩)
    (fun a b hab => by
      have h1 := D.col_strictAnti (Fin.rev_lt_rev.2 hab)
      have := hc a.rev; have := hc b.rev
      show (D.col a.rev).toNat < (D.col b.rev).toNat
      omega)
  exact congrFun this i |>.symm ▸ rfl

/-- The minor of a diagram, with decreasing rows and columns, is the set-indexed minor. -/
theorem minorOf_eq_minorFS {R : Type*} [CommRing R] (L : ℕ → ℕ → R) (D : BetaDiagram (n + 1))
    (hr : ∀ i, 0 ≤ D.row i) (hc : ∀ i, 0 ≤ D.col i) :
    minorOf L D = minorFS L (flagX D) (flagY D) := by
  rw [minorFS_eq_det L (flagX_card D hr) (flagY_card D hc)]
  unfold minorOf
  rw [← Matrix.det_submatrix_equiv_self (Fin.revPerm : Equiv.Perm (Fin (n + 1)))
    (Matrix.of fun i j : Fin (n + 1) => L ((flagX D).orderEmbOfFin (flagX_card D hr) i)
      ((flagY D).orderEmbOfFin (flagY_card D hc) j))]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.of_apply, Matrix.submatrix_apply, Fin.revPerm_apply]
  rw [orderEmbOfFin_flagX D hr i.rev, orderEmbOfFin_flagY D hc j.rev, Fin.rev_rev, Fin.rev_rev]

theorem minorFS_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (L : ℕ → ℕ → R)
    (X Y : Finset ℕ) : f (minorFS L X Y) = minorFS (fun x y => f (L x y)) X Y := by
  unfold minorFS
  split_ifs with h
  · rw [RingHom.map_det]
    congr 1
  · simp

theorem minorFS_congr {R : Type*} [CommRing R] {L L' : ℕ → ℕ → R} {X Y : Finset ℕ}
    (h : ∀ x ∈ X, ∀ y ∈ Y, L x y = L' x y) : minorFS L X Y = minorFS L' X Y := by
  unfold minorFS
  split_ifs with hc
  · congr 1
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply]
    exact h _ (Finset.orderEmbOfFin_mem _ _ _) _ (Finset.orderEmbOfFin_mem _ _ _)
  · rfl

end FlagSets

section Substitutions

variable (Sg : Finset ℕ) (M : ℕ)

/-- The Toeplitz specialization of the generic causal alphabet: every gap-`k` variable becomes the
complete letter `h_k`. -/
noncomputable def toeplitzC : MvPolynomial (CompVar Sg M) ℚ →ₐ[ℚ] CompleteRing :=
  MvPolynomial.aeval fun v => complete (v.1 : ℤ)

theorem toeplitzC_genericL (x y : ℕ) (hx : x ≤ M) :
    toeplitzC Sg M (genericL Sg M x y) = complete ((x : ℤ) - y) := by
  unfold genericL
  by_cases h : y ≤ x
  · rw [if_pos ⟨h, hx⟩]
    refine (MvPolynomial.aeval_X _ _).trans ?_
    congr 1
    push_cast [Nat.cast_sub h]
    ring
  · rw [if_neg (fun h' => h h'.1), map_zero, complete_of_neg (by omega)]

variable {Sg M}

theorem toeplitzC_minorOf {n : ℕ} (D : BetaDiagram (n + 1)) (hrM : ∀ i, D.row i ≤ M)
    (hr : ∀ i, 0 ≤ D.row i) (hc : ∀ i, 0 ≤ D.col i) :
    toeplitzC Sg M (minorOf (genericL Sg M) D) = D.schur := by
  unfold minorOf BetaDiagram.schur
  rw [show toeplitzC Sg M (Matrix.of fun i j : Fin (n + 1) =>
      genericL Sg M (D.row i).toNat (D.col j).toNat).det =
    (toeplitzC Sg M : MvPolynomial (CompVar Sg M) ℚ →+* CompleteRing)
      (Matrix.of fun i j : Fin (n + 1) => genericL Sg M (D.row i).toNat (D.col j).toNat).det
    from rfl, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, BetaDiagram.matrix]
  have := hrM i; have := hr i; have := hc j
  rw [show (toeplitzC Sg M : MvPolynomial (CompVar Sg M) ℚ →+* CompleteRing)
      (genericL Sg M (D.row i).toNat (D.col j).toNat) =
    toeplitzC Sg M (genericL Sg M (D.row i).toNat (D.col j).toNat) from rfl,
    toeplitzC_genericL Sg M _ _ (by omega)]
  congr 1
  omega

end Substitutions

section Theta

variable {Sg : Finset ℕ} {M : ℕ}

/-- The variables of gap zero whose component lies in `O`. -/
def CompMarked (O : Finset ℕ) : CompVar Sg M → Prop
  | ⟨0, c⟩ => ∃ y ∈ O, c = Quot.mk _ y
  | ⟨_ + 1, _⟩ => False

/-- `O` is a union of components of the gap-zero graph on the starts `[0, M]`: a subset of the
starts that contains, with a start, every start of its component. -/
def IsGapZeroUnion (Sg : Finset ℕ) (M : ℕ) (O : Finset ℕ) : Prop :=
  O ⊆ Finset.range (M + 1) ∧ ∀ y y' : ℕ, y ≤ M → y' ≤ M →
    Quot.mk (joinRel Sg M 0) y = Quot.mk (joinRel Sg M 0) y' → (y ∈ O ↔ y' ∈ O)

theorem compMarked_mk {O : Finset ℕ} (hO : IsGapZeroUnion Sg M O) (k y : ℕ) (hy : y ≤ M) :
    CompMarked (M := M) (Sg := Sg) O ⟨k, Quot.mk _ y⟩ ↔ k = 0 ∧ y ∈ O := by
  cases k with
  | zero =>
    simp only [CompMarked, true_and]
    constructor
    · rintro ⟨y', hy', h⟩
      have hy'M : y' ≤ M := by
        have := hO.1 hy'; rw [Finset.mem_range] at this; omega
      exact (hO.2 y y' hy hy'M h).2 hy'
    · intro h; exact ⟨y, h, rfl⟩
  | succ k => simp [CompMarked]

/-- The substitution identifying every gap-zero variable of `O` with one indeterminate `δ`
(`Polynomial.X`) and keeping all other variables independent. -/
noncomputable def thetaO (O : Finset ℕ) :
    MvPolynomial (CompVar Sg M) ℚ →ₐ[ℚ] Polynomial (MvPolynomial (CompVar Sg M) ℚ) :=
  open Classical in
  MvPolynomial.aeval fun v =>
    if CompMarked O v then Polynomial.X else Polynomial.C (MvPolynomial.X v)

theorem thetaO_genericL {O : Finset ℕ} (hO : IsGapZeroUnion Sg M O) (x y : ℕ) :
    thetaO (Sg := Sg) (M := M) O (genericL Sg M x y) =
      if x = y ∧ x ∈ O ∧ x ≤ M then Polynomial.X
      else Polynomial.C (genericL Sg M x y) := by
  classical
  unfold genericL
  by_cases hxy : y ≤ x ∧ x ≤ M
  · rw [if_pos hxy]
    refine (MvPolynomial.aeval_X _ _).trans ?_
    by_cases hmark : CompMarked (M := M) (Sg := Sg) O ⟨x - y, Quot.mk _ y⟩
    · have := (compMarked_mk hO (x - y) y (by omega)).1 hmark
      rw [if_pos hmark, if_pos ⟨by omega, by rw [show x = y by omega]; exact this.2, hxy.2⟩]
    · rw [if_neg hmark, if_neg]
      rintro ⟨h1, h2, -⟩
      apply hmark
      exact (compMarked_mk hO (x - y) y (by omega)).2 ⟨by omega, by rw [← h1]; exact h2⟩
  · rw [if_neg hxy, map_zero, if_neg, map_zero]
    rintro ⟨h1, -, h3⟩
    exact hxy ⟨by omega, h3⟩

/-- The positions in `O` common to the row and column flags of `D`. -/
def commonFlags {n : ℕ} (D : BetaDiagram (n + 1)) (O : Finset ℕ) : Finset ℕ :=
  flagX D ∩ flagY D ∩ O

theorem natDegree_theta_minor_le {n : ℕ} {O : Finset ℕ} (hO : IsGapZeroUnion Sg M O)
    {D : BetaDiagram (n + 1)} (hr : ∀ i, 0 ≤ D.row i) (hrM : ∀ i, D.row i ≤ M)
    (hc : ∀ i, 0 ≤ D.col i) :
    (thetaO (Sg := Sg) (M := M) O (minorOf (genericL Sg M) D)).natDegree ≤
        (commonFlags D O).card ∧
      ∃ ε : MvPolynomial (CompVar Sg M) ℚ, (ε = 1 ∨ ε = -1) ∧
        (thetaO (Sg := Sg) (M := M) O (minorOf (genericL Sg M) D)).coeff (commonFlags D O).card =
          ε * minorFS (genericL Sg M) (flagX D \ commonFlags D O) (flagY D \ commonFlags D O) := by
  classical
  have hXM : ∀ x ∈ flagX D, x ≤ M := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    have := hrM i; omega
  rw [minorOf_eq_minorFS _ D hr hc]
  rw [show thetaO (Sg := Sg) (M := M) O (minorFS (genericL Sg M) (flagX D) (flagY D)) =
    (thetaO (Sg := Sg) (M := M) O : MvPolynomial (CompVar Sg M) ℚ →+*
      Polynomial (MvPolynomial (CompVar Sg M) ℚ)) (minorFS (genericL Sg M) (flagX D) (flagY D))
    from rfl, minorFS_map]
  have hdeg := topCoeff_minorFS (commonFlags D O).card (flagX D) (flagY D) (commonFlags D O)
    (fun x y => (thetaO (Sg := Sg) (M := M) O : MvPolynomial (CompVar Sg M) ℚ →+*
      Polynomial (MvPolynomial (CompVar Sg M) ℚ)) (genericL Sg M x y)) rfl
    (by rw [flagX_card D hr, flagY_card D hc])
    (fun x hx => (Finset.mem_inter.1 (Finset.mem_inter.1 hx).1).1)
    (fun x hx => (Finset.mem_inter.1 (Finset.mem_inter.1 hx).1).2)
    (fun j hj => by
      have hjO := (Finset.mem_inter.1 hj).2
      have hjX := (Finset.mem_inter.1 (Finset.mem_inter.1 hj).1).1
      show thetaO (Sg := Sg) (M := M) O (genericL Sg M j j) = _
      rw [thetaO_genericL hO, if_pos ⟨rfl, hjO, hXM j hjX⟩])
    (fun x hx y hy hnot => by
      show (thetaO (Sg := Sg) (M := M) O (genericL Sg M x y)).natDegree = 0
      rw [thetaO_genericL hO, if_neg]
      · exact Polynomial.natDegree_C _
      · rintro ⟨h1, h2, -⟩
        apply hnot
        refine ⟨h1, Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨hx, h1 ▸ hy⟩, h2⟩⟩)
  obtain ⟨hd, ε, hε, hc'⟩ := hdeg
  refine ⟨hd, ε, hε, ?_⟩
  rw [hc']
  congr 1
  refine minorFS_congr fun x hx y hy => ?_
  have hxn : x ∉ commonFlags D O := (Finset.mem_sdiff.1 hx).2
  show (thetaO (Sg := Sg) (M := M) O (genericL Sg M x y)).coeff 0 = _
  rw [thetaO_genericL hO, if_neg, Polynomial.coeff_C_zero]
  rintro ⟨h1, h2, -⟩
  apply hxn
  exact Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 hx).1, h1 ▸ (Finset.mem_sdiff.1 hy).1⟩, h2⟩

end Theta

section Erased

variable {n : ℕ} {S : Setting n} {E : Type*} [Field E] [CharZero E] (p : Point S E)

theorem member_row_nonneg {D : BetaDiagram (n + 1)} (hD : S.IsMember D) (i : Fin (n + 1)) :
    0 ≤ D.row i := by
  have := D.row_nonempty i
  have := col_nonneg_of_member hD i
  omega

/-- The erased minors of the two diagrams of a setting agree in the generic causal alphabet, and
the numbers of erased flags agree.  Here `A'`, `B'` are diagrams with row and column flags
those of `A`, `B` minus the common flags in the union `O` of components of the gap-zero graph.

**Differs from the paper's route.**  The paper identifies the diagonal variables on `O` with one
variable `δ` and reads the top coefficient as a complementary minor up to a sign `ε_D`; the sign
ratio is removed there by evaluating at a large positive alphabet.  Here the top coefficient is
obtained by induction on the number of marked diagonal entries (one cofactor expansion each), and
the sign ratio is removed by `schur_ne_neg`, which compares the all-ones values of the square
initial forms of the two erased Schur polynomials. -/
theorem erased_minors_eq {O : Finset ℕ} (hO : IsGapZeroUnion p.sigma S.M O) {m m' : ℕ}
    (A' : BetaDiagram (m + 1)) (B' : BetaDiagram (m' + 1))
    (hAr : ∀ i, 0 ≤ A'.row i) (hAc : ∀ i, 0 ≤ A'.col i) (hArM : ∀ i, A'.row i ≤ S.M)
    (hBr : ∀ i, 0 ≤ B'.row i) (hBc : ∀ i, 0 ≤ B'.col i) (hBrM : ∀ i, B'.row i ≤ S.M)
    (hAX : flagX A' = flagX S.A \ commonFlags S.A O) (hAY : flagY A' = flagY S.A \ commonFlags S.A O)
    (hBX : flagX B' = flagX S.B \ commonFlags S.B O) (hBY : flagY B' = flagY S.B \ commonFlags S.B O) :
    (commonFlags S.A O).card = (commonFlags S.B O).card ∧
      minorOf (genericL p.sigma S.M) A' = minorOf (genericL p.sigma S.M) B' := by
  classical
  have hA := natDegree_theta_minor_le (O := O) hO (fun i => member_row_nonneg (S := S) (Or.inl rfl) i)
    (fun i => row_le_of_member' (S := S) (Or.inl rfl) i)
    (fun i => col_nonneg_of_member (S := S) (Or.inl rfl) i)
  have hB := natDegree_theta_minor_le (O := O) hO (fun i => member_row_nonneg (S := S) (Or.inr rfl) i)
    (fun i => row_le_of_member' (S := S) (Or.inr rfl) i)
    (fun i => col_nonneg_of_member (S := S) (Or.inr rfl) i)
  obtain ⟨hdA, εA, hεA, hcA⟩ := hA
  obtain ⟨hdB, εB, hεB, hcB⟩ := hB
  have hmin : ∀ {k : ℕ} (D : BetaDiagram (k + 1)), (∀ i, 0 ≤ D.row i) → (∀ i, 0 ≤ D.col i) →
      minorOf (genericL p.sigma S.M) D = minorFS (genericL p.sigma S.M) (flagX D) (flagY D) :=
    fun D hr hc => minorOf_eq_minorFS _ D hr hc
  have dA : minorFS (genericL p.sigma S.M) (flagX S.A \ commonFlags S.A O)
      (flagY S.A \ commonFlags S.A O) = minorOf (genericL p.sigma S.M) A' := by
    rw [hmin A' hAr hAc, hAX, hAY]
  have dB : minorFS (genericL p.sigma S.M) (flagX S.B \ commonFlags S.B O)
      (flagY S.B \ commonFlags S.B O) = minorOf (genericL p.sigma S.M) B' := by
    rw [hmin B' hBr hBc, hBX, hBY]
  rw [dA] at hcA
  rw [dB] at hcB
  have hAne : minorOf (genericL p.sigma S.M) A' ≠ 0 := by
    intro h0
    have := toeplitzC_minorOf A' hArM hAr hAc (Sg := p.sigma) (M := S.M)
    rw [h0, map_zero] at this
    exact A'.schur_ne_zero this.symm
  have hBne : minorOf (genericL p.sigma S.M) B' ≠ 0 := by
    intro h0
    have := toeplitzC_minorOf B' hBrM hBr hBc (Sg := p.sigma) (M := S.M)
    rw [h0, map_zero] at this
    exact B'.schur_ne_zero this.symm
  have hunit : ∀ ε : MvPolynomial (CompVar p.sigma S.M) ℚ, (ε = 1 ∨ ε = -1) → ε ≠ 0 := by
    intro ε h; rcases h with rfl | rfl <;> simp
  have hfAB : minorOf (genericL p.sigma S.M) S.A = minorOf (genericL p.sigma S.M) S.B :=
    finite_exchange_minors p
  have hP : thetaO (Sg := p.sigma) (M := S.M) O (minorOf (genericL p.sigma S.M) S.A) =
      thetaO (Sg := p.sigma) (M := S.M) O (minorOf (genericL p.sigma S.M) S.B) := by rw [hfAB]
  have h1 : (commonFlags S.A O).card ≤ (commonFlags S.B O).card := by
    have hne : (thetaO (Sg := p.sigma) (M := S.M) O
        (minorOf (genericL p.sigma S.M) S.A)).coeff (commonFlags S.A O).card ≠ 0 := by
      rw [hcA]; exact mul_ne_zero (hunit εA hεA) hAne
    have := Polynomial.le_natDegree_of_ne_zero hne
    rw [hP] at this
    exact this.trans hdB
  have h2 : (commonFlags S.B O).card ≤ (commonFlags S.A O).card := by
    have hne : (thetaO (Sg := p.sigma) (M := S.M) O
        (minorOf (genericL p.sigma S.M) S.B)).coeff (commonFlags S.B O).card ≠ 0 := by
      rw [hcB]; exact mul_ne_zero (hunit εB hεB) hBne
    have := Polynomial.le_natDegree_of_ne_zero hne
    rw [← hP] at this
    exact this.trans hdA
  have hcard : (commonFlags S.A O).card = (commonFlags S.B O).card := le_antisymm h1 h2
  refine ⟨hcard, ?_⟩
  have hc : εA * minorOf (genericL p.sigma S.M) A' = εB * minorOf (genericL p.sigma S.M) B' := by
    rw [← hcA, ← hcB, hP, hcard]
  have sA := toeplitzC_minorOf A' hArM hAr hAc (Sg := p.sigma) (M := S.M)
  have sB := toeplitzC_minorOf B' hBrM hBr hBc (Sg := p.sigma) (M := S.M)
  have hct := congrArg (toeplitzC p.sigma S.M) hc
  rw [map_mul, map_mul, sA, sB] at hct
  rcases hεA with rfl | rfl <;> rcases hεB with rfl | rfl
  · simpa using hc
  · exfalso
    have h' : A'.schur = -B'.schur := by simpa using hct
    exact SkewCoframeRigidity.UnitRestoration.schur_ne_neg h'
  · exfalso
    have h' : B'.schur = -A'.schur := by simpa using hct.symm
    exact SkewCoframeRigidity.UnitRestoration.schur_ne_neg h'
  · simpa using hc

end Erased

end SkewCoframeRigidity.Periods
