/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Chronological.Forward
import SkewCoframeRigidity.Chronological.Converse
import SkewCoframeRigidity.Exchange.Basic

/-!
# The comparison as a pair of flag pairs

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Chronological departure colors»
(`thm:chronological-periods`) and the standing setting of `sec:periodic-exchange`: the two
normalized connected diagrams `A`, `B` of a `Setting` are read as weak flag pairs of the frame
`{0, …, M}` of the particle model, and the minors `det L_{X_D,Y_D}` of the exchange are the
minors `flagMinor` of the flag pairs.

* `pairOf S D hD`: the flag pair `(X_D, Y_D)` of a member diagram, with `x i = row (rev i)` and
  `y i = col (rev i)` in increasing order.
* `minorOf_eq_flagMinor`: the exchange minor, in decreasing order of the diagram, equals
  `flagMinor`, in increasing order.
* `pairOf_s_eq`: the two flag pairs have the same skew determinant.

Sorry-free.
-/

namespace SkewCoframeRigidity.Chronological

open SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity.Exchange
open SkewParityWord Finset

variable {n : ℕ}

/-- A normalized diagram of span `M`: the frame `{0, …, M}` of the particle model. -/
def DiagFrame (D : BetaDiagram (n + 1)) (M : ℕ) : Prop :=
  D.col (Fin.last n) = 0 ∧ span D = M

theorem diagFrameOf {S : Setting n} {D : BetaDiagram (n + 1)}
    (hD : S.IsMember D) : DiagFrame D S.M :=
  ⟨hD.normalized, hD.span_eq⟩

section Diagram

variable (M : ℕ) (D : BetaDiagram (n + 1))

theorem row_nonneg (hD : DiagFrame D M) (i : Fin (n + 1)) : 0 < D.row i := by
  have h1 := D.row_nonempty i
  have h2 : D.col (Fin.last n) ≤ D.col i := D.col_strictAnti.antitone (Fin.le_last i)
  have h3 := hD.1
  omega

theorem col_nonneg (hD : DiagFrame D M) (i : Fin (n + 1)) : 0 ≤ D.col i := by
  have h2 : D.col (Fin.last n) ≤ D.col i := D.col_strictAnti.antitone (Fin.le_last i)
  have h3 := hD.1
  omega

theorem row_le_M (hD : DiagFrame D M) (i : Fin (n + 1)) : (D.row i).toNat ≤ M := by
  have h1 : D.row i ≤ D.row 0 := D.row_strictAnti.antitone (Fin.zero_le i)
  have h2 := hD.2
  have h3 : (span D : ℤ) = D.row 0 := by
    rw [span_cast]
    unfold BetaDiagram.largestLabel
    rw [hD.1]; ring
  have := row_nonneg M D hD i
  omega

theorem col_lt_row (i : Fin (n + 1)) : D.col i < D.row i := D.row_nonempty i

theorem orderEmb_flagX (hD : DiagFrame D M) {hX : (flagX D).card = n + 1} (i : Fin (n + 1)) :
    (flagX D).orderEmbOfFin hX i = (D.row i.rev).toNat := by
  have hmono : StrictMono (fun i : Fin (n + 1) ↦ (D.row i.rev).toNat) := by
    intro i j hij
    have h1 : D.row i.rev < D.row j.rev := D.row_strictAnti (Fin.rev_lt_rev.2 hij)
    have := row_nonneg M D hD i.rev
    have := row_nonneg M D hD j.rev
    simp only
    omega
  have hmem : ∀ i : Fin (n + 1), (D.row i.rev).toNat ∈ flagX D := fun i ↦
    Finset.mem_image.2 ⟨i.rev, Finset.mem_univ _, rfl⟩
  exact (congrFun (Finset.orderEmbOfFin_unique hX hmem hmono) i).symm

theorem orderEmb_flagY (hD : DiagFrame D M) {hY : (flagY D).card = n + 1} (i : Fin (n + 1)) :
    (flagY D).orderEmbOfFin hY i = (D.col i.rev).toNat := by
  have hmono : StrictMono (fun i : Fin (n + 1) ↦ (D.col i.rev).toNat) := by
    intro i j hij
    have h1 : D.col i.rev < D.col j.rev := D.col_strictAnti (Fin.rev_lt_rev.2 hij)
    have := col_nonneg M D hD i.rev
    have := col_nonneg M D hD j.rev
    simp only
    omega
  have hmem : ∀ i : Fin (n + 1), (D.col i.rev).toNat ∈ flagY D := fun i ↦
    Finset.mem_image.2 ⟨i.rev, Finset.mem_univ _, rfl⟩
  exact (congrFun (Finset.orderEmbOfFin_unique hY hmem hmono) i).symm

end Diagram

/-- The flag pair `(X_D, Y_D)` of a normalized diagram `D` of span `M`, in the frame
`{0, …, M}`: the rows and columns of the diagram, read in increasing order. -/
noncomputable def pairOf' (M : ℕ) (D : BetaDiagram (n + 1)) (hD : DiagFrame D M) :
    FlagPair M (n + 1) where
  X := flagX D
  Y := flagY D
  hXI := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_range.2 (by have := row_le_M M D hD i; omega)
  hYI := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    have h1 := row_le_M M D hD i
    have h2 := col_lt_row D i
    have h3 := col_nonneg M D hD i
    have h4 := row_nonneg M D hD i
    exact Finset.mem_range.2 (by omega)
  hX := by
    unfold flagX
    rw [Finset.card_image_of_injective _ (fun i j h ↦ D.row_strictAnti.injective (by
      have := row_nonneg M D hD i
      have := row_nonneg M D hD j
      omega))]
    simp
  hY := by
    unfold flagY
    rw [Finset.card_image_of_injective _ (fun i j h ↦ D.col_strictAnti.injective (by
      have := col_nonneg M D hD i
      have := col_nonneg M D hD j
      omega))]
    simp
  weak := by
    intro i
    rw [orderEmb_flagY M D hD, orderEmb_flagX M D hD]
    have := col_lt_row D i.rev
    have := col_nonneg M D hD i.rev
    omega

theorem pairOf'_x (M : ℕ) (D : BetaDiagram (n + 1)) (hD : DiagFrame D M) (i : Fin (n + 1)) :
    (pairOf' M D hD).x i = (D.row i.rev).toNat :=
  orderEmb_flagX M D hD i

theorem pairOf'_y (M : ℕ) (D : BetaDiagram (n + 1)) (hD : DiagFrame D M) (i : Fin (n + 1)) :
    (pairOf' M D hD).y i = (D.col i.rev).toNat :=
  orderEmb_flagY M D hD i

/-- The flag pair of a member diagram of a comparison. -/
noncomputable abbrev pairOf (S : Setting n) (D : BetaDiagram (n + 1)) (hD : S.IsMember D) :
    FlagPair S.M (n + 1) :=
  pairOf' S.M D (diagFrameOf hD)

theorem pairOf_x (S : Setting n) (D : BetaDiagram (n + 1)) (hD : S.IsMember D) (i : Fin (n + 1)) :
    (pairOf S D hD).x i = (D.row i.rev).toNat :=
  pairOf'_x S.M D (diagFrameOf hD) i

theorem pairOf_y (S : Setting n) (D : BetaDiagram (n + 1)) (hD : S.IsMember D) (i : Fin (n + 1)) :
    (pairOf S D hD).y i = (D.col i.rev).toNat :=
  pairOf'_y S.M D (diagFrameOf hD) i

/-- The exchange minor, with rows and columns in the decreasing order of the diagram, is the
minor of the flag pair, in increasing order: reversing both flag lists does not change it. -/
theorem minorOf_eq_flagMinor {R : Type*} [CommRing R] (S : Setting n) (D : BetaDiagram (n + 1))
    (hD : S.IsMember D) (K : Matrix (Fin (S.M + 1)) (Fin (S.M + 1)) R) :
    minorOf (extend K) D = flagMinor (pairOf S D hD) K := by
  unfold minorOf flagMinor
  rw [← Matrix.det_submatrix_equiv_self Fin.revPerm
    (Matrix.of fun i j : Fin (n + 1) ↦ extend K (D.row i).toNat (D.col j).toNat)]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.revPerm_apply, pairOf_x, pairOf_y]

/-! ## The skew determinants of the two flag pairs -/

/-- The ring map from the complete-generator ring of the diagrams to the ring of the parity-word
model, sending the generator `h_k` to `h_k`. -/
noncomputable def completeToLam : CompleteRing →ₐ[ℚ] Lam :=
  MvPolynomial.rename (fun k : ℕ+ ↦ (k : ℕ))

theorem completeToLam_complete (k : ℤ) : completeToLam (complete k) = hh k := by
  unfold hh
  by_cases h1 : k < 0
  · simp [h1]
  · by_cases h2 : k = 0
    · subst h2; simp
    · have h3 : 0 < k := by omega
      rw [complete_of_pos h3, ite_eq_right h1, ite_eq_right h2]
      exact MvPolynomial.rename_X _ _

/-- The first diagram is a member of its comparison. -/
theorem memA (S : Setting n) : S.IsMember S.A := Or.inl rfl

/-- The second diagram is a member of its comparison. -/
theorem memB (S : Setting n) : S.IsMember S.B := Or.inr rfl

theorem completeToLam_injective : Function.Injective completeToLam :=
  MvPolynomial.rename_injective _ PNat.coe_injective

/-- The skew determinant of the flag pair of a normalized diagram is the image of the Schur
determinant of the diagram. -/
theorem pairOf'_s (M : ℕ) (D : BetaDiagram (n + 1)) (hD : DiagFrame D M) :
    (pairOf' M D hD).s = completeToLam D.schur := by
  unfold FlagPair.s BetaDiagram.schur
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply,
    ← Matrix.det_submatrix_equiv_self Fin.revPerm (D.matrix.map completeToLam)]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.map_apply, Fin.revPerm_apply,
    BetaDiagram.matrix, pairOf'_x, pairOf'_y, completeToLam_complete]
  congr 1
  have := row_nonneg M D hD i.rev
  have := col_nonneg M D hD j.rev
  omega

theorem pairOf_s (S : Setting n) (D : BetaDiagram (n + 1)) (hD : S.IsMember D) :
    (pairOf S D hD).s = completeToLam D.schur :=
  pairOf'_s S.M D (diagFrameOf hD)

/-- The two flag pairs of a comparison have the same skew determinant. -/
theorem pairOf_s_eq (S : Setting n) :
    (pairOf S S.A (memA S)).s = (pairOf S S.B (memB S)).s := by
  rw [pairOf_s, pairOf_s, S.schur_eq]

/-- The two flag pairs of a comparison have the same Laplace sign. -/
theorem pairOf_eps_eq (S : Setting n) :
    (pairOf S S.A (memA S)).eps = (pairOf S S.B (memB S)).eps :=
  eps_eq_of_s_eq _ _ (pairOf_s_eq S)

/-! ## The generic minor identity gives `ExchangeInput` -/

/-- Commutation with `S^j` ties the entries of a content matrix along the shift `j`. -/
theorem extend_tie {R : Type*} [CommRing R] {M : ℕ} (L : Matrix (Fin (M + 1)) (Fin (M + 1)) R)
    (j : ℕ) (hc : L * contentShift M R ^ j = contentShift M R ^ j * L) (x y : ℕ) (hxy : y ≤ x)
    (hx : x + j ≤ M) : extend L (x + j) (y + j) = extend L x y := by
  have h := congrFun (congrFun hc ⟨x + j, by omega⟩) ⟨y, by omega⟩
  rw [mul_contentShift_pow_apply, contentShift_pow_mul_apply] at h
  rw [dite_eq_left (show y + j < M + 1 by omega), dite_eq_left (show j ≤ x + j by omega)] at h
  have e1 : extend L (x + j) (y + j) = L ⟨x + j, by omega⟩ ⟨y + j, by omega⟩ := by
    simp [extend, show x + j < M + 1 by omega, show y + j < M + 1 by omega]
  have e2 : extend L x y = L ⟨x, by omega⟩ ⟨y, by omega⟩ := by
    simp [extend, show x < M + 1 by omega, show y < M + 1 by omega]
  rw [e1, e2, h]
  congr 1
  exact Fin.ext (by simp)

/-- The minor of the image under a ring homomorphism. -/
theorem minorOf_map {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (L : ℕ → ℕ → R)
    (D : BetaDiagram (n + 1)) : f (minorOf L D) = minorOf (fun x y ↦ f (L x y)) D := by
  unfold minorOf
  rw [RingHom.map_det]
  rfl

/-- **From the generic minor identity to every causal matrix on the commutant.**  If the
generic causal matrix with one variable per component of the join graph of `Sg` has equal minors
on the two diagrams, so does every causal matrix over a `ℚ`-algebra commuting with `S^j`,
`j ∈ Sg`. -/
theorem exchangeInput_of_generic (S : Setting n) (Sg : Finset ℕ)
    (hgen : minorOf (genericL Sg S.M) S.A = minorOf (genericL Sg S.M) S.B) :
    ExchangeInput (pairOf S S.A (memA S)) (pairOf S S.B (memB S)) Sg := by
  intro R _ _ L hlow hcomm
  have htie : ∀ j ∈ Sg, ∀ x y : ℕ, y ≤ x → x + j ≤ S.M →
      extend L (x + j) (y + j) = extend L x y := fun j hj ↦ extend_tie L j (hcomm j hj)
  have hrespect : ∀ (k : ℕ) (y y' : ℕ), joinRel Sg S.M k y y' →
      extend L (y + k) y = extend L (y' + k) y' := by
    rintro k y y' ⟨hy, hy', j, hj, rfl⟩
    by_cases hj0 : j = 0
    · subst hj0; rfl
    · have := htie j hj (y + k) y (by omega) (by omega)
      rw [show y + j + k = y + k + j by omega, this]
  let a : CompVar Sg S.M → R := fun c ↦
    Quot.lift (fun y ↦ extend L (y + c.1) y) (hrespect c.1) c.2
  have hev : ∀ x y, MvPolynomial.aeval a (genericL Sg S.M x y) = extend L x y := by
    intro x y
    unfold genericL
    by_cases h : y ≤ x ∧ x ≤ S.M
    · rw [ite_eq_left h]
      refine (MvPolynomial.aeval_X a _).trans ?_
      change extend L (y + (x - y)) y = extend L x y
      rw [show y + (x - y) = x by omega]
    · rw [ite_eq_right h, map_zero]
      unfold extend
      by_cases hxy : x < S.M + 1 ∧ y < S.M + 1
      · rw [dite_eq_left hxy]
        have hxy' : x < y := by omega
        exact (hlow ⟨x, hxy.1⟩ ⟨y, hxy.2⟩ hxy').symm
      · rw [dite_eq_right hxy]
  have key : ∀ D : BetaDiagram (n + 1), MvPolynomial.aeval a (minorOf (genericL Sg S.M) D) =
      minorOf (extend L) D := by
    intro D
    have := minorOf_map (MvPolynomial.aeval a).toRingHom (genericL Sg S.M) D
    simpa [hev] using this
  have h := congrArg (MvPolynomial.aeval a) hgen
  rw [key, key] at h
  rw [← minorOf_eq_flagMinor S S.A (memA S) L, ← minorOf_eq_flagMinor S S.B (memB S) L]
  exact h

end SkewCoframeRigidity.Chronological
