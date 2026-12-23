/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.ContactFunctional

/-!
# The terminal correction of a coframe under a one-column flag edit

If the flags of a second invertible profile contain the rows of the first and its columns lie in
the first's columns together with one coordinate `o` that the first does not retain, then its
creation column differs from the first's by a scalar multiple of the first's creation column at
`o`.  The multiple is a linear functional of the base vector, so the correction vector
`a = e_o + P H e_o` is independent of it.  This is the shape of
`R_W = R_Y + z^{tp} a_{0,-} chi_Y`: the correction is the complete column of the base inverse at
the pivot, times one scalar.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

namespace Contact

variable {ι I C K : Type*} [DecidableEq ι] [Fintype ι] [CommRing K] [Fintype I] [Fintype C]
  [DecidableEq I] [DecidableEq C]

/-- **Terminal correction.**  The creation column of the edited profile is the creation column of
the base profile plus a scalar times the base profile's creation column at the pivot `o`. -/
theorem terminal_correction {J D : Type*} [Fintype J] [Fintype D] [DecidableEq J]
    [DecidableEq D] (H : Matrix ι ι K) (o : ι) (rows : I ↪ ι) (cols : C ↪ ι)
    (rows' : J ↪ ι) (cols' : D ↪ ι) (B : Matrix C I K) (B' : Matrix D J K)
    (hAB : H.submatrix rows cols * B = 1) (hBA : B * H.submatrix rows cols = 1)
    (hAB' : H.submatrix rows' cols' * B' = 1) (ho : o ∉ Set.range cols)
    (hrows : Set.range rows ⊆ Set.range rows')
    (hcols : Set.range cols' ⊆ insert o (Set.range cols)) (e : ι → K) :
    ∃ χ : K, creationColumn (embeddedNegativeInverse rows' cols' B') H e =
      creationColumn (embeddedNegativeInverse rows cols B) H e +
        χ • creationColumn (embeddedNegativeInverse rows cols B) H (Pi.single o 1) := by
  obtain ⟨lam, hlam⟩ := contact_functional H o rows cols rows' cols' B B' hAB hBA hAB' ho hrows
    hcols
  refine ⟨-lam (H *ᵥ e), ?_⟩
  rw [creationColumn, creationColumn, hlam, neg_smul, sub_eq_add_neg, add_assoc]

/-- **Rank-one pivot-row correction, on an arbitrary input.**  If the rows of the edited profile lie in the rows of
the base together with one coordinate `w`, and the base columns lie in the edited columns, then the
creation column of the edited profile is that of the base plus a scalar times the edited inverse's
column at `w`: the complete column of the edited (native) board at the pivot. -/
theorem terminal_rank_one_vec {J D : Type*} [Fintype J] [Fintype D] [DecidableEq J]
    [DecidableEq D] (H : Matrix ι ι K) (w : ι) (rows : I ↪ ι) (cols : C ↪ ι)
    (rows' : J ↪ ι) (cols' : D ↪ ι) (B : Matrix C I K) (B' : Matrix D J K)
    (hAB : H.submatrix rows cols * B = 1) (hAB' : H.submatrix rows' cols' * B' = 1)
    (hBA' : B' * H.submatrix rows' cols' = 1)
    (hrows : Set.range rows' ⊆ insert w (Set.range rows))
    (hcols : Set.range cols ⊆ Set.range cols') (V : ι → K) :
    ∃ χ : K, embeddedNegativeInverse rows' cols' B' *ᵥ V =
      embeddedNegativeInverse rows cols B *ᵥ V +
        χ • (embeddedNegativeInverse rows' cols' B' *ᵥ Pi.single w 1) ∧
      (w ∈ Set.range rows' →
        χ = (V + H *ᵥ (embeddedNegativeInverse rows cols B *ᵥ V)) w) := by
  set P := embeddedNegativeInverse rows cols B with hPdef
  set Q := embeddedNegativeInverse rows' cols' B' with hQdef
  set x : ι → K := Q *ᵥ V - P *ᵥ V with hx
  set χ : K := (H *ᵥ x) w with hχ
  set d : ι → K := x + χ • (Q *ᵥ Pi.single w 1) with hd
  have hdsupp : ∀ i, i ∉ Set.range cols' → d i = 0 := by
    intro i hi
    have hi' : i ∉ Set.range cols := fun h => hi (hcols h)
    have h1 : (Q *ᵥ V) i = 0 := embedded_apply_eq_zero rows' cols' B' V hi
    have h2 : (P *ᵥ V) i = 0 := embedded_apply_eq_zero rows cols B V hi'
    have h3 : (Q *ᵥ Pi.single w 1) i = 0 := embedded_apply_eq_zero rows' cols' B' _ hi
    simp only [hd, hx, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, h2, h3]
    simp
  have hdrows : ∀ r' : J, (H *ᵥ d) (rows' r') = 0 := by
    intro r'
    have hQV : (H *ᵥ (Q *ᵥ V)) (rows' r') = -V (rows' r') :=
      embedded_rows_apply rows' cols' H B' hAB' V r'
    have hQw : (H *ᵥ (Q *ᵥ (Pi.single w 1 : ι → K))) (rows' r') = -(Pi.single w 1 : ι → K) (rows' r') :=
      embedded_rows_apply rows' cols' H B' hAB' (Pi.single w 1) r'
    have hdx : (H *ᵥ d) (rows' r') = (H *ᵥ x) (rows' r') + χ * (H *ᵥ (Q *ᵥ Pi.single w 1)) (rows' r') := by
      simp only [hd, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
    rw [hdx, hQw]
    by_cases hw : rows' r' = w
    · have : (H *ᵥ x) (rows' r') = χ := by rw [hw]
      rw [this, hw]; simp
    · obtain ⟨r, hr⟩ : rows' r' ∈ Set.range rows := by
        rcases hrows ⟨r', rfl⟩ with h | h
        · exact absurd h hw
        · exact h
      have hPV : (H *ᵥ (P *ᵥ V)) (rows r) = -V (rows r) :=
        embedded_rows_apply rows cols H B hAB V r
      have : (H *ᵥ x) (rows' r') = 0 := by
        simp only [hx, Matrix.mulVec_sub, Pi.sub_apply]
        rw [hQV, ← hr, hPV]; ring
      rw [this]
      simp [Pi.single_apply, hw]
  have hdzero : d = 0 := by
    have hrestr : (H.submatrix rows' cols') *ᵥ (d ∘ cols') = 0 := by
      funext r'
      have h := hdrows r'
      rw [Matrix.mulVec, dotProduct] at h
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← h]
      refine Fintype.sum_of_injective cols' cols'.injective
        (fun c => H.submatrix rows' cols' r' c * (d ∘ cols') c) (fun i => H (rows' r') i * d i) ?_ ?_
      · intro i hi; rw [hdsupp i hi, mul_zero]
      · intro c; rfl
    have hdc : d ∘ cols' = 0 := by
      have := congrArg (fun y => B' *ᵥ y) hrestr
      simpa [Matrix.mulVec_mulVec, hBA'] using this
    funext i
    by_cases hi : i ∈ Set.range cols'
    · obtain ⟨c, rfl⟩ := hi
      exact congrFun hdc c
    · exact hdsupp i hi
  have hxeq : x = -(χ • (Q *ᵥ Pi.single w 1)) := by
    have : x + χ • (Q *ᵥ Pi.single w 1) = 0 := hdzero
    exact eq_neg_of_add_eq_zero_left this
  have hQP : Q *ᵥ V = P *ᵥ V + (-χ) • (Q *ᵥ Pi.single w 1) := by
    have : Q *ᵥ V - P *ᵥ V = -(χ • (Q *ᵥ Pi.single w 1)) := hxeq
    rw [sub_eq_iff_eq_add] at this
    rw [this, neg_smul]; abel
  refine ⟨-χ, hQP, fun hw => ?_⟩
  obtain ⟨r, hr⟩ := hw
  have hQV : (H *ᵥ (Q *ᵥ V)) (rows' r) = -V (rows' r) :=
    embedded_rows_apply rows' cols' H B' hAB' V r
  rw [hr] at hQV
  have hχ' : χ = (H *ᵥ (Q *ᵥ V)) w - (H *ᵥ (P *ᵥ V)) w := by
    simp only [hχ, hx, Matrix.mulVec_sub, Pi.sub_apply]
  rw [hQV] at hχ'
  simp only [Pi.add_apply]
  linear_combination -hχ'

/-- **Terminal correction with a pivot row.**  If the rows of the edited profile lie in the rows of
the base together with one coordinate `w`, and the base columns lie in the edited columns, then the
creation column of the edited profile is that of the base plus a scalar times the edited inverse's
column at `w`: the complete column of the edited (native) board at the pivot. -/
theorem terminal_correction_row {J D : Type*} [Fintype J] [Fintype D] [DecidableEq J]
    [DecidableEq D] (H : Matrix ι ι K) (w : ι) (rows : I ↪ ι) (cols : C ↪ ι)
    (rows' : J ↪ ι) (cols' : D ↪ ι) (B : Matrix C I K) (B' : Matrix D J K)
    (hAB : H.submatrix rows cols * B = 1) (hAB' : H.submatrix rows' cols' * B' = 1)
    (hBA' : B' * H.submatrix rows' cols' = 1)
    (hrows : Set.range rows' ⊆ insert w (Set.range rows))
    (hcols : Set.range cols ⊆ Set.range cols') (e : ι → K) :
    ∃ χ : K, creationColumn (embeddedNegativeInverse rows' cols' B') H e =
      creationColumn (embeddedNegativeInverse rows cols B) H e +
        χ • (embeddedNegativeInverse rows' cols' B' *ᵥ Pi.single w 1) := by
  obtain ⟨χ, hχ, -⟩ := terminal_rank_one_vec H w rows cols rows' cols' B B' hAB hAB' hBA' hrows
    hcols (H *ᵥ e)
  refine ⟨χ, ?_⟩
  rw [creationColumn, creationColumn, hχ, add_assoc]

/-- When the pivot row is retained by the edited profile, the correction scalar is the residual of
the base creation column at that row: `χ = [H g]_w`, the final row residual of the base coframe. -/
theorem terminal_correction_row_residual {J D : Type*} [Fintype J] [Fintype D] [DecidableEq J]
    [DecidableEq D] (H : Matrix ι ι K) (w : ι) (rows : I ↪ ι) (cols : C ↪ ι)
    (rows' : J ↪ ι) (cols' : D ↪ ι) (B : Matrix C I K) (B' : Matrix D J K)
    (hAB : H.submatrix rows cols * B = 1) (hAB' : H.submatrix rows' cols' * B' = 1)
    (hBA' : B' * H.submatrix rows' cols' = 1)
    (hrows : Set.range rows' ⊆ insert w (Set.range rows))
    (hcols : Set.range cols ⊆ Set.range cols') (hw : w ∈ Set.range rows') (e : ι → K) :
    ∃ χ : K, creationColumn (embeddedNegativeInverse rows' cols' B') H e =
      creationColumn (embeddedNegativeInverse rows cols B) H e +
        χ • (embeddedNegativeInverse rows' cols' B' *ᵥ Pi.single w 1) ∧
      χ = (H *ᵥ creationColumn (embeddedNegativeInverse rows cols B) H e) w := by
  obtain ⟨χ, hχ⟩ := terminal_correction_row H w rows cols rows' cols' B B' hAB hAB' hBA' hrows
    hcols e
  refine ⟨χ, hχ, ?_⟩
  obtain ⟨r, hr⟩ := hw
  have h1 : (H *ᵥ creationColumn (embeddedNegativeInverse rows' cols' B') H e) w = 0 := by
    have := creation_column_on_retained_rows rows' cols' H B' e hAB'
    have h := congrFun this r
    simp only [Function.comp_apply, Pi.zero_apply] at h
    rwa [hr] at h
  have h2 : (H *ᵥ (embeddedNegativeInverse rows' cols' B' *ᵥ (Pi.single w 1 : ι → K))) w = -1 := by
    have h := embedded_rows_apply rows' cols' H B' hAB' (Pi.single w 1) r
    rw [hr] at h
    simpa using h
  rw [hχ, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, h2] at h1
  simp only [smul_eq_mul] at h1
  linear_combination -h1

/-- **The one-sided spectator equation.**  Let `T = (rows, cols, B)` be a base band, and let two bands
`(rows', cols', B')`, `(rows2, cols2, B2)` have rows in the rows of `T` together with the pivot `w`,
columns containing those of `T`, and both retain `w`.  With `r(V) = [V + H P_T V]_w` the terminal
residual functional of `T`, the two inverses differ, on every input, by the difference of their pivot
columns times that one functional:
`P_{B2} V = P_{B'} V + r(V) (P_{B2} e_w - P_{B'} e_w)`.  This is the paper's
`P_B = P_{minor band} + a e_S^t M_c` with `r = e_S^t M_c` the residual of the native proper terminal
band `T`, and `a` the difference of the two pivot columns. -/
theorem terminal_one_sided_equation {J D J2 D2 : Type*} [Fintype J] [Fintype D] [Fintype J2]
    [Fintype D2] [DecidableEq J] [DecidableEq D] [DecidableEq J2] [DecidableEq D2]
    (H : Matrix ι ι K) (w : ι) (rows : I ↪ ι) (cols : C ↪ ι)
    (rows' : J ↪ ι) (cols' : D ↪ ι) (rows2 : J2 ↪ ι) (cols2 : D2 ↪ ι)
    (B : Matrix C I K) (B' : Matrix D J K) (B2 : Matrix D2 J2 K)
    (hAB : H.submatrix rows cols * B = 1)
    (hAB' : H.submatrix rows' cols' * B' = 1) (hBA' : B' * H.submatrix rows' cols' = 1)
    (hAB2 : H.submatrix rows2 cols2 * B2 = 1) (hBA2 : B2 * H.submatrix rows2 cols2 = 1)
    (hrows' : Set.range rows' ⊆ insert w (Set.range rows))
    (hcols' : Set.range cols ⊆ Set.range cols')
    (hrows2 : Set.range rows2 ⊆ insert w (Set.range rows))
    (hcols2 : Set.range cols ⊆ Set.range cols2)
    (hw' : w ∈ Set.range rows') (hw2 : w ∈ Set.range rows2) (V : ι → K) :
    embeddedNegativeInverse rows2 cols2 B2 *ᵥ V =
      embeddedNegativeInverse rows' cols' B' *ᵥ V +
        (V + H *ᵥ (embeddedNegativeInverse rows cols B *ᵥ V)) w •
          (embeddedNegativeInverse rows2 cols2 B2 *ᵥ Pi.single w 1 -
            embeddedNegativeInverse rows' cols' B' *ᵥ Pi.single w 1) := by
  obtain ⟨χ1, h1, hχ1⟩ := terminal_rank_one_vec H w rows cols rows' cols' B B' hAB hAB' hBA'
    hrows' hcols' V
  obtain ⟨χ2, h2, hχ2⟩ := terminal_rank_one_vec H w rows cols rows2 cols2 B B2 hAB hAB2
    hBA2 hrows2 hcols2 V
  rw [h2, h1, hχ2 hw2, smul_sub, hχ1 hw']
  abel

end Contact

end SkewRestorationBash
