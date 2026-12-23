/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersSylvester.lean (border matching and window readout)
import SkewRestorationClock.Windows.BordersAlgebra
import SkewRestorationClock.Windows.BordersMinor

/-!
# Sylvester's identity for sorted minors

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`): "The eliminated squares ... Moving the initial column past the `r` openings in the
Schur complement gives" the border identity.

`sylvester_matrix`: for an invertible block `Q` of a square matrix with `μ + 1` border rows and
columns, the determinant of the matrix of `Q` bordered by one row and one column is `det Q ^ μ`
times the determinant of the whole matrix.  `sylvester_bd` is the same statement for sorted minors
`bd m`: the bordered minors carry a sign `±1` in the indexing by blocks, and so does the whole
minor.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open Matrix Finset

section Matrix

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **Sylvester's identity**: the matrix of the determinants of `Q` bordered by one row and one
column has determinant `det Q ^ μ` times that of the full block matrix. -/
theorem sylvester_matrix {α : Type*} [Fintype α] [DecidableEq α] {μ : ℕ} (Q : Matrix α α R)
    (Bc : Matrix α (Fin (μ + 1)) R) (Cr : Matrix (Fin (μ + 1)) α R)
    (D : Matrix (Fin (μ + 1)) (Fin (μ + 1)) R) (hQ : Q.det ≠ 0) :
    (Matrix.of fun i j => (Matrix.fromBlocks Q (Matrix.of fun x (_ : Unit) => Bc x j)
      (Matrix.of fun (_ : Unit) y => Cr i y)
      (Matrix.of fun (_ : Unit) (_ : Unit) => D i j)).det).det =
      Q.det ^ μ * (Matrix.fromBlocks Q Bc Cr D).det := by
  classical
  let K := FractionRing R
  let φ : R →+* K := algebraMap R K
  have hφ : Function.Injective φ := IsFractionRing.injective R K
  apply hφ
  have hQK : IsUnit (Q.map φ).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.2 (fun h => hQ (hφ (by rw [h, map_zero])))
  set S : Matrix (Fin (μ + 1)) (Fin (μ + 1)) K :=
    D.map φ - Cr.map φ * (Q.map φ)⁻¹ * Bc.map φ with hS
  have hdetQ : (Q.map φ).det = φ Q.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
  have hentry : ∀ i j, φ ((Matrix.fromBlocks Q (Matrix.of fun x (_ : Unit) => Bc x j)
      (Matrix.of fun (_ : Unit) y => Cr i y)
      (Matrix.of fun (_ : Unit) (_ : Unit) => D i j)).det) = φ Q.det * S i j := by
    intro i j
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.fromBlocks_map,
      schur_mul_det_eq _ _ _ _ hQK, Matrix.det_unique (n := Unit), hdetQ]
    congr 1
  have hT : (Matrix.of fun i j => φ ((Matrix.fromBlocks Q (Matrix.of fun x (_ : Unit) => Bc x j)
      (Matrix.of fun (_ : Unit) y => Cr i y)
      (Matrix.of fun (_ : Unit) (_ : Unit) => D i j)).det)) = φ Q.det • S := by
    ext i j
    simp only [Matrix.of_apply, hentry, Matrix.smul_apply, smul_eq_mul]
  have hL : φ (Matrix.of fun i j => (Matrix.fromBlocks Q (Matrix.of fun x (_ : Unit) => Bc x j)
      (Matrix.of fun (_ : Unit) y => Cr i y)
      (Matrix.of fun (_ : Unit) (_ : Unit) => D i j)).det).det =
      φ Q.det ^ (μ + 1) * S.det := by
    rw [RingHom.map_det]
    have : φ.mapMatrix (Matrix.of fun i j => (Matrix.fromBlocks Q
        (Matrix.of fun x (_ : Unit) => Bc x j) (Matrix.of fun (_ : Unit) y => Cr i y)
        (Matrix.of fun (_ : Unit) (_ : Unit) => D i j)).det) = φ Q.det • S := by
      rw [← hT]
      ext i j
      simp
    rw [this, Matrix.det_smul]
    simp
  have hG : φ (Matrix.fromBlocks Q Bc Cr D).det = φ Q.det * S.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.fromBlocks_map,
      schur_mul_det_eq _ _ _ _ hQK, hdetQ]
  have hR : φ (Q.det ^ μ * (Matrix.fromBlocks Q Bc Cr D).det) = φ Q.det ^ (μ + 1) * S.det := by
    rw [map_mul, map_pow, hG]
    ring
  rw [hL, hR]

end Matrix

section Sorted

variable {R : Type*} [CommRing R] [IsDomain R]

omit [IsDomain R] in
theorem exists_unit_mul_of_eq {x y : R} {s : ℤˣ} (h : y = (s : R) * x) :
    ∃ e : ℤˣ, x = (e : R) * y := by
  refine ⟨s⁻¹, ?_⟩
  have hu : (((s⁻¹ : ℤˣ) : ℤ) : R) * ((s : ℤ) : R) = 1 := by
    have h' := congrArg (fun u : ℤˣ => ((u : ℤ) : R)) (inv_mul_cancel s)
    simpa only [Units.val_mul, Int.cast_mul, Units.val_one, Int.cast_one] using h'
  rw [h, ← mul_assoc, hu, one_mul]

/-- **Sylvester's identity for sorted minors.**  The matrix `T` of the minors with rows `X` and
`b i` and columns `Y` and `a j` (up to a sign in each entry) has determinant `bd m X Y ^ μ` times
the minor with rows `X ∪ b` and columns `Y ∪ a`, up to a sign. -/
theorem sylvester_bd (m : ℕ → ℕ → R) (X Y : Finset ℕ) (hXY : X.card = Y.card) {μ : ℕ}
    (b a : Fin (μ + 1) → ℕ) (hb : Function.Injective b) (ha : Function.Injective a)
    (hbX : ∀ i, b i ∉ X) (haY : ∀ j, a j ∉ Y) (hq : bd m X Y ≠ 0) :
    ∃ (T : Matrix (Fin (μ + 1)) (Fin (μ + 1)) R) (s : ℤˣ),
      (∀ i j, ∃ e : ℤˣ, T i j = (e : R) * bd m (insert (b i) X) (insert (a j) Y)) ∧
      T.det = (s : R) * bd m X Y ^ μ * bd m (X ∪ univ.image b) (Y ∪ univ.image a) := by
  classical
  let eX : Fin X.card ↪o ℕ := X.orderEmbOfFin rfl
  let eY : Fin X.card ↪o ℕ := Y.orderEmbOfFin hXY.symm
  let Qm : Matrix (Fin X.card) (Fin X.card) R := Matrix.of fun i j => m (eX i) (eY j)
  let Bc : Matrix (Fin X.card) (Fin (μ + 1)) R := Matrix.of fun x j => m (eX x) (a j)
  let Cr : Matrix (Fin (μ + 1)) (Fin X.card) R := Matrix.of fun i y => m (b i) (eY y)
  let D : Matrix (Fin (μ + 1)) (Fin (μ + 1)) R := Matrix.of fun i j => m (b i) (a j)
  have hqdet : bd m X Y = Qm.det := bd_eq_det m rfl hXY.symm
  have hXmem : ∀ x, eX x ∈ X := fun x => Finset.orderEmbOfFin_mem X rfl x
  have hYmem : ∀ x, eY x ∈ Y := fun x => Finset.orderEmbOfFin_mem Y hXY.symm x
  have hbord : ∀ i j, ∃ e : ℤˣ,
      (Matrix.fromBlocks Qm (Matrix.of fun x (_ : Unit) => Bc x j)
        (Matrix.of fun (_ : Unit) y => Cr i y)
        (Matrix.of fun (_ : Unit) (_ : Unit) => D i j)).det =
        (e : R) * bd m (insert (b i) X) (insert (a j) Y) := by
    intro i j
    have hrinj : Function.Injective (Sum.elim eX fun _ : Unit => b i) :=
      Function.Injective.sumElim eX.injective (fun _ _ _ => Subsingleton.elim _ _)
        (fun x _ h => hbX i (h ▸ hXmem x))
    have hcinj : Function.Injective (Sum.elim eY fun _ : Unit => a j) :=
      Function.Injective.sumElim eY.injective (fun _ _ _ => Subsingleton.elim _ _)
        (fun x _ h => haY j (h ▸ hYmem x))
    obtain ⟨s, hs⟩ := bd_eq_sign_mul_det m (insert (b i) X) (insert (a j) Y)
      (Sum.elim eX fun _ : Unit => b i) (Sum.elim eY fun _ : Unit => a j) hrinj hcinj
      (by
        rintro (x | x)
        · exact Finset.mem_insert_of_mem (hXmem x)
        · exact Finset.mem_insert_self _ _)
      (by
        rintro (x | x)
        · exact Finset.mem_insert_of_mem (hYmem x)
        · exact Finset.mem_insert_self _ _)
      (by rw [Finset.card_insert_of_notMem (hbX i)]; simp)
      (by rw [Finset.card_insert_of_notMem (haY j), ← hXY]; simp)
    have hmat : (Matrix.of fun (u v : Fin X.card ⊕ Unit) =>
        m (Sum.elim eX (fun _ : Unit => b i) u) (Sum.elim eY (fun _ : Unit => a j) v)) =
        Matrix.fromBlocks Qm (Matrix.of fun x (_ : Unit) => Bc x j)
          (Matrix.of fun (_ : Unit) y => Cr i y)
          (Matrix.of fun (_ : Unit) (_ : Unit) => D i j) := by
      ext (u | u) (v | v) <;> rfl
    rw [hmat] at hs
    exact exists_unit_mul_of_eq hs
  have hSyl := sylvester_matrix Qm Bc Cr D (hqdet ▸ hq)
  have hBdisj : Disjoint X (univ.image b) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx'
    exact hbX i hx
  have hAdisj : Disjoint Y (univ.image a) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx'
    exact haY i hx
  have hrinj : Function.Injective (Sum.elim eX b) :=
    Function.Injective.sumElim eX.injective hb (fun x i h => hbX i (h ▸ hXmem x))
  have hcinj : Function.Injective (Sum.elim eY a) :=
    Function.Injective.sumElim eY.injective ha (fun x i h => haY i (h ▸ hYmem x))
  obtain ⟨s, hs⟩ := bd_eq_sign_mul_det m (X ∪ univ.image b) (Y ∪ univ.image a)
    (Sum.elim eX b) (Sum.elim eY a) hrinj hcinj
    (by
      rintro (x | x)
      · exact Finset.mem_union_left _ (hXmem x)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    (by
      rintro (x | x)
      · exact Finset.mem_union_left _ (hYmem x)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    (by rw [Finset.card_union_of_disjoint hBdisj, Finset.card_image_of_injective _ hb]; simp)
    (by
      rw [Finset.card_union_of_disjoint hAdisj, Finset.card_image_of_injective _ ha, ← hXY]
      simp)
  have hmatG : (Matrix.of fun (u v : Fin X.card ⊕ Fin (μ + 1)) =>
      m (Sum.elim eX b u) (Sum.elim eY a v)) = Matrix.fromBlocks Qm Bc Cr D := by
    ext (u | u) (v | v) <;> rfl
  rw [hmatG] at hs
  obtain ⟨e, he⟩ := exists_unit_mul_of_eq hs
  refine ⟨Matrix.of fun i j => (Matrix.fromBlocks Qm (Matrix.of fun x (_ : Unit) => Bc x j)
    (Matrix.of fun (_ : Unit) y => Cr i y) (Matrix.of fun (_ : Unit) (_ : Unit) => D i j)).det,
    e, fun i j => hbord i j, ?_⟩
  rw [hSyl, he, hqdet]
  ring

end Sorted

end SkewRestorationClock.Windows
