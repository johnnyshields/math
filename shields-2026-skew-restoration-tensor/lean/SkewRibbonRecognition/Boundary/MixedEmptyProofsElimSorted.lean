-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimSorted.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimSorted.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimSorted.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsElimActual
import SkewRibbonRecognition.Comparison.MixedBlocks

/-!
# The sorted form of the fixed-block elimination

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the formulas `rt:mixed-source-normalization` and
`rt:mixed-terminal-reader`: the Jacobi--Trudi matrix of the actual source in the increasing order
of its rows and columns, with the top row replaced by the row of a readable replacement
`r (M - d) + β`.

* `rowLab_injective`, `colLab_injective`: the row and column labels of the virtual source are
  injective, since the fixed phases, `v`, `t_0`, `s_0` are distinct residues modulo `r`.
* `exists_sorted_equiv`, `det_submatrix_two_equiv`: a family of injective labels with image `X`
  is read in the increasing order of `X`, and two such readings differ by a sign.
* `mixed_elim_sorted`: for every pair of finsets `X`, `Y` that are the label sets of the rows and
  columns of the actual source, there are a sign `ε` and the position `top` of `N = r M + v` such
  that, at every set of letters `h` with `h_m = 0` for `m < 0` and the three constants `det D_0`,
  `G_0`, `A_0` nonzero, the determinant of the sorted matrix with row `top` replaced by
  `(h_{r (M - d) + β - y})_y` is `ε K_J G_0^M τ^n` times the Jacobi--Trudi determinant of `V` in
  `T` with its top row replaced by the residual row.  The sign `ε` does not depend on `h`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix Finset

section Sorted

variable {K : Type*} [Field K]

/-- The determinant of a doubly reindexed matrix is a sign times the determinant. -/
theorem det_submatrix_two_equiv {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (e1 e2 : I ≃ J) :
    ∃ ε : ℤˣ, ∀ A : Matrix J J K, (A.submatrix e1 e2).det = (ε : K) * A.det := by
  refine ⟨Equiv.Perm.sign (e2.trans e1.symm), fun A => ?_⟩
  have : A.submatrix e1 e2 = (A.submatrix e1 e1).submatrix id (e2.trans e1.symm) := by
    ext i j; simp
  rw [this, Matrix.det_permute', Matrix.det_submatrix_equiv_self]

/-- Labels with image `X` are read in the increasing order of `X` by a bijection. -/
theorem exists_sorted_equiv {I : Type*} [Fintype I] [DecidableEq I] (ρ : I → ℤ)
    (hρ : Function.Injective ρ) (X : Finset ℤ) (hX : ∀ k, k ∈ X ↔ ∃ i, ρ i = k) (n : ℕ)
    (hn : X.card = n) :
    ∃ e : I ≃ Fin n, ∀ i, X.orderEmbOfFin hn (e i) = ρ i := by
  classical
  have hmem : ∀ i, ρ i ∈ X := fun i => (hX _).mpr ⟨i, rfl⟩
  let f : I → Fin n := fun i => (X.orderIsoOfFin hn).symm ⟨ρ i, hmem i⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have := (X.orderIsoOfFin hn).symm.injective hij
    exact hρ (congrArg Subtype.val this)
  have hcard : Fintype.card I = Fintype.card (Fin n) := by
    have himg : X = Finset.univ.image ρ := by
      ext k; rw [hX, Finset.mem_image]; simp
    rw [Fintype.card_fin, ← hn, himg, Finset.card_image_of_injective _ hρ, Finset.card_univ]
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩), ?_⟩
  intro i
  simp only [Equiv.ofBijective_apply, f]
  rw [← Finset.coe_orderIsoOfFin_apply]
  simp

/-- Two labels `r j + u` with phases in `[0, r)` agree only if the copies and phases do. -/
theorem eq_block' {r : ℤ} (hr : 0 < r) {j k u u' : ℤ} (hu0 : 0 ≤ u) (hur : u < r) (hu0' : 0 ≤ u')
    (hur' : u' < r) (h : r * j + u = r * k + u') : j = k ∧ u = u' := by
  have := Comparison.eq_block hr hu0 hur hu0' hur' (by linarith : j * r + u = k * r + u')
  exact this

end Sorted

section Labels

variable {K : Type*} [Field K] {M n q : ℕ}

/-- The row labels are injective on the virtual rows. -/
theorem rowLab_injective {r : ℤ} (hr : 0 < r) (bph : Fin q → ℤ) (v a : ℤ)
    (hbi : Function.Injective bph) (hb0 : ∀ i, 0 ≤ bph i) (hb : ∀ i, bph i < r)
    (hv0 : 0 ≤ v) (hv : v < r) (hbv : ∀ i, bph i ≠ v) (ha : a = r * (M : ℤ) + v) :
    Function.Injective (rowLab (M := M) r bph v a) := by
  subst ha
  intro i i' h
  rcases i with ⟨b, j⟩ | k | _ <;> rcases i' with ⟨b', j'⟩ | k' | _ <;>
    simp only [rowLab, Sum.elim_inl, Sum.elim_inr] at h
  · obtain ⟨h1, h2⟩ := eq_block' hr (hb0 b) (hb b) (hb0 b') (hb b') h
    have := hbi h2
    have hj : j = j' := Fin.ext (by exact_mod_cast h1)
    rw [this, hj]
  · obtain ⟨-, h2⟩ := eq_block' hr (hb0 b) (hb b) hv0 hv h
    exact absurd h2 (hbv b)
  · obtain ⟨-, h2⟩ := eq_block' hr (hb0 b) (hb b) hv0 hv h
    exact absurd h2 (hbv b)
  · obtain ⟨-, h2⟩ := eq_block' hr hv0 hv (hb0 b') (hb b') h
    exact absurd h2.symm (hbv b')
  · obtain ⟨h1, -⟩ := eq_block' hr hv0 hv hv0 hv h
    have : k = k' := Fin.ext (by exact_mod_cast h1)
    rw [this]
  · obtain ⟨h1, -⟩ := eq_block' hr hv0 hv hv0 hv h
    have := h1; have := k.isLt
    exfalso; have h3 : ((k : ℕ) : ℤ) = M := h1; omega
  · obtain ⟨-, h2⟩ := eq_block' hr hv0 hv (hb0 b') (hb b') h
    exact absurd h2.symm (hbv b')
  · obtain ⟨h1, -⟩ := eq_block' hr hv0 hv hv0 hv h
    exfalso; have h3 : ((k' : ℕ) : ℤ) = M := h1.symm; have := k'.isLt; omega
  · rfl

/-- The column labels are injective on the virtual columns. -/
theorem colLab_injective {r : ℤ} (hr : 0 < r) (cph : Fin q → ℤ) (t0 s0 : ℤ)
    (xlow : Fin n → Fin M) (ycol : Fin (n + 1) → Fin M) (hci : Function.Injective cph)
    (hc0 : ∀ i, 0 ≤ cph i) (hc : ∀ i, cph i < r) (ht0 : 0 ≤ t0) (ht : t0 < r) (hs0 : 0 ≤ s0)
    (hs : s0 < r) (hts : t0 ≠ s0) (hct : ∀ i, cph i ≠ t0) (hcs : ∀ i, cph i ≠ s0)
    (hyi : Function.Injective ycol) :
    Function.Injective (colLab r cph t0 s0 xlow ycol) := by
  intro i i' h
  rcases i with ⟨c, j⟩ | i | l <;> rcases i' with ⟨c', j'⟩ | i' | l' <;>
    simp only [colLab, Sum.elim_inl, Sum.elim_inr] at h
  · obtain ⟨h1, h2⟩ := eq_block' hr (hc0 c) (hc c) (hc0 c') (hc c') h
    have := hci h2
    have hj : j = j' := Fin.ext (by exact_mod_cast h1)
    rw [this, hj]
  · obtain ⟨-, h2⟩ := eq_block' hr (hc0 c) (hc c) ht0 ht h
    exact absurd h2 (hct c)
  · obtain ⟨-, h2⟩ := eq_block' hr (hc0 c) (hc c) hs0 hs h
    exact absurd h2 (hcs c)
  · obtain ⟨-, h2⟩ := eq_block' hr ht0 ht (hc0 c') (hc c') h
    exact absurd h2.symm (hct c')
  · obtain ⟨h1, -⟩ := eq_block' hr ht0 ht ht0 ht h
    have : i = i' := hyi (Fin.ext (by exact_mod_cast h1))
    rw [this]
  · obtain ⟨-, h2⟩ := eq_block' hr ht0 ht hs0 hs h
    exact absurd h2 hts
  · obtain ⟨-, h2⟩ := eq_block' hr hs0 hs (hc0 c') (hc c') h
    exact absurd h2.symm (hcs c')
  · obtain ⟨-, h2⟩ := eq_block' hr hs0 hs ht0 ht h
    exact absurd h2.symm hts
  · obtain ⟨h1, -⟩ := eq_block' hr hs0 hs hs0 hs h
    have : l = l' := Subtype.ext (Fin.ext (by exact_mod_cast h1))
    rw [this]

end Labels
section SortedActual

variable {K : Type*} [Field K] {M n q : ℕ}

open scoped Classical in
/-- The row labels of the actual source. -/
def srcRowLab (r : ℤ) (bph : Fin q → ℤ) (v : ℤ) :
    {i : (Fin q × Fin (M + 1)) ⊕ (Fin M ⊕ Unit) // KeptRow v bph i} → ℤ :=
  fun i => rowLab (M := M) r bph v (r * (M : ℤ) + v) i.1

open scoped Classical in
/-- The column labels of the actual source. -/
noncomputable def srcColLab (r : ℤ) (bph cph : Fin q → ℤ) (v t0 s0 : ℤ) (xlow : Fin n → Fin M)
    (ycol : Fin (n + 1) → Fin M) (σ : (Fin M ⊕ Unit) ≃ (Fin (n + 1) ⊕ LSet xlow))
    (αrD : {i // ¬ bph i ≤ v} ≃ {j // ¬ cph j ≤ v}) :
    {i : (Fin q × Fin (M + 1)) ⊕ (Fin M ⊕ Unit) // KeptRow v bph i} → ℤ :=
  fun j => colLab r cph t0 s0 xlow ycol (Sum.map id σ (keptHat v bph cph αrD j).1)

open scoped Classical in
/-- **The sorted form of the actual source with a replaced row** (`rt:mixed-source-normalization`
and `rt:mixed-terminal-reader`).  Rows and columns are read in increasing order; `top` is the
position of the top row `N = r M + v`, which the replacement `r (M - d) + β` takes the place of. -/
theorem mixed_elim_sorted (xlow : Fin n → Fin M) (hx : Function.Injective xlow)
    (ycol : Fin (n + 1) → Fin M) (hyi : Function.Injective ycol)
    (σ : (Fin M ⊕ Unit) ≃ (Fin (n + 1) ⊕ LSet xlow)) (v : ℤ) (bph cph : Fin q → ℤ)
    (αkD : {i // bph i ≤ v} ≃ {j // cph j ≤ v}) (αrD : {i // ¬ bph i ≤ v} ≃ {j // ¬ cph j ≤ v})
    {r : ℤ} (hr : 0 < r) (t0 s0 : ℤ) (hbi : Function.Injective bph) (hb0 : ∀ i, 0 ≤ bph i)
    (hb : ∀ i, bph i < r) (hv0 : 0 ≤ v) (hv : v < r) (hbv : ∀ i, bph i ≠ v)
    (hci : Function.Injective cph) (hc0 : ∀ i, 0 ≤ cph i) (hc : ∀ i, cph i < r) (ht0 : 0 ≤ t0)
    (ht : t0 < r) (hs0 : 0 ≤ s0) (hs : s0 < r) (hts : t0 ≠ s0) (hct : ∀ i, cph i ≠ t0)
    (hcs : ∀ i, cph i ≠ s0) (X Y : Finset ℤ) (nE : ℕ)
    (hX : ∀ k, k ∈ X ↔ ∃ i, srcRowLab (M := M) r bph v i = k)
    (hY : ∀ k, k ∈ Y ↔ ∃ j, srcColLab r bph cph v t0 s0 xlow ycol σ αrD j = k)
    (hXn : X.card = nE) (hYn : Y.card = nE) :
    ∃ ε : ℤˣ, ∃ top : Fin nE, X.orderEmbOfFin hXn top = r * (M : ℤ) + v ∧
      ∀ (h : ℤ → K) (hneg : ∀ m, m < 0 → h m = 0) (β : ℤ) (d : ℕ) (hβ : β < r)
        (hdβ : d = 0 → β ≤ v) (hD : (constBlock h bph cph).det ≠ 0)
        (hG : coeff 0 (elimSchur h r bph cph v t0 s0 β d 0 1) ≠ 0)
        (hA : coeff 0 (elimSchur h r bph cph v t0 s0 β d 0 0) ≠ 0),
      (Matrix.updateRow
          (Matrix.of fun p p' : Fin nE => h (X.orderEmbOfFin hXn p - Y.orderEmbOfFin hYn p')) top
          (fun p' => h (r * ((M : ℤ) - d) + β - Y.orderEmbOfFin hYn p'))).det =
      (ε : K) * ((constBlock h bph cph).det ^ M * (capBlock h v bph cph αkD).det) *
        (coeff 0 (elimSchur h r bph cph v t0 s0 β d 0 1)) ^ M *
        (tauOf (elimSchur h r bph cph v t0 s0 β d)) ^ n *
        (Matrix.updateRow (jmat (tOf (elimSchur h r bph cph v t0 s0 β d)) (xiV M xlow)
            (fun j => (ycol j : ℤ))) 0
          (fun i => coeff (M - (ycol i : ℕ))
            (elimSchur h r bph cph v t0 s0 β d 1 0 -
              C (tauOf (elimSchur h r bph cph v t0 s0 β d)) *
                (elimSchur h r bph cph v t0 s0 β d 1 1 *
                  tOf (elimSchur h r bph cph v t0 s0 β d)) +
              C (tauOf (elimSchur h r bph cph v t0 s0 β d) *
                coeff 0 (elimSchur h r bph cph v t0 s0 β d 1 1)) *
                tOf (elimSchur h r bph cph v t0 s0 β d)))).det := by
  classical
  have hρ : Function.Injective (srcRowLab (M := M) r bph v) := by
    intro i i' h
    exact Subtype.ext (rowLab_injective hr bph v _ hbi hb0 hb hv0 hv hbv rfl h)
  have hγ : Function.Injective (srcColLab r bph cph v t0 s0 xlow ycol σ αrD) := by
    intro j j' h
    have h1 := colLab_injective hr cph t0 s0 xlow ycol hci hc0 hc ht0 ht hs0 hs hts hct hcs hyi h
    have h2 : (keptHat v bph cph αrD j).1 = (keptHat v bph cph αrD j').1 :=
      Sum.map_injective.mpr ⟨Function.injective_id, σ.injective⟩ h1
    exact (keptHat v bph cph αrD).injective (Subtype.ext h2)
  obtain ⟨e1, he1⟩ := exists_sorted_equiv _ hρ X hX nE hXn
  obtain ⟨e2, he2⟩ := exists_sorted_equiv _ hγ Y hY nE hYn
  obtain ⟨ε', hε'⟩ := det_submatrix_two_equiv (K := K) e1 e2
  obtain ⟨εa, hεa⟩ := det_actual (K := K) xlow hx ycol σ v bph cph αkD αrD
  let i0 : {i : (Fin q × Fin (M + 1)) ⊕ (Fin M ⊕ Unit) // KeptRow v bph i} :=
    ⟨Sum.inr (Sum.inr ()), fun b _ => by simp⟩
  refine ⟨ε' * εa, e1 i0, ?_, fun h hneg β d hβ hdβ hD hG hA => ?_⟩
  · rw [he1]; simp [srcRowLab, rowLab, i0]
  · set As : Matrix (Fin nE) (Fin nE) K :=
      Matrix.of fun p p' => h (X.orderEmbOfFin hXn p - Y.orderEmbOfFin hYn p') with hAs
    set w' : Fin nE → K := fun p' => h (r * ((M : ℤ) - d) + β - Y.orderEmbOfFin hYn p') with hw'
    have hmat : (labMat h r bph cph v t0 s0 (r * ((M : ℤ) - d) + β) xlow ycol σ).submatrix
        (fun i : {i // KeptRow v bph i} => i.1) (fun j => (keptHat v bph cph αrD j).1) =
        (Matrix.updateRow As (e1 i0) w').submatrix e1 e2 := by
      ext i j
      simp only [Matrix.submatrix_apply]
      by_cases hi : i = i0
      · subst hi
        rw [Matrix.updateRow_self]
        simp only [hw', he2, srcColLab, labMat, Matrix.of_apply, i0, rowLab, Sum.elim_inr]
      · rw [Matrix.updateRow_ne (fun h => hi (e1.injective h))]
        simp only [hAs, Matrix.of_apply, he1, he2, srcRowLab, srcColLab, labMat]
        congr 2
        rcases i with ⟨i, hi'⟩
        rcases i with ⟨b, j'⟩ | k | _
        · rfl
        · rfl
        · exact absurd (Subtype.ext rfl) hi
    have hd := hεa h hneg hr t0 s0 β d hb hc0 hv hβ ht0 hs0 hdβ hD hG hA
    rw [hmat, hε'] at hd
    have hs1 : ((ε' : ℤˣ) : K) * ((ε' : ℤˣ) : K) = 1 := by
      rcases Int.units_eq_one_or ε' with h | h <;> simp [h]
    calc (Matrix.updateRow As (e1 i0) w').det
        = (ε' : K) * ((ε' : K) * (Matrix.updateRow As (e1 i0) w').det) := by
          rw [← mul_assoc, hs1, one_mul]
      _ = _ := by rw [hd]; push_cast; ring

end SortedActual

end SkewRibbonRecognition
