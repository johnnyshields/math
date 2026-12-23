/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib
import SkewRestorationBash.EmbeddedInverse

/-!
# One contact between two embedded inverses (`a12low:contact`)

Let `P` be the embedded inverse of the initial proper window, with no output at the zero
coordinate `o`, and `ḡ = e_o + P H e_o` its coframe.  Let `Q` be the embedded inverse of a window
whose rows contain the initial rows and whose columns lie in the initial columns together with
`o`.  Every initial row equation is retained by both, so `Q V - P V` is supported on the initial
columns and `o`, vanishes under `H` on the initial rows, and is therefore a multiple of `ḡ`.  The
multiple is the output of `Q V` at `o`.

The flag edits of the compiler (replacing a column by column zero, adding a row and column zero,
replacing one column by zero at the reflected end) all have this shape.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

namespace Contact

variable {ι I C K : Type*} [DecidableEq ι] [Fintype ι] [CommRing K] [Fintype I] [Fintype C]
  [DecidableEq I] [DecidableEq C]

/-- Coordinate selection of a flag list. -/
private def sel (e : I ↪ ι) : Matrix I ι K := (1 : Matrix ι ι K).submatrix e id

private theorem sel_mulVec (e : I ↪ ι) (v : ι → K) : sel (K := K) e *ᵥ v = v ∘ e := by
  funext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (e i)]
  · simp [sel, Matrix.one_apply]
  · intro k _ hk
    simp [sel, Ne.symm hk]
  · simp

private theorem mul_selT {J : Type*} (A : Matrix J ι K) (e : I ↪ ι) :
    A * (sel (K := K) e).transpose = A.submatrix id e := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j)]
  · simp [sel, Matrix.one_apply]
  · intro k _ hk
    simp [sel, Ne.symm hk]
  · simp

private theorem embedded_mulVec (rows : I ↪ ι) (cols : C ↪ ι) (B : Matrix C I K) (V : ι → K) :
    embeddedNegativeInverse rows cols B *ᵥ V =
      -((sel (K := K) cols).transpose *ᵥ (B *ᵥ (V ∘ rows))) := by
  unfold embeddedNegativeInverse
  change (-((sel (K := K) cols).transpose * B * sel (K := K) rows)) *ᵥ V = _
  rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← sel_mulVec]

/-- The output of an embedded inverse vanishes off its retained columns. -/
theorem embedded_apply_eq_zero (rows : I ↪ ι) (cols : C ↪ ι) (B : Matrix C I K) (V : ι → K)
    {i : ι} (hi : i ∉ Set.range cols) : (embeddedNegativeInverse rows cols B *ᵥ V) i = 0 := by
  rw [embedded_mulVec, Pi.neg_apply, neg_eq_zero]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sel, Matrix.submatrix_apply,
    id_eq, Matrix.one_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  have : cols c ≠ i := fun h => hi ⟨c, h⟩
  simp [this]

/-- The raw equations on a retained row are met by the embedded inverse: `H P V = -V` there. -/
theorem embedded_rows_apply (rows : I ↪ ι) (cols : C ↪ ι) (H : Matrix ι ι K) (B : Matrix C I K)
    (hAB : H.submatrix rows cols * B = 1) (V : ι → K) (k : I) :
    (H *ᵥ (embeddedNegativeInverse rows cols B *ᵥ V)) (rows k) = -V (rows k) := by
  rw [embedded_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
  have h1 : H * (sel (K := K) cols).transpose = H.submatrix id cols := mul_selT H cols
  rw [h1]
  have h2 : ((H.submatrix id cols *ᵥ (B *ᵥ (V ∘ rows)))) (rows k) =
      (H.submatrix rows cols *ᵥ (B *ᵥ (V ∘ rows))) k := rfl
  rw [Pi.neg_apply, h2, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  rfl

/-- **`a12low:contact`.** The embedded inverse of an edited window differs from the initial one by a
multiple of the initial coframe, whose coefficient is a linear functional of the input. -/
theorem contact_functional {J D : Type*} [Fintype J] [Fintype D] [DecidableEq J]
    [DecidableEq D]
    (H : Matrix ι ι K) (o : ι) (rows : I ↪ ι) (cols : C ↪ ι) (rows' : J ↪ ι) (cols' : D ↪ ι)
    (B : Matrix C I K) (B' : Matrix D J K) (hAB : H.submatrix rows cols * B = 1)
    (hBA : B * H.submatrix rows cols = 1) (hAB' : H.submatrix rows' cols' * B' = 1)
    (ho : o ∉ Set.range cols) (hrows : Set.range rows ⊆ Set.range rows')
    (hcols : Set.range cols' ⊆ insert o (Set.range cols)) :
    ∃ lam : (ι → K) →ₗ[K] K, ∀ V,
      embeddedNegativeInverse rows' cols' B' *ᵥ V =
        embeddedNegativeInverse rows cols B *ᵥ V -
          lam V • creationColumn (embeddedNegativeInverse rows cols B) H (Pi.single o 1) := by
  set P := embeddedNegativeInverse rows cols B with hPdef
  set Q := embeddedNegativeInverse rows' cols' B' with hQdef
  set g := creationColumn P H (Pi.single o 1 : ι → K) with hg
  refine ⟨-((LinearMap.proj o : (ι → K) →ₗ[K] K).comp (Matrix.toLin' Q)), fun V => ?_⟩
  have hlam : (-((LinearMap.proj o : (ι → K) →ₗ[K] K).comp (Matrix.toLin' Q))) V =
      -((Q *ᵥ V) o) := rfl
  rw [hlam, neg_smul, sub_neg_eq_add]
  have hPo : (P *ᵥ V) o = 0 := embedded_apply_eq_zero rows cols B V ho
  have hgo : g o = 1 := by
    rw [hg, creationColumn, Pi.add_apply]
    have : (P *ᵥ (H *ᵥ (Pi.single o 1 : ι → K))) o = 0 :=
      embedded_apply_eq_zero rows cols B _ ho
    rw [this]; simp
  have hgoff : ∀ i, i ∉ Set.range cols → i ≠ o → g i = 0 := by
    intro i hi hio
    rw [hg, creationColumn, Pi.add_apply, embedded_apply_eq_zero rows cols B _ hi]
    simp [hio]
  -- the difference is supported on the initial columns and kills the initial rows
  set d : ι → K := Q *ᵥ V - P *ᵥ V - (Q *ᵥ V) o • g with hd
  have hdo : d o = 0 := by
    simp [hd, hgo, hPo]
  have hdsupp : ∀ i, i ∉ Set.range cols → d i = 0 := by
    intro i hi
    by_cases hio : i = o
    · subst hio; exact hdo
    · have hQi : (Q *ᵥ V) i = 0 := by
        refine embedded_apply_eq_zero rows' cols' B' V fun h => ?_
        rcases hcols h with h | h
        · exact hio h
        · exact hi h
      have hPi : (P *ᵥ V) i = 0 := embedded_apply_eq_zero rows cols B V hi
      simp [hd, hQi, hPi, hgoff i hi hio]
  have hdrows : ∀ k : I, (H *ᵥ d) (rows k) = 0 := by
    intro k
    obtain ⟨j, hj⟩ := hrows ⟨k, rfl⟩
    have e1 : (H *ᵥ (Q *ᵥ V)) (rows k) = -V (rows k) := by
      rw [← hj]; rw [hj]
      have := embedded_rows_apply rows' cols' H B' hAB' V j
      rw [hj] at this; exact this
    have e2 : (H *ᵥ (P *ᵥ V)) (rows k) = -V (rows k) := embedded_rows_apply rows cols H B hAB V k
    have e3 : (H *ᵥ g) (rows k) = 0 := by
      have := creation_column_on_retained_rows rows cols H B (Pi.single o 1) hAB
      exact congrFun this k
    simp only [hd, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, e1, e2, e3]
    simp
  -- injectivity of the initial window
  have hdzero : d = 0 := by
    have hrestr : H.submatrix rows cols *ᵥ (d ∘ cols) = 0 := by
      funext k
      have h := hdrows k
      rw [Matrix.mulVec, dotProduct] at h
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← h]
      refine Fintype.sum_of_injective cols cols.injective
        (fun c => H.submatrix rows cols k c * (d ∘ cols) c) (fun i => H (rows k) i * d i) ?_ ?_
      · intro i hi; rw [hdsupp i hi, mul_zero]
      · intro c; rfl
    have hdc : d ∘ cols = 0 := by
      have := congrArg (fun x => B *ᵥ x) hrestr
      simpa [Matrix.mulVec_mulVec, hBA] using this
    funext i
    by_cases hi : i ∈ Set.range cols
    · obtain ⟨c, rfl⟩ := hi
      exact congrFun hdc c
    · exact hdsupp i hi
  have : Q *ᵥ V - P *ᵥ V - (Q *ᵥ V) o • g = 0 := hdzero
  rw [sub_sub, sub_eq_zero] at this
  exact this

end Contact

end SkewRestorationBash
