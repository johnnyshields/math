/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PrefixSquare
import SkewRestorationBash.Exit.CellsSubfieldInverse
import SkewRibbonPeriod.Aligned.Conormal.CapCut

/-!
# The coordinate ceiling of an initial coframe (`hi:coordinate-ceiling`)

For an actual weak forest all of whose components have span at most `ℓ`, the coefficient of its
initial coframe at the column position `q` lies in `ℚ(h_1, …, h_{q+ℓ})`; if every row of the
forest lies below `a`, it lies in `ℚ(h_1, …, h_{min(a-1, q+ℓ)})`.

The coframe is the complete solve `weakCapPhysicalCoframe`.  Its coefficient at the column `j` is
a coordinate of `A⁻¹ b` with `A_{ij} = h_{X_i - Y_j}`.  The block containing `j` has its top at
`s`, and the rows from `s` on meet no column before `s`, so the solve restricts to the square
system on the indices `≥ s`, whose entries have raw index at most `X_s ≤ Y_j + ℓ`.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open SkewCoframeRigidity.CapRecognition (WeakCap)
open SkewCoframeRigidity.Coframe (letterOf)
open SkewAreaInduction (PhysicalCoframeField physicalCoframeLetters)
open SkewRibbonPeriod (IsBlock exists_block)

/-- A solution coordinate of a system whose rows on `p` meet only the columns on `p` lies in a
subfield that contains the entries and the right side on `p`. -/
theorem solve_block_mem {K : Type*} [Field K] (F : Subfield K) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) (p : Fin n → Prop)
    (hz : ∀ i, p i → ∀ j, ¬ p j → A i j = 0)
    (hA : ∀ i, p i → ∀ j, p j → A i j ∈ F) (hb : ∀ i, p i → b i ∈ F) :
    ∀ j, p j → (A⁻¹ *ᵥ b) j ∈ F := by
  classical
  by_cases hdet : A.det = 0
  · intro j _
    have hnu : ¬ IsUnit A.det := by rw [hdet]; exact not_isUnit_zero
    rw [Matrix.nonsing_inv_apply_not_isUnit A hnu]
    simp
  set u := A⁻¹ *ᵥ b with hu
  have hAu : A *ᵥ u = b := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  set B := A.toSquareBlockProp p with hB
  have hBdet : B.det ≠ 0 := by
    intro h0
    apply hdet
    rw [Matrix.twoBlockTriangular_det' A p hz, ← hB, h0, zero_mul]
  have hBu : B *ᵥ (fun j : {a // p a} => u j.1) = fun i : {a // p a} => b i.1 := by
    funext i
    have hrow := congrFun hAu i.1
    have hsplit : ∑ j, A i.1 j * u j = ∑ j : {a // p a}, A i.1 j.1 * u j.1 := by
      rw [← Finset.sum_subtype (Finset.univ.filter p) (fun j => by simp)
        (fun j => A i.1 j * u j), Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · rfl
      · rw [hz i.1 i.2 j hj, zero_mul]
    simp only [Matrix.mulVec, dotProduct] at hrow
    simp only [Matrix.mulVec, dotProduct, hB, Matrix.toSquareBlockProp, Matrix.toBlock_apply]
    rw [← hsplit]
    exact hrow
  have hBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hBdet)
  have hBF : ∀ i j, B i j ∈ F := fun i j => hA i.1 i.2 j.1 j.2
  have hsol : (fun j : {a // p a} => u j.1) = B⁻¹ *ᵥ (fun i : {a // p a} => b i.1) := by
    rw [← hBu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hBdet),
      Matrix.one_mulVec]
  intro j hj
  have := congrFun hsol ⟨j, hj⟩
  change u j = _ at this
  rw [this]
  simp only [Matrix.mulVec, dotProduct]
  exact F.sum_mem fun i _ => F.mul_mem (inverse_entries_mem_subfield F B _ hBF hBinv _ _)
    (hb i.1 i.2)

/-- The field `ℚ(h_1, …, h_N)` of the physical letters of index at most `N` (the unit `h_0 = 1`
lies in every subfield). -/
noncomputable def physicalLetterField (N : ℕ) : Subfield PhysicalCoframeField :=
  Subfield.closure (physicalCoframeLetters '' {k | k ≤ N})

theorem letterOf_mem_physicalLetterField {N : ℕ} {z : ℤ} (hz : z ≤ N) :
    letterOf physicalCoframeLetters z ∈ physicalLetterField N := by
  unfold letterOf
  split_ifs with h
  · exact (physicalLetterField N).zero_mem
  · exact Subfield.subset_closure ⟨z.toNat, show z.toNat ≤ N by omega, rfl⟩

/-- The solve coordinate of column `j` lies in `ℚ(h_1, …, h_N)` once the top row of its block is
at most `N`. -/
theorem coframe_coord_mem {r : ℕ} (B : WeakCap r) (j : Fin r) (N : ℕ)
    (hN : ∀ s e, IsBlock B.X B.Y s e → (s : ℕ) ≤ j → (j : ℕ) ≤ e → B.X s ≤ N) :
    (-(((fun i k => letterOf physicalCoframeLetters (B.X i - B.Y k) :
          Matrix (Fin r) (Fin r) PhysicalCoframeField)⁻¹ *ᵥ
        fun i => letterOf physicalCoframeLetters (B.X i)) j)) ∈ physicalLetterField N := by
  obtain ⟨s, e, hb, hsj, hje⟩ := exists_block B.X B.Y B.X_anti B.Y_anti j
  have hs := hN s e hb hsj hje
  have hXle : ∀ i : Fin r, (s : ℕ) ≤ i → B.X i ≤ N := fun i hi =>
    (B.X_anti.antitone (show s ≤ i from hi)).trans hs
  refine (physicalLetterField N).neg_mem ?_
  refine solve_block_mem (physicalLetterField N) _ _ (fun i => (s : ℕ) ≤ i) ?_ ?_ ?_ j hsj
  · intro i hi k hk
    have := hb.top i k (lt_of_not_ge hk) hi
    have hneg : B.X i - B.Y k < 0 := by omega
    simp [letterOf, hneg]
  · intro i hi k _
    exact letterOf_mem_physicalLetterField (by have := B.Y_pos k; have := hXle i hi; omega)
  · intro i hi
    exact letterOf_mem_physicalLetterField (hXle i hi)

/-- **The coordinate ceiling** (`hi:coordinate-ceiling`).  If every component of the weak forest
has span at most `ℓ`, the coefficient of its initial coframe at the position `q` lies in
`ℚ(h_1, …, h_{q+ℓ})`.  A forest of units only is the case `ℓ = 0`. -/
theorem coordinate_ceiling {r : ℕ} (B : WeakCap r) (ℓ : ℕ)
    (hspan : ∀ s e, IsBlock B.X B.Y s e → B.X s - B.Y e ≤ ℓ) (q : ℕ) :
    (weakCapPhysicalCoframe B).coeff q ∈ physicalLetterField (q + ℓ) := by
  unfold weakCapPhysicalCoframe
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  refine (physicalLetterField (q + ℓ)).add_mem ?_ (Subfield.sum_mem _ fun j _ => ?_)
  · split_ifs
    · exact (physicalLetterField _).one_mem
    · exact (physicalLetterField _).zero_mem
  · split_ifs with h
    · rw [mul_one]
      refine coframe_coord_mem B j (q + ℓ) fun s e hb hsj hje => ?_
      have h1 := hspan s e hb
      have h2 := B.Y_anti.antitone (show j ≤ e from hje)
      have h3 := B.Y_pos j
      omega
    · rw [mul_zero]; exact (physicalLetterField _).zero_mem

/-- **The coordinate ceiling below an endpoint.**  If the forest lies strictly before `a`, the
ceiling is `min (a - 1) (q + ℓ)`. -/
theorem coordinate_ceiling_before {r : ℕ} (B : WeakCap r) (ℓ a : ℕ)
    (hspan : ∀ s e, IsBlock B.X B.Y s e → B.X s - B.Y e ≤ ℓ) (hlt : ∀ i, B.X i < a) (q : ℕ) :
    (weakCapPhysicalCoframe B).coeff q ∈ physicalLetterField (min (a - 1) (q + ℓ)) := by
  unfold weakCapPhysicalCoframe
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  refine (physicalLetterField _).add_mem ?_ (Subfield.sum_mem _ fun j _ => ?_)
  · split_ifs
    · exact (physicalLetterField _).one_mem
    · exact (physicalLetterField _).zero_mem
  · split_ifs with h
    · rw [mul_one]
      refine coframe_coord_mem B j (min (a - 1) (q + ℓ)) fun s e hb hsj hje => ?_
      have h1 := hspan s e hb
      have h2 := B.Y_anti.antitone (show j ≤ e from hje)
      have h3 := B.Y_pos j
      have h4 := hlt s
      omega
    · rw [mul_zero]; exact (physicalLetterField _).zero_mem

end SkewRestorationBash
