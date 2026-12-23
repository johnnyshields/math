/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsD0Facts
import SkewRestorationBash.Exit.CellsBoardCut
import SkewRestorationBash.Exit.TerminalBlockInverse
import SkewRestorationBash.Exit.CellsRunOffsets

/-!
# Block lower triangularity at a strict cut of a window board

A weak board whose rows and columns have equal prefix counts below `s` has a physical inverse with no
entry from an output below `s` to an input at or above `s`.  In any lower triangular Toeplitz gauge
the normalized inverse has the same block structure: no entry in a row below `s` and a column at or
above `s`.  The difference of two such normalized windows, and the energy of a run of them, is
therefore block lower triangular at `s`, which is what restricting to the terminal diagonal block
`[s, w]` needs (`diag_block_mul`).
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

section Block

variable {w : ℕ}

/-- The normalized inverse in a lower triangular gauge keeps the zero block of the inverse. -/
theorem normalized_block_lower (g : (PowerSeries CohField)ˣ)
    (P : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (s : ℕ)
    (hP : ∀ b c : Fin (w + 1), b.val < s → s ≤ c.val → P b c = 0)
    (a u : Fin (w + 1)) (ha : a.val < s) (hu : s ≤ u.val) :
    normalizedInverse (capSeriesGauge w g) P a u = 0 := by
  unfold normalizedInverse
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : a < b
  · rw [gauge_inv_upper_zero g a b hb]; ring
  · have hb' : b.val < s := lt_of_le_of_lt (not_lt.mp hb) ha
    by_cases hc : c < u
    · rw [gauge_upper_zero g c u hc]; ring
    · have hc' : s ≤ c.val := le_trans hu (not_lt.mp hc)
      rw [hP b c hb' hc']; ring

/-- A square weak board with equal prefix counts below `s` has block lower triangular
normalized inverse. -/
theorem gapBoard_normalized_block_lower (Z : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (g : (PowerSeries CohField)ˣ) (s : ℕ)
    (hp : (Z.rows.filter (fun i => i.val < s)).card = (Z.cols.filter (fun i => i.val < s)).card)
    (a u : Fin (w + 1)) (ha : a.val < s) (hu : s ≤ u.val) :
    normalizedInverse (capSeriesGauge w g) Z.physicalInverse a u = 0 := by
  obtain ⟨e, he⟩ := gapBoard_cut_of_prefix_counts Z (gapBoard_card_eq Z) hp
  exact normalized_block_lower g _ s (fun b c hb hc => gapBoard_cut_inverse_zero Z e he b c hb hc) a u ha hu

/-- **The difference of two block-cut windows is block lower triangular.** -/
theorem diff_block_lower (Z₁ Z₂ : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (g₁ g₂ : (PowerSeries CohField)ˣ) (s : ℕ)
    (h₁ : (Z₁.rows.filter (fun i => i.val < s)).card = (Z₁.cols.filter (fun i => i.val < s)).card)
    (h₂ : (Z₂.rows.filter (fun i => i.val < s)).card = (Z₂.cols.filter (fun i => i.val < s)).card)
    (a u : Fin (w + 1)) (ha : a.val < s) (hu : s ≤ u.val) :
    (normalizedInverse (capSeriesGauge w g₁) Z₁.physicalInverse -
      normalizedInverse (capSeriesGauge w g₂) Z₂.physicalInverse) a u = 0 := by
  rw [Matrix.sub_apply, gapBoard_normalized_block_lower Z₁ g₁ s h₁ a u ha hu,
    gapBoard_normalized_block_lower Z₂ g₂ s h₂ a u ha hu, sub_zero]

/-- The restriction to the coordinates `s, ..., s + L` of a matrix on `{0, ..., w}`, `s + L = w`. -/
def termBlk {L s : ℕ} (hs : s + L = w) (A : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    Matrix (Fin (L + 1)) (Fin (L + 1)) CohField :=
  Matrix.of fun a b => A ⟨s + a.val, by omega⟩ ⟨s + b.val, by omega⟩

theorem termBlk_mul {L s : ℕ} (hs : s + L = w) (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hB : ∀ a u : Fin (w + 1), a.val < s → s ≤ u.val → B a u = 0) :
    termBlk hs (A * B) = termBlk hs A * termBlk hs B := by
  ext a b
  simp only [termBlk, Matrix.of_apply, Matrix.mul_apply]
  let f : Fin (L + 1) → Fin (w + 1) := fun k => ⟨s + k.val, by omega⟩
  have hf : Function.Injective f := fun x y h => Fin.ext (by
    have := congrArg Fin.val h; simp only [f] at this; omega)
  symm
  rw [← Finset.sum_image (f := fun k => A ⟨s + a.val, by omega⟩ k * B k ⟨s + b.val, by omega⟩)
    (g := f) (fun x _ y _ h => hf h)]
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
  have hks : k.val < s := by
    by_contra hcon
    apply hk
    rw [Finset.mem_image]
    exact ⟨⟨k.val - s, by have := k.isLt; omega⟩, Finset.mem_univ _, Fin.ext (by simp only [f]; omega)⟩
  rw [hB k _ hks (by simp), mul_zero]

theorem termBlk_sub {L s : ℕ} (hs : s + L = w) (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    termBlk hs (A - B) = termBlk hs A - termBlk hs B := by
  ext a b; simp [termBlk]

theorem termBlk_sum {L s : ℕ} (hs : s + L = w) {ι : Type*} (S : Finset ι)
    (A : ι → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    termBlk hs (∑ i ∈ S, A i) = ∑ i ∈ S, termBlk hs (A i) := by
  ext a b; simp [termBlk, Matrix.sum_apply]

theorem termBlk_zero {L s : ℕ} (hs : s + L = w) : termBlk hs (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) = 0 := by
  ext a b; simp [termBlk]

/-- The shift `T = T_L - ρ T_w` restricts to the terminal shift on `[w - L, w]` when `L < w`. -/
theorem termBlk_shift {L s : ℕ} (hs : s + L = w) (hLw : L < w) (c : CohField) :
    termBlk hs (ordinaryStrideShift CohField (w + 1) L - c • ordinaryStrideShift CohField (w + 1) w) =
      terminalShift CohField L := by
  ext a b
  have ha := a.isLt
  have hb := b.isLt
  have h2 : ¬ (s + a.val = s + b.val + w) := by omega
  by_cases h : a = Fin.last L ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h
    have h1 : s + (Fin.last L).val = s + (0 : Fin (L + 1)).val + L := by simp
    simp [termBlk, ordinaryStrideShift, terminalShift]
    intro h; omega
  · have h1 : ¬ (s + a.val = s + b.val + L) := by
      intro hh
      apply h
      exact ⟨Fin.ext (by simp only [Fin.val_last]; omega), Fin.ext (by simp only [Fin.val_zero]; omega)⟩
    simp [termBlk, ordinaryStrideShift, terminalShift, h1, h2, h]

/-- **The energy restricted to the terminal block.**  A block lower triangular run (no entry from a row
below `s` to a column at or above `s`) whose full matrix energy with `T = T_L - ρ_L T_w` vanishes has
vanishing energy on the terminal block `[w - L, w]` with the terminal shift `T_L = e_L e_0ᵗ`. -/
theorem terminal_block_energy {L s : ℕ} (hs : s + L = w) (hLw : L < w) (c : CohField)
    (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (r : ℕ)
    (hblk : ∀ j, j ≤ r + 1 → ∀ a u : Fin (w + 1), a.val < s → s ≤ u.val → X j a u = 0)
    (hen : ∑ j ∈ Finset.range (r + 1), X (j + 1) *
      (ordinaryStrideShift CohField (w + 1) L - c • ordinaryStrideShift CohField (w + 1) w) *
      (X (j + 1) - X j) = 0) :
    ∑ j ∈ Finset.range (r + 1), termBlk hs (X (j + 1)) * terminalShift CohField L *
      (termBlk hs (X (j + 1)) - termBlk hs (X j)) = 0 := by
  have hT : ∀ a u : Fin (w + 1), a.val < s → s ≤ u.val →
      (ordinaryStrideShift CohField (w + 1) L - c • ordinaryStrideShift CohField (w + 1) w) a u = 0 := by
    intro a u ha hu
    simp only [Matrix.sub_apply, Matrix.smul_apply, ordinaryStrideShift, Matrix.of_apply, smul_eq_mul]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  have hΔ : ∀ j, j ≤ r → ∀ a u : Fin (w + 1), a.val < s → s ≤ u.val →
      (X (j + 1) - X j) a u = 0 := by
    intro j hj a u ha hu
    rw [Matrix.sub_apply, hblk (j + 1) (by omega) a u ha hu, hblk j (by omega) a u ha hu, sub_zero]
  have h := congrArg (termBlk hs) hen
  rw [termBlk_sum, termBlk_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [termBlk_mul hs _ _ (hΔ j hjr), termBlk_mul hs _ _ hT, termBlk_shift hs hLw c, termBlk_sub]

end Block

end SkewRestorationBash
