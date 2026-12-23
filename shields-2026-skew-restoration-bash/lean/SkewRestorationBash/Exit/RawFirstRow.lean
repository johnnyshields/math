/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailNormalizedColumn
import SkewRestorationBash.Exit.OneTailFirstRowResidue

/-!
# The raw first row of a window vanishes where the normalized first row does

The first row of the normalization `G⁻¹ P G` of a matrix `P` by a lower triangular unit Toeplitz
gauge `G` is `∑_n P_{0,n} G_{n,c}`: a triangular transform of the first row of `P` with unit
diagonal.  So if the normalized first row vanishes above `d`, the first row of `P` vanishes above
`d`.  Applied to a marked band of a reading, this is the vanishing of the raw first row of the
window above the terminal span.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The first row of a normalization by a unit Toeplitz gauge. -/
theorem normalized_first_row_apply {K : Type*} [CommRing K] {n : ℕ} {a : ℕ → K} (ha : a 0 = 1)
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (c : Fin (n + 1)) :
    normalizedInverse (toeplitzGaugeUnit (n + 1) ha) P 0 c =
      ∑ m, P 0 m * (toeplitzGaugeUnit (n + 1) ha : Matrix (Fin (n + 1)) (Fin (n + 1)) K) m c := by
  classical
  set G := toeplitzGaugeUnit (n + 1) ha with hG
  have hlow : ∀ (f : ℕ → K) (i j : Fin (n + 1)), i < j → Shields.toeplitzLower f (n + 1) i j = 0 :=
    fun f i j h => by rw [Shields.toeplitzLower_apply, if_neg (by exact not_le.mpr h)]
  have hGi : (↑(G⁻¹) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0 = 1 := by
    have h := congrFun (congrFun (Units.mul_inv G) 0) 0
    rw [Matrix.mul_apply, Finset.sum_eq_single 0] at h
    · have hd : (↑G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0 = 1 := by
        change Shields.toeplitzLower a (n + 1) 0 0 = 1
        rw [Shields.toeplitzLower_apply, if_pos le_rfl]
        simpa using ha
      rw [hd, one_mul] at h
      simpa using h
    · intro k _ hk
      have hlt : (0 : Fin (n + 1)) < k := Fin.pos_iff_ne_zero.mpr hk
      rw [show (↑G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 k = 0 from hlow a 0 k hlt, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold normalizedInverse
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · rw [hGi, one_mul]
  · intro k _ hk
    have hlt : (0 : Fin (n + 1)) < k := Fin.pos_iff_ne_zero.mpr hk
    rw [show (↑(G⁻¹) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 k = 0 from hlow _ 0 k hlt, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The raw first row of a window vanishes above `d` when the normalized one does.** -/
theorem raw_first_row_zero {N w p d : ℕ} (R : NoTailRead N) (hfit : p + (w + 1) ≤ N + 1)
    (c₀ : HasPhysicalSquareCutBefore R.diagram p)
    (c₁ : HasPhysicalSquareCutBefore R.diagram (p + (w + 1)))
    (hrow : ∀ b : Fin (w + 1), d < b.val → noTailWindow R p (w + 1) 0 b = 0) :
    ∀ b : Fin (w + 1), d < b.val →
      ordinaryPrivateRaw R (strideWindow hfit 0) (strideWindow hfit b) = 0 := by
  classical
  obtain ⟨hg, hwin⟩ := ordinary_private_raw_window R hfit c₀ c₁
  set g := wholeCreationCoefficients (cellProfile R.diagram).2 R.top with hgdef
  set Pm := (ordinaryPrivateRaw R).submatrix (strideWindow hfit) (strideWindow hfit) with hPm
  have hrow' : ∀ b : Fin (w + 1), d < b.val → ∑ m, Pm 0 m *
      (toeplitzGaugeUnit (w + 1) hg : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) m b = 0 := by
    intro b hb
    rw [← normalized_first_row_apply hg Pm b, ← hwin]
    exact hrow b hb
  have key : ∀ k : ℕ, ∀ b : Fin (w + 1), w - b.val = k → d < b.val → Pm 0 b = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro b hbk hb
      have h := hrow' b hb
      rw [Finset.sum_eq_single b] at h
      · have hdiag : (toeplitzGaugeUnit (w + 1) hg : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
            b b = 1 := by
          change Shields.toeplitzLower _ (w + 1) b b = 1
          rw [Shields.toeplitzLower_apply, if_pos le_rfl]
          simpa using hg
        rw [hdiag, mul_one] at h
        exact h
      · intro m _ hm
        rcases lt_or_gt_of_ne hm with hlt | hgt
        · have hz : (toeplitzGaugeUnit (w + 1) hg : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
              m b = 0 := by
            change Shields.toeplitzLower _ (w + 1) m b = 0
            rw [Shields.toeplitzLower_apply, if_neg (by exact not_le.mpr hlt)]
          rw [hz, mul_zero]
        · have hmv : b.val < m.val := hgt
          rw [ih (w - m.val) (by omega) m rfl (by omega), zero_mul]
      · intro h0; exact absurd (Finset.mem_univ _) h0
  intro b hb
  exact key _ b rfl hb

end SkewRestorationBash
