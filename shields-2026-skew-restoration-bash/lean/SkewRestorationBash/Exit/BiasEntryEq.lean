/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastCapEdgeHcc
import SkewRestorationBash.Exit.CapGradientForm
import SkewRestorationBash.Exit.ProperDetFactor
import SkewRestorationBash.Exit.EntryEqOfRegular

/-!
# The first-row corner difference equals the cap log-gradient, from regularity at every prime

For two reads of the same length and a first marked band at the offset `p` whose raw first row
vanishes above `d`, the corner difference of the two bands at `(0, d)` is the difference of two raw
entries, each a numerator over the proper determinant of its read.  The cap log-gradient of the two
actual caps at `d` is a numerator over the product of the two cap determinants.  Both denominators
are products of selected primes, and both numerators are weighted homogeneous with weight below
that of the denominator.  If the difference of the two quantities is regular at every selected
prime, it vanishes (`entry_eq_of_regular_at_components`).

Sorry-free.
-/

open scoped Matrix
open MvPolynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

section Weights

/-- A weighted Jacobi--Trudi determinant of negative total weight is zero. -/
theorem det_hh_zero_of_neg {r : ℕ} (a b : Fin r → ℤ) (hneg : ∑ i, a i - ∑ i, b i < 0) :
    (Matrix.of fun i j : Fin r => hh (a i - b j)).det = 0 := by
  classical
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hsum : ∑ k, (a (σ k) - b k) < 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ a]
    exact hneg
  obtain ⟨k, -, hlt⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
    (f := fun k => a (σ k) - b k) (g := fun _ => (0 : ℤ)) (by simpa using hsum)
  rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hh_of_neg hlt]), smul_zero]

/-- **The proper determinant of a read is weighted homogeneous of its weight.** -/
theorem properJT_det_weighted {N : ℕ} (R : NoTailRead N) :
    ∃ m : ℕ, (m : ℤ) = properWeight R ∧ IsWeightedHomogeneous rawWeight (properJT R).det m := by
  by_cases h : 0 ≤ properWeight R
  · refine ⟨(properWeight R).toNat, Int.toNat_of_nonneg h, ?_⟩
    exact det_hh_weighted (fun i => wholeProperRowFlags (cellProfile R.diagram).2 i)
      (fun i => wholeProperColFlags (cellProfile R.diagram).2 i) _ (Int.toNat_of_nonneg h)
  · push Not at h
    exfalso
    have h0 : (properJT R).det = 0 :=
      det_hh_zero_of_neg (fun i => wholeProperRowFlags (cellProfile R.diagram).2 i)
        (fun i => wholeProperColFlags (cellProfile R.diagram).2 i) h
    obtain ⟨-, -, -, -, -, hne⟩ := properDet_factor R
    exact hne h0

end Weights

section Band

/-- **The first-row corner of a band is a numerator over the proper determinant.** -/
theorem band_entry_form {N w p d : ℕ} (R : NoTailRead N) (hfit : p + (w + 1) ≤ N + 1)
    (c₀ : HasPhysicalSquareCutBefore R.diagram p)
    (c₁ : HasPhysicalSquareCutBefore R.diagram (p + (w + 1))) (hd : d < w + 1)
    (hrow : ∀ b : Fin (w + 1), d < b.val → noTailWindow R p (w + 1) 0 b = 0) :
    ∃ (Num : Lambda) (m : ℕ), IsWeightedHomogeneous rawWeight (properJT R).det m ∧
      IsWeightedHomogeneous rawWeight Num (m - d) ∧ (Num ≠ 0 → d ≤ m) ∧
      noTailWindow R p (w + 1) 0 ⟨d, hd⟩ =
        positiveRawEmbedding (originalMap Num / originalMap (properJT R).det) := by
  obtain ⟨m, hm, hmw⟩ := properJT_det_weighted R
  obtain ⟨Num, hNum, hw, hz⟩ := private_raw_entry_form R (strideWindow hfit 0)
    (strideWindow hfit ⟨d, hd⟩)
  have hoff : (((strideWindow hfit ⟨d, hd⟩ : Fin (N + 1)) : ℕ) : ℤ) -
      (((strideWindow hfit 0 : Fin (N + 1)) : ℕ) : ℤ) = d := by
    change ((p + d : ℕ) : ℤ) - ((p + 0 : ℕ) : ℤ) = d
    push_cast; ring
  rw [hoff] at hw hz
  refine ⟨Num, m, hmw, ?_, ?_, ?_⟩
  · by_cases hdm : d ≤ m
    · exact hw (m - d) (by rw [← hm]; omega)
    · rw [hz (by rw [← hm]; omega)]
      exact isWeightedHomogeneous_zero _ _ _
  · intro hne
    by_contra hdm
    exact hne (hz (by rw [← hm]; omega))
  · rw [band_first_row_entry_eq_raw R hfit c₀ c₁ hd hrow, hNum]

end Band

section Forms

/-- A product of a numerator of weight `m - d` (nonzero only when `d ≤ m`) with a polynomial of
weight `k` has weight `m + k - d`. -/
theorem form_mul_weighted {N D : Lambda} {m k d : ℕ} (hN : IsWeightedHomogeneous rawWeight N (m - d))
    (hnz : N ≠ 0 → d ≤ m) (hD : IsWeightedHomogeneous rawWeight D k) :
    IsWeightedHomogeneous rawWeight (N * D) (m + k - d) := by
  by_cases h0 : N = 0
  · rw [h0, zero_mul]; exact isWeightedHomogeneous_zero _ _ _
  · have := hN.mul hD
    have e : m - d + k = m + k - d := by have := hnz h0; omega
    rwa [e] at this

/-- **The difference of two band corners is a numerator over the product of the two proper
determinants.** -/
theorem band_diff_form {N w p d : ℕ} (R₁ R₂ : NoTailRead N) (hfit : p + (w + 1) ≤ N + 1)
    (c₀₁ : HasPhysicalSquareCutBefore R₁.diagram p)
    (c₁₁ : HasPhysicalSquareCutBefore R₁.diagram (p + (w + 1)))
    (c₀₂ : HasPhysicalSquareCutBefore R₂.diagram p)
    (c₁₂ : HasPhysicalSquareCutBefore R₂.diagram (p + (w + 1))) (hd : d < w + 1)
    (hrow₁ : ∀ b : Fin (w + 1), d < b.val → noTailWindow R₁ p (w + 1) 0 b = 0)
    (hrow₂ : ∀ b : Fin (w + 1), d < b.val → noTailWindow R₂ p (w + 1) 0 b = 0) :
    ∃ (Num : Lambda) (m : ℕ) (comps : Finset (Diagram ⊕ Diagram)) (q : Diagram ⊕ Diagram → Lambda),
      (∀ C ∈ comps, Prime (q C)) ∧ (properJT R₁).det * (properJT R₂).det = ∏ C ∈ comps, q C ∧
      (∀ C ∈ comps, ∃ (E : CornerGluing.Diagram) (hE : CornerGluing.IsConnectedSkew E)
        (_ : SelectedCoordinate E hE), CornerGluing.cellSchur E hE.1 = q C) ∧
      IsWeightedHomogeneous rawWeight ((properJT R₁).det * (properJT R₂).det) m ∧
      IsWeightedHomogeneous rawWeight Num (m - d) ∧ (Num ≠ 0 → d ≤ m) ∧
      (noTailWindow R₁ p (w + 1) - noTailWindow R₂ p (w + 1)) 0 ⟨d, hd⟩ =
        positiveRawEmbedding (originalMap Num /
          originalMap ((properJT R₁).det * (properJT R₂).det)) := by
  classical
  obtain ⟨N₁, m₁, h1D, h1N, h1z, h1e⟩ := band_entry_form R₁ hfit c₀₁ c₁₁ hd hrow₁
  obtain ⟨N₂, m₂, h2D, h2N, h2z, h2e⟩ := band_entry_form R₂ hfit c₀₂ c₁₂ hd hrow₂
  obtain ⟨cs₁, p₁, hdet₁, hp₁, hsel₁, hne₁⟩ := properDet_factor R₁
  obtain ⟨cs₂, p₂, hdet₂, hp₂, hsel₂, hne₂⟩ := properDet_factor R₂
  refine ⟨N₁ * (properJT R₂).det - N₂ * (properJT R₁).det, m₁ + m₂, cs₁.disjSum cs₂,
    Sum.elim p₁ p₂, ?_, ?_, ?_, h1D.mul h2D, ?_, ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_disjSum.mp hC with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact hp₁ a ha
    · exact hp₂ b hb
  · rw [Finset.prod_disjSum, hdet₁, hdet₂]; rfl
  · intro C hC
    rcases Finset.mem_disjSum.mp hC with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact hsel₁ a ha
    · exact hsel₂ b hb
  · have a1 := form_mul_weighted h1N h1z h2D
    have a2 := form_mul_weighted h2N h2z h1D
    rw [add_comm m₂ m₁] at a2
    exact a1.sub a2
  · intro hne
    by_contra hlt
    push Not at hlt
    apply hne
    have z1 : N₁ = 0 := by
      by_contra h; have := h1z h; omega
    have z2 : N₂ = 0 := by
      by_contra h; have := h2z h; omega
    rw [z1, z2]; ring
  · simp only [Matrix.sub_apply]
    rw [h1e, h2e, ← map_sub]
    have e1 : originalMap (properJT R₁).det ≠ 0 :=
      (map_ne_zero_iff _ originalMap_injective).2 hne₁
    have e2 : originalMap (properJT R₂).det ≠ 0 :=
      (map_ne_zero_iff _ originalMap_injective).2 hne₂
    congr 1
    simp only [map_sub, map_mul]
    field_simp

end Forms

section Assembly

/-- **The first-row corner difference of two bands is the cap log-gradient at `d`, from regularity
of their difference at every selected prime.** -/
theorem band_diff_eq_cap_gradient {N w p d : ℕ} (R₁ R₂ : NoTailRead N)
    (hfit : p + (w + 1) ≤ N + 1)
    (c₀₁ : HasPhysicalSquareCutBefore R₁.diagram p)
    (c₁₁ : HasPhysicalSquareCutBefore R₁.diagram (p + (w + 1)))
    (c₀₂ : HasPhysicalSquareCutBefore R₂.diagram p)
    (c₁₂ : HasPhysicalSquareCutBefore R₂.diagram (p + (w + 1))) (hd : d < w + 1) (hd0 : 0 < d)
    (hrow₁ : ∀ b : Fin (w + 1), d < b.val → noTailWindow R₁ p (w + 1) 0 b = 0)
    (hrow₂ : ∀ b : Fin (w + 1), d < b.val → noTailWindow R₂ p (w + 1) 0 b = 0)
    (hw₁ : HasPhysicalSquareCutBefore R₁.diagram (w + 1))
    (hw₂ : HasPhysicalSquareCutBefore R₂.diagram (w + 1))
    (hreg : ∀ (D : CornerGluing.Diagram) (hD : CornerGluing.IsConnectedSkew D)
      (c : SelectedCoordinate D hD), ∃ z, positiveRawEmbedding (c.regularEmbedding z) =
        (noTailWindow R₁ p (w + 1) - noTailWindow R₂ p (w + 1)) 0 ⟨d, hd⟩ -
          capLogGradient (OneTailActualCap.ofCut R₁.diagram w hw₁).physicalBoard
            (OneTailActualCap.ofCut R₂.diagram w hw₂).physicalBoard ⟨d, hd⟩) :
    (noTailWindow R₁ p (w + 1) - noTailWindow R₂ p (w + 1)) 0 ⟨d, hd⟩ =
      capLogGradient (OneTailActualCap.ofCut R₁.diagram w hw₁).physicalBoard
        (OneTailActualCap.ofCut R₂.diagram w hw₂).physicalBoard ⟨d, hd⟩ := by
  classical
  obtain ⟨Nx, m, cx, qx, hqx, hdetx, hselx, hwdx, hwNx, hnzx, hxe⟩ :=
    band_diff_form R₁ R₂ hfit c₀₁ c₁₁ c₀₂ c₁₂ hd hrow₁ hrow₂
  obtain ⟨cg, pg, Ng, Dg, m', hpg, hdetg, hselg, hwdg, hwNg, hnzg, hye⟩ :=
    cap_log_gradient_form hw₁ hw₂ ⟨d, hd⟩ hd0
  have hDx0 : (properJT R₁).det * (properJT R₂).det ≠ 0 := by
    rw [hdetx]
    exact Finset.prod_ne_zero_iff.mpr fun C hC => (hqx C hC).ne_zero
  have hDg0 : Dg ≠ 0 := by
    rw [hdetg]
    exact Finset.prod_ne_zero_iff.mpr fun C hC => (hpg C hC).ne_zero
  have hq : (⟨d, hd⟩ : Fin (w + 1)).val = d := rfl
  rw [hq] at hwNg hnzg
  by_cases hm : m + m' = 0
  · have hNx : Nx = 0 := by
      by_contra h; have := hnzx h; omega
    have hNg : Ng = 0 := by
      by_contra h; have := hnzg h; omega
    rw [hxe, hye, hNx, hNg]
    simp
  · refine entry_eq_of_regular_at_components (κ := (Diagram ⊕ Diagram) ⊕ (ℕ ⊕ ℕ))
      (Nx * Dg) (Ng * ((properJT R₁).det * (properJT R₂).det))
      ((properJT R₁).det * (properJT R₂).det * Dg) (a := m + m' - d) (m := m + m')
      (hwdx.mul hwdg) (form_mul_weighted hwNx hnzx hwdg) ?_ (by omega)
      (cx.disjSum cg) (Sum.elim qx pg) ?_ ?_ ?_ ?_ ?_ (fun C hC D hD c _ => hreg D hD c)
    · have := form_mul_weighted hwNg hnzg hwdx
      rwa [add_comm m' m] at this
    · intro C hC
      rcases Finset.mem_disjSum.mp hC with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · exact hqx a ha
      · exact hpg b hb
    · rw [Finset.prod_disjSum]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← hdetx, ← hdetg]
    · intro C hC
      rcases Finset.mem_disjSum.mp hC with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · exact hselx a ha
      · exact hselg b hb
    · rw [hxe]
      have e1 : originalMap Dg ≠ 0 := (map_ne_zero_iff _ originalMap_injective).2 hDg0
      simp only [map_mul]
      rw [mul_div_mul_right _ _ e1]
    · rw [hye]
      have e1 : originalMap ((properJT R₁).det * (properJT R₂).det) ≠ 0 :=
        (map_ne_zero_iff _ originalMap_injective).2 hDx0
      simp only [map_mul] at e1 ⊢
      rw [show originalMap (properJT R₁).det * originalMap (properJT R₂).det * originalMap Dg =
        originalMap Dg * (originalMap (properJT R₁).det * originalMap (properJT R₂).det) by ring,
        mul_div_mul_right _ _ e1]

end Assembly

end SkewRestorationBash
