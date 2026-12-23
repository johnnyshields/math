-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionCoarseJet.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionCoarseJet.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionCoarseJet.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionJet
import SkewRibbonRecognition.Completion.SourceReductionTagProbe
import SkewRibbonRecognition.Completion.SourceReductionEndRecords
import SkewRibbonRecognition.Completion.SourceReductionPivotPrime

/-!
# The coarse cofactor factors as weight jets

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star` ("All four channels and
the tail observation"): the coarse matrix `𝖳 = (f_{x-y})`, `f_j = G_j / A`, has the cleared form
`𝖳 = A⁻¹ · (G_{x-y})` with `G_j = insG hh …` of pivot weight at most `2 j` and, for a tag letter
`h_{rL_0 + e}`, derivative loss `2 L_0 + 2` (`insG_jet`).  Entry `(a, b)` of the cleared matrix is a
jet of weight `2 xs a - 2 ys b` (`coarseGm_jet`), every cofactor of it a jet of the complementary
weight (`Jet.adjugate`), and `𝖳 = A⁻¹ · coarseGm` over the fraction ring (`natT_eq`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix SkewGluing SkewRibbonRecognition.Comparison

section cofactorJet

variable {w : ℕ+ → ℕ} {D : Derivation ℚ Lambda Lambda} {δ : ℤ}

/-- **The cofactor jet.**  Every cofactor of a matrix whose entry `(a, b)` is a jet of weight
`ρ a - γ b` is a jet of the complementary weight. -/
theorem Jet.adjugate {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n Lambda)
    (ρ γ : n → ℤ) (hM : ∀ a b, Jet w D (ρ a - γ b) δ (M a b)) (i j : n) :
    Jet w D ((∑ a, ρ a - ρ j) - (∑ b, γ b - γ i)) δ (M.adjugate i j) := by
  classical
  rw [Matrix.adjugate_apply]
  have h := Jet.det (w := w) (D := D) (δ := δ) (M.updateRow j (Pi.single i 1))
    (fun a => if a = j then γ i else ρ a) γ (fun a b => by
      by_cases ha : a = j
      · subst ha
        simp only [Matrix.updateRow_self, if_true]
        by_cases hb : b = i
        · subst hb; simp [Jet.one]
        · simp [hb, Jet.zero]
      · simp only [Matrix.updateRow_ne ha, if_neg ha]; exact hM a b)
  have hs : ∑ a, (if a = j then γ i else ρ a) = (∑ a, ρ a - ρ j) + γ i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ ρ (Finset.mem_univ j)]
    have : ∑ x ∈ Finset.univ.erase j, (if x = j then γ i else ρ x) =
        ∑ x ∈ Finset.univ.erase j, ρ x :=
      Finset.sum_congr rfl fun x hx => if_neg (Finset.ne_of_mem_erase hx)
    rw [this]; simp; ring
  rw [hs] at h
  have e : ((∑ a, ρ a - ρ j) - (∑ b, γ b - γ i)) = (∑ a, ρ a - ρ j) + γ i - ∑ b, γ b := by ring
  rw [e]; exact h

end cofactorJet

section coarse

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm)
  {s t : ℤ} (hs0 : 0 ≤ s) (hs : s ≤ v) (hsp : s ∉ Bp) (ht0 : 0 ≤ t) (ht : t ≤ v) (htp : t ∉ Cp)

include d hs0 hs hsp ht0 ht htp

/-- **`G_k` is a jet** of weight `2 k` and tag loss `2 L_0 + 2`. -/
theorem insG_jet (k : ℕ) {L0 e : ℤ} (hL : 0 < L0) (he1 : v < e) (n : ℕ+)
    (hn : (n : ℤ) = r * L0 + e) :
    Jet (pivW r v) (dh n) (2 * k) (2 * L0 + 2) (insG hh r Bp Bm Cp Cm s t k) :=
  ⟨insG_zdeg d hs0 hs ht0 ht hsp htp k, by
    have := insG_dh_tag_zdeg d hs0 hs hsp ht0 ht htp k hL he1 n hn
    have e : (2 * (k : ℤ) - (2 * L0 + 2)) = 2 * k - 2 * L0 - 2 := by ring
    rw [e]; exact this⟩

end coarse

section coarseMatrix

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The cleared coarse matrix `(G_{x-y})`, zero where `x < y`. -/
noncomputable def coarseGm (r : ℤ) (Bp Bm Cp Cm : Finset ℤ) (s t : ℤ) (xs ys : m → ℕ) :
    Matrix m m Lambda :=
  Matrix.of fun a b => if ys b ≤ xs a then insG hh r Bp Bm Cp Cm s t (xs a - ys b) else 0

theorem insG_hΛ_eq (r : ℤ) (Bp Bm Cp Cm : Finset ℤ) (s t : ℤ) (k : ℕ) :
    insG hΛ r Bp Bm Cp Cm s t k = algebraMap Lambda (FractionRing Lambda)
      (insG hh r Bp Bm Cp Cm s t k) := by
  unfold insG insDet
  exact jtDet_hΛ_eq _ _

/-- **The coarse matrix is `A⁻¹` times the cleared one.** -/
theorem natT_eq (r : ℤ) (Bp Bm Cp Cm : Finset ℤ) (s t : ℤ) (xs ys : m → ℕ) :
    natT hΛ r Bp Bm Cp Cm xs ys s t =
      (algebraMap Lambda (FractionRing Lambda) (insG hh r Bp Bm Cp Cm s t 0))⁻¹ •
        (coarseGm r Bp Bm Cp Cm s t xs ys).map (algebraMap Lambda (FractionRing Lambda)) := by
  ext a b
  simp only [natT, insF, coarseGm, Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul]
  by_cases h : ys b ≤ xs a
  · have h1 : ¬ ((xs a : ℤ) - ys b < 0) := by omega
    have h2 : ((xs a : ℤ) - ys b).toNat = xs a - ys b := by omega
    rw [if_neg h1, if_pos h, h2, insG_hΛ_eq, insG_hΛ_eq]
    rw [div_eq_inv_mul]
  · have h1 : ((xs a : ℤ) - ys b < 0) := by omega
    rw [if_pos h1, if_neg h]; simp

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm)
  {s t : ℤ} (hs0 : 0 ≤ s) (hs : s ≤ v) (hsp : s ∉ Bp) (ht0 : 0 ≤ t) (ht : t ≤ v) (htp : t ∉ Cp)
  (xs ys : m → ℕ)

include d hs0 hs hsp ht0 ht htp

/-- **Entry `(a, b)` of the cleared coarse matrix is a jet** of weight `2 xs a - 2 ys b`. -/
theorem coarseGm_jet {L0 e : ℤ} (hL : 0 < L0) (he1 : v < e) (n : ℕ+)
    (hn : (n : ℤ) = r * L0 + e) (a b : m) :
    Jet (pivW r v) (dh n) (2 * (xs a : ℤ) - 2 * (ys b : ℤ)) (2 * L0 + 2)
      (coarseGm r Bp Bm Cp Cm s t xs ys a b) := by
  unfold coarseGm
  simp only [Matrix.of_apply]
  split_ifs with h
  · have := insG_jet d hs0 hs hsp ht0 ht htp (xs a - ys b) hL he1 n hn
    have e1 : ((2 * ((xs a - ys b : ℕ) : ℤ))) = 2 * (xs a : ℤ) - 2 * (ys b : ℤ) := by
      push_cast [Nat.cast_sub h]; ring
    rwa [e1] at this
  · exact Jet.zero _ _

end coarseMatrix

end SkewRibbonRecognition
