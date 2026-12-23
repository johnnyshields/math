/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.OneOneSplice.ProductFormula
import SkewCoframeRigidity.OneOneSplice.ZeroRange
import SkewCoframeRigidity.FixedCap.TopStep
import SkewCoframeRigidity.FixedCap.CapBuild
import SkewCoframeRigidity.FixedCap.Step

/-!
# The `11`-splice as the prefix of a larger diagram

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Two caps at a literal `11`-splice»
(`sc:11-splice`, `sc:11-numerator-flags`, `sc:11-derivative`), the bookkeeping that lets the
descent of `sc:fixed-cap` be run on the actual diagram `K ⋆ B`: its proper indices are the cap
rows `X_K ∖ {e}` followed by the proper rows of `B`; the lower block of its right coframe is the
right coframe of `B`; a cut after the cap and `q` rows of `B` is a cut of `B` at `q`.

Sorry-free.
-/

namespace SkewCoframeRigidity.OneOneSplice

open SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap Polynomial
open scoped Polynomial Matrix

variable {a k n : ℕ} (K : RightCap a k) {B B' : BetaDiagram (n + 1)}

section Entries

variable (hB : B.row 0 = a)

theorem splice_row_cap (i : Fin (k + n + 1)) (h : i.val < k + 1) :
    (splice K B hB).row i = K.row ⟨i.val, h⟩ := spliceRow_top K B i h

theorem splice_row_B (i : Fin (k + n + 1)) (h : k + 1 ≤ i.val) :
    (splice K B hB).row i = B.row ⟨i.val - k, by omega⟩ := spliceRow_bot K B i (by omega)

theorem splice_col_cap (j : Fin (k + n + 1)) (h : j.val < k) :
    (splice K B hB).col j = K.col ⟨j.val, h⟩ := spliceCol_top K B j h

theorem splice_col_B (j : Fin (k + n + 1)) (h : k ≤ j.val) :
    (splice K B hB).col j = B.col ⟨j.val - k, by omega⟩ := spliceCol_bot K B j (by omega)

end Entries

section Positions

variable (hB : B.row 0 = a) (hBn : IsNorm B)
include hB hBn

/-- The span of the `11`-splice is the terminal of the cap. -/
theorem span_splice : span (splice K B hB) = K.terminal.toNat := by
  rw [span_eq_of_norm _ (splice_norm K hB hBn), splice_row_zero K hB]

/-- The proper rows of `B` inside `K ⋆ B`. -/
theorem rowPos_splice_B (i : Fin n) :
    rowPos (splice K B hB) ⟨k + i.val, by omega⟩ = rowPos B i := by
  have hn : (splice K B hB).col (Fin.last (k + n)) = 0 := splice_norm K hB hBn
  have h0 : B.col (Fin.last n) = 0 := hBn
  unfold rowPos
  rw [hn, h0]
  have : (splice K B hB).row (⟨k + i.val, by omega⟩ : Fin (k + n)).succ = B.row i.succ := by
    change spliceRow K B _ = _
    rw [spliceRow_bot K B _ (by simp only [Fin.val_succ]; omega)]
    congr 1
    ext
    simp only [Fin.val_succ]
    omega
  rw [this]

/-- The proper columns of `B` inside `K ⋆ B`. -/
theorem colPos_splice_B (j : Fin n) :
    colPos (splice K B hB) ⟨k + j.val, by omega⟩ = colPos B j := by
  have hn : (splice K B hB).col (Fin.last (k + n)) = 0 := splice_norm K hB hBn
  have h0 : B.col (Fin.last n) = 0 := hBn
  unfold colPos
  rw [hn, h0]
  have : (splice K B hB).col (⟨k + j.val, by omega⟩ : Fin (k + n)).castSucc = B.col j.castSucc := by
    change spliceCol K B _ = _
    rw [spliceCol_bot K B _ (by simp only [Fin.val_castSucc]; omega)]
    congr 1
    ext
    simp only [Fin.val_castSucc]
    omega
  rw [this]

/-- The proper rows `X_K ∖ {e}` of the cap inside `K ⋆ B`. -/
theorem rowPos_splice_cap (i : Fin k) :
    rowPos (splice K B hB) ⟨i.val, by omega⟩ = (K.row i.succ).toNat := by
  have hn : (splice K B hB).col (Fin.last (k + n)) = 0 := splice_norm K hB hBn
  unfold rowPos
  rw [hn, sub_zero]
  change (spliceRow K B _).toNat = _
  rw [spliceRow_top K B _ (by simp only [Fin.val_succ]; omega)]
  rfl

/-- The columns `Y_K` of the cap inside `K ⋆ B`. -/
theorem colPos_splice_cap (j : Fin k) :
    colPos (splice K B hB) ⟨j.val, by omega⟩ = (K.col j).toNat := by
  have hn : (splice K B hB).col (Fin.last (k + n)) = 0 := splice_norm K hB hBn
  unfold colPos
  rw [hn, sub_zero]
  change (spliceCol K B _).toNat = _
  rw [spliceCol_top K B _ (by simp only [Fin.val_castSucc]; omega)]
  rfl

end Positions

section Cuts

variable {K}
variable (hB : B.row 0 = a) (hBn : IsNorm B)
include hB hBn

omit hBn in
/-- A cut of `K ⋆ B` after the cap and `q` proper rows of `B` is a cut of `B` at `q`. -/
theorem cutAt_splice_iff (q : ℕ) :
    CutAt (splice K B hB) (k + q) ↔ CutAt B q := by
  constructor
  · intro h i j hi hj
    have := h ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩ (by simp only; omega)
      (by simp only; omega)
    rw [splice_row_B K hB _ (by simp only [Fin.val_succ]; omega),
      splice_col_B K hB _ (by simp only [Fin.val_castSucc]; omega)] at this
    have e1 : (⟨(⟨k + i.val, by omega⟩ : Fin (k + n)).succ.val - k, by omega⟩ : Fin (n + 1)) =
        i.succ := Fin.ext (by simp only [Fin.val_succ]; omega)
    have e2 : (⟨(⟨k + j.val, by omega⟩ : Fin (k + n)).castSucc.val - k, by omega⟩ :
        Fin (n + 1)) = j.castSucc := Fin.ext (by simp only [Fin.val_castSucc]; omega)
    rwa [e1, e2] at this
  · intro h i j hi hj
    have hr : (splice K B hB).row i.succ = B.row ⟨i.val + 1 - k, by omega⟩ := by
      rw [splice_row_B K hB _ (by simp only [Fin.val_succ]; omega)]
      simp only [Fin.val_succ]
    have hrlt : B.row ⟨i.val + 1 - k, by omega⟩ < a :=
      row_lt_of_pos hB (i := ⟨i.val + 1 - k, by omega⟩) (by simp only; omega)
    by_cases hjk : j.val < k
    · rw [hr, splice_col_cap K hB _ (by simp only [Fin.val_castSucc]; omega)]
      have := K.col_ge ⟨j.val, hjk⟩
      simp only [Fin.val_castSucc] at this ⊢
      omega
    · rw [hr, splice_col_B K hB _ (by simp only [Fin.val_castSucc]; omega)]
      have := h ⟨i.val - k, by omega⟩ ⟨j.val - k, by omega⟩ (by simp only; omega)
        (by simp only; omega)
      have e1 : (⟨i.val + 1 - k, by omega⟩ : Fin (n + 1)) = (⟨i.val - k, by omega⟩ : Fin n).succ :=
        Fin.ext (by simp only [Fin.val_succ]; omega)
      have e2 : (⟨(j.castSucc).val - k, by omega⟩ : Fin (n + 1)) =
          (⟨j.val - k, by omega⟩ : Fin n).castSucc :=
        Fin.ext (by simp only [Fin.val_castSucc])
      rw [e1, e2]
      exact this

omit hBn in
/-- Agreement of `K ⋆ B` and `K ⋆ B'` on the cap and the first `q` proper rows of `B`. -/
theorem prefEq_splice_iff (hB' : B'.row 0 = a) (q : ℕ) :
    PrefEq (splice K B hB) (splice K B' hB') (k + q) ↔ PrefEq B B' q := by
  constructor
  · rintro ⟨hr, hc⟩
    refine ⟨fun i h1 h2 => ?_, fun j hj => ?_⟩
    · have := hr ⟨k + i.val, by omega⟩ (by simp only; omega) (by simp only; omega)
      rw [splice_row_B K hB _ (by simp only; omega),
        splice_row_B K hB' _ (by simp only; omega)] at this
      have e : (⟨k + i.val - k, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by simp only; omega)
      rwa [e] at this
    · have := hc ⟨k + j.val, by omega⟩ (by simp only; omega)
      rw [splice_col_B K hB _ (by simp only; omega),
        splice_col_B K hB' _ (by simp only; omega)] at this
      have e : (⟨k + j.val - k, by omega⟩ : Fin (n + 1)) = j := Fin.ext (by simp only; omega)
      rwa [e] at this
  · rintro ⟨hr, hc⟩
    refine ⟨fun i h1 h2 => ?_, fun j hj => ?_⟩
    · by_cases hik : i.val < k + 1
      · rw [splice_row_cap K hB _ hik, splice_row_cap K hB' _ hik]
      · rw [splice_row_B K hB _ (by omega), splice_row_B K hB' _ (by omega)]
        exact hr ⟨i.val - k, by omega⟩ (by simp only; omega) (by simp only; omega)
    · by_cases hjk : j.val < k
      · rw [splice_col_cap K hB _ hjk, splice_col_cap K hB' _ hjk]
      · rw [splice_col_B K hB _ (by omega), splice_col_B K hB' _ (by omega)]
        exact hc ⟨j.val - k, by omega⟩ (by simp only; omega)

end Cuts

section Coframe

variable (hB : B.row 0 = a) (hBn : IsNorm B)
include hB hBn

omit hBn in
/-- **The lower block of the coframe of `K ⋆ B` is the coframe of `B`.** -/
theorem coframeVec_splice_lower (hBc : B.Connected) (j : Fin n) :
    coframeVecOf cohLetters (splice K B hB) ⟨k + j.val, by omega⟩ =
      coframeVecOf cohLetters B j := by
  set D := splice K B hB with hD
  have hTD : (properMatrixOf cohLetters D).det ≠ 0 :=
    properDet_cohLetters_ne_zero (splice_connected K hB hBc)
  have hT := properMatrix_mulVec_coframeVecOf cohLetters D hTD
  have hTB : (properMatrixOf cohLetters B).det ≠ 0 := properDet_cohLetters_ne_zero hBc
  have hbl : ∀ (i : Fin n) (j : Fin k),
      properMatrixOf cohLetters D ⟨k + i.val, by omega⟩ ⟨j.val, by omega⟩ = 0 := by
    intro i j
    simp only [properMatrixOf, Matrix.of_apply]
    apply letterOf_neg_eq
    rw [hD, splice_row_B K hB _ (by simp only [Fin.val_succ]; omega),
      splice_col_cap K hB _ (by simp only [Fin.val_castSucc]; omega)]
    have h1 := row_lt_of_pos hB (i := ⟨(⟨k + i.val, by omega⟩ : Fin (k + n)).succ.val - k,
      by simp only [Fin.val_succ]; omega⟩) (by simp only [Fin.val_succ]; omega)
    have h2 := K.col_ge j
    have e : (⟨(⟨j.val, by omega⟩ : Fin (k + n)).castSucc.val, by
        simp only [Fin.val_castSucc]; omega⟩ : Fin k) = j :=
        Fin.ext (by simp only [Fin.val_castSucc])
    rw [e]
    omega
  have hbr : ∀ i j : Fin n,
      properMatrixOf cohLetters D ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩ =
        properMatrixOf cohLetters B i j := by
    intro i j
    simp only [properMatrixOf, Matrix.of_apply]
    congr 1
    rw [hD, splice_row_B K hB _ (by simp only [Fin.val_succ]; omega),
      splice_col_B K hB _ (by simp only [Fin.val_castSucc]; omega)]
    have e1 : (⟨(⟨k + i.val, by omega⟩ : Fin (k + n)).succ.val - k, by omega⟩ : Fin (n + 1)) =
        i.succ := Fin.ext (by simp only [Fin.val_succ]; omega)
    have e2 : (⟨(⟨k + j.val, by omega⟩ : Fin (k + n)).castSucc.val - k, by omega⟩ :
        Fin (n + 1)) = j.castSucc := Fin.ext (by simp only [Fin.val_castSucc]; omega)
    rw [e1, e2]
  have htop : ∀ i : Fin n, topVecOf cohLetters D ⟨k + i.val, by omega⟩ =
      topVecOf cohLetters B i := by
    intro i
    simp only [topVecOf]
    congr 1
    rw [hD, splice_row_B K hB _ (by simp only [Fin.val_succ]; omega),
      splice_col_B K hB _ (by simp only [Fin.val_last]; omega)]
    have e1 : (⟨(⟨k + i.val, by omega⟩ : Fin (k + n)).succ.val - k, by omega⟩ : Fin (n + 1)) =
        i.succ := Fin.ext (by simp only [Fin.val_succ]; omega)
    have e2 : (⟨(Fin.last (k + n)).val - k, by omega⟩ : Fin (n + 1)) = Fin.last n :=
      Fin.ext (by simp only [Fin.val_last]; omega)
    rw [e1, e2]
  set g' : Fin n → CohField := fun j => coframeVecOf cohLetters D ⟨k + j.val, by omega⟩ with hg'
  have hlow : properMatrixOf cohLetters B *ᵥ g' = -topVecOf cohLetters B := by
    funext i
    have := congrFun hT ⟨k + i.val, by omega⟩
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply] at this ⊢
    rw [Fin.sum_univ_add] at this
    rw [htop i] at this
    have h0 : ∀ j : Fin k, properMatrixOf cohLetters D ⟨k + i.val, by omega⟩
        (Fin.castAdd n j) * coframeVecOf cohLetters D (Fin.castAdd n j) = 0 := fun j => by
      have := hbl i j
      rw [show (Fin.castAdd n j : Fin (k + n)) = ⟨j.val, by omega⟩ from rfl, this, zero_mul]
    simp only [h0, Finset.sum_const_zero, zero_add] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (Fin.natAdd k j : Fin (k + n)) = ⟨k + j.val, by omega⟩ from rfl, hbr i j]
  have hB0 : properMatrixOf cohLetters B *ᵥ coframeVecOf cohLetters B = -topVecOf cohLetters B :=
    properMatrix_mulVec_coframeVecOf cohLetters B hTB
  have hdiff : properMatrixOf cohLetters B *ᵥ (g' - coframeVecOf cohLetters B) = 0 := by
    rw [Matrix.mulVec_sub, hlow, hB0, sub_self]
  have := Matrix.eq_zero_of_mulVec_eq_zero hTB hdiff
  exact sub_eq_zero.1 (congrFun this j)

/-- **The part of the derivative beyond the prefix is the same for `K ⋆ B` and `B`.** -/
theorem mid_splice (hBc : B.Connected) (τ q : ℕ) :
    dCoframe τ (splice K B hB) - maskCols (splice K B hB) (fun j => j.val < k + q)
        (dCoframe τ (splice K B hB)) =
      dCoframe τ B - maskCols B (fun j => j.val < q) (dCoframe τ B) := by
  classical
  set D := splice K B hB with hD
  have hspanB : span B = a := by rw [span_eq_of_norm B hBn, hB]; simp
  have hcoef : ∀ s : ℕ, (¬ ∃ j : Fin (k + n), j.val < k ∧ colPos D j = s) →
      (coframe D).coeff s = (coframe B).coeff s := by
    intro s hs
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · rw [coframe_coeff_zero, coframe_coeff_zero]
    · by_cases hj : ∃ j : Fin n, colPos B j = s
      · obtain ⟨j, rfl⟩ := hj
        have e1 : (coframe D).coeff (colPos B j) =
            coframeVecOf cohLetters D ⟨k + j.val, by omega⟩ := by
          rw [← colPos_splice_B K hB hBn j]
          exact uniPoly_coeff_apply _ _ (colPos_injective D) (colPos_pos D) _
        have e2 : (coframe B).coeff (colPos B j) = coframeVecOf cohLetters B j :=
          uniPoly_coeff_apply _ _ (colPos_injective B) (colPos_pos B) _
        rw [e1, e2, coframeVec_splice_lower K hB hBc j]
      · push Not at hj
        have e2 : (coframe B).coeff s = 0 := uniPoly_coeff_of_ne _ _ _ hs0 hj
        have e1 : (coframe D).coeff s = 0 := by
          refine uniPoly_coeff_of_ne _ _ _ hs0 fun j' hj' => ?_
          by_cases hjk : j'.val < k
          · exact hs ⟨j', hjk, hj'⟩
          · have h3 := colPos_splice_B K hB hBn (⟨j'.val - k, by omega⟩ : Fin n)
            have e : (⟨k + (⟨j'.val - k, by omega⟩ : Fin n).val, by omega⟩ : Fin (k + n)) = j' :=
              Fin.ext (by simp only; omega)
            rw [e] at h3
            exact hj _ (h3.symm.trans hj')
        rw [e1, e2]
  have hd : ∀ {m : ℕ} (E : BetaDiagram (m + 1)) (s : ℕ), PowerSeries.coeff s (dCoframe τ E) =
      letterDeriv τ ((coframe E).coeff s) := fun E s => by
    simp only [dCoframe, coeff_dSeries, coeff_coframe_series]
  ext s
  simp only [map_sub, maskCols, PowerSeries.coeff_mk]
  by_cases P1 : ∃ j : Fin (k + n), j.val < k + q ∧ colPos D j = s
  · rw [if_pos P1]
    by_cases P2 : ∃ j : Fin n, j.val < q ∧ colPos B j = s
    · rw [if_pos P2]; simp
    · rw [if_neg P2]
      have hz : PowerSeries.coeff s (dCoframe τ B) = 0 := by
        refine suppCols_dCoframe τ B s fun j _ hjs => ?_
        obtain ⟨j', hj'q, hj's⟩ := P1
        by_cases hjk : j'.val < k
        · have h1 := colPos_lt_span B j
          have h2 := colPos_splice_cap K hB hBn ⟨j'.val, hjk⟩
          have h3 := K.col_ge ⟨j'.val, hjk⟩
          rw [hD] at hj's
          rw [h2] at hj's
          omega
        · refine P2 ⟨⟨j'.val - k, by omega⟩, by simp only; omega, ?_⟩
          rw [← hj's, hD, ← colPos_splice_B K hB hBn ⟨j'.val - k, by omega⟩]
          congr 1
          ext
          simp only
          omega
      rw [hz]
      simp
  · rw [if_neg P1]
    by_cases P2 : ∃ j : Fin n, j.val < q ∧ colPos B j = s
    · exfalso
      obtain ⟨j, hjq, hjs⟩ := P2
      exact P1 ⟨⟨k + j.val, by omega⟩, by simp only; omega, by
        rw [hD, colPos_splice_B K hB hBn]; exact hjs⟩
    · rw [if_neg P2, sub_zero, sub_zero, hd, hd, hcoef s (fun ⟨j, hj, hs⟩ => P1 ⟨j, by omega, hs⟩)]

/-- A series on the first `q` columns of `B` is a series on the first `k + q` columns of
`K ⋆ B`. -/
theorem suppCols_splice {q : ℕ} {U : PowerSeries CohField}
    (h : SuppCols B (fun j => j.val < q) U) :
    SuppCols (splice K B hB) (fun j => j.val < k + q) U := by
  intro s hs
  refine h s fun j hj hjs => hs ⟨k + j.val, by omega⟩ (by simp only; omega) ?_
  rw [colPos_splice_B K hB hBn j]
  exact hjs

end Coframe

section Prefix

variable (hB : B.row 0 = a) (hBn : IsNorm B)
include hB hBn

omit hBn in
/-- The recursive-cap hypotheses for `K ⋆ B` at the cut `k + q` and the next row `t`. -/
theorem splice_cap_hyp {q t : ℕ} (hqn : q < n) (hcut : CutAt B q)
    (ht : B.row ⟨q + 1, by omega⟩ = t) :
    (t : ℤ) < (splice K B hB).row ⟨k + q, by omega⟩ ∧
      ∀ i : Fin (k + n + 1), i.val < k + q → (t : ℤ) < (splice K B hB).col i := by
  have htlt : (t : ℤ) < a := by
    rw [← ht]
    exact row_lt_of_pos hB (i := ⟨q + 1, by omega⟩) (by simp only; omega)
  refine ⟨?_, fun i hi => ?_⟩
  · by_cases hq0 : q = 0
    · subst hq0
      rw [splice_row_cap K hB _ (by simp only; omega)]
      exact lt_trans htlt (K.row_gt _)
    · rw [splice_row_B K hB _ (by simp only; omega)]
      have := B.row_strictAnti (show (⟨(⟨k + q, by omega⟩ : Fin (k + n + 1)).val - k, by omega⟩ :
          Fin (n + 1)) < ⟨q + 1, by omega⟩ from by
        simp only [Fin.lt_def]; omega)
      rw [ht] at this
      exact this
  · by_cases hik : i.val < k
    · rw [splice_col_cap K hB _ hik]
      have := K.col_ge ⟨i.val, hik⟩
      omega
    · rw [splice_col_B K hB _ (by omega)]
      have := hcut ⟨q, hqn⟩ ⟨i.val - k, by omega⟩ le_rfl (by simp only; omega)
      have e : B.row (⟨q, hqn⟩ : Fin n).succ = B.row ⟨q + 1, by omega⟩ := rfl
      rw [e, ht] at this
      exact this

omit hBn in
/-- The row after the cut `k + q` of `K ⋆ B` is the row after the cut `q` of `B`. -/
theorem splice_row_next (q : ℕ) (hqn : q < n) :
    (splice K B hB).row ⟨k + q + 1, by omega⟩ = B.row ⟨q + 1, by omega⟩ := by
  rw [splice_row_B K hB _ (by simp only; omega)]
  congr 1
  ext
  simp only
  omega

end Prefix

end SkewCoframeRigidity.OneOneSplice
