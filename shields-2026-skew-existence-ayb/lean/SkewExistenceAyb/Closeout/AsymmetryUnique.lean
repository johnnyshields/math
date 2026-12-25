/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cited.DischargeTensor
import SkewExistenceAyb.Classification.Count

/-!
# Independence of the exponent without the companion hypotheses

The statements of the tensor paper are proved in `Cited/DischargeTensor.lean`.  Each step of an
irreducible factorization therefore doubles the class, or preserves it, with no hypothesis; only
the class of the first factor uses `thm:first-mark`.
-/

namespace SkewExistenceAyb.Closeout

open SkewGluing SkewExistenceAyb.Classification

open scoped Classical in
/-- The number of marks `(E_i, ω_i)` of a list with `E_i ≠ E_i*`. -/
noncomputable def markCount (l : List MarkedInner) : ℕ :=
  l.countP fun ω => ¬ IsSelfTurned ω.E

open scoped Classical in
theorem asymmetryCount_eq (E : Diagram) (l : List MarkedInner) :
    (⟨E, l⟩ : Classification.Presentation).asymmetryCount =
      markCount l + if IsSelfTurned E then 0 else 1 := by
  unfold Classification.Presentation.asymmetryCount Classification.Presentation.factors markCount
  rw [List.countP_cons, List.countP_map]
  change List.countP (fun ω => decide ¬ IsSelfTurned ω.E) l + _ = _
  split_ifs with h <;> simp_all

/-- **The class along an irreducible factorization**, with no hypothesis: the class of the product
is `2 ^ markCount` times the class of the first factor. -/
theorem ncard_product_marks {E₁ : Diagram} {l : List MarkedInner}
    (h : IsIrreducibleFactorization E₁ l) :
    (normalizedSchurClass (product E₁ l)).ncard =
      2 ^ markCount l * (normalizedSchurClass E₁).ncard := by
  classical
  induction h with
  | first _ _ => simp [product_nil, markCount]
  | step l ω _ hm ih =>
    set χ : Chart := ⟨product E₁ l, ω⟩ with hχ
    have hp : χ.period = (χ.period.toNat : ℤ) :=
      (Int.toNat_of_nonneg hm.1.2.2.2.period_pos.le).symm
    have h := Cited.fiberCount χ χ.period.toNat hm.1 hp
      (Cited.minimalChartDivisorFree χ (ω.compose (product E₁ l)) χ.period.toNat hm hp)
    have hpar : χ.parent = ω.compose (product E₁ l) := rfl
    rw [hpar] at h
    have hmc : markCount (l ++ [ω]) = markCount l + if IsSelfTurned ω.E then 0 else 1 := by
      unfold markCount
      rw [List.countP_append]
      split_ifs with h <;> simp [h]
    rw [product_append_singleton, h, hmc, pow_add]
    change (if IsSelfTurned ω.E then (normalizedSchurClass (product E₁ l)).ncard
      else 2 * (normalizedSchurClass (product E₁ l)).ncard) = _
    rw [ih]
    split_ifs
    · rw [pow_zero, mul_one]
    · rw [pow_one]
      ring

open scoped Classical in
/-- **`r` is independent of the irreducible factorization**, when the two first factors have the
class of their half-turn orbit. -/
theorem asymmetryCount_unique_of_first {F : Diagram} {P Q : Classification.Presentation}
    (hP : IsIrreducibleFactorization P.first P.marks)
    (hQ : IsIrreducibleFactorization Q.first Q.marks) (hPF : P.Presents F) (hQF : Q.Presents F)
    (hP1 : (normalizedSchurClass P.first).ncard = if IsSelfTurned P.first then 1 else 2)
    (hQ1 : (normalizedSchurClass Q.first).ncard = if IsSelfTurned Q.first then 1 else 2) :
    P.asymmetryCount = Q.asymmetryCount := by
  have key : ∀ R : Classification.Presentation, IsIrreducibleFactorization R.first R.marks →
      R.Presents F →
      ((normalizedSchurClass R.first).ncard = if IsSelfTurned R.first then 1 else 2) →
      (normalizedSchurClass F).ncard = 2 ^ R.asymmetryCount := by
    intro R hR hRF h1
    rw [← normalizedSchurClass_congr hRF,
      show R.diagram = product R.first R.marks from rfl, ncard_product_marks hR, h1,
      show R.asymmetryCount = markCount R.marks + if IsSelfTurned R.first then 0 else 1 from
        asymmetryCount_eq R.first R.marks, pow_add]
    split_ifs <;> rfl
  exact Nat.pow_right_injective le_rfl ((key P hP hPF hP1).symm.trans (key Q hQ hQF hQ1))

/-- **`r` is independent of the irreducible factorization**, from `thm:first-mark` alone. -/
theorem asymmetryCount_unique (hFM : FirstMarkStatement) {F : Diagram}
    {P Q : Classification.Presentation} (hP : IsIrreducibleFactorization P.first P.marks)
    (hQ : IsIrreducibleFactorization Q.first Q.marks) (hPF : P.Presents F) (hQF : Q.Presents F) :
    P.asymmetryCount = Q.asymmetryCount :=
  Classification.asymmetryCount_unique hFM Cited.minimalChartDivisorFree Cited.fiberCount hP hQ
    hPF hQF

end SkewExistenceAyb.Closeout
