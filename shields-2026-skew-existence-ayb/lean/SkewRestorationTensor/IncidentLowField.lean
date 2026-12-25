/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/IncidentLowField.lean (cited tensor)
import SkewRestorationClock.Windows.BordersFree
import SkewRestorationTensor.IncidentWindows

/-!
# Lifting incident product equality off a normal

A balanced cut supplies low-letter fractions for the actual input. Products and differences
stay in the same field. At a monic prime whose top letter is omitted, comparison on the
normal is then equality of the input products before specialization.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Grid SkewRestorationClock.Ribbon PowerSeries

private theorem letterFree_zero (S : ℕ+) : LetterFree S 0 :=
  ⟨0, 1, by simp, by simp, one_ne_zero, by simp⟩

private theorem letterFree_add {S : ℕ+} {x y : LambdaField}
    (hx : LetterFree S x) (hy : LetterFree S y) : LetterFree S (x + y) := by
  obtain ⟨a, b, ha, hb, hb0, e⟩ := hx
  obtain ⟨c, d, hc, hd, hd0, f⟩ := hy
  refine ⟨a * d + c * b, b * d, free_add (free_mul ha hd) (free_mul hc hb),
    free_mul hb hd, mul_ne_zero hb0 hd0, ?_⟩
  simp only [map_add, map_mul]
  linear_combination (algebraMap Lambda LambdaField d) * e + (algebraMap Lambda LambdaField b) * f

private theorem letterFree_sub {S : ℕ+} {x y : LambdaField}
    (hx : LetterFree S x) (hy : LetterFree S y) : LetterFree S (x - y) := by
  obtain ⟨a, b, ha, hb, hb0, e⟩ := hx
  obtain ⟨c, d, hc, hd, hd0, f⟩ := hy
  refine ⟨a * d - c * b, b * d, free_sub (free_mul ha hd) (free_mul hc hb),
    free_mul hb hd, mul_ne_zero hb0 hd0, ?_⟩
  simp only [map_sub, map_mul]
  linear_combination (algebraMap Lambda LambdaField d) * e - (algebraMap Lambda LambdaField b) * f

private theorem letterFree_mul {S : ℕ+} {x y : LambdaField}
    (hx : LetterFree S x) (hy : LetterFree S y) : LetterFree S (x * y) := by
  obtain ⟨a, b, ha, hb, hb0, e⟩ := hx
  obtain ⟨c, d, hc, hd, hd0, f⟩ := hy
  refine ⟨a * c, b * d, free_mul ha hc, free_mul hb hd, mul_ne_zero hb0 hd0, ?_⟩
  simp only [map_mul]
  linear_combination (y * algebraMap Lambda LambdaField d) * e +
    (algebraMap Lambda LambdaField a) * f

/-- Every coefficient below a balanced cut omits any letter at or above the cut. -/
theorem incident_input_low_of_cut {m p : ℕ} {S : ℕ+}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hp : p ≤ m + 1) (hpS : p ≤ (S : ℕ)) (hbal : Bal (valSet I) (valSet C) p) :
    ∀ j < p, LetterFree S (coeff j (unitU m L jtSeries)) := by
  intro j hj
  have hcard : (below (valSet I) p).card = (below (valSet C) p).card := hbal
  have hne : bd toep (below (valSet I) p) (below (valSet C) p) ≠ 0 :=
    bd_below_ne_zero (by rw [card_valSet, card_valSet]; exact (padded_card_eq hL).symm) hbal
      (bd_ne_zero_of_padded hL)
  obtain ⟨a, b, hb0, ha, hb, e⟩ := borderU_free hL h0 hp (below (valSet I) p)
    (below (valSet C) p)
    (fun ρ => by simp only [below, Finset.mem_filter, mem_valSet]; exact and_comm)
    (fun c => by simp only [below, Finset.mem_filter, mem_valSet]; exact and_comm)
    hcard hne hj
  refine ⟨a, b, ?_, ?_, hb0, ?_⟩
  · intro hS; have := ha S hS; omega
  · intro hS; have := hb S hS; omega
  · rw [show coeff j (unitU m L jtSeries) = (borderU (mulMat m jtSeries) L 0) ⟨j, by omega⟩ by
      rw [borderU_eq_unitU]; simp [coeffVec]]
    exact e

/-- Multiplication preserves the low field through the common coefficient window. -/
theorem incident_product_low {p : ℕ} {S : ℕ+} {U V : LambdaField⟦X⟧}
    (hU : ∀ j < p, LetterFree S (coeff j U)) (hV : ∀ j < p, LetterFree S (coeff j V)) :
    ∀ d < p, LetterFree S (coeff d (U * V)) := by
  intro d hd
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_induction _ (LetterFree S) (fun _ _ => letterFree_add) (letterFree_zero S)
    (fun x hx => ?_)
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  exact letterFree_mul (hU _ (by omega)) (hV _ (by omega))

/-- Low-letter incident inputs lift a normal comparison through the entire pitch window. The
four low-letter premises can each be supplied by `incident_input_low_of_cut`. -/
theorem incident_products_eq_of_low_inputs {S : ℕ+} {f γ : Lambda} {p : ℕ}
    {U₁ V₁ U₂ V₂ : LambdaField⟦X⟧} (hf : Prime f) (hfγ : f = MvPolynomial.X S + γ)
    (hγ : S ∉ γ.vars)
    (hU₁ : ∀ j < p, LetterFree S (coeff j U₁)) (hV₁ : ∀ j < p, LetterFree S (coeff j V₁))
    (hU₂ : ∀ j < p, LetterFree S (coeff j U₂)) (hV₂ : ∀ j < p, LetterFree S (coeff j V₂))
    (hsmall : ∀ d < p, FSmall f (coeff d (U₁ * V₁) - coeff d (U₂ * V₂))) :
    AgreeBelow p (U₁ * V₁) (U₂ * V₂) :=
  incident_products_eq_of_small hf hfγ hγ
    (fun d hd => letterFree_sub (incident_product_low hU₁ hV₁ d hd)
      (incident_product_low hU₂ hV₂ d hd)) hsmall

end SkewRestorationTensor
