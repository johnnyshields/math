/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Comparison.Defs
import SkewGluing.OrdinaryFold.Empty

/-!
# The landing data is satisfiable

Supports `shields-2026-skew-ribbon-recognition.tex`, "Lower landing and preprocessing"
(`rt:lower-landing`): a non-vacuity witness for `Comparison.LandingData`.

The coarse factors are `V = (2,1)` and `V' = (2,2)/(1)`, a translate of the rotation of `V`, so the
two have the same skew Schur function and are not translates of each other.  The finer is the
horizontal domino with its horizontal empty mark (period two, width zero), and the upper width is
one.  The chart `(V, μ)` is source-minimal because its score `(0, 2)` is least possible: a proper
inner is connected with at least two cells, hence of span at least two.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing SkewGluing.OrdinaryFold

/-- The coarse factor `(2,1)`. -/
def witnessV : Diagram := skewOf [2, 1] []

/-- The coarse factor `(2,2)/(1)`. -/
def witnessV' : Diagram := skewOf [2, 2] [1]

/-- The finer: the horizontal domino. -/
def witnessJ : Diagram := skewOf [2] []

theorem witnessV_conn : IsConnectedSkew witnessV := by decide
theorem witnessV'_conn : IsConnectedSkew witnessV' := by decide
theorem witnessJ_conn : IsConnectedSkew witnessJ := by decide

theorem witnessV'_eq :
    witnessV' = SkewGluing.translate (1, 1) (SkewGluing.rotate witnessV) := by decide

theorem witnessV_span : span witnessV = 3 := by decide
theorem witnessV'_span : span witnessV' = 3 := by decide
theorem witnessJ_span : span witnessJ = 2 := by decide

theorem sum_translate (t : ℤ × ℤ) (D : Diagram) :
    ∑ x ∈ SkewGluing.translate t D, (x.1 + x.2) = ∑ x ∈ D, (x.1 + x.2) + D.card * (t.1 + t.2) := by
  unfold SkewGluing.translate
  rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h), Finset.card_eq_sum_ones,
    Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Prod.fst_add, Prod.snd_add, Nat.cast_one, one_mul]
  ring

theorem witnessV'_ne (t : ℤ × ℤ) : witnessV' ≠ SkewGluing.translate t witnessV := by
  intro h
  have e : ∑ x ∈ witnessV', (x.1 + x.2) = ∑ x ∈ SkewGluing.translate t witnessV, (x.1 + x.2) := by
    rw [h]
  rw [sum_translate] at e
  have h1 : ∑ x ∈ witnessV', (x.1 + x.2) = 4 := by decide
  have h2 : ∑ x ∈ witnessV, (x.1 + x.2) = 2 := by decide
  have h3 : witnessV.card = 3 := by decide
  rw [h1, h2, h3] at e
  push_cast at e
  omega

/-- The horizontal empty mark on the domino. -/
noncomputable def witnessμ : MarkedInner := emptyMarkH witnessJ

theorem witnessμ_period : witnessμ.period = 2 := by
  rw [witnessμ, emptyMarkH_period witnessJ_conn, witnessJ_span]; rfl

theorem witnessμ_width : witnessμ.width = 0 := by
  simp [MarkedInner.width, witnessμ, emptyMarkH, span, contents]

/-- **Non-vacuity of `LandingData`.** -/
noncomputable def landingWitness : LandingData where
  μ := witnessμ
  V := witnessV
  V' := witnessV'
  w := 1
  legal := emptyMarkH_isLegal witnessJ_conn
  connV := witnessV_conn
  connV' := witnessV'_conn
  span_ge := by rw [witnessV_span]
  span_eq := by rw [witnessV_span, witnessV'_span]
  schur_eq := by rw [witnessV'_eq, cellSchur_translate, cellSchur_rotate]
  ne := witnessV'_ne
  minimal := by
    refine ⟨⟨witnessV_conn, by decide, by change 2 ≤ witnessJ.card; decide,
      emptyMarkH_isLegal witnessJ_conn⟩, ⟨0, by rw [translate_zero]; rfl⟩, fun χ' hχ' _ => ?_⟩
    have hs := two_le_span_of_two_le_card hχ'.2.2.2.1.1 hχ'.2.2.1
    change toLex (witnessμ.width, span witnessJ) ≤ toLex (χ'.ω.width, span χ'.ω.E)
    rw [witnessμ_width, witnessJ_span, Prod.Lex.toLex_le_toLex]
    rcases Nat.eq_zero_or_pos χ'.ω.width with h0 | h0
    · right; exact ⟨h0.symm, hs⟩
    · left; exact h0
  w_lt := by rw [witnessμ_period]; norm_num
  w_ne := by rw [witnessμ_width]; norm_num

theorem landingData_nonempty : Nonempty LandingData := ⟨landingWitness⟩

end SkewRibbonRecognition.Comparison
