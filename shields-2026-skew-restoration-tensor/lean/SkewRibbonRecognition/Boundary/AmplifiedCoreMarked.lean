-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/AmplifiedCoreMarked.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/AmplifiedCoreMarked.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/AmplifiedCoreMarked.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.AmplifiedCore
import SkewRibbonRecognition.Children.TerminalChildrenMarked

/-!
# The amplified boundary argument with mark factors

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ge:ordinary-amplified`: `amplified_core` and
`amplified_any` for a `G`-pair between the cofaces of `Z` and `Z*` whose relation carries a ratio
`m₁ / m₂` of mark factors of ceiling at most the width `v`.  The children are those of
`terminal_children_marked`; for a negative `ε` the swap exchanges the two marks.

* `amplified_core_marked`, `amplified_any_marked`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied MarkedInner Finset

theorem amplified_core_marked {Z : Diagram} (hZ : IsConnectedSkew Z) {r v p q : ℕ}
    (hN : span Z = 2 * r + v) (hvr : v < r) (hpr : r ≤ p) (hpq : p + q ≤ r + v)
    (two : ∀ x ≤ r + v, closedX Z (x + r) - closedX Z x = (if x = p then 1 else 0) ∧
      closedY Z (x + r) - closedY Z x = -(if x = q then 1 else 0))
    (hXp : closedX Z p = 0)
    (hroot : ∀ χ : Chart, χ.IsProperLegal → χ.IsChartOf Z → (r : ℤ) ∣ χ.period)
    {m₁ m₂ : Lambda} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hm₁v : m₁ ∈ lowLetters v)
    (hm₂v : m₂ ∈ lowLetters v)
    (jk : Fin (cellProfile Z).1) {Z₂ : Diagram} (hZ₂ : Z₂ = SkewGluing.rotate Z)
    (jk' : Fin (cellProfile Z₂).1) {c : ℚ}
    (heq : cofaceG (cellProfile Z₂).2 jk' = (c : FractionRing Lambda) * (algebraMap Lambda (FractionRing Lambda) m₁ / algebraMap Lambda (FractionRing Lambda) m₂) *
      cofaceG (cellProfile Z).2 jk)
    (hj₂ : ((r + v : ℕ) : ℤ) < properCols (cellProfile Z).2 jk)
    (hε : properCols (cellProfile Z₂).2 jk' =
      properCols (cellProfile Z).2 jk + ((r + v - p - q : ℕ) : ℤ))
    (hℓr : (span Z : ℤ) - properCols (cellProfile Z₂).2 jk' < r)
    {n : ℕ} (hJn : SkewRibbonPeriod.JointBelow n) (hZn : Z.card ≤ n) :
    ∃ w, SkewGluing.rotate Z = SkewGluing.translate w Z := by
  subst hZ₂
  obtain ⟨h, S, T, hc, hst, hSa, -, hjh, hkh, hhN⟩ := terminal_children_marked hZ jk jk' hm₁ hm₂ hm₁v hm₂v (by push_cast at hj₂; omega)
    (by push_cast at hj₂ hε; omega) heq
  have hj0 := properCols_pos (cellProfile Z).2 jk
  have hkk : ((properCols (cellProfile (SkewGluing.rotate Z)).2 jk').toNat : ℤ) =
      properCols (cellProfile (SkewGluing.rotate Z)).2 jk' :=
    Int.toNat_of_nonneg (by push_cast at hj₂ hε; omega)
  have hjj : ((properCols (cellProfile Z).2 jk).toNat : ℤ) = properCols (cellProfile Z).2 jk :=
    Int.toNat_of_nonneg (by omega)
  push_cast at hj₂ hε
  exact amplified_children hZ hN hvr hpr hpq two hXp hroot hc hst (by omega) (by omega) hhN
    (by omega) (by omega) (by omega) hJn (lt_of_lt_of_le hSa hZn)

theorem amplified_any_marked {Z : Diagram} (hZ : IsConnectedSkew Z) {r v p q : ℕ}
    (hN : span Z = 2 * r + v) (hvr : v < r) (hpr : r ≤ p) (hpV : p ≤ r + v) (hqv : q ≤ v)
    (two : ∀ x ≤ r + v, closedX Z (x + r) - closedX Z x = (if x = p then 1 else 0) ∧
      closedY Z (x + r) - closedY Z x = -(if x = q then 1 else 0))
    (hXp : closedX Z p = 0)
    (hroot : ∀ χ : Chart, χ.IsProperLegal → χ.IsChartOf Z → (r : ℤ) ∣ χ.period)
    {m₁ m₂ : Lambda} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hm₁v : m₁ ∈ lowLetters v)
    (hm₂v : m₂ ∈ lowLetters v)
    (jk : Fin (cellProfile Z).1) (jk' : Fin (cellProfile (SkewGluing.rotate Z)).1) {c : ℚ}
    (heq : cofaceG (cellProfile (SkewGluing.rotate Z)).2 jk' = (c : FractionRing Lambda) * (algebraMap Lambda (FractionRing Lambda) m₁ / algebraMap Lambda (FractionRing Lambda) m₂) *
      cofaceG (cellProfile Z).2 jk)
    (hj₂ : ((r + v : ℕ) : ℤ) < properCols (cellProfile Z).2 jk)
    (hk₂ : ((r + v : ℕ) : ℤ) < properCols (cellProfile (SkewGluing.rotate Z)).2 jk')
    (hε : properCols (cellProfile (SkewGluing.rotate Z)).2 jk' =
      properCols (cellProfile Z).2 jk + ((r + v : ℤ) - p - q))
    (hℓj : (span Z : ℤ) - properCols (cellProfile Z).2 jk < r)
    (hℓk : (span Z : ℤ) - properCols (cellProfile (SkewGluing.rotate Z)).2 jk' < r)
    {n : ℕ} (hJn : SkewRibbonPeriod.JointBelow n) (hZn : Z.card ≤ n) :
    ∃ w, SkewGluing.rotate Z = SkewGluing.translate w Z := by
  rcases le_or_gt (p + q) (r + v) with hpq | hpq
  · exact amplified_core_marked hZ hN hvr hpr hpq two hXp hroot hm₁ hm₂ hm₁v hm₂v jk rfl jk' heq hj₂
      (by rw [hε]; push_cast [Nat.sub_sub, Nat.cast_sub hpq]; ring) hℓk hJn hZn
  -- the swap
  have hZc' : IsConnectedSkew (SkewGluing.rotate Z) := isConnectedSkew_rotate hZ
  have hpos : 0 < span Z := by omega
  have hN' : span (SkewGluing.rotate Z) = 2 * r + v := by rw [span_rotate]; exact hN
  have hYq : closedY Z (q + r) = 0 := by
    have e := (two q (by omega)).2
    rw [if_pos rfl] at e
    have b1 := closedY_binary hZ q (by omega)
    have b2 := closedY_binary hZ (q + r) (by omega)
    omega
  have two' : ∀ x ≤ r + v, closedX (SkewGluing.rotate Z) (x + r) -
        closedX (SkewGluing.rotate Z) x = (if x = r + v - q then 1 else 0) ∧
      closedY (SkewGluing.rotate Z) (x + r) - closedY (SkewGluing.rotate Z) x =
        -(if x = r + v - p then 1 else 0) := by
    intro x hx
    rw [closedX_rotate hZ hpos (by omega), closedX_rotate hZ hpos (by omega),
      closedY_rotate hZ hpos (by omega), closedY_rotate hZ hpos (by omega)]
    obtain ⟨e1, e2⟩ := two (r + v - x) (by omega)
    rw [show r + v - x + r = span Z - x by omega] at e1 e2
    rw [show span Z - (x + r) = r + v - x by omega]
    constructor
    · by_cases h1 : x = r + v - q
      · rw [if_pos h1]; rw [if_pos (show r + v - x = q by omega)] at e2; linarith
      · rw [if_neg h1]; rw [if_neg (show ¬ r + v - x = q by omega)] at e2; linarith
    · by_cases h1 : x = r + v - p
      · rw [if_pos h1]; rw [if_pos (show r + v - x = p by omega)] at e1; linarith
      · rw [if_neg h1]; rw [if_neg (show ¬ r + v - x = p by omega)] at e1; linarith
  have hXp' : closedX (SkewGluing.rotate Z) (r + v - q) = 0 := by
    rw [closedX_rotate hZ hpos (by omega), show span Z - (r + v - q) = q + r by omega]; exact hYq
  have hroot' : ∀ χ : Chart, χ.IsProperLegal → χ.IsChartOf (SkewGluing.rotate Z) →
      (r : ℤ) ∣ χ.period := by
    intro χ h1 h2
    obtain ⟨u, hu⟩ := h2
    exact hroot χ.rotate h1.rotate ⟨-u, by
      rw [Chart.parent_rotate h1, ← rotate_translate_eq, ← hu, SkewGluing.rotate_rotate]⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero, zero_mul, zero_mul] at heq
    exact cofaceG_ne_zero _ _ heq
  have hφ1 : algebraMap Lambda (FractionRing Lambda) m₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda (FractionRing Lambda))).mpr hm₁
  have hφ2 : algebraMap Lambda (FractionRing Lambda) m₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda (FractionRing Lambda))).mpr hm₂
  have heq' : cofaceG (cellProfile Z).2 jk = ((c⁻¹ : ℚ) : FractionRing Lambda) *
      (algebraMap Lambda (FractionRing Lambda) m₂ / algebraMap Lambda (FractionRing Lambda) m₁) * cofaceG (cellProfile (SkewGluing.rotate Z)).2 jk' := by
    rw [heq]
    have hcq : (c : FractionRing Lambda) ≠ 0 := by exact_mod_cast hc0
    push_cast
    field_simp
  have hε' : properCols (cellProfile Z).2 jk = properCols (cellProfile (SkewGluing.rotate Z)).2 jk'
      + ((r + v - (r + v - q) - (r + v - p) : ℕ) : ℤ) := by
    rw [show r + v - (r + v - q) - (r + v - p) = p + q - (r + v) by omega,
      Nat.cast_sub (by omega)]
    push_cast; rw [hε]; ring
  obtain ⟨w, hw⟩ := amplified_core_marked hZc' hN' hvr (p := r + v - q) (q := r + v - p) (by omega)
    (by omega) two' hXp' hroot' hm₂ hm₁ hm₂v hm₁v jk' (Z₂ := Z) (SkewGluing.rotate_rotate).symm jk heq'
    hk₂ hε' (by rw [hN']; rw [hN] at hℓj; exact hℓj) hJn (by rw [Chart.card_rotate]; exact hZn)
  refine ⟨-w, ?_⟩
  have := congrArg SkewGluing.rotate hw
  rw [SkewGluing.rotate_rotate, rotate_translate_eq] at this
  rw [this, SkewGluing.rotate_rotate]

end SkewRibbonRecognition
