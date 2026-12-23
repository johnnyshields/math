-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ActiveDichotomyMarked.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ActiveDichotomyMarked.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ActiveDichotomyMarked.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ActiveDichotomy
import SkewRibbonRecognition.Cofaces.ChildEqualityCeiling
import SkewRibbonRecognition.Children.TerminalChildren

/-!
# The terminal-or-private dichotomy with mark factors

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-pair`, `ph:active-dichotomy`:
the dichotomy of an active ordinary pair when the two coface relations carry the mark-factor ratio
`m₁ / m₂ = A_{s,0}(W) / A_{v,t}(W)` of the two normalizers instead of a rational constant alone.
The equal heads come from `child_equality_ceiling`: the connected numerators cannot divide the mark
factors, whose ceiling is at most the width.

* `ordinary_active_dichotomy_marked`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- Two signed quotient forms of one element have connected numerators of the same span. -/
theorem span_eq_of_two_quotients {S S₀ A A₀ : Diagram} (hS : IsConnectedSkew S)
    (hS₀ : IsConnectedSkew S₀) (hA : IsSkew A) (hA₀ : IsSkew A₀)
    (hAspan : ∀ C ∈ edgeComponents A, span C < span S)
    (hA₀span : ∀ C ∈ edgeComponents A₀, span C < span S₀) (e f : ℕ) {x : FractionRing Lambda}
    (h1 : x = (-1) ^ e * algebraMap Lambda (FractionRing Lambda) (cellSchur S) /
      algebraMap Lambda (FractionRing Lambda) (cellSchur A))
    (h2 : x = (-1) ^ f * algebraMap Lambda (FractionRing Lambda) (cellSchur S₀) /
      algebraMap Lambda (FractionRing Lambda) (cellSchur A₀)) : span S = span S₀ := by
  have h : (-1 : FractionRing Lambda) ^ e * algebraMap Lambda (FractionRing Lambda) (cellSchur S) /
        algebraMap Lambda (FractionRing Lambda) (cellSchur A) =
      ((1 : ℚ) : FractionRing Lambda) * ((-1) ^ f * algebraMap Lambda (FractionRing Lambda)
        (cellSchur S₀) / algebraMap Lambda (FractionRing Lambda) (cellSchur A₀)) := by
    rw [← h1, ← mul_div_assoc, h2]
    push_cast; ring
  exact span_eq_of_cellSchur_eq hS hS₀
    (child_equality_signed hS hS₀ hA hA₀ hAspan hA₀span (c := 1) e f h).1

/-- **`child_equality_ceiling` with signs.** -/
theorem child_equality_ceiling_signed {S T A B : Diagram} {v : ℕ} (hS : IsConnectedSkew S)
    (hT : IsConnectedSkew T) (hA : IsSkew A) (hB : IsSkew B)
    (hAspan : ∀ C ∈ edgeComponents A, span C < span S)
    (hBspan : ∀ C ∈ edgeComponents B, span C < span T) (hvS : v < span S) (hvT : v < span T)
    {m₁ m₂ : Lambda} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hm₁v : m₁ ∈ lowLetters v)
    (hm₂v : m₂ ∈ lowLetters v) {c : ℚ} (e f : ℕ)
    (h : (-1 : FractionRing Lambda) ^ e * algebraMap Lambda (FractionRing Lambda) (cellSchur S) /
        algebraMap Lambda (FractionRing Lambda) (cellSchur A) =
      (c : FractionRing Lambda) * (algebraMap Lambda (FractionRing Lambda) m₁ /
        algebraMap Lambda (FractionRing Lambda) m₂) *
        ((-1) ^ f * algebraMap Lambda (FractionRing Lambda) (cellSchur T) /
          algebraMap Lambda (FractionRing Lambda) (cellSchur B))) :
    cellSchur S = cellSchur T := by
  have he : ((-1 : FractionRing Lambda) ^ e) * (-1) ^ e = 1 := by rw [← mul_pow]; simp
  refine (child_equality_ceiling hS hT hA hB hAspan hBspan hvS hvT hm₁ hm₂ hm₁v hm₂v
    (c := (-1) ^ (e + f) * c) ?_).1
  have e1 : algebraMap Lambda (FractionRing Lambda) (cellSchur S) /
        algebraMap Lambda (FractionRing Lambda) (cellSchur A) =
      (-1) ^ e * ((-1 : FractionRing Lambda) ^ e * algebraMap Lambda (FractionRing Lambda)
        (cellSchur S) / algebraMap Lambda (FractionRing Lambda) (cellSchur A)) := by
    rw [mul_div_assoc, ← mul_assoc, he, one_mul]
  rw [e1, h]
  push_cast
  rw [pow_add]
  ring

/-- **`ph:active-dichotomy` with mark factors.**  As `ordinary_active_dichotomy`, with the two coface
relations carrying the ratio `m₁ / m₂` of mark factors of ceiling at most the width. -/
theorem ordinary_active_dichotomy_marked {μ μ' : MarkedInner} {s t s' t' : ℤ}
    (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
    (hμ' : μ'.IsLegal) (hW' : μ'.W.Nonempty) (hca' : μ'.case = .a) (hph' : μ'.IsPhases s' t')
    (hr : μ'.period = μ.period) {δ ε : ℤ}
    (jk : Fin (cellProfile μ.E).1) (jk' : Fin (cellProfile μ'.E).1)
    (hjk' : properCols (cellProfile μ'.E).2 jk' = properCols (cellProfile μ.E).2 jk + ε)
    {i : ℤ} (hi0 : 0 < i) (hine : ∀ x, (cellProfile μ.E).2.xi x ≠ i)
    (hiN : i < (cellProfile μ.E).2.xi 0) (hine' : ∀ x, (cellProfile μ'.E).2.xi x ≠ i + ε)
    (hiN' : i + ε < (cellProfile μ'.E).2.xi 0) {cG cP : ℚ} {m₁ m₂ : Lambda}
    (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hm₁v : m₁ ∈ lowLetters μ.width)
    (hm₂v : m₂ ∈ lowLetters μ.width)
    (hG : cofaceG (cellProfile μ'.E).2 jk' = (cG : FractionRing Lambda) *
      (algebraMap Lambda (FractionRing Lambda) m₁ / algebraMap Lambda (FractionRing Lambda) m₂) *
      cofaceG (cellProfile μ.E).2 jk)
    (hP : cofaceP (cellProfile μ'.E).2 (i + ε) = (cP : FractionRing Lambda) *
      (algebraMap Lambda (FractionRing Lambda) m₁ / algebraMap Lambda (FractionRing Lambda) m₂) *
      cofaceP (cellProfile μ.E).2 i)
    (hvj : (μ.width : ℤ) < properCols (cellProfile μ.E).2 jk) (hvi : (μ.width : ℤ) < i)
    (hiε : (μ.width : ℤ) < i + ε) (hjε : (μ.width : ℤ) < properCols (cellProfile μ.E).2 jk + ε)
    (hw : i + properCols (cellProfile μ.E).2 jk = (μ.period + μ.width) + δ - ε) :
    (μ.period ≤ properCols (cellProfile μ.E).2 jk ∧
        μ.period ≤ properCols (cellProfile μ.E).2 jk + ε) ∨
      (μ.period ≤ i ∧ μ.period ≤ i + ε) ∨
      ((i < μ.period ∧ properCols (cellProfile μ.E).2 jk < μ.period ∧ i + ε < μ.period ∧
          properCols (cellProfile μ.E).2 jk + ε < μ.period) ∧
        ((μ.width : ℤ) < i - δ ∧ i - δ < μ.period) ∧
        ((μ.width : ℤ) < properCols (cellProfile μ.E).2 jk - δ ∧
          properCols (cellProfile μ.E).2 jk - δ < μ.period)) := by
  have hrz : (μ.period.toNat : ℤ) = μ.period :=
    Int.toNat_of_nonneg (by have := hμ.period_pos; omega)
  have hrz' : (μ'.period.toNat : ℤ) = μ.period := by
    rw [← hr]; exact Int.toNat_of_nonneg (by have := hμ'.period_pos; omega)
  obtain ⟨b, m, S, -, hS, -, hSD, hDs, hGf, hGb⟩ := ordinary_G_head_band hμ hW hca hph jk
  obtain ⟨b', m', S', -, hS', -, hSD', hDs', hGf', hGb'⟩ :=
    ordinary_G_head_band hμ' hW' hca' hph' jk'
  obtain ⟨d, l, T, -, hT, -, hTD, hDt, hPf, hPb⟩ :=
    ordinary_P_head_band hμ hW hca hph i hi0 hine hiN
  obtain ⟨d', l', T', -, hT', -, hTD', hDt', hPf', hPb'⟩ :=
    ordinary_P_head_band hμ' hW' hca' hph' (i + ε) (by omega) hine' hiN'
  -- lower bounds `v < span` from the children of the coface data
  obtain ⟨S1, A1, e1, hS1, hc1, -, -, -, -, hA1, hA1s, hG1⟩ := coface_G_child hμ.1.1 jk
  obtain ⟨S1', A1', e1', hS1', hc1', -, -, -, -, hA1', hA1s', hG1'⟩ := coface_G_child hμ'.1.1 jk'
  obtain ⟨T1, B1, f1, hT1, hd1, -, -, -, -, hB1, hB1s, hP1⟩ :=
    coface_P_child hμ.1.1 hi0 hine hiN
  obtain ⟨T1', B1', f1', hT1', hd1', -, -, -, -, hB1', hB1s', hP1'⟩ :=
    coface_P_child hμ'.1.1 (by omega : 0 < i + ε) hine' hiN'
  have sG := span_eq_of_two_quotients hS hS1 hDs hA1 hSD hA1s _ _ hGf hG1
  have sG' := span_eq_of_two_quotients hS' hS1' hDs' hA1' hSD' hA1s' _ _ hGf' hG1'
  have sP := span_eq_of_two_quotients hT hT1 hDt hB1 hTD hB1s _ _ hPf hP1
  have sP' := span_eq_of_two_quotients hT' hT1' hDt' hB1' hTD' hB1s' _ _ hPf' hP1'
  rw [hGf, hGf'] at hG
  rw [hPf, hPf'] at hP
  have eG := span_eq_of_cellSchur_eq hS' hS
    (child_equality_ceiling_signed hS' hS hDs' hDs hSD' hSD (by omega) (by omega) hm₁ hm₂
      hm₁v hm₂v _ _ hG)
  have eP := span_eq_of_cellSchur_eq hT' hT
    (child_equality_ceiling_signed hT' hT hDt' hDt hTD' hTD (by omega) (by omega) hm₁ hm₂
      hm₁v hm₂v _ _ hP)
  rw [hrz] at hGb hPb
  rw [hrz', hjk'] at hGb'
  rw [hrz'] at hPb'
  exact active_dichotomy hGb hGb' hPb hPb' (by rw [eG]) (by rw [eP]) hiε hjε hw

end SkewRibbonRecognition
