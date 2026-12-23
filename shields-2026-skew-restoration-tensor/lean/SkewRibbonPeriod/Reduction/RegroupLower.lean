-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/RegroupLower.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/RegroupLower.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/RegroupLower.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RegroupIdentity

/-!
# The lower copy of a regrouped row

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:regroup`), the computation of the marked copy of `G = V_B ∘_ω E` for a
row `V_B`: only the first and last copies of `E` meet, so the lower copy of the regrouped mark is
a translate of `W`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

variable {ω : MarkedInner} {V : Diagram}

theorem content_mem_E (hω : ω.IsLegal) {y : ℤ × ℤ} (hy : y ∈ ω.E) :
    minContent ω.E ≤ content y ∧ content y ≤ minContent ω.E + ω.period + ω.width - 1 := by
  have := hω.1.contents_eq
  have h := content_mem_contents hy
  rw [this, Finset.mem_Icc] at h
  exact h

/-- The cells of `ω ∘ V` for an ordinary mark and a row `V = {x₀ + j (0,1) : j < B}`. -/
theorem mem_compose_row (hω : ¬ ω.case.IsMixed) {x₀ : ℤ × ℤ} {B : ℕ} (hB : 0 < B)
    (hV : ∀ x, x ∈ V ↔ ∃ j : ℕ, j < B ∧ x = x₀ + (0, (j : ℤ))) {y : ℤ × ℤ} :
    y ∈ ω.compose V ↔ ∃ j : ℕ, j < B ∧ y - (ω.lat x₀ + (j : ℤ) • ω.v) ∈ ω.E := by
  have hVne : V.Nonempty := ⟨x₀, (hV x₀).2 ⟨0, hB, by simp⟩⟩
  rw [mem_compose hVne]
  have hnr : ∀ d, ¬ ω.SameRibbon V d := by
    intro d h
    unfold MarkedInner.SameRibbon at h
    unfold AttachCase.IsMixed at hω
    cases hc : ω.case <;> simp_all
  simp only [hnr, false_and, and_false, mem_translate]
  simp only [exists_false, or_false]
  constructor
  · rintro ⟨d, hd, h⟩
    obtain ⟨j, hj, rfl⟩ := (hV d).1 hd
    refine ⟨j, hj, ?_⟩
    rw [origin_eq_lat hω] at h
    convert h using 2
    unfold lat
    ext <;> simp [content, eCell] <;> ring
  · rintro ⟨j, hj, h⟩
    refine ⟨x₀ + (0, (j : ℤ)), (hV _).2 ⟨j, hj, rfl⟩, ?_⟩
    rw [origin_eq_lat hω]
    convert h using 2
    unfold lat
    ext <;> simp [content, eCell] <;> ring

/-- **Lower copy of a regrouped row.**  For a legal nonempty ordinary mark `ω` and a row `V` of `B`
cells starting at `x₀`, the lower copy of `regroupMark ω V` is `W` translated by `L_ω(x₀)`. -/
theorem lower_copy_regroup (hω : ω.IsLegal) (hW : ω.W.Nonempty) (hord : ¬ ω.case.IsMixed)
    {x₀ : ℤ × ℤ} {B : ℕ} (hB : 0 < B)
    (hV : ∀ x, x ∈ V ↔ ∃ j : ℕ, j < B ∧ x = x₀ + (0, (j : ℤ)))
    (hvH : vH V = (0, (B : ℤ))) :
    (regroupMark ω V).W = translate (ω.lat x₀) ω.W := by
  have hWE := hω.W_eq_fullIntersection hW
  have hq := hω.period_pos
  have hwq := hω.2.2.1.2
  have hlatv : ω.lat (vH V) = (B : ℤ) • ω.v := by
    rw [hvH]; unfold lat; ext <;> simp [content] <;> ring
  have key : ∀ y : ℤ × ℤ, y ∈ (regroupMark ω V).W ↔ y ∈ translate (ω.lat x₀) ω.W := by
    intro y
    simp only [regroupMark, Finset.mem_filter, mem_translate, hlatv]
    rw [hWE]
    simp only [fullIntersection, Finset.mem_filter]
    show (y ∈ ω.compose V ∧ y + (B : ℤ) • ω.v ∈ ω.compose V) ↔ _
    rw [mem_compose_row hord hB hV, mem_compose_row hord hB hV]
    have hv : content ω.v = ω.period := rfl
    constructor
    · rintro ⟨⟨j, hj, h1⟩, ⟨j', hj', h2⟩⟩
      -- z = y - lat x₀; z ∈ E + j v and z ∈ E + (j' - B) v
      have c1 := content_mem_E hω h1
      have c2 := content_mem_E hω h2
      simp only [content_sub, content_add, content_smul, hv] at c1 c2
      have hl : content (ω.lat x₀) = content (ω.lat x₀) := rfl
      have hB1 : (B : ℤ) * ω.period = (B : ℤ) * ω.period := rfl
      have hj0 : j = 0 ∧ j' = B - 1 := by
        by_contra hne
        have hjj : (j : ℤ) ≥ 0 := by positivity
        have : (j : ℤ) - ((j' : ℤ) - B) ≥ 2 ∨ (j' : ℤ) - B ≥ (j : ℤ) ∨ (j : ℤ) - ((j' : ℤ) - B) ≤ 0 ∨
            ((j : ℤ) - ((j' : ℤ) - B) = 1 ∧ ¬ (j = 0 ∧ j' = B - 1)) := by omega
        rcases this with h | h | h | ⟨h, h'⟩
        · nlinarith
        · omega
        · omega
        · omega
      obtain ⟨rfl, hj'⟩ := hj0
      refine ⟨?_, ?_⟩
      · simpa using h1
      · have hb : ((B - 1 : ℕ) : ℤ) = (B : ℤ) - 1 := by omega
        rw [hj', hb] at h2
        convert h2 using 2
        ext <;> simp <;> ring
    · rintro ⟨h1, h2⟩
      refine ⟨⟨0, hB, by simpa using h1⟩, ⟨B - 1, by omega, ?_⟩⟩
      have hb : ((B - 1 : ℕ) : ℤ) = (B : ℤ) - 1 := by omega
      rw [hb]
      convert h2 using 2
      ext <;> simp <;> ring
  exact Finset.ext key

/-- **Condition II for the regrouped row.**  The regrouped mark has the width of `ω` and period
`B p`, so `0 ≤ w < B p`. -/
theorem narrow_regroup (hω : ω.IsLegal) (hW : ω.W.Nonempty) (hord : ¬ ω.case.IsMixed)
    {x₀ : ℤ × ℤ} {B : ℕ} (hB : 0 < B)
    (hV : ∀ x, x ∈ V ↔ ∃ j : ℕ, j < B ∧ x = x₀ + (0, (j : ℤ)))
    (hvH : vH V = (0, (B : ℤ))) :
    (regroupMark ω V).width = ω.width ∧ (regroupMark ω V).period = (B : ℤ) * ω.period ∧
      (regroupMark ω V).IsNarrow := by
  have hq := hω.period_pos
  have hwq := hω.2.2.1.2
  have hW' := lower_copy_regroup hω hW hord hB hV hvH
  have hw : (regroupMark ω V).width = ω.width := by
    unfold width; rw [hW', span_translate]
  have hp : (regroupMark ω V).period = (B : ℤ) * ω.period := by
    change content (ω.lat (vH V)) = _
    rw [hvH]; unfold lat; simp [content]
    rw [show ω.period = ω.v.2 - ω.v.1 from rfl]; ring
  refine ⟨hw, hp, by rw [hw]; positivity, ?_⟩
  rw [hw, hp]
  have : (1 : ℤ) ≤ B := by exact_mod_cast hB
  nlinarith

end SkewRibbonPeriod
