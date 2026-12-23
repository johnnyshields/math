-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/TwoCopyAreaD.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/TwoCopyAreaD.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/TwoCopyAreaD.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.TwoCopyComparison

/-!
# `|Z| ≤ |E|` for a type-(d) mark

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation` ("the exact
composition area law gives `|Z| < |E|`").  A skew `V` with a horizontal domino has one in its last
row carrying a horizontal domino, and there the diagonals of both cells end in that row.  The
type-(d) copy origins at the domino are then `c v` and `(c + 1) v`, so a translate of
`Z = Row₂ ∘_μ J` sits inside `E = V ∘_μ J`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **A horizontal domino in the last row that has one, whose two diagonals end there.** -/
theorem exists_domino_diagHi {V : Diagram} (hV : IsSkew V) (hd : ∃ d ∈ V, d + (0, 1) ∈ V) :
    ∃ d ∈ V, d + (0, 1) ∈ V ∧ diagHi V (content d) = d.1 ∧ diagHi V (content d + 1) = d.1 := by
  classical
  obtain ⟨d0, hd0⟩ := hd
  let Dom := V.filter fun d => d + (0, 1) ∈ V
  have hne : Dom.Nonempty := ⟨d0, Finset.mem_filter.2 hd0⟩
  obtain ⟨d, hdD, hmax⟩ := Finset.exists_max_image Dom Prod.fst hne
  obtain ⟨hdV, hdV'⟩ := Finset.mem_filter.1 hdD
  have key : ∀ k : ℤ, 1 ≤ k → ∀ e : ℤ, e = 0 ∨ e = 1 → (d.1 + k, d.2 + e + k) ∈ V → False := by
    intro k hk e he hy
    have h1 : (d.1 + 1, d.2) ∈ V := hV d hdV _ hy (by omega) (by omega) _ (by
      simp only [Finset.mem_Icc]; omega) _ (by simp only [Finset.mem_Icc]; omega)
    have h2 : (d.1 + 1, d.2 + 1) ∈ V := hV d hdV _ hy (by omega) (by omega) _ (by
      simp only [Finset.mem_Icc]; omega) _ (by simp only [Finset.mem_Icc]; omega)
    have h3 : ((d.1 + 1, d.2) : ℤ × ℤ) ∈ Dom := by
      refine Finset.mem_filter.2 ⟨h1, ?_⟩
      simpa using h2
    have := hmax _ h3
    simp only at this
    omega
  refine ⟨d, hdV, hdV', ?_, ?_⟩
  · refine diagHi_eq_of (k := content d) (l := d.1) (by simpa [content] using hdV) ?_
    intro i hi
    by_contra hlt
    push Not at hlt
    exact key (i - d.1) (by omega) 0 (Or.inl rfl) (by
      have : (i, i + content d) = (d.1 + (i - d.1), d.2 + 0 + (i - d.1)) := by
        simp only [content]; ext <;> simp <;> omega
      rwa [this] at hi)
  · have hd' : (d.1, d.1 + (content d + 1)) ∈ V := by
      have : (d.1, d.1 + (content d + 1)) = d + (0, 1) := by
        simp only [content]; ext <;> simp <;> omega
      rwa [this]
    refine diagHi_eq_of (k := content d + 1) (l := d.1) hd' ?_
    intro i hi
    by_contra hlt
    push Not at hlt
    exact key (i - d.1) (by omega) 1 (Or.inr rfl) (by
      have : (i, i + (content d + 1)) = (d.1 + (i - d.1), d.2 + 1 + (i - d.1)) := by
        simp only [content]; ext <;> simp <;> omega
      rwa [this] at hi)

theorem diagHi_row2_zero : diagHi row2 0 = 0 :=
  diagHi_eq_of (D := row2) (k := 0) (l := 0) (by simp [row2]) (by
    intro i hi
    simp only [row2, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hi
    omega)

theorem diagHi_row2_one : diagHi row2 1 = 0 :=
  diagHi_eq_of (D := row2) (k := 1) (l := 0) (by simp [row2]) (by
    intro i hi
    simp only [row2, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hi
    omega)

/-- **`|Z| ≤ |E|` for a type-(d) mark.**  A skew `V` with a horizontal domino places a translate of
`Z = Row₂ ∘_μ J` inside `E = V ∘_μ J`. -/
theorem card_twoCopy_le_d {μ : MarkedInner} (hcd : μ.case = .d) {V : Diagram} (hV : IsSkew V)
    (hVn : V.Nonempty) (hd : ∃ d ∈ V, d + (0, 1) ∈ V) :
    (twoCopy μ).card ≤ (μ.compose V).card := by
  obtain ⟨d, hdV, hdV', hh0, hh1⟩ := exists_domino_diagHi hV hd
  have hrow : row2.Nonempty := ⟨(0, 0), by simp [row2]⟩
  have orig : ∀ (D : Diagram) (x : ℤ × ℤ), μ.origin D x =
      content x • μ.v - (diagHi D (content x) - x.1) • eCell := by
    intro D x; unfold MarkedInner.origin; rw [hcd]
  have o0 : μ.origin V d = content d • μ.v := by
    rw [orig, hh0]; simp
  have o1 : μ.origin V (d + (0, 1)) = (content d + 1) • μ.v := by
    have hc : content (d + (0, 1)) = content d + 1 := by simp only [content]; simp; ring
    rw [orig, hc, hh1]; simp
  have r0 : μ.origin row2 (0, 0) = (0 : ℤ × ℤ) := by
    rw [orig]; simp [content, diagHi_row2_zero]
  have r1 : μ.origin row2 (0, 1) = μ.v := by
    have hc : content ((0 : ℤ), (1 : ℤ)) = 1 := by simp [content]
    rw [orig, hc, diagHi_row2_one]; simp
  have sub : SkewGluing.translate (content d • μ.v) (twoCopy μ) ⊆ μ.compose V := by
    intro y hy
    rw [mem_translate] at hy
    change y - _ ∈ μ.compose row2 at hy
    rw [MarkedInner.mem_compose hrow] at hy
    rw [MarkedInner.mem_compose hVn]
    rcases hy with ⟨x, hx, hxE⟩ | ⟨x, hx, hS, -⟩
    · left
      refine ⟨d + x, ?_, ?_⟩
      · simp only [row2, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rw [show d + ((0 : ℤ), (0 : ℤ)) = d from add_zero d]; exact hdV
        · exact hdV'
      · rw [mem_translate] at hxE ⊢
        simp only [row2, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rw [show d + ((0 : ℤ), (0 : ℤ)) = d from add_zero d, o0]
          rw [r0] at hxE
          convert hxE using 1
          simp
        · rw [o1]
          rw [r1] at hxE
          convert hxE using 1
          rw [add_smul, one_smul]; abel
    · exfalso
      unfold MarkedInner.SameRibbon at hS
      have := hS.1
      simp only [row2, Finset.mem_insert, Finset.mem_singleton] at hx this
      rcases hx with rfl | rfl <;> simp at this
  calc (twoCopy μ).card = (SkewGluing.translate (content d • μ.v) (twoCopy μ)).card :=
        (card_translate' _ _).symm
    _ ≤ _ := Finset.card_le_card sub

end SkewRibbonRecognition
