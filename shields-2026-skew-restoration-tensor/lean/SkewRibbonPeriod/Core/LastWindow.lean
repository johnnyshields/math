-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/LastWindow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/LastWindow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/LastWindow.lean (dependency closure of the cell admission)
import SkewGluing.Lines.FirstWindow
import SkewRibbonPeriod.Core.CoreDiagram

/-!
# The last window of a composite, read on its boundary words

Supports `lem:marked-core` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`).

For a legal mark `ω` of period `p` and width `w` and a connected outer `D` of span `M`, the last
`p` diagonals of `D ∘_ω E` are those of `E` on its diagonals `[w, p + w - 1]`, shifted by the origin
of the northeast cell of `D`.  Consequently, for `w < k ≤ p + w - 1`,

* `wordA_compose_last`: `A_{(M - 1) p + k}(D ∘_ω E) = A_k(E)`;
* `wordB_compose_last`: `B_{(M - 1) p + k}(D ∘_ω E) = B_k(E)`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- A window at the top: if `Y` and `X` agree up to the translation `o` on the contents `≥ c`,
then their diagonals agree there. -/
theorem diag_of_window_ge {X Y : Diagram} {o : ℤ × ℤ} {c : ℤ}
    (h : ∀ y : ℤ × ℤ, c ≤ content y → (y ∈ Y ↔ y - o ∈ X)) {k : ℤ} (hk : c ≤ k)
    (hkX : k - content o ∈ contents X) :
    diagLo Y k = diagLo X (k - content o) + o.1 ∧ diagHi Y k = diagHi X (k - content o) + o.1 := by
  have hc : content o = o.2 - o.1 := rfl
  have key : ∀ i : ℤ, (i, i + k) ∈ Y ↔ (i - o.1, (i - o.1) + (k - content o)) ∈ X := by
    intro i
    have e : ((i, i + k) : ℤ × ℤ) - o = (i - o.1, (i - o.1) + (k - content o)) := by
      ext
      · simp
      · simp only [Prod.snd_sub]; omega
    rw [← e]
    exact h _ (by simp only [content]; omega)
  constructor
  · apply diagLo_eq_of
    · rw [key]
      have := diagLo_mem hkX
      convert this using 2 <;> ring
    · intro i hi
      have := diagLo_le (D := X) (k := k - content o) ((key i).mp hi) (by ring)
      omega
  · apply diagHi_eq_of
    · rw [key]
      have := diagHi_mem hkX
      convert this using 2 <;> ring
    · intro i hi
      have := le_diagHi (D := X) (k := k - content o) ((key i).mp hi) (by ring)
      omega

section

open SkewGluing.MarkedInner

variable {ω : MarkedInner} {D : Diagram}

theorem last_window_mem (hω : ω.IsLegal) (hD : IsConnectedSkew D) {y : ℤ × ℤ}
    (hy : minContent ω.E + maxContent D * ω.period + ω.width ≤ content y) :
    y ∈ ω.compose D ↔ y - ω.origin D (ne D) ∈ ω.E := by
  have hco : content (ω.origin D (ne D)) = maxContent D * ω.period := by
    rw [content_origin, content_ne hD.2.1]
  have hwin := hω.compose_last_window hD
  have := Finset.ext_iff.mp hwin y
  simp only [Finset.mem_filter, mem_translate] at this
  constructor
  · intro hy'
    exact (this.mp ⟨hy', hy⟩).1
  · intro hy'
    refine (this.mpr ⟨hy', ?_⟩).1
    rw [content_sub, hco]
    omega

theorem diag_compose_last (hω : ω.IsLegal) (hD : IsConnectedSkew D) {j : ℤ}
    (hj0 : ω.width ≤ j) (hj : j ≤ ω.period + ω.width - 1) :
    diagLo (ω.compose D) (minContent ω.E + maxContent D * ω.period + j) =
        diagLo ω.E (minContent ω.E + j) + (ω.origin D (ne D)).1 ∧
      diagHi (ω.compose D) (minContent ω.E + maxContent D * ω.period + j) =
        diagHi ω.E (minContent ω.E + j) + (ω.origin D (ne D)).1 := by
  have hco : content (ω.origin D (ne D)) = maxContent D * ω.period := by
    rw [content_origin, content_ne hD.2.1]
  have hE := hω.1.1
  have hcE := hω.1.contents_eq
  have hkX : minContent ω.E + j ∈ contents ω.E := by
    rw [hcE, Finset.mem_Icc]
    omega
  have := diag_of_window_ge (X := ω.E) (Y := ω.compose D) (o := ω.origin D (ne D))
    (c := minContent ω.E + maxContent D * ω.period + ω.width)
    (fun y hy => last_window_mem hω hD hy) (k := minContent ω.E + maxContent D * ω.period + j)
    (by omega) (by rw [hco]; convert hkX using 1; ring)
  have e : minContent ω.E + maxContent D * ω.period + j - content (ω.origin D (ne D)) =
      minContent ω.E + j := by rw [hco]; ring
  rwa [e] at this

theorem wordA_compose_last (hω : ω.IsLegal) (hD : IsConnectedSkew D) {k : ℤ}
    (hk1 : ω.width + 1 ≤ k) (hk2 : k ≤ ω.period + ω.width - 1) :
    wordA (ω.compose D) (((span D : ℤ) - 1) * ω.period + k) = wordA ω.E k := by
  have h1 := (diag_compose_last hω hD (j := k - 1) (by omega) (by omega)).1
  have h2 := (diag_compose_last hω hD (j := k) (by omega) (by omega)).1
  have hmin := hω.minContent_compose hD
  have hsp := span_eq_of_isConnectedSkew hD
  unfold wordA bitA
  have e0 : minContent (ω.compose D) + (((span D : ℤ) - 1) * ω.period + k) =
      minContent ω.E + maxContent D * ω.period + k := by
    rw [hmin, hsp]; ring
  have e1 : minContent ω.E + maxContent D * ω.period + k - 1 =
      minContent ω.E + maxContent D * ω.period + (k - 1) := by ring
  have e2 : minContent ω.E + k - 1 = minContent ω.E + (k - 1) := by ring
  rw [e0, e1, e2, h1, h2]
  ring

theorem wordB_compose_last (hω : ω.IsLegal) (hD : IsConnectedSkew D) {k : ℤ}
    (hk1 : ω.width + 1 ≤ k) (hk2 : k ≤ ω.period + ω.width - 1) :
    wordB (ω.compose D) (((span D : ℤ) - 1) * ω.period + k) = wordB ω.E k := by
  have h1 := (diag_compose_last hω hD (j := k - 1) (by omega) (by omega)).2
  have h2 := (diag_compose_last hω hD (j := k) (by omega) (by omega)).2
  have hmin := hω.minContent_compose hD
  have hsp := span_eq_of_isConnectedSkew hD
  unfold wordB bitB
  have e0 : minContent (ω.compose D) + (((span D : ℤ) - 1) * ω.period + k) =
      minContent ω.E + maxContent D * ω.period + k := by
    rw [hmin, hsp]; ring
  have e1 : minContent ω.E + maxContent D * ω.period + k - 1 =
      minContent ω.E + maxContent D * ω.period + (k - 1) := by ring
  have e2 : minContent ω.E + k - 1 = minContent ω.E + (k - 1) := by ring
  rw [e0, e1, e2, h1, h2]
  ring

end

end SkewRibbonPeriod
