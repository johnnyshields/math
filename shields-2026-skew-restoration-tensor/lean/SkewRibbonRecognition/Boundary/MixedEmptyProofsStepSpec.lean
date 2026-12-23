-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsStepSpec.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsStepSpec.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsStepSpec.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsStepConst
import SkewRibbonRecognition.Cofaces.RowRecordCofaceF

/-!
# The terminal reader over the fraction field of `Λ`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the formulas `rt:mixed-source-normalization` and
`rt:mixed-terminal-reader`, at the generic letters.

* `hF`: the letters `h_m = hh m` in the fraction field of `Λ`, zero for `m < 0`.
* `mixed_terminal_reader_F`: for the actual source `E = V ∘_μ J` of a legal mixed (d) finer, the
  enumerations of `exists_elim_data` satisfy `rt:mixed-terminal-reader` at the letters `hF` with
  no hypothesis on `det D_0`, `G_0`, `A_0`, which are nonzero by `mixed_consts_ne_zero`, and for
  every readable replacement row `r (M - d) + β`.  The enumerations are exported with their
  defining properties.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix Finset SkewGluing Comparison

theorem hF_zero : hF 0 = 1 := by simp [hF]

section Spec

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ}
  (hph : μ.HasPhases s t) {V : Diagram} (hV : IsConnectedSkew V)
include hl hc hph hV

open scoped Classical in
/-- **`rt:mixed-terminal-reader` at the generic letters.** -/
theorem mixed_terminal_reader_F :
    ∃ (n q : ℕ) (bph cph : Fin q → ℤ) (xlow : Fin n → Fin (span V))
      (ycol : Fin (n + 1) → Fin (span V)) (αkD : {i // bph i ≤ (μ.width : ℤ)} ≃
        {j // cph j ≤ (μ.width : ℤ)}) (ε : ℤˣ) (top : Fin (betaX (μ.compose V)).card),
      Function.Injective bph ∧ Function.Injective cph ∧
      (∀ x, (∃ i, bph i = x) ↔ ((x ∈ markRows μ ∧ x ≠ μ.width) ∨ x ∈ privRows μ)) ∧
      (∀ x, (∃ i, cph i = x) ↔ ((x ∈ markCols μ t ∧ x ≠ s) ∨ x ∈ privCols μ)) ∧
      Function.Injective xlow ∧
      (∀ x : ℤ, (∃ i, (xlow i : ℤ) = x) ↔ (x ∈ betaX V ∧ x ≠ (span V : ℤ))) ∧
      Function.Injective ycol ∧ (∀ y : ℤ, (∃ i, (ycol i : ℤ) = y) ↔ y ∈ betaY V) ∧
      (betaX (μ.compose V)).orderEmbOfFin rfl top = μ.period * ((span V : ℕ) : ℤ) + μ.width ∧
      ∀ (β : ℤ) (d : ℕ) (_ : β < μ.period) (_ : d = 0 → β ≤ μ.width),
      ∑ p' : Fin (betaX (μ.compose V)).card,
        hF (μ.period * (((span V : ℕ) : ℤ) - d) + β -
          (betaY (μ.compose V)).orderEmbOfFin (card_eq_src hl hV) p') *
        adjugate (Matrix.of fun p p' : Fin (betaX (μ.compose V)).card =>
            hF ((betaX (μ.compose V)).orderEmbOfFin rfl p -
              (betaY (μ.compose V)).orderEmbOfFin (card_eq_src hl hV) p')) p' top =
      (ε : FractionRing Lambda) * ((constBlock hF bph cph).det ^ (span V) *
          (capBlock hF μ.width bph cph αkD).det) *
        (coeff 0 (elimSchur hF μ.period bph cph μ.width t s β d 0 1)) ^ (span V) *
        (tauOf (elimSchur hF μ.period bph cph μ.width t s β d)) ^ n *
        ∑ i : Fin (n + 1),
          residual (elimSchur hF μ.period bph cph μ.width t s β d) (span V) (ycol i) *
            adjugate (jmat (tOf (elimSchur hF μ.period bph cph μ.width t s β d))
              (xiV (span V) xlow) (fun j => (ycol j : ℤ))) i 0 := by
  have hv := width_mem_markRows hl hc hph
  obtain ⟨n, q, bph, cph, xlow, ycol, σ, αkD, αrD, hbi, hci, hbph, hcph, hx, hxlow, hyi, hycol⟩ :=
    exists_elim_data hl hc hph hV hv
  obtain ⟨ε, top, htop, hmain⟩ := mixed_elim_actual (K := FractionRing Lambda) hl hc hph hV
    (M := span V) rfl bph cph hbi hci hbph hcph hv xlow hx hxlow ycol hyi hycol σ αkD αrD
  refine ⟨n, q, bph, cph, xlow, ycol, αkD, ε, top, hbi, hci, hbph, hcph, hx, hxlow, hyi, hycol,
    htop, fun β d hβ hdβ => ?_⟩
  obtain ⟨hD, hG, hA⟩ := mixed_consts_ne_zero hl hc hph bph cph hbi hci hbph hcph β d
  have := hmain hF (fun m hm => hF_neg hm) β d hβ hdβ hD hG hA
  rw [det_updateRow_eq_adjugate, det_updateRow_eq_adjugate] at this
  exact this

end Spec

end SkewRibbonRecognition
