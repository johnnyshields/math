-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionSelectors.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionSelectors.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionSelectors.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionBilinear

/-!
# The native selectors of the four channels

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "All four channels and
the tail observation"): "Otherwise the same marked-path argument, with a local native selector in
place of one port, gives total depth `d` in each channel."  For a native vertex `p` of even
potential, the cleared selector row `(adj N)(p, i)` on the native vertices (zero on the ports) is a
`RowVec` of weight `ρ_p`, and the cleared selector column `(adj N)(j, q)` is a `ColVec` of weight
`ρ_q` (`selectorRow`, `selectorCol`).  Their leading forms are divisible by `C^e` whenever those of
the marked adjugate entries are (`selectorRow_top_div`, `selectorCol_top_div`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix SkewGluing SkewRibbonRecognition.Comparison

section selectors

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {r v : ℤ} {tg : ℕ+} {lam c0 : ℤ} {N : Matrix ι ι Lambda} {P : Matrix κ ι Lambda}
  {Q0 : Matrix ι κ Lambda} {Kr : Matrix (ι ⊕ κ) (ι ⊕ κ) Lambda} {ρ : ι → ℤ} {πr πc : κ → ℤ}

/-- The cleared selector row of the native vertex `p`: `(adj N)(p, i)` on the native vertices. -/
noncomputable def selectorRow (N : Matrix ι ι Lambda) (p : ι) : ι ⊕ κ → Lambda :=
  Sum.elim (fun i => (Matrix.adjugate N) p i) (fun _ => 0)

/-- The cleared selector column of the native vertex `q`: `(adj N)(j, q)` on the native
vertices. -/
noncomputable def selectorCol (N : Matrix ι ι Lambda) (q : ι) : ι ⊕ κ → Lambda :=
  Sum.elim (fun j => (Matrix.adjugate N) j q) (fun _ => 0)

variable (G : GradedKernel r v tg lam c0 N P Q0 Kr ρ πr πc)

include G in
/-- **The native selector row is a row.** -/
theorem selectorRow_rowVec {p : ι} (hp : ρ p % 2 = 0) : RowVec G (selectorRow N p) (ρ p) := by
  have hl := G.lam_even
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rcases a with i | x
    · simpa [selectorRow] using ZDeg.inv_entry (w := pivW r v) N ρ ρ G.hN rfl p i
    · simp only [selectorRow, Sum.elim_inr]; exact ZDeg.zero _
  · rcases a with i | x
    · simp only [selectorRow, Sum.elim_inl, Sum.elim_inl]
      by_cases hi : ρ i % 2 = 0
      · exact (G.dh_adj_strict hi hp).mono (by omega)
      · have := (G.dh_adj_weak p i).of_even_odd
          (EvenW.dh' tg (EvenW.adjugate N G.eN p i)) (by omega)
        exact this.mono (by omega)
    · simp only [selectorRow, Sum.elim_inr, map_zero]; exact ZDeg.zero _

include G in
/-- **The native selector column is a column.** -/
theorem selectorCol_colVec {q : ι} (hq : ρ q % 2 = 0) : ColVec G (selectorCol N q) (ρ q) := by
  have hl := G.lam_even
  refine ⟨fun b => ?_, fun b => ?_⟩
  · rcases b with j | y
    · simpa [selectorCol] using ZDeg.inv_entry (w := pivW r v) N ρ ρ G.hN rfl j q
    · simp only [selectorCol, Sum.elim_inr]; exact ZDeg.zero _
  · rcases b with j | y
    · simp only [selectorCol, Sum.elim_inl]
      by_cases hj : ρ j % 2 = 0
      · exact (G.dh_adj_strict hq hj).mono (by omega)
      · have := (G.dh_adj_weak j q).of_even_odd
          (EvenW.dh' tg (EvenW.adjugate N G.eN j q)) (by omega)
        exact this.mono (by omega)
    · simp only [selectorCol, Sum.elim_inr, map_zero]; exact ZDeg.zero _

variable (Cd : Lambda) (e : ℕ)
  (hadj : ∀ c i : ι, ∃ E : Lambda, ρ c % 2 = 0 → ρ i % 2 = 0 →
    ztop (pivW r v) (ρ c - ρ i) ((Matrix.adjugate N) c i) = Cd ^ e * E)

include G hadj in
/-- **The leading form of the selector row is divisible by `C^e`.** -/
theorem selectorRow_top_div {p : ι} (hp : ρ p % 2 = 0) (a : ι ⊕ κ) :
    ∃ E : Lambda, ztop (pivW r v) (ρ p - Sum.elim ρ πr a) (selectorRow N p a) = Cd ^ e * E := by
  rcases a with i | x
  · simp only [selectorRow, Sum.elim_inl]
    by_cases hi : ρ i % 2 = 0
    · obtain ⟨E, hE⟩ := hadj p i
      exact ⟨E, hE hp hi⟩
    · refine ⟨0, ?_⟩
      rw [mul_zero]
      have := (ZDeg.inv_entry (w := pivW r v) N ρ ρ G.hN rfl p i).of_even_odd
        (EvenW.adjugate N G.eN p i) (by omega)
      exact ztop_eq_zero_of_zdeg_lt this (by omega)
  · refine ⟨0, ?_⟩
    simp only [selectorRow, Sum.elim_inr]
    rw [mul_zero]; exact ztop_zero _

include G hadj in
/-- **The leading form of the selector column is divisible by `C^e`.** -/
theorem selectorCol_top_div {q : ι} (hq : ρ q % 2 = 0) (b : ι ⊕ κ) :
    ∃ E : Lambda, ztop (pivW r v) (Sum.elim ρ πc b - ρ q) (selectorCol N q b) = Cd ^ e * E := by
  rcases b with j | y
  · simp only [selectorCol, Sum.elim_inl]
    by_cases hj : ρ j % 2 = 0
    · obtain ⟨E, hE⟩ := hadj j q
      exact ⟨E, hE hj hq⟩
    · refine ⟨0, ?_⟩
      rw [mul_zero]
      have := (ZDeg.inv_entry (w := pivW r v) N ρ ρ G.hN rfl j q).of_even_odd
        (EvenW.adjugate N G.eN j q) (by omega)
      exact ztop_eq_zero_of_zdeg_lt this (by omega)
  · refine ⟨0, ?_⟩
    simp only [selectorCol, Sum.elim_inr]
    rw [mul_zero]; exact ztop_zero _

end selectors

end SkewRibbonRecognition
