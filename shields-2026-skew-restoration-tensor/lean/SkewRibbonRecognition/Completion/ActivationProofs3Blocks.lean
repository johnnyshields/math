-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs3Blocks.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs3Blocks.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs3Blocks.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs3Flags

/-!
# The block form of the Jacobi-Trudi matrix of an ordinary source

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-activation` (`app:physical`),
the block form of the matrix of `E` relative to its mark `W`: with `B₊`, `B₋`, `C₊`, `C₋` the lists of
`TwoCopyOrdinary` and `r` the period,

* rows `τ₀ = r + s`, `τ = r + B₊`, `μ = B₋`, `λ = B₊` (`srcRow`),
* columns `π = r + C₊`, `κ = C₋`, `γ = C₊`, `t` (`srcCol`).

`ordinary_source_blocks` reindexes the full matrix `(h_{ξ_i - ζ_j})` of `E` (any letters `h`) to this
block order, so that it is the matrix `(h_{ρ x - κ y})` of the two value lists, and records the
three vanishing blocks `(μ, π)`, `(λ, π)`, `(λ, κ)` together with the identification of the three
diagonal blocks: `(τ, π)` and `(λ, γ)` are the mark block `valA`-matrix `JT(B₊, C₊)` and `(μ, κ)` is
the private block `JT(B₋, C₋)`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe

variable {μ : MarkedInner} {s t : ℤ}

/-- Row index of the block order of `E`: `τ₀`, `τ`, `μ`, `λ`. -/
abbrev SrcRowIdx (μ : MarkedInner) : Type :=
  ((Unit ⊕ Fin (ordBp μ).card) ⊕ Fin (ordBm μ).card) ⊕ Fin (ordBp μ).card

/-- Column index of the block order of `E`: `π`, `κ`, `γ`, `t`. -/
abbrev SrcColIdx (μ : MarkedInner) : Type :=
  ((Fin (ordBp μ).card ⊕ Fin (ordBm μ).card) ⊕ Fin (ordBp μ).card) ⊕ Unit

/-- The row values of `E` in block order. -/
noncomputable def srcRow (μ : MarkedInner) (s : ℤ) : SrcRowIdx μ → ℤ :=
  Sum.elim (Sum.elim (Sum.elim (fun _ => μ.period + s)
      (fun i => μ.period + decList (ordBp μ) _ i)) (fun j => decList (ordBm μ) _ j))
    (fun i => decList (ordBp μ) _ i)

/-- The column values of `E` in block order. -/
noncomputable def srcCol (μ : MarkedInner) (t : ℤ) : SrcColIdx μ → ℤ :=
  Sum.elim (Sum.elim (Sum.elim (fun i => μ.period + decList (ordCp μ t) _ i)
      (fun j => decList (ordCm μ) _ j)) (fun i => decList (ordCp μ t) _ i)) (fun _ => t)

section Blocks

variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph

theorem srcRow_range (k : ℤ) : (∃ x, srcRow μ s x = k) ↔ k ∈ betaX μ.E := by
  rw [mem_betaX_ordSource hμ hW hca hph]
  constructor
  · rintro ⟨(((u | i) | i) | i), rfl⟩
    · exact Or.inr (Or.inr (Or.inr rfl))
    · refine Or.inr (Or.inr (Or.inl ?_))
      change μ.period + _ - μ.period ∈ _
      rw [add_sub_cancel_left]; exact decList_mem _ rfl i
    · exact Or.inr (Or.inl (decList_mem _ rfl i))
    · exact Or.inl (decList_mem _ rfl i)
  · rintro (h | h | h | h)
    · obtain ⟨i, hi⟩ := exists_decList _ rfl h
      exact ⟨Sum.inr i, hi⟩
    · obtain ⟨i, hi⟩ := exists_decList _ rfl h
      exact ⟨Sum.inl (Sum.inr i), hi⟩
    · obtain ⟨i, hi⟩ := exists_decList _ rfl h
      refine ⟨Sum.inl (Sum.inl (Sum.inr i)), ?_⟩
      change μ.period + _ = k
      omega
    · exact ⟨Sum.inl (Sum.inl (Sum.inl ())), h.symm⟩

theorem srcCol_range (k : ℤ) : (∃ x, srcCol μ t x = k) ↔ k ∈ betaY μ.E := by
  have hCp := card_ordCp hμ hW hca hph
  have hCm := card_ordCm hμ hW hca hph
  rw [mem_betaY_ordSource hμ hW hca hph]
  constructor
  · rintro ⟨(((i | i) | i) | u), rfl⟩
    · refine Or.inl ?_
      change μ.period + _ - μ.period ∈ _
      rw [add_sub_cancel_left]; exact decList_mem _ hCp i
    · exact Or.inr (Or.inl (decList_mem _ hCm i))
    · exact Or.inr (Or.inr (Or.inl (decList_mem _ hCp i)))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (h | h | h | h)
    · obtain ⟨i, hi⟩ := exists_decList _ hCp h
      refine ⟨Sum.inl (Sum.inl (Sum.inl i)), ?_⟩
      change μ.period + _ = k
      omega
    · obtain ⟨i, hi⟩ := exists_decList _ hCm h
      exact ⟨Sum.inl (Sum.inl (Sum.inr i)), hi⟩
    · obtain ⟨i, hi⟩ := exists_decList _ hCp h
      exact ⟨Sum.inl (Sum.inr i), hi⟩
    · exact ⟨Sum.inr (), h.symm⟩

theorem srcRow_injective : Function.Injective (srcRow μ s) := by
  obtain ⟨hp, hm, -, -⟩ := ordLists_bounds hμ hW hca hph
  obtain ⟨hs1, hsv, -, -, -, hvr, -⟩ := ordWords hμ hW hca hph
  have ip := (decList_strictAnti (ordBp μ) rfl).injective
  have im := (decList_strictAnti (ordBm μ) rfl).injective
  have ip' : Function.Injective fun i => μ.period + decList (ordBp μ) (ordBp μ).card i :=
    fun i j h => ip (by simpa using h)
  unfold srcRow
  refine Function.Injective.sumElim (Function.Injective.sumElim (Function.Injective.sumElim
    (fun a b _ => Subsingleton.elim a b) ip' fun a b => ?_) im fun a b => ?_) ip fun a b => ?_
  · intro hh; have := hp b; omega
  · rcases a with (a | a) | a <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · have := hm b; omega
    · have := hp a; have := hm b; omega
  · rcases a with ((a | a) | a) | a <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · have := hp b; omega
    · have := hp a; have := hp b; omega
    · have := hm a; have := hp b; omega

theorem srcCol_injective : Function.Injective (srcCol μ t) := by
  have hCp := card_ordCp hμ hW hca hph
  have hCm := card_ordCm hμ hW hca hph
  obtain ⟨-, -, hp, hm⟩ := ordLists_bounds hμ hW hca hph
  obtain ⟨-, -, ht0, htv, -, hvr, -⟩ := ordWords hμ hW hca hph
  have ip := (decList_strictAnti (ordCp μ t) hCp).injective
  have im := (decList_strictAnti (ordCm μ) hCm).injective
  have ip' : Function.Injective fun i => μ.period + decList (ordCp μ t) (ordBp μ).card i :=
    fun i j h => ip (by simpa using h)
  unfold srcCol
  refine Function.Injective.sumElim (Function.Injective.sumElim (Function.Injective.sumElim
    ip' im fun a b => ?_) ip fun a b => ?_) (fun _ _ _ => Subsingleton.elim _ _) fun a b => ?_
  · have := hp a; have := hm b; omega
  · rcases a with a | a <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · have := hp a; have := hp b; omega
    · have := hm a; have := hp b; omega
  · rcases a with ((a | a) | a) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · have := hp a; omega
    · have := hm a; omega
    · have := hp a; omega

/-- **The block form of the matrix of an ordinary source.**  The full Jacobi-Trudi matrix of `E`,
for any letters `h`, reindexed to block order, is the matrix `(h_{ρ x - κ y})` of the row values
`srcRow` and column values `srcCol`.  Its blocks `(μ, π)`, `(λ, π)`, `(λ, κ)` vanish, and its
diagonal blocks are `JT(B₊, C₊)` (at `(τ, π)` and at `(λ, γ)`) and `JT(B₋, C₋)` (at `(μ, κ)`). -/
theorem ordinary_source_blocks {L : Type*} [Zero L] (h : ℕ → L) :
    ∃ (er : SrcRowIdx μ ≃ Fin ((cellProfile μ.E).1 + 1))
      (ec : SrcColIdx μ ≃ Fin ((cellProfile μ.E).1 + 1)),
      (∀ x, (cellProfile μ.E).2.xi (er x) = srcRow μ s x) ∧
      (∀ y, (cellProfile μ.E).2.zeta (ec y) = srcCol μ t y) ∧
      (fullMatrixOf h (betaDiagramOf (cellProfile μ.E).2)).submatrix er ec =
        Matrix.of fun x y => letterOf h (srcRow μ s x - srcCol μ t y) := by
  set P := (cellProfile μ.E).2 with hPdef
  obtain ⟨er, her⟩ := exists_equiv_of_values (srcRow μ s) P.xi (srcRow_injective hμ hW hca hph)
    P.xi_strictAnti.injective fun v => by
      rw [srcRow_range hμ hW hca hph, Endpoints.mem_betaX_iff]
  obtain ⟨ec, hec⟩ := exists_equiv_of_values (srcCol μ t) P.zeta (srcCol_injective hμ hW hca hph)
    P.zeta_strictAnti.injective fun v => by
      rw [srcCol_range hμ hW hca hph, Endpoints.mem_betaY_iff]
  refine ⟨er, ec, her, hec, ?_⟩
  ext x y
  simp only [Matrix.submatrix_apply, fullMatrixOf, Matrix.of_apply, betaDiagramOf, her, hec]

omit hμ hW hca hph in
/-- The vanishing blocks of the matrix of `E`: for a row `λ` (a mark row `B₊`) the columns `π`, `κ`,
and for a row `μ` (a private row `B₋`) the columns `π`. -/
theorem srcBlocks_zero {L : Type*} [Zero L] (h : ℕ → L)
    (hp : ∀ i, 1 ≤ decList (ordBp μ) (ordBp μ).card i ∧
      decList (ordBp μ) (ordBp μ).card i ≤ μ.width)
    (hm : ∀ i, (μ.width : ℤ) < decList (ordBm μ) (ordBm μ).card i ∧
      decList (ordBm μ) (ordBm μ).card i < μ.period)
    (hcp : ∀ i, 0 ≤ decList (ordCp μ t) (ordBp μ).card i ∧
      decList (ordCp μ t) (ordBp μ).card i ≤ μ.width)
    (hcm : ∀ i, (μ.width : ℤ) < decList (ordCm μ) (ordBm μ).card i ∧
      decList (ordCm μ) (ordBm μ).card i < μ.period) (hvr : (μ.width : ℤ) < μ.period) :
    (∀ i j, letterOf h (srcRow μ s (Sum.inl (Sum.inr i)) -
        srcCol μ t (Sum.inl (Sum.inl (Sum.inl j)))) = 0) ∧
    (∀ i j, letterOf h (srcRow μ s (Sum.inr i) -
        srcCol μ t (Sum.inl (Sum.inl (Sum.inl j)))) = 0) ∧
    (∀ i j, letterOf h (srcRow μ s (Sum.inr i) -
        srcCol μ t (Sum.inl (Sum.inl (Sum.inr j)))) = 0) := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩ <;> apply letterOf_of_neg <;>
    simp only [srcRow, srcCol, Sum.elim_inl, Sum.elim_inr]
  · have := hm i; have := hcp j; omega
  · have := hp i; have := hcp j; omega
  · have := hp i; have := hcm j; omega

end Blocks

end SkewRibbonRecognition
