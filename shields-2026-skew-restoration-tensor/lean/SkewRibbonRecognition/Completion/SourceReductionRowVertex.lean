-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionRowVertex.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionRowVertex.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionRowVertex.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionTightRows
import SkewRibbonRecognition.Completion.SourceReductionBlockPos

/-!
# The native vertex of a marked position

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): for a port value `X ≤ M` and a marked position `a`, the native position
`a_X + a` of the sorted row (respectively column) list exists, is tight for `2X`, and carries the
label `B₊_a + r X` (respectively `C₊_a + r X`) (`native_row_vertex`, `native_col_vertex`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

section rowVertex

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm)

include d in
theorem chain_card_le {X M : ℕ} (hXM : X ≤ M) :
    (chainUnion (nativeBlock r Bp Bm) (2 * X)).card + Bp.card ≤
      (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card := by
  rw [← card_chain_succ d X]
  refine Finset.card_le_card ?_
  intro x hx
  obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
  exact Finset.mem_biUnion.2 ⟨a, Finset.mem_range.2 (by have := Finset.mem_range.1 ha; omega), hxa⟩

include d in
/-- **The tight native row vertex of a marked position.** -/
theorem native_row_vertex (hr : 0 < r) {X M : ℕ} (hXM : X ≤ M) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k) (a : Fin Bp.card) :
    ∃ q : Fin k, (q : ℕ) = (chainUnion (nativeBlock r Bp Bm) (2 * X)).card + a ∧
      (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI q =
        Bp.orderEmbOfFin rfl a + r * X ∧
      pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI q) = 2 * (X : ℤ) := by
  have hle := chain_card_le d hXM
  have ha := a.2
  have hq : (chainUnion (nativeBlock r Bp Bm) (2 * X)).card + a < k := by omega
  refine ⟨⟨_, hq⟩, rfl, native_emb_block d hXM hI _ a rfl, ?_⟩
  exact (tight_row_native_iff d hXM hI _).2 ⟨a, rfl⟩

include d in
/-- **The tight native column vertex of a marked position.** -/
theorem native_col_vertex (hr : 0 < r) {X M : ℕ} (hXM : X ≤ M) {k : ℕ}
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k) (a : Fin Cp.card) :
    ∃ q : Fin k, (q : ℕ) = (chainUnion (nativeBlock r Bp Bm) (2 * X)).card + a ∧
      (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).orderEmbOfFin hC q =
        Cp.orderEmbOfFin rfl a + r * X ∧
      pot r v ((chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).orderEmbOfFin hC q) = 2 * (X : ℤ) := by
  have hle := chain_card_le d hXM
  have hce := chain_card_eq d (2 * M + 1)
  have ha := a.2
  have hq : (chainUnion (nativeBlock r Bp Bm) (2 * X)).card + a < k := by
    have := d.hcp; omega
  refine ⟨⟨_, hq⟩, rfl, native_emb_block_col d hXM hC _ a rfl, ?_⟩
  exact (tight_col_native_iff d hXM hC _).2 ⟨a, rfl⟩

end rowVertex

end SkewRibbonRecognition
