-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionBridgeEPorts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionBridgeEPorts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionBridgeEPorts.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionBridgeESets
import SkewRibbonRecognition.Cofaces.FixedSystem

/-!
# The coarse ports of the composed source

Formalizes the port lists of the bordered matrix of `shields-2026-skew-ribbon-recognition.tex`
(`rt:principal-star`, "The actual source blocks and endpoint records"): the coarse rows and
columns `X_V`, `Y_V` of a connected diagram `V`, listed increasingly as natural numbers
(`portXs`, `portYs`, both indexed by `Fin #X_V`).  They are injective, bounded by the span `M`,
the position `0` is a column port and the position `M` a row port.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Finset

/-- The coarse rows `x ∈ X_V` in increasing order, as natural numbers. -/
noncomputable def portXs (V : Diagram) : Fin (betaX V).card → ℕ := fun a =>
  ((betaX V).orderEmbOfFin rfl a).toNat

/-- The coarse columns `y ∈ Y_V` in increasing order, as natural numbers. -/
noncomputable def portYs (V : Diagram) : Fin (betaX V).card → ℕ := fun b =>
  ((betaY V).orderEmbOfFin (card_betaX_eq_betaY V).symm b).toNat

section ports

variable {V : Diagram} (hV : IsConnectedSkew V)
include hV

theorem portXs_cast (a : Fin (betaX V).card) :
    ((portXs V a : ℕ) : ℤ) = (betaX V).orderEmbOfFin rfl a := by
  have := ((mem_betaX_iff_Xw hV _).1 ((betaX V).orderEmbOfFin_mem rfl a)).1
  unfold portXs; omega

theorem portYs_cast (a : Fin (betaX V).card) :
    ((portYs V a : ℕ) : ℤ) = (betaY V).orderEmbOfFin (card_betaX_eq_betaY V).symm a := by
  have := ((mem_betaY_iff_Yw hV _).1 ((betaY V).orderEmbOfFin_mem (card_betaX_eq_betaY V).symm a)).1
  unfold portYs; omega

theorem portXs_mem (a : Fin (betaX V).card) : ((portXs V a : ℕ) : ℤ) ∈ betaX V := by
  rw [portXs_cast hV]; exact (betaX V).orderEmbOfFin_mem rfl a

theorem portYs_mem (a : Fin (betaX V).card) : ((portYs V a : ℕ) : ℤ) ∈ betaY V := by
  rw [portYs_cast hV]; exact (betaY V).orderEmbOfFin_mem (card_betaX_eq_betaY V).symm a

theorem portXs_le (a : Fin (betaX V).card) : portXs V a ≤ span V := by
  have := ((mem_betaX_iff_Xw hV _).1 (portXs_mem hV a)).2.1
  omega

theorem portYs_le (a : Fin (betaX V).card) : portYs V a ≤ span V := by
  have := ((mem_betaY_iff_Yw hV _).1 (portYs_mem hV a)).2.1
  omega

theorem portXs_injective : Function.Injective (portXs V) := fun a b h => by
  have := congrArg (Nat.cast : ℕ → ℤ) h
  rw [portXs_cast hV, portXs_cast hV] at this
  exact ((betaX V).orderEmbOfFin rfl).injective this

theorem portYs_injective : Function.Injective (portYs V) := fun a b h => by
  have := congrArg (Nat.cast : ℕ → ℤ) h
  rw [portYs_cast hV, portYs_cast hV] at this
  exact ((betaY V).orderEmbOfFin (card_betaX_eq_betaY V).symm).injective this

theorem exists_portXs {x : ℤ} (hx : x ∈ betaX V) : ∃ a, ((portXs V a : ℕ) : ℤ) = x := by
  have : x ∈ Set.range ((betaX V).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨a, rfl⟩ := this
  exact ⟨a, portXs_cast hV a⟩

theorem exists_portYs {x : ℤ} (hx : x ∈ betaY V) : ∃ a, ((portYs V a : ℕ) : ℤ) = x := by
  have : x ∈ Set.range ((betaY V).orderEmbOfFin (card_betaX_eq_betaY V).symm) := by
    rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨a, rfl⟩ := this
  exact ⟨a, portYs_cast hV a⟩

theorem span_mem_betaX_of_connected : (span V : ℤ) ∈ betaX V :=
  (mem_betaX_iff_Xw hV _).2 ⟨span_pos hV, le_rfl, Xw_span (span_pos hV)⟩

theorem zero_mem_betaY_of_connected : (0 : ℤ) ∈ betaY V :=
  (mem_betaY_iff_Yw hV _).2 ⟨le_rfl, by have := span_pos hV; omega, Yw_zero V⟩

theorem exists_portYs_zero : ∃ y0, portYs V y0 = 0 := by
  obtain ⟨a, ha⟩ := exists_portYs hV (zero_mem_betaY_of_connected hV)
  exact ⟨a, by exact_mod_cast ha⟩

theorem exists_portXs_span : ∃ x0, portXs V x0 = span V := by
  obtain ⟨a, ha⟩ := exists_portXs hV (span_mem_betaX_of_connected hV)
  exact ⟨a, by exact_mod_cast ha⟩

theorem portXs_nonempty : Nonempty (Fin (betaX V).card) := by
  obtain ⟨a, -⟩ := exists_portXs hV (span_mem_betaX_of_connected hV)
  exact ⟨a⟩

end ports

end SkewRibbonRecognition
