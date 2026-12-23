-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionTightRows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionTightRows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionTightRows.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionPortBlock
import SkewRibbonRecognition.Completion.SourceReductionBridgeEPorts

/-!
# The tight vertices of a port

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): at the extreme the weight-zero part of the cleared kernel entry runs over the tight pairs
of vertices, those with potential `ρ' a = π_r x`.  For the native source (`ρ = pot`, `π_r x =
2 xs x`) the tight rows of a port `x` with `xs x = X` are exactly the marked-block native positions
`a_X + a` (`a < |B₊|`) together with the port `x` itself (`tight_row_native_iff`,
`tight_row_port_iff`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

section tight

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm)

include d in
/-- A native position is tight for the port value `2X` exactly when it lies in the marked block. -/
theorem tight_row_native_iff {X M : ℕ} (hXM : X ≤ M) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k) (c : Fin k) :
    pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI c) = 2 * (X : ℤ) ↔
      ∃ a : Fin Bp.card, (c : ℕ) = (chainUnion (nativeBlock r Bp Bm) (2 * X)).card + a := by
  have h := natBlock_eq_iff d hXM hI c
  have hc := natBlock_cast d M hI c
  have e : pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI c) =
      2 * (X : ℤ) ↔ natBlock r v Bp Bm M hI c = 2 * X := by
    rw [← hc]; constructor <;> intro h' <;> omega
  rw [e, h]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨(c : ℕ) - (chainUnion (nativeBlock r Bp Bm) (2 * X)).card, by omega⟩, by
      simp only; omega⟩
  · rintro ⟨a, ha⟩
    have := a.2
    omega

include d in
/-- A native column position is tight for the port value `2X` exactly when it lies in the marked
block `a_X ≤ c < a_X + |C₊|`. -/
theorem tight_col_native_iff {X M : ℕ} (hXM : X ≤ M) {k : ℕ}
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k) (c : Fin k) :
    pot r v ((chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).orderEmbOfFin hC c) = 2 * (X : ℤ) ↔
      ∃ a : Fin Cp.card, (c : ℕ) = (chainUnion (nativeBlock r Bp Bm) (2 * X)).card + a := by
  have h1 := pot_col_lt_iff d (m := 2 * X) (by omega) hC c
  have h2 := pot_col_lt_iff d (m := 2 * X + 1) (by omega) hC c
  have e1 := chain_card_eq d (2 * X)
  have e2 := chain_card_eq d (2 * X + 1)
  have e3 := card_chain_succ d X
  obtain ⟨a, -, ha⟩ := pot_emb_nat (r_pos d) d.hv d.hv0 d.hp' d.hm' hC c
  rw [ha] at h1 h2 ⊢
  push_cast at h1 h2 ⊢
  have hcc := d.hcp
  constructor
  · intro h
    have h1' : ¬ (c : ℕ) < (chainUnion (nativeBlock r Cp Cm) (2 * X)).card :=
      fun hh => by have := h1.1 hh; omega
    have h2' := h2.2 (by omega)
    exact ⟨⟨(c : ℕ) - (chainUnion (nativeBlock r Bp Bm) (2 * X)).card, by omega⟩, by
      simp only; omega⟩
  · rintro ⟨b, hb⟩
    have := b.2
    have h3 := h2.1 (by omega)
    have h4 : ¬ (a : ℤ) < 2 * X := fun hh => by have := h1.2 hh; omega
    omega

end tight

section port

variable {m : Type*}

/-- The port rows tight for `2 xs x` are exactly `x` itself, for an injective `xs`. -/
theorem tight_row_port_iff {xs : m → ℕ} (hxs : Function.Injective xs) (x x' : m) :
    2 * (xs x' : ℤ) = 2 * (xs x : ℤ) ↔ x' = x := by
  constructor
  · intro h
    exact hxs (by omega)
  · rintro rfl; rfl

end port

end SkewRibbonRecognition
