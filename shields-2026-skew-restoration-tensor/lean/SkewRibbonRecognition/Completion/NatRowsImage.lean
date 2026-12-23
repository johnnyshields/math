-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/NatRowsImage.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/NatRowsImage.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/NatRowsImage.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBNatLists
import SkewRibbonRecognition.Cofaces.LandingCurrent

/-!
# The native row list is the set of rows in `(0, r)`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-flags`.  For any landing the image
of the native row listing `natRows L` is `X_J ∩ (0, r)`.  Used for the dual finer `L.anti`, where it
is the hypothesis `A = univ.image B₀` of the order-one `Θ` coframe sum.

* `natRows_image`: `univ.image (fun b => (natRows L b : ℤ)) = (betaX L.μ.E).filter (0 < x < r)`,
  given the `hBset` fact of the list.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

theorem natRows_image (L : LandingData)
    (hBset : ∀ x, x ∈ FoldSupplied.mixRowSet L.μ.E L.μ.period.toNat ↔ ∃ b, natRows L b = x) :
    Finset.univ.image (fun b => ((natRows L b : ℕ) : ℤ)) =
      (betaX L.μ.E).filter (fun x => 0 < x ∧ x < L.μ.period) := by
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE : IsConnectedSkew L.μ.E := L.legal.1.1
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hrspan : (L.μ.period.toNat : ℤ) ≤ span L.μ.E := by omega
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨b, rfl⟩
    have h := (mem_mixRowSet_iff hE hrspan).mp ((hBset _).mpr ⟨b, rfl⟩)
    refine ⟨h.2.2, by omega, ?_⟩
    have : ((natRows L b : ℕ) : ℤ) < L.μ.period.toNat := by exact_mod_cast h.1
    omega
  · rintro ⟨hx, hx0, hxr⟩
    obtain ⟨b, hb⟩ := (hBset x.toNat).mp ((mem_mixRowSet_iff hE hrspan).mpr
      ⟨by omega, by omega, by rwa [Int.toNat_of_nonneg (by omega)]⟩)
    exact ⟨b, by rw [hb]; exact Int.toNat_of_nonneg (by omega)⟩

end SkewRibbonRecognition.Comparison
