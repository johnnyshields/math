/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/PoleDataSpan.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Ribbon.PoleDataBoard
import SkewRestorationClock.Ribbon.NeutralBeyond

/-!
# The pole letter of a color is its span

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "Fix any such color ... At the selected monic the residue of this
bare diagonal is the change of indicators."

`poleData_span` is `exists_poleData` with the extra conclusion that the pole letter `b` of the
linear form `s = a₀ h_b + R₀` is the span `σ` of the color (`posBlock_span_eq`).  The loss path takes
this as `hbb`; `span_le_of_start` gives `σ ≤ w` for a color with a start before a cut at `w + 1`
(`hbw`), and `pitch_add_le` the bound `p + σ ≤ m` (`hbm`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

/-- **The pole data of a color with a start, with the pole letter equal to the span.** -/
theorem poleData_span
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s : Lambda}
    (hs : Prime s) {a : ℕ} (ha : a ∈ startsColor e s) :
    ∃ (σ : ℕ) (b : ℕ+) (a₀ R₀ : Lambda), ColorSpan s σ ∧ (b : ℕ) = σ ∧ LinForm b s a₀ R₀ ∧
      ∃ ι : LambdaField →+* LaurentSeries KK,
        ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom b (expPoint a₀ R₀) q := by
  classical
  obtain ⟨c, ⟨-, hass⟩, -⟩ := (mem_startsColor e s a).mp ha
  obtain ⟨P⟩ := exists_posBlock_of_color he hweak hs hass
  obtain ⟨R, hR⟩ := P.linForm he
  obtain ⟨κ, hκ, hq⟩ := assoc_const hass.symm
  obtain ⟨ι, hι⟩ := exists_expansion_hom (F := LambdaField) (P.span he)
    (expPoint (MvPolynomial.C κ * ((-1 : Lambda) ^ P.n * ((jtInc P.rows P.cols).submatrix
      (Fin.last P.n).succAbove (0 : Fin (P.n + 1)).succAbove).det)) (MvPolynomial.C κ * R))
  exact ⟨_, P.span he, _, _, colorSpan_of_block he P hass, posBlock_span_eq he P,
    hR.const_mul hκ hq, ι, hι⟩

/-- **`hbw`.** A color of span `σ` with a start before a cut at `w + 1` has `σ ≤ w`. -/
theorem span_le_of_start
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s : Lambda} {σ w a : ℕ}
    (hs : Prime s) (hCS : ColorSpan s σ) (ha : a ∈ startsColor e s)
    (hcut : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < w + 1 → ((e c : Fin (m + 1)) : ℕ) < w + 1)
    (haw : a < w + 1) : σ ≤ w := by
  have := start_add_lt_of_cut he hweak hs hCS ha hcut haw
  omega

/-- **`hbm`.** `p + σ ≤ m` for `σ ≤ w`, `m = M p + w`, `1 ≤ M`. -/
theorem pitch_add_le {σ w p M m : ℕ} (hσ : σ ≤ w) (hmM : m = M * p + w) (hM : 1 ≤ M) :
    p + σ ≤ m := by
  have : p ≤ M * p := Nat.le_mul_of_pos_left p hM
  omega

end SkewRestorationClock.Operators
