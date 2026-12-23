/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/TrialStart.lean (spanning ribbon head inclusions: clock import closure)
import SkewRestorationClock.Probes.TrialFinal
import SkewRestorationClock.Windows.BordersWinCells
import SkewRestorationClock.Windows.BordersWinMatePrivate

/-!
# The first window of the mate carries the words of the inner

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Both ratios equal 1 below `p`", and the private bits of the first window.

`privateWindowWords_zero`: if the forward inputs of the first occurrence cell and of the mate agree
below `p` (`Setting.InputsC`), and the first occurrence cell is a translate of `ω.compose D`, then the
private window `I_0` of the mate carries the words of `ω.E`.  This is the case `i = 0` of `hstart`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Grid PowerSeries

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

theorem privateWindowWords_zero (S : Setting p w s f P₁ P₂) (hI : S.InputsC) (hps : p ≤ s)
    (hpP : p ≤ Prof.span P₂) (hr : 0 < S.O₂.r) {ω : MarkedInner} {D : Diagram}
    (hD : IsConnectedSkew D) (hω : ω.IsLegal) (hp : ω.period = p) (hww : ω.width = w)
    {v : ℤ × ℤ} (hchart : S.cellOf 1 = translate v (ω.compose D)) :
    PrivateWindowWords P₂.cells ω.E p w 0 := by
  intro r' hr1 hr2
  have hflags := S.O₂.flags.comp 0 hr
  have e := S.O₂.e_eq 0 hr
  have hQs : Prof.span (compProfile hflags) = s := by
    rw [span_compProfile]; omega
  have hcoef : ∀ k, k < p →
      coeff k (unitU (Prof.span (compProfile hflags)) (Prof.properPaddedInverse (compProfile hflags))
        jtSeries) = coeff k (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) := by
    intro k hk
    rw [← S.coeff_fwd_child hr hk, ← S.coeff_fwd_parent hk]
    exact hI.1 1 hr k hk
  have hw := words_eq_of_coeffs (compProfile hflags) P₂ (by omega) hpP hcoef r'
    (by omega) hr2
  have hC := hω.isConnectedSkew_compose hD
  have hcell : S.cellOf (0 + 1) = (compProfile hflags).cells := by
    simp only [Setting.cellOf, dif_pos hr]
  have hQc : (compProfile hflags).cells = translate v (ω.compose D) := by
    rw [← hcell]; exact hchart
  have hspan : span (compProfile hflags).cells = s := by
    rw [show span (compProfile hflags).cells = Prof.span (compProfile hflags) from Prof.span_cells,
      hQs]
  have h2 : span (translate v (ω.compose D)) = span (ω.compose D) := SkewGluing.span_translate v
  rw [← hQc, hspan] at h2
  obtain ⟨hx, hy⟩ := hw
  have t1 := SkewRestorationClock.Words.wordX_translate hC v (k := r') (by omega)
  have t2 := SkewRestorationClock.Words.wordY_translate hC v (k := r') (by omega)
  obtain ⟨c1, c2⟩ := compose_first_words hω hp hD (r := r') (by omega) hr2
  rw [zero_mul, zero_add, ← hx, ← hy, hQc, t1, t2]
  exact ⟨c1, c2⟩


/-- **`hstart` (and `hcov`) for a composite mate**: when `PH.cells` is a translate of `ω ∘ A`, every private
window `i < span A` carries the words of `ω.E`, hence the run-start and covered-window inputs
`PrivateWindowWords PH.cells ω.E p w i` hold for all `i < span A` (windows1's `mate_private_words`). -/
theorem privateWindowWords_of_composite {n : ℕ} {PH : Profile n} {ω : MarkedInner} {A : Diagram}
    {p w : ℕ} {v : ℤ × ℤ} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hA : IsConnectedSkew A) (hcells : PH.cells = SkewGluing.translate v (ω.compose A))
    (hwid : ω.width = w) {i : ℕ} (hi : i < span A) : PrivateWindowWords PH.cells ω.E p w i :=
  fun r hr1 hr2 => Windows.mate_private_words hω hp hf hA hcells hwid hi r hr1 hr2

end SkewRestorationClock.Probes
