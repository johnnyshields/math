/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPrivate.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Strip.WordsPorts
import SkewRestorationClock.Strip.WordFacts
import SkewRestorationClock.Words.ChartInner
import SkewRestorationClock.Probes.SelFromWords

/-!
# The private words of a composite are those of the inner

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`eq:ports`, `lem:strip`: the words of `ω ∘ A` at the private phases) and «Calibration on the pitch
grid» (`lem:private-return`: the covered words).

For a legal mark `ω` of period `p` and width `w`, a connected outer `A`, and a private phase
`w < r < p`, the words of the composite `ω ∘ A` at `j p + r`, `0 ≤ j`, `j p + r ≤ span`, do not
depend on `j` (`compose_private_const`: the private residues are not among the two variable slots)
and are those of the inner `ω.E` at `r` (`compose_first_words`, from the first window).  Hence
every private window `I_j`, `j < span A`, of the composite carries the words of `ω.E`
(`privateWindowWords_compose`), and so does every translate of the composite
(`privateWindowWords_translate`); the transfer hypothesis `hD` of
`Grid.privateWindowWords_of_transfer` holds for an occurrence cell that is a translate of `ω ∘ A`
(`transfer_hD_of_compose`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Grid

variable {ω : MarkedInner} {s t p : ℕ}

/-- **The words of a composite at a private phase repeat along the blocks.** -/
theorem compose_private_const (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A : Diagram} (hA : IsConnectedSkew A) {j r : ℕ}
    (hr1 : ω.width < r) (hr2 : r < p) (hj : j * p + r ≤ span (ω.compose A)) :
    wordX (ω.compose A) (j * p + r) = wordX (ω.compose A) r ∧
      wordY (ω.compose A) (j * p + r) = wordY (ω.compose A) r := by
  obtain ⟨hs, ht, -⟩ := phases_le hω hph
  have hmod : (j * p + r) % p = r % p := by rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  have hrp : r % p = r := Nat.mod_eq_of_lt hr2
  have hport : ∀ ℓ, (ℓ, (j * p + r) % p) ∉ portSlots ω.case s t := by
    intro ℓ h
    rw [hmod, hrp] at h
    have : r = s ∨ r = t := by
      cases hc : ω.case <;> rw [hc] at h <;> simp [portSlots] at h <;> omega
    omega
  have hle : r ≤ span (ω.compose A) := by omega
  have hX := support_compose_class hω hp hf hph hA hj hle hmod .X (hport .X)
  have hY := support_compose_class hω hp hf hph hA hj hle hmod .Y (hport .Y)
  simp only [support] at hX hY
  exact ⟨by linarith, hY⟩

/-- **The first window of a composite is that of the inner:** for `1 ≤ r < p`, the words of
`ω ∘ A` at `r` are those of `ω.E`. -/
theorem compose_first_words (hω : ω.IsLegal) (hp : ω.period = p) {A : Diagram}
    (hA : IsConnectedSkew A) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < p) :
    wordX (ω.compose A) r = wordX ω.E r ∧ wordY (ω.compose A) r = wordY ω.E r := by
  have hE : IsConnectedSkew ω.E := hω.1.1
  have hspE : span ω.E = p + ω.width := by
    have : (span ω.E : ℤ) = p + ω.width := by rw [← hp]; exact hω.1.span_eq
    exact_mod_cast this
  have hsp := span_compose_nat hω hp hA
  have hpos := Words.span_pos hA
  have h1 : p ≤ span A * p := Nat.le_mul_of_pos_left p hpos
  have hq : (0 : ℤ) < ω.period := by rw [hp]; omega
  obtain ⟨hYw, hXw⟩ := words_compose_first hω hA (k := (r : ℤ)) (by exact_mod_cast hr1)
    (by rw [hp]; omega)
  have hC := hω.isConnectedSkew_compose hA
  refine ⟨?_, ?_⟩
  · rw [wordX_internal hr1 (by omega), wordX_internal hr1 (by omega)]
    exact hXw
  · rw [wordY_internal hr1 (by omega), wordY_internal hr1 (by omega)]
    exact hYw

/-- **Every private window of a composite carries the words of the inner.** -/
theorem privateWindowWords_compose (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A : Diagram} (hA : IsConnectedSkew A) {j : ℕ} (hj : j < span A) :
    PrivateWindowWords (ω.compose A) ω.E p ω.width j := by
  intro r hr1 hr2
  have hsp := span_compose_nat hω hp hA
  have h1 : (j + 1) * p ≤ span A * p := Nat.mul_le_mul_right p hj
  have h2 : j * p + r ≤ span (ω.compose A) := by
    have : (j + 1) * p = j * p + p := by ring
    omega
  obtain ⟨c1, c2⟩ := compose_private_const hω hp hf hph hA hr1 hr2 h2
  obtain ⟨d1, d2⟩ := compose_first_words hω hp hA (by omega) hr2
  exact ⟨c1.trans d1, c2.trans d2⟩

/-- **A translate of a composite has the same private windows.** -/
theorem privateWindowWords_translate (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A : Diagram} (hA : IsConnectedSkew A) (v : ℤ × ℤ) {j : ℕ}
    (hj : j < span A) : PrivateWindowWords (translate v (ω.compose A)) ω.E p ω.width j := by
  intro r hr1 hr2
  have hC := hω.isConnectedSkew_compose hA
  have hsp := span_compose_nat hω hp hA
  have h1 : (j + 1) * p ≤ span A * p := Nat.mul_le_mul_right p hj
  have hle : j * p + r ≤ span (ω.compose A) := by
    have : (j + 1) * p = j * p + p := by ring
    omega
  obtain ⟨c1, c2⟩ := privateWindowWords_compose hω hp hf hph hA hj r hr1 hr2
  exact ⟨(wordX_translate hC v hle).trans c1, (wordY_translate hC v hle).trans c2⟩

/-- **The transfer hypothesis `hD` for an occurrence cell that is a translate of `ω ∘ A`**: at
the offset `o = j p`, `j < span A`, the words of the cell at the private phases are those of the
inner `ω.E` (`K := ω.E`). -/
theorem transfer_hD_of_compose (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A : Diagram} (hA : IsConnectedSkew A) (v : ℤ × ℤ) {j : ℕ}
    (hj : j < span A) :
    ∀ r, ω.width < r → r < p →
      wordX (translate v (ω.compose A)) (j * p + r) = wordX ω.E r ∧
        wordY (translate v (ω.compose A)) (j * p + r) = wordY ω.E r :=
  privateWindowWords_translate hω hp hf hph hA v hj

end SkewRestorationClock.Strip
