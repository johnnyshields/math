/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/LargeHeightsReduction.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Strip.WordsPairsNew

/-!
# `LargeHeights` of a composite from the two head-phase returns

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`: a large component of the source lies on `[a p, (a + l) p + w]`).

For `B = ω ∘ A` (`ω` legal of period `p`, width `w`, `A` connected) the heights at the two
samples of each block are `H(j p + w) = H((j + 1) p - 1) = h_j = heightB A j`, and the private
phases satisfy `H(j p + r) + 1 = h_j + H(r)`.  A stretch of height at least `2` that is bounded by
height `1` on both sides and has length at least `p` therefore cannot begin or end at a private
phase other than `0` and `w`: a height `1` at a private phase forces `h_j = 1`, and the next
(previous) sample of the same block then has height `1` inside the stretch.

`largeHeights_of_headReturn` reduces `LargeHeights` to the two statements about head phases
`r < w`:

* `HeadReturnFwd`: a height `1` at a head phase `c` is followed by a height `1` within `p` steps;
* `HeadReturnBwd`: a height `1` at a head phase `e` is preceded by a height `1` within `p` steps.

Both hold for every composite of a legal mark (`headReturnFwd_compose`,
`headReturnBwd_compose` in `Probes.LargeHeightsHead`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon

variable {ω : MarkedInner} {p s' t' : ℕ}

/-- A height `1` at a head phase (`c % p < w`) is followed by a height `1` within `p` steps. -/
def HeadReturnFwd (B : Diagram) (p w N : ℕ) : Prop :=
  ∀ c, c + p < N → c % p < w → heightB B c = 1 → ∃ i, 1 ≤ i ∧ i ≤ p ∧ heightB B (c + i) = 1

/-- A height `1` at a head phase (`e % p < w`) is preceded by a height `1` within `p` steps. -/
def HeadReturnBwd (B : Diagram) (p w N : ℕ) : Prop :=
  ∀ e, p ≤ e → e < N → e % p < w → heightB B e = 1 → ∃ i, 1 ≤ i ∧ i ≤ p ∧ heightB B (e - i) = 1

private theorem pos_heightB (hω : ω.IsLegal) {A : Diagram} (hA : IsConnectedSkew A) {k : ℕ}
    (hk : k < span (ω.compose A)) : 0 < heightB (ω.compose A) k :=
  (closedWord_wordX_wordY (hω.isConnectedSkew_compose hA)).height_pos k hk

/-- **A stretch of height at least `2` starts at a multiple of `p`.** -/
theorem largeHeights_start (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram}
    (hA : IsConnectedSkew A) (hF : HeadReturnFwd (ω.compose A) p ω.width (span (ω.compose A)))
    {a e : ℕ} (ha : 1 ≤ a) (hae : a + p ≤ e) (he : e ≤ span (ω.compose A))
    (h1 : heightB (ω.compose A) (a - 1) = 1)
    (hst : ∀ j, a ≤ j → j < e → 2 ≤ heightB (ω.compose A) j) : a % p = 0 := by
  have hw := width_lt_of_legal hω hp
  have hsp := span_compose_nat hω hp hA
  have hM := Words.span_pos hA
  have hMp : p ≤ span A * p := Nat.le_mul_of_pos_left p hM
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1
  by_cases hρ : c % p < ω.width
  · obtain ⟨i, hi1, hip, hi⟩ := hF c (by omega) hρ h1
    have := hst (c + i) (by omega) (by omega)
    omega
  · push Not at hρ
    have hd := Nat.div_add_mod c p
    have hm := Nat.mod_lt c (show 0 < p by omega)
    have hcj : c = c / p * p + c % p := by
      have e : p * (c / p) = c / p * p := mul_comm _ _
      omega
    have hjM : c / p < span A := by
      by_contra hcon
      have : span A * p ≤ c / p * p := Nat.mul_le_mul_right p (by omega)
      omega
    have hpriv := heightB_compose_private_phase hω hp hf hph hA hjM hρ hm
    have hsm : heightB (ω.compose A) (c % p) = heightB ω.E (c % p) :=
      heightB_compose_lt hω hp hA hm
    have hpos1 : 0 < heightB (ω.compose A) (c % p) := pos_heightB hω hA (by omega)
    have hpos2 : 0 < heightB A (c / p) := (closedWord_wordX_wordY hA).height_pos _ hjM
    rw [← hcj, h1] at hpriv
    have hh1 : heightB A (c / p) = 1 := by omega
    by_cases hlast : c % p + 1 = p
    · have : c + 1 = (c / p + 1) * p := by
        have e : (c / p + 1) * p = c / p * p + p := by ring
        omega
      rw [this]; exact Nat.mul_mod_left _ _
    · exfalso
      have hq := heightB_compose_private hω hp hf hA hjM
      rw [hh1] at hq
      have e : (c / p + 1) * p = c / p * p + p := by ring
      have := hst ((c / p + 1) * p - 1) (by omega) (by omega)
      omega

/-- **A stretch of height at least `2` ends at the residue `w`.** -/
theorem largeHeights_end (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram}
    (hA : IsConnectedSkew A) (hB : HeadReturnBwd (ω.compose A) p ω.width (span (ω.compose A)))
    {a e : ℕ} (ha : 1 ≤ a) (hae : a + p ≤ e) (he : e ≤ span (ω.compose A))
    (h2 : heightB (ω.compose A) e = 1)
    (hst : ∀ j, a ≤ j → j < e → 2 ≤ heightB (ω.compose A) j) : e % p = ω.width := by
  have hw := width_lt_of_legal hω hp
  have hsp := span_compose_nat hω hp hA
  have hM := Words.span_pos hA
  have hMp : p ≤ span A * p := Nat.le_mul_of_pos_left p hM
  have hN : (span A * p + ω.width) % p = ω.width := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hw
  have hd := Nat.div_add_mod e p
  have hm := Nat.mod_lt e (show 0 < p by omega)
  have hej : e = e / p * p + e % p := by
    have e' : p * (e / p) = e / p * p := mul_comm _ _
    omega
  by_cases hρ : e % p < ω.width
  · exfalso
    have hlt : e < span (ω.compose A) := by
      rcases Nat.lt_or_ge e (span (ω.compose A)) with h | h
      · exact h
      · have : e = span (ω.compose A) := by omega
        rw [this, hsp, hN] at hρ
        omega
    obtain ⟨i, hi1, hip, hi⟩ := hB e (by omega) hlt hρ h2
    have := hst (e - i) (by omega) (by omega)
    omega
  · push Not at hρ
    by_cases heq : e = span (ω.compose A)
    · rw [heq, hsp]; exact hN
    · have hjM : e / p < span A := by
        by_contra hcon
        have : span A * p ≤ e / p * p := Nat.mul_le_mul_right p (by omega)
        omega
      have hpriv := heightB_compose_private_phase hω hp hf hph hA hjM hρ hm
      have hsm : heightB (ω.compose A) (e % p) = heightB ω.E (e % p) :=
        heightB_compose_lt hω hp hA hm
      have hpos1 : 0 < heightB (ω.compose A) (e % p) := pos_heightB hω hA (by omega)
      have hpos2 : 0 < heightB A (e / p) := (closedWord_wordX_wordY hA).height_pos _ hjM
      rw [← hej, h2] at hpriv
      have hh1 : heightB A (e / p) = 1 := by omega
      by_contra hne
      have hq := heightB_compose_head hω hp hf hA hjM
      rw [hh1] at hq
      have := hst (e / p * p + ω.width) (by omega) (by omega)
      omega

/-- **`LargeHeights` of a composite from the two head-phase returns.** -/
theorem largeHeights_of_headReturn (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram} (hA : IsConnectedSkew A)
    (hF : HeadReturnFwd (ω.compose A) p ω.width (span (ω.compose A)))
    (hB : HeadReturnBwd (ω.compose A) p ω.width (span (ω.compose A))) :
    LargeHeights (ω.compose A) p ω.width (span (ω.compose A)) := fun _ _ ha hae he h1 h2 hst =>
  ⟨largeHeights_start hω hp hf hph hA hF ha hae he h1 hst,
    largeHeights_end hω hp hf hph hA hB ha hae he h2 hst⟩

end SkewRestorationClock.Strip
