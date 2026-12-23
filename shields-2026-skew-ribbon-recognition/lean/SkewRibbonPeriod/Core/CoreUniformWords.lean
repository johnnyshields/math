-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/CoreUniformWords.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Core.CoreUniform

/-!
# The boundary words of the core composite at generic positions

Supports `lem:marked-core` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`), and its use with the packaged core mark `ω₀` of
`MarkedCore ω`.

* `words_of_core_eq`: when `Core(X)` is a translate of a connected `Y`, the boundary words of `Y`
  are the core words `((A - B)_+, (B - A)_+)` of `X`; this applies to `Y = D' ∘_{ω₀} Core(E)`;
* `coreWords_gen_a`, `coreWords_gen_d`: for `ω` of case (a) or (d) and `F = D ∘_ω E`, at every
  position off the two slot residues `t`, `s` the core words of `F` are
  `((g^A_a - g^B_a)_+, (g^B_a - g^A_a)_+)` at `a = x mod p`, where `g^A`, `g^B` are the generic
  bits of the first period;
* `wordsCoreMark_gen_a`, `wordsCoreMark_gen_d`: the same for the words of `D' ∘_{ω₀} Core(E)`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner MarkedInnerFacts

/-- If `Core(X)` is a translate of the connected `Y`, the words of `Y` are the core words of `X`. -/
theorem words_of_core_eq {X Y : Diagram} (hX : IsConnectedSkew X) (hY : IsConnectedSkew Y)
    {v : ℤ × ℤ} (h : coreDiagram X = translate v Y) {k : ℕ} (h1 : 1 ≤ k) (h2 : k < span X) :
    wordA Y (k : ℤ) = coreA X k ∧ wordB Y (k : ℤ) = coreB X k := by
  have hsp : span Y = span X := by
    rw [← span_coreDiagram hX, h, span_translate]
  have hk2 : (k : ℤ) < (span Y : ℤ) := by rw [hsp]; exact_mod_cast h2
  refine ⟨?_, ?_⟩
  · rw [← wordA_translate hY v (by exact_mod_cast h1) hk2, ← h, wordA_coreDiagram hX h1 h2]
  · rw [← wordB_translate hY v (by exact_mod_cast h1) hk2, ← h, wordB_coreDiagram hX h1 h2]

variable {ω : MarkedInner} {D : Diagram}

/-- **Case (a): generic core words.** -/
theorem coreWords_gen_a (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hca : ω.case = .a) {s t : ℤ} (hph : ω.IsPhases s t) {x : ℕ} (h1 : 1 ≤ x)
    (h2 : x < span (ω.compose D)) (hnt : x % ω.period.toNat ≠ t.toNat)
    (hns : x % ω.period.toNat ≠ s.toNat) :
    coreA (ω.compose D) x = max (gA (ω.compose D) (x % ω.period.toNat) -
        gB (ω.compose D) (x % ω.period.toNat)) 0 ∧
      coreB (ω.compose D) x = max (gB (ω.compose D) (x % ω.period.toNat) -
        gA (ω.compose D) (x % ω.period.toNat)) 0 := by
  have hA := wordA_gen hl hD hD2 hca hph h1 h2 hnt
  have hB := wordB_gen hl hD hD2 hca hph h1 h2 hns
  refine ⟨?_, ?_⟩
  · show max (wordA _ _ - wordB _ _) 0 = _; rw [hA, hB]
  · show max (wordB _ _ - wordA _ _) 0 = _; rw [hA, hB]

/-- **Case (d): generic core words.** -/
theorem coreWords_gen_d (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hcd : ω.case = .d) {s t : ℤ} (hph : ω.IsPhases s t) {x : ℕ} (h1 : 1 ≤ x)
    (h2 : x < span (ω.compose D)) (hnt : x % ω.period.toNat ≠ t.toNat)
    (hns : x % ω.period.toNat ≠ s.toNat) :
    coreA (ω.compose D) x = max (gA (ω.compose D) (x % ω.period.toNat) -
        gB (ω.compose D) (x % ω.period.toNat)) 0 ∧
      coreB (ω.compose D) x = max (gB (ω.compose D) (x % ω.period.toNat) -
        gA (ω.compose D) (x % ω.period.toNat)) 0 := by
  have hA := wordA_gen_d hl hD hD2 hcd hph h1 h2 hnt hns
  have hB := wordB_gen_d hl hD hD2 hcd hph h1 h2
  refine ⟨?_, ?_⟩
  · show max (wordA _ _ - wordB _ _) 0 = _; rw [hA, hB]
  · show max (wordB _ _ - wordA _ _) 0 = _; rw [hA, hB]

/-- **Case (a): generic words of the core composite `D' ∘_{ω₀} Core(E)`.** -/
theorem wordsCoreMark_gen_a (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hca : ω.case = .a) {s t : ℤ} (hph : ω.IsPhases s t) {Y : Diagram} (hY : IsConnectedSkew Y)
    {v : ℤ × ℤ} (h : coreDiagram (ω.compose D) = translate v Y) {x : ℕ} (h1 : 1 ≤ x)
    (h2 : x < span (ω.compose D)) (hnt : x % ω.period.toNat ≠ t.toNat)
    (hns : x % ω.period.toNat ≠ s.toNat) :
    wordA Y (x : ℤ) = max (gA (ω.compose D) (x % ω.period.toNat) -
        gB (ω.compose D) (x % ω.period.toNat)) 0 ∧
      wordB Y (x : ℤ) = max (gB (ω.compose D) (x % ω.period.toNat) -
        gA (ω.compose D) (x % ω.period.toNat)) 0 := by
  obtain ⟨a, b⟩ := words_of_core_eq (hl.1.isConnectedSkew_compose hD) hY h h1 h2
  obtain ⟨c, d⟩ := coreWords_gen_a hl hD hD2 hca hph h1 h2 hnt hns
  exact ⟨a.trans c, b.trans d⟩

/-- **Case (d): generic words of the core composite `D' ∘_{ω₀} Core(E)`.** -/
theorem wordsCoreMark_gen_d (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hcd : ω.case = .d) {s t : ℤ} (hph : ω.IsPhases s t) {Y : Diagram} (hY : IsConnectedSkew Y)
    {v : ℤ × ℤ} (h : coreDiagram (ω.compose D) = translate v Y) {x : ℕ} (h1 : 1 ≤ x)
    (h2 : x < span (ω.compose D)) (hnt : x % ω.period.toNat ≠ t.toNat)
    (hns : x % ω.period.toNat ≠ s.toNat) :
    wordA Y (x : ℤ) = max (gA (ω.compose D) (x % ω.period.toNat) -
        gB (ω.compose D) (x % ω.period.toNat)) 0 ∧
      wordB Y (x : ℤ) = max (gB (ω.compose D) (x % ω.period.toNat) -
        gA (ω.compose D) (x % ω.period.toNat)) 0 := by
  obtain ⟨a, b⟩ := words_of_core_eq (hl.1.isConnectedSkew_compose hD) hY h h1 h2
  obtain ⟨c, d⟩ := coreWords_gen_d hl hD hD2 hcd hph h1 h2 hnt hns
  exact ⟨a.trans c, b.trans d⟩

end SkewRibbonPeriod
