-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosCarry.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosCarry.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosCarry.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosExtract

/-!
# The carry at level zero

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": the carry `d + c = τ + 2 r` of the pair reader puts the extraction at the
level-zero coordinate `q_{d,0}`.  There `d` and `c` are both private (`> v`), so `q_{d,0}` is one of
the independent low private coordinates (`d ∈ F0`) and the cap `Z_c`, supported on columns below
`v`, vanishes (`pos_carry_private`, `pos_extract_pair_all`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

theorem pos_carry_private {r v w c d : ℕ} {τ ε : ℤ} (hw : w < r) (hτ : τ = 2 * v - w) (hc : c < r)
    (hd : d < r) (hε : τ - c - d = ε * r) (hε2 : ε = -2) : v < d ∧ v < c := by
  subst hε2
  constructor <;> omega

variable {S : Type*} [CommRing S] {r v t : ℕ} {τ : ℤ} {B0 C0 : Finset ℕ} {Z : ℕ → S} {M : ℕ}
  {c : ℕ → ℕ → S} {e : ℕ → S}

/-- **The pair extraction at every carry**, with `F0` all the private residues. -/
theorem pos_extract_pair_all {w : ℕ} (hr : 0 < r) (hvr : v < r) (hw : w < r)
    (hτ : τ = 2 * v - w) (hC0r : ∀ c' ∈ C0, c' < r) {F0 : Finset ℕ} {s L : ℕ}
    (hL : 2 * M + 1 ≤ L) (hF0 : ∀ d, v < d → d < r → d ∈ F0) (q0 g0 : ℕ → ℕ → S)
    (h : ∀ q g : ℕ → ℕ → S, (∀ d ℓ, PosFixed F0 s L d ℓ → q d ℓ = q0 d ℓ) →
      (∀ c ℓ, (ℓ = 0 ∨ L < ℓ) → g c ℓ = g0 c ℓ) → relP r v t τ B0 C0 Z M c e q g = 0)
    {c₀ : ℕ} (hc0 : c₀ ∈ C0) {d : ℕ} (hd : d < r) (hB : d ∉ B0) (hds : d ≠ s)
    (hdt : ¬ (r : ℤ) ∣ (τ : ℤ) - t - d) {ε : ℤ} (hε : (τ : ℤ) - c₀ - d = ε * r) (hε1 : -2 ≤ ε)
    (hε2 : ε ≤ 1) {K : ℕ} (hK : K + 2 ≤ 2 * M) :
    g0 c₀ 0 * antiSum M c K =
      -(if c₀ < v then (∑ i ∈ range M, if i + M = K then e i else 0) * Z c₀ else 0) := by
  refine pos_extract_pair_gen hr hvr hC0r hL q0 g0 h hc0 hd hB hds hdt hε hε2 (by omega) ?_
  by_cases h1 : 1 ≤ (2 * M - K + ε : ℤ)
  · exact Or.inl h1
  · right
    have hε' : ε = -2 := by omega
    exact hF0 d (pos_carry_private hw hτ (hC0r c₀ hc0) hd hε hε').1 hd

end SkewRibbonRecognition
