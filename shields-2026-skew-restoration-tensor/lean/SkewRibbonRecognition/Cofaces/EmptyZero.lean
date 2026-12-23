-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/EmptyZero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/EmptyZero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/EmptyZero.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryFold
import SkewRibbonRecognition.Completion.EmptyCycleWords

/-!
# The native words of an empty finer at a zero matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:ordinary-zero`), the empty-finer clause
`(I - w) ⊆ I ∪ {0}`, `(C_0 + w) ⊆ C_0 ∪ {0} (mod r)`.

Let the finer carry the empty mark, so `v = s = t = 0`, `J = μ.E` has span `r` and `δ = -w`.
Put `k = r - w`.  For a row `b < w` the open upper mate of the source gives the row `b + k` in the
last period; at `b = w` the target is the returned zero; at `b > w` the row reader
(`OrdinaryRowReader`, an absent numerator `b - w` would have a nonzero response) gives the row
`b - w`.  For a column `c > k` the last-period column mate gives `c - k`; at `c = k` the target is
zero; at `c < k` the column reader (`OrdinaryColReader`, whose protected intercept `r - w` is not
met) gives the column `c + w`.  These are the two conditions of `EmptyCycles.EmptyCyclesData`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {μ : MarkedInner} {D : Diagram} {w : ℕ}

/-- **`ph:ordinary-zero`, the empty finer.**  For the empty legal mark on `J = μ.E` of period `r`,
a connected outer `D`, an upper width `0 < w < r`, the open mates of the source `μ.compose D`, and
the two readers of the zero first matrix at `δ = -w`, the native words of `J` satisfy the shift
conditions of `rt:empty-cycles`. -/
theorem empty_cycles_of_readers (hμ : μ.IsLegal) (hW : μ.W = ∅) (hD : IsConnectedSkew D)
    (hw0 : 0 < w) (hw : (w : ℤ) < μ.period)
    (hmates : Mates (μ.compose D) w ((span (μ.compose D) : ℤ) - w))
    (hrowR : OrdinaryRowReader μ.E μ.width ((μ.width : ℤ) - w))
    (hcolR : OrdinaryColReader μ.E μ.period.toNat μ.width 0 ((μ.width : ℤ) - w)) :
    EmptyCycles.EmptyCyclesData μ.E μ.period.toNat w := by
  have hv0 : μ.width = 0 := MarkedInner.width_eq_zero_of_eq_empty hW
  rw [hv0] at hrowR hcolR
  have hJ : IsConnectedSkew μ.E := hμ.1.1
  set r := μ.period.toNat with hrdef
  set E := μ.compose D with hEdef
  set M := span D with hMdef
  have hrz : (r : ℤ) = μ.period := Int.toNat_of_nonneg (by have := hμ.period_pos; omega)
  have hspanJ : (span μ.E : ℤ) = r := by
    rw [hμ.1.span_eq, hv0, hrz]; simp
  have hspanE : (span E : ℤ) = M * r := by
    rw [hEdef, MarkedInner.span_compose hD hμ, hv0, hrz, hMdef]; simp
  have hM1 : 1 ≤ M := by
    have := SkewGluing.span_pos hD; omega
  have hEconn : IsConnectedSkew E := hμ.isConnectedSkew_compose hD
  have hwr : w < r := by omega
  have hXJ : ∀ x : ℤ, 1 ≤ x → x < r → (x ∈ betaX μ.E ↔ wordB μ.E x = 1) := fun x h1 h2 =>
    mem_betaX_iff_wordB hJ h1 (by omega)
  have hYJ : ∀ y : ℤ, 1 ≤ y → y < r → (y ∈ betaY μ.E ↔ wordA μ.E y = 1) := fun y h1 h2 =>
    mem_betaY_iff_wordA hJ h1 (by omega)
  have hrM : (r : ℤ) ≤ (M : ℤ) * r := by
    have : (1 : ℤ) ≤ M := by exact_mod_cast hM1
    nlinarith
  have hXE : ∀ x : ℤ, 1 ≤ x → x < M * r → (x ∈ betaX E ↔ wordB E x = 1) := fun x h1 h2 =>
    mem_betaX_iff_wordB hEconn h1 (by omega)
  have hYE : ∀ y : ℤ, 1 ≤ y → y < M * r → (y ∈ betaY E ↔ wordA E y = 1) := fun y h1 h2 =>
    mem_betaY_iff_wordA hEconn h1 (by omega)
  have hlast : ∀ x : ℤ, 0 < x → x < r →
      wordA E (((M : ℤ) - 1) * r + x) = wordA μ.E x ∧
        wordB E (((M : ℤ) - 1) * r + x) = wordB μ.E x := by
    intro x h1 h2
    have hk1 : ((span D : ℤ) - 1) * μ.period + μ.width + 1 ≤ ((M : ℤ) - 1) * r + x := by
      rw [← hrz, hv0]; push_cast; linarith
    have hk2 : ((M : ℤ) - 1) * r + x ≤ (span (μ.compose D) : ℤ) - 1 := by
      rw [← hEdef, hspanE]; linarith
    have := hμ.words_compose_last hD hk1 hk2
    rwa [show ((M : ℤ) - 1) * r + x - ((span D : ℤ) - 1) * μ.period = x by rw [← hrz]; ring]
      at this
  have hfirst : ∀ x : ℤ, 1 ≤ x → x < r →
      wordA E x = wordA μ.E x ∧ wordB E x = wordB μ.E x := fun x h1 h2 =>
    ⟨hμ.wordA_compose_first hD h1 (by omega), hμ.wordB_compose_first hD h1 (by omega)⟩
  have hQ : (span E : ℤ) - w = ((M : ℤ) - 1) * r + ((r : ℤ) - w) := by rw [hspanE]; ring
  refine ⟨hJ, by omega, hw0, hwr, ?_, ?_⟩
  · intro k hk0 hkr hkB
    have hkX : (k : ℤ) ∈ betaX μ.E := (hXJ k (by omega) (by omega)).mpr hkB
    rcases lt_trichotomy k w with hkw | rfl | hkw
    · -- the upper row mate
      right
      have hmod : (k + r - w) % r = k + r - w := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      refine ⟨?_, by omega⟩
      have hkE : (k : ℤ) ∈ betaX E :=
        (hXE k (by omega) (by omega)).mpr (by rw [(hfirst k (by omega) (by omega)).2]; exact hkB)
      have hm := hmates.1 k hkE (by omega) (by exact_mod_cast hkw)
      rw [hQ, show ((M : ℤ) - 1) * r + ((r : ℤ) - w) + k = ((M : ℤ) - 1) * r + ((r : ℤ) - w + k)
        by ring] at hm
      rw [hXE _ (by nlinarith) (by nlinarith), (hlast _ (by omega) (by omega)).2] at hm
      have e : (((k + r - w : ℕ)) : ℤ) = (r : ℤ) - w + k := by omega
      rw [e]; exact hm
    · left; rw [show k + r - k = r by omega, Nat.mod_self]
    · -- the row reader
      right
      have hmod : (k + r - w) % r = k - w := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [hmod]
      refine ⟨?_, by omega⟩
      have hi : ((k - w : ℕ) : ℤ) ∈ betaX μ.E := by
        by_contra hi
        refine hrowR ((k - w : ℕ) : ℤ) (by push_cast; omega) (by rw [hspanJ]; omega)
          (by push_cast; omega) (by rw [hspanJ]; push_cast; omega) hi ?_
        rw [show ((k - w : ℕ) : ℤ) - ((0 : ℕ) - (w : ℤ)) = k by push_cast; omega]
        exact hkX
      exact (hXJ _ (by omega) (by omega)).mp hi
  · intro c hc0 hcr hcA
    have hcY : (c : ℤ) ∈ betaY μ.E := (hYJ c (by omega) (by omega)).mpr hcA
    have hcrz : (c : ℤ) < r := by exact_mod_cast hcr
    rcases lt_trichotomy (c + w) r with hcw | hcw | hcw
    · -- the column reader
      right
      rw [Nat.mod_eq_of_lt hcw]
      refine ⟨?_, by omega⟩
      have := hcolR c hcY (by push_cast; omega) (by rw [hspanJ]; omega) (by push_cast; omega)
        (by push_cast; omega) (by rw [hspanJ]; push_cast; omega)
      rw [show (c : ℤ) - ((0 : ℕ) - (w : ℤ)) = ((c + w : ℕ) : ℤ) by push_cast; ring] at this
      exact (hYJ _ (by push_cast; omega) (by exact_mod_cast hcw)).mp this
    · left; rw [hcw, Nat.mod_self]
    · -- the last-period column mate
      right
      have hmod : (c + w) % r = c + w - r := by
        rw [Nat.mod_eq_sub_mod hcw.le, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      refine ⟨?_, by omega⟩
      have hyE : ((M : ℤ) - 1) * r + c ∈ betaY E := by
        rw [hYE _ (by nlinarith) (by nlinarith), (hlast c (by omega) (by omega)).1]; exact hcA
      have hm := hmates.2 _ hyE (by rw [hQ]; omega)
        (by rw [hspanE]; nlinarith)
      rw [hQ, show ((M : ℤ) - 1) * r + c - (((M : ℤ) - 1) * r + ((r : ℤ) - w)) =
        ((c + w - r : ℕ) : ℤ) by omega] at hm
      have hmJ := (hYE _ (by omega)
        (by push_cast [Nat.cast_sub hcw.le]; linarith)).mp hm
      rw [(hfirst _ (by omega) (by omega)).1] at hmJ
      exact hmJ

end SkewRibbonRecognition
