-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/Producers/Confinement.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/Producers/Confinement.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/Producers/Confinement.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.Producers.CoreInputs
import SkewRibbonPeriod.Response.Producers.CapBitsD

/-!
# Confinement of the original exceptional phases

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`lem:phase-confinement`).

For a line outer the exceptional phases lie within `c` of the ends: for a row `t ≤ c` and
`w - s ≤ c`, for a column `s ≤ c` and `w - t ≤ c`.  The hypothesis is the periodic-height
property `𝒫(g, c)` of the parent, which is what `prop:whole-structure` supplies.  An exceptional
phase beyond `c` of its end would have its `p`-translate in the open middle, where the height
increments `A_k - B_k` agree; the other boundary bit is its interior line value at both
positions, so the exceptional bits would agree, while the cap bit and the interface bit of the
outer differ.  Once the phases are confined, both full boundary words are `p`-periodic on the
open middle `𝓘 = {c + 1, …, N - c - 1}` (`periodic_middle`, the lemma's second assertion).

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing SkewRibbonPeriod

/-- A nonnegative integer with residue `r` modulo `p > 0` is `j p + r` with `j ≥ 0`. -/
theorem block_decomp {p x r : ℤ} (hp : 0 < p) (hx : 0 ≤ x) (hxr : x % p = r) :
    ∃ j, 0 ≤ j ∧ x = j * p + r := by
  refine ⟨x / p, Int.ediv_nonneg hx hp.le, ?_⟩
  have := Int.emod_add_mul_ediv x p
  rw [hxr] at this
  linarith [mul_comm p (x / p)]

namespace OrdBits

variable {S : Diagram} {p w t s M ea eb : ℤ} (h : OrdBits S p w t s M ea eb)

include h

theorem confine_row {g c₀ a : ℕ} (hT : HasP S g c₀) (hp : p = a * g) (hea : ea = 0) (heb : eb = 0)
    (hc1 : 1 ≤ (c₀ : ℤ)) :
    t ≤ c₀ ∧ w - s ≤ c₀ := by
  have hN := h.span_eq
  have hge := h.span_ge
  have hwp := h.w_lt
  have hM2 := h.M_two
  have hM1 : (M - 1) * p = M * p - p := by ring
  have hs := h.s_range
  have ht := h.t_range
  have hspan := hasP_span hT
  obtain ⟨L, hL⟩ : ∃ L : ℕ, span S / g = L := ⟨_, rfl⟩
  rw [hL] at hspan
  have hMp : (M - 1) * p ≥ p := by nlinarith
  constructor
  · by_contra hcon
    have h1 := h.capA0 (by omega)
    have h2 := h.intA 1 (by omega) (by omega)
    have hB : wordB S (t + p) = wordB S t := by
      by_cases hts : t = s
      · subst hts
        have := h.intB 1 (by omega) (by omega)
        rw [show t + p = 1 * p + t by ring, this, h.capB0, heb]
      · exact h.perB t (by omega) (by omega)
          (by rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact hts)
    have h3 := hasP_shift_int hT hL (a := a) (k := t) (by omega) (by rw [hp] at *; omega)
    have e : t + (a : ℤ) * g = t + p := by rw [hp]
    rw [e, hB, show t + p = 1 * p + t by ring, h2] at h3
    omega
  · by_contra hcon
    have h1 := h.capB1 (by omega)
    have h2 := h.intB (M - 1) (by omega) (by omega)
    have hA : wordA S ((M - 1) * p + s + p) = wordA S ((M - 1) * p + s) := by
      by_cases hst : s = t
      · subst hst
        have := h.intA (M - 1) (by omega) (by omega)
        rw [show (M - 1) * p + s + p = (span S : ℤ) - w + s by rw [hN]; ring, h.capA1, this, hea]
      · exact h.perA _ (by omega) (by omega) (by rw [mod_block (by omega) (by omega)]; exact hst)
    have h3 := hasP_shift_int hT hL (a := a) (k := (M - 1) * p + s) (by omega) (by rw [← hp]; omega)
    have e : (M - 1) * p + s + (a : ℤ) * g = (M - 1) * p + s + p := by rw [hp]
    rw [e, hA, show (M - 1) * p + s + p = (span S : ℤ) - w + s by rw [hN]; ring, h1, h2] at h3
    omega

theorem confine_col {g c₀ a : ℕ} (hT : HasP S g c₀) (hp : p = a * g) (hea : ea = 1) (heb : eb = 1) :
    s ≤ c₀ ∧ w - t ≤ c₀ := by
  have hN := h.span_eq
  have hge := h.span_ge
  have hwp := h.w_lt
  have hM2 := h.M_two
  have hM1 : (M - 1) * p = M * p - p := by ring
  have hs := h.s_range
  have ht := h.t_range
  have hspan := hasP_span hT
  obtain ⟨L, hL⟩ : ∃ L : ℕ, span S / g = L := ⟨_, rfl⟩
  rw [hL] at hspan
  have hMp : (M - 1) * p ≥ p := by nlinarith
  constructor
  · by_contra hcon
    have h1 := h.capB0
    have h2 := h.intB 1 (by omega) (by omega)
    have hA : wordA S (s + p) = wordA S s := by
      by_cases hst : s = t
      · subst hst
        have := h.intA 1 (by omega) (by omega)
        rw [show s + p = 1 * p + s by ring, this, h.capA0 (by omega), hea]
      · exact h.perA s (by omega) (by omega)
          (by rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact hst)
    have h3 := hasP_shift_int hT hL (a := a) (k := s) (by omega) (by rw [hp] at *; omega)
    have e : s + (a : ℤ) * g = s + p := by rw [hp]
    rw [e, hA, show s + p = 1 * p + s by ring, h2, h1] at h3
    omega
  · by_contra hcon
    have h1 := h.capA1
    have h2 := h.intA (M - 1) (by omega) (by omega)
    have hB : wordB S ((M - 1) * p + t + p) = wordB S ((M - 1) * p + t) := by
      by_cases hts : t = s
      · subst hts
        have := h.intB (M - 1) (by omega) (by omega)
        rw [show (M - 1) * p + t + p = (span S : ℤ) - w + t by rw [hN]; ring, h.capB1 (by omega),
          this, heb]
      · exact h.perB _ (by omega) (by omega) (by rw [mod_block (by omega) (by omega)]; exact hts)
    have h3 := hasP_shift_int hT hL (a := a) (k := (M - 1) * p + t) (by omega) (by rw [← hp]; omega)
    have e : (M - 1) * p + t + (a : ℤ) * g = (M - 1) * p + t + p := by rw [hp]
    rw [e, hB, show (M - 1) * p + t + p = (span S : ℤ) - w + t by rw [hN]; ring, h1, h2] at h3
    omega

/-- **`lem:phase-confinement`, second assertion**, ordinary-(a) case: once the phases are
confined, both full boundary words are `p`-periodic on the open middle `c < x`, `x + p < N - c`. -/
theorem periodic_middle {c : ℤ} (hc : 0 ≤ c)
    (hcase : (ea = 0 ∧ eb = 0 ∧ t ≤ c ∧ w - s ≤ c) ∨ (ea = 1 ∧ eb = 1 ∧ s ≤ c ∧ w - t ≤ c))
    (x : ℤ) (hx : c < x) (hxp : x + p < (span S : ℤ) - c) :
    wordA S (x + p) = wordA S x ∧ wordB S (x + p) = wordB S x := by
  have hN := h.span_eq
  have hwp := h.w_lt
  have hw0 := h.w_pos
  have hM2 := h.M_two
  have hs := h.s_range
  have ht := h.t_range
  have hp : 0 < p := by omega
  have hjM : ∀ j r : ℤ, 0 ≤ r → x = j * p + r → j + 1 ≤ M := by
    intro j r hr e
    by_contra hcon
    have : (M + 1) * p ≤ (j + 1) * p := by nlinarith
    nlinarith
  constructor
  · by_cases hxt : x % p = t
    · obtain ⟨j, hj0, e⟩ := block_decomp hp (by omega) hxt
      have hj1 := hjM j t ht.1 e
      rcases (show j = 0 ∨ (1 ≤ j ∧ j + 1 < M) ∨ j + 1 = M by omega) with hj | hj | hj
      · subst hj
        rcases hcase with ⟨-, -, htc, -⟩ | ⟨hea, -, -, -⟩
        · omega
        · rw [e, show 0 * p + t + p = 1 * p + t by ring, h.intA 1 (by omega) (by omega),
            show 0 * p + t = t by ring, h.capA0 (by omega), hea]
      · rw [e, show j * p + t + p = (j + 1) * p + t by ring, h.intA (j + 1) (by omega) hj.2,
          h.intA j hj.1 (by omega)]
      · rw [e, show j * p + t + p = (span S : ℤ) - w + t by rw [hN, ← hj]; ring, h.capA1,
          h.intA j (by omega) (by omega)]
        rcases hcase with ⟨hea, -⟩ | ⟨-, -, -, hwt⟩
        · exact hea.symm
        · exfalso
          have : x + p = M * p + t := by rw [e, ← hj]; ring
          omega
    · exact h.perA x (by omega) (by omega) hxt
  · by_cases hxs : x % p = s
    · obtain ⟨j, hj0, e⟩ := block_decomp hp (by omega) hxs
      have hj1 := hjM j s (by omega) e
      rcases (show j = 0 ∨ (1 ≤ j ∧ j + 1 < M) ∨ j + 1 = M by omega) with hj | hj | hj
      · subst hj
        rcases hcase with ⟨-, heb, -, -⟩ | ⟨-, -, hsc, -⟩
        · rw [e, show 0 * p + s + p = 1 * p + s by ring, h.intB 1 (by omega) (by omega),
            show 0 * p + s = s by ring, h.capB0, heb]
        · omega
      · rw [e, show j * p + s + p = (j + 1) * p + s by ring, h.intB (j + 1) (by omega) hj.2,
          h.intB j hj.1 (by omega)]
      · have hxe : x + p = M * p + s := by rw [e, ← hj]; ring
        have hsw : s < w := by omega
        rw [e, show j * p + s + p = (span S : ℤ) - w + s by rw [hN, ← hj]; ring, h.capB1 hsw,
          h.intB j (by omega) (by omega)]
        rcases hcase with ⟨-, -, -, hws⟩ | ⟨-, heb, -⟩
        · exfalso; omega
        · exact heb.symm
    · exact h.perB x (by omega) (by omega) hxs

end OrdBits

namespace MixBits

variable {S : Diagram} {p w t s M e : ℤ} (h : MixBits S p w t s M e)

include h

theorem confine {g c₀ a : ℕ} (hT : HasP S g c₀) (hp : p = a * g) (hc1 : 1 ≤ (c₀ : ℤ)) :
    (e = 0 → t ≤ c₀ ∧ w - s ≤ c₀) ∧ (e = 1 → w - t ≤ c₀ ∧ s ≤ c₀) := by
  have hN := h.span_eq
  have hge := h.span_ge
  have hwp := h.w_lt
  have hM2 := h.M_two
  have hM1 : (M - 1) * p = M * p - p := by ring
  have hs := h.s_range
  have ht := h.t_range
  have hspan := hasP_span hT
  obtain ⟨L, hL⟩ : ∃ L : ℕ, span S / g = L := ⟨_, rfl⟩
  rw [hL] at hspan
  have hMp : (M - 1) * p ≥ p := by nlinarith
  -- the row word is `p`-periodic, so the increment shift reads the column bit
  have shiftA : ∀ k : ℤ, (c₀ : ℤ) < k → k + p < (L : ℤ) * g → wordA S (k + p) = wordA S k := by
    intro k hk hkp
    have h3 := hasP_shift_int hT hL (a := a) (k := k) hk (by rw [← hp]; exact hkp)
    rw [show k + (a : ℤ) * g = k + p by rw [hp], h.perB k (by omega) (by omega)] at h3
    omega
  refine ⟨fun he => ⟨?_, ?_⟩, fun he => ⟨?_, ?_⟩⟩
  · by_contra hcon
    have h1 := h.capA0t (by omega)
    have h2 := h.intAt 1 (by omega) (by omega)
    have h3 := shiftA t (by omega) (by omega)
    rw [show t + p = 1 * p + t by ring, h2] at h3
    omega
  · by_contra hcon
    have h1 := h.capA1s (by omega)
    have h2 := h.intAs (M - 1) (by omega) (by omega)
    have h3 := shiftA ((M - 1) * p + s) (by omega) (by omega)
    rw [show (M - 1) * p + s + p = (span S : ℤ) - w + s by rw [hN]; ring, h1, h2] at h3
    omega
  · by_contra hcon
    have h1 := h.capA1t
    have h2 := h.intAt (M - 1) (by omega) (by omega)
    have h3 := shiftA ((M - 1) * p + t) (by omega) (by omega)
    rw [show (M - 1) * p + t + p = (span S : ℤ) - w + t by rw [hN]; ring, h1, h2] at h3
    omega
  · by_contra hcon
    have h1 := h.capA0s
    have h2 := h.intAs 1 (by omega) (by omega)
    have h3 := shiftA s (by omega) (by omega)
    rw [show s + p = 1 * p + s by ring, h2, h1] at h3
    omega

/-- **`lem:phase-confinement`, second assertion**, mixed-(d) case: once the phases are confined,
both full boundary words are `p`-periodic on the open middle `c < x`, `x + p < N - c`. -/
theorem periodic_middle {c : ℤ} (hc : 0 ≤ c)
    (hcase : (e = 0 ∧ t ≤ c ∧ w - s ≤ c) ∨ (e = 1 ∧ w - t ≤ c ∧ s ≤ c))
    (x : ℤ) (hx : c < x) (hxp : x + p < (span S : ℤ) - c) :
    wordA S (x + p) = wordA S x ∧ wordB S (x + p) = wordB S x := by
  have hN := h.span_eq
  have hwp := h.w_lt
  have hw0 := h.w_pos
  have hM2 := h.M_two
  have hs := h.s_range
  have ht := h.t_range
  have hp : 0 < p := by omega
  have hjM : ∀ j r : ℤ, 0 ≤ r → x = j * p + r → j + 1 ≤ M := by
    intro j r hr e
    by_contra hcon
    have : (M + 1) * p ≤ (j + 1) * p := by nlinarith
    nlinarith
  refine ⟨?_, h.perB x (by omega) (by omega)⟩
  by_cases hxt : x % p = t
  · obtain ⟨j, hj0, ex⟩ := block_decomp hp (by omega) hxt
    have hj1 := hjM j t ht.1 ex
    rcases (show j = 0 ∨ (1 ≤ j ∧ j + 1 < M) ∨ j + 1 = M by omega) with hj | hj | hj
    · subst hj
      rcases hcase with ⟨-, htc, -⟩ | ⟨he, -, -⟩
      · omega
      · rw [ex, show 0 * p + t + p = 1 * p + t by ring, h.intAt 1 (by omega) (by omega),
          show 0 * p + t = t by ring, h.capA0t (by omega), he]
    · rw [ex, show j * p + t + p = (j + 1) * p + t by ring, h.intAt (j + 1) (by omega) hj.2,
        h.intAt j hj.1 (by omega)]
    · rw [ex, show j * p + t + p = (span S : ℤ) - w + t by rw [hN, ← hj]; ring, h.capA1t,
        h.intAt j (by omega) (by omega)]
      rcases hcase with ⟨he, -⟩ | ⟨-, hwt, -⟩
      · exact he.symm
      · exfalso
        have : x + p = M * p + t := by rw [ex, ← hj]; ring
        omega
  · by_cases hxs : x % p = s
    · obtain ⟨j, hj0, ex⟩ := block_decomp hp (by omega) hxs
      have hj1 := hjM j s (by omega) ex
      rcases (show j = 0 ∨ (1 ≤ j ∧ j + 1 < M) ∨ j + 1 = M by omega) with hj | hj | hj
      · subst hj
        rcases hcase with ⟨he, -, -⟩ | ⟨-, -, hsc⟩
        · rw [ex, show 0 * p + s + p = 1 * p + s by ring, h.intAs 1 (by omega) (by omega),
            show 0 * p + s = s by ring, h.capA0s, he]; norm_num
        · omega
      · rw [ex, show j * p + s + p = (j + 1) * p + s by ring, h.intAs (j + 1) (by omega) hj.2,
          h.intAs j hj.1 (by omega)]
      · have hxe : x + p = M * p + s := by rw [ex, ← hj]; ring
        have hsw : s < w := by omega
        rw [ex, show j * p + s + p = (span S : ℤ) - w + s by rw [hN, ← hj]; ring, h.capA1s hsw,
          h.intAs j (by omega) (by omega)]
        rcases hcase with ⟨-, -, hws⟩ | ⟨he, -⟩
        · exfalso; omega
        · rw [he]; norm_num
    · exact h.perA x (by omega) (by omega) hxt hxs

end MixBits

end SkewRibbonPeriod.Response
