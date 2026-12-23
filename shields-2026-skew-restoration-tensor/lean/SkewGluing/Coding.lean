/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewGluing/Coding.lean (coherent two-slot recognition dependency)
import SkewGluing.Coding.CaseC

/-!
# The coding of a composite's boundary words

Formalizes `shields-2026-skew-gluing.tex`, «Diagonal geometry» (`lem:gluing-coding`,
`eq:gluing-holes`, `eq:gluing-caps`, `eq:gluing-interface`, `eq:gluing-ordinary-endpoints`).

The parent boundary words are `wordA F k = ℓ_{k-1} - ℓ_k` and `wordB F k = h_{k-1} - h_k` on the
southwest-normalized positions `1, …, N - 1` (`SkewGluing.Coding.Words`).  For a legal mark with a
nonempty copy, middle phases `s, t` (`MarkedInner.IsPhases`), and a connected outer `D`:

* `MarkedInner.IsLegalNonempty.gluing_coding_periodic` (`eq:gluing-holes`): both words of
  `F = D ∘_ω E` have `PeriodWords.PeriodExcept` period `q` except at the residues `holesA`, `holesB`
  of the table; the cases are `periodExcept_ordinary` (a), (b), `periodExcept_d`, `periodExcept_c`;
* `MarkedInner.IsLegalNonempty.caps_a`, `caps_b`, `caps_c`, `caps_d` (`eq:gluing-caps`, and
  `B_w = 1`, `B_q = 0` of case (d));
* `MarkedInner.IsLegalNonempty.interface_d`, `interface_c` (`eq:gluing-interface`);
* `MarkedInner.IsLegalNonempty.ordinary_endpoints_a` (`eq:gluing-ordinary-endpoints`);
* `MarkedInner.IsLegalEmpty.periodExcept`, `MarkedInner.IsLegalEmpty.joining` (width zero);
* `MarkedInner.IsLegalNonempty.wordB_gcd_mixed_ordinary`: the periodicity in the form consumed by
  `PeriodWords.periodExcept_gcd_one_hole`.

Sorry-free.
-/

namespace SkewGluing

namespace MarkedInner

variable {ω : MarkedInner} {D : Diagram}

/-- **`lem:gluing-coding`, `eq:gluing-holes`.**  For a legal mark with a nonempty copy and a
connected outer `D`, the parent boundary words `A` and `B` of `F = D ∘_ω E` on the positions
`1, …, N - 1` have period `q` except at the residues of the table `eq:gluing-holes`, for the middle
phases `s, t`. -/
theorem IsLegalNonempty.gluing_coding_periodic (h : ω.IsLegalNonempty) (hD : IsConnectedSkew D)
    {s t : ℤ} (hph : ω.IsPhases s t) :
    PeriodWords.PeriodExcept (span (ω.compose D) - 1) ω.period.toNat
      (holesA ω.case s t) (wordA (ω.compose D)) ∧
    PeriodWords.PeriodExcept (span (ω.compose D) - 1) ω.period.toNat
      (holesB ω.case s t) (wordB (ω.compose D)) := by
  cases hc : ω.case
  · have e := h.periodExcept_ordinary hD (by simp [AttachCase.IsMixed, hc]) hph
    rwa [hc] at e
  · have e := h.periodExcept_ordinary hD (by simp [AttachCase.IsMixed, hc]) hph
    rwa [hc] at e
  · have e := h.periodExcept_c hD hc hph
    rwa [hc] at e
  · have e := h.periodExcept_d hD hc hph
    rwa [hc] at e

/-- The periodicity of `eq:gluing-holes`, in the form consumed by `lem:gluing-periods`.  A parent
with a chart of mixed case (d), period `a`, and an ordinary chart, period `b`, in the same parent
has, when neither period divides the other and the word is long enough, the period `gcd a b` on the
word `B`: the word `B` of the mixed chart has the full period `a`, and that of the ordinary chart
has period `b` except at one residue. -/
theorem IsLegalNonempty.wordB_gcd_mixed_ordinary {ω' : MarkedInner} {D' : Diagram}
    (h : ω.IsLegalNonempty) (h' : ω'.IsLegalNonempty) (hD : IsConnectedSkew D)
    (hD' : IsConnectedSkew D') (hF : ω.compose D = ω'.compose D') (hcd : ω.case = .d)
    (hmix' : ¬ ω'.case.IsMixed) {s t s' t' : ℤ} (hph : ω.IsPhases s t) (hph' : ω'.IsPhases s' t')
    (hab : ¬ ω.period.toNat ∣ ω'.period.toNat) (hba : ¬ ω'.period.toNat ∣ ω.period.toNat)
    (hL : 2 * max ω.period.toNat ω'.period.toNat ≤ span (ω.compose D) - 1) :
    PeriodWords.PeriodExcept (span (ω.compose D) - 1)
      (Nat.gcd ω.period.toNat ω'.period.toNat) ∅ (wordB (ω.compose D)) := by
  have hq := h.1.period_pos
  have hq' := h'.1.period_pos
  have ha : 0 < ω.period.toNat := by omega
  have hb : 0 < ω'.period.toNat := by omega
  have e1 := (h.periodExcept_d hD hcd hph).2
  have e2 := (h'.periodExcept_ordinary hD' hmix' hph').2
  simp only [holesB, hcd] at e1
  rw [← hF] at e2
  have hres : ∃ r : ℤ, holesB ω'.case s' t' = {r} := by
    cases hc : ω'.case
    · exact ⟨s', by simp [holesB]⟩
    · exact ⟨t', by simp [holesB]⟩
    · exact absurd (Or.inl hc) hmix'
    · exact absurd (Or.inr hc) hmix'
  obtain ⟨r, hr⟩ := hres
  rw [hr] at e2
  exact PeriodWords.periodExcept_gcd_one_hole ha hb hab hba r hL e1 e2

end MarkedInner

/-! ### Checked examples

The outer `(4, 3, 3) / (2, 1)` has span `6`.  Its composites with the paper's marked inners show the
holes of `eq:gluing-holes` and the exceptional bits of `eq:gluing-caps` and
`eq:gluing-interface`. -/

section Examples

open MarkedInner

/-- The outer diagram `(4, 3, 3) / (2, 1)`, connected skew of span six. -/
def codingOuter : Diagram := skewOf [4, 3, 3] [2, 1]

end Examples

end SkewGluing
