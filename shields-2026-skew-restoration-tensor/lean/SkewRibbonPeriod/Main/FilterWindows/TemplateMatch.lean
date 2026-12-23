-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/TemplateMatch.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/TemplateMatch.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/TemplateMatch.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.DualTemplate
import SkewRibbonPeriod.Main.FilterWindows.TemplateKind
import SkewRibbonPeriod.Main.CapFilter

/-!
# The actual cap template of a comparison, matched to the source

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`, `eq:vacancy-template`) and section "Whole-determinant
noncancellation" (`sec:whole-sign`, `eq:cap-height-pole`: the active indices of the template are the
indices of the cap profile of the source).

The bands of a diagram depend on it only up to translation (`flagI_translate`, ...), so the cap
template of the larger chart, built on its parent, has the lists of the source `F`.  A cap profile
determines its active indices (`capProfile_unique`), so the template's `σ`, `τ` are those of the
profile the comparison carries.  `ActualBase S r A g σ τ T` is the data of an actual template of `S`
over the `p`-translate bands, `p = A g`: all hypotheses of the window filter except the Boolean state
and the response equations.  `actualBase_F` produces it on `F` for a chart in case (a) or (d), and
`actualBase_AT` on the antitranspose for a chart in case (b) or (c), with the kind of the template.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Response

section Translate

variable {D : Diagram} (hD : IsConnectedSkew D) (t : ℤ × ℤ)

include hD

theorem flagI_translate : flagI (translate t D) = flagI D := by
  ext k
  rw [mem_flagI, mem_flagI, span_translate]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [← wordB_translate hD t h1 h2]; exact h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [wordB_translate hD t h1 h2]; exact h3⟩

theorem flagC_translate : flagC (translate t D) = flagC D := by
  ext k
  rw [mem_flagC, mem_flagC, span_translate]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [← wordA_translate hD t h1 h2]; exact h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [wordA_translate hD t h1 h2]; exact h3⟩

theorem Ucap_translate (c : ℤ) : Ucap (translate t D) c = Ucap D c := by
  unfold Ucap Iplus; rw [span_translate, flagI_translate hD]

theorem Cplus_translate (c : ℤ) : Cplus (translate t D) c = Cplus D c := by
  unfold Cplus; rw [span_translate, flagC_translate hD]

theorem Iminus_translate (c : ℤ) : Iminus (translate t D) c = Iminus D c := by
  unfold Iminus; rw [flagI_translate hD]

theorem Vcap_translate (c : ℤ) : Vcap (translate t D) c = Vcap D c := by
  unfold Vcap Cminus; rw [flagC_translate hD]

theorem refRowsOf_translate (p c : ℤ) : refRowsOf (translate t D) p c = refRowsOf D p c := by
  unfold refRowsOf; rw [span_translate, flagI_translate hD]

theorem refColsOf_translate (p c : ℤ) : refColsOf (translate t D) p c = refColsOf D p c := by
  unfold refColsOf; rw [span_translate, flagC_translate hD]

theorem lowRowsOf_translate (p c : ℤ) : lowRowsOf (translate t D) p c = lowRowsOf D p c := by
  unfold lowRowsOf; rw [flagI_translate hD]

theorem lowColsOf_translate (p c : ℤ) : lowColsOf (translate t D) p c = lowColsOf D p c := by
  unfold lowColsOf; rw [flagC_translate hD]

end Translate

/-- **A cap profile determines its active indices.** -/
theorem capProfile_unique {n : ℕ} {P : Profile n} {q : ℕ} {c M σ τ σ' τ' : ℤ}
    (h : CapProfile P q c M σ τ) (h' : CapProfile P q c M σ' τ') (hσ : 0 ≤ σ ∧ σ ≤ c)
    (hσ' : 0 ≤ σ' ∧ σ' ≤ c) (hτ : 0 ≤ τ ∧ τ ≤ c) (hτ' : 0 ≤ τ' ∧ τ' ≤ c) :
    σ = σ' ∧ τ = τ' := by
  constructor
  · have a1 := h.1 σ (by omega) hσ.2
    have a2 := h'.1 σ (by omega) hσ.2
    have b1 := h.1 σ' (by omega) hσ'.2
    have b2 := h'.1 σ' (by omega) hσ'.2
    have e1 : σ' ≤ σ := by
      by_contra hn
      rw [if_pos le_rfl] at a1
      rw [if_neg hn] at a2
      omega
    have e2 : σ ≤ σ' := by
      by_contra hn
      rw [if_pos le_rfl] at b2
      rw [if_neg hn] at b1
      omega
    omega
  · have a1 := h.2 (τ - 1) (by omega) (by omega)
    have a2 := h'.2 (τ - 1) (by omega) (by omega)
    have b1 := h.2 (τ' - 1) (by omega) (by omega)
    have b2 := h'.2 (τ' - 1) (by omega) (by omega)
    have e1 : τ ≤ τ' := by
      by_contra hn
      rw [if_pos (by omega)] at a1
      rw [if_neg (by omega)] at a2
      omega
    have e2 : τ' ≤ τ := by
      by_contra hn
      rw [if_pos (by omega)] at b2
      rw [if_neg (by omega)] at b1
      omega
    omega

/-- The data of an actual cap template `T` of `S` over the `p`-translate bands, `p = A g`, with the
active indices `σ`, `τ`. -/
structure ActualBase (S : Diagram) (r A g : ℕ) (σ τ : ℤ) (T : CapTemplate) : Prop where
  hA : T.Active
  hc : T.c = r
  h1 : T.capRows = Ucap S r
  h2 : T.capCols = Cplus S r
  h3 : T.lowCapRows = Iminus S r
  h4 : T.lowCapCols = Vcap S r
  hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u
  hL : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.lowerHeight u
  hcap : T.c ∈ T.capRows
  hcols : ∀ y ∈ T.capCols, y < T.c
  e1 : T.refRows = refRowsOf S ((A * g : ℕ) : ℤ) r
  e2 : T.refCols = refColsOf S ((A * g : ℕ) : ℤ) r
  e3 : T.lowRefRows = lowRowsOf S ((A * g : ℕ) : ℤ) r
  e4 : T.lowRefCols = lowColsOf S ((A * g : ℕ) : ℤ) r
  hσ : T.σ = σ
  hτ : T.τ = τ

/-- The data of a template passes along a translation of the diagram. -/
theorem ActualBase.translate {S : Diagram} (hS : IsConnectedSkew S) (t : ℤ × ℤ)
    {r A g : ℕ} {σ τ : ℤ} {T : CapTemplate} (h : ActualBase S r A g σ τ T) :
    ActualBase (SkewGluing.translate t S) r A g σ τ T where
  hA := h.hA
  hc := h.hc
  h1 := by rw [Ucap_translate hS]; exact h.h1
  h2 := by rw [Cplus_translate hS]; exact h.h2
  h3 := by rw [Iminus_translate hS]; exact h.h3
  h4 := by rw [Vcap_translate hS]; exact h.h4
  hU := h.hU
  hL := h.hL
  hcap := h.hcap
  hcols := h.hcols
  e1 := by rw [refRowsOf_translate hS]; exact h.e1
  e2 := by rw [refColsOf_translate hS]; exact h.e2
  e3 := by rw [lowRowsOf_translate hS]; exact h.e3
  e4 := by rw [lowColsOf_translate hS]; exact h.e4
  hσ := h.hσ
  hτ := h.hτ

section Comparison

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ}

/-- The cap template of the larger chart, in case (a) or (d), on the source. -/
theorem actualBase_F (hd1 : markKind χ.ω = .distinct) (hd2 : markKind χ'.ω = .distinct)
    (hDl : IsLine χ.D) (hCl : IsLine χ'.D) (hpA : c.p = A * g) (hqB : c.q = B * g) (hBA : B < A)
    (hB2 : 2 ≤ B) (hcop : Nat.Coprime A B) (hspan : span F = L * g + r) (hr0 : 0 < r)
    (hrg : r < g) {σ τ : ℤ} (hσ0 : 0 ≤ σ) (hσc : σ ≤ r) (hτ0 : 0 ≤ τ) (hτc : τ ≤ r)
    (hpr : CapProfile (cellProfile F).2 (B * g) r ((L * g : ℕ) : ℤ) σ τ)
    (hcase : χ.ω.case = .a ∨ χ.ω.case = .d) :
    ∃ T : CapTemplate, ActualBase F r A g σ τ T ∧ (χ.ω.case = .a → T.kind ≠ .mixed) ∧
      (χ.ω.case = .d → T.kind = .mixed) := by
  have hAL := two_A_le_L c hpA hspan hrg
  have hP := (wholeParentP_both c hd1 hd2 hDl hCl hpA hqB hB2 hcop hspan hr0 hrg).1
  obtain ⟨t0, hFt⟩ := c.minF.2.1
  have hS : IsConnectedSkew χ.parent := hP.1
  have hspanS : span χ.parent = L * g + r := by rw [← hspan, hFt, span_translate]
  have hPH : HasPHeights χ.parent g r := hP.hasPHeights
  have hW : χ.ω.W.Nonempty := by
    by_contra hne
    have hW0 : χ.ω.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have : markKind χ.ω = .empty := by
      unfold markKind
      have : χ.ω.width = 0 := by simp [MarkedInner.width, span, contents, hW0]
      simp [this]
    rw [hd1] at this
    exact absurd this (by decide)
  have hA2 : 2 ≤ A := by omega
  obtain ⟨T, hA, hc, h1, h2, h3, h4, hU, hL, hcap, hcols, e1, e2, e3, e4, k1, k2⟩ :=
    capTemplate_of_comparison_kind c hcase hd1 hDl hpA hA2 hspan hr0 hrg hP
  obtain ⟨a1, a2, a3, a4, a5⟩ := capProfile_of_template hS hPH hspanS hr0 hrg hBA hAL
    (by omega) hA hc h1 h2 h3 h4 e1 e2 e3 e4
  have a5' : CapProfile (cellProfile F).2 (B * g) r ((L * g : ℕ) : ℤ) T.σ T.τ := by
    rw [hFt, cellProfile_translate hS]; exact a5
  obtain ⟨hs, ht⟩ := capProfile_unique hpr a5' ⟨hσ0, hσc⟩ ⟨a1, a2⟩ ⟨hτ0, hτc⟩ ⟨a3, a4⟩
  refine ⟨T, ?_, k1, k2⟩
  rw [hFt]
  exact ActualBase.translate hS t0 ⟨hA, hc, h1, h2, h3, h4, fun u a b => hU u a (by rw [hc] at b; exact b),
    fun u a b => hL u a (by rw [hc] at b; exact b), by rw [hc]; exact hcap,
    fun y hy => by rw [hc]; exact hcols y hy, e1, e2, e3, e4, hs.symm, ht.symm⟩

/-- The cap template of the larger chart, in case (b) or (c), on the antitranspose of the
source. -/
theorem actualBase_AT (hd1 : markKind χ.ω = .distinct) (hd2 : markKind χ'.ω = .distinct)
    (hDl : IsLine χ.D) (hCl : IsLine χ'.D) (hpA : c.p = A * g) (hqB : c.q = B * g) (hBA : B < A)
    (hB2 : 2 ≤ B) (hcop : Nat.Coprime A B) (hspan : span F = L * g + r) (hr0 : 0 < r)
    (hrg : r < g) {σ τ : ℤ} (hσ0 : 0 ≤ σ) (hσc : σ ≤ r) (hτ0 : 0 ≤ τ) (hτc : τ ≤ r)
    (hpr : CapProfile (cellProfile F).2 (B * g) r ((L * g : ℕ) : ℤ) σ τ)
    (hcase : χ.ω.case = .b ∨ χ.ω.case = .c) :
    ∃ T : CapTemplate, ActualBase (antitranspose F) r A g σ τ T ∧
      (χ.ω.case = .b → T.kind ≠ .mixed) ∧ (χ.ω.case = .c → T.kind = .mixed) := by
  have hAL := two_A_le_L c hpA hspan hrg
  have hP := (wholeParentP_both c hd1 hd2 hDl hCl hpA hqB hB2 hcop hspan hr0 hrg).1
  obtain ⟨t0, hFt⟩ := c.minF.2.1
  have hS : IsConnectedSkew χ.parent := hP.1
  have hspanS : span χ.parent = L * g + r := by rw [← hspan, hFt, span_translate]
  have hPH : HasPHeights χ.parent g r := hP.hasPHeights
  have hcM : (r : ℤ) + ((B * g : ℕ) : ℤ) ≤ ((L * g : ℕ) : ℤ) := by
    have : (B + 1) * g ≤ L * g := Nat.mul_le_mul_right _ (by omega)
    push_cast; nlinarith
  have hW : χ.ω.W.Nonempty := by
    by_contra hne
    have hW0 : χ.ω.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have : markKind χ.ω = .empty := by
      unfold markKind
      have : χ.ω.width = 0 := by simp [MarkedInner.width, span, contents, hW0]
      simp [this]
    rw [hd1] at this
    exact absurd this (by decide)
  have hper : χ.ω.period = ((A * g : ℕ) : ℤ) := by
    have h1 : c.p = χ.period.toNat := rfl
    have h2 : χ.period = χ.ω.period := rfl
    have := c.minF.1.2.2.2.period_pos
    omega
  have hA2 : 2 ≤ A := by omega
  obtain ⟨T, hA, hc, h1, h2, h3, h4, hU, hL, hcap, hcols, e1, e2, e3, e4, k1, k2⟩ :=
    capTemplate_of_chart_anti_kind c.minF.1 hW hcase hDl hper hA2 hspanS hr0 hrg hP
  have hSa := isConnectedSkew_antitranspose hS
  have hspA : span (antitranspose χ.parent) = L * g + r := by
    rw [span_antitranspose]; exact hspanS
  obtain ⟨a1, a2, a3, a4, a5⟩ := capProfile_of_template hSa hPH.antitranspose_of hspA hr0
    hrg hBA hAL (by omega) hA hc h1 h2 h3 h4 e1 e2 e3 e4
  have a6 := capProfile_antitranspose hSa (by omega) hcM (by rw [hspA]; push_cast; omega) a5
  rw [antitranspose_antitranspose] at a6
  have a5' : CapProfile (cellProfile F).2 (B * g) r ((L * g : ℕ) : ℤ) T.σ T.τ := by
    rw [hFt, cellProfile_translate hS]; exact a6
  obtain ⟨hs, ht⟩ := capProfile_unique hpr a5' ⟨hσ0, hσc⟩ ⟨a1, a2⟩ ⟨hτ0, hτc⟩ ⟨a3, a4⟩
  refine ⟨T, ?_, k1, k2⟩
  rw [hFt, antitranspose_translate]
  exact ActualBase.translate hSa _ ⟨hA, hc, h1, h2, h3, h4, fun u a b => hU u a (by rw [hc] at b; exact b),
    fun u a b => hL u a (by rw [hc] at b; exact b), by rw [hc]; exact hcap,
    fun y hy => by rw [hc]; exact hcols y hy, e1, e2, e3, e4, hs.symm, ht.symm⟩

end Comparison

end SkewRibbonPeriod
