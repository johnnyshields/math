-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/StrictArea.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/StrictArea.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/StrictArea.lean (spanning ribbon head inclusions)
import SkewRibbonPeriod.Defs

/-!
# Strict area of factors and corner components

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`, `lem:strict-area`).

For a proper legal chart `F = D ∘_ω E`: `|E| < |F|`, `|D| < |F|`, and every connected component
of the southeast interior `F^-` has area less than `|F|`.

**Differs from the paper's route.**  The paper reads the area identity off the normalization
and takes weighted degrees.  Here `|D| < |F|` is proved by the injection `d ↦ L_ω(d) + sw(E)` of the
cells of `D` into `F`, whose image misses a cell on a content residue different from `sw(E)`'s,
and `|E| < |F|` by comparing spans.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- The southeast interior `S^- = {x ∈ S : x + (1,1) ∈ S}`. -/
def interior (S : Diagram) : Diagram := S.filter fun x => x + eCell ∈ S

theorem interior_ssubset {S : Diagram} (hS : S.Nonempty) : interior S ⊂ S := by
  refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h => ?_⟩
  obtain ⟨x, hx⟩ := hS
  have hk : content x ∈ contents S := content_mem_contents hx
  set k := content x
  have hm : (diagHi S k, diagHi S k + k) ∈ S := diagHi_mem hk
  have : (diagHi S k, diagHi S k + k) ∈ interior S := by rw [h]; exact hm
  have h2 : (diagHi S k, diagHi S k + k) + eCell ∈ S := (Finset.mem_filter.1 this).2
  have h3 := le_diagHi (D := S) (k := k) h2 (by simp [eCell])
  simp [eCell] at h3

open scoped Classical in
theorem card_component_interior_lt {S : Diagram} (hS : S.Nonempty) {C : Diagram}
    (hC : C ∈ edgeComponents (interior S)) : C.card < S.card := by
  have hsub : C ⊆ interior S := by
    unfold edgeComponents at hC
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hC
    exact Finset.filter_subset _ _
  exact (Finset.card_le_card hsub).trans_lt (Finset.card_lt_card (interior_ssubset hS))

/-- The cell of `F = D ∘_ω E` assigned to a cell `d` of the outer. -/
def anchor (ω : MarkedInner) (D : Diagram) (d : ℤ × ℤ) : ℤ × ℤ := ω.origin D d + sw ω.E

theorem content_anchor (ω : MarkedInner) (D : Diagram) (hE : ω.E.Nonempty) (d : ℤ × ℤ) :
    content (anchor ω D d) = content d * ω.period + minContent ω.E := by
  unfold anchor
  rw [content_add, MarkedInner.content_origin, content_sw hE]

theorem anchor_injOn (ω : MarkedInner) (D : Diagram) (hE : ω.E.Nonempty) (hp : 0 < ω.period) :
    Set.InjOn (anchor ω D) D := by
  intro d _ d' _ h
  have hc := congrArg content h
  rw [content_anchor ω D hE, content_anchor ω D hE] at hc
  have hj : content d = content d' := by
    have : content d * ω.period = content d' * ω.period := by omega
    exact Int.eq_of_mul_eq_mul_right hp.ne' this
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  unfold content at hj
  unfold anchor MarkedInner.origin at h1 h2
  cases hcase : ω.case <;> simp only [hcase, content, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub, eCell] at h1 h2 <;>
    rw [hj] at h1 h2 <;>
    refine Prod.ext ?_ ?_ <;> linarith

theorem card_translate' (u : ℤ × ℤ) (D : Diagram) : (translate u D).card = D.card :=
  Finset.card_image_of_injective _ (add_left_injective u)

/-- **`lem:strict-area`.** -/
theorem strict_area {χ : Chart} (h : χ.IsProperLegal) :
    χ.ω.E.card < χ.parent.card ∧ χ.D.card < χ.parent.card ∧
      ∀ C ∈ edgeComponents (interior χ.parent), C.card < χ.parent.card := by
  obtain ⟨hD, hDc, hEc, hω⟩ := h
  have hp0 : 0 < χ.ω.period := hω.period_pos
  have hp2 : 2 ≤ χ.ω.period := by
    have h2 := Chart.IsProperLegal.two_le_period (χ := χ) ⟨hD, hDc, hEc, hω⟩
    have hc : χ.period = χ.ω.period := rfl
    omega
  have hEconn : IsConnectedSkew χ.ω.E := hω.1.1
  have hEne : χ.ω.E.Nonempty := hEconn.2.1
  have hFconn : IsConnectedSkew χ.parent := hω.isConnectedSkew_compose hD
  have hDne : χ.D.Nonempty := hD.2.1
  have hspan : (span χ.parent : ℤ) = (span χ.D : ℤ) * χ.ω.period + χ.ω.width :=
    MarkedInner.span_compose hD hω
  have hspanE : (span χ.ω.E : ℤ) = χ.ω.period + χ.ω.width := hω.1.span_eq
  have hD2 : 2 ≤ span χ.D := two_le_span_of_two_le_card hD hDc
  obtain ⟨d₀, hd₀⟩ := hDne
  have hcopy : translate (χ.ω.origin χ.D d₀) χ.ω.E ⊆ χ.parent := by
    intro x hx
    change x ∈ χ.ω.compose χ.D
    rw [MarkedInner.mem_compose ⟨d₀, hd₀⟩]
    exact Or.inl ⟨d₀, hd₀, hx⟩
  refine ⟨?_, ?_, fun C hC => card_component_interior_lt hFconn.2.1 hC⟩
  · rw [← card_translate' (χ.ω.origin χ.D d₀) χ.ω.E]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hcopy, fun he => ?_⟩)
    have := congrArg span he
    rw [span_translate] at this
    have h1 : (span χ.ω.E : ℤ) = span χ.parent := by exact_mod_cast this
    nlinarith
  · have hinj := anchor_injOn χ.ω χ.D hEne hp0
    have hA : χ.D.image (anchor χ.ω χ.D) ⊆ χ.parent := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
      change anchor χ.ω χ.D d ∈ χ.ω.compose χ.D
      rw [MarkedInner.mem_compose ⟨d₀, hd₀⟩]
      refine Or.inl ⟨d, hd, ?_⟩
      rw [mem_translate]
      simpa [anchor] using sw_mem hEne
    have hcard : (χ.D.image (anchor χ.ω χ.D)).card = χ.D.card :=
      Finset.card_image_of_injOn hinj
    rw [← hcard]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hA, fun he => ?_⟩)
    have hsh := hEconn
    have hcont : minContent χ.ω.E + 1 ∈ contents χ.ω.E := by
      rw [(hasDiagonalShape_of_isConnectedSkew hEconn).mem_contents_iff]
      have := span_eq_of_isConnectedSkew hEconn
      have := minContent_mem hEne
      have := maxContent_mem hEne
      omega
    obtain ⟨i, hi⟩ := mem_contents_iff.1 hcont
    have hx : (χ.ω.origin χ.D d₀) + (i, i + (minContent χ.ω.E + 1)) ∈ χ.parent := by
      apply hcopy
      rw [mem_translate]
      simpa using hi
    rw [← he] at hx
    obtain ⟨d, -, hd⟩ := Finset.mem_image.1 hx
    have hc := congrArg content hd
    rw [content_anchor χ.ω χ.D hEne, content_add, MarkedInner.content_origin] at hc
    simp only [content] at hc
    have hk : ((d.2 - d.1) - (d₀.2 - d₀.1)) * χ.ω.period = 1 := by linarith
    generalize (d.2 - d.1) - (d₀.2 - d₀.1) = k at hk
    rcases le_or_gt k 0 with hk0 | hk0
    · nlinarith
    · nlinarith

end SkewRibbonPeriod
