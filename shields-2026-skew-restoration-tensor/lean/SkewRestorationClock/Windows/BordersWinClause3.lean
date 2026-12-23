/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinClause3.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Windows.BordersWinFirst
import SkewRestorationClock.Windows.Lemma
import SkewGluing.Local.Windows
import SkewGluing.Local.Final

/-!
# `lem:windows`, third clause: the inners of the charts of the large intervals are one `K`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "In particular the inners of all the noncell charts and the cell components
themselves are a single literal diagram `K` up to translation."

`cell_translate_of_windows`: a cell component `Y` (connected, span `p + w`, a single cell on the
diagonal `w`) agreeing in its windows with `H` is a translate of the inner `E` of a chart that
agrees with `H`.  The single cell on the diagonal `w` is the proper cut after `w` of the cell
component (tex l. 521: from `lem:paired` and the cuts of `E`).

`inners_translate_of_windows`: let `Y₁`, `Y₂` be translates of composites `ω₁ ∘ D₁`, `ω₂ ∘ D₂` of
legal marks with nonempty overlap `W` (width `> 0`), of one period `p` and one width, over connected
outers.  If both agree in their first and last `p`-diagonal windows with one diagram `H` (the second
clause of `lem:windows`), the inners are translates: `ω₂.E = translate δ ω₁.E`
(`IsLegalNonempty.windows_determine`).  The charts need not have the same mark: the first and last
windows of `ω ∘ D` are those of `E` placed at the ends of `D`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Words

theorem lastWindowP_translate {D : Diagram} (hD : D.Nonempty) (v : ℤ × ℤ) (p : ℕ) :
    lastWindowP p (translate v D) = translate v (lastWindowP p D) := by
  ext x
  simp only [lastWindowP, Finset.mem_filter, mem_translate, maxContent_translate hD]
  have : content (x - v) = content x - content v := by simp [content]; ring
  rw [this]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- **The inners of the charts of two intervals that agree in their windows with `H` are
translates of each other.** -/
theorem inners_translate_of_windows {ω₁ ω₂ : MarkedInner} {D₁ D₂ Y₁ Y₂ H : Diagram} {p : ℕ}
    {u₁ u₂ : ℤ × ℤ} (h₁ : ω₁.IsLegalNonempty) (h₂ : ω₂.IsLegalNonempty)
    (hD₁ : IsConnectedSkew D₁) (hD₂ : IsConnectedSkew D₂) (hp₁ : ω₁.period = p)
    (hp₂ : ω₂.period = p) (hw : ω₂.width = ω₁.width) (hY₁ : Y₁ = translate u₁ (ω₁.compose D₁))
    (hY₂ : Y₂ = translate u₂ (ω₂.compose D₂)) (hA₁ : WindowsAgree p Y₁ H)
    (hA₂ : WindowsAgree p Y₂ H) : ∃ δ, ω₂.E = translate δ ω₁.E := by
  have hl₁ : ω₁.IsLegal := h₁.1
  have hl₂ : ω₂.IsLegal := h₂.1
  have hC₁ := MarkedInner.IsLegal.isConnectedSkew_compose hl₁ hD₁
  have hC₂ := MarkedInner.IsLegal.isConnectedSkew_compose hl₂ hD₂
  have hne₁ : (ω₁.compose D₁).Nonempty := hC₁.2.1
  have hne₂ : (ω₂.compose D₂).Nonempty := hC₂.2.1
  have hA : WindowsAgree p Y₂ Y₁ := hA₂.trans hA₁.symm
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hA
  rw [hY₁, hY₂, firstWindow_translate hne₁, firstWindow_translate hne₂,
    translate_translate_eq] at ha
  rw [hY₁, hY₂, lastWindowP_translate hne₁, lastWindowP_translate hne₂,
    translate_translate_eq] at hb
  have inv : ∀ (X : Diagram) (c d : ℤ × ℤ), translate c (translate d X) = translate (c + d) X :=
    fun X c d => translate_translate_eq c d X
  have tc : ∀ (X Z : Diagram) (c d : ℤ × ℤ), translate c X = translate d Z →
      translate (c - d) X = Z := by
    intro X Z c d h
    have := congrArg (SkewGluing.translate (-d)) h
    rw [inv, inv] at this
    simpa [SkewGluing.translate_zero, sub_eq_add_neg, add_comm] using this
  have e1 : firstWindow p (ω₁.compose D₁) = (ω₁.compose D₁).filter fun x =>
      content x ≤ minContent (ω₁.compose D₁) + ω₁.period - 1 := by
    unfold firstWindow; exact Finset.filter_congr fun x _ => by omega
  have e2 : firstWindow p (ω₂.compose D₂) = (ω₂.compose D₂).filter fun x =>
      content x ≤ minContent (ω₂.compose D₂) + ω₁.period - 1 := by
    unfold firstWindow; exact Finset.filter_congr fun x _ => by omega
  have f1 : lastWindowP p (ω₁.compose D₁) = (ω₁.compose D₁).filter fun x =>
      maxContent (ω₁.compose D₁) - ω₁.period + 1 ≤ content x := by
    unfold lastWindowP; exact Finset.filter_congr fun x _ => by omega
  have f2 : lastWindowP p (ω₂.compose D₂) = (ω₂.compose D₂).filter fun x =>
      maxContent (ω₂.compose D₂) - ω₁.period + 1 ≤ content x := by
    unfold lastWindowP; exact Finset.filter_congr fun x _ => by omega
  rw [e1, e2] at ha
  rw [f1, f2] at hb
  -- ha : translate u₂ W₂ = translate (a + u₁) W₁ ; we need translate σ W₁ = W₂
  have g1 := tc _ _ _ _ ha.symm
  have g2 := tc _ _ _ _ hb.symm
  exact h₁.windows_determine h₂ hD₁ hD₂ (by rw [hp₁, hp₂]) (by
    show (ω₂.width : ℤ) = ω₁.width; rw [hw]) g1 g2

set_option maxHeartbeats 1600000 in
/-- **A cell component that agrees in its windows with `H` is a translate of the inner `E`.**
`hsing` says the diagonal `w` of the cell component is a single cell (its height at `w` is one:
the proper cut after `w`, which the paper takes from `lem:paired` and the cuts of `E`). -/
theorem cell_translate_of_windows {ω : MarkedInner} {D Y₁ Y H : Diagram} {p : ℕ} {u : ℤ × ℤ}
    (h : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hp : ω.period = p)
    (hY₁ : Y₁ = translate u (ω.compose D)) (hA₁ : WindowsAgree p Y₁ H) (hYc : IsConnectedSkew Y)
    (hYs : span Y = p + ω.width)
    (hsing : diagLo Y (minContent Y + ω.width) = diagHi Y (minContent Y + ω.width))
    (hAY : WindowsAgree p Y H) : ∃ δ, Y = translate δ ω.E := by
  have hl : ω.IsLegal := h.1
  have hC := MarkedInner.IsLegal.isConnectedSkew_compose hl hD
  have hne : (ω.compose D).Nonempty := hC.2.1
  have hA : WindowsAgree p Y Y₁ := hAY.trans hA₁.symm
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hA
  rw [hY₁, firstWindow_translate hne, translate_translate_eq] at ha
  rw [hY₁, lastWindowP_translate hne, translate_translate_eq] at hb
  have hspY := span_eq_of_isConnectedSkew hYc
  have e1 : firstWindow p (ω.compose D) = (ω.compose D).filter fun x =>
      content x ≤ minContent ω.E + minContent D * ω.period + ω.period - 1 := by
    unfold firstWindow
    rw [MarkedInner.IsLegal.minContent_compose hl hD]
    exact Finset.filter_congr fun x _ => by omega
  have e2 : firstWindow p Y = Y.filter fun y => content y ≤ minContent Y + p - 1 := by
    unfold firstWindow; exact Finset.filter_congr fun x _ => by omega
  have f1 : lastWindowP p (ω.compose D) = (ω.compose D).filter fun x =>
      minContent ω.E + maxContent D * ω.period + ω.width ≤ content x := by
    unfold lastWindowP
    rw [MarkedInner.IsLegal.maxContent_compose hl hD]
    exact Finset.filter_congr fun x _ => by omega
  have f2 : lastWindowP p Y = Y.filter fun y => minContent Y + ω.width ≤ content y := by
    unfold lastWindowP; exact Finset.filter_congr fun x _ => by omega
  rw [e1, e2, MarkedInner.IsLegal.compose_first_window hl hD, translate_translate_eq] at ha
  rw [f1, f2, MarkedInner.IsLegal.compose_last_window hl hD, translate_translate_eq] at hb
  rw [hp] at ha
  have hs1 := h.lo_w_eq_hi_w
  unfold MarkedInner.lo MarkedInner.hi MarkedInner.widthZ at hs1
  have hspE := h.span_eq
  unfold MarkedInner.widthZ at hspE
  have hwq := h.width_lt_period
  unfold MarkedInner.widthZ at hwq
  have hwp := h.width_pos
  unfold MarkedInner.widthZ at hwp
  exact SkewGluing.MarkedInner.eq_translate_of_windows (E := ω.E) (E' := Y) (q := (p : ℤ))
    (w := (ω.width : ℤ))
    h.isConnectedSkew_E hYc (by rw [hspE, hp]) (by exact_mod_cast hYs) (by omega)
    (by rw [← hp]; exact hwq) hs1 hsing ha.symm hb.symm

end SkewRestorationClock.Windows
