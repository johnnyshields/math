/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinCellSchur.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Windows.BordersWinCellCut
import SkewRestorationClock.Windows.BordersWinCompBounds
import SkewRestorationClock.Windows.BordersWinCompComposite
import SkewRestorationClock.Windows.BordersWinSchurPos
import SkewRestorationClock.Strip.WordsLargeBridge
import SkewGluing.Decoder
import SkewRestorationClock.Windows.BordersWinClause3

/-!
# The components of span `p + w` realize `s_E`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, first paragraph and the definition of a large component): "By the corner transport
theorem each such factor of the corner on the source is the function of `D_i ∘_ω E` for a component
`D_i` of `D⁻`, once per occurrence.  Its span is `l p + w`, `l = N_{D_i}`" and "At `l = 1` ... the
component is a realization of `s_E`."

`cellComp_cellSchur_eq_E`: a positive component of span `p + w` (`l = 1`) of a composite profile
`ω ∘ A` is a translate of `ω.compose D` with `D` a connected diagram of span `1`, a single cell
(`exists_composite_comp`, `eq_singleton_of_span_one`), and the composite of a single cell is a
translate of `E` (`compose_singleton'`): its skew Schur function is that of `E`.  The bounds on `a`
come from `posComp_bounds_composite`.

`cellSchur_mate_comp_eq_E`: for a `Setting` of span `s = p + w` whose source is a composite with
`LargeHeights`, every mate component of the prime has the skew Schur function of `E`
(`cellSchur_comp_occ_eq`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Strip

variable {ω : MarkedInner} {p : ℕ}

/-- **A positive component of span `p + w` of a composite profile realizes `s_E`.** -/
theorem cellComp_cellSchur_eq_E {n : ℕ} (P : Profile n) {A : Diagram} {v : ℤ × ℤ} {a d b : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hA : IsConnectedSkew A)
    (hcells : P.cells = translate v (ω.compose A)) (h : IsPosComp (profRows P, profCols P) d b)
    (hd : d = a * p) (hb : b = (a + 1) * p + ω.width) :
    cellSchur (compProfile h).cells = cellSchur ω.E := by
  obtain ⟨ha1, hal⟩ := posComp_bounds_composite P hω hp hA hcells (l := 1) h hd hb
  obtain ⟨D, hD, hsD, u, hu⟩ := exists_composite_comp P hω hp hf hA hcells ha1 (by norm_num) hal
    h hd hb
  obtain ⟨c, rfl⟩ := MarkedInner.eq_singleton_of_span_one hD hsD
  rw [hu, MarkedInner.compose_singleton', translate_translate, cellSchur_translate]

/-- **Every mate component of the prime of a `Setting` of span `p + w` realizes `s_E`**, when the
source is a composite over a chart with `LargeHeights`. -/
theorem cellSchur_mate_comp_eq_E {n₁ n₂ w M : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}
    (S : Setting p w (p + w) f P₁ P₂) {A : Diagram} {v : ℤ × ℤ} (hω : ω.IsLegal)
    (hper : ω.period = p) (hwid : ω.width = w) (hf : 2 ≤ p) (hA : IsConnectedSkew A)
    (hspA : span A = M) (hcells : P₁.cells = translate v (ω.compose A))
    (hLH : LargeHeights (ω.compose A) p w (Prof.span P₁)) {i : ℕ} (hi : i < S.O₂.r) :
    cellSchur (compProfile (S.O₂.flags.comp i hi)).cells = cellSchur ω.E := by
  have hk : 0 < S.O₁.r := S.O₁.r_pos
  have hc₁ := S.O₁.flags.comp 0 hk
  have he₁ := S.O₁.e_eq 0 hk
  have hv : ∃ v', ω.compose A = translate v' P₁.cells := ⟨-v, eq_translate_symm hcells⟩
  have hspan : Prof.span P₁ = M * p + w := by
    rw [span_profile_composite P₁ hω hper hA hcells, hspA, hwid]
  obtain ⟨c, hcc, -, -⟩ := occOnGrid_of_largeHeights_len (t := 1) hv hspan hLH (by norm_num)
    (by ring) S.O₁ 1 le_rfl (by omega)
  have hb : S.O₁.e 0 = (c + 1) * p + ω.width := by
    rw [he₁, zero_add, hcc, hwid]; ring
  have hsrc := cellComp_cellSchur_eq_E P₁ hω hper hf hA hcells hc₁ (a := c) hcc hb
  exact (cellSchur_comp_occ_eq S.O₂ S.O₁ hi hk).trans hsrc

/-- At width zero the inner is its own first window: `span E = p`. -/
theorem firstWindow_inner_zero {ω : MarkedInner} (hω : ω.IsLegal) (hp : ω.period = p)
    (hw0 : ω.width = 0) :
    ω.E.filter (fun y => content y ≤ minContent ω.E + ω.period - 1) = ω.E := by
  have hE : IsConnectedSkew ω.E := hω.1.1
  have hspE : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
  have hsp := span_eq_of_isConnectedSkew hE
  refine Finset.filter_true_of_mem fun y hy => ?_
  have := le_maxContent (content_mem_contents hy)
  rw [hw0] at hspE
  omega

/-- **`lem:windows`, third clause at width zero.**  Two charts of one period `p` whose marks have
empty overlap (width `0`, the horizontal reading, "the prescribed edge convention at width zero",
tex l. 722) over connected outers, whose composites agree in their first `p`-diagonal windows with
`H`, have inners that are translates of each other: the first window of `ω ∘ D` is `E` placed at
the first diagonal of `D`, and `E` has span `p`. -/
theorem inners_translate_of_windows_zero {ω₁ ω₂ : MarkedInner} {D₁ D₂ Y₁ Y₂ H : Diagram}
    {u₁ u₂ : ℤ × ℤ} (h₁ : ω₁.IsLegal) (h₂ : ω₂.IsLegal) (hD₁ : IsConnectedSkew D₁)
    (hD₂ : IsConnectedSkew D₂) (hp₁ : ω₁.period = p) (hp₂ : ω₂.period = p)
    (hw₁ : ω₁.width = 0) (hw₂ : ω₂.width = 0) (hY₁ : Y₁ = translate u₁ (ω₁.compose D₁))
    (hY₂ : Y₂ = translate u₂ (ω₂.compose D₂)) (hA₁ : WindowsAgree p Y₁ H)
    (hA₂ : WindowsAgree p Y₂ H) : ∃ δ, ω₂.E = translate δ ω₁.E := by
  have hC₁ := MarkedInner.IsLegal.isConnectedSkew_compose h₁ hD₁
  have hC₂ := MarkedInner.IsLegal.isConnectedSkew_compose h₂ hD₂
  have hne₁ : (ω₁.compose D₁).Nonempty := hC₁.2.1
  have hne₂ : (ω₂.compose D₂).Nonempty := hC₂.2.1
  obtain ⟨⟨a, ha⟩, -⟩ := hA₂.trans hA₁.symm
  rw [hY₁, hY₂, firstWindow_translate hne₁, firstWindow_translate hne₂,
    translate_translate_eq] at ha
  have e1 : firstWindow p (ω₁.compose D₁) = (ω₁.compose D₁).filter fun x =>
      content x ≤ minContent ω₁.E + minContent D₁ * ω₁.period + ω₁.period - 1 := by
    unfold firstWindow
    rw [MarkedInner.IsLegal.minContent_compose h₁ hD₁]
    exact Finset.filter_congr fun x _ => by omega
  have e2 : firstWindow p (ω₂.compose D₂) = (ω₂.compose D₂).filter fun x =>
      content x ≤ minContent ω₂.E + minContent D₂ * ω₂.period + ω₂.period - 1 := by
    unfold firstWindow
    rw [MarkedInner.IsLegal.minContent_compose h₂ hD₂]
    exact Finset.filter_congr fun x _ => by omega
  rw [e1, e2, MarkedInner.IsLegal.compose_first_window h₁ hD₁,
    MarkedInner.IsLegal.compose_first_window h₂ hD₂, translate_translate_eq,
    translate_translate_eq] at ha
  have f₁ := firstWindow_inner_zero h₁ hp₁ hw₁
  have f₂ := firstWindow_inner_zero h₂ hp₂ hw₂
  rw [f₂, f₁] at ha
  refine ⟨(a + u₁ + ω₁.origin D₁ (sw D₁)) - (u₂ + ω₂.origin D₂ (sw D₂)) , ?_⟩
  have := congrArg (SkewGluing.translate (-(u₂ + ω₂.origin D₂ (sw D₂)))) ha
  rw [translate_translate_eq, translate_translate_eq] at this
  simpa [SkewGluing.translate_zero, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this

end SkewRestorationClock.Windows
