/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.FirstHeadComposite
import SkewRestorationClock.Grid.ThinInclInstances
import SkewRestorationClock.Strip.WordsTurn
import SkewRestorationClock.Windows.BordersWinMatePrivate
import SkewRestorationClock.Domino.SelInclAssembly
import SkewRestorationClock.Statements.Setting
import SkewRestorationClock.Statements.Headline
import SkewRestorationClock.Grid.PrivateReturn

/-!
# The inputs of the route for the members of the prescribed fiber

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:include`), «Whole components and the two end windows» (`lem:windows`) and the prescribed
fiber of `thm:fiber`.

`turnedIncl_of_firstHeadBetween`: `Cell.FirstHeadBetween` at the window `a` with the terminal window
`b = a + s'` contains the inclusion of the reversed selections at the window `s'`.  For a member `H`
of the prescribed fiber of a chart (`B ∘_ω E`, or the half-turn of such a board, `B` any connected
outer of the span of the outer of the chart) the window inclusions of the proper selections hold at
every internal head, in both readings (`selIncl_of_fiber`), so `NonribbonThinInclAt` holds at
every chart for every such `H` (`thinIncl_of_fiber`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Strip SkewRestorationClock.Cell SkewRestorationClock.Grid
  SkewRestorationClock.Windows

theorem turnedIncl_of_firstHeadBetween {m a b w s' : ℕ} {C I : Finset (Fin (m + 1))}
    (hbm : b + w = m) (hw0 : 0 + (w + 1) ≤ m + 1) (hws : a + (w + 1) ≤ m + 1)
    (hs : a + s' = b) (hws' : s' + (w + 1) ≤ m + 1)
    (h : FirstHeadBetween C I a b w hbm hw0 hws) :
    Incl w s' hw0 hws' (I.map Fin.revPerm.toEmbedding) (C.map Fin.revPerm.toEmbedding) := by
  obtain ⟨-, hC3, hI4⟩ := h
  have hrev0 : b + (w + 1) + 0 = m + 1 := by omega
  have hrev1 : a + (w + 1) + s' = m + 1 := by omega
  have hbw : b + (w + 1) ≤ m + 1 := by omega
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [mem_winSel_rev' hrev0 hw0 hbw] at hx
    rw [mem_winSel_rev' hrev1 hws' hws]
    rw [Ribbon.mem_winSel_iff] at hx ⊢
    have := hC3 (Fin.rev x : Fin (w + 1)) (by have := (Fin.rev x).isLt; omega) (by
      simpa [winEmb] using hx)
    simpa [winEmb] using this
  · rw [mem_winSel_rev' hrev1 hws' hws] at hx
    rw [Finset.mem_insert, mem_winSel_rev' hrev0 hw0 hbw]
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      rw [Ribbon.mem_winSel_iff] at hx ⊢
      by_contra hn
      have hlt : ((Fin.rev x : Fin (w + 1)) : ℕ) < w := by
        have : (x : ℕ) ≠ 0 := fun e => hx0 (Fin.ext e)
        simp only [Fin.val_rev]; omega
      have h1 := hI4 (Fin.rev x : Fin (w + 1)) hlt (by simpa [winEmb] using hn)
      exact h1 (by simpa [winEmb] using hx)

/-- A member of the prescribed fiber of the chart `χ`, as the diagram `PH.cells` of a profile. -/
def InFiber (χ : Chart) {r : ℕ} (PH : Profile (r + 1)) : Prop :=
  PH.cells ∈ markedFiber χ.ω (cellSchur χ.D)

/-- **`PH.cells` is a composition board over a legal mark of the pitch and width of `χ` and a
connected outer of the span of `χ.D`.** -/
def ComposedOver (χ : Chart) (p : ℕ) {r : ℕ} (PH : Profile (r + 1)) : Prop :=
  ∃ (ω' : MarkedInner) (B : Diagram) (t : ℤ × ℤ), ω'.IsLegal ∧ ω'.period = p ∧
    ω'.width = χ.ω.width ∧ IsConnectedSkew B ∧ span B = span χ.D ∧
    PH.cells = translate t (ω'.compose B)

/-- A member of the prescribed fiber is composed over `ω` or its half-turn. -/
theorem composedOver_of_fiber {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p) {r : ℕ}
    {PH : Profile (r + 1)} (h : InFiber χ PH) : ComposedOver χ p PH := by
  obtain ⟨B, hB, -, hS, ⟨t, ht⟩ | ⟨t, ht⟩⟩ := h
  · refine ⟨χ.ω, B, t, hχ.1.2.2.2, hχ.2, rfl, hB, ?_, ht⟩
    exact span_eq_of_cellSchur_eq hB hχ.1.1 hS
  · refine ⟨χ.ω.rotate, B, t, MarkedInner.isLegal_rotate hχ.1.2.2.2, by
      rw [MarkedInner.period_rotate]; exact hχ.2, MarkedInner.width_rotate _, hB, ?_, ht⟩
    exact span_eq_of_cellSchur_eq hB hχ.1.1 hS

/-- A mate with a proper legal chart of the same pitch, width and outer span (the chart clause of
`PitchConclusion`) is composed over the mark of that chart. -/
theorem composedOver_of_chart {χ χ' : Chart} {p : ℕ} (hχ' : IsProperLegalOfPitch χ' p) {r : ℕ}
    {PH : Profile (r + 1)} (hch : χ'.IsChartOf PH.cells) (hw : χ'.ω.width = χ.ω.width)
    (hs : span χ'.D = span χ.D) : ComposedOver χ p PH := by
  obtain ⟨t, ht⟩ := hch
  exact ⟨χ'.ω, χ'.D, t, hχ'.1.2.2.2, hχ'.2, hw, hχ'.1.1, hs, ht⟩

/-- **`FirstHeadBetween` at every internal head of a member of the prescribed fiber.** -/
theorem firstHeadBetween_of_fiber {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p) {r : ℕ}
    (PH : Profile (r + 1)) (h : ComposedOver χ p PH) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < span χ.D)
    (hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1)
    (hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1)
    (hbm : span χ.D * p + χ.ω.width = Prof.span PH) :
    Cell.FirstHeadBetween (Finset.univ.image (Prof.properCol PH))
      (Finset.univ.image (Prof.properRow PH)) (j * p) (span χ.D * p) χ.ω.width hbm hw0 hws := by
  obtain ⟨ω', B, t, hω, hp, hwid, hB, hBs, hcells⟩ := h
  obtain ⟨-, -, -, hp2, -⟩ := hχ.span_data ⟨0, SkewGluing.translate_zero.symm⟩
  have key := firstHeadBetween_of_composite (ω := ω') (p := p) PH hω hp hp2 hB
    ⟨-t, eq_translate_symm hcells⟩ (j := j) hj1 (by rw [hBs]; exact hjM) PH 0
    SkewGluing.translate_zero.symm (by rw [hwid]; exact hw0) (by rw [hwid]; exact hws)
    (by rw [hBs, hwid]; exact hbm)
  exact fhb_conv rfl (by rw [hBs]) hwid.symm key

/-- **The window inclusions of the proper selections at every internal head, in both readings, for
a member of the prescribed fiber.** -/
theorem selIncl_of_fiber {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p) {r : ℕ}
    (PH : Profile (r + 1)) (h : ComposedOver χ p PH) {M' : ℕ} (hM' : span χ.D = M' + 1)
    (hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1) :
    Domino.SelInclConcl PH χ.ω.width p M' hw0 := by
  obtain ⟨hspanF, -, hM, hp2, hw⟩ := hχ.span_data ⟨0, SkewGluing.translate_zero.symm⟩
  obtain ⟨ω', B, t, hω, hp, hwid, hB, hBs, hcells⟩ := id h
  have hspP : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    have := prof_span_of_composite hω hp hB hcells
    rw [hBs, hM', hwid] at this; exact this
  have hbm : span χ.D * p + χ.ω.width = Prof.span PH := by rw [hM', hspP]
  have hfhb := fun j (hj1 : 1 ≤ j) (hjM : j < M' + 1)
    (hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1) =>
    firstHeadBetween_of_fiber hχ PH h hj1 (by rw [hM']; exact hjM) hw0 hws hbm
  refine ⟨fun j hj1 hjM hws => (hfhb j hj1 hjM hws).1, fun j hj1 hjM hws => ?_⟩
  have hjp : j * p + (M' + 1 - j) * p = (M' + 1) * p := by
    rw [← Nat.add_mul]; congr 1; omega
  have hws0 : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by
    have := Nat.mul_le_mul_right p (show j ≤ M' + 1 by omega); omega
  have hbm' : (M' + 1) * p + χ.ω.width = Prof.span PH := hspP.symm
  have h1 : Cell.FirstHeadBetween (Finset.univ.image (Prof.properCol PH))
      (Finset.univ.image (Prof.properRow PH)) (j * p) ((M' + 1) * p) χ.ω.width hbm' hw0 hws0 :=
    fhb_conv rfl (by rw [hM']) rfl (hfhb j hj1 hjM hws0)
  exact turnedIncl_of_firstHeadBetween (s' := (M' + 1 - j) * p) hbm' hw0 hws0 hjp hws h1

/-- **`NonribbonThinInclAt` at every chart, for every member of the prescribed fiber.** -/
theorem thinIncl_of_fiber {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p) {r : ℕ}
    (PH : Profile (r + 1)) (h : ComposedOver χ p PH) {M' : ℕ} (hM' : span χ.D = M' + 1) :
    NonribbonThinInclAt χ p PH M' := fun hw0 j hj1 hjM _ =>
  ⟨fun hws => (selIncl_of_fiber hχ PH h hM' hw0).1 j hj1 hjM hws,
    fun hws => (selIncl_of_fiber hχ PH h hM' hw0).2 j hj1 hjM hws⟩

/-- **The private words of a composition board** are those of the inner of its mark, in the
`PrivateBitsFromK` form. -/
theorem privateBits_of_composedOver {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p) {r : ℕ}
    (PH : Profile (r + 1)) (h : ComposedOver χ p PH) :
    ∃ K : Diagram, Grid.PrivateBitsFromK p χ.ω.width (span χ.D) PH.cells K := by
  obtain ⟨ω', B, t, hω, hp, hwid, hB, hBs, hcells⟩ := h
  obtain ⟨-, -, -, hp2, -⟩ := hχ.span_data ⟨0, SkewGluing.translate_zero.symm⟩
  refine ⟨ω'.E, fun i hi r' hr1 hr2 => ?_⟩
  exact Windows.mate_private_words hω hp hp2 hB hcells hwid (by rw [hBs]; exact hi) r' hr1 hr2

/-- **`HeadLayoutPAt` with `large` empty** for a board composed over a legal mark. -/
theorem headLayoutPAt_of_composedOver (m : ℕ) {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) {r : ℕ} (PH : Profile (r + 1)) (h : ComposedOver χ p PH) :
    HeadLayoutPAt m χ p PH :=
  ⟨fun _ _ => False, fun _ _ hl => hl.elim, fun _ hj1 hjM _ hw0 hws hbm =>
    firstHeadBetween_of_fiber hχ PH h hj1 hjM hw0 hws hbm⟩

/-- **The inputs of the route for the boards composed over a legal mark**, at one proper legal
chart: the head layout (`large` empty), the window inclusions of the proper selections at every
internal head in both readings (and so at the thin heads), and the private words of an inner. -/
def RouteInputsAt (χ : Chart) (p : ℕ) {r : ℕ} (PH : Profile (r + 1)) : Prop :=
  (∀ m, HeadLayoutPAt m χ p PH) ∧
    (∀ {M' : ℕ}, span χ.D = M' + 1 → NonribbonThinInclAt χ p PH M' ∧
      ∀ hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1,
        Domino.SelInclConcl PH χ.ω.width p M' hw0) ∧
    ∃ K : Diagram, Grid.PrivateBitsFromK p χ.ω.width (span χ.D) PH.cells K

theorem routeInputsAt_of_composedOver {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    {r : ℕ} (PH : Profile (r + 1)) (h : ComposedOver χ p PH) : RouteInputsAt χ p PH :=
  ⟨fun m => headLayoutPAt_of_composedOver m hχ PH h,
    fun hM' => ⟨thinIncl_of_fiber hχ PH h hM', fun hw0 => selIncl_of_fiber hχ PH h hM' hw0⟩,
    privateBits_of_composedOver hχ PH h⟩

/-- **The fiber version of the route.**  For every proper legal chart and every member of its
prescribed fiber, every input of the route holds. -/
def NonribbonInputsOfFiber : Prop :=
  ∀ (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → ∀ {r : ℕ} (PH : Profile (r + 1)),
    InFiber χ PH → RouteInputsAt χ p PH

theorem nonribbonInputsOfFiber : NonribbonInputsOfFiber :=
  fun _ _ hχ _ PH h => routeInputsAt_of_composedOver hχ PH (composedOver_of_fiber hχ h)

/-- **The same for every mate with a chart of the pitch, width and outer span of `χ`** (the chart
clause of `PitchConclusion`). -/
theorem routeInputsAt_of_chart {χ χ' : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hχ' : IsProperLegalOfPitch χ' p) {r : ℕ} (PH : Profile (r + 1))
    (hch : χ'.IsChartOf PH.cells) (hw : χ'.ω.width = χ.ω.width) (hs : span χ'.D = span χ.D) :
    RouteInputsAt χ p PH :=
  routeInputsAt_of_composedOver hχ PH (composedOver_of_chart hχ' hch hw hs)

/-- **The route inputs for every connected Schur mate of a source-minimal chart, from
`ThmFiberContained`** (`thm:fiber`, the inclusion: every connected Schur mate lies in the
prescribed fiber).  The pitch is that of the chart. -/
theorem routeInputsAt_of_thmFiberContained (hfib : ThmFiberContained) {F : Diagram} {χ : Chart}
    (hmin : χ.IsSourceMinimal F) (hlj : LowerJointPackage F.card) {r : ℕ} (PH : Profile (r + 1))
    (hS : cellSchur PH.cells = cellSchur F) : RouteInputsAt χ χ.period.toNat PH :=
  routeInputsAt_of_composedOver (isProperLegalOfPitch_toNat hmin.1) PH
    (composedOver_of_fiber (isProperLegalOfPitch_toNat hmin.1)
      (hfib F χ hmin hlj PH.cells ⟨PH.isConnectedSkew_cells, hS⟩))

end SkewRestorationClock.Ribbon
