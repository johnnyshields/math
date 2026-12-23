/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2CapDerive.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2CapChart
import SkewRestorationClock.Operators.Tied2HeadSel
import SkewRestorationClock.Operators.Tied2SigS
import SkewRestorationClock.Operators.Tied2SigStart
import SkewRestorationClock.Operators.Tied2Hsrc0
import SkewRestorationClock.Operators.TiedNeutral

/-!
# The caps of the source for a largest signature occurring once

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "The paired source heads have one terminal occurrence on \([c,w]\),
unchanged in the initial caps: clipping alters only the first component and cannot create this largest
span."

`uniqueCaps_of_data` derives `UniqueCaps` (R1, R2, R3) for a prime color `s` of span `d`, from the
maximality of `d` at an internal head, one start of `s` in the pair at the local position `0` of every
internal head (`hsrc0`), the vanishing of the bare first rows of the internal source heads above `d`, and
the orientation (the plain neutral head has no start at its local position `0`):

* (R1), (R2): `CapStarts` (`capStarts_of_chart`) and `caps_starts_of_capStarts`;
* (R3): the first row of the terminal head vanishes above `d` unless a signature of span above `d` opens at
  its local position `0`; such a start of a color `s'` of span `d' > d` reflects (`turn_indicator`) to a start
  of `s'` of the initial head of the other reading, hence by `CapStarts` for `(s', d')` to a start at the local
  position `0` of an internal head, which the vanishing of the internal first rows excludes.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- A start of a color at the start of a cut window depends only on the selections of the window, at every
local position. -/
theorem startsColor_shift_y {m w a a' y : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (hw : a + (w + 1) ≤ m + 1)
    (hw' : a' + (w + 1) ≤ m + 1) (hca : IsCut L a) (hcaw : IsCut L (a + (w + 1)))
    (hca' : IsCut L a') (hcaw' : IsCut L (a' + (w + 1)))
    (hC : winSel a w hw C = winSel a' w hw' C) (hI : winSel a w hw I = winSel a' w hw' I)
    (s : Lambda) (hy : y ≤ w) : a + y ∈ startsColor e s ↔ a' + y ∈ startsColor e s := by
  have hb1 := balanced_of_isCut he hweak hL hca
  have hb2 := balanced_of_isCut he hweak hL hcaw
  have hb1' := balanced_of_isCut he hweak hL hca'
  have hb2' := balanced_of_isCut he hweak hL hcaw'
  have hwin := hwin_of_balanced hweak hb1 hb2
  have hwin' := hwin_of_balanced hweak hb1' hb2'
  exact startsColor_window_shift hw hw' he he hwin hb1 hb2 hwin' hb1' hb2' hC hI s y (by omega)

/-- **No plain start at the local position `0` of the terminal head.**  A start of a color of span `σ`
at the terminal window reflects to a start `c = w - σ` of the turned initial head, which `CapStarts` moves to
the turned neutral head, which reflects to a start at the local position `0` of the plain internal head
`M - j₀`. -/
theorem terminal_plain_start_false {m w p M σ c j₀ : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s : Lambda}
    (hs : Prime s) (hCS : ColorSpan s σ) (hσ : σ + c = w) (hmM : m = M * p + w)
    (hcut : ∀ j, j ≤ M → ∀ c' : C, ((c' : Fin (m + 1)) : ℕ) < j * p →
      ((e c' : Fin (m + 1)) : ℕ) < j * p)
    (hj₀M : j₀ < M)
    (hcapT : ∀ y, y ≤ w → (y ∈ startsColor (turnPair e) s ↔
      (y ≠ 0 ∧ j₀ * p + y ∈ startsColor (turnPair e) s)))
    (hno : (M - j₀) * p ∉ startsColor e s) : M * p ∉ startsColor e s := by
  intro h
  have h1 := turn_indicator he hweak hs hCS (i := 0) (j := M) (p := p) (w := w)
    (by rw [hmM]; simp) (by omega) (hcut M le_rfl) (l := c) (by omega)
  have h1' : c ∈ startsColor (turnPair e) s := by
    simp only [zero_mul, zero_add] at h1
    refine h1.mpr ⟨by omega, ?_⟩
    rw [show w - σ - c = 0 by omega]; simpa using h
  obtain ⟨-, h2⟩ := (hcapT c (by omega)).mp h1'
  have h3 := turn_indicator he hweak hs hCS (i := j₀) (j := M - j₀) (p := p) (w := w)
    (by rw [hmM]; have : j₀ * p + (M - j₀) * p = M * p := by
            rw [← Nat.add_mul]; congr 1; omega
        omega) (by omega) (hcut _ (by omega)) (l := c) (by omega)
  obtain ⟨-, h4⟩ := h3.mp h2
  rw [show w - σ - c = 0 by omega] at h4
  exact hno (by simpa using h4)

/-- **No turned start at the local position `0` of the terminal head.** -/
theorem terminal_turned_start_false {m w p M σ c j₀ : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s : Lambda}
    (hs : Prime s) (hCS : ColorSpan s σ) (hσ : σ + c = w) (hmM : m = M * p + w)
    (hcut : ∀ j, j ≤ M → ∀ c' : C, ((c' : Fin (m + 1)) : ℕ) < j * p →
      ((e c' : Fin (m + 1)) : ℕ) < j * p)
    (hj₀M : j₀ < M)
    (hcapP : ∀ y, y ≤ w → (y ∈ startsColor e s ↔ (y ≠ 0 ∧ j₀ * p + y ∈ startsColor e s)))
    (hno : (M - j₀) * p ∉ startsColor (turnPair e) s) :
    M * p ∉ startsColor (turnPair e) s := by
  intro h
  have h1 := turn_indicator he hweak hs hCS (i := M) (j := 0) (p := p) (w := w)
    (by rw [hmM]; simp) (by omega) (hcut 0 (Nat.zero_le _)) (l := 0) (by omega)
  have h1' : c ∈ startsColor e s := by
    have := h1.mp (by simpa using h)
    simpa [show w - σ = c by omega] using this.2
  obtain ⟨-, h2⟩ := (hcapP c (by omega)).mp h1'
  have h3 := turn_indicator he hweak hs hCS (i := M - j₀) (j := j₀) (p := p) (w := w)
    (by rw [hmM]; have : (M - j₀) * p + j₀ * p = M * p := by
            rw [← Nat.add_mul]; congr 1; omega
        omega) (by omega) (hcut _ (by omega)) (l := 0) (by omega)
  apply hno
  simpa using h3.mpr ⟨by omega, by simpa [show w - σ = c by omega] using h2⟩

/-- Both source corners vanish at an internal head when no head of the mate spans. -/
theorem source_corners_zero_of_nospan {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D) :
    blk (Prof.properPaddedInverse PF) (t * p) (t * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 := by
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hwin : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by
    have := Nat.mul_le_mul_right p ht.le
    omega
  obtain ⟨hpair, -⟩ := source_mate_corner_data hχ hF' hD PF PH v hFeq hS ht hm rfl hw0 hwin
  obtain ⟨h1, h2⟩ := hnosp t ht1 ht
  rcases hpair with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨e1.trans h1, e2.trans h2⟩
  · exact ⟨e1.trans h2, e2.trans h1⟩

/-- **`UniqueCaps` for a largest signature occurring once**, from the maximality of `d`, one start of `s`
at the local position `0` of every internal head, the first rows of the internal source heads and the
orientation `t p ∉ startsColor eF s` (the plain neutral head does not start the color at `0`; the turned one
does). -/
theorem uniqueCaps_of_data {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    {CF IF : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (eF : CF ≃ IF)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D) {s : Lambda} {d : ℕ} (hprime : Prime s)
    (hd0 : 0 < d) (hCS : ColorSpan s d)
    (hrowS : ∀ t', (∃ j, 1 ≤ j ∧ j < span χ.D ∧ t' = j * p) → ∀ y : Fin (χ.ω.width + 1),
      d < (y : ℕ) →
      blk (Prof.properPaddedInverse PF) t' t' (χ.ω.width + 1) 0 y = 0 ∧
        blk (antiT (Prof.properPaddedInverse PF)) t' t' (χ.ω.width + 1) 0 y = 0)
    (hmax : ∀ d', d < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse PF) (t * p) d' ∧
        ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d')
    (hsrc0 : ∀ j, 1 ≤ j → j < span χ.D →
      startInd (startsColor eF s) p j 0 + startInd (startsColor (turnPair eF) s) p j 0 = 1)
    (hor : t * p ∉ startsColor eF s) :
    UniqueCaps eF (Prof.properPaddedInverse PF) s p (span χ.D) χ.ω.width d := by
  classical
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  obtain ⟨hm', cutsF, cutsG, -, -⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
  have hneutral := source_heads_eq_of_nospan hχ hF' hD PF PH v hFeq hS hm hw0 hnosp
  obtain ⟨CF0, IF0, CH0, IH0, hF0, hH0, h0F0, h0H0, hlF0, hlH0, -⟩ := span_head_boards PF PH hS hm
  obtain ⟨e1, e2⟩ := padded_sel_unique hF hF0
  subst e1 e2
  obtain ⟨c1, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  obtain ⟨hF2, -, -⟩ := board_antiT hF h0F0 hlF0
  have heT := turnPair_mono eF heF
  have hwT := turnPair_weak eF hwF
  have hjp : ∀ j, j ≤ span χ.D → ∃ j', j' ≤ span χ.D ∧ j * p = j' * p := fun j hj => ⟨j, hj, rfl⟩
  have hbd : ∀ i, i ≤ span χ.D → i * p ≤ span χ.D * p := fun i hi => Nat.mul_le_mul_right p hi
  have hcutE : ∀ j, j ≤ span χ.D → ∀ c' : CF, ((c' : Fin (Prof.span PF + 1)) : ℕ) < j * p →
      ((eF c' : Fin (Prof.span PF + 1)) : ℕ) < j * p := fun j hj =>
    balanced_of_isCut heF hwF hF (cutsF _ (hjp j hj)).1
  have hcut1 : ∀ c' : CF, ((c' : Fin (Prof.span PF + 1)) : ℕ) < χ.ω.width + 1 →
      ((eF c' : Fin (Prof.span PF + 1)) : ℕ) < χ.ω.width + 1 := by
    have := balanced_of_isCut heF hwF hF (cutsF _ (hjp 0 (Nat.zero_le _))).2
    simpa using this
  -- the corners vanish, so `d < w`
  obtain ⟨hz1, hz2⟩ := source_corners_zero_of_nospan hχ hF' hD PF PH v hFeq hS hm hw0 hnosp ht1 ht
  have hTstart : t * p ∈ startsColor (turnPair eF) s := by
    have := hsrc0 t ht1 ht
    unfold startInd at this
    simp only [add_zero] at this
    rw [if_neg hor] at this
    by_contra h
    rw [if_neg (by simpa using h)] at this
    norm_num at this
  have hdw : d < χ.ω.width := by
    by_contra hge
    have hdeq : d = χ.ω.width := by
      have := (startsColor_readSig heT hwT hF2 hprime hTstart hCS).2
      -- `d ≤ w` from the cut at `t p + (w + 1)`
      by_contra hne
      have hlt : χ.ω.width < d := by omega
      have hc := (cutsG _ (hjp t ht.le)).2
      have := start_add_lt_of_cut heT hwT hprime hCS hTstart
        (balanced_of_isCut heT hwT hF2 hc) (D := t * p + (χ.ω.width + 1)) (by omega)
      omega
    subst hdeq
    exact (startsColor_readSig heT hwT hF2 hprime hTstart hCS).2.2 hz2
  -- neutral starts are independent of the internal head
  have hN : ∀ j, 1 ≤ j → j < span χ.D → ∀ y, y ≤ χ.ω.width →
      (j * p + y ∈ startsColor eF s ↔ t * p + y ∈ startsColor eF s) := by
    intro j hj1 hjM y hy
    have hwj : j * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by have := hbd j hjM.le; omega
    have hwt : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by have := hbd t ht.le; omega
    obtain ⟨s1, s2, -, -⟩ := head_sel_eq PF hspanP (by omega) hj1 hjM ht1 ht hneutral hwj hwt
    exact startsColor_shift_y heF hwF hF hwj hwt (cutsF _ (hjp j hjM.le)).1
      (cutsF _ (hjp j hjM.le)).2 (cutsF _ (hjp t ht.le)).1 (cutsF _ (hjp t ht.le)).2
      (by rw [c1]; exact s1) (by rw [c2]; exact s2) s hy
  have hcapOf : ∀ (s' : Lambda) (d' : ℕ), Prime s' → ColorSpan s' d' → d ≤ d' →
      CapStarts eF s' p χ.ω.width t := fun s' d' hs' hCS' hdd' =>
    capStarts_of_chart hχ hF' hD PF PH v hFeq hS hF eF heF hwF ht1 ht hs' hCS'
      (fun d'' h1 h2 => (hmax d'' (by omega) h2).1) (fun d'' h1 h2 => (hmax d'' (by omega) h2).2)
  obtain ⟨hR1, hR2⟩ := caps_starts_of_capStarts (c := χ.ω.width - d) (j₀ := t) heF hwF hprime hCS
    (by omega) (by omega) hspanP hcutE hcut1 ht1 ht hN (hsrc0 t ht1 ht) hor (hcapOf s d hprime hCS le_rfl)
  refine ⟨hR1, hR2, fun y hy => ⟨?_, ?_⟩⟩
  · -- the plain terminal first row
    have hno : ∀ d', d < d' → d' ≤ χ.ω.width →
        ¬ ReadSig (Prof.properPaddedInverse PF) (span χ.D * p) d' := by
      intro d' h1 h2 hRS
      obtain ⟨s', hs', hst, hCS'⟩ := readSig_startsColor heF hwF hF (by omega)
        (cutsF _ (hjp _ le_rfl)).1 hRS
      have hcap' := hcapOf s' d' hs' hCS' (by omega)
      have hno1 : (span χ.D - t) * p ∉ startsColor eF s' := by
        intro h
        have hrs := (startsColor_readSig heF hwF hF hs' h hCS').2
        have := (hrowS ((span χ.D - t) * p) ⟨span χ.D - t, by omega, by omega, rfl⟩
          ⟨d', by omega⟩ h1).1
        apply hrs.2
        simpa [blk, Fin.last] using this
      exact terminal_plain_start_false heF hwF hs' hCS' (c := χ.ω.width - d') (j₀ := t)
        (by omega) hspanP hcutE ht hcap'.2 hno1 hst
    exact row0_vanish_above_of_maximal heF hwF hF (cutsF _ (hjp _ le_rfl)).1
      (cutsF _ (hjp _ le_rfl)).2 hno y hy
  · -- the turned terminal first row
    have hno : ∀ d', d < d' → d' ≤ χ.ω.width →
        ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (span χ.D * p) d' := by
      intro d' h1 h2 hRS
      obtain ⟨s', hs', hst, hCS'⟩ := readSig_startsColor heT hwT hF2 (by omega)
        (cutsG _ (hjp _ le_rfl)).1 hRS
      have hcap' := hcapOf s' d' hs' hCS' (by omega)
      have hno1 : (span χ.D - t) * p ∉ startsColor (turnPair eF) s' := by
        intro h
        have hrs := (startsColor_readSig heT hwT hF2 hs' h hCS').2
        have := (hrowS ((span χ.D - t) * p) ⟨span χ.D - t, by omega, by omega, rfl⟩
          ⟨d', by omega⟩ h1).2
        apply hrs.2
        simpa [blk, Fin.last] using this
      exact terminal_turned_start_false heF hwF hs' hCS' (c := χ.ω.width - d') (j₀ := t)
        (by omega) hspanP hcutE ht hcap'.1 hno1 hst
    exact row0_vanish_above_of_maximal heT hwT hF2 (cutsG _ (hjp _ le_rfl)).1
      (cutsG _ (hjp _ le_rfl)).2 hno y hy

end SkewRestorationClock.Operators
