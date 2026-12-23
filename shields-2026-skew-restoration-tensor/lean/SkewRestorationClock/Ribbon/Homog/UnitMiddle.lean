/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/Homog/UnitMiddle.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.TiedMiddleCount
import SkewRestorationClock.Ribbon.Homog.UnitMate
import SkewRestorationClock.Ribbon.Homog.RankWindows
import SkewRestorationClock.Ribbon.ChartWords

/-!
# The middle private count of the units

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "For each middle color of span `b` let `m` be its source middle count ...
Thus `lem:threshold` excludes the excess, also for units.  The first and last middle determinants and
ranks agree."

The units are the colors of span `0` (`startsColor e 1`).  `middle_window_reflect_unit`,
`middle_source_bound_unit` and `mate_middle_counts_unit` are the statements of `middle_window_reflect`,
`middle_source_bound` and `mate_middle_counts` for the units; a unit in a window with no cut starts
at or beyond its end (`start_ge_of_no_cut_unit`).  `lem_tied_middle_counts_unit` is
`lem_tied_middle_counts` for the units, and `tied_middle_rank` is the equality of the traces of the
principal blocks of the projection of the mate at the first and the last middle window (the input
`hrank` of `lem_tied_hDelta`), from the equal counts of every prime and of the units and the equality
of the ranks of two such windows (`winSel_card_eq_of_counts`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon.Homog

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Words

section Cut

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

/-- **A unit in a window without cuts starts at the end of the window.**  If `B < w` and the board has
no cut at any `q` with `B < q ≤ w`, every unit `u ≥ B` satisfies `w ≤ u`. -/
theorem start_ge_of_no_cut_unit
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {B w : ℕ} (hBw : B < w)
    (hno : ∀ q, B < q → q ≤ w → 0 < cross e q) :
    ∀ u ∈ startsColor e 1, B ≤ u → w - 0 ≤ u := by
  intro u hu hBu
  obtain ⟨c, hc, hec⟩ := (mem_startsUnit he hweak u).mp hu
  have hz0 : cross e u = 0 := cross_zero_of (e := e) (d := u) fun d hd => by
    have := he d c (by omega)
    omega
  have hz1 : cross e (u + 1) = 0 := cross_zero_of (e := e) (d := u + 1) fun d hd => by
    rcases (show ((d : Fin (m + 1)) : ℕ) ≤ u by omega).lt_or_eq with h | h
    · have := he d c (by omega)
      omega
    · have : d = c := Subtype.ext (Fin.ext (by omega))
      subst this
      omega
  by_contra hlt
  push Not at hlt
  rcases hBu.lt_or_eq with hlt' | heq
  · have := hno u hlt' (by omega)
    omega
  · have := hno (u + 1) (by omega) (by omega)
    omega

end Cut

section Middle

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

/-- **The starts of the middle window of the reading `-`.** -/
theorem middle_window_reflect_unit
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))  {w J A B : ℕ} (hm : m = J + w) (hAB : A + B = w + 1)
    (hcutB : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < B → ((e c : Fin (m + 1)) : ℕ) < B)
    (hcutJ : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < J + A →
      ((e c : Fin (m + 1)) : ℕ) < J + A)
    (hrep : ∀ y, y < B - A → (A + y ∈ startsColor e 1 ↔ J + A + y ∈ startsColor e 1)) :
    (∀ u ∈ startsColor e 1, A ≤ u → u < B →
      ∃ t ∈ startsColor (turnPair e) 1, A ≤ t ∧ t < B ∧ t + u = w - 0) ∧
    (∀ t ∈ startsColor (turnPair e) 1, A ≤ t → t < B →
      ∃ u ∈ startsColor e 1, A ≤ u ∧ u < B ∧ t + u = w - 0) := by
  constructor
  · intro u hu h1 h2
    have hend := startUnit_add_lt he hweak hu hcutB h2
    have hu' : J + u ∈ startsColor e 1 := by
      have := (hrep (u - A) (by omega)).mp (by rwa [show A + (u - A) = u by omega])
      rwa [show J + A + (u - A) = J + u by omega] at this
    refine ⟨w - 0 - u, ?_, by omega, by omega, by omega⟩
    rw [startsUnit_turn_iff he hweak]
    exact ⟨J + u, hu', by omega, by omega⟩
  · intro t ht h1 h2
    rw [startsUnit_turn_iff he hweak] at ht
    obtain ⟨a₀, ha₀, hle, rfl⟩ := ht
    have hge : J + A ≤ a₀ := by
      by_contra hn
      have := startUnit_add_lt he hweak ha₀ hcutJ (by omega)
      omega
    have hy : a₀ - (J + A) < B - A := by omega
    have hu := (hrep _ hy).mpr (by rwa [show J + A + (a₀ - (J + A)) = a₀ by omega])
    exact ⟨A + (a₀ - (J + A)), hu, by omega, by omega, by omega⟩


/-- **Every split of the order `r + n + 1` of the source lists of the middle window has degree
`≥ w`, for units.** -/
theorem middle_source_bound_unit
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))  {w J A B : ℕ} (hm : m = J + w) (hAB : A + B = w + 1)
    (hAB' : A ≤ B)
    (hcutB : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < B → ((e c : Fin (m + 1)) : ℕ) < B)
    (hcutJ : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < J + A →
      ((e c : Fin (m + 1)) : ℕ) < J + A)
    (hrep : ∀ y, y < B - A → (A + y ∈ startsColor e 1 ↔ J + A + y ∈ startsColor e 1))
    (hBX : ∀ u ∈ startsColor e 1, B ≤ u → w - 0 ≤ u)
    (hBY : ∀ t ∈ startsColor (turnPair e) 1, B ≤ t → w - 0 ≤ t)
    {qf qf' : ℕ} {x x' : ℕ → ℕ} (hx : Enum (startsColor e 1) qf x)
    (hx' : Enum (startsColor (turnPair e) 1) qf' x') :
    ∃ rp rn n : ℕ, rp = ((startsColor e 1).filter fun t => t < A).card ∧
      rn = ((startsColor (turnPair e) 1).filter fun t => t < A).card ∧
      n = ((startsColor e 1).filter fun t => A ≤ t ∧ t < B).card ∧
      n = ((startsColor (turnPair e) 1).filter fun t => A ≤ t ∧ t < B).card ∧
      ∀ i j, i + j = rp + rn + n + 1 → i ≤ qf → j ≤ qf' → w - 0 ≤ x i + x' j := by
  obtain ⟨hf, hb⟩ := middle_window_reflect_unit he hweak hm hAB hcutB hcutJ hrep
  obtain ⟨rp, rn, n, hrp, hrn, hn, hn', hrefl⟩ := reflect_shape hx hx' hAB' hf hb
  refine ⟨rp, rn, n, hrp, hrn, hn, hn', fun i j hij hi hj => ?_⟩
  by_cases h1 : rp + n < i
  · obtain ⟨N, hNq, hN, hiff⟩ := hx.below B
    have hNe : N = rp + n := by
      rw [hN, card_below_add (startsColor e 1) hAB', ← hrp, ← hn]
    have hxi : ¬ x i < B := fun h => by have := (hiff i (by omega) hi).mp h; omega
    have := hBX (x i) (hx.mem (by omega) hi) (by omega)
    omega
  by_cases h2 : rn + n < j
  · obtain ⟨N, hNq, hN, hiff⟩ := hx'.below B
    have hNe : N = rn + n := by
      rw [hN, card_below_add (startsColor (turnPair e) 1) hAB', ← hrn, ← hn']
    have hxj : ¬ x' j < B := fun h => by have := (hiff j (by omega) hj).mp h; omega
    have := hBY (x' j) (hx'.mem (by omega) hj) (by omega)
    omega
  push Not at h1 h2
  have hβ1 : 1 ≤ j - rn := by omega
  have := hrefl (j - rn) hβ1 (by omega)
  rw [show rn + (j - rn) = j by omega, show n + 1 - (j - rn) = i - rp by omega,
    show rp + (i - rp) = i by omega] at this
  omega



end Middle

section Mate

variable {m : ℕ} {CF IF CH IH : Finset (Fin (m + 1))}

open Classical in
/-- **The middle private count: the middle window of each mate reading has as many starts as the
source's.**  `mate_private_counts` for the window `[d + 1, d + 1 + L + 1)`, whose source bound is
`middle_source_bound` (width `d`, `w = 2 d + 2 + L`). -/
theorem mate_middle_counts_unit
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : PowerSeries.coeff m (valueV m LF jtSeries) = PowerSeries.coeff m (valueV m LH jtSeries))
    (eF : CF ≃ IF) (eH : CH ≃ IH)
    (heF : ∀ c d : CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (heH : ∀ c d : CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH c : Fin (m + 1)) : ℕ) < ((eH d : Fin (m + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (m + 1)) : ℕ) ≤ ((eH c : Fin (m + 1)) : ℕ))
    {d L J : ℕ} (hm : m = J + (d + 1 + L + 1 + d))
    (cF1 : IsCut LF (d + 1)) (cFP : IsCut LF (d + 1 + L + 1))
    (cF1' : IsCut (antiT LF) (d + 1)) (cFP' : IsCut (antiT LF) (d + 1 + L + 1))
    (cH1 : IsCut LH (d + 1)) (cHP : IsCut LH (d + 1 + L + 1))
    (cH1' : IsCut (antiT LH) (d + 1)) (cHP' : IsCut (antiT LH) (d + 1 + L + 1))
    (cFJ : IsCut LF (J + (d + 1)))
    (hrep : ∀ y, y < L + 1 → (d + 1 + y ∈ startsColor eF 1 ↔ J + (d + 1) + y ∈ startsColor eF 1))
    (hBX : ∀ u ∈ startsColor eF 1, d + 1 + L + 1 ≤ u → d + 1 + L + 1 + d - 0 ≤ u)
    (hBY : ∀ t ∈ startsColor (turnPair eF) 1, d + 1 + L + 1 ≤ t → d + 1 + L + 1 + d - 0 ≤ t) :
    ∃ n : ℕ, n = ((startsColor eF 1).filter fun t => d + 1 ≤ t ∧ t < d + 1 + L + 1).card ∧
      ((startsColor eH 1).filter fun t => d + 1 ≤ t ∧ t < d + 1 + L + 1).card = n ∧
        ((startsColor (turnPair eH) 1).filter fun t => d + 1 ≤ t ∧ t < d + 1 + L + 1).card = n := by
  have bFP := balanced_of_isCut heF hwF hF cFP
  have bFJ := balanced_of_isCut heF hwF hF cFJ
  refine mate_private_counts_unit hF hH h0F h0H hlastF hlastH hχ eF eH heF hwF heH hwH (w := d) (L := L)
    (by omega) (by omega) cF1 cFP cF1' cFP' cH1 cHP cH1' cHP' ?_
  intro qf qf' x x' hx hx' hx0 hx0'
  exact middle_source_bound_unit heF hwF (w := d + 1 + L + 1 + d) (J := J)
    (A := d + 1) (B := d + 1 + L + 1) hm (by omega) (by omega) bFP bFJ (fun y hy => hrep y (by omega)) hBX hBY hx hx'



end Mate

section Tied

/-- **`lem:tied`, the middle interval, for units.**  The first middle window of each mate reading has as
many units as the source ("Thus `lem:threshold` excludes the excess, also for units"). -/
theorem lem_tied_middle_counts_unit {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {t d w' : ℕ} (ht1 : 1 ≤ t)
    (ht : t < span χ.D) (hd0 : 0 < d) (hw' : χ.ω.width = 2 * d + 2 + w')
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    (hcutM : IsCut (hm ▸ Prof.properPaddedInverse PH) (t * p + (d + 1)) ∧
      IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p + (d + 1)))
    (hwfull : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1)
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d (by omega) CH ∧
        Fin.last d ∈ winSel (t * p) d (by omega) IH ∧
        NoStart (winSel (t * p) d (by omega) CH) (winSel (t * p) d (by omega) IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d (by omega) CH' ∧
        Fin.last d ∈ winSel (t * p) d (by omega) IH' ∧
        NoStart (winSel (t * p) d (by omega) CH') (winSel (t * p) d (by omega) IH'))
    (eF : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (he : ∀ c d : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ)) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      (0 : Fin (Prof.span PF + 1)) ∉ CH ∧ Fin.last (Prof.span PF) ∉ IH ∧
      (IsCut (hm ▸ Prof.properPaddedInverse PH) (d + 1) ∧
        IsCut (hm ▸ Prof.properPaddedInverse PH) (d + 1 + (w' + 1)) ∧
        IsCut (hm ▸ Prof.properPaddedInverse PH) (d + 1 + span χ.D * p) ∧
        IsCut (hm ▸ Prof.properPaddedInverse PH) (d + 1 + span χ.D * p + (w' + 1))) ∧
      ∀ (eH : CH ≃ IH)
        (heH : ∀ c d : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((eH c : Fin (Prof.span PF + 1)) : ℕ) < ((eH d : Fin (Prof.span PF + 1)) : ℕ))
        (hwH : ∀ c : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤
          ((eH c : Fin (Prof.span PF + 1)) : ℕ)),
      ∃ n : ℕ, n = ((startsColor eF 1).filter fun x => d + 1 ≤ x ∧ x < χ.ω.width - d).card ∧
        ((startsColor eH 1).filter fun x => d + 1 ≤ x ∧ x < χ.ω.width - d).card = n ∧
        ((startsColor (turnPair eH) 1).filter fun x => d + 1 ≤ x ∧ x < χ.ω.width - d).card = n := by
  have hdw : d + 1 ≤ χ.ω.width := by omega
  have hneutral := source_heads_eq_of_nospan hchart hF' hD PF PH v hFeq hS hm (by omega) hnosp
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hchart.span_data hF'
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, rfl⟩ := hF'
    exact isConnectedSkew_translate t (hchart.1.2.2.2.isConnectedSkew_compose hchart.1.1)
  obtain ⟨-, -, -, -, hfacts⟩ := chart_facts hFc hchart.1 hF' hchart.2 rfl hp hM hwp hspanF
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hhF : ∀ k, k ≤ Prof.span PF → heightB PF.cells k = heightB F k := by
    intro k hk
    rw [hFeq, heightB_translate PF.isConnectedSkew_cells v (by
      unfold Prof.span at hk; rw [Prof.span_cells]; exact hk)]
  have h1 : ∀ j, j < span χ.D → heightB PF.cells (j * p + χ.ω.width) = 1 := by
    intro j hj
    obtain ⟨e1, -, -⟩ := hfacts j hj
    rw [hhF _ (by
      have := Nat.mul_le_mul_right p (show j + 1 ≤ span χ.D by omega)
      nlinarith), ← e1]
    exact hD.2 j hj
  have h2 : ∀ j, j < span χ.D → heightB PF.cells ((j + 1) * p - 1) = 1 := by
    intro j hj
    obtain ⟨e1, e2, -⟩ := hfacts j hj
    rw [hhF _ (by
      have := Nat.mul_le_mul_right p (show j + 1 ≤ span χ.D by omega)
      omega), ← e2, ← e1]
    exact hD.2 j hj
  have hB := PF.isConnectedSkew_cells
  have hcw := closedWord_wordX_wordY hB
  have hN' : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
    rw [Prof.span_cells]; exact hspanP
  have hbin : ∀ k, k ≤ span χ.D * p + χ.ω.width →
      (wordX PF.cells k = 0 ∨ wordX PF.cells k = 1) ∧ (wordY PF.cells k = 0 ∨ wordY PF.cells k = 1) :=
    fun k hk => hcw.binary_le (by rw [hN']; exact hk)
  have hpos : ∀ k, k < span χ.D * p + χ.ω.width →
      0 < wordHeight (wordX PF.cells) (wordY PF.cells) k :=
    fun k hk => hcw.height_pos k (by rw [hN']; exact hk)
  -- the heights at the head `t` from the cuts of the mate
  obtain ⟨htd1, htd2⟩ := source_heights_of_mate_cuts PF PH hS hm
    (q := t * p + (d + 1)) (by omega) (by
      have : t * p ≤ span χ.D * p := Nat.mul_le_mul_right p ht.le
      omega) hcutM.1 hcutM.2
  rw [show t * p + (d + 1) - 1 = t * p + d by omega] at htd1
  rw [show Prof.span PF - (t * p + (d + 1)) =
    span χ.D * p + χ.ω.width - (t * p + d + 1) by rw [hspanP]; omega] at htd2
  obtain ⟨hlead, htrail⟩ := heights_head_one_of_internal (wordX PF.cells) (wordY PF.cells)
    (M := span χ.D) (p := p) (w := χ.ω.width) (d := d) (t := t) (by omega) hdw ht1 ht hbin
    hneutral h2 htd1 htd2
  obtain ⟨cs, s, t', R₀, C₀, -, -, -, hmix, -, -, -, hh0, hhM, hhint⟩ :=
    chart_heads hchart hF' hD PF v hFeq
  obtain ⟨hI, hT, hI2, hT2, hL0, hLM⟩ := tied_ends_full (wordX PF.cells) (wordY PF.cells)
    (M := span χ.D) (p := p) (w := χ.ω.width) (d := d) cs s t' R₀ C₀ hmix (by omega) hdw
    (by omega) hM hbin hpos h2 hh0 hhM (hhint 1 le_rfl (by omega)) hlead htrail
  -- the heights at both ends of the middle of every head
  have hall : ∀ i ≤ span χ.D, heightB PF.cells (i * p + d) = 1 ∧
      heightB PF.cells (i * p + (χ.ω.width - d - 1)) = 1 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact ⟨by rw [zero_mul, zero_add]; exact hI, by rw [zero_mul, zero_add]; exact hI2⟩
    · by_cases hiM : i = span χ.D
      · subst hiM
        refine ⟨hT2, ?_⟩
        have := hT
        rwa [show span χ.D * p + χ.ω.width - (d + 1) = span χ.D * p + (χ.ω.width - d - 1) by
          omega] at this
      · have hiM' : i < span χ.D := by omega
        obtain ⟨a1, -⟩ := tied_heights_internal (wordX PF.cells) (wordY PF.cells)
          (M := span χ.D) (p := p) (w := χ.ω.width) (d := d) (t := i) (by omega) hdw hi0 hiM'
          hbin hneutral h2 hlead htrail
        obtain ⟨-, a2⟩ := tied_heights_internal (wordX PF.cells) (wordY PF.cells)
          (M := span χ.D) (p := p) (w := χ.ω.width) (d := d) (t := span χ.D - i) (by omega) hdw
          (by omega) (by omega) hbin hneutral h2 hlead htrail
        refine ⟨a1, ?_⟩
        have e : span χ.D * p + χ.ω.width - ((span χ.D - i) * p + d + 1) =
            i * p + (χ.ω.width - d - 1) := by
          have : (span χ.D - i) * p + i * p = span χ.D * p := by
            rw [← Nat.add_mul]; congr 1; omega
          omega
        rwa [e] at a2
  obtain ⟨cp, cm⟩ := chainCuts_of_heights PF (M := span χ.D) (p := p) (w := χ.ω.width) (d := d)
    (by omega) hspanP (by omega) (by omega) hall (by simpa using h2 0 (by omega))
    (h1 (span χ.D - 1) (by omega))
  have e : χ.ω.width - 2 * d - 1 = w' + 1 := by omega
  rw [e] at cp cm
  -- the boards of the two profiles
  have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
    span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
  have hposs : 0 < SkewGluing.span PF.cells := by
    have h := span_eq_of_isConnectedSkew hB
    have h2 := minContent_le (maxContent_mem hB.2.1)
    omega
  set L : ℕ+ := ⟨SkewGluing.span PF.cells, hposs⟩ with hLdef
  obtain ⟨CF, IF, hF, h0F, hlF, hχF⟩ := board_of_profile PF L rfl (Prof.span PF) rfl
  obtain ⟨CH, IH, hH, h0H, hlH, hχH⟩ := board_of_profile PH L hsp (Prof.span PF) hm
  have hχ : PowerSeries.coeff (Prof.span PF) (valueV (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      PowerSeries.coeff (Prof.span PF) (valueV (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) := by
    rw [hχF, hχH, hS]
  -- the stationarity of the source middle blocks across the heads
  obtain ⟨hCFe, hIFe⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  have hlist : ∀ i ≤ span χ.D, ∀ r, d + 1 ≤ r → r ≤ χ.ω.width - d - 1 →
      ((r ∈ (headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width i).1 ↔
          r ∈ (headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width 0).1) ∧
        (r ∈ (headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width i).2 ↔
          r ∈ (headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width 0).2)) := by
    intro i hi r hr1 hr2
    obtain ⟨a0, a1⟩ := hL0 r hr1
    obtain ⟨b0, b1⟩ := hLM r hr2
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact ⟨Iff.rfl, Iff.rfl⟩
    · by_cases hiM : i = span χ.D
      · subst hiM; exact ⟨b0.trans a0.symm, b1.trans a1.symm⟩
      · rw [hneutral i hi0 (by omega)]; exact ⟨a0.symm, a1.symm⟩
  have hspanw : Prof.span PF = span χ.D * p + χ.ω.width := hspanP
  have hplusSel : ∀ i ≤ span χ.D, ∀ (hw1 : d + 1 + i * p + (w' + 1) ≤ Prof.span PF + 1)
      (hw0 : d + 1 + (w' + 1) ≤ Prof.span PF + 1),
      winSel (d + 1 + i * p) w' hw1 CF = winSel (d + 1) w' hw0 CF ∧
        winSel (d + 1 + i * p) w' hw1 IF = winSel (d + 1) w' hw0 IF := by
    intro i hi hw1 hw0
    have hip : i * p ≤ span χ.D * p := Nat.mul_le_mul_right p hi
    rw [hCFe, hIFe]
    constructor
    · ext x
      rw [mem_winSel_cols PF hw1 x, mem_winSel_cols PF hw0 x]
      have hr := (hlist i hi (d + 1 + x) (by omega) (by omega)).2
      simp only [headLists, Finset.mem_filter, Finset.mem_range, zero_mul, zero_add] at hr
      have e1 : d + 1 + i * p + (x : ℕ) = i * p + (d + 1 + x) := by ring
      rw [e1]
      constructor
      · rintro ⟨h1, -⟩; exact ⟨(hr.mp ⟨by omega, h1⟩).2, by omega⟩
      · rintro ⟨h1, -⟩; exact ⟨(hr.mpr ⟨by omega, h1⟩).2, by omega⟩
    · ext x
      rw [mem_winSel_rows PF hw1 x, mem_winSel_rows PF hw0 x]
      have hr := (hlist i hi (d + 1 + x) (by omega) (by omega)).1
      simp only [headLists, Finset.mem_filter, Finset.mem_range, zero_mul, zero_add] at hr
      have e1 : d + 1 + i * p + (x : ℕ) = i * p + (d + 1 + x) := by ring
      rw [e1]
      constructor
      · rintro ⟨h1, -⟩; exact ⟨(hr.mp ⟨by omega, h1⟩).2, by omega⟩
      · rintro ⟨h1, -⟩; exact ⟨(hr.mpr ⟨by omega, h1⟩).2, by omega⟩
  have hcutsAll := middle_isCuts_of_heights PF (M := span χ.D) (p := p) (w := χ.ω.width) (d := d)
    hspanP (by omega) hall
  have e : χ.ω.width - 2 * d - 1 = w' + 1 := by omega
  have hcutsAll' : ∀ i ≤ span χ.D, (IsCut (Prof.properPaddedInverse PF) (d + 1 + i * p) ∧
      IsCut (Prof.properPaddedInverse PF) (d + 1 + i * p + (w' + 1))) ∧
      (IsCut (antiT (Prof.properPaddedInverse PF)) (d + 1 + i * p) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (d + 1 + i * p + (w' + 1))) := by
    intro i hi; have := hcutsAll i hi; rwa [e] at this
  have hc0 := hcutsAll' 0 (Nat.zero_le _)
  simp only [zero_mul, add_zero] at hc0
  subst hCFe hIFe
  obtain ⟨hF2, h0F2, hlF2⟩ := board_antiT hF h0F hlF
  obtain ⟨hH2, h0H2, hlH2⟩ := board_antiT hH h0H hlH
  have heFT := turnPair_mono eF he
  have hwFT := turnPair_weak eF hweak
  have hM1 : 1 ≤ span χ.D := by omega
  have hmM : Prof.span PF = span χ.D * p + (d + 1 + w' + 1 + d) := by omega
  have hcM := hcutsAll' (span χ.D) le_rfl
  have hcMH := isCut_transfer hF hH h0F h0H hlF hlH hχ hcM.1.1 hcM.2.1
  have hcMH2 := isCut_transfer hF hH h0F h0H hlF hlH hχ hcM.1.2 hcM.2.2
  refine ⟨CH, IH, hH, h0H, hlH, ⟨(isCut_transfer hF hH h0F h0H hlF hlH hχ hc0.1.1 hc0.2.1).1,
    (isCut_transfer hF hH h0F h0H hlF hlH hχ hc0.1.2 hc0.2.2).1, hcMH.1, hcMH2.1⟩,
    fun eH heH hwH => ?_⟩
  -- cuts of the four boards at the ends of the middle window
  obtain ⟨cH1, cH1'⟩ := isCut_transfer hF hH h0F h0H hlF hlH hχ hc0.1.1 hc0.2.1
  obtain ⟨cHP, cHP'⟩ := isCut_transfer hF hH h0F h0H hlF hlH hχ hc0.1.2 hc0.2.2
  have hcM := hcutsAll' (span χ.D) le_rfl
  have hMp : p ≤ span χ.D * p := Nat.le_mul_of_pos_left p (by omega)
  have cFJ : IsCut (Prof.properPaddedInverse PF) (span χ.D * p + (d + 1)) := by
    have := hcM.1.1; rwa [add_comm (d + 1)] at this
  have cFJ2 : IsCut (Prof.properPaddedInverse PF) (span χ.D * p + (d + 1) + (w' + 1)) := by
    have := hcM.1.2
    rwa [show d + 1 + span χ.D * p + (w' + 1) = span χ.D * p + (d + 1) + (w' + 1) by ring] at this
  -- the repetition of the middle window at the last head
  have hwa : d + 1 + (w' + 1) ≤ Prof.span PF + 1 := by omega
  have hwb : span χ.D * p + (d + 1) + (w' + 1) ≤ Prof.span PF + 1 := by omega
  have hC : winSel (d + 1) w' hwa (Finset.univ.image (Prof.properCol PF)) =
      winSel (span χ.D * p + (d + 1)) w' hwb (Finset.univ.image (Prof.properCol PF)) := by
    have := (hplusSel (span χ.D) le_rfl (by omega) hwa).1
    rw [winSel_congr_pos (by ring : span χ.D * p + (d + 1) = d + 1 + span χ.D * p) hwb
      (by omega)]
    exact this.symm
  have hIrow : winSel (d + 1) w' hwa (Finset.univ.image (Prof.properRow PF)) =
      winSel (span χ.D * p + (d + 1)) w' hwb (Finset.univ.image (Prof.properRow PF)) := by
    have := (hplusSel (span χ.D) le_rfl (by omega) hwa).2
    rw [winSel_congr_pos (by ring : span χ.D * p + (d + 1) = d + 1 + span χ.D * p) hwb
      (by omega)]
    exact this.symm
  have hrep := middle_hrep hF eF he hweak hwa hwb hc0.1.1 hc0.1.2 cFJ cFJ2 hC hIrow
  -- the single-block ends of the source
  have htdA : heightB PF.cells (t * p + d) = 1 ∧
      heightB PF.cells (Prof.span PF - (t * p + d + 1)) = 1 := ⟨htd1, by rw [hspanP]; exact htd2⟩
  have hT0 : heightB PF.cells (Prof.span PF - (d + 1)) = 1 := by rw [hspanP]; exact hT
  obtain ⟨hcW, hcW0⟩ := tied_leading_cuts PF PH hS hm (M := span χ.D) (p := p) (w := χ.ω.width)
    (d := d) (t := t) (by omega) hspanP hdw ht h1 h2 htdA ⟨hI, hT0⟩
  obtain ⟨hcP, hcT⟩ := source_cross_pos p PF PH hS t hm hcW hcW0 hd0 (by omega) hspanp hspanm eF
    he hweak
  have cz : ∀ {q : ℕ}, IsCut (Prof.properPaddedInverse PF) q → cross eF q = 0 := fun h =>
    cross_zero_of (balanced_of_isCut he hweak hF h)
  have czT : ∀ {q : ℕ}, IsCut (antiT (Prof.properPaddedInverse PF)) q → cross (turnPair eF) q = 0 :=
    fun h => cross_zero_of (balanced_of_isCut heFT hwFT hF2 h)
  obtain ⟨-, ⟨-, c0F2, -, c0F4⟩, -⟩ := chart_head_cuts hchart hF' hD PF PH v hFeq hS (i := 0)
    (by omega)
  obtain ⟨-, ⟨ctF1, -, -, -⟩, -⟩ := chart_head_cuts hchart hF' hD PF PH v hFeq hS (i := t) ht
  have hw1 : cross eF (χ.ω.width + 1) = 0 := cz (by simpa using c0F2)
  have hw1T : cross (turnPair eF) (χ.ω.width + 1) = 0 := czT (by simpa using c0F4)
  have hmt : ∀ j, j ≤ span χ.D → (span χ.D - j) * p + j * p = span χ.D * p := fun j hj => by
    rw [← Nat.add_mul]; congr 1; omega
  have hJ0 : cross eF (span χ.D * p) = 0 := by
    have := cross_turn eF (χ.ω.width + 1)
    rw [hw1T, show Prof.span PF + 1 - (χ.ω.width + 1) = span χ.D * p by omega] at this
    exact this.symm
  have hZt : cross eF (t * p) = 0 := cz ctF1
  have hwM : span χ.D * p + 0 + (d + 1) ≤ Prof.span PF + 1 := by omega
  have hwt : t * p + 0 + (d + 1) ≤ Prof.span PF + 1 := by
    have := Nat.mul_le_mul_right p ht.le; omega
  -- no cut inside the leading window of the last head
  have hT1 : ∀ j, 0 < j → j ≤ d → 0 < cross eF (span χ.D * p + j) := by
    intro j hj0 hj
    have hltM : span χ.D * p + 0 + d < Prof.span PF := by omega
    have hltt : t * p + 0 + d < Prof.span PF := by
      have := Nat.mul_le_mul_right p ht.le; omega
    have hwl := winSel_eq_of_headLists PF (p := p) (w := χ.ω.width) (j := span χ.D) (j' := t)
      (r₀ := 0) (len := d) hwM hwt (by omega) (by have := Nat.mul_pos (by omega : 0 < t) (by omega : 0 < p); omega)
      hltM hltt (by omega) (fun q _ hq => by
        rw [hneutral t ht1 ht]; exact hLM q (by omega))
    have := cross_win_eq eF hweak (a := span χ.D * p + 0) (a' := t * p + 0) (w := d) hwM hwt
      (by simpa using hJ0) (by simpa using hZt) hwl.1 hwl.2 (k := j) (by omega)
    simp only [add_zero] at this
    rw [this]
    exact (hcP (t * p + j) (by omega) (by omega))
  -- no cut inside the trailing window of the first head
  have hT2 : ∀ k, 0 < k → k ≤ d → 0 < cross eF (χ.ω.width - d + k) := by
    intro k hk0 hk
    have hMt : span χ.D - t < span χ.D := by omega
    have hMt1 : 1 ≤ span χ.D - t := by omega
    have hmt' := hmt t ht.le
    have htp : 0 < t * p := Nat.mul_pos (by omega) (by omega)
    have hltT : (span χ.D - t) * p + (χ.ω.width - d) + d < Prof.span PF := by omega
    have hlt0 : 0 * p + (χ.ω.width - d) + d < Prof.span PF := by omega
    have hw0' : 0 * p + (χ.ω.width - d) + (d + 1) ≤ Prof.span PF + 1 := by omega
    have hwT' : (span χ.D - t) * p + (χ.ω.width - d) + (d + 1) ≤ Prof.span PF + 1 := by omega
    have hwl := winSel_eq_of_headLists PF (p := p) (w := χ.ω.width) (j := 0) (j' := span χ.D - t)
      (r₀ := χ.ω.width - d) (len := d) hw0' hwT' (by omega) (by omega) hlt0 hltT (by omega)
      (fun q hq1 _ => by rw [hneutral (span χ.D - t) hMt1 hMt]; exact hL0 q (by omega))
    have ca : cross eF (0 * p + (χ.ω.width - d)) = 0 := cz (by
      have := hc0.1.2
      rwa [show d + 1 + (w' + 1) = 0 * p + (χ.ω.width - d) by omega] at this)
    have cb : cross eF ((span χ.D - t) * p + (χ.ω.width - d)) = 0 := cz (by
      have := (hcutsAll' (span χ.D - t) hMt.le).1.2
      rwa [show d + 1 + (span χ.D - t) * p + (w' + 1) =
        (span χ.D - t) * p + (χ.ω.width - d) by omega] at this)
    have e1 := cross_win_eq eF hweak (a := 0 * p + (χ.ω.width - d))
      (a' := (span χ.D - t) * p + (χ.ω.width - d)) (w := d) hw0' hwT' ca cb hwl.1 hwl.2 (k := k)
      (by omega)
    have e2 : 0 * p + (χ.ω.width - d) + k = χ.ω.width - d + k := by omega
    rw [e2] at e1
    rw [e1]
    set X := (span χ.D - t) * p + (χ.ω.width - d) + k with hX
    have e3 := cross_turn eF (Prof.span PF + 1 - X)
    rw [show Prof.span PF + 1 - (Prof.span PF + 1 - X) = X by omega] at e3
    rw [← e3]
    exact hcT (Prof.span PF + 1 - X) (by omega) (by omega)
  have e4 : d + 1 + (w' + 1) = d + 1 + w' + 1 := by omega
  have e5 : χ.ω.width = d + 1 + w' + 1 + d := by omega
  have hBX : ∀ u ∈ startsColor eF 1, d + 1 + w' + 1 ≤ u → d + 1 + w' + 1 + d - 0 ≤ u := by
    refine start_ge_of_no_cut_unit he hweak (B := d + 1 + w' + 1) (w := d + 1 + w' + 1 + d)
      (by omega) ?_
    intro q hq1 hq2
    have := hT2 (q - (χ.ω.width - d)) (by omega) (by omega)
    rwa [show χ.ω.width - d + (q - (χ.ω.width - d)) = q by omega] at this
  have hBY : ∀ u ∈ startsColor (turnPair eF) 1, d + 1 + w' + 1 ≤ u →
      d + 1 + w' + 1 + d - 0 ≤ u := by
    refine start_ge_of_no_cut_unit heFT hwFT (B := d + 1 + w' + 1) (w := d + 1 + w' + 1 + d)
      (by omega) ?_
    intro q hq1 hq2
    rw [cross_turn]
    have := hT1 (Prof.span PF + 1 - q - span χ.D * p) (by omega) (by omega)
    rwa [show span χ.D * p + (Prof.span PF + 1 - q - span χ.D * p) = Prof.span PF + 1 - q by
      omega] at this
  have hrep' : ∀ y, y < w' + 1 →
      (d + 1 + y ∈ startsColor eF 1 ↔ span χ.D * p + (d + 1) + y ∈ startsColor eF 1) :=
    fun y hy => hrep 1 y hy
  have e6 : χ.ω.width - d = d + 1 + w' + 1 := by omega
  rw [e6]
  exact mate_middle_counts_unit hF hH h0F h0H hlF hlH hχ eF eH he hweak heH hwH (d := d) (L := w')
    (J := span χ.D * p) hmM hc0.1.1 (by have := hc0.1.2; rwa [e4] at this) hc0.2.1
    (by have := hc0.2.2; rwa [e4] at this) cH1 (by rwa [e4] at cHP) cH1'
    (by rwa [e4] at cHP') cFJ hrep' hBX hBY


/-- **The end ranks of the mate's middle windows agree.**  The traces of the principal blocks of the
projection of the mate at the first and the last middle window agree. -/
theorem tied_middle_rank {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {t d w' : ℕ} (ht1 : 1 ≤ t)
    (ht : t < span χ.D) (hd0 : 0 < d) (hw' : χ.ω.width = 2 * d + 2 + w')
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    (hcutM : IsCut (hm ▸ Prof.properPaddedInverse PH) (t * p + (d + 1)) ∧
      IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p + (d + 1)))
    (hwfull : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1)
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d (by omega) CH ∧
        Fin.last d ∈ winSel (t * p) d (by omega) IH ∧
        NoStart (winSel (t * p) d (by omega) CH) (winSel (t * p) d (by omega) IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d (by omega) CH' ∧
        Fin.last d ∈ winSel (t * p) d (by omega) IH' ∧
        NoStart (winSel (t * p) d (by omega) CH') (winSel (t * p) d (by omega) IH'))
    (eF : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (he : ∀ c d : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ)) :
    Matrix.trace (blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
        (d + 1 + span χ.D * p) (d + 1 + span χ.D * p) (w' + 1)) =
      Matrix.trace (blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
        (d + 1 + 0 * p) (d + 1 + 0 * p) (w' + 1)) := by
  obtain ⟨CH, IH, hH, h0H, hlH, ⟨c1, c2, c3, c4⟩, hcnt⟩ := lem_tied_middle_counts hchart hF' hD PF PH v
    hFeq hS hm ht1 ht hd0 hw' hnosp hcutM hwfull hspanp hspanm eF he hweak
  obtain ⟨CH', IH', hH', -, -, -, hcntU⟩ := lem_tied_middle_counts_unit hchart hF' hD PF PH v
    hFeq hS hm ht1 ht hd0 hw' hnosp hcutM hwfull hspanp hspanm eF he hweak
  obtain ⟨hCe, hIe⟩ := paddedInverse_lists_unique hH hH'
  subst hCe
  subst hIe
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hH)
  have hwH := padded_col_le_row hH eH heH
  have hmM : Prof.span PF = span χ.D * p + χ.ω.width := by
    obtain ⟨hspanF, -, hM, hp, hwp⟩ := hchart.span_data hF'
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hmw : Prof.span PF + 1 - (d + 1 + span χ.D * p + (w' + 1)) = d + 1 := by omega
  have hw1 : d + 1 + 0 * p + (w' + 1) ≤ Prof.span PF + 1 := by omega
  have hw2 : d + 1 + span χ.D * p + (w' + 1) ≤ Prof.span PF + 1 := by omega
  have hb1 := fun c => balanced_of_isCut heH hwH hH c1 c
  have hb2 := fun c => balanced_of_isCut heH hwH hH c2 c
  have hb3 := fun c => balanced_of_isCut heH hwH hH c3 c
  have hb4 := fun c => balanced_of_isCut heH hwH hH c4 c
  have hcountP : ∀ s : Lambda, Prime s →
      ((startsColor eH s).filter fun t => d + 1 + 0 * p ≤ t ∧ t < d + 1 + 0 * p + (w' + 1)).card =
        ((startsColor eH s).filter fun t => d + 1 + span χ.D * p ≤ t ∧
          t < d + 1 + span χ.D * p + (w' + 1)).card := by
    intro s hs0
    obtain ⟨n, hn, h1, h2⟩ := hcnt eH heH hwH s hs0
    have hturn := card_turn_window_any heH hwH hs0 (x₀ := d + 1 + span χ.D * p)
      (x₁ := d + 1 + span χ.D * p + (w' + 1)) (by omega) (by omega)
      (fun c hc => hb3 c hc) (fun c hc => hb4 c hc)
    rw [show Prof.span PF + 1 - (d + 1 + span χ.D * p + (w' + 1)) = d + 1 by omega,
      show Prof.span PF + 1 - (d + 1 + span χ.D * p) = d + 1 + (w' + 1) by omega] at hturn
    have e1 : χ.ω.width - d = d + 1 + w' + 1 := by omega
    rw [e1] at h1 h2
    simp only [zero_mul, add_zero]
    rw [← hturn]
    have e2 : d + 1 + w' + 1 = d + 1 + (w' + 1) := by omega
    rw [e2] at h1 h2
    rw [h1, h2]
  have hcountU :
      ((startsColor eH 1).filter fun t => d + 1 + 0 * p ≤ t ∧ t < d + 1 + 0 * p + (w' + 1)).card =
        ((startsColor eH 1).filter fun t => d + 1 + span χ.D * p ≤ t ∧
          t < d + 1 + span χ.D * p + (w' + 1)).card := by
    obtain ⟨n, hn, h1, h2⟩ := hcntU eH heH hwH
    have hturn := card_turn_window_unit heH hwH (x₀ := d + 1 + span χ.D * p)
      (x₁ := d + 1 + span χ.D * p + (w' + 1)) (by omega) (by omega)
      (fun c hc => hb3 c hc) (fun c hc => hb4 c hc)
    rw [show Prof.span PF + 1 - (d + 1 + span χ.D * p + (w' + 1)) = d + 1 by omega,
      show Prof.span PF + 1 - (d + 1 + span χ.D * p) = d + 1 + (w' + 1) by omega] at hturn
    have e1 : χ.ω.width - d = d + 1 + w' + 1 := by omega
    rw [e1] at h1 h2
    simp only [zero_mul, add_zero]
    rw [← hturn]
    have e2 : d + 1 + w' + 1 = d + 1 + (w' + 1) := by omega
    rw [e2] at h1 h2
    rw [h1, h2]
  have hb1z : ∀ c : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) < d + 1 + 0 * p →
      ((eH c : Fin (Prof.span PF + 1)) : ℕ) < d + 1 + 0 * p := fun c hc => by
    simp only [zero_mul, add_zero] at hc ⊢
    exact hb1 c hc
  have hb2z : ∀ c : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) < d + 1 + 0 * p + (w' + 1) →
      ((eH c : Fin (Prof.span PF + 1)) : ℕ) < d + 1 + 0 * p + (w' + 1) := fun c hc => by
    simp only [zero_mul, add_zero] at hc ⊢
    exact hb2 c hc
  have hcard := winSel_card_eq_of_counts eH heH hwH (a := d + 1 + 0 * p)
    (a' := d + 1 + span χ.D * p) (w := w') hw1 hw2 hb1z hb2z hb3 hb4 hcountP hcountU
  have t1 := window_trace_card hH h0H hw2 c3 c4
  have t2 := window_trace_card hH h0H hw1 (by simpa using c1) (by simpa using c2)
  rw [t1, t2]
  exact congrArg (Nat.cast : ℕ → LambdaField) hcard.symm

end Tied

end SkewRestorationClock.Ribbon.Homog
