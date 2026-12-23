/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2UnitEnd.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2CapUnitChart
import SkewRestorationClock.Operators.UniqueEndUnitInterior
import SkewRestorationClock.Ribbon.SourceShape
import SkewRestorationClock.Operators.Tied2UniqueIncl
import SkewRestorationClock.Operators.Tied2ZeroRow
import SkewRestorationClock.Operators.Tied2UniqueChart
import SkewRestorationClock.Operators.ChartLoss

/-!
# The unit case of `lem:unique-end`: the inclusions at an internal window

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `d = 0`): "For \(d=0\), identical strict upper triangles already identify all
positive components by their extreme intervals and rows, so the diagonal changes count isolated units
directly."

* `srcShape_of_terminal_unit`: `hsrcShape` for the unit color from (R1), (R2) (`srcShape_of_terminal` with
  `σ = 0`, `c = w`; the color `1` is not prime, so the proof is repeated with the unit reflection).
* `incl_of_unit_window`: at an internal window `s ≥ 1` of the mate pair, if the unit start indicators of
  the plus reading at the windows `0` and `s` agree, the deviation `Y` of `lem:enter` is strictly lower
  (`upper_zero_above` removes the entries above the diagonal, `diag_change_unit` makes its diagonal the
  change of the unit indicators), and `incl_of_lower` gives both inclusions.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Ribbon.Homog PowerSeries Matrix

/-- **`hsrcShape` for the unit color.** -/
theorem srcShape_of_terminal_unit {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {w M p : ℕ}
    (hmM : m = M * p + w)
    (hcut1 : ∀ c' : C, ((c' : Fin (m + 1)) : ℕ) < w + 1 → ((e c' : Fin (m + 1)) : ℕ) < w + 1)
    (hcutM : ∀ c' : C, ((c' : Fin (m + 1)) : ℕ) < M * p → ((e c' : Fin (m + 1)) : ℕ) < M * p)
    (hown : w ∈ startsColor e 1)
    (hterm : ∀ y, y ≤ w → (M * p + y ∈ startsColor e 1 ↔ (y ∈ startsColor e 1 ∧ y ≠ w))) :
    ∀ {qf qf' : ℕ} {x x' : ℕ → ℕ}, Enum (startsColor e 1) qf x →
      Enum (startsColor (turnPair e) 1) qf' x' → x 0 = 0 → x' 0 = 0 →
      ∃ m₀ : ℕ, m₀ + 1 ≤ qf ∧ x (m₀ + 1) = w ∧
        (∀ j, 1 ≤ j → j ≤ m₀ → x' j + x (m₀ + 1 - j) = w) ∧
        (∀ j, m₀ < j → j ≤ qf' → w < x' j) ∧
        ((startsColor e 1).filter fun t => t < w + 1).card = m₀ + 1 ∧
        ((startsColor (turnPair e) 1).filter fun t => t < w + 1).card = m₀ := by
  intro qf qf' x x' hx hx' hx0 hx0'
  have hbd : ∀ u ∈ startsColor e 1, u < w + 1 → u ≤ w := fun u _ hlt => by omega
  have hrefl : ∀ l, l ≤ w → (l ∈ startsColor (turnPair e) 1 ↔
      (l ≤ w ∧ M * p + (w - l) ∈ startsColor e 1)) := fun l hl => by
    have := turn_indicator_unit he hweak (i := 0) (j := M) (p := p) (w := w) (l := l)
      (by omega) hcutM hl
    simpa using this
  have hf : ∀ u ∈ startsColor e 1, 0 ≤ u → u < w →
      ∃ t ∈ startsColor (turnPair e) 1, 0 ≤ t ∧ t < w + 1 ∧ t + u = w := by
    intro u hu _ huc
    refine ⟨w - u, (hrefl (w - u) (by omega)).mpr ⟨by omega, ?_⟩, by omega, by omega, by omega⟩
    rw [show w - (w - u) = u by omega]
    exact (hterm u (by omega)).mpr ⟨hu, by omega⟩
  have hb : ∀ t ∈ startsColor (turnPair e) 1, 0 ≤ t → t < w + 1 →
      ∃ u ∈ startsColor e 1, 0 ≤ u ∧ u < w ∧ t + u = w := by
    intro t ht _ htw
    obtain ⟨htc, hM⟩ := (hrefl t (by omega)).mp ht
    obtain ⟨hu, hne⟩ := (hterm (w - t) (by omega)).mp hM
    refine ⟨w - t, hu, by omega, by omega, by omega⟩
  obtain ⟨N₁, N₂, n, hN₁, hN₂, hn, hn', hxx⟩ := enum_reflect hx' hx (a₁ := 0) (b₁ := w + 1)
    (a₂ := 0) (b₂ := w) (Cs := w) (by omega) (by omega) hf hb
  have hN1 : N₁ = 0 := by rw [hN₁]; simp
  have hN2 : N₂ = 0 := by rw [hN₂]; simp
  have hnc : n = ((startsColor e 1).filter fun t => t < w).card := by
    rw [hn]; congr 1; ext t; simp
  have hnw : n = ((startsColor (turnPair e) 1).filter fun t => t < w + 1).card := by
    rw [hn']; congr 1; ext t; simp
  have hplus := card_filter_le_c hbd (show w < w + 1 by omega)
  rw [if_pos hown, ← hnc] at hplus
  have hqf : n + 1 ≤ qf := by
    have h1 := Finset.card_filter_le (startsColor e 1) (fun t => t < w + 1)
    have h2 := hx.card
    omega
  refine ⟨n, hqf, hx.eq_of_rank hown (by omega) hqf (by rw [← hnc]; omega), fun j hj1 hj2 => ?_,
    fun j hj hjq => ?_, hplus, hnw.symm⟩
  · have := hxx j hj1 hj2
    rw [hN1, hN2, zero_add] at this
    simpa [add_assoc] using this
  · obtain ⟨N, -, hN, hNi⟩ := hx'.below (w + 1)
    have hNn : N = n := by rw [hN, hnw]
    have := (hNi j (by omega) hjq).not.mpr (by omega)
    omega

/-- **The inclusion of both readings at an internal window from the unit indicators.** -/
theorem incl_of_unit_window {m w s : ℕ} {C I CF IF : Finset (Fin (m + 1))}
    {L LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF) (h0F : (0 : Fin (m + 1)) ∉ CF)
    (hlastF : Fin.last m ∉ IF)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m L jtSeries))
    (hws : s + (w + 1) ≤ m + 1)
    (cF1 : IsCut LF s) (cF2 : IsCut LF (s + (w + 1))) (cF0 : IsCut LF (w + 1))
    (cG1 : IsCut (antiT LF) s) (cG2 : IsCut (antiT LF) (s + (w + 1)))
    (cG0 : IsCut (antiT LF) (w + 1))
    (cH1 : IsCut L s) (cH2 : IsCut L (s + (w + 1))) (cH0 : IsCut L (w + 1))
    (cK1 : IsCut (antiT L) s) (cK2 : IsCut (antiT L) (s + (w + 1)))
    (cK0 : IsCut (antiT L) (w + 1))
    (hIp : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ IF) ⊆
      Finset.univ.filter fun j => winEmb s w hws j ∈ IF)
    (hCp : (Finset.univ.filter fun j => winEmb s w hws j ∈ CF) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF))
    (hIm : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF.map Fin.revPerm.toEmbedding) ⊆
      Finset.univ.filter fun j => winEmb s w hws j ∈ CF.map Fin.revPerm.toEmbedding)
    (hCm : (Finset.univ.filter fun j => winEmb s w hws j ∈ IF.map Fin.revPerm.toEmbedding) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈
        IF.map Fin.revPerm.toEmbedding))
    (hs1 : 1 ≤ s)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    (hrP : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow he hweak hL hws cH1 cH2).L 0 y = 0)
    (hrM : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
        (board_antiT hL h0 hlast).1 hws cK1 cK2).L 0 y = 0)
    (hunit : ∀ x, 1 ≤ x → x ≤ w → (s + x ∈ startsColor e 1 ↔ 0 + x ∈ startsColor e 1)) :
    Incl w s (by omega) hws C I ∧
      Incl w s (by omega) hws (I.map Fin.revPerm.toEmbedding) (C.map Fin.revPerm.toEmbedding) := by
  classical
  obtain ⟨hL', h0', hl'⟩ := board_antiT hL h0 hlast
  have he' := turnPair_mono e he
  have hw' := turnPair_weak e hweak
  have hwm : 0 + (w + 1) ≤ m + 1 := by omega
  have c0 : IsCut L 0 := isCut_zero L
  have cH0z : IsCut L (0 + (w + 1)) := by simpa using cH0
  have c0' : IsCut (antiT L) 0 := isCut_zero _
  have cK0z : IsCut (antiT L) (0 + (w + 1)) := by simpa using cK0
  obtain ⟨Y, hY0, hp, hm, hcomm, hpolar⟩ := lem_enter_mate hF hL h0F h0 hlastF hlast hχ hws cF1 cF2
    cF0 cG1 cG2 cG0 cH1 cH2 cH0 cK1 cK2 cK0 hIp hCp hIm hCm hs1 hvar
  have hz1 := proj_blk_first_row_zero (w := w) hL h0 hwm cH0
  have hz1' := proj_blk_first_row_zero (w := w) hL' h0' hwm cK0
  have r1 := gauged_row0_zero (unitU m L jtSeries)⁻¹ (valueV m L jtSeries)
    (HeadBoard.ofWindow he hweak hL hws cH1 cH2).L 0 hrP
  have r2 := gauged_row0_zero (unitU m (antiT L) jtSeries)⁻¹ (valueV m (antiT L) jtSeries)
    (HeadBoard.ofWindow he' hw' hL' hws cK1 cK2).L 0 hrM
  have eP := projOp_head he hweak hL h0 hws cH1 cH2
  have eP0 := projOp_head he hweak hL h0 hwm c0 cH0z
  have eM := projOp_head he' hw' hL' h0' hws cK1 cK2
  rw [← eP] at r1
  rw [← eM] at r2
  have hz : ∀ k : Fin (w + 1), 0 < (k : ℕ) →
      (blk (projOp m L jtSeries) s s (w + 1) - blk (projOp m (antiT L) jtSeries) s s (w + 1)) 0 k
        = 0 := by
    intro k hk
    rw [Matrix.sub_apply, r1 k hk, r2 k hk, sub_zero]
  have hY : ∀ x y : Fin (w + 1), x ≠ 0 →
      Y x y = (blk (projOp m L jtSeries) s s (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1)) x y := by
    intro x y hx
    have := congrFun (congrFun hp x) y
    rw [Matrix.add_apply, Matrix.smul_apply, one_smul] at this
    have hv : (Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
        (blk (projOp m L jtSeries) s s (w + 1) 0)) x y = 0 := by
      simp [Matrix.vecMulVec_apply, coeffVec_one_eq_single, hx]
    rw [hv, zero_add] at this
    exact this.symm
  have hup := upper_zero_above (blk (projOp m L jtSeries) s s (w + 1) -
    blk (projOp m (antiT L) jtSeries) s s (w + 1)) Y (Nat.zero_le _) hz hY0 hpolar
  have hvan : ∀ x y : Fin (w + 1), (x : ℕ) + 0 < (y : ℕ) →
      (blk (projOp m L jtSeries) s s (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1)) x y = 0 := by
    intro x y hxy
    by_cases hx : x = 0
    · subst hx
      rw [Matrix.sub_apply, hz1 y]
      have := r1 y (by omega)
      rw [this]; simp
    · rw [← hY x y hx]; exact hup x y (by simpa using hxy)
  have hlow : ∀ x y : Fin (w + 1), x ≤ y → Y x y = 0 := by
    intro x y hxy
    rcases lt_or_eq_of_le hxy with hlt | heq
    · by_cases hx : x = 0
      · subst hx; exact hY0 y
      · exact hup x y (by simpa using hlt)
    · subst heq
      by_cases hx : x = 0
      · subst hx; exact hY0 _
      · rw [hY x x hx]
        have := diag_change_unit he hweak hL h0 hwm hws c0 cH0z cH1 cH2 hvan (x : ℕ) (by omega)
        simp only [Fin.eta] at this
        rw [this, if_congr (hunit x (Nat.pos_of_ne_zero fun h => hx (Fin.ext (by simpa using h)))
          (by omega)) rfl rfl]
        simp
  refine ⟨incl_of_lower he hweak hL h0 hwm hws c0 cH0z cH1 cH2 Y hp
    (fun x y h => hlow x y h), ?_⟩
  exact incl_of_lower he' hw' hL' h0' hwm hws c0' cK0z cK1 cK2 (-Y)
    (by rw [hm]; simp) (fun x y h => by simp [hlow x y h])

/-- **The owner of the terminal unit is unique.**  If the terminal head of the mate has one unit start in
total at its local position `0`, and the plain reading owns the terminal unit `w` of the initial head, the
turned reading does not. -/
theorem huniq_unit_of_sum {m w p M : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (hmM : m = M * p + w)
    (hcut : ∀ j, j ≤ M → ∀ c' : C, ((c' : Fin (m + 1)) : ℕ) < j * p →
      ((e c' : Fin (m + 1)) : ℕ) < j * p)
    (hsum : startInd (startsColor e 1) p M 0 + startInd (startsColor (turnPair e) 1) p M 0 = 1)
    (hown : w ∈ startsColor e 1) : w ∉ startsColor (turnPair e) 1 := by
  intro h'
  have hA := turn_indicator_unit he hweak (i := M) (j := 0) (p := p) (w := w) (by rw [hmM]; simp)
    (hcut 0 (Nat.zero_le _)) (l := 0) (Nat.zero_le _)
  have hB := turn_indicator_unit he hweak (i := 0) (j := M) (p := p) (w := w) (by rw [hmM]; simp)
    (hcut M le_rfl) (l := w) le_rfl
  simp only [zero_mul, zero_add, add_zero, Nat.sub_zero, Nat.sub_self] at hA hB
  have h1 : M * p ∈ startsColor e 1 := hB.mp h' |>.2
  have h2 : M * p ∈ startsColor (turnPair e) 1 := hA.mpr ⟨Nat.zero_le _, hown⟩
  unfold startInd at hsum
  simp only [add_zero, h1, h2, if_true] at hsum
  norm_num at hsum

/-- **The inclusions at every internal window for a unit signature occurring once.**  No positive
signature opens at the internal head `t` in either source read, exactly one of the two reads has a unit
at its local position `0`, and it is the turned one (`hor`); the mate plain reading owns the terminal
unit (`hown`; `huniq` follows from the one unit start of the terminal mate head, `huniq_unit_of_sum`). -/
theorem incl_all_of_unit {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    {CF IF CH IH : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH)
    (eF : CF ≃ IF) (eH : CH ≃ IH)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    (heH : ∀ c d : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eH c : Fin (Prof.span PF + 1)) : ℕ) < ((eH d : Fin (Prof.span PF + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eH c : Fin (Prof.span PF + 1)) : ℕ))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D)
    (hno : ¬ HasPosSig (Prof.properPaddedInverse PF) (t * p) χ.ω.width ∧
      ¬ HasPosSig (antiT (Prof.properPaddedInverse PF)) (t * p) χ.ω.width)
    (hone : startInd (startsColor eF 1) p t 0 + startInd (startsColor (turnPair eF) 1) p t 0 = 1)
    (hor : t * p ∉ startsColor eF 1)
    (hown : χ.ω.width ∈ startsColor eH 1) :
    ∀ t', 1 ≤ t' → t' < span χ.D → ∀ hws : t' * p + (χ.ω.width + 1) ≤ Prof.span PF + 1,
      Incl χ.ω.width (t' * p) (by omega) hws CH IH ∧
        Incl χ.ω.width (t' * p) (by omega) hws (IH.map Fin.revPerm.toEmbedding)
          (CH.map Fin.revPerm.toEmbedding) := by
  classical
  intro t' ht1' ht' hws
  have hcaps := uniqueCapsUnit_of_noPosSig hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF eF heF hwF ht1 ht
    hno hone hor
  obtain ⟨hR1, hR2, hR3⟩ := hcaps
  have hrowS := hrowS_of_noPosSig hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF eF heF hwF ht1 ht hno
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  obtain ⟨hm', cutsF, cutsG, cutsH, cutsK⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
  have hjp : ∀ j, j ≤ span χ.D → ∃ j', j' ≤ span χ.D ∧ j * p = j' * p := fun j hj => ⟨j, hj, rfl⟩
  have hbd : ∀ i, i ≤ span χ.D → i * p ≤ span χ.D * p := fun i hi => Nat.mul_le_mul_right p hi
  have hneutral := source_heads_eq_of_nospan hχ hF' hD PF PH v hFeq hS hm hw0 hnosp
  -- the unit start at the local position `0` of every internal source head
  have hsrc0 : ∀ j, 1 ≤ j → j < span χ.D →
      startInd (startsColor eF 1) p j 0 + startInd (startsColor (turnPair eF) 1) p j 0 = 1 := by
    obtain ⟨CF0, IF0, CH0, IH0, hF0, hH0, h0F0, h0H0, hlF0, hlH0, -⟩ := span_head_boards PF PH hS hm
    obtain ⟨e1, e2⟩ := padded_sel_unique hF hF0
    subst e1 e2
    obtain ⟨c1, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
    obtain ⟨hF2, -, -⟩ := board_antiT hF h0F0 hlF0
    have heT := turnPair_mono eF heF
    have hwT := turnPair_weak eF hwF
    intro j hj1 hjM
    have hwj : j * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by have := hbd j hjM.le; omega
    have hwt : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by have := hbd t ht.le; omega
    obtain ⟨s1, s2, s3, s4⟩ := head_sel_eq PF hspanP (by omega) hj1 hjM ht1 ht hneutral hwj hwt
    have hplain : j * p + 0 ∈ startsColor eF 1 ↔ t * p + 0 ∈ startsColor eF 1 :=
      startsColor_shift_y heF hwF hF hwj hwt (cutsF _ (hjp j hjM.le)).1 (cutsF _ (hjp j hjM.le)).2
        (cutsF _ (hjp t ht.le)).1 (cutsF _ (hjp t ht.le)).2 (by rw [c1]; exact s1)
        (by rw [c2]; exact s2) 1 (Nat.zero_le _)
    have hturn : j * p + 0 ∈ startsColor (turnPair eF) 1 ↔ t * p + 0 ∈ startsColor (turnPair eF) 1 :=
      startsColor_shift_y heT hwT hF2 hwj hwt (cutsG _ (hjp j hjM.le)).1 (cutsG _ (hjp j hjM.le)).2
        (cutsG _ (hjp t ht.le)).1 (cutsG _ (hjp t ht.le)).2 (by rw [c2]; exact s4)
        (by rw [c1]; exact s3) 1 (Nat.zero_le _)
    unfold startInd at hone ⊢
    simp only [add_zero] at hone hplain hturn ⊢
    by_cases hp1 : t * p ∈ startsColor eF 1
    · exact absurd hp1 hor
    · rw [if_neg (fun h => hp1 (hplain.mp h))]
      rw [if_neg hp1] at hone
      have h2 : t * p ∈ startsColor (turnPair eF) 1 := by
        by_contra h
        rw [if_neg h] at hone
        norm_num at hone
      rw [if_pos (hturn.mpr h2)]
      norm_num
  have hcutE : ∀ j, j ≤ span χ.D → ∀ c' : CF, ((c' : Fin (Prof.span PF + 1)) : ℕ) < j * p →
      ((eF c' : Fin (Prof.span PF + 1)) : ℕ) < j * p := fun j hj =>
    balanced_of_isCut heF hwF hF (cutsF _ (hjp j hj)).1
  have hcut1 : ∀ c' : CF, ((c' : Fin (Prof.span PF + 1)) : ℕ) < χ.ω.width + 1 →
      ((eF c' : Fin (Prof.span PF + 1)) : ℕ) < χ.ω.width + 1 := by
    have := balanced_of_isCut heF hwF hF (cutsF _ (hjp 0 (Nat.zero_le _))).2
    simpa using this
  obtain ⟨hmM, hp1, hM2, h0Fset, hχc⟩ := chart_loss_data hχ hF' PF PH v hFeq hS hm
  obtain ⟨CF0, IF0, CH0, IH0, hF0, hH0, h0F0, h0H0, hlF0, hlH0, -⟩ := span_head_boards PF PH hS hm
  obtain ⟨e1, e2⟩ := padded_sel_unique hF hF0
  subst e1 e2
  obtain ⟨e3, e4⟩ := padded_sel_unique hH hH0
  subst e3 e4
  have hincl := chart_source_incl hχ hF' PF v hFeq _ _ hF
  have hvar : ∀ k, 1 ≤ k → k ≤ Prof.span PF →
      ∃ D : DerL, IsVariation D (Prof.span PF) jtSeries ((X : LambdaField⟦X⟧) ^ k) :=
    exists_variation (Prof.span PF)
  have hz : ∀ (L : Matrix (Fin (Prof.span PF + 1)) (Fin (Prof.span PF + 1)) LambdaField),
      (∀ t, (∃ j, j ≤ span χ.D ∧ t = j * p) → IsCut L t ∧ IsCut L (t + (χ.ω.width + 1))) →
      IsCut L (χ.ω.width + 1) := fun L h => by simpa using (h 0 ⟨0, by omega, by simp⟩).2
  -- the mate orientation: one unit start at the local position `0` of the terminal head
  have hMi : span χ.D * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by omega
  have hi1M : 1 ≤ span χ.D * p := Nat.mul_pos (by omega) (by omega)
  have hjM : ∃ j', j' ≤ span χ.D ∧ span χ.D * p = j' * p := ⟨_, le_rfl, rfl⟩
  have mrM := mate_row0_vanish (d := 0) heH hwH hH h0H0 hlH0 heF hwF hF h0F0 hlF0 hχc hMi hi1M
    (cutsH _ hjM).1 (cutsH _ hjM).2 (cutsK _ hjM).1 (cutsK _ hjM).2 (cutsF _ hjM).1
    (cutsF _ hjM).2 (cutsG _ hjM).1 (cutsG _ hjM).2 (hz _ cutsH) (hz _ cutsK) (hz _ cutsF)
    (hz _ cutsG) hvar (fun y hy => (hR3 y hy).1) (fun y hy => (hR3 y hy).2)
  have h0st : (0 : ℕ) ∉ startsColor eF 1 := by
    intro h
    obtain ⟨c, -, hc⟩ := (mem_startsColor eF 1 0).mp h
    have h3 : (c : Fin (Prof.span PF + 1)) = 0 := Fin.ext hc
    exact h0F0 (h3 ▸ c.2)
  have hsrcM : startInd (startsColor eF 1) p (span χ.D) 0 +
      startInd (startsColor (turnPair eF) 1) p (span χ.D) 0 = 1 := by
    have hA := turn_indicator_unit heF hwF (i := span χ.D) (j := 0) (p := p) (w := χ.ω.width)
      (by rw [hspanP]; simp) (hcutE 0 (Nat.zero_le _)) (l := 0) (Nat.zero_le _)
    simp only [zero_mul, zero_add, add_zero, Nat.sub_zero] at hA
    have h1 : span χ.D * p ∈ startsColor (turnPair eF) 1 := hA.mpr ⟨Nat.zero_le _, hR1⟩
    have h2 : span χ.D * p ∉ startsColor eF 1 := by
      intro h
      have := (hR2 0 (Nat.zero_le _)).mp (by simpa using h)
      exact h0st this.1
    unfold startInd
    simp only [add_zero, h1, if_true, h2, if_false]
    norm_num
  have hsumM := start_sum_one_unit (i := span χ.D) heH hwH hH h0H0 hlH0 heF hwF hF h0F0 hlF0 hχc hMi
    hi1M (cutsH _ hjM).1 (cutsH _ hjM).2 (cutsK _ hjM).1 (cutsK _ hjM).2 (cutsF _ hjM).1
    (cutsF _ hjM).2 (cutsG _ hjM).1 (cutsG _ hjM).2 (hz _ cutsH) (hz _ cutsK) (hz _ cutsF)
    (hz _ cutsG) hvar mrM.1 mrM.2 (fun y hy => (hR3 y hy).1) (fun y hy => (hR3 y hy).2) hsrcM
  have huniq := huniq_unit_of_sum heH hwH hspanP
    (fun j hj => balanced_of_isCut heH hwH hH (cutsH _ (hjp j hj)).1) hsumM hown
  have hloss := unique_end_loss_chart_unit_span hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF hH eF eH
    heF hwF heH hwH
    (srcShape_of_terminal_unit heF hwF hspanP hcut1 (hcutE _ le_rfl) hR1 hR2) hown huniq
    (by have := Nat.mul_le_mul_right p (show 1 ≤ span χ.D by omega); omega) hrowS hsrc0
  have hj : ∃ j', j' ≤ span χ.D ∧ t' * p = j' * p := ⟨t', ht'.le, rfl⟩
  have hpos : 1 ≤ t' * p := Nat.mul_pos (by omega) (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := hincl (t' * p) ⟨t', ht1', ht', rfl⟩ hws
  have mr := mate_row0_vanish (d := 0) heH hwH hH h0H0 hlH0 heF hwF hF h0F0 hlF0 hχc hws hpos
    (cutsH _ hj).1 (cutsH _ hj).2 (cutsK _ hj).1 (cutsK _ hj).2 (cutsF _ hj).1 (cutsF _ hj).2
    (cutsG _ hj).1 (cutsG _ hj).2 (hz _ cutsH) (hz _ cutsK) (hz _ cutsF) (hz _ cutsG) hvar
    (fun y hy => (hrowS _ ⟨t', ht1', ht', rfl⟩ y hy).1)
    (fun y hy => (hrowS _ ⟨t', ht1', ht', rfl⟩ y hy).2)
  refine incl_of_unit_window heH hwH hH h0H0 hlH0 hF h0F0 hlF0 hχc hws
    (cutsF _ hj).1 (cutsF _ hj).2 (hz _ cutsF) (cutsG _ hj).1 (cutsG _ hj).2 (hz _ cutsG)
    (cutsH _ hj).1 (cutsH _ hj).2 (hz _ cutsH) (cutsK _ hj).1 (cutsK _ hj).2 (hz _ cutsK)
    a1 a2 a3 a4 hpos hvar mr.1 mr.2 ?_
  intro x _ hx
  have h := startInd_chain (c := χ.ω.width) hloss ht' hx
  unfold startInd at h
  simp only [zero_mul, zero_add] at h ⊢
  by_cases h1 : t' * p + x ∈ startsColor eH 1 <;> by_cases h2 : x ∈ startsColor eH 1 <;>
    simp [h1, h2] at h ⊢

/-- **The unit branch of `RibbonSelIncl`** (exactly one unit at the local position `0` of the pair at an
internal head, no positive signature), conditional on the orientations `hor` (source) and `hown` (mate). -/
theorem ribbonSelIncl_unit_branch {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    {M' : ℕ} (hM' : span χ.D = M' + 1) (hwz : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    {CF IF CH IH : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH)
    (eF : CF ≃ IF) (eH : CH ≃ IH)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    (heH : ∀ c d : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eH c : Fin (Prof.span PF + 1)) : ℕ) < ((eH d : Fin (Prof.span PF + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eH c : Fin (Prof.span PF + 1)) : ℕ))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D)
    (hno : ¬ HasPosSig (Prof.properPaddedInverse PF) (t * p) χ.ω.width ∧
      ¬ HasPosSig (antiT (Prof.properPaddedInverse PF)) (t * p) χ.ω.width)
    (hone : startInd (startsColor eF 1) p t 0 + startInd (startsColor (turnPair eF) 1) p t 0 = 1)
    (hor : t * p ∉ startsColor eF 1)
    (hown : χ.ω.width ∈ startsColor eH 1) :
    (∀ j, 1 ≤ j → j < M' + 1 → ∀ hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
        Incl χ.ω.width (j * p) hwz hws (Finset.univ.image (Prof.properCol PH))
          (Finset.univ.image (Prof.properRow PH))) ∧
      (∀ j, 1 ≤ j → j < M' + 1 →
        ∀ hws : (M' + 1 - j) * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
        Incl χ.ω.width ((M' + 1 - j) * p) hwz hws
          ((Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding)) := by
  have hall := incl_all_of_unit hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF hH eF eH heF hwF heH hwH
    ht1 ht hno hone hor hown
  obtain ⟨hc', hi'⟩ := natSet_sel_cast hm (Prof.isPaddedInverse_properPaddedInverse PH) hH
  refine ⟨fun j hj1 hjM hws => ?_, fun j hj1 hjM hws => ?_⟩
  · exact incl_of_natSet_eq (by omega) (by omega) hwz hws hc' hi'
      (hall j hj1 (by omega) (by omega)).1
  · exact incl_of_natSet_eq (by omega) (by omega) hwz hws
      (natSet_map_rev_congr hm.symm _ _ hi') (natSet_map_rev_congr hm.symm _ _ hc')
      (hall (M' + 1 - j) (by omega) (by omega) (by omega)).2

end SkewRestorationClock.Operators
