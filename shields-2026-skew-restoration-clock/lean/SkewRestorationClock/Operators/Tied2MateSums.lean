/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2SelfMate

/-!
# The paired start sums of a mate, the missing lemma of the both-reads branch

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `prop:admission`).

`source_starts_const` (proved): for every prime color of span `d` with no signature above `d` in either
read at the head `t`, the start indicators of the source board at the internal head `t'` and at the initial
head agree at `l != 0`, in both readings (`capStarts_of_chart`, `head_sel_eq`, `startsColor_shift_y`).

`PairedStartSums` (the missing statement, **conditional**): for a mate, the number of readings in which
the color starts at the local position `l` of the head `j` is the same as for the source, for every head
`j <= M` and every `l <= w`.  Census (`lanes/Tied2/census_startsum.py`, colors of span `>= 1`): true for all
`142` nonspanning mates of the ribbon charts with `N <= 11`, false for mates with a spanning internal head
(at the spanning heads only), false for the unit color (span `0`) at some nonspanning mates.  In the tree
it is proved only for the signature color at `l = 0` (`start_sum_one_of_mate`, from `enter_observed_first`).

`mateSums_const_of_paired` (proved from `PairedStartSums`): the mate sums at `t'` and at the initial head
agree at `l != 0`.  **Missing**: the separation of the two readings (equal sums do not give equal plain and
turned indicators): that is the loss/monotonicity part of `lem:unique-end`, so `OtherColorStartsPos` for a
mate other than the source still needs it.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

theorem source_starts_const {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r : ℕ}
    (PF : Profile (r + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells) (hw0 : 0 < χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (Prof.properPaddedInverse PF) (t * p) (t * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    {CF IF : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (eF : CF ≃ IF)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D) {d : ℕ}
    (hmax : ∀ d', d < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse PF) (t * p) d' ∧
        ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d') {s : Lambda} (hs : Prime s)
    (hCS : ColorSpan s d) {t' : ℕ} (ht1' : 1 ≤ t') (ht' : t' < span χ.D) {l : ℕ} (hl0 : l ≠ 0)
    (hl : l ≤ χ.ω.width) :
    startInd (startsColor eF s) p t' l = startInd (startsColor eF s) p 0 l ∧
      startInd (startsColor (turnPair eF) s) p t' l = startInd (startsColor (turnPair eF) s) p 0 l := by
  classical
  have hcap := capStarts_of_chart hχ hF' hD PF PF v hFeq rfl hF eF heF hwF ht1 ht hs hCS
    (fun d' h1 h2 => (hmax d' h1 h2).1) (fun d' h1 h2 => (hmax d' h1 h2).2)
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  obtain ⟨hm', cutsF, cutsG, -, -⟩ := chart_cut_families hχ hF' hD PF PF v hFeq rfl
  have hneutral := source_heads_eq_of_nospan hχ hF' hD PF PF v hFeq rfl rfl hw0 hnosp
  obtain ⟨c1, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  have h0F : (0 : Fin (Prof.span PF + 1)) ∉ CF := by rw [c1]; exact Prof.properPadded_zero_notMem PF
  have hlF : Fin.last (Prof.span PF) ∉ IF := by rw [c2]; exact Prof.properPadded_last_notMem PF
  obtain ⟨hF2, -, -⟩ := board_antiT hF h0F hlF
  have heT := turnPair_mono eF heF
  have hwT := turnPair_weak eF hwF
  have hjp : ∀ j, j ≤ span χ.D → ∃ j', j' ≤ span χ.D ∧ j * p = j' * p := fun j hj => ⟨j, hj, rfl⟩
  have hbd : ∀ i, i ≤ span χ.D → i * p ≤ span χ.D * p := fun i hi => Nat.mul_le_mul_right p hi
  have hwj : t' * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by have := hbd t' ht'.le; omega
  have hwt : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by have := hbd t ht.le; omega
  obtain ⟨s1, s2, s3, s4⟩ := head_sel_eq PF hspanP (by omega) ht1' ht' ht1 ht hneutral hwj hwt
  have hNp : t' * p + l ∈ startsColor eF s ↔ t * p + l ∈ startsColor eF s :=
    startsColor_shift_y heF hwF hF hwj hwt (cutsF _ (hjp t' ht'.le)).1 (cutsF _ (hjp t' ht'.le)).2
      (cutsF _ (hjp t ht.le)).1 (cutsF _ (hjp t ht.le)).2 (by rw [c1]; exact s1)
      (by rw [c2]; exact s2) s hl
  have hNt : t' * p + l ∈ startsColor (turnPair eF) s ↔ t * p + l ∈ startsColor (turnPair eF) s :=
    startsColor_shift_y heT hwT hF2 hwj hwt (cutsG _ (hjp t' ht'.le)).1 (cutsG _ (hjp t' ht'.le)).2
      (cutsG _ (hjp t ht.le)).1 (cutsG _ (hjp t ht.le)).2 (by rw [c2]; exact s4)
      (by rw [c1]; exact s3) s hl
  have hCp : l ∈ startsColor eF s ↔ t * p + l ∈ startsColor eF s := by
    rw [hcap.1 l hl]; exact ⟨fun h => h.2, fun h => ⟨hl0, h⟩⟩
  have hCt : l ∈ startsColor (turnPair eF) s ↔ t * p + l ∈ startsColor (turnPair eF) s := by
    rw [hcap.2 l hl]; exact ⟨fun h => h.2, fun h => ⟨hl0, h⟩⟩
  constructor
  · simp only [startInd, zero_mul, zero_add]
    exact if_congr (hNp.trans hCp.symm) rfl rfl
  · simp only [startInd, zero_mul, zero_add]
    exact if_congr (hNt.trans hCt.symm) rfl rfl

/-- **The paired start sums of a mate equal those of the source** (conditional, see the module docstring). -/
def PairedStartSums {m : ℕ} {CF IF CH IH : Finset (Fin (m + 1))} (eF : CF ≃ IF) (eH : CH ≃ IH)
    (s : Lambda) (p w M : ℕ) : Prop :=
  ∀ j, j ≤ M → ∀ l, l ≤ w →
    startInd (startsColor eH s) p j l + startInd (startsColor (turnPair eH) s) p j l =
      startInd (startsColor eF s) p j l + startInd (startsColor (turnPair eF) s) p j l

/-- **The sums of the mate readings are constant along the internal heads** at `l != 0`, from the paired sums
and the source cap comparison. -/
theorem mateSums_const_of_paired {m : ℕ} {CF IF CH IH : Finset (Fin (m + 1))}
    {eF : CF ≃ IF} {eH : CH ≃ IH} {s : Lambda} {p w M t' l : ℕ}
    (hpair : PairedStartSums eF eH s p w M) (hM : t' ≤ M) (hl : l ≤ w)
    (hsrc : startInd (startsColor eF s) p t' l = startInd (startsColor eF s) p 0 l ∧
      startInd (startsColor (turnPair eF) s) p t' l = startInd (startsColor (turnPair eF) s) p 0 l) :
    startInd (startsColor eH s) p t' l + startInd (startsColor (turnPair eH) s) p t' l =
      startInd (startsColor eH s) p 0 l + startInd (startsColor (turnPair eH) s) p 0 l := by
  rw [hpair t' hM l hl, hpair 0 (Nat.zero_le _) l hl, hsrc.1, hsrc.2]

end SkewRestorationClock.Operators
