/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2SigS.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2SigRev
import SkewRestorationClock.Operators.ChartLoss

/-!
# The case without a positive signature: the first rows of the source heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, nonspanning heads): "A unit has span zero; assign span `-1` to absence.  Let `d` be the
largest such span on the source over the two reads ... No `X` has a nonnegative upper displacement `v > d`"
(`hrowS` of `lem:unique-end`).

`row0_vanish_of_noPosSig`: at a window `[a, a + w]` of a padded inverse with cuts at `a` and `a + w + 1`, if
the read has no initial signature of positive span (`¬ HasPosSig`), the first row of the window block
vanishes above the diagonal.  A nonzero entry `(a, a + y)`, `y > 0`, puts the column `a` and the row `a + y`
in one block, which is positive, starts at `a` and closes at a row `a + σ` with `y ≤ σ ≤ w`, so it is an
initial signature of span `σ` (`readSig_of_block`).  `source_row0_vanish_of_noPosSig` is the chart form,
the hypothesis `hrowS` of `unique_end_loss_chart_unit_span` for the two source readings.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **No initial signature of span above `b`: the first row of the window block vanishes above `b`.** -/
theorem row0_vanish_above_of_maximal {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {a w : ℕ} (hca : IsCut L a)
    (hcaw : IsCut L (a + (w + 1))) {b : ℕ} (hno : ∀ d', b < d' → d' ≤ w → ¬ ReadSig L a d') :
    ∀ y : Fin (w + 1), b < (y : ℕ) → blk L a a (w + 1) 0 y = 0 := by
  classical
  intro y hy
  by_contra hne
  have hne0 : ext L a (a + y) ≠ 0 := by simpa [blk] using hne
  have hlt : a < m + 1 ∧ a + y < m + 1 := by
    by_contra h
    exact hne0 (by unfold ext; rw [dif_neg h])
  have hne' : L ⟨a, hlt.1⟩ ⟨a + y, hlt.2⟩ ≠ 0 := by
    have := ext_fin L ⟨a, hlt.1⟩ ⟨a + y, hlt.2⟩
    rw [← this]; exact hne0
  obtain ⟨hi, hj, hsame⟩ := entry_ne_zero_same_comp hL e (i := ⟨a, hlt.1⟩) (j := ⟨a + y, hlt.2⟩)
    (by simp [Fin.le_def]) hne'
  set c0 : C := ⟨⟨a, hlt.1⟩, hi⟩ with hc0
  set c1 : C := e.symm ⟨⟨a + y, hlt.2⟩, hj⟩ with hc1
  have hb1 := balanced_of_isCut he hweak hL hca
  have hb2 := balanced_of_isCut he hweak hL hcaw
  have hc1row : ((e c1 : Fin (m + 1)) : ℕ) = a + y := by
    rw [hc1, Equiv.apply_symm_apply]
  have hst : IsStart e c0 := fun c hcc => hb1 c hcc
  have hpos : Nonempty (PosBlock e (compIdx e c0)) := by
    rcases block_cases e he hweak (compIdx e c0) ⟨c0, rfl⟩ with ⟨c₀, hk, hone, hee⟩ | hP
    · exfalso
      have h0 : c0 = c₀ := hone c0 rfl
      have h1 : c1 = c₀ := hone c1 hsame.symm
      have : c0 = c1 := h0.trans h1.symm
      have hrow : ((e c0 : Fin (m + 1)) : ℕ) = a + y := by rw [this]; exact hc1row
      have hcol : ((e c0 : Fin (m + 1)) : ℕ) = a := by
        have := hee
        rw [← h0] at this
        simpa [hc0] using this
      omega
    · exact hP
  obtain ⟨P⟩ := hpos
  have hopen : ((P.openC : Fin (m + 1)) : ℕ) = a := by
    have h1 : ((P.openC : Fin (m + 1)) : ℕ) ≤ a := by
      obtain ⟨i, hi'⟩ := P.φ.surjective ⟨c0, rfl⟩
      have := P.φ.monotone (Fin.zero_le i)
      rw [hi'] at this
      have h2 : ((P.openC : Fin (m + 1)) : ℕ) ≤ ((c0 : Fin (m + 1)) : ℕ) := this
      simpa [hc0] using h2
    by_contra hna
    have h2 : ((P.openC : Fin (m + 1)) : ℕ) < a := by omega
    have := compIdx_lt_of_cut (e := e) hb1 h2 (c₀ := c0) (by simp [hc0])
    have h3 : compIdx e P.openC = compIdx e c0 := (P.φ 0).2
    omega
  have hcl : compIdx e P.closeC = compIdx e c0 := (P.φ (Fin.last P.n)).2
  have hge : a + y ≤ ((e P.closeC : Fin (m + 1)) : ℕ) := by
    obtain ⟨i, hi'⟩ := P.φ.surjective ⟨c1, hsame.symm⟩
    have h1 : ((c1 : Fin (m + 1)) : ℕ) ≤ ((P.closeC : Fin (m + 1)) : ℕ) := by
      have := P.φ.monotone (Fin.le_last i)
      rw [hi'] at this
      exact this
    rcases lt_or_eq_of_le h1 with h | h
    · have := he c1 P.closeC h
      omega
    · have : c1 = P.closeC := Subtype.ext (Fin.ext h)
      rw [← this]; omega
  have hcc : ((P.closeC : Fin (m + 1)) : ℕ) < a + (w + 1) := by
    by_contra hnn
    have := compIdx_lt_of_cut (e := e) hb2 (c := c0) (by simp [hc0]) (c₀ := P.closeC) (by omega)
    omega
  have hle : ((e P.closeC : Fin (m + 1)) : ℕ) < a + (w + 1) := hb2 P.closeC hcc
  have hq : ((c0 : Fin (m + 1)) : ℕ) = a := by simp [hc0]
  obtain ⟨-, hsig⟩ := readSig_of_block he hweak hL c0 hq hst P
    (d := ((e P.closeC : Fin (m + 1)) : ℕ) - a) (by omega)
  exact hno (((e P.closeC : Fin (m + 1)) : ℕ) - a) (by omega) (by omega) hsig

/-- **No positive initial signature: the first row of the window block vanishes above the diagonal.** -/
theorem row0_vanish_of_noPosSig {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {a w : ℕ} (hca : IsCut L a)
    (hcaw : IsCut L (a + (w + 1))) (hno : ¬ HasPosSig L a w) :
    ∀ y : Fin (w + 1), 0 < (y : ℕ) → blk L a a (w + 1) 0 y = 0 :=
  row0_vanish_above_of_maximal he hweak hL hca hcaw (b := 0)
    (fun d' hd' hdw hr => hno ⟨d', hd', hdw, hr⟩)

/-- **The first rows of the source heads vanish above the diagonal when no source read has a positive
initial signature** (`hrowS` of `unique_end_loss_chart_unit_span`). -/
theorem source_row0_vanish_of_noPosSig {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur)
    (hno : ∀ j, 1 ≤ j → j < span χ.D →
      ¬ HasPosSig (Prof.properPaddedInverse PF) (j * p) χ.ω.width ∧
        ¬ HasPosSig (antiT (Prof.properPaddedInverse PF)) (j * p) χ.ω.width) :
    ∀ t, (∃ j, 1 ≤ j ∧ j < span χ.D ∧ t = j * p) → ∀ y : Fin (χ.ω.width + 1), 0 < (y : ℕ) →
      blk (Prof.properPaddedInverse PF) t t (χ.ω.width + 1) 0 y = 0 ∧
        blk (antiT (Prof.properPaddedInverse PF)) t t (χ.ω.width + 1) 0 y = 0 := by
  classical
  obtain ⟨hm, cutsF, cutsG, -, -⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
  have hF := Prof.isPaddedInverse_properPaddedInverse PF
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq hF)
  have hwF := padded_col_le_row hF eF heF
  obtain ⟨hF', -, -⟩ := board_antiT hF (Prof.properPadded_zero_notMem PF)
    (Prof.properPadded_last_notMem PF)
  intro t ⟨j, h1, h2, ht⟩ y hy
  subst ht
  have hj : ∃ j', j' ≤ span χ.D ∧ j * p = j' * p := ⟨j, h2.le, rfl⟩
  refine ⟨row0_vanish_of_noPosSig heF hwF hF (cutsF _ hj).1 (cutsF _ hj).2 (hno j h1 h2).1 y hy,
    row0_vanish_of_noPosSig (turnPair_mono eF heF) (turnPair_weak eF hwF) hF' (cutsG _ hj).1
      (cutsG _ hj).2 (hno j h1 h2).2 y hy⟩

end SkewRestorationClock.Operators
