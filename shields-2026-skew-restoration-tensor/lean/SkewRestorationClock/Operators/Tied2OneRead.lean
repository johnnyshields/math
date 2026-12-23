/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2OneRead.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2CasesSrc
import SkewRestorationClock.Operators.Tied2UniqueEnd

/-!
# The one-read condition at every internal head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`).

`isCut_transfer`, `readSig_transport`: for two windows `[a, a + n)` and `[b, b + n)` with cuts at their
ends and equal blocks, a cut at `a + e` (`e ≤ n`) holds iff a cut at `b + e` holds, so an initial
signature of span `d < n` of a read at `a` is one at `b`.  `hone_of_chart`: at the internal heads of a
chart the source heads have equal blocks (`blk_head_eq`) and cuts at their ends (`chart_cut_families`),
so if the two source reads do not both carry a signature of span `d` at one internal head, then at every
internal head exactly one of them starts the color `s` of span `d` at local `0` and the other has no
signature of span `d` (the hypothesis `hone` of `uniqueEndInputsSrc_of_oneRead`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

theorem isCut_transfer {m n a b e : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (ha : IsCut L a) (han : IsCut L (a + n))
    (heq : ∀ i j : ℕ, i < n → j < n → ext L (a + i) (a + j) = ext L (b + i) (b + j))
    (he : e ≤ n) (hb : IsCut L (b + e)) : IsCut L (a + e) := by
  intro k l hk hl
  by_cases h1 : k < a
  · exact ha k l h1 (by omega)
  by_cases h2 : a + n ≤ l
  · exact han k l (by omega) h2
  have h := heq (k - a) (l - a) (by omega) (by omega)
  rw [show a + (k - a) = k by omega, show a + (l - a) = l by omega] at h
  rw [h]
  exact hb (b + (k - a)) (b + (l - a)) (by omega) (by omega)

theorem readSig_transport {m n a b d : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (ha : IsCut L a) (han : IsCut L (a + n)) (hb : IsCut L b) (hbn : IsCut L (b + n))
    (hblk : blk L a a n = blk L b b n) (hd : d + 1 ≤ n) :
    ReadSig L a d ↔ ReadSig L b d := by
  have heq : ∀ i j : ℕ, i < n → j < n → ext L (a + i) (a + j) = ext L (b + i) (b + j) := by
    intro i j hi hj
    have := congrFun (congrFun hblk ⟨i, hi⟩) ⟨j, hj⟩
    simpa [blk] using this
  have hent : blk L a a (d + 1) 0 (Fin.last d) = blk L b b (d + 1) 0 (Fin.last d) := by
    simp only [blk, Matrix.of_apply, Fin.val_zero, Fin.val_last]
    exact heq 0 d (by omega) (by omega)
  have hsym : ∀ i j : ℕ, i < n → j < n → ext L (b + i) (b + j) = ext L (a + i) (a + j) :=
    fun i j hi hj => (heq i j hi hj).symm
  unfold ReadSig
  rw [hent]
  exact and_congr
    ⟨fun h => isCut_transfer hb hbn hsym (by omega) h,
      fun h => isCut_transfer ha han heq (by omega) h⟩ Iff.rfl

/-- **At every internal head exactly one source reading starts `s` at local `0` and the other has no
signature of span `d`**, from the same at one internal head: the two reads do not both carry a signature
of span `d` at the head `t`. -/
theorem hone_of_chart {F : Diagram} {χ : Chart} {p : ℕ}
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
    (hdw : d ≤ χ.ω.width) (hCS : ColorSpan s d)
    (hsrc0 : ∀ j, 1 ≤ j → j < span χ.D →
      startInd (startsColor eF s) p j 0 + startInd (startsColor (turnPair eF) s) p j 0 = 1)
    (hnot : ¬ (ReadSig (Prof.properPaddedInverse PF) (t * p) d ∧
      ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d))
    {t' : ℕ} (ht1' : 1 ≤ t') (ht' : t' < span χ.D) :
    ((t' * p ∈ startsColor eF s ∧ t' * p ∉ startsColor (turnPair eF) s ∧
        ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (t' * p) d) ∨
      (t' * p ∉ startsColor eF s ∧ t' * p ∈ startsColor (turnPair eF) s ∧
        ¬ ReadSig (Prof.properPaddedInverse PF) (t' * p) d)) := by
  classical
  obtain ⟨hm', cutsF, cutsG, -, -⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
  obtain ⟨q1, q2⟩ := blk_head_eq hχ hF' hD PF PH v hFeq hS hm hw0 hnosp ht1 ht ht1' ht'
  obtain ⟨c1, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  have h0F : (0 : Fin (Prof.span PF + 1)) ∉ CF := by rw [c1]; exact Prof.properPadded_zero_notMem PF
  have hlF : Fin.last (Prof.span PF) ∉ IF := by rw [c2]; exact Prof.properPadded_last_notMem PF
  obtain ⟨hF2, -, -⟩ := board_antiT hF h0F hlF
  have hj' : ∃ j, j ≤ span χ.D ∧ t' * p = j * p := ⟨t', ht'.le, rfl⟩
  have hj : ∃ j, j ≤ span χ.D ∧ t * p = j * p := ⟨t, ht.le, rfl⟩
  have tr1 : ReadSig (Prof.properPaddedInverse PF) (t' * p) d ↔
      ReadSig (Prof.properPaddedInverse PF) (t * p) d :=
    readSig_transport (cutsF _ hj').1 (cutsF _ hj').2 (cutsF _ hj).1 (cutsF _ hj).2 q1 (by omega)
  have tr2 : ReadSig (antiT (Prof.properPaddedInverse PF)) (t' * p) d ↔
      ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d :=
    readSig_transport (cutsG _ hj').1 (cutsG _ hj').2 (cutsG _ hj).1 (cutsG _ hj).2 q2 (by omega)
  have hs := hsrc0 t' ht1' ht'
  unfold startInd at hs
  simp only [add_zero] at hs
  by_cases hP : t' * p ∈ startsColor eF s
  · left
    refine ⟨hP, ?_, ?_⟩
    · intro hT
      rw [if_pos hP, if_pos hT] at hs
      omega
    · intro hT
      have hrs := (startsColor_readSig heF hwF hF hprime hP hCS).2
      exact hnot ⟨tr1.mp hrs, tr2.mp hT⟩
  · right
    rw [if_neg hP] at hs
    have hT : t' * p ∈ startsColor (turnPair eF) s := by
      by_contra hT
      rw [if_neg hT] at hs
      omega
    refine ⟨hP, hT, ?_⟩
    intro hrs
    have hrs2 := (startsColor_readSig (turnPair_mono eF heF) (turnPair_weak eF hwF) hF2 hprime hT hCS).2
    exact hnot ⟨tr1.mp hrs, tr2.mp hrs2⟩

end SkewRestorationClock.Operators
