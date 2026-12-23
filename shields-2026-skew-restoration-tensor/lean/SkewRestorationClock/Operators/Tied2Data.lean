/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2Data.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2UniqueChart

/-!
# The unique-end chain for a given color

`unique_end_loss_of_data` is `unique_end_loss_of_largestOnce` for a color `s` of span `d` given with its
data (`hmax`, `hsrc0`) instead of obtained from `LargestOnce`, so that it can be applied to either color of
a pair of distinct largest signatures and to the half-turned chart.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

theorem unique_end_loss_of_data {F : Diagram} {χ : Chart} {p : ℕ}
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
    {s : Lambda} {d : ℕ} (hprime : Prime s) (hd0 : 0 < d) (hdw : d ≤ χ.ω.width)
    (hCS : ColorSpan s d)
    (hmax : ∀ d', d < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse PF) (t * p) d' ∧
        ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d')
    (hsrc0 : ∀ j, 1 ≤ j → j < span χ.D →
      startInd (startsColor eF s) p j 0 + startInd (startsColor (turnPair eF) s) p j 0 = 1) :
    (∃ (b : ℕ+) (a₀ R₀ : Lambda), (b : ℕ) = d ∧ LinForm b s a₀ R₀ ∧
        ∃ ι : LambdaField →+* LaurentSeries KK,
          ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom b (expPoint a₀ R₀) q) ∧
      (∀ t', (∃ j, 1 ≤ j ∧ j < span χ.D ∧ t' = j * p) → ∀ y : Fin (χ.ω.width + 1), d < (y : ℕ) →
        blk (Prof.properPaddedInverse PF) t' t' (χ.ω.width + 1) 0 y = 0 ∧
          blk (antiT (Prof.properPaddedInverse PF)) t' t' (χ.ω.width + 1) 0 y = 0) ∧
      (∀ d', d < d' → d' ≤ χ.ω.width →
        ¬ ReadSig (Prof.properPaddedInverse PF) (t * p) d' ∧
          ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d') ∧
      (∀ j, 1 ≤ j → j < span χ.D →
        startInd (startsColor eF s) p j 0 + startInd (startsColor (turnPair eF) s) p j 0 = 1) ∧
      ((∀ {qf qf' : ℕ} {x x' : ℕ → ℕ}, Enum (startsColor eF s) qf x →
          Enum (startsColor (turnPair eF) s) qf' x' → x 0 = 0 → x' 0 = 0 →
          ∃ m₀ : ℕ, m₀ + 1 ≤ qf ∧ x (m₀ + 1) = χ.ω.width - d ∧
            (∀ j, 1 ≤ j → j ≤ m₀ → x' j + x (m₀ + 1 - j) = χ.ω.width - d) ∧
            (∀ j, m₀ < j → j ≤ qf' → χ.ω.width - d < x' j) ∧
            ((startsColor eF s).filter fun t => t < χ.ω.width + 1).card = m₀ + 1 ∧
            ((startsColor (turnPair eF) s).filter fun t => t < χ.ω.width + 1).card = m₀) →
        χ.ω.width - d ∈ startsColor eH s → χ.ω.width - d ∉ startsColor (turnPair eH) s →
        ∀ i < span χ.D, ∀ l ∈ Finset.range (χ.ω.width + 1),
          ¬ (i = span χ.D - 1 ∧ l = χ.ω.width - d) →
          startInd (startsColor eH s) p (i + 1) l = startInd (startsColor eH s) p i l) := by
  classical
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  obtain ⟨hm', cutsF, cutsG, -, -⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
  obtain ⟨CF0, IF0, CH0, IH0, hF0, hH0, h0F0, h0H0, hlF0, hlH0, -⟩ := span_head_boards PF PH hS hm
  obtain ⟨e1, e2⟩ := padded_sel_unique hF hF0
  subst e1 e2
  obtain ⟨hF2, -, -⟩ := board_antiT hF h0F0 hlF0
  have heT := turnPair_mono eF heF
  have hwT := turnPair_weak eF hwF
  have hjp : ∀ j, j ≤ span χ.D → ∃ j', j' ≤ span χ.D ∧ j * p = j' * p := fun j hj => ⟨j, hj, rfl⟩
  -- a start of `s` at the local position `0` of the head `t`
  have hstart : t * p ∈ startsColor eF s ∨ t * p ∈ startsColor (turnPair eF) s := by
    by_contra h
    push_neg at h
    have := hsrc0 t ht1 ht
    unfold startInd at this
    simp [h.1, h.2] at this
  obtain ⟨b, a₀, R₀, hb, hlin, ι, hι⟩ : ∃ (b : ℕ+) (a₀ R₀ : Lambda), (b : ℕ) = d ∧
      LinForm b s a₀ R₀ ∧ ∃ ι : LambdaField →+* LaurentSeries KK,
        ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom b (expPoint a₀ R₀) q := by
    rcases hstart with h | h
    · exact poleData_of_start_span heF hwF hprime h hCS
    · exact poleData_of_start_span heT hwT hprime h hCS
  -- the first rows of the source heads vanish above `d`
  have hrowS : ∀ t', (∃ j, 1 ≤ j ∧ j < span χ.D ∧ t' = j * p) → ∀ y : Fin (χ.ω.width + 1),
      d < (y : ℕ) →
      blk (Prof.properPaddedInverse PF) t' t' (χ.ω.width + 1) 0 y = 0 ∧
        blk (antiT (Prof.properPaddedInverse PF)) t' t' (χ.ω.width + 1) 0 y = 0 := by
    rintro t' ⟨j, hj1, hjM, rfl⟩ y hy
    obtain ⟨q1, q2⟩ := blk_head_eq hχ hF' hD PF PH v hFeq hS hm hw0 hnosp ht1 ht hj1 hjM
    have r1 := row0_vanish_above_of_maximal heF hwF hF (cutsF _ (hjp t ht.le)).1
      (cutsF _ (hjp t ht.le)).2 (b := d) (fun d' h1 h2 => (hmax d' h1 h2).1) y hy
    have r2 := row0_vanish_above_of_maximal heT hwT hF2 (cutsG _ (hjp t ht.le)).1
      (cutsG _ (hjp t ht.le)).2 (b := d) (fun d' h1 h2 => (hmax d' h1 h2).2) y hy
    refine ⟨?_, ?_⟩
    · have := congrFun (congrFun q1 0) y
      rw [this]; exact r1
    · have := congrFun (congrFun q2 0) y
      rw [this]; exact r2
  refine ⟨⟨b, a₀, R₀, hb, hlin, ι, hι⟩, hrowS, hmax, hsrc0, fun hsh hown huniq => ?_⟩
  have hbm : p + (b : ℕ) ≤ Prof.span PF := by
    have h1 : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p (by omega)
    omega
  exact unique_end_loss_chart_span hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF hH eF eH heF hwF heH hwH
    (σ := d) (c := χ.ω.width - d) (by omega) hlin hprime.irreducible ι hι hCS hsh hown huniq hb.symm
    (by omega) hbm (fun t' ht' y hy => hrowS t' ht' y (by rw [← hb]; exact hy)) hsrc0

end SkewRestorationClock.Operators
