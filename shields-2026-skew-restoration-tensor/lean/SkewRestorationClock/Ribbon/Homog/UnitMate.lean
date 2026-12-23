/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/Homog/UnitMate.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.ChartMate
import SkewRestorationClock.Ribbon.Homog.UnitSource
import SkewRestorationClock.Ribbon.Homog.UnitRank

/-!
# The first private counts of the units on the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`lem:private-count`: "include the isolated unit as a color of span zero"; `lem:threshold`:
"For a unit use the coherent homogenization of `G`").

The unit color is `startsColor e 1`.  `first_degree_enum_mate_unit` is the first-degree statement of
`first_degree_enum_mate` for the pole data of the units (`board_poleData_starts_unit`, the expansion
`iotaInfField` at infinity along the positive letters); `mate_private_counts_unit` and
`chart_private_count_unit` are the statements of `mate_private_counts` and `chart_private_count` for
the units, from the split bound `chart_split_bound_unit` of the source and the common total number of
units of a cut window (`window_unit_count_common`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon.Homog

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  PowerSeries

section FirstDegree

open Classical in
/-- **The mate's first degree is the source's, for units** (`lem:threshold` at span zero).  If the mate has its least split of order `k` at
degree `D ≤ m`, then `k ≤ q + q'` and the source has the same least degree `D` over its splits of
order `k`. -/
theorem first_degree_enum_mate_unit {m : ℕ} {C I C' I' C₃ I₃ C₄ I₄ : Finset (Fin (m + 1))}
    {e : C ≃ I} {e' : C' ≃ I'} {e₃ : C₃ ≃ I₃} {e₄ : C₄ ≃ I₄}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (h0 : 0 ∉ C)
    (he' : ∀ c d : C', ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e' c : Fin (m + 1)) : ℕ) < ((e' d : Fin (m + 1)) : ℕ))
    (hweak' : ∀ c : C', ((c : Fin (m + 1)) : ℕ) ≤ ((e' c : Fin (m + 1)) : ℕ)) (h0' : 0 ∉ C')
    (he₃ : ∀ c d : C₃, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e₃ c : Fin (m + 1)) : ℕ) < ((e₃ d : Fin (m + 1)) : ℕ))
    (hweak₃ : ∀ c : C₃, ((c : Fin (m + 1)) : ℕ) ≤ ((e₃ c : Fin (m + 1)) : ℕ)) (h0₃ : 0 ∉ C₃)
    (he₄ : ∀ c d : C₄, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e₄ c : Fin (m + 1)) : ℕ) < ((e₄ d : Fin (m + 1)) : ℕ))
    (hweak₄ : ∀ c : C₄, ((c : Fin (m + 1)) : ℕ) ≤ ((e₄ c : Fin (m + 1)) : ℕ)) (h0₄ : 0 ∉ C₄)
    {L L' L₃ L₄ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hL' : IsPaddedInverse (mulMat m jtSeries) L' C' I')
    (hL₃ : IsPaddedInverse (mulMat m jtSeries) L₃ C₃ I₃)
    (hL₄ : IsPaddedInverse (mulMat m jtSeries) L₄ C₄ I₄)     (hG : ∀ d, d ≤ m →
      prodCoeff (fun p => iotaInfField (PowerSeries.coeff p (unitU m L jtSeries)))
        (fun p => iotaInfField (PowerSeries.coeff p (unitU m L' jtSeries))) d =
      prodCoeff (fun p => iotaInfField (PowerSeries.coeff p (unitU m L₃ jtSeries)))
        (fun p => iotaInfField (PowerSeries.coeff p (unitU m L₄ jtSeries))) d) :
    ∃ (q q' q₃ q₄ : ℕ) (x x' x₃ x₄ : ℕ → ℕ),
      Enum (startsColor e 1) q x ∧ Enum (startsColor e' 1) q' x' ∧
      Enum (startsColor e₃ 1) q₃ x₃ ∧ Enum (startsColor e₄ 1) q₄ x₄ ∧
      x 0 = 0 ∧ x' 0 = 0 ∧ x₃ 0 = 0 ∧ x₄ 0 = 0 ∧
      ∀ k, k ≤ q₃ + q₄ → ∃ i₁ j₁, i₁ + j₁ = k ∧ i₁ ≤ q₃ ∧ j₁ ≤ q₄ ∧
        (∀ i j, i + j = k → i ≤ q₃ → j ≤ q₄ → x₃ i₁ + x₄ j₁ ≤ x₃ i + x₄ j) ∧
        (x₃ i₁ + x₄ j₁ ≤ m → k ≤ q + q' ∧ ∃ i₀ j₀, i₀ + j₀ = k ∧ i₀ ≤ q ∧ j₀ ≤ q' ∧
          x i₀ + x' j₀ = x₃ i₁ + x₄ j₁ ∧
          ∀ i j, i + j = k → i ≤ q → j ≤ q' → x i₀ + x' j₀ ≤ x i + x' j) := by
  obtain ⟨q, x, hx0, hxm, hEn, hUB, hUE⟩ := board_poleData_starts_unit he hweak h0 hL
  obtain ⟨q', x', hx0', hxm', hEn', hUB', hUE'⟩ := board_poleData_starts_unit he' hweak' h0' hL'
  obtain ⟨q₃, x₃, hx03, hxm₃, hEn₃, hUB₃, hUE₃⟩ :=
    board_poleData_starts_unit he₃ hweak₃ h0₃ hL₃
  obtain ⟨q₄, x₄, hx04, hxm₄, hEn₄, hUB₄, hUE₄⟩ :=
    board_poleData_starts_unit he₄ hweak₄ h0₄ hL₄
  refine ⟨q, q', q₃, q₄, x, x', x₃, x₄, ⟨fun i j h1 h2 h3 => hxm i j h2 h3, hEn⟩,
    ⟨fun i j h1 h2 h3 => hxm' i j h2 h3, hEn'⟩, ⟨fun i j h1 h2 h3 => hxm₃ i j h2 h3, hEn₃⟩,
    ⟨fun i j h1 h2 h3 => hxm₄ i j h2 h3, hEn₄⟩, hx0, hx0', hx03, hx04, fun k hk₃ => ?_⟩
  obtain ⟨i₁, j₁, g1, g2, g3, g4, g5⟩ :=
    firstDegree_isLeast hxm₃ hx03 hxm₄ hx04 _ _ m hUB₃ hUB₄ hUE₃ hUE₄ hk₃
  refine ⟨i₁, j₁, g1, g2, g3, g4, fun hH => ?_⟩
  have hS : {d | d ≤ m ∧ k ≤ (-(prodCoeff (fun p => iotaInfField (PowerSeries.coeff p (unitU m L jtSeries)))
      (fun p => iotaInfField (PowerSeries.coeff p (unitU m L' jtSeries))) d).order).toNat} =
      {d | d ≤ m ∧ k ≤ (-(prodCoeff (fun p => iotaInfField (PowerSeries.coeff p (unitU m L₃ jtSeries)))
      (fun p => iotaInfField (PowerSeries.coeff p (unitU m L₄ jtSeries))) d).order).toNat} := by
    ext d
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hd, hk⟩; exact ⟨hd, by rwa [← hG d hd]⟩
    · rintro ⟨hd, hk⟩; exact ⟨hd, by rwa [hG d hd]⟩
  have a2 := g5 hH
  have hmem := a2.1
  rw [← hS] at hmem
  obtain ⟨-, hkord⟩ := hmem
  have hmono : ∀ {r : ℕ} {y : ℕ → ℕ}, (∀ i j, i < j → j ≤ r → y i < y j) →
      ∀ i j, i ≤ j → j ≤ r → y i ≤ y j := fun hy i j hij hj => by
    rcases hij.lt_or_eq with h | h
    · exact (hy i j h hj).le
    · rw [h]
  have hxm1 := hmono hxm
  have hxm1' := hmono hxm'
  have hsplit : ∃ i j, i + j = k ∧ i ≤ q ∧ j ≤ q' ∧ x i + x' j ≤ x₃ i₁ + x₄ j₁ := by
    by_contra hno
    have := order_lt_of_no_split hxm1 hx0 hxm1' hx0' _ _ m hUB hUB' hH hno
    omega
  obtain ⟨i', j', hij', hi', hj', hle'⟩ := hsplit
  have hkq : k ≤ q + q' := by omega
  obtain ⟨i₀, j₀, h1, h2, h3, h4, h5⟩ :=
    firstDegree_isLeast hxm hx0 hxm' hx0' _ _ m hUB hUB' hUE hUE' hkq
  have hD1 : x i₀ + x' j₀ ≤ x₃ i₁ + x₄ j₁ := le_trans (h4 i' j' hij' hi' hj') hle'
  have a1 := h5 (by omega)
  rw [hS] at a1
  exact ⟨hkq, i₀, j₀, h1, h2, h3, a1.unique a2, h4⟩

end FirstDegree

section Mate

variable {m : ℕ} {CF IF CH IH : Finset (Fin (m + 1))}

open Classical in
/-- **`lem:private-count`: the first private counts of the mate equal those of the source.**  Let
`LF`, `LH` be padded inverses of `M_H` with the same terminal Schur complement, cut at the window ends
`0, w + 1` and `w + 1, P = w + 1 + L + 1` in the four readings, with the increasing pairings `eF`, `eH`
(the second reading is the turned board with `turnPair`), and the unit color.  If the source
lists satisfy the split bound `hsrcAll` of `lem:private-count` (`chart_split_bound`) with `n` starts
in each first private window, then the first private window of each reading of the mate has exactly
`n` starts. -/
theorem mate_private_counts_unit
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
    {w L : ℕ} (hPm : w + 1 + L + 1 + w ≤ m)
    (hwm : w + 1 + L + 1 ≤ m + 1)
    (cF1 : IsCut LF (w + 1)) (cFP : IsCut LF (w + 1 + L + 1))
    (cF1' : IsCut (antiT LF) (w + 1)) (cFP' : IsCut (antiT LF) (w + 1 + L + 1))
    (cH1 : IsCut LH (w + 1)) (cHP : IsCut LH (w + 1 + L + 1))
    (cH1' : IsCut (antiT LH) (w + 1)) (cHP' : IsCut (antiT LH) (w + 1 + L + 1))
    (hsrcAll : ∀ {qf qf' : ℕ} {x x' : ℕ → ℕ}, Enum (startsColor eF 1) qf x →
      Enum (startsColor (turnPair eF) 1) qf' x' → x 0 = 0 → x' 0 = 0 →
      ∃ rp rn n : ℕ, rp = ((startsColor eF 1).filter fun t => t < w + 1).card ∧
        rn = ((startsColor (turnPair eF) 1).filter fun t => t < w + 1).card ∧
        n = ((startsColor eF 1).filter fun t => w + 1 ≤ t ∧ t < w + 1 + L + 1).card ∧
        n = ((startsColor (turnPair eF) 1).filter fun t => w + 1 ≤ t ∧ t < w + 1 + L + 1).card ∧
        ∀ i j, i + j = rp + rn + n + 1 → i ≤ qf → j ≤ qf' →
          w + 1 + L + 1 + w - 0 ≤ x i + x' j) :
    ∃ n : ℕ, n = ((startsColor eF 1).filter fun t => w + 1 ≤ t ∧ t < w + 1 + L + 1).card ∧
      ((startsColor eH 1).filter fun t => w + 1 ≤ t ∧ t < w + 1 + L + 1).card = n ∧
        ((startsColor (turnPair eH) 1).filter fun t => w + 1 ≤ t ∧ t < w + 1 + L + 1).card = n := by
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have heFT := turnPair_mono eF heF
  have hwFT := turnPair_weak eF hwF
  have heHT := turnPair_mono eH heH
  have hwHT := turnPair_weak eH hwH
  have hH0 : PowerSeries.constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hcomm := common_G hF hH hlastF hlastH hH0 hχ (exists_letter_derivation m)
  have hG : ∀ d, d ≤ m →
      prodCoeff (fun p => iotaInfField (PowerSeries.coeff p (unitU m LF jtSeries)))
        (fun p => iotaInfField (PowerSeries.coeff p (unitU m (antiT LF) jtSeries))) d =
      prodCoeff (fun p => iotaInfField (PowerSeries.coeff p (unitU m LH jtSeries)))
        (fun p => iotaInfField (PowerSeries.coeff p (unitU m (antiT LH) jtSeries))) d := fun d hd => by
    rw [prodCoeff_gOf, prodCoeff_gOf, hcomm d hd]
  obtain ⟨q, q', q₃, q₄, x, x', x₃, x₄, hEx, hEx', hEx₃, hEx₄, hx0, hx0', hx03, hx04, hfd⟩ :=
    first_degree_enum_mate_unit heF hwF h0F heFT hwFT h0F' heH hwH h0H heHT hwHT h0H' hF hF' hH hH' hG
  obtain ⟨rp, rn, n, hrp, hrn, hn, hn', hsrc⟩ := hsrcAll hEx hEx' hx0 hx0'
  refine ⟨n, hn, ?_⟩
  -- balanced cuts
  have bF1 := balanced_of_isCut heF hwF hF cF1
  have bFP := balanced_of_isCut heF hwF hF cFP
  have bF1' := balanced_of_isCut heFT hwFT hF' cF1'
  have bFP' := balanced_of_isCut heFT hwFT hF' cFP'
  have bH1 := balanced_of_isCut heH hwH hH cH1
  have bHP := balanced_of_isCut heH hwH hH cHP
  have bH1' := balanced_of_isCut heHT hwHT hH' cH1'
  have bHP' := balanced_of_isCut heHT hwHT hH' cHP'
  have b0 : ∀ {C' I' : Finset (Fin (m + 1))} (e' : C' ≃ I') (c : C'), ((c : Fin (m + 1)) : ℕ) < 0 →
      ((e' c : Fin (m + 1)) : ℕ) < 0 := fun e' c hc => by omega
  have cut0 : ∀ (L' : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField), IsCut L' 0 :=
    fun L' k l hk _ => absurd hk (Nat.not_lt_zero _)
  -- the initial heads: the total number of starts is common
  have key0 := window_unit_count_common (a := 0) (w := w) hF hH h0F h0H hlastF hlastH hχ (by omega)
    (cut0 _) (by simpa using cF1) (cut0 _) (by simpa using cF1') (cut0 _) (by simpa using cH1)
    (cut0 _) (by simpa using cH1') eF heF hwF (turnPair eF) heFT hwFT eH heH hwH (turnPair eH)
    heHT hwHT
  rw [card_winColorBlocks_eq eF (b0 eF) 1, card_winColorBlocks_eq (turnPair eF) (b0 _) 1,
    card_winColorBlocks_eq eH (b0 eH) 1, card_winColorBlocks_eq (turnPair eH) (b0 _) 1] at key0
  have hfilt : ∀ (S : Finset ℕ), (S.filter fun t => 0 ≤ t ∧ t < 0 + (w + 1)) =
      S.filter fun t => t < w + 1 := fun S => by
    ext t; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, by omega, by omega⟩
  simp only [hfilt] at key0
  -- the first private windows: the total number of starts is common
  have key1 := window_unit_count_common (a := w + 1) (w := L) hF hH h0F h0H hlastF hlastH hχ
    (by omega) cF1 (by simpa [add_assoc] using cFP) cF1' (by simpa [add_assoc] using cFP') cH1
    (by simpa [add_assoc] using cHP) cH1' (by simpa [add_assoc] using cHP') eF heF hwF (turnPair eF)
    heFT hwFT eH heH hwH (turnPair eH) heHT hwHT
  rw [card_winColorBlocks_eq eF bF1 1, card_winColorBlocks_eq (turnPair eF) bF1' 1,
    card_winColorBlocks_eq eH bH1 1, card_winColorBlocks_eq (turnPair eH) bH1' 1] at key1
  have hwin' : ∀ (S : Finset ℕ), (S.filter fun t => w + 1 ≤ t ∧ t < w + 1 + (L + 1)) =
      S.filter fun t => w + 1 ≤ t ∧ t < w + 1 + L + 1 := fun S => by
    ext t; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
  simp only [hwin'] at key1
  -- no excess on the reading `+`
  have hplus : ((startsColor eH 1).filter fun t => w + 1 ≤ t ∧ t < w + 1 + L + 1).card ≤ n := by
    by_contra hex
    exact private_count_no_excess (p := w + 1 + L + 1) (hfd := hfd) hsrc hPm
      (by omega) hEx₃ hEx₄ hx04
      (fun u hu hlt => startUnit_add_lt heH hwH hu bHP hlt)
      (fun u hu hlt => by
        have := startUnit_add_lt heHT hwHT hu bH1' hlt; exact this)
      (by rw [hrp, hrn]; omega) (by omega)
  -- no excess on the reading `-`
  have hminus : ((startsColor (turnPair eH) 1).filter
      fun t => w + 1 ≤ t ∧ t < w + 1 + L + 1).card ≤ n := by
    by_contra hex
    have hsrc' : ∀ i j, i + j = rn + rp + n + 1 → i ≤ q' → j ≤ q →
        w + 1 + L + 1 + w - 0 ≤ x' i + x j := fun i j hij hi hj => by
      have := hsrc j i (by omega) hj hi; omega
    exact private_count_no_excess (p := w + 1 + L + 1) (hfd := hfd_swap hfd) hsrc' hPm (by omega) hEx₄ hEx₃ hx03
      (fun u hu hlt => startUnit_add_lt heHT hwHT hu bHP' hlt)
      (fun u hu hlt => startUnit_add_lt heH hwH hu bH1 hlt)
      (by rw [hrp, hrn]; omega) (by omega)
  omega

end Mate

section Chart


open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries

/-- **`lem:private-count` for the isolated units.**  For a proper legal chart with ribbon outer and a
Schur-equal connected mate, the first private window of each reading of the mate has as many units as
the first private window of the source (the individual first counts of the color of span zero). -/
theorem chart_private_count_unit {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hw2 : χ.ω.width + 2 ≤ p)
    (e : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (he : ∀ c d : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < ((e d : Fin (Prof.span PF + 1)) : ℕ))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((e c : Fin (Prof.span PF + 1)) : ℕ)) :
    ∃ hm : Prof.span PH = Prof.span PF, ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      (0 : Fin (Prof.span PF + 1)) ∉ CH ∧ Fin.last (Prof.span PF) ∉ IH ∧
      coeff (Prof.span PF) (valueV (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
        coeff (Prof.span PF) (valueV (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ∧
      ∀ (eH : CH ≃ IH)
        (heH : ∀ c d : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((eH c : Fin (Prof.span PF + 1)) : ℕ) < ((eH d : Fin (Prof.span PF + 1)) : ℕ))
        (hwH : ∀ c : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eH c : Fin (Prof.span PF + 1)) : ℕ)),
      ∃ n : ℕ, n = ((startsColor e 1).filter fun t => χ.ω.width + 1 ≤ t ∧ t < p).card ∧
        ((startsColor eH 1).filter fun t => χ.ω.width + 1 ≤ t ∧ t < p).card = n ∧
          ((startsColor (turnPair eH) 1).filter fun t => χ.ω.width + 1 ≤ t ∧ t < p).card = n := by
  have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
    span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
  have hm : Prof.span PH = Prof.span PF := by
    have h1 := Prof.span_cells (P := PF)
    have h2 := Prof.span_cells (P := PH)
    unfold Prof.span
    omega
  have hpos : 0 < SkewGluing.span PF.cells := by
    have := PF.isConnectedSkew_cells
    have h := span_eq_of_isConnectedSkew this
    have h2 := minContent_le (maxContent_mem this.2.1)
    omega
  set Lp : ℕ+ := ⟨SkewGluing.span PF.cells, hpos⟩ with hLdef
  obtain ⟨CH, IH, hH, h0H, hlH, hχH⟩ := board_of_profile PH Lp hsp (Prof.span PF) hm
  have hχF := chi_eq_schur_div_pderiv PF Lp rfl
  have hχ' : coeff (Prof.span PF) (valueV (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      coeff (Prof.span PF) (valueV (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) := by
    rw [hχF, hχH, hS]
  refine ⟨hm, CH, IH, hH, h0H, hlH, hχ', fun eH heH hwH => ?_⟩
  obtain ⟨hmJ, -⟩ := chart_cuts_of_pairing hχ hF hD PF PH v hFeq hS (by omega) e he hweak
  obtain ⟨hm0, c0F, c0H⟩ := chart_head_cuts hχ hF hD PF PH v hFeq hS (i := 0) (by
    obtain ⟨-, -, hM, -, -⟩ := hχ.span_data hF; omega)
  obtain ⟨hm1, c1F, c1H⟩ := chart_head_cuts hχ hF hD PF PH v hFeq hS (i := 1) (by
    obtain ⟨-, -, hM, -, -⟩ := hχ.span_data hF; omega)
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  obtain ⟨k, hk⟩ : ∃ k, span χ.D = k + 1 := ⟨span χ.D - 1, by omega⟩
  have hkk : span χ.D - 1 = k := by omega
  have hkp0 : 0 < k * p := Nat.mul_pos (by omega) (by omega)
  rw [hkk] at hmJ
  have hsrcAll : ∀ {qf qf' : ℕ} {x x' : ℕ → ℕ}, Enum (startsColor e 1) qf x →
      Enum (startsColor (turnPair e) 1) qf' x' → x 0 = 0 → x' 0 = 0 →
      ∃ rp rn n : ℕ, rp = ((startsColor e 1).filter fun t => t < χ.ω.width + 1).card ∧
        rn = ((startsColor (turnPair e) 1).filter fun t => t < χ.ω.width + 1).card ∧
        n = ((startsColor e 1).filter fun t => χ.ω.width + 1 ≤ t ∧ t < p).card ∧
        n = ((startsColor (turnPair e) 1).filter fun t => χ.ω.width + 1 ≤ t ∧ t < p).card ∧
        ∀ i j, i + j = rp + rn + n + 1 → i ≤ qf → j ≤ qf' →
          p + χ.ω.width - 0 ≤ x i + x' j :=
    fun hx hx' hx0 hx0' => chart_split_bound_unit hχ hF hD PF PH v hFeq hS hw2 e he hweak
      hx hx' hx0 hx0'
  obtain ⟨L, rfl⟩ : ∃ L, p = χ.ω.width + 1 + L + 1 := ⟨p - χ.ω.width - 2, by omega⟩
  have hkP : χ.ω.width + 1 + L + 1 ≤ k * (χ.ω.width + 1 + L + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have := mate_private_counts_unit (Prof.isPaddedInverse_properPaddedInverse PF) hH
    (Prof.properPadded_zero_notMem PF) h0H (Prof.properPadded_last_notMem PF) hlH hχ' e eH he hweak
    heH hwH (w := χ.ω.width) (L := L) (by omega) (by omega)
    (by simpa using c0F.2.1) (by simpa using c1F.1) (by simpa using c0F.2.2.2) (by simpa using c1F.2.2.1)
    (by simpa using c0H.2.1) (by simpa using c1H.1) (by simpa using c0H.2.2.2) (by simpa using c1H.2.2.1)
    hsrcAll
  exact this

end Chart

end SkewRestorationClock.Ribbon.Homog
