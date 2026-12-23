/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/MateCount.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.WindowStarts
import SkewRestorationClock.Ribbon.BoardThreshold
import SkewRestorationClock.Ribbon.Paired
import SkewRestorationClock.Ribbon.MateExcess
import SkewRestorationClock.Ribbon.FirstDegreeMate
import SkewRestorationClock.Ribbon.WindowLink
import SkewRestorationClock.Ribbon.Letters
import SkewRestorationClock.Ribbon.BoardsEqual
import SkewRestorationClock.Ribbon.ColorSpan
import SkewRestorationClock.Ribbon.BoardTurn

/-!
# The first degrees of source and mate in terms of the start lists

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:threshold`, `lem:private-count`): `first_degree_enum` is
`first_degree_common` with the increasing lists of the four boards identified with the starts of the
color (`Enum (startsColor e s) q x`), the form in which the list estimates of `lem:private-count` are
applied.  `hG_of_common` gives its hypothesis `hG` from the common `G` of `common_G`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators PowerSeries

section Product

variable {m : ℕ}

/-- The pole-expanded product of the two readings is the expansion of `G = U^* U`. -/
theorem prodCoeff_gOf (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (ι : LambdaField →+* LaurentSeries KK) (d : ℕ) :
    prodCoeff (fun p => ι (coeff p (unitU m L jtSeries)))
        (fun p => ι (coeff p (unitU m (antiT L) jtSeries))) d =
      ι (coeff d (gOf m jtSeries L)) := by
  unfold prodCoeff gOf
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [map_mul, mul_comm]

end Product

section FirstDegree

variable {m : ℕ} {C I C' I' C₃ I₃ C₄ I₄ : Finset (Fin (m + 1))} {e : C ≃ I} {e' : C' ≃ I'}
  {e₃ : C₃ ≃ I₃} {e₄ : C₄ ≃ I₄}

open Classical in
/-- **`first_degree_common` with the lists identified with the starts.** -/
theorem first_degree_enum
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
    (hL₄ : IsPaddedInverse (mulMat m jtSeries) L₄ C₄ I₄) {b : ℕ+} {s a₀ R₀ : Lambda}
    (hs : LinForm b s a₀ R₀) (hirr : Irreducible s) (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b (expPoint a₀ R₀) p)
    (hG : ∀ d, d ≤ m →
      prodCoeff (fun p => ι (coeff p (unitU m L jtSeries)))
        (fun p => ι (coeff p (unitU m L' jtSeries))) d =
      prodCoeff (fun p => ι (coeff p (unitU m L₃ jtSeries)))
        (fun p => ι (coeff p (unitU m L₄ jtSeries))) d) :
    ∃ (q q' q₃ q₄ : ℕ) (x x' x₃ x₄ : ℕ → ℕ),
      Enum (startsColor e s) q x ∧ Enum (startsColor e' s) q' x' ∧
      Enum (startsColor e₃ s) q₃ x₃ ∧ Enum (startsColor e₄ s) q₄ x₄ ∧
      x 0 = 0 ∧ x' 0 = 0 ∧ x₃ 0 = 0 ∧ x₄ 0 = 0 ∧
      ∀ k, k ≤ q + q' → k ≤ q₃ + q₄ → ∃ i₀ j₀ i₁ j₁, i₀ + j₀ = k ∧ i₀ ≤ q ∧ j₀ ≤ q' ∧
        i₁ + j₁ = k ∧ i₁ ≤ q₃ ∧ j₁ ≤ q₄ ∧
        (∀ i j, i + j = k → i ≤ q → j ≤ q' → x i₀ + x' j₀ ≤ x i + x' j) ∧
        (∀ i j, i + j = k → i ≤ q₃ → j ≤ q₄ → x₃ i₁ + x₄ j₁ ≤ x₃ i + x₄ j) ∧
        (x i₀ + x' j₀ ≤ m → x₃ i₁ + x₄ j₁ ≤ m → x i₀ + x' j₀ = x₃ i₁ + x₄ j₁) := by
  obtain ⟨q, x, hx0, hxm, hEn, hUB, hUE⟩ := board_poleData_starts he hweak h0 hL hs hirr ι hι
  obtain ⟨q', x', hx0', hxm', hEn', hUB', hUE'⟩ := board_poleData_starts he' hweak' h0' hL' hs hirr ι hι
  obtain ⟨q₃, x₃, hx03, hxm₃, hEn₃, hUB₃, hUE₃⟩ :=
    board_poleData_starts he₃ hweak₃ h0₃ hL₃ hs hirr ι hι
  obtain ⟨q₄, x₄, hx04, hxm₄, hEn₄, hUB₄, hUE₄⟩ :=
    board_poleData_starts he₄ hweak₄ h0₄ hL₄ hs hirr ι hι
  refine ⟨q, q', q₃, q₄, x, x', x₃, x₄, ⟨fun i j h1 h2 h3 => hxm i j h2 h3, hEn⟩,
    ⟨fun i j h1 h2 h3 => hxm' i j h2 h3, hEn'⟩, ⟨fun i j h1 h2 h3 => hxm₃ i j h2 h3, hEn₃⟩,
    ⟨fun i j h1 h2 h3 => hxm₄ i j h2 h3, hEn₄⟩, hx0, hx0', hx03, hx04, fun k hk hk' => ?_⟩
  obtain ⟨i₀, j₀, h1, h2, h3, h4, h5⟩ := firstDegree_isLeast hxm hx0 hxm' hx0' _ _ m hUB hUB' hUE hUE' hk
  obtain ⟨i₁, j₁, g1, g2, g3, g4, g5⟩ :=
    firstDegree_isLeast hxm₃ hx03 hxm₄ hx04 _ _ m hUB₃ hUB₄ hUE₃ hUE₄ hk'
  refine ⟨i₀, j₀, i₁, j₁, h1, h2, h3, g1, g2, g3, h4, g4, fun hF hH => ?_⟩
  have hS : {d | d ≤ m ∧ k ≤ (-(prodCoeff (fun p => ι (coeff p (unitU m L jtSeries)))
      (fun p => ι (coeff p (unitU m L' jtSeries))) d).order).toNat} =
      {d | d ≤ m ∧ k ≤ (-(prodCoeff (fun p => ι (coeff p (unitU m L₃ jtSeries)))
      (fun p => ι (coeff p (unitU m L₄ jtSeries))) d).order).toNat} := by
    ext d
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hd, hk⟩; exact ⟨hd, by rwa [← hG d hd]⟩
    · rintro ⟨hd, hk⟩; exact ⟨hd, by rwa [hG d hd]⟩
  have a1 := h5 hF
  have a2 := g5 hH
  rw [hS] at a1
  exact a1.unique a2

end FirstDegree

section Mate

variable {m : ℕ} {CF IF CH IH : Finset (Fin (m + 1))}

open Classical in
/-- **`lem:private-count`: the first private counts of the mate equal those of the source.**  Let
`LF`, `LH` be padded inverses of `M_H` with the same terminal Schur complement, cut at the window ends
`0, w + 1` and `w + 1, P = w + 1 + L + 1` in the four readings, with the increasing pairings `eF`, `eH`
(the second reading is the turned board with `turnPair`), and a color `s` of span `σ`.  If the source
lists satisfy the split bound `hsrcAll` of `lem:private-count` (`chart_split_bound`) with `n` starts
in each first private window, then the first private window of each reading of the mate has exactly
`n` starts. -/
theorem mate_private_counts
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (eF : CF ≃ IF) (eH : CH ≃ IH)
    (heF : ∀ c d : CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (heH : ∀ c d : CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH c : Fin (m + 1)) : ℕ) < ((eH d : Fin (m + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (m + 1)) : ℕ) ≤ ((eH c : Fin (m + 1)) : ℕ))
    {w L σ : ℕ} (hPm : w + 1 + L + 1 + w ≤ m)
    (hwm : w + 1 + L + 1 ≤ m + 1)
    (cF1 : IsCut LF (w + 1)) (cFP : IsCut LF (w + 1 + L + 1))
    (cF1' : IsCut (antiT LF) (w + 1)) (cFP' : IsCut (antiT LF) (w + 1 + L + 1))
    (cH1 : IsCut LH (w + 1)) (cHP : IsCut LH (w + 1 + L + 1))
    (cH1' : IsCut (antiT LH) (w + 1)) (cHP' : IsCut (antiT LH) (w + 1 + L + 1))
    {b : ℕ+} {s a₀ R₀ : Lambda} (hs : LinForm b s a₀ R₀) (hirr : Irreducible s)
    (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b (expPoint a₀ R₀) p)
    (hCS : ColorSpan s σ)
    (hsrcAll : ∀ {qf qf' : ℕ} {x x' : ℕ → ℕ}, Enum (startsColor eF s) qf x →
      Enum (startsColor (turnPair eF) s) qf' x' → x 0 = 0 → x' 0 = 0 →
      ∃ rp rn n : ℕ, rp = ((startsColor eF s).filter fun t => t < w + 1).card ∧
        rn = ((startsColor (turnPair eF) s).filter fun t => t < w + 1).card ∧
        n = ((startsColor eF s).filter fun t => w + 1 ≤ t ∧ t < w + 1 + L + 1).card ∧
        n = ((startsColor (turnPair eF) s).filter fun t => w + 1 ≤ t ∧ t < w + 1 + L + 1).card ∧
        ∀ i j, i + j = rp + rn + n + 1 → i ≤ qf → j ≤ qf' →
          w + 1 + L + 1 + w - σ ≤ x i + x' j) :
    ∃ n : ℕ, n = ((startsColor eF s).filter fun t => w + 1 ≤ t ∧ t < w + 1 + L + 1).card ∧
      ((startsColor eH s).filter fun t => w + 1 ≤ t ∧ t < w + 1 + L + 1).card = n ∧
        ((startsColor (turnPair eH) s).filter fun t => w + 1 ≤ t ∧ t < w + 1 + L + 1).card = n := by
  have hs0 : Prime s := hirr.prime
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have heFT := turnPair_mono eF heF
  have hwFT := turnPair_weak eF hwF
  have heHT := turnPair_mono eH heH
  have hwHT := turnPair_weak eH hwH
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hcomm := common_G hF hH hlastF hlastH hH0 hχ (exists_letter_derivation m)
  have hG : ∀ d, d ≤ m →
      prodCoeff (fun p => ι (coeff p (unitU m LF jtSeries)))
        (fun p => ι (coeff p (unitU m (antiT LF) jtSeries))) d =
      prodCoeff (fun p => ι (coeff p (unitU m LH jtSeries)))
        (fun p => ι (coeff p (unitU m (antiT LH) jtSeries))) d := fun d hd => by
    rw [prodCoeff_gOf, prodCoeff_gOf, hcomm d hd]
  obtain ⟨q, q', q₃, q₄, x, x', x₃, x₄, hEx, hEx', hEx₃, hEx₄, hx0, hx0', hx03, hx04, hfd⟩ :=
    first_degree_enum_mate heF hwF h0F heFT hwFT h0F' heH hwH h0H heHT hwHT h0H' hF hF' hH hH' hs hirr ι hι hG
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
  have key0 := window_color_count_common (a := 0) (w := w) hF hH h0F h0H hlastF hlastH hχ (by omega)
    (cut0 _) (by simpa using cF1) (cut0 _) (by simpa using cF1') (cut0 _) (by simpa using cH1)
    (cut0 _) (by simpa using cH1') eF heF hwF (turnPair eF) heFT hwFT eH heH hwH (turnPair eH)
    heHT hwHT hs0
  rw [card_winColorBlocks_eq eF (b0 eF) s, card_winColorBlocks_eq (turnPair eF) (b0 _) s,
    card_winColorBlocks_eq eH (b0 eH) s, card_winColorBlocks_eq (turnPair eH) (b0 _) s] at key0
  have hfilt : ∀ (S : Finset ℕ), (S.filter fun t => 0 ≤ t ∧ t < 0 + (w + 1)) =
      S.filter fun t => t < w + 1 := fun S => by
    ext t; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, by omega, by omega⟩
  simp only [hfilt] at key0
  -- the first private windows: the total number of starts is common
  have key1 := window_color_count_common (a := w + 1) (w := L) hF hH h0F h0H hlastF hlastH hχ
    (by omega) cF1 (by simpa [add_assoc] using cFP) cF1' (by simpa [add_assoc] using cFP') cH1
    (by simpa [add_assoc] using cHP) cH1' (by simpa [add_assoc] using cHP') eF heF hwF (turnPair eF)
    heFT hwFT eH heH hwH (turnPair eH) heHT hwHT hs0
  rw [card_winColorBlocks_eq eF bF1 s, card_winColorBlocks_eq (turnPair eF) bF1' s,
    card_winColorBlocks_eq eH bH1 s, card_winColorBlocks_eq (turnPair eH) bH1' s] at key1
  have hwin' : ∀ (S : Finset ℕ), (S.filter fun t => w + 1 ≤ t ∧ t < w + 1 + (L + 1)) =
      S.filter fun t => w + 1 ≤ t ∧ t < w + 1 + L + 1 := fun S => by
    ext t; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
  simp only [hwin'] at key1
  -- no excess on the reading `+`
  have hplus : ((startsColor eH s).filter fun t => w + 1 ≤ t ∧ t < w + 1 + L + 1).card ≤ n := by
    by_contra hex
    exact private_count_no_excess (p := w + 1 + L + 1) (hfd := hfd) hsrc hPm
      (by omega) hEx₃ hEx₄ hx04
      (fun u hu hlt => start_add_lt_of_cut heH hwH hs0 hCS hu bHP hlt)
      (fun u hu hlt => by
        have := start_add_lt_of_cut heHT hwHT hs0 hCS hu bH1' hlt; exact this)
      (by rw [hrp, hrn]; omega) (by omega)
  -- no excess on the reading `-`
  have hminus : ((startsColor (turnPair eH) s).filter
      fun t => w + 1 ≤ t ∧ t < w + 1 + L + 1).card ≤ n := by
    by_contra hex
    have hsrc' : ∀ i j, i + j = rn + rp + n + 1 → i ≤ q' → j ≤ q →
        w + 1 + L + 1 + w - σ ≤ x' i + x j := fun i j hij hi hj => by
      have := hsrc j i (by omega) hj hi; omega
    exact private_count_no_excess (p := w + 1 + L + 1) (hfd := hfd_swap hfd) hsrc' hPm (by omega) hEx₄ hEx₃ hx03
      (fun u hu hlt => start_add_lt_of_cut heHT hwHT hs0 hCS hu bHP' hlt)
      (fun u hu hlt => start_add_lt_of_cut heH hwH hs0 hCS hu bH1 hlt)
      (by rw [hrp, hrn]; omega) (by omega)
  omega

end Mate

end SkewRestorationClock.Ribbon
