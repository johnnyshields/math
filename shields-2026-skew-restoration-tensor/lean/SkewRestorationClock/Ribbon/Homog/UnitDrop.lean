/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/Homog/UnitDrop.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Ribbon.TerminalCopy
import SkewRestorationClock.Ribbon.Homog.UnitMiddle

/-!
# The initial and terminal counts of the units, and the terminal copy

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "The paired source heads have one terminal occurrence on `[c, w]`
... The total count drops by one" and "The terminal copy at `c` disappears by `M`, so every change is
nonpositive ... each internal plus head therefore retains the terminal copy", for the isolated units
(`startsColor e 1`, span `0`, `c = w`).

`first_degree_enum_unit`, `mate_total_drop_unit`, `terminal_start_iff_unit`,
`terminal_copy_lost_unit`, `terminal_copy_retained_unit` and `terminalCopy_of_internal_unit` are the
statements of `first_degree_enum`, `mate_total_drop`, `terminal_start_iff`, `terminal_copy_lost`,
`terminal_copy_retained` and `terminalCopy_of_internal` for the unit color, with the pole data of
the units (`board_poleData_starts_unit`) in place of the pole data of a prime.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon.Homog

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries

section Drop

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

/-- A unit lies inside the board. -/
theorem start_add_le_unit
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {a : ℕ}
    (ha : a ∈ startsColor e 1) : a + 0 ≤ m := by
  obtain ⟨c, hc, -⟩ := (mem_startsUnit he hweak a).mp ha
  have := c.1.2
  omega

end Drop

section FirstDegree

variable {m : ℕ} {C I C' I' C₃ I₃ C₄ I₄ : Finset (Fin (m + 1))} {e : C ≃ I} {e' : C' ≃ I'}
  {e₃ : C₃ ≃ I₃} {e₄ : C₄ ≃ I₄}

open Classical in
/-- **`first_degree_common` with the lists identified with the starts.** -/
theorem first_degree_enum_unit
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (hc0 : 0 ∉ C)
    (he' : ∀ c d : C', ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e' c : Fin (m + 1)) : ℕ) < ((e' d : Fin (m + 1)) : ℕ))
    (hweak' : ∀ c : C', ((c : Fin (m + 1)) : ℕ) ≤ ((e' c : Fin (m + 1)) : ℕ)) (hc0' : 0 ∉ C')
    (he₃ : ∀ c d : C₃, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e₃ c : Fin (m + 1)) : ℕ) < ((e₃ d : Fin (m + 1)) : ℕ))
    (hweak₃ : ∀ c : C₃, ((c : Fin (m + 1)) : ℕ) ≤ ((e₃ c : Fin (m + 1)) : ℕ)) (hc0₃ : 0 ∉ C₃)
    (he₄ : ∀ c d : C₄, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e₄ c : Fin (m + 1)) : ℕ) < ((e₄ d : Fin (m + 1)) : ℕ))
    (hweak₄ : ∀ c : C₄, ((c : Fin (m + 1)) : ℕ) ≤ ((e₄ c : Fin (m + 1)) : ℕ)) (hc0₄ : 0 ∉ C₄)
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
      ∀ k, k ≤ q + q' → k ≤ q₃ + q₄ → ∃ i₀ j₀ i₁ j₁, i₀ + j₀ = k ∧ i₀ ≤ q ∧ j₀ ≤ q' ∧
        i₁ + j₁ = k ∧ i₁ ≤ q₃ ∧ j₁ ≤ q₄ ∧
        (∀ i j, i + j = k → i ≤ q → j ≤ q' → x i₀ + x' j₀ ≤ x i + x' j) ∧
        (∀ i j, i + j = k → i ≤ q₃ → j ≤ q₄ → x₃ i₁ + x₄ j₁ ≤ x₃ i + x₄ j) ∧
        (x i₀ + x' j₀ ≤ m → x₃ i₁ + x₄ j₁ ≤ m → x i₀ + x' j₀ = x₃ i₁ + x₄ j₁) := by
  obtain ⟨q, x, hx0, hxm, hEn, hUB, hUE⟩ := board_poleData_starts_unit he hweak hc0 hL
  obtain ⟨q', x', hx0', hxm', hEn', hUB', hUE'⟩ := board_poleData_starts_unit he' hweak' hc0' hL'
  obtain ⟨q₃, x₃, hx03, hxm₃, hEn₃, hUB₃, hUE₃⟩ :=
    board_poleData_starts_unit he₃ hweak₃ hc0₃ hL₃
  obtain ⟨q₄, x₄, hx04, hxm₄, hEn₄, hUB₄, hUE₄⟩ :=
    board_poleData_starts_unit he₄ hweak₄ hc0₄ hL₄
  refine ⟨q, q', q₃, q₄, x, x', x₃, x₄, ⟨fun i j h1 h2 h3 => hxm i j h2 h3, hEn⟩,
    ⟨fun i j h1 h2 h3 => hxm' i j h2 h3, hEn'⟩, ⟨fun i j h1 h2 h3 => hxm₃ i j h2 h3, hEn₃⟩,
    ⟨fun i j h1 h2 h3 => hxm₄ i j h2 h3, hEn₄⟩, hx0, hx0', hx03, hx04, fun k hk hk' => ?_⟩
  obtain ⟨i₀, j₀, h1, h2, h3, h4, h5⟩ := firstDegree_isLeast hxm hx0 hxm' hx0' _ _ m hUB hUB' hUE hUE' hk
  obtain ⟨i₁, j₁, g1, g2, g3, g4, g5⟩ :=
    firstDegree_isLeast hxm₃ hx03 hxm₄ hx04 _ _ m hUB₃ hUB₄ hUE₃ hUE₄ hk'
  refine ⟨i₀, j₀, i₁, j₁, h1, h2, h3, g1, g2, g3, h4, g4, fun hF hH => ?_⟩
  have hS : {d | d ≤ m ∧ k ≤ (-(prodCoeff (fun p => iotaInfField (PowerSeries.coeff p (unitU m L jtSeries)))
      (fun p => iotaInfField (PowerSeries.coeff p (unitU m L' jtSeries))) d).order).toNat} =
      {d | d ≤ m ∧ k ≤ (-(prodCoeff (fun p => iotaInfField (PowerSeries.coeff p (unitU m L₃ jtSeries)))
      (fun p => iotaInfField (PowerSeries.coeff p (unitU m L₄ jtSeries))) d).order).toNat} := by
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

section Drop2

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

open Classical in
/-- **The starts of the turned initial head are the reflected starts of the terminal head.** -/
theorem card_turn_head_unit
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))  {w : ℕ} (hwm : w ≤ m)
    (hcut : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < m - w → ((e c : Fin (m + 1)) : ℕ) < m - w) :
    ((startsColor (turnPair e) 1).filter fun t => t < w + 1).card =
      ((startsColor e 1).filter fun t => m - w ≤ t).card := by
  have hT := turn_cut e (D := m - w) (k := w + 1) (by omega) hcut
  refine Finset.card_bij (fun a' _ => m - 0 - a') (fun a' ha' => ?_) (fun a' ha' b' hb' h => ?_)
    (fun a ha2 => ?_)
  · simp only [Finset.mem_filter] at ha' ⊢
    have hend := startUnit_add_lt (turnPair_mono e he) (turnPair_weak e hweak) ha'.1 hT
      ha'.2
    have := (startsUnit_turn_iff he hweak a').mp ha'.1
    obtain ⟨a, ha, hle, rfl⟩ := this
    exact ⟨by rwa [show m - 0 - (m - 0 - a) = a by omega], by omega⟩
  · simp only [Finset.mem_filter] at ha' hb'
    have h1 := startUnit_add_lt (turnPair_mono e he) (turnPair_weak e hweak) ha'.1 hT ha'.2
    have h2 := startUnit_add_lt (turnPair_mono e he) (turnPair_weak e hweak) hb'.1 hT hb'.2
    omega
  · simp only [Finset.mem_filter] at ha2
    have hle := start_add_le_unit he hweak ha2.1
    refine ⟨m - 0 - a, ?_, by omega⟩
    simp only [Finset.mem_filter]
    refine ⟨?_, by omega⟩
    rw [startsUnit_turn_iff he hweak]
    exact ⟨a, ha2.1, hle, rfl⟩


section Mate

variable {CF IF CH IH : Finset (Fin (m + 1))}

open Classical in
/-- **The total drop on the mate** (`lem:unique-end`).  `LF`, `LH` are padded inverses of `M_H` with the
same terminal Schur complement, cut at `w + 1` in the two readings of both, the board `LH` also cut at
`M p = m - w`.  If the source start lists have the shape `hsrcShape` for the color `s` of span `0`,
`c = w - 0` (the initial counts `m₀ + 1`, `m₀`, the last start `c`, the reflected list, nothing more before
`c`), the terminal occurrence `c` is a start of the plus reading of the mate and not of the minus
reading, then the initial counts of the mate are `m₀ + 1`, `m₀` and the number of starts in the terminal
head is `m₀` (`TotalDrop`). -/
theorem mate_total_drop_unit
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
    {w c M p : ℕ} (hc0 : 0 + c = w) (hmM : m = M * p + w)
    (cF1 : IsCut LF (w + 1)) (cF1' : IsCut (antiT LF) (w + 1))
    (cH1 : IsCut LH (w + 1)) (cH1' : IsCut (antiT LH) (w + 1)) (cHM : IsCut LH (M * p))
    (hsrcShape : ∀ {qf qf' : ℕ} {x x' : ℕ → ℕ}, Enum (startsColor eF 1) qf x →
      Enum (startsColor (turnPair eF) 1) qf' x' → x 0 = 0 → x' 0 = 0 →
      ∃ m₀ : ℕ, m₀ + 1 ≤ qf ∧ x (m₀ + 1) = c ∧
        (∀ j, 1 ≤ j → j ≤ m₀ → x' j + x (m₀ + 1 - j) = c) ∧
        (∀ j, m₀ < j → j ≤ qf' → c < x' j) ∧
        ((startsColor eF 1).filter fun t => t < w + 1).card = m₀ + 1 ∧
        ((startsColor (turnPair eF) 1).filter fun t => t < w + 1).card = m₀)
    (hown : c ∈ startsColor eH 1) (huniq : c ∉ startsColor (turnPair eH) 1) :
    ∃ m₀ : ℕ, ((startsColor eH 1).filter fun t => t < w + 1).card = m₀ + 1 ∧
      ((startsColor (turnPair eH) 1).filter fun t => t < w + 1).card = m₀ ∧
      TotalDrop eH 1 p M w := by
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have heFT := turnPair_mono eF heF
  have hwFT := turnPair_weak eF hwF
  have heHT := turnPair_mono eH heH
  have hwHT := turnPair_weak eH hwH
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hcomm := common_G hF hH hlastF hlastH hH0 hχ (exists_letter_derivation m)
  have hG : ∀ d, d ≤ m →
      prodCoeff (fun p => iotaInfField (PowerSeries.coeff p (unitU m LF jtSeries)))
        (fun p => iotaInfField (PowerSeries.coeff p (unitU m (antiT LF) jtSeries))) d =
      prodCoeff (fun p => iotaInfField (PowerSeries.coeff p (unitU m LH jtSeries)))
        (fun p => iotaInfField (PowerSeries.coeff p (unitU m (antiT LH) jtSeries))) d := fun d hd => by
    rw [prodCoeff_gOf, prodCoeff_gOf, hcomm d hd]
  obtain ⟨q, q', q₃, q₄, x, x', x₃, x₄, hEx, hEx', hEx₃, hEx₄, hx0, hx0', hx03, hx04, hfd⟩ :=
    first_degree_enum_unit heF hwF h0F heFT hwFT h0F' heH hwH h0H heHT hwHT h0H' hF hF' hH hH' hG
  obtain ⟨m₀, hq, hxc, hshape, hbeyond, hcF, hcF'⟩ := hsrcShape hEx hEx' hx0 hx0'
  have bF1 := balanced_of_isCut heF hwF hF cF1
  have bF1' := balanced_of_isCut heFT hwFT hF' cF1'
  have bH1 := balanced_of_isCut heH hwH hH cH1
  have bH1' := balanced_of_isCut heHT hwHT hH' cH1'
  have bHM := balanced_of_isCut heH hwH hH cHM
  have b0 : ∀ {C' I' : Finset (Fin (m + 1))} (e' : C' ≃ I') (c : C'), ((c : Fin (m + 1)) : ℕ) < 0 →
      ((e' c : Fin (m + 1)) : ℕ) < 0 := fun e' c hc => by omega
  have cut0 : ∀ (L' : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField), IsCut L' 0 :=
    fun L' k l hk _ => absurd hk (Nat.not_lt_zero _)
  have key0 := window_unit_count_common (a := 0) (w := w) hF hH h0F h0H hlastF hlastH hχ
    (by omega) (cut0 _) (by simpa using cF1) (cut0 _) (by simpa using cF1') (cut0 _)
    (by simpa using cH1) (cut0 _) (by simpa using cH1') eF heF hwF (turnPair eF) heFT hwFT eH heH hwH
    (turnPair eH) heHT hwHT
  rw [card_winColorBlocks_eq eF (b0 eF) 1, card_winColorBlocks_eq (turnPair eF) (b0 _) 1,
    card_winColorBlocks_eq eH (b0 eH) 1, card_winColorBlocks_eq (turnPair eH) (b0 _) 1] at key0
  have hfilt : ∀ (S : Finset ℕ), (S.filter fun t => 0 ≤ t ∧ t < 0 + (w + 1)) =
      S.filter fun t => t < w + 1 := fun S => by
    ext t; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, by omega, by omega⟩
  simp only [hfilt] at key0
  have hlt : ∀ (S : Finset ℕ) (u : ℕ), u ∈ S → u < w + 1 → True := fun _ _ _ _ => trivial
  have hS₃ : ∀ u ∈ startsColor eH 1, u < w + 1 → u ≤ c := fun u hu hlt => by
    have := startUnit_add_lt heH hwH hu bH1 (by omega); omega
  have hS₄ : ∀ u ∈ startsColor (turnPair eH) 1, u < w + 1 → u ≤ c := fun u hu hlt => by
    have := startUnit_add_lt heHT hwHT hu bH1' (by omega); omega
  have hcw : c < w + 1 := by omega
  have hcm : c ≤ m := by omega
  obtain ⟨hA, hB⟩ := initial_counts_of_lists (m := m) (c := c) hEx₃ hEx₄ hx03 hx04 hx0' hfd hq hxc
    hshape hbeyond hcw hcm (by omega) hS₃ hS₄ hown huniq
  refine ⟨m₀, hA, hB, ?_⟩
  -- the terminal head
  have hturn := card_turn_head_unit heH hwH (w := w) (by omega) (by
    have : m - w = M * p := by omega
    rw [this]; exact bHM)
  unfold TotalDrop
  have hset : ((startsColor eH 1).filter fun x => M * p ≤ x ∧ x < M * p + (w + 1)) =
      (startsColor eH 1).filter fun t => m - w ≤ t := by
    ext t
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      have : t < m + 1 := by
        rw [mem_startsColor] at h1
        obtain ⟨c', -, rfl⟩ := h1; exact c'.1.2
      exact ⟨h1, by omega, by omega⟩
  have hset0 : ((startsColor eH 1).filter fun x => 0 ≤ x ∧ x < 0 + (w + 1)) =
      (startsColor eH 1).filter fun t => t < w + 1 := by
    ext t; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, by omega, by omega⟩
  rw [hset, hset0, ← hturn, hA, hB]

end Mate

/-- **The terminal copy is the start at `0` of the turned board.**  With `m = M p + w`, a cut of `e` at
`M p`, and `0 + c = w`: `M p + c` is a start of the color iff `0` is a start of the turned board. -/
theorem terminal_start_iff_unit
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))  {w c M p : ℕ} (hc0 : 0 + c = w) (hmM : m = M * p + w)
    (hcut : ∀ c' : C, ((c' : Fin (m + 1)) : ℕ) < M * p → ((e c' : Fin (m + 1)) : ℕ) < M * p) :
    M * p + c ∈ startsColor e 1 ↔ 0 ∈ startsColor (turnPair e) 1 := by
  have := turn_indicator_unit he hweak (i := 0) (j := M) (p := p) (w := w) (l := 0)
    (by omega) (by simpa using hcut) (by omega)
  simp only [zero_mul, zero_add, Nat.zero_le, true_and] at this
  rw [this, show w - 0 = c by omega]


/-- **The terminal copy is lost.** -/
theorem terminal_copy_lost_unit
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))  {w c M p : ℕ} (hc0 : 0 + c = w) (hmM : m = M * p + w)
    (hcut : ∀ c' : C, ((c' : Fin (m + 1)) : ℕ) < M * p → ((e c' : Fin (m + 1)) : ℕ) < M * p)
    (hlast : Fin.last m ∉ I) : M * p + c ∉ startsColor e 1 := fun h =>
  zero_notMem_startsColor_turn 1 hlast ((terminal_start_iff_unit he hweak hc0 hmM hcut).mp h)

/-- **The terminal copy is retained on the internal heads.**  `hzero`: no internal head has a start of
the color at its local position `0` in the plus reading; `hcompl`: a head with no start at its local
position `0` in the plus reading has one in the opposite reading. -/
theorem terminal_copy_retained_unit
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))  {w c M p : ℕ} (hc0 : 0 + c = w) (hmM : m = M * p + w)
    (hcut : ∀ i, i < M → ∀ c' : C, ((c' : Fin (m + 1)) : ℕ) < i * p →
      ((e c' : Fin (m + 1)) : ℕ) < i * p)
    (hzero : ∀ i, 1 ≤ i → i < M → i * p ∉ startsColor e 1)
    (hcompl : ∀ i, 1 ≤ i → i < M → i * p ∉ startsColor e 1 → i * p ∈ startsColor (turnPair e) 1) :
    ∀ i, 1 ≤ i → i < M → i * p + c ∈ startsColor e 1 := by
  intro i hi1 hiM
  have h1 := hcompl (M - i) (by omega) (by omega) (hzero (M - i) (by omega) (by omega))
  have := turn_indicator_unit he hweak (i := M - i) (j := i) (p := p) (w := w) (l := 0)
    (by
      have : (M - i) * p + i * p = M * p := by rw [← add_mul]; congr 1; omega
      omega) (hcut i hiM) (by omega)
  rw [add_zero] at this
  have h2 := (this.mp h1).2
  rwa [show w - 0 = c by omega] at h2

/-- **`TerminalCopy` from the initial copy and the internal-head facts.** -/
theorem terminalCopy_of_internal_unit
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))  {w c M p : ℕ} (hc0 : 0 + c = w) (hmM : m = M * p + w)
    (hcut : ∀ i, i ≤ M → ∀ c' : C, ((c' : Fin (m + 1)) : ℕ) < i * p →
      ((e c' : Fin (m + 1)) : ℕ) < i * p)
    (hlast : Fin.last m ∉ I) (hown : c ∈ startsColor e 1)
    (hzero : ∀ i, 1 ≤ i → i < M → i * p ∉ startsColor e 1)
    (hcompl : ∀ i, 1 ≤ i → i < M → i * p ∉ startsColor e 1 → i * p ∈ startsColor (turnPair e) 1) :
    TerminalCopy e 1 p M c :=
  ⟨by simpa using hown, terminal_copy_lost_unit he hweak hc0 hmM (hcut M le_rfl) hlast,
    terminal_copy_retained_unit he hweak hc0 hmM (fun i hi => hcut i hi.le) hzero hcompl⟩


end Drop2

end SkewRestorationClock.Ribbon.Homog
