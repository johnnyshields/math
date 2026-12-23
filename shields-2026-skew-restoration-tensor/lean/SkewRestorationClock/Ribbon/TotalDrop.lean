/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/TotalDrop.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Ribbon.MateCount
import SkewRestorationClock.Ribbon.HeadStarts
import SkewRestorationClock.Ribbon.TurnSpan

/-!
# The initial and terminal counts of the unique-end color

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "The paired source heads have one terminal occurrence on `[c, w]`.
… the initial lists have starts `x_1 < ⋯ < x_{m+1} = c`, `c - x_m, …, c - x_1` … No mate initial list can
have `m + 1` starts before `c`, and their total is `2m + 1`.  Hence the owning list has `m + 1` and the
other `m`. … The total count drops by one, from `m + 1` to `m`."

* `card_turn_head`: the starts of the turned board in the initial head `[0, w]` are the reflections of
  the starts of the board in the terminal head `[m - w, m]`; in particular they have the same number.
* `mate_initial_counts`: the initial list counts of the two mate readings are `m + 1`, `m`, with a start
  at `c` in the owning reading, from the source list shape, the equality of the first degrees, the common
  total `2m + 1`, and the uniqueness of the terminal occurrence on the mate.
* `totalDrop_of_counts`: `TotalDrop`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators PowerSeries

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

/-- A start of a color of span `σ` ends inside the board. -/
theorem start_add_le
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s₀ : Lambda} {σ : ℕ}
    (hs₀ : Prime s₀) (hCS : ColorSpan s₀ σ) {a : ℕ} (ha : a ∈ startsColor e s₀) : a + σ ≤ m := by
  have hsp := startsColor_eq_startsOf_span he hweak hs₀ hCS
  rw [hsp] at ha
  unfold startsOf at ha
  simp only [Finset.mem_filter, Finset.mem_range] at ha
  obtain ⟨-, b, hPb, hb⟩ := ha
  simp only [spanColor, Prod.mk.injEq] at hb
  have h2 := spanOf_localFlags hPb
  obtain ⟨s, hsa, -, hab, ⟨c, -, hcb⟩, -⟩ := (isPosComp_iff e hweak a b).mp hPb
  have := (e c).1.2
  omega

open Classical in
/-- **The starts of the turned initial head are the reflected starts of the terminal head.** -/
theorem card_turn_head
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s₀ : Lambda} {σ : ℕ}
    (hs₀ : Prime s₀) (hCS : ColorSpan s₀ σ) {w : ℕ} (hwm : w ≤ m)
    (hcut : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < m - w → ((e c : Fin (m + 1)) : ℕ) < m - w) :
    ((startsColor (turnPair e) s₀).filter fun t => t < w + 1).card =
      ((startsColor e s₀).filter fun t => m - w ≤ t).card := by
  have hT := turn_cut e (D := m - w) (k := w + 1) (by omega) hcut
  refine Finset.card_bij (fun a' _ => m - σ - a') (fun a' ha' => ?_) (fun a' ha' b' hb' h => ?_)
    (fun a ha2 => ?_)
  · simp only [Finset.mem_filter] at ha' ⊢
    have hend := start_add_lt_of_cut (turnPair_mono e he) (turnPair_weak e hweak) hs₀ hCS ha'.1 hT
      ha'.2
    have := (startsColor_turn_iff he hweak hs₀ hCS a').mp ha'.1
    obtain ⟨a, ha, hle, rfl⟩ := this
    exact ⟨by rwa [show m - σ - (m - σ - a) = a by omega], by omega⟩
  · simp only [Finset.mem_filter] at ha' hb'
    have h1 := start_add_lt_of_cut (turnPair_mono e he) (turnPair_weak e hweak) hs₀ hCS ha'.1 hT ha'.2
    have h2 := start_add_lt_of_cut (turnPair_mono e he) (turnPair_weak e hweak) hs₀ hCS hb'.1 hT hb'.2
    omega
  · simp only [Finset.mem_filter] at ha2
    have hle := start_add_le he hweak hs₀ hCS ha2.1
    refine ⟨m - σ - a, ?_, by omega⟩
    simp only [Finset.mem_filter]
    refine ⟨?_, by omega⟩
    rw [startsColor_turn_iff he hweak hs₀ hCS]
    exact ⟨a, ha2.1, hle, rfl⟩

open Classical in
theorem card_filter_le_c {S : Finset ℕ} {w c : ℕ} (hall : ∀ u ∈ S, u < w + 1 → u ≤ c) (hc : c < w + 1) :
    (S.filter fun t => t < w + 1).card =
      (S.filter fun t => t < c).card + (if c ∈ S then 1 else 0) := by
  by_cases hcS : c ∈ S
  · rw [if_pos hcS]
    have : (S.filter fun t => t < w + 1) = insert c (S.filter fun t => t < c) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨ht, h⟩
        rcases (hall t ht h).lt_or_eq with h1 | h1
        · exact Or.inr ⟨ht, h1⟩
        · exact Or.inl h1
      · rintro (rfl | ⟨ht, h⟩)
        · exact ⟨hcS, hc⟩
        · exact ⟨ht, by omega⟩
    rw [this, Finset.card_insert_of_notMem (by simp)]
  · rw [if_neg hcS]
    have : (S.filter fun t => t < w + 1) = S.filter fun t => t < c := by
      ext t
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨ht, h⟩
        rcases (hall t ht h).lt_or_eq with h1 | h1
        · exact ⟨ht, h1⟩
        · exact absurd (h1 ▸ ht) hcS
      · rintro ⟨ht, h⟩; exact ⟨ht, by omega⟩
    rw [this]; rfl

/-- **The initial lists of the mate.**  Source: the list of the reading `+` has `m₀ + 1` starts in the
initial head with the last at `c`, the list of the reading `-` has `m₀` and `x'_j = c - x_{m₀ + 1 - j}`,
and no further start before `c`.  Mate: the first degrees agree, the total of the two initial counts is
`2 m₀ + 1`, every start of the initial head is at most `c`, and the terminal occurrence `c` occurs in the
reading `+` and not in the reading `-`.  Then the initial counts of the mate are `m₀ + 1` and `m₀`. -/
theorem initial_counts_of_lists {S₃ S₄ : Finset ℕ} {q q' q₃ q₄ m m₀ w c : ℕ}
    {x x' x₃ x₄ : ℕ → ℕ} (h₃ : Enum S₃ q₃ x₃) (h₄ : Enum S₄ q₄ x₄) (hx03 : x₃ 0 = 0)
    (hx04 : x₄ 0 = 0) (hx0' : x' 0 = 0)
    (hfd : ∀ k, k ≤ q + q' → k ≤ q₃ + q₄ → ∃ i₀ j₀ i₁ j₁, i₀ + j₀ = k ∧ i₀ ≤ q ∧ j₀ ≤ q' ∧
        i₁ + j₁ = k ∧ i₁ ≤ q₃ ∧ j₁ ≤ q₄ ∧
        (∀ i j, i + j = k → i ≤ q → j ≤ q' → x i₀ + x' j₀ ≤ x i + x' j) ∧
        (∀ i j, i + j = k → i ≤ q₃ → j ≤ q₄ → x₃ i₁ + x₄ j₁ ≤ x₃ i + x₄ j) ∧
        (x i₀ + x' j₀ ≤ m → x₃ i₁ + x₄ j₁ ≤ m → x i₀ + x' j₀ = x₃ i₁ + x₄ j₁))
    (hq : m₀ + 1 ≤ q) (hxc : x (m₀ + 1) = c)
    (hshape : ∀ j, 1 ≤ j → j ≤ m₀ → x' j + x (m₀ + 1 - j) = c)
    (hbeyond : ∀ j, m₀ < j → j ≤ q' → c < x' j) (hcw : c < w + 1) (hcm : c ≤ m)
    (hr : (S₃.filter fun t => t < w + 1).card + (S₄.filter fun t => t < w + 1).card = 2 * m₀ + 1)
    (hS₃ : ∀ u ∈ S₃, u < w + 1 → u ≤ c) (hS₄ : ∀ u ∈ S₄, u < w + 1 → u ≤ c)
    (hown : c ∈ S₃) (huniq : c ∉ S₄) :
    (S₃.filter fun t => t < w + 1).card = m₀ + 1 ∧ (S₄.filter fun t => t < w + 1).card = m₀ := by
  classical
  have hsrc : ∀ i j, i + j = m₀ + 1 → i ≤ q → j ≤ q' → c ≤ x i + x' j := by
    intro i j hij hi hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have : i = m₀ + 1 := by omega
      subst this; rw [hx0', hxc]; omega
    · by_cases hjm : j ≤ m₀
      · have := hshape j hj0 hjm
        rw [show i = m₀ + 1 - j by omega]; omega
      · have := hbeyond j (by omega) hj; omega
  have hsrc0 : x (m₀ + 1) + x' 0 = c := by rw [hx0', hxc]; omega
  obtain ⟨Nc3, hNc3q, hNc3, hic3⟩ := h₃.below c
  obtain ⟨Nc4, hNc4q, hNc4, hic4⟩ := h₄.below c
  have hu3 : Nc3 ≤ m₀ := by
    by_contra hn
    have hk : m₀ + 1 ≤ q + q' := by omega
    have hk3 : m₀ + 1 ≤ q₃ + q₄ := by omega
    obtain ⟨i₀, j₀, i₁, j₁, h0, h0q, h0q', h1, h1q, h1q', hmin, hmin₃, heq⟩ := hfd _ hk hk3
    have a1 := hmin (m₀ + 1) 0 (by omega) hq (by omega)
    have a2 := hmin₃ (m₀ + 1) 0 (by omega) (by omega) (by omega)
    have a3 := hsrc i₀ j₀ h0 h0q h0q'
    have h31 : x₃ (m₀ + 1) < c := (hic3 (m₀ + 1) (by omega) (by omega)).mpr (by omega)
    have := heq (by omega) (by omega)
    rw [hx04] at a2
    omega
  have hu4 : Nc4 ≤ m₀ := by
    by_contra hn
    have hk : m₀ + 1 ≤ q + q' := by omega
    have hk3 : m₀ + 1 ≤ q₃ + q₄ := by omega
    obtain ⟨i₀, j₀, i₁, j₁, h0, h0q, h0q', h1, h1q, h1q', hmin, hmin₃, heq⟩ := hfd _ hk hk3
    have a1 := hmin (m₀ + 1) 0 (by omega) hq (by omega)
    have a2 := hmin₃ 0 (m₀ + 1) (by omega) (by omega) (by omega)
    have a3 := hsrc i₀ j₀ h0 h0q h0q'
    have h41 : x₄ (m₀ + 1) < c := (hic4 (m₀ + 1) (by omega) (by omega)).mpr (by omega)
    have := heq (by omega) (by omega)
    rw [hx03] at a2
    omega
  rw [card_filter_le_c hS₃ hcw, card_filter_le_c hS₄ hcw, if_pos hown, if_neg huniq] at hr ⊢
  rw [← hNc3, ← hNc4] at hr ⊢
  omega

section Mate

variable {CF IF CH IH : Finset (Fin (m + 1))}

open Classical in
/-- **The total drop on the mate** (`lem:unique-end`).  `LF`, `LH` are padded inverses of `M_H` with the
same terminal Schur complement, cut at `w + 1` in the two readings of both, the board `LH` also cut at
`M p = m - w`.  If the source start lists have the shape `hsrcShape` for the color `s` of span `σ`,
`c = w - σ` (the initial counts `m₀ + 1`, `m₀`, the last start `c`, the reflected list, nothing more before
`c`), the terminal occurrence `c` is a start of the plus reading of the mate and not of the minus
reading, then the initial counts of the mate are `m₀ + 1`, `m₀` and the number of starts in the terminal
head is `m₀` (`TotalDrop`). -/
theorem mate_total_drop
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
    {w σ c M p : ℕ} (hσ : σ + c = w) (hmM : m = M * p + w)
    (cF1 : IsCut LF (w + 1)) (cF1' : IsCut (antiT LF) (w + 1))
    (cH1 : IsCut LH (w + 1)) (cH1' : IsCut (antiT LH) (w + 1)) (cHM : IsCut LH (M * p))
    {b : ℕ+} {s a₀ R₀ : Lambda} (hs : LinForm b s a₀ R₀) (hirr : Irreducible s)
    (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom b (expPoint a₀ R₀) q)
    (hCS : ColorSpan s σ)
    (hsrcShape : ∀ {qf qf' : ℕ} {x x' : ℕ → ℕ}, Enum (startsColor eF s) qf x →
      Enum (startsColor (turnPair eF) s) qf' x' → x 0 = 0 → x' 0 = 0 →
      ∃ m₀ : ℕ, m₀ + 1 ≤ qf ∧ x (m₀ + 1) = c ∧
        (∀ j, 1 ≤ j → j ≤ m₀ → x' j + x (m₀ + 1 - j) = c) ∧
        (∀ j, m₀ < j → j ≤ qf' → c < x' j) ∧
        ((startsColor eF s).filter fun t => t < w + 1).card = m₀ + 1 ∧
        ((startsColor (turnPair eF) s).filter fun t => t < w + 1).card = m₀)
    (hown : c ∈ startsColor eH s) (huniq : c ∉ startsColor (turnPair eH) s) :
    ∃ m₀ : ℕ, ((startsColor eH s).filter fun t => t < w + 1).card = m₀ + 1 ∧
      ((startsColor (turnPair eH) s).filter fun t => t < w + 1).card = m₀ ∧
      TotalDrop eH s p M w := by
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
    first_degree_enum heF hwF h0F heFT hwFT h0F' heH hwH h0H heHT hwHT h0H' hF hF' hH hH' hs hirr ι
      hι hG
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
  have key0 := window_color_count_common (a := 0) (w := w) hF hH h0F h0H hlastF hlastH hχ
    (by omega) (cut0 _) (by simpa using cF1) (cut0 _) (by simpa using cF1') (cut0 _)
    (by simpa using cH1) (cut0 _) (by simpa using cH1') eF heF hwF (turnPair eF) heFT hwFT eH heH hwH
    (turnPair eH) heHT hwHT hs0
  rw [card_winColorBlocks_eq eF (b0 eF) s, card_winColorBlocks_eq (turnPair eF) (b0 _) s,
    card_winColorBlocks_eq eH (b0 eH) s, card_winColorBlocks_eq (turnPair eH) (b0 _) s] at key0
  have hfilt : ∀ (S : Finset ℕ), (S.filter fun t => 0 ≤ t ∧ t < 0 + (w + 1)) =
      S.filter fun t => t < w + 1 := fun S => by
    ext t; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, by omega, by omega⟩
  simp only [hfilt] at key0
  have hlt : ∀ (S : Finset ℕ) (u : ℕ), u ∈ S → u < w + 1 → True := fun _ _ _ _ => trivial
  have hS₃ : ∀ u ∈ startsColor eH s, u < w + 1 → u ≤ c := fun u hu hlt => by
    have := start_add_lt_of_cut heH hwH hs0 hCS hu bH1 (by omega); omega
  have hS₄ : ∀ u ∈ startsColor (turnPair eH) s, u < w + 1 → u ≤ c := fun u hu hlt => by
    have := start_add_lt_of_cut heHT hwHT hs0 hCS hu bH1' (by omega); omega
  have hcw : c < w + 1 := by omega
  have hcm : c ≤ m := by omega
  obtain ⟨hA, hB⟩ := initial_counts_of_lists (m := m) (c := c) hEx₃ hEx₄ hx03 hx04 hx0' hfd hq hxc
    hshape hbeyond hcw hcm (by omega) hS₃ hS₄ hown huniq
  refine ⟨m₀, hA, hB, ?_⟩
  -- the terminal head
  have hturn := card_turn_head heH hwH hs0 hCS (w := w) (by omega) (by
    have : m - w = M * p := by omega
    rw [this]; exact bHM)
  unfold TotalDrop
  have hset : ((startsColor eH s).filter fun x => M * p ≤ x ∧ x < M * p + (w + 1)) =
      (startsColor eH s).filter fun t => m - w ≤ t := by
    ext t
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      have : t < m + 1 := by
        rw [mem_startsColor] at h1
        obtain ⟨c', -, rfl⟩ := h1; exact c'.1.2
      exact ⟨h1, by omega, by omega⟩
  have hset0 : ((startsColor eH s).filter fun x => 0 ≤ x ∧ x < 0 + (w + 1)) =
      (startsColor eH s).filter fun t => t < w + 1 := by
    ext t; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, by omega, by omega⟩
  rw [hset, hset0, ← hturn, hA, hB]

end Mate

/-- **The terminal copy is the start at `0` of the turned board.**  With `m = M p + w`, a cut of `e` at
`M p`, and `σ + c = w`: `M p + c` is a start of the color iff `0` is a start of the turned board. -/
theorem terminal_start_iff
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s₀ : Lambda} {σ : ℕ}
    (hs₀ : Prime s₀) (hCS : ColorSpan s₀ σ) {w c M p : ℕ} (hσ : σ + c = w) (hmM : m = M * p + w)
    (hcut : ∀ c' : C, ((c' : Fin (m + 1)) : ℕ) < M * p → ((e c' : Fin (m + 1)) : ℕ) < M * p) :
    M * p + c ∈ startsColor e s₀ ↔ 0 ∈ startsColor (turnPair e) s₀ := by
  have := turn_indicator he hweak hs₀ hCS (i := 0) (j := M) (p := p) (w := w) (l := 0)
    (by omega) (by omega) (by simpa using hcut) (by omega)
  simp only [zero_mul, zero_add, Nat.zero_le, true_and] at this
  rw [this, show w - σ - 0 = c by omega]

end SkewRestorationClock.Ribbon
