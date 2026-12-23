/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/MiddleCount.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Ribbon.PrivateSets
import SkewRestorationClock.Ribbon.MateCount
import SkewRestorationClock.Ribbon.PoleDataBoard
import SkewRestorationClock.Ribbon.ChartPrivate

/-!
# The source splits of the middle window

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "For each middle color of span `b` let `m` be its source middle count and `r`
the total in the two clipped leading intervals at `0`. ... The source middle lists reflect about `w - b`;
its rightmost whole can contribute this color only at `b = d`, beginning at `w - b`."

For a board `e` with `m = J + w`, the middle window `[A, B)`, `A = d + 1`, `B = w - d`, `A + B = w + 1`,
cut at `B` and at `J + A`, repeating at `J + A`: the starts of a color of span `σ` in the middle window of
the turned board are `w - σ - u` for the starts `u` of the middle window of the board
(`middle_window_reflect`).  If, besides, every start at or beyond `B` in either reading is at least
`w - σ` (the trailing whole), every split of the order `r + n + 1` of the two start lists has degree
`≥ w - σ` (`middle_source_bound`): the hypothesis `hsrcAll` of `mate_private_counts` for the middle
window.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

/-- **The starts of the middle window of the reading `-`.** -/
theorem middle_window_reflect
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s₀ : Lambda} {σ : ℕ}
    (hs₀ : Prime s₀) (hCS : ColorSpan s₀ σ) {w J A B : ℕ} (hm : m = J + w) (hAB : A + B = w + 1)
    (hcutB : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < B → ((e c : Fin (m + 1)) : ℕ) < B)
    (hcutJ : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < J + A →
      ((e c : Fin (m + 1)) : ℕ) < J + A)
    (hrep : ∀ y, y < B - A → (A + y ∈ startsColor e s₀ ↔ J + A + y ∈ startsColor e s₀)) :
    (∀ u ∈ startsColor e s₀, A ≤ u → u < B →
      ∃ t ∈ startsColor (turnPair e) s₀, A ≤ t ∧ t < B ∧ t + u = w - σ) ∧
    (∀ t ∈ startsColor (turnPair e) s₀, A ≤ t → t < B →
      ∃ u ∈ startsColor e s₀, A ≤ u ∧ u < B ∧ t + u = w - σ) := by
  constructor
  · intro u hu h1 h2
    have hend := start_add_lt_of_cut he hweak hs₀ hCS hu hcutB h2
    have hu' : J + u ∈ startsColor e s₀ := by
      have := (hrep (u - A) (by omega)).mp (by rwa [show A + (u - A) = u by omega])
      rwa [show J + A + (u - A) = J + u by omega] at this
    refine ⟨w - σ - u, ?_, by omega, by omega, by omega⟩
    rw [startsColor_turn_iff he hweak hs₀ hCS]
    exact ⟨J + u, hu', by omega, by omega⟩
  · intro t ht h1 h2
    rw [startsColor_turn_iff he hweak hs₀ hCS] at ht
    obtain ⟨a₀, ha₀, hle, rfl⟩ := ht
    have hge : J + A ≤ a₀ := by
      by_contra hn
      have := start_add_lt_of_cut he hweak hs₀ hCS ha₀ hcutJ (by omega)
      omega
    have hy : a₀ - (J + A) < B - A := by omega
    have hu := (hrep _ hy).mpr (by rwa [show J + A + (a₀ - (J + A)) = a₀ by omega])
    exact ⟨A + (a₀ - (J + A)), hu, by omega, by omega, by omega⟩

/-- **Every split of the order `r + n + 1` of the source lists of the middle window has degree
`≥ w - σ`.** -/
theorem middle_source_bound
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s₀ : Lambda} {σ : ℕ}
    (hs₀ : Prime s₀) (hCS : ColorSpan s₀ σ) {w J A B : ℕ} (hm : m = J + w) (hAB : A + B = w + 1)
    (hAB' : A ≤ B)
    (hcutB : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < B → ((e c : Fin (m + 1)) : ℕ) < B)
    (hcutJ : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < J + A →
      ((e c : Fin (m + 1)) : ℕ) < J + A)
    (hrep : ∀ y, y < B - A → (A + y ∈ startsColor e s₀ ↔ J + A + y ∈ startsColor e s₀))
    (hBX : ∀ u ∈ startsColor e s₀, B ≤ u → w - σ ≤ u)
    (hBY : ∀ t ∈ startsColor (turnPair e) s₀, B ≤ t → w - σ ≤ t)
    {qf qf' : ℕ} {x x' : ℕ → ℕ} (hx : Enum (startsColor e s₀) qf x)
    (hx' : Enum (startsColor (turnPair e) s₀) qf' x') :
    ∃ rp rn n : ℕ, rp = ((startsColor e s₀).filter fun t => t < A).card ∧
      rn = ((startsColor (turnPair e) s₀).filter fun t => t < A).card ∧
      n = ((startsColor e s₀).filter fun t => A ≤ t ∧ t < B).card ∧
      n = ((startsColor (turnPair e) s₀).filter fun t => A ≤ t ∧ t < B).card ∧
      ∀ i j, i + j = rp + rn + n + 1 → i ≤ qf → j ≤ qf' → w - σ ≤ x i + x' j := by
  obtain ⟨hf, hb⟩ := middle_window_reflect he hweak hs₀ hCS hm hAB hcutB hcutJ hrep
  obtain ⟨rp, rn, n, hrp, hrn, hn, hn', hrefl⟩ := reflect_shape hx hx' hAB' hf hb
  refine ⟨rp, rn, n, hrp, hrn, hn, hn', fun i j hij hi hj => ?_⟩
  by_cases h1 : rp + n < i
  · obtain ⟨N, hNq, hN, hiff⟩ := hx.below B
    have hNe : N = rp + n := by
      rw [hN, card_below_add (startsColor e s₀) hAB', ← hrp, ← hn]
    have hxi : ¬ x i < B := fun h => by have := (hiff i (by omega) hi).mp h; omega
    have := hBX (x i) (hx.mem (by omega) hi) (by omega)
    omega
  by_cases h2 : rn + n < j
  · obtain ⟨N, hNq, hN, hiff⟩ := hx'.below B
    have hNe : N = rn + n := by
      rw [hN, card_below_add (startsColor (turnPair e) s₀) hAB', ← hrn, ← hn']
    have hxj : ¬ x' j < B := fun h => by have := (hiff j (by omega) hj).mp h; omega
    have := hBY (x' j) (hx'.mem (by omega) hj) (by omega)
    omega
  push Not at h1 h2
  have hβ1 : 1 ≤ j - rn := by omega
  have := hrefl (j - rn) hβ1 (by omega)
  rw [show rn + (j - rn) = j by omega, show n + 1 - (j - rn) = i - rp by omega,
    show rp + (i - rp) = i by omega] at this
  omega

/-- **The starts of the middle window repeat at the last head.**  Equal window selections between the
windows `[d + 1, d + L + 2)` and `[J + d + 1, J + d + L + 2)`, cut at the four ends, repeat the starts
of every color. -/
theorem middle_hrep {L' : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L' C I) (e : C ≃ I)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {d L J : ℕ}
    (hwa : d + 1 + (L + 1) ≤ m + 1) (hwb : J + (d + 1) + (L + 1) ≤ m + 1)
    (c1 : IsCut L' (d + 1)) (c2 : IsCut L' (d + 1 + (L + 1))) (c3 : IsCut L' (J + (d + 1)))
    (c4 : IsCut L' (J + (d + 1) + (L + 1)))
    (hC : winSel (d + 1) L hwa C = winSel (J + (d + 1)) L hwb C)
    (hI : winSel (d + 1) L hwa I = winSel (J + (d + 1)) L hwb I) :
    ∀ s : Lambda, ∀ y, y < L + 1 →
      (d + 1 + y ∈ startsColor e s ↔ J + (d + 1) + y ∈ startsColor e s) := by
  intro s y hy
  exact starts_repeat_bal e hweak he hwa hwb (balanced_of_isCut he hweak hL c1)
    (balanced_of_isCut he hweak hL c2) (balanced_of_isCut he hweak hL c3)
    (balanced_of_isCut he hweak hL c4) hC hI s y hy

/-- **A start inside a window without cuts is the start of the window.**  If the board is cut at `B`
and at `w + 1` and has no cut at any `q` with `B < q ≤ w`, every start `u ≥ B` of a color of span `σ`
satisfies `w - σ ≤ u`: the only block meeting `[B, w]` is `[B, w]` itself. -/
theorem start_ge_of_no_cut
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s₀ : Lambda} {σ : ℕ}
    (hs₀ : Prime s₀) (hCS : ColorSpan s₀ σ) {B w : ℕ} (hw1 : cross e (w + 1) = 0)
    (hno : ∀ q, B < q → q ≤ w → 0 < cross e q) :
    ∀ u ∈ startsColor e s₀, B ≤ u → w - σ ≤ u := by
  intro u hu hBu
  have hsp := startsColor_eq_startsOf_span he hweak hs₀ hCS
  rw [hsp] at hu
  unfold startsOf at hu
  simp only [Finset.mem_filter, Finset.mem_range] at hu
  obtain ⟨-, b, hPb, hb⟩ := hu
  simp only [spanColor, Prod.mk.injEq] at hb
  have h2 := spanOf_localFlags hPb
  rw [isPosComp_iff_cross e hweak] at hPb
  obtain ⟨hub, hc0, hin, hcb⟩ := hPb
  by_cases hu1 : w < u
  · omega
  push Not at hu1
  have hBeq : u = B := by
    by_contra hne
    have := hno u (by omega) hu1
    omega
  have hbw : b = w := by
    by_cases h1 : b < w
    · have := hno (b + 1) (by omega) (by omega)
      omega
    · by_cases h3 : w < b
      · have := hin w (by omega) h3
        omega
      · omega
  omega

/-- A column and a row of one component have a crossing at every cut between them. -/
theorem cross_pos_of_same_comp (e : C ≃ I) {c₀ c' : C}
    (hcomp : compIdx e c₀ = compIdx e c') {q : ℕ} (h1 : ((c₀ : Fin (m + 1)) : ℕ) < q)
    (h2 : q ≤ ((e c' : Fin (m + 1)) : ℕ)) : 0 < cross e q := by
  by_contra hz
  have hz0 : cross e q = 0 := Nat.eq_zero_of_not_pos hz
  have hcut := cut_of_cross_zero e hz0
  by_cases hc : ((c' : Fin (m + 1)) : ℕ) < q
  · have := hcut c' hc
    omega
  · push Not at hc
    have := compIdx_lt_of_cut (e := e) hcut h1 hc
    omega

open Classical in
/-- The number of positions of `S` in `[a, a + k)` is the number of positions of the window selection
below `k`. -/
theorem card_window_part {a w k : ℕ} (hw : a + (w + 1) ≤ m + 1) (hk : k ≤ w + 1)
    (S : Finset (Fin (m + 1))) :
    ((S.image fun r : Fin (m + 1) => (r : ℕ)).filter fun t => a ≤ t ∧ t < a + k).card =
      ((winSel a w hw S).filter fun x : Fin (w + 1) => (x : ℕ) < k).card := by
  refine (Finset.card_bij (fun t ht => (⟨t - a, by
      simp only [Finset.mem_filter] at ht; omega⟩ : Fin (w + 1))) ?_ ?_ ?_)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_image] at ht
    obtain ⟨⟨r, hr, rfl⟩, h1, h2⟩ := ht
    simp only [Finset.mem_filter]
    refine ⟨?_, by show (r : ℕ) - a < k; omega⟩
    have : winEmb a w hw ⟨(r : ℕ) - a, by omega⟩ = r := by
      apply Fin.ext; simp only [winEmb]; omega
    rw [mem_winSel_iff, this]; exact hr
  · intro t ht t' ht' h
    simp only [Finset.mem_filter] at ht ht'
    have := congrArg Fin.val h
    simp only at this
    omega
  · intro x hx
    simp only [Finset.mem_filter] at hx
    refine ⟨a + x, ?_, by apply Fin.ext; simp⟩
    simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨winEmb a w hw x, (mem_winSel_iff hw S x).mp hx.1, by simp [winEmb]⟩, by omega, by omega⟩

open Classical in
/-- **The crossing count inside a window is read off the window selection.**  For a board cut at `a`,
`cross e (a + k)` is the number of selected columns of the window below `k` minus the number of
selected rows. -/
theorem cross_win (e : C ≃ I)
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {a w k : ℕ}
    (hw : a + (w + 1) ≤ m + 1) (hk : k ≤ w + 1) (ha : cross e a = 0) :
    (cross e (a + k) : ℤ) = (((winSel a w hw C).filter fun x : Fin (w + 1) => (x : ℕ) < k).card : ℤ) -
      (((winSel a w hw I).filter fun x : Fin (w + 1) => (x : ℕ) < k).card : ℤ) := by
  have h1 := hAt_boardFlags e hweak (a + k)
  have h0 := hAt_boardFlags e hweak a
  rw [hAt_eq_card] at h1 h0
  unfold boardFlags at h1 h0
  simp only at h1 h0
  rw [ha] at h0
  rw [← h1, card_below_add (C.image fun c : Fin (m + 1) => (c : ℕ)) (Nat.le_add_right a k),
    card_below_add (I.image fun c : Fin (m + 1) => (c : ℕ)) (Nat.le_add_right a k),
    card_window_part hw hk C, card_window_part hw hk I]
  push_cast
  have : ((C.image fun c : Fin (m + 1) => (c : ℕ)).filter fun t => t < a).card =
      ((I.image fun c : Fin (m + 1) => (c : ℕ)).filter fun t => t < a).card := by
    have := h0.symm
    push_cast at this
    omega
  omega

/-- **Windows with equal selections and cuts at their starts have equal crossing counts.** -/
theorem cross_win_eq (e : C ≃ I)
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {a a' w : ℕ}
    (hw : a + (w + 1) ≤ m + 1) (hw' : a' + (w + 1) ≤ m + 1) (ha : cross e a = 0)
    (ha' : cross e a' = 0) (hC : winSel a w hw C = winSel a' w hw' C)
    (hI : winSel a w hw I = winSel a' w hw' I) {k : ℕ} (hk : k ≤ w + 1) :
    cross e (a + k) = cross e (a' + k) := by
  have h1 := cross_win e hweak hw hk ha
  have h2 := cross_win e hweak hw' hk ha'
  rw [hC, hI] at h1
  omega

section Mate

variable {CF IF CH IH : Finset (Fin (m + 1))}

open Classical in
/-- **The middle private count: the middle window of each mate reading has as many starts as the
source's.**  `mate_private_counts` for the window `[d + 1, d + 1 + L + 1)`, whose source bound is
`middle_source_bound` (width `d`, `w = 2 d + 2 + L`). -/
theorem mate_middle_counts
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
    {d L σ J : ℕ} (hm : m = J + (d + 1 + L + 1 + d))
    (cF1 : IsCut LF (d + 1)) (cFP : IsCut LF (d + 1 + L + 1))
    (cF1' : IsCut (antiT LF) (d + 1)) (cFP' : IsCut (antiT LF) (d + 1 + L + 1))
    (cH1 : IsCut LH (d + 1)) (cHP : IsCut LH (d + 1 + L + 1))
    (cH1' : IsCut (antiT LH) (d + 1)) (cHP' : IsCut (antiT LH) (d + 1 + L + 1))
    (cFJ : IsCut LF (J + (d + 1)))
    {b : ℕ+} {s a₀ R₀ : Lambda} (hs : LinForm b s a₀ R₀) (hirr : Irreducible s)
    (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b (expPoint a₀ R₀) p)
    (hCS : ColorSpan s σ)
    (hrep : ∀ y, y < L + 1 → (d + 1 + y ∈ startsColor eF s ↔ J + (d + 1) + y ∈ startsColor eF s))
    (hBX : ∀ u ∈ startsColor eF s, d + 1 + L + 1 ≤ u → d + 1 + L + 1 + d - σ ≤ u)
    (hBY : ∀ t ∈ startsColor (turnPair eF) s, d + 1 + L + 1 ≤ t → d + 1 + L + 1 + d - σ ≤ t) :
    ∃ n : ℕ, n = ((startsColor eF s).filter fun t => d + 1 ≤ t ∧ t < d + 1 + L + 1).card ∧
      ((startsColor eH s).filter fun t => d + 1 ≤ t ∧ t < d + 1 + L + 1).card = n ∧
        ((startsColor (turnPair eH) s).filter fun t => d + 1 ≤ t ∧ t < d + 1 + L + 1).card = n := by
  have bFP := balanced_of_isCut heF hwF hF cFP
  have bFJ := balanced_of_isCut heF hwF hF cFJ
  refine mate_private_counts hF hH h0F h0H hlastF hlastH hχ eF eH heF hwF heH hwH (w := d) (L := L)
    (σ := σ) (by omega) (by omega) cF1 cFP cF1' cFP' cH1 cHP cH1' cHP' hs hirr ι hι hCS ?_
  intro qf qf' x x' hx hx' hx0 hx0'
  exact middle_source_bound heF hwF hirr.prime hCS (w := d + 1 + L + 1 + d) (J := J)
    (A := d + 1) (B := d + 1 + L + 1) hm (by omega) (by omega) bFP bFJ (fun y hy => hrep y (by omega)) hBX hBY hx hx'

open Classical in
/-- **The middle private count for every prime.**  `mate_middle_counts` with the pole data of the
color obtained from the starts of one of the four boards; a color with no starts on any board has no
starts in the middle windows. -/
theorem mate_middle_counts_all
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
    {d L J : ℕ} (hm : m = J + (d + 1 + L + 1 + d))
    (cF1 : IsCut LF (d + 1)) (cFP : IsCut LF (d + 1 + L + 1))
    (cF1' : IsCut (antiT LF) (d + 1)) (cFP' : IsCut (antiT LF) (d + 1 + L + 1))
    (cH1 : IsCut LH (d + 1)) (cHP : IsCut LH (d + 1 + L + 1))
    (cH1' : IsCut (antiT LH) (d + 1)) (cHP' : IsCut (antiT LH) (d + 1 + L + 1))
    (cFJ : IsCut LF (J + (d + 1)))
    (hrep : ∀ s : Lambda, ∀ y, y < L + 1 →
      (d + 1 + y ∈ startsColor eF s ↔ J + (d + 1) + y ∈ startsColor eF s))
    (hBX : ∀ (s : Lambda) (σ : ℕ), Prime s → ColorSpan s σ → ∀ u ∈ startsColor eF s,
      d + 1 + L + 1 ≤ u → d + 1 + L + 1 + d - σ ≤ u)
    (hBY : ∀ (s : Lambda) (σ : ℕ), Prime s → ColorSpan s σ → ∀ t ∈ startsColor (turnPair eF) s,
      d + 1 + L + 1 ≤ t → d + 1 + L + 1 + d - σ ≤ t) :
    ∀ s : Lambda, Prime s →
      ∃ n : ℕ, n = ((startsColor eF s).filter fun t => d + 1 ≤ t ∧ t < d + 1 + L + 1).card ∧
        ((startsColor eH s).filter fun t => d + 1 ≤ t ∧ t < d + 1 + L + 1).card = n ∧
          ((startsColor (turnPair eH) s).filter fun t => d + 1 ≤ t ∧ t < d + 1 + L + 1).card = n := by
  intro s hs0
  by_cases hnone : startsColor eF s = ∅ ∧ startsColor (turnPair eF) s = ∅ ∧ startsColor eH s = ∅ ∧
    startsColor (turnPair eH) s = ∅
  · obtain ⟨h1, h2, h3, h4⟩ := hnone
    exact ⟨0, by simp [h1], by simp [h3], by simp [h4]⟩
  obtain ⟨σ, b, a₀, R₀, hCS, hs, ι, hι⟩ : ∃ (σ : ℕ) (b : ℕ+) (a₀ R₀ : Lambda), ColorSpan s σ ∧
      LinForm b s a₀ R₀ ∧ ∃ ι : LambdaField →+* LaurentSeries KK,
        ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom b (expPoint a₀ R₀) q := by
    by_cases h1 : (startsColor eF s).Nonempty
    · obtain ⟨a, ha⟩ := h1; exact exists_poleData heF hwF hs0 ha
    by_cases h2 : (startsColor (turnPair eF) s).Nonempty
    · obtain ⟨a, ha⟩ := h2
      exact exists_poleData (turnPair_mono eF heF) (turnPair_weak eF hwF) hs0 ha
    by_cases h3 : (startsColor eH s).Nonempty
    · obtain ⟨a, ha⟩ := h3; exact exists_poleData heH hwH hs0 ha
    by_cases h4 : (startsColor (turnPair eH) s).Nonempty
    · obtain ⟨a, ha⟩ := h4
      exact exists_poleData (turnPair_mono eH heH) (turnPair_weak eH hwH) hs0 ha
    exact absurd ⟨Finset.not_nonempty_iff_eq_empty.mp h1, Finset.not_nonempty_iff_eq_empty.mp h2,
      Finset.not_nonempty_iff_eq_empty.mp h3, Finset.not_nonempty_iff_eq_empty.mp h4⟩ hnone
  exact mate_middle_counts hF hH h0F h0H hlastF hlastH hχ eF eH heF hwF heH hwH hm cF1 cFP cF1' cFP'
    cH1 cHP cH1' cHP' cFJ hs hs0.irreducible ι hι hCS (hrep s) (hBX s σ hs0 hCS) (hBY s σ hs0 hCS)

end Mate

end SkewRestorationClock.Operators
