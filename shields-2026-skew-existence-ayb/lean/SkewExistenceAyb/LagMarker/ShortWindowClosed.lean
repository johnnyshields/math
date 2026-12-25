/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.LagMarker.ShortWindowRow

/-!
# `lem:short-window-row`: the continuing words and the alignment

For `shields-2026-skew-existence-ayb.tex`.  The continuing words of `eq:four-inputs` exist for
every gap between two cuts, so they carry no assumption.  The alignment of a gap follows when no
level-one or level-two excursion of the height opening after the gap's start through `w` is as long
as `τ`, the form in which the paper states that later openings are short.
-/

namespace SkewExistenceAyb.LagMarker

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.LastColumn
  SkewExistenceAyb.Forces SkewExistenceAyb.History
open PowerSeries (coeff)

variable {A : Diagram} {N n s τ : ℕ}

/-- **The continuing word exists.**  The word of `A` below `τ`, followed by the gap of `A` at `s`
and closed by a fall, continues the input of `A` below `τ` along that gap. -/
theorem exists_continues (hA : IsConnectedSkew A) (hN : span A = N) (s0 : 0 < s)
    (cut₀ : IsCut A (s - 1)) (cut₁ : IsCut A (s + n)) (sn : s + n < N) (τ0 : 0 < τ)
    (before : IsCut A (τ - 1)) :
    ∃ (Q : Diagram) (hQ : IsConnectedSkew Q), span Q = τ + n + 1 ∧
      Continues hA hQ s τ n (τ + n + 1) := by
  have cw := closedWord_wordX_wordY hA
  set f : (ℕ → ℤ) → ℕ → ℤ := fun w k => if k < τ then w k else w (s + (k - τ)) with hf
  set X' : ℕ → ℤ := fun k => if k ≤ τ + n then f (wordX A) k else 1 with hX'
  set Y' : ℕ → ℤ := fun k => if k ≤ τ + n then f (wordY A) k else 0 with hY'
  have low : ∀ k < τ, X' k = wordX A k ∧ Y' k = wordY A k := fun k hk => by
    simp only [hX', hY', hf, ite_eq_left (show k ≤ τ + n by omega), ite_eq_left hk, and_self]
  have high : ∀ j ≤ n, X' (τ + j) = wordX A (s + j) ∧ Y' (τ + j) = wordY A (s + j) :=
    fun j hj => by
      simp only [hX', hY', hf, ite_eq_left (show τ + j ≤ τ + n by omega),
        ite_eq_right (show ¬τ + j < τ by omega), Nat.add_sub_cancel_left, and_self]
  have hlow : ∀ k < τ, wordHeight X' Y' k = wordHeight (wordX A) (wordY A) k := fun k hk => by
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [(low i (by omega)).1, (low i (by omega)).2]
  have hb : wordHeight (wordX A) (wordY A) (τ - 1) = 1 := before.2
  have hs : wordHeight (wordX A) (wordY A) (s - 1) = 1 := cut₀.2
  have hhigh : ∀ j ≤ n, wordHeight X' Y' (τ + j) = wordHeight (wordX A) (wordY A) (s + j) := by
    have step : ∀ (X Y : ℕ → ℤ) (k : ℕ),
        wordHeight X Y (k + 1) = wordHeight X Y k + (Y (k + 1) - X (k + 1)) := fun X Y k =>
      sum_range_succ (fun i => Y i - X i) (k + 1)
    intro j
    induction j with
    | zero =>
      intro _
      have a := step X' Y' (τ - 1)
      have b := step (wordX A) (wordY A) (s - 1)
      rw [show τ - 1 + 1 = τ + 0 by omega] at a
      rw [show s - 1 + 1 = s + 0 by omega] at b
      rw [a, b, hlow _ (by omega), hb, hs, (high 0 (by omega)).1, (high 0 (by omega)).2]
    | succ j ih =>
      intro hj
      rw [← Nat.add_assoc τ, ← Nat.add_assoc s, step, step, ih (by omega), Nat.add_assoc,
        Nat.add_assoc, (high (j + 1) hj).1, (high (j + 1) hj).2]
  have word : ClosedWord (τ + n + 1) X' Y' := by
    refine ⟨by omega, ?_, ?_, fun k k1 kM => ?_, fun k kM => ?_, ?_⟩
    · have := low 0 τ0
      exact ⟨by rw [this.2, wordY_zero], by rw [this.1, wordX_zero]⟩
    · simp only [hX', hY', ite_eq_right (show ¬τ + n + 1 ≤ τ + n by omega), and_self]
    · rcases Nat.lt_or_ge k τ with c | c
      · rw [(low k c).1, (low k c).2]
        have := before.1
        exact cw.binary k k1 (by omega)
      · have h := high (k - τ) (by omega)
        rw [show τ + (k - τ) = k by omega] at h
        rw [h.1, h.2]
        exact cw.binary _ (by omega) (by omega)
    · rcases Nat.lt_or_ge k τ with c | c
      · rw [hlow k c]
        have := before.1
        exact cw.height_pos k (by omega)
      · have h := hhigh (k - τ) (by omega)
        rw [show τ + (k - τ) = k by omega] at h
        rw [h]
        exact cw.height_pos _ (by omega)
    · have a := hhigh n le_rfl
      have c : wordHeight (wordX A) (wordY A) (s + n) = 1 := cut₁.2
      have e : wordHeight X' Y' (τ + n + 1)
          = wordHeight X' Y' (τ + n) + (Y' (τ + n + 1) - X' (τ + n + 1)) :=
        sum_range_succ (fun i => Y' i - X' i) (τ + n + 1)
      rw [e, a, c]
      simp only [hX', hY', ite_eq_right (show ¬τ + n + 1 ≤ τ + n by omega)]
      norm_num
  obtain ⟨Q, hQ, sQ, bits, -⟩ := exists_connectedSkew_of_closedWord word
  have qlow : ∀ k < τ, wordX Q k = wordX A k ∧ wordY Q k = wordY A k := fun k hk => by
    rw [(bits k (by omega)).1, (bits k (by omega)).2]
    exact low k hk
  have qheight : ∀ k ≤ τ + n, heightB Q k = wordHeight X' Y' k := fun k hk => by
    unfold heightB wordHeight
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [(bits i (by omega)).1, (bits i (by omega)).2]
  have cQ : IsCut Q (τ - 1) := ⟨by rw [sQ]; omega, by
    rw [qheight _ (by omega), hlow _ (by omega), hb]⟩
  have cQ' : IsCut Q (τ + n) := ⟨by rw [sQ]; omega, by
    rw [qheight _ le_rfl, hhigh n le_rfl]; exact cut₁.2⟩
  refine ⟨Q, hQ, sQ, ?_, cQ, cQ', by omega, ?_, ?_⟩
  · intro k hk
    exact Induction.uA_eq_of_cut hA hQ (c := τ - 1) before.1 cQ.1 before.2
      (fun i hi => qlow i (by omega)) k (by omega)
  all_goals
    ext k
    have kn : k.val ≤ n := Nat.lt_succ_iff.1 k.isLt
    have b := bits (τ + k.val) (by omega)
    have h := high k.val kn
    simp only [gapS, gapP, boundaryX, boundaryY, mem_filter, mem_univ, true_and, mem_range,
      b.1, b.2, h.1, h.2, sQ, hN]
    exact and_congr_left fun _ => by omega

/-- No excursion of the height of `A` above level `1` or `2` which opens after `s` and at most at
`s + w` has length `τ` or more. -/
def ShortOpenings (A : Diagram) (s τ w : ℕ) : Prop :=
  ∀ a c (l : ℤ), s < a → a ≤ s + w → l = 1 ∨ l = 2 → heightB A (a - 1) = l →
    (∀ k, a ≤ k → k < c → l < heightB A k) → heightB A c = l → c < a + τ

/-- **Alignment from short openings.**  Suppose that no excursion above level `1` or `2` which
opens after `s` and at most at `s + w` has length `τ` or more.  Then the gap at `s` is aligned at
`w`. -/
theorem aligned_of_short (hA : IsConnectedSkew A) (hN : span A = N) (s0 : 0 < s)
    (cut₀ : IsCut A (s - 1)) (cut₁ : IsCut A (s + n)) (sn : s + n < N) {w : ℕ} (w0 : 0 < w)
    (wn : w ≤ n) (τ0 : 0 < τ)
    (short : ShortOpenings A s τ w) :
    Aligned A s n τ w := by
  have cw := closedWord_wordX_wordY hA
  have pos : ∀ k < N, 0 < heightB A k := fun k hk => cw.height_pos k (by omega)
  have step : ∀ k, k + 1 < N → heightB A (k + 1) ≤ heightB A k + 1 ∧
      heightB A k - 1 ≤ heightB A (k + 1) := fun k hk => by
    have e : heightB A (k + 1) = heightB A k + (wordY A (k + 1) - wordX A (k + 1)) :=
      sum_range_succ (fun i => wordY A i - wordX A i) (k + 1)
    obtain ⟨x, y⟩ := cw.binary (k + 1) (by omega) (by omega)
    rcases x with x | x <;> rcases y with y | y <;> rw [e, x, y] <;> omega
  have h1 : heightB A (s - 1) = 1 := cut₀.2
  have hn : heightB A (s + n) = 1 := cut₁.2
  -- the first return to level `l` after a position above it
  have ret : ∀ (l : ℤ), 1 ≤ l → ∀ a, a ≤ s + n → l ≤ heightB A a →
      ∃ c, a ≤ c ∧ c ≤ s + n ∧ heightB A c = l ∧ ∀ k, a ≤ k → k < c → l < heightB A k := by
    intro l l1 a an al
    have ex : ∃ c, a ≤ c ∧ heightB A c ≤ l := ⟨s + n, an, by omega⟩
    obtain ⟨c, ac, cl, cn, above⟩ : ∃ c, a ≤ c ∧ heightB A c ≤ l ∧ c ≤ s + n ∧
        ∀ k, a ≤ k → k < c → l < heightB A k :=
      ⟨Nat.find ex, (Nat.find_spec ex).1, (Nat.find_spec ex).2,
        Nat.find_min' ex ⟨an, by omega⟩, fun k ak kc => by
          have := Nat.find_min ex kc
          omega⟩
    refine ⟨c, ac, cn, ?_, above⟩
    rcases eq_or_lt_of_le ac with e | e
    · rw [← e] at cl ⊢
      omega
    have p := above (c - 1) (by omega) (by omega)
    have q := (step (c - 1) (by omega)).2
    rw [show c - 1 + 1 = c by omega] at q
    omega
  unfold Aligned
  by_cases early : ∃ k < w, IsCut A (s + k)
  · left
    set H := (range (w + 1)).filter fun k => heightB A (s + k) = 1 with hH
    obtain ⟨k₀, k₀w, c₀⟩ := early
    have ne : H.Nonempty := ⟨k₀, mem_filter.2 ⟨mem_range.2 (by omega), c₀.2⟩⟩
    obtain ⟨p, hp, top⟩ := H.exists_max_image id ne
    obtain ⟨pw, p1⟩ := mem_filter.1 hp
    rw [mem_range] at pw
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ pw) with e | e
    · rw [e] at p1
      exact ⟨w, le_rfl, by omega, wn, by omega, p1⟩
    have later : ∀ k, p < k → k ≤ w → heightB A (s + k) ≠ 1 := fun k pk kw h => by
      have : k ≤ p := top k (mem_filter.2 ⟨mem_range.2 (by omega), h⟩)
      omega
    have np := later (p + 1) (by omega) (by omega)
    have up : 1 < heightB A (s + p + 1) := by
      have := pos (s + p + 1) (by omega)
      rw [show s + (p + 1) = s + p + 1 by omega] at np
      omega
    obtain ⟨c, ac, cn, c1, above⟩ := ret 1 le_rfl (s + p + 1) (by omega) (by omega)
    have cw' : s + w < c := by
      by_contra h
      have ne1 : c ≠ s + p + 1 := fun e => by
        rw [e] at c1
        omega
      exact later (c - s) (by omega) (by omega) (by rwa [show s + (c - s) = c by omega])
    have len := short (s + p + 1) c 1 (by omega) (by omega) (Or.inl rfl)
      (by rwa [Nat.add_sub_cancel]) above c1
    refine ⟨c - s, by omega, by omega, by omega, by omega, ?_⟩
    rwa [show s + (c - s) = c by omega]
  push Not at early
  by_cases here : IsCut A (s + w)
  · exact Or.inl ⟨w, le_rfl, by omega, wn, here⟩
  right
  refine ⟨early, ?_⟩
  have hw1 : heightB A (s + w) ≠ 1 := fun h => here ⟨by omega, h⟩
  have hw0 := pos (s + w) (by omega)
  rcases eq_or_lt_of_le (show 2 ≤ heightB A (s + w) by omega) with e | e
  · exact ⟨w, le_rfl, by omega, e.symm⟩
  have s2 : heightB A s = 2 := by
    have a := (step (s - 1) (by omega)).1
    rw [show s - 1 + 1 = s by omega] at a
    have b := pos s (by omega)
    have c : heightB A s ≠ 1 := fun h => early 0 w0 ⟨by rw [Nat.add_zero]; omega, h⟩
    omega
  set H := (range w).filter fun k => heightB A (s + k) = 2 with hH
  have ne : H.Nonempty := ⟨0, mem_filter.2 ⟨mem_range.2 w0, s2⟩⟩
  obtain ⟨p, hp, top⟩ := H.exists_max_image id ne
  obtain ⟨pw, p2⟩ := mem_filter.1 hp
  rw [mem_range] at pw
  -- the height stays above `2` from `p + 1` through `w`
  have high2 : ∀ k, p < k → k ≤ w → 2 < heightB A (s + k) := by
    intro k pk kw
    by_contra h
    have k1 : heightB A (s + k) ≠ 1 := fun c => by
      rcases eq_or_lt_of_le kw with q | q
      · rw [q] at c
        exact hw1 c
      · exact early k q ⟨by omega, c⟩
    have k0 := pos (s + k) (by omega)
    have k2 : heightB A (s + k) = 2 := by omega
    rcases eq_or_lt_of_le kw with q | q
    · rw [q] at k2
      omega
    have : k ≤ p := top k (mem_filter.2 ⟨mem_range.2 q, k2⟩)
    omega
  have up := high2 (p + 1) (by omega) (by omega)
  rw [show s + (p + 1) = s + p + 1 by omega] at up
  obtain ⟨c, ac, cn, c2, above⟩ := ret 2 (by omega) (s + p + 1) (by omega) (by omega)
  have cw' : s + w < c := by
    by_contra h
    have ne2 : c ≠ s + p + 1 := fun e => by
      rw [e] at c2
      omega
    have := high2 (c - s) (by omega) (by omega)
    rw [show s + (c - s) = c by omega] at this
    omega
  have len := short (s + p + 1) c 2 (by omega) (by omega) (Or.inr rfl)
    (by rwa [Nat.add_sub_cancel]) above c2
  refine ⟨c - s, by omega, by omega, ?_⟩
  rwa [show s + (c - s) = c by omega]

variable (hA : IsConnectedSkew A) (hN : span A = N) {ι : ℕ}

include hN in
/-- **`lem:short-window-row`** with the alignment of the gaps derived from the shortness of the
later openings.  The other hypotheses are those of `short_window_row`; `reflected` holds for skew
periodic entries by `History.increment_reflect`. -/
theorem short_window_row_of_short (C : ℤ → ℤ → HField) (b c d e t R i : ℤ)
    {o₁ o₂ g₁ g₂ m n n' κ : ℕ}
    (base₁ : g₁ + o₁ = N + 1) (base₂ : g₂ + o₂ = N + 1) (width : (κ : ℤ) + 1 = t - R)
    (h₁ : o₁ + m < N) (h₂ : o₂ + m < N)
    (fragment : IsCut A m)
    (inputs₁ : gapS A o₁ m ⊆ gapS A 0 m) (inputs₂ : gapS A o₂ m ⊆ gapS A 0 m)
    (tests₁ : gapP A 0 m ⊆ gapP A o₁ m) (tests₂ : gapP A 0 m ⊆ gapP A o₂ m)
    (cut₁₀ : IsCut A (o₁ + (m + 1) - 1)) (cut₁₁ : IsCut A (o₁ + (m + 1) + n))
    (cut₂₀ : IsCut A (o₂ + (m + 1) - 1)) (cut₂₁ : IsCut A (o₂ + (m + 1) + n))
    (l₁ : o₁ + (m + 1) + n < N) (l₂ : o₂ + (m + 1) + n < N) (tn : m + 1 + n < N)
    (inputs : ∀ k : Fin (n + 1), m + 1 + k.val ∈ boundaryY A → o₂ + (m + 1) + k.val ∈ boundaryY A)
    (tests : ∀ k : Fin (n + 1), o₂ + (m + 1) + k.val ∈ boundaryX A → m + 1 + k.val ∈ boundaryX A)
    (τ0 : 0 < τ) (before : IsCut A (τ - 1)) (ιτ : ι ≤ τ)
    (ιi : i = (ι : ℤ)) (ιn : ι ≤ n + 1) (ιn' : ι ≤ n' + 1)
    {Q₁ Q₂ : Diagram} (hQ₁ : IsConnectedSkew Q₁) (hQ₂ : IsConnectedSkew Q₂) {M₁ M₂ : ℕ}
    (sp₁ : span Q₁ = M₁) (sp₂ : span Q₂ = M₂)
    (q₁ : Continues hA hQ₁ (o₁ + (m + 1)) τ n M₁)
    (q₂ : Continues hA hQ₂ (o₂ + (m + 1)) τ n M₂)
    (lead : uA hQ₂ τ ≠ uA hQ₁ τ)
    (vanish : ∀ w < ι, 0 < w →
      ∑ j ∈ range (w + 1), coeff (w - j) (uS hA)⁻¹ * (uA hQ₂ (τ + j) - uA hQ₁ (τ + j)) = 0)
    (short : ∀ w : Fin (n + 1), 0 < w.val → w.val < ι →
      ShortOpenings A (o₁ + (m + 1)) τ w.val ∧ ShortOpenings A (o₂ + (m + 1)) τ w.val)
    (g₁0 : 0 < g₁) (g₂0 : 0 < g₂)
    (turn₁₀ : IsCut (rotate A) (g₁ - 1)) (turn₁₁ : IsCut (rotate A) (g₁ + (κ + n')))
    (turn₂₀ : IsCut (rotate A) (g₂ - 1)) (turn₂₁ : IsCut (rotate A) (g₂ + (κ + n')))
    (k₁ : g₁ + (κ + n') < N) (k₂ : g₂ + (κ + n') < N)
    (s₁cut : IsCut (rotate A) (g₁ + κ - 1)) (s₂cut : IsCut (rotate A) (g₂ + κ - 1))
    (common : 0 < κ → gapS (rotate A) g₁ (κ - 1) = gapS (rotate A) g₂ (κ - 1) ∧
      gapP (rotate A) g₁ (κ - 1) = gapP (rotate A) g₂ (κ - 1))
    (before' : IsCut (rotate A) (τ - 1))
    {Q₁' Q₂' : Diagram} (hQ₁' : IsConnectedSkew Q₁') (hQ₂' : IsConnectedSkew Q₂') {M₁' M₂' : ℕ}
    (sp₁' : span Q₁' = M₁') (sp₂' : span Q₂' = M₂')
    (q₁' : Continues (isConnectedSkew_rotate hA) hQ₁' (g₁ + κ) τ n' M₁')
    (q₂' : Continues (isConnectedSkew_rotate hA) hQ₂' (g₂ + κ) τ n' M₂')
    (lead' : uA hQ₂' τ ≠ uA hQ₁' τ)
    (vanish' : ∀ w < ι, 0 < w →
      ∑ j ∈ range (w + 1), coeff (w - j) (uS (isConnectedSkew_rotate hA))⁻¹
        * (uA hQ₂' (τ + j) - uA hQ₁' (τ + j)) = 0)
    (short' : ∀ w : Fin (n' + 1), 0 < w.val → w.val < ι →
      ShortOpenings (rotate A) (g₁ + κ) τ w.val ∧ ShortOpenings (rotate A) (g₂ + κ) τ w.val)
    (reflected : ∀ j, e < j → j < t - R + i →
      C (c - R - (t - R + i + e - j) + (t + i)) (c - R - (t - R + i + e - j) + e)
          - C (b - (t - R + i + e - j) + (t + i)) (b - (t - R + i + e - j) + e)
        = C (c - R - j + (t + i)) (c - R - j + e) - C (b - j + (t + i)) (b - j + e))
    (incoming : ∀ x p, R < x → x < t → 0 < p → p < t - R → placementDiff C (c - R) b x p = 0)
    (placements : ∀ w : Fin (n + 1), 0 < w.val → w.val < ι → e < i - w.val →
      i - w.val ≠ t - R + e → ∃ y₁ y₂ : Fin (N + 1),
        (y₁.val : ℤ) + (i - w.val - e) = o₁ ∧ (y₂.val : ℤ) + (i - w.val - e) = o₂ ∧
        C (c - R + (t + w.val)) (c - R - (i - w.val - e))
          = kernelEntry hA hN (o₁ + (m + 1) + w.val) y₁.val ∧
        C (b + (t + w.val)) (b - (i - w.val - e))
          = kernelEntry hA hN (o₂ + (m + 1) + w.val) y₂.val)
    (he : 0 ≤ e) {j : ℤ} (lower : e < j) (upper : j < t - R + i) (off : ¬d ∣ i - j)
    (center : j ≠ t - R + e) :
    C (c - R - j + (t + i)) (c - R - j + e) = C (b - j + (t + i)) (b - j + e) := by
  have al : ∀ s, 0 < s → IsCut A (s - 1) → IsCut A (s + n) → s + n < N → ∀ w : Fin (n + 1),
      0 < w.val → ShortOpenings A s τ w.val → Aligned A s n τ w.val := fun s s0 c₀ c₁ sn w w0 h =>
    aligned_of_short hA hN s0 c₀ c₁ sn w0 (Nat.lt_succ_iff.1 w.isLt) τ0 h
  have al' : ∀ s, 0 < s → IsCut (rotate A) (s - 1) → IsCut (rotate A) (s + n') → s + n' < N →
      ∀ w : Fin (n' + 1), 0 < w.val → ShortOpenings (rotate A) s τ w.val →
        Aligned (rotate A) s n' τ w.val := fun s s0 c₀ c₁ sn w w0 h =>
    aligned_of_short (isConnectedSkew_rotate hA) (span_rotate.trans hN) s0 c₀ c₁ sn w0
      (Nat.lt_succ_iff.1 w.isLt) τ0 h
  have t₁ : IsCut (rotate A) (g₁ + κ + n') := by rwa [Nat.add_assoc]
  have t₂ : IsCut (rotate A) (g₂ + κ + n') := by rwa [Nat.add_assoc]
  exact short_window_row hA hN C b c d e t R i base₁ base₂ width h₁ h₂ fragment inputs₁ inputs₂
    tests₁ tests₂ cut₁₀ cut₁₁ cut₂₀ cut₂₁ l₁ l₂ tn inputs tests τ0 before ιτ ιi ιn ιn' hQ₁ hQ₂
    sp₁ sp₂ q₁ q₂ lead vanish
    (fun w w0 wi => ⟨al _ (by omega) cut₁₀ cut₁₁ l₁ w w0 (short w w0 wi).1,
      al _ (by omega) cut₂₀ cut₂₁ l₂ w w0 (short w w0 wi).2⟩)
    g₁0 g₂0 turn₁₀ turn₁₁ turn₂₀ turn₂₁ k₁ k₂ s₁cut s₂cut common before' hQ₁' hQ₂' sp₁' sp₂'
    q₁' q₂' lead' vanish'
    (fun w w0 wi => ⟨al' _ (by omega) s₁cut t₁ (by omega) w w0 (short' w w0 wi).1,
      al' _ (by omega) s₂cut t₂ (by omega) w w0 (short' w w0 wi).2⟩)
    reflected incoming placements he lower upper off center

end SkewExistenceAyb.LagMarker
