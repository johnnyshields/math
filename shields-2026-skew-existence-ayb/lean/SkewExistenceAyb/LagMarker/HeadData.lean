/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.LagMarker.LongWhole

/-!
# The head data of `eq:four-inputs`

For `lem:short-window-row` of `shields-2026-skew-existence-ayb.tex`.  The initial fragment of a
word, ended by a cut, is a mask of excess one whose homogeneous line holds the initial unit, so it
adjusts the head of either window.  The two continuations of the common input below the date are
read from two words which agree with it there and carry the two gaps.
-/

namespace SkewExistenceAyb.LagMarker

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask SkewExistenceAyb.Forces
  SkewExistenceAyb.History
open PowerSeries (coeff)

variable {A Q : Diagram} {N m n s τ M : ℕ}

/-- **The initial fragment** `[0, m]`, ended by a cut, has excess one, positive initial segments,
and the initial unit on its homogeneous line. -/
theorem initial_fragment (hA : IsConnectedSkew A) (hN : span A = N) (cut : IsCut A m)
    (mN : m < N) :
    (gapS A 0 m).card = (gapP A 0 m).card + 1 ∧
      (∀ k, ((gapP A 0 m).filter (· ≤ k)).card ≤ ((gapS A 0 m).filter (· ≤ k)).card) ∧
      vec m (uS hA) ∈ homog (gapS A 0 m) (gapP A 0 m) := by
  have excess : ∀ k : Fin (m + 1), heightB A k.val
      = (((gapS A 0 m).filter (· ≤ k)).card : ℤ) - ((gapP A 0 m).filter (· ≤ k)).card := by
    intro k
    have km : k.val ≤ m := Nat.lt_succ_iff.1 k.isLt
    have card : ∀ s : Finset ℕ, ((univ.filter fun x : Fin (m + 1) => 0 + x.val ∈ s).filter
        (· ≤ k)).card = (s.filter (· ≤ k.val)).card := by
      intro s
      refine card_bij (fun x _ => x.val) (fun x hx => ?_) (fun a _ b _ e => Fin.ext e)
        fun y hy => ?_
      · rw [mem_filter, mem_filter] at hx
        rw [Nat.zero_add] at hx
        exact mem_filter.2 ⟨hx.1.2, Fin.le_def.1 hx.2⟩
      · obtain ⟨ys, yk⟩ := mem_filter.1 hy
        refine ⟨⟨y, by omega⟩, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩,
          Fin.le_def.2 yk⟩, rfl⟩
        change 0 + y ∈ s
        rwa [Nat.zero_add]
    unfold gapS gapP
    rw [card, card]
    exact heightB_eq_card hA (by omega)
  have all : ∀ s : Finset (Fin (m + 1)), s.filter (· ≤ Fin.last m) = s := fun s =>
    filter_true_of_mem fun x _ => Fin.le_last x
  refine ⟨?_, fun k => ?_, ?_⟩
  · have e := excess (Fin.last m)
    rw [Fin.val_last, cut.2, all, all] at e
    omega
  · have lt : k.val < span A := by
      have := k.isLt
      omega
    have p : 0 < heightB A k.val := (closedWord_wordX_wordY hA).height_pos _ lt
    have e := excess k
    omega
  · rw [mem_homog]
    refine ⟨fun k hk => ?_, fun p hp => ?_⟩
    · have nY : k.val ∉ boundaryY A := fun c => hk (mem_filter.2 ⟨mem_univ _, by
        rwa [Nat.zero_add]⟩)
      change coeff k.val (uS hA) = 0
      rw [uS, PowerSeries.coeff_mk, (isInput_uA hA).support _ nY]
    · have pX : p.val ∈ boundaryX A := by
        have := (mem_filter.1 hp).2
        rwa [Nat.zero_add] at this
      rw [heatSquare_eq_toep, toep_mulVec_vec, vec, coeff_hS_mul_uS]
      exact vA_test hA pX (by
        have := p.isLt
        omega)

/-- The word `Q` continues the input of `A` below `τ` along the gap of `A` at `s`: the two inputs
agree below `τ`, and the gap of `Q` at `τ` has the labels of the gap of `A` at `s`. -/
structure Continues (hA : IsConnectedSkew A) {Q : Diagram} (hQ : IsConnectedSkew Q)
    (s τ n M : ℕ) : Prop where
  low : ∀ k < τ, uA hQ k = uA hA k
  cut_before : IsCut Q (τ - 1)
  cut_after : IsCut Q (τ + n)
  room : τ + n < M
  inputs : gapS Q τ n = gapS A s n
  tests : gapP Q τ n = gapP A s n

/-- **The continuation on a gap** is the input of the continuing word past `τ`. -/
theorem continuation_of_word (hA : IsConnectedSkew A) (hQ : IsConnectedSkew Q)
    (sQ : span Q = M) (s0 : 0 < s) (cut₀ : IsCut A (s - 1)) (cut₁ : IsCut A (s + n)) (τ0 : 0 < τ)
    (q : Continues hA hQ s τ n M) (k : Fin (n + 1)) :
    ((gapMask hA s0 cut₀ cut₁).inverse *ᵥ fun l => postForce (uS hA) τ l.val) k
      = -uA hQ (τ + k.val) := by
  set W := gapMask hQ τ0 q.cut_before q.cut_after with hW
  have same : (gapMask hA s0 cut₀ cut₁).inverse = W.inverse := by
    refine W.eq_inverse ?_
    have h := (gapMask hA s0 cut₀ cut₁).isPaddedInverse
    have eS : W.S = (gapMask hA s0 cut₀ cut₁).S := q.inputs
    have eP : W.P = (gapMask hA s0 cut₀ cut₁).P := q.tests
    rwa [eS, eP]
  have force : (fun l : Fin (n + 1) => postForce (uS hA) τ l.val)
      = -fun l : Fin (n + 1) => -postForce (uS hQ) τ l.val := by
    funext l
    rw [Pi.neg_apply, neg_neg]
    unfold postForce
    refine sum_congr rfl fun j hj => ?_
    rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, q.low j (mem_range.1 hj)]
  have cont := unit_continues hQ (t := τ) (m := n) (N := M) q.room sQ W
    (fun k hk => mem_filter.2 ⟨mem_univ _, hk⟩) (fun k hk => (mem_filter.1 hk).2) k
  rw [same, force, mulVec_neg, Pi.neg_apply, cont, uS, PowerSeries.coeff_mk]

variable (hA : IsConnectedSkew A) (hN : span A = N)

include hN in
/-- **`lem:short-window-row`** with the head data of `eq:four-inputs`.  The adjusting mask is the
initial fragment `[0, m]` of the word, each window has its inputs among those of the fragment and
its tests containing them, and `Θ` is read from two words `Q₁`, `Q₂` which continue the input of
`A` below `τ` along the two gaps: `Θ_{τ+w} = [z^w] (a₂ - a₁) / u`, `aᵢ(j) = U_{Qᵢ}[τ + j]`.  It is
assumed to vanish for `0 < w < ι` and not at `w = 0`. -/
theorem short_window_row_of_words (C : ℤ → ℤ → HField) (b c d e t R i : ℤ) {o₁ o₂ m n τ ι : ℕ}
    (h₁ : o₁ + m < N) (h₂ : o₂ + m < N)
    (fragment : IsCut A m)
    (inputs₁ : gapS A o₁ m ⊆ gapS A 0 m) (inputs₂ : gapS A o₂ m ⊆ gapS A 0 m)
    (tests₁ : gapP A 0 m ⊆ gapP A o₁ m) (tests₂ : gapP A 0 m ⊆ gapP A o₂ m)
    (cut₁₀ : IsCut A (o₁ + (m + 1) - 1)) (cut₁₁ : IsCut A (o₁ + (m + 1) + n))
    (cut₂₀ : IsCut A (o₂ + (m + 1) - 1)) (cut₂₁ : IsCut A (o₂ + (m + 1) + n))
    (g₁ : o₁ + (m + 1) + n < N) (g₂ : o₂ + (m + 1) + n < N) (tn : m + 1 + n < N)
    (inputs : ∀ k : Fin (n + 1), m + 1 + k.val ∈ boundaryY A → o₂ + (m + 1) + k.val ∈ boundaryY A)
    (tests : ∀ k : Fin (n + 1), o₂ + (m + 1) + k.val ∈ boundaryX A → m + 1 + k.val ∈ boundaryX A)
    (τ0 : 0 < τ) (before : IsCut A (τ - 1)) (ιτ : ι ≤ τ)
    (ιi : i = (ι : ℤ)) (ιn : ι ≤ n + 1)
    {Q₁ Q₂ : Diagram} (hQ₁ : IsConnectedSkew Q₁) (hQ₂ : IsConnectedSkew Q₂) {M₁ M₂ : ℕ}
    (sp₁ : span Q₁ = M₁) (sp₂ : span Q₂ = M₂)
    (q₁ : Continues hA hQ₁ (o₁ + (m + 1)) τ n M₁)
    (q₂ : Continues hA hQ₂ (o₂ + (m + 1)) τ n M₂)
    (lead : uA hQ₂ τ ≠ uA hQ₁ τ)
    (vanish : ∀ w < ι, 0 < w →
      ∑ j ∈ range (w + 1), coeff (w - j) (uS hA)⁻¹ * (uA hQ₂ (τ + j) - uA hQ₁ (τ + j)) = 0)
    (aligned : ∀ w : Fin (n + 1), 0 < w.val → w.val < ι →
      Aligned A (o₁ + (m + 1)) n τ w.val ∧ Aligned A (o₂ + (m + 1)) n τ w.val)
    (reflected : ∀ j, e < j → j < t - R + i →
      C (c - R - (t - R + i + e - j) + (t + i)) (c - R - (t - R + i + e - j) + e)
          - C (b - (t - R + i + e - j) + (t + i)) (b - (t - R + i + e - j) + e)
        = C (c - R - j + (t + i)) (c - R - j + e) - C (b - j + (t + i)) (b - j + e))
    (incoming : ∀ x p, R < x → x < t → 0 < p → p < t - R → placementDiff C (c - R) b x p = 0)
    (placements : ∀ w : Fin (n + 1), 0 < w.val → w.val < ι → e < i - w.val →
      i - w.val ≠ t - R + e → ∃ (p : ℕ) (y₁ y₂ : Fin (N + 1)),
        y₁.val + p = o₁ ∧ y₂.val + p = o₂ ∧
        (∀ k, 1 ≤ k → backInput hA hN o₁ y₁ k = backInput hA hN o₂ y₂ k) ∧
        C (c - R + (t + w.val)) (c - R - (i - w.val - e))
          = kernelEntry hA hN (o₁ + (m + 1) + w.val) y₁.val ∧
        C (b + (t + w.val)) (b - (i - w.val - e))
          = kernelEntry hA hN (o₂ + (m + 1) + w.val) y₂.val)
    (he : 0 ≤ e) {j : ℤ} (lower : e < j) (upper : j < t - R + i) (off : ¬d ∣ i - j)
    (center : j ≠ t - R + e) :
    C (c - R - j + (t + i)) (c - R - j + e) = C (b - j + (t + i)) (b - j + e) := by
  obtain ⟨total, weak, unit⟩ := initial_fragment hA hN fragment (show m < N by omega)
  have c₁ := continuation_of_word hA hQ₁ sp₁ (by omega) cut₁₀ cut₁₁ τ0 q₁
  have c₂ := continuation_of_word hA hQ₂ sp₂ (by omega) cut₂₀ cut₂₁ τ0 q₂
  refine short_window_row_of_aligned hA hN C b c d e t R i h₁ h₂ total weak unit inputs₁ inputs₂
    tests₁ tests₂ cut₁₀ cut₁₁ cut₂₀ cut₂₁ g₁ g₂ tn inputs tests τ0 before ιτ ιi ιn
    (fun eq => ?_) (fun w w0 wi => ?_) aligned reflected incoming placements he lower upper off
    center
  · have a := c₁ 0
    have b' := c₂ 0
    simp only [Fin.val_zero, Nat.add_zero] at a b'
    exact lead (neg_injective (by rw [← b', ← a, eq]))
  · have v := vanish w.val wi w0
    have expand : ∀ a : Fin (n + 1) → HField,
        (toep n (uS hA)⁻¹ *ᵥ a) w
          = ∑ j ∈ range (w.val + 1), coeff (w.val - j) (uS hA)⁻¹
              * (if h : j < n + 1 then a ⟨j, h⟩ else 0) := by
      intro a
      have e : a = fun k : Fin (n + 1) => (fun j => if h : j < n + 1 then a ⟨j, h⟩ else 0) k.val :=
        funext fun k => by simp [k.isLt]
      conv_lhs => rw [e]
      exact toep_mulVec_range _ (fun j => if h : j < n + 1 then a ⟨j, h⟩ else 0) w
    rw [expand, expand, ← sub_eq_zero, ← sum_sub_distrib]
    have term : ∀ j ∈ range (w.val + 1), ∀ (x y : HField),
        coeff (w.val - j) (uS hA)⁻¹ * x - coeff (w.val - j) (uS hA)⁻¹ * y
          = -(coeff (w.val - j) (uS hA)⁻¹ * (y - x)) := fun _ _ x y => by ring
    rw [sum_congr rfl fun j hj => term j hj _ _, sum_neg_distrib, neg_eq_zero]
    have vals : ∀ j ∈ range (w.val + 1), j < n + 1 := fun j hj => by
      have := mem_range.1 hj
      have := w.isLt
      omega
    refine Eq.trans (sum_congr rfl fun j hj => ?_) v
    rw [dite_eq_left (vals j hj), dite_eq_left (vals j hj), c₁ ⟨j, vals j hj⟩, c₂ ⟨j, vals j hj⟩]
    ring

end SkewExistenceAyb.LagMarker
