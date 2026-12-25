/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.LagMarker.Turned

/-!
# `lem:short-window-row`, with the common negative input

For `shields-2026-skew-existence-ayb.tex`.  The turned gaps at the two bases have a common
beginning, and the two remaining turned gaps satisfy the two conditions on `Θ` for the turned word.
The turned comparison then gives the common negative input, and `lem:short-window-row` follows with
the head data read from words.
-/

namespace SkewExistenceAyb.LagMarker

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask SkewExistenceAyb.Forces
  SkewExistenceAyb.History
open PowerSeries (coeff)

variable {A : Diagram} {N n s₁ s₂ τ ι : ℕ}

/-- **Equal compensated rows of two gaps, from words.**  `Qᵢ` continues the input of `A` below `τ`
along the gap at `sᵢ`.  If `Θ_τ ≠ 0`, `Θ_{τ+w} = 0` for `0 < w < ι` and the gaps are aligned,
then the compensated rows of the two gaps agree at every `0 < w < ι`. -/
theorem rows_of_words (hA : IsConnectedSkew A) (hN : span A = N) (s₁0 : 0 < s₁) (s₂0 : 0 < s₂)
    (cut₁₀ : IsCut A (s₁ - 1)) (cut₁₁ : IsCut A (s₁ + n))
    (cut₂₀ : IsCut A (s₂ - 1)) (cut₂₁ : IsCut A (s₂ + n))
    (g₁ : s₁ + n < N) (g₂ : s₂ + n < N)
    (τ0 : 0 < τ) (before : IsCut A (τ - 1)) (ιτ : ι ≤ τ)
    {Q₁ Q₂ : Diagram} (hQ₁ : IsConnectedSkew Q₁) (hQ₂ : IsConnectedSkew Q₂) {M₁ M₂ : ℕ}
    (sp₁ : span Q₁ = M₁) (sp₂ : span Q₂ = M₂)
    (q₁ : Continues hA hQ₁ s₁ τ n M₁) (q₂ : Continues hA hQ₂ s₂ τ n M₂)
    (lead : uA hQ₂ τ ≠ uA hQ₁ τ)
    (vanish : ∀ w < ι, 0 < w →
      ∑ j ∈ range (w + 1), coeff (w - j) (uS hA)⁻¹ * (uA hQ₂ (τ + j) - uA hQ₁ (τ + j)) = 0)
    (aligned : ∀ w : Fin (n + 1), 0 < w.val → w.val < ι →
      Aligned A s₁ n τ w.val ∧ Aligned A s₂ n τ w.val)
    (w : Fin (n + 1)) (w0 : 0 < w.val) (wi : w.val < ι) :
    postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w 0
      = postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w 0 := by
  have c₁ := continuation_of_word hA hQ₁ sp₁ s₁0 cut₁₀ cut₁₁ τ0 q₁
  have c₂ := continuation_of_word hA hQ₂ sp₂ s₂0 cut₂₀ cut₂₁ τ0 q₂
  have hu : ∀ k < τ, coeff k (uS hA) ∈ lettersBefore τ := by
    obtain ⟨P, hP, hPs, -, hPu⟩ := exists_prefix hA before
    intro k hk a ha
    rw [uS, PowerSeries.coeff_mk, ← hPu k (by omega)]
    exact dh_uA hP (by omega) k
  have lead' : ((gapMask hA s₂0 cut₂₀ cut₂₁).inverse *ᵥ fun l => postForce (uS hA) τ l.val) 0
      ≠ ((gapMask hA s₁0 cut₁₀ cut₁₁).inverse *ᵥ fun l => postForce (uS hA) τ l.val) 0 := by
    intro eq
    have a := c₁ 0
    have b := c₂ 0
    simp only [Fin.val_zero, Nat.add_zero] at a b
    exact lead (neg_injective (by rw [← b, ← a, eq]))
  have scalar : ∀ w : Fin (n + 1), 0 < w.val → w.val < ι →
      (toep n (uS hA)⁻¹ *ᵥ ((gapMask hA s₂0 cut₂₀ cut₂₁).inverse
          *ᵥ fun l => postForce (uS hA) τ l.val)) w
        = (toep n (uS hA)⁻¹ *ᵥ ((gapMask hA s₁0 cut₁₀ cut₁₁).inverse
          *ᵥ fun l => postForce (uS hA) τ l.val)) w := by
    intro w w0 wi
    have v := vanish w.val wi w0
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
  have ends := gap_rows_end hA hN s₁0 s₂0 cut₁₀ cut₁₁ cut₂₀ cut₂₁ g₁ g₂ τ0 before w (by omega)
    lead' (scalar w w0 wi) (aligned w w0 wi).1 (aligned w w0 wi).2
  have eq := (short_window_gap_rows hA s₁0 s₂0 cut₁₀ cut₁₁ cut₂₀ cut₂₁ τ0 hu ιτ lead' scalar
    (fun w w0 wi => gap_rows_end hA hN s₁0 s₂0 cut₁₀ cut₁₁ cut₂₀ cut₂₁ g₁ g₂ τ0 before w
      (by omega) lead' (scalar w w0 wi) (aligned w w0 wi).1 (aligned w w0 wi).2) w w0 wi).1
  rwa [stopPostRow_eq, stopPostRow_eq] at eq

variable (hA : IsConnectedSkew A) (hN : span A = N)

include hN in
/-- **The common negative input** of `subsec:two-jump-raw` at distance `p` from the two bases
`oᵢ`.  The turned gaps start at `gᵢ = N + 1 - oᵢ`, begin with the same `κ` positions, and the two
remaining turned gaps satisfy the conditions on `Θ`.  The distance `p = κ + 1`, the centre, is
excluded. -/
theorem backInput_common {o₁ o₂ g₁ g₂ κ : ℕ} (base₁ : g₁ + o₁ = N + 1) (base₂ : g₂ + o₂ = N + 1)
    (g₁0 : 0 < g₁) (g₂0 : 0 < g₂)
    (cut₁₀ : IsCut (rotate A) (g₁ - 1)) (cut₁₁ : IsCut (rotate A) (g₁ + (κ + n)))
    (cut₂₀ : IsCut (rotate A) (g₂ - 1)) (cut₂₁ : IsCut (rotate A) (g₂ + (κ + n)))
    (h₁ : g₁ + (κ + n) < N) (h₂ : g₂ + (κ + n) < N)
    (s₁cut : IsCut (rotate A) (g₁ + κ - 1)) (s₂cut : IsCut (rotate A) (g₂ + κ - 1))
    (common : 0 < κ → gapS (rotate A) g₁ (κ - 1) = gapS (rotate A) g₂ (κ - 1) ∧
      gapP (rotate A) g₁ (κ - 1) = gapP (rotate A) g₂ (κ - 1))
    (τ0 : 0 < τ) (before : IsCut (rotate A) (τ - 1)) (ιτ : ι ≤ τ) (ιn : ι ≤ n + 1)
    {Q₁ Q₂ : Diagram} (hQ₁ : IsConnectedSkew Q₁) (hQ₂ : IsConnectedSkew Q₂) {M₁ M₂ : ℕ}
    (sp₁ : span Q₁ = M₁) (sp₂ : span Q₂ = M₂)
    (q₁ : Continues (isConnectedSkew_rotate hA) hQ₁ (g₁ + κ) τ n M₁)
    (q₂ : Continues (isConnectedSkew_rotate hA) hQ₂ (g₂ + κ) τ n M₂)
    (lead : uA hQ₂ τ ≠ uA hQ₁ τ)
    (vanish : ∀ w < ι, 0 < w →
      ∑ j ∈ range (w + 1), coeff (w - j) (uS (isConnectedSkew_rotate hA))⁻¹
        * (uA hQ₂ (τ + j) - uA hQ₁ (τ + j)) = 0)
    (aligned : ∀ w : Fin (n + 1), 0 < w.val → w.val < ι →
      Aligned (rotate A) (g₁ + κ) n τ w.val ∧ Aligned (rotate A) (g₂ + κ) n τ w.val)
    {p : ℕ} (p0 : 0 < p) (pι : p < ι) (center : p ≠ κ + 1)
    (y₁ y₂ : Fin (N + 1)) (p₁ : y₁.val + p = o₁) (p₂ : y₂.val + p = o₂)
    (k : ℕ) (k1 : 1 ≤ k) :
    backInput hA hN o₁ y₁ k = backInput hA hN o₂ y₂ k := by
  have hB := isConnectedSkew_rotate hA
  have hBN : span (rotate A) = N := span_rotate.trans hN
  have eo₁ : o₁ = N + 1 - g₁ := by omega
  have eo₂ : o₂ = N + 1 - g₂ := by omega
  subst eo₁ eo₂
  have pG : p ≤ κ + n + 1 := by omega
  rw [backInput_eq_turned (G := κ + n) hA hN g₁0 cut₁₀ cut₁₁ h₁ p0 pG y₁ p₁ k k1,
    backInput_eq_turned (G := κ + n) hA hN g₂0 cut₂₀ cut₂₁ h₂ p0 pG y₂ p₂ k k1]
  split_ifs with hk
  swap
  · rfl
  have assoc₁ : IsCut (rotate A) (g₁ + κ + n) := by rwa [Nat.add_assoc]
  have assoc₂ : IsCut (rotate A) (g₂ + κ + n) := by rwa [Nat.add_assoc]
  refine rows_of_common_beginning (k := κ) (n := n) hB hBN g₁0 g₂0 cut₁₀ cut₁₁ cut₂₀ cut₂₁
    h₁ h₂ s₁cut s₂cut assoc₁ assoc₂ common _ ⟨p - 1, by omega⟩ (fun w e => ?_) _
  have e' : p - 1 = κ + w.val := e
  exact rows_of_words hB hBN (s₁ := g₁ + κ) (s₂ := g₂ + κ) (by omega) (by omega) s₁cut assoc₁
    s₂cut assoc₂ (by omega) (by omega) τ0 before ιτ hQ₁ hQ₂ sp₁ sp₂ q₁ q₂ lead vanish aligned
    w (by omega) (by omega) ▸ rfl

include hN in
/-- **`lem:short-window-row`**: the common negative input is derived.  The table `C` is read at the
two placements on the gaps of the word; `oᵢ` are the two bases and `gᵢ = N + 1 - oᵢ` the starts of
the turned gaps, which begin with the same `κ = t - R - 1` positions.  `Q₁`, `Q₂` continue the
word, and `Q₁'`, `Q₂'` its turn, along the two gaps; `Θ_τ ≠ 0` (`lead`) and `Θ_{τ+w} = 0` for
`0 < w < i` (`vanish`) are asked of both.  Then at every loss `e < j < t - R + i`, `j ≠ t - R + e`,
`d ∤ i - j`, the increment vanishes. -/
theorem short_window_row (C : ℤ → ℤ → HField) (b c d e t R i : ℤ)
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
    (aligned : ∀ w : Fin (n + 1), 0 < w.val → w.val < ι →
      Aligned A (o₁ + (m + 1)) n τ w.val ∧ Aligned A (o₂ + (m + 1)) n τ w.val)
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
    (aligned' : ∀ w : Fin (n' + 1), 0 < w.val → w.val < ι →
      Aligned (rotate A) (g₁ + κ) n' τ w.val ∧ Aligned (rotate A) (g₂ + κ) n' τ w.val)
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
  refine short_window_row_of_words hA hN C b c d e t R i h₁ h₂ fragment inputs₁ inputs₂ tests₁
    tests₂ cut₁₀ cut₁₁ cut₂₀ cut₂₁ l₁ l₂ tn inputs tests τ0 before ιτ ιi ιn hQ₁ hQ₂ sp₁ sp₂ q₁
    q₂ lead vanish aligned reflected incoming (fun w w0 wi ew wn => ?_) he lower upper off center
  obtain ⟨y₁, y₂, p₁, p₂, e₁, e₂⟩ := placements w w0 wi ew wn
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = i - w.val - e := ⟨(i - w.val - e).toNat, by omega⟩
  have q₁'' : y₁.val + p = o₁ := by omega
  have q₂'' : y₂.val + p = o₂ := by omega
  exact ⟨p, y₁, y₂, q₁'', q₂'', fun k k1 => backInput_common hA hN base₁ base₂ g₁0 g₂0 turn₁₀
    turn₁₁ turn₂₀ turn₂₁ k₁ k₂ s₁cut s₂cut common τ0 before' ιτ ιn' hQ₁' hQ₂' sp₁' sp₂' q₁' q₂'
    lead' vanish' aligned' (p := p) (by omega) (by omega) (by omega) y₁ y₂ q₁'' q₂'' k k1,
    e₁, e₂⟩

end SkewExistenceAyb.LagMarker
