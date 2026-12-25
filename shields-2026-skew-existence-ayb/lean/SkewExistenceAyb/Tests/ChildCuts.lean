/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Tests.HeadCuts
import SkewExistenceAyb.Boundary.Width

/-!
# The cuts between heads and slabs inside a matched item

A slab domain is the word of a matched item, with its own comparison.  Its gauges are one below
order `b`, so its inputs agree there with those of the outer word, and a cut of the outer word
before position `b` (at either end) is a cut of the item word.  These are the end cuts that
`headCuts_of_confined` asks of the item comparison.

* `uA_eq_of_nu`, `uA_rotate_eq_of_mu`: the low inputs of the item word.
* `isCut_child`: a cut at `b - 1` passes to a word with the same inputs below `b`.
* `headCuts_of_matched`: `HeadCuts` for the item word.
-/

namespace SkewExistenceAyb.Tests

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements
  SkewExistenceAyb.Slab SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

variable {N a l b c : ℕ} {F G D D' : Diagram} {h : Coequal F G N}

/-- A gauge which is one below order `b` leaves the inputs below `b` unchanged. -/
lemma coeff_of_ratio {P Q : PowerSeries HField} (hQ : PowerSeries.constantCoeff Q ≠ 0)
    (one : PowerSeries.constantCoeff (P * Q⁻¹) = 1)
    (gauge : ∀ s, 0 < s → s < b → coeff s (P * Q⁻¹) = 0) {k : ℕ} (hk : k < b) :
    coeff k P = coeff k Q := by
  have e : P = P * Q⁻¹ * Q := by rw [mul_assoc, PowerSeries.inv_mul_cancel _ hQ, mul_one]
  conv_lhs => rw [e]
  rw [PowerSeries.coeff_mul,
    Finset.sum_eq_single_of_mem (0, k) (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add k))]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, one, one_mul]
  · rintro ⟨i, j⟩ m ne
    have m' := Finset.HasAntidiagonal.mem_antidiagonal.1 m
    have i0 : i ≠ 0 := fun z => ne (by
      have jk : j = k := by omega
      rw [z, jk])
    change coeff i (P * Q⁻¹) * coeff j Q = 0
    rw [gauge i (Nat.pos_of_ne_zero i0) (by omega), zero_mul]

/-- **The inputs of the item word below `b`** are those of the outer word. -/
theorem uA_eq_of_nu (M : Matched (D := D) (D' := D') h a l)
    (ν1 : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0) :
    ∀ k < b, uA M.left.connected k = uA h.left k := by
  intro k hk
  have := coeff_of_ratio (b := b) (P := uS M.left.connected) (Q := uS h.left)
    (constantCoeff_uS _) (constantCoeff_nu M.left h.left).1 ν1 hk
  simpa only [uS, PowerSeries.coeff_mk] using this

/-- The same for the turned words. -/
theorem uA_rotate_eq_of_mu (M : Matched (D := D) (D' := D') h a l)
    (μ1 : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0) :
    ∀ k < b, uA (isConnectedSkew_rotate M.left.connected) k
      = uA (isConnectedSkew_rotate h.left) k := by
  intro k hk
  have := coeff_of_ratio (b := b) (P := uS (isConnectedSkew_rotate M.left.connected))
    (Q := uS (isConnectedSkew_rotate h.left)) (constantCoeff_uS _)
    (constantCoeff_nu M.left h.left).2 μ1 hk
  simpa only [uS, PowerSeries.coeff_mk] using this

/-- **A cut before position `b` passes** to a shorter word with the same inputs below `b`. -/
theorem isCut_child {A E : Diagram} (hA : IsConnectedSkew A) (hE : IsConnectedSkew E)
    (hAN : span A = N) (hEl : span E = l) (lN : l < N) (b0 : 0 < b) (bl : b ≤ l)
    (u : ∀ k < b, uA hE k = uA hA k) (cut : IsCut A (b - 1)) : IsCut E (b - 1) := by
  refine ⟨by omega, ?_⟩
  by_contra hne
  obtain ⟨s, w, D₀, hD₀, pos, sk, ks⟩ := exists_item_cover hE (by omega) hne
  have el : s + w < l := hEl ▸ hD₀.lt_span
  have itemA := ((items_of_strip hA hAN hE hEl lN bl u (a := s) (e := s + w)
    (by omega)).2 pos el).1
  have := itemA.above (b - 1) sk ks
  change 1 < heightB A (b - 1) at this
  rw [cut.2] at this
  exact lt_irrefl _ this

/-- **The heads are separated in the item word.**  `M` is a matched item of span `l = c` mod `b`
with gauges one below `b`; the outer word is cut before position `b` at both ends; the item
comparison is confined; and no proper item of the item word is wider than `b + c` or an aligned
leaf. -/
theorem headCuts_of_matched [NeZero b] (M : Matched (D := D) (D' := D') h a l)
    (ν1 : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (μ1 : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0)
    (hcb : c < b) (hlc : (l : ZMod b) = c) (long : 2 * b + c ≤ l)
    (cut : IsCut F (b - 1)) (rcut : IsCut (rotate F) (b - 1))
    (conf : Confined M.coequal b c)
    (narrow : ∀ s w, IsPositiveItem (wordX D) (wordY D) s (s + w) → s + w < l →
      w ≤ b + c ∧ (b ∣ s → w ≠ b + c)) :
    HeadCuts D l b c := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have lN : l < N := by
    have := M.lt_top
    omega
  have cutD : IsCut D (b - 1) := isCut_child h.left M.left.connected h.span_left
    M.left.span_eq lN b0 (by omega) (uA_eq_of_nu M ν1) cut
  have rcutD : IsCut (rotate D) (b - 1) := isCut_child (isConnectedSkew_rotate h.left)
    (isConnectedSkew_rotate M.left.connected) (span_rotate.trans h.span_left)
    (span_rotate.trans M.left.span_eq) lN b0 (by omega) (uA_rotate_eq_of_mu M μ1) rcut
  exact headCuts_of_confined M.coequal conf hcb hlc cutD rcutD dvd_rfl dvd_rfl le_rfl le_rfl
    (by omega) (by omega) narrow

end SkewExistenceAyb.Tests
