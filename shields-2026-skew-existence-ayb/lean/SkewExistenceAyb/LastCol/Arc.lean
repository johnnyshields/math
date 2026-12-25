/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingColumn.Consecutive

/-!
# The two ends of the column sum

The end of `subsec:column-law`: the hreflection of the summands of `eq:column-sum`, the value at
`h = -e` from the weighted identity obtained from `eq:force-identity`, and the lost arc
`eq:lost-arc`.
-/

namespace SkewExistenceAyb.LastCol

open Finset SkewExistenceAyb.Slab SkewExistenceAyb.ClosingColumn

variable {K : Type*} [Field K] [CharZero K] {b d c e z x i N : ℕ} {Q : ℕ → ZMod b → K}
  {w : ℕ → K}

omit [CharZero K] in
/-- **Reflection of `eq:column-sum`**: `Z_N(r - N - h) = Z_N(h)` with `r = c - e`, off the two
residues `h = r` and `h = -N`. -/
theorem closingSum_reflect (hQ : SlabLists b d c e Q) (hec : e ≤ c) (hN : N < b) {h : ZMod b}
    (hr : h ≠ ((c - e : ℕ) : ZMod b)) (hNh : h + (N : ZMod b) ≠ 0) :
    closingSum Q w N (((c - e : ℕ) : ZMod b) - N - h) = closingSum Q w N h := by
  unfold closingSum
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨hy0, hyN⟩ := mem_Ioc.1 hy
  have hrz : (((c : ℤ) - e : ℤ) : ZMod b) = ((c - e : ℕ) : ZMod b) := by
    push_cast [hec]
    ring
  have key : ∀ s : ZMod b, (b ∣ c - e + (N - y) → s ≠ ((c - e : ℕ) : ZMod b)) →
      Q (N - y) (((c - e : ℕ) : ZMod b) - ((N - y : ℕ) : ZMod b) - s) = -Q (N - y) s := by
    intro s hs
    rcases Nat.eq_zero_or_pos (N - y) with h0 | h0
    · rw [h0, Nat.cast_zero, sub_zero, ← hrz]
      exact hQ.lead_skew s
    · rw [← hrz]
      refine hQ.skew _ s h0 (by omega) ?_
      rintro ⟨h1, h2⟩
      rw [hrz] at h2
      refine hs ?_ h2
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast [hec] at h1 ⊢
      linear_combination h1
  have e1 : ((c - e : ℕ) : ZMod b) - N - h + y
      = ((c - e : ℕ) : ZMod b) - ((N - y : ℕ) : ZMod b) - h := by
    rw [Nat.cast_sub hyN]
    ring
  have e2 : ((c - e : ℕ) : ZMod b) - N - h
      = ((c - e : ℕ) : ZMod b) - ((N - y : ℕ) : ZMod b) - (h + y) := by
    rw [Nat.cast_sub hyN]
    ring
  rw [e1, key h (fun _ => hr), e2, key (h + y) ?_]
  · ring
  · intro hdvd heq
    refine hNh ?_
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_sub hyN] at hdvd
    linear_combination heq + hdvd

omit [CharZero K] in
/-- The weighted identity `∑_{l ≤ n} W[l] Z_{N-l}(l - e) = 0` with `W[0] = 1` and the terms at
`l > 0` already zero gives `Z_N(-e) = 0`. -/
theorem closingSum_eq_zero_of_weighted {n : ℕ} {W : ℕ → K} (hW : W 0 = 1)
    (id : ∑ l ∈ range (n + 1), W l * closingSum Q w (N - l) (((l : ℤ) - e : ℤ) : ZMod b) = 0)
    (real : ∀ l, 0 < l → l ≤ n →
      closingSum Q w (N - l) (((l : ℤ) - e : ℤ) : ZMod b) = 0) :
    closingSum Q w N (-(e : ZMod b)) = 0 := by
  rw [sum_eq_single 0] at id
  · simpa [hW] using id
  · intro l hl h0
    rw [real l (by omega) (by have := mem_range.1 hl; omega), mul_zero]
  · exact fun h => (h (mem_range.2 (by omega))).elim

omit [CharZero K] in
/-- **`eq:lost-arc`.**  At `N = x + i` with `x = c - (c mod z)` and `i < z`, the only residues
besides `r` and `-N` where `eq:column-sum` is not yet known to vanish are `h = -l` with
`e < l < i - (c mod z)`: the directions `eq:column-direction`, the hreflection and the value at
`h = -e` give all the others. -/
theorem closingSum_eq_zero_off_arc [NeZero b] (hQ : SlabLists b d c e Q) (hec : e ≤ c)
    (hex : e < x) (hxc : c = x + c % z) (hi : i < z)
    (hN : x + i < b) (hie : e + i < b) (H : ColumnDirections b c e z x Q w)
    (hends : closingSum Q w (x + i) (-(e : ZMod b)) = 0) {s : ZMod b}
    (hsr : s ≠ ((c - e : ℕ) : ZMod b)) (hsN : s + ((x + i : ℕ) : ZMod b) ≠ 0)
    (harc : ∀ l : ℕ, e < l → l + c % z < i → s ≠ -(l : ZMod b)) :
    closingSum Q w (x + i) s = 0 := by
  obtain ⟨R, hR⟩ : ∃ R, R = c % z := ⟨_, rfl⟩
  rw [← hR] at hxc harc
  have hrz : (((c : ℤ) - e : ℤ) : ZMod b) = ((c - e : ℕ) : ZMod b) := by
    push_cast [hec]
    ring
  -- the directions cover every residue off `[e, e + i - R]`, read as `s = -l`
  have direct : ∀ t : ZMod b, t ≠ ((c - e : ℕ) : ZMod b) → t + ((x + i : ℕ) : ZMod b) ≠ 0 →
      (∀ l : ℕ, e ≤ l → l + R ≤ e + i → t ≠ -(l : ZMod b)) → closingSum Q w (x + i) t = 0 := by
    intro t h1 h2 h3
    refine closingSum_eq_zero_of_directions H hex (hR ▸ hxc) hi (hrz ▸ h1) h2 fun j hj => ?_
    rw [← hR] at hj ⊢
    have := h3 (e + i - R - j) (by omega) (by omega)
    intro ht
    apply this
    rw [ht, show e + i - R - j = e + i - (R + j) by omega,
      Nat.cast_sub (by omega : R + j ≤ e + i)]
    push_cast
    ring
  by_cases h1 : ∀ l : ℕ, e ≤ l → l + R ≤ e + i → s ≠ -(l : ZMod b)
  · exact direct s hsr hsN h1
  push Not at h1
  obtain ⟨l, hl1, hl2, rfl⟩ := h1
  have hends' : l = e → closingSum Q w (x + i) (-(l : ZMod b)) = 0 := by
    rintro rfl
    exact hends
  by_cases hle : l = e
  · exact hends' hle
  rw [← closingSum_reflect hQ hec hN hsr hsN]
  have hrefl : ((c - e : ℕ) : ZMod b) - ((x + i : ℕ) : ZMod b) - -(l : ZMod b)
      = -((e + i - R - l : ℕ) : ZMod b) := by
    rw [show e + i - R - l = e + i - (R + l) by omega,
      Nat.cast_sub (by omega : R + l ≤ e + i), Nat.cast_sub hec]
    conv_lhs => rw [hxc]
    push_cast
    ring
  rw [hrefl]
  by_cases htop : l + R = i
  · rwa [show e + i - R - l = e by omega]
  have hli : i < l + R := by
    by_contra h
    exact harc l (by omega) (by omega) rfl
  refine direct _ ?_ ?_ fun l' h1' h2' heq => ?_
  · intro h
    rw [← hrefl] at h
    refine hsN ?_
    linear_combination -h
  · intro h
    rw [← hrefl] at h
    refine hsr ?_
    linear_combination -h
  · rw [neg_inj, ZMod.natCast_eq_natCast_iff] at heq
    have := heq.eq_of_lt_of_lt (by omega) (by omega)
    omega

end SkewExistenceAyb.LastCol
