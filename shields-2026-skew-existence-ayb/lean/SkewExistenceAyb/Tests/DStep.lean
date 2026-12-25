/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Tests.Core
import SkewExistenceAyb.FullDiagonal.DomainEntry

/-!
# `prop:upper-chain` on the smallest-domain entries, `d < b`: the reduction

The descent on the differences of the smallest-domain entries translated by `b`.  They vanish at
reaches above `b + c`, so no end items, cuts or periodicity of the word's arms enter: the
confinement at every positive reach follows from the identities of the descent on these
differences, which are hypotheses here.

* `domDiff`: the differences.
* `domDiff_confined`: `eq:nested-intervals` for them.
-/

namespace SkewExistenceAyb.Tests

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements
  SkewExistenceAyb.Slab SkewExistenceAyb.FullDiagonal SkewGluing SkewRestorationClock.Words

variable {l b c d : ℕ} {A : Diagram} {F : ℕ → ZMod b → HField}

/-- The difference of the smallest-domain entry of width `g = b + c` at `(y, y + T)` and its
translate by `b`, on the starts `0 < y`, `y + b + T < l`; zero elsewhere. -/
noncomputable def domDiff (hA : IsConnectedSkew A) (l b c : ℕ) (T y : ℕ) : HField :=
  if 0 < y ∧ y + b + T < l then
    domEntry (b + c) A hA y (y + T) - domEntry (b + c) A hA (y + b) (y + b + T)
  else 0

lemma domDiff_supp {hA : IsConnectedSkew A} (T y : ℕ) (h : domDiff hA l b c T y ≠ 0) :
    Short.Valid l b T y := by
  unfold domDiff at h
  split_ifs at h with v
  · exact v
  · exact absurd rfl h

/-- Above the reach `b + c` the differences vanish. -/
lemma domDiff_reach {hA : IsConnectedSkew A} (hl : span A = l) {T y : ℕ}
    (h : domDiff hA l b c T y ≠ 0) : T ≤ b + c := by
  by_contra big
  refine h ?_
  unfold domDiff
  split_ifs with v
  · rw [domEntry_large hA (by omega) (by omega), domEntry_large hA (by omega) (by omega),
      sub_zero]
  · rfl

/-- **`eq:nested-intervals` for the smallest-domain differences**, at every reach `T > 0`, from
the identities of the descent on them: the upper law for them and for the turned ones, the line at
two private endpoints, representatives with margins `b`, the identity at the starts below `b` of
the exceptional progression, and two equal entries on it. -/
theorem domDiff_confined [NeZero d] [NeZero b] {hdb : d ∣ b}
    {B : ZMod d → HField} (L : ListsZero hdb B F c) (hdb' : d < b) (hcb : c < b)
    (hA : IsConnectedSkew A) (hl : span A = l) (hlc : (l : ZMod b) = c)
    (refl : ∀ i < b, ∀ w : ZMod b, F i ((c : ZMod b) + i - w) = -F i w)
    {U : ℕ} (hbU : b ≤ U)
    (law₁ : Short.UpperLaw 0 l b d U F (domDiff hA l b c))
    (law₂ : Short.UpperLaw 0 l b d U F (Short.flip l b (domDiff hA l b c)))
    (line : Short.LineAll 0 c l b B (domDiff hA l b c))
    (rep : Short.Represented2 0 l b c (b + c) (domDiff hA l b c))
    (low0₁ : Short.LowStarts (d := d) 0 c l b U F (domDiff hA l b c) (domDiff hA l b c))
    (low0₂ : Short.LowStarts (d := d) 0 c l b U F (domDiff hA l b c)
      (Short.flip l b (domDiff hA l b c)))
    (twin : ∀ T, 0 < T → T ≤ b + c → T + 3 * b ≤ l → 2 * (c % d) = d → (T : ZMod d) = c →
      ∃ y k, 0 < k ∧ 0 < y ∧ y + k * b + T < l ∧ (y : ZMod d) = c ∧
        domEntry (b + c) A hA y (y + T)
          = domEntry (b + c) A hA (y + k * b) (y + k * b + T))
    {D : ℕ} (hD : Grid c d F D) (y T : ℕ) (hy : 0 < y) (hyl : y + b + T < l) (hT : 0 < T)
    (hne : domEntry (b + c) A hA y (y + T)
      ≠ domEntry (b + c) A hA (y + b) (y + b + T)) :
    (∃ (D' : ℕ) (_ : D' ∣ b), Grid c d F D' ∧ D' ∣ D ∧ T = c % D' ∧ (y : ZMod D') = 0) ∨
      (c % D < T ∧ D ∣ b ∧ (y : ZMod D) = 0 ∧ (T : ZMod D) = c) := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  set Δ := domDiff hA l b c with hΔ
  have supp : ∀ T y, Δ T y ≠ 0 → Short.Valid l b T y := fun T y => domDiff_supp T y
  have val : ∀ T y, Short.Valid l b T y → Δ T y
      = domEntry (b + c) A hA y (y + T) - domEntry (b + c) A hA (y + b) (y + b + T) :=
    fun T y v => ite_eq_left v
  -- the descent at `d`
  have base : ∀ T, 0 < T → Short.CompAt d c Δ T := by
    intro T hT'
    refine Short.compared_two (U := U) L hdb' (by omega) hlc supp
      (fun T x r hT hx hp hq ih =>
        law₁ hdb dvd_rfl T x r hT hx hp hq fun R z hR hz => (ih R hR).zero z (Or.inl hz))
      (fun T x r hT hx hp hq ih =>
        law₂ hdb dvd_rfl T x r hT hx hp hq fun R z hR hz => (ih R hR).zero z (Or.inl hz))
      (fun T x r hT hx hp hq hvan _ => law₁ hdb dvd_rfl T x r hT hx hp hq hvan)
      (fun T x r hT hx hp hq hvan _ => law₂ hdb dvd_rfl T x r hT hx hp hq hvan)
      line (Tm := b + c) rep
      (fun R hR z hne' => absurd (domDiff_reach hl hne') (by omega))
      (fun T y => domEntry (b + c) A hA y (y + T)) val low0₁ low0₂ twin T hT'
  have gridAll := Short.confined_aligned (c := c) (d := d) (U := U) (Tm := b + c) (hdb := hdb)
    hbU hlc supp
    (fun {E} hE hdE _ above => by
      refine ⟨fun T x r hT hx hp hq => ?_, fun T x r hT hx hp hq => ?_⟩
      · exact law₁ hE hdE T x r (by omega) hx hp hq fun R z hR hz => by
          by_contra h0
          exact hz (above R z (by omega) h0).1
      · exact law₂ hE hdE T x r (by omega) hx hp hq fun R z hR hz => by
          by_contra h0
          have hv := Short.flip_supp h0
          rw [Short.flip_valid hv] at h0
          obtain ⟨a1, a2⟩ := above R _ (by omega) h0
          rw [Short.cast_flip hE hlc hv] at a1
          exact hz (by linear_combination -a1 - a2))
    refl (fun T hT z h0 => base T (by omega) z h0) (fun T y h0 => domDiff_reach hl h0)
    (fun T y hθ => rep T y (by omega)) hD
  have hne' : Δ T y ≠ 0 := by
    rw [val T y ⟨hy, hyl⟩]
    exact sub_ne_zero.2 hne
  by_cases hρ : c % d < T
  · exact gridAll T y hρ hne'
  obtain ⟨y0, T0⟩ := base T hT y hne'
  have e : (T : ZMod d) = ((c % d : ℕ) : ZMod d) := by rw [ZMod.natCast_mod, T0]
  rw [CharP.natCast_eq_natCast (ZMod d) d] at e
  have h1 := Nat.mod_lt c (Nat.pos_of_ne_zero (NeZero.ne d))
  unfold Nat.ModEq at e
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_mod] at e
  exact Or.inl ⟨d, hdb, Grid.base, (hD.dvd (hdb := hdb)).1, e, y0⟩

end SkewExistenceAyb.Tests
