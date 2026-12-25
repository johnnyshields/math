/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Closeout.StoppedLemma
import SkewExistenceAyb.Layers.NoDropRows

/-!
# Post rows from two drives (`subsec:natural-heads`)

The post rows with retained caps do not follow from the two tests of `lem:lag-marker`, since a
cap sits at the transverse test.  They follow from two activations: weak heads, at `a = D` and at
a second position, whose log derivatives see `T` and a power `T ^ q`, `q ≥ 2`.

* `Drive`: the hypotheses of `lem:stopped-power` at one head.
* `rows_of_two_drives`: two such drives give `T = 1` through `s` and the whole rows `D + i`,
  `0 < i ≤ s`.
-/

namespace SkewExistenceAyb.FirstGrid

open SkewGluing SkewExistenceAyb.Layers SkewRestorationClock.Words
open PowerSeries (coeff)

/-- The hypotheses of `lem:stopped-power` for a weak head of width `w` at `a`, stopped at `e`,
with derivative series `B T`. -/
structure Drive {F G : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (D a w s e : ℕ) (T : PowerSeries HField) : Prop where
  data : ∃ (ℓ : ℕ+) (B : HField), (ℓ : ℕ) = a + w ∧ B ≠ 0 ∧
    (∀ k < a, coeff k (qS hF ℓ) = 0) ∧ (∀ k < a, coeff k (qS hG ℓ - qS hF ℓ) = 0) ∧
    ∀ i ≤ s, coeff (a + i) (qS hG ℓ - qS hF ℓ) = B * coeff i T
  constant : coeff 0 T = 1
  s_e : s ≤ e
  w_e : w ≤ e
  e_D : e < D + w
  F_span : a + e < span F
  G_span : a + e < span G
  before : heightB F (a - 1) = 1
  stop : heightB F (a + e) = 1
  one : ∑ i ∈ Finset.range (w + 1), gain F G (a + i) = 1
  literal : ∀ i, w < i → i ≤ e → (a + i ∈ boundaryY F ↔ a + i ∈ boundaryY G) ∧
    (a + i ∈ boundaryX F ↔ a + i ∈ boundaryX G)

/-- **The post rows from two drives.**  With the true lag `D`, a drive at `D` with series `T`
and a second drive with series `T ^ q`, the rows `D + i`, `0 < i ≤ s`, vanish. -/
theorem rows_of_two_drives {F G : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    {D a w w' s e e' q : ℕ} {T : PowerSeries HField} (hsD : s < D) (hsF : s < span F)
    (hq : 2 ≤ q) (lag : ∀ k < D, uA hG k = uA hF k) (first : uA hG D ≠ uA hF D)
    (one : Drive hF hG D D w s e T) (two : Drive hF hG D a w' s e' (T ^ q)) :
    (∀ i, 0 < i → i ≤ s → coeff i T = 0) ∧
      ∀ i, 0 < i → i ≤ s → coeff (D + i) (uS hG * (uS hF)⁻¹) = 0 ∧
        ∀ m : ℕ+, coeff (D + i) (qS hG m - qS hF m) = 0 := by
  obtain ⟨ℓ, B, hℓ, hB, cut, low, series⟩ := one.data
  obtain ⟨ℓ', B', hℓ', hB', cut', low', series'⟩ := two.data
  obtain ⟨W, hW, sW, -, input, rows⟩ := Closeout.stopped_power_lemma hF hG D D w s e ℓ hℓ B T hB
    one.constant hsD lag cut low series one.s_e one.w_e one.e_D one.F_span one.G_span one.before
    one.stop one.one one.literal
  obtain ⟨W', hW', sW', -, input', -⟩ := Closeout.stopped_power_lemma hF hG D a w' s e' ℓ' hℓ' B'
    (T ^ q) hB' two.constant hsD lag cut' low' series' two.s_e two.w_e two.e_D two.F_span
    two.G_span two.before two.stop two.one two.literal
  have := one.s_e
  have := two.s_e
  have triv := trivial_of_two_powers hF hW hW' T one.constant q s hq hsF (by omega) (by omega)
    input input'
  exact ⟨triv, rows rfl first triv⟩

end SkewExistenceAyb.FirstGrid
