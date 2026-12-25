/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.PositionedRow
import SkewExistenceAyb.Slab.SlabCorner

/-!
# The short slab

`lem:short-slab`, from the ordered subtractions on: if on two windows with common units the visible
differences sit on the corners `(x, x + c)`, `d ∣ x`, `0 < x < b`, and the ordered subtraction
`eq:positioned-row` holds for the corner responses at every step of the growth, then the two
windows have equal individual kernels and identical masks.
-/

namespace SkewExistenceAyb.Slab

open SkewGluing SkewRestorationClock.Words Matrix

variable {N M n s s' b d c e φ : ℕ} {A B : Diagram}
  {hA : IsConnectedSkew A} {hN : span A = N} {hB : IsConnectedSkew B} {hM : span B = M}

/-- The response of the corner at `x`, offset `j`: the difference at `(x + j, x + c)`. -/
noncomputable def cornerResp (w : Window hA hN s n) (w' : Window hB hM s' n) (c x j : ℕ) :
    HField :=
  if h : x + j < n ∧ x + c < n then (wK w - wK w') ⟨x + j, h.1⟩ ⟨x + c, h.2⟩ else 0

/-- The varying corners of a window whose position `i` sits at `φ + i`. -/
abbrev Corner (n c d φ : ℕ) : Type := {x : Fin n // d ∣ φ + x.val ∧ x.val + c < n}

/-- **`lem:short-slab`, given the ordered subtractions.**  All corner entries agree, so the two
windows have the same kernel and the same ordered masks. -/
theorem short_slab [NeZero b] {Q : ℕ → ZMod b → HField} (hQ : SlabLists b d c e Q)
    (w : Window hA hN s n) (w' : Window hB hM s' n) (hU : CommonUnits hA hB n)
    (vis : CornersOnly w w' c d φ)
    (hrange : ∀ x : Corner n c d φ, 0 < φ + x.1.val ∧ φ + x.1.val < b)
    (hreach : SlabStep b d c e Q b)
    (hE : ∀ D D', SlabStep b d c e Q D → IsSucc c e Q D D' →
      RowEquations (ι := {x : Corner n c d φ // D ∣ φ + x.1.val}) c e D D' Q
        (fun x => φ + x.1.1.val) (fun x => cornerResp w w' c x.1.1.val)) :
    wK w = wK w' ∧ wS w = wS w' ∧ wP w = wP w' := by
  have zero : ∀ x : Corner n c d φ, cornerResp w w' c x.1.val 0 = 0 :=
    positioned_row_corners (ι := Corner n c d φ) (x := fun x => φ + x.1.val)
      (resp := fun x => cornerResp w w' c x.1.val) hQ (fun x => (hrange x).1)
      (fun x => (hrange x).2) (fun x => x.2.1) hreach (fun D D' hD hs _ => hE D D' hD hs)
  have h : wK w = wK w' := by
    refine wK_eq_of_corners w w' hU vis fun x y hy hx => ?_
    have hxc : x.val + c < n := hy ▸ y.isLt
    have h := zero ⟨x, hx, hxc⟩
    have hx0 : x.val + 0 < n := by omega
    rw [cornerResp, dite_eq_left ⟨hx0, hxc⟩, Matrix.sub_apply, sub_eq_zero] at h
    have e1 : (⟨x.val + 0, hx0⟩ : Fin n) = x := Fin.ext (Nat.add_zero _)
    have e2 : (⟨x.val + c, hxc⟩ : Fin n) = y := Fin.ext hy.symm
    rwa [e1, e2] at h
  exact ⟨h, masks_eq_of_wK_eq w w' hU h⟩

end SkewExistenceAyb.Slab
