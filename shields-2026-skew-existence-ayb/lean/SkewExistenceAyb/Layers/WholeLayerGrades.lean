/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Layers.WholeLayerAnchor

/-!
# The grades of the opposite array above its first diagonal

The separate assertion of `lem:whole-layer`: in the anchored coordinates each grade `0 < s ≤ r`
of the opposite array above `n` pairs on its own with the leading carrier list.
-/

namespace SkewExistenceAyb.Layers

open Finset

variable {K : Type*} [Field K]

/-- The homogeneous identity of one grade of the opposite array against the leading carrier
list. -/
def Carrier.Pairs {d : ℕ} (S : Carrier K d) (s : ℕ) : Prop :=
  ∀ i j k : ℤ, -(S.c : ℤ) ≤ i → i ≤ S.m → -(S.c : ℤ) ≤ j → j ≤ S.m → -(S.c : ℤ) ≤ k →
    k ≤ S.m → i + j + k = S.m + S.H - s →
    S.yL s i * (S.aL j + S.aL k) + S.yL s j * (S.aL k + S.aL i)
      + S.yL s k * (S.aL i + S.aL j) = 0

/-- Below the first carrier cost `r` each grade of the opposite array pairs on its own. -/
theorem Carrier.pairs_below {d : ℕ} (S : Carrier K d) (r : ℕ) (low : S.Lower r) (s : ℕ)
    (hs : 0 < s) (hsr : s < r) (hrc : r ≤ S.c) : S.Pairs s := by
  intro i j k hi hi' hj hj' hk hk' h
  have low' : S.Lower s := fun a ha b hb h1 h2 => low a ha b hb h1 (by omega)
  have x0 : ∀ t : ℤ, -(S.c : ℤ) ≤ t → t ≤ S.m → S.xL s t = 0 := by
    intro t t1 t2
    by_cases h1 : t + s ≤ 0
    · exact S.ext_nonpos' _ S.X_skew S.X_row _ _ h1
    by_cases h2 : (S.m : ℤ) - t ≤ 0
    · exact S.ext_nonpos _ S.X_skew S.X_row _ _ h2
    obtain ⟨u, hu⟩ : ∃ u : ℕ, (u : ℤ) = S.m - t := ⟨((S.m : ℤ) - t).toNat, by omega⟩
    obtain ⟨w, hw⟩ : ∃ w : ℕ, (w : ℤ) = t + s := ⟨(t + s).toNat, by omega⟩
    unfold Carrier.xL Carrier.ext
    split_ifs with c
    swap
    · rfl
    rw [← hu, ← hw, Int.toNat_natCast, Int.toNat_natCast]
    exact low u (by omega) w (by omega) (by omega) (by omega)
  have o := S.order s hs low' i j k hi hi' hj hj' hk hk' h
  rw [x0 i hi hi', x0 j hj hj', x0 k hk hk'] at o
  simpa using o

/-- **The grade `r` pairs on its own** once the slice is anchored at `Q`. -/
theorem Carrier.pairs_top [CharZero K] {d : ℕ} [NeZero d] (S : Carrier K d) (r : ℕ)
    (hr : 0 < r) (hrc : r ≤ S.c) (low : S.Lower r)
    (anchor : (S.layer r hr hrc low).x (S.layer r hr hrc low).Q
      = (S.layer r hr hrc low).strip.lift
        ((S.layer r hr hrc low).Q - (S.layer r hr hrc low).H)) : S.Pairs r := by
  intro i j k hi hi' hj hj' hk hk' h
  set L := S.layer r hr hrc low with hL
  have eq := L.eq_lift cyclicSeparation anchor
  have hH := S.hH
  have hom := L.strip.lift_homogeneous cyclicSeparation (i - S.H) (j - S.H) (k - S.H)
    (show -((S.H : ℤ) + S.c) ≤ i - S.H by omega) (show i - (S.H : ℤ) ≤ S.m - S.H by omega)
    (show -((S.H : ℤ) + S.c) ≤ j - S.H by omega) (show j - (S.H : ℤ) ≤ S.m - S.H by omega)
    (show -((S.H : ℤ) + S.c) ≤ k - S.H by omega) (show k - (S.H : ℤ) ≤ S.m - S.H by omega)
    (show i - (S.H : ℤ) + (j - S.H) + (k - S.H) = S.m - S.H - (S.H + r) by omega)
  have cC : ∀ t : ℤ, L.strip.C (t - S.H) = S.oppL t := fun t => by
    change S.oppL (t - S.H + S.H) = S.oppL t
    rw [sub_add_cancel]
  have xx : ∀ t : ℤ, -(S.c : ℤ) ≤ t → t ≤ S.m → L.strip.lift (t - S.H) = S.xL r t :=
    fun t t1 t2 => (eq t t1 t2).symm
  unfold Triple at hom
  rw [cC, cC, cC, xx i hi hi', xx j hj hj', xx k hk hk'] at hom
  have o := S.order r hr low i j k hi hi' hj hj' hk hk' h
  linear_combination o - hom

end SkewExistenceAyb.Layers
