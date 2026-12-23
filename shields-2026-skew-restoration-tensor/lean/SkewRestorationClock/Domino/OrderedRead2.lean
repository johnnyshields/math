/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedRead2.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.OrderedRead1

/-!
# The six terms of `eq:ordered-terms`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`sec:individual`, `lem:ordered-step`, `eq:ordered-terms`).

`read_six`: for the six operators of `eq:ordered-motion` at the monomial `e = z^ℓ`, the coefficient
of `z^m` at input `z^j` (`m + h + T = j + ℓ`, `j, ℓ < p`) is the sum over `s ≤ h` of
`z_s(ℓ) c_t(j) + c̃_t(ℓ) z_s(j) + z_s(j + ℓ - t) c'_t(ℓ) - z_s(ℓ) c̃_t(j + ℓ - s)
 - z_s(j + ℓ - t) c_t(j) - c̃_t(j + ℓ - s) z_s(j)`, `t = h + T - s`, where `Z` has no signed level
below `-h`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- The level list `M_{-t}(y)` at an integer reach `t` and input `y`, read modulo `p`. -/
noncomputable def Lv (p : ℕ) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (t y : ℤ) : LambdaField :=
  sZ p M (-t) y

theorem sLevel_eq_sZ (hp : 0 < p) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (v : ℤ) (n : ℕ) :
    sLevel M v n = sZ p M v (n : ℤ) := (sZ_nat hp M v n).symm

theorem sLevel_zero_of_neg (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) {y : ℕ} {v : ℤ}
    (hy : y < p) (hv : (y : ℤ) + v < 0) : sLevel M v y = 0 := by
  unfold sLevel; rw [Nat.mod_eq_of_lt hy, if_neg (not_le.mpr hv)]

theorem sLevel_zero_of_le (hp : 0 < p) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) {v : ℤ}
    (hv : v ≤ -(p : ℤ)) (y : ℕ) : sLevel M v y = 0 := by
  unfold sLevel
  have := Nat.mod_lt y hp
  generalize y % p = r at this ⊢
  rw [if_neg]; omega

theorem sum_range_dec {K : Type*} [AddCommMonoid K] (f : ℤ → K) (c : ℤ) (N : ℕ) (lo hi : ℤ)
    (hlo : lo ≤ c - N + 1) (hhi : c ≤ hi)
    (hz : ∀ s ∈ Finset.Icc lo hi, (s < c - N + 1 ∨ c < s) → f s = 0) :
    ∑ k ∈ range N, f (c - k) = ∑ s ∈ Finset.Icc lo hi, f s := by
  have hinj : Set.InjOn (fun k : ℕ => c - (k : ℤ)) (range N) := fun a _ b _ h => by
    simp only at h; omega
  rw [← Finset.sum_image (f := f) (g := fun k : ℕ => c - (k : ℤ)) hinj]
  apply Finset.sum_subset
  · intro s hs
    simp only [Finset.mem_image, Finset.mem_range] at hs
    obtain ⟨k, hk, rfl⟩ := hs
    simp only [Finset.mem_Icc]; omega
  · intro s hs hn
    apply hz s hs
    by_contra hcon
    push_neg at hcon
    apply hn
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨(c - s).toNat, by omega, by omega⟩

theorem sum_range_inc {K : Type*} [AddCommMonoid K] (f : ℤ → K) (c : ℤ) (N : ℕ) (lo hi : ℤ)
    (hlo : lo ≤ c) (hhi : c + N - 1 ≤ hi)
    (hz : ∀ s ∈ Finset.Icc lo hi, (s < c ∨ c + N - 1 < s) → f s = 0) :
    ∑ k ∈ range N, f (c + k) = ∑ s ∈ Finset.Icc lo hi, f s := by
  have hinj : Set.InjOn (fun k : ℕ => c + (k : ℤ)) (range N) := fun a _ b _ h => by
    simp only at h; omega
  rw [← Finset.sum_image (f := f) (g := fun k : ℕ => c + (k : ℤ)) hinj]
  apply Finset.sum_subset
  · intro s hs
    simp only [Finset.mem_image, Finset.mem_range] at hs
    obtain ⟨k, hk, rfl⟩ := hs
    simp only [Finset.mem_Icc]; omega
  · intro s hs hn
    apply hz s hs
    by_contra hcon
    push_neg at hcon
    apply hn
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨(s - c).toNat, by omega, by omega⟩

theorem sZ_args {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {v v' y y' : ℤ} (hv : v = v')
    (hy : y = y') : sZ p M v y = sZ p M v' y' := by subst hv hy; rfl

theorem sZ_zero_of_le (hp : 0 < p) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) {v : ℤ}
    (hv : v ≤ -(p : ℤ)) (y : ℤ) : sZ p M v y = 0 := by
  unfold sZ; exact sLevel_zero_of_le hp M hv _

theorem Lv_zero_of_neg (hp : 0 < p) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) {y : ℕ} {t : ℤ}
    (hy : y < p) (ht : t > y) : Lv p M t y = 0 := by
  unfold Lv
  rw [← sLevel_eq_sZ hp]
  exact sLevel_zero_of_neg M hy (by omega)

theorem Lv_zero_of_ge (hp : 0 < p) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) {t : ℤ}
    (ht : (p : ℤ) ≤ t) (y : ℤ) : Lv p M t y = 0 := by
  unfold Lv; exact sZ_zero_of_le hp M (by omega) y

/-- The summand of `eq:ordered-terms` at `Z`-reach `s` and individual reach `t`, for the inputs
`j` and `ℓ`. -/
noncomputable def sixTerm (p : ℕ) (Z C Ct Cp : Matrix (Fin p) (Fin p) LambdaField⟦X⟧)
    (s t ℓ j : ℤ) : LambdaField :=
  Lv p Z s ℓ * Lv p C t j + Lv p Ct t ℓ * Lv p Z s j + Lv p Z s (j + ℓ - t) * Lv p Cp t ℓ
    - Lv p Z s ℓ * Lv p Ct t (j + ℓ - s) - Lv p Z s (j + ℓ - t) * Lv p C t j
    - Lv p Ct t (j + ℓ - s) * Lv p Z s j

end SkewRestorationClock.Domino
