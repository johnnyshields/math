/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Algebra.Levels

/-!
# Cycles of integer positions

Finite lists indexed by integers, read on the cycle of representatives `[1, h]`: the
representative `rep h j`, level preservation under a rotation, and the passage from shift
invariances under a reflection-closed set of steps to a period equal to their greatest common
divisor.  These are the moves of the proof of `lem:lowest`.
-/

namespace SkewExistenceAyb

/-- The representative of `j` modulo `h` lying in `[1, h]`. -/
def rep (h j : ℤ) : ℤ := (j - 1) % h + 1

variable {h j k x : ℤ}

theorem rep_pos (hh : 0 < h) : 0 < rep h j := by
  have := Int.emod_nonneg (j - 1) hh.ne'
  unfold rep
  omega

theorem rep_le (hh : 0 < h) : rep h j ≤ h := by
  have := Int.emod_lt_of_pos (j - 1) hh
  unfold rep
  omega

theorem dvd_sub_rep (h j : ℤ) : h ∣ j - rep h j := by
  refine ⟨(j - 1) / h, ?_⟩
  have := Int.mul_ediv_add_emod (j - 1) h
  unfold rep
  omega

theorem rep_eq_self (h0 : 0 < j) (h1 : j ≤ h) : rep h j = j := by
  unfold rep
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem rep_eq_of_dvd (hd : h ∣ j - k) : rep h j = rep h k := by
  unfold rep
  congr 1
  refine Int.ModEq.symm (Int.modEq_iff_dvd.2 ?_)
  rwa [show j - 1 - (k - 1) = j - k by ring]

theorem rep_add_rep (h j x : ℤ) : rep h (rep h j + x) = rep h (j + x) := by
  refine rep_eq_of_dvd ?_
  rw [show rep h j + x - (j + x) = -(j - rep h j) by ring]
  exact (dvd_sub_rep h j).neg_right

variable {K : Type*}

/-- A list with period `h` below `n` takes at `j` its value at the representative of `j`. -/
theorem apply_rep_of_period {c : ℤ → K} {n : ℤ} (hh : 0 < h)
    (hper : ∀ j, h < j → j < n → c j = c (j - h)) (hj : 0 < j) (hjn : j < n) :
    c j = c (rep h j) := by
  have key : ∀ q : ℕ, rep h j + h * q < n → c (rep h j + h * q) = c (rep h j) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      intro hq
      have h0 := rep_pos (j := j) hh
      have h1 : (0 : ℤ) ≤ h * q := mul_nonneg hh.le (by positivity)
      have h2 : h * ((q + 1 : ℕ) : ℤ) = h * q + h := by push_cast; ring
      rw [hper _ (by omega) hq,
        show rep h j + h * ((q + 1 : ℕ) : ℤ) - h = rep h j + h * q by omega]
      exact ih (by omega)
  obtain ⟨d, hd⟩ := dvd_sub_rep h j
  have hd0 : 0 ≤ d := by
    have h1 := rep_le (j := j) hh
    have h2 := rep_pos (j := j) hh
    by_contra hcon
    have : h * d ≤ h * (-1) := mul_le_mul_of_nonneg_left (by omega) hh.le
    rcases le_or_gt j h with hjh | hjh
    · rw [rep_eq_self hj hjh, sub_self] at hd
      omega
    · omega
  have hj' : rep h j + h * (d.toNat : ℤ) = j := by
    rw [Int.toNat_of_nonneg hd0]
    omega
  have h3 := key d.toNat (by rwa [hj'])
  rwa [hj'] at h3

/-- A rotation of the cycle `[1, h]` preserving every nonzero value preserves every value. -/
theorem rot_eq [Zero K] {f : ℤ → K} (hh : 0 < h)
    (hlev : ∀ r, 0 < r → r ≤ h → f r ≠ 0 → f (rep h (r + x)) = f r)
    (r : ℤ) (hr : 0 < r) (hrh : r ≤ h) : f (rep h (r + x)) = f r := by
  let σ : Set.Icc 1 h → Set.Icc 1 h := fun s =>
    ⟨rep h (s + x), by
      have h1 := rep_pos (j := (s : ℤ) + x) hh
      exact ⟨by omega, rep_le hh⟩⟩
  have hσ : Function.Injective σ := by
    rintro ⟨s, hs1, hs2⟩ ⟨s', hs1', hs2'⟩ he
    have he' : rep h (s + x) = rep h (s' + x) := congrArg Subtype.val he
    have h1 := dvd_sub_rep h (s + x)
    have h2 := dvd_sub_rep h (s' + x)
    have h3 : h ∣ s - s' := by
      have := h1.sub h2
      rwa [he', show s + x - rep h (s' + x) - (s' + x - rep h (s' + x)) = s - s' by ring] at this
    have h4 := rep_eq_of_dvd h3
    rw [rep_eq_self (by omega) hs2, rep_eq_self (by omega) hs2'] at h4
    exact Subtype.ext h4
  have := comp_eq_of_injective_of_ne_zero (fun s : Set.Icc (1 : ℤ) h => f s) hσ
    (fun s hs => hlev s (by have := s.2.1; omega) s.2.2 hs) ⟨r, by omega, hrh⟩
  exact this

/-- Let `A` be a nonempty set of steps in `(0, M)`, closed under `x ↦ M - x`, generating the
subgroup `pℤ`.  A list on `[1, H]`, `M ≤ H`, invariant under every fitting step in `A` has
period `p`: its value at `j` is its value at the representative of `j` in `[1, p]`. -/
theorem apply_eq_apply_rep {f : ℤ → K} {A : Set ℤ} {M H p : ℤ} (hp : 0 < p) (hMH : M ≤ H)
    (hrange : ∀ x ∈ A, 0 < x ∧ x < M) (hrefl : ∀ x ∈ A, M - x ∈ A) (hne : A.Nonempty)
    (hA : AddSubgroup.closure A = AddSubgroup.zmultiples p)
    (hinv : ∀ x ∈ A, ∀ j, 0 < j → j + x ≤ H → f (j + x) = f j)
    (j : ℤ) (hj : 0 < j) (hjH : j ≤ H) : f j = f (rep p j) := by
  obtain ⟨x0, hx0⟩ := hne
  have hM : 0 < M := by have := hrange x0 hx0; omega
  have hmem : ∀ x ∈ A, p ∣ x := fun x hx => by
    have : x ∈ AddSubgroup.zmultiples p := hA ▸ AddSubgroup.subset_closure hx
    exact Int.mem_zmultiples_iff.1 this
  have hpM : p ∣ M := by
    have := (hmem x0 hx0).add (hmem _ (hrefl x0 hx0))
    rwa [add_sub_cancel] at this
  have hpleM : p ≤ M := Int.le_of_dvd hM hpM
  -- the steps preserving the list on the cycle `[1, M]` form a subgroup
  let S : AddSubgroup ℤ :=
    { carrier := {d | ∀ r, 0 < r → r ≤ M → f (rep M (r + d)) = f r}
      zero_mem' := fun r hr hrM => by rw [add_zero, rep_eq_self hr hrM]
      add_mem' := fun {d e} hd he r hr hrM => by
        rw [← add_assoc, ← rep_add_rep, he _ (rep_pos hM) (rep_le hM), hd r hr hrM]
      neg_mem' := fun {d} hd r hr hrM => by
        have h1 := hd (rep M (r + -d)) (rep_pos hM) (rep_le hM)
        rw [rep_add_rep, neg_add_cancel_right, rep_eq_self hr hrM] at h1
        exact h1.symm }
  have hAS : A ⊆ S := fun x hx r hr hrM => by
    have hx' := hrange x hx
    rcases le_or_gt (r + x) M with hle | hgt
    · rw [rep_eq_self (by omega) hle]
      exact hinv x hx r hr (by omega)
    · have h1 : rep M (r + x) = r + x - M := by
        rw [rep_eq_of_dvd (k := r + x - M) (by rw [show r + x - (r + x - M) = M by ring]),
          rep_eq_self (by omega) (by omega)]
      rw [h1]
      have h2 := hinv (M - x) (hrefl x hx) (r + x - M) (by omega) (by omega)
      rw [show r + x - M + (M - x) = r by ring] at h2
      exact h2.symm
  have hpS : AddSubgroup.zmultiples p ≤ S := hA ▸ (AddSubgroup.closure_le S).2 hAS
  have hshort : ∀ r, 0 < r → r ≤ M → f r = f (rep p r) := by
    intro r hr hrM
    have hrep := rep_le (j := r) hp
    have hd : rep p r - r ∈ AddSubgroup.zmultiples p := by
      rw [Int.mem_zmultiples_iff, show rep p r - r = -(r - rep p r) by ring]
      exact (dvd_sub_rep p r).neg_right
    have h1 := hpS hd r hr hrM
    rw [add_sub_cancel, rep_eq_self (rep_pos hp) (by omega)] at h1
    exact h1.symm
  induction hn : j.toNat using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    rcases le_or_gt j M with hle | hgt
    · exact hshort j hj hle
    have hx := hrange x0 hx0
    have h1 := hinv x0 hx0 (j - x0) (by omega) (by omega)
    rw [sub_add_cancel] at h1
    rw [h1, ih (j - x0).toNat (by omega) (j - x0) (by omega) (by omega) rfl]
    congr 1
    refine rep_eq_of_dvd ?_
    rw [show j - x0 - j = -x0 by ring]
    exact (hmem x0 hx0).neg_right

end SkewExistenceAyb
