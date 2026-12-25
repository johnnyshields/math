/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.OverlapConnectivity
import SkewExistenceAyb.Algebra.Age

/-!
# The class of `H` and its reflection at `H < t`

The end of the connectivity paragraph of `subsec:later-measure`: at `p ∤ H + s` the ages `H + jp`,
`0 ≤ j < (n - H) / p`, all fit, and `eq:full-ages` pays this progression; reflection pays the
class of `-s`.

* `Cycle.full_age` : `eq:full-ages` on the progression;
* `Cycle.special_constant` : `C^s_{H + jp} = C^s_H`;
* `Cycle.period` : `C^s` is constant on every class of `[-e, n - s + e]`, apart from the
  simultaneous class `H ≡ -s`;
* `ages_witness` : all premises on the tables of `signed_witness`.
-/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.Terminal

namespace Cycle

variable {K : Type*} [Field K] [CharZero K] {X Y : ℕ → ℕ → K} {n e H δ d t p L Q s γ : ℕ}
  {f : ZMod d → K} {F : ZMod L → K}

/-- **`eq:full-ages`** for `a_{ip}` and `W_i = C^s_{H + ip}`: `eq:overlap-old` at the positions
`H + ip`, `H + jp`, `n - H - s - (i + j) p`, of which the third is off `H`, with the reflection
`C^s_y = -C^s_{n - s - y}`. -/
theorem full_age (S : Cycle X Y n e H δ d t p L f F) (T : Sites X n H p Q)
    (hs : s = H - δ + γ) (st : s ≤ t + e) (ne : s ≠ t) (E : Earlier X Y n e H δ d t p s γ)
    (anchor : tabX X n H s (H + Q) = tabX X n H s H) (split : ¬p ∣ H + s) (i j : ℕ)
    (ij : i + j < (n - H) / p) :
    (tabX X n H 0 (H + i * p : ℕ) + tabX X n H 0 (H + j * p : ℕ))
        * tabC Y n s (H + (i + j) * p : ℕ)
      = tabX X n H 0 (H + i * p : ℕ) * tabC Y n s (H + j * p : ℕ)
        + tabX X n H 0 (H + j * p : ℕ) * tabC Y n s (H + i * p : ℕ) := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have δH := S.band.δ_le
  have p0 : 0 < p := by omega
  set M : ℕ := (n - H) / p with hM
  have Mp : M * p = n - H := Nat.div_mul_cancel S.p_m
  -- all the ages fit
  have fit : (i + j) * p + p ≤ n - H := by
    have := Nat.mul_le_mul_right p (show i + j + 1 ≤ M from ij)
    rwa [add_mul, one_mul, Mp] at this
  rw [add_mul] at fit
  set a : ℤ := ((H + i * p : ℕ) : ℤ) with ha
  set b : ℤ := ((H + j * p : ℕ) : ℤ) with hb
  set c : ℤ := (n : ℤ) - H - s - (i * p : ℕ) - (j * p : ℕ) with hc
  have pm : (p : ℤ) ∣ (n : ℤ) - H := by
    have := Int.natCast_dvd_natCast.2 S.p_m
    rwa [Nat.cast_sub (by omega)] at this
  have pi : (p : ℤ) ∣ ((i * p : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (dvd_mul_left p i)
  have pj : (p : ℤ) ∣ ((j * p : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (dvd_mul_left p j)
  have cH : ¬(p : ℤ) ∣ c - H := fun h => split (by
    have h' := (((pm.sub pi).sub pj).sub h)
    rw [show (n : ℤ) - H - (i * p : ℕ) - (j * p : ℕ) - (c - H) = ((H + s : ℕ) : ℤ) by
      rw [hc]; push_cast; ring] at h'
    exact Int.natCast_dvd_natCast.1 h')
  have eq := (S.donor_cancel T hs st ne E anchor (i := a) (j := b) (k := c) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr (Or.inr cH))).2
  have third := S.col_zero (y := c) (by omega) cH
  simp only [oldPart, cyc, third, zero_mul, add_zero] at eq
  have ab : b + a - (H : ℤ) = ((H + (i + j) * p : ℕ) : ℤ) := by
    rw [ha, hb]; push_cast; ring
  have r1 : tabC Y n s c = -tabC Y n s ((H + (i + j) * p : ℕ) : ℤ) := by
    rw [S.band.V_skew s c]
    congr 2
    rw [hc]; push_cast; ring
  have r2 : tabC Y n s (c + b - H) = -tabC Y n s a := by
    rw [S.band.V_skew s (c + b - H)]
    congr 2
    rw [hc, ha, hb]; push_cast; ring
  rw [ab, r1, r2] at eq
  linear_combination -eq

/-- **The class of `H`**: `C^s_{H + jp} = C^s_H` for all `j < (n - H) / p`. -/
theorem special_constant (S : Cycle X Y n e H δ d t p L f F) (T : Sites X n H p Q)
    (hs : s = H - δ + γ) (st : s ≤ t + e) (ne : s ≠ t) (E : Earlier X Y n e H δ d t p s γ)
    (anchor : tabX X n H s (H + Q) = tabX X n H s H)
    (gen : AddSubgroup.closure {z : ZMod ((n - H) / p) | ∃ i, i < (n - H) / p ∧
      X (n - H - i * p) (i * p) ≠ 0 ∧ (i : ZMod ((n - H) / p)) = z} = ⊤)
    (split : ¬p ∣ H + s) (j : ℕ) (jM : j < (n - H) / p) :
    tabC Y n s (H + j * p : ℕ) = tabC Y n s H := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have p0 : 0 < p := by omega
  set M : ℕ := (n - H) / p with hM
  have Mp : M * p = n - H := Nat.div_mul_cancel S.p_m
  have M3 : 3 ≤ M := (Nat.le_div_iff_mul_le p0).2 (by omega)
  have fits : ∀ k < M, k * p + p ≤ n - H := fun k hk => by
    have := Nat.mul_le_mul_right p (show k + 1 ≤ M from hk)
    rwa [add_mul, one_mul, Mp] at this
  set A : ℕ → K := fun i => tabX X n H 0 (H + i * p : ℕ) with hA
  have col : ∀ i < M, A i = X (n - H - i * p) (i * p) := fun i iM => by
    have := fits i iM
    simp only [hA]
    unfold tabX zent
    rw [ite_eq_left (by omega)]
    congr 1 <;> omega
  set W : ℕ → K := fun i => tabC Y n s (H + i * p : ℕ) - tabC Y n s H with hW
  have H0 : H + 0 * p = H := by rw [zero_mul, add_zero]
  have zero := age_eq_zero M3 (A := A) (W := W)
    (by rw [col 0 (by omega), zero_mul, Nat.sub_zero, S.X_zero])
    (by simp only [hW, H0, sub_self])
    (fun i i0 iM ai => by
      rw [col (M - i) (by omega)]
      rw [col i iM] at ai
      have h1 := fits i iM
      have e1 : (M - i) * p = n - H - i * p := by rw [Nat.sub_mul, Mp]
      rw [e1, show n - H - (n - H - i * p) = i * p by omega, S.band.X_skew]
      exact neg_ne_zero.2 ai)
    (by
      refine top_le_iff.1 (gen ▸ AddSubgroup.closure_mono ?_)
      rintro z ⟨i, iM, ai, rfl⟩
      exact ⟨i, iM, by rwa [col i iM], rfl⟩)
    (fun i j ij => by
      have h := S.full_age T hs st ne E anchor split i j ij
      simp only [hA, hW]
      linear_combination h)
  exact sub_eq_zero.1 (zero j jM)

/-- **The period of `C^s`** on `[-e, n - s + e]`: two positions of one class carry the same value,
except on the simultaneous class `H ≡ -s`, which is omitted. -/
theorem period (S : Cycle X Y n e H δ d t p L f F) (T : Sites X n H p Q)
    (hs : s = H - δ + γ) (st : s ≤ t + e) (ne : s ≠ t) (E : Earlier X Y n e H δ d t p s γ)
    (anchor : tabX X n H s (H + Q) = tabX X n H s H)
    (gen : AddSubgroup.closure {z : ZMod ((n - H) / p) | ∃ i, i < (n - H) / p ∧
      X (n - H - i * p) (i * p) ≠ 0 ∧ (i : ZMod ((n - H) / p)) = z} = ⊤)
    {y z : ℤ} (y0 : -(e : ℤ) ≤ y) (y1 : y ≤ (n : ℤ) - s + e) (z0 : -(e : ℤ) ≤ z)
    (z1 : z ≤ (n : ℤ) - s + e) (yz : (p : ℤ) ∣ y - z)
    (simul : ¬(p ∣ H + s ∧ (p : ℤ) ∣ y - H)) : tabC Y n s y = tabC Y n s z := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have δH := S.band.δ_le
  have p0 : 0 < p := by omega
  have top : (n : ℤ) - H - (γ - δ) + e = (n : ℤ) - s + e := by omega
  have pm : (p : ℤ) ∣ (n : ℤ) - H := by
    have := Int.natCast_dvd_natCast.2 S.p_m
    rwa [Nat.cast_sub (by omega)] at this
  have coinc : (p : ℤ) ∣ (H : ℤ) + s ↔ p ∣ H + s := by
    rw [← Nat.cast_add, Int.natCast_dvd_natCast]
  -- the class of `H`
  have onH : ¬p ∣ H + s → ∀ x : ℤ, -(e : ℤ) ≤ x → x ≤ (n : ℤ) - s + e → (p : ℤ) ∣ x - H →
      tabC Y n s x = tabC Y n s H := by
    intro split x x0 x1 ⟨k, hk⟩
    have k0 : 0 ≤ k := by
      by_contra c
      have : (p : ℤ) * k ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
    have ex : ((H + k.toNat * p : ℕ) : ℤ) = x := by
      rw [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg k0, mul_comm]
      omega
    have Mp : (n - H) / p * p = n - H := Nat.div_mul_cancel S.p_m
    have kM : k.toNat < (n - H) / p := by
      by_contra c
      have h := Nat.mul_le_mul_right p (not_lt.1 c)
      omega
    rw [← ex]
    exact S.special_constant T hs st ne E anchor gen split _ kM
  by_cases yH : (p : ℤ) ∣ y - H
  · have split : ¬p ∣ H + s := fun c => simul ⟨c, yH⟩
    have zH : (p : ℤ) ∣ z - H := by
      have h := yH.sub yz
      rwa [show y - H - (y - z) = z - H by ring] at h
    rw [onH split y y0 y1 yH, onH split z z0 z1 zH]
  by_cases ys : (p : ℤ) ∣ y + (s : ℤ)
  · have split : ¬p ∣ H + s := fun c => yH (by
      have h := ys.sub (coinc.2 c)
      rwa [show y + (s : ℤ) - (H + s) = y - H by ring] at h)
    have zs : (p : ℤ) ∣ z + (s : ℤ) := by
      have h := ys.sub yz
      rwa [show y + (s : ℤ) - (y - z) = z + s by ring] at h
    have refl : ∀ x : ℤ, -(e : ℤ) ≤ x → x ≤ (n : ℤ) - s + e → (p : ℤ) ∣ x + (s : ℤ) →
        tabC Y n s x = -tabC Y n s H := by
      intro x x0 x1 xs
      rw [S.band.V_skew s x, onH split ((n : ℤ) - s - x) (by omega) (by omega) (by
        have h := pm.sub xs
        rwa [show (n : ℤ) - H - (x + s) = n - s - x - H by ring] at h)]
    rw [refl y y0 y1 ys, refl z z0 z1 zs]
  exact S.class_eq T hs st ne E anchor gen y0 (by omega) z0 (by omega) yz yH ys

end Cycle

open SignedWitness in
/-- **Non-vacuity**: at `s = 6 > R = 5`, `p = 20 ∤ H + s = 11`, on the postcomposed tables of
`signed_witness`. -/
theorem ages_witness : ∃ Y' : ℕ → ℕ → ℚ, tabC Y' 65 6 45 = tabC Y' 65 6 5 := by
  obtain ⟨X', Y', S', T', E', older, -, anchor, -⟩ := cycle_witness.anchored sites_witness
    (s := 6) (γ := 1) (by omega) Nat.one_pos (by omega) (by omega) regular_witness.1
  have gen : AddSubgroup.closure {z : ZMod ((65 - 5) / 20) | ∃ i, i < (65 - 5) / 20 ∧
      X' (65 - 5 - i * 20) (i * 20) ≠ 0 ∧ (i : ZMod ((65 - 5) / 20)) = z} = ⊤ := by
    have e1 : tabX X' 65 5 0 (5 + (20 : ℕ)) = X' (65 - 5 - 1 * 20) (1 * 20) := by
      unfold tabX zent
      rfl
    have e2 : tabX X 65 5 0 (5 + (20 : ℕ)) = X (65 - 5 - 20) 20 := by
      unfold tabX zent
      rfl
    have act : X' (65 - 5 - 1 * 20) (1 * 20) ≠ 0 := by
      rw [← e1, older 0 (by omega), e2]
      exact sites_witness.lead
    have gen3 : AddSubgroup.closure {z : ZMod 3 | ∃ i, i < 3 ∧
        X' (65 - 5 - i * 20) (i * 20) ≠ 0 ∧ (i : ZMod 3) = z} = ⊤ := by
      have one : (1 : ZMod 3) ∈ AddSubgroup.closure {z : ZMod 3 | ∃ i, i < 3 ∧
          X' (65 - 5 - i * 20) (i * 20) ≠ 0 ∧ (i : ZMod 3) = z} :=
        AddSubgroup.subset_closure ⟨1, by omega, act, Nat.cast_one⟩
      refine eq_top_iff.2 fun z _ => ?_
      have e : z.val • (1 : ZMod 3) = z := by rw [nsmul_one, ZMod.natCast_zmod_val]
      exact e ▸ AddSubgroup.nsmul_mem _ one z.val
    exact gen3
  have h := S'.special_constant T' (s := 6) (γ := 1) (by omega) (by omega) (by omega) E' anchor gen
    (by omega) 2 (by omega)
  exact ⟨Y', by simpa using h⟩

end SkewExistenceAyb.TermWindows
