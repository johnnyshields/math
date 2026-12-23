/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/PairAlg.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Proper.RedPeriod

/-!
# `lem:joint-transfer`: the pair sum on the input-gridded class

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`, `eq:joint-pair`): "For `m ∈ V_*` put `H_m(n) = ∑_{a>0} R_a(h+m)
(c_{T+a}(n) - c_{T+a}(n+a))`.  This is a function on `V/V_*`, since `g ∣ a` for every effective term
and those higher reaches still have exactly one gridded end and period `d_*`."

Lists on `ℤ` (`ρ a n = R_a(h + n)`, `c a n = A_a(h + n)`, arguments `n ∈ V = gℤ`).
* `pairSum g L ρ c m n`: the sum of `eq:joint-pair`, over the effective costs `g ∣ a ≤ L`.
* `pairHigh`, `pairRecv`: the parts of the sum over `a > 0` carrying the pulse `m`, respectively the
  receiver `n` (`H_m(n)` and the receiver terms).
* `pairSum_split`: for `m ∈ V_*` the sum splits as the leading terms plus `pairHigh` plus `pairRecv`.
* `pairHigh_per`: `pairHigh m` has period `D` on `V`; `pairHigh_coset_sum`: it sums to zero over the
  cosets `V/V_*`, by translation by the effective `a`.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

variable {K : Type*} [Field K]

/-- Periodicity under `d` on a set `S` stable under `d` extends to all integer multiples of `d`. -/
theorem per_int_mul {f : ℤ → K} {S : ℤ → Prop} {d : ℤ} (hS : ∀ y, S y ↔ S (y + d))
    (hf : ∀ y, S y → f (y + d) = f y) {y : ℤ} (hy : S y) (k : ℤ) : f (y + k * d) = f y := by
  have hSn : ∀ (n : ℕ) (z : ℤ), S z → S (z + n * d) := by
    intro n
    induction n with
    | zero => intro z hz; simpa using hz
    | succ n ih =>
      intro z hz
      have := (hS _).1 (ih z hz)
      rwa [show z + ((n + 1 : ℕ) : ℤ) * d = z + n * d + d by push_cast; ring]
  have hSm : ∀ (n : ℕ) (z : ℤ), S z → S (z - n * d) := by
    intro n
    induction n with
    | zero => intro z hz; simpa using hz
    | succ n ih =>
      intro z hz
      have h1 := ih z hz
      have := (hS (z - n * d - d)).2 (by rwa [sub_add_cancel])
      rwa [show z - ((n + 1 : ℕ) : ℤ) * d = z - n * d - d by push_cast; ring]
  have hnat : ∀ (n : ℕ) (z : ℤ), S z → f (z + n * d) = f z := by
    intro n
    induction n with
    | zero => intro z hz; simp
    | succ n ih =>
      intro z hz
      have h1 := hf (z + n * d) (hSn n z hz)
      rw [show z + ((n + 1 : ℕ) : ℤ) * d = z + n * d + d by push_cast; ring, h1, ih z hz]
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact hnat n y hy
  · have h1 := hnat n (y + -(n : ℤ) * d) (by
      have := hSm n y hy
      rwa [show y + -(n : ℤ) * d = y - n * d by ring])
    rw [show y + -(n : ℤ) * d + n * d = y by ring] at h1
    exact h1.symm

/-- A list `u` on `ℕ` of period `N` has the same sum over `N` consecutive terms from any start. -/
theorem sum_range_shift_periodic (u : ℕ → K) (N : ℕ) (hu : ∀ t, u (t + N) = u t) (s : ℕ) :
    ∑ t ∈ Finset.range N, u (t + s) = ∑ t ∈ Finset.range N, u t := by
  induction s with
  | zero => simp
  | succ s ih =>
    set v : ℕ → K := fun t => u (t + s) with hv
    have e1 := Finset.sum_range_succ' v N
    have e2 := Finset.sum_range_succ v N
    have h2 : v N = v 0 := by simp only [hv]; rw [show N + s = s + N by ring, hu]; simp
    have h3 : ∑ t ∈ Finset.range N, u (t + (s + 1)) = ∑ t ∈ Finset.range N, v (t + 1) :=
      Finset.sum_congr rfl fun t _ => by simp only [hv]; congr 1; ring
    rw [h3, ← ih]
    linear_combination e2 - e1 + h2

/-- The sum of `eq:joint-pair`. -/
def pairSum (g L : ℕ) (ρ c : ℕ → ℤ → K) (m n : ℤ) : K :=
  ∑ a ∈ Finset.range (L + 1),
    if g ∣ a then ρ a m * (c a n - c a (m + n + a)) + ρ a n * (c a m - c a (m + n + a)) else 0

/-- `H_m(n)`: the terms of `pairSum` at `a > 0` carrying the pulse `m`. -/
def pairHigh (g L : ℕ) (ρ c : ℕ → ℤ → K) (m n : ℤ) : K :=
  ∑ a ∈ Finset.range L,
    if g ∣ a + 1 then ρ (a + 1) m * (c (a + 1) n - c (a + 1) (n + ((a + 1 : ℕ) : ℤ))) else 0

/-- The terms of `pairSum` at `a > 0` carrying the receiver `n`, with the pulse `m ∈ V_*` replaced
by zero. -/
def pairRecv (g L : ℕ) (ρ c : ℕ → ℤ → K) (n : ℤ) : K :=
  ∑ a ∈ Finset.range L,
    if g ∣ a + 1 then ρ (a + 1) n * (c (a + 1) 0 - c (a + 1) (n + ((a + 1 : ℕ) : ℤ))) else 0

variable {g D L : ℕ} {ρ c : ℕ → ℤ → K}

/-- The higher levels `c a`, `g ∣ a`, `1 ≤ a ≤ L`, have period `D` on `V`, for every integer
multiple of `D`. -/
theorem c_per_mul (hgD : g ∣ D) (hhigh : ∀ a, 1 ≤ a → a ≤ L → g ∣ a → ∀ y : ℤ, (g : ℤ) ∣ y →
      c a (y + D) = c a y) {a : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ L) (h3 : g ∣ a) {y : ℤ} (hy : (g : ℤ) ∣ y)
    (k : ℤ) : c a (y + k * D) = c a y := by
  refine per_int_mul (S := fun y => (g : ℤ) ∣ y) (fun z => ?_) (fun z hz => hhigh a h1 h2 h3 z hz) hy k
  have : (g : ℤ) ∣ D := by exact_mod_cast hgD
  exact ⟨fun h => dvd_add h this, fun h => by simpa using dvd_sub h this⟩

/-- **The split of the pair sum.**  For a pulse `m ∈ V_*` and a receiver `n ∈ V`. -/
theorem pairSum_split (hgD : g ∣ D) (hhigh : ∀ a, 1 ≤ a → a ≤ L → g ∣ a → ∀ y : ℤ, (g : ℤ) ∣ y →
      c a (y + D) = c a y) {m n : ℤ} (hm : (D : ℤ) ∣ m) (hn : (g : ℤ) ∣ n) :
    pairSum g L ρ c m n =
      (ρ 0 m * (c 0 n - c 0 (m + n)) + ρ 0 n * (c 0 m - c 0 (m + n))) + pairHigh g L ρ c m n +
        pairRecv g L ρ c n := by
  obtain ⟨k, rfl⟩ := hm
  unfold pairSum pairHigh pairRecv
  rw [Finset.sum_range_succ']
  have hz : (g : ℤ) ∣ 0 := dvd_zero _
  have e0 : (if g ∣ 0 then ρ 0 (D * k) * (c 0 n - c 0 (D * k + n + ((0 : ℕ) : ℤ))) +
      ρ 0 n * (c 0 (D * k) - c 0 (D * k + n + ((0 : ℕ) : ℤ))) else 0) =
      ρ 0 (D * k) * (c 0 n - c 0 (D * k + n)) + ρ 0 n * (c 0 (D * k) - c 0 (D * k + n)) := by
    simp
  have hsum : ∑ a ∈ Finset.range L,
      (if g ∣ a + 1 then
        ρ (a + 1) (D * k) * (c (a + 1) n - c (a + 1) (D * k + n + ((a + 1 : ℕ) : ℤ))) +
          ρ (a + 1) n * (c (a + 1) (D * k) - c (a + 1) (D * k + n + ((a + 1 : ℕ) : ℤ)))
       else 0) =
      ∑ a ∈ Finset.range L,
        ((if g ∣ a + 1 then ρ (a + 1) (D * k) *
            (c (a + 1) n - c (a + 1) (n + ((a + 1 : ℕ) : ℤ))) else 0) +
          (if g ∣ a + 1 then ρ (a + 1) n *
            (c (a + 1) 0 - c (a + 1) (n + ((a + 1 : ℕ) : ℤ))) else 0)) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have haL : a + 1 ≤ L := Finset.mem_range.1 ha
    by_cases hga : g ∣ a + 1
    · simp only [hga, ↓reduceIte]
      have hgn' : (g : ℤ) ∣ n + ((a + 1 : ℕ) : ℤ) := dvd_add hn (by exact_mod_cast hga)
      have e1 : c (a + 1) (D * k + n + ((a + 1 : ℕ) : ℤ)) = c (a + 1) (n + ((a + 1 : ℕ) : ℤ)) := by
        have := c_per_mul hgD hhigh (a := a + 1) (by omega) haL hga hgn' k
        rw [← this]; congr 1; ring
      have e2 : c (a + 1) (D * k) = c (a + 1) 0 := by
        have := c_per_mul hgD hhigh (a := a + 1) (by omega) haL hga (y := 0) hz k
        rw [← this]; congr 1; ring
      rw [e1, e2]
    · simp [hga]
  rw [e0, hsum, Finset.sum_add_distrib]
  ring

/-- **`H_m` has period `D` on `V`** (for every integer multiple of `D`). -/
theorem pairHigh_per (hgD : g ∣ D) (hhigh : ∀ a, 1 ≤ a → a ≤ L → g ∣ a → ∀ y : ℤ, (g : ℤ) ∣ y →
      c a (y + D) = c a y) (m : ℤ) {n : ℤ} (hn : (g : ℤ) ∣ n) (k : ℤ) :
    pairHigh g L ρ c m (n + k * D) = pairHigh g L ρ c m n := by
  unfold pairHigh
  refine Finset.sum_congr rfl fun a ha => ?_
  have haL : a + 1 ≤ L := Finset.mem_range.1 ha
  by_cases hga : g ∣ a + 1
  · simp only [hga, ↓reduceIte]
    have hgn' : (g : ℤ) ∣ n + ((a + 1 : ℕ) : ℤ) := dvd_add hn (by exact_mod_cast hga)
    have e1 := c_per_mul hgD hhigh (a := a + 1) (by omega) haL hga hn k
    have e2 := c_per_mul hgD hhigh (a := a + 1) (by omega) haL hga hgn' k
    rw [show n + k * D + ((a + 1 : ℕ) : ℤ) = n + ((a + 1 : ℕ) : ℤ) + k * D by ring, e1, e2]
  · simp [hga]

/-- **`H_m` sums to zero over the cosets `V/V_*`**: translation by an effective `a` permutes them. -/
theorem pairHigh_coset_sum (hgD : g ∣ D) (hg : 0 < g)
    (hhigh : ∀ a, 1 ≤ a → a ≤ L → g ∣ a → ∀ y : ℤ, (g : ℤ) ∣ y → c a (y + D) = c a y) (m : ℤ) :
    ∑ t ∈ Finset.range (D / g), pairHigh g L ρ c m ((t : ℤ) * g) = 0 := by
  obtain ⟨N, hN⟩ := hgD
  have hNg : D / g = N := by rw [hN, Nat.mul_div_cancel_left _ hg]
  rw [hNg]
  unfold pairHigh
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a ha => ?_
  have haL : a + 1 ≤ L := Finset.mem_range.1 ha
  by_cases hga : g ∣ a + 1
  · simp only [hga, ↓reduceIte]
    obtain ⟨b, hb⟩ := hga
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    have hu : ∀ t : ℕ, (fun t : ℕ => c (a + 1) ((t : ℤ) * g)) (t + N) =
        (fun t : ℕ => c (a + 1) ((t : ℤ) * g)) t := by
      intro t
      have := hhigh (a + 1) (by omega) haL ⟨b, hb⟩ ((t : ℤ) * g) (dvd_mul_left _ _)
      simp only
      rw [show (((t + N : ℕ) : ℤ)) * g = (t : ℤ) * g + D by rw [hN]; push_cast; ring, this]
    have hs := sum_range_shift_periodic (fun t : ℕ => c (a + 1) ((t : ℤ) * g)) N hu b
    have e : ∀ t : ℕ, c (a + 1) ((t : ℤ) * g + ((a + 1 : ℕ) : ℤ)) =
        (fun t : ℕ => c (a + 1) ((t : ℤ) * g)) (t + b) := by
      intro t
      simp only
      congr 1
      rw [hb]; push_cast; ring
    simp only [e, hs, sub_self, mul_zero]
  · simp [hga]

end SkewRestorationClock.Joint
