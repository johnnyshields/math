/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.Turned
import SkewExistenceAyb.ForceInputs.EdgeEntry

/-!
# `eq:edge-interior`

The restriction of the three convolutions of `∇_y [C]_{IJ}` to `1 ≤ u, w < n` by the cuts, and
the difference of the two headings.  Here `z = R + n`, `I = s + R + u₀`, `J = s - l`.
-/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.ForceInputs
open PowerSeries (coeff)

variable {A F B : Diagram} {N : ℕ}

/-- **The restriction by the cuts.**  On one heading `A`, with the before-`z` cuts of `A` and of
its turn, the cuts in front of and behind the weak interval `[s, s + R]`, and the two identities of
`eq:true-turned-ends`, `∇_{z+t} [C]_{IJ}` is
`∑_{u+w=n+t} A_u B_w - ∑_w C[R+u₀+w, z+t] B_w - ∑_u A_u C_*[R+l+u, z+t]`,
`A_u = C[R+u₀, R+u]`, `B_w = C_*[R+l, R+w]`, all of `u, w` in `[1, n)`. -/
theorem nabla_restrict (hA : IsConnectedSkew A) (hN : span A = N) (hN' : span (rotate A) = N)
    {s R n u₀ l t : ℕ} (n0 : 0 < n) (ns : n ≤ s) (top : s + R + n ≤ N) (u0n : u₀ < n)
    (ln : l < n) (tN : R + n + t ≤ N) (y : ℕ+) (hy : (y : ℕ) = R + n + t)
    (cutz : IsCut A (R + n - 1)) (cut_front : IsCut A (s - n)) (cut_back : IsCut A (s + R + n - 1))
    (cutz' : IsCut (rotate A) (R + n - 1))
    (follow : ∀ u ∈ Icc 1 (n - 1),
      kernelEntry hA hN (s + R + u₀) (s + R + u) = kernelEntry hA hN (R + u₀) (R + u))
    (precede : ∀ w ∈ Icc 1 (n - 1), kernelEntry hA hN (s - w) (s - l)
      = kernelEntry (isConnectedSkew_rotate hA) hN' (R + l) (R + w)) :
    nab hA N y (kernelEntry hA hN (s + R + u₀) (s - l))
      = (∑ u ∈ Icc (t + 1) (n - 1), kernelEntry hA hN (R + u₀) (R + u)
            * kernelEntry (isConnectedSkew_rotate hA) hN' (R + l) (R + (n + t - u)))
        - (∑ w ∈ Icc 1 (n - 1), kernelEntry hA hN (R + u₀ + w) y
            * kernelEntry (isConnectedSkew_rotate hA) hN' (R + l) (R + w))
        - ∑ u ∈ Icc 1 (n - 1), kernelEntry hA hN (R + u₀) (R + u)
            * kernelEntry (isConnectedSkew_rotate hA) hN' (R + l + u) y := by
  set C := kernelEntry hA hN with hC
  set Cs := kernelEntry (isConnectedSkew_rotate hA) hN' with hCs
  have zero : ∀ {c i j : ℕ}, IsCut A c → i ≤ c → c < j → j ≤ N → C i j = 0 := fun cut a b c =>
    kernelEntry_eq_zero_of_cut hA hN cut a b c
  have JN : s - l ≤ N := by omega
  rw [nabla_entry hA hN hN' y (by omega) (show s + R + u₀ ≤ N by omega) JN, hy]
  simp only [← hC, ← hCs]
  refine congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_
  · have sub : Icc (s + R + t + 1) (s + R + n - 1) ⊆ Icc (R + n + t) N := fun k hk => by
      rw [mem_Icc] at hk ⊢
      omega
    rw [← sum_subset sub fun k hk out => ?_]
    · refine sum_nbij' (fun k => k - (s + R)) (fun u => s + R + u) (fun k hk => ?_)
        (fun u hu => ?_) (fun k hk => ?_) (fun u _ => by omega) fun k hk => ?_
      · simp only [mem_Icc] at hk ⊢
        omega
      · simp only [mem_Icc] at hu ⊢
        omega
      · simp only [mem_Icc] at hk
        omega
      · rw [mem_Icc] at hk
        obtain ⟨u, rfl⟩ : ∃ u, k = s + R + u := ⟨k - (s + R), by omega⟩
        rw [show s + R + u - (s + R) = u by omega,
          follow u (mem_Icc.2 (by omega)),
          show s + R + u - (R + n + t) = s - (n + t - u) by omega,
          precede _ (mem_Icc.2 (by omega))]
    · rw [mem_Icc] at hk out
      by_cases high : s + R + n - 1 < k
      · rw [zero cut_back (by omega) high (by omega), zero_mul]
      · rw [zero cut_front (show k - (R + n + t) ≤ s - n by omega) (by omega) JN, mul_zero]
  · have sub : Icc (s - (n - 1)) (s - 1) ⊆ range (s + R + u₀ + 1) := fun k hk => by
      rw [mem_Icc] at hk
      rw [mem_range]
      omega
    rw [← sum_subset sub fun k hk out => ?_]
    · refine sum_nbij' (fun k => s - k) (fun w => s - w) (fun k hk => ?_)
        (fun w hw => ?_) (fun k hk => ?_) (fun w hw => ?_) fun k hk => ?_
      · simp only [mem_Icc] at hk ⊢
        omega
      · simp only [mem_Icc] at hw ⊢
        omega
      · simp only [mem_Icc] at hk
        omega
      · simp only [mem_Icc] at hw
        omega
      · rw [mem_Icc] at hk
        obtain ⟨w, w1, w2, rfl⟩ : ∃ w, 1 ≤ w ∧ w ≤ n - 1 ∧ k = s - w :=
          ⟨s - k, by omega, by omega, by omega⟩
        rw [show s - (s - w) = w by omega, show s + R + u₀ - (s - w) = R + u₀ + w by omega,
          precede w (mem_Icc.2 ⟨w1, w2⟩)]
    · rw [mem_range] at hk
      rw [mem_Icc] at out
      by_cases low : k ≤ s - n
      · rw [zero cut_front low (by omega) JN, mul_zero]
      · rw [zero cutz (show s + R + u₀ - k ≤ R + n - 1 by omega) (by omega) (by omega), zero_mul]
  · have sub : Icc (s + R + 1) (s + R + (n - 1)) ⊆ Icc (s - l) N := fun k hk => by
      rw [mem_Icc] at hk ⊢
      omega
    rw [← sum_subset sub fun k hk out => ?_]
    · refine sum_nbij' (fun k => k - (s + R)) (fun u => s + R + u) (fun k hk => ?_)
        (fun u hu => ?_) (fun k hk => ?_) (fun u _ => by omega) fun k hk => ?_
      · simp only [mem_Icc] at hk ⊢
        omega
      · simp only [mem_Icc] at hu ⊢
        omega
      · simp only [mem_Icc] at hk
        omega
      · rw [mem_Icc] at hk
        obtain ⟨u, rfl⟩ : ∃ u, k = s + R + u := ⟨k - (s + R), by omega⟩
        rw [show s + R + u - (s + R) = u by omega, follow u (mem_Icc.2 (by omega)),
          show s + R + u - (s - l) = R + l + u by omega]
    · rw [mem_Icc] at hk out
      by_cases high : s + R + n - 1 < k
      · rw [zero cut_back (by omega) high (by omega), zero_mul]
      · rw [show Cs (k - (s - l)) (R + n + t) = 0 from
          kernelEntry_eq_zero_of_cut _ hN' cutz' (by omega) (by omega) tN, mul_zero]

/-- `Φ_t(s', o) = ∑_{i=1}^{s'+e-t} C[R+o, z-i] (Y[R+s', R+t+i] - Y[z+s'-i, z+t])`, `z = R + n`. -/
noncomputable def phi (C Y : ℕ → ℕ → HField) (R n e t s' o : ℕ) : HField :=
  ∑ i ∈ Icc 1 (s' + e - t),
    C (R + o) (R + n - i) * (Y (R + s') (R + t + i) - Y (R + n + s' - i) (R + n + t))

/-- The sum `Φ_t(s', o)` read over `u = t + i`, `w = n - i`. -/
theorem phi_eq (C Y : ℕ → ℕ → HField) {R n e t s' o : ℕ} (small : s' + e < n)
    (reach : ∀ i k, i + e < k → Y i k = 0) :
    phi C Y R n e t s' o
      = (∑ u ∈ Icc (t + 1) (n - 1), C (R + o) (R + (n + t - u)) * Y (R + s') (R + u))
        - ∑ w ∈ Icc 1 (n - 1), C (R + o) (R + w) * Y (R + s' + w) (R + n + t) := by
  unfold phi
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  · rw [sum_subset (s₂ := Icc 1 (n - 1 - t)) (Icc_subset_Icc le_rfl (by omega))
      fun i hi out => by
        rw [mem_Icc] at hi out
        rw [reach _ _ (by omega), mul_zero]]
    refine sum_nbij' (fun i => t + i) (fun u => u - t) (fun i hi => ?_) (fun u hu => ?_)
      (fun i _ => by omega) (fun u hu => ?_) fun i hi => ?_
    · simp only [mem_Icc] at hi ⊢
      omega
    · simp only [mem_Icc] at hu ⊢
      omega
    · simp only [mem_Icc] at hu
      omega
    · rw [mem_Icc] at hi
      rw [show R + n - i = R + (n + t - (t + i)) by omega, Nat.add_assoc R t i]
  · rw [sum_subset (s₂ := Icc 1 (n - 1)) (Icc_subset_Icc le_rfl (by omega))
      fun i hi out => by
        rw [mem_Icc] at hi out
        rw [reach _ _ (by omega), mul_zero]]
    refine sum_nbij' (fun i => n - i) (fun w => n - w) (fun i hi => ?_) (fun w hw => ?_)
      (fun i hi => ?_) (fun w hw => ?_) fun i hi => ?_
    · simp only [mem_Icc] at hi ⊢
      omega
    · simp only [mem_Icc] at hw ⊢
      omega
    · simp only [mem_Icc] at hi
      omega
    · simp only [mem_Icc] at hw
      omega
    · rw [mem_Icc] at hi
      rw [show R + n - i = R + (n - i) by omega,
        show R + n + s' - i = R + s' + (n - i) by omega]

/-- The facts on one heading used in `eq:edge-interior`: the before-`z` cuts of the diagram and its
turn, the cuts around the weak interval `[s, s + R]`, and `eq:true-turned-ends`. -/
structure Heading (hA : IsConnectedSkew A) (hN : span A = N) (hN' : span (rotate A) = N)
    (s R n u₀ l : ℕ) : Prop where
  cutz : IsCut A (R + n - 1)
  cut_front : IsCut A (s - n)
  cut_back : IsCut A (s + R + n - 1)
  cutz' : IsCut (rotate A) (R + n - 1)
  follow : ∀ u ∈ Icc 1 (n - 1),
    kernelEntry hA hN (s + R + u₀) (s + R + u) = kernelEntry hA hN (R + u₀) (R + u)
  precede : ∀ w ∈ Icc 1 (n - 1), kernelEntry hA hN (s - w) (s - l)
    = kernelEntry (isConnectedSkew_rotate hA) hN' (R + l) (R + w)

/-- `∇_y` of a difference. -/
theorem nab_sub (hA : IsConnectedSkew A) (y : ℕ+) (a b : HField) :
    nab hA N y (a - b) = nab hA N y a - nab hA N y b := by
  unfold nab
  simp only [dh_sub, mul_sub, sum_sub_distrib]

/-- **`eq:edge-interior`.**  `F`, `B` of span `N` with one `G`, `Y = C_F - C_B` of reach `e`,
`z = R + n`, `u₀ + l + e < n`.  With the facts `Heading` on both, and the turn of `B` equal to `F`
on the rows `R + l` (`turn`),
`∇_{z+t} Y_{s+R+u₀, s-l} = Φ_t(u₀, l) - Φ_t(l, u₀)`.  As `P_{x+v}(-v) = -Y_{s+R+u₀, s-l}`, this
is `∇_{z+t} P_{x+v}(-v) = Φ_t(l, u₀) - Φ_t(u₀, l)`. -/
theorem edge_interior (hF : IsConnectedSkew F) (hB : IsConnectedSkew B) (hNF : span F = N)
    (hNB : span B = N) (hNF' : span (rotate F) = N) (hNB' : span (rotate B) = N)
    (unit : wS hF = wS hB) {e s R n u₀ l t : ℕ} (small : u₀ + l + e < n) (ns : n ≤ s)
    (top : s + R + n ≤ N) (tN : R + n + t ≤ N) (y : ℕ+) (hy : (y : ℕ) = R + n + t)
    (reach : ∀ i k, i + e < k → pairY hF hB hNF hNB i k = 0)
    (headF : Heading hF hNF hNF' s R n u₀ l) (headB : Heading hB hNB hNB' s R n u₀ l)
    (turn : ∀ w ∈ Icc 1 (n - 1), kernelEntry (isConnectedSkew_rotate hB) hNB' (R + l) (R + w)
      = kernelEntry hF hNF (R + l) (R + w)) :
    nab hF N y (pairY hF hB hNF hNB (s + R + u₀) (s - l))
      = phi (kernelEntry hF hNF) (pairY hF hB hNF hNB) R n e t u₀ l
        - phi (kernelEntry hF hNF) (pairY hF hB hNF hNB) R n e t l u₀ := by
  have n0 : 0 < n := by omega
  have u0n : u₀ < n := by omega
  have ln : l < n := by omega
  have Y : ∀ i j, i ≤ N → j ≤ N →
      pairY hF hB hNF hNB i j = kernelEntry hF hNF i j - kernelEntry hB hNB i j := by
    intro i j hi hj
    have i1 : i < N + 1 := by omega
    have j1 : j < N + 1 := by omega
    rw [pairY, ent_of_lt _ i1 j1]
    rfl
  have yN : (y : ℕ) ≤ N := by omega
  have split : nab hF N y (pairY hF hB hNF hNB (s + R + u₀) (s - l))
      = nab hF N y (kernelEntry hF hNF (s + R + u₀) (s - l))
        - nab hB N y (kernelEntry hB hNB (s + R + u₀) (s - l)) := by
    rw [Y _ _ (by omega) (by omega), nab_sub]
    refine congrArg (nab hF N y (kernelEntry hF hNF (s + R + u₀) (s - l)) - ·) ?_
    unfold nab
    rw [unit]
  rw [split,
    nabla_restrict hF hNF hNF' n0 ns top u0n ln tN y hy headF.cutz headF.cut_front
      headF.cut_back headF.cutz' headF.follow headF.precede,
    nabla_restrict hB hNB hNB' n0 ns top u0n ln tN y hy headB.cutz headB.cut_front
      headB.cut_back headB.cutz' headB.follow headB.precede,
    phi_eq _ _ (by omega) reach, phi_eq _ _ (by omega) reach, ← hy]
  set C := kernelEntry hF hNF with hC
  set P := pairY hF hB hNF hNB with hP
  set Cs := kernelEntry (isConnectedSkew_rotate hF) hNF' with hCs
  set D := kernelEntry hB hNB with hD
  set Ds := kernelEntry (isConnectedSkew_rotate hB) hNB' with hDs
  have low : ∀ i, i ≤ R + n - 1 → C i y = 0 := fun i hi =>
    kernelEntry_eq_zero_of_cut hF hNF headF.cutz hi (by omega) yN
  have low' : ∀ i, i ≤ R + n - 1 → Ds i y = 0 := fun i hi =>
    kernelEntry_eq_zero_of_cut _ hNB' headB.cutz' hi (by omega) yN
  have other : ∀ i j, i ≤ N → j ≤ N → D i j = C i j - P i j := by
    intro i j hi hj
    rw [Y i j hi hj]
    ring
  have turned : ∀ i j, i ≤ N → 0 < j → j ≤ N → Cs i j = Ds i j - P i j := by
    intro i j hi j0 hj
    have h := kernelEntry_turn_sub hF hB hNF hNB hNF' hNB' unit hi j0 hj
    rw [← Y i j hi hj] at h
    linear_combination h
  have S1 : (∑ u ∈ Icc (t + 1) (n - 1), C (R + u₀) (R + u) * Cs (R + l) (R + (n + t - u)))
      - ∑ u ∈ Icc (t + 1) (n - 1), D (R + u₀) (R + u) * Ds (R + l) (R + (n + t - u))
      = (∑ u ∈ Icc (t + 1) (n - 1), C (R + l) (R + (n + t - u)) * P (R + u₀) (R + u))
        - ∑ u ∈ Icc (t + 1) (n - 1), C (R + u₀) (R + u) * P (R + l) (R + (n + t - u)) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_Icc] at hu
    have w : n + t - u ∈ Icc 1 (n - 1) := mem_Icc.2 (by omega)
    rw [turned _ _ (by omega) (by omega) (by omega), turn _ w,
      other (R + u₀) (R + u) (by omega) (by omega)]
    ring
  have S2 : (∑ w ∈ Icc 1 (n - 1), C (R + u₀ + w) y * Cs (R + l) (R + w))
      - ∑ w ∈ Icc 1 (n - 1), D (R + u₀ + w) y * Ds (R + l) (R + w)
      = ∑ w ∈ Icc 1 (n - 1), C (R + l) (R + w) * P (R + u₀ + w) y := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun w hw => ?_
    have hw' := mem_Icc.1 hw
    have cross : C (R + u₀ + w) y * P (R + l) (R + w) = 0 := by
      by_cases h : w ≤ l + e
      · rw [low _ (by omega), zero_mul]
      · rw [reach _ _ (by omega), mul_zero]
    rw [turned _ _ (by omega) (by omega) (by omega), turn w hw,
      other (R + u₀ + w) y (by omega) yN]
    linear_combination -cross
  have S3 : (∑ u ∈ Icc 1 (n - 1), C (R + u₀) (R + u) * Cs (R + l + u) y)
      - ∑ u ∈ Icc 1 (n - 1), D (R + u₀) (R + u) * Ds (R + l + u) y
      = -∑ u ∈ Icc 1 (n - 1), C (R + u₀) (R + u) * P (R + l + u) y := by
    rw [← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun u hu => ?_
    have hu' := mem_Icc.1 hu
    have cross : P (R + u₀) (R + u) * Ds (R + l + u) y = 0 := by
      by_cases h : u ≤ u₀ + e
      · rw [low' _ (by omega), mul_zero]
      · rw [reach _ _ (by omega), zero_mul]
    rw [turned _ _ (by omega) (by omega) yN, other (R + u₀) (R + u) (by omega) (by omega)]
    linear_combination cross
  have swap : ∑ u ∈ Icc (t + 1) (n - 1), C (R + u₀) (R + u) * P (R + l) (R + (n + t - u))
      = ∑ u ∈ Icc (t + 1) (n - 1), C (R + u₀) (R + (n + t - u)) * P (R + l) (R + u) := by
    refine sum_nbij' (fun u => n + t - u) (fun u => n + t - u) (fun u hu => ?_) (fun u hu => ?_)
      (fun u hu => ?_) (fun u hu => ?_) fun u hu => ?_
    all_goals simp only [mem_Icc] at hu ⊢
    any_goals omega
    rw [show n + t - (n + t - u) = u by omega]
  linear_combination S1 - S2 - S3 - swap

end SkewExistenceAyb.DescLoad
