/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Periods.Stop

/-!
# The first attaining date and the stop

`eq:first-attainment`, `eq:first-attainment-bounds` and the stop rule preceding
`prop:stopped-period`, with the arithmetic of `eq:missed-lift` and of the final assembly.

`V` is the set of visible exponent pairs `(I, J)` of the normalized gridded comparison, those
with `G'_{I,J} ≠ 0` and `M₀ + γ < I + J ≤ M₀ + C`; the relative cost of such a pair is
`I + J - (M₀ + γ)`.
-/

namespace SkewExistenceAyb

open Finset

/-- The gcd of `B` and of the exponents of the visible pairs of relative cost at most `u`. -/
def visibleGcd (B m : ℕ) (V : Finset (ℕ × ℕ)) (u : ℕ) : ℕ :=
  Nat.gcd B ((V.filter fun p => p.1 + p.2 ≤ m + u).gcd fun p => Nat.gcd p.1 p.2)

theorem visibleGcd_dvd_exponents {B m u : ℕ} {V : Finset (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ V)
    (hu : p.1 + p.2 ≤ m + u) : visibleGcd B m V u ∣ p.1 ∧ visibleGcd B m V u ∣ p.2 := by
  have h : visibleGcd B m V u ∣ Nat.gcd p.1 p.2 :=
    (Nat.gcd_dvd_right _ _).trans
      (Finset.gcd_dvd (f := fun p : ℕ × ℕ => Nat.gcd p.1 p.2) (mem_filter.2 ⟨hp, hu⟩))
  exact ⟨h.trans (Nat.gcd_dvd_left _ _), h.trans (Nat.gcd_dvd_right _ _)⟩

/-- **The first attaining date** `U₀` of `eq:first-attainment`.  With `m = M₀ + γ` and visible
costs at most `Ω`, there is a `U₀ ≤ Ω` at which `K = visibleGcd B m V Ω` is attained; it is zero
when `K = B`, is attained for the first time, and is a multiple of `K`. -/
theorem exists_first_attainment {B m Ω : ℕ} {V : Finset (ℕ × ℕ)}
    (hlow : ∀ p ∈ V, m < p.1 + p.2) (hm : visibleGcd B m V Ω ∣ m) :
    ∃ U₀ ≤ Ω, visibleGcd B m V U₀ = visibleGcd B m V Ω ∧
      (visibleGcd B m V Ω = B → U₀ = 0) ∧
      (∀ u < U₀, visibleGcd B m V u ≠ visibleGcd B m V Ω) ∧
      visibleGcd B m V Ω ∣ U₀ := by
  classical
  have hex : ∃ u, visibleGcd B m V u = visibleGcd B m V Ω := ⟨Ω, rfl⟩
  have h0 : visibleGcd B m V 0 = B := by
    have : V.filter (fun p => p.1 + p.2 ≤ m + 0) = ∅ :=
      filter_eq_empty_iff.2 fun p hp => by have := hlow p hp; omega
    rw [visibleGcd, this, gcd_empty, Nat.gcd_zero_right]
  set U₀ := Nat.find hex with hU
  have hspec : visibleGcd B m V U₀ = visibleGcd B m V Ω := Nat.find_spec hex
  have hmin : ∀ u < U₀, visibleGcd B m V u ≠ visibleGcd B m V Ω := fun u hu => Nat.find_min hex hu
  refine ⟨U₀, Nat.find_min' hex rfl, hspec, fun hK => ?_, hmin, ?_⟩
  · exact Nat.le_zero.1 (Nat.find_min' hex (h0.trans hK.symm))
  rcases Nat.eq_zero_or_pos U₀ with hz | hpos
  · rw [hz]; exact dvd_zero _
  -- the actual pivot
  obtain ⟨p, hp, hpu⟩ : ∃ p ∈ V, p.1 + p.2 = m + U₀ := by
    by_contra hcon
    have : V.filter (fun p => p.1 + p.2 ≤ m + U₀) =
        V.filter (fun p => p.1 + p.2 ≤ m + (U₀ - 1)) := by
      refine filter_congr fun p hp => ⟨fun h => ?_, fun h => by omega⟩
      have : p.1 + p.2 ≠ m + U₀ := fun e => hcon ⟨p, hp, e⟩
      omega
    refine hmin (U₀ - 1) (by omega) ?_
    rw [← hspec, visibleGcd, visibleGcd, this]
  have h := visibleGcd_dvd_exponents (B := B) hp hpu.le
  rw [hspec, ] at h
  have h2 := dvd_add h.1 h.2
  rw [hpu] at h2
  exact (Nat.dvd_add_right hm).1 h2

/-- **`eq:first-attainment-bounds`**: with `S = U₀ + K`, `S ≤ h`, `S ≤ Ω + K ≤ C` and `S ≤ a`.
The data are those of `eq:terminal-data` with `Ω = C - γ`, `ε = C - a < g`, and `B ≤ a`. -/
theorem first_attainment_bounds {g h B K γ a C Ω ε U₀ : ℕ} (hgK : g ∣ K)
    (hKB : K ∣ B) (hBh : B ∣ h) (hBγ : B ∣ γ) (hγ : 0 < γ) (hΩ : γ + Ω = C) (hε : a + ε = C)
    (hεg : ε < g) (hBa : B ≤ a) (hU : U₀ ≤ Ω) (hUh : U₀ < h) (hKU : K ∣ U₀)
    (hU0 : K = B → U₀ = 0) :
    U₀ + K ≤ h ∧ U₀ + K ≤ Ω + K ∧ Ω + K ≤ C ∧ U₀ + K ≤ a := by
  have hKγ : K ∣ γ := hKB.trans hBγ
  have hKγle : K ≤ γ := Nat.le_of_dvd hγ hKγ
  have hK : 0 < K := Nat.pos_of_dvd_of_pos hKγ hγ
  have hgKle : g ≤ K := Nat.le_of_dvd hK hgK
  refine ⟨?_, by omega, by omega, ?_⟩
  · have hd : K ∣ h - U₀ := Nat.dvd_sub (hKB.trans hBh) hKU
    have := Nat.le_of_dvd (by omega) hd
    omega
  rcases eq_or_lt_of_le hKγle with heq | hlt
  · have hBK : K = B := Nat.dvd_antisymm hKB (heq ▸ hBγ)
    rw [hU0 hBK, Nat.zero_add, hBK]
    exact hBa
  · have hd : K ∣ γ - K := Nat.dvd_sub hKγ dvd_rfl
    have := Nat.le_of_dvd (by omega) hd
    omega

/-- **The stop before `prop:stopped-period`.**  `A j` is the set of exponents at the nonzero
pairs of relative cost `j` on `X`, all multiples of `g`.  There is a first stop `J ≤ S` with
`E = stopDivisor K Ω A J`, `g ∣ E ∣ K` and `E ∣ J`; in the first stopping case `S ≤ Ω + 1`
it is `J = S` with `E = K`. -/
theorem exists_stop {g K Ω S : ℕ} {A : ℕ → Finset ℕ} (hgK : g ∣ K)
    (hA : ∀ z, ∀ x ∈ A z, g ∣ x) (hKS : K ∣ S) :
    ∃ J ≤ S, g ∣ stopDivisor K Ω A J ∧ stopDivisor K Ω A J ∣ K ∧ stopDivisor K Ω A J ∣ J ∧
      (∀ j, Ω < j → j < J → ¬ stopDivisor K Ω A j ∣ j) ∧
      (S ≤ Ω + 1 → J = S ∧ stopDivisor K Ω A J = K) := by
  have empty : ∀ J, J ≤ Ω + 1 → stopDivisor K Ω A J = K := fun J hJ => by
    have : Ioo Ω J = ∅ := eq_empty_of_forall_notMem fun x hx => by
      rw [mem_Ioo] at hx
      omega
    rw [stopDivisor, this, biUnion_empty, gcd_empty, Nat.gcd_zero_right]
  by_cases hΩ : Ω < S
  · obtain ⟨J, hJ, hJS, hd, hmin⟩ := exists_first_stop A hΩ hKS
    refine ⟨J, hJS, dvd_stopDivisor hgK hA, stopDivisor_dvd _ _ _ _, hd, hmin, fun h => ?_⟩
    have hJS' : J = S := by omega
    exact ⟨hJS', empty J (by omega)⟩
  · have hE := empty S (by omega)
    refine ⟨S, le_rfl, dvd_stopDivisor hgK hA, stopDivisor_dvd _ _ _ _, by rw [hE]; exact hKS, ?_,
      fun _ => ⟨rfl, hE⟩⟩
    intro j h1 h2
    omega

/-- The final assembly of `prop:stopped-period`: a counted cost below the stop, on `E`, plus a
level below `E`, stays below the stop, where the individual steps are proved. -/
theorem counted_cost_add_lt {E J v s : ℕ} (hJ : E ∣ J) (hv : E ∣ v) (hvJ : v < J) (hs : s < E) :
    v + s < J := by
  have h := Nat.le_of_dvd (by omega) (Nat.dvd_sub hJ hv)
  omega

/-- **`eq:missed-lift`**: at `D = K`, when the lift `K - g + d'` is not fitted, `Ω - U₀ < g` and
`U₀ + d' < i`. -/
theorem missed_lift {g K d' i Ω U₀ : ℕ} (hgK : g ≤ K) (hd : 0 < d') (hU : U₀ ≤ Ω)
    (hi : i < U₀ + K) (hmiss : K - g + d' < i - Ω) : Ω - U₀ < g ∧ U₀ + d' < i := by
  omega

/-- The hypotheses of `first_attainment_bounds` are satisfiable with `0 < U₀` and `K < B`. -/
example : (2 : ℕ) + 2 ≤ 8 ∧ 2 + 2 ≤ 3 + 2 ∧ 3 + 2 ≤ 7 ∧ 2 + 2 ≤ 6 :=
  first_attainment_bounds (g := 2) (h := 8) (B := 4) (K := 2) (γ := 4) (a := 6) (C := 7) (Ω := 3)
    (ε := 1) (U₀ := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by omega)

end SkewExistenceAyb
