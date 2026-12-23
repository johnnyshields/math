-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedHkeyQ1.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedHkeyQ1.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedHkeyQ1.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedHAFromRaw
import SkewRibbonRecognition.Cofaces.MixedE2T2
import SkewRibbonRecognition.Children.SplHcurlAlg

/-!
# The keyed cutoff sum from the `q = 1` identity at `(a, M)`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers` ("independently the full
outside curl gives `∑_D C_{a,D}[u^{D+a-1}]R(u)^p = 0` for every `a`"): at the cutoff pair
`(a, M)` the second wave is empty (`M ≤ k` never holds for `k < M`), and the first wave, with the
entries `c ρ_n`, reads `c ∑ ΔA(j,k)[a ≤ k] ρ_{j-k+a-1} = 0`.  Put in keyed-prefix form this is the
`hkey` premise of `hcurl_of_keyed` / `hcurl_of_adjDiff`.

* `t2Piece_eq_zero_of_x`.
* `hkey_of_q1`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset SkewRibbonRecognition.Comparison SkewGluing Endpoints

variable {K : Type*} [Field K]

theorem t2Piece_eq_zero_of_x {L : LandingData} (s c τ q : ℕ)
    (x : ℕ → CoordField (FineCoords L)) (hx : x q = 0) :
    t2Piece L s c τ x q = 0 := by
  classical
  unfold t2Piece
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
  rw [Finset.sum_eq_zero, mul_zero]
  intro ℓ _
  rw [hx]
  simp

/-- The box array of a natural-indexed array. -/
def boxArr (M : ℕ) (A : ℕ → ℕ → K) : ℤ → ℤ → K := fun j k =>
  if 1 ≤ j ∧ j ≤ M ∧ 0 ≤ k ∧ k < M then A j.toNat k.toNat else 0

theorem hkey_of_q1 (M : ℕ) (A : ℕ → ℕ → K) (e₀ e₁ : ℕ → K) (c : K) (hc : c ≠ 0) (rho : ℕ → K)
    (hE : Q1Entries e₀ e₁ c rho) {a : ℕ} (hq : Q1Raw M A e₀ e₁ a M) :
    ∑ D ∈ boxDist (M : ℤ), keyedPrefix (boxArr M A) (M : ℤ) (a : ℤ) D * hshift a rho D = 0 := by
  classical
  obtain ⟨he0, he1⟩ := hE
  -- the natural-indexed sum with the cutoff
  have h1 : ∑ j ∈ Icc 1 M, ∑ k ∈ range M, A j k *
      (if a ≤ k then hshift a rho ((j : ℤ) - k) else 0) = 0 := by
    have h2 : c * ∑ j ∈ Icc 1 M, ∑ k ∈ range M, A j k *
        (if a ≤ k then hshift a rho ((j : ℤ) - k) else 0) = 0 := by
      refine Eq.trans ?_ hq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      have hz : ¬ (M ≤ k ∧ 0 ≤ (j : ℤ) + M - k - ((M - a : ℕ) : ℤ) - 2 + 1) := fun h => by omega
      rw [if_neg hz, add_zero]
      unfold hshift
      by_cases h3 : a ≤ k
      · by_cases h4 : 0 ≤ ((j : ℤ) - k) + a - 1
        · rw [if_pos h3, if_pos h4, if_pos ⟨h3, by omega⟩, he0]
          have e : (((j : ℤ) + a - k - ((M - M : ℕ) : ℤ) - 2 + 1).toNat) = (((j : ℤ) - k) + a - 1).toNat := by
            omega
          rw [e]; ring
        · rw [if_pos h3, if_neg h4, if_neg (fun h => h4 (by omega))]; ring
      · rw [if_neg h3, if_neg (fun h => h3 h.1)]; ring
    exact (mul_eq_zero.mp h2).resolve_left hc
  -- regroup by distance
  have hreg := keyed_crossing_regroup (boxArr M A) (M : ℤ) (a : ℤ)
    (fun j k hj => by simp only [boxArr]; rw [if_neg (by omega)])
    (fun j k hk => by simp only [boxArr]; rw [if_neg (by omega)]) (hshift a rho)
  have hconv : ∑ j ∈ Icc (0 : ℤ) M, ∑ k ∈ Icc (0 : ℤ) M, boxArr M A j k *
      (if (a : ℤ) ≤ k then hshift a rho (j - k) else 0)
      = ∑ j ∈ Icc 1 M, ∑ k ∈ range M, A j k * (if a ≤ k then hshift a rho ((j : ℤ) - k) else 0) := by
    have inner : ∀ j : ℤ, ∑ k ∈ Icc (0 : ℤ) M, boxArr M A j k *
        (if (a : ℤ) ≤ k then hshift a rho (j - k) else 0)
        = ∑ m ∈ range M, boxArr M A j m * (if (a : ℤ) ≤ m then hshift a rho (j - m) else 0) := by
      intro j
      rw [sum_Icc_zero_nat (fun k => boxArr M A j k *
        (if (a : ℤ) ≤ k then hshift a rho (j - k) else 0)), Finset.sum_range_succ]
      have : boxArr M A j ((M : ℕ) : ℤ) = 0 := by simp [boxArr]
      rw [this, zero_mul, add_zero]
    rw [Finset.sum_congr rfl (fun j _ => inner j)]
    rw [sum_Icc_zero_nat (fun j => ∑ m ∈ range M, boxArr M A j m *
      (if (a : ℤ) ≤ m then hshift a rho (j - m) else 0)), Finset.sum_range_succ']
    have h0 : ∑ m ∈ range M, boxArr M A (((0 : ℕ) : ℤ)) m *
        (if (a : ℤ) ≤ m then hshift a rho (((0 : ℕ) : ℤ) - m) else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      have : boxArr M A (((0 : ℕ) : ℤ)) m = 0 := by simp [boxArr]
      rw [this, zero_mul]
    rw [h0, add_zero]
    have hI : Icc 1 M = Ico 1 (M + 1) := by ext x; simp [Finset.mem_Icc, Finset.mem_Ico]
    rw [hI, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr (by simp) fun n hn => ?_
    have hn' := Finset.mem_range.mp hn
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.mp hm
    have hb : boxArr M A ((n + 1 : ℕ) : ℤ) m = A (1 + n) m := by
      simp only [boxArr, Int.toNat_natCast, Int.toNat_natCast]
      rw [if_pos ⟨by omega, by omega, by omega, by omega⟩]
      rw [show n + 1 = 1 + n by omega]
    rw [hb]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_le] 
    congr 3 <;> push_cast <;> ring_nf
  rw [hconv, h1] at hreg
  linear_combination hreg

end SkewRibbonRecognition
