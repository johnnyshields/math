-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosCapStep.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosCapStep.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosCapStep.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosKernel
import SkewRibbonRecognition.Completion.PosChart

/-!
# The cap term in series form

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": `[z^{nr+τ}] H Z P_n = [z^{nr+τ}] Q Z` for `τ < v`.  With `posHPn n m` the literal
coefficient of `z^m` in `H P_n` (`P_n = [P]_{< nr+v}`), the chart recurrence gives
`posHPn n m = [z^m] Q` for `m < nr + v`, so `capP n = ∑_k Z_k posHPn n (nr + τ - k)`
(`pos_cap_step`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

variable {K : Type} [Field K] [Algebra ℚ K]

/-- The coefficient of `z^m` in `H P_n`, `P_n = z^t - ∑_{c + ℓ r < n r + v} g_{c,ℓ} z^{c+ℓr}`. -/
def posHPn (r v t : ℕ) (C : Finset ℕ) (h : ℕ → K) (g : ℕ → ℕ → K) (n : ℕ) (m : ℤ) : K :=
  Hl h (m - t) - ∑ c ∈ C, ∑ ℓ ∈ range (n + 1),
    if 0 ≤ m - ((c : ℤ) + ℓ * r) ∧ (c : ℤ) + ℓ * r < n * r + v then
      g c ℓ * Hl h (m - c - ℓ * r) else 0

/-- `qSz` at a nonnegative argument is the coefficient of the chart. -/
theorem qSz_chart {r L t : ℕ} {C B0 : Finset ℕ} {h : ℕ → K} {g q : ℕ → ℕ → K} (hr : 0 < r)
    (hrec : ChartRecurrenceP r L t C B0 h g q) {m : ℕ} (hm : m ≤ r * (L + 1) - 1) :
    qSz r B0 q (m : ℤ) = posS r t C h g m := by
  classical
  rw [hrec m hm]
  unfold qSz
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  rw [Finset.sum_eq_single (m % r)]
  · by_cases hB : m % r ∈ B0
    · simp [hB]
    · have h1 : 0 ≤ (m : ℤ) - ((m % r : ℕ) : ℤ) := by
        have := Nat.mod_le m r; omega
      have h2 : (r : ℤ) ∣ (m : ℤ) - ((m % r : ℕ) : ℤ) := by
        have := Nat.div_add_mod m r
        exact ⟨(m / r : ℕ), by push_cast; nlinarith [this]⟩
      rw [if_pos ⟨hB, h1, h2⟩, if_neg hB]
      have e : (((m : ℤ) - ((m % r : ℕ) : ℤ)) / r).toNat = m / r := by
        have := Nat.div_add_mod m r
        have e1 : ((m : ℤ) - ((m % r : ℕ) : ℤ)) / r = ((m / r : ℕ) : ℤ) := by
          rw [Int.ediv_eq_iff_eq_mul_left hr'.ne' h2]
          push_cast; nlinarith [this]
        rw [e1, Int.toNat_natCast]
      rw [e]
  · intro d hd hne
    rw [if_neg]
    rintro ⟨-, h1, ⟨k, hk⟩⟩
    apply hne
    have hdr := Finset.mem_range.1 hd
    have hmk : (m : ℤ) = d + r * k := by linarith
    have hk0 : 0 ≤ k := by
      by_contra hn; push_neg at hn
      nlinarith
    obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    have hmk' : m = d + r * k' := by exact_mod_cast hmk
    rw [hmk', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdr]
  · intro hn; exact absurd (Finset.mem_range.2 (Nat.mod_lt _ hr)) hn

theorem posHPn_chart {r v L t n : ℕ} {C : Finset ℕ} {B0 : Finset ℕ} {h : ℕ → K} {g q : ℕ → ℕ → K}
    (hr : 0 < r) (hvr : v < r) (hrec : ChartRecurrenceP r L t C B0 h g q) (hnL : n ≤ L) {m : ℕ}
    (hm : m < n * r + v) : posHPn r v t C h g n (m : ℤ) = posS r t C h g m := by
  classical
  unfold posHPn posS
  congr 1
  have hdiv : m / r < n + 1 := by
    apply Nat.div_lt_of_lt_mul
    nlinarith
  have hpt : ∀ c j : ℕ, (if 0 ≤ (m : ℤ) - ((c : ℤ) + j * r) ∧ (c : ℤ) + j * r < n * r + v then
      g c j * Hl h (m - c - j * r) else 0) =
      (if c + j * r ≤ m then g c j * h (m - (c + j * r)) else 0) := by
    intro c j
    by_cases hle : c + j * r ≤ m
    · have h1 : 0 ≤ (m : ℤ) - ((c : ℤ) + j * r) := by
        have : ((c + j * r : ℕ) : ℤ) ≤ m := by exact_mod_cast hle
        push_cast at this; linarith
      have h2 : (c : ℤ) + j * r < n * r + v := by
        have : ((m : ℕ) : ℤ) < n * r + v := by exact_mod_cast hm
        have : ((c + j * r : ℕ) : ℤ) ≤ m := by exact_mod_cast hle
        push_cast at this; linarith
      rw [if_pos ⟨h1, h2⟩, if_pos hle]
      unfold Hl
      rw [if_neg (by linarith)]
      have : (((m : ℤ) - c - j * r).toNat) = m - (c + j * r) := by omega
      rw [this]
    · have : ¬ (0 ≤ (m : ℤ) - ((c : ℤ) + j * r)) := by
        intro h1
        apply hle
        have : ((c + j * r : ℕ) : ℤ) ≤ m := by push_cast; linarith
        exact_mod_cast this
      rw [if_neg (fun hh => this hh.1), if_neg hle]
  have hsum : ∀ c ∈ C, ∑ ℓ ∈ range (n + 1), (if 0 ≤ (m : ℤ) - ((c : ℤ) + ℓ * r) ∧
      (c : ℤ) + ℓ * r < n * r + v then g c ℓ * Hl h (m - c - ℓ * r) else 0) =
      ∑ j ∈ range (m / r + 1), if c + j * r ≤ m then g c j * h (m - (c + j * r)) else 0 := by
    intro c _
    rw [Finset.sum_congr rfl (fun j _ => hpt c j)]
    symm
    refine Finset.sum_subset (fun j hj => ?_) (fun j hj hnot => ?_)
    · have := Finset.mem_range.1 hj
      exact Finset.mem_range.2 (by omega)
    · rw [if_neg]
      intro hle
      have : j ≤ m / r := by
        apply (Nat.le_div_iff_mul_le hr).2
        nlinarith
      exact hnot (Finset.mem_range.2 (by omega))
  rw [Finset.sum_congr rfl hsum]

/-- `qSz` at a negative argument vanishes. -/
theorem qSz_of_neg {S : Type*} [CommRing S] (r : ℕ) (B0 : Finset ℕ) (q : ℕ → ℕ → S) {e : ℤ}
    (he : e < 0) : qSz r B0 q e = 0 := by
  unfold qSz
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [if_neg]
  rintro ⟨-, h, -⟩
  have : (0 : ℤ) ≤ d := by positivity
  omega

theorem posHPn_neg {r v t n : ℕ} {C : Finset ℕ} {h : ℕ → K} {g : ℕ → ℕ → K} {m : ℤ} (hm : m < 0) :
    posHPn r v t C h g n m = 0 := by
  unfold posHPn Hl
  rw [if_pos (by omega), zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun ℓ _ => ?_
  rw [if_neg]
  rintro ⟨h1, -⟩
  have : (0 : ℤ) ≤ c := by positivity
  have : (0 : ℤ) ≤ ℓ * r := by positivity
  omega

/-- **The cap step.**  `capP n = ∑_k Z_k [z^{nr+τ-k}] H P_n` for `0 ≤ τ`, `τ < v < r`, `n ≤ L`. -/
theorem pos_cap_step {r v L t n : ℕ} {τ : ℤ} {C B0 : Finset ℕ} {h : ℕ → K} {g q : ℕ → ℕ → K}
    (hr : 0 < r) (hvr : v < r) (hτ : τ < v) (hrec : ChartRecurrenceP r L t C B0 h g q)
    (hnL : n ≤ L) (Z : ℕ → K) :
    capP r v τ B0 Z q n = ∑ k ∈ range v, Z k * posHPn r v t C h g n ((n : ℤ) * r + τ - k) := by
  unfold capP
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  congr 1
  by_cases hneg : (n : ℤ) * r + τ - k < 0
  · rw [qSz_of_neg r B0 q hneg, posHPn_neg hneg]
  · have hm : ((n : ℤ) * r + τ - k).toNat < n * r + v := by omega
    have hcast : (((n : ℤ) * r + τ - k).toNat : ℤ) = (n : ℤ) * r + τ - k := by omega
    rw [← hcast]
    have hmL : ((n : ℤ) * r + τ - k).toNat ≤ r * (L + 1) - 1 := by
      have : n * r + v ≤ r * (L + 1) := by nlinarith
      omega
    rw [qSz_chart hr hrec hmL, posHPn_chart hr hvr hrec hnL hm]

end SkewRibbonRecognition
