-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosKernel.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosKernel.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosKernel.lean (dependency closure of the cell admission)
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# The kernel of a positive finer, and its coefficient extraction

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width" (`rt:self-positive-scalar`, `rt:self-reader-correction`).  With
`Q = ∑_{d ∉ B₀} q_d(T) z^d`, `P = z^t - ∑_{c ∈ C₀} g_c(T) z^c` and `P_n = [P]_{< n r + v}`, the
kernel is `C_{nm} = [z^{(n+m) r + τ}] Q (P_n + P_m - P)` (`kerCP`) and the cap term is
`[z^{n r + τ}] Q Z` (`capP`).  Both are linear in the variables `q`, so, for any two weights
`c_{ij}`, `e_i`, the identity
`∑ c_{ij} C_{M-i,M-j} - ∑ e_i [z^{(M-i) r + τ}] Q Z = 0`
holding with the level-zero values `q_{d,0}`, `g_{c,0}` fixed gives, at each variable `q_{d,ℓ}`,
`ℓ ≥ 1`, with all positive-level `g` set to `0`, one linear relation (`pos_extract_unit`).
`pos_extract_direct` and `pos_extract_pair` read it at the direct reader `d ≡ τ - t` and at a
pair `d + c ≡ τ`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

section kernel

variable {S : Type*} [CommRing S]

/-- The coefficient of `z^e` in `Q = ∑_{d ∈ [0,r) ∖ B₀} q_d(z^r) z^d`, `e ∈ ℤ`. -/
def qSz (r : ℕ) (B0 : Finset ℕ) (q : ℕ → ℕ → S) (e : ℤ) : S :=
  ∑ d ∈ range r, if d ∉ B0 ∧ 0 ≤ e - d ∧ (r : ℤ) ∣ e - d then q d ((e - d) / r).toNat else 0

/-- `1` when the term `z^{c + ℓ r}` of `P` lies in `P_n = [P]_{< n r + v}`. -/
def inP (v n c ℓ : ℕ) : S := if ℓ < n ∨ (ℓ = n ∧ c < v) then 1 else 0

/-- The kernel `C_{nm} = [z^{(n+m) r + τ}] Q (P_n + P_m - P)`, `P = z^t - ∑ g_{c,ℓ} z^{c + ℓ r}`. -/
def kerCP (r v t : ℕ) (τ : ℤ) (B0 C0 : Finset ℕ) (q g : ℕ → ℕ → S) (n m : ℕ) : S :=
  qSz r B0 q (((n + m : ℕ) : ℤ) * r + τ - t) -
    ∑ c ∈ C0, ∑ ℓ ∈ range (n + m + 2),
      (inP v n c ℓ + inP v m c ℓ - 1) * g c ℓ * qSz r B0 q (((n + m : ℕ) : ℤ) * r + τ - c - ℓ * r)

/-- The cap term `[z^{n r + τ}] Q Z`, `Z = ∑_{k < v} Z_k z^k`. -/
def capP (r v : ℕ) (τ : ℤ) (B0 : Finset ℕ) (Z : ℕ → S) (q : ℕ → ℕ → S) (n : ℕ) : S :=
  ∑ k ∈ range v, Z k * qSz r B0 q ((n : ℤ) * r + τ - k)

/-- The whole relation `∑ c_{ij} C_{M-i,M-j} - ∑ e_i [z^{(M-i) r + τ}] Q Z`. -/
def relP (r v t : ℕ) (τ : ℤ) (B0 C0 : Finset ℕ) (Z : ℕ → S) (M : ℕ) (c : ℕ → ℕ → S) (e : ℕ → S)
    (q g : ℕ → ℕ → S) : S :=
  ∑ i ∈ range M, ∑ j ∈ range M, c i j * kerCP r v t τ B0 C0 q g (M - i) (M - j) -
    ∑ i ∈ range M, e i * capP r v τ B0 Z q (M - i)

theorem qSz_add (r : ℕ) (B0 : Finset ℕ) (q q' : ℕ → ℕ → S) (e : ℤ) :
    qSz r B0 (fun d ℓ => q d ℓ + q' d ℓ) e = qSz r B0 q e + qSz r B0 q' e := by
  unfold qSz
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

theorem relP_add (r v t : ℕ) (τ : ℤ) (B0 C0 : Finset ℕ) (Z : ℕ → S) (M : ℕ) (c : ℕ → ℕ → S)
    (e : ℕ → S) (q q' g : ℕ → ℕ → S) :
    relP r v t τ B0 C0 Z M c e (fun d ℓ => q d ℓ + q' d ℓ) g =
      relP r v t τ B0 C0 Z M c e q g + relP r v t τ B0 C0 Z M c e q' g := by
  unfold relP kerCP capP
  simp only [qSz_add, mul_add, Finset.sum_add_distrib]
  ring_nf
  simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_neg_distrib, mul_neg, Finset.sum_sub_distrib]
  ring

/-- The unit variable `q_{d₀, ℓ}`. -/
def unitQ (d₀ ℓ : ℕ) : ℕ → ℕ → S := fun d j => if d = d₀ ∧ j = ℓ then 1 else 0

theorem qSz_unit {r : ℕ} (hr : 0 < r) {B0 : Finset ℕ} {d₀ : ℕ} (hd : d₀ < r) (hB : d₀ ∉ B0)
    (ℓ : ℕ) (e : ℤ) : qSz r B0 (unitQ (S := S) d₀ ℓ) e = if e = d₀ + ℓ * r then 1 else 0 := by
  unfold qSz
  rw [Finset.sum_eq_single d₀]
  · by_cases he : e = d₀ + ℓ * r
    · subst he
      have h1 : ((d₀ : ℤ) + ℓ * r - d₀) = ℓ * r := by ring
      have h3 : ((ℓ : ℤ) * r) / r = ℓ := Int.mul_ediv_cancel _ (by exact_mod_cast hr.ne')
      have h0 : (0 : ℤ) ≤ (ℓ : ℤ) * r := by positivity
      simp [unitQ, h1, h3, hB, h0]
    · rw [if_neg he]
      split_ifs with h
      · obtain ⟨-, h0, k, hk⟩ := h
        have hkk : ((e - d₀) / r).toNat = k.toNat := by
          rw [hk, Int.mul_ediv_cancel_left _ (by exact_mod_cast hr.ne')]
        have hk0 : 0 ≤ k := by
          by_contra hn; push_neg at hn
          have : (r : ℤ) * k < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hr) hn
          omega
        simp only [unitQ, hkk]
        rw [if_neg]
        rintro ⟨-, h3⟩
        apply he
        have : (k.toNat : ℤ) = ℓ := by exact_mod_cast h3
        rw [Int.toNat_of_nonneg hk0] at this
        subst this
        linarith [hk, mul_comm (r : ℤ) (ℓ : ℤ)]
      · rfl
  · intro d _ hne
    simp [unitQ, hne]
  · intro h; exact absurd (Finset.mem_range.2 hd) h

/-- The coordinates held fixed during an extraction: level zero off `F0`, the whole row `s`, and
every level above `L`. -/
def PosFixed (F0 : Finset ℕ) (s L d ℓ : ℕ) : Prop := (ℓ = 0 ∧ d ∉ F0) ∨ d = s ∨ L < ℓ

/-- **The relation at one variable.**  If `relP = 0` for every `q`, `g` with the level-zero values
`q0`, `g0`, then at each `q_{d,ℓ}`, `d < r`, `d ∉ B₀`, `ℓ ≥ 1`, with every positive-level `g` zero,
one linear relation holds among the weights `c_{ij}`, `e_i`. -/
theorem pos_extract_unit {r v t : ℕ} (hr : 0 < r) {τ : ℤ} {B0 C0 F0 : Finset ℕ} {Z : ℕ → S}
    {M : ℕ} {c : ℕ → ℕ → S} {e : ℕ → S} {s L : ℕ} (hL : 2 * M + 1 ≤ L) (q0 g0 : ℕ → ℕ → S)
    (h : ∀ q g : ℕ → ℕ → S, (∀ d ℓ, PosFixed F0 s L d ℓ → q d ℓ = q0 d ℓ) →
      (∀ c ℓ, (ℓ = 0 ∨ L < ℓ) → g c ℓ = g0 c ℓ) → relP r v t τ B0 C0 Z M c e q g = 0)
    {d ℓ : ℕ} (hd : d < r) (hB : d ∉ B0) (hds : d ≠ s) (hℓ : 1 ≤ ℓ ∨ d ∈ F0) (hℓL : ℓ ≤ L) :
    ∑ i ∈ range M, ∑ j ∈ range M, c i j *
        ((if ((((M - i) + (M - j) : ℕ) : ℤ) * r + τ - t = d + ℓ * r) then 1 else 0) -
          ∑ c' ∈ C0, g0 c' 0 *
            (if ((((M - i) + (M - j) : ℕ) : ℤ) * r + τ - c' = d + ℓ * r) then 1 else 0)) =
      ∑ i ∈ range M, e i * ∑ k ∈ range v,
        Z k * (if (((M - i : ℕ) : ℤ) * r + τ - k = d + ℓ * r) then 1 else 0) := by
  classical
  set q2 : ℕ → ℕ → S := fun d' ℓ' => if PosFixed F0 s L d' ℓ' then q0 d' ℓ' else 0 with hq2
  set g1 : ℕ → ℕ → S := fun c' ℓ' => if ℓ' = 0 ∨ L < ℓ' then g0 c' ℓ' else 0 with hg1
  have hq1 : ∀ d' ℓ' : ℕ, PosFixed F0 s L d' ℓ' → q2 d' ℓ' + unitQ (S := S) d ℓ d' ℓ' = q0 d' ℓ' :=
    fun d' ℓ' hf => by
      simp only [hq2, unitQ, if_pos hf]
      rw [if_neg (fun hh => by
        obtain ⟨h1, h2⟩ := hh
        subst h1; subst h2
        rcases hf with ⟨h3, h4⟩ | h3 | h3
        · rcases hℓ with h5 | h5
          · omega
          · exact h4 h5
        · exact hds h3
        · omega)]; ring
  have h1 := h (fun d' ℓ' => q2 d' ℓ' + unitQ (S := S) d ℓ d' ℓ') g1 hq1
    (fun c' ℓ' hl => by simp [hg1, hl])
  have h2 := h q2 g1 (fun d' ℓ' hf => by simp [hq2, hf]) (fun c' ℓ' hl => by simp [hg1, hl])
  rw [relP_add, h2, zero_add] at h1
  unfold relP capP at h1
  have hker : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → n + m + 1 ≤ L →
      kerCP r v t τ B0 C0 (unitQ (S := S) d ℓ) g1 n m =
        (if (((n + m : ℕ) : ℤ) * r + τ - t = d + ℓ * r) then 1 else 0) -
          ∑ c' ∈ C0, g0 c' 0 *
            (if (((n + m : ℕ) : ℤ) * r + τ - c' = d + ℓ * r) then 1 else 0) := by
    intro n m hn hm hnmL
    unfold kerCP
    rw [qSz_unit hr hd hB]
    congr 1
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Finset.sum_eq_single 0]
    · have hn' : 0 < n := by omega
      have hm' : 0 < m := by omega
      simp only [inP, hg1, hn', hm', true_or, if_true, Nat.cast_zero, zero_mul, sub_zero,
        qSz_unit hr hd hB]
      split_ifs <;> ring
    · intro ℓ' hℓ' hne
      have := Finset.mem_range.1 hℓ'
      simp [hg1, hne, show ¬ L < ℓ' by omega]
    · intro h0; exact absurd (Finset.mem_range.2 (by omega)) h0
  have e1 : ∑ i ∈ range M, ∑ j ∈ range M, c i j *
      kerCP r v t τ B0 C0 (unitQ (S := S) d ℓ) g1 (M - i) (M - j) = ∑ i ∈ range M, ∑ j ∈ range M,
        c i j * ((if ((((M - i) + (M - j) : ℕ) : ℤ) * r + τ - t = d + ℓ * r) then 1 else 0) -
          ∑ c' ∈ C0, g0 c' 0 *
            (if ((((M - i) + (M - j) : ℕ) : ℤ) * r + τ - c' = d + ℓ * r) then 1 else 0)) :=
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
      have := Finset.mem_range.1 hi
      have := Finset.mem_range.1 hj
      rw [hker _ _ (by omega) (by omega) (by omega)]
  have e2 : ∑ i ∈ range M, e i * ∑ k ∈ range v,
      Z k * qSz r B0 (unitQ (S := S) d ℓ) (((M - i : ℕ) : ℤ) * r + τ - k) =
      ∑ i ∈ range M, e i * ∑ k ∈ range v,
        Z k * (if (((M - i : ℕ) : ℤ) * r + τ - k = d + ℓ * r) then 1 else 0) :=
    Finset.sum_congr rfl fun i _ => by
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [qSz_unit hr hd hB]
  rw [e1, e2, sub_eq_zero] at h1
  exact h1

end kernel

end SkewRibbonRecognition
