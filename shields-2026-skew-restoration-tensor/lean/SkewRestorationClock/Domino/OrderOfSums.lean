/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderOfSums.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Cyclic.Transfer
import SkewRestorationClock.Domino.Leading
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The order calculation of `lem:leading`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:leading`, proof, the order calculation: "a mixed sum of order
`l = lcm(m₀, n')`, or `l/2` when the full positive 2-adic exponents tie").

In `ℤ/pℤ`, identified with the product of the prime-power rings `ℤ/q^{k_q}ℤ`, take at each prime `q`
the elements `q^{k_q - α_q}` and `q^{k_q - β_q}`, `α_q = v_q(a)`, `β_q = v_q(b)`.  Their sum has
order `q^{max(α_q, β_q)}`, except that at `q = 2` with `α_2 = β_2 ≥ 1` it is `2^{α_2 - 1}`.  If
`b ∤ a` some prime has `β_q > α_q`, which multiplies the order by at least `3/2` even after the
possible loss at `2`.  This proves `OrderOfSumsStatement p` (`orderOfSumsStatement`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Finset
open scoped Function

variable (p : ℕ) [NeZero p]

local notation "PF" => p.primeFactors

/-- The element of `ℤ/pℤ` with coordinate `q^{k_q - ex q}` at each prime `q ∣ p`. -/
noncomputable def elemOf (ex : ℕ → ℕ) : ZMod p :=
  (crt p).symm fun q => (((q : ℕ) ^ (p.factorization q - ex q) : ℕ) : ZMod (q ^ p.factorization q))

variable {p}

theorem prod_pow_factorization {a : ℕ} (ha : a ≠ 0) (hap : a ∣ p) :
    a = ∏ q ∈ p.primeFactors, q ^ a.factorization q := by
  have hsub : a.factorization.support ⊆ p.primeFactors := by
    intro q hq
    rw [Nat.support_factorization] at hq
    exact Nat.primeFactors_mono hap (NeZero.ne p) hq
  have := Nat.prod_factorization_pow_eq_self ha
  rw [Finsupp.prod_of_support_subset _ hsub _ (fun q _ => pow_zero q)] at this
  exact this.symm

theorem coord_nsmul_eq_zero_iff {q k j : ℕ} (hq : 0 < q) (hjk : j ≤ k) (n : ℕ) :
    n • (((q ^ (k - j) : ℕ)) : ZMod (q ^ k)) = 0 ↔ q ^ j ∣ n := by
  rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  have : q ^ k = q ^ j * q ^ (k - j) := by rw [← pow_add]; congr 1; omega
  rw [this, mul_comm n, mul_comm (q ^ j)]
  exact Nat.mul_dvd_mul_iff_left (pow_pos hq _)

theorem prod_dvd_of_pairwise_coprime {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) {n : ℕ}
    (hco : (s : Set ι).Pairwise (Nat.Coprime on f)) (hd : ∀ i ∈ s, f i ∣ n) :
    ∏ i ∈ s, f i ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (hd a (Finset.mem_insert_self a s))
      (ih (hco.mono (by simp)) fun i hi => hd i (Finset.mem_insert_of_mem hi))
    refine Nat.Coprime.prod_right fun i hi => ?_
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    exact hco (by simp) (by simp [hi]) hne

theorem pairwise_coprime_pow (e : ℕ → ℕ) (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) :
    (s : Set ℕ).Pairwise (Nat.Coprime on fun q => q ^ e q) := by
  intro q hq r hr hne
  exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hs q hq) (hs r hr)).mpr hne)

theorem nsmul_elemOf_eq_zero_iff {ex : ℕ → ℕ}
    (hex : ∀ q ∈ p.primeFactors, ex q ≤ p.factorization q) (n : ℕ) :
    n • elemOf p ex = 0 ↔ ∀ q ∈ p.primeFactors, q ^ ex q ∣ n := by
  unfold elemOf
  rw [← map_nsmul, (crt p).symm.map_eq_zero_iff]
  constructor
  · intro h q hq
    have := congrFun h ⟨q, hq⟩
    simp only [Pi.smul_apply, Pi.zero_apply] at this
    exact (coord_nsmul_eq_zero_iff (Nat.prime_of_mem_primeFactors hq).pos (hex q hq) n).mp this
  · intro h
    funext q
    simp only [Pi.smul_apply, Pi.zero_apply]
    exact (coord_nsmul_eq_zero_iff (Nat.prime_of_mem_primeFactors q.2).pos (hex q q.2) n).mpr
      (h q q.2)

theorem addOrderOf_elemOf {ex : ℕ → ℕ} (hex : ∀ q ∈ p.primeFactors, ex q ≤ p.factorization q) :
    addOrderOf (elemOf p ex) = ∏ q ∈ p.primeFactors, q ^ ex q := by
  have hprime : ∀ q ∈ p.primeFactors, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors hq
  have key : ∀ n, n • elemOf p ex = 0 ↔ ∏ q ∈ p.primeFactors, q ^ ex q ∣ n := by
    intro n
    rw [nsmul_elemOf_eq_zero_iff hex]
    constructor
    · intro h
      exact prod_dvd_of_pairwise_coprime _ _ (pairwise_coprime_pow ex _ hprime) h
    · intro h q hq
      exact (Finset.dvd_prod_of_mem (fun q => q ^ ex q) hq).trans h
  apply Nat.dvd_antisymm
  · exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((key _).mpr dvd_rfl)
  · exact (key _).mp (addOrderOf_nsmul_eq_zero _)

/-- The exponent of the order of the sum `q^{k-α} + q^{k-β}` in `ℤ/q^kℤ`:
`max(α, β)` unless `α = β`, when it is `α`, lowered by one at `q = 2` (and `α ≥ 1`). -/
def gam (q α β : ℕ) : ℕ := if α = β then (if q = 2 then α - 1 else α) else max α β

theorem coprime_pow_add_one {q j : ℕ} (hq : q.Prime) (hj : 0 < j) : Nat.Coprime q (q ^ j + 1) := by
  rw [hq.coprime_iff_not_dvd]
  intro h
  have := (Nat.dvd_add_right (dvd_pow_self q hj.ne')).mp h
  exact hq.one_lt.ne' (Nat.dvd_one.mp this)

theorem sum_coord_dvd_lt {q k α β n : ℕ} (hq : q.Prime) (hβ : β ≤ k) (hαβ : α < β)
    (h : q ^ k ∣ n * (q ^ (k - α) + q ^ (k - β))) : q ^ β ∣ n := by
  have e1 : q ^ (k - α) = q ^ (k - β) * q ^ (β - α) := by rw [← pow_add]; congr 1; omega
  have e2 : q ^ k = q ^ β * q ^ (k - β) := by rw [← pow_add]; congr 1; omega
  have hpos : 0 < q ^ (k - β) := pow_pos hq.pos _
  have h' : q ^ β * q ^ (k - β) ∣ (n * (q ^ (β - α) + 1)) * q ^ (k - β) := by
    rw [← e2]
    calc q ^ k ∣ n * (q ^ (k - α) + q ^ (k - β)) := h
      _ = (n * (q ^ (β - α) + 1)) * q ^ (k - β) := by rw [e1]; ring
  have h'' := Nat.dvd_of_mul_dvd_mul_right hpos h'
  have hc : Nat.Coprime (q ^ β) (q ^ (β - α) + 1) :=
    Nat.Coprime.pow_left _ (coprime_pow_add_one hq (by omega))
  exact hc.dvd_of_dvd_mul_right h''

theorem sum_coord_dvd {q k α β n : ℕ} (hq : q.Prime) (hα : α ≤ k) (hβ : β ≤ k)
    (h : q ^ k ∣ n * (q ^ (k - α) + q ^ (k - β))) : q ^ gam q α β ∣ n := by
  unfold gam
  rcases lt_trichotomy α β with hlt | heq | hgt
  · simp only [hlt.ne, ↓reduceIte, max_eq_right hlt.le]
    exact sum_coord_dvd_lt hq hβ hlt h
  · subst heq
    rw [if_pos rfl]
    have hpos : 0 < q ^ (k - α) := pow_pos hq.pos _
    have e2 : q ^ k = q ^ α * q ^ (k - α) := by rw [← pow_add]; congr 1; omega
    have h' : q ^ α * q ^ (k - α) ∣ (n * 2) * q ^ (k - α) := by
      rw [← e2]
      calc q ^ k ∣ n * (q ^ (k - α) + q ^ (k - α)) := h
        _ = (n * 2) * q ^ (k - α) := by ring
    have h'' := Nat.dvd_of_mul_dvd_mul_right hpos h'
    by_cases hq2 : q = 2
    · simp only [hq2, ↓reduceIte]
      subst hq2
      rcases Nat.eq_zero_or_pos α with h0 | hα0
      · subst h0; simp
      · have : 2 ^ α = 2 ^ (α - 1) * 2 := by rw [← pow_succ]; congr 1; omega
        rw [this] at h''
        exact Nat.dvd_of_mul_dvd_mul_right (by norm_num) h''
    · simp only [hq2, ↓reduceIte]
      have hc : Nat.Coprime (q ^ α) 2 := Nat.Coprime.pow_left _ ((Nat.coprime_primes hq
        Nat.prime_two).mpr hq2)
      exact hc.dvd_of_dvd_mul_right h''
  · simp only [hgt.ne', ↓reduceIte, max_eq_left hgt.le]
    have h2 : q ^ k ∣ n * (q ^ (k - β) + q ^ (k - α)) := by rwa [add_comm]
    exact sum_coord_dvd_lt hq hα hgt h2

theorem dvd_of_nsmul_sum_eq_zero {α β : ℕ → ℕ}
    (hα : ∀ q ∈ p.primeFactors, α q ≤ p.factorization q)
    (hβ : ∀ q ∈ p.primeFactors, β q ≤ p.factorization q) (n : ℕ)
    (h : n • (elemOf p α + elemOf p β) = 0) :
    ∀ q ∈ p.primeFactors, q ^ gam q (α q) (β q) ∣ n := by
  unfold elemOf at h
  rw [← map_add, ← map_nsmul, (crt p).symm.map_eq_zero_iff] at h
  intro q hq
  have := congrFun h ⟨q, hq⟩
  simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply] at this
  rw [← Nat.cast_add, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at this
  exact sum_coord_dvd (Nat.prime_of_mem_primeFactors hq) (hα q hq) (hβ q hq) this

theorem prod_mul_le {s : Finset ℕ} {e e' : ℕ → ℕ} {l : ℕ} (hl : l ∈ s) (hpos : ∀ q ∈ s, 1 ≤ q)
    (hle : ∀ q ∈ s, e q ≤ e' q) (hlt : e l + 1 ≤ e' l) :
    (∏ q ∈ s, q ^ e q) * l ≤ ∏ q ∈ s, q ^ e' q := by
  rw [← Finset.mul_prod_erase s (fun q => q ^ e q) hl,
    ← Finset.mul_prod_erase s (fun q => q ^ e' q) hl]
  have h1 : ∏ q ∈ s.erase l, q ^ e q ≤ ∏ q ∈ s.erase l, q ^ e' q :=
    Finset.prod_le_prod fun q hq =>
      Nat.pow_le_pow_right (hpos q (Finset.mem_of_mem_erase hq))
        (hle q (Finset.mem_of_mem_erase hq))
  have h2 : l ^ (e l + 1) ≤ l ^ e' l := Nat.pow_le_pow_right (hpos l hl) hlt
  calc l ^ e l * (∏ q ∈ s.erase l, q ^ e q) * l = l ^ (e l + 1) * ∏ q ∈ s.erase l, q ^ e q := by
        ring
    _ ≤ l ^ e' l * ∏ q ∈ s.erase l, q ^ e' q := Nat.mul_le_mul h2 h1

/-- **`a < ∏ q^{gam}`** when some exponent of `b` exceeds that of `a`. -/
theorem lt_prod_gam {s : Finset ℕ} {α β : ℕ → ℕ} {l : ℕ} (hs : ∀ q ∈ s, q.Prime) (hl : l ∈ s)
    (hsupp : ∀ q, 1 ≤ α q → q ∈ s) (hlt : α l < β l) :
    ∏ q ∈ s, q ^ α q < ∏ q ∈ s, q ^ gam q (α q) (β q) := by
  have hpos : ∀ q ∈ s, 1 ≤ q := fun q hq => (hs q hq).one_lt.le
  have hapos : 0 < ∏ q ∈ s, q ^ α q := Finset.prod_pos fun q hq => pow_pos (hs q hq).pos _
  have hl2 : 2 ≤ l := (hs l hl).two_le
  by_cases ht : α 2 = β 2 ∧ 1 ≤ α 2
  · -- the 2-adic loss: `G' = 2 G`
    have h2s : 2 ∈ s := hsupp 2 ht.2
    have hl3 : 3 ≤ l := by
      by_contra h
      have : l = 2 := by omega
      subst this
      omega
    set G := ∏ q ∈ s, q ^ gam q (α q) (β q) with hG
    have hG' : ∏ q ∈ s, q ^ max (α q) (β q) = 2 * G := by
      rw [← Finset.mul_prod_erase s (fun q => q ^ max (α q) (β q)) h2s, hG,
        ← Finset.mul_prod_erase s (fun q => q ^ gam q (α q) (β q)) h2s]
      have hrest : ∏ q ∈ s.erase 2, q ^ max (α q) (β q) =
          ∏ q ∈ s.erase 2, q ^ gam q (α q) (β q) := by
        refine Finset.prod_congr rfl fun q hq => ?_
        have hq2 : q ≠ 2 := Finset.ne_of_mem_erase hq
        unfold gam
        by_cases hab : α q = β q
        · simp [hab, hq2]
        · simp [hab]
      rw [hrest]
      have hg2 : gam 2 (α 2) (β 2) = α 2 - 1 := by unfold gam; simp [ht.1]
      have hm2 : max (α 2) (β 2) = α 2 := by rw [← ht.1]; simp
      simp only [hg2, hm2]
      have : 2 ^ α 2 = 2 * 2 ^ (α 2 - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]; ring
    have hle : ∀ q ∈ s, α q ≤ max (α q) (β q) := fun q _ => le_max_left _ _
    have hltl : α l + 1 ≤ max (α l) (β l) := le_trans hlt (le_max_right _ _)
    have := prod_mul_le hl hpos hle hltl
    rw [hG'] at this
    nlinarith
  · have hle : ∀ q ∈ s, α q ≤ gam q (α q) (β q) := by
      intro q hq
      unfold gam
      by_cases hab : α q = β q
      · by_cases hq2 : q = 2
        · subst hq2
          have : α 2 = 0 := by
            by_contra h0
            exact ht ⟨hab, Nat.one_le_iff_ne_zero.mpr h0⟩
          simp only [hab, ↓reduceIte]
          omega
        · simp [hab, hq2]
      · simp [hab]
    have hltl : α l + 1 ≤ gam l (α l) (β l) := by
      unfold gam
      simp [hlt.ne, hlt.le]
      exact hlt
    have := prod_mul_le hl hpos hle hltl
    calc ∏ q ∈ s, q ^ α q < (∏ q ∈ s, q ^ α q) * l := by nlinarith
      _ ≤ _ := this

/-- **The order calculation of `lem:leading`**: if `b ∤ a`, `a, b ∣ p`, there are elements of
orders `a`, `b` in `ℤ/pℤ` whose sum has order larger than `a`. -/
theorem orderOfSumsStatement (p : ℕ) [NeZero p] : OrderOfSumsStatement p := by
  intro a b hap hbp hba
  have hp0 : p ≠ 0 := NeZero.ne p
  have ha : a ≠ 0 := fun h => hp0 (Nat.eq_zero_of_zero_dvd (h ▸ hap))
  have hb : b ≠ 0 := fun h => hp0 (Nat.eq_zero_of_zero_dvd (h ▸ hbp))
  let α : ℕ → ℕ := fun q => a.factorization q
  let β : ℕ → ℕ := fun q => b.factorization q
  have hαk : ∀ q ∈ p.primeFactors, α q ≤ p.factorization q := fun q _ =>
    (Nat.factorization_le_iff_dvd ha hp0).mpr hap q
  have hβk : ∀ q ∈ p.primeFactors, β q ≤ p.factorization q := fun q _ =>
    (Nat.factorization_le_iff_dvd hb hp0).mpr hbp q
  have hprime : ∀ q ∈ p.primeFactors, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors hq
  have hax : a = ∏ q ∈ p.primeFactors, q ^ α q := prod_pow_factorization ha hap
  have hbx : b = ∏ q ∈ p.primeFactors, q ^ β q := prod_pow_factorization hb hbp
  refine ⟨elemOf p α, elemOf p β, ?_, ?_, ?_⟩
  · rw [addOrderOf_elemOf hαk]; exact hax.symm
  · rw [addOrderOf_elemOf hβk]; exact hbx.symm
  · -- some prime has `β > α`
    have hnle : ¬ b.factorization ≤ a.factorization := by
      rwa [Nat.factorization_le_iff_dvd hb ha]
    obtain ⟨l, hl⟩ : ∃ l, α l < β l := by
      by_contra h
      push Not at h
      exact hnle fun q => h q
    have hlp : l ∈ p.primeFactors := by
      have : l ∈ b.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        exact fun h0 => by simp only [β, h0] at hl; omega
      exact Nat.primeFactors_mono hbp hp0 this
    have hsupp : ∀ q, 1 ≤ α q → q ∈ p.primeFactors := by
      intro q hq
      have : q ∈ a.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        exact fun h0 => by simp only [α, h0] at hq; omega
      exact Nat.primeFactors_mono hap hp0 this
    have hG := lt_prod_gam hprime hlp hsupp hl
    have hN : ∏ q ∈ p.primeFactors, q ^ gam q (α q) (β q) ∣ addOrderOf (elemOf p α + elemOf p β) :=
      prod_dvd_of_pairwise_coprime _ _ (pairwise_coprime_pow (fun q => gam q (α q) (β q)) _ hprime)
        (dvd_of_nsmul_sum_eq_zero hαk hβk _ (addOrderOf_nsmul_eq_zero _))
    have hNpos : 0 < addOrderOf (elemOf p α + elemOf p β) := addOrderOf_pos _
    rw [hax]
    exact lt_of_lt_of_le hG (Nat.le_of_dvd hNpos hN)

end SkewRestorationClock.Domino
