/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Periodic coframe modules (`hi:periodic-module`)

Let `K` be a field, `p` a period, `I, C ⊆ [1, p-1]` the proper row and column lists of a first
window, and `raw` the raw series with `raw 0 = 1`.  The directional equations on a series `G` are
`supp G ⊆ {0, p, 2p, …} ∪ ⋃_j (j p + C)` and `[z^{j p + i}] (raw · G) = 0` for `i ∈ I`.  When the
square matrix `(raw (i - c))_{i ∈ I, c ∈ C}` is invertible there is a unique solution with grid
coefficients `1, 0, 0, …`, and all solutions are its multiples by series in `z^p`.  The statements
are over `M` complete periods.
-/

open Finset
open scoped Matrix

namespace SkewRestorationBash

namespace PeriodicModule

section Generic

variable {K : Type*} [CommRing K]

/-- The coefficient at `n` of the product of the raw series and `G`. -/
def rawProdCoeff (raw G : ℕ → K) (n : ℕ) : K :=
  ∑ k ∈ range (n + 1), raw (n - k) * G k

/-- The matrix entry `h_{i - c}`, zero when `c > i`. -/
def entry (raw : ℕ → K) (i c : ℕ) : K := if c ≤ i then raw (i - c) else 0

/-- A solution of the directional equations on `M` complete periods. -/
def IsSolution (p : ℕ) (I C : Finset ℕ) (raw : ℕ → K) (M : ℕ) (G : ℕ → K) : Prop :=
  (∀ n, n < M * p → ¬ p ∣ n → n % p ∉ C → G n = 0) ∧
    ∀ j, j < M → ∀ i ∈ I, rawProdCoeff raw G (j * p + i) = 0

/-- The row equations at a period determine its nongrid coefficients from the earlier ones. -/
theorem eq_expand {p : ℕ} {C : Finset ℕ} (hC : ∀ c ∈ C, 1 ≤ c ∧ c < p)
    (raw G : ℕ → K) (j i : ℕ) (hi : i < p)
    (hsupp : ∀ c', 0 < c' → c' < p → c' ∉ C → G (j * p + c') = 0) :
    rawProdCoeff raw G (j * p + i) =
      (∑ k ∈ range (j * p), raw (j * p + i - k) * G k) + raw i * G (j * p) +
        ∑ c ∈ C, entry raw i c * G (j * p + c) := by
  unfold rawProdCoeff
  have h1 : range (j * p + i + 1) = range (j * p) ∪ Ico (j * p) (j * p + i + 1) := by
    ext x; simp only [mem_union, mem_range, mem_Ico]; omega
  have hd : Disjoint (range (j * p)) (Ico (j * p) (j * p + i + 1)) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [mem_range, mem_Ico] at hx hx'; omega
  have hB : ∑ k ∈ Ico (j * p) (j * p + i + 1), raw (j * p + i - k) * G k =
      raw i * G (j * p) + ∑ c ∈ C, entry raw i c * G (j * p + c) := by
    have h2 : Ico (j * p) (j * p + i + 1) = insert (j * p) (Ico (j * p + 1) (j * p + i + 1)) := by
      ext x; simp only [mem_insert, mem_Ico]; omega
    rw [h2, Finset.sum_insert (by simp)]
    have e0 : raw (j * p + i - j * p) = raw i := by congr 1; omega
    rw [e0]
    congr 1
    have h3 : ∑ k ∈ Ico (j * p + 1) (j * p + i + 1), raw (j * p + i - k) * G k =
        ∑ c' ∈ Ico 1 (i + 1), raw (i - c') * G (j * p + c') := by
      have := Finset.sum_Ico_add' (fun k => raw (j * p + i - k) * G k) 1 (i + 1) (j * p)
      have hI : Ico (j * p + 1) (j * p + i + 1) = Ico (1 + j * p) (i + 1 + j * p) := by
        congr 1 <;> ring
      rw [hI, ← this]
      refine Finset.sum_congr rfl fun k _ => ?_
      have e1 : j * p + i - (k + j * p) = i - k := by omega
      rw [e1, add_comm k (j * p)]
    rw [h3]
    have h4 : ∑ c ∈ C, entry raw i c * G (j * p + c) =
        ∑ c ∈ C.filter (· ≤ i), raw (i - c) * G (j * p + c) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ => ?_
      unfold entry
      split_ifs <;> simp
    rw [h4]
    refine Finset.sum_bij_ne_zero (fun c _ _ => c) ?_ ?_ ?_ ?_
    · intro c hc hne
      simp only [mem_Ico] at hc
      simp only [mem_filter]
      by_cases hcC : c ∈ C
      · exact ⟨hcC, by omega⟩
      · exact absurd (by rw [hsupp c (by omega) (by omega) hcC, mul_zero]) hne
    · intro a _ _ b _ _ h; exact h
    · intro c hc hne
      simp only [mem_filter] at hc
      have := hC c hc.1
      exact ⟨c, by simp only [mem_Ico]; omega, hne, rfl⟩
    · intro c _ _; rfl
  rw [h1, Finset.sum_union hd, hB, add_assoc]

/-- The matrix `(h_{i - c})_{i ∈ I, c ∈ C}` is invertible: every right-hand side on `I` has a unique
solution supported on `C`. -/
def Invertible' (I C : Finset ℕ) (raw : ℕ → K) : Prop :=
  ∀ b : ℕ → K, ∃! y : ℕ → K, (∀ c, c ∉ C → y c = 0) ∧ ∀ i ∈ I, ∑ c ∈ C, entry raw i c * y c = b i

theorem rawProdCoeff_congr (raw G G' : ℕ → K) (n : ℕ) (h : ∀ k ≤ n, G k = G' k) :
    rawProdCoeff raw G n = rawProdCoeff raw G' n :=
  Finset.sum_congr rfl fun k hk => by rw [h k (by simp only [mem_range] at hk; omega)]

/-- A solution is determined by its grid coefficients. -/
theorem solution_determined {p : ℕ} {I C : Finset ℕ} {raw : ℕ → K} (hp : 0 < p)
    (hI : ∀ i ∈ I, i < p) (hC : ∀ c ∈ C, 1 ≤ c ∧ c < p) (hA : Invertible' I C raw) {M : ℕ}
    {G G' : ℕ → K} (hG : IsSolution p I C raw M G) (hG' : IsSolution p I C raw M G')
    (hgrid : ∀ j, j < M → G (j * p) = G' (j * p)) :
    ∀ n, n < M * p → G n = G' n := by
  have key : ∀ j, j < M → ∀ r, r < p → G (j * p + r) = G' (j * p + r) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj r hr
      have hlt : j * p + r < M * p := by nlinarith
      by_cases hr0 : r = 0
      · subst hr0; simpa using hgrid j hj
      by_cases hrC : r ∈ C
      swap
      · have hdvd : ¬ p ∣ j * p + r := fun h => by
          have := (Nat.dvd_add_right (Dvd.intro_left j rfl)).mp h
          exact hr0 (Nat.eq_zero_of_dvd_of_lt this hr)
        have hmod : (j * p + r) % p ∉ C := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]; exact hrC
        rw [hG.1 _ hlt hdvd hmod, hG'.1 _ hlt hdvd hmod]
      -- the nongrid coefficients of this period solve the same system
      have hearlier : ∀ k, k < j * p → G k = G' k := by
        intro k hk
        have := ih (k / p) (by
          have := Nat.div_lt_of_lt_mul (show k < p * j by rw [Nat.mul_comm]; exact hk); exact this)
          (by
            have := Nat.div_lt_of_lt_mul (show k < p * j by rw [Nat.mul_comm]; exact hk)
            omega) (k % p) (Nat.mod_lt _ hp)
        rwa [Nat.div_add_mod'] at this
      have hsuppG : ∀ c', 0 < c' → c' < p → c' ∉ C → G (j * p + c') = 0 := by
        intro c' h0 hp' hc'
        have hlt' : j * p + c' < M * p := by nlinarith
        have hdvd : ¬ p ∣ j * p + c' := fun h => by
          have := (Nat.dvd_add_right (Dvd.intro_left j rfl)).mp h
          exact absurd (Nat.eq_zero_of_dvd_of_lt this hp') (by omega)
        have hmod : (j * p + c') % p ∉ C := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp']; exact hc'
        exact hG.1 _ hlt' hdvd hmod
      have hsuppG' : ∀ c', 0 < c' → c' < p → c' ∉ C → G' (j * p + c') = 0 := by
        intro c' h0 hp' hc'
        have hlt' : j * p + c' < M * p := by nlinarith
        have hdvd : ¬ p ∣ j * p + c' := fun h => by
          have := (Nat.dvd_add_right (Dvd.intro_left j rfl)).mp h
          exact absurd (Nat.eq_zero_of_dvd_of_lt this hp') (by omega)
        have hmod : (j * p + c') % p ∉ C := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp']; exact hc'
        exact hG'.1 _ hlt' hdvd hmod
      let y : ℕ → K := fun c => if c ∈ C then G (j * p + c) - G' (j * p + c) else 0
      have hy0 : y = fun _ => 0 := by
        obtain ⟨y₀, hy₀, huniq⟩ := hA (fun _ => 0)
        have h1 : y = y₀ := by
          apply huniq y
          refine ⟨fun c hc => by simp [y, hc], fun i hi => ?_⟩
          have e1 := hG.2 j hj i hi
          have e2 := hG'.2 j hj i hi
          rw [eq_expand hC raw G j i (hI i hi) hsuppG] at e1
          rw [eq_expand hC raw G' j i (hI i hi) hsuppG'] at e2
          have hs1 : ∑ k ∈ range (j * p), raw (j * p + i - k) * G k =
              ∑ k ∈ range (j * p), raw (j * p + i - k) * G' k :=
            Finset.sum_congr rfl fun k hk => by rw [hearlier k (by simpa using hk)]
          have hg : G (j * p) = G' (j * p) := hgrid j hj
          rw [hs1, hg] at e1
          have hdiff : ∑ c ∈ C, entry raw i c * (G (j * p + c) - G' (j * p + c)) = 0 := by
            have := sub_eq_zero.mpr (e1.trans e2.symm)
            simp only [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at this
            simpa [mul_sub] using this
          simpa [y] using hdiff
        exact h1.trans (huniq (fun _ => 0) ⟨fun _ _ => rfl, fun i _ => by simp⟩).symm
      have := congrFun hy0 r
      simp only [y, hrC, ite_true] at this
      exact sub_eq_zero.mp this
  intro n hn
  have := key (n / p) (by
    have := Nat.div_lt_of_lt_mul (show n < p * M by rw [Nat.mul_comm]; exact hn); exact this)
    (n % p) (Nat.mod_lt _ hp)
  rwa [Nat.div_add_mod'] at this

/-- Solutions on `M` complete periods exist for every choice of grid coefficients. -/
theorem solution_exists {p : ℕ} {I C : Finset ℕ} {raw : ℕ → K} (hp : 0 < p)
    (hI : ∀ i ∈ I, i < p) (hC : ∀ c ∈ C, 1 ≤ c ∧ c < p) (hA : Invertible' I C raw) :
    ∀ (M : ℕ) (u : ℕ → K),
      ∃ G : ℕ → K, IsSolution p I C raw M G ∧ ∀ j, j < M → G (j * p) = u j := by
  intro M
  induction M with
  | zero =>
    intro u
    exact ⟨fun _ => 0, ⟨fun n hn => by omega, fun j hj => by omega⟩, fun j hj => by omega⟩
  | succ M ih =>
    intro u
    obtain ⟨G, hG, hgr⟩ := ih u
    obtain ⟨y, ⟨hy0, hy1⟩, -⟩ := hA fun i =>
      -((∑ k ∈ range (M * p), raw (M * p + i - k) * G k) + raw i * u M)
    let G' : ℕ → K := fun n =>
      if n < M * p then G n else if n = M * p then u M
      else if n - M * p ∈ C ∧ n < (M + 1) * p then y (n - M * p) else 0
    have hlt : ∀ n, n < M * p → G' n = G n := fun n h => by simp [G', h]
    have hM : G' (M * p) = u M := by simp [G']
    have hcol : ∀ c ∈ C, G' (M * p + c) = y c := by
      intro c hc
      have := hC c hc
      have h1 : ¬ (M * p + c < M * p) := by omega
      have h2 : M * p + c ≠ M * p := by omega
      have h3 : M * p + c - M * p ∈ C ∧ M * p + c < (M + 1) * p := by
        refine ⟨by simpa using hc, by nlinarith⟩
      simp only [G', h1, h2, ite_false, h3, and_self, ite_true]
      simp
    have hzero : ∀ c', 0 < c' → c' < p → c' ∉ C → G' (M * p + c') = 0 := by
      intro c' h0 hp' hc'
      have h1 : ¬ (M * p + c' < M * p) := by omega
      have h2 : M * p + c' ≠ M * p := by omega
      have h3 : ¬ (M * p + c' - M * p ∈ C ∧ M * p + c' < (M + 1) * p) :=
        fun h => hc' (by simpa using h.1)
      simp only [G', h1, h2, ite_false, h3]
    refine ⟨G', ⟨?_, ?_⟩, ?_⟩
    · intro n hn hdvd hmod
      by_cases hn' : n < M * p
      · rw [hlt n hn']; exact hG.1 n hn' hdvd hmod
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hn')
        have hr : r < p := by nlinarith
        have hr0 : r ≠ 0 := fun h => hdvd (by subst h; exact Dvd.intro_left M rfl)
        have hmr : (M * p + r) % p = r := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        rw [hmr] at hmod
        exact hzero r (Nat.pos_of_ne_zero hr0) hr hmod
    · intro j hj i hi
      by_cases hjM : j < M
      · have hb : j * p + i < M * p := by
          have := hI i hi; nlinarith
        rw [rawProdCoeff_congr raw G' G _ (fun k hk => hlt k (by omega))]
        exact hG.2 j hjM i hi
      · have hjeq : j = M := by omega
        subst hjeq
        rw [eq_expand hC raw G' j i (hI i hi) hzero]
        have hs : ∑ k ∈ range (j * p), raw (j * p + i - k) * G' k =
            ∑ k ∈ range (j * p), raw (j * p + i - k) * G k :=
          Finset.sum_congr rfl fun k hk => by rw [hlt k (by simpa using hk)]
        have hc : ∑ c ∈ C, entry raw i c * G' (j * p + c) = ∑ c ∈ C, entry raw i c * y c :=
          Finset.sum_congr rfl fun c hc => by rw [hcol c hc]
        rw [hs, hM, hc, hy1 i hi]
        ring
    · intro j hj
      by_cases hjM : j < M
      · rw [hlt _ (by nlinarith), hgr j hjM]
      · have : j = M := by omega
        subst this; exact hM

/-- The raw series times a series shifted by `s` is the shifted product. -/
def shiftSeq (s : ℕ) (γ : ℕ → K) (n : ℕ) : K := if s ≤ n then γ (n - s) else 0

theorem rawProdCoeff_shift (raw γ : ℕ → K) (s n : ℕ) :
    rawProdCoeff raw (shiftSeq s γ) (s + n) = rawProdCoeff raw γ n := by
  unfold rawProdCoeff
  have : s + n + 1 = s + (n + 1) := by ring
  rw [this, Finset.sum_range_add]
  have h0 : ∑ x ∈ range s, raw (s + n - x) * shiftSeq s γ x = 0 :=
    Finset.sum_eq_zero fun x hx => by
      have : ¬ s ≤ x := by simpa using hx
      simp [shiftSeq, this]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [shiftSeq, show s + n - (s + x) = n - x by omega]

theorem rawProdCoeff_shift_lt (raw γ : ℕ → K) (s n : ℕ) (h : n < s) :
    rawProdCoeff raw (shiftSeq s γ) n = 0 :=
  Finset.sum_eq_zero fun x hx => by
    have : ¬ s ≤ x := by simp only [mem_range] at hx; omega
    simp [shiftSeq, this]

theorem rawProdCoeff_lincomb (raw : ℕ → K) (a : ℕ → K) (H : ℕ → ℕ → K) (S : Finset ℕ) (m : ℕ) :
    rawProdCoeff raw (fun n => ∑ k ∈ S, a k * H k n) m =
      ∑ k ∈ S, a k * rawProdCoeff raw (H k) m := by
  unfold rawProdCoeff
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => by ring

/-- The shift of a solution by whole periods is a solution. -/
theorem shift_isSolution {p : ℕ} {I C : Finset ℕ} {raw : ℕ → K}
    (hI : ∀ i ∈ I, i < p) {M : ℕ} {γ : ℕ → K} (hγ : IsSolution p I C raw M γ) (k : ℕ) :
    IsSolution p I C raw M (shiftSeq (k * p) γ) := by
  refine ⟨?_, ?_⟩
  · intro n hn hdvd hmod
    unfold shiftSeq
    split_ifs with hk
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hm : k * p + m - k * p = m := by omega
      rw [hm]
      have hd : ¬ p ∣ m := fun h => hdvd (Nat.dvd_add (Dvd.intro_left k rfl) h)
      have hmod' : m % p ∉ C := by
        rw [Nat.mul_comm, Nat.mul_add_mod] at hmod; exact hmod
      exact hγ.1 m (by omega) hd hmod'
    · rfl
  · intro j hj i hi
    by_cases hjk : j < k
    · exact rawProdCoeff_shift_lt raw γ _ _ (by have := hI i hi; nlinarith)
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hjk)
      have : (k + j') * p + i = k * p + (j' * p + i) := by ring
      rw [this, rawProdCoeff_shift]
      exact hγ.2 j' (by omega) i hi

/-- A combination of shifts of a solution by whole periods is a solution. -/
theorem lincomb_isSolution {p : ℕ} {I C : Finset ℕ} {raw : ℕ → K} (hI : ∀ i ∈ I, i < p) {M : ℕ}
    {γ : ℕ → K} (hγ : IsSolution p I C raw M γ) (a : ℕ → K) :
    IsSolution p I C raw M (fun n => ∑ k ∈ range M, a k * shiftSeq (k * p) γ n) := by
  refine ⟨?_, ?_⟩
  · intro n hn hdvd hmod
    exact Finset.sum_eq_zero fun k _ => by
      rw [(shift_isSolution hI hγ k).1 n hn hdvd hmod, mul_zero]
  · intro j hj i hi
    rw [rawProdCoeff_lincomb]
    exact Finset.sum_eq_zero fun k _ => by
      rw [(shift_isSolution hI hγ k).2 j hj i hi, mul_zero]

/-- Every solution on `M` complete periods is the convolution of the unit-grid solution with its
grid coefficients, that is, `G = γ · U (z^p)` with `U_k = G_{k p}`. -/
theorem solution_conv {p : ℕ} {I C : Finset ℕ} {raw : ℕ → K} (hp : 0 < p)
    (hI : ∀ i ∈ I, i < p) (hC : ∀ c ∈ C, 1 ≤ c ∧ c < p) (hA : Invertible' I C raw) {M : ℕ}
    {γ : ℕ → K} (hγ : IsSolution p I C raw M γ) (hγ0 : γ 0 = 1)
    (hγg : ∀ j, 0 < j → j < M → γ (j * p) = 0) {G : ℕ → K} (hG : IsSolution p I C raw M G) :
    ∀ n, n < M * p → G n = ∑ k ∈ range M, G (k * p) * shiftSeq (k * p) γ n := by
  have hsol := lincomb_isSolution (M := M) hI hγ fun k => G (k * p)
  refine fun n hn => (solution_determined hp hI hC hA hG hsol ?_ n hn)
  intro j hj
  rw [Finset.sum_eq_single j]
  · simp [shiftSeq, hγ0]
  · intro k hk hkj
    unfold shiftSeq
    split_ifs with hle
    · have hkj' : k < j := by
        have : k * p ≤ j * p := hle
        have := Nat.le_of_mul_le_mul_right this hp
        omega
      have : j * p - k * p = (j - k) * p := (Nat.sub_mul j k p).symm
      rw [this, hγg (j - k) (by omega) (by simp only [mem_range] at hk; omega), mul_zero]
    · simp
  · intro h; exact absurd (mem_range.mpr hj) h

/-- The periodic module over `M` complete periods: there is a unique solution with grid coefficients
`1, 0, 0, …`, and every solution is its convolution with the grid coefficients. -/
theorem periodic_module {p : ℕ} {I C : Finset ℕ} {raw : ℕ → K} (hp : 0 < p)
    (hI : ∀ i ∈ I, i < p) (hC : ∀ c ∈ C, 1 ≤ c ∧ c < p) (hA : Invertible' I C raw) {M : ℕ}
    (hM : 0 < M) :
    ∃ γ : ℕ → K, IsSolution p I C raw M γ ∧ γ 0 = 1 ∧ (∀ j, 0 < j → j < M → γ (j * p) = 0) ∧
      (∀ G, IsSolution p I C raw M G → G 0 = 1 → (∀ j, 0 < j → j < M → G (j * p) = 0) →
        ∀ n, n < M * p → G n = γ n) ∧
      ∀ G, IsSolution p I C raw M G →
        ∀ n, n < M * p → G n = ∑ k ∈ range M, G (k * p) * shiftSeq (k * p) γ n := by
  obtain ⟨γ, hγ, hg⟩ := solution_exists hp hI hC hA M (fun j => if j = 0 then 1 else 0)
  have hγ0 : γ 0 = 1 := by simpa using hg 0 hM
  have hγg : ∀ j, 0 < j → j < M → γ (j * p) = 0 := fun j hj hjM => by
    rw [hg j hjM]; simp [Nat.pos_iff_ne_zero.mp hj]
  refine ⟨γ, hγ, hγ0, hγg, fun G hG hG0 hGg n hn => ?_,
    fun G hG n hn => solution_conv hp hI hC hA hγ hγ0 hγg hG n hn⟩
  refine solution_determined hp hI hC hA hG hγ ?_ n hn
  intro j hj
  by_cases h0 : j = 0
  · subst h0; simpa [hγ0] using hG0
  · rw [hGg j (Nat.pos_of_ne_zero h0) hj, hγg j (Nat.pos_of_ne_zero h0) hj]

/-- A solution depends only on its coefficients below `M * p`. -/
theorem IsSolution.congr {p : ℕ} {I C : Finset ℕ} {raw : ℕ → K} {M : ℕ} {G G' : ℕ → K}
    (h : IsSolution p I C raw M G) (hI : ∀ i ∈ I, i < p) (heq : ∀ n, n < M * p → G n = G' n) :
    IsSolution p I C raw M G' := by
  refine ⟨fun n hn hd hm => by rw [← heq n hn]; exact h.1 n hn hd hm, fun j hj i hi => ?_⟩
  have hb : j * p + i < M * p := by
    have := hI i hi; nlinarith
  rw [← rawProdCoeff_congr raw G G' _ (fun k hk => heq k (by omega))]
  exact h.2 j hj i hi

/-- The product of a series with a series in `z^p`, below `M * p`, is the combination of shifts. -/
theorem coeff_conv {p : ℕ} (hp : 0 < p) {M : ℕ} (γ : ℕ → K) (σ : PowerSeries K) (n : ℕ)
    (hn : n < M * p) :
    PowerSeries.coeff n (PowerSeries.mk γ * PowerSeries.expand p hp.ne' σ) =
      ∑ k ∈ range M, PowerSeries.coeff k σ * shiftSeq (k * p) γ n := by
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]
  symm
  refine Finset.sum_bij_ne_zero (fun k _ _ => k * p) ?_ ?_ ?_ ?_
  · intro k hk hne
    have : k * p ≤ n := by
      by_contra h; exact hne (by simp [shiftSeq, h])
    simp only [mem_range]; omega
  · intro a _ _ b _ _ h; exact Nat.eq_of_mul_eq_mul_right hp h
  · intro m hm hne
    have hdvd : p ∣ m := by
      by_contra h
      exact hne (by rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ h, zero_mul])
    obtain ⟨k, hk⟩ := hdvd
    have hm' : m = k * p := by rw [hk, mul_comm]
    subst hm'
    have hkn : k * p ≤ n := by simp only [mem_range] at hm; omega
    have hkM : k < M := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hkn hn)
    have hval : PowerSeries.coeff (k * p) (PowerSeries.expand p hp.ne' σ) =
        PowerSeries.coeff k σ := by
      rw [mul_comm]; exact PowerSeries.coeff_expand_mul _ _ _ _
    refine ⟨k, mem_range.mpr hkM, ?_, rfl⟩
    rw [hval] at hne
    simpa [shiftSeq, hkn] using hne
  · intro k hk hne
    have hkn : k * p ≤ n := by
      by_contra h; exact hne (by simp [shiftSeq, h])
    have hval : PowerSeries.coeff (k * p) (PowerSeries.expand p hp.ne' σ) =
        PowerSeries.coeff k σ := by
      rw [mul_comm]; exact PowerSeries.coeff_expand_mul _ _ _ _
    simp [shiftSeq, hkn, hval]

end Generic

section FieldPart

variable {K : Type*} [Field K]

/-- Quotients respect congruence modulo `X ^ N`. -/
theorem quot_congr {N : ℕ} {G G' R R' S S' : PowerSeries K}
    (hR : PowerSeries.constantCoeff R ≠ 0) (hR' : PowerSeries.constantCoeff R' ≠ 0)
    (h1 : PowerSeries.X ^ N ∣ G - G') (h2 : PowerSeries.X ^ N ∣ S - S')
    (h3 : PowerSeries.X ^ N ∣ R - R') :
    PowerSeries.X ^ N ∣ G * S * R⁻¹ - G' * S' * R'⁻¹ := by
  have hinv : PowerSeries.X ^ N ∣ R⁻¹ - R'⁻¹ := by
    have a1 := PowerSeries.mul_inv_cancel R hR
    have a2 := PowerSeries.mul_inv_cancel R' hR'
    have e : R⁻¹ - R'⁻¹ = R⁻¹ * R'⁻¹ * (R' - R) := by
      linear_combination (-R⁻¹) * a2 + R'⁻¹ * a1
    rw [e]
    have : PowerSeries.X ^ N ∣ R' - R := by
      have := dvd_neg.mpr h3
      simpa using this
    exact this.mul_left _
  have e2 : G * S * R⁻¹ - G' * S' * R'⁻¹ =
      (G - G') * S * R⁻¹ + G' * (S - S') * R⁻¹ + G' * S' * (R⁻¹ - R'⁻¹) := by ring
  rw [e2]
  exact (((h1.mul_right _).mul_right _).add ((h2.mul_left _).mul_right _)).add (hinv.mul_left _)

/-- The quotient clause of the periodic module: `G₀ R₁ / R₀` of solutions with `R₀` of constant
term one is a solution below `M * p`. -/
theorem quotient_solution {p : ℕ} {I C : Finset ℕ} {raw : ℕ → K} (hp : 0 < p)
    (hI : ∀ i ∈ I, i < p) (hC : ∀ c ∈ C, 1 ≤ c ∧ c < p) (hA : Invertible' I C raw) {M : ℕ}
    (hM : 0 < M) {G₀ R₀ R₁ : ℕ → K} (hG₀ : IsSolution p I C raw M G₀)
    (hR₀ : IsSolution p I C raw M R₀) (hR₁ : IsSolution p I C raw M R₁) (h0 : R₀ 0 = 1) :
    IsSolution p I C raw M (fun n => PowerSeries.coeff n
      (PowerSeries.mk G₀ * PowerSeries.mk R₁ * (PowerSeries.mk R₀)⁻¹)) := by
  obtain ⟨γ, hγ, hg⟩ := solution_exists hp hI hC hA M (fun j => if j = 0 then 1 else 0)
  have hγ0 : γ 0 = 1 := by simpa using hg 0 hM
  have hγg : ∀ j, 0 < j → j < M → γ (j * p) = 0 := fun j hj hjM => by
    rw [hg j hjM]; simp [Nat.pos_iff_ne_zero.mp hj]
  have hp' : p ≠ 0 := hp.ne'
  have hdvd : ∀ {G : ℕ → K}, IsSolution p I C raw M G →
      PowerSeries.X ^ (M * p) ∣ PowerSeries.mk G -
        PowerSeries.mk γ * PowerSeries.expand p hp' (PowerSeries.mk fun k => G (k * p)) := by
    intro G hG
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, PowerSeries.coeff_mk, coeff_conv hp γ _ m hm]
    have := solution_conv hp hI hC hA hγ hγ0 hγg hG m hm
    simp only [PowerSeries.coeff_mk]
    rw [sub_eq_zero]; exact this
  have hc : PowerSeries.constantCoeff (PowerSeries.mk fun k => R₀ (k * p)) = 1 := by
    simpa using h0
  have hcE : PowerSeries.constantCoeff
      (PowerSeries.expand p hp' (PowerSeries.mk fun k => R₀ (k * p))) ≠ 0 := by
    rw [PowerSeries.constantCoeff_expand, hc]; exact one_ne_zero
  have hΓ : PowerSeries.constantCoeff (PowerSeries.mk γ) = 1 := by simpa using hγ0
  have hR : PowerSeries.constantCoeff (PowerSeries.mk R₀) ≠ 0 := by
    simpa using (h0 ▸ one_ne_zero : R₀ 0 ≠ 0)
  have hR' : PowerSeries.constantCoeff
      (PowerSeries.mk γ * PowerSeries.expand p hp' (PowerSeries.mk fun k => R₀ (k * p))) ≠ 0 := by
    rw [map_mul, hΓ, PowerSeries.constantCoeff_expand, hc]; simp
  have hq := quot_congr hR hR' (hdvd hG₀) (hdvd hR₁) (hdvd hR₀)
  set Γ := PowerSeries.mk γ
  set a' : PowerSeries K := PowerSeries.mk fun k => G₀ (k * p)
  set b' : PowerSeries K := PowerSeries.mk fun k => R₁ (k * p)
  set c' : PowerSeries K := PowerSeries.mk fun k => R₀ (k * p)
  have hEc : PowerSeries.expand p hp' (c'⁻¹) = (PowerSeries.expand p hp' c')⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one hcE, ← map_mul, PowerSeries.inv_mul_cancel _
      (by rw [hc]; exact one_ne_zero), map_one]
  have hid : Γ * PowerSeries.expand p hp' a' * (Γ * PowerSeries.expand p hp' b') *
      (Γ * PowerSeries.expand p hp' c')⁻¹ =
        Γ * PowerSeries.expand p hp' (a' * b' * c'⁻¹) := by
    rw [map_mul, map_mul, hEc]
    symm
    rw [PowerSeries.eq_mul_inv_iff_mul_eq hR']
    have := PowerSeries.mul_inv_cancel (PowerSeries.expand p hp' c') hcE
    linear_combination (Γ * Γ * PowerSeries.expand p hp' a' * PowerSeries.expand p hp' b') * this
  rw [hid] at hq
  have hlin := lincomb_isSolution (M := M) hI hγ fun k => PowerSeries.coeff k (a' * b' * c'⁻¹)
  refine hlin.congr hI fun n hn => ?_
  have h1 := (PowerSeries.X_pow_dvd_iff.mp hq) n hn
  rw [map_sub, sub_eq_zero] at h1
  rw [h1, coeff_conv hp γ _ n hn]

/-- A nonzero determinant of the first-window matrix `A = (h_{i-c})` makes it invertible in the
sense used above.  The lists are enumerated in increasing order. -/
theorem invertible'_of_det_ne_zero {I C : Finset ℕ} {a : ℕ} (hI : I.card = a) (hC : C.card = a)
    (raw : ℕ → K)
    (hdet : (Matrix.of fun k l : Fin a =>
      entry raw (I.orderEmbOfFin hI k) (C.orderEmbOfFin hC l)).det ≠ 0) :
    Invertible' I C raw := by
  set A : Matrix (Fin a) (Fin a) K :=
    Matrix.of fun k l => entry raw (I.orderEmbOfFin hI k) (C.orderEmbOfFin hC l) with hAdef
  set eI := I.orderEmbOfFin hI
  set eC := C.orderEmbOfFin hC
  have hs : ∀ f : ℕ → K, ∑ c ∈ C, f c = ∑ l, f (eC l) := fun f => by
    conv_lhs => rw [← Finset.image_orderEmbOfFin_univ C hC]
    rw [Finset.sum_image (fun _ _ _ _ h => eC.injective h)]
  have hdetU : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdetU
  have hAinv' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdetU
  intro b
  -- the row equation of a column vector supported on `C`
  have hrow : ∀ (z : ℕ → K) (k : Fin a),
      ∑ c ∈ C, entry raw (eI k) c * z c = (A *ᵥ fun l => z (eC l)) k := by
    intro z k
    rw [hs]; rfl
  have hIi : ∀ i ∈ I, ∃ k, eI k = i := fun i hi => by
    have : i ∈ Set.range eI := by rw [Finset.range_orderEmbOfFin]; exact hi
    exact this
  refine ⟨fun c => ∑ l, if eC l = c then (A⁻¹ *ᵥ fun k => b (eI k)) l else 0, ⟨?_, ?_⟩, ?_⟩
  · intro c hc
    refine Finset.sum_eq_zero fun l _ => ?_
    have : eC l ≠ c := fun h => hc (h ▸ Finset.orderEmbOfFin_mem C hC l)
    simp [this]
  · intro i hi
    obtain ⟨k, rfl⟩ := hIi i hi
    rw [hrow]
    have hy : (fun l => ∑ l' : Fin a, if eC l' = eC l then (A⁻¹ *ᵥ fun k => b (eI k)) l' else 0)
        = A⁻¹ *ᵥ fun k => b (eI k) := by
      funext l
      rw [Finset.sum_eq_single l]
      · simp
      · intro l' _ hl'; simp [eC.injective.eq_iff, hl']
      · simp
    rw [hy, Matrix.mulVec_mulVec, hAinv, Matrix.one_mulVec]
  · rintro z ⟨hz0, hz1⟩
    have hz' : (fun l => z (eC l)) = A⁻¹ *ᵥ fun k => b (eI k) := by
      have : A *ᵥ (fun l => z (eC l)) = fun k => b (eI k) := by
        funext k; rw [← hrow]; exact hz1 _ (Finset.orderEmbOfFin_mem I hI k)
      rw [← this, Matrix.mulVec_mulVec, hAinv', Matrix.one_mulVec]
    funext c
    by_cases hc : c ∈ C
    · have : c ∈ Set.range eC := by rw [Finset.range_orderEmbOfFin]; exact hc
      obtain ⟨l, rfl⟩ := this
      rw [Finset.sum_eq_single l]
      · simp only [ite_true]; exact congrFun hz' l
      · intro l' _ hl'; simp [eC.injective.eq_iff, hl']
      · simp
    · rw [hz0 c hc]
      symm
      refine Finset.sum_eq_zero fun l _ => ?_
      have : eC l ≠ c := fun h => hc (h ▸ Finset.orderEmbOfFin_mem C hC l)
      simp [this]

end FieldPart

end PeriodicModule

end SkewRestorationBash
