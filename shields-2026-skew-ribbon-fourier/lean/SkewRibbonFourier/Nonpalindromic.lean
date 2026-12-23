/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-clock/lean/SkewRibbonClock/Core/DescentStruct.lean
-- (the proof body of `struct_common_inner`, extended to keep the profile data)
import SkewRibbonClock.CommonInner
import SkewRibbonFourier.Counting

/-!
# The nonpalindromic clause of the common inner factor

Formalizes `shields-2026-skew-ribbon-fourier.tex`, section `sec:joins` (`thm:common-inner`, the
nonpalindromic clause: the last paragraph of its proof).

`CommonInnerNonpalStatement` adds to the factorization `F = δ ∘ ε`, `H' = ζ ∘ ε`, `G_δ = G_ζ` of
`thm:common-inner` the clauses that `δ`, `ζ` and `ε` each differ from their reversals.  The inner
ribbon `ε` is nonpalindromic because the odd function `B0` of the profile has a nonzero value at
a residue below its least period, which is below the inner weight; the profile identity then gives
two different bits of `F` at `u` and `N - u`, and these are bits of `E` at `u` and `T - u`.  The
outer ribbons `δ`, `ζ` are nonpalindromic because the two-part inventories agree
(`eq:pairs`) while `A` and `Z` differ at some `j`.  Sorry-free.
-/

namespace SkewRibbonFourier

open SkewRibbonCoarsenings SkewRibbonClock SkewRibbonAYB Finset

/-- `thm:common-inner` with the nonpalindromic clauses: `δ, ζ, ε` each differ from their
reversal. -/
def CommonInnerNonpalStatement : Prop :=
  ∀ (N : ℕ) (F H : Finset ℕ), IsCutSet N F → IsCutSet N H → G N F = G N H → H ≠ F →
    H ≠ revCuts N F →
    ∃ H' : Finset ℕ, (H' = H ∨ H' = revCuts N H) ∧
      ∃ (m p : ℕ) (A Z E : Finset ℕ), m * p = N ∧ 3 ≤ m ∧ m < N ∧ 3 ≤ p ∧ p < N ∧
        IsCutSet m A ∧ IsCutSet m Z ∧ IsCutSet p E ∧
        F = compCuts m A p E ∧ H' = compCuts m Z p E ∧ G m A = G m Z ∧
        revCuts m A ≠ A ∧ revCuts m Z ≠ Z ∧ revCuts p E ≠ E

/-- A function on `ZMod P` with period `ℓ`, vanishing at `0` and not identically zero, is nonzero
at some residue `0 < u < ℓ`. -/
theorem exists_small_nonzero {P ℓ : ℕ} {B0 : ZMod P → ℤ} (hP : 0 < P) (hℓ : 0 < ℓ)
    (hB0 : B0 0 = 0) (hne : ∃ x, B0 x ≠ 0) (hper : ∀ x : ZMod P, B0 (x + ℓ) = B0 x) :
    ∃ u : ℕ, 0 < u ∧ u < ℓ ∧ B0 (u : ZMod P) ≠ 0 := by
  have : NeZero P := ⟨hP.ne'⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
  have hk : ∀ (k : ℕ) (y : ZMod P), B0 (y + ((ℓ * k : ℕ) : ZMod P)) = B0 y := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      have : ((ℓ * (k + 1) : ℕ) : ZMod P) = ((ℓ * k : ℕ) : ZMod P) + ℓ := by push_cast; ring
      rw [this, ← add_assoc, hper, ih]
  have hn : (n : ZMod P) = ((n % ℓ : ℕ) : ZMod P) + ((ℓ * (n / ℓ) : ℕ) : ZMod P) := by
    rw [← Nat.cast_add, Nat.mod_add_div]
  have h2 : B0 ((n % ℓ : ℕ) : ZMod P) = B0 (n : ZMod P) := by
    conv_rhs => rw [hn]
    exact (hk _ _).symm
  refine ⟨n % ℓ, ?_, Nat.mod_lt _ hℓ, by rw [h2]; exact hx⟩
  rcases Nat.eq_zero_or_pos (n % ℓ) with h0 | h0
  · exfalso
    apply hx
    rw [← h2, h0]
    simpa using hB0
  · exact h0

/-- The inner ribbon is nonpalindromic: the profile identity puts two different bits of `F` at
`u` and `N - u` for some `0 < u < ℓ ≤ T`, and these are the bits of `E` at `u` and `T - u`. -/
theorem inner_nonpal {N m T P ℓ : ℕ} {F H' A E : Finset ℕ} {B0 : ZMod P → ℤ}
    (hp : Profile N F H' P ℓ B0) (hℓT : ℓ ∣ T) (hT0 : 0 < T) (hmT : m * T = N)
    (hE : IsCutSet T E) (hFeq : F = compCuts m A T E) : revCuts T E ≠ E := by
  have hℓ3 := hp.three_le_ell
  have hℓTle : ℓ ≤ T := Nat.le_of_dvd hT0 hℓT
  have hP : 0 < P := by have := hp.one_lt; omega
  have hN : 0 < N := by
    have := hp.three_le_quot
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at this
    · exact h
  have hPN : P ≤ N := Nat.le_of_dvd hN hp.p_dvd
  have hℓP : ℓ ≤ P := Nat.le_of_dvd hP hp.ell_dvd
  obtain ⟨u, hu0, huℓ, hu⟩ := exists_small_nonzero hP (by omega) hp.B0_zero hp.B0_ne
    hp.least_period.1.2
  have huT : u < T := by omega
  have huN : u < N := by omega
  have hprof := hp.profile u hu0 huN (fun h => absurd (Nat.le_of_dvd hu0 h) (by omega))
  have hsgn : sgn F u ≠ sgn F (N - u) := by
    intro heq
    rw [heq, sub_self] at hprof
    exact hu (by simpa using hprof.symm)
  have hiff : ¬ (u ∈ F ↔ N - u ∈ F) := fun h => hsgn (sgn_eq_iff.mpr h)
  have hTN : T ∣ N := hmT ▸ dvd_mul_left T m
  have hTu : ¬ T ∣ u := fun h => absurd (Nat.le_of_dvd hu0 h) (by omega)
  have hTNu : ¬ T ∣ N - u := by
    intro h
    have := Nat.dvd_sub hTN h
    rw [show N - (N - u) = u by omega] at this
    exact hTu this
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; omega
    · exact h
  have hmod : (N - u) % T = T - u := by
    obtain ⟨q, hq⟩ : ∃ q, q = T * (m - 1) := ⟨_, rfl⟩
    have hNq : N = q + T := by
      rw [hq, ← hmT]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    have : N - u = (T - u) + T * (m - 1) := by omega
    rw [this, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have h1 : u ∈ F ↔ u ∈ E := by
    rw [hFeq, mem_compCuts_of_not_dvd hT0 hE hTu (by rw [← hmT] at huN; omega),
      Nat.mod_eq_of_lt huT]
  have h2 : N - u ∈ F ↔ T - u ∈ E := by
    rw [hFeq, mem_compCuts_of_not_dvd hT0 hE hTNu (by omega), hmod]
  intro hrev
  have h3 := mem_revCuts_iff (S := E) (N := T) hu0 huT.le
  rw [hrev] at h3
  exact hiff (h1.trans (h3.trans h2.symm))

/-- Four bits with equal pair sums, a palindromic first pair and a differing first bit cannot
occur. -/
theorem bits_contra (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    (key : (if a then (1 : ℤ) else 0) + (if b then 1 else 0) =
      (if c then 1 else 0) + (if d then 1 else 0)) (hab : a ↔ b) (hne : ¬ (a ↔ c)) : False := by
  split_ifs at key <;> tauto

/-- The outer ribbons are nonpalindromic: where `A` and `Z` differ at `j`, the equal two-part
inventories (`eq:pairs`) give `[j ∈ A] + [m - j ∈ A] = [j ∈ Z] + [m - j ∈ Z]`, which a
palindromic `A` or `Z` contradicts. -/
theorem outer_nonpal {N m T : ℕ} {F H' A Z E : Finset ℕ} (hF : IsCutSet N F)
    (hH' : IsCutSet N H') (hG : G N F = G N H') (hmT : m * T = N) (hT : 0 < T)
    (hE : IsCutSet T E) (hA : IsCutSet m A) (hZ : IsCutSet m Z)
    (hFeq : F = compCuts m A T E) (hHeq : H' = compCuts m Z T E) (hAZ : A ≠ Z) :
    revCuts m A ≠ A ∧ revCuts m Z ≠ Z := by
  obtain ⟨j, hj0, hjm, hjAZ⟩ : ∃ j, 0 < j ∧ j < m ∧ ¬ (j ∈ A ↔ j ∈ Z) := by
    by_contra hcon
    apply hAZ
    ext j
    by_contra hj
    apply hcon
    have hor : j ∈ A ∨ j ∈ Z := by
      by_contra h
      push Not at h
      exact hj (by simp [h.1, h.2])
    rcases hor with h | h
    · have := mem_Ioo.mp (hA h)
      exact ⟨j, this.1, this.2, hj⟩
    · have := mem_Ioo.mp (hZ h)
      exact ⟨j, this.1, this.2, hj⟩
  have hN : 0 < N := by rw [← hmT]; exact Nat.mul_pos (by omega) hT
  have : NeZero N := ⟨hN.ne'⟩
  have hlt : T * j < N := by
    have h1 : T * j < T * m := (Nat.mul_lt_mul_left hT).mpr hjm
    rw [mul_comm T m, hmT] at h1
    exact h1
  have hsub : N - T * j = T * (m - j) := by
    rw [Nat.mul_sub, mul_comm T m, hmT]
  have key := pairs_of_G_eq hF hH' hG ((T * j : ℕ) : ZMod N)
  have e1 : T * j ∈ F ↔ j ∈ A := by rw [hFeq]; exact mem_compCuts_of_dvd hT hE j
  have e2 : N - T * j ∈ F ↔ m - j ∈ A := by
    rw [hsub, hFeq]; exact mem_compCuts_of_dvd hT hE (m - j)
  have e3 : T * j ∈ H' ↔ j ∈ Z := by rw [hHeq]; exact mem_compCuts_of_dvd hT hE j
  have e4 : N - T * j ∈ H' ↔ m - j ∈ Z := by
    rw [hsub, hHeq]; exact mem_compCuts_of_dvd hT hE (m - j)
  rw [cutInd_natCast hlt, cutInd_neg_natCast hF hlt, cutInd_natCast hlt,
    cutInd_neg_natCast hH' hlt] at key
  simp only [e1, e2, e3, e4] at key
  have hpal : ∀ S : Finset ℕ, revCuts m S = S → (j ∈ S ↔ m - j ∈ S) := by
    intro S h
    have := mem_revCuts_iff (S := S) (N := m) hj0 hjm.le
    rw [h] at this
    exact this
  constructor
  · intro h
    exact bits_contra _ _ _ _ key (hpal A h) hjAZ
  · intro h
    exact bits_contra _ _ _ _ key.symm (hpal Z h) (fun hh => hjAZ hh.symm)

/-- `thm:common-inner` with the nonpalindromic clauses. -/
theorem common_inner_nonpal : CommonInnerNonpalStatement := by
  intro N F H hF hH hG hne hrev
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exfalso
      subst h0
      have h1 : F = ∅ := Finset.subset_empty.mp (fun x hx => by
        have := Finset.mem_Ioo.mp (hF hx); omega)
      have h2 : H = ∅ := Finset.subset_empty.mp (fun x hx => by
        have := Finset.mem_Ioo.mp (hH hx); omega)
      exact hne (h2.trans h1.symm)
    · exact h0
  have hc := consistent_of_G_eq hN hF hH hG
  obtain ⟨H', hH', hc', P, ℓ, B0, hp⟩ := exists_profile hF hH hc hne hrev
  have hH'cut : IsCutSet N H' := by
    rcases hH' with h | h
    · rw [h]; exact hH
    · rw [h]; exact SkewRibbonClock.revCuts_isCutSet hH
  have hG' : G N F = G N H' := by
    rcases hH' with h | h
    · rw [h]; exact hG
    · rw [h]; exact hG.trans (G_rev N hH).symm
  have hH'F : H' ≠ F := by
    rcases hH' with h | h
    · rw [h]; exact hne
    · intro hHF
      apply hrev
      have := congrArg (revCuts N) (h.symm.trans hHF)
      rw [SkewRibbonClock.revCuts_revCuts hH] at this
      exact this
  obtain ⟨T, hTp, hℓT, ⟨ht, _, A, Z, E, hA, hZ, hE, hFeq, hHeq⟩, _⟩ :=
    least_shared_inner hF hH'cut hc' hp
  have hT3 : 3 ≤ T := le_trans hp.three_le_ell (Nat.le_of_dvd ht hℓT)
  have hT0 : 0 < T := by omega
  have hTN : T ∣ N := hTp.trans hp.p_dvd
  have hmT : N / T * T = N := Nat.div_mul_cancel hTN
  have hm3 : 3 ≤ N / T :=
    le_trans hp.three_le_quot (Nat.div_le_div_left (Nat.le_of_dvd (by have := hp.one_lt; omega) hTp)
      hT0)
  have hm0 : 0 < N / T := by omega
  have hTN' : T < N := by
    have : 3 * T ≤ N / T * T := Nat.mul_le_mul_right _ hm3
    omega
  have hmN : N / T < N := Nat.div_lt_self (by omega) (by omega)
  have hAZ : A ≠ Z := by
    intro h
    apply hH'F
    rw [hFeq, hHeq, h]
  have hGAZ : G (N / T) A = G (N / T) Z := by
    have h1 := G_compCuts hT0 hA hE
    have h2 := G_compCuts hT0 hZ hE
    rw [hmT] at h1 h2
    rw [hFeq, hHeq, h1, h2] at hG'
    exact Psi_injective hT0 hE hG'
  obtain ⟨hAn, hZn⟩ := outer_nonpal hF hH'cut hG' hmT hT0 hE hA hZ hFeq hHeq hAZ
  exact ⟨H', hH', N / T, T, A, Z, E, hmT, hm3, hmN, hT3, hTN', hA, hZ, hE, hFeq, hHeq, hGAZ,
    hAn, hZn, inner_nonpal hp hℓT hT0 hmT hE hFeq⟩

end SkewRibbonFourier
