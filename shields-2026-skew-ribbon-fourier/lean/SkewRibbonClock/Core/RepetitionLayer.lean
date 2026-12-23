/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-clock/lean/SkewRibbonClock/Core/RepetitionLayer.lean (the mixed-derivative route to the repetition and descent steps; reused unchanged)
import SkewRibbonClock.Core.Propagation
import SkewRibbonClock.Core.RepetitionPeriod

/-!
# One layer of the descent in the repetition argument

Formalizes `shields-2026-skew-ribbon-clock.tex`, section `sec:repetition` (`prop:repetition`).

For moduli `A ∣ B ∣ C ∣ N` where `B` is the least translation by a multiple of `B` preserving the
signs off `Bℤ` that is not already forced, and `d ∈ Bℤ ∖ Cℤ` with `C ≤ N - d`, translation by `d`
fails to preserve the signs off `Bℤ` (`small_mismatch`): there is a small position `x < C` off `Bℤ`
and in `Aℤ` with `f_x ≠ f_{d+x}`.  Both positions are neutral, and reflection (`exists_half`)
moves the mismatch to a position `x ≤ (N-d)/2` (`layer_step`).  The same reflection and the
reduction of a failing switch to a switch `E` with `N - E ≥ 2p` and a mismatch position `x` in
the lowest layer are `exists_switch_mismatch`.
Sorry-free.
-/

namespace SkewRibbonClock

open SkewRibbonCoarsenings Finset

section Layer

variable {N : ℕ} {F H : Finset ℕ} {p ℓ : ℕ} {B0 : ZMod p → ℤ}

theorem switch_mem_bounds {E : ℕ} (hE : E ∈ switches N F H) :
    0 < E ∧ E < N ∧ sgn F E ≠ sgn H E := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hE
  have := Finset.mem_Ioo.mp h1
  exact ⟨this.1, this.2, h2⟩

/-- The switches are symmetric: `α` is odd. -/
theorem switch_neg_mem (hc : Consistent N F H) {E : ℕ} (hE : E ∈ switches N F H) :
    N - E ∈ switches N F H := by
  obtain ⟨hE0, hEN, hEsw⟩ := switch_mem_bounds hE
  have lin := linear_rel hc hE0 hEN
  rw [sgn_rev N F hE0 hEN.le, sgn_rev N H hE0 hEN.le] at lin
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ?_⟩
  rcases sgn_eq_or F E with h1 | h1 <;> rcases sgn_eq_or H E with h2 | h2 <;>
    rcases sgn_eq_or F (N - E) with h3 | h3 <;> rcases sgn_eq_or H (N - E) with h4 | h4 <;>
    omega

/-- A neutral position has the same sign as its reflection. -/
theorem sgn_reflect {x : ℕ} (hx0 : 0 < x) (hxN : x < N) (hn : Neutral N F H x) :
    sgn F (N - x) = sgn F x := by
  have := sgn_rev N F hx0 hxN.le
  rw [← this]
  exact hn.2.1.symm

/-- Multiples of `ℓ` off `pℤ` are neutral. -/
theorem neutral_of_dvd (hp : Profile N F H p ℓ B0) {x : ℕ} (hx0 : 0 < x) (hxN : x < N)
    (hl : ℓ ∣ x) (hpx : ¬ p ∣ x) : Neutral N F H x :=
  (hp.neutral_iff hx0 hxN hpx).mpr (hp.B0_of_dvd hl)

/-- Reflection moves a mismatch `f_x ≠ f_{d+x}` between neutral positions to
`x' = N - d - x`. -/
theorem reflect_ne {d x : ℕ} (hx0 : 0 < x) (hdx : d + x < N)
    (hn1 : Neutral N F H x) (hn2 : Neutral N F H (d + x))
    (hne : sgn F x ≠ sgn F (d + x)) :
    sgn F (N - d - x) ≠ sgn F (d + (N - d - x)) := by
  have h1 := sgn_reflect hx0 (by omega) hn1
  have h2 := sgn_reflect (by omega : 0 < d + x) hdx hn2
  rw [show N - (d + x) = N - d - x by omega] at h2
  rw [show d + (N - d - x) = N - x by omega, h1, h2]
  exact fun h => hne h.symm

/-- Without the periodicity of the lower modulus `A`: a failing translation by `d ∈ Bℤ ∖ Cℤ`
leaves a mismatch at a small position `x < C` off `Bℤ`. -/
theorem small_mismatch {A B C d : ℕ} (hC0 : 0 < C) (hAB : A ∣ B) (hBC : B ∣ C) (hCN : C ∣ N)
    (hAd : Per N F A d) (hPBC : Per N F B C) (hleast : ∀ t, B ∣ t → Per N F B t → C ∣ t)
    (hBd : B ∣ d) (hCd : ¬ C ∣ d) (hCle : C ≤ N - d) :
    ∃ x, 0 < x ∧ x < C ∧ A ∣ x ∧ ¬ B ∣ x ∧ sgn F x ≠ sgn F (d + x) := by
  have hBN : B ∣ N := hBC.trans hCN
  have hPer : ¬ Per N F B d := fun h => hCd (hleast d hBd h)
  unfold Per at hPer
  push_neg at hPer
  obtain ⟨y, hy0, hyN, hBy, hmis⟩ := hPer
  have hAy : A ∣ y := by
    by_contra h
    exact hmis (hAd y hy0 hyN h)
  have hx0lt : y % C < C := Nat.mod_lt _ hC0
  have hBx : ¬ B ∣ y % C := fun h => hBy ((Nat.dvd_mod_iff hBC).mp h)
  have hx0pos : 0 < y % C := by
    rcases Nat.eq_zero_or_pos (y % C) with h | h
    · exact absurd (h ▸ dvd_zero B) hBx
    · exact h
  have hAx : A ∣ y % C := (Nat.dvd_mod_iff (hAB.trans hBC)).mpr hAy
  have hmod : y % C ≡ y [MOD C] := Nat.mod_modEq y C
  have hdN : d + y % C < N := by omega
  have e1 : sgn F (y % C) = sgn F y :=
    Per.eq_of_modEq hBN hPBC hBC hx0pos (by omega) hy0 hyN hBx hmod
  obtain ⟨s0, sN, sk⟩ := Per.shift_mem (T := B) (t := d) hBN hBd hyN hBy
  have hmod2 : d + y % C ≡ (y + d) % N [MOD C] := by
    have a1 : (y + d) % N ≡ y + d [MOD C] := (Nat.mod_modEq _ N).of_dvd hCN
    have a2 : y % C + d ≡ y + d [MOD C] := hmod.add_right d
    rw [add_comm d (y % C)]
    exact a2.trans a1.symm
  have hnd : ¬ B ∣ d + y % C := fun h => hBx ((Nat.dvd_add_right hBd).mp h)
  have e2 : sgn F (d + y % C) = sgn F ((y + d) % N) :=
    Per.eq_of_modEq hBN hPBC hBC (by omega) hdN s0 sN hnd hmod2
  refine ⟨y % C, hx0pos, hx0lt, hAx, hBx, ?_⟩
  rw [e1, e2]
  exact fun h => hmis h.symm

/-- The reflected mismatch lies in the lower half of `(0, N - d)`. -/
theorem exists_half (hp : Profile N F H p ℓ B0) {A B d x0 : ℕ}
    (hℓA : ℓ ∣ A) (hAN : A ∣ N) (hBp : B ∣ p) (hAd : A ∣ d) (hBN : B ∣ N) (hBd : B ∣ d)
    (hx0 : 0 < x0) (hx0d : x0 < N - d) (hAx : A ∣ x0) (hBx : ¬ B ∣ x0)
    (hne : sgn F x0 ≠ sgn F (d + x0)) :
    ∃ x, 0 < x ∧ 2 * x ≤ N - d ∧ A ∣ x ∧ ¬ B ∣ x ∧ sgn F x ≠ sgn F (d + x) := by
  by_cases h2 : 2 * x0 ≤ N - d
  · exact ⟨x0, hx0, h2, hAx, hBx, hne⟩
  · have hn1 : Neutral N F H x0 :=
      neutral_of_dvd hp hx0 (by omega) (hℓA.trans hAx) (fun h => hBx (hBp.trans h))
    have hBdx : ¬ B ∣ d + x0 := fun h => hBx ((Nat.dvd_add_right hBd).mp h)
    have hn2 : Neutral N F H (d + x0) :=
      neutral_of_dvd hp (by omega) (by omega) (Dvd.dvd.add (hℓA.trans hAd) (hℓA.trans hAx))
        (fun h => hBdx (hBp.trans h))
    have hAND : A ∣ N - d := Nat.dvd_sub hAN hAd
    have hBND : B ∣ N - d := Nat.dvd_sub hBN hBd
    refine ⟨N - d - x0, by omega, by omega, Nat.dvd_sub hAND hAx, ?_,
      reflect_ne hx0 (by omega) hn1 hn2 hne⟩
    intro h
    exact hBx ((Nat.dvd_sub_iff_right hx0d.le hBND).mp h)

/-- One step of the descent: from `d ∈ Bℤ ∖ Cℤ` with `C ≤ N - d` to `d + x ∈ Aℤ ∖ Bℤ` with
`B ≤ N - (d + x)`, and a mismatch `f_x ≠ f_{d+x}` at `x ∈ Aℤ ∖ Bℤ`, `2x ≤ N - d`. -/
theorem layer_step (hp : Profile N F H p ℓ B0) {A B C d : ℕ}
    (hℓA : ℓ ∣ A) (hAB : A ∣ B) (hBC : B ∣ C) (hCN : C ∣ N) (hCp : C ∣ p)
    (hC2 : 2 * B ≤ C) (hC0 : 0 < C)
    (hPAB : Per N F A B) (hPBC : Per N F B C) (hleast : ∀ t, B ∣ t → Per N F B t → C ∣ t)
    (hBd : B ∣ d) (hCd : ¬ C ∣ d) (hCle : C ≤ N - d) :
    ∃ x, 0 < x ∧ 2 * x ≤ N - d ∧ A ∣ x ∧ ¬ B ∣ x ∧ sgn F x ≠ sgn F (d + x) ∧
      A ∣ d + x ∧ ¬ B ∣ d + x ∧ B ≤ N - (d + x) := by
  have hAN : A ∣ N := (hAB.trans hBC).trans hCN
  have hBN : B ∣ N := hBC.trans hCN
  have hAd : Per N F A d := hPAB.of_dvd hAN hAB hBd
  obtain ⟨x0, hx0, hx0C, hAx0, hBx0, hne0⟩ :=
    small_mismatch hC0 hAB hBC hCN hAd hPBC hleast hBd hCd hCle
  obtain ⟨x, hx, h2x, hAx, hBx, hne⟩ :=
    exists_half hp hℓA hAN (hBC.trans hCp) (hAB.trans hBd) hBN hBd hx0 (by omega) hAx0 hBx0 hne0
  refine ⟨x, hx, h2x, hAx, hBx, hne, Dvd.dvd.add (hAB.trans hBd) hAx, ?_, by omega⟩
  intro h
  exact hBx ((Nat.dvd_add_right hBd).mp h)

/-- A sequence with `g 0 ≠ g n` has a consecutive pair that differs. -/
theorem exists_succ_ne {α : Type*} (g : ℕ → α) {n : ℕ} (h : g 0 ≠ g n) :
    ∃ i, i < n ∧ g i ≠ g (i + 1) := by
  by_contra hcon
  push_neg at hcon
  have : ∀ i, i ≤ n → g i = g 0 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; rw [← hcon i (by omega), ih (by omega)]
  exact h (this n le_rfl).symm

/-- A switch that does not translate the signs off `Sℤ` yields a switch `E` with `N - E ≥ 2p`
and a mismatch `f_x ≠ f_{E+x}` at a position `x` of the layer `Rℤ ∖ Sℤ`, where the signs are
`p`-periodic off `Rℤ`. -/
theorem exists_switch_mismatch (hc : Consistent N F H) (hp : Profile N F H p ℓ B0) {R S E : ℕ}
    (hRS : R ∣ S) (hSp : S ∣ p) (hbase : Per N F R p) (hE : E ∈ switches N F H)
    (hnot : ¬ Per N F S E) :
    ∃ E', E' ∈ switches N F H ∧ 2 * p ≤ N - E' ∧
      ∃ x, 0 < x ∧ x < N - E' ∧ R ∣ x ∧ ¬ S ∣ x ∧ sgn F x ≠ sgn F (E' + x) := by
  have hEp : p ∣ E := hp.p_dvd_switch E hE
  obtain ⟨hE0, hEN, -⟩ := switch_mem_bounds hE
  have hSN : S ∣ N := hSp.trans hp.p_dvd
  have hRp : R ∣ p := hRS.trans hSp
  have hRN : R ∣ N := hRp.trans hp.p_dvd
  have hSE : S ∣ E := hSp.trans hEp
  have hRE : R ∣ E := hRS.trans hSE
  have hp0 : 0 < p := by have := hp.one_lt; omega
  unfold Per at hnot
  push_neg at hnot
  obtain ⟨k, hk0, hkN, hkS, hne⟩ := hnot
  have hRk : R ∣ k := by
    by_contra hRk
    exact hne ((hbase.of_dvd hRN hRp hEp) k hk0 hkN hRk)
  -- first normalization: `k + E < N`
  have step1 : ∃ E', E' ∈ switches N F H ∧
      ∃ x, 0 < x ∧ x + E' < N ∧ R ∣ x ∧ ¬ S ∣ x ∧ sgn F x ≠ sgn F (E' + x) := by
    by_cases hw : k + E < N
    · refine ⟨E, hE, k, hk0, by omega, hRk, hkS, ?_⟩
      rw [Nat.mod_eq_of_lt hw] at hne
      rw [add_comm E k]
      exact fun h => hne h.symm
    · have hmod : (k + E) % N = k + E - N := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hne
      have hx0 : 0 < k + E - N := by
        by_contra h0
        have hkE : k + E = N := by omega
        apply hkS
        have : S ∣ k + E := hkE ▸ hSN
        exact (Nat.dvd_add_left hSE).mp this
      refine ⟨N - E, switch_neg_mem hc hE, k + E - N, hx0, by omega, ?_, ?_, ?_⟩
      · exact Nat.dvd_sub (Dvd.dvd.add hRk hRE) hRN
      · intro h
        apply hkS
        have : S ∣ k + E := by
          rw [show k + E = (k + E - N) + N by omega]
          exact Nat.dvd_add h hSN
        exact (Nat.dvd_add_left hSE).mp this
      · rw [show N - E + (k + E - N) = k by omega]
        exact hne
  obtain ⟨E', hE', x, hx0, hxE, hRx, hSx, hxne⟩ := step1
  by_cases h2 : 2 * p ≤ N - E'
  · exact ⟨E', hE', h2, x, hx0, by omega, hRx, hSx, hxne⟩
  · -- `N - E' = p`
    have hE'p : p ∣ E' := hp.p_dvd_switch E' hE'
    obtain ⟨hE'0, hE'N, -⟩ := switch_mem_bounds hE'
    have hdvd : p ∣ N - E' := Nat.dvd_sub hp.p_dvd hE'p
    have hNE : N - E' = p := by
      obtain ⟨c, hc'⟩ := hdvd
      have hcpos : 0 < c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · rw [h] at hc'; omega
        · exact h
      have hc1 : c = 1 := by
        by_contra hne1
        have : 2 ≤ c := by omega
        have : 2 * p ≤ p * c := by nlinarith
        omega
      rw [hc', hc1, mul_one]
    have hpsw : p ∈ switches N F H := hNE ▸ switch_neg_mem hc hE'
    obtain ⟨q, hq'⟩ := hp.p_dvd
    have hqd : N / p = q := by
      rw [hq']
      exact Nat.mul_div_cancel_left q hp0
    have hq3 : 3 ≤ q := hqd ▸ hp.three_le_quot
    -- the sequence `x + i p` runs from `x` to `x + (N - p)`
    have hend : x + (q - 1) * p = E' + x := by
      have : E' = N - p := by omega
      rw [this, hq']
      have : (q - 1) * p = p * q - p := by
        rw [Nat.sub_mul, one_mul, mul_comm]
      omega
    have hg : sgn F (x + 0 * p) ≠ sgn F (x + (q - 1) * p) := by
      rw [hend, zero_mul, add_zero]
      exact hxne
    obtain ⟨i, hi, hine⟩ := exists_succ_ne (fun i => sgn F (x + i * p)) (n := q - 1) hg
    have hip : p ∣ i * p := Dvd.intro_left i rfl
    have hbound : x + (i + 1) * p ≤ x + (q - 1) * p := by
      have : (i + 1) * p ≤ (q - 1) * p := Nat.mul_le_mul_right p (by omega)
      omega
    have hip1 : (i + 1) * p = i * p + p := by ring
    have h3p : 3 * p ≤ p * q := by rw [mul_comm p q]; exact Nat.mul_le_mul_right p hq3
    refine ⟨p, hpsw, by omega, x + i * p, by omega, by omega,
      Dvd.dvd.add hRx (hRp.mul_left i), ?_, ?_⟩
    · intro h
      apply hSx
      exact (Nat.dvd_add_left (hSp.trans hip)).mp h
    · rw [show p + (x + i * p) = x + (i + 1) * p by ring]
      exact hine

end Layer

end SkewRibbonClock
