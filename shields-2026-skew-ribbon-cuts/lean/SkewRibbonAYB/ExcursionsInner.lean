/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/ExcursionsInner.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.ExcursionsExtend
import SkewRibbonAYB.Cuts
import SkewRibbonAYB.OriginTau

/-!
# The iteration `T = ℓ → P → ⋯ → p` and the reconstruction of the common inner factor

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:excursions`
(`thm:common-inner`, proof: start at `T = ℓ` with `𝒟(ℓ, P)`; while the least compatible period
`P` exceeds `T`, extend the periodicity off `Pℤ` to `p` and pass to `(P, Q)`; at the stopping value
the word off `Tℤ` is `T`-periodic, giving a literal inner factor of weight `T` and two outers whose
inventories agree by the projection `π_T`).

`inner_of_private` takes the data of `prop:private-period` (`PrivateData`) and equal inventories
and returns the outer cut sets `A, Z`, the inner `E` and the weights.  Sorry-free.
-/

namespace SkewRibbonAYB

open SkewRibbonCoarsenings Finset

/-- A period of the word off `Tℤ` among multiples of `T` dividing `p`, namely `p`, gives a least
one. -/
lemma exists_isLeastCommonPeriod {N : ℕ} {F : Finset ℕ} {p T : ℕ} (hTp : T ∣ p)
    (hper : CommonPeriodic N F T p) : ∃ P, IsLeastCommonPeriod N F p T P := by
  classical
  have hex : ∃ P, T ∣ P ∧ P ∣ p ∧ CommonPeriodic N F T P := ⟨p, hTp, dvd_rfl, hper⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2.1, (Nat.find_spec hex).2.2,
    fun P' h1 h2 h3 => Nat.find_min' hex ⟨h1, h2, h3⟩⟩

/-- The iteration of `thm:common-inner`: from `𝒟(T,P)` with the word off `Tℤ` `P`-periodic, reach a
divisor `T'` of `p`, divisible by `ℓ`, off whose grid the word is `T'`-periodic. -/
theorem exists_stop {N : ℕ} (hN : 0 < N) {F H : Finset ℕ} (hF : IsCutSet N F)
    (hH : IsCutSet N H) (hG : G N F = G N H) {p ℓ : ℕ} {hp : p ∣ N} {B : ZMod p → ℤ}
    (hd : PrivateData N (cutInd N F) (cutInd N H) p ℓ hp B) (k T P : ℕ) (hk : p - T ≤ k)
    (hlT : ℓ ∣ T) (hTP : T ∣ P) (hPp : P ∣ p) (hper : CommonPeriodic N F T P)
    (hD : ComplementaryLengths F N T P) : ∃ T', ℓ ∣ T' ∧ T' ∣ p ∧ CommonPeriodic N F T' T' := by
  have hodd := contrA_odd hN hF hH ((schur_eq_iff_G_eq hN hF hH).mpr hG)
  have hp0 : 0 < p := Nat.pos_of_dvd_of_pos hp hN
  induction k using Nat.strong_induction_on generalizing T P with
  | _ k ih =>
    by_cases hPT : P = T
    · subst hPT
      exact ⟨P, hlT, hPp, hper⟩
    · have hP0 : 0 < P := Nat.pos_of_dvd_of_pos hPp hp0
      have hTlt : T < P := lt_of_le_of_ne (Nat.le_of_dvd hP0 hTP) (Ne.symm hPT)
      have hPle : P ≤ p := Nat.le_of_dvd hp0 hPp
      have hext := extend_periodic hN hF hH hG hd hodd hlT hTP hPp hper hD
      obtain ⟨Q, hQ⟩ := exists_isLeastCommonPeriod hPp hext
      have hDQ := complementary_lengths_step hN hd hlT hTP hPp hper hD hQ
      exact ih (p - P) (by omega) P Q le_rfl (dvd_trans hlT hTP) hQ.1 hQ.2.1 hQ.2.2.1 hDQ

/-- The reconstruction at the stopping value: a literal inner factor of weight `T`, shared by the
two cut sets, and outers with equal inventories. -/
theorem inner_of_private {N : ℕ} (hN : 0 < N) {F H : Finset ℕ} (hF : IsCutSet N F)
    (hH : IsCutSet N H) (hG : G N F = G N H) {p ℓ : ℕ} {hp : p ∣ N} {B : ZMod p → ℤ}
    (hd : PrivateData N (cutInd N F) (cutInd N H) p ℓ hp B) :
    ∃ (m q : ℕ) (A Z E : Finset ℕ), m * q = N ∧ 3 ≤ m ∧ m < N ∧ 3 ≤ q ∧ q < N ∧
      IsCutSet m A ∧ IsCutSet m Z ∧ IsCutSet q E ∧
      F = compCuts m A q E ∧ H = compCuts m Z q E ∧ G m A = G m Z := by
  have : NeZero N := ⟨hN.ne'⟩
  have hp0 : 0 < p := Nat.pos_of_dvd_of_pos hp hN
  have hℓp : ℓ ∣ p := hd.least.2.1
  have hper0 : CommonPeriodic N F ℓ p := hd.periodic
  obtain ⟨P, hP⟩ := exists_isLeastCommonPeriod hℓp hper0
  have hD0 := complementary_lengths_base hN hd hP
  obtain ⟨T, hℓT, hTp, hperT⟩ := exists_stop hN hF hH hG hd (p - ℓ) ℓ P le_rfl dvd_rfl hP.1
    hP.2.1 hP.2.2.1 hD0
  have hT0 : 0 < T := Nat.pos_of_dvd_of_pos hTp hp0
  have hTN : T ∣ N := dvd_trans hTp hp
  have h3T : 3 ≤ T := le_trans hd.three (Nat.le_of_dvd hT0 hℓT)
  have hmT : N / T * T = N := Nat.div_mul_cancel hTN
  have hm3 : 3 ≤ N / T := by
    have h1 : N / p ≤ N / T := Nat.div_le_div_left (Nat.le_of_dvd hp0 hTp) hT0
    exact le_trans hd.ratio h1
  have hmN : N / T < N := Nat.div_lt_self hN (by omega)
  have hTN' : T < N := by nlinarith
  -- off the grid `Tℤ` the two cut sets agree and repeat with period `T`
  have hagree : ∀ x, ¬ T ∣ x → (x ∈ F ↔ x ∈ H) := by
    intro x hx
    by_cases hxN : x < N
    · have := hd.agree (x : ZMod N)
        (by rw [ZMod.val_natCast_of_lt hxN]; exact fun h => hx (dvd_trans hTp h))
      rw [cutInd_natCast_eq_bit hN F hxN, cutInd_natCast_eq_bit hN H hxN] at this
      unfold bit at this
      by_cases h1 : x ∈ F <;> by_cases h2 : x ∈ H <;> simp [h1, h2] at this ⊢
    · have h1 : x ∉ F := fun h => hxN (Finset.mem_Ioo.mp (hF h)).2
      have h2 : x ∉ H := fun h => hxN (Finset.mem_Ioo.mp (hH h)).2
      simp [h1, h2]
  have hperF : OffGridPeriodic N F T := fun x hlt hx =>
    (mem_add_period_iff hN hperT hx hlt).symm
  have hperH : OffGridPeriodic N H T := by
    intro x hlt hx
    rw [← hagree x hx, ← hagree (x + T) (fun h => hx ((Nat.dvd_add_left dvd_rfl).mp h))]
    exact hperF x hlt hx
  obtain ⟨A, E, hA, hE, hFeq⟩ := (literal_factor_iff hT0 hTN hF).mpr hperF
  obtain ⟨Z, E2, hZ, hE2, hHeq⟩ := (literal_factor_iff hT0 hTN hH).mpr hperH
  have hmpos : 0 < N / T := by omega
  have hEE : E = E2 := by
    have h1 := (literal_factor_unique hT0 hmpos hA hE hFeq).1
    have h2 := (literal_factor_unique hT0 hmpos hZ hE2 hHeq).1
    have h3 : innerCuts T F = innerCuts T H :=
      (literal_factor_same_inner hT0 hF hH hperF hperH).mpr hagree
    rw [h1, h2, h3]
  subst hEE
  refine ⟨N / T, T, A, Z, E, hmT, hm3, hmN, h3T, hTN', hA, hZ, hE, hFeq, hHeq, ?_⟩
  have hG' : G (N / T * T) F = G (N / T * T) H := by rw [hmT]; exact hG
  rw [hFeq, hHeq, G_compCuts hT0 hA hE, G_compCuts hT0 hZ hE] at hG'
  have h1 := congrArg (proj T) hG'
  have e1 := RingHom.congr_fun (proj_Psi hT0 hE) (G (N / T) A)
  have e2 := RingHom.congr_fun (proj_Psi hT0 hE) (G (N / T) Z)
  simp only [RingHom.comp_apply, RingHom.id_apply] at e1 e2
  rw [e1, e2] at h1
  exact h1

end SkewRibbonAYB
