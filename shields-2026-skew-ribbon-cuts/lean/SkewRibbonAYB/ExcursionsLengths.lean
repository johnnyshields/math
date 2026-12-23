/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/ExcursionsLengths.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.ExcursionsCoefficient
import SkewRibbonAYB.ExcursionsBase
import SkewRibbonAYB.ExcursionsBlock
import SkewRibbonAYB.ExcursionsPeriod
import SkewRibbonAYB.ExcursionsStep

/-!
# The two complementary lengths

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:excursions`
(`lem:complementary-lengths`).

`ComplementaryLengths F N T P` is the assertion `𝒟(T,P)` (`ExcursionsLists`).  The base case
`complementary_lengths_base` is `𝒟(ℓ, P)` for `P` the least compatible period; the induction step
`complementary_lengths_step` passes from `𝒟(T,P)` to `𝒟(P,Q)`.  Sorry-free.
-/

namespace SkewRibbonAYB

open SkewRibbonCoarsenings Finset

/-- `lem:complementary-lengths`, base case: at `T = ℓ`, with `P` the least compatible period,
`𝒟(ℓ, P)` holds.  If both tests fail, the cut differences `e_i = c_i - c_{x+i}` satisfy
`e_{y-i} = -e_i` and `e_i B(i) = 0` (`BaseCtx.edif_neg`, `BaseCtx.edif_mul_B`), the cubic identity
`eq:cubic` from the six orderings of a primitive triple (`BaseCtx.cubic`), constancy on private
residue classes (`BaseCtx.e_const_nat`), and then the cyclic sum over a class of the block of
length `x + y` (`block_class_zero`) shows that shifting by `x` fixes the word on the block, so
`gcd(x, P)` is a smaller compatible period (`period_of_block`). -/
theorem complementary_lengths_base {N : ℕ} (hN : 0 < N) {F H : Finset ℕ} {p ℓ : ℕ} {hp : p ∣ N}
    {B : ZMod p → ℤ}
    (hd : PrivateData N (cutInd N F) (cutInd N H) p ℓ hp B) {P : ℕ}
    (hP : IsLeastCommonPeriod N F p ℓ P) : ComplementaryLengths F N ℓ P := by
  intro x y hx hy hxy hℓx hℓy hPx hPxy hxyN
  by_contra hcon
  push Not at hcon
  obtain ⟨hD1, hD2⟩ := hcon
  have : NeZero N := ⟨hN.ne'⟩
  have hℓ0 : 0 < ℓ := hd.least.1
  have : NeZero ℓ := ⟨hℓ0.ne'⟩
  have hp0 : 0 < p := Nat.pos_of_dvd_of_pos hp hN
  have : NeZero p := ⟨hp0.ne'⟩
  have hPN : P ∣ N := dvd_trans hP.2.1 hp
  have hP0 : 0 < P := Nat.pos_of_dvd_of_pos hPN hN
  have hℓp : ℓ ∣ p := hd.least.2.1
  have hctx : BaseCtx N F p ℓ P B x y :=
    { hN := hN
      hpN := hp
      hℓP := hP.1
      hPp := hP.2.1
      hper := hP.2.2.1
      hBper := hd.least.2.2.1
      hrefl := by
        intro n hn0 hnN hnl
        have := hd.refl (n : ZMod N) (by rwa [ZMod.val_natCast_of_lt hnN])
        rw [cutInd_natCast_eq_bit hN F hnN, cutInd_neg_natCast_eq_bit hN F hn0 hnN,
          map_natCast] at this
        exact this
      hx := hx
      hy := hy
      hlx := hℓx
      hly := hℓy
      hPxy := hPxy
      hxyN := hxyN }
  have H1 : ∀ n n' : ℕ, n < y → ¬ ℓ ∣ n → n' < y → (n : ZMod ℓ) = n' →
      bit F n - bit F (x + n) = bit F n' - bit F (x + n') := by
    intro n n' hn hnl hn' hmod
    exact hctx.e_const_nat hℓp hd.odd hd.least hD1 hn hnl hn' hmod
  have H2 : ∀ n n' : ℕ, n < x → ¬ ℓ ∣ n → n' < x → (n : ZMod ℓ) = n' →
      bit F n - bit F (y + n) = bit F n' - bit F (y + n') := by
    intro n n' hn hnl hn' hmod
    exact hctx.swap.e_const_nat hℓp hd.odd hd.least hD2 hn hnl hn' hmod
  have hclass := fun (r : ZMod ℓ) (hr : r ≠ 0) =>
    block_class_zero hℓx hℓy hx hy hxy (fun n => bit F n) (fun n => BaseCtx.bit_01 F n) H1 H2 r hr
  have hvy : ∀ r : ZMod ℓ, r.val < y := fun r =>
    lt_of_lt_of_le (ZMod.val_lt r) (Nat.le_of_dvd hy hℓy)
  have hvx : ∀ r : ZMod ℓ, r.val < x := fun r =>
    lt_of_lt_of_le (ZMod.val_lt r) (Nat.le_of_dvd hx hℓx)
  have hnr : ∀ n : ℕ, ¬ ℓ ∣ n → (n : ZMod ℓ) ≠ 0 := fun n hn h0 =>
    hn ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  have hA : ∀ n, 0 < n → n < y → ¬ ℓ ∣ n → bit F (x + n) = bit F n := by
    intro n _ hny hnl
    have h1 := (hclass (n : ZMod ℓ) (hnr n hnl)).1
    have h2 := H1 n (n : ZMod ℓ).val hny hnl (hvy _) (ZMod.natCast_zmod_val _).symm
    linarith
  have hB : ∀ n, 0 < n → n < x → ¬ ℓ ∣ n → bit F (y + n) = bit F n := by
    intro n _ hnx hnl
    have h1 := (hclass (n : ZMod ℓ) (hnr n hnl)).2
    have h2 := H2 n (n : ZMod ℓ).val hnx hnl (hvx _) (ZMod.natCast_zmod_val _).symm
    linarith
  have hcp := period_of_block hN hP0 hP.1 hPN hP.2.2.1 hℓx hℓy hx hy hPxy hxyN hPx hA hB
  have hle := hP.2.2.2 (Nat.gcd x P) (Nat.dvd_gcd hℓx hP.1)
    (dvd_trans (Nat.gcd_dvd_right x P) hP.2.1) hcp
  have hlt := gcd_lt_of_not_dvd hP0 hPx
  omega

/-- `lem:complementary-lengths`, induction step: if `𝒟(T,P)` holds, then `𝒟(P,Q)` holds for `Q` the
least period of the common word off `PℤN` among multiples of `P` dividing `p`.  The hypothesis `hQ`
presupposes that the word is `p`-periodic.  If both tests fail at `(x, y)`, a changed bit of the
word off `Pℤ` under the shift `x` lies in `Tℤ ∖ Pℤ` (`step_caseA`, applied to both orientations):
`𝒟(T,P)` at the two reflected positions gives a `T`-primitive `L`, and adjoining the part `u` gives
a `P`-primitive multiset with differing counts (`adjoin_step`).  Otherwise the shift fixes the word
on the block and `gcd(x, Q)` is a smaller compatible period (`period_of_block`). -/
theorem complementary_lengths_step {N : ℕ} (hN : 0 < N) {F H : Finset ℕ} {p ℓ : ℕ}
    {hp : p ∣ N} {B : ZMod p → ℤ}
    (hd : PrivateData N (cutInd N F) (cutInd N H) p ℓ hp B) {T P Q : ℕ} (hlT : ℓ ∣ T)
    (hTP : T ∣ P) (hPp : P ∣ p) (hper : CommonPeriodic N F T P)
    (hD : ComplementaryLengths F N T P) (hQ : IsLeastCommonPeriod N F p P Q) :
    ComplementaryLengths F N P Q := by
  intro x y hx hy hxy hPx hPy hQx hQxy hxyN
  by_contra hcon
  push Not at hcon
  obtain ⟨hc1, hc2⟩ := hcon
  have hQN : Q ∣ N := dvd_trans hQ.2.1 hp
  have hQ0 : 0 < Q := Nat.pos_of_dvd_of_pos hQN hN
  have hA : ∀ n, 0 < n → n < y → ¬ P ∣ n → bit F (x + n) = bit F n := by
    intro n hn0 hny hPn
    by_contra hne
    have hTn : T ∣ n := by
      by_contra hTn
      apply hne
      obtain ⟨k, hk⟩ := hPx
      have := mem_add_period_mul_iff hN hTP hper hTn k (by omega)
      exact bit_eq_iff.mpr (by rw [add_comm x n, hk]; exact this)
    obtain ⟨M, hM1, hM2, hM3⟩ := step_caseA hN hd hlT hTP hPp hQ.1 hQ.2.1 hper hQ.2.2.1 hD hx
      hPx hPy hQxy hxyN hn0 hny hTn hPn hne
    exact hM3 (hc1 M hM1 hM2)
  have hB : ∀ n, 0 < n → n < x → ¬ P ∣ n → bit F (y + n) = bit F n := by
    intro n hn0 hnx hPn
    by_contra hne
    have hTn : T ∣ n := by
      by_contra hTn
      apply hne
      obtain ⟨k, hk⟩ := hPy
      have := mem_add_period_mul_iff hN hTP hper hTn k (by omega)
      exact bit_eq_iff.mpr (by rw [add_comm y n, hk]; exact this)
    obtain ⟨M, hM1, hM2, hM3⟩ := step_caseA hN hd hlT hTP hPp hQ.1 hQ.2.1 hper hQ.2.2.1 hD hy
      hPy hPx (by rw [add_comm]; exact hQxy) (by omega) hn0 hnx hTn hPn hne
    exact hM3 (hc2 M hM1 hM2)
  have hcp := period_of_block hN hQ0 hQ.1 hQN hQ.2.2.1 hPx hPy hx hy hQxy hxyN hQx hA hB
  have hle := hQ.2.2.2 (Nat.gcd x Q) (Nat.dvd_gcd hPx hQ.1)
    (dvd_trans (Nat.gcd_dvd_right x Q) hQ.2.1) hcp
  have hlt := gcd_lt_of_not_dvd hQ0 hQx
  omega

end SkewRibbonAYB
