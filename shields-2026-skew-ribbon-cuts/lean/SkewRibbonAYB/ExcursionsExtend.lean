/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/ExcursionsExtend.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.ExcursionsLengths

/-!
# Extending the periodicity of the common word

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:excursions`
(`thm:common-inner`: given `𝒟(T,P)` with `P > T`, a switch `E` and a position `x ∈ Tℤ ∖ Pℤ`
satisfy `c_{E+x} = c_x`, and the common word is `p`-periodic off `Pℤ`).

`A_inv_nat` is the equality `c_{E+x} = c_x` from `lem:excursion-coefficient`, equality of the
inventories and `𝒟(T,P)`; `A_inv_zmod` is the cyclic form; `extend_periodic` is the Cayley-graph
step: translations by the switches generate the grid `pℤ`.  Sorry-free.
-/

namespace SkewRibbonAYB

open SkewRibbonCoarsenings Finset

/-- Equal unsigned inventories have equal order counts at every multiset of total `N`. -/
lemma orderCount_eq_of_G_eq {N : ℕ} (hN : 0 < N) {F H : Finset ℕ} (hF : IsCutSet N F)
    (hH : IsCutSet N H) (hG : G N F = G N H) {Q : Multiset ℕ} (hpos : ∀ a ∈ Q, 0 < a)
    (hsum : Q.sum = N) : orderCount F Q = orderCount H Q := by
  have h := (G_eq_iff_mult hN hF hH).mp hG ⟨Q, fun {i} hi => hpos i hi, hsum⟩
  rw [mult_eq_orderCount hN hF ⟨Q, fun {i} hi => hpos i hi, hsum⟩,
    mult_eq_orderCount hN hH ⟨Q, fun {i} hi => hpos i hi, hsum⟩] at h
  exact h

/-- A switch `E` and a position `x ∈ Tℤ ∖ Pℤ` with `x + E < N` satisfy `c_{E+x} = c_x`. -/
theorem A_inv_nat {N : ℕ} (hN : 0 < N) {F H : Finset ℕ} (hF : IsCutSet N F) (hH : IsCutSet N H)
    (hG : G N F = G N H) {p ℓ : ℕ} {hp : p ∣ N} {B : ZMod p → ℤ}
    (hd : PrivateData N (cutInd N F) (cutInd N H) p ℓ hp B)
    (hodd : IsOdd (contrA (cutInd N F) (cutInd N H)))
    {T P : ℕ} (hlT : ℓ ∣ T) (hTP : T ∣ P) (hPp : P ∣ p) (hper : CommonPeriodic N F T P)
    (hD : ComplementaryLengths F N T P) {E x : ℕ} (hE : 0 < E) (hEN : E < N)
    (hEs : contrA (cutInd N F) (cutInd N H) (E : ZMod N) ≠ 0)
    (hx : 0 < x) (hTx : T ∣ x) (hPx : ¬ P ∣ x) (hxE : x + E < N) :
    bit F (E + x) = bit F x := by
  have : NeZero N := ⟨hN.ne'⟩
  have hpE : p ∣ E := hd.dvd_of_contrA_natCast_ne hN hEN hEs
  have hPE : P ∣ E := dvd_trans hPp hpE
  have hTE : T ∣ E := dvd_trans hTP hPE
  have hPN : P ∣ N := dvd_trans hPp hp
  have hTN : T ∣ N := dvd_trans hTP hPN
  obtain ⟨y, hy⟩ : ∃ y, y = N - E - x := ⟨_, rfl⟩
  have hxy : E + x + y = N := by omega
  have hy0 : 0 < y := by omega
  have hTy : T ∣ y := by
    have h1 : T ∣ N - E := Nat.dvd_sub hTN hTE
    have h2 : T ∣ N - E - x := Nat.dvd_sub h1 hTx
    rw [hy]; exact h2
  have hPy : ¬ P ∣ y := not_dvd_complement hPN hPE hxy hPx
  have hℓx : ℓ ∣ x := dvd_trans hlT hTx
  have hℓy : ℓ ∣ y := dvd_trans hlT hTy
  have hpx : ¬ p ∣ x := fun h => hPx (dvd_trans hPp h)
  have hpy : ¬ p ∣ y := fun h => hPy (dvd_trans hPp h)
  have hxN : x < N := by omega
  have hyN : y < N := by omega
  have hrx := refl_bit hN hd hx hxN hℓx hpx
  have hry := refl_bit hN hd hy0 hyN hℓy hpy
  by_cases hxy' : x = y
  · have : E + x = N - x := by omega
    rw [this]; exact hrx.symm
  · rcases hD x y hx hy0 hxy' hTx hTy hPx
      (by
        have h1 : P ∣ E + x + y := hxy ▸ hPN
        have : E + x + y = E + (x + y) := by ring
        rw [this] at h1
        exact (Nat.dvd_add_right hPE).mp h1)
      (by omega) with ⟨M, hM1, hM2, hM3⟩ | ⟨M, hM1, hM2, hM3⟩
    · have hc := excursion_coefficient hN hF hH hd hodd hlT hTP hPp hper hE hEN hEs hxy hx hy0
        hTx hTy hPx hM1 hM2
      rw [orderCount_eq_of_G_eq hN hF hH hG (Q := M + {E, x}) (by
          intro a ha
          rcases Multiset.mem_add.mp ha with h | h
          · exact hM1.1 a h
          · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
            omega) (by
          simp only [Multiset.sum_add, Multiset.insert_eq_cons, Multiset.sum_cons,
            Multiset.sum_singleton, hM2]
          omega), sub_self] at hc
      have hne : ((shiftCount F x M : ℤ) - shiftCount F 0 M) ≠ 0 := by
        intro h; apply hM3; exact_mod_cast sub_eq_zero.mp h
      have h2 := (mul_eq_zero.mp hc.symm).resolve_right hne
      have h3 := (mul_eq_zero.mp h2).resolve_left hEs
      rw [sub_eq_zero, cutInd_natCast_eq_bit hN F (by omega),
        cutInd_natCast_eq_bit hN F hxN] at h3
      exact h3
    · have hxy2 : E + y + x = N := by omega
      have hc := excursion_coefficient hN hF hH hd hodd hlT hTP hPp hper hE hEN hEs hxy2 hy0 hx
        hTy hTx hPy hM1 hM2
      rw [orderCount_eq_of_G_eq hN hF hH hG (Q := M + {E, y}) (by
          intro a ha
          rcases Multiset.mem_add.mp ha with h | h
          · exact hM1.1 a h
          · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
            omega) (by
          simp only [Multiset.sum_add, Multiset.insert_eq_cons, Multiset.sum_cons,
            Multiset.sum_singleton, hM2]
          omega), sub_self] at hc
      have hne : ((shiftCount F y M : ℤ) - shiftCount F 0 M) ≠ 0 := by
        intro h; apply hM3; exact_mod_cast sub_eq_zero.mp h
      have h2 := (mul_eq_zero.mp hc.symm).resolve_right hne
      have h3 := (mul_eq_zero.mp h2).resolve_left hEs
      rw [sub_eq_zero, cutInd_natCast_eq_bit hN F (by omega),
        cutInd_natCast_eq_bit hN F hyN] at h3
      -- `c_{E+y} = c_y`; reflect both
      have e1 : N - x = E + y := by omega
      have e2 : N - y = E + x := by omega
      rw [e1] at hrx
      rw [e2] at hry
      rw [← hry, ← h3, ← hrx]

/-- Cyclic form of `A_inv_nat`: translating a position of `Tℤ ∖ Pℤ` by a switch keeps its bit. -/
theorem A_inv_zmod {N : ℕ} (hN : 0 < N) {F H : Finset ℕ} (hF : IsCutSet N F) (hH : IsCutSet N H)
    (hG : G N F = G N H) {p ℓ : ℕ} {hp : p ∣ N} {B : ZMod p → ℤ}
    (hd : PrivateData N (cutInd N F) (cutInd N H) p ℓ hp B)
    (hodd : IsOdd (contrA (cutInd N F) (cutInd N H)))
    {T P : ℕ} (hlT : ℓ ∣ T) (hTP : T ∣ P) (hPp : P ∣ p) (hper : CommonPeriodic N F T P)
    (hD : ComplementaryLengths F N T P) {E : ZMod N}
    (hEs : contrA (cutInd N F) (cutInd N H) E ≠ 0) {z : ZMod N} (hTz : T ∣ z.val)
    (hPz : ¬ P ∣ z.val) : cutInd N F (z + E) = cutInd N F z := by
  have : NeZero N := ⟨hN.ne'⟩
  have hpE : p ∣ E.val := hd.dvd_val_of_contrA_ne hN hEs
  have hPE : P ∣ E.val := dvd_trans hPp hpE
  have hTE : T ∣ E.val := dvd_trans hTP hPE
  have hE0 : E ≠ 0 := by
    rintro rfl
    exact hEs (by have h := hodd 0; rw [neg_zero] at h; linarith)
  have hev : 0 < E.val := Nat.pos_of_ne_zero (fun h => hE0 ((ZMod.val_eq_zero E).mp h))
  have heN : E.val < N := ZMod.val_lt E
  have hxv : 0 < z.val := Nat.pos_of_ne_zero (fun h => hPz (h ▸ dvd_zero P))
  have hxN : z.val < N := ZMod.val_lt z
  have hE' : ((E.val : ℕ) : ZMod N) = E := ZMod.natCast_zmod_val E
  have hPN : P ∣ N := dvd_trans hPp hp
  have hTN : T ∣ N := dvd_trans hTP hPN
  rw [cutInd_eq_bit, cutInd_eq_bit, ZMod.val_add]
  by_cases hlt : z.val + E.val < N
  · rw [Nat.mod_eq_of_lt hlt, add_comm]
    exact A_inv_nat hN hF hH hG hd hodd hlT hTP hPp hper hD hev heN (by rw [hE']; exact hEs) hxv
      hTz hPz (by omega)
  · have hge : N ≤ z.val + E.val := not_lt.mp hlt
    have hmod : (z.val + E.val) % N = z.val + E.val - N := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hE'' : contrA (cutInd N F) (cutInd N H) (((N - E.val : ℕ)) : ZMod N) ≠ 0 := by
      have hneg : (((N - E.val : ℕ)) : ZMod N) = -E := by
        rw [Nat.cast_sub heN.le, ZMod.natCast_self, zero_sub, hE']
      rw [hneg, hodd]
      intro h
      exact hEs (by simpa using h)
    have hTx' : T ∣ z.val + E.val - N := by
      have := Nat.dvd_sub (dvd_add hTz hTE) hTN
      exact this
    have hPx' : ¬ P ∣ z.val + E.val - N := by
      intro h
      apply hPz
      have h2 : P ∣ (z.val + E.val - N) + (N - E.val) := by
        exact dvd_add h (Nat.dvd_sub hPN hPE)
      have : (z.val + E.val - N) + (N - E.val) = z.val := by omega
      rwa [this] at h2
    have hx'pos : 0 < z.val + E.val - N := by
      rcases Nat.eq_zero_or_pos (z.val + E.val - N) with h0 | h0
      · exfalso
        apply hPz
        have : z.val = N - E.val := by omega
        rw [this]
        exact Nat.dvd_sub hPN hPE
      · exact h0
    have key := A_inv_nat hN hF hH hG hd hodd hlT hTP hPp hper hD (E := N - E.val)
      (x := z.val + E.val - N) (by omega) (by omega) hE'' hx'pos hTx' hPx' (by omega)
    have e : N - E.val + (z.val + E.val - N) = z.val := by omega
    rw [e] at key
    exact key.symm

/-- Translation by a multiple of `P` keeps the bits off the grid `Tℤ`. -/
theorem commonPeriodic_mul_zmod {N : ℕ} (hN : 0 < N) {F : Finset ℕ} {T P : ℕ} (hTN : T ∣ N)
    (hTP : T ∣ P) (hper : CommonPeriodic N F T P) (k : ℕ) {z : ZMod N} (hz : ¬ T ∣ z.val) :
    cutInd N F (z + ((P * k : ℕ) : ZMod N)) = cutInd N F z := by
  have : NeZero N := ⟨hN.ne'⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hnd : ¬ T ∣ (z + ((P * k : ℕ) : ZMod N)).val := by
      intro hd
      apply hz
      have hy : T ∣ (((P * k : ℕ) : ZMod N)).val := by
        rw [natCast_val_dvd_iff hTN]
        exact dvd_mul_of_dvd_left hTP k
      exact (grid_add_iff_left hTN hy).mp hd
    have e : z + ((P * (k + 1) : ℕ) : ZMod N) = (z + ((P * k : ℕ) : ZMod N)) + (P : ZMod N) := by
      push_cast; ring
    rw [e, hper _ hnd, ih]

/-- The common word off `Pℤ` is `p`-periodic: off `Tℤ` by the period `P`, and on `Tℤ ∖ Pℤ` because
translations by the switches (`A_inv_zmod`) generate the grid `pℤ`. -/
theorem extend_periodic {N : ℕ} (hN : 0 < N) {F H : Finset ℕ} (hF : IsCutSet N F)
    (hH : IsCutSet N H) (hG : G N F = G N H) {p ℓ : ℕ} {hp : p ∣ N} {B : ZMod p → ℤ}
    (hd : PrivateData N (cutInd N F) (cutInd N H) p ℓ hp B)
    (hodd : IsOdd (contrA (cutInd N F) (cutInd N H)))
    {T P : ℕ} (hlT : ℓ ∣ T) (hTP : T ∣ P) (hPp : P ∣ p) (hper : CommonPeriodic N F T P)
    (hD : ComplementaryLengths F N T P) : CommonPeriodic N F P p := by
  have : NeZero N := ⟨hN.ne'⟩
  have hPN : P ∣ N := dvd_trans hPp hp
  have hTN : T ∣ N := dvd_trans hTP hPN
  have hp0 : 0 < p := Nat.pos_of_dvd_of_pos hp hN
  have hpN' : p < N := by
    obtain ⟨m, hm⟩ := hp
    have h3 := hd.ratio
    rw [hm, Nat.mul_div_cancel_left m hp0] at h3
    rw [hm]
    nlinarith
  intro z hPz
  by_cases hTz : T ∣ z.val
  · set S : Set (ZMod N) := {x | contrA (cutInd N F) (cutInd N H) x ≠ 0} with hS
    have hpclos : ((p : ℕ) : ZMod N) ∈ AddSubgroup.closure S := by
      rw [hS, mem_closure_supp_iff, ZMod.val_natCast_of_lt hpN', ← hd.gcd_eq]
    have hTg : ∀ g : ZMod N, p ∣ g.val → T ∣ g.val := fun g h => dvd_trans (dvd_trans hTP hPp) h
    have hPg : ∀ g : ZMod N, p ∣ g.val → P ∣ g.val := fun g h => dvd_trans hPp h
    have key : ∀ g ∈ AddSubgroup.closure S, p ∣ g.val ∧ ∀ w : ZMod N, T ∣ w.val → ¬ P ∣ w.val →
        cutInd N F (w + g) = cutInd N F w := by
      intro g hg
      induction hg using AddSubgroup.closure_induction with
      | mem g hg =>
        exact ⟨hd.dvd_val_of_contrA_ne hN hg,
          fun w hTw hPw => A_inv_zmod hN hF hH hG hd hodd hlT hTP hPp hper hD hg hTw hPw⟩
      | zero => exact ⟨by simp, fun w _ _ => by simp⟩
      | add g h _ _ hg hh =>
        refine ⟨grid_add hp hg.1 hh.1, fun w hTw hPw => ?_⟩
        have hTw' : T ∣ (w + g).val := (grid_add_iff_left hTN (hTg g hg.1)).mpr hTw
        have hPw' : ¬ P ∣ (w + g).val := fun hd' =>
          hPw ((grid_add_iff_left hPN (hPg g hg.1)).mp hd')
        rw [← add_assoc, hh.2 (w + g) hTw' hPw', hg.2 w hTw hPw]
      | neg g _ hg =>
        refine ⟨(grid_neg hp g).mpr hg.1, fun w hTw hPw => ?_⟩
        have hTn : T ∣ (-g).val := (grid_neg hTN g).mpr (hTg g hg.1)
        have hPn : P ∣ (-g).val := (grid_neg hPN g).mpr (hPg g hg.1)
        have hTw' : T ∣ (w + -g).val := (grid_add_iff_left hTN hTn).mpr hTw
        have hPw' : ¬ P ∣ (w + -g).val := fun hd' => hPw ((grid_add_iff_left hPN hPn).mp hd')
        have := hg.2 (w + -g) hTw' hPw'
        rw [neg_add_cancel_right] at this
        exact this.symm
    exact (key _ hpclos).2 z hTz hPz
  · obtain ⟨k, hk⟩ := hPp
    have e : ((p : ℕ) : ZMod N) = ((P * k : ℕ) : ZMod N) := by rw [hk]
    rw [e]
    exact commonPeriodic_mul_zmod hN hTN hTP hper k hTz

end SkewRibbonAYB
