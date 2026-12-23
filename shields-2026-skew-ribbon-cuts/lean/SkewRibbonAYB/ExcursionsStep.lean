/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/ExcursionsStep.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.ExcursionsCore
import SkewRibbonAYB.ExcursionsCoefficient

/-!
# Adjoining a part to a primitive multiset

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:excursions`
(`lem:complementary-lengths`, induction step: adjoining the single part `u` to a `T`-primitive
multiset `L` with `D_L(u) ≠ D_L(0)` gives a multiset primitive modulo `P` whose shifted and
unshifted counts differ).

`adjoin_step` is stated for the cut set `F` alone: the sampled bits of every order of `L ⊎ {a}`
with `a` strictly inside are off `Tℤ`, hence unchanged by the shift `x ∈ Pℤ`; the orders with `a`
first and last contribute `bit(x+a) D_L(x+a)` and `D_L(x) bit(x+b)`.  Sorry-free.
-/

namespace SkewRibbonAYB

open SkewRibbonCoarsenings Finset

/-- Adjoining a part `a ∈ Tℤ` of total off `Pℤ` to a `T`-primitive multiset `L` of total `b` off
`Pℤ`, with `P ∣ a + b`, gives a `P`-primitive multiset. -/
lemma primitive_adjoin {T P a b : ℕ} {L : Multiset ℕ} (hTP : T ∣ P) (hL : PrimitiveMod T L)
    (hLb : L.sum = b) (ha0 : 0 < a) (hTa : T ∣ a) (hPa : ¬ P ∣ a) (hPb : ¬ P ∣ b)
    (hPab : P ∣ a + b) : PrimitiveMod P (a ::ₘ L) := by
  have haL : a ∉ L := fun h => hL.not_dvd_of_mem h hTa
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases Multiset.mem_cons.mp hz with rfl | hz
    · exact ha0
    · exact hL.1 z hz
  · have := hL.2.1
    rw [Multiset.card_cons]; omega
  · simp only [Multiset.sum_cons, hLb]; exact hPab
  · intro R hR h0 hne hdvd
    have hZ : ({a} : Multiset ℕ) + L = a ::ₘ L := by simp
    have hR' : R ≤ {a} + L := by rw [hZ]; exact hR
    have hZT : ∀ z ∈ ({a} : Multiset ℕ), T ∣ z := by
      intro z hz; rw [Multiset.mem_singleton] at hz; exact hz ▸ hTa
    have hZM : ∀ z ∈ ({a} : Multiset ℕ), z ∉ L := by
      intro z hz; rw [Multiset.mem_singleton] at hz; exact hz ▸ haL
    rcases prim_split hL hZT hZM hR' (dvd_trans hTP hdvd) with h | h
    · rcases Multiset.le_singleton.mp h with h1 | h1
      · exact h0 h1
      · rw [h1] at hdvd; simp only [Multiset.sum_singleton] at hdvd; exact hPa hdvd
    · obtain ⟨R', hR'e⟩ := Multiset.le_iff_exists_add.mp h
      have hR'le : R' ≤ {a} := by
        have : L + R' ≤ {a} + L := hR'e ▸ hR'
        rw [add_comm {a} L] at this
        exact le_of_add_le_add_left this
      rcases Multiset.le_singleton.mp hR'le with h1 | h1
      · rw [h1, add_zero] at hR'e
        rw [hR'e] at hdvd
        exact hPb (hLb ▸ hdvd)
      · exfalso
        apply hne
        rw [hR'e, h1, add_comm, Multiset.singleton_add]

/-- The count of `a ⊎ L` at the shift `w`, by the position of `a`: first, last, or inside. -/
lemma shiftCount_adjoin {F : Finset ℕ} {T a b : ℕ} {L : Multiset ℕ}
    (hL : PrimitiveMod T L) (hLb : L.sum = b) (hTa : T ∣ a) (w : ℕ) :
    (shiftCount F w (a ::ₘ L) : ℤ) =
      bit F (w + a) * (shiftCount F (w + a) L : ℤ) + (shiftCount F w L : ℤ) * bit F (w + b) +
        ∑ l ∈ (orders (a ::ₘ L)).filter (fun l => ¬ l.head? = some a ∧ ¬ l.getLast? = some a),
          indZ F w l := by
  have haL : a ∉ L := fun h => hL.not_dvd_of_mem h hTa
  have hL0 : L ≠ 0 := by
    intro h0
    have := hL.2.1
    rw [h0] at this
    simp at this
  rw [shiftCount_eq_sum, sum_orders_split haL hL0]
  have e1 : ∑ l ∈ orders L, indZ F w (a :: l) =
      bit F (w + a) * (shiftCount F (w + a) L : ℤ) := by
    rw [shiftCount_eq_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    have hne : l ≠ [] := by
      rintro rfl
      have := length_of_mem_orders hl
      have := hL.2.1
      simp at *
      omega
    exact indZ_cons hne
  have e2 : ∑ l ∈ orders L, indZ F w (l ++ [a]) =
      (shiftCount F w L : ℤ) * bit F (w + b) := by
    rw [shiftCount_eq_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l hl
    have hne : l ≠ [] := by
      rintro rfl
      have := length_of_mem_orders hl
      have := hL.2.1
      simp at *
      omega
    rw [indZ_append_singleton hne, sum_of_mem_orders hl, hLb]
  rw [e1, e2]

/-- `adjoin_step`: adjoining the part `a` to a `T`-primitive multiset `L` whose counts differ at
the shifts `a` and `0` gives a `P`-primitive multiset whose counts differ at the shifts `x` and
`0`, when the cut bits at `a` and `b = L.sum` change by opposite nonzero amounts under the shift
`x`. -/
theorem adjoin_step {N : ℕ} (hN : 0 < N) {F : Finset ℕ} {T P x a b : ℕ} {L : Multiset ℕ}
    (hTP : T ∣ P) (hPx : P ∣ x) (hper : CommonPeriodic N F T P)
    (hL : PrimitiveMod T L) (hLb : L.sum = b) (ha0 : 0 < a) (hTa : T ∣ a)
    (hPa : ¬ P ∣ a) (hPb : ¬ P ∣ b) (hPab : P ∣ a + b) (hxab : x + (a + b) ≤ N)
    (hchg : bit F (x + b) - bit F b = -(bit F (x + a) - bit F a))
    (hne : bit F (x + a) ≠ bit F a) (hD : shiftCount F a L ≠ shiftCount F 0 L) :
    PrimitiveMod P (a ::ₘ L) ∧ (a ::ₘ L).sum = a + b ∧
      shiftCount F x (a ::ₘ L) ≠ shiftCount F 0 (a ::ₘ L) := by
  have haL : a ∉ L := fun h => hL.not_dvd_of_mem h hTa
  refine ⟨primitive_adjoin hTP hL hLb ha0 hTa hPa hPb hPab, by simp [hLb], ?_⟩
  intro heq
  have hx : (shiftCount F x (a ::ₘ L) : ℤ) = shiftCount F 0 (a ::ₘ L) := by exact_mod_cast heq
  have hshift : ∀ n k, ¬ T ∣ n → n + P * k < N → (n + P * k ∈ F ↔ n ∈ F) :=
    fun n k hnT hlt => mem_add_period_mul_iff hN hTP hper hnT k hlt
  rw [shiftCount_adjoin (F := F) hL hLb hTa x,
    shiftCount_adjoin (F := F) hL hLb hTa 0] at hx
  -- the middle terms agree
  have hmid : ∑ l ∈ (orders (a ::ₘ L)).filter
      (fun l => ¬ l.head? = some a ∧ ¬ l.getLast? = some a), indZ F x l =
      ∑ l ∈ (orders (a ::ₘ L)).filter
      (fun l => ¬ l.head? = some a ∧ ¬ l.getLast? = some a), indZ F 0 l := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.mem_filter, mem_orders] at hl
    have hpo := prefOff_of_head_last_ne hL hTa haL hl.1 hl.2.1 hl.2.2
    have hpos : ∀ z ∈ l, 0 < z := by
      intro z hz
      have : z ∈ a ::ₘ L := by rw [← hl.1]; exact hz
      rcases Multiset.mem_cons.mp this with rfl | h
      · exact ha0
      · exact hL.1 z h
    have hsum : l.sum = a + b := by
      have := congrArg Multiset.sum hl.1
      rw [Multiset.sum_coe] at this
      rw [this]; simp [hLb]
    have := indZ_shift_of_period hPx hshift hpo hpos (w := 0) (dvd_zero T)
      (by rw [hsum]; omega)
    simpa using this
  have hLa : shiftCount F (x + a) L = shiftCount F a L := by
    have : (shiftCount F (a + x) L : ℤ) = shiftCount F a L := by
      rw [shiftCount_eq_sum, shiftCount_eq_sum]
      apply Finset.sum_congr rfl
      intro l hl
      exact indZ_shift_of_period hPx hshift (prefOff_of_mem_orders hL hl)
        (fun z hz => hL.1 z (mem_of_mem_orders hl hz)) hTa
        (by rw [sum_of_mem_orders hl, hLb]; omega)
    rw [add_comm x a]
    exact_mod_cast this
  have hL0 : shiftCount F x L = shiftCount F 0 L := by
    have : (shiftCount F (0 + x) L : ℤ) = shiftCount F 0 L := by
      rw [shiftCount_eq_sum, shiftCount_eq_sum]
      apply Finset.sum_congr rfl
      intro l hl
      exact indZ_shift_of_period hPx hshift (prefOff_of_mem_orders hL hl)
        (fun z hz => hL.1 z (mem_of_mem_orders hl hz)) (dvd_zero T)
        (by rw [sum_of_mem_orders hl, hLb]; omega)
    rw [zero_add] at this
    exact_mod_cast this
  rw [hmid, hLa, hL0] at hx
  simp only [zero_add] at hx
  have hΔ : (bit F (x + a) - bit F a) * ((shiftCount F a L : ℤ) - shiftCount F 0 L) = 0 := by
    linear_combination hx - (shiftCount F 0 L : ℤ) * hchg
  rcases mul_eq_zero.mp hΔ with h | h
  · exact hne (by linarith)
  · exact hD (by exact_mod_cast (sub_eq_zero.mp h))

/-- Reflection of the cut word on `ℓℤ ∖ pℤ`, in terms of cut bits. -/
lemma refl_bit {N : ℕ} (hN : 0 < N) {F H : Finset ℕ} {p ℓ : ℕ} {hp : p ∣ N} {B : ZMod p → ℤ}
    (hd : PrivateData N (cutInd N F) (cutInd N H) p ℓ hp B) {n : ℕ} (hn0 : 0 < n) (hnN : n < N)
    (hℓ : ℓ ∣ n) (hpn : ¬ p ∣ n) : bit F n = bit F (N - n) := by
  have : NeZero N := ⟨hN.ne'⟩
  have h := hd.refl_grid (n : ZMod N) (by rwa [ZMod.val_natCast_of_lt hnN])
    (by rwa [ZMod.val_natCast_of_lt hnN])
  rw [cutInd_natCast_eq_bit hN F hnN, cutInd_neg_natCast_eq_bit hN F hn0 hnN] at h
  exact h

/-- Induction step, one orientation: a changed bit at `u ∈ (0, y)` off `Pℤ` gives a `P`-primitive
multiset of total `y` with differing shifted counts. -/
theorem step_caseA {N : ℕ} (hN : 0 < N) {F H : Finset ℕ} {p ℓ : ℕ} {hp : p ∣ N}
    {B : ZMod p → ℤ} (hd : PrivateData N (cutInd N F) (cutInd N H) p ℓ hp B) {T P Q x y u : ℕ}
    (hlT : ℓ ∣ T) (hTP : T ∣ P) (hPp : P ∣ p) (hPQ : P ∣ Q) (hQp : Q ∣ p)
    (hper : CommonPeriodic N F T P) (hperQ : CommonPeriodic N F P Q)
    (hD : ComplementaryLengths F N T P) (hx : 0 < x) (hPx : P ∣ x) (hPy : P ∣ y)
    (hQxy : Q ∣ x + y) (hxyN : x + y ≤ N) (hu0 : 0 < u) (huy : u < y) (hTu : T ∣ u)
    (hPu : ¬ P ∣ u) (hchg : bit F (x + u) ≠ bit F u) :
    ∃ M : Multiset ℕ, PrimitiveMod P M ∧ M.sum = y ∧ shiftCount F x M ≠ shiftCount F 0 M := by
  have hQN : Q ∣ N := dvd_trans hQp hp
  obtain ⟨k, hk⟩ := Nat.dvd_sub hQN hQxy
  have hNk : N = x + y + Q * k := by omega
  have hTy : T ∣ y := dvd_trans hTP hPy
  have hTx : T ∣ x := dvd_trans hTP hPx
  have hPu' : ¬ P ∣ y - u := by
    intro hd'
    apply hPu
    have := Nat.dvd_sub hPy hd'
    rwa [Nat.sub_sub_self huy.le] at this
  have hTu' : T ∣ y - u := Nat.dvd_sub hTy hTu
  have hpn : ∀ n, ¬ P ∣ n → ¬ p ∣ n := fun n h h' => h (dvd_trans hPp h')
  have hℓu : ℓ ∣ u := dvd_trans hlT hTu
  have hℓxu : ℓ ∣ x + u := dvd_add (dvd_trans hlT hTx) hℓu
  have hPxu : ¬ P ∣ x + u := fun h => hPu ((Nat.dvd_add_right hPx).mp h)
  -- reflection and periodicity relations
  have ra : bit F (y - u) = bit F (x + u) := by
    have h1 : bit F (y - u + Q * k) = bit F (y - u) :=
      bit_eq_iff.mpr (mem_add_period_mul_iff hN hPQ hperQ hPu' k (by omega))
    have h2 : y - u + Q * k = N - (x + u) := by omega
    rw [h2] at h1
    rw [← h1]
    exact (refl_bit hN hd (by omega) (by omega) hℓxu (hpn _ hPxu)).symm
  have hPxu' : ¬ P ∣ x + (y - u) := fun h => hPu' ((Nat.dvd_add_right hPx).mp h)
  have rb : bit F (x + (y - u)) = bit F u := by
    have h1 : bit F (x + (y - u) + Q * k) = bit F (x + (y - u)) :=
      bit_eq_iff.mpr (mem_add_period_mul_iff hN hPQ hperQ hPxu' k (by omega))
    have h2 : x + (y - u) + Q * k = N - u := by omega
    rw [h2] at h1
    rw [← h1]
    exact (refl_bit hN hd hu0 (by omega) hℓu (hpn _ hPu)).symm
  have hne : u ≠ y - u := by
    intro h
    apply hchg
    have : bit F (x + (y - u)) = bit F (x + u) := by rw [← h]
    rw [← this, rb]
  have hsum : u + (y - u) = y := by omega
  rcases hD u (y - u) hu0 (by omega) hne hTu hTu' hPu (by rw [hsum]; exact hPy)
      (by rw [hsum]; omega) with ⟨M, hM1, hM2, hM3⟩ | ⟨M, hM1, hM2, hM3⟩
  · obtain ⟨h1, h2, h3⟩ := adjoin_step hN (x := x) (a := u) (b := y - u) hTP hPx hper hM1 hM2 hu0
      hTu hPu hPu' (by rw [hsum]; exact hPy) (by omega)
      (by rw [rb, ra]; ring) hchg hM3
    exact ⟨u ::ₘ M, h1, by rw [h2]; omega, h3⟩
  · obtain ⟨h1, h2, h3⟩ := adjoin_step hN (x := x) (a := y - u) (b := u) hTP hPx hper hM1 hM2
      (by omega) hTu' hPu' hPu (by rw [add_comm, hsum]; exact hPy) (by omega)
      (by rw [rb, ra]; ring) (by rw [rb, ra]; exact fun h => hchg h.symm) hM3
    exact ⟨(y - u) ::ₘ M, h1, by rw [h2]; omega, h3⟩

end SkewRibbonAYB
