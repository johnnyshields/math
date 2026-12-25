/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.Shorten

/-!
# In a minimal counterexample every nonconstant full list descends

* `Counterexample.common_ends`: each slot starts and ends at a common bit on the two words, by the
  two cuts at the lag.
* `IsMinimal.full_descends`: a nonconstant full list of a minimal counterexample starts in one and
  ends in zero on both words.
-/

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
open SkewExistenceAyb.Induction PowerSeries Finset

variable {D E : Diagram}

/-- **Common end bits**: the first and last bit of a slot agree on the two words. -/
theorem Counterexample.common_ends {N p : ℕ} (h : Counterexample N D E p) {x : Label × ℕ}
    (hx : x.2 < p) :
    bit D x.1 x.2 = bit E x.1 x.2 ∧
      bit D x.1 (p * horizon (span D) p x.2 + x.2)
        = bit E x.1 (p * horizon (span D) p x.2 + x.2) := by
  have p0 : 0 < p := by have := h.one_lt; omega
  have M0 := h.blocks_pos
  have hD := h.left
  have hE := h.right
  have sE : span E = span D := h.spans
  obtain ⟨a, a0, am, hj, hu, hlt⟩ := exists_first_coeff_ratio hD hE h.coequal h.nonliteral
  have pa : p ≤ a := Nat.le_of_dvd a0 (h.divisor ▸ gridDivisor_dvd a0 am.le hj)
  have lag : IsLag hD hE a := ⟨am, hlt, hu⟩
  have words : ∀ {F G : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G),
      span F = span G → IsLag hF hG a → ∀ (l : Label) (k : ℕ), k < a → bit F l k = bit G l k := by
    intro F G hF hG s q l k hk
    obtain ⟨c1, c2⟩ := word_eq_of_lt_lag hF hG s q hk
    cases l <;> simp only [bit, SkewRestorationClock.Words.support, c1, c2]
  refine ⟨words hD hE sE.symm lag x.1 x.2 (by omega), ?_⟩
  set m := span D with hm
  set k := p * horizon m p x.2 + x.2 with hk
  have le : k ≤ m := (age_le_horizon p0 hx M0).1 le_rfl
  have close : m - k < p := by
    by_contra c
    have : p * (horizon m p x.2 + 1) + x.2 ≤ m := by rw [mul_add, mul_one]; omega
    have := (age_le_horizon p0 hx M0).2 this
    omega
  have rot := words (isConnectedSkew_rotate hD) (isConnectedSkew_rotate hE)
    (by rw [span_rotate, span_rotate, sE]) (IsLag.rotate hD hE h.coequal lag) x.1.swap (m - k)
    (by omega)
  rw [bit_rotate hD (by omega), bit_rotate hE (by omega), sE] at rot
  rw [show x.1.swap.swap = x.1 by cases x.1 <;> rfl, ← hm,
    show m - (m - k) = k by omega] at rot
  omega

/-- **Every nonconstant full list descends.** -/
theorem IsMinimal.full_descends {N p : ℕ} (h : IsMinimal N D E p) {x : Label × ℕ}
    (hx : x ∈ varying D E p) (xw : x.2 ≤ span D % p) :
    bit D x.1 x.2 = 1 ∧ bit E x.1 x.2 = 1 ∧
      bit D x.1 (p * (span D / p) + x.2) = 0 ∧ bit E x.1 (p * (span D / p) + x.2) = 0 := by
  classical
  have p0 : 0 < p := by have := h.one_lt; omega
  have M0 := h.blocks_pos
  set LF : List (Option (Label × ℕ)) :=
    ((varying D E p).filter fun y => y.2 ≤ span D % p).toList.map some with hLF
  set LS : List (Option (Label × ℕ)) :=
    ((varying D E p).filter fun y => span D % p < y.2).toList.map some with hLS
  have red : ∀ s : Finset (Label × ℕ), (s.toList.map some).reduceOption = s.toList := fun s => by
    simp [List.reduceOption, List.filterMap_map]
  have mem : ∀ (s : Finset (Label × ℕ)) y, some y ∈ s.toList.map some ↔ y ∈ s := fun s y => by
    simp
  obtain ⟨q, F, A, B, ce, dv, md, F0, Fq, newF, -, len, fi, se, LFlt, ends⟩ :=
    padded_counterexample h.toCounterexample LF LS
      (by rw [hLF, red]; exact nodup_toList _) (by rw [hLS, red]; exact nodup_toList _)
      (fun y => by rw [hLF, mem, mem_filter]) (fun y => by rw [hLS, mem, mem_filter])
  have hm : IsMinimal N A B q := h.padded ce dv len fi se
  have xLF : some x ∈ LF := by
    rw [hLF, mem, mem_filter]
    exact ⟨hx, xw⟩
  obtain ⟨i, hi, gi⟩ := List.getElem_of_mem xLF
  have gi' : LF[i]? = some (some x) := by rw [List.getElem?_eq_getElem hi, gi]
  obtain ⟨vP, data⟩ := newF i x gi'
  set s := 2 * p + 1 + i with hs
  have sF : s ≤ F - 1 := by omega
  have q0 : 0 < q := by omega
  have hA : horizon (span A) q s = span D / p := by
    unfold horizon
    rw [md, dv, ite_eq_left sF]
  have hD' : horizon (span D) p x.2 = span D / p := by
    unfold horizon
    rw [ite_eq_left xw]
  have at_ : ∀ t ≤ span D / p, bit A .Y (q * t + s) = bit D x.1 (p * t + x.2) ∧
      bit B .Y (q * t + s) = bit E x.1 (p * t + x.2) := by
    intro t ht
    have := congrFun (congrArg Prod.snd data) t
    simp only [slotData, hA, hD', ite_eq_left ht] at this
    exact Prod.mk.inj this
  have a0 := at_ 0 (Nat.zero_le _)
  have aM := at_ _ le_rfl
  simp only [mul_zero, zero_add] at a0
  have x2 : x.2 < p := (mem_varying.1 hx).1
  have common := h.toCounterexample.common_ends x2
  rw [hD'] at common
  have bin : ∀ k ≤ span D, bit D x.1 k = 0 ∨ bit D x.1 k = 1 := fun k hk =>
    bit_binary h.left x.1 hk
  have le : p * (span D / p) + x.2 ≤ span D := by
    have := Nat.div_add_mod (span D) p
    omega
  have nc : ¬SlotConstant A B q (.Y, s) := (mem_varying.1 vP).2
  have wA : span A % q = F - 1 := md
  have headOne : bit D x.1 x.2 = 1 := by
    refine (bin _ (by omega)).resolve_left fun c => ?_
    have e0 := ends 0 (Nat.zero_le _)
    have eM := ends _ (le_refl (span D / p))
    refine hm.no_shortening (P := (.Y, s)) (Q := (.X, 0))
      (fun c => Label.noConfusion (Prod.mk.inj c).1) (wA ▸ sF) (Nat.zero_le _) 0
      (a0.1.trans c) (a0.2.trans (common.1 ▸ c)) ?_ ?_ (fun c => absurd c zero_ne_one)
      (fun c => absurd c zero_ne_one) (Or.inl nc)
    · simp only [dv, add_zero, sub_zero]; exact eM.1
    · simp only [dv, add_zero, sub_zero]; exact eM.2.1
  have lastZero : bit D x.1 (p * (span D / p) + x.2) = 0 := by
    refine (bin _ le).resolve_right fun c => ?_
    have e0 := ends 0 (Nat.zero_le _)
    have eM := ends _ (le_refl (span D / p))
    simp only [mul_zero, zero_add] at e0
    refine hm.no_shortening (P := (.X, F - 1)) (Q := (.Y, s))
      (fun c => Label.noConfusion (Prod.mk.inj c).1) (wA ▸ le_refl _) (wA ▸ sF) 0
      e0.2.2.1 e0.2.2.2 ?_ ?_ (fun c => absurd c zero_ne_one)
      (fun c => absurd c zero_ne_one) (Or.inr nc)
    · simp only [dv, sub_zero]; exact aM.1.trans c
    · simp only [dv, sub_zero]; exact aM.2.trans (common.2 ▸ c)
  exact ⟨headOne, common.1 ▸ headOne, lastZero, common.2 ▸ lastZero⟩

end SkewExistenceAyb.Grids
