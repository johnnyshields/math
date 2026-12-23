-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/EmptyParentWide.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/EmptyParentWide.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/EmptyParentWide.lean (dependency closure of the cell admission)
import SkewMarkedFactor.MarkedCharts
import SkewPeriodComparison.CornerData
import SkewCornerDescent.CyclicWindows
import SkewRibbonPeriod.Empty.SeamWords
import SkewRibbonPeriod.OuterIndependent
import SkewRibbonPeriod.Core.CoreFull
import SkewRibbonPeriod.Defs
import SkewGluing.FoldSupplied.Basics
import SkewGluing.SmallOverlap.Blocks
import SkewGluing.MinimalFibers.Key
import SkewRibbonPeriod.Aligned.CornerBridge

/-!
# Wide ordinary marks on an empty composition

In `lem:wide-ordinary`, the thin-tail comparison forces the ordinary bits off the join
residue to repeat. Positivity eliminates a partial run of ones on the remaining path.
This gives an actual empty divisor chart of the candidate inner unless it is a line,
and hence excludes the wide branch of `prop:empty-parent-entry` after literal landing.
-/

namespace SkewPeriodComparison.EmptyParentWide

open Finset SkewGluing SkewGluing.MarkedInner SkewGluing.SmallOverlap SkewRibbonPeriod

private theorem val_add_nat {n : ℕ} [NeZero n] (x : ZMod n) (p : ℕ) :
    (x + p).val = (x.val + p) % n := by
  calc
    _ = (((x.val + p : ℕ) : ZMod n)).val := by rw [Nat.cast_add, ZMod.natCast_zmod_val]
    _ = _ := ZMod.val_natCast _ _

private theorem mask_period {p q d : ℕ} [NeZero q] (hd : Nat.gcd p q = d)
    (A : ℕ → ℤ) (h : ∀ i, i < q → i % d ≠ 0 → A ((i + p) % q) ≤ A i) :
    Function.Periodic (fun x : ZMod q => if x.val % d = 0 then 0 else A x.val) (d : ZMod q) := by
  classical
  let f (x : ZMod q) := if x.val % d = 0 then 0 else A x.val
  have hdp : d ∣ p := hd ▸ Nat.gcd_dvd_left p q
  have hdq : d ∣ q := hd ▸ Nat.gcd_dvd_right p q
  have hstep (x : ZMod q) : f (x + p) ≤ f x := by
    have he : ((x + p : ZMod q).val) % d = x.val % d := by
      rw [val_add_nat, Nat.mod_mod_of_dvd _ hdq, Nat.add_mod,
        Nat.mod_eq_zero_of_dvd hdp, add_zero, Nat.mod_mod]
    by_cases hx : x.val % d = 0
    · simp [f, he, hx]
    · simp only [f, he, hx, ite_false]
      rw [val_add_nat]
      exact h x.val x.val_lt hx
  have hsum : ∑ x : ZMod q, f (x + p) = ∑ x : ZMod q, f x :=
    Equiv.sum_comp (Equiv.addRight (p : ZMod q)) f
  have hper : Function.Periodic f (p : ZMod q) := by
    intro x
    apply le_antisymm (hstep x)
    by_contra! hn
    exact (ne_of_lt (Finset.sum_lt_sum (fun y _ => hstep y)
      ⟨x, Finset.mem_univ _, hn⟩)) hsum
  simpa only [hd] using SkewCornerDescent.CyclicWindows.zmod_periodic_gcd f hper

private theorem bits_block {d b : ℕ} (hd : 0 < d) {A B : ℕ → ℤ}
    (h : BlockPeriodic d (b * d) A B) {j : ℕ} (hj : j < b) :
    heightWord A B (j * d + (d - 1)) =
      1 + ((j : ℤ) + 1) * (heightWord A B (d - 1) - 1) +
        ∑ i ∈ range j, (A ((i + 1) * d) - B ((i + 1) * d)) := by
  have hbound (k : ℕ) (hk : k < b) : k * d + (d - 1) ≤ b * d - 1 := by
    have he := Nat.mul_le_mul_right d (show k + 1 ≤ b by omega)
    rw [Nat.add_mul, one_mul] at he
    omega
  induction j with
  | zero => simp
  | succ j ih =>
      have he : (j + 1) * d = j * d + (d - 1) + 1 := by rw [Nat.add_mul, one_mul]; omega
      rw [h.heightWord_block (j := j + 1) (c := d - 1) (by omega) (hbound _ hj),
        he, heightWord_succ, ih (by omega), Finset.sum_range_succ, ← he]
      push_cast
      ring

private theorem initial_run {b : ℕ} (f : ℕ → ℤ)
    (hbit : ∀ i, i < b - 1 → f i = 0 ∨ f i = 1)
    (hstep : ∀ i, i + 1 < b - 1 → f (i + 1) ≤ f i) :
    ∃ u ≤ b - 1, ∀ i, i < b - 1 → f i = if i < u then 1 else 0 := by
  let g (i : ℕ) := if i < b - 1 then f i else 0
  have h0 : ∃ i, g i = 0 := ⟨b - 1, by simp [g]⟩
  let u := Nat.find h0
  have hu : g u = 0 := Nat.find_spec h0
  have hle : u ≤ b - 1 := Nat.find_min' h0 (by simp [g])
  have hanti : Antitone g := by
    apply antitone_nat_of_succ_le
    intro i
    by_cases hi : i + 1 < b - 1
    · simpa [g, hi, show i < b - 1 by omega] using hstep i hi
    · by_cases hi' : i < b - 1
      · rcases hbit i hi' with hz | ho
        · simp [g, hi, hi', hz]
        · simp [g, hi, hi', ho]
      · simp [g, hi, hi']
  refine ⟨u, hle, fun i hi => ?_⟩
  by_cases hui : i < u
  · have hn : g i ≠ 0 := fun hh => (Nat.not_le_of_lt hui) (Nat.find_min' h0 hh)
    have hn' : f i ≠ 0 := by simpa [g, hi] using hn
    simp only [hui, ite_true]
    exact (hbit i hi).resolve_left hn'
  · have hz := hanti (show u ≤ i by omega)
    have hi0 : f i ≤ 0 := by simpa [g, hi, hu] using hz
    simp only [hui, ite_false]
    rcases hbit i hi with he | he <;> omega

private theorem orbit_sum {b : ℕ} [NeZero b] (a : ℕ) (hcop : Nat.Coprime a b)
    (F : ℕ → ℤ) :
    ∑ i ∈ range b, F ((i * a) % b) = ∑ i ∈ range b, F i := by
  classical
  let u := ZMod.unitOfCoprime a hcop
  have he (i : Fin b) : ((ZMod.finEquiv b i) * (u : ZMod b)).val = (i.val * a) % b := by
    have hi : ZMod.finEquiv b i = (i.val : ZMod b) := by
      cases b with
      | zero => exact Fin.elim0 i
      | succ n => exact (Fin.cast_val_eq_self i).symm
    rw [hi, ZMod.coe_unitOfCoprime, ← Nat.cast_mul, ZMod.val_natCast]
  have he' (i : Fin b) : (ZMod.finEquiv b i).val = i.val := by
    cases b with
    | zero => exact Fin.elim0 i
    | succ n => rfl
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ i : Fin b, F (((ZMod.finEquiv b).toEquiv.trans (Units.mulRight u)) i).val :=
      Finset.sum_congr rfl fun i _ => congrArg F (he i).symm
    _ = ∑ x : ZMod b, F x.val :=
      Equiv.sum_comp ((ZMod.finEquiv b).toEquiv.trans (Units.mulRight u)) (fun x => F x.val)
    _ = ∑ i : Fin b, F (ZMod.finEquiv b i).val :=
      (Equiv.sum_comp (ZMod.finEquiv b).toEquiv (fun x => F x.val)).symm
    _ = _ := Finset.sum_congr rfl fun i _ => congrArg F (he' i)

private theorem sum_indicator {b u : ℕ} (hu : u ≤ b) (F : ℕ → ℤ) :
    ∑ i ∈ range b, (if i < u then F i else 0) = ∑ i ∈ range u, F i := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hu
  rw [Finset.sum_range_add]
  simp only [not_lt.mpr (Nat.le_add_right u _), ite_false, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)

private theorem orbit_nonzero {a b i : ℕ} (hcop : Nat.Coprime a b) (hi : 0 < i) (hib : i < b) :
    (i * a) % b ≠ 0 := by
  intro h
  exact (not_le_of_gt hib) (Nat.le_of_dvd hi (hcop.symm.dvd_of_dvd_mul_right
    (Nat.dvd_of_mod_eq_zero h)))

private theorem orbit_injective {a b i j : ℕ} [NeZero b] (hcop : Nat.Coprime a b)
    (hi : i < b) (hj : j < b) (h : (i * a) % b = (j * a) % b) : i = j := by
  have he := (ZMod.natCast_eq_natCast_iff' (i * a) (j * a) b).2 h
  push_cast at he
  have hu : (a : ZMod b) = (ZMod.unitOfCoprime a hcop : ZMod b) :=
    (ZMod.coe_unitOfCoprime a hcop).symm
  rw [hu] at he
  have ht := (Units.mulRight (ZMod.unitOfCoprime a hcop)).injective he
  exact (Nat.mod_eq_of_lt hi).symm.trans
    (((ZMod.natCast_eq_natCast_iff' i j b).1 ht).trans (Nat.mod_eq_of_lt hj))

private theorem orbit_reflect {a b i : ℕ} [NeZero b] (hcop : Nat.Coprime a b)
    (hi : 0 < i) (hib : i < b) : ((b - i) * a) % b = b - (i * a) % b := by
  have hz : (((b - i) * a : ℕ) : ZMod b) = -((i * a : ℕ) : ZMod b) := by
    push_cast [Nat.le_of_lt hib]
    simp
  have hv := congrArg ZMod.val hz
  rw [ZMod.neg_val, ZMod.val_natCast, ZMod.val_natCast] at hv
  have hn : ((i * a : ℕ) : ZMod b) ≠ 0 := by
    intro h
    have he := congrArg (ZMod.val (n := b)) h
    exact orbit_nonzero hcop hi hib
      (by simpa only [ZMod.val_natCast, ZMod.val_zero] using he)
  simpa only [ite_eq_right hn] using hv

private theorem run_count {b a u : ℕ} [NeZero b] (ha : 0 < a) (hab : a < b)
    (hc : Nat.Coprime a b) (hu : u < b - 1) :
    ∑ i ∈ range u, (if ((i + 1) * a) % b < a then (1 : ℤ) else 0) -
      ∑ i ∈ range u, (if b - a < ((i + 1) * a) % b then (1 : ℤ) else 0) =
        -(if b - a < (u * a) % b then 1 else 0) := by
  have hb : 0 < b := by omega
  have hlast : ((b - 1) * a) % b = b - a := by
    simpa [Nat.mod_eq_of_lt hab] using orbit_reflect hc (i := 1) (by omega) (by omega)
  have hne (i : ℕ) (hi : i < u) : (i * a) % b ≠ b - a := by
    intro h
    have := orbit_injective hc (show i < b by omega) (show b - 1 < b by omega) (h.trans hlast.symm)
    omega
  have hstep (i : ℕ) (hi : i < u) :
      (((i + 1) * a) % b < a) ↔ b - a < (i * a) % b := by
    have hmod := Nat.mod_lt (i * a) hb
    have hne' := hne i hi
    rw [Nat.add_mul, one_mul, ← Nat.mod_add_mod, Nat.add_mod_eq_sub,
      Nat.mod_eq_of_lt hmod, Nat.mod_eq_of_lt hab]
    split_ifs <;> omega
  have he : (∑ i ∈ range u, (if ((i + 1) * a) % b < a then (1 : ℤ) else 0)) =
      ∑ i ∈ range u, (if b - a < (i * a) % b then (1 : ℤ) else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [hstep i (Finset.mem_range.mp hi)]
  rw [he]
  let f (i : ℕ) : ℤ := if b - a < (i * a) % b then 1 else 0
  change (∑ i ∈ range u, f i) - (∑ i ∈ range u, f (i + 1)) = -f u
  have hf : f 0 = 0 := by simp [f]
  have he' := (Finset.sum_range_succ f u).symm.trans (Finset.sum_range_succ' f u)
  omega

private theorem seam_sum {a b k : ℕ} [NeZero b] (hc : Nat.Coprime a b) (hk : k < b)
    (F : ℕ → ℤ) :
    ∑ i ∈ range k, F (i + 1) =
      ∑ i ∈ range (b - 1), (if ((i + 1) * a) % b ≤ k then F (((i + 1) * a) % b) else 0) := by
  let G (i : ℕ) : ℤ := if 0 < i ∧ i ≤ k then F i else 0
  have hb : b - 1 + 1 = b := by omega
  have he := orbit_sum a hc G
  have hsplit (f : ℕ → ℤ) :
      ∑ i ∈ range b, f i = (∑ i ∈ range (b - 1), f (i + 1)) + f 0 :=
    (congrArg (fun n => ∑ i ∈ range n, f i) hb.symm).trans (Finset.sum_range_succ' f _)
  rw [hsplit (fun i => G ((i * a) % b)), hsplit G] at he
  simp only [zero_mul, Nat.zero_mod, G, lt_irrefl, false_and, ite_false, add_zero] at he
  rw [show (∑ i ∈ range (b - 1), (if 0 < i + 1 ∧ i + 1 ≤ k then F (i + 1) else 0)) =
      ∑ i ∈ range k, F (i + 1) from by
    rw [← sum_indicator (show k ≤ b - 1 by omega)]
    apply Finset.sum_congr rfl
    intro i _
    have hcond : (0 < i + 1 ∧ i + 1 ≤ k) ↔ i < k := by omega
    simp only [hcond]] at he
  refine he.symm.trans (Finset.sum_congr rfl ?_)
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hpos := Nat.pos_of_ne_zero (orbit_nonzero hc (i := i + 1) (by omega) (by omega))
  simp only [hpos, true_and]

private theorem seam_ones {a b k u : ℕ} [NeZero b] (hc : Nat.Coprime a b) (hk : k < b)
    (hu : u ≤ b - 1) {F : ℕ → ℤ}
    (hF : ∀ i, i < b - 1 → F (((i + 1) * a) % b) = if i < u then 1 else 0) :
    ∑ i ∈ range k, F (i + 1) =
      ∑ i ∈ range u, (if ((i + 1) * a) % b ≤ k then (1 : ℤ) else 0) := by
  rw [seam_sum hc hk, ← sum_indicator hu]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hF i (Finset.mem_range.mp hi)]
  split_ifs <;> rfl

private theorem seam_final_ones {a b k v : ℕ} [NeZero b] (hc : Nat.Coprime a b) (hk : k < b)
    {F : ℕ → ℤ}
    (hF : ∀ i, i < b - 1 → F (((i + 1) * a) % b) = if i < v then 0 else 1) :
    ∑ i ∈ range k, F (i + 1) =
      ∑ i ∈ range (b - 1 - v), (if b - ((i + 1) * a) % b ≤ k then (1 : ℤ) else 0) := by
  rw [seam_sum hc hk, ← Finset.sum_range_reflect,
    ← sum_indicator (b := b - 1) (Nat.sub_le _ _)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hidx : b - 1 - 1 - i < b - 1 := by omega
  rw [hF _ hidx, show b - 1 - 1 - i + 1 = b - (i + 1) by omega,
    orbit_reflect hc (i := i + 1) (by omega) (by omega)]
  split_ifs <;> first | rfl | omega

private theorem seam_words {a b d : ℕ} (hd : 0 < d) (ha : 0 < a) (hab : a < b)
    (hc : Nat.Coprime a b) {A B : ℕ → ℤ} (hbits : IsBitData (b * d) A B)
    (hper : BlockPeriodic d (b * d) A B)
    (hstep : ∀ i, i + 1 < b - 1 →
      A (((i + 2) * a) % b * d) ≤ A (((i + 1) * a) % b * d) ∧
      B (((i + 1) * a) % b * d) ≤ B (((i + 2) * a) % b * d))
    (hsingle : ∀ i, i + 1 < b - 1 → ((i + 1) * a) % b < b - a →
      A (((i + 1) * a) % b * d) = A (((i + 2) * a) % b * d)) :
    heightWord A B (d - 1) = 1 ∧
      ∃ e : ℤ, (e = 0 ∨ e = 1) ∧ ∀ j, 1 ≤ j → j < b → A (j * d) = e ∧ B (j * d) = e := by
  classical
  have hb : 0 < b := by omega
  let : NeZero b := ⟨hb.ne'⟩
  let r (i : ℕ) := ((i + 1) * a) % b
  let f (i : ℕ) := A (i * d)
  let g (i : ℕ) := B (i * d)
  have hvalid (i : ℕ) (hi : i < b - 1) :
      (f (r i) = 0 ∨ f (r i) = 1) ∧ (g (r i) = 0 ∨ g (r i) = 1) := by
    have hr : 0 < r i := Nat.pos_of_ne_zero (orbit_nonzero hc (i := i + 1) (by omega) (by omega))
    exact hbits.2.1 _ (Nat.mul_pos hr hd) (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hb) hd)
  obtain ⟨u, hu, hA⟩ := initial_run (b := b) (fun i => f (r i))
    (fun i hi => (hvalid i hi).1) (fun i hi => (hstep i hi).1)
  obtain ⟨v, hv, hv'⟩ := initial_run (b := b) (fun i => 1 - g (r i))
    (fun i hi => by rcases (hvalid i hi).2 with h | h <;> simp [h])
    (fun i hi => sub_le_sub_left (hstep i hi).2 1)
  have hB (i : ℕ) (hi : i < b - 1) : g (r i) = if i < v then 0 else 1 := by
    have he := hv' i hi
    split_ifs at he ⊢ <;> omega
  have countA (k : ℕ) (hk : k < b) : ∑ i ∈ range k, f (i + 1) =
      ∑ i ∈ range u, (if r i ≤ k then (1 : ℤ) else 0) := seam_ones hc hk hu hA
  have countB (k : ℕ) (hk : k < b) : ∑ i ∈ range k, g (i + 1) =
      ∑ i ∈ range (b - 1 - v), (if b - r i ≤ k then (1 : ℤ) else 0) :=
    seam_final_ones hc hk hB
  have htotA : ∑ i ∈ range (b - 1), f (i + 1) = (u : ℤ) := by
    rw [countA _ (by omega)]
    simp only [show ∀ i, r i ≤ b - 1 from fun i => Nat.le_pred_of_lt (Nat.mod_lt _ hb),
      ite_true, sum_const, card_range, nsmul_one]
  have htotB : ∑ i ∈ range (b - 1), g (i + 1) = ((b - 1 - v : ℕ) : ℤ) := by
    rw [countB _ (by omega)]
    calc
      _ = ∑ _ ∈ range (b - 1 - v), (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hr : 0 < r i := Nat.pos_of_ne_zero
          (orbit_nonzero hc (i := i + 1) (by omega) (by omega))
        rw [ite_eq_left (by omega)]
      _ = _ := by simp
  have ht := bits_block hd hper (j := b - 1) (by omega)
  have hidx : (b - 1) * d + (d - 1) = b * d - 1 := by
    have he : (b - 1 + 1) * d = b * d := by congr 1; omega
    rw [Nat.add_mul, one_mul] at he
    omega
  rw [hidx, hbits.2.2.2, Finset.sum_sub_distrib, htotA, htotB] at ht
  have hbc : ((b - 1 : ℕ) : ℤ) + 1 = (b : ℤ) := by omega
  rw [hbc] at ht
  have hzero : heightWord A B (d - 1) = 1 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hm := mul_le_mul_of_nonneg_left
        (show heightWord A B (d - 1) - 1 ≤ -1 by omega) (show (0 : ℤ) ≤ b by positivity)
      omega
    · have hm := mul_le_mul_of_nonneg_left
        (show (1 : ℤ) ≤ heightWord A B (d - 1) - 1 by omega)
        (show (0 : ℤ) ≤ b by positivity)
      omega
  rw [hzero, sub_self, mul_zero, add_zero] at ht
  have huv : u = b - 1 - v := by omega
  have hrun : u = 0 ∨ u = b - 1 := by
    by_contra! hn
    have hu' : u < b - 1 := lt_of_le_of_ne hu hn.2
    have hbefore : a * d - 1 < b * d := by
      have := Nat.mul_lt_mul_of_pos_right hab hd
      omega
    have hAE := bits_block hd hper (j := a - 1) (by omega)
    have he : (a - 1) * d + (d - 1) = a * d - 1 := by
      have he' : (a - 1 + 1) * d = a * d := by congr 1; omega
      rw [Nat.add_mul, one_mul] at he'
      omega
    rw [he, hzero, sub_self, mul_zero, add_zero, Finset.sum_sub_distrib, countA _ (by omega),
      countB _ (by omega), ← huv] at hAE
    have hcnt := run_count ha hab hc hu'
    have hsA : (∑ i ∈ range u, (if r i ≤ a - 1 then (1 : ℤ) else 0)) =
        ∑ i ∈ range u, (if r i < a then (1 : ℤ) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      have hcond : r i ≤ a - 1 ↔ r i < a := by omega
      simp only [hcond]
    have hsB : (∑ i ∈ range u, (if b - r i ≤ a - 1 then (1 : ℤ) else 0)) =
        ∑ i ∈ range u, (if b - a < r i then (1 : ℤ) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      have hr : r i < b := Nat.mod_lt _ hb
      have hcond : b - r i ≤ a - 1 ↔ b - a < r i := by omega
      simp only [hcond]
    rw [hsA, hsB, show
      (∑ i ∈ range u, (if r i < a then (1 : ℤ) else 0)) -
          ∑ i ∈ range u, (if b - a < r i then (1 : ℤ) else 0) =
        -(if b - a < (u * a) % b then 1 else 0) from hcnt] at hAE
    have hpos := hbits.2.2.1 _ hbefore
    have ht' : (u * a) % b ≤ b - a := by
      by_contra! hh
      rw [ite_eq_left hh] at hAE
      omega
    have href : ((b - 1) * a) % b = b - a := by
      simpa [Nat.mod_eq_of_lt hab] using orbit_reflect hc (i := 1) (by omega) (by omega)
    have hlt : (u * a) % b < b - a := by
      apply lt_of_le_of_ne ht'
      intro h
      exact hn.2 (orbit_injective hc (by omega) (by omega) (h.trans href.symm))
    have hno := hsingle (u - 1) (by omega) (by rwa [show u - 1 + 1 = u by omega])
    have h1 := hA (u - 1) (by omega)
    have h2 := hA u hu'
    rw [ite_eq_left (by omega)] at h1
    rw [ite_eq_right (lt_irrefl _)] at h2
    change f (r (u - 1)) = f (r (u - 1 + 1)) at hno
    rw [show u - 1 + 1 = u by omega, h1, h2] at hno
    omega
  have hre (j : ℕ) (hj : 1 ≤ j) (hjb : j < b) : ∃ i < b - 1, r i = j := by
    let z := (Units.mulRight (ZMod.unitOfCoprime a hc)).symm (j : ZMod b)
    have he : z * (a : ZMod b) = (j : ZMod b) := by
      rw [← ZMod.coe_unitOfCoprime a hc]
      exact (Units.mulRight (ZMod.unitOfCoprime a hc)).apply_symm_apply _
    have hz : z.val < b := z.val_lt
    have hr : (z.val * a) % b = j := by
      rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, he, ZMod.val_natCast_of_lt hjb]
    have hz0 : 0 < z.val := by
      by_contra! hn'
      rw [show z.val = 0 by omega, zero_mul, Nat.zero_mod] at hr
      omega
    exact ⟨z.val - 1, by omega, by simpa [r, show z.val - 1 + 1 = z.val by omega] using hr⟩
  refine ⟨hzero, ?_⟩
  rcases hrun with h | h
  · have hv' : v = b - 1 := by omega
    refine ⟨0, Or.inl rfl, fun j hj hjb => ?_⟩
    obtain ⟨i, hi, hij⟩ := hre j hj hjb
    rw [← hij]
    exact ⟨by simpa [h] using hA i hi, by simpa [hv', hi] using hB i hi⟩
  · have hv' : v = 0 := by omega
    refine ⟨1, Or.inr rfl, fun j hj hjb => ?_⟩
    obtain ⟨i, hi, hij⟩ := hre j hj hjb
    rw [← hij]
    exact ⟨by simpa [h, hi] using hA i hi, by simpa [hv'] using hB i hi⟩

private theorem thin_comparison {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (ho : ω.IsOrdinary) :
    (∀ i : ℕ, 1 ≤ i → i < ω.width →
      wordA ω.E (i + ω.period.toNat : ℕ) ≤ wordA ω.E i ∧
        wordB ω.E i ≤ wordB ω.E (i + ω.period.toNat : ℕ)) ∧
    (∀ i j : ℕ, 1 ≤ i → i < ω.width → 1 ≤ j → j < ω.width →
      wordA ω.E (i + ω.period.toNat : ℕ) < wordA ω.E i →
      wordA ω.E (j + ω.period.toNat : ℕ) < wordA ω.E j → i = j) := by
  obtain ⟨s, t, hph⟩ := h.exists_phases
  have hd (i : ℕ) :
      wordA ω.E i - wordA ω.E (i + ω.period.toNat : ℕ) =
          ω.dLo i - ω.dLo ((i : ℤ) - 1) ∧
        wordB ω.E i - wordB ω.E (i + ω.period.toNat : ℕ) =
          ω.dHi i - ω.dHi ((i : ℤ) - 1) := by
    simp only [Nat.cast_add, h.1.period_toNat_cast, wordA, wordB, bitA, bitB, dLo, dHi, lo, hi]
    have he : minContent ω.E + ((i : ℤ) - 1) = minContent ω.E + i - 1 := by ring
    have he' : minContent ω.E + ((i : ℤ) - 1 + ω.period) =
        minContent ω.E + (i + ω.period) - 1 := by ring
    simp only [he, he']
    constructor <;> ring
  have hoff (i : ℕ) (hi : 1 ≤ i) (hw : i < ω.width) :
      ∃ k l : ℤ, (∀ j : ℕ, 1 ≤ j → j < ω.width →
        wordA ω.E j - wordA ω.E (j + ω.period.toNat : ℕ) = if (j : ℤ) = k then 1 else 0) ∧
        wordB ω.E i - wordB ω.E (i + ω.period.toNat : ℕ) = (if (i : ℤ) = l then -1 else 0) := by
    have offsets (j : ℤ) (hj : 0 ≤ j) (hjw : j ≤ ω.widthZ - 1) :=
      ord_offsets h ho hph hj hjw
    have low {x k y l r : ℤ}
        (hy : (x < k → y = l) ∧ (k ≤ x → y = r)) :
        y = if x < k then l else r := by
      split_ifs with hx
      · exact hy.1 hx
      · exact hy.2 (by omega)
    have high {x k y l r : ℤ}
        (hy : (k ≤ x → y = l) ∧ (x < k → y = r)) :
        y = if k ≤ x then l else r := by
      split_ifs with hx
      · exact hy.1 hx
      · exact hy.2 (by omega)
    rcases ordT_cases ho with ho0 | ho1
    · refine ⟨t, s, ?_, ?_⟩
      · intro j hj hjw
        rw [(hd j).1]
        have hm := (offsets j (by omega) (by unfold widthZ; omega)).1 ho0
        have hn := (offsets ((j : ℤ) - 1) (by omega) (by unfold widthZ; omega)).1 ho0
        rw [low ⟨hm.1, hm.2.1⟩, low ⟨hn.1, hn.2.1⟩]
        split_ifs <;> omega
      · rw [(hd i).2]
        have hm := (offsets i (by omega) (by unfold widthZ; omega)).1 ho0
        have hn := (offsets ((i : ℤ) - 1) (by omega) (by unfold widthZ; omega)).1 ho0
        rw [high hm.2.2, high hn.2.2]
        split_ifs <;> omega
    · refine ⟨s, t, ?_, ?_⟩
      · intro j hj hjw
        rw [(hd j).1]
        have hm := (offsets j (by omega) (by unfold widthZ; omega)).2 ho1
        have hn := (offsets ((j : ℤ) - 1) (by omega) (by unfold widthZ; omega)).2 ho1
        rw [high hm.2.2, high hn.2.2]
        split_ifs <;> omega
      · rw [(hd i).2]
        have hm := (offsets i (by omega) (by unfold widthZ; omega)).2 ho1
        have hn := (offsets ((i : ℤ) - 1) (by omega) (by unfold widthZ; omega)).2 ho1
        rw [low ⟨hm.1, hm.2.1⟩, low ⟨hn.1, hn.2.1⟩]
        split_ifs <;> omega
  constructor
  · intro i hi hw
    obtain ⟨k, l, hA, hB⟩ := hoff i hi hw
    have ha := hA i hi hw
    split_ifs at ha hB <;> omega
  · intro i j hi hw hj hw' hs ht
    obtain ⟨k, _, hA, -⟩ := hoff i hi hw
    have ha := hA i hi hw
    have hb := hA j hj hw'
    split_ifs at ha hb <;> omega

private theorem periodic_off_seams {p q d : ℕ} (hq : 0 < q) (hd : Nat.gcd p q = d)
    {A B : ℕ → ℤ}
    (h : ∀ x, 1 ≤ x → x < q → x % q ≠ 0 → (x + p) % q ≠ 0 →
      A ((x + p) % q) ≤ A (x % q) ∧ B (x % q) ≤ B ((x + p) % q)) :
    BlockPeriodic d q A B := by
  let : NeZero q := ⟨hq.ne'⟩
  have hdp : d ∣ p := hd ▸ Nat.gcd_dvd_left p q
  have hdq : d ∣ q := hd ▸ Nat.gcd_dvd_right p q
  have hstep (x : ℕ) (hx : x < q) (hr : x % d ≠ 0) :
      A ((x + p) % q) ≤ A x ∧ -(B ((x + p) % q)) ≤ -(B x) := by
    have hx0 : x ≠ 0 := fun e => by simp [e] at hr
    have hm : (x + p) % q % d = x % d := by
      rw [Nat.mod_mod_of_dvd _ hdq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdp, add_zero, Nat.mod_mod]
    have hn : (x + p) % q ≠ 0 := fun e => hr (by simpa only [e, Nat.zero_mod] using hm.symm)
    have he := h x (Nat.pos_of_ne_zero hx0) hx (by rwa [Nat.mod_eq_of_lt hx]) hn
    rw [Nat.mod_eq_of_lt hx] at he
    exact ⟨he.1, neg_le_neg he.2⟩
  have hA := mask_period hd A (fun x hx hr => (hstep x hx hr).1)
  have hB := mask_period hd (fun x => -B x) (fun x hx hr => (hstep x hx hr).2)
  intro i hi hm hr
  have hlt : i + d < q := by omega
  have hlt' : i < q := by omega
  have hmd : (i + d) % d = i % d := by simp
  have heA := hA (i : ZMod q)
  have heB := hB (i : ZMod q)
  simp only [← Nat.cast_add, ZMod.val_natCast_of_lt hlt, ZMod.val_natCast_of_lt hlt', hmd,
    ite_eq_right hr] at heA heB
  exact ⟨heA.symm, neg_injective heB.symm⟩

private theorem first_band {U : Diagram} (hU : IsConnectedSkew U) {d : ℕ}
    (hd : d ≤ span U) :
    fromBits d (fun k : ℕ => wordA U k) (fun k : ℕ => wordB U k) =
      (normalize U).filter fun x => 0 ≤ content x ∧ content x < (d : ℤ) := by
  rw [normalize_eq_fromBits hU]
  ext ⟨i, j⟩
  rw [Finset.mem_filter, mem_fromBits', mem_fromBits']
  constructor
  · rintro ⟨k, hk, rfl, h1, h2⟩
    refine ⟨⟨k, hk.trans_le hd, rfl, h1, h2⟩, ?_⟩
    simp only [content]
    omega
  · rintro ⟨⟨k, hk, rfl, h1, h2⟩, _, ht⟩
    refine ⟨k, ?_, rfl, h1, h2⟩
    simp only [content] at ht
    omega

private theorem line_of_constant_bits {b : ℕ} {e : ℤ} (he : e = 0 ∨ e = 1) :
    IsRowDiagram (FoldSupplied.lineOuter b e) ∨ IsColumnDiagram (FoldSupplied.lineOuter b e) := by
  rcases he with rfl | rfl
  · left
    refine ⟨0, ?_⟩
    rintro ⟨i, j⟩ h
    obtain ⟨k, hk, hj, h1, h2⟩ := mem_fromBits'.mp h
    simp [bitsLo] at h1 h2
    omega
  · right
    refine ⟨0, ?_⟩
    rintro ⟨i, j⟩ h
    obtain ⟨k, hk, hj, h1, h2⟩ := mem_fromBits'.mp h
    simp [bitsLo] at h1 h2
    omega

private theorem repeated_first_band {U : Diagram} (hU : IsConnectedSkew U)
    {d b : ℕ} (hd : 0 < d) (hb : 0 < b) (hq : span U = b * d)
    (hper : BlockPeriodic d (span U) (fun k : ℕ => wordA U k) (fun k : ℕ => wordB U k))
    (htop : heightWord (fun k : ℕ => wordA U k) (fun k : ℕ => wordB U k) (d - 1) = 1)
    {e : ℤ} (he : e = 0 ∨ e = 1)
    (hjoin : ∀ j, 1 ≤ j → j < b → wordA U (j * d : ℕ) = e ∧ wordB U (j * d : ℕ) = e) :
    let I := fromBits d (fun k : ℕ => wordA U k) (fun k : ℕ => wordB U k)
    let O := FoldSupplied.lineOuter b e
    IsConnectedSkew I ∧ span I = d ∧ IsConnectedSkew O ∧ span O = b ∧
      ∃ v, U = translate v ((emptyMarkH I).compose O) := by
  let A (k : ℕ) := wordA U k
  let B (k : ℕ) := wordB U k
  let I := fromBits d A B
  let O := FoldSupplied.lineOuter b e
  have hdq : d ≤ span U := by
    rw [hq]
    exact Nat.le_mul_of_pos_left _ hb
  have hbU : IsBitData (span U) A B := isBitData_of_isConnectedSkew hU
  have hbI : IsBitData d A B := ⟨hd, fun k h1 h2 => hbU.2.1 k h1 (h2.trans_le hdq),
    fun k hk => hbU.2.2.1 k (hk.trans_le hdq), htop⟩
  have hbO := FoldSupplied.isBitData_line hb he
  have hI := isConnectedSkew_fromBits hbI
  have hO : IsConnectedSkew O := isConnectedSkew_fromBits hbO
  have hIsp := span_fromBits hbI
  have hOsp : span O = b := span_fromBits hbO
  let η := emptyMarkH I
  have hη : η.IsLegalEmpty := ⟨emptyMarkH_isLegal hI, rfl⟩
  have hp : η.period.toNat = d := by
    rw [← hη.span_eq]
    exact hIsp
  have hspan : span (η.compose O) = span U := by
    rw [span_compose_empty hη hO, hOsp, hp, hq]
  have hwords (i : ℕ) (hi : 1 ≤ i) (hi' : i < span (η.compose O)) :
      wordA (η.compose O) i = wordA U i ∧ wordB (η.compose O) i = wordB U i := by
    have hiU := hspan ▸ hi'
    have hdivide := Nat.div_add_mod' i d
    have hj : i / d < b := by
      by_contra! hj
      have := Nat.mul_le_mul_right d hj
      omega
    by_cases hmod : i % d = 0
    · have hi0 : i / d * d = i := by omega
      have hj0 : 1 ≤ i / d := Nat.pos_of_ne_zero fun hn => by
        rw [hn, zero_mul] at hi0
        omega
      have hC := word_compose_empty_join hη hO hj0 (hOsp.symm ▸ hj)
      rw [hp, hi0] at hC
      have hUjoin := hjoin (i / d) hj0 hj
      rw [hi0] at hUjoin
      exact ⟨hC.1.trans ((bitA_fromBits hbO hj0 hj).trans hUjoin.1.symm),
        hC.2.trans ((bitB_fromBits hbO hj0 hj).trans hUjoin.2.symm)⟩
    · have hmod1 := Nat.pos_of_ne_zero hmod
      have hmod2 := Nat.mod_lt i hd
      have hUper := hper.eq_of_lt hmod1 hmod2 (j := i / d)
        (by rw [hdivide]; omega)
      rw [hdivide] at hUper
      have hCA := wordA_compose_empty_off hη hO hi hi' (by rwa [hp])
      have hCB := wordB_compose_empty_off hη hO hi hi' (by rwa [hp])
      rw [hp] at hCA hCB
      exact ⟨hCA.trans ((bitA_fromBits hbI hmod1 hmod2).trans hUper.1.symm),
        hCB.trans ((bitB_fromBits hbI hmod1 hmod2).trans hUper.2.symm)⟩
  exact ⟨hI, hIsp, hO, hOsp, eq_translate_of_bits (hη.1.isConnectedSkew_compose hO) hU hspan
    (fun i h1 h2 => (hwords i h1 h2).1) (fun i h1 h2 => (hwords i h1 h2).2)⟩

/-- **`lem:wide-ordinary`.** The candidate inner is an actual empty line composition over its
first `gcd p q` diagonals, viewed in southwest-normalized coordinates. -/
theorem wide_ordinary {ω η : MarkedInner} {V : Diagram}
    (hω : ω.IsLegal) (ho : ω.IsOrdinary) (hη : η.IsLegalEmpty)
    (hV : IsConnectedSkew V) {z : ℤ × ℤ} (hE : ω.E = translate z (η.compose V))
    (hpq : η.period < ω.period) (hnd : ¬ η.period ∣ ω.period)
    (hw : η.period.toNat ≤ ω.width) :
    let q := η.period.toNat
    let d := Nat.gcd ω.period.toNat q
    let I := (normalize η.E).filter fun x => 0 ≤ content x ∧ content x < (d : ℤ)
    ∃ O : Diagram, IsConnectedSkew I ∧ span I = d ∧ IsConnectedSkew O ∧ span O = q / d ∧
      (IsRowDiagram O ∨ IsColumnDiagram O) ∧
        (∃ v, η.E = translate v ((emptyMarkH I).compose O)) ∧
          (d = 1 → LineInner η) := by
  classical
  let p := ω.period.toNat
  let q := η.period.toNat
  let d := Nat.gcd p q
  let U := η.E
  let A (i : ℕ) := wordA U i
  let B (i : ℕ) := wordB U i
  have hp : 0 < p := by have := hω.period_pos; omega
  have hq : 0 < q := period_toNat_pos_of_empty hη
  have hlt : q < p := by have := hω.period_pos; have := hη.period_pos; omega
  have hnd' : ¬ q ∣ p := by
    rintro ⟨k, hk⟩
    apply hnd
    refine ⟨k, ?_⟩
    rw [← hω.period_toNat_cast, ← hη.1.period_toNat_cast]
    exact_mod_cast hk
  have hd : 0 < d := Nat.gcd_pos_of_pos_left q hp
  obtain ⟨P, hP⟩ := Nat.gcd_dvd_left p q
  obtain ⟨b, hQ⟩ := Nat.gcd_dvd_right p q
  have hP' : p = P * d := by simpa only [mul_comm] using hP
  have hQ' : q = b * d := by simpa only [mul_comm] using hQ
  have hb : 2 ≤ b := by
    by_contra! hn
    have he : b = 1 := by
      by_contra h
      have : b = 0 := by omega
      simp [this] at hQ'
      omega
    exact hnd' (by rw [hQ', he, one_mul]; exact ⟨P, hP⟩)
  have hc : Nat.Coprime P b := by
    apply Nat.eq_of_mul_eq_mul_left hd
    have hp' : p = d * P := hP
    have hq' : q = d * b := hQ
    have he : d = d * Nat.gcd P b :=
      (congrArg₂ Nat.gcd hp' hq').trans (Nat.gcd_mul_left d P b)
    rw [mul_one]
    exact he.symm
  let a := P % b
  have hab : a < b := Nat.mod_lt _ (by omega)
  have hap : 0 < a := by
    by_contra! h
    apply hnd'
    obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero (show P % b = 0 by omega)
    refine ⟨j, ?_⟩
    rw [hP', hQ', hj]
    ring
  have hca : Nat.Coprime a b := by
    change Nat.gcd (P % b) b = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact hc
  have hrem : p % q = a * d := by rw [hP', hQ', Nat.mul_mod_mul_right]
  have hUC := hη.1.1.1
  have hUq : span U = q := by
    have he := congrArg Int.toNat hη.span_eq
    exact he
  have hComp := hη.1.isConnectedSkew_compose hV
  have hSp : span ω.E = span V * q := by
    rw [hE, span_translate, span_compose_empty hη hV]
  have hW : ω.W.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    have := width_eq_zero_of_eq_empty he
    omega
  have hω' : ω.IsLegalNonempty := ⟨hω, hW⟩
  have hL : p + ω.width = span V * q := by
    have he := hω'.span_eq
    rw [← hω.period_toNat_cast, hSp] at he
    change ((span V * q : ℕ) : ℤ) = (p : ℤ) + (ω.width : ℤ) at he
    exact_mod_cast he.symm
  have hw' : q + q ≤ ω.width + a * d := by
    have hdiv := Nat.div_add_mod' p q
    rw [hrem] at hdiv
    have hx : p / q + 2 ≤ span V := by
      by_contra! hn
      have he := Nat.mul_le_mul_right q (show span V ≤ p / q + 1 by omega)
      rw [Nat.add_mul, one_mul] at he
      have := Nat.mul_pos hap hd
      omega
    have he := Nat.mul_le_mul_right q hx
    rw [Nat.add_mul, two_mul] at he
    omega
  have hthin := thin_comparison hω' ho
  have hoff (i : ℕ) (hi : 1 ≤ i) (hl : i < span ω.E) (hr : i % q ≠ 0) :
      wordA ω.E i = A (i % q) ∧ wordB ω.E i = B (i % q) := by
    have hl' : i < span (η.compose V) := by
      rw [hE, span_translate] at hl
      exact hl
    rw [hE, wordA_translate hComp z (by exact_mod_cast hi) (by exact_mod_cast hl'),
      wordB_translate hComp z (by exact_mod_cast hi) (by exact_mod_cast hl')]
    exact ⟨wordA_compose_empty_off hη hV hi hl' hr, wordB_compose_empty_off hη hV hi hl' hr⟩
  have hcompare (i : ℕ) (hi : 1 ≤ i) (hiw : i < ω.width)
      (hi0 : i % q ≠ 0) (hi1 : (i + p) % q ≠ 0) :
      A ((i + p) % q) ≤ A (i % q) ∧ B (i % q) ≤ B ((i + p) % q) := by
    obtain ⟨hA, hB⟩ := hthin.1 i hi hiw
    have h0 := hoff i hi (by omega) hi0
    have h1 := hoff (i + p) (by omega) (by omega) hi1
    rw [h0.1, h1.1] at hA
    rw [h0.2, h1.2] at hB
    exact ⟨hA, hB⟩
  have hper : BlockPeriodic d (span U) A B := by
    rw [hUq]
    exact periodic_off_seams hq rfl (fun i hi hiq => hcompare i hi (hiq.trans_le hw))
  have hpath (i : ℕ) (hi : i + 1 < b - 1) :
      let r := ((i + 1) * a) % b
      let s := ((i + 2) * a) % b
      1 ≤ r * d ∧ r * d < q ∧ (r * d) % q = r * d ∧
        (r * d + p) % q = s * d ∧ s * d ≠ 0 := by
    let r := ((i + 1) * a) % b
    let s := ((i + 2) * a) % b
    have hr0 : 0 < r := Nat.pos_of_ne_zero (orbit_nonzero hca (i := i + 1) (by omega) (by omega))
    have hs0 : 0 < s := Nat.pos_of_ne_zero (orbit_nonzero hca (i := i + 2) (by omega) (by omega))
    have hrq : r * d < q := hQ'.symm ▸ Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by omega)) hd
    refine ⟨Nat.mul_pos hr0 hd, hrq, Nat.mod_eq_of_lt hrq, ?_, (Nat.mul_pos hs0 hd).ne'⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt hrq, hrem, ← Nat.add_mul, hQ', Nat.mul_mod_mul_right]
    congr 1
    dsimp [r, s]
    rw [Nat.mod_add_mod, show (i + 1) * a + a = (i + 2) * a by ring]
  have hbits : IsBitData (b * d) A B := by
    rw [← hQ', ← hUq]
    exact isBitData_of_isConnectedSkew hUC
  have hper' : BlockPeriodic d (b * d) A B := by rwa [← hQ', ← hUq]
  obtain ⟨hheight, e, he, hjoins⟩ := seam_words hd hap hab hca hbits hper' (by
    intro i hi
    obtain ⟨h0, h1, h2, h3, h4⟩ := hpath i hi
    have hc' := hcompare _ h0 (h1.trans_le hw) (by rw [h2]; omega) (by rwa [h3])
    rwa [h2, h3] at hc') (by
    intro i hi hir
    let x := ((i + 1) * a) % b * d
    let y := ((i + 2) * a) % b * d
    obtain ⟨h0, h1, h2, h3, h4⟩ := hpath i hi
    change 1 ≤ x at h0
    change x < q at h1
    change x % q = x at h2
    change (x + p) % q = y at h3
    change y ≠ 0 at h4
    have hsmall : x + a * d < q := by
      rw [hQ', ← Nat.add_mul]
      exact Nat.mul_lt_mul_of_pos_right (by dsimp [x] at *; omega) hd
    have hxw : x + q < ω.width := by omega
    have hxw' : x < ω.width := by omega
    have h2' : (x + q) % q = x := by simpa using h2
    have h3' : (x + q + p) % q = y := by
      rw [show x + q + p = x + p + q by ring]
      simpa using h3
    have he0 := hoff x h0 (by omega) (by rw [h2]; omega)
    have he1 := hoff (x + p) (by omega) (by omega) (by rwa [h3])
    have he2 := hoff (x + q) (by omega) (by omega) (by rw [h2']; omega)
    have he3 := hoff (x + q + p) (by omega) (by omega) (by rwa [h3'])
    rw [h2] at he0
    rw [h3] at he1
    rw [h2'] at he2
    rw [h3'] at he3
    change A x = A y
    have hle := (hthin.1 x h0 hxw').1
    rw [he1.1, he0.1] at hle
    apply le_antisymm _ hle
    by_contra! hs
    have heq := hthin.2 x (x + q) h0 hxw' (by omega) hxw
      (by rwa [he1.1, he0.1]) (by rwa [he3.1, he2.1])
    omega)
  obtain ⟨hI, hIs, hO, hOs, hroot⟩ := repeated_first_band hUC hd (by omega)
    (hUq.trans hQ') hper hheight he hjoins
  have hdU : d ≤ span U := by
    rw [hUq]
    exact Nat.le_of_dvd hq (Nat.gcd_dvd_right p q)
  have hband := first_band hUC hdU
  refine ⟨FoldSupplied.lineOuter b e, ?_⟩
  rw [← hband]
  refine ⟨hI, hIs, hO, ?_, line_of_constant_bits he, hroot, ?_⟩
  · change span (FoldSupplied.lineOuter b e) = q / d
    rw [hOs, hQ', Nat.mul_comm b d, Nat.mul_div_cancel_left b hd]
  · intro hd1
    change d = 1 at hd1
    have hUb : span U = b := by rw [hUq, hQ', hd1, mul_one]
    have hnorm : normalize U = FoldSupplied.lineOuter (span U) e := by
      rw [normalize_eq_fromBits hUC]
      apply FoldSupplied.fromBits_congr
      · intro j hj hjq
        have hi := hjoins j hj (hUb ▸ hjq)
        simpa [hd1, A, wordA, U] using hi.1
      · intro j hj hjq
        have hi := hjoins j hj (hUb ▸ hjq)
        simpa [hd1, B, wordB, U] using hi.2
    have htrans : U = translate (sw U) (FoldSupplied.lineOuter (span U) e) := by
      rw [← hnorm, SkewGluing.normalize, SkewGluing.translate_translate,
        add_neg_cancel, SkewGluing.translate_zero]
    have hline := line_of_constant_bits (b := span U) he
    change IsRowDiagram U ∨ IsColumnDiagram U
    exact htrans.symm ▸ hline.imp (isRowDiagram_translate _) (isColumnDiagram_translate _)

private theorem line_rotate_back {η : MarkedInner} (h : LineInner η.rotate) : LineInner η := by
  rcases h with ⟨r, hr⟩ | ⟨c, hc⟩
  · left
    refine ⟨-r, fun x hx => ?_⟩
    have hm : -x ∈ SkewGluing.rotate η.E := mem_rotate.mpr (by simpa only [neg_neg] using hx)
    have he := hr (-x) hm
    simpa only [Prod.fst_neg, neg_neg] using congrArg Neg.neg he
  · right
    refine ⟨-c, fun x hx => ?_⟩
    have hm : -x ∈ SkewGluing.rotate η.E := mem_rotate.mpr (by simpa only [neg_neg] using hx)
    have he := hc (-x) hm
    simpa only [Prod.snd_neg, neg_neg] using congrArg Neg.neg he

private theorem chart_rotate_of {F : Diagram} {χ : Chart}
    (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F) : χ.rotate.IsChartOf (SkewGluing.rotate F) := by
  obtain ⟨z, hz⟩ := hF
  exact ⟨-z, by rw [hz, rotate_translate_eq, Chart.parent_rotate hχ]⟩

private theorem wide_contradiction {η : MarkedInner} {Y : Diagram}
    (hmin : (Chart.mk Y η).IsSourceMinimal (η.compose Y))
    (hnl : ¬ LineInner η) {d : ℕ} (hd : 0 < d) (hlt : (d : ℤ) < η.period)
    (hdiv : (d : ℤ) ∣ η.period) (hline : d = 1 → LineInner η)
    (hroot : 2 ≤ d → ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf η.E ∧ χ.period = d) :
    False := by
  by_cases h1 : d = 1
  · exact hnl (hline h1)
  obtain ⟨χ, hχ, ⟨z, hz⟩, hper⟩ := hroot (by omega)
  obtain ⟨γ, hγ, cγ, hγper⟩ := hmin.1.lift_inner_root hχ.2.2.2 hχ.2.2.1 hχ.1 hχ.2.1 hz
    (by change χ.period ∣ η.period; rwa [hper])
  have he := hmin.period_dvd hnl hγ cγ
  change η.period ∣ γ.period at he
  rw [hγper, show χ.ω.period = (d : ℤ) from hper] at he
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  exact (not_lt_of_ge (Int.le_of_dvd hd' he)) hlt

/-- The wide branch of `prop:empty-parent-entry`: land the actual inherited child using only
lower restoration and rooted-key invariance. The width obstruction is then geometric, and
does not require a ribbon inherited component, square caps, or a normalized probe witness. -/
theorem empty_parent_wide_impossible {ω η : MarkedInner} {D Y V : Diagram}
    (hSource : (Chart.mk D ω).IsProperLegal) (hOrd : ω.IsOrdinary)
    (hCandidate : (Chart.mk Y η).IsSourceMinimal (η.compose Y))
    (hEmpty : η.IsLegalEmpty) (hNonline : ¬ LineInner η)
    (hParent : cellSchur (ω.compose D) = cellSchur (η.compose Y))
    (hVmem : V ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y))
    (hInner : cellSchur ω.E = cellSchur (η.compose V))
    (hStrict : η.period < ω.period) (hNondiv : ¬ η.period ∣ ω.period)
    (hWide : η.period.toNat ≤ ω.width)
    (hLower : ∀ E : Diagram, IsConnectedSkew E → E.card < (ω.compose D).card →
      RootednessTransfer (cellSchur E) ∧ RootedKeyInvariance (cellSchur E)) :
    False := by
  classical
  have hω : ω.IsLegal := hSource.2.2.2
  have hE := hω.1.1
  have hV : IsConnectedSkew V :=
    CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hCandidate.1.1.1) hVmem
  have hComp := hEmpty.1.isConnectedSkew_compose hV
  have hV₂ : 2 ≤ V.card := by
    refine le_trans (b := span V) ?_ Finset.card_image_le
    have hs := span_eq_of_cellSchur_eq hE hComp hInner
    rw [span_compose_empty hEmpty hV] at hs
    have hspan := hω.1.span_eq
    have hq := hEmpty.1.period_toNat_cast
    by_contra! hn
    have hle := Nat.mul_le_mul_right η.period.toNat (show span V ≤ 1 by omega)
    rw [one_mul, ← hs] at hle
    have hz : (span ω.E : ℤ) ≤ η.period := by rw [← hq]; exact_mod_cast hle
    omega
  let χ : Chart := ⟨V, η⟩
  have hχ : χ.IsSourceMinimal χ.parent := hCandidate.outer_independent hNonline hV hV₂
  have hchildlt := SkewPeriodComparison.corner_transport_child_card
    (toCornerMark_isLegal hEmpty.1) hCandidate.1.1 hCandidate.1.2.1 hVmem
  rw [toCornerMark_compose, toCornerMark_compose] at hchildlt
  have hParentCard := card_eq_of_cellSchur_eq (hEmpty.1.isConnectedSkew_compose hCandidate.1.1)
    (hω.isConnectedSkew_compose hSource.1).1 hParent
  have hInnerCard := card_eq_of_cellSchur_eq hComp hE.1 hInner
  have hArea : ω.E.card < (ω.compose D).card := by rwa [hInnerCard, hParentCard]
  obtain ⟨hRestore, hKey⟩ := hLower ω.E hE hArea
  have hClassE : connectedClass (cellSchur ω.E) ω.E := ⟨hE, rfl⟩
  have hClassχ : connectedClass (cellSchur ω.E) χ.parent := ⟨hComp, hInner.symm⟩
  have hχroot : HasProperChart χ.parent := ⟨χ, hχ.1, hχ.2.1⟩
  have hEroot := hRestore ⟨χ.parent, hClassχ, hχroot⟩ ω.E hClassE
  obtain ⟨ζ, hζ⟩ := exists_isSourceMinimal_of_rooted hEroot
  have hKeys := hKey χ.parent ω.E hClassχ hClassE hχroot hEroot χ ζ hχ hζ
  have hFiber := hζ.1.mem_fiberClass_parent hζ.2.1
  rw [← fiberClass_eq_of_key_eq hKeys] at hFiber
  obtain ⟨ψ, hψ, ⟨z, hz⟩, hψmark, -, hψper⟩ := exists_transfer_chart hχ.1 hFiber
  change ψ.ω.period = η.period at hψper
  have hψEmpty : ψ.ω.IsLegalEmpty := by
    refine ⟨hψ.2.2.2, ?_⟩
    rcases hψmark with h | h
    · simpa only [h] using hEmpty.2
    · rw [h]
      change SkewGluing.rotate η.upper = ∅
      simp [MarkedInner.upper, hEmpty.2, SkewGluing.rotate, SkewGluing.translate]
  have hψWidth : ψ.ω.period.toNat ≤ ω.width := by rwa [hψper]
  obtain ⟨O, hI, hIs, hO, hOs, -, ⟨v, hv⟩, hline⟩ :=
    wide_ordinary hω hOrd hψEmpty hψ.1 hz (by rwa [hψper])
      (by rwa [hψper]) hψWidth
  let d := Nat.gcd ω.period.toNat η.period.toNat
  let I := (normalize ψ.ω.E).filter fun x => 0 ≤ content x ∧
    content x < (Nat.gcd ω.period.toNat ψ.ω.period.toNat : ℤ)
  have hde : Nat.gcd ω.period.toNat ψ.ω.period.toNat = d := by rw [hψper]
  have hp : 0 < ω.period.toNat := by have := hω.period_pos; omega
  have hd : 0 < d := Nat.gcd_pos_of_pos_left η.period.toNat hp
  have hdq : d ∣ η.period.toNat := Nat.gcd_dvd_right ω.period.toNat η.period.toNat
  have hq : 0 < η.period.toNat := period_toNat_pos_of_empty hEmpty
  have hdiv : (d : ℤ) ∣ η.period := by
    rw [← hEmpty.1.period_toNat_cast]
    exact_mod_cast hdq
  have hlt : (d : ℤ) < η.period := by
    have hle := Nat.le_of_dvd hq hdq
    have hn : d ≠ η.period.toNat := by
      intro he
      apply hNondiv
      have hd' := Nat.gcd_dvd_left ω.period.toNat η.period.toNat
      change d ∣ ω.period.toNat at hd'
      rw [he] at hd'
      rw [← hEmpty.1.period_toNat_cast, ← hω.period_toNat_cast]
      exact_mod_cast hd'
    rw [← hEmpty.1.period_toNat_cast]
    exact_mod_cast lt_of_le_of_ne hle hn
  apply wide_contradiction hCandidate hNonline hd hlt hdiv
  · intro h1
    have hl : LineInner ψ.ω := hline (hde.trans h1)
    rcases hψmark with hm | hm
    · exact (show ψ.ω = η from hm) ▸ hl
    · apply line_rotate_back
      exact (show ψ.ω = η.rotate from hm) ▸ hl
  · intro hd2
    have hIs' : span I = d := hIs.trans hde
    have hOs' : span O = η.period.toNat / d := by simpa only [hψper, hde] using hOs
    have hO₂ : 2 ≤ O.card := by
      have hdl : d < η.period.toNat := by
        rw [← hEmpty.1.period_toNat_cast] at hlt
        exact_mod_cast hlt
      obtain ⟨t, ht⟩ := hdq
      have ht₂ : 2 ≤ t := by
        by_contra! hn
        have he := Nat.mul_le_mul_left d (show t ≤ 1 by omega)
        rw [mul_one, ← ht] at he
        omega
      have he : 2 ≤ span O := by rwa [hOs', ht, Nat.mul_div_cancel_left t hd]
      exact he.trans Finset.card_image_le
    let ξ : Chart := ⟨O, emptyMarkH I⟩
    have hξ : ξ.IsProperLegal :=
      ⟨hO, hO₂, hd2.trans (hIs'.symm ▸ Finset.card_image_le), emptyMarkH_isLegal hI⟩
    have hξE : ξ.IsChartOf ψ.ω.E := ⟨v, hv⟩
    have hξper : ξ.period = d := by
      have he : ξ.ω.IsLegalEmpty := ⟨hξ.2.2.2, rfl⟩
      change ξ.ω.period = _
      rw [← he.span_eq]
      exact_mod_cast hIs'
    rcases hψmark with hm | hm
    · exact ⟨ξ, hξ, (show ψ.ω = η from hm) ▸ hξE, hξper⟩
    · refine ⟨ξ.rotate, hξ.rotate, ?_, hξper⟩
      have hrot := chart_rotate_of hξ hξE
      rw [show ψ.ω = η.rotate from hm, MarkedInner.rotate_E, SkewGluing.rotate_rotate] at hrot
      exact hrot

end SkewPeriodComparison.EmptyParentWide
