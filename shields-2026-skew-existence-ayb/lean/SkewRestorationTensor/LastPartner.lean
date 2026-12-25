/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/LastPartner.lean (cited tensor)
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-!
# Last-partner elimination

Formalizes `shields-2026-skew-restoration-tensor.tex`, «Separation and propagation of shifts»
(`sec:propagation`, `lem:last-partner`): fixed-row and symmetric elimination for ordered
families of differences on a finite group.
-/

open scoped BigOperators

namespace SkewRestorationTensor

variable {G K : Type*} [AddCommGroup G] [Finite G]
variable [Field K] [CharZero K]

/-- A difference invariant under its own shift vanishes on every finite shift orbit. -/
theorem difference_eq_zero_on_shift_stable (V : G → K) (s : G) (P : G → Prop)
    (stable : ∀ y, P y → P (y + s))
    (h : ∀ y, P y → V (y + s) - V (y + s + s) = V y - V (y + s)) :
    ∀ y, P y → V y - V (y + s) = 0 := by
  intro y hy
  have horbit : ∀ n : ℕ, P (y + n • s) := by
    intro n
    induction n with
    | zero => simpa using hy
    | succ n ih => simpa [succ_nsmul, add_assoc] using stable (y + n • s) ih
  have diff_iter : ∀ n : ℕ,
      V (y + n • s) - V (y + n • s + s) = V y - V (y + s) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simpa [succ_nsmul, add_assoc] using (h (y + n • s) (horbit n)).trans ih
  have iter : ∀ n : ℕ, V (y + n • s) = V y - (n : K) * (V y - V (y + s)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hd := diff_iter n
      rw [add_assoc] at hd
      simp only [succ_nsmul, Nat.cast_succ]
      linear_combination ih - hd
  have hz := iter (addOrderOf s)
  simp only [addOrderOf_nsmul_eq_zero, add_zero] at hz
  have hc : (addOrderOf s : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (addOrderOf_pos s))
  have hm : (addOrderOf s : K) * (V y - V (y + s)) = 0 := by
    linear_combination hz
  exact (mul_eq_zero.mp hm).resolve_left hc

/-- A difference invariant under its own shift vanishes on a finite group. -/
theorem difference_eq_zero_of_shift_invariant (V : G → K) (s : G)
    (h : ∀ y, V (y + s) - V (y + s + s) = V y - V (y + s)) :
    ∀ y, V y - V (y + s) = 0 :=
  fun y => difference_eq_zero_on_shift_stable V s (fun _ => True)
    (fun _ _ => trivial) (fun z _ => h z) y trivial

/-- The ordered row associated with coefficients, shifts, and lists. -/
def partnerRow (n : ℕ) (r : ℕ → K) (s : ℕ → G) (V : ℕ → G → K) (y : G) : K :=
  ∑ i ∈ Finset.range n, r i * (V i y - V i (y + s i))

omit [CharZero K] in
/-- Every ordered row has sum zero. -/
theorem partner_row_sum_zero (n : ℕ) (r : ℕ → K) (s : ℕ → G) (V : ℕ → G → K) :
    letI := Fintype.ofFinite G
    ∑ y : G, partnerRow n r s V y = 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  unfold partnerRow
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have hs : ∑ y : G, V i (y + s i) = ∑ y : G, V i y := by
    exact Equiv.sum_comp (Equiv.addRight (s i)) (V i)
  rw [hs, sub_self, mul_zero]

/-- If an ordered row is constant, each of its differences vanishes after multiplication
by its coefficient.  A shift need preserve earlier lists only when its coefficient is active. -/
theorem fixed_row_elimination (n : ℕ) (r : ℕ → K) (s : ℕ → G) (V : ℕ → G → K)
    (preserves : ∀ i j, j < i → i < n → r i ≠ 0 → ∀ y, V j (y + s i) = V j y)
    (c : K) (constant : ∀ y, partnerRow n r s V y = c) :
    ∀ i, i < n → ∀ y, r i * (V i y - V i (y + s i)) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have last : ∀ y, r n * (V n y - V n (y + s n)) = 0 := by
      by_cases hr : r n = 0
      · simp [hr]
      · have earlier : ∀ y, partnerRow n r s V (y + s n) = partnerRow n r s V y := by
          intro y
          unfold partnerRow
          apply Finset.sum_congr rfl
          intro j hj
          have hjn := Finset.mem_range.mp hj
          rw [preserves n j hjn (Nat.lt_succ_self n) hr y]
          have hshift := preserves n j hjn (Nat.lt_succ_self n) hr (y + s j)
          simpa [add_assoc, add_comm, add_left_comm] using congrArg
            (fun z => r j * (V j y - z)) hshift
        have hinv : ∀ y, V n (y + s n) - V n (y + s n + s n) =
            V n y - V n (y + s n) := by
          intro y
          have h1 := constant y
          have h2 := constant (y + s n)
          simp only [partnerRow, Finset.sum_range_succ] at h1 h2
          have he := earlier y
          unfold partnerRow at he
          apply (mul_left_cancel₀ hr)
          linear_combination h2 - h1 - he
        intro y
        rw [difference_eq_zero_of_shift_invariant (V n) (s n) hinv y, mul_zero]
    have shorter : ∀ y, partnerRow n r s V y = c := by
      intro y
      have hh := constant y
      simp only [partnerRow, Finset.sum_range_succ] at hh
      rw [last y, add_zero] at hh
      exact hh
    intro i hi y
    by_cases h : i = n
    · subst i
      exact last y
    · apply ih (fun a b hba han hra z =>
        preserves a b hba (Nat.lt_trans han (Nat.lt_succ_self n)) hra z) shorter i
      omega

omit [Finite G] [CharZero K] in
/-- A symmetric sum of rowwise subgroup-invariant functions is determined on all
pairs by its values on the measured rows, if those rows meet every coset. -/
theorem symmetric_extension (H : AddSubgroup G) (I : Set G) (a : G) (F : G → G → K)
    (ha : a ∈ I)
    (cover : ∀ x, ∃ z ∈ I, ∃ h ∈ H, x = z + h)
    (invariant : ∀ x y h, h ∈ H → F x (y + h) = F x y)
    (measured : ∀ x ∈ I, ∃ c, ∀ y, F x y + F y x = c) :
    ∀ x y, F x y + F y x = F a a + F a a := by
  have known : ∀ x ∈ I, ∀ y, F x y + F y x = F a a + F a a := by
    obtain ⟨c, hc⟩ := measured a ha
    have hc' : c = F a a + F a a := (hc a).symm
    intro x hx y
    obtain ⟨d, hd⟩ := measured x hx
    have hd' : d = c := by
      calc
        d = F x a + F a x := (hd a).symm
        _ = F a x + F x a := add_comm _ _
        _ = c := hc x
    rw [hd' , hc'] at hd
    exact hd y
  intro x y
  obtain ⟨x', hx', u, hu, rfl⟩ := cover x
  obtain ⟨y', hy', v, hv, rfl⟩ := cover y
  have hxy := known x' hx' (y' + v)
  have hyx := known y' hy' (x' + u)
  have hbase := known x' hx' y'
  rw [invariant x' y' v hv] at hxy
  rw [invariant y' x' u hu] at hyx
  have h1 := invariant (x' + u) y' v hv
  have h2 := invariant (y' + v) x' u hu
  rw [h1, h2]
  linear_combination hxy + hyx - hbase

/-- A leading difference with anchor zero, plus an earlier remainder. -/
def leadingRow (r : G → K) (V : G → K) (F : G → G → K) (x y : G) : K :=
  r x * (V y - V (y + x)) + F x y

/-- An active measured shift has zero leading product outside the anchor subgroup.
The two tested symmetric rows are required to agree, as they do at their intersection. -/
theorem measured_leading_outside (H : AddSubgroup G) (r : G → K) (V : G → K)
    (F : G → G → K) (x : G) (hx : x ∈ H)
    (support : ∀ z, r z ≠ 0 → z ∈ H)
    (invariant : ∀ z y h, h ∈ H → F z (y + h) = F z y)
    (test : ∀ y, leadingRow r V F x y + leadingRow r V F y x =
      leadingRow r V F 0 y + leadingRow r V F y 0) :
    ∀ y, y ∉ H → r x * (V y - V (y + x)) = 0 := by
  by_cases hr : r x = 0
  · simp [hr]
  · have outside_step : ∀ y, y ∉ H → y + x ∉ H := by
      intro y hy hyx
      apply hy
      have hh := H.sub_mem hyx hx
      simpa using hh
    have equation : ∀ y, y ∉ H → r x * (V y - V (y + x)) = F 0 y - F x y := by
      intro y hy
      have rz : r y = 0 := by
        by_contra hn
        exact hy (support y hn)
      have hf : F y x = F y 0 := by simpa using invariant y 0 x hx
      have ht := test y
      simp only [leadingRow, add_zero, sub_self, mul_zero, zero_add, rz] at ht
      rw [hf] at ht
      linear_combination ht
    have hinv : ∀ y, y ∉ H →
        V (y + x) - V (y + x + x) = V y - V (y + x) := by
      intro y hy
      have h1 := equation y hy
      have h2 := equation (y + x) (outside_step y hy)
      rw [invariant 0 y x hx, invariant x y x hx] at h2
      apply mul_left_cancel₀ hr
      linear_combination h2 - h1
    intro y hy
    rw [difference_eq_zero_on_shift_stable V x (fun z => z ∉ H)
      outside_step hinv y hy, mul_zero]

/-- Shifts inside the subgroup that preserve a list on its complement. -/
def outsideStabilizer (H : AddSubgroup G) (V : G → K) : AddSubgroup G where
  carrier := {s | s ∈ H ∧ ∀ y, y ∉ H → V (y + s) = V y}
  zero_mem' := ⟨H.zero_mem, by simp⟩
  add_mem' := by
    intro a b ha hb
    refine ⟨H.add_mem ha.1 hb.1, ?_⟩
    intro y hy
    have hya : y + a ∉ H := by
      intro h
      apply hy
      simpa using H.sub_mem h ha.1
    calc
      V (y + (a + b)) = V ((y + a) + b) := by rw [add_assoc]
      _ = V (y + a) := hb.2 _ hya
      _ = V y := ha.2 _ hy
  neg_mem' := by
    intro a ha
    refine ⟨H.neg_mem ha.1, ?_⟩
    intro y hy
    have hyn : y + -a ∉ H := by
      intro h
      apply hy
      simpa using H.add_mem h ha.1
    have h := ha.2 (y + -a) hyn
    simpa [add_assoc] using h.symm

/-- Measured active shifts generate a subgroup preserving the final list outside
the anchor subgroup. -/
theorem measured_generated_invariant_outside
    (H : AddSubgroup G) (I : Set G) (r : G → K) (V : G → K) (F : G → G → K)
    (support : ∀ z, r z ≠ 0 → z ∈ H)
    (invariant : ∀ z y h, h ∈ H → F z (y + h) = F z y)
    (test : ∀ x ∈ I, ∀ y, leadingRow r V F x y + leadingRow r V F y x =
      leadingRow r V F 0 y + leadingRow r V F y 0) :
    ∀ s ∈ AddSubgroup.closure {x | x ∈ I ∧ r x ≠ 0}, ∀ y, y ∉ H →
      V (y + s) = V y := by
  have hc : AddSubgroup.closure {x | x ∈ I ∧ r x ≠ 0} ≤ outsideStabilizer H V := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    refine ⟨support x hx.2, ?_⟩
    intro y hy
    have hz := measured_leading_outside H r V F x (support x hx.2) support invariant
      (test x hx.1) y hy
    have hd : V y - V (y + x) = 0 := (mul_eq_zero.mp hz).resolve_left hx.2
    exact (sub_eq_zero.mp hd).symm
  intro s hs y hy
  exact (hc hs).2 y hy

/-- Under either coverage alternative, every active last shift annihilates the
last list outside the anchor subgroup. -/
theorem leading_outside_of_coverage
    (H : AddSubgroup G) (I : Set G) (r : G → K) (V : G → K) (F : G → G → K)
    (support : ∀ z, r z ≠ 0 → z ∈ H)
    (invariant : ∀ z y h, h ∈ H → F z (y + h) = F z y)
    (test : ∀ x ∈ I, ∀ y, leadingRow r V F x y + leadingRow r V F y x =
      leadingRow r V F 0 y + leadingRow r V F y 0)
    (anchor : ∀ y, leadingRow r V F 0 y + leadingRow r V F y 0 =
      leadingRow r V F 0 0 + leadingRow r V F 0 0)
    (coverage : (∀ x, r x ≠ 0 → x ∈ I) ∨
      (∀ y, ∃ z ∈ I, ∃ k ∈ AddSubgroup.closure {x | x ∈ I ∧ r x ≠ 0}, y = z + k)) :
    ∀ x y, y ∉ H → r x * (V y - V (y + x)) = 0 := by
  let K' := AddSubgroup.closure {x | x ∈ I ∧ r x ≠ 0}
  have kH : K' ≤ H := by
    apply (AddSubgroup.closure_le _).mpr
    intro z hz
    exact support z hz.2
  have kV : ∀ k ∈ K', ∀ y, y ∉ H → V (y + k) = V y :=
    measured_generated_invariant_outside H I r V F support invariant test
  intro x y hy
  by_cases hr : r x = 0
  · simp [hr]
  · have hx : x ∈ H := support x hr
    rcases coverage with all | cover
    · exact measured_leading_outside H r V F x hx support invariant (test x (all x hr)) y hy
    · have outside_step : ∀ z, z ∉ H → z + x ∉ H := by
        intro z hz hzx
        apply hz
        simpa using H.sub_mem hzx hx
      have equation : ∀ w, w ∉ H →
          r x * (V w - V (w + x)) = F 0 w - F x w := by
        intro w hw
        obtain ⟨z, hzI, k, hk, rfl⟩ := cover w
        have hkH : k ∈ H := kH hk
        have hz : z ∉ H := by
          intro h
          exact hw (H.add_mem h hkH)
        have rz : r z = 0 := by
          by_contra hn
          exact hz (support z hn)
        have hf : F z x = F z 0 := by simpa using invariant z 0 x hx
        have ht := test z hzI x
        rw [(anchor x).trans (anchor z).symm] at ht
        simp only [leadingRow, add_zero, sub_self, mul_zero, zero_add, rz] at ht
        rw [hf] at ht
        have he : r x * (V z - V (z + x)) = F 0 z - F x z := by
          linear_combination ht
        rw [kV k hk z hz, show z + k + x = (z + x) + k by ac_rfl,
          kV k hk (z + x) (outside_step z hz),
          invariant 0 z k hkH, invariant x z k hkH]
        exact he
      have hinv : ∀ w, w ∉ H →
          V (w + x) - V (w + x + x) = V w - V (w + x) := by
        intro w hw
        have h1 := equation w hw
        have h2 := equation (w + x) (outside_step w hw)
        rw [invariant 0 w x hx, invariant x w x hx] at h2
        apply mul_left_cancel₀ hr
        linear_combination h2 - h1
      rw [difference_eq_zero_on_shift_stable V x (fun z => z ∉ H)
        outside_step hinv y hy, mul_zero]

/-- Once the last products vanish outside the anchor subgroup, coset coverage
forces the earlier remainder rows based in the subgroup to agree there. -/
theorem remainder_rows_eq_outside
    (H : AddSubgroup G) (I : Set G) (r : G → K) (V : G → K) (F : G → G → K)
    (support : ∀ z, r z ≠ 0 → z ∈ H)
    (invariant : ∀ z y h, h ∈ H → F z (y + h) = F z y)
    (test : ∀ x ∈ I, ∀ y, leadingRow r V F x y + leadingRow r V F y x =
      leadingRow r V F 0 y + leadingRow r V F y 0)
    (anchor : ∀ y, leadingRow r V F 0 y + leadingRow r V F y 0 =
      leadingRow r V F 0 0 + leadingRow r V F 0 0)
    (cover : ∀ y, ∃ z ∈ I, ∃ h ∈ H, y = z + h)
    (coverage : (∀ x, r x ≠ 0 → x ∈ I) ∨
      (∀ y, ∃ z ∈ I, ∃ k ∈ AddSubgroup.closure {x | x ∈ I ∧ r x ≠ 0}, y = z + k)) :
    ∀ x ∈ H, ∀ y, y ∉ H → F x y = F 0 y := by
  intro x hx y hy
  obtain ⟨z, hzI, h, hh, rfl⟩ := cover y
  have hz : z ∉ H := by
    intro hzH
    exact hy (H.add_mem hzH hh)
  have rz : r z = 0 := by
    by_contra hn
    exact hz (support z hn)
  have hf : F z x = F z 0 := by simpa using invariant z 0 x hx
  have ht := test z hzI x
  rw [(anchor x).trans (anchor z).symm] at ht
  simp only [leadingRow, add_zero, sub_self, mul_zero, zero_add, rz] at ht
  rw [hf, leading_outside_of_coverage H I r V F support invariant test anchor coverage x z hz] at ht
  rw [invariant x z h hh, invariant 0 z h hh]
  linear_combination ht

/-- Two subgroup-invariant lists that agree outside the subgroup and have
equal total sums agree everywhere. -/
theorem subgroup_invariant_eq_of_sum_eq (H : AddSubgroup G) (f g : G → K)
    (hf : ∀ y h, h ∈ H → f (y + h) = f y)
    (hg : ∀ y h, h ∈ H → g (y + h) = g y)
    (outside : ∀ y, y ∉ H → f y = g y)
    (sum_eq : letI := Fintype.ofFinite G
      ∑ y : G, f y = ∑ y : G, g y) :
    ∀ y, f y = g y := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let S : Finset G := Finset.univ.filter (· ∈ H)
  have zeroS : (0 : G) ∈ S := by simp [S]
  have hcard : (S.card : K) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.card_pos.mpr ⟨0, zeroS⟩))
  have hall : ∑ y : G, (f y - g y) = 0 := by
    rw [Finset.sum_sub_distrib, sum_eq, sub_self]
  have hS : ∑ y ∈ S, (f y - g y) = 0 := by
    calc
      ∑ y ∈ S, (f y - g y) = ∑ y : G, (f y - g y) := by
        apply Finset.sum_subset (Finset.subset_univ S)
        intro y _ hy
        have hyH : y ∉ H := by
          simpa [S] using hy
        rw [outside y hyH, sub_self]
      _ = 0 := hall
  have hconst : ∀ y ∈ S, f y - g y = f 0 - g 0 := by
    intro y hy
    have hyH : y ∈ H := by simpa [S] using hy
    have hf' := hf 0 y hyH
    have hg' := hg 0 y hyH
    simpa using congrArg₂ (· - ·) hf' hg'
  have hmul : (S.card : K) * (f 0 - g 0) = 0 := by
    calc
      (S.card : K) * (f 0 - g 0) = ∑ _y ∈ S, (f 0 - g 0) := by simp [mul_sub]
      _ = ∑ y ∈ S, (f y - g y) := by
        apply Finset.sum_congr rfl
        intro y hy
        exact (hconst y hy).symm
      _ = 0 := hS
  have hzero : f 0 = g 0 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hcard)
  intro y
  by_cases hy : y ∈ H
  · simpa using (hf 0 y hy).trans (hzero.trans (hg 0 y hy).symm)
  · exact outside y hy

/-- Earlier rows based in the anchor subgroup coincide everywhere. -/
theorem remainder_rows_eq
    (H : AddSubgroup G) (I : Set G) (r : G → K) (V : G → K) (F : G → G → K)
    (support : ∀ z, r z ≠ 0 → z ∈ H)
    (invariant : ∀ z y h, h ∈ H → F z (y + h) = F z y)
    (sum_zero : letI := Fintype.ofFinite G
      ∀ x, ∑ y : G, F x y = 0)
    (test : ∀ x ∈ I, ∀ y, leadingRow r V F x y + leadingRow r V F y x =
      leadingRow r V F 0 y + leadingRow r V F y 0)
    (anchor : ∀ y, leadingRow r V F 0 y + leadingRow r V F y 0 =
      leadingRow r V F 0 0 + leadingRow r V F 0 0)
    (cover : ∀ y, ∃ z ∈ I, ∃ h ∈ H, y = z + h)
    (coverage : (∀ x, r x ≠ 0 → x ∈ I) ∨
      (∀ y, ∃ z ∈ I, ∃ k ∈ AddSubgroup.closure {x | x ∈ I ∧ r x ≠ 0}, y = z + k)) :
    ∀ x ∈ H, ∀ y, F x y = F 0 y := by
  intro x hx
  apply subgroup_invariant_eq_of_sum_eq H (F x) (F 0)
    (invariant x) (invariant 0)
    (remainder_rows_eq_outside H I r V F support invariant test anchor cover coverage x hx)
  let _ : Fintype G := Fintype.ofFinite G
  rw [sum_zero x, sum_zero 0]

omit [Finite G] [CharZero K] in
/-- Every active point of the anchor subgroup has the anchor's list value. -/
theorem active_anchor_level (H : AddSubgroup G) (r : G → K) (V : G → K)
    (F : G → G → K)
    (common : ∀ x ∈ H, ∀ y, F x y = F 0 y)
    (invariant : ∀ z y h, h ∈ H → F z (y + h) = F z y)
    (anchor : ∀ y, leadingRow r V F 0 y + leadingRow r V F y 0 =
      leadingRow r V F 0 0 + leadingRow r V F 0 0) :
    ∀ y ∈ H, r y ≠ 0 → V y = V 0 := by
  intro y hy hr
  have hrow := common y hy 0
  have hinv : F 0 y = F 0 0 := by simpa using invariant 0 0 y hy
  have ha := anchor y
  simp only [leadingRow, add_zero, sub_self, mul_zero, zero_add] at ha
  rw [hrow, hinv] at ha
  have hmul : r y * (V 0 - V y) = 0 := by linear_combination ha
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hr)).symm

omit [Finite G] [CharZero K] in
/-- A measured active shift preserves each non-anchor level inside the subgroup. -/
theorem measured_exceptional_level (H : AddSubgroup G) (I : Set G) (r : G → K)
    (V : G → K) (F : G → G → K)
    (common : ∀ x ∈ H, ∀ y, F x y = F 0 y)
    (invariant : ∀ z y h, h ∈ H → F z (y + h) = F z y)
    (test : ∀ x ∈ I, ∀ y, leadingRow r V F x y + leadingRow r V F y x =
      leadingRow r V F 0 y + leadingRow r V F y 0)
    (anchor : ∀ y, leadingRow r V F 0 y + leadingRow r V F y 0 =
      leadingRow r V F 0 0 + leadingRow r V F 0 0) :
    ∀ x ∈ I, x ∈ H → r x ≠ 0 → ∀ y ∈ H, V y ≠ V 0 → V (y + x) = V y := by
  intro x hxI hx hr y hy hne
  have ry : r y = 0 := by
    by_contra hn
    exact hne (active_anchor_level H r V F common invariant anchor y hy hn)
  have hFx : F x y = F 0 0 := by
    rw [common x hx y]
    simpa using invariant 0 0 y hy
  have hFy : F y x = F 0 0 := by
    rw [common y hy x]
    simpa using invariant 0 0 x hx
  have ht := test x hxI y
  rw [anchor y] at ht
  simp only [leadingRow, add_zero, sub_self, mul_zero, zero_add, ry, hFx, hFy] at ht
  have hmul : r x * (V y - V (y + x)) = 0 := by linear_combination ht
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hr)).symm

omit [Field K] [CharZero K] in
/-- On a finite orbit, preserving all non-base levels also preserves the base level. -/
theorem shift_preserves_of_nonbase (H : AddSubgroup G) (V : G → K) (c : K) (x : G)
    (hx : x ∈ H)
    (exceptional : ∀ y ∈ H, V y ≠ c → V (y + x) = V y) :
    ∀ y ∈ H, V (y + x) = V y := by
  intro y hy
  by_cases h : V y ≠ c
  · exact exceptional y hy h
  · by_contra hbad
    have hyc : V y = c := not_not.mp h
    have hnext : V (y + x) ≠ c := by
      intro he
      exact hbad (he.trans hyc.symm)
    have iter : ∀ n : ℕ, V (y + x + n • x) = V (y + x) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hm : y + x + n • x ∈ H :=
          H.add_mem (H.add_mem hy hx) (H.nsmul_mem hx n)
        have hn : V (y + x + n • x) ≠ c := by rw [ih]; exact hnext
        simpa [succ_nsmul, add_assoc] using (exceptional _ hm hn).trans ih
    have hn : (addOrderOf x - 1 + 1) • x = 0 := by
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr
        (Nat.ne_of_gt (addOrderOf_pos x))), addOrderOf_nsmul_eq_zero]
    have heq : y + x + (addOrderOf x - 1) • x = y := by
      calc
        y + x + (addOrderOf x - 1) • x =
            y + ((addOrderOf x - 1 + 1) • x) := by simp [add_nsmul]; ac_rfl
        _ = y := by rw [hn, add_zero]
    have hi := iter (addOrderOf x - 1)
    rw [heq, hyc] at hi
    exact hnext hi.symm

omit [Finite G] [Field K] [CharZero K] in
/-- Shifts inside a subgroup that preserve a list on that subgroup. -/
def insideStabilizer (H : AddSubgroup G) (V : G → K) : AddSubgroup G where
  carrier := {s | s ∈ H ∧ ∀ y ∈ H, V (y + s) = V y}
  zero_mem' := ⟨H.zero_mem, by simp⟩
  add_mem' := by
    intro a b ha hb
    refine ⟨H.add_mem ha.1 hb.1, ?_⟩
    intro y hy
    calc
      V (y + (a + b)) = V ((y + a) + b) := by rw [add_assoc]
      _ = V (y + a) := hb.2 _ (H.add_mem hy ha.1)
      _ = V y := ha.2 _ hy
  neg_mem' := by
    intro a ha
    refine ⟨H.neg_mem ha.1, ?_⟩
    intro y hy
    have h := ha.2 (y + -a) (H.add_mem hy (H.neg_mem ha.1))
    simpa [add_assoc] using h.symm

omit [CharZero K] in
/-- Under either coverage alternative, every active last shift preserves the
last list inside the anchor subgroup. -/
theorem leading_inside_of_coverage
    (H : AddSubgroup G) (I : Set G) (r : G → K) (V : G → K) (F : G → G → K)
    (support : ∀ z, r z ≠ 0 → z ∈ H)
    (common : ∀ x ∈ H, ∀ y, F x y = F 0 y)
    (invariant : ∀ z y h, h ∈ H → F z (y + h) = F z y)
    (test : ∀ x ∈ I, ∀ y, leadingRow r V F x y + leadingRow r V F y x =
      leadingRow r V F 0 y + leadingRow r V F y 0)
    (anchor : ∀ y, leadingRow r V F 0 y + leadingRow r V F y 0 =
      leadingRow r V F 0 0 + leadingRow r V F 0 0)
    (coverage : (∀ x, r x ≠ 0 → x ∈ I) ∨
      (∀ y, ∃ z ∈ I, ∃ k ∈ AddSubgroup.closure {x | x ∈ I ∧ r x ≠ 0}, y = z + k)) :
    ∀ x y, y ∈ H → r x * (V y - V (y + x)) = 0 := by
  let K' := AddSubgroup.closure {x | x ∈ I ∧ r x ≠ 0}
  have kh : K' ≤ insideStabilizer H V := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    have hxH := support x hx.2
    refine ⟨hxH, ?_⟩
    apply shift_preserves_of_nonbase H V (V 0) x hxH
    exact measured_exceptional_level H I r V F common invariant test anchor x hx.1 hxH hx.2
  intro x y hy
  by_cases hr : r x = 0
  · simp [hr]
  · have hxH := support x hr
    have exceptional : ∀ w ∈ H, V w ≠ V 0 → V (w + x) = V w := by
      intro w hw hn
      rcases coverage with all | cover
      · exact measured_exceptional_level H I r V F common invariant test anchor
          x (all x hr) hxH hr w hw hn
      · obtain ⟨z, hzI, k, hk, hrep⟩ := cover w
        have hk' := kh hk
        have hzH : z ∈ H := by
          have he : z = w - k := by rw [hrep]; simp
          rw [he]
          exact H.sub_mem hw hk'.1
        have hv : V w = V z := by rw [hrep]; exact hk'.2 z hzH
        have hzexc : V z ≠ V 0 := by rw [← hv]; exact hn
        have rz : r z = 0 := by
          by_contra h
          exact hzexc (active_anchor_level H r V F common invariant anchor z hzH h)
        have hFx : F x z = F 0 0 := by
          rw [common x hxH z]
          simpa using invariant 0 0 z hzH
        have hFz : F z x = F 0 0 := by
          rw [common z hzH x]
          simpa using invariant 0 0 x hxH
        have h0z : F 0 z = F 0 0 := by simpa using invariant 0 0 z hzH
        have hz0 : F z 0 = F 0 0 := common z hzH 0
        have ht := test z hzI x
        rw [(anchor x).trans (anchor z).symm] at ht
        simp only [leadingRow, add_zero, sub_self, mul_zero, zero_add, rz, hFx, hFz, h0z,
          hz0] at ht
        have hmul : r x * (V z - V (z + x)) = 0 := by linear_combination ht
        have hvz : V (z + x) = V z :=
          (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hr)).symm
        rw [hrep, show z + k + x = (z + x) + k by ac_rfl,
          hk'.2 (z + x) (H.add_mem hzH hxH), hvz, hk'.2 z hzH]
    rw [shift_preserves_of_nonbase H V (V 0) x hxH exceptional y hy, sub_self, mul_zero]

/-- Last-partner elimination for a normalized anchor, before descending to
the shorter ordered family. -/
theorem last_partner_symmetric_leading
    (H : AddSubgroup G) (I : Set G) (r : G → K) (V : G → K) (F : G → G → K)
    (support : ∀ z, r z ≠ 0 → z ∈ H)
    (invariant : ∀ z y h, h ∈ H → F z (y + h) = F z y)
    (sum_zero : letI := Fintype.ofFinite G
      ∀ x, ∑ y : G, F x y = 0)
    (test : ∀ x ∈ I, ∀ y, leadingRow r V F x y + leadingRow r V F y x =
      leadingRow r V F 0 y + leadingRow r V F y 0)
    (anchor : ∀ y, leadingRow r V F 0 y + leadingRow r V F y 0 =
      leadingRow r V F 0 0 + leadingRow r V F 0 0)
    (cover : ∀ y, ∃ z ∈ I, ∃ h ∈ H, y = z + h)
    (coverage : (∀ x, r x ≠ 0 → x ∈ I) ∨
      (∀ y, ∃ z ∈ I, ∃ k ∈ AddSubgroup.closure {x | x ∈ I ∧ r x ≠ 0}, y = z + k)) :
    ∀ x y, r x * (V y - V (y + x)) = 0 := by
  have common := remainder_rows_eq H I r V F support invariant sum_zero test anchor cover coverage
  intro x y
  by_cases hy : y ∈ H
  · exact leading_inside_of_coverage H I r V F support common invariant test anchor coverage x y hy
  · exact leading_outside_of_coverage H I r V F support invariant test anchor coverage x y hy

/-- Last-partner elimination with a zero anchor and the measured-row hypotheses
in their original constant-row form. -/
theorem last_partner_symmetric_normalized
    (H : AddSubgroup G) (I : Set G) (r : G → K) (V : G → K) (F : G → G → K)
    (anchor_mem : (0 : G) ∈ I)
    (support : ∀ z, r z ≠ 0 → z ∈ H)
    (invariant : ∀ z y h, h ∈ H → F z (y + h) = F z y)
    (sum_zero : letI := Fintype.ofFinite G
      ∀ x, ∑ y : G, F x y = 0)
    (measured : ∀ x ∈ I, ∃ c, ∀ y,
      leadingRow r V F x y + leadingRow r V F y x = c)
    (cover : ∀ y, ∃ z ∈ I, ∃ h ∈ H, y = z + h)
    (coverage : (∀ x, r x ≠ 0 → x ∈ I) ∨
      (∀ y, ∃ z ∈ I, ∃ k ∈ AddSubgroup.closure {x | x ∈ I ∧ r x ≠ 0}, y = z + k)) :
    ∀ x y, r x * (V y - V (y + x)) = 0 := by
  let E := leadingRow r V F
  obtain ⟨c, hc⟩ := measured 0 anchor_mem
  have hcommon : ∀ x ∈ I, ∀ y, E x y + E y x = c := by
    intro x hx y
    obtain ⟨d, hd⟩ := measured x hx
    have heq : d = c := by
      calc
        d = E x 0 + E 0 x := (hd 0).symm
        _ = E 0 x + E x 0 := add_comm _ _
        _ = c := hc x
    rw [heq] at hd
    exact hd y
  have test : ∀ x ∈ I, ∀ y, E x y + E y x = E 0 y + E y 0 := by
    intro x hx y
    rw [hcommon x hx y, hc y]
  have anchor : ∀ y, E 0 y + E y 0 = E 0 0 + E 0 0 := by
    intro y
    rw [hc y, hc 0]
  exact last_partner_symmetric_leading H I r V F support invariant sum_zero test anchor cover
    coverage

/-- A leading difference with an arbitrary anchor. -/
def anchoredLeadingRow (r : G → K) (V : G → K) (F : G → G → K) (a x y : G) : K :=
  r x * (V y - V (y + (x - a))) + F x y

/-- The symmetric last-partner test, with the anchor kept in its original position. -/
theorem last_partner_symmetric
    (H : AddSubgroup G) (I : Set G) (a : G)
    (r : G → K) (V : G → K) (F : G → G → K)
    (anchor_mem : a ∈ I)
    (support : ∀ z, r z ≠ 0 → z - a ∈ H)
    (invariant : ∀ z y h, h ∈ H → F z (y + h) = F z y)
    (sum_zero : letI := Fintype.ofFinite G
      ∀ x, ∑ y : G, F x y = 0)
    (measured : ∀ x ∈ I, ∃ c, ∀ y,
      anchoredLeadingRow r V F a x y + anchoredLeadingRow r V F a y x = c)
    (cover : ∀ y, ∃ z ∈ I, ∃ h ∈ H, y = z + h)
    (coverage : (∀ x, r x ≠ 0 → x ∈ I) ∨
      (∀ y, ∃ z ∈ I, ∃ k ∈ AddSubgroup.closure
        {s | ∃ x ∈ I, r x ≠ 0 ∧ s = x - a}, y = z + k)) :
    ∀ x y, r x * (V y - V (y + (x - a))) = 0 := by
  let J : Set G := {x | x + a ∈ I}
  let R : G → K := fun x => r (x + a)
  let W : G → K := fun y => V (y + a)
  let T : G → G → K := fun x y => F (x + a) (y + a)
  have hJ : (0 : G) ∈ J := by simpa [J] using anchor_mem
  have hs : ∀ x, R x ≠ 0 → x ∈ H := by
    intro x hx
    simpa [R] using support (x + a) hx
  have hi : ∀ x y h, h ∈ H → T x (y + h) = T x y := by
    intro x y h hh
    simpa [T, add_assoc, add_comm, add_left_comm] using invariant (x + a) (y + a) h hh
  have hz : letI := Fintype.ofFinite G
      ∀ x, ∑ y : G, T x y = 0 := by
    classical
    let _ : Fintype G := Fintype.ofFinite G
    intro x
    change ∑ y : G, F (x + a) (y + a) = 0
    exact (Equiv.sum_comp (Equiv.addRight a) (F (x + a))).trans (sum_zero (x + a))
  have hE : ∀ x y, leadingRow R W T x y = anchoredLeadingRow r V F a (x + a) (y + a) := by
    intro x y
    simp [leadingRow, anchoredLeadingRow, R, W, T, add_comm, add_left_comm]
  have hm : ∀ x ∈ J, ∃ c, ∀ y, leadingRow R W T x y + leadingRow R W T y x = c := by
    intro x hx
    obtain ⟨c, hc⟩ := measured (x + a) hx
    exact ⟨c, fun y => by rw [hE, hE]; exact hc (y + a)⟩
  have hcover : ∀ y, ∃ z ∈ J, ∃ h ∈ H, y = z + h := by
    intro y
    obtain ⟨z, hzI, h, hh, he⟩ := cover (y + a)
    refine ⟨z - a, ?_, h, hh, ?_⟩
    · simpa [J] using hzI
    · calc
        y = (y + a) - a := by simp
        _ = (z + h) - a := by rw [he]
        _ = (z - a) + h := by simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
  have hgen : {x | x ∈ J ∧ R x ≠ 0} =
      {s | ∃ x ∈ I, r x ≠ 0 ∧ s = x - a} := by
    ext s
    constructor
    · intro hs'
      exact ⟨s + a, hs'.1, hs'.2, by simp⟩
    · rintro ⟨x, hx, hr, rfl⟩
      simpa [J, R] using And.intro hx hr
  have hcov : (∀ x, R x ≠ 0 → x ∈ J) ∨
      (∀ y, ∃ z ∈ J, ∃ k ∈ AddSubgroup.closure {x | x ∈ J ∧ R x ≠ 0},
        y = z + k) := by
    rcases coverage with ha | hb
    · left
      intro x hx
      exact ha (x + a) hx
    · right
      intro y
      obtain ⟨z, hzI, k, hk, he⟩ := hb (y + a)
      refine ⟨z - a, ?_, k, ?_, ?_⟩
      · simpa [J] using hzI
      · rwa [hgen]
      · calc
          y = (y + a) - a := by simp
          _ = (z + k) - a := by rw [he]
          _ = (z - a) + k := by simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
  have result := last_partner_symmetric_normalized H J R W T hJ hs hi hz hm hcover hcov
  intro x y
  have h := result (x - a) (y - a)
  change r ((x - a) + a) * (V ((y - a) + a) -
    V ((y - a + (x - a)) + a)) = 0 at h
  have he : y - a + (x - a) + a = y + (x - a) := by abel
  simpa only [sub_add_cancel, he] using h

/-- The ordered tensor with shifts given by the row coordinate minus the anchor. -/
def anchoredTensor (n : ℕ) (r : ℕ → G → K) (a : ℕ → G)
    (V : ℕ → G → K) (x y : G) : K :=
  partnerRow n (fun i => r i x) (fun i => x - a i) V y

/-- Every summand of a symmetric measured ordered tensor vanishes. -/
theorem symmetric_ordered_elimination (n : ℕ) (r : ℕ → G → K) (a : ℕ → G)
    (V : ℕ → G → K) (H : AddSubgroup G) (I : Set G)
    (preserves : ∀ i j, j < i → i < n → ∀ x, r i x ≠ 0 →
      ∀ y, V j (y + (x - a i)) = V j y)
    (anchor_mem : n ≠ 0 → a (n - 1) ∈ I)
    (support : n ≠ 0 → ∀ x, r (n - 1) x ≠ 0 → x - a (n - 1) ∈ H)
    (invariant : n ≠ 0 → ∀ j, j + 1 < n → ∀ y h, h ∈ H →
      V j (y + h) = V j y)
    (measured : ∀ x ∈ I, ∃ c, ∀ y,
      anchoredTensor n r a V x y + anchoredTensor n r a V y x = c)
    (cover : ∀ y, ∃ z ∈ I, ∃ h ∈ H, y = z + h)
    (coverage : n ≠ 0 → (∀ x, r (n - 1) x ≠ 0 → x ∈ I) ∨
      (∀ y, ∃ z ∈ I, ∃ k ∈ AddSubgroup.closure
        {s | ∃ x ∈ I, r (n - 1) x ≠ 0 ∧ s = x - a (n - 1)}, y = z + k)) :
    ∀ i, i < n → ∀ x y, r i x * (V i y - V i (y + (x - a i))) = 0 := by
  induction n generalizing H I with
  | zero => simp
  | succ n ih =>
    let F := anchoredTensor n r a V
    have split : ∀ x y, anchoredTensor (n + 1) r a V x y =
        anchoredLeadingRow (r n) (V n) F (a n) x y := by
      intro x y
      simp [anchoredTensor, partnerRow, anchoredLeadingRow, Finset.sum_range_succ,
        F, add_comm]
    have hinv : ∀ x y h, h ∈ H → F x (y + h) = F x y := by
      intro x y h hh
      dsimp [F, anchoredTensor, partnerRow]
      apply Finset.sum_congr rfl
      intro j hj
      have hjn := Finset.mem_range.mp hj
      have h1 := invariant (by omega) j (by omega) y h hh
      have h2 := invariant (by omega) j (by omega) (y + (x - a j)) h hh
      rw [h1]
      simpa [add_assoc, add_comm, add_left_comm] using congrArg
        (fun z => r j x * (V j y - z)) h2
    have hsum : letI := Fintype.ofFinite G
        ∀ x, ∑ y : G, F x y = 0 := by
      intro x
      exact partner_row_sum_zero n (fun i => r i x) (fun i => x - a i) V
    have hmeas : ∀ x ∈ I, ∃ c, ∀ y,
        anchoredLeadingRow (r n) (V n) F (a n) x y +
          anchoredLeadingRow (r n) (V n) F (a n) y x = c := by
      intro x hx
      obtain ⟨c, hc⟩ := measured x hx
      refine ⟨c, ?_⟩
      intro y
      rw [← split, ← split]
      exact hc y
    have last : ∀ x y, r n x * (V n y - V n (y + (x - a n))) = 0 := by
      apply last_partner_symmetric H I (a n) (r n) (V n) F
      · simpa using anchor_mem (by omega)
      · simpa using support (by omega)
      · exact hinv
      · exact hsum
      · exact hmeas
      · exact cover
      · simpa using coverage (by omega)
    have fmeas : ∀ x ∈ I, ∃ c, ∀ y, F x y + F y x = c := by
      intro x hx
      obtain ⟨c, hc⟩ := hmeas x hx
      refine ⟨c, ?_⟩
      intro y
      have hh := hc y
      simp only [anchoredLeadingRow, last, zero_add] at hh
      exact hh
    have ffull : ∀ x y, F x y + F y x = F (a n) (a n) + F (a n) (a n) :=
      symmetric_extension H I (a n) F (by simpa using anchor_mem (by omega))
        cover hinv fmeas
    intro i hi x y
    by_cases he : i = n
    · subst i
      exact last x y
    · cases n with
      | zero => omega
      | succ m =>
        let H' : AddSubgroup G := AddSubgroup.closure
          {s | ∃ z, r m z ≠ 0 ∧ s = z - a m}
        have hH' : ∀ j, j < m → ∀ h ∈ H', ∀ z, V j (z + h) = V j z := by
          intro j hj h hh
          have hsub : H' ≤ insideStabilizer (⊤ : AddSubgroup G) (V j) := by
            apply (AddSubgroup.closure_le _).mpr
            rintro s ⟨z, hz, rfl⟩
            refine ⟨by simp, ?_⟩
            intro w _
            exact preserves m j hj (by omega) z hz w
          intro z
          exact (hsub hh).2 z (by simp)
        apply ih (H := H') (I := Set.univ)
        · intro p q hqp hpn z hz w
          exact preserves p q hqp (by omega) z hz w
        · intro _
          simp
        · intro _ z hz
          apply AddSubgroup.subset_closure
          exact ⟨z, hz, rfl⟩
        · intro _ j hj z h hh
          exact hH' j (by omega) h hh z
        · intro z _
          exact ⟨F (a (m + 1)) (a (m + 1)) + F (a (m + 1)) (a (m + 1)),
            ffull z⟩
        · intro z
          exact ⟨z, by simp, 0, H'.zero_mem, by simp⟩
        · intro _
          left
          simp
        · omega

end SkewRestorationTensor
