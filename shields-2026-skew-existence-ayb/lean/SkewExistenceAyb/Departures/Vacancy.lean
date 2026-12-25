/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Departures.Installed

/-!
# The vacancy test

Towards `lem:complementary-sites`.

* `vacancy_test`: on a pure word, two single scalars at the vacancies `a`, `b` give the same
  determinant exactly when `Q[a] (cQ)[N - a] = Q[b] (cQ)[N - b]`.
* `firstInsertion_of_odd`: on a symmetric pure word the turn ratio is one and every odd list
  satisfies `eq:first-insertion`.
* `ComplementarySetting`, `ComplementaryTest`: the setting and the statement of
  `eq:complementary-test`.  The statement is **not proved** here.
-/

namespace SkewExistenceAyb

open Finset Matrix SkewGluing
open PowerSeries (coeff)

section

variable {E : Diagram} {N : ℕ} {S : Finset (Fin (N + 1))}

/-- **The vacancy test on a pure word.**  `E` has disjoint supports, `S` is the set of its neutral
positions and `a ≠ b` lie in `S`.  Then `s_{E + a} = s_{E + b}` if and only if
`Q[a] (cQ)[N - a] = Q[b] (cQ)[N - b]`. -/
theorem vacancy_test (hE : IsConnectedSkew E) (hNE : span E = N) (hN0 : 0 < N)
    (hAB : Disjoint (boundaryY E) (boundaryX E))
    (hSm : ∀ j, j ∈ S ↔ j.val ∉ boundaryY E ∧ j.val ∉ boundaryX E)
    {a b : Fin (N + 1)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    cellSchur (installed E {a.val}) = cellSchur (installed E {b.val}) ↔
      coeff a.val (signal hE N)
          * (antiBoard N (reflectedRatio hE) *ᵥ fun j => coeff j.val (signal hE N)) a
        = coeff b.val (signal hE N)
          * (antiBoard N (reflectedRatio hE) *ᵥ fun j => coeff j.val (signal hE N)) b := by
  set g : Fin (N + 1) → HField := fun i => coeff i.val (signal hE N)
    * (antiBoard N (reflectedRatio hE) *ᵥ fun j => coeff j.val (signal hE N)) i with hg
  change _ ↔ g a = g b
  set Z : Fin (N + 1) → ℤ := fun j => if j = a then 1 else if j = b then -1 else 0 with hZdef
  have hZ : ∀ j ∈ S, Z j = 0 ∨ Z j = 1 ∨ Z j = -1 := fun j _ => by
    simp only [hZdef]
    split_ifs <;> simp
  have neut : ∀ c ∈ S, Neutral E {c.val} := fun c hc k hk => by
    rw [mem_singleton.1 hk]
    exact ⟨by have := c.isLt; omega, (hSm c).1 hc⟩
  have na := neut a ha
  have nb := neut b hb
  have value : ∀ W : S → ℚ, (∀ s : S, W s = (Z s.1 : ℚ)) →
      (FirstInsertion hE N S W ↔ g a = g b) := by
    intro W hW
    have e : ∑ s : S, algebraMap ℚ HField (W s) * coeff s.1.val (signal hE N)
        * (antiBoard N (reflectedRatio hE) *ᵥ fun j => coeff j.val (signal hE N)) s.1
        = g a - g b := by
      have e1 : ∀ s : S, algebraMap ℚ HField (W s) * coeff s.1.val (signal hE N)
          * (antiBoard N (reflectedRatio hE) *ᵥ fun j => coeff j.val (signal hE N)) s.1
          = (fun j => (Z j : HField) * g j) s.1 := fun s => by
        rw [hW, map_intCast, hg, mul_assoc]
      rw [sum_congr rfl fun s _ => e1 s, sum_coe_sort S fun j => (Z j : HField) * g j,
        ← sum_subset (s₁ := {a, b}) (s₂ := S), sum_pair hab]
      · simp [hZdef, hab.symm, sub_eq_add_neg]
      · exact insert_subset ha (singleton_subset_iff.2 hb)
      · intro j _ hj
        rw [mem_insert, mem_singleton, not_or] at hj
        simp [hZdef, hj.1, hj.2]
    rw [FirstInsertion, e, sub_eq_zero]
  have lev : ∀ (c : ℤ) (d : Fin (N + 1)), d ∈ S → (∀ j, Z j = c ↔ j = d) →
      level S Z c = {d.val} := by
    intro c d hd h
    ext k
    rw [mem_level, mem_singleton]
    constructor
    · rintro ⟨j, -, hj, rfl⟩
      rw [(h j).1 hj]
    · rintro rfl
      exact ⟨d, hd, (h d).2 rfl, rfl⟩
  have la : level S Z 1 = {a.val} := lev 1 a ha fun j => by
    simp only [hZdef]
    split_ifs with h1 h2 <;> simp [h1]
  have lb : level S Z (-1) = {b.val} := lev (-1) b hb fun j => by
    simp only [hZdef]
    split_ifs with h1 h2
    · subst h1
      simp [hab]
    · simp [h2]
    · simp [h2]
  constructor
  · intro hco
    have mem : ∀ (c : Fin (N + 1)) (hc : c ∈ S) (k : ℕ),
        k ∈ ({c.val} : Finset ℕ) ↔ ∃ s : S, s.1 = c ∧ s.1.val = k := fun c hc k => by
      rw [mem_singleton]
      exact ⟨fun h => ⟨⟨c, hc⟩, rfl, h.symm⟩, fun ⟨s, h1, h2⟩ => h2 ▸ h1 ▸ rfl⟩
    have h := (sign_direct_common_colors hE (isConnectedSkew_installed hE na)
      (isConnectedSkew_installed hE nb) hNE ((span_installed hE na).trans hNE)
      ((span_installed hE nb).trans hNE) hAB hSm hN0 (fun s => s.1 = a) (fun s => s.1 = b)
      (fun k => (mem_boundaryX_installed hE na k).trans (or_congr_right (mem a ha k)))
      (fun k => (mem_boundaryY_installed hE na k).trans (or_congr_right (mem a ha k)))
      (fun k => (mem_boundaryX_installed hE nb k).trans (or_congr_right (mem b hb k)))
      (fun k => (mem_boundaryY_installed hE nb k).trans (or_congr_right (mem b hb k))) hco).1
    refine (value _ fun s => ?_).1 h
    congr 1
    simp only [colorDifference, dite_eq_left s.2, hZdef]
    by_cases h1 : s.1 = a
    · simp [h1, hab]
    · by_cases h2 : s.1 = b <;> simp [h1, h2, hab.symm]
  · intro h
    obtain ⟨-, -, e, -⟩ := sign_opposite_installed hE hNE hN0 hAB hSm Z hZ
      ((value _ fun _ => rfl).2 h)
    rwa [la, lb] at e

/-! ### Symmetric pure words -/

/-- The word is **symmetric**: the fall set is the reflection of the rise set. -/
def IsSymmetric (E : Diagram) (N : ℕ) : Prop :=
  ∀ k ≤ N, k ∈ boundaryX E ↔ N - k ∈ boundaryY E

theorem uA_eq_of_boundary {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hspan : span A = span B) (hX : boundaryX A = boundaryX B)
    (hY : boundaryY A = boundaryY B) : uA hB = uA hA := by
  obtain ⟨T⟩ := nonempty_seats hA
  have h := isInput_uA hB
  rw [uA_eq_input hA T]
  exact T.eq_input ⟨fun k hk => h.support k (hY ▸ hk), h.head,
    fun k hk hne => h.test k (hX ▸ hk) (hspan ▸ hne)⟩

/-- On a symmetric word the turn ratio is one. -/
theorem reflectedRatio_eq_one (hE : IsConnectedSkew E) (hNE : span E = N)
    (hs : IsSymmetric E N) : reflectedRatio hE = 1 := by
  have le : ∀ {k}, k ∈ boundaryX E ∨ k ∈ boundaryY E → k ≤ N := fun h =>
    h.elim (fun h => hNE ▸ (mem_boundaryX_iff.1 h).1) fun h => hNE ▸ (mem_boundaryY_iff.1 h).1
  have hX : boundaryX E = boundaryX (rotate E) := by
    ext k
    rw [mem_boundaryX_rotate hE, hNE]
    exact ⟨fun h => ⟨le (.inl h), (hs k (le (.inl h))).1 h⟩, fun h => (hs k h.1).2 h.2⟩
  have hY : boundaryY E = boundaryY (rotate E) := by
    ext k
    rw [mem_boundaryY_rotate hE, hNE]
    constructor
    · intro h
      have hk := le (.inr h)
      refine ⟨hk, (hs (N - k) (Nat.sub_le _ _)).2 ?_⟩
      rwa [Nat.sub_sub_self hk]
    · rintro ⟨hk, h⟩
      have := (hs (N - k) (Nat.sub_le _ _)).1 h
      rwa [Nat.sub_sub_self hk] at this
  have e : uS (isConnectedSkew_rotate hE) = uS hE := by
    unfold uS
    rw [uA_eq_of_boundary hE (isConnectedSkew_rotate hE) span_rotate.symm hX hY]
  rw [reflectedRatio, e, PowerSeries.mul_inv_cancel _ (constantCoeff_uS hE)]

theorem antiBoard_one_mulVec (v : Fin (N + 1) → HField) (i : Fin (N + 1)) :
    (antiBoard N 1 *ᵥ v) i = v i.rev := by
  unfold mulVec dotProduct
  rw [sum_eq_single i.rev]
  · have hi := i.isLt
    simp only [antiBoard, of_apply, Fin.val_rev]
    rw [ite_eq_left (by omega), show N - i.val - (N + 1 - (i.val + 1)) = 0 by omega,
      PowerSeries.coeff_zero_one, one_mul]
  · intro j _ hj
    have hi := i.isLt
    have hj' : j.val ≠ N - i.val := fun h => hj (Fin.ext (by rw [Fin.val_rev]; omega))
    simp only [antiBoard, of_apply]
    split_ifs with h
    · rw [PowerSeries.coeff_one, ite_eq_right (by omega), zero_mul]
    · rw [zero_mul]
  · exact fun h => absurd (mem_univ _) h

/-- On a symmetric word every odd list on the neutral positions satisfies
`eq:first-insertion`. -/
theorem firstInsertion_of_odd (hE : IsConnectedSkew E) (hNE : span E = N)
    (hs : IsSymmetric E N)
    (hSm : ∀ j, j ∈ S ↔ j.val ∉ boundaryY E ∧ j.val ∉ boundaryX E)
    (Z : Fin (N + 1) → ℤ) (hodd : ∀ j, Z j.rev = -Z j) :
    FirstInsertion hE N S fun s => (Z s.1 : ℚ) := by
  have rev : ∀ j : Fin (N + 1), j.rev.val = N - j.val := fun j => by
    rw [Fin.val_rev]; omega
  have closed : ∀ j ∈ S, j.rev ∈ S := by
    intro j hj
    obtain ⟨hY, hX⟩ := (hSm j).1 hj
    have hj' : j.val ≤ N := Nat.lt_succ_iff.1 j.isLt
    refine (hSm _).2 ⟨fun h => hX ?_, fun h => hY ?_⟩
    · rw [rev] at h
      exact (hs _ hj').2 h
    · rw [rev] at h
      have := (hs _ (Nat.sub_le N j.val)).1 h
      rwa [Nat.sub_sub_self hj'] at this
  set q : Fin (N + 1) → HField := fun j => coeff j.val (signal hE N) with hq
  unfold FirstInsertion
  rw [reflectedRatio_eq_one hE hNE hs]
  have e : ∀ s : S, algebraMap ℚ HField (Z s.1 : ℚ) * coeff s.1.val (signal hE N)
      * (antiBoard N 1 *ᵥ fun j => coeff j.val (signal hE N)) s.1
      = (fun j => (Z j : HField) * q j * q j.rev) s.1 := fun s => by
    rw [antiBoard_one_mulVec, map_intCast]
  rw [sum_congr rfl fun s _ => e s, sum_coe_sort S fun j => (Z j : HField) * q j * q j.rev]
  have neg : ∑ j ∈ S, (Z j : HField) * q j * q j.rev
      = -∑ j ∈ S, (Z j : HField) * q j * q j.rev := by
    conv_lhs => rw [← sum_nbij' (s := S) (t := S) (f := fun j => (Z j.rev : HField) * q j.rev
      * q j.rev.rev) (g := fun j => (Z j : HField) * q j * q j.rev) Fin.rev Fin.rev closed closed
      (fun j _ => Fin.rev_rev j) (fun j _ => Fin.rev_rev j) (fun _ _ => rfl)]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hodd, Fin.rev_rev, Int.cast_neg]
    ring
  have : (2 : HField) * ∑ j ∈ S, (Z j : HField) * q j * q j.rev = 0 := by
    linear_combination neg
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero

/-! ### The setting of `eq:complementary-test` -/

/-- The setting of `lem:complementary-sites`: a symmetric pure word `E` of span `N`, its neutral
positions `S`, a nonempty odd signed indicator `Y` on them, and two distinct complementary
vacancies `j`, `j.rev = N - j` outside its support. -/
structure ComplementarySetting (E : Diagram) (N : ℕ) (S : Finset (Fin (N + 1)))
    (Y : Fin (N + 1) → ℤ) (j : Fin (N + 1)) : Prop where
  conn : IsConnectedSkew E
  span_eq : span E = N
  pos : 0 < N
  pure : Disjoint (boundaryY E) (boundaryX E)
  symm : IsSymmetric E N
  neutral : ∀ k, k ∈ S ↔ k.val ∉ boundaryY E ∧ k.val ∉ boundaryX E
  signed : ∀ k, Y k = 0 ∨ Y k = 1 ∨ Y k = -1
  support : ∀ k, Y k ≠ 0 → k ∈ S
  nonempty : ∃ k, Y k ≠ 0
  odd : ∀ k, Y k.rev = -Y k
  mem : j ∈ S
  outside : Y j = 0
  distinct : j ≠ j.rev

/-- **The statement of `eq:complementary-test`** (not proved): with `y = v_Y` and `D = E + Y_+`,
`Q[j] (Qy)[N - j] = Q[N - j] (Qy)[j]` if and only if `s_{D + j} = s_{D + (N - j)}`. -/
def ComplementaryTest : Prop :=
  ∀ (E : Diagram) (N : ℕ) (S : Finset (Fin (N + 1))) (Y : Fin (N + 1) → ℤ) (j : Fin (N + 1))
    (h : ComplementarySetting E N S Y j) (y : PowerSeries HField),
    IsMotion h.conn N (signAt S Y) y →
      (coeff j.val (signal h.conn N) * coeff j.rev.val (signal h.conn N * y)
          = coeff j.rev.val (signal h.conn N) * coeff j.val (signal h.conn N * y)
        ↔ cellSchur (installed E (insert j.val (level S Y 1)))
          = cellSchur (installed E (insert j.rev.val (level S Y 1))))

/-- In the setting the motion `v_Y` exists. -/
theorem ComplementarySetting.exists_motion {Y : Fin (N + 1) → ℤ} {j : Fin (N + 1)}
    (h : ComplementarySetting E N S Y j) :
    ∃ y, IsMotion h.conn N (signAt S Y) y := by
  have hI := firstInsertion_of_odd h.conn h.span_eq h.symm h.neutral Y h.odd
  obtain ⟨-, -, x, hx, -⟩ := sign_direct_installed h.conn h.span_eq h.pos h.pure h.neutral Y
    (fun k _ => h.signed k) hI
  exact ⟨x, hx⟩

end

/-! ### An instance of the setting -/

namespace ComplementaryInstance

/-- The row of five cells. -/
def E : Diagram := fromBits 5 (fun _ => 0) (fun _ => 0)

/-- Its neutral positions. -/
def S : Finset (Fin 6) := {1, 2, 3, 4}

/-- The odd list `+1` at `1`, `-1` at `4`. -/
def Y (k : Fin 6) : ℤ := if k = 1 then 1 else if k = 4 then -1 else 0

theorem setting : ComplementarySetting E 5 S Y 2 := by
  have hb : IsBitData 5 (fun _ => 0) (fun _ => 0) := by
    refine ⟨by omega, fun _ _ _ => ⟨.inl rfl, .inl rfl⟩, fun k _ => ?_, ?_⟩ <;>
      simp [heightWord]
  have hX : boundaryX E = {5} := by decide
  have hY : boundaryY E = {0} := by decide
  refine
    { conn := isConnectedSkew_fromBits hb
      span_eq := span_fromBits hb
      pos := by omega
      pure := by rw [hX, hY]; decide
      symm := fun k hk => ?_
      neutral := fun k => ?_
      signed := by unfold Y; decide
      support := by unfold Y S; decide
      nonempty := ⟨1, by decide⟩
      odd := by unfold Y; decide
      mem := by decide
      outside := by decide
      distinct := by decide }
  · rw [hX, hY, mem_singleton, mem_singleton]
    omega
  · rw [hX, hY]
    revert k
    decide

end ComplementaryInstance

end SkewExistenceAyb
