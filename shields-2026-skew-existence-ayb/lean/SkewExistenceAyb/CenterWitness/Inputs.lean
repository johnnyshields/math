/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CenterWitness.Diagrams

/-!
# The inputs of `om.E` and of its turn

The proper tests of the two inputs through the row `11` are triangular: each introduces one
new value, with pivot `1` or `h₁`.  The same tests differentiated give the derivatives.

Also the facts about derivative series and translates used by both instances.
-/

namespace SkewExistenceAyb.CenterWitness

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.CellsSec Finset
  SkewExistenceAyb.Clocks.CenterAux SkewExistenceAyb.Clocks.CenterLists
open PowerSeries (coeff)

theorem hA : IsConnectedSkew auxOuter := auxOuter_connected

theorem hAr : IsConnectedSkew (SkewGluing.rotate auxOuter) := isConnectedSkew_rotate hA

theorem hT : IsConnectedSkew outerT := outerT_connected

/-- The derivative of a proper test. -/
theorem heat_dh {u : ℕ → HField} {x : ℕ} (e : heat u x = 0) (ℓ : ℕ+) :
    heat (fun j => dh ℓ (u j)) x = -(if (ℓ : ℕ) ≤ x then u (x - ℓ) else 0) := by
  have d := congrArg (dh ℓ) e
  rw [dh_zero, heat, dh_sum] at d
  simp only [dh_mul, dh_hK, sum_add_distrib] at d
  have s : ∑ j ∈ range (x + 1), (if x - j = (ℓ : ℕ) then (1 : HField) else 0) * u j
      = if (ℓ : ℕ) ≤ x then u (x - ℓ) else 0 := by
    have l0 := ℓ.pos
    split_ifs with h
    · rw [sum_eq_single (x - ℓ)]
      · rw [ite_eq_left (by omega), one_mul]
      · intro j hj ne
        rw [mem_range] at hj
        rw [ite_eq_right (by omega), zero_mul]
      · exact fun h' => absurd (mem_range.2 (by omega)) h'
    · refine sum_eq_zero fun j _ => ?_
      rw [ite_eq_right (by omega), zero_mul]
  rw [s] at d
  rw [heat]
  exact eq_neg_of_add_eq_zero_right d

theorem hK_zero : hK 0 = 1 := by simp [hK]

theorem hK_one_ne : hK 1 ≠ 0 := by
  intro h
  have := congrArg (dh 1) h
  rw [dh_hK, dh_zero] at this
  simp at this

/-! ## The two inputs -/

theorem connA : IsConnectedSkew (om.compose cell) := om_legal.isConnectedSkew_compose cell_connected

theorem connB : IsConnectedSkew (om.rotate.compose cell) :=
  (MarkedInner.isLegal_rotate om_legal).isConnectedSkew_compose cell_connected

/-- The input of `om.E`. -/
noncomputable def a : ℕ → HField := uA connA

/-- The input of the turn of `om.E`. -/
noncomputable def b : ℕ → HField := uA connB

theorem a_zero : a 0 = 1 := (isInput_uA connA).head
theorem b_zero : b 0 = 1 := (isInput_uA connB).head


theorem a_supp : a 3 = 0 ∧ a 9 = 0 := by
  constructor <;> refine (isInput_uA connA).support _ ?_ <;> rw [om_compose_cell] <;>
    decide +kernel

theorem b_supp : b 5 = 0 := by
  refine (isInput_uA connB).support _ ?_
  rw [om_rotate_compose_cell]
  decide +kernel

theorem a_test (x : ℕ) (hx : x ∈ boundaryX om.E) (ne : x ≠ span om.E) : heat a x = 0 :=
  (isInput_uA connA).test x (by rwa [om_compose_cell]) (by rwa [om_compose_cell])

theorem b_test (x : ℕ) (hx : x ∈ boundaryX om.rotate.E) (ne : x ≠ span om.rotate.E) :
    heat b x = 0 :=
  (isInput_uA connB).test x (by rwa [om_rotate_compose_cell])
    (by rwa [om_rotate_compose_cell])

theorem ta (x : ℕ) (hx : x ∈ ({1, 3, 4, 5, 6, 7, 9, 10} : Finset ℕ)) : heat a x = 0 := by
  have : ∀ y ∈ ({1, 3, 4, 5, 6, 7, 9, 10} : Finset ℕ), y ∈ boundaryX om.E ∧ y ≠ span om.E := by
    decide +kernel
  exact a_test x (this x hx).1 (this x hx).2

theorem tb (x : ℕ) (hx : x ∈ ({1, 2, 3, 5, 6, 7, 8, 9, 11} : Finset ℕ)) : heat b x = 0 := by
  have : ∀ y ∈ ({1, 2, 3, 5, 6, 7, 8, 9, 11} : Finset ℕ),
      y ∈ boundaryX om.rotate.E ∧ y ≠ span om.rotate.E := by
    decide +kernel
  exact b_test x (this x hx).1 (this x hx).2

/-! ## The derivative of an input as a series -/

theorem q_rec {A : Diagram} (hA : IsConnectedSkew A) (ℓ : ℕ+) (n : ℕ) :
    dh ℓ (uA hA n) = ∑ k ∈ range (n + 1), coeff k (qS hA ℓ) * uA hA (n - k) := by
  have e : qS hA ℓ * uS hA = dS ℓ (uS hA) := by
    rw [qS, mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_uS hA),
      mul_one]
  have c := congrArg (coeff n) e
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at c
  simpa [uS, dS] using c.symm

theorem q_zero {A : Diagram} (hA : IsConnectedSkew A) (ℓ : ℕ+) : coeff 0 (qS hA ℓ) = 0 := by
  have h := q_rec hA ℓ 0
  have u0 : uA hA 0 = 1 := (isInput_uA hA).head
  rw [sum_range_one, u0, dh_one, mul_one] at h
  exact h.symm

/-- The derivative series depends on the input through its own degree only. -/
theorem q_congr {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (ℓ : ℕ+)
    {n : ℕ} (h : ∀ k ≤ n, uA hA k = uA hB k) : coeff n (qS hA ℓ) = coeff n (qS hB ℓ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have x := q_rec hA ℓ n
    have y := q_rec hB ℓ n
    have uA0 : uA hA 0 = 1 := (isInput_uA hA).head
    have uB0 : uA hB 0 = 1 := (isInput_uA hB).head
    rw [sum_range_succ, Nat.sub_self, uA0, mul_one] at x
    rw [sum_range_succ, Nat.sub_self, uB0, mul_one, ← h n le_rfl] at y
    have s : ∑ k ∈ range n, coeff k (qS hA ℓ) * uA hA (n - k)
        = ∑ k ∈ range n, coeff k (qS hB ℓ) * uA hB (n - k) := by
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [ih k hk fun j hj => h j (by omega), h (n - k) (by omega)]
    rw [s] at x
    exact add_left_cancel (x.symm.trans y)

/-- The derivative series of `a` and `b`. -/
noncomputable def qa (ℓ : ℕ+) (n : ℕ) : HField := coeff n (qS connA ℓ)
noncomputable def qb (ℓ : ℕ+) (n : ℕ) : HField := coeff n (qS connB ℓ)

/-- The row `n` of the comparison of `b` with `a`, differentiated by `h_ℓ`. -/
noncomputable def R (n : ℕ) (ℓ : ℕ+) : HField := qb ℓ n - qa ℓ n

/-- `X` depends on the second word through its input only. -/
theorem xM_congr_right {F G G' : Diagram} {N : ℕ} (h : Coequal F G N) (h' : Coequal F G' N)
    (e : uA h.right = uA h'.right) : h.xM = h'.xM := by
  have dq : h.dQ = h'.dQ := by
    have hi : ∀ (i a : Fin (N + 1)), 0 < (a : ℕ) → h.dQ i a = h'.dQ i a := by
      intro i a a0
      rw [dQ_apply h i a a0, dQ_apply h' i a a0]
      unfold qS uS
      rw [e]
    ext i a
    rcases Nat.eq_zero_or_pos (a : ℕ) with a0 | a0
    swap
    · exact hi i a a0
    have iN : (i : ℕ) ≤ N := by omega
    have z : ∀ {F G : Diagram} (h : Coequal F G N), ∀ c, N < c →
        SkewExistenceAyb.ent h.dQ i c = 0 := fun h c hc => by
      rw [SkewExistenceAyb.ent, dite_eq_right (by omega)]
    have s : SkewExistenceAyb.ent h.dQ i 0 = SkewExistenceAyb.ent h'.dQ i 0 := by
      rw [dQ_zero h iN (z h), dQ_zero h' iN (z h')]
      congr 1
      refine sum_congr rfl fun c _ => ?_
      congr 1
      unfold SkewExistenceAyb.ent
      split_ifs with hc
      · exact hi _ _ (Nat.succ_pos c)
      · rfl
    rw [ent_of_lt _ i.isLt (by omega), ent_of_lt _ i.isLt (by omega)] at s
    have : a = ⟨0, by omega⟩ := Fin.ext a0
    rw [this]
    exact s
  rw [h.xM_eq, h'.xM_eq, dq]

/-- A translate has the same input. -/
theorem uA_translate {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (v : ℤ × ℤ) (e : B = SkewGluing.translate v A) : uA hA = uA hB := by
  subst e
  have s : span A = span (SkewGluing.translate v A) := by
    exact (SkewGluing.span_translate v).symm
  refine SkewExistenceAyb.uA_congr hA hB s fun k hk => ?_
  exact ⟨wordX_translate hA v hk, wordY_translate hA v hk⟩

end SkewExistenceAyb.CenterWitness
