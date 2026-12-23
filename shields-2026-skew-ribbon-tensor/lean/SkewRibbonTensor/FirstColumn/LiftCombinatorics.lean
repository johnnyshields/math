/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.TruncSeries

/-!
# Transition states and punctured cyclic Cayley graphs

The finite-state classification and connectivity used by `subsec:lift`.
-/

namespace SkewRibbonTensor.FirstColumn

open Finset

/-! ### Transition function and finite-state classification (`subsec:lift`) -/

section StateClassification

/-- Map `Bool` to `ℤ` (`false ↦ 0`, `true ↦ 1`). -/
def boolToInt (b : Bool) : ℤ := if b then 1 else 0

/-- State invariant `ρ(α, β, c) = (1 + c)(1 + β - α)`. -/
def stateRho (q : Bool × Bool × Bool) : ℤ :=
  (1 + boolToInt q.2.2) * (1 + boolToInt q.2.1 - boolToInt q.1)

/-- Transition entry `λ(q, q')` of `𝒦₁` (`subsec:lift`). -/
def transLambda (q q' : Bool × Bool × Bool) : ℤ :=
  (boolToInt q'.2.1 * (1 + boolToInt q.2.1) - boolToInt q.1 * (1 + boolToInt q'.1) + 2) *
      (1 + boolToInt q.2.2) +
    (1 + boolToInt q'.2.1 - boolToInt q'.1) * (1 + boolToInt q'.2.2 * boolToInt q.2.2)

private lemma trans_triple :
    ∀ a b c : Bool × Bool × Bool,
      stateRho a ≠ 0 → stateRho a = stateRho b → stateRho b = stateRho c →
      transLambda a b = transLambda b c →
      (a.2.1 = b.2.1 ∧ b.2.1 = c.2.1) ∨
        (a = (false, false, true) ∧ b = (true, true, true) ∧ c = (false, true, false)) := by
  decide

private lemma trans_no_left_ext :
    ∀ d : Bool × Bool × Bool, stateRho d = 2 →
      transLambda d (false, false, true) ≠
        transLambda (false, false, true) (true, true, true) := by
  decide

private lemma trans_no_right_ext :
    ∀ d : Bool × Bool × Bool, stateRho d = 2 →
      transLambda (true, true, true) (false, true, false) ≠
        transLambda (false, true, false) d := by
  decide

/-- Finite-state transition classification (`subsec:lift`): on a path of length `n ≥ 3` with
constant nonzero `ρ` and constant transitions `λ(q_i, q_{i+1})`, either `β` is constant or
`n = 3` with `β = 011` and `α = 010`. -/
theorem lift_state_classification {n : ℕ} (hn : 3 ≤ n)
    (q : Fin n → Bool × Bool × Bool) (ρ : ℤ) (hρ0 : ρ ≠ 0)
    (hρ : ∀ i : Fin n, stateRho (q i) = ρ)
    (htrans : ∀ i j : ℕ, ∀ (hi : i + 1 < n) (hj : j + 1 < n),
      transLambda (q ⟨i, by omega⟩) (q ⟨i + 1, hi⟩) =
        transLambda (q ⟨j, by omega⟩) (q ⟨j + 1, hj⟩)) :
    (∀ i j : Fin n, (q i).2.1 = (q j).2.1) ∨
      (n = 3 ∧
        (q ⟨0, by omega⟩).2.1 = false ∧ (q ⟨1, by omega⟩).2.1 = true ∧
          (q ⟨2, by omega⟩).2.1 = true ∧
        (q ⟨0, by omega⟩).1 = false ∧ (q ⟨1, by omega⟩).1 = true ∧
          (q ⟨2, by omega⟩).1 = false) := by
  have htriple : ∀ i : ℕ, ∀ hi : i + 2 < n,
      (q ⟨i, by omega⟩).2.1 = (q ⟨i + 1, by omega⟩).2.1 ∧
        (q ⟨i + 1, by omega⟩).2.1 = (q ⟨i + 2, hi⟩).2.1 ∨
      (q ⟨i, by omega⟩ = (false, false, true) ∧
        q ⟨i + 1, by omega⟩ = (true, true, true) ∧
        q ⟨i + 2, hi⟩ = (false, true, false)) := by
    intro i hi
    refine trans_triple (q ⟨i, by omega⟩) (q ⟨i + 1, by omega⟩) (q ⟨i + 2, hi⟩)
      (by rw [hρ]; exact hρ0) (by rw [hρ, hρ]) (by rw [hρ, hρ]) ?_
    exact htrans i (i + 1) (by omega) hi
  by_cases hn3 : n = 3
  · subst hn3
    rcases htriple 0 (by omega) with ⟨h01, h12⟩ | ⟨h0, h1, h2⟩
    · left
      intro i j
      fin_cases i <;> fin_cases j <;> simp_all
    · exact Or.inr ⟨rfl, congrArg (·.2.1) h0, congrArg (·.2.1) h1, congrArg (·.2.1) h2,
        congrArg Prod.fst h0, congrArg Prod.fst h1, congrArg Prod.fst h2⟩
  · left
    have hn4 : 4 ≤ n := by omega
    have hstep : ∀ i : ℕ, ∀ hi : i + 2 < n,
        (q ⟨i, by omega⟩).2.1 = (q ⟨i + 1, by omega⟩).2.1 ∧
          (q ⟨i + 1, by omega⟩).2.1 = (q ⟨i + 2, hi⟩).2.1 := by
      intro i hi
      rcases htriple i hi with h | ⟨h0, h1, h2⟩
      · exact h
      · exfalso
        have hρ2 : ρ = 2 := by
          have := hρ ⟨i, by omega⟩
          rw [h0] at this
          exact this.symm
        by_cases hi0 : 0 < i
        · have hd : stateRho (q ⟨i - 1, by omega⟩) = 2 := by rw [hρ, hρ2]
          have htr := htrans (i - 1) i (by omega) (by omega)
          have heq : (⟨i - 1 + 1, by omega⟩ : Fin n) = ⟨i, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [heq, h0, h1] at htr
          exact trans_no_left_ext (q ⟨i - 1, by omega⟩) hd htr
        · have hi3 : i + 3 < n := by omega
          have hd : stateRho (q ⟨i + 3, hi3⟩) = 2 := by rw [hρ, hρ2]
          have htr := htrans (i + 1) (i + 2) (by omega) hi3
          rw [h1, h2] at htr
          exact trans_no_right_ext (q ⟨i + 3, hi3⟩) hd htr
    have hchain : ∀ k : ℕ, ∀ hk : k < n, (q ⟨k, hk⟩).2.1 = (q ⟨0, by omega⟩).2.1 := by
      intro k hk; induction k with
      | zero => rfl
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; exact (hstep 0 (by omega)).1.symm
        · have hv : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
          have hv' : k - 1 + 2 = k + 1 := congrArg Nat.succ hv
          have h12 := (hstep (k - 1) (by rwa [hv'] : k - 1 + 2 < n)).2
          have heq1 : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ := Fin.ext hv
          have heq2 : (⟨k - 1 + 2, by omega⟩ : Fin n) = ⟨k + 1, hk⟩ := Fin.ext hv'
          rw [heq1, heq2] at h12
          exact h12.symm.trans (ih (by omega))
    intro i j; rw [hchain i.val i.isLt, hchain j.val j.isLt]

end StateClassification

/-! ### Punctured Cayley graph connectivity (`subsec:lift`) -/

section PuncturedCayley

/-- Undirected adjacency on `{0, ..., n - 2}` induced by steps in `S'`. -/
def PuncturedAdj (n : ℕ) (S' : Finset ℕ) (i j : Fin (n - 1)) : Prop :=
  ∃ k ∈ S', i.val + k = j.val ∨ j.val + k = i.val

private lemma reach_reverse {α : Type*} {adj : α → α → Prop}
    (hsymm : ∀ i j, adj i j → adj j i) {i j : α} (h : Relation.ReflTransGen adj i j) :
    Relation.ReflTransGen adj j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (hsymm _ _ hstep) ih

private lemma puncturedAdj_symm {n : ℕ} {S' : Finset ℕ} {i j : Fin (n - 1)} :
    PuncturedAdj n S' i j → PuncturedAdj n S' j i := by
  rintro ⟨k, hk, h | h⟩
  · exact ⟨k, hk, Or.inr h⟩
  · exact ⟨k, hk, Or.inl h⟩

private def zAdj (n : ℕ) (S' : Finset ℕ) (x y : ZMod n) : Prop :=
  ∃ k ∈ S', y = x + (k : ZMod n)

private lemma zAdj_symm {n : ℕ} {S' : Finset ℕ}
    (hS'_sub : S' ⊆ Finset.Ioo 0 n) (hS'_sym : ∀ k, k ∈ S' ↔ n - k ∈ S')
    {x y : ZMod n} : zAdj n S' x y → zAdj n S' y x := by
  rintro ⟨k, hk, rfl⟩
  have hk_lt : k < n := (Finset.mem_Ioo.mp (hS'_sub hk)).2
  refine ⟨n - k, (hS'_sym k).mp hk, ?_⟩
  have hcast : ((n - k : ℕ) : ZMod n) = -(k : ZMod n) := by
    rw [Nat.cast_sub hk_lt.le, ZMod.natCast_self, zero_sub]
  rw [hcast, add_neg_cancel_right]

private lemma zAdj_translate {n : ℕ} {S' : Finset ℕ} (c : ZMod n)
    {x y : ZMod n} : zAdj n S' x y → zAdj n S' (c + x) (c + y)
  | ⟨k, hk, h⟩ => ⟨k, hk, by rw [h]; ring⟩

private lemma zReach_translate {n : ℕ} {S' : Finset ℕ} (c : ZMod n)
    {x y : ZMod n} (h : Relation.ReflTransGen (zAdj n S') x y) :
    Relation.ReflTransGen (zAdj n S') (c + x) (c + y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (zAdj_translate c hstep)

private lemma zReach_connected {n : ℕ} {S' : Finset ℕ} (hn : 0 < n)
    (hS'_sub : S' ⊆ Finset.Ioo 0 n) (hS'_sym : ∀ k, k ∈ S' ↔ n - k ∈ S')
    (hS'_gcd : Nat.gcd n (S'.gcd id) = 1) (x : ZMod n) :
    Relation.ReflTransGen (zAdj n S') 0 x := by
  let C : AddSubgroup (ZMod n) :=
    { carrier := {y | Relation.ReflTransGen (zAdj n S') 0 y}
      zero_mem' := Relation.ReflTransGen.refl
      add_mem' := by
        intro a b ha hb
        have h := zReach_translate a hb
        rw [add_zero] at h
        exact Relation.ReflTransGen.trans ha h
      neg_mem' := by
        intro a ha
        have hsym : Relation.ReflTransGen (zAdj n S') a 0 :=
          reach_reverse (fun _ _ h => zAdj_symm hS'_sub hS'_sym h) ha
        have h := zReach_translate (-a) hsym
        rw [neg_add_cancel, add_zero] at h
        exact h }
  have hk_mem : ∀ k ∈ S', (k : ZMod n) ∈ C := by
    intro k hk
    exact Relation.ReflTransGen.single ⟨k, hk, (zero_add _).symm⟩
  have hmem_gcd {a b : ℕ} (ha : (a : ZMod n) ∈ C) (hb : (b : ZMod n) ∈ C) :
      ((Nat.gcd a b : ℕ) : ZMod n) ∈ C := by
    have hz := congrArg (Int.cast : ℤ → ZMod n) (Nat.gcd_eq_gcd_ab a b)
    push_cast at hz
    have hcast : ((Nat.gcd a b : ℕ) : ZMod n) =
        Nat.gcdA a b • (a : ZMod n) + Nat.gcdB a b • (b : ZMod n) := by
      simpa only [zsmul_eq_mul, mul_comm] using hz
    rw [hcast]
    exact C.add_mem (C.zsmul_mem ha _) (C.zsmul_mem hb _)
  have hgcd_mem : ∀ T : Finset ℕ,
      (∀ k ∈ T, (k : ZMod n) ∈ C) → ((T.gcd id : ℕ) : ZMod n) ∈ C := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert a T ha ih =>
      intro hT
      rw [Finset.gcd_insert]
      exact hmem_gcd (hT a (Finset.mem_insert_self a T))
        (ih fun k hk => hT k (Finset.mem_insert_of_mem hk))
  have hn_mem : (n : ZMod n) ∈ C := by
    rw [ZMod.natCast_self]
    exact C.zero_mem
  have h1_mem : (1 : ZMod n) ∈ C := by
    simpa only [hS'_gcd, Nat.cast_one] using hmem_gcd hn_mem (hgcd_mem S' hk_mem)
  have hnat : ∀ r : ℕ, (r : ZMod n) ∈ C := by
    intro r
    induction r with
    | zero => simp
    | succ r ih => simpa [Nat.cast_succ] using C.add_mem ih h1_mem
  have : NeZero n := ⟨hn.ne'⟩
  have hx := hnat x.val
  rwa [ZMod.natCast_zmod_val] at hx

private inductive ZPath (n : ℕ) (S' : Finset ℕ) : ZMod n → ZMod n → ℕ → Prop
  | refl (x : ZMod n) : ZPath n S' x x 0
  | step {x y z : ZMod n} {d : ℕ} :
      ZPath n S' x y d → zAdj n S' y z → ZPath n S' x z (d + 1)

private lemma zPath_zero_ends {n : ℕ} {S' : Finset ℕ} {x y : ZMod n} (h : ZPath n S' x y 0) :
    x = y := by
  cases h
  rfl

private lemma zPath_translate {n : ℕ} {S' : Finset ℕ} (c : ZMod n)
    {x y : ZMod n} {d : ℕ} (h : ZPath n S' x y d) : ZPath n S' (c + x) (c + y) d := by
  induction h with
  | refl => exact ZPath.refl _
  | step _ hadj ih => exact ZPath.step ih (zAdj_translate c hadj)

private lemma zPath_of_reflTransGen {n : ℕ} {S' : Finset ℕ} {x y : ZMod n}
    (h : Relation.ReflTransGen (zAdj n S') x y) : ∃ d, ZPath n S' x y d := by
  induction h with
  | refl => exact ⟨0, ZPath.refl x⟩
  | tail _ hstep ih => obtain ⟨d, hd⟩ := ih; exact ⟨d + 1, ZPath.step hd hstep⟩

private lemma zPath_avoid_to_punctured {n : ℕ} {S' : Finset ℕ} (hn : 3 ≤ n)
    (hS'_sub : S' ⊆ Finset.Ioo 0 n) (hS'_sym : ∀ k, k ∈ S' ↔ n - k ∈ S')
    {r y : ZMod n} {d : ℕ} (hpath : ZPath n S' r y d)
    (h_avoid : ∀ z, (∃ d', d' ≤ d ∧ ZPath n S' r z d' ∧ ZPath n S' z y (d - d')) →
      z ≠ ((n - 1 : ℕ) : ZMod n))
    (hr_ne : r ≠ ((n - 1 : ℕ) : ZMod n))
    (hy_ne : y ≠ ((n - 1 : ℕ) : ZMod n)) :
    Relation.ReflTransGen (PuncturedAdj n S')
      ⟨r.val, by
        have : NeZero n := ⟨by omega⟩; have := ZMod.val_lt r
        have : r.val ≠ n - 1 := fun h => hr_ne (by rw [← ZMod.natCast_zmod_val r, h]); omega⟩
      ⟨y.val, by
        have : NeZero n := ⟨by omega⟩; have := ZMod.val_lt y
        have : y.val ≠ n - 1 := fun h => hy_ne (by rw [← ZMod.natCast_zmod_val y, h]); omega⟩ := by
  have : NeZero n := ⟨by omega⟩
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | @step x z d' hxz hzy ih =>
    have hx_ne : x ≠ ((n - 1 : ℕ) : ZMod n) :=
      h_avoid x ⟨d', Nat.le_succ d', hxz, by
        simpa only [Nat.add_sub_cancel_left, Nat.zero_add] using ZPath.step (ZPath.refl x) hzy⟩
    have ih' := ih (fun w ⟨dw, hdw, h1, h2⟩ => h_avoid w ⟨dw, by omega, h1, by
      rw [show d' + 1 - dw = (d' - dw) + 1 by omega]; exact ZPath.step h2 hzy⟩) hx_ne
    refine Relation.ReflTransGen.tail ih' ?_
    rcases hzy with ⟨k, hk, rfl⟩
    have hk_lt : k < n := (Finset.mem_Ioo.mp (hS'_sub hk)).2
    have hx_lt : x.val < n - 1 := by
      have := ZMod.val_lt x
      have : x.val ≠ n - 1 := fun h => hx_ne (by rw [← ZMod.natCast_zmod_val x, h]); omega
    have hz_lt : (x + (k : ZMod n)).val < n - 1 := by
      have := ZMod.val_lt (x + (k : ZMod n))
      have : (x + (k : ZMod n)).val ≠ n - 1 :=
        fun h => hy_ne (by rw [← ZMod.natCast_zmod_val (x + (k : ZMod n)), h]); omega
    have hval : (x + (k : ZMod n)).val = (x.val + k) % n := by
      rw [ZMod.val_add, ZMod.val_natCast_of_lt hk_lt]
    by_cases hsum : x.val + k < n
    · rw [Nat.mod_eq_of_lt hsum] at hval; exact ⟨k, hk, Or.inl hval.symm⟩
    · have hlt2 : x.val + k - n < n := by omega
      rw [Nat.mod_eq_sub_mod (by omega : n ≤ x.val + k), Nat.mod_eq_of_lt hlt2] at hval
      exact ⟨n - k, (hS'_sym k).mp hk, Or.inr (by dsimp only; omega)⟩

/-- The punctured Cayley graph on `{0, ..., n - 2}` with step set `S'` is connected.
**Differs from the paper's route.** Translate a farthest vertex to the puncture and use shortest
paths to the other vertices, instead of deleting a translated spanning-tree leaf. -/
theorem cayley_punctured_connected {n : ℕ} {S' : Finset ℕ} (hn : 3 ≤ n)
    (hS'_sub : S' ⊆ Finset.Ioo 0 n) (hS'_ne : S'.Nonempty)
    (hS'_sym : ∀ k, k ∈ S' ↔ n - k ∈ S') (hS'_gcd : Nat.gcd n (S'.gcd id) = 1) :
    ∀ i j : Fin (n - 1), Relation.ReflTransGen (PuncturedAdj n S') i j := by
  have : NeZero n := ⟨by omega⟩
  have hdist : ∀ x : ZMod n, ∃ d, ZPath n S' 0 x d ∧ ∀ d', ZPath n S' 0 x d' → d ≤ d' := by
    intro x
    obtain ⟨d0, hd0⟩ :=
      zPath_of_reflTransGen (zReach_connected (by omega) hS'_sub hS'_sym hS'_gcd x)
    classical
    let s : Finset ℕ := (Finset.range (d0 + 1)).filter fun d => ZPath n S' 0 x d
    have hs_ne : s.Nonempty := ⟨d0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hd0⟩⟩
    have hm := Finset.mem_filter.mp (Finset.min'_mem s hs_ne)
    refine ⟨s.min' hs_ne, hm.2, fun d' hd' => ?_⟩
    by_cases hle : d' ≤ d0
    · exact Finset.min'_le s d' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hd'⟩)
    · have := Finset.mem_range.mp hm.1; omega
  choose dist hdist_path hdist_min using hdist
  obtain ⟨v, _, hv_eq⟩ := Finset.mem_image.mp (Finset.max'_mem (Finset.univ.image dist) (by simp))
  have hv_max : ∀ x : ZMod n, dist x ≤ dist v := fun x => by
    rw [hv_eq]; exact Finset.le_max' _ _ (Finset.mem_image_of_mem dist (Finset.mem_univ x))
  have hv_ne0 : v ≠ 0 := by
    intro hv0
    obtain ⟨k, hk⟩ := hS'_ne
    have hkI := Finset.mem_Ioo.mp (hS'_sub hk)
    have hdist_zero := Nat.eq_zero_of_le_zero (hdist_min 0 0 (ZPath.refl 0))
    have hk_zero : dist (k : ZMod n) = 0 := Nat.eq_zero_of_le_zero (by
      have hle := hv_max (k : ZMod n)
      rwa [hv0, hdist_zero] at hle)
    have hp := hdist_path (k : ZMod n)
    rw [hk_zero] at hp
    have hv := congrArg ZMod.val (zPath_zero_ends hp)
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt hkI.2] at hv
    exact hkI.1.ne hv
  -- A shortest path through it cannot have a nonempty suffix.
  let r : ZMod n := ((n - 1 : ℕ) : ZMod n) - v
  have hr_ne : r ≠ ((n - 1 : ℕ) : ZMod n) := fun hr => hv_ne0 (by linear_combination -hr)
  have hreach_from_r : ∀ i : Fin (n - 1), Relation.ReflTransGen (PuncturedAdj n S')
      ⟨r.val, by
        have := ZMod.val_lt r
        have : r.val ≠ n - 1 := fun h => hr_ne (by rw [← ZMod.natCast_zmod_val r, h]); omega⟩
      i := by
    intro i; let y : ZMod n := (i.val : ZMod n)
    have hy_ne : y ≠ ((n - 1 : ℕ) : ZMod n) := fun hy => by
      have hval := congrArg ZMod.val hy
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval; omega
    have hpath : ZPath n S' r y (dist (y - r)) := by
      simpa only [add_zero, add_sub_cancel] using zPath_translate r (hdist_path (y - r))
    have h_avoid : ∀ z, (∃ d', d' ≤ dist (y - r) ∧
        ZPath n S' r z d' ∧ ZPath n S' z y (dist (y - r) - d')) → z ≠ ((n - 1 : ℕ) : ZMod n) := by
      rintro z ⟨d', hd', hrz, hzy⟩ hz
      subst z
      have h0v : ZPath n S' 0 v d' := by
        have h1 := zPath_translate (-r) hrz
        have h2 : -r + ((n - 1 : ℕ) : ZMod n) = v := by
          change -(((n - 1 : ℕ) : ZMod n) - v) + ((n - 1 : ℕ) : ZMod n) = v
          rw [neg_sub, sub_add_cancel]
        rwa [neg_add_cancel, h2] at h1
      have hdv := hdist_min v d' h0v; have hle := hv_max (y - r)
      have : dist (y - r) - d' = 0 := by omega
      rw [this] at hzy
      exact hy_ne (zPath_zero_ends hzy).symm
    have hres := zPath_avoid_to_punctured hn hS'_sub hS'_sym hpath h_avoid hr_ne hy_ne
    have hy_val : y.val = i.val := by
      dsimp [y]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rwa [show (⟨y.val, _⟩ : Fin (n - 1)) = i from Fin.ext hy_val] at hres
  intro i j
  exact Relation.ReflTransGen.trans
    (reach_reverse (fun _ _ h => puncturedAdj_symm h) (hreach_from_r i))
    (hreach_from_r j)

/-- Any function on `{0, ..., n - 2}` constant across every `S'`-edge is constant. -/
theorem cayley_punctured_const {n : ℕ} {S' : Finset ℕ} (hn : 3 ≤ n)
    (hS'_sub : S' ⊆ Finset.Ioo 0 n) (hS'_ne : S'.Nonempty)
    (hS'_sym : ∀ k, k ∈ S' ↔ n - k ∈ S') (hS'_gcd : Nat.gcd n (S'.gcd id) = 1)
    {α : Type*} (f : Fin (n - 1) → α)
    (hf : ∀ i : ℕ, ∀ k ∈ S', ∀ hik : i + k + 1 < n,
      f ⟨i, by omega⟩ = f ⟨i + k, by omega⟩) :
    ∀ i j : Fin (n - 1), f i = f j := by
  intro i j
  have hreach := cayley_punctured_connected hn hS'_sub hS'_ne hS'_sym hS'_gcd i j
  induction hreach with
  | refl => rfl
  | @tail a b _ hadj ih =>
    rcases hadj with ⟨k, hk, h1 | h2⟩
    · have hlt : a.val + k + 1 < n := by omega
      have heq := hf a.val k hk hlt
      have hb : b = ⟨a.val + k, by omega⟩ := Fin.ext h1.symm
      rw [ih, heq, ← hb]
    · have hlt : b.val + k + 1 < n := by omega
      have heq := hf b.val k hk hlt
      have ha : a = ⟨b.val + k, by omega⟩ := Fin.ext h2.symm
      rw [ih, ha, ← heq]

end PuncturedCayley

end SkewRibbonTensor.FirstColumn
