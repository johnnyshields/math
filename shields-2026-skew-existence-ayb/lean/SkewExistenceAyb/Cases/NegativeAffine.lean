/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.NegativeLift

/-!
# `eq:affine-lift` at a grade

At a grade `w`, the values of `T^w` at the active sites `j p - (m - n)` exceed the safe value
`T^w(0)` by a multiple of the leading entry `A_j` of the first diagonal, proportional to `j`
(`Data.affine_T`).
-/

namespace SkewExistenceAyb.Induction

open Finset Function SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Layers

namespace Data

variable {X Y : ℕ → ℕ → HField} {m n p q l r t M d : ℕ} {W : ℤ → HField}

/-- The layer of cost zero at the lifts of the first support site is constant. -/
theorem V0_const (D : Data X Y m n p q l r t M) (P : Profile Y m n p q t d W) {k : ℕ}
    (pk : p ∣ k) (kn : k + t < n) : V Y n 0 (n - t - k) = V Y n 0 (n - t) := by
  obtain ⟨-, q0, p0', -⟩ := D.facts
  have t0 : 0 < t := lt_of_lt_of_le q0 D.qt
  have e : ∀ b : ℕ, 0 < b → b < n → V Y n 0 b = W b := fun b b0 bn => by
    unfold V Guard.layer
    rw [ite_eq_left (by omega), Nat.add_zero, P.diag b b0 bn]
  obtain ⟨c, rfl⟩ := pk
  have tn := D.tn
  have p0 := D.guard.p_dvd
  have cp : p ≤ p * c ∨ c = 0 := by
    rcases Nat.eq_zero_or_pos c with z | z
    · exact Or.inr z
    · exact Or.inl (Nat.le_mul_of_pos_right _ z)
  rw [e (n - t - p * c) (by omega) (by omega), e (n - t) (by omega) (by omega)]
  have := P.per.int_mul (-(c : ℤ)) ((n - t : ℕ) : ℤ)
  rw [← this]
  congr 1
  push_cast [Nat.cast_sub (show t ≤ n by omega), Nat.cast_sub (show p * c ≤ n - t by omega)]
  ring

/-- **`eq:affine-lift` at a grade**: the excess of `T^w` at the site `j p - (m - n)` over `T^w(0)`
is `κ j` times the leading entry at `m - j p`. -/
theorem affine_T (D : Data X Y m n p q l r t M) (P : Profile Y m n p q t d W) (r0 : 0 < r)
    {w : ℕ} (wq : w < q) (hw : ¬l ∣ r + w) (IH : Below X Y m n q l r M w) :
    ∃ κ : HField, ∀ j : ℕ, 0 < j → j < m / p →
      T X m n r w (((j * p : ℕ) : ℤ) - (m - n : ℕ)) - T X m n r w 0
        = κ * j * X (m - j * p) (m - (m - j * p)) := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  obtain ⟨C0ne, -, qt⟩ := D.V0_lift
  have nm := D.guard.nm
  have bound := D.bound
  have qtle := D.qt
  have tn := D.tn
  have G := D.guard
  set M0 := m / p with hM0
  have pM : p * M0 = m := Nat.mul_div_cancel' G.p_dvd
  have M3 : 3 ≤ M0 := (Nat.le_div_iff_mul_le p0).2 three
  have t0 : 0 < t := by omega
  set A : ℕ → HField := fun j => X (m - j * p) (m - (m - j * p)) with hA
  set S : Finset ℕ := (range M0).filter (fun j => 0 < j ∧ A j ≠ 0) with hS
  set C0 := V Y n 0 (n - t) with hC0
  set E : ℕ → HField := fun i => V Y n (r + w) (n - t - i * p) / C0 with hE
  set Dd : ℕ → HField := fun j =>
    (T X m n r w (((j * p : ℕ) : ℤ) - (m - n : ℕ)) - T X m n r w 0) / A j with hDd
  have mem : ∀ j, j ∈ S ↔ 0 < j ∧ j < M0 ∧ A j ≠ 0 := fun j => by
    simp only [hS, mem_filter, mem_range]
    tauto
  have jp_le : ∀ j, j < M0 → j * p + p ≤ m := fun j hj => by
    have : (j + 1) * p ≤ M0 * p := Nat.mul_le_mul_right _ hj
    rw [add_mul, one_mul, mul_comm M0 p, pM] at this
    exact this
  have hsym : ∀ j ∈ S, M0 - j ∈ S := by
    intro j hj
    rw [mem] at hj ⊢
    obtain ⟨j0, jM, ne⟩ := hj
    refine ⟨by omega, by omega, ?_⟩
    have e : m - (M0 - j) * p = j * p := by
      rw [Nat.sub_mul, mul_comm M0 p, pM]
      have := jp_le j jM
      omega
    have e2 : m - j * p = (M0 - j) * p := by
      rw [Nat.sub_mul, mul_comm M0 p, pM]
    simp only [hA, e]
    rw [show m - j * p = m - j * p from rfl, G.skX (j * p) (m - j * p)]
    intro z
    apply ne
    simp only [hA]
    have z' : X (m - j * p) (j * p) = 0 := by
      have := neg_eq_zero.1 z
      rwa [show j * p = m - (m - j * p) by have := jp_le j jM; omega] at this ⊢
    rw [show m - (m - j * p) = j * p by have := jp_le j jM; omega]
    exact z'
  have hgcd : Nat.gcd M0 (S.gcd id) = 1 := by
    set g := Nat.gcd M0 (S.gcd id) with hg
    have gM : g ∣ M0 := Nat.gcd_dvd_left _ _
    have gS : ∀ j ∈ S, g ∣ j := fun j hj => (Nat.gcd_dvd_right _ _).trans
      (Finset.gcd_dvd (f := id) hj)
    have sub : AddSubgroup.closure {z : ℤ | ∃ x ≤ m, X x (m - x) ≠ 0 ∧ (x : ℤ) = z}
        ≤ AddSubgroup.zmultiples ((g * p : ℕ) : ℤ) := by
      rw [AddSubgroup.closure_le]
      rintro z ⟨x, xm, ne, rfl⟩
      obtain ⟨c, hc⟩ := G.supp x xm ne
      have c0 : 0 < c := Nat.pos_of_ne_zero fun z => by
        rw [z, mul_zero] at hc
        subst hc
        exact ne (G.rowX _)
      have cM : c < M0 := by
        by_contra h'
        have : m ≤ x := by
          have := Nat.mul_le_mul_left p (show M0 ≤ c by omega)
          omega
        have : x = m := le_antisymm xm this
        subst this
        exact ne (by rw [Nat.sub_self, G.skX, G.rowX, neg_zero])
      have jin : M0 - c ∈ S := by
        rw [mem]
        refine ⟨by omega, by omega, ?_⟩
        simp only [hA]
        have e : m - (M0 - c) * p = x := by
          rw [Nat.sub_mul, mul_comm M0 p, pM, hc, mul_comm]
          have := xm
          omega
        rw [e]
        exact ne
      have gj := gS _ jin
      have gc : g ∣ c := by
        have := Nat.dvd_sub gM gj
        rwa [Nat.sub_sub_self cM.le] at this
      obtain ⟨u, hu⟩ := gc
      change (x : ℤ) ∈ AddSubgroup.zmultiples ((g * p : ℕ) : ℤ)
      rw [AddSubgroup.mem_zmultiples_iff]
      refine ⟨u, ?_⟩
      rw [hc, hu]
      push_cast
      ring
    have pmem : (p : ℤ) ∈ AddSubgroup.zmultiples ((g * p : ℕ) : ℤ) := by
      refine sub ?_
      rw [G.gen]
      exact AddSubgroup.mem_zmultiples _
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 pmem
    have : (g : ℤ) ∣ 1 := by
      simp only [zsmul_eq_mul] at hk
      push_cast at hk
      have h1 : (p : ℤ) * 1 = (p : ℤ) * (k * g) := by linear_combination -hk
      have := mul_left_cancel₀ (by exact_mod_cast p0.ne' : (p : ℤ) ≠ 0) h1
      exact ⟨k, by linarith⟩
    exact Int.natCast_dvd_natCast.1 (by simpa using this) |> Nat.dvd_one.1
  have safeT : ∀ j i : ℕ, j < M0 → i + j < M0 →
      T X m n r w (((j * p : ℕ) : ℤ) - (m - n : ℕ) + ((t + i * p : ℕ) : ℤ)) = T X m n r w 0 := by
    intro j i jM ij
    have b1 := jp_le (i + j) ij
    rw [add_mul] at b1
    refine D.safe_sites P wq hw IH ?_ ?_ ?_ ?_
    · have : (q : ℤ) ∣ ((j * p : ℕ) : ℤ) := by exact_mod_cast (D.qp.mul_left j)
      have h2 : (q : ℤ) ∣ ((m - n : ℕ) : ℤ) := by
        exact_mod_cast Nat.dvd_sub (D.qp.trans G.p_dvd) D.qn
      have h3 : (q : ℤ) ∣ ((t + i * p : ℕ) : ℤ) := by
        exact_mod_cast Nat.dvd_add qt (D.qp.mul_left i)
      exact dvd_add (dvd_sub this h2) h3
    · omega
    · omega
    · have e : (((n : ℤ) - (((j * p : ℕ) : ℤ) - (m - n : ℕ) + ((t + i * p : ℕ) : ℤ))).toNat)
          = m - j * p - i * p - t := by omega
      rw [e]
      refine D.off fun dp => ?_
      have h1 : p ∣ j * p + i * p + t := by
        have := Nat.dvd_sub G.p_dvd dp
        rwa [show m - (m - j * p - i * p - t) = j * p + i * p + t by omega] at this
      have h2 := (Nat.dvd_add_right
        (Nat.dvd_add (Nat.dvd_mul_left p _) (Nat.dvd_mul_left p _))).1 h1
      have := Nat.le_of_dvd t0 h2
      omega
  have step : ∀ j ∈ S, ∀ i, i + j < M0 → E (i + j) - E i = Dd j := by
    intro j hj i ij
    rw [mem] at hj
    obtain ⟨j0, jM, ne⟩ := hj
    have b1 := jp_le (i + j) ij
    rw [add_mul] at b1
    have us := D.unsafe_square r0 wq hw IH (jp := j * p) (kp := i * p) (Nat.dvd_mul_left p _)
      (Nat.dvd_mul_left p _) (Nat.mul_pos j0 p0) (by omega) ne
    rw [safeT j i jM ij, D.V0_const P (Nat.dvd_mul_left p _) (by omega), ← add_mul] at us
    simp only [hE, hDd, hA]
    have ne' : X (m - j * p) (m - (m - j * p)) ≠ 0 := ne
    field_simp
    linear_combination us
  obtain ⟨κ, hκ⟩ := SkewExistenceAyb.Coefficient.affine_lift (by omega) S
    (fun j hj => ⟨((mem j).1 hj).1, ((mem j).1 hj).2.1⟩) hsym hgcd E Dd step
  refine ⟨κ, fun j j0 jM => ?_⟩
  by_cases ne : A j = 0
  · have safe : T X m n r w (((j * p : ℕ) : ℤ) - (m - n : ℕ)) = T X m n r w 0 := by
      have b1 := jp_le j jM
      refine D.safe_sites P wq hw IH ?_ ?_ ?_ ?_
      · have : (q : ℤ) ∣ ((j * p : ℕ) : ℤ) := by exact_mod_cast (D.qp.mul_left j)
        have h2 : (q : ℤ) ∣ ((m - n : ℕ) : ℤ) := by
          exact_mod_cast Nat.dvd_sub (D.qp.trans G.p_dvd) D.qn
        exact dvd_sub this h2
      · omega
      · omega
      · have e : (((n : ℤ) - (((j * p : ℕ) : ℤ) - (m - n : ℕ))).toNat) = m - j * p := by omega
        rw [e]
        exact ne
    rw [safe, sub_self]
    have : X (m - j * p) (m - (m - j * p)) = 0 := ne
    rw [this, mul_zero]
  · have jS : j ∈ S := (mem j).2 ⟨j0, jM, ne⟩
    have s1 := step j jS 0 (by omega)
    rw [zero_add, hκ j jM] at s1
    simp only [hDd] at s1
    have k1 : κ * j = (T X m n r w (((j * p : ℕ) : ℤ) - (m - n : ℕ)) - T X m n r w 0) / A j := by
      linear_combination s1
    rw [k1]
    exact (div_mul_cancel₀ _ ne).symm

end Data

end SkewExistenceAyb.Induction
