/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.Doubling

/-!
# Recombining the slots of a gridded pair

The transport of `subsec:sort`: if the ratio of a coequal pair lives on the `p`-grid, its labeled
slots (a label and a residue modulo `p`) can be moved, with their ages, to distinct slots of a
period `q`, the remaining slots carrying lists constant in age and equal on the two words.  The new
pair is coequal and its multiplier is the old one in the age variable.
-/

open private exists_coord sig_eq_zero from SkewExistenceAyb.Induction.Quotient

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
open SkewExistenceAyb.Induction PowerSeries Finset

variable {D E A B : Diagram}

/-- **Slot transport.**  `D → E` is coequal of span `m` with ratio on the `p`-grid.  `A`, `B` of
span `m'` carry the position `(l, p t + r)` of `D`, `E` at `(lab l r, q t + o l r)`, distinct slots
going to distinct slots and the horizons being preserved, and they are equal and independent of the
age on the other slots.  Then `A`, `B` are coequal, the ratio of `A → B` has at `q n` the zeros of
the ratio of `D → E` at `p n` and no other terms, and a common template of `(A, B)` at `q` gives one
of `(D, E)` at `p`. -/
theorem slot_transport (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (co : cellSchur D = cellSchur E) {p q m' : ℕ} (p0 : 0 < p) (q0 : 0 < q)
    (hgrid : ∀ j ≤ span D, ¬p ∣ j → coeff j (ratio hD hE) = 0)
    (lab : Label → ℕ → Label) (o : Label → ℕ → ℕ) (ho : ∀ l r, r < p → o l r < q)
    (inj : ∀ l r l' r', r < p → r' < p → lab l r = lab l' r' → o l r = o l' r' →
      l = l' ∧ r = r')
    (ozero : ∀ l r, r < p → o l r = 0 → r = 0)
    (hrange : ∀ l r t, r < p → (q * t + o l r ≤ m' ↔ p * t + r ≤ span D))
    (rangeLt : ∀ l r t, r < p → p * t + r < span D → q * t + o l r < m')
    (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (sA : span A = m') (sB : span B = m')
    (placedA : ∀ l r t, r < p → p * t + r ≤ span D →
      bit A (lab l r) (q * t + o l r) = bit D l (p * t + r))
    (placedB : ∀ l r t, r < p → p * t + r ≤ span D →
      bit B (lab l r) (q * t + o l r) = bit E l (p * t + r))
    (rest : ∀ l k k', k ≤ m' → k' ≤ m' →
      (∀ l0 r, r < p → ¬(lab l0 r = l ∧ o l0 r = k % q)) →
      k % q = k' % q → bit B l k = bit A l k') :
    cellSchur A = cellSchur B ∧
      (∀ n, p * n ≤ span D → q * n ≤ m' →
        (coeff (q * n) (ratio hA hB) = 0 ↔ coeff (p * n) (ratio hD hE) = 0)) ∧
      (∀ k ≤ m', ¬q ∣ k → coeff k (ratio hA hB) = 0) ∧
      (CommonTemplate q A B → CommonTemplate p D E) := by
  classical
  set m := span D with hm
  have m0 : 0 < m := span_pos hD
  have sE : span E = m := (coequal_invariants hD hE co).1.symm
  -- positions
  have decomp : ∀ t s, s < q → (q * t + s) % q = s ∧ (q * t + s) / q = t := fun t s hs =>
    ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs],
      by rw [Nat.mul_add_div q0, Nat.div_eq_of_lt hs, add_zero]⟩
  have rm : ∀ j, j % p < p := fun j => Nat.mod_lt _ p0
  have hj : ∀ j, p * (j / p) + j % p = j := fun j => Nat.div_add_mod _ _
  -- the heads of the slots
  set γ : Label → ℕ → HField := fun l r => if r = 0 then sig hA (lab l 0) (o l 0) else 1 with hγ
  have o0 : ∀ l, o l 0 ≤ m' ∧ o l 0 < m' ∧ bit A (lab l 0) (o l 0) = 1 := by
    intro l
    have h1 := (hrange l 0 0 p0).2 (by omega)
    have h2 := rangeLt l 0 0 p0 (by omega)
    have h3 := placedA l 0 0 p0 (by omega)
    simp only [mul_zero, zero_add] at h1 h2 h3
    exact ⟨h1, h2, h3.trans (bit_zero D l)⟩
  have sig0 : ∀ l, sig hA l 0 = 1 := fun l => by
    cases l
    exacts [vA_zero hA, uA_zero hA]
  have γ0 : ∀ l r, γ l r ≠ 0 := by
    intro l r
    simp only [hγ]
    split_ifs
    swap
    · exact one_ne_zero
    rcases Nat.eq_zero_or_pos (o l 0) with h | h
    · rw [h, sig0]
      exact one_ne_zero
    obtain ⟨c, hc, -⟩ := exists_coord hA (l := lab l 0) h (sA ▸ (o0 l).2.1) (o0 l).2.2
    exact hc ▸ (coords_algebraicIndependent hA).ne_zero c
  -- the data on the positions of `D`
  set pos : Label → ℕ → Label × ℕ := fun l j => (lab l (j % p), q * (j / p) + o l (j % p))
    with hpos
  set a : Label → ℕ → HField := fun l j =>
    if j < m then sig hA (pos l j).1 (pos l j).2 / γ l (j % p) else 0 with ha
  have posbit : ∀ l j, j ≤ m → bit A (pos l j).1 (pos l j).2 = bit D l j := by
    intro l j h
    have := placedA l (j % p) (j / p) (rm j) (by rw [hj]; exact h)
    rwa [hj] at this
  have poslt : ∀ l j, j < m → (pos l j).2 < m' := fun l j h =>
    rangeLt l _ _ (rm j) (by rw [hj]; exact h)
  have head : ∀ l, a l 0 = 1 := by
    intro l
    have e : (pos l 0) = (lab l 0, o l 0) := by simp [hpos]
    have eγ : γ l 0 = sig hA (lab l 0) (o l 0) := by simp [hγ]
    simp only [ha, ite_eq_left m0, e, Nat.zero_mod]
    rw [eγ]
    exact div_self (eγ ▸ γ0 l 0)
  have top : ∀ l, ∀ j, m ≤ j → a l j = 0 := fun l j h => by
    simp only [ha, ite_eq_right (not_lt.2 h)]
  have sup : ∀ l, ∀ j < m, bit D l j = 0 → a l j = 0 := by
    intro l j h h0
    simp only [ha, ite_eq_left h]
    rw [sig_eq_zero hA (by rw [sA]; exact poslt l j h) ((posbit l j h.le).trans h0), zero_div]
  -- their independence
  have ind : AlgebraicIndependent ℚ
      (Sum.elim (fun j : inPos D => a .Y j.1) (fun j : outPos D => a .X j.1)) := by
    set K := ({.X, .Y} : Finset Label).filter (fun l => 0 < o l 0) with hK
    let v : (inPos D ⊕ outPos D) ⊕ K → Label × ℕ :=
      Sum.elim (Sum.elim (fun j => pos .Y j.1) (fun j => pos .X j.1))
        (fun l => (lab l.1 0, o l.1 0))
    have inD : ∀ j ∈ inPos D, 0 < j ∧ j < m ∧ bit D .Y j = 1 := by
      intro j hj'
      obtain ⟨h0, hm'⟩ := mem_erase.mp hj'
      obtain ⟨hr, h1⟩ := mem_filter.mp hm'
      obtain ⟨T⟩ := nonempty_seats hD
      obtain ⟨i, hi⟩ := T.mem_boundaryY.mp hm'
      have := T.y_lt i
      exact ⟨by omega, by omega, h1⟩
    have outD : ∀ j ∈ outPos D, 0 < j ∧ j < m ∧ bit D .X j = 1 := by
      intro j hj'
      obtain ⟨hm', hn⟩ := mem_sdiff.mp hj'
      rw [mem_Ioo, ← hm] at hm'
      refine ⟨hm'.1, hm'.2, ?_⟩
      have := (closedWord_wordX_wordY hD).binary_le (k := j) (by omega)
      rcases this.1 with h | h
      · simp only [bit, SkewRestorationClock.Words.support]; omega
      exact absurd (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩) hn
    have good : ∀ i, 0 < (v i).2 ∧ (v i).2 < m' ∧ bit A (v i).1 (v i).2 = 1 := by
      have main : ∀ l j, 0 < j → j < m → bit D l j = 1 → 0 < (pos l j).2 ∧
          (pos l j).2 < m' ∧ bit A (pos l j).1 (pos l j).2 = 1 := by
        intro l j j0 jm h1
        refine ⟨Nat.pos_of_ne_zero fun c => ?_, poslt l j jm, (posbit l j jm.le).trans h1⟩
        have hq : j / p = 0 := by
          have : q * (j / p) = 0 := by simp only [hpos] at c; omega
          exact (mul_eq_zero.1 this).resolve_left q0.ne'
        have hr : j % p = j := by
          have := hj j
          rwa [hq, mul_zero, zero_add] at this
        have c' : o l j = 0 := by
          simp only [hpos, hq, mul_zero, zero_add, hr] at c
          exact c
        have := ozero l j (hr ▸ rm j) c'
        omega
      rintro ((j | j) | l)
      · obtain ⟨j0, jm, h1⟩ := inD j.1 j.2
        exact main .Y j.1 j0 jm h1
      · obtain ⟨j0, jm, h1⟩ := outD j.1 j.2
        exact main .X j.1 j0 jm h1
      · obtain ⟨-, h0⟩ := mem_filter.mp l.2
        exact ⟨h0, (o0 l.1).2.1, (o0 l.1).2.2⟩
    have ex := fun i => exists_coord hA (good i).1 (sA.symm ▸ (good i).2.1) (good i).2.2
    choose g hg hgp using ex
    have split : ∀ l j l' j', pos l j = pos l' j' → l = l' ∧ j = j' := by
      intro l j l' j' e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have h1 := decomp (j / p) _ (ho l _ (rm j))
      have h2 := decomp (j' / p) _ (ho l' _ (rm j'))
      have eo : o l (j % p) = o l' (j' % p) := by rw [← h1.1, ← h2.1, e2]
      have et : j / p = j' / p := by rw [← h1.2, ← h2.2, e2]
      obtain ⟨el, er⟩ := inj _ _ _ _ (rm j) (rm j') e1 eo
      exact ⟨el, by rw [← hj j, ← hj j', et, er]⟩
    have headpos : ∀ l, (lab l 0, o l 0) = pos l 0 := fun l => by simp [hpos]
    have vinj : Function.Injective v := by
      rintro ((j | j) | l) ((j' | j') | l') e <;> simp only [v, Sum.elim_inl, Sum.elim_inr] at e
      · rw [Subtype.ext (split _ _ _ _ e).2]
      · exact absurd (split _ _ _ _ e).1 (by decide)
      · rw [headpos] at e
        have := (split _ _ _ _ e).2
        have := (inD j.1 j.2).1
        omega
      · exact absurd (split _ _ _ _ e).1 (by decide)
      · rw [Subtype.ext (split _ _ _ _ e).2]
      · rw [headpos] at e
        have := (split _ _ _ _ e).2
        have := (outD j.1 j.2).1
        omega
      · rw [headpos] at e
        have := (split _ _ _ _ e).2
        have := (inD j'.1 j'.2).1
        omega
      · rw [headpos] at e
        have := (split _ _ _ _ e).2
        have := (outD j'.1 j'.2).1
        omega
      · rw [headpos, headpos] at e
        rw [Subtype.ext (split _ _ _ _ e).1]
    have ginj : Function.Injective g := fun i j e =>
      vinj ((hgp i).symm.trans ((congrArg _ e).trans (hgp j)))
    have zind : AlgebraicIndependent ℚ fun i => sig hA (v i).1 (v i).2 := by
      have := (coords_algebraicIndependent hA).comp g ginj
      convert this using 1
      exact funext fun i => (hg i).symm
    set y : (inPos D ⊕ outPos D) ⊕ K → HField :=
      Sum.elim (Sum.elim (fun j : inPos D => a .Y j.1) (fun j : outPos D => a .X j.1))
        (fun l => sig hA (lab l.1 0) (o l.1 0)) with hy
    have yind : AlgebraicIndependent ℚ y := by
      refine algebraicIndependent_of_mem_adjoin y _ zind (fun i => ?_) le_rfl
      have gen : ∀ i, y i ∈ Algebra.adjoin ℚ (Set.range y) := fun i =>
        Algebra.subset_adjoin ⟨i, rfl⟩
      have γmem : ∀ l r, γ l r ∈ Algebra.adjoin ℚ (Set.range y) := by
        intro l r
        simp only [hγ]
        split_ifs
        swap
        · exact one_mem _
        rcases Nat.eq_zero_or_pos (o l 0) with h | h
        · rw [h, sig0]; exact one_mem _
        have : l ∈ K := mem_filter.mpr ⟨by cases l <;> simp, h⟩
        exact gen (Sum.inr ⟨l, this⟩)
      have val : ∀ l j, j < m → sig hA (pos l j).1 (pos l j).2 = a l j * γ l (j % p) := by
        intro l j h
        simp only [ha, ite_eq_left h]
        rw [div_mul_cancel₀ _ (γ0 _ _)]
      rcases i with (j | j) | l
      · change sig hA (pos .Y j.1).1 (pos .Y j.1).2 ∈ _
        rw [val _ _ (inD j.1 j.2).2.1]
        exact mul_mem (gen (Sum.inl (Sum.inl j))) (γmem _ _)
      · change sig hA (pos .X j.1).1 (pos .X j.1).2 ∈ _
        rw [val _ _ (outD j.1 j.2).2.1]
        exact mul_mem (gen (Sum.inl (Sum.inr j))) (γmem _ _)
      · exact gen (Sum.inr l)
    exact yind.comp Sum.inl Sum.inl_injective
  obtain ⟨R, R00, Rz, Rsup⟩ := exists_specialized_ratio hD hE co a head (hm ▸ top) (hm ▸ sup) ind
  rw [← hm] at Rz Rsup
  have Rgrid : ∀ j ≤ m, coeff j R ≠ 0 → p ∣ j := fun j hj' h => by
    by_contra c
    exact h ((Rz j hj').2 (hgrid j hj' c))
  set R0 : PowerSeries HField := mk (fun n => coeff (p * n) R) with hR0
  set S := expand q q0.ne' R0 with hS
  have r00 : coeff 0 R = 1 := by rw [coeff_zero_eq_constantCoeff_apply, R00]
  have S0 : constantCoeff S = 1 := by
    rw [hS, constantCoeff_expand, ← coeff_zero_eq_constantCoeff_apply, hR0, coeff_mk, mul_zero,
      r00]
  have val : ∀ l k, coeff k (S * mk (sig hA l))
      = ∑ n ∈ range (k / q + 1), coeff (p * n) R * sig hA l (k - n * q) := fun l k => by
    rw [hS, coeff_expand_mul_sum]
    simp only [hR0, coeff_mk]
  -- on a placed slot
  have onPlaced : ∀ l0 r t, r < p → p * t + r ≤ m →
      coeff (q * t + o l0 r) (S * mk (sig hA (lab l0 r)))
        = γ l0 r * coeff (p * t + r) (R * mk (a l0))
          + if p * t + r = m then sig hA (lab l0 r) (q * t + o l0 r) else 0 := by
    intro l0 r t hr hi
    have kq : (q * t + o l0 r) / q = t := (decomp t _ (ho l0 r hr)).2
    have e2 : coeff (p * t + r) (R * mk (a l0))
        = ∑ n ∈ range (t + 1), coeff (p * n) R * a l0 (p * (t - n) + r) := by
      rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [coeff_mk]
      have sub : (range (t + 1)).image (p * ·) ⊆ range (p * t + r + 1) := by
        intro x hx
        obtain ⟨n, hn, rfl⟩ := mem_image.1 hx
        rw [mem_range] at hn ⊢
        have := Nat.mul_le_mul_left p (show n ≤ t by omega)
        omega
      rw [← sum_subset sub (fun j hj' hn => ?_), sum_image (fun x _ y _ e =>
        Nat.eq_of_mul_eq_mul_left p0 e)]
      · refine sum_congr rfl fun n hn => ?_
        rw [mem_range] at hn
        have h1 : p * (t - n) + p * n = p * t := by rw [← mul_add, Nat.sub_add_cancel (by omega)]
        rw [show p * t + r - p * n = p * (t - n) + r by omega]
      · rw [mem_range] at hj'
        by_cases c : coeff j R = 0
        · rw [c, zero_mul]
        obtain ⟨n, rfl⟩ := Rgrid j (by omega) c
        refine absurd (mem_image.2 ⟨n, mem_range.2 ?_, rfl⟩) hn
        refine Nat.lt_succ_of_le (not_lt.1 fun c' => ?_)
        have := Nat.mul_le_mul_left p (show t + 1 ≤ n by omega)
        rw [mul_add, mul_one] at this
        omega
    rw [val, kq, e2, mul_sum]
    have term : ∀ n ∈ range (t + 1),
        coeff (p * n) R * sig hA (lab l0 r) (q * t + o l0 r - n * q)
          = γ l0 r * (coeff (p * n) R * a l0 (p * (t - n) + r))
            + if n = 0 then
              (if p * t + r = m then sig hA (lab l0 r) (q * t + o l0 r) else 0) else 0 := by
      intro n hn
      rw [mem_range] at hn
      have nt : n ≤ t := by omega
      have h1 : p * (t - n) + p * n = p * t := by rw [← mul_add, Nat.sub_add_cancel nt]
      have h2 : q * (t - n) + q * n = q * t := by rw [← mul_add, Nat.sub_add_cancel nt]
      have ek : q * t + o l0 r - n * q = q * (t - n) + o l0 r := by
        rw [mul_comm n q]
        omega
      have ep : pos l0 (p * (t - n) + r) = (lab l0 r, q * t + o l0 r - n * q) := by
        have d1 : (p * (t - n) + r) % p = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        have d2 : (p * (t - n) + r) / p = t - n := by
          rw [Nat.mul_add_div p0, Nat.div_eq_of_lt hr, add_zero]
        simp only [hpos, d1, d2, ek]
      have er : (p * (t - n) + r) % p = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      by_cases hlast : n = 0 ∧ p * t + r = m
      · obtain ⟨n0, im⟩ := hlast
        subst n0
        rw [ite_eq_left rfl, ite_eq_left im, Nat.zero_mul, Nat.sub_zero, Nat.sub_zero,
          top l0 (p * t + r) (by omega), mul_zero, r00]
        ring
      have ijm : p * (t - n) + r < m := by
        rcases Nat.eq_zero_or_pos n with n0 | n0
        · have : p * t + r ≠ m := fun c' => hlast ⟨n0, c'⟩
          rw [n0, Nat.sub_zero]
          omega
        · have := Nat.mul_le_mul_left p (show 1 ≤ n from n0)
          omega
      have z : (if n = 0 then
          (if p * t + r = m then sig hA (lab l0 r) (q * t + o l0 r) else 0) else 0) = 0 := by
        split_ifs with x y
        · exact absurd ⟨x, y⟩ hlast
        all_goals rfl
      rw [z, add_zero]
      have ev : a l0 (p * (t - n) + r)
          = sig hA (lab l0 r) (q * t + o l0 r - n * q) / γ l0 r := by
        simp only [ha, ite_eq_left ijm, ep, er]
      rw [ev]
      have := γ0 l0 r
      field_simp
    rw [sum_congr rfl term, sum_add_distrib, sum_ite_eq' (range (t + 1)) 0,
      ite_eq_left (mem_range.2 (Nat.succ_pos _))]
  -- on an unplaced slot
  have onRest : ∀ l k, k ≤ m' →
      (∀ l0 r, r < p → ¬(lab l0 r = l ∧ o l0 r = k % q)) →
      ∀ n ≤ k / q, bit A l (k - n * q) = bit B l k := by
    intro l k hk hu n hn
    have le : n * q ≤ k := (Nat.le_div_iff_mul_le q0).1 hn
    refine (rest l k (k - n * q) hk (by omega) hu ?_).symm
    conv_lhs => rw [← Nat.sub_add_cancel le]
    rw [Nat.add_mul_mod_self_right]
  have dichotomy : ∀ l k, k ≤ m' →
      (∃ l0 r t, r < p ∧ p * t + r ≤ m ∧ lab l0 r = l ∧ q * t + o l0 r = k) ∨
      (∀ l0 r, r < p → ¬(lab l0 r = l ∧ o l0 r = k % q)) := by
    intro l k hk
    by_cases h : ∃ l0 r, r < p ∧ lab l0 r = l ∧ o l0 r = k % q
    · obtain ⟨l0, r, hr, h1, h2⟩ := h
      have e : q * (k / q) + o l0 r = k := by rw [h2]; exact Nat.div_add_mod _ _
      exact Or.inl ⟨l0, r, k / q, hr, (hrange l0 r _ hr).1 (by omega), h1, e⟩
    · exact Or.inr fun l0 r hr c => h ⟨l0, r, hr, c⟩
  have low : ∀ l, ∀ k < span A, bit B l k = 0 → coeff k (S * mk (sig hA l)) = 0 := by
    intro l k hk h0
    rw [sA] at hk
    rcases dichotomy l k hk.le with ⟨l0, r, t, hr, hi, rfl, rfl⟩ | hu
    · rw [onPlaced l0 r t hr hi]
      have hE0 : bit E l0 (p * t + r) = 0 := (placedB l0 r t hr hi).symm.trans h0
      rw [Rsup l0 _ hi hE0, mul_zero, zero_add]
      split_ifs with him
      swap
      · rfl
      refine sig_eq_zero hA (sA.symm ▸ hk) (show bit A _ _ = 0 from ?_)
      rw [placedA l0 r t hr hi, him, hm, bit_span hD]
    · rw [val]
      refine sum_eq_zero fun n hn => ?_
      rw [mem_range] at hn
      rw [sig_eq_zero hA (by omega) ((onRest l k hk.le hu n (by omega)).trans h0), mul_zero]
  have topS : ∀ l, coeff (span A) (S * mk (sig hA l)) = sig hA l (span A) := by
    intro l
    rw [sA]
    rcases dichotomy l m' le_rfl with ⟨l0, r, t, hr, hi, rfl, e⟩ | hu
    · have him : p * t + r = m := by
        refine le_antisymm hi (not_lt.1 fun c => ?_)
        have := rangeLt l0 r t hr c
        omega
      conv_lhs => rw [← e]
      rw [onPlaced l0 r t hr hi, ite_eq_left him, e]
      have hE0 : bit E l0 (p * t + r) = 0 := by rw [him, ← sE, bit_span hE]
      rw [Rsup l0 _ hi hE0, mul_zero, zero_add]
    · rw [val, sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos _)), mul_zero, r00, one_mul,
        Nat.zero_mul, Nat.sub_zero]
      intro n hn n0
      rw [mem_range] at hn
      have le : n * q ≤ m' := (Nat.le_div_iff_mul_le q0).1 (by omega)
      have hb : bit B l m' = 0 := by rw [← sB, bit_span hB]
      have : 0 < n * q := Nat.mul_pos (Nat.pos_of_ne_zero n0) q0
      rw [sig_eq_zero hA (by omega) ((onRest l _ le_rfl hu n (by omega)).trans hb), mul_zero]
  obtain ⟨coAB, hratio⟩ := coequal_of_signals hA hB (sA.trans sB.symm) S S0 low topS
  refine ⟨coAB, fun n hn hn' => ?_, fun k hk c => ?_, fun ht => ?_⟩
  · rw [hratio _ (sA.symm ▸ hn'), hS, coeff_expand_mul, hR0, coeff_mk]
    exact Rz _ hn
  · rw [hratio k (sA.symm ▸ hk), hS, coeff_expand_of_not_dvd q q0.ne' R0 c]
  -- the restriction of a template
  obtain ⟨-, T, hT, hc⟩ := ht
  let g : Label × ℕ → Label × ℕ := fun v => (lab v.1 v.2, o v.1 v.2)
  set T' := (({.X, .Y} : Finset Label) ×ˢ range p).filter fun v => g v ∈ T with hT'
  have gin : Set.InjOn g (T' : Set (Label × ℕ)) := by
    rintro ⟨l, r⟩ h1 ⟨l', r'⟩ h2 e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have r1 := mem_range.1 (mem_product.1 (mem_filter.1 h1).1).2
    have r2 := mem_range.1 (mem_product.1 (mem_filter.1 h2).1).2
    obtain ⟨el, er⟩ := inj _ _ _ _ r1 r2 e1 e2
    exact Prod.ext el er
  have cardT : T'.card ≤ 2 :=
    (card_le_card_of_injOn g (fun v hv => (mem_filter.1 hv).2) gin).trans hT
  refine ⟨(hm.symm.trans sE.symm), T', cardT, fun l r hr hv => ?_⟩
  have hgT : g (l, r) ∉ T := fun c =>
    hv (mem_filter.2 ⟨mem_product.2 ⟨by cases l <;> simp, mem_range.2 hr⟩, c⟩)
  obtain ⟨c, hc⟩ := hc (lab l r) (o l r) (ho l r hr) hgT
  have conv : ∀ (C C' : Diagram) (l1 l2 : Label) (i i' : ℕ), bit C' l2 i' = bit C l1 i →
      word (wordX C') (wordY C') l2 i' = c →
      word (wordX C) (wordY C) l1 i = if l1 = l2 then c else 1 - c := by
    intro C C' l1 l2 i i' hb hw
    cases l1 <;> cases l2 <;>
      simp only [bit, SkewRestorationClock.Words.support, word, ite_true, reduceCtorEq,
        ite_false] at hb hw ⊢ <;> omega
  refine ⟨if l = lab l r then c else 1 - c, fun i hi hir => ?_⟩
  rw [← hm] at hi
  have ei : p * (i / p) + r = i := by rw [← hir]; exact hj i
  have le : q * (i / p) + o l r ≤ span A := by
    rw [sA]
    exact (hrange l _ _ hr).2 (by rw [ei]; exact hi)
  have kmod : (q * (i / p) + o l r) % q = o l r := (decomp _ _ (ho l r hr)).1
  obtain ⟨kA, kB⟩ := hc _ le kmod
  have pA := placedA l r (i / p) hr (by rw [ei]; exact hi)
  have pB := placedB l r (i / p) hr (by rw [ei]; exact hi)
  rw [ei] at pA pB
  exact ⟨conv D A _ _ _ _ pA kA, conv E B _ _ _ _ pB kB⟩

end SkewExistenceAyb.Grids
