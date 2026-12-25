/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.PhaseCoords.SortTransport

/-!
# The sorts of two slots, same-horizon and directed

`subsec:reverse-sort`.  `A → B` is coequal with ratio on the `p`-grid.  The position of age `t` on
the residue `r₁` of the first label is paired with the position of age `t + e` on the residue `r₂`,
and connected words `D`, `E` carry the minimum of the two bits at the first position and the
maximum at the second, on both words.  Then `D`, `E` are coequal and the ratio of `D → E` is again
on the `p`-grid.  For `e = 0` this is the sort of two lists of the same horizon; for `e = 1` it is
the directed sort, moving a bit at age `t` of a short list to age `t + 1` of a full one.

The deformed source is `U_D` with `ε U_D` of the partner added at the first position of each pair
occupied on the first list of `A` only; the data of `A` are its preimage under the substitution
`(x_I, x_J) ↦ (ε x_I, x_J + x_I)`, with the age shift on the second summand.
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open PowerSeries Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Grids
open SkewExistenceAyb.Induction

/-- **A sort of two slots gives a coequal pair on the same grid** (`subsec:reverse-sort`).  The
position of age `t` on the slot `r₁` is paired with the position of age `t + e` on the slot `r₂`,
and `D`, `E` carry the minimum of the two bits at the first and the maximum at the second.  The
value `e = 0` is the same-horizon sort, `e = 1` the directed sort from a short list `r₁` into a
full list `r₂`. -/
theorem sort_coequal_shift {A B D E : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) (co : cellSchur A = cellSchur B)
    {N p r₁ r₂ e : ℕ} (sA : span A = N) (sD : span D = N) (sE : span E = N)
    (r₁p : r₁ < p) (r₂p : r₂ < p) (ne : r₁ ≠ r₂) (r₁0 : 0 < r₁) (r₂0 : 0 < r₂)
    (end₁ : N % p ≠ r₁) (end₂ : N % p ≠ r₂)
    (same : ∀ t, p * t + r₁ < N ↔ p * (t + e) + r₂ < N)
    (grid : ∀ j ≤ N, ¬p ∣ j → coeff j (ratio hA hB) = 0)
    (DX : ∀ k ≤ N, bit D .X k = bit A .X k) (EX : ∀ k ≤ N, bit E .X k = bit B .X k)
    (DY : ∀ k ≤ N, bit D .Y k =
      if k < N ∧ k % p = r₁ then min (bit A .Y k) (bit A .Y ((k / p + e) * p + r₂))
      else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
        max (bit A .Y ((k / p - e) * p + r₁)) (bit A .Y k)
      else bit A .Y k)
    (EY : ∀ k ≤ N, bit E .Y k =
      if k < N ∧ k % p = r₁ then min (bit B .Y k) (bit B .Y ((k / p + e) * p + r₂))
      else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
        max (bit B .Y ((k / p - e) * p + r₁)) (bit B .Y k)
      else bit B .Y k) :
    cellSchur D = cellSchur E ∧ ∀ j ≤ N, ¬p ∣ j → coeff j (ratio hD hE) = 0 := by
  classical
  have p0 : 0 < p := by omega
  have N0 : 0 < N := sA ▸ (closedWord_wordX_wordY hA).pos
  have sB : span B = N := (coequal_invariants hA hB co).1.symm.trans sA
  -- the two partner positions
  set I : ℕ → ℕ := fun k => (k / p - e) * p + r₁ with hI
  set J : ℕ → ℕ := fun k => (k / p + e) * p + r₂ with hJ
  have res : ∀ m r, r < p → (m * p + r) % p = r ∧ (m * p + r) / p = m := by
    intro m r hr
    constructor
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ p0, Nat.div_eq_of_lt hr, Nat.zero_add]
  have back : ∀ k r, k % p = r → k / p * p + r = k := fun k r h => h ▸ Nat.div_add_mod' k p
  have Jlt : ∀ k, k < N → k % p = r₁ → J k < N := by
    intro k hk hr
    have h1 := (same (k / p)).1 (by rw [Nat.mul_comm, back k r₁ hr]; exact hk)
    rwa [Nat.mul_comm] at h1
  have Ilt : ∀ k, k < N → k % p = r₂ → e ≤ k / p → I k < N := by
    intro k hk hr he
    have h1 := (same (k / p - e)).2
      (by rw [Nat.sub_add_cancel he, Nat.mul_comm, back k r₂ hr]; exact hk)
    rwa [Nat.mul_comm] at h1
  have IJ : ∀ k, k % p = r₁ → I (J k) = k := fun k hr => by
    simp only [hI, hJ, (res (k / p + e) r₂ r₂p).2, Nat.add_sub_cancel]
    exact back k r₁ hr
  have JI : ∀ k, e ≤ k / p → k % p = r₂ → J (I k) = k := fun k he hr => by
    simp only [hI, hJ, (res (k / p - e) r₁ r₁p).2, Nat.sub_add_cancel he]
    exact back k r₂ hr
  have tJ : ∀ k, J k % p = r₂ ∧ e ≤ J k / p := fun k => by
    refine ⟨(res (k / p + e) r₂ r₂p).1, ?_⟩
    have h := (res (k / p + e) r₂ r₂p).2
    exact le_of_le_of_eq (Nat.le_add_left _ _) h.symm
  have sI : ∀ k, I k % p = r₁ := fun k => (res (k / p - e) r₁ r₁p).1
  -- the parameter and the deformed source
  set ε : HField := hK (N + 1) with hε
  have ε0 : ε ≠ 0 := by
    rw [hε, hK, Ne, map_eq_zero_iff _ (IsFractionRing.injective Lambda HField), hPos,
      dite_eq_left (Nat.succ_pos N)]
    exact MvPolynomial.X_ne_zero _
  set c : Label → ℕ → Prop := fun l k =>
    l = .Y ∧ k % p = r₁ ∧ bit A .Y k = 1 ∧ bit A .Y (J k) = 0 with hc
  set s : Label → ℕ → HField := fun l k =>
    if k < N then signal hD l k + (if c l k then ε * signal hD .Y (J k) else 0) else 0 with hs
  set a : Label → ℕ → HField := fun l k =>
    if k < N ∧ l = .Y ∧ k % p = r₁ then s .Y k / ε
    else if k < N ∧ l = .Y ∧ k % p = r₂ ∧ e ≤ k / p then s .Y k - s .Y (I k) / ε
    else s l k with ha
  have aX : ∀ k, a .X k = s .X k := fun k => by simp [ha]
  have a1 : ∀ k < N, k % p = r₁ → a .Y k = s .Y k / ε := fun k hk hr => by
    simp only [ha, hk, hr, and_self, ↓reduceIte]
  have a2 : ∀ k < N, k % p = r₂ ∧ e ≤ k / p → a .Y k = s .Y k - s .Y (I k) / ε := fun k hk hr => by
    have : ¬k % p = r₁ := fun h => ne (h.symm.trans hr.1)
    simp only [ha]
    rw [ite_eq_right fun h => this h.2.2, ite_eq_left ⟨hk, trivial, hr⟩]
  have ao : ∀ l k, ¬(l = .Y ∧ (k % p = r₁ ∨ k % p = r₂ ∧ e ≤ k / p)) → a l k = s l k :=
    fun l k h => by
    simp only [ha]
    rw [ite_eq_right fun h1 => h ⟨h1.2.1, .inl h1.2.2⟩,
      ite_eq_right fun h2 => h ⟨h2.2.1, .inr h2.2.2⟩]
  have stop : ∀ l k, N ≤ k → s l k = 0 := fun l k hk => by
    simp only [hs, ite_eq_right (show ¬k < N by omega)]
  -- the deformed source is the substitution applied to the data
  have s1 : ∀ k < N, k % p = r₁ → s .Y k = ε * a .Y k := fun k hk hr => by
    rw [a1 k hk hr, mul_div_cancel₀ _ ε0]
  have s2 : ∀ k < N, k % p = r₂ ∧ e ≤ k / p → s .Y k = a .Y k + a .Y (I k) := fun k hk hr => by
    rw [a2 k hk hr, a1 (I k) (Ilt k hk hr.1 hr.2) (sI k), sub_add_cancel]
  have sY2 : ∀ k < N, k % p = r₂ → s .Y k = signal hD .Y k := fun k hk hr => by
    have : ¬c .Y k := fun h => ne (h.2.1.symm.trans hr)
    simp only [hs, hk, this, ↓reduceIte, add_zero]
  -- bits of the sorted source
  have DY1 : ∀ k < N, k % p = r₁ → bit D .Y k = min (bit A .Y k) (bit A .Y (J k)) :=
    fun k hk hr => by rw [DY k hk.le, ite_eq_left ⟨hk, hr⟩]
  have DY2 : ∀ k < N, k % p = r₂ ∧ e ≤ k / p → bit D .Y k = max (bit A .Y (I k)) (bit A .Y k) :=
    fun k hk hr => by
      rw [DY k hk.le, ite_eq_right fun h => ne (h.2.symm.trans hr.1), ite_eq_left ⟨hk, hr⟩]
  have DYo : ∀ k ≤ N, ¬(k % p = r₁ ∨ k % p = r₂ ∧ e ≤ k / p) → bit D .Y k = bit A .Y k :=
    fun k hk h => by
    rw [DY k hk, ite_eq_right fun h1 => h (.inl h1.2), ite_eq_right fun h2 => h (.inr h2.2)]
  have zD : ∀ l k, k < N → bit D l k = 0 → signal hD l k = 0 := fun l k hk h =>
    signal_eq_zero_of_bit hD (sD.symm ▸ hk) h
  have asup : ∀ l, ∀ k < N, bit A l k = 0 → a l k = 0 := by
    intro l k hk h
    by_cases hY : l = .Y ∧ (k % p = r₁ ∨ k % p = r₂ ∧ e ≤ k / p)
    swap
    · rw [ao l k hY]
      have nc : ¬c l k := fun h' => hY ⟨h'.1, .inl h'.2.1⟩
      have : bit D l k = 0 := by
        cases l
        · rw [DX k hk.le, h]
        · rw [DYo k hk.le fun h' => hY ⟨rfl, h'⟩, h]
      simp only [hs, hk, nc, ↓reduceIte, add_zero]
      exact zD l k hk this
    obtain ⟨rfl, hr | hr⟩ := hY
    · have nc : ¬c .Y k := fun h' =>
        zero_ne_one (h.symm.trans h'.2.2.1)
      have : bit D .Y k = 0 := by
        rw [DY1 k hk hr, h]
        have := bit_binary hA .Y (k := J k) (by have := Jlt k hk hr; omega)
        omega
      have e : s .Y k = 0 := by
        simp only [hs, hk, nc, ↓reduceIte, add_zero]
        exact zD .Y k hk this
      rw [a1 k hk hr, e, zero_div]
    · have Ik := Ilt k hk hr.1 hr.2
      have Ir : I k % p = r₁ := sI k
      have JIk := JI k hr.2 hr.1
      have low : signal hD .Y (I k) = 0 := by
        refine zD .Y _ Ik ?_
        rw [DY1 _ Ik Ir, JIk, h]
        have := bit_binary hA .Y (k := I k) (by omega)
        omega
      have top : bit D .Y k = bit A .Y (I k) := by
        rw [DY2 k hk hr, h]
        have := bit_binary hA .Y (k := I k) (by omega)
        omega
      rcases bit_binary hA .Y (k := I k) (by omega) with x | x
      · have nc : ¬c .Y (I k) := fun h' => zero_ne_one (x.symm.trans h'.2.2.1)
        have e : s .Y (I k) = 0 := by
          simp only [hs, Ik, nc, ↓reduceIte, add_zero, low]
        rw [a2 k hk hr, e, zero_div, sub_zero, sY2 k hk hr.1]
        exact zD .Y k hk (top.trans x)
      · have yc : c .Y (I k) := ⟨rfl, Ir, x, by rw [JIk, h]⟩
        have e : s .Y (I k) = ε * signal hD .Y k := by
          simp only [hs, Ik, yc, ↓reduceIte, low, zero_add, JIk]
        rw [a2 k hk hr, e, mul_div_cancel_left₀ _ ε0, sY2 k hk hr.1, sub_self]
  have zres : ¬(0 % p = r₁ ∨ 0 % p = r₂ ∧ e ≤ 0 / p) := by
    rw [Nat.zero_mod]
    omega
  have ahead : ∀ l, a l 0 = 1 := fun l => by
    rw [ao l 0 fun h => zres h.2]
    have nc : ¬c l 0 := fun h => zres (.inl h.2.1)
    simp only [hs, N0, nc, ↓reduceIte, add_zero]
    exact signal_zero hD l
  have atop : ∀ l k, N ≤ k → a l k = 0 := fun l k hk => by
    have n1 : ¬k < N := by omega
    simp only [ha, n1, false_and, ↓reduceIte]
    exact stop l k hk
  -- the data are independent
  have ind : AlgebraicIndependent ℚ
      (Sum.elim (fun j : inPos A => a .Y j.1) (fun j : outPos A => a .X j.1)) := by
    set y : (inPos A ⊕ outPos A) ⊕ Unit → HField :=
      Sum.elim (Sum.elim (fun j : inPos A => a .Y j.1) (fun j : outPos A => a .X j.1))
        (fun _ => ε) with hy
    set R0 := Algebra.adjoin ℚ (Set.range y) with hR0
    have εR : ε ∈ R0 := Algebra.subset_adjoin ⟨Sum.inr (), rfl⟩
    have aR : ∀ l k, a l k ∈ R0 := by
      intro l k
      rcases Nat.eq_zero_or_pos k with rfl | k0
      · rw [ahead]
        exact one_mem _
      by_cases hk : k < N
      swap
      · rw [atop l k (by omega)]
        exact zero_mem _
      rcases bit_binary hA l (k := k) (by omega) with h | h
      · rw [asup l k hk h]
        exact zero_mem _
      cases l
      · have mem : k ∈ outPos A := by
          refine mem_sdiff.2 ⟨mem_Ioo.2 ⟨k0, by omega⟩, fun m => ?_⟩
          have := (mem_filter.1 m).2
          simp only [bit, SkewRestorationClock.Words.support] at h
          omega
        exact Algebra.subset_adjoin ⟨Sum.inl (Sum.inr ⟨k, mem⟩), rfl⟩
      · have mem : k ∈ inPos A := by
          refine mem_erase.2 ⟨k0.ne', mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩⟩
          simpa [bit, SkewRestorationClock.Words.support] using h
        exact Algebra.subset_adjoin ⟨Sum.inl (Sum.inl ⟨k, mem⟩), rfl⟩
    have sR : ∀ l, ∀ k < N, s l k ∈ R0 := by
      intro l k hk
      by_cases hY : l = .Y ∧ (k % p = r₁ ∨ k % p = r₂ ∧ e ≤ k / p)
      · obtain ⟨rfl, hr | hr⟩ := hY
        · rw [s1 k hk hr]
          exact mul_mem εR (aR _ _)
        · rw [s2 k hk hr]
          exact add_mem (aR _ _) (aR _ _)
      · rw [← ao l k hY]
        exact aR _ _
    have dR : ∀ l, ∀ k < N, signal hD l k ∈ R0 := by
      intro l k hk
      have e : signal hD l k = s l k - (if c l k then ε * signal hD .Y (J k) else 0) := by
        simp only [hs, hk, ↓reduceIte, add_sub_cancel_right]
      rw [e]
      refine sub_mem (sR l k hk) ?_
      split_ifs with h
      swap
      · exact zero_mem _
      have Jk := Jlt k hk h.2.1
      rw [← sY2 _ Jk (tJ k).1]
      exact mul_mem εR (sR _ _ Jk)
    -- the letters and the parameter are independent
    let pos : Fin (N - 1) ⊕ Unit → ℕ+ := Sum.elim (fun i => (i.1 + 1).toPNat')
      (fun _ => (N + 1).toPNat')
    have val : ∀ n : ℕ, ((n + 1).toPNat' : ℕ) = n + 1 := fun n => by simp
    have posinj : Function.Injective pos := by
      rintro (i | i) (j | j) h <;> have h' := congrArg (fun q : ℕ+ => (q : ℕ)) h <;>
        simp only [pos, Sum.elim_inl, Sum.elim_inr, val] at h'
      · rw [Fin.ext (by omega : i.1 = j.1)]
      · omega
      · omega
      · rfl
    have zind : AlgebraicIndependent ℚ fun i : Fin (N - 1) ⊕ Unit =>
        algebraMap Lambda HField (MvPolynomial.X (pos i)) :=
      ((MvPolynomial.algebraicIndependent_X ℕ+ ℚ).comp pos posinj).map'
        (f := IsScalarTower.toAlgHom ℚ Lambda HField) (IsFractionRing.injective Lambda HField)
    have zmem : ∀ i : Fin (N - 1) ⊕ Unit,
        algebraMap Lambda HField (MvPolynomial.X (pos i)) ∈ R0 := by
      have letter : ∀ k, 0 < k →
          algebraMap Lambda HField (MvPolynomial.X k.toPNat') = hK k := fun k k0 => by
        rw [hK, hPos, dite_eq_left k0]
        congr 2
        apply PNat.eq
        simp [k0]
      rintro (i | i)
      · rw [show pos (.inl i) = (i.1 + 1).toPNat' from rfl, letter _ (Nat.succ_pos _)]
        exact hK_mem_of_signals hD R0 dR _ (by omega)
      · rw [show pos (.inr i) = (N + 1).toPNat' from rfl, letter _ (Nat.succ_pos _)]
        exact εR
    have card : Fintype.card ((inPos A ⊕ outPos A) ⊕ Unit)
        ≤ Fintype.card (Fin (N - 1) ⊕ Unit) := by
      simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin,
        card_inPos_add_outPos hA, sA, le_refl]
    exact (algebraicIndependent_of_mem_adjoin y _ zind zmem card).comp Sum.inl Sum.inl_injective
  -- the ratio of `A → B` specialized at the data
  obtain ⟨R, R00, zeros, carry⟩ := exists_specialized_ratio hA hB co a ahead
    (fun l k hk => atop l k (sA ▸ hk)) (fun l k hk h => asup l k (sA ▸ hk) h) ind
  set w : Label → ℕ → HField := fun l k => coeff k (R * mk (a l)) with hw
  have wz : ∀ l k, k ≤ N → bit B l k = 0 → w l k = 0 := fun l k hk h =>
    carry l k (sA.symm ▸ hk) h
  have Rgrid : ∀ m ≤ N, ¬p ∣ m → coeff m R = 0 := fun m hm h =>
    (zeros m (sA.symm ▸ hm)).2 (grid m hm h)
  -- the ratio commutes with the substitution
  set v : ℕ → HField := fun k => coeff k (R * mk (s .Y)) with hv
  have conv : ∀ (g : ℕ → HField) k,
      coeff k (R * mk g) = ∑ x ∈ antidiagonal k, coeff x.1 R * g x.2 := fun g k => by
    rw [coeff_mul]
    simp only [coeff_mk]
  -- a shift by a multiple of `p` keeps the residue
  have shift : ∀ k m, m ≤ k → p ∣ m → (k - m) % p = k % p ∧ (k - m) / p * p + m = k / p * p := by
    intro k m hm ⟨u, hu⟩
    have e : k - m + p * u = k := by omega
    have h1 : (k - m) % p = k % p := by
      conv_rhs => rw [← e, Nat.add_mul_mod_self_left]
    have h2 : k / p = (k - m) / p + u := by
      conv_lhs => rw [← e, Nat.add_mul_div_left _ _ p0]
    refine ⟨h1, ?_⟩
    rw [h2, add_mul, hu, Nat.mul_comm p u]
  have v1 : ∀ k < N, k % p = r₁ → v k = ε * w .Y k := by
    intro k hk hr
    simp only [hv, hw, conv, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hd : p ∣ x.1
    swap
    · rw [Rgrid _ (by omega) hd]
      ring
    have e : x.2 = k - x.1 := by omega
    have := (shift k x.1 (by omega) hd).1
    rw [s1 x.2 (by omega) (by rw [e, this, hr])]
    ring
  have v2 : ∀ k < N, k % p = r₂ ∧ e ≤ k / p → v k = w .Y k + w .Y (I k) := by
    intro k hk hr
    have Ik := Ilt k hk hr.1 hr.2
    have split : v k = w .Y k + ∑ x ∈ antidiagonal k,
        coeff x.1 R * (if x.2 % p = r₂ ∧ e ≤ x.2 / p then a .Y (I x.2) else 0) := by
      simp only [hv, hw, conv, ← sum_add_distrib]
      refine sum_congr rfl fun x hx => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      split_ifs with t
      · rw [s2 x.2 (by omega) t, mul_add]
      · by_cases hd : p ∣ x.1
        swap
        · rw [Rgrid _ (by omega) hd]
          ring
        have e' : x.2 = k - x.1 := by omega
        have := (shift k x.1 (by omega) hd).1
        have n1 : ¬x.2 % p = r₁ := fun h => ne (h.symm.trans (by rw [e', this, hr.1]))
        rw [mul_zero, add_zero, ao .Y x.2 fun h' => h'.2.elim n1 t]
    rw [split]
    congr 1
    simp only [hw, conv]
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    -- the multiples of `p` up to `k` with a partner are those up to `I k`
    have range_iff : ∀ m, p ∣ m →
        (m ≤ k ∧ ((k - m) % p = r₂ ∧ e ≤ (k - m) / p) ↔ m ≤ I k) := by
      intro m ⟨u, hu⟩
      have key : ∀ A r, r < p → (p * u ≤ A * p + r ↔ u ≤ A) := by
        intro A r hr'
        constructor
        · intro h
          by_contra hc'
          have : p * (A + 1) ≤ p * u := Nat.mul_le_mul_left p (by omega)
          rw [mul_add, mul_one, Nat.mul_comm p A] at this
          omega
        · intro h
          have : p * u ≤ p * A := Nat.mul_le_mul_left p h
          rw [Nat.mul_comm p A] at this
          omega
      have h2 := key (k / p) r₂ r₂p
      rw [back k r₂ hr.1] at h2
      have h3 := key (k / p - e) r₁ r₁p
      rw [show m ≤ I k ↔ u ≤ k / p - e by rw [hu]; exact h3, hu, h2]
      have he := hr.2
      constructor
      · rintro ⟨h1, -, h4⟩
        have h5 := (shift k (p * u) (h2.2 h1) (dvd_mul_right p u)).2
        have h6 : (k - p * u) / p + u = k / p := by
          refine Nat.eq_of_mul_eq_mul_right p0 ?_
          rw [add_mul, Nat.mul_comm u]
          exact h5
        omega
      · intro h1
        have uk : u ≤ k / p := by omega
        have h5 := shift k (p * u) (h2.2 uk) (dvd_mul_right p u)
        have h6 : (k - p * u) / p + u = k / p := by
          refine Nat.eq_of_mul_eq_mul_right p0 ?_
          rw [add_mul, Nat.mul_comm u]
          exact h5.2
        exact ⟨uk, h5.1.trans hr.1, by omega⟩
    have left : ∑ m ∈ range (k + 1), coeff m R
          * (if (k - m) % p = r₂ ∧ e ≤ (k - m) / p then a .Y (I (k - m)) else 0)
        = ∑ m ∈ (range (k + 1)).filter (fun m => p ∣ m ∧ m ≤ I k), coeff m R * a .Y (I k - m) := by
      rw [sum_filter]
      refine sum_congr rfl fun m hm => ?_
      rw [mem_range] at hm
      by_cases hd : p ∣ m
      swap
      · rw [Rgrid m (by omega) hd, zero_mul,
          ite_eq_right (show ¬(p ∣ m ∧ m ≤ I k) from fun h => hd h.1)]
      have iff := range_iff m hd
      by_cases hm' : m ≤ I k
      swap
      · rw [ite_eq_right (show ¬(p ∣ m ∧ m ≤ I k) from fun h => hm' h.2),
          ite_eq_right fun h => hm' (iff.1 ⟨by omega, h⟩), mul_zero]
      have t := iff.2 hm'
      rw [ite_eq_left t.2, ite_eq_left (show p ∣ m ∧ m ≤ I k from ⟨hd, hm'⟩)]
      congr 2
      have h1 := (shift k m t.1 hd).2
      have h2 : (k - m) / p * p + m = k / p * p := h1
      have h3 : e * p ≤ (k - m) / p * p := Nat.mul_le_mul_right p t.2.2
      have h4 : e * p ≤ k / p * p := Nat.mul_le_mul_right p hr.2
      simp only [hI, Nat.sub_mul]
      omega
    have right : ∑ m ∈ range (I k + 1), coeff m R * a .Y (I k - m)
        = ∑ m ∈ (range (k + 1)).filter (fun m => p ∣ m ∧ m ≤ I k), coeff m R * a .Y (I k - m) := by
      rw [show (range (k + 1)).filter (fun m => p ∣ m ∧ m ≤ I k)
          = (range (I k + 1)).filter (p ∣ ·) by
        ext m
        simp only [mem_filter, mem_range, Nat.lt_succ_iff]
        constructor
        · rintro ⟨-, h1, h2⟩
          exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩
          exact ⟨((range_iff m h2).2 h1).1, h2, h1⟩]
      rw [sum_filter_of_ne]
      intro m hm h
      rw [mem_range] at hm
      by_contra hd
      exact h (by rw [Rgrid m (by omega) hd, zero_mul])
    rw [left, right]
  have vo : ∀ k ≤ N, ¬(k % p = r₁ ∨ k % p = r₂ ∧ e ≤ k / p) → v k = w .Y k := by
    intro k hk h
    simp only [hv, hw, conv]
    refine sum_congr rfl fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hd : p ∣ x.1
    swap
    · rw [Rgrid _ (by omega) hd]
      ring
    have e' : x.2 = k - x.1 := by omega
    have := shift k x.1 (by omega) hd
    rw [ao .Y x.2 fun h' => h ?_]
    rcases h'.2 with h1 | h1
    · exact .inl (by rw [← this.1, ← e']; exact h1)
    · refine .inr ⟨by rw [← this.1, ← e']; exact h1.1, h1.2.trans ?_⟩
      rw [e']
      exact Nat.div_le_div_right (Nat.sub_le _ _)
  have vN : v N = 0 := by
    rw [vo N le_rfl (by omega)]
    refine wz .Y N le_rfl ?_
    rw [← sB]
    exact bit_span hB .Y
  have v0 : v 0 = 1 := by
    have : s .Y 0 = 1 := by
      rw [← ao .Y 0 fun h => zres h.2]
      exact ahead .Y
    rw [hv]
    simp only [coeff_zero_eq_constantCoeff_apply, map_mul, R00, one_mul, constantCoeff_mk, this]
  have xw : ∀ k, coeff k (R * mk (s .X)) = w .X k := fun k => by
    simp only [hw, show a .X = s .X from funext aX]
  -- everything in the local ring of the parameter
  have sfix : ∀ l k, ∃ x : epsRing N, (x : HField) = s l k ∧
      (k < N → atZero N x = signal hD l k) ∧ (N ≤ k → x = 0) := by
    intro l k
    by_cases hk : k < N
    swap
    · exact ⟨0, by rw [stop l k (by omega)]; rfl, fun h => absurd h hk, fun _ => rfl⟩
    obtain ⟨x, hx, x0⟩ := fixed_signal hD sD l hk
    by_cases h : c l k
    swap
    · refine ⟨x, ?_, fun _ => x0, fun h' => by omega⟩
      simp only [hs, hk, h, ↓reduceIte, add_zero, hx]
    obtain ⟨y, hy, -⟩ := fixed_signal hD sD .Y (Jlt k hk h.2.1)
    set e : epsRing N := algebraMap Lambda (epsRing N) (MvPolynomial.X (N + 1).toPNat') with he
    have ev : (e : HField) = ε := by
      rw [hε, hK, hPos, dite_eq_left (Nat.succ_pos N)]
      change algebraMap Lambda HField (MvPolynomial.X (N + 1).toPNat') = _
      congr 2
    have e0 : atZero N e = 0 := by
      rw [he, atZero_algebraMap, map_eq_zero_iff _ (IsFractionRing.injective Lambda HField),
        atZeroPoly]
      refine (MvPolynomial.aeval_X _ _).trans ?_
      have : (((N + 1).toPNat' : ℕ+) : ℕ) = N + 1 := by simp
      rw [this, ite_eq_right (by omega), ite_eq_left rfl]
    refine ⟨x + e * y, ?_, fun _ => ?_, fun h' => by omega⟩
    · simp only [hs, hk, h, ↓reduceIte]
      push_cast
      rw [hx, ev, hy]
    · rw [map_add, map_mul, e0, zero_mul, add_zero, x0]
  choose sR sRv sR0 sRtop using sfix
  obtain ⟨eps, epsv, eps0⟩ : ∃ e : epsRing N, (e : HField) = ε ∧ atZero N e = 0 := by
    refine ⟨algebraMap Lambda (epsRing N) (MvPolynomial.X (N + 1).toPNat'), ?_, ?_⟩
    · rw [hε, hK, hPos, dite_eq_left (Nat.succ_pos N)]
      change algebraMap Lambda HField (MvPolynomial.X (N + 1).toPNat') = _
      congr 2
    · rw [atZero_algebraMap, map_eq_zero_iff _ (IsFractionRing.injective Lambda HField),
        atZeroPoly]
      refine (MvPolynomial.aeval_X _ _).trans ?_
      have : (((N + 1).toPNat' : ℕ+) : ℕ) = N + 1 := by simp
      rw [this, ite_eq_right (by omega), ite_eq_left rfl]
  set ι : epsRing N →+* HField := (epsRing N).val.toRingHom with hι
  have ιinj : Function.Injective ι := Subtype.val_injective
  have mapS : ∀ l, PowerSeries.map ι (mk (sR l)) = mk (s l) := fun l => by
    ext n
    rw [PowerSeries.coeff_map, coeff_mk, coeff_mk]
    exact sRv l n
  have sRhead : sR .Y 0 = 1 := by
    refine ιinj ?_
    rw [map_one]
    change (sR .Y 0 : HField) = 1
    rw [sRv, ← ao .Y 0 fun h => zres h.2]
    exact ahead .Y
  have unit : IsUnit (mk (sR .Y)) := by
    rw [isUnit_iff_constantCoeff, constantCoeff_mk, sRhead]
    exact isUnit_one
  obtain ⟨inv, inve⟩ := unit.exists_left_inv
  set HR := mk (sR .X) * inv with hHR
  have HRe : HR * mk (sR .Y) = mk (sR .X) := by rw [hHR, mul_assoc, inve, mul_one]
  set π := atZero N with hπ
  -- the heat of the deformed source
  have heat0 : ∀ k < N, π (coeff k HR) = hK k := by
    have near : ∀ l, ∀ j < N, coeff j (PowerSeries.map π (mk (sR l))) = coeff j (mk (signal hD l))
        := fun l j hj => by
      rw [PowerSeries.coeff_map, coeff_mk, coeff_mk]
      exact sR0 l j hj
    have e := congrArg (PowerSeries.map π) HRe
    rw [map_mul] at e
    have d : (PowerSeries.X : HField⟦X⟧) ^ N ∣
        (PowerSeries.map π HR - heatSeries) * mk (signal hD .Y) := by
      rw [X_pow_dvd_iff]
      intro j hj
      rw [sub_mul, map_sub, sub_eq_zero,
        coeff_mul_congr (PowerSeries.map π HR) (g := mk (signal hD .Y))
          (g' := PowerSeries.map π (mk (sR .Y))) (fun i hi => (near .Y i (by omega)).symm),
        e, near .X j hj]
      exact congrArg (coeff j) (mk_vA_eq hD)
    have u : (mk (signal hD .Y)) * (mk (signal hD .Y))⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by
        rw [constantCoeff_mk, signal_zero]
        exact one_ne_zero)
    have d' := d.mul_right (mk (signal hD .Y))⁻¹
    rw [mul_assoc, u, mul_one, X_pow_dvd_iff] at d'
    intro k hk
    have := d' k hk
    rwa [map_sub, sub_eq_zero, PowerSeries.coeff_map, heatSeries, coeff_mk] at this
  set h : ℕ → epsRing N := fun k =>
    if k < N then coeff k HR else algebraMap Lambda (epsRing N) (liftPoly N (hPos k)) with hh
  have hh0 : ∀ k, π (h k) = hK k := by
    intro k
    simp only [hh]
    split_ifs with hk
    · exact heat0 k hk
    · rw [hπ, atZero_algebraMap, atZeroPoly_liftPoly]
      rfl
  set lam : ℕ → epsRing N := fun k =>
    if k % p = r₁ ∧ bit B .Y k = 1 ∧ bit B .Y (J k) = 0 then eps else 0 with hlam
  have lam0 : ∀ k, π (lam k) = 0 := fun k => by
    simp only [hlam]
    split_ifs
    · exact eps0
    · exact map_zero _
  obtain ⟨wR, wRd, wRval, uniq⟩ := exists_deformed π (h := h) (lam := lam) (mu := fun _ => 0)
    (ρ := J) (σ := fun _ => 0) hh0 lam0 (fun _ => map_zero _) hE
  -- the deformed target
  set w' : ℕ → HField := fun k => if k < N then v k else 0 with hw'
  have deformed : IsDeformed (ι ∘ h) E (ι ∘ lam) (ι ∘ fun _ => 0) J (fun _ => 0) w' := by
    refine ⟨by simp only [hw', N0, ↓reduceIte, v0], fun k hk => ?_, fun k k0 hk hm => ?_,
      fun k hk hkN => ?_⟩
    · simp only [hw', ite_eq_right (show ¬k < N by omega)]
    · rw [sE] at hk
      have hb : bit E .Y k = 0 := by
        refine (bit_binary hE .Y (k := k) (by omega)).resolve_right fun h1 => hm ?_
        refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
        simpa [bit, SkewRestorationClock.Words.support] using h1
      have lamv : (ι ∘ lam) k
          = if k % p = r₁ ∧ bit B .Y k = 1 ∧ bit B .Y (J k) = 0 then ε else 0 := by
        simp only [Function.comp_apply, hlam]
        split_ifs
        · exact epsv
        · exact map_zero _
      rw [lamv]
      simp only [hw', hk, ↓reduceIte]
      by_cases hr1 : k % p = r₁
      · have Jk := Jlt k hk hr1
        have Jr : J k % p = r₂ ∧ e ≤ J k / p := tJ k
        have bk := bit_binary hB .Y (k := k) (by omega)
        have bJ := bit_binary hB .Y (k := J k) (by omega)
        rw [EY k hk.le, ite_eq_left ⟨hk, hr1⟩] at hb
        change min (bit B .Y k) (bit B .Y (J k)) = 0 at hb
        rw [v1 k hk hr1]
        split_ifs with hl
        · have z : w .Y (J k) = 0 := wz .Y _ Jk.le hl.2.2
          rw [v2 _ Jk Jr, IJ k hr1, z, zero_add]
        · have : bit B .Y k = 0 := by
            rcases bk with h1 | h1
            · exact h1
            rcases bJ with h2 | h2
            · exact absurd ⟨hr1, h1, h2⟩ hl
            omega
          rw [wz .Y k hk.le this, mul_zero, zero_mul]
      rw [ite_eq_right fun h' => hr1 h'.1, zero_mul]
      by_cases hr2 : k % p = r₂ ∧ e ≤ k / p
      · have Ik := Ilt k hk hr2.1 hr2.2
        have bk := bit_binary hB .Y (k := k) (by omega)
        have bI := bit_binary hB .Y (k := I k) (by omega)
        rw [EY k hk.le, ite_eq_right fun h' => hr1 h'.2, ite_eq_left ⟨hk, hr2⟩] at hb
        change max (bit B .Y (I k)) (bit B .Y k) = 0 at hb
        rw [v2 k hk hr2, wz .Y k hk.le (by omega), wz .Y _ Ik.le (by omega), add_zero]
      · have no : ¬(k % p = r₁ ∨ k % p = r₂ ∧ e ≤ k / p) := fun h' => h'.elim hr1 hr2
        rw [vo k hk.le no]
        refine wz .Y k hk.le ?_
        rwa [EY k hk.le, ite_eq_right fun h' => hr1 h'.2, ite_eq_right fun h' => hr2 h'.2] at hb
    · rw [sE] at hkN
      have kN : k < N := by
        have := mem_range.1 (mem_filter.1 hk).1
        omega
      have bE : bit E .X k = 0 := by
        have := (mem_filter.1 hk).2
        simp only [bit, SkewRestorationClock.Words.support]
        omega
      simp only [Function.comp_apply, map_zero, zero_mul]
      have e : ∑ j ∈ range (k + 1), ι (h (k - j)) * w' j = coeff k (PowerSeries.map ι HR
          * (R * mk (s .Y))) := by
        rw [mul_comm (PowerSeries.map ι HR), coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        have e1 : h (k - j) = coeff (k - j) HR := by
          simp only [hh, ite_eq_left (show k - j < N by omega)]
        rw [e1, PowerSeries.coeff_map, mul_comm]
        simp only [hw', hv, ite_eq_left (show j < N by omega)]
      have e2 : PowerSeries.map ι HR * (R * mk (s .Y)) = R * mk (s .X) := by
        rw [mul_left_comm, ← mapS .Y, ← map_mul, HRe, mapS .X]
      rw [e, e2, xw]
      exact wz .X k kN.le (by rw [← EX k kN.le]; exact bE)
  have value := uniq ι w' deformed
  -- the multiplier at `ε = 0`
  set bR := mk wR * inv with hbR
  have bRe : bR * mk (sR .Y) = mk wR := by rw [hbR, mul_assoc, inve, mul_one]
  clear_value bR
  have vw : ∀ k ≤ N, v k = (wR k : HField) := by
    intro k hk
    rcases hk.lt_or_eq with hk | rfl
    · have := congrFun value k
      simp only [hw', hk, ↓reduceIte, Function.comp_apply] at this
      exact this
    · rw [vN, wRd.top k sE.le]
      rfl
  have Rb : ∀ m ≤ N, coeff m R = ι (coeff m bR) := by
    have d : (PowerSeries.X : HField⟦X⟧) ^ (N + 1) ∣ (R - PowerSeries.map ι bR) * mk (s .Y) := by
      rw [X_pow_dvd_iff]
      intro j hj
      rw [sub_mul, map_sub, sub_eq_zero, ← mapS .Y, ← map_mul, bRe, PowerSeries.coeff_map,
        coeff_mk, mapS .Y]
      exact vw j (by omega)
    have u : mk (s .Y) * (mk (s .Y))⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
      have : s .Y 0 = 1 := by
        rw [← ao .Y 0 fun h => zres h.2]
        exact ahead .Y
      rw [constantCoeff_mk, this]
      exact one_ne_zero)
    have d' := d.mul_right (mk (s .Y))⁻¹
    rw [mul_assoc, u, mul_one, X_pow_dvd_iff] at d'
    intro m hm
    have := d' m (by omega)
    rwa [map_sub, sub_eq_zero, PowerSeries.coeff_map] at this
  set S := PowerSeries.map π bR with hS
  have S0 : constantCoeff S = 1 := by
    have : coeff 0 bR = 1 := by
      refine ιinj ?_
      rw [← Rb 0 (Nat.zero_le _), coeff_zero_eq_constantCoeff_apply, R00, map_one]
    rw [hS, ← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, this, map_one]
  -- the signals of `D` are the values of the deformed source, up to the terminal
  have split : ∀ l k, k ≤ N → coeff k (S * mk (sig hD l))
      = π (coeff k (bR * mk (sR l))) + if k = N then signal hD l N else 0 := by
    intro l k hk
    have e : sig hD l = signal hD l := funext fun j => (signal_eq_sig hD l j).symm
    rw [e, hS, coeff_mul, coeff_mul, map_sum]
    have each : ∀ x ∈ antidiagonal k, coeff x.1 (PowerSeries.map π bR) * coeff x.2
          (mk (signal hD l))
        = π (coeff x.1 bR * coeff x.2 (mk (sR l)))
          + if x = (0, N) then signal hD l N else 0 := by
      intro x hx
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      rw [PowerSeries.coeff_map, coeff_mk, coeff_mk, map_mul]
      by_cases hx2 : x.2 < N
      · have : x ≠ (0, N) := fun c' => by
          rw [c'] at hx2
          exact lt_irrefl _ hx2
        rw [sR0 l x.2 hx2, ite_eq_right this, add_zero]
      · have x2 : x.2 = N := by omega
        have x1 : x.1 = 0 := by omega
        have : x = (0, N) := Prod.ext x1 x2
        rw [ite_eq_left this, sRtop l x.2 (by omega), map_zero, mul_zero, zero_add, x1, x2,
          ← PowerSeries.coeff_map, ← hS, coeff_zero_eq_constantCoeff_apply, S0, one_mul]
    rw [sum_congr rfl each, sum_add_distrib, sum_ite_eq']
    congr 1
    refine if_congr ?_ rfl rfl
    rw [HasAntidiagonal.mem_antidiagonal, Nat.zero_add]
    exact eq_comm
  have prod : ∀ l k, k ≤ N → ι (coeff k (bR * mk (sR l))) = coeff k (R * mk (s l)) := by
    intro l k hk
    rw [← PowerSeries.coeff_map, map_mul, mapS l, mul_comm, mul_comm R]
    refine coeff_mul_congr _ fun j hj => ?_
    rw [PowerSeries.coeff_map]
    exact (Rb j (by omega)).symm
  have co' := coequal_of_signals hD hE (sD.trans sE.symm) S S0 (fun l k hk hb => ?_)
    (fun l => ?_)
  · refine ⟨co'.1, fun j hj hd => ?_⟩
    rw [co'.2 j (sD.symm ▸ hj), hS, PowerSeries.coeff_map]
    have : coeff j bR = 0 := by
      refine ιinj ?_
      rw [← Rb j hj, Rgrid j hj hd, map_zero]
    rw [this, map_zero]
  · rw [sD] at hk
    rw [split l k hk.le, ite_eq_right hk.ne, add_zero]
    cases l
    · have : coeff k (bR * mk (sR .X)) = 0 := by
        refine ιinj ?_
        rw [prod .X k hk.le, xw, map_zero]
        exact wz .X k hk.le (by rw [← EX k hk.le]; exact hb)
      rw [this, map_zero]
    · rw [bRe, coeff_mk, wRval]
      have := signal_eq_zero_of_bit hE (l := .Y) (sE.symm ▸ hk) hb
      exact this
  · rw [sD, split l N le_rfl, ite_eq_left rfl]
    have : coeff N (bR * mk (sR l)) = 0 := by
      refine ιinj ?_
      rw [prod l N le_rfl, map_zero]
      cases l
      · rw [xw]
        refine wz .X N le_rfl ?_
        rw [← sB]
        exact bit_span hB .X
      · exact vN
    rw [this, map_zero, zero_add]
    exact signal_eq_sig hD l N

end SkewExistenceAyb.PhaseCoords.SortForm
