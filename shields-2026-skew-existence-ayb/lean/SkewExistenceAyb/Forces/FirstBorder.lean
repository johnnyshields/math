/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Border
import SkewExistenceAyb.Forces.Separation

/-!
# The last column of the longer row

For the two bottom rows `H_i` with `B f = 0`, `B = H_2 - H_1`, triangularity of the force alone
gives `B_q = 0` for every column `q > K - z`, `K` the later of the two stops.  At the column `K`
of a first whole `[0, K]` the row is `n / χ` with `χ = h_K + γ`, so the two borders agree or both
numerators vanish.

* `rows_agree_beyond`: `H_1(q) = H_2(q)` for `q > K - z`.
* `first_column`: the last column of a first whole is `g / (h_K + γ)`.
* `first_border`: two first wholes with the same end have equal monics and numerators, or both
  numerators vanish.
* `longer_border_vanishes`: a first whole ending beyond the other stop has numerator zero.

The case of equal monics is not resolved further: that the two first wholes are then the same is
the pole comparison of the paper, which is not formalized.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {n : ℕ}

/-- **The rows agree beyond `K - z`**, from the scalar equation alone. -/
theorem rows_agree_beyond (W₁ W₂ : WeakMask n) {z K : ℕ} (z0 : 0 < z)
    (u : PowerSeries HField) (u0 : coeff 0 u = 1) (hu : ∀ t < z, coeff t u ∈ lettersBefore z)
    (w : Fin (n + 1)) (η : HField)
    (K₁ : (W₁.stopFrom w).val ≤ K) (K₂ : (W₂.stopFrom w).val ≤ K)
    (hinv : ∀ t ≤ w.val, coeff t u⁻¹ ∈ lettersBefore (max z (K + 1)))
    (hη : η ∈ lettersBefore (max z (K + 1)))
    (scalar : ∑ l, (W₂.stopPostRow u w η l - W₁.stopPostRow u w η l) * postForce u z l.val = 0)
    (q : Fin (n + 1)) (hq : K < q.val + z) : W₁.stopPostRow u w η q = W₂.stopPostRow u w η q := by
  have low : ∀ W : WeakMask n, (W.stopFrom w).val ≤ K →
      ∀ l, W.stopPostRow u w η l ∈ lettersBefore (max z (K + 1)) := fun W hW =>
    stopPostRow_low W u w η (lt_of_lt_of_le (Nat.lt_succ_of_le hW) (le_max_right _ _)) hinv hη
  have sep := force_separation_from z0 (le_max_left z (K + 1)) u u0
    (fun k hk => lettersBefore_mono (le_max_left _ _) (hu k hk))
    (fun l => W₂.stopPostRow u w η l - W₁.stopPostRow u w η l)
    (fun y => sub_mem (low W₂ K₂ y) (low W₁ K₁ y))
    (by rw [scalar]; exact zero_mem _) q (by omega)
  exact (sub_eq_zero.1 sep).symm

/-- **The last column of a first whole** `[0, K]`, `0 < K`: it is `g / χ` with `g` of head one,
`χ = h_K + γ`, and `g`, `γ` over the letters below `K`. -/
theorem first_column (W : WeakMask n) (h0 : (0 : Fin (n + 1)) ∈ W.S) (K : Fin (n + 1))
    (first : W.stopFrom 0 = K) (K0 : 0 < K.val) :
    ∃ (g : Fin (n + 1) → HField) (γ : HField), g 0 = 1 ∧
      (∀ x, g x ∈ lettersBefore K.val) ∧ γ ∈ lettersBefore K.val ∧ hK K.val + γ ≠ 0 ∧
      ∀ x ≤ K, W.inverse x K = g x / (hK K.val + γ) := by
  have stop : W.IsStop K := first ▸ (W.stopFrom_spec 0).2
  have before : ∀ j : Fin (n + 1), j < K →
      (W.P.filter (· ≤ j)).card < (W.S.filter (· ≤ j)).card := by
    intro j hj
    refine lt_of_le_of_ne (W.weak j) fun c => ?_
    have : W.stopFrom 0 ≤ j := min'_le _ _ (mem_filter.2 ⟨mem_univ _, Fin.zero_le _, c.symm⟩)
    exact not_le.2 hj (first ▸ this)
  set j : Fin (n + 1) := ⟨K.val - 1, by omega⟩ with hj
  have jv : j.val = K.val - 1 := rfl
  have jK : j < K := by
    rw [Fin.lt_def]
    omega
  have h1 := before j jK
  have h2 := card_le_step W.P j K (by omega)
  have h3 := card_le_step W.S j K (by omega)
  have h4 : (W.S.filter (· ≤ K)).card = (W.P.filter (· ≤ K)).card := stop
  have KS : K ∉ W.S := by
    intro c
    have : W.S.filter (· ≤ K) = insert K (W.S.filter (· ≤ j)) := by
      ext x
      simp only [mem_filter, mem_insert, Fin.le_def, Fin.ext_iff, jv]
      constructor
      · rintro ⟨hx, le⟩
        rcases eq_or_lt_of_le le with e | e
        · exact Or.inl e
        · exact Or.inr ⟨hx, by omega⟩
      · rintro (e | ⟨hx, le⟩)
        · have : x = K := Fin.ext e
          exact ⟨this ▸ c, e.le⟩
        · exact ⟨hx, by omega⟩
    rw [this, card_insert_of_notMem fun c' => by
      have : K.val ≤ j.val := (mem_filter.1 c').2
      omega] at h4
    omega
  have Scard : (W.S.filter (· ≤ K)).card = (W.S.filter (· ≤ j)).card := by
    congr 1
    refine filter_congr fun x hx => ?_
    have : x.val ≠ K.val := fun e => KS (Fin.ext e ▸ hx)
    simp only [Fin.le_def, jv]
    omega
  -- the balanced mask without the input `0` and the test `K`
  set S' : Finset (Fin (n + 1)) := (W.S.filter (· ≤ j)).erase 0 with hS'
  set P' : Finset (Fin (n + 1)) := W.P.filter (· ≤ j) with hP'
  have h0j : (0 : Fin (n + 1)) ∈ W.S.filter (· ≤ j) := mem_filter.2 ⟨h0, Fin.zero_le _⟩
  have bal : S'.card = P'.card := by
    rw [hS', hP', card_erase_of_mem h0j]
    have := before j jK
    have := card_le_step W.P j K (by omega)
    omega
  let V : WeakMask n :=
    { S := S'
      P := P'
      card_eq := bal
      weak := fun i => by
        have cut : ∀ (s : Finset (Fin (n + 1))),
            (s.filter (· ≤ j)).filter (· ≤ i) = s.filter (· ≤ min i j) := by
          intro s
          rw [filter_filter]
          exact filter_congr fun x _ => by rw [le_min_iff, and_comm]
        have m : (0 : Fin (n + 1)) ∈ W.S.filter (· ≤ min i j) :=
          mem_filter.2 ⟨h0, Fin.zero_le _⟩
        rw [hS', hP', filter_erase, cut, cut, card_erase_of_mem m]
        have : min i j < K := lt_of_le_of_lt (min_le_right _ _) jK
        have := before _ this
        omega }
  have hV := V.isPaddedInverse
  have Vstop : V.IsStop j := by
    change (S'.filter (· ≤ j)).card = (P'.filter (· ≤ j)).card
    rw [filter_true_of_mem fun x hx => (mem_filter.1 (mem_erase.1 hx).2).2,
      filter_true_of_mem fun x hx => (mem_filter.1 hx).2, bal]
  set e : Fin (n + 1) → HField := Pi.single 0 1 with he
  set f : Fin (n + 1) → HField := heatSquare n *ᵥ e with hf
  set g : Fin (n + 1) → HField := e - V.inverse *ᵥ f with hg
  have fval : ∀ p, f p = hK p.val := by
    intro p
    rw [hf, he, mulVec_single_one]
    change heatSquare n p 0 = _
    rw [heatSquare_eq_toep, toep, of_apply, ite_eq_left (Fin.zero_le p), Fin.val_zero,
      Nat.sub_zero, hS, PowerSeries.coeff_mk]
  have Lf : ∀ x, x ∉ S' → (V.inverse *ᵥ f) x = 0 := by
    intro x hx
    change ∑ p, V.inverse x p * f p = 0
    exact sum_eq_zero fun p _ => by
      rw [show V.inverse x p = 0 from by_contra fun c => hx (hV.support _ _ c).1, zero_mul]
  have g0 : g 0 = 1 := by
    rw [hg, Pi.sub_apply, Lf 0 (notMem_erase _ _), sub_zero, he, Pi.single_eq_same]
  have gS : ∀ x, x ∉ W.S.filter (· ≤ j) → g x = 0 := by
    intro x hx
    have x0 : x ≠ 0 := fun c => hx (c ▸ h0j)
    rw [hg, Pi.sub_apply, Lf x fun c => hx (mem_erase.1 c).2, sub_zero, he,
      Pi.single_eq_of_ne x0]
  have solve : ∀ p ∈ P', (heatSquare n *ᵥ g) p = 0 := by
    intro p hp
    have : (heatSquare n *ᵥ (V.inverse *ᵥ f)) p = f p := by
      rw [mulVec_mulVec]
      change ∑ q, (heatSquare n * V.inverse) p q * f q = f p
      rw [sum_eq_single p]
      · rw [hV.right p hp p hp, ite_eq_left rfl, one_mul]
      · intro q _ hq
        by_cases hqP : q ∈ P'
        · rw [hV.right p hp q hqP, ite_eq_right hq.symm, zero_mul]
        · rw [show (heatSquare n * V.inverse) p q = 0 from by
            rw [mul_apply]
            exact sum_eq_zero fun x _ => by
              rw [show V.inverse x q = 0 from by_contra fun c => hqP (hV.support _ _ c).2,
                mul_zero],
            zero_mul]
      · exact fun c => absurd (mem_univ _) c
    rw [hg, mulVec_sub, Pi.sub_apply, this, sub_self]
  have glow : ∀ x, g x ∈ lettersBefore K.val := by
    intro x
    have el : e x ∈ lettersBefore K.val := by
      rw [he]
      rcases eq_or_ne x 0 with rfl | hx
      · rw [Pi.single_eq_same]
        exact one_mem _
      · rw [Pi.single_eq_of_ne hx]
        exact zero_mem _
    rw [hg, Pi.sub_apply]
    refine sub_mem el ?_
    change ∑ p, V.inverse x p * f p ∈ _
    refine sum_mem fun p _ => ?_
    by_cases hp : p ∈ P'
    swap
    · rw [show V.inverse x p = 0 from by_contra fun c => hp (hV.support _ _ c).2, zero_mul]
      exact zero_mem _
    by_cases hx : x ∈ S'
    swap
    · rw [show V.inverse x p = 0 from by_contra fun c => hx (hV.support _ _ c).1, zero_mul]
      exact zero_mem _
    have pj : p ≤ j := (mem_filter.1 hp).2
    have pv : p.val ≤ j.val := pj
    have low := inverse_low V j Vstop x p (mem_filter.1 (mem_erase.1 hx).2).2 pj
    refine mul_mem (lettersBefore_mono (by omega) low) ?_
    rw [fval]
    exact hK_mem_lettersBefore (by omega)
  -- the value of the omitted test
  set χ := (heatSquare n *ᵥ g) K with hχ
  set γ := χ - hK K.val with hγ
  have χe : hK K.val + γ = χ := by
    rw [hγ, add_sub_cancel]
  have γlow : γ ∈ lettersBefore K.val := by
    have split : χ = hK K.val + ∑ s ∈ univ.erase 0, heatSquare n K s * g s := by
      rw [hχ]
      change ∑ s, heatSquare n K s * g s = _
      rw [← add_sum_erase univ _ (mem_univ (0 : Fin (n + 1))), g0, mul_one,
        heatSquare_eq_toep, toep, of_apply, ite_eq_left (Fin.zero_le K), Fin.val_zero,
        Nat.sub_zero, hS, PowerSeries.coeff_mk]
    rw [hγ, split, add_sub_cancel_left]
    refine sum_mem fun s hs => ?_
    have s0 : s.val ≠ 0 := fun c => (mem_erase.1 hs).1 (Fin.ext c)
    refine mul_mem ?_ (glow s)
    rw [heatSquare_eq_toep, toep, of_apply]
    split_ifs with c
    · have : s.val ≤ K.val := c
      rw [hS, PowerSeries.coeff_mk]
      exact hK_mem_lettersBefore (by omega)
    · exact zero_mem _
  have tests : ∀ p ∈ W.P, p < K → p ∈ P' := by
    intro p hp pK
    have : p.val < K.val := pK
    exact mem_filter.2 ⟨hp, by rw [Fin.le_def]; omega⟩
  have C := (W.cut K stop).isPaddedInverse
  have KP : K ∈ W.P := by
    by_contra c
    have : W.P.filter (· ≤ K) = W.P.filter (· ≤ j) := by
      refine filter_congr fun x hx => ?_
      have : x.val ≠ K.val := fun e => c (Fin.ext e ▸ hx)
      simp only [Fin.le_def, jv]
      omega
    have := congrArg card this
    change P'.card < _ at h1
    change _ = P'.card at this
    omega
  have gC : ∀ x, x ∉ (W.cut K stop).S → g x = 0 := by
    intro x hx
    refine gS x fun c => hx ?_
    obtain ⟨cS, cj⟩ := mem_filter.1 c
    exact mem_filter.2 ⟨cS, le_trans cj jK.le⟩
  have χ0 : χ ≠ 0 := by
    intro c
    have zero : g = 0 := by
      refine eq_zero_of_paddedInverse C g gC fun p hp => ?_
      obtain ⟨pP, pK⟩ := mem_filter.1 hp
      rcases eq_or_lt_of_le pK with e' | e'
      · rw [e', ← hχ, c]
      · exact solve p (tests p pP e')
    have := congrFun zero 0
    rw [g0] at this
    exact one_ne_zero this
  refine ⟨g, γ, g0, glow, γlow, χe.symm ▸ χ0, fun x hx => ?_⟩
  rw [χe, ← W.inverse_cut K stop x K hx le_rfl]
  set r : Fin (n + 1) → HField := fun x => (W.cut K stop).inverse x K with hr
  have KC : K ∈ (W.cut K stop).P := mem_filter.2 ⟨KP, le_rfl⟩
  have zero : r - χ⁻¹ • g = 0 := by
    refine eq_zero_of_paddedInverse C _ (fun y hy => ?_) (fun p hp => ?_)
    · rw [Pi.sub_apply, Pi.smul_apply, gC y hy, smul_zero, sub_zero]
      exact by_contra fun c => hy (C.support _ _ c).1
    · have rT : (heatSquare n *ᵥ r) p = if p = K then 1 else 0 := C.right p hp K KC
      rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, rT, smul_eq_mul]
      obtain ⟨pP, pK⟩ := mem_filter.1 hp
      rcases eq_or_lt_of_le pK with e' | e'
      · rw [ite_eq_left e', e', ← hχ, inv_mul_cancel₀ χ0, sub_self]
      · rw [ite_eq_right e'.ne, solve p (tests p pP e'), mul_zero, sub_zero]
  have := congrFun zero x
  rw [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, sub_eq_zero] at this
  change r x = _
  rw [this, smul_eq_mul, inv_mul_eq_div]

/-- The row at the last column of a first whole is `(M g)_w - η g_0` over the monic. -/
theorem postRow_last_column (W : WeakMask n) (h0 : (0 : Fin (n + 1)) ∈ W.S) (K : Fin (n + 1))
    (first : W.stopFrom 0 = K) (K0 : 0 < K.val) (w : Fin (n + 1)) (touch : W.stopFrom w = K)
    (u : PowerSeries HField) (hinv : ∀ t ≤ w.val, coeff t u⁻¹ ∈ lettersBefore K.val)
    (η : HField) (hη : η ∈ lettersBefore K.val) :
    ∃ num γ : HField, num ∈ lettersBefore K.val ∧ γ ∈ lettersBefore K.val ∧
      W.stopPostRow u w η K = num / (hK K.val + γ) := by
  obtain ⟨g, γ, g0, glow, γlow, _, col⟩ := first_column W h0 K first K0
  have wK : w ≤ K := touch ▸ (W.stopFrom_spec w).1
  refine ⟨(∑ x ∈ univ.filter (· ≤ w), toep n u⁻¹ w x * g x) - η * g 0, γ, ?_, γlow, ?_⟩
  · refine sub_mem (sum_mem fun x _ => mul_mem ?_ (glow x)) (mul_mem hη (glow 0))
    rw [toep, of_apply]
    split_ifs
    · exact hinv _ (Nat.sub_le _ _)
    · exact zero_mem _
  · have row : (toep n u⁻¹ * W.inverse) w K
        = (∑ x ∈ univ.filter (· ≤ w), toep n u⁻¹ w x * g x) / (hK K.val + γ) := by
      rw [mul_apply, sum_div, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      split_ifs with h
      · rw [col x (le_trans h wK), mul_div_assoc]
      · rw [toep, of_apply, ite_eq_right h, zero_mul]
    rw [stopPostRow_eq]
    change (toep n u⁻¹ * W.inverse) w K - η * W.inverse 0 K = _
    rw [row, col 0 (Fin.zero_le _), sub_div, mul_div_assoc]

/-- **The first border.**  Two bottom masks whose first whole ends at `K` and touches `w`: the
two borders agree, or both numerators vanish. -/
theorem first_border (W₁ W₂ : WeakMask n) (h₁ : (0 : Fin (n + 1)) ∈ W₁.S)
    (h₂ : (0 : Fin (n + 1)) ∈ W₂.S) (K : Fin (n + 1)) (f₁ : W₁.stopFrom 0 = K)
    (f₂ : W₂.stopFrom 0 = K) (K0 : 0 < K.val) (w : Fin (n + 1)) (t₁ : W₁.stopFrom w = K)
    (t₂ : W₂.stopFrom w = K) {z : ℕ} (z0 : 0 < z) (u : PowerSeries HField)
    (u0 : coeff 0 u = 1) (hu : ∀ t < z, coeff t u ∈ lettersBefore z) (η : HField)
    (hinv : ∀ t ≤ w.val, coeff t u⁻¹ ∈ lettersBefore K.val) (hη : η ∈ lettersBefore K.val)
    (scalar : ∑ l, (W₂.stopPostRow u w η l - W₁.stopPostRow u w η l) * postForce u z l.val
      = 0) :
    ∃ n₁ γ₁ n₂ γ₂ : HField, W₁.stopPostRow u w η K = n₁ / (hK K.val + γ₁) ∧
      W₂.stopPostRow u w η K = n₂ / (hK K.val + γ₂) ∧
      (γ₁ = γ₂ ∧ n₁ = n₂ ∨ γ₁ ≠ γ₂ ∧ n₁ = 0 ∧ n₂ = 0) := by
  obtain ⟨n₁, γ₁, ln₁, lγ₁, e₁⟩ := postRow_last_column W₁ h₁ K f₁ K0 w t₁ u hinv η hη
  obtain ⟨n₂, γ₂, ln₂, lγ₂, e₂⟩ := postRow_last_column W₂ h₂ K f₂ K0 w t₂ u hinv η hη
  refine ⟨n₁, γ₁, n₂, γ₂, e₁, e₂, ?_⟩
  have le : K.val ≤ max z (K.val + 1) := le_trans (Nat.le_succ _) (le_max_right _ _)
  have same := rows_agree_beyond W₁ W₂ (K := K.val) z0 u u0 hu w η (by rw [t₁]) (by rw [t₂])
    (fun t ht => lettersBefore_mono le (hinv t ht)) (lettersBefore_mono le hη) scalar K
    (by omega)
  rw [e₁, e₂, ← sub_eq_zero] at same
  set ℓ : ℕ+ := ⟨K.val, K0⟩ with hℓ
  have hℓv : (ℓ : ℕ) = K.val := rfl
  have d : ∀ x ∈ lettersBefore K.val, dh ℓ x = 0 := fun x hx => hx ℓ (by omega)
  exact (borders_separate ℓ n₁ n₂ γ₁ γ₂ 0 (d _ ln₁) (d _ ln₂) (d _ lγ₁) (d _ lγ₂) (dh_zero ℓ)
    same).2

/-- **A first whole ending beyond the other stop has numerator zero**: its row vanishes at its
last column. -/
theorem longer_border_vanishes (W₁ W₂ : WeakMask n) (w K : Fin (n + 1))
    (t₁ : W₁.stopFrom w = K) (t₂ : W₂.stopFrom w < K) {z : ℕ} (z0 : 0 < z)
    (u : PowerSeries HField) (u0 : coeff 0 u = 1) (hu : ∀ t < z, coeff t u ∈ lettersBefore z)
    (η : HField) (hinv : ∀ t ≤ w.val, coeff t u⁻¹ ∈ lettersBefore (max z (K.val + 1)))
    (hη : η ∈ lettersBefore (max z (K.val + 1)))
    (scalar : ∑ l, (W₂.stopPostRow u w η l - W₁.stopPostRow u w η l) * postForce u z l.val
      = 0) : W₁.stopPostRow u w η K = 0 := by
  have lt : (W₂.stopFrom w).val < K.val := t₂
  rw [rows_agree_beyond W₁ W₂ (K := K.val) z0 u u0 hu w η (by rw [t₁]) lt.le hinv hη scalar K
    (by omega), stopPostRow_eq_zero W₂ u w η K t₂]

end SkewExistenceAyb.Forces
