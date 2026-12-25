/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.ExactGrid
import SkewExistenceAyb.Induction.Quotient
import Batteries.Tactic.OpenPrivate

/-!
# Transport of a multiplier to a new pair of words

* `coequal_of_signals`: a series which carries the two signals of `A` into the supports of `B`,
  through the terminal, is the ratio of the arrow `A → B`, and `A`, `B` are coequal.
* `exists_specialized_ratio`: independent data on the support of `D` specialize the letters of a
  coequal pair `D → E`; the ratio is carried to a series with the same zeros which moves the data
  into the supports of `E`.
-/

open private injective_of_ports specialize_input exists_coord sig_eq_zero num input_eq_num
  from SkewExistenceAyb.Induction.Quotient

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification MvPolynomial
open SkewExistenceAyb.Induction PowerSeries Finset

/-- The support bit of a labeled position. -/
abbrev bit (A : Diagram) (l : Label) (i : ℕ) : ℤ :=
  SkewRestorationClock.Words.support (wordX A) (wordY A) l i

variable {A B D E : Diagram}

theorem mk_vA (hA : IsConnectedSkew A) : mk (vA hA) = mk hK * mk (uA hA) := by
  ext n
  rw [coeff_mk, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk]
  change ∑ j ∈ range (n + 1), hK (n - j) * uA hA j = _
  rw [← sum_range_reflect (fun k => hK k * uA hA (n - k)) (n + 1)]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by omega]

/-- **The transport criterion.**  Let `S` have unit head.  Suppose `S` times each signal of `A`
vanishes on the unoccupied positions of `B` below the span, and keeps the terminal value of the
signal at the span.  Then `A` and `B` are coequal and `S` is the ratio of `A → B`. -/
theorem coequal_of_signals (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hspan : span A = span B) (S : PowerSeries HField) (S0 : constantCoeff S = 1)
    (low : ∀ l, ∀ k < span A, bit B l k = 0 → coeff k (S * mk (sig hA l)) = 0)
    (top : ∀ l, coeff (span A) (S * mk (sig hA l)) = sig hA l (span A)) :
    cellSchur A = cellSchur B ∧ ∀ k ≤ span A, coeff k (ratio hA hB) = coeff k S := by
  have N0 : 0 < span A := span_pos hA
  set u' : ℕ → HField := fun k => if k < span A then coeff k (S * mk (uA hA)) else 0 with hu'
  have head : u' 0 = 1 := by
    simp only [hu', ite_eq_left N0]
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, S0, one_mul, constantCoeff_mk, uA_zero]
  have topU : coeff (span A) (S * mk (uA hA)) = 0 :=
    (top .Y).trans (uA_of_le hA le_rfl)
  have agree : ∀ k ≤ span A, u' k = coeff k (S * mk (uA hA)) := by
    intro k hk
    rcases hk.lt_or_eq with h | rfl
    · exact ite_eq_left h
    · rw [topU]
      exact ite_eq_right (lt_irrefl _)
  have heat' : ∀ k ≤ span A, heat u' k = coeff k (S * mk (vA hA)) := by
    intro k hk
    have e : S * mk (vA hA) = mk hK * (S * mk (uA hA)) := by rw [mk_vA]; ring
    rw [e, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_mk]
    change ∑ j ∈ range (k + 1), hK (k - j) * u' j = _
    rw [← sum_range_reflect (fun j => hK j * coeff (k - j) (S * mk (uA hA))) (k + 1)]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [agree j (by omega), show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega]
  have input : IsInput B u' := by
    refine { head := head, support := fun k hk => ?_, test := fun k hk hkN => ?_ }
    · simp only [hu']
      split_ifs with h
      swap
      · rfl
      refine low .Y k h ?_
      have := (closedWord_wordX_wordY hB).binary_le (k := k) (by omega)
      rcases this.2 with h0 | h1
      · exact h0
      exact absurd (mem_filter.2 ⟨mem_range.2 (by omega), h1⟩) hk
    · obtain ⟨hk, h1⟩ := mem_filter.1 hk
      rw [mem_range] at hk
      have hkA : k < span A := by omega
      rw [heat' k hkA.le]
      refine low .X k hkA ?_
      simp only [bit, SkewRestorationClock.Words.support]
      omega
  have eqU : u' = uA hB := eq_uA hB input
  have eqchi : chi hB = chi hA := by
    rw [← vA_span hB, ← vA_span hA, ← hspan]
    change heat (uA hB) (span A) = vA hA (span A)
    rw [← eqU, heat' _ le_rfl]
    exact top .X
  have co := cellSchur_eq_of_chi_eq hA hB hspan eqchi.symm
  refine ⟨co, fun k hk => ?_⟩
  have hdvd : (PowerSeries.X : PowerSeries HField) ^ (span A + 1) ∣ ratio hA hB - S := by
    have h1 : (PowerSeries.X : PowerSeries HField) ^ (span A + 1) ∣
        (ratio hA hB - S) * mk (uA hA) := by
      rw [X_pow_dvd_iff]
      intro j hj
      rw [sub_mul, ratio_mul, map_sub, coeff_mk, ← eqU, agree j (by omega), sub_self]
    have h2 : mk (uA hA) * (mk (uA hA))⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
      rw [constantCoeff_mk, uA_zero]; exact one_ne_zero)
    have := h1.mul_right (mk (uA hA))⁻¹
    rwa [mul_assoc, h2, mul_one] at this
  have := X_pow_dvd_iff.1 hdvd k (by omega)
  rwa [map_sub, sub_eq_zero] at this

/-- **Specialization of a coequal pair at independent data.**  `a l j` are values on the labeled
positions of `D` below its span, with unit heads, algebraically independent on the native
coordinates.  Then there is a series `R` with unit head and the zeros of the ratio of `D → E`
such that `R` carries the data into the supports of `E` through the terminal. -/
theorem exists_specialized_ratio (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (co : cellSchur D = cellSchur E) (a : Label → ℕ → HField)
    (head : ∀ l, a l 0 = 1) (top : ∀ l, ∀ j, span D ≤ j → a l j = 0)
    (sup : ∀ l, ∀ j < span D, bit D l j = 0 → a l j = 0)
    (ind : AlgebraicIndependent ℚ
      (Sum.elim (fun j : inPos D => a .Y j.1) (fun j : outPos D => a .X j.1))) :
    ∃ R : PowerSeries HField, constantCoeff R = 1 ∧
      (∀ j ≤ span D, coeff j R = 0 ↔ coeff j (ratio hD hE) = 0) ∧
      ∀ l, ∀ j ≤ span D, bit E l j = 0 → coeff j (R * mk (a l)) = 0 := by
  classical
  set M := span D with hM
  have M0 : 0 < M := span_pos hD
  have sE : span E = M := (coequal_invariants hD hE co).1.symm
  -- the specialization of the letters
  set U : PowerSeries HField := mk (a .Y) with hU
  have U0 : constantCoeff U = 1 := by rw [hU, constantCoeff_mk, head]
  have hUi : U⁻¹ * U = 1 := PowerSeries.inv_mul_cancel _ (U0 ▸ one_ne_zero)
  set H := mk (a .X) * U⁻¹ with hH
  set ĥ : ℕ → HField := fun k => coeff k H with hĥ
  have Hmk : mk ĥ = H := PowerSeries.ext fun k => by rw [coeff_mk]
  have HU : H * U = mk (a .X) := by rw [hH, mul_assoc, hUi, mul_one]
  have ĥ0 : ĥ 0 = 1 := by
    have := congrArg (coeff 0) HU
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, U0, mul_one, coeff_mk, head] at this
    change coeff 0 H = 1
    rw [coeff_zero_eq_constantCoeff_apply]
    exact this
  set φ : Lambda →+* HField := (aeval fun k : ℕ+ => ĥ k).toRingHom with hφ
  have φh : ∀ k, φ (hPos k) = ĥ k := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hPos_zero, map_one, ĥ0]
    · rw [hPos, dite_eq_left hk]
      exact aeval_X _ _
  set V := supported ℚ (lettersBelow M) with hV
  have inj : ∀ p ∈ V, p ≠ 0 → φ p ≠ 0 := fun p hp p0 =>
    injective_of_ports hD (u := a .Y) (v := a .X) (head .Y) (head .X)
      (fun k hk hn => by
        refine sup .Y k hk ?_
        have := (closedWord_wordX_wordY hD).binary_le (k := k) (by omega)
        rcases this.2 with h | h
        · exact h
        exact absurd (mem_filter.2 ⟨mem_range.2 (by omega), h⟩) hn)
      (fun k hk hm => by
        refine sup .X k hk ?_
        have := (mem_filter.1 hm).2
        simp only [bit, SkewRestorationClock.Words.support]
        omega) ind ĥ (Hmk.symm ▸ HU) hp p0
  -- representations of signals by the letters below the span
  set ι := algebraMap Lambda HField with hι
  have ιinj : Function.Injective ι := IsFractionRing.injective Lambda HField
  have ι0 : ∀ Q : Lambda, Q ≠ 0 → ι Q ≠ 0 := fun Q h => (map_ne_zero_iff ι ιinj).2 h
  let Rel : HField → HField → Prop := fun x y =>
    ∃ P Q : Lambda, P ∈ V ∧ Q ∈ V ∧ Q ≠ 0 ∧ x = ι P / ι Q ∧ y = φ P / φ Q
  have sub : ∀ x y x' y', Rel x y → Rel x' y' → Rel (x - x') (y - y') := by
    rintro x y x' y' ⟨P, Q, hP, hQ, q0, rfl, rfl⟩ ⟨P', Q', hP', hQ', q0', rfl, rfl⟩
    refine ⟨P * Q' - Q * P', Q * Q', sub_mem (mul_mem hP hQ') (mul_mem hQ hP'),
      mul_mem hQ hQ', mul_ne_zero q0 q0', ?_, ?_⟩
    · rw [map_sub, map_mul, map_mul, map_mul, div_sub_div _ _ (ι0 _ q0) (ι0 _ q0')]
    · rw [map_sub, map_mul, map_mul, map_mul, div_sub_div _ _ (inj _ hQ q0) (inj _ hQ' q0')]
  have mul : ∀ x y x' y', Rel x y → Rel x' y' → Rel (x * x') (y * y') := by
    rintro x y x' y' ⟨P, Q, hP, hQ, q0, rfl, rfl⟩ ⟨P', Q', hP', hQ', q0', rfl, rfl⟩
    refine ⟨P * P', Q * Q', mul_mem hP hP', mul_mem hQ hQ', mul_ne_zero q0 q0', ?_, ?_⟩
    · rw [map_mul, map_mul, div_mul_div_comm]
    · rw [map_mul, map_mul, div_mul_div_comm]
  have zero : Rel 0 0 := ⟨0, 1, zero_mem _, one_mem _, one_ne_zero, by simp, by simp⟩
  have sum : ∀ (s : Finset (ℕ × ℕ)) (x y : ℕ × ℕ → HField), (∀ i ∈ s, Rel (x i) (y i)) →
      Rel (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
    intro s x y
    induction s using Finset.induction with
    | empty => intro _; simpa using zero
    | insert i s hi ih =>
      intro hr
      rw [sum_insert hi, sum_insert hi]
      have h1 := hr i (mem_insert_self _ _)
      have h2 := ih fun k hk => hr k (mem_insert_of_mem hk)
      have := sub _ _ _ _ h1 (sub _ _ _ _ zero h2)
      simpa only [zero_sub, sub_neg_eq_add] using this
  have relzero : ∀ x y, Rel x y → x = 0 → y = 0 := by
    rintro x y ⟨P, Q, -, -, q0, rfl, rfl⟩ h
    have : P = 0 := by
      rcases div_eq_zero_iff.1 h with c | c
      · exact ιinj (by rw [c, map_zero])
      · exact absurd c (ι0 _ q0)
    rw [this, map_zero, zero_div]
  have relne : ∀ x y, Rel x y → y = 0 → x = 0 := by
    rintro x y ⟨P, Q, hP, hQ, q0, rfl, rfl⟩ h
    have : P = 0 := by
      by_contra c
      exact div_ne_zero (inj _ hP c) (inj _ hQ q0) h
    rw [this, map_zero, zero_div]
  have relK : ∀ k < M, Rel (hK k) (ĥ k) := by
    intro k hk
    refine ⟨hPos k, 1, ?_, one_mem _, one_ne_zero, by rw [map_one, div_one]; rfl,
      by rw [map_one, div_one, φh]⟩
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · rw [hPos_zero]; exact one_mem _
    · rw [hPos, dite_eq_left k0]
      exact X_mem_supported.2 (show (⟨k, k0⟩ : ℕ+) ∈ lettersBelow M from hk)
  -- the two inputs and their images
  obtain ⟨S⟩ := nonempty_seats hD
  obtain ⟨T⟩ := nonempty_seats hE
  have memS : S.properDet ∈ V := S.properDet_mem
  have memT : T.properDet ∈ V := by
    have h1 := T.properDet_mem
    rwa [sE] at h1
  have δS := inj _ memS S.properDet_ne_zero
  have δT := inj _ memT T.properDet_ne_zero
  have numS : ∀ j, num S j ∈ V := fun j => by
    have := clearedNum_mem S j
    exact this
  have numT : ∀ j, num T j ∈ V := fun j => by
    have h1 := clearedNum_mem T j
    rw [sE] at h1
    exact h1
  have inS : ∀ j, a .Y j = φ (num S j) / φ S.properDet := by
    refine specialize_input S φ δS (fun m hm => ?_) (head .Y) (fun m hm hmN => ?_)
    · rcases lt_trichotomy m M with h | h | h
      · refine sup .Y m h ?_
        have := (closedWord_wordX_wordY hD).binary_le (k := m) (by omega)
        rcases this.2 with h0 | h1
        · exact h0
        exact absurd (mem_filter.2 ⟨mem_range.2 (by omega), h1⟩) hm
      · exact top .Y m h.ge
      · exact top .Y m h.le
    · have le := mem_range.mp (mem_filter.mp hm).1
      have e : ∑ n ∈ range (m + 1), φ (hPos (m - n)) * a .Y n = coeff m (H * U) := by
        rw [mul_comm H, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine sum_congr rfl fun n _ => ?_
        rw [φh, hU, coeff_mk, mul_comm]
      rw [e, HU, coeff_mk]
      refine sup .X m (by omega) ?_
      have := (mem_filter.1 hm).2
      simp only [bit, SkewRestorationClock.Words.support]
      omega
  set u' : ℕ → HField := fun j => φ (num T j) / φ T.properDet with hu'
  set U' : PowerSeries HField := mk u' with hU'
  have relU : ∀ j, Rel (uA hD j) (a .Y j) := fun j =>
    ⟨num S j, S.properDet, numS j, memS, S.properDet_ne_zero,
      by rw [uA_eq_input hD S, input_eq_num], inS j⟩
  have relU' : ∀ j, Rel (uA hE j) (u' j) := fun j =>
    ⟨num T j, T.properDet, numT j, memT, T.properDet_ne_zero,
      by rw [uA_eq_input hE T, input_eq_num], rfl⟩
  have u'0 : u' 0 = 1 := by
    have h1 : num T 0 = T.properDet := by
      have := input_eq_num T 0
      rw [← uA_eq_input hE T, uA_zero, eq_comm,
        div_eq_one_iff_eq (ι0 _ T.properDet_ne_zero)] at this
      exact ιinj this
    simp only [hu', h1]
    exact div_self δT
  have U'0 : constantCoeff U' = 1 := by rw [hU', constantCoeff_mk, u'0]
  set R := U' * U⁻¹ with hR
  have RU : R * U = U' := by rw [hR, mul_assoc, hUi, mul_one]
  have R0 : constantCoeff R = 1 := by
    rw [hR, map_mul, U'0, one_mul, constantCoeff_inv, U0, inv_one]
  have relR : ∀ j, Rel (coeff j (ratio hD hE)) (coeff j R) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      have split : ∀ (x y : PowerSeries HField), constantCoeff y = 1 →
          coeff j x = coeff j (x * y) -
            ∑ z ∈ (antidiagonal j).erase (j, 0), coeff z.1 x * coeff z.2 y := by
        intro x y hy
        have hm : (j, 0) ∈ antidiagonal j := by simp
        rw [PowerSeries.coeff_mul, ← add_sum_erase _ _ hm,
          coeff_zero_eq_constantCoeff_apply y, hy, mul_one, add_sub_cancel_right]
      rw [split (ratio hD hE) (mk (uA hD)) (by rw [constantCoeff_mk, uA_zero]),
        split R U U0, ratio_mul, RU, coeff_mk, hU', coeff_mk]
      refine sub _ _ _ _ (relU' j) (sum _ _ _ fun z hz => ?_)
      rw [mem_erase, HasAntidiagonal.mem_antidiagonal] at hz
      have hlt : z.1 < j := by
        refine lt_of_le_of_ne (by omega) fun c => hz.1 (Prod.ext c ?_)
        change z.2 = 0
        omega
      refine mul _ _ _ _ (ih z.1 hlt) ?_
      rw [coeff_mk, hU, coeff_mk]
      exact relU z.2
  refine ⟨R, R0, fun j _ => ⟨fun h => relne _ _ (relR j) h, fun h => relzero _ _ (relR j) h⟩,
    fun l j hj hb => ?_⟩
  -- below the span the signals of `E` vanish where `E` is unoccupied
  have outE : j < M → sig hE l j = 0 := fun h => sig_eq_zero hE (sE.symm ▸ h) hb
  cases l
  swap
  · -- the input
    have e : R * mk (a .Y) = U' := RU
    rw [e, hU', coeff_mk]
    refine relzero _ _ (relU' j) ?_
    rcases hj.lt_or_eq with h | h
    · exact outE h
    · exact uA_of_le hE (by omega)
  -- the output
  have relV : ∀ (C : Diagram) (hC : IsConnectedSkew C) (w : ℕ → HField),
      (∀ n, Rel (uA hC n) (w n)) → j < M → Rel (vA hC j) (coeff j (H * mk w)) := by
    intro C hC w hw h
    have e1 : vA hC j = coeff j (mk hK * mk (uA hC)) := by rw [← mk_vA, coeff_mk]
    rw [e1, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum _ _ _ fun z hz => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hz
    rw [coeff_mk, coeff_mk, coeff_mk]
    exact mul _ _ _ _ (relK _ (by omega)) (hw _)
  have eRV : R * (H * U) = H * U' := by rw [← RU]; ring
  rcases hj.lt_or_eq with h | h
  · have z : coeff j (H * U') = 0 :=
      relzero _ _ (relV E hE u' relU' h) (outE h)
    have hdvd : (PowerSeries.X : PowerSeries HField) ^ M ∣ R * mk (a .X) - H * U' := by
      rw [← HU, eRV, sub_self]
      exact dvd_zero _
    have := X_pow_dvd_iff.1 hdvd j h
    rw [map_sub, sub_eq_zero] at this
    rw [this, z]
  -- the terminal: the two words have the same monic
  · rw [← HU, eRV]
    have chiEq : vA hD M = vA hE M := by
      have e1 := vA_span hD
      have e2 := vA_span hE
      rw [← hM] at e1
      rw [sE] at e2
      have l : lastLetter hD = lastLetter hE := Subtype.ext (hM.symm.trans sE.symm)
      rw [e1, e2]
      simp only [chi, l, co]
    have diff : ∑ z ∈ antidiagonal M, ĥ z.1 * (u' z.2 - a .Y z.2) = 0 := by
      have key : Rel (∑ z ∈ antidiagonal M, hK z.1 * (uA hE z.2 - uA hD z.2))
          (∑ z ∈ antidiagonal M, ĥ z.1 * (u' z.2 - a .Y z.2)) := by
        refine sum _ _ _ fun z hz => ?_
        rw [HasAntidiagonal.mem_antidiagonal] at hz
        rcases Nat.eq_zero_or_pos z.2 with c | c
        · rw [c, uA_zero, uA_zero, u'0, head, sub_self, mul_zero, mul_zero]
          exact zero
        exact mul _ _ _ _ (relK _ (by omega)) (sub _ _ _ _ (relU' _) (relU _))
      refine relzero _ _ key ?_
      have e : ∀ (C : Diagram) (hC : IsConnectedSkew C),
          ∑ z ∈ antidiagonal M, hK z.1 * uA hC z.2 = vA hC M := by
        intro C hC
        have := congrArg (coeff M) (mk_vA hC)
        rw [coeff_mk, PowerSeries.coeff_mul] at this
        simpa only [coeff_mk] using this.symm
      simp only [mul_sub, sum_sub_distrib]
      rw [e E hE, e D hD, chiEq, sub_self]
    have e : coeff M (H * U') - coeff M (H * U) = 0 := by
      rw [← map_sub, ← mul_sub, PowerSeries.coeff_mul, ← diff]
      refine sum_congr rfl fun z _ => ?_
      rw [map_sub, hU', hU, coeff_mk, coeff_mk]
    rw [h]
    rw [HU, coeff_mk, top _ _ le_rfl, sub_zero] at e
    exact e

end SkewExistenceAyb.Grids
