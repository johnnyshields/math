/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CellComp.Reading
import SkewExistenceAyb.Boundary.Letters

/-!
# The neutral continuation from the parent

The single-inner form of `lem:center-reading` in the literal case of `lem:narrow-reference`.
The data on `ω ∘ R` against its turn are local: they involve the inputs of `ω ∘ R` and of its
turn below `t + b`.  So they are those of the parent as soon as these inputs agree with the
parent's (`neutralData_of_parent`), and the inputs agree when the letters do through a common cut
(`uA_eq_of_cut`).
-/

namespace SkewExistenceAyb.CellComp

open Finset PowerSeries SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Induction

variable {A B' F G : Diagram} {M N g b t c ε : ℕ} {B : ZMod g → HField}
  {Φ : ℕ → ZMod b → HField}

/-- **Inputs agree through a common cut** when the letters do. -/
theorem uA_eq_of_cut (hA : IsConnectedSkew A) (hB : IsConnectedSkew B') {c : ℕ}
    (cA : IsCut A c) (cB : IsCut B' c)
    (words : ∀ k ≤ c, wordX B' k = wordX A k ∧ wordY B' k = wordY A k) :
    ∀ i ≤ c, uA hA i = uA hB i := by
  obtain ⟨P, hP, sP, wP, uP⟩ := exists_prefix hA cA
  obtain ⟨Q, hQ, sQ, wQ, uQ⟩ := exists_prefix hB cB
  have same : ∀ k ≤ span P, wordX Q k = wordX P k ∧ wordY Q k = wordY P k := by
    intro k hk
    rcases Nat.lt_or_ge k (c + 1) with lt | ge
    · rw [(wQ k (by omega)).1, (wQ k (by omega)).2, (wP k (by omega)).1, (wP k (by omega)).2]
      exact words k (by omega)
    · have e : k = c + 1 := by omega
      have p := (closedWord_wordX_wordY hP).cap_span
      have q := (closedWord_wordX_wordY hQ).cap_span
      rw [sP] at p
      rw [sQ] at q
      rw [e]
      exact ⟨by rw [p.2, q.2], by rw [p.1, q.1]⟩
  have u : uA hP = uA hQ := SkewExistenceAyb.uA_congr hP hQ (by rw [sP, sQ]) same
  intro i hi
  rw [← uP i hi, ← uQ i hi, u]

/-- The log coefficient at `i` depends on the inputs through `i`. -/
private theorem coeff_zlog_congr {A A' : Diagram} (hA : IsConnectedSkew A)
    (hA' : IsConnectedSkew A') {n i : ℕ} (hi : i < n) (e : ∀ k < n, uA hA k = uA hA' k) :
    coeff i (zlog hA) = coeff i (zlog hA') := by
  have d : (X : PowerSeries HField) ^ n ∣ uS hA - uS hA' :=
    X_pow_dvd_iff.2 fun k hk => by rw [map_sub, uS, uS, coeff_mk, coeff_mk, e k hk, sub_self]
  have one : ∀ {D : Diagram} (hD : IsConnectedSkew D), constantCoeff (uS hD) ≠ 0 := by
    intro D hD
    rw [← coeff_zero_eq_constantCoeff_apply, uS, coeff_mk, uA_zero]
    exact one_ne_zero
  have inv : (X : PowerSeries HField) ^ n ∣ (uS hA)⁻¹ - (uS hA')⁻¹ := by
    have f : (uS hA)⁻¹ - (uS hA')⁻¹ = -((uS hA)⁻¹ * (uS hA')⁻¹ * (uS hA - uS hA')) := by
      have a := PowerSeries.mul_inv_cancel _ (one hA)
      have a' := PowerSeries.mul_inv_cancel _ (one hA')
      linear_combination (uS hA')⁻¹ * a - (uS hA)⁻¹ * a'
    rw [f]
    exact dvd_neg.2 (d.mul_left _)
  have der : (X : PowerSeries HField) ^ n
      ∣ X * PowerSeries.derivative (uS hA) - X * PowerSeries.derivative (uS hA') := by
    refine X_pow_dvd_iff.2 fun k hk => ?_
    rw [map_sub, sub_eq_zero]
    cases k with
    | zero => simp
    | succ k =>
      rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_derivative, coeff_derivative, uS, uS,
        coeff_mk, coeff_mk, e (k + 1) hk]
  have all : (X : PowerSeries HField) ^ n ∣ zlog hA - zlog hA' := by
    have f : zlog hA - zlog hA'
        = (X * PowerSeries.derivative (uS hA) - X * PowerSeries.derivative (uS hA')) * (uS hA)⁻¹
          + X * PowerSeries.derivative (uS hA') * ((uS hA)⁻¹ - (uS hA')⁻¹) := by
      unfold zlog
      ring
    rw [f]
    exact dvd_add (der.mul_right _) (inv.mul_left _)
  have := X_pow_dvd_iff.1 all i hi
  rwa [map_sub, sub_eq_zero] at this

/-- **The data on the neutral continuation from the parent.**  Let `R` be an outer of span at
least three such that the inputs of `χ.ω ∘ R` agree with those of `F` below `t + b`, and those of
its turn with those of `G^*` below `t + b` and of `F^*` below `b`.  Then the data of the center on
`F`, `G` are data on `χ.ω ∘ R`. -/
theorem neutralData_of_parent {χ : Chart} (hχ : χ.IsProperLegal) (per : χ.period = t)
    (bt : b < t) {h : Coequal F G N} (long : t + b + g ≤ N)
    (D : CenterData h t g b c ε B Φ) {R : Diagram} (hR : IsConnectedSkew R) (J : 3 ≤ span R)
    (hC : IsConnectedSkew (χ.ω.compose R))
    (left : ∀ i < t + b, uA hC i = uA h.left i)
    (turned : ∀ i < t + b,
      uA (isConnectedSkew_rotate hC) i = uA (isConnectedSkew_rotate h.right) i)
    (base : ∀ i < b, uA (isConnectedSkew_rotate hC) i = uA (isConnectedSkew_rotate h.left) i) :
    NeutralData χ t g b c ε B Φ := by
  have pert : χ.ω.period = (t : ℕ) := per
  set M := span (χ.ω.compose R) with hM
  have sM : M = span R * t + χ.ω.width :=
    SkewRestorationClock.Strip.span_compose_nat hχ.2.2.2 pert hR
  have three : 3 * t ≤ M := by
    have : 3 * t ≤ span R * t := Nat.mul_le_mul_right t J
    omega
  have rr : SkewGluing.rotate (SkewGluing.rotate R) = R := SkewGluing.rotate_rotate
  have orig : Coequal (χ.ω.compose R) (χ.ω.compose (SkewGluing.rotate (SkewGluing.rotate R)))
      M := by
    rw [rr]
    exact ⟨hC, hC, rfl, hM.symm⟩
  refine ⟨R, M, hR, J, orig, ?_⟩
  have inR : ∀ i < t + b, uA orig.right i = uA hC i := by
    intro i _
    have e : χ.ω.compose (SkewGluing.rotate (SkewGluing.rotate R)) = χ.ω.compose R := by rw [rr]
    exact congrFun (Induction.uA_congr orig.right hC e) i
  have εg := D.width
  have gb : g ≤ b := Nat.le_of_dvd (by have := D.rem_lt; omega) D.dvd
  -- the log rows
  have rows : ∀ i < t + b, logRow orig.left (isConnectedSkew_rotate orig.right) i
      = logRow h.left (isConnectedSkew_rotate h.right) i := by
    intro i hi
    have eT : uA (isConnectedSkew_rotate orig.right) = uA (isConnectedSkew_rotate hC) := by
      have e : SkewGluing.rotate (χ.ω.compose (SkewGluing.rotate (SkewGluing.rotate R)))
          = SkewGluing.rotate (χ.ω.compose R) := by rw [rr]
      exact Induction.uA_congr _ _ e
    unfold logRow
    rw [coeff_zlog_congr (isConnectedSkew_rotate orig.right) (isConnectedSkew_rotate h.right) hi
        (fun k hk => by rw [eT]; exact turned k hk),
      coeff_zlog_congr orig.left h.left hi left]
  -- the weight
  have weight : ∀ s < b, coeff s (wS orig.turn.left)⁻¹ = coeff s (wS h.turn.left)⁻¹ := by
    have d : (X : PowerSeries HField) ^ b ∣ wS orig.turn.left - wS h.turn.left := by
      have d1 : (X : PowerSeries HField) ^ b ∣ uS orig.left - uS h.left :=
        X_pow_dvd_iff.2 fun k hk => by
          rw [map_sub, uS, uS, coeff_mk, coeff_mk, left k (by omega), sub_self]
      have d2 : (X : PowerSeries HField) ^ b
          ∣ uS (isConnectedSkew_rotate orig.left) - uS (isConnectedSkew_rotate h.left) :=
        X_pow_dvd_iff.2 fun k hk => by
          rw [map_sub, uS, uS, coeff_mk, coeff_mk, base k hk, sub_self]
      have f : wS orig.turn.left - wS h.turn.left
          = (uS orig.left - uS h.left) * uS (isConnectedSkew_rotate orig.left)
            + uS h.left * (uS (isConnectedSkew_rotate orig.left)
              - uS (isConnectedSkew_rotate h.left)) := by
        change uS orig.left * uS (isConnectedSkew_rotate orig.left)
          - uS h.left * uS (isConnectedSkew_rotate h.left) = _
        ring
      rw [f]
      exact dvd_add (d1.mul_right _) (d2.mul_left _)
    have inv : (X : PowerSeries HField) ^ b
        ∣ (wS orig.turn.left)⁻¹ - (wS h.turn.left)⁻¹ := by
      have a := PowerSeries.mul_inv_cancel _ (constantCoeff_wS orig.turn.left)
      have a' := PowerSeries.mul_inv_cancel _ (constantCoeff_wS h.turn.left)
      have f : (wS orig.turn.left)⁻¹ - (wS h.turn.left)⁻¹
          = -((wS orig.turn.left)⁻¹ * (wS h.turn.left)⁻¹
            * (wS orig.turn.left - wS h.turn.left)) := by
        linear_combination (wS h.turn.left)⁻¹ * a - (wS orig.turn.left)⁻¹ * a'
      rw [f]
      exact dvd_neg.2 (d.mul_left _)
    intro s hs
    have := X_pow_dvd_iff.1 inv s hs
    rwa [map_sub, sub_eq_zero] at this
  refine ⟨D.one_lt, D.dvd, D.width, D.rem_lt, D.primitive, D.odd, D.blank, D.zero,
    fun i i0 ib j hj => ?_, fun v vb i i0 ib vi jM om => ?_, D.reflect, D.lower, D.ends⟩
  · rw [rows i ib]
    exact D.reach i i0 ib j hj
  · have entry : SkewExistenceAyb.ent orig.turn.xM i (M - (i + ε - v))
        = SkewExistenceAyb.ent h.turn.xM i (N - (i + ε - v)) := by
      rw [turn_entry orig (v := v) i0 (by omega)
          (fun j hj => by rw [rows i ib]; exact D.reach i i0 ib j hj) (by omega) (by omega),
        turn_entry h (v := v) i0 (by omega) (D.reach i i0 ib) (by omega) (by omega)]
      refine sum_congr rfl fun s hs => ?_
      rw [mem_range] at hs
      rw [weight s (by omega)]
      congr 1
      rcases Nat.eq_zero_or_pos (i + ε - v + s) with z | pos
      · -- the column of the input zero is read by heat annihilation
        have r1 : ∀ a, i + ε < a → SkewExistenceAyb.ent orig.turn.dQ i a = 0 := fun a ha => by
          rw [turn_dQ_eq orig i0 (by omega) (by omega), rows i ib]
          exact D.reach i i0 ib ⟨a, by omega⟩ ha
        have r2 : ∀ a, i + ε < a → SkewExistenceAyb.ent h.turn.dQ i a = 0 := fun a ha => by
          rw [turn_dQ_eq h i0 (by omega) (by omega)]
          exact D.reach i i0 ib ⟨a, by omega⟩ ha
        rw [z, Clocks.CenterLists.dQ_zero orig.turn (by omega) r1,
          Clocks.CenterLists.dQ_zero h.turn (by omega) r2]
        refine congrArg Neg.neg (sum_congr rfl fun a _ => ?_)
        rw [turn_dQ_eq orig i0 (by omega) (by omega), turn_dQ_eq h i0 (by omega) (by omega),
          rows i ib]
      · rw [turn_dQ_eq orig i0 (by omega) pos, turn_dQ_eq h i0 (by omega) pos, rows i ib]
    rw [entry]
    exact D.lists v vb i i0 ib vi (by omega) om

end SkewExistenceAyb.CellComp
