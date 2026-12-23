/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OddBridge.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.OddCore
import SkewRestorationClock.Domino.SelectsEvens
import SkewRestorationClock.Domino.UOne

/-!
# `NoOddSelected` from the rational core

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "No odd column is selected."

The strip data over `LambdaField` evaluate at `exp z` (`Evaluates`): the entries of the padded
inverse `L` (`paddedInverse_evaluable`), the coefficients of the unit signal and of the projection
(`projConst_good`).  Their evaluations form the rational data of `Core`.

* `exists_ratPadded`: a padded inverse of the heat Toeplitz matrix evaluates to a padded inverse of
  `Mq p` over `ℚ`.
* `noOdd_strip`: for an output-restoring strip whose projection satisfies the parity relations of
  `eq:parity` and `u_1 = 0` at `exp z`, no odd positive column is selected.
* `noOddSelected`, `oddColumnExclusion`: `NoOddSelected` and `OddColumnExclusion`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

theorem evaluates_toep_jt (i c : Fin p) : Evaluates (toep p (jtSeries : LambdaField⟦X⟧) i c) (Mq p i c) := by
  rw [toep, constM_phaseMat, Mq_apply]
  split_ifs
  · exact evaluates_jtSeries_coeff _
  · exact Evaluates.zero

theorem evaluates_unique_zero {x : LambdaField} {r : ℚ} (hx : x = 0) (h : Evaluates x r) : r = 0 :=
  h.unique (hx ▸ Evaluates.zero)

/-- **A padded inverse of the heat matrix evaluates to a padded inverse of `Mq p`.** -/
theorem exists_ratPadded {Lc : Matrix (Fin p) (Fin p) LambdaField} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (toep p (jtSeries : LambdaField⟦X⟧)) Lc C I) :
    ∃ Lq : Matrix (Fin p) (Fin p) ℚ, (∀ c i, Evaluates (Lc c i) (Lq c i)) ∧
      IsPaddedInverse (Mq p) Lq C I := by
  classical
  have hM : ∀ i c : Fin p, toep p (jtSeries : LambdaField⟦X⟧) i c =
      if (c : ℕ) ≤ (i : ℕ) then coeff ((i : ℕ) - c) jtSeries else 0 := fun i c => by
    rw [toep, constM_phaseMat]
  have hex := fun c i => paddedInverse_evaluable hL hM c i
  choose Lq hLq using hex
  refine ⟨Matrix.of Lq, fun c i => hLq c i, ?_, ?_, ?_, ?_⟩
  · intro c hc i
    exact evaluates_unique_zero (hL.row_eq_zero c hc i) (hLq c i)
  · intro c i hi
    exact evaluates_unique_zero (hL.col_eq_zero c i hi) (hLq c i)
  · intro c hc c' hc'
    have h1 := hL.left c hc c' hc'
    have h2 : Evaluates (∑ i ∈ I, Lc c i * toep p (jtSeries : LambdaField⟦X⟧) i c')
        (∑ i ∈ I, Lq c i * Mq p i c') :=
      Evaluates.sum _ fun i _ => (hLq c i).mul (evaluates_toep_jt i c')
    rw [h1] at h2
    have h3 : Evaluates (if c = c' then (1 : LambdaField) else 0) (if c = c' then 1 else 0) := by
      by_cases h : c = c' <;> simp [h, Evaluates.one, Evaluates.zero]
    exact h2.unique h3
  · intro i hi i' hi'
    have h1 := hL.right i hi i' hi'
    have h2 : Evaluates (∑ c ∈ C, toep p (jtSeries : LambdaField⟦X⟧) i c * Lc c i')
        (∑ c ∈ C, Mq p i c * Lq c i') :=
      Evaluates.sum _ fun c _ => (evaluates_toep_jt i c).mul (hLq c i')
    rw [h1] at h2
    have h3 : Evaluates (if i = i' then (1 : LambdaField) else 0) (if i = i' then 1 else 0) := by
      by_cases h : i = i' <;> simp [h, Evaluates.one, Evaluates.zero]
    exact h2.unique h3

/-- The signal on `Fin p`: `u_n = L_{n r}` below `p`, `0` beyond. -/
noncomputable def uvec (Lq : Matrix (Fin p) (Fin p) ℚ) (r : Fin p) (n : ℕ) : ℚ :=
  if h : n < p then Lq ⟨n, h⟩ r else 0

theorem uvec_of_lt (Lq : Matrix (Fin p) (Fin p) ℚ) (r : Fin p) {n : ℕ} (h : n < p) :
    uvec Lq r n = Lq ⟨n, h⟩ r := by
  simp [uvec, h]

theorem evaluates_coeff_jt_mul {g : PowerSeries LambdaField} (hg : ∀ k, ∃ r, Evaluates (coeff k g) r)
    (n : ℕ) : ∃ r, Evaluates (coeff n (jtSeries * g)) r := by
  rw [coeff_mul]
  choose f hf using hg
  exact ⟨_, Evaluates.sum _ fun x _ => (evaluates_jtSeries_coeff x.1).mul (hf x.2)⟩

/-- **The restored output seat.** -/
theorem out_signal (S : AnyStrip LambdaField p jtSeries) (hout : S.isInp = false) :
    ∃ r : Fin p, ∀ k : Fin p, coeff (k : ℕ) S.û = constM S.L k r := by
  cases S with
  | inp S' => simp [AnyStrip.isInp] at hout
  | out S' =>
    refine ⟨S'.r, fun k => ?_⟩
    have h := congrFun (vecOf_cycSigOut S'.L S'.r) k
    simp only [vecOf] at h
    rw [Matrix.mulVec_single_one] at h
    exact h

theorem out_a_eval (S : AnyStrip LambdaField p jtSeries) (hout : S.isInp = false) :
    ∃ ra, Evaluates S.a ra := by
  cases S with
  | inp S' => simp [AnyStrip.isInp] at hout
  | out S' =>
    exact evaluates_coeff_jt_mul (fun k => (goodSeries_anyU (.out S') k).2) S'.r

theorem evaluates_vv (u : ℕ → ℚ) {g : PowerSeries LambdaField} {n : ℕ}
    (hg : ∀ m ≤ n, Evaluates (coeff m g) (u m)) :
    Evaluates (coeff n (jtSeries * g)) (vv u n) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold vv
  refine Evaluates.sum _ fun k hk => ?_
  have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
  exact (evaluates_jtSeries_coeff k).mul (hg (n - k) (by omega))

/-- **No odd positive column of an output-restoring strip is selected**, given the parity relations
of `eq:parity` for its projection and `u_1 = 0` at `exp z`. -/
theorem noOdd_strip (hp : 2 < p) (S : AnyStrip LambdaField p jtSeries) (hout : S.isInp = false)
    {C I : Finset (Fin p)} (hL : IsPaddedInverse (phaseMat p jtSeries) S.L C I)
    (hpar : ParityAt (projConst S)) (hu1 : Evaluates (coeff 1 S.U) 0) :
    ∀ i : Fin p, 0 < (i : ℕ) → Odd (i : ℕ) → i ∉ C := by
  classical
  have hp0 : 0 < p := by omega
  obtain ⟨r, hr⟩ := out_signal S hout
  obtain ⟨ra, hra⟩ := out_a_eval S hout
  have hLc : IsPaddedInverse (toep p (jtSeries : LambdaField⟦X⟧)) (constM S.L) C I :=
    SkewRestorationClock.Domino.IsPaddedInverse.constM hL
  obtain ⟨Lq, hLq, hLqP⟩ := exists_ratPadded hLc
  have hue : ∀ n, n < p → Evaluates (coeff n S.û) (uvec Lq r n) := by
    intro n hn
    rw [uvec_of_lt Lq r hn]
    have := hr ⟨n, hn⟩
    simp only at this
    rw [this]; exact hLq ⟨n, hn⟩ r
  have hU0 := AnyStrip.U_eq hp0 S 0 (by omega)
  rw [coeff_zero_anyU] at hU0
  have hu0Q : uvec Lq r 0 ≠ 0 := by
    intro h0
    have h1 : Evaluates (S.a * coeff 0 S.û) (ra * uvec Lq r 0) := hra.mul (hue 0 hp0)
    rw [← hU0] at h1
    have h2 := Evaluates.unique Evaluates.one h1
    rw [h0, mul_zero] at h2; exact one_ne_zero h2
  have hû0ne : coeff 0 S.û ≠ 0 := by
    intro h; rw [h, mul_zero] at hU0; exact one_ne_zero hU0
  have hU1eq := uone_eq (p := p) (by omega) S
  have hû1 : coeff 1 S.û = coeff 1 S.U * coeff 0 S.û := by
    rw [← hU1eq]; field_simp
  have hu1Q : uvec Lq r 1 = 0 := by
    have h1 := hu1.mul (hue 0 hp0)
    rw [← hû1] at h1
    have h2 := (hue 1 (by omega)).unique h1
    rw [h2]; ring
  have hAg := projConst_good hp0 S
  choose Aq hAq using fun i j => hAg.2 i j
  have hu_ne : constantCoeff S.û ≠ 0 := S.û_const_ne hp0
  have hmat : toep p S.û * projConst S = constM S.L * toep p (jtSeries * S.û) := by
    rw [projConst_eq_toep, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← toep_mul,
      PowerSeries.mul_inv_cancel _ hu_ne, toep_one, Matrix.one_mul]
  have hrelL : ∀ x y : Fin p, ∑ k : Fin p, (if (k : ℕ) ≤ x then coeff ((x : ℕ) - k) S.û else 0) *
      projConst S k y = ∑ i : Fin p, constM S.L x i *
        (if (y : ℕ) ≤ i then coeff ((i : ℕ) - y) (jtSeries * S.û) else 0) := by
    intro x y
    have := congrFun (congrFun hmat x) y
    simp only [Matrix.mul_apply, toep, constM_phaseMat] at this
    exact this
  have hrelQ : ∀ x y : Fin p, ∑ k : Fin p, (if (k : ℕ) ≤ x then uvec Lq r ((x : ℕ) - k) else 0) *
      Aq k y = ∑ i : Fin p, Lq x i *
        (if (y : ℕ) ≤ i then vv (uvec Lq r) ((i : ℕ) - y) else 0) := by
    intro x y
    have h1 : Evaluates (∑ k : Fin p, (if (k : ℕ) ≤ x then coeff ((x : ℕ) - k) S.û else 0) *
        projConst S k y) (∑ k : Fin p, (if (k : ℕ) ≤ x then uvec Lq r ((x : ℕ) - k) else 0) *
          Aq k y) := by
      refine Evaluates.sum _ fun k _ => ?_
      refine Evaluates.mul ?_ (hAq k y)
      by_cases hk : (k : ℕ) ≤ x
      · simp only [if_pos hk]; exact hue _ (by have := x.2; omega)
      · simp only [if_neg hk]; exact Evaluates.zero
    have h2 : Evaluates (∑ i : Fin p, constM S.L x i *
        (if (y : ℕ) ≤ i then coeff ((i : ℕ) - y) (jtSeries * S.û) else 0))
        (∑ i : Fin p, Lq x i * (if (y : ℕ) ≤ i then vv (uvec Lq r) ((i : ℕ) - y) else 0)) := by
      refine Evaluates.sum _ fun i _ => ?_
      refine Evaluates.mul (hLq x i) ?_
      by_cases hi : (y : ℕ) ≤ i
      · simp only [if_pos hi]
        exact evaluates_vv (uvec Lq r) (fun m hm => hue m (by have := i.2; omega))
      · simp only [if_neg hi]; exact Evaluates.zero
    rw [hrelL x y] at h1
    exact h1.unique h2
  have hdQ : ∀ i : Fin p, 0 < (i : ℕ) → Aq i i = if Even (i : ℕ) then 1 else 0 :=
    fun i hi => (hAq i i).unique (hpar.1 i hi)
  have hzQ : ∀ i j : Fin p, 0 < (i : ℕ) → i < j → Even ((i : ℕ) + j) → Aq i j = 0 :=
    fun i j hi hij he => (hAq i j).unique (hpar.2 i j hi hij he)
  -- the rational data
  set z0 : Fin p := ⟨0, hp0⟩ with hz0
  have hu0eq : uvec Lq r 0 = Lq z0 r := uvec_of_lt Lq r hp0
  have hzr : Lq z0 r ≠ 0 := by rw [← hu0eq]; exact hu0Q
  let tv : Fin p → Fin p → ℚ := fun i y => if (y : ℕ) ≤ i then vv (uvec Lq r) ((i : ℕ) - y) else 0
  let A' : Matrix (Fin p) (Fin p) ℚ := Matrix.of fun k y =>
    Aq k y - if k = z0 then (∑ i, Lq z0 i * tv i y) / uvec Lq r 0 else 0
  have hrel : ∀ x y : Fin p, ∑ k : Fin p, (if (k : ℕ) ≤ x then uvec Lq r ((x : ℕ) - k) else 0) *
      A' k y = ∑ i : Fin p, schurL Lq z0 r x i * tv i y := by
    intro x y
    have hq := hrelQ x y
    have step1 : ∑ k : Fin p, (if (k : ℕ) ≤ x then uvec Lq r ((x : ℕ) - k) else 0) * A' k y =
        (∑ k : Fin p, (if (k : ℕ) ≤ x then uvec Lq r ((x : ℕ) - k) else 0) * Aq k y) -
          Lq x r * ((∑ i, Lq z0 i * tv i y) / uvec Lq r 0) := by
      simp only [A', Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have : (if ((z0 : Fin p) : ℕ) ≤ x then uvec Lq r ((x : ℕ) - (z0 : Fin p)) else 0) = Lq x r := by
        have h0 : ((z0 : Fin p) : ℕ) = 0 := rfl
        rw [h0, if_pos (Nat.zero_le _), Nat.sub_zero, uvec_of_lt Lq r x.2]
      rw [this]
    have step2 : ∑ i : Fin p, schurL Lq z0 r x i * tv i y =
        (∑ i : Fin p, Lq x i * tv i y) - (Lq x r / Lq z0 r) * ∑ i, Lq z0 i * tv i y := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [schurL, Matrix.of_apply]; ring
    rw [step1, step2, hu0eq, hq]
    have hq' : ∑ i : Fin p, Lq x i * (if (y : ℕ) ≤ i then vv (uvec Lq r) ((i : ℕ) - y) else 0) =
        ∑ i : Fin p, Lq x i * tv i y := rfl
    rw [hq']
    ring
  let K : Core p :=
    { hp := hp0
      L₁ := schurL Lq z0 r
      C₁ := C.erase z0
      I₁ := I.erase r
      hL₁ := schur_padded hLqP hzr
      h0 := by simp [z0]
      u := uvec Lq r
      hu0 := hu0Q
      hu1 := hu1Q
      hsupp := by
        intro n hn
        by_cases hnp : n < p
        · rw [uvec_of_lt Lq r hnp] at hn
          have hmem : (⟨n, hnp⟩ : Fin p) ∈ C := by
            by_contra hc; exact hn (hLqP.row_eq_zero _ hc r)
          by_cases hn0 : n = 0
          · exact Or.inl hn0
          · exact Or.inr ⟨hnp, mem_erase.mpr ⟨fun h => hn0 (congrArg Fin.val h), hmem⟩⟩
        · exact absurd (by simp [uvec, hnp]) hn
      A := A'
      hrel := hrel
      hd := by
        intro i hi
        have hne : i ≠ z0 := fun h => by rw [h] at hi; exact lt_irrefl _ hi
        simp only [A', Matrix.of_apply, if_neg hne, sub_zero]
        exact hdQ i hi
      hz := by
        intro i j hi hij he
        have hne : i ≠ z0 := fun h => by rw [h] at hi; exact lt_irrefl _ hi
        simp only [A', Matrix.of_apply, if_neg hne, sub_zero]
        exact hzQ i j hi hij he }
  intro i hi hodd hC
  have hne : i ≠ z0 := fun h => by rw [h] at hi; exact lt_irrefl _ hi
  exact Core.no_odd (K := K) i hi hodd (mem_erase.mpr ⟨hne, hC⟩)

/-- **`NoOddSelected`**: for the output-restoring strip of a mixed contrast with the parity of
`eq:parity`, no odd positive column is selected. -/
theorem noOddSelected : NoOddSelected := by
  intro p r PF PG χ χ' S T hC _ hpar
  have hu1 := uone_eval_zero hC
  exact ⟨fun hS => noOdd_strip hC.p_gt S hS hC.hS (hpar.1 hS) (hu1.1 hS),
    fun hT => noOdd_strip hC.p_gt T hT hC.hT (hpar.2 hT) (hu1.2 hT)⟩

/-- **`OddColumnExclusion`**: the selected columns of the output-restoring strip are exactly the even
positive ones. -/
theorem oddColumnExclusion : OddColumnExclusion := oddColumnExclusion_of_noOdd noOddSelected

end SkewRestorationClock.Domino
