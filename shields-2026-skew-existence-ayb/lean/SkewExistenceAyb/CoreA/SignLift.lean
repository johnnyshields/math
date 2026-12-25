/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CoreA.SignDirect

/-!
# The second inclusion of `eq:sign-direct`

`supp (β - 1) ⊆ ⟨supp v_Z⟩_+`.  The inputs of `E + Z_+` and `E + Z_-` are the values at `t = -1`
of the solutions of two square systems over `ℚ[t]` in independent letters.  Specialized at
letters built from the heat and `t`, the ratio of the two solutions is the series
`C = ∑ c_n t^n` of `eq:lift-series`, whose coefficients are supported on the monoid of the motion.
-/

namespace SkewExistenceAyb

open Finset Matrix SkewGluing
open PowerSeries (coeff)

/-! ### The systems over `ℚ[t]` -/

section Rows

variable {N : ℕ} {m : ℕ} {S : Finset (Fin (N + 1))}
  (rB : Fin m → Fin (N + 1)) (g : S → Prop) [DecidablePred g] (w : S → ℤ)

/-- The weight of the heat in a neutral equation. -/
noncomputable def heatWeight (s : S) : PencilRing :=
  if g s then 1 else 1 + MvPolynomial.C Polynomial.X

/-- The weight of the identity in a neutral equation. -/
noncomputable def unitWeight (s : S) : PencilRing :=
  if g s then 0 else MvPolynomial.C Polynomial.X * (w s : PencilRing)

/-- The equations: the falls `(G u)_b = 0`, and at a neutral position `(G u)_s = 0` when `g s`
and `(1 + t) (G u)_s = t w_s u_s` otherwise. -/
noncomputable def liftRow (r : Fin m ⊕ S) (j : Fin (N + 1)) : PencilRing :=
  Sum.elim (fun i => pencilT N (rB i) j)
    (fun s => heatWeight g s * pencilT N s.1 j
      - unitWeight g w s * (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) PencilRing) s.1 j) r

/-- The equations read on a series. -/
theorem sum_liftRow {R : Type*} [CommRing R] (σ : PencilRing →+* R) (X : PowerSeries R)
    (r : Fin m ⊕ S) :
    ∑ j : Fin (N + 1), σ (liftRow rB g w r j) * coeff j.val X
      = Sum.elim (fun i => coeff (rB i).val
          (PowerSeries.mk (fun k => σ (MvPolynomial.map Polynomial.C (hPos k))) * X))
        (fun s => σ (heatWeight g s) * coeff s.1.val
            (PowerSeries.mk (fun k => σ (MvPolynomial.map Polynomial.C (hPos k))) * X)
          - σ (unitWeight g w s) * coeff s.1.val X) r := by
  rcases r with i | s
  · exact sum_heat_row σ (rB i) X
  · simp only [liftRow, Sum.elim_inr, map_sub, map_mul, sub_mul, sum_sub_distrib, mul_assoc,
      ← mul_sum]
    rw [sum_heat_row σ s.1 X]
    congr 2
    rw [sum_eq_single s.1]
    · rw [one_apply_eq, map_one, one_mul]
    · exact fun j _ hj => by rw [one_apply_ne hj.symm, map_zero, zero_mul]
    · exact fun h => absurd (mem_univ _) h

end Rows

/-- The value at `t = -1`. -/
noncomputable def atMinusOne : PencilRing →+* HField :=
  (algebraMap Lambda HField).comp (MvPolynomial.map (Polynomial.evalRingHom (-1 : ℚ)))

theorem atMinusOne_heat (k : ℕ) :
    atMinusOne (MvPolynomial.map Polynomial.C (hPos k)) = hK k := by
  rw [atMinusOne, RingHom.comp_apply, MvPolynomial.map_map,
    show (Polynomial.evalRingHom (-1 : ℚ)).comp Polynomial.C = RingHom.id ℚ by ext; simp,
    MvPolynomial.map_id]
  rfl

theorem atMinusOne_t : atMinusOne (MvPolynomial.C Polynomial.X) = -1 := by
  rw [atMinusOne, RingHom.comp_apply, MvPolynomial.map_C, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, map_neg, map_one, map_neg, map_one]

/-- The value at `t = 0` of a specialization. -/
theorem constantCoeff_specialize (l : ℕ+ → PowerSeries HField)
    (hl : ∀ k : ℕ+, PowerSeries.constantCoeff (l k)
      = algebraMap Lambda HField (letterInvolution (MvPolynomial.X k))) (p : Lambda) :
    PowerSeries.constantCoeff (specialize l (MvPolynomial.map Polynomial.C p))
      = algebraMap Lambda HField (letterInvolution p) := by
  have h : (PowerSeries.constantCoeff.comp (specialize l)).comp
        (MvPolynomial.map Polynomial.C)
      = (algebraMap Lambda HField).comp letterInvolution := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun k => ?_
    · exact RingHom.congr_fun (Subsingleton.elim
        (((PowerSeries.constantCoeff.comp (specialize l)).comp
          (MvPolynomial.map Polynomial.C)).comp MvPolynomial.C)
        (((algebraMap Lambda HField).comp letterInvolution).comp MvPolynomial.C)) r
    · rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_X, specialize,
        MvPolynomial.eval₂Hom_X', hl]
      rfl
  exact RingHom.congr_fun h p

section

variable {E D F : Diagram} (hE : IsConnectedSkew E) (hD : IsConnectedSkew D)
  (hF : IsConnectedSkew F) {N : ℕ} (hNE : span E = N) (hspanD : span D = N)
  (hspanF : span F = N) (hAB : Disjoint (boundaryY E) (boundaryX E))
  {S : Finset (Fin (N + 1))}
  (hSm : ∀ j, j ∈ S ↔ j.val ∉ boundaryY E ∧ j.val ∉ boundaryX E)
  (Z : Fin (N + 1) → ℤ) (hZ : ∀ j ∈ S, Z j = 0 ∨ Z j = 1 ∨ Z j = -1)
  (hDX : ∀ k, k ∈ boundaryX D ↔ k ∈ boundaryX E ∨ ∃ j ∈ S, Z j = 1 ∧ j.val = k)
  (hDY : ∀ k, k ∈ boundaryY D ↔ k ∈ boundaryY E ∨ ∃ j ∈ S, Z j = 1 ∧ j.val = k)
  (hFX : ∀ k, k ∈ boundaryX F ↔ k ∈ boundaryX E ∨ ∃ j ∈ S, Z j = -1 ∧ j.val = k)
  (hFY : ∀ k, k ∈ boundaryY F ↔ k ∈ boundaryY E ∨ ∃ j ∈ S, Z j = -1 ∧ j.val = k)

include hNE hspanD hspanF hAB hSm hZ hDX hDY hFX hFY

set_option maxHeartbeats 3200000 in
-- one assembly of the two systems; the elaboration cost is in the size of the context
/-- **The second inclusion of `eq:sign-direct`**: `supp (β - 1) ⊆ ⟨supp v_Z⟩_+`. -/
theorem sign_direct_upper (hN : 0 < N) {x : PowerSeries HField}
    (hx : IsMotion hE N (signAt S Z) x) :
    ∀ m ≤ N, coeff m (uS hF * (uS hD)⁻¹) ≠ 0 →
      m ∈ AddSubmonoid.closure {n | n ≤ N ∧ coeff n x ≠ 0} := by
  obtain ⟨T⟩ := nonempty_seats hE
  set Qh := strictHead hE N with hQh
  set P := uS hE with hP
  set zn := signAt S Z with hzn
  set zq := signDiag zn Qh with hzq
  have mX : ∀ {k}, k ∈ boundaryX E ↔ ∃ i, T.x i = k := T.mem_boundaryX
  have mY : ∀ {k}, k ∈ boundaryY E ↔ ∃ i, T.y i = k := T.mem_boundaryY
  set rB : Fin T.rows → Fin (N + 1) := fun i =>
    ⟨T.x i.castSucc, Nat.lt_succ_of_le (hNE ▸ T.x_le _)⟩ with hrB
  set cA : Fin T.rows → Fin (N + 1) := fun i =>
    ⟨T.y i.succ, (hNE ▸ T.y_lt _).trans (Nat.lt_succ_self _)⟩ with hcA
  set col : Fin T.rows ⊕ S → Fin (N + 1) := Sum.elim cA Subtype.val with hcoldef
  have rBX : ∀ i, (rB i).val ∈ boundaryX E := fun i => mX.2 ⟨_, rfl⟩
  have cAY : ∀ i, (cA i).val ∈ boundaryY E := fun i => mY.2 ⟨_, rfl⟩
  have rBN : ∀ i, (rB i).val < N := fun i => hNE ▸ T.properX_lt i
  have cA0 : ∀ i, (cA i).val ≠ 0 := fun i => (T.y_succ_pos i).ne'
  have sY : ∀ s : S, s.1.val ∉ boundaryY E := fun s => ((hSm s.1).1 s.2).1
  have sX : ∀ s : S, s.1.val ∉ boundaryX E := fun s => ((hSm s.1).1 s.2).2
  have h0Y : 0 ∈ boundaryY E := mY.2 ⟨0, T.y_zero⟩
  have hNX : N ∈ boundaryX E := mX.2 ⟨Fin.last _, T.x_last.trans hNE⟩
  have s0 : ∀ s : S, s.1.val ≠ 0 := fun s h => sY s (by rw [h]; exact h0Y)
  have sN : ∀ s : S, s.1.val < N := fun s => lt_of_le_of_ne (Nat.lt_succ_iff.1 s.1.isLt)
    fun h => sX s (by rw [h]; exact hNX)
  have znS : ∀ s : S, zn s.1.val = Z s.1 := fun s => signAt_mem s.2
  have zn0 : ∀ k, (k ∈ boundaryY E ∨ k ∈ boundaryX E) → zn k = 0 := signAt_eq_zero hSm Z
  have hcol : Function.Injective col := by
    refine Function.Injective.sumElim (fun i j h => ?_) Subtype.val_injective fun i s h => ?_
    · exact Fin.succ_injective _ (T.y_mono.injective (congrArg Fin.val h))
    · exact sY s (by rw [← congrArg Fin.val h]; exact cAY i)
  have col0 : ∀ c, col c ≠ 0 := by
    rintro (i | s) h
    exacts [cA0 i (congrArg Fin.val h), s0 s (congrArg Fin.val h)]
  have fall : ∀ b ∈ boundaryX E, b < N → ∃ i, (rB i).val = b := by
    intro b hb hbN
    obtain ⟨i, hi⟩ := mX.1 hb
    obtain ⟨i', rfl⟩ : ∃ i' : Fin T.rows, i'.castSucc = i := by
      refine Fin.exists_castSucc_eq.2 fun e => ?_
      rw [e, T.x_last, hNE] at hi
      omega
    exact ⟨i', hi⟩
  have incol : ∀ j : Fin (N + 1), j ≠ 0 → j.val ∈ boundaryY E ∨ j ∈ S → j ∈ Set.range col := by
    rintro j hj (h | h)
    · obtain ⟨a, ha⟩ := mY.1 h
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (show a ≠ 0 from fun e =>
        hj (Fin.ext (by rw [← ha, e, T.y_zero]; rfl)))
      exact ⟨Sum.inl i, Fin.ext ha⟩
    · exact ⟨Sum.inr ⟨j, h⟩, rfl⟩
  have colX : ∀ j : Fin (N + 1), j ≠ 0 → j ∉ Set.range col → j.val ∈ boundaryX E := by
    intro j hj h
    by_contra hX
    by_cases hY : j.val ∈ boundaryY E
    · exact h (incol j hj (Or.inl hY))
    · exact h (incol j hj (Or.inr ((hSm j).2 ⟨hY, hX⟩)))
  have notcol : ∀ j : Fin (N + 1), j.val ∈ boundaryX E → j ≠ 0 ∧ j ∉ Set.range col := by
    intro j hj
    refine ⟨fun h => disjoint_left.1 hAB h0Y (by rw [h] at hj; exact hj), ?_⟩
    rintro ⟨c | s, e⟩
    · have e' : (cA c).val = j.val := congrArg Fin.val e
      exact disjoint_left.1 hAB (by rw [← e']; exact cAY c) hj
    · have e' : s.1.val = j.val := congrArg Fin.val e
      exact sX s (by rw [e']; exact hj)
  -- the two systems
  set w1 : S → ℤ := fun s => 1 - Z s.1 with hw1
  set w2 : S → ℤ := fun s => 1 + Z s.1 with hw2
  set F1 := liftRow rB (fun s : S => Z s.1 = 1) w1 with hF1
  set F2 := liftRow rB (fun s : S => Z s.1 = -1) w2 with hF2
  set δ1 := (sysMatrix F1 col).det with hδ1
  set δ2 := (sysMatrix F2 col).det with hδ2
  set V1 : PowerSeries PencilRing := PowerSeries.mk fun k =>
    if h : k < N + 1 then sysVec F1 col ⟨k, h⟩ else 0 with hV1
  set V2 : PowerSeries PencilRing := PowerSeries.mk fun k =>
    if h : k < N + 1 then sysVec F2 col ⟨k, h⟩ else 0 with hV2
  have V1c : ∀ j : Fin (N + 1), coeff j.val V1 = sysVec F1 col j := fun j => by
    rw [hV1, PowerSeries.coeff_mk, dite_eq_left j.isLt]
  have V2c : ∀ j : Fin (N + 1), coeff j.val V2 = sysVec F2 col j := fun j => by
    rw [hV2, PowerSeries.coeff_mk, dite_eq_left j.isLt]
  -- at `t = -1` they are the two inputs
  have atm : ∀ (G : Diagram) (hG : IsConnectedSkew G), span G = N → ∀ (g : S → Prop)
      [DecidablePred g] (w : S → ℤ), (∀ s, ¬g s → w s ≠ 0) →
      (∀ k, k ∈ boundaryX G ↔ k ∈ boundaryX E ∨ ∃ s : S, g s ∧ s.1.val = k) →
      (∀ k, k ∈ boundaryY G ↔ k ∈ boundaryY E ∨ ∃ s : S, g s ∧ s.1.val = k) →
      atMinusOne (sysMatrix (liftRow rB g w) col).det ≠ 0 ∧ ∀ j : Fin (N + 1),
        atMinusOne (sysVec (liftRow rB g w) col j)
          = atMinusOne (sysMatrix (liftRow rB g w) col).det * uA hG j.val := by
    intro G hG hGN g _ w hw gX gY
    obtain ⟨W⟩ := nonempty_seats hG
    have heat_eq : PowerSeries.mk (fun k => atMinusOne (MvPolynomial.map Polynomial.C (hPos k)))
        = hS := by
      ext1 k
      rw [PowerSeries.coeff_mk, atMinusOne_heat, hS, PowerSeries.coeff_mk]
    have rows : ∀ (X : PowerSeries HField) r,
        ∑ j : Fin (N + 1), atMinusOne (liftRow rB g w r j) * coeff j.val X
          = Sum.elim (fun i => coeff (rB i).val (hS * X))
            (fun s => if g s then coeff s.1.val (hS * X)
              else (w s : HField) * coeff s.1.val X) r := by
      intro X r
      rw [sum_liftRow, heat_eq]
      rcases r with i | s
      · rfl
      · simp only [Sum.elim_inr, heatWeight, unitWeight]
        split_ifs
        · rw [map_one, one_mul, map_zero, zero_mul, sub_zero]
        · rw [map_add, map_one, atMinusOne_t, add_neg_cancel, zero_mul, zero_sub, map_mul,
            atMinusOne_t, map_intCast, neg_one_mul, neg_mul, neg_neg]
    constructor
    · refine map_sysDet_ne_zero hcol col0 atMinusOne fun y y0 ysupp yrow => ?_
      set X : PowerSeries HField :=
        PowerSeries.mk fun k => if h : k < N + 1 then y ⟨k, h⟩ else 0 with hX
      have Xc : ∀ j : Fin (N + 1), coeff j.val X = y j := fun j => by
        rw [hX, PowerSeries.coeff_mk, dite_eq_left j.isLt]
      have key := fun r => (rows X r).symm.trans
        ((sum_congr rfl fun j _ => by rw [Xc]).trans (yrow r))
      have Xsupp : ∀ k ≤ N, k ∉ boundaryY G → coeff k X = 0 := by
        intro k hk hkY
        set j : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk⟩ with hj
        change coeff j.val X = 0
        by_cases hjS : j ∈ S
        · have hg : ¬g ⟨j, hjS⟩ := fun h => hkY ((gY k).2 (Or.inr ⟨_, h, rfl⟩))
          have := key (Sum.inr ⟨j, hjS⟩)
          rw [Sum.elim_inr, ite_eq_right hg] at this
          exact (mul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 (hw _ hg))
        have hj0 : j ≠ 0 := fun h => hkY ((gY k).2 (Or.inl (by
          rw [show k = 0 from congrArg Fin.val h]; exact h0Y)))
        rw [Xc]
        refine ysupp j hj0 fun h => ?_
        obtain ⟨c | s, e⟩ := h
        · exact hkY ((gY k).2 (Or.inl (by
            rw [← show (cA c).val = k from congrArg Fin.val e]; exact cAY c)))
        · exact hjS (by rw [← show s.1 = j from e]; exact s.2)
      have X0 := proper_unique W hGN hS X (isUnit_properDet W hGN hS (RingHom.id HField)
        (fun a ha => isUnit_iff_ne_zero.2 ha) fun n _ => by
          rw [hS, PowerSeries.coeff_mk, RingHom.id_apply]) Xsupp
        ((Xc 0).trans y0) (fun b hb hbN => by
          rcases (gX b).1 hb with h | ⟨s, hs, rfl⟩
          · have hbN' : b < N := by
              obtain ⟨i, rfl⟩ := mX.1 h
              exact lt_of_le_of_ne (hNE ▸ T.x_le i) hbN
            obtain ⟨i, rfl⟩ := fall b h hbN'
            exact key (Sum.inl i)
          · have := key (Sum.inr s)
            rwa [Sum.elim_inr, ite_eq_left hs] at this)
      funext j
      rw [← Xc j]
      exact X0 _ (Nat.lt_succ_iff.1 j.isLt)
    · intro j
      refine map_sysVec hcol col0 atMinusOne (fun j => uA hG j.val) (uA_zero hG)
        (fun j hj h => ?_) (fun r => ?_) j
      · have hX := colX j hj h
        refine (isInput_uA hG).support _ fun hY => ?_
        rcases (gY _).1 hY with h' | ⟨s, _, e⟩
        · exact disjoint_left.1 hAB h' hX
        · exact sX s (by rw [e]; exact hX)
      · have key := rows (uS hG) r
        simp only [coeff_uS] at key
        rw [key]
        have vG : ∀ b ∈ boundaryX G, b ≠ N → coeff b (hS * uS hG) = 0 := fun b hb hbN => by
          rw [coeff_hS_mul_uS]
          exact vA_test hG hb (hGN.symm ▸ hbN)
        rcases r with i | s
        · exact vG _ ((gX _).2 (Or.inl (rBX i))) (rBN i).ne
        · simp only [Sum.elim_inr]
          split_ifs with hg
          · exact vG _ ((gX _).2 (Or.inr ⟨s, hg, rfl⟩)) (sN s).ne
          · rw [(isInput_uA hG).support _ fun hY => ?_, mul_zero]
            rcases (gY _).1 hY with h' | ⟨t, ht, e⟩
            · exact sY s h'
            · exact hg (by rwa [show t = s from Subtype.ext (Fin.ext e)] at ht)
  have conv : ∀ (G : Diagram) (c : ℤ), (∀ k, k ∈ boundaryX G ↔
      k ∈ boundaryX E ∨ ∃ j ∈ S, Z j = c ∧ j.val = k) → ∀ k, k ∈ boundaryX G ↔
      k ∈ boundaryX E ∨ ∃ s : S, Z s.1 = c ∧ s.1.val = k := fun G c h k =>
    (h k).trans (or_congr_right ⟨fun ⟨j, hj, h1, h2⟩ => ⟨⟨j, hj⟩, h1, h2⟩,
      fun ⟨s, h1, h2⟩ => ⟨s.1, s.2, h1, h2⟩⟩)
  have convY : ∀ (G : Diagram) (c : ℤ), (∀ k, k ∈ boundaryY G ↔
      k ∈ boundaryY E ∨ ∃ j ∈ S, Z j = c ∧ j.val = k) → ∀ k, k ∈ boundaryY G ↔
      k ∈ boundaryY E ∨ ∃ s : S, Z s.1 = c ∧ s.1.val = k := fun G c h k =>
    (h k).trans (or_congr_right ⟨fun ⟨j, hj, h1, h2⟩ => ⟨⟨j, hj⟩, h1, h2⟩,
      fun ⟨s, h1, h2⟩ => ⟨s.1, s.2, h1, h2⟩⟩)
  obtain ⟨m1, v1⟩ := atm D hD hspanD (fun s => Z s.1 = 1) w1 (fun s h => by
    rw [hw1]
    dsimp only
    omega) (conv D 1 hDX) (convY D 1 hDY)
  obtain ⟨m2, v2⟩ := atm F hF hspanF (fun s => Z s.1 = -1) w2 (fun s h => by
    rw [hw2]
    dsimp only
    omega) (conv F (-1) hFX) (convY F (-1) hFY)
  rw [← hF1] at m1 v1
  rw [← hF2] at m2 v2
  rw [← hδ1] at m1 v1
  rw [← hδ2] at m2 v2
  -- letters built from the heat and `t`
  set ι := PowerSeries.map (PowerSeries.C (R := HField)) with hι
  set ρ0 := PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries HField) 1 with hρ0
  have ρu : (1 + PowerSeries.X) * ρ0 = 1 := by
    refine PowerSeries.mul_invOfUnit _ _ ?_
    rw [map_add, map_one, PowerSeries.constantCoeff_X, add_zero, Units.val_one]
  have ρ00 : PowerSeries.constantCoeff ρ0 = 1 := by
    rw [hρ0, PowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one]
  set Ps : PowerSeries (PowerSeries HField) := PowerSeries.C ρ0
    * (ι P + PowerSeries.C PowerSeries.X * ι (Qh - zq)) with hPs
  have Qh0 : coeff 0 Qh = 1 := coeff_strictHead_zero hE hN
  set Qi := PowerSeries.invOfUnit (ι Qh) 1 with hQi
  have ιQu : ι Qh * Qi = 1 := by
    refine PowerSeries.mul_invOfUnit _ _ ?_
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hι, PowerSeries.coeff_map, Qh0, map_one,
      Units.val_one]
  set G := Ps * Qi with hG
  have GQ : G * ι Qh = Ps := by rw [hG, mul_assoc, mul_comm Qi, ιQu, mul_one]
  have Ps0 : coeff 0 Ps = 1 := by
    have zq0 : coeff 0 zq = 0 := by
      rw [hzq, coeff_signDiag, zn0 0 (Or.inl h0Y), Int.cast_zero, zero_mul]
    rw [hPs, PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_C_mul, hι, PowerSeries.coeff_map,
      PowerSeries.coeff_map, hP, coeff_uS, uA_zero, map_sub, Qh0, zq0, sub_zero, map_one,
      mul_one, mul_comm, ρu]
  have G0 : coeff 0 G = 1 := by
    have := congrArg (coeff 0) GQ
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply (ι Qh), hι, PowerSeries.coeff_map, Qh0,
      map_one, mul_one, Ps0] at this
  set Ei := PowerSeries.map (algebraMap Lambda HField) lambdaInverse with hEi
  have SEi : hS * Ei = 1 := by
    rw [hEi, ← map_lambdaSeries, ← map_mul, lambdaSeries_mul_inverse, map_one]
  have Gπ : ∀ k < N, PowerSeries.constantCoeff (coeff k G) = coeff k Ei := by
    set π := PowerSeries.map (PowerSeries.constantCoeff (R := HField)) with hπ
    have πι : ∀ f, π (ι f) = f := by
      intro f
      ext n
      rw [hπ, hι, PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.constantCoeff_C]
    have πPs : π Ps = P := by
      have a : π (PowerSeries.C ρ0) = 1 := by
        rw [hπ, PowerSeries.map_C, ρ00, map_one]
      have b : π (PowerSeries.C PowerSeries.X) = 0 := by
        rw [hπ, PowerSeries.map_C, PowerSeries.constantCoeff_X, map_zero]
      rw [hPs, map_mul, map_add, map_mul, a, b, zero_mul, add_zero, one_mul, πι]
    have h1 : π G * Qh = P := by
      have := congrArg π GQ
      rwa [map_mul, πι, πPs] at this
    have h2 : (PowerSeries.X : PowerSeries HField) ^ N ∣ (π G - Ei) * Qh := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro n hn
      have e : coeff n (Ei * Qh) = coeff n P := by
        rw [coeff_mul_congr (f' := Ei) (g' := hS * P) (fun _ _ => rfl)
          (fun i hi => (coeff_hS_uS hE (N := N) (by omega)).symm), ← mul_assoc,
          mul_comm Ei, SEi, one_mul]
      rw [sub_mul, map_sub, h1, e, sub_self]
    have h3 := (IsUnit.dvd_mul_right (PowerSeries.isUnit_iff_constantCoeff.2
      (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Qh0]; exact isUnit_one))).1 h2
    intro k hk
    have := PowerSeries.X_pow_dvd_iff.1 h3 k hk
    rwa [map_sub, sub_eq_zero, hπ, PowerSeries.coeff_map] at this
  set l : ℕ+ → PowerSeries HField := fun k =>
    if (k : ℕ) < N then coeff k G else PowerSeries.C (coeff k Ei) with hl
  have hl0 : ∀ k : ℕ+, PowerSeries.constantCoeff (l k)
      = algebraMap Lambda HField (letterInvolution (MvPolynomial.X k)) := by
    intro k
    have e : algebraMap Lambda HField (letterInvolution (MvPolynomial.X k)) = coeff k Ei := by
      rw [hEi, PowerSeries.coeff_map]
      exact congrArg _ (MvPolynomial.eval₂Hom_X' _ _ _)
    rw [e, hl]
    dsimp only
    split_ifs with h
    exacts [Gπ k h, PowerSeries.constantCoeff_C _]
  set ψ := specialize l with hψ
  have ψinj : Function.Injective ψ := specialize_injective l hl0
  have ψt : ψ (MvPolynomial.C Polynomial.X) = PowerSeries.X := specialize_C_X l
  set Gψ : PowerSeries (PowerSeries HField) :=
    PowerSeries.mk (fun k => ψ (MvPolynomial.map Polynomial.C (hPos k))) with hGψ
  have GψG : ∀ k < N, coeff k Gψ = coeff k G := by
    intro k hk
    rw [hGψ, PowerSeries.coeff_mk, hPos]
    split_ifs with h
    · have e := MvPolynomial.map_X (Polynomial.C : ℚ →+* Polynomial ℚ) (⟨k, h⟩ : ℕ+)
      erw [e]
      rw [hψ, specialize]
      erw [MvPolynomial.eval₂Hom_X']
      rw [hl]
      exact ite_eq_left (show ((⟨k, h⟩ : ℕ+) : ℕ) < N from hk)
    · obtain rfl : k = 0 := by omega
      rw [map_one, map_one, G0]
  have GψX : ∀ (X : PowerSeries (PowerSeries HField)) k, k < N →
      coeff k (Gψ * X) = coeff k (G * X) := fun X k hk =>
    coeff_mul_congr (fun i hi => GψG i (by omega)) fun _ _ => rfl
  -- at `t = 0` both systems are nonsingular
  have unit : ∀ (g : S → Prop) [DecidablePred g] (w : S → ℤ),
      IsUnit (ψ (sysMatrix (liftRow rB g w) col).det) := by
    intro g _ w
    refine PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 ?_)
    set κ := PowerSeries.constantCoeff.comp ψ with hκ
    have heat_eq : PowerSeries.mk (fun k => κ (MvPolynomial.map Polynomial.C (hPos k)))
        = Ei := by
      ext1 k
      rw [PowerSeries.coeff_mk, hκ, RingHom.comp_apply, hψ, constantCoeff_specialize l hl0, hEi,
        PowerSeries.coeff_map, ← map_letterInvolution_series, PowerSeries.coeff_map,
        lambdaSeries, PowerSeries.coeff_mk]
    have κt : κ (MvPolynomial.C Polynomial.X) = 0 := by
      rw [hκ, RingHom.comp_apply, ψt, PowerSeries.constantCoeff_X]
    have ha : ∀ s, κ (heatWeight g s) = 1 := fun s => by
      rw [heatWeight]
      split_ifs
      exacts [map_one κ, by rw [map_add, map_one, κt, add_zero]]
    have hb : ∀ s, κ (unitWeight g w s) = 0 := fun s => by
      rw [unitWeight]
      split_ifs
      exacts [map_zero κ, by rw [map_mul, κt, zero_mul]]
    change κ (sysMatrix (liftRow rB g w) col).det ≠ 0
    refine map_sysDet_ne_zero hcol col0 κ fun y y0 ysupp yrow => ?_
    set X : PowerSeries HField :=
      PowerSeries.mk fun k => if h : k < N + 1 then y ⟨k, h⟩ else 0 with hX
    have Xc : ∀ j : Fin (N + 1), coeff j.val X = y j := fun j => by
      rw [hX, PowerSeries.coeff_mk, dite_eq_left j.isLt]
    have key : ∀ r, Sum.elim (fun i => coeff (rB i).val (Ei * X))
        (fun s : S => coeff s.1.val (Ei * X)) r = 0 := by
      intro r
      have h : ∑ j : Fin (N + 1), κ (liftRow rB g w r j) * coeff j.val X = 0 := by
        simp only [Xc]
        exact yrow r
      rw [sum_liftRow, heat_eq] at h
      rcases r with i | s
      · exact h
      · simpa only [Sum.elim_inr, ha, hb, one_mul, zero_mul, sub_zero] using h
    set W : PowerSeries HField :=
      PowerSeries.mk fun k => if k < N then coeff k (Ei * X) else 0 with hW
    have Wc : ∀ k < N, coeff k W = coeff k (Ei * X) := fun k hk => by
      rw [hW, PowerSeries.coeff_mk, ite_eq_left hk]
    have X00 : coeff 0 X = 0 := (Xc 0).trans y0
    have W0 := proper_unique T hNE hS W (isUnit_properDet T hNE hS (RingHom.id HField)
      (fun a ha => isUnit_iff_ne_zero.2 ha) fun n _ => by
        rw [hS, PowerSeries.coeff_mk, RingHom.id_apply])
      (fun k _ hkY => by
        rw [hW, PowerSeries.coeff_mk]
        split_ifs with h
        swap
        · rfl
        set j : Fin (N + 1) := ⟨k, by omega⟩ with hj
        by_cases hkX : k ∈ boundaryX E
        · obtain ⟨i, hi⟩ := fall k hkX h
          rw [← hi]
          exact key (Sum.inl i)
        · exact key (Sum.inr ⟨j, (hSm j).2 ⟨hkY, hkX⟩⟩))
      (by
        rw [Wc 0 hN, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply X, X00, mul_zero])
      (fun b hb hbN => by
        have hbN' : b < N := by
          obtain ⟨i, rfl⟩ := mX.1 hb
          exact lt_of_le_of_ne (hNE ▸ T.x_le i) hbN
        rw [coeff_mul_congr (f' := hS) (g' := Ei * X) (fun _ _ => rfl)
          (fun i hi => Wc i (by omega)), ← mul_assoc, SEi, one_mul]
        set j : Fin (N + 1) := ⟨b, by omega⟩ with hj
        obtain ⟨h1, h2⟩ := notcol j hb
        exact (Xc j).trans (ysupp j h1 h2))
    have Xlow : ∀ k < N, coeff k X = 0 := by
      have h1 : (PowerSeries.X : PowerSeries HField) ^ N ∣ Ei * X := by
        rw [PowerSeries.X_pow_dvd_iff]
        intro n hn
        rw [← Wc n hn, W0 n hn.le]
      have h2 := dvd_mul_of_dvd_right h1 hS
      rw [← mul_assoc, SEi, one_mul] at h2
      exact PowerSeries.X_pow_dvd_iff.1 h2
    funext j
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 j.isLt) with h | h
    · rw [← Xc j]
      exact Xlow _ h
    · obtain ⟨h1, h2⟩ := notcol j (by rw [h]; exact hNX)
      exact ysupp j h1 h2
  have u1 : IsUnit (ψ δ1) := unit (fun s => Z s.1 = 1) w1
  have u2 : IsUnit (ψ δ2) := unit (fun s => Z s.1 = -1) w2
  -- the first system is solved by `Q̂`
  have Qcol : ∀ j : Fin (N + 1), j ≠ 0 → j ∉ Set.range col → coeff j.val (ι Qh) = 0 := by
    intro j hj h
    rw [hι, PowerSeries.coeff_map, hQh, coeff_strictHead_fall hE hNE (colX j hj h), map_zero]
  have Psat : ∀ k < N, coeff k Ps = ρ0 * (PowerSeries.C (coeff k P)
      + PowerSeries.X * PowerSeries.C (coeff k Qh - (zn k : HField) * coeff k Qh)) := by
    intro k _
    rw [hPs, PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_C_mul, hι, PowerSeries.coeff_map,
      PowerSeries.coeff_map, map_sub, hzq, coeff_signDiag]
  have Pfall : ∀ b ∈ boundaryX E, coeff b P = 0 := fun b hb => by
    rw [hP, coeff_uS, (isInput_uA hE).support _ fun h => disjoint_left.1 hAB h hb]
  have sol1 : ∀ j : Fin (N + 1), ψ (sysVec F1 col j) = ψ δ1 * coeff j.val (ι Qh) := by
    intro j
    refine map_sysVec hcol col0 ψ (fun j => coeff j.val (ι Qh))
      (by
        change coeff 0 (ι Qh) = 1
        rw [hι, PowerSeries.coeff_map, Qh0, map_one]) Qcol (fun r => ?_) j
    rw [hF1, sum_liftRow, ← hGψ]
    rcases r with i | s
    · rw [Sum.elim_inl, GψX _ _ (rBN i), GQ, Psat _ (rBN i), Pfall _ (rBX i),
        hQh, coeff_strictHead_fall hE hNE (rBX i)]
      simp
    · have hP0 : coeff s.1.val P = 0 := by
        rw [hP, coeff_uS, (isInput_uA hE).support _ (sY s)]
      rw [Sum.elim_inr, GψX _ _ (sN s), GQ, Psat _ (sN s), hP0, znS, map_zero, zero_add, hι,
        PowerSeries.coeff_map]
      simp only [heatWeight, unitWeight]
      split_ifs with h
      · rw [h]
        simp
      · rw [map_add, map_one, ψt, map_mul, ψt, map_intCast, map_sub, map_mul,
          map_intCast, hw1]
        dsimp only
        push_cast
        linear_combination (PowerSeries.X * (PowerSeries.C (coeff s.1.val Qh)
          - (Z s.1 : PowerSeries HField) * PowerSeries.C (coeff s.1.val Qh))) * ρu
  -- the second system gives the series `C`
  obtain ⟨u, hu⟩ := u2
  set X : PowerSeries (PowerSeries HField) := PowerSeries.mk fun k =>
    ↑u⁻¹ * ψ (coeff k V2) with hXdef
  have Xc : ∀ j : Fin (N + 1), coeff j.val X = ↑u⁻¹ * ψ (sysVec F2 col j) := fun j => by
    rw [hXdef, PowerSeries.coeff_mk, V2c]
  have Xoff : ∀ j : Fin (N + 1), j ≠ 0 → j ∉ Set.range col → coeff j.val X = 0 := fun j h1 h2 => by
    rw [Xc, sysVec_off j h1 h2, map_zero, mul_zero]
  have Xfall : ∀ b ≤ N, b ∈ boundaryX E → coeff b X = 0 := fun b hbN hb => by
    set j : Fin (N + 1) := ⟨b, Nat.lt_succ_of_le hbN⟩ with hj
    obtain ⟨h1, h2⟩ := notcol j hb
    exact Xoff j h1 h2
  have X0 : coeff 0 X = 1 := by
    have := Xc 0
    rwa [sysVec_zero, ← hδ2, ← hu, Units.inv_mul] at this
  have Xrow : ∀ r, ∑ j : Fin (N + 1), ψ (F2 r j) * coeff j.val X = 0 := by
    intro r
    have h := congrArg ψ (sysVec_row (F := F2) hcol col0 r)
    rw [map_sum, map_zero] at h
    simp only [Xc, mul_left_comm (ψ (F2 r _))]
    rw [← mul_sum]
    refine mul_eq_zero_of_right _ ?_
    rw [← h]
    exact sum_congr rfl fun j _ => (map_mul ψ _ _).symm
  set C := X * Qi with hC
  have CQ : C * ι Qh = X := by rw [hC, mul_assoc, mul_comm Qi, ιQu, mul_one]
  set c : ℕ → PowerSeries HField := fun n => part n C with hc
  have C0 : coeff 0 C = 1 := by
    have := congrArg (coeff 0) CQ
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply (ι Qh), hι, PowerSeries.coeff_map, Qh0,
      map_one, mul_one, X0] at this
  have c0h : ∀ n, coeff 0 (c n) = if n = 0 then 1 else 0 := by
    intro n
    rw [hc]
    dsimp only
    rw [coeff_part, C0, PowerSeries.coeff_one]
  have part_Q : ∀ n, part n (C * ι Qh) = c n * Qh := fun n => by rw [hc, hι, part_mul_map]
  have cQ : ∀ n, ∀ b ∈ boundaryX E, coeff b (Qh * c n) = 0 := by
    intro n b hb
    have hbN : b ≤ N := by
      obtain ⟨i, rfl⟩ := mX.1 hb
      exact hNE ▸ T.x_le i
    rw [mul_comm, ← part_Q, coeff_part, CQ, Xfall b hbN hb, map_zero]
  -- the equations of `C`
  have Ceq : ∀ k < N, k ∉ boundaryY E →
      coeff k (C * ι P) - PowerSeries.X * coeff k (C * ι zq)
        = PowerSeries.X * ((zn k : PowerSeries HField) * coeff k X) := by
    intro k hk hkY
    have PsC : coeff k (Gψ * X) = ρ0 * (coeff k (C * ι P)
        - PowerSeries.X * coeff k (C * ι zq) + PowerSeries.X * coeff k X) := by
      have e : G * X = PowerSeries.C ρ0 * (C * ι P - PowerSeries.C PowerSeries.X * (C * ι zq)
          + PowerSeries.C PowerSeries.X * X) := by
        rw [← CQ, show G * (C * ι Qh) = (G * ι Qh) * C by ring, GQ, hPs, map_sub]
        ring
      rw [GψX _ _ hk, e, PowerSeries.coeff_C_mul, map_add, map_sub, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_C_mul]
    have ρne : ρ0 ≠ 0 := fun h => by
      rw [h, map_zero] at ρ00
      exact zero_ne_one ρ00
    set W := coeff k (C * ι P) - PowerSeries.X * coeff k (C * ι zq) with hW
    by_cases hkX : k ∈ boundaryX E
    · obtain ⟨i, hi⟩ := fall k hkX hk
      have h := Xrow (Sum.inl i)
      rw [hF2, sum_liftRow, ← hGψ, Sum.elim_inl, hi, PsC, Xfall k hk.le hkX] at h
      have h' := (mul_eq_zero.1 h).resolve_left ρne
      rw [mul_zero, add_zero] at h'
      rw [h', Xfall k hk.le hkX, mul_zero, mul_zero]
    set j : Fin (N + 1) := ⟨k, by omega⟩ with hj
    set s : S := ⟨j, (hSm j).2 ⟨hkY, hkX⟩⟩ with hs
    have hsk : s.1.val = k := rfl
    have h := Xrow (Sum.inr s)
    rw [hF2, sum_liftRow, ← hGψ, Sum.elim_inr, hsk, PsC] at h
    have zk : zn k = Z s.1 := hsk ▸ znS s
    rw [zk]
    simp only [heatWeight, unitWeight] at h
    split_ifs at h with hg
    · rw [map_one, one_mul, map_zero, zero_mul, sub_zero] at h
      have h' := (mul_eq_zero.1 h).resolve_left ρne
      rw [hg, Int.cast_neg, Int.cast_one]
      linear_combination h'
    · rw [map_add, map_one, ψt, map_mul, ψt, map_intCast, hw2] at h
      dsimp only at h
      push_cast at h
      linear_combination h - (W + PowerSeries.X * coeff k X) * ρu
  have parts : ∀ (n k : ℕ) (A : PowerSeries (PowerSeries HField)),
      coeff n (coeff k A) = coeff k (part n A) := fun n k A => (coeff_part n k A).symm
  have Ceq' : ∀ n, ∀ k < N, k ∉ boundaryY E →
      coeff n (coeff k (C * ι P) - PowerSeries.X * coeff k (C * ι zq))
        = coeff n (PowerSeries.X * ((zn k : PowerSeries HField) * coeff k X)) := fun n k hk hkY => by
    rw [Ceq k hk hkY]
  have partP : ∀ n, part n (C * ι P) = c n * P := fun n => by rw [hc, hι, part_mul_map]
  have partz : ∀ n, part n (C * ι zq) = c n * zq := fun n => by rw [hc, hι, part_mul_map]
  have cP0 : ∀ k < N, k ∉ boundaryY E → coeff k (c 0 * P) = 0 := by
    intro k hk hkY
    have h := Ceq' 0 k hk hkY
    rw [map_sub, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul, sub_zero, parts,
      partP] at h
    exact h
  have cP : ∀ n, ∀ k < N, k ∉ boundaryY E → coeff k (c (n + 1) * P)
      = coeff k (c n * zq + signDiag zn (c n * Qh)) := by
    intro n k hk hkY
    have h := Ceq' (n + 1) k hk hkY
    rw [map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, parts, parts, partP,
      partz, show ((zn k : PowerSeries HField)) = PowerSeries.C (zn k : HField) from
        (map_intCast _ _).symm, PowerSeries.coeff_C_mul, ← CQ, parts, part_Q] at h
    rw [map_add, coeff_signDiag]
    linear_combination h
  set M := AddSubmonoid.closure {n | n ≤ N ∧ coeff n x ≠ 0} with hM
  have xM : SupportedUpTo M N x := by
    intro n hn hnM
    by_contra h
    exact hnM (AddSubmonoid.subset_closure ⟨hn, h⟩)
  have cM := supported_of_lift hE hNE hN hAB hSm zn zn0 c x hx.head hx.first hx.second c0h cQ
    cP0 cP M xM
  have CM : ∀ k ≤ N, k ∉ M → coeff k C = 0 := by
    intro k hk hkM
    ext1 n
    rw [parts, map_zero]
    exact cM n k hk hkM
  -- the ratio over `ℚ[t]`
  intro m hm hβ
  by_contra hmM
  refine hβ ?_
  set Δ := δ1 * δ2 with hΔ
  set L := Localization.Away Δ with hL
  set ρ := algebraMap PencilRing L with hρ
  have ψΔ : IsUnit (ψ Δ) := by
    rw [hΔ, map_mul]
    exact u1.mul ⟨u, hu⟩
  have eΔ : IsUnit (atMinusOne Δ) := by
    rw [hΔ, map_mul]
    exact isUnit_iff_ne_zero.2 (mul_ne_zero m1 m2)
  set Ψ : L →+* PowerSeries HField := IsLocalization.Away.lift Δ ψΔ with hΨ
  set Ev : L →+* HField := IsLocalization.Away.lift Δ eΔ with hEv
  have Ψρ : ∀ a, Ψ (ρ a) = ψ a := fun a => IsLocalization.Away.lift_eq Δ ψΔ a
  have Evρ : ∀ a, Ev (ρ a) = atMinusOne a := fun a => IsLocalization.Away.lift_eq Δ eΔ a
  have Ψinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj Δ y
    have h := congrArg Ψ ha
    rw [map_mul, hy, zero_mul, ← hρ, Ψρ, eq_comm, map_eq_zero_iff ψ ψinj] at h
    rw [h, map_zero] at ha
    exact (IsUnit.mul_left_eq_zero
      ((IsLocalization.Away.algebraMap_isUnit (S := L) Δ).pow n)).1 ha
  have δ0 : ∀ j : Fin (N + 1), j = 0 → sysVec F1 col j = δ1 := fun j hj => by
    rw [hj, sysVec_zero]
  set num := PowerSeries.C (ρ δ1) * PowerSeries.map ρ V2 with hnum
  set den := PowerSeries.C (ρ δ2) * PowerSeries.map ρ V1 with hden
  have den0 : PowerSeries.constantCoeff den
      = ((IsLocalization.Away.algebraMap_isUnit (S := L) Δ).unit : L) := by
    have h : coeff 0 V1 = δ1 := (V1c 0).trans (δ0 0 rfl)
    rw [hden, map_mul, PowerSeries.constantCoeff_C,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, h,
      IsUnit.unit_spec, ← hρ, mul_comm]
    exact (map_mul ρ δ1 δ2).symm
  set r := num * PowerSeries.invOfUnit den _ with hr
  have rden : r * den = num := by
    rw [hr, mul_assoc, mul_comm (PowerSeries.invOfUnit _ _),
      PowerSeries.mul_invOfUnit _ _ den0, mul_one]
  -- through `ψ` the ratio is `C`
  have Ψr : ∀ k ≤ N, Ψ (coeff k r) = coeff k C := by
    have h1 : (PowerSeries.X : PowerSeries (PowerSeries HField)) ^ (N + 1) ∣
        PowerSeries.map Ψ den - PowerSeries.C (ψ δ2 * ψ δ1) * ι Qh := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro n hn
      set j : Fin (N + 1) := ⟨n, hn⟩ with hj
      have h : coeff n V1 = sysVec F1 col j := V1c j
      rw [map_sub, PowerSeries.coeff_map, hden, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_map, map_mul, Ψρ, Ψρ, h, sol1,
        mul_assoc, sub_self]
    have h2 : (PowerSeries.X : PowerSeries (PowerSeries HField)) ^ (N + 1) ∣
        PowerSeries.map Ψ num - PowerSeries.C (ψ δ2 * ψ δ1) * X := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro n hn
      set j : Fin (N + 1) := ⟨n, hn⟩ with hj
      have h : coeff n V2 = sysVec F2 col j := V2c j
      have hX : coeff n X = ↑u⁻¹ * ψ (sysVec F2 col j) := Xc j
      rw [map_sub, PowerSeries.coeff_map, hnum, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_map, map_mul, Ψρ, Ψρ, h, hX, ← hu,
        mul_comm (↑u : PowerSeries HField), mul_assoc, Units.mul_inv_cancel_left, sub_self]
    have h3 := dvd_sub (dvd_mul_of_dvd_right h1 (PowerSeries.map Ψ r)) h2
    have e : PowerSeries.map Ψ r * (PowerSeries.map Ψ den
          - PowerSeries.C (ψ δ2 * ψ δ1) * ι Qh)
        - (PowerSeries.map Ψ num - PowerSeries.C (ψ δ2 * ψ δ1) * X)
        = -((PowerSeries.map Ψ r - C) * ι Qh * PowerSeries.C (ψ δ2 * ψ δ1)) := by
      have e1 : PowerSeries.map Ψ num = PowerSeries.map Ψ r * PowerSeries.map Ψ den := by
        rw [← map_mul, rden]
      rw [e1, ← CQ]
      ring
    rw [e, dvd_neg] at h3
    have cu : IsUnit (PowerSeries.C (ψ δ2 * ψ δ1) : PowerSeries (PowerSeries HField)) :=
      IsUnit.map _ (IsUnit.mul ⟨u, hu⟩ u1)
    have h4 := (IsUnit.dvd_mul_right cu).1 h3
    have h5 := (IsUnit.dvd_mul_right (IsUnit.of_mul_eq_one _ ιQu)).1 h4
    intro k hk
    have := PowerSeries.X_pow_dvd_iff.1 h5 k (by omega)
    rwa [map_sub, sub_eq_zero, PowerSeries.coeff_map] at this
  have rm : coeff m r = 0 := by
    refine Ψinj ?_
    rw [Ψr m hm, CM m hm hmM, map_zero]
  -- at `t = -1` the ratio is `β`
  have h1 : (PowerSeries.X : PowerSeries HField) ^ (N + 1) ∣
      PowerSeries.map Ev den - PowerSeries.C (atMinusOne δ2 * atMinusOne δ1) * uS hD := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    set j : Fin (N + 1) := ⟨n, hn⟩ with hj
    have h : coeff n V1 = sysVec F1 col j := V1c j
    have hv : atMinusOne (sysVec F1 col j) = atMinusOne δ1 * uA hD n := v1 j
    rw [map_sub, PowerSeries.coeff_map, hden, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_map, map_mul, Evρ, Evρ, h, hv, coeff_uS, mul_assoc, sub_self]
  have h2 : (PowerSeries.X : PowerSeries HField) ^ (N + 1) ∣
      PowerSeries.map Ev num - PowerSeries.C (atMinusOne δ2 * atMinusOne δ1) * uS hF := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    set j : Fin (N + 1) := ⟨n, hn⟩ with hj
    have h : coeff n V2 = sysVec F2 col j := V2c j
    have hv : atMinusOne (sysVec F2 col j) = atMinusOne δ2 * uA hF n := v2 j
    rw [map_sub, PowerSeries.coeff_map, hnum, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_map, map_mul, Evρ, Evρ, h, hv, coeff_uS]
    ring
  have h3 := dvd_sub (dvd_mul_of_dvd_right h1 (PowerSeries.map Ev r)) h2
  set β := uS hF * (uS hD)⁻¹ with hβ'
  have βD : β * uS hD = uS hF := by
    rw [hβ', mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_uS hD), mul_one]
  have e : PowerSeries.map Ev r * (PowerSeries.map Ev den
        - PowerSeries.C (atMinusOne δ2 * atMinusOne δ1) * uS hD)
      - (PowerSeries.map Ev num - PowerSeries.C (atMinusOne δ2 * atMinusOne δ1) * uS hF)
      = -((PowerSeries.map Ev r - β) * uS hD
        * PowerSeries.C (atMinusOne δ2 * atMinusOne δ1)) := by
    have e1 : PowerSeries.map Ev num = PowerSeries.map Ev r * PowerSeries.map Ev den := by
      rw [← map_mul, rden]
    rw [e1, ← βD]
    ring
  rw [e, dvd_neg] at h3
  have cu : IsUnit (PowerSeries.C (atMinusOne δ2 * atMinusOne δ1) : PowerSeries HField) :=
    IsUnit.map _ (isUnit_iff_ne_zero.2 (mul_ne_zero m2 m1))
  have h4 := (IsUnit.dvd_mul_right cu).1 h3
  have h5 := (IsUnit.dvd_mul_right (PowerSeries.isUnit_iff_constantCoeff.2
    (isUnit_iff_ne_zero.2 (constantCoeff_uS hD)))).1 h4
  have := PowerSeries.X_pow_dvd_iff.1 h5 m (by omega)
  rwa [map_sub, sub_eq_zero, PowerSeries.coeff_map, rm, map_zero, eq_comm] at this

/-- **`eq:sign-direct`.**  For a signed indicator `Z` satisfying `eq:first-insertion`, with `v_Z`
the motion of `eq:motion`, `supp v_Z ⊆ supp (U_F / U_D - 1) ⊆ ⟨supp v_Z⟩_+` on `[0, N]`. -/
theorem sign_direct (hN : 0 < N) (hI : FirstInsertion hE N S fun s => (Z s.1 : ℚ)) :
    ∃ x : PowerSeries HField, IsMotion hE N (signAt S Z) x
      ∧ (∀ m ≤ N, coeff m x ≠ 0 → coeff m (uS hF * (uS hD)⁻¹) ≠ 0)
      ∧ ∀ m ≤ N, coeff m (uS hF * (uS hD)⁻¹) ≠ 0 →
        m ∈ AddSubmonoid.closure {n | n ≤ N ∧ coeff n x ≠ 0} := by
  have hA : ∀ j : Fin (N + 1), j ∈ (univ.filter fun j : Fin (N + 1) => j.val ∈ boundaryY E)
      ↔ j.val ∈ boundaryY E := fun j => by simp
  have e : (fun s : S => (signAt S Z s.1.val : ℚ)) = fun s : S => (Z s.1 : ℚ) := by
    funext s
    rw [signAt_mem s.2]
  obtain ⟨x, h0, h1, h2⟩ := exists_motion hE hNE hN hAB hA hSm (signAt S Z)
    (signAt_eq_zero hSm Z) (e ▸ hI)
  have hx : IsMotion hE N (signAt S Z) x := ⟨h0, h1, h2⟩
  exact ⟨x, hx,
    sign_direct_lower hE hD hF hNE hspanD hspanF hAB hSm Z hZ hDX hDY hFX hFY hN hx,
    sign_direct_upper hE hD hF hNE hspanD hspanF hAB hSm Z hZ hDX hDY hFX hFY hN hx⟩

end

end SkewExistenceAyb
