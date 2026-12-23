/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndUnitHint.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.UniqueEndUnitInterior
import SkewRestorationClock.Operators.UniqueEndUnitSign
import SkewRestorationClock.Operators.UniqueEndStart

/-!
# `hint` at span zero on the actual mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `eq:sign-path`, `d = 0`): on an interior edge "the two moving
constants" and the energy at `T = 1`.

`hint_unit_of_mate`: `hint` of `unique_end_loss_starts_unit` for the interior edge `i → i + 1`.  The
change of the principal blocks of each reading is lower triangular, its diagonal is the change of the
unit indicators (`diag_change_unit`), the two changes are opposite, and the energy at `T = 1`
(`interior_energy_unit`) is `2 (∑ z² - (ζ^+ - ζ^-) ∑ z)` with `ζ^± = n_1^±(0)`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix Finset

theorem lower_trace {w : ℕ} (N : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hlow : ∀ x y : Fin (w + 1), x < y → N x y = 0) (ζ : LambdaField⟦X⟧) :
    Matrix.trace N = ∑ i : Fin (w + 1), N i i ∧
      Matrix.trace (N * N) = ∑ i : Fin (w + 1), N i i ^ 2 ∧
      Matrix.trace (mulMat w ζ * N) = coeff 0 ζ * ∑ i : Fin (w + 1), N i i := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single i, sq]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with hl | hl
      · rw [hlow j i hl, mul_zero]
      · rw [hlow i j hl, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have := trace_mulMat_diag N ζ 0 (fun k hk => absurd hk (Nat.not_lt_zero _))
      (fun b a hba => hlow b a (by simpa using hba))
    rw [this]
    unfold diagSum
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ a := fun h => hb (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- The constant coefficient of the moving multiplier of an edge is the unit indicator of the head `1`. -/
theorem zeta0_unit {m w p : ℕ} {C I : Finset (Fin (m + 1))}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hpw : p + (w + 1) ≤ m + 1) (cr0 : IsCut L p) (cr : IsCut L (p + (w + 1)))
    (hr : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow he hweak hL hpw cr0 cr).L 0 y = 0) :
    coeff 0 (zetaSeries (projOp m L jtSeries) 1 p) =
      ((startInd (startsColor e 1) p 1 0 : ℤ) : LambdaField) := by
  classical
  have hrow : ∀ k : ℕ, p + (w + 1) ≤ k → ext (projOp m L jtSeries) p k = 0 := fun k hk =>
    ext_zero_of_cutAt _ (cutAt_projOp_of_isCut L jtSeries cr) (by omega) hk
  have h1 := constantCoeff_zeta (b := 0) (w := w) (p := p) (projOp m L jtSeries) hpw hrow
  rw [pow_zero] at h1
  rw [coeff_zero_eq_constantCoeff_apply, h1]
  have d00 : ∀ (A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField), dDiag A 0 0 = A 0 0 := by
    intro A; unfold dDiag; rw [dif_pos (by omega)]; simp [Fin.ext_iff]
  have hg := gauge_row0 (unitU m L jtSeries)⁻¹ (valueV m L jtSeries) (gauge_inv_const hL h0)
    (valueV_const hL h0) 0 (HeadBoard.ofWindow he hweak hL hpw cr0 cr).L hr
  rw [d00, d00] at hg
  rw [d00, projOp_head he hweak hL h0 hpw cr0 cr, hg,
    head_diag_unit _ 0 (fun y hy => hr y (by simpa using hy))]
  have := startInd_cast_unit (i := 1) (p := p) (x := ((0 : Fin (w + 1)) : ℕ)) (by simp) he hweak hL
    hpw cr0 cr (by ring)
  rw [this]
  rfl

theorem hint_unit_of_mate {m w p i : ℕ} {C I CF IF : Finset (Fin (m + 1))}
    {L LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF) (h0F : (0 : Fin (m + 1)) ∉ CF)
    (hlastF : Fin.last m ∉ IF)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m L jtSeries))
    (hw : i * p + p + (w + 1) ≤ m + 1) (hpw : p + (w + 1) ≤ m + 1)
    (cH : FiveCuts L (i * p) p w) (cK : FiveCuts (antiT L) (i * p) p w)
    (cF : FiveCuts LF (i * p) p w) (cG : FiveCuts (antiT LF) (i * p) p w)
    (cr : IsCut L (p + (w + 1))) (cr' : IsCut (antiT L) (p + (w + 1)))
    (cr0 : IsCut L p) (cr0' : IsCut (antiT L) p)
    (statP : blk (projOp m LF jtSeries) (i * p + p) (i * p + p) (w + 1) =
      blk (projOp m LF jtSeries) (i * p) (i * p) (w + 1))
    (statM : blk (projOp m (antiT LF) jtSeries) (i * p + p) (i * p + p) (w + 1) =
      blk (projOp m (antiT LF) jtSeries) (i * p) (i * p) (w + 1))
    (hp1 : 1 ≤ p) (hpm : p ≤ m)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    (hvanP : ∀ x y : Fin (w + 1), (x : ℕ) + 0 < (y : ℕ) →
      (blk (projOp m L jtSeries) (i * p + p) (i * p + p) (w + 1) -
        blk (projOp m L jtSeries) (i * p) (i * p) (w + 1)) x y = 0)
    (hvanM : ∀ x y : Fin (w + 1), (x : ℕ) + 0 < (y : ℕ) →
      (blk (projOp m (antiT L) jtSeries) (i * p + p) (i * p + p) (w + 1) -
        blk (projOp m (antiT L) jtSeries) (i * p) (i * p) (w + 1)) x y = 0)
    (hopp : ∀ x : Fin (w + 1), x ≠ 0 → ∀ y,
      (blk (projOp m L jtSeries) (i * p + p) (i * p + p) (w + 1) -
          blk (projOp m L jtSeries) (i * p) (i * p) (w + 1)) x y +
        (blk (projOp m (antiT L) jtSeries) (i * p + p) (i * p + p) (w + 1) -
          blk (projOp m (antiT L) jtSeries) (i * p) (i * p) (w + 1)) x y = 0)
    (hopp0 : startInd (startsColor (turnPair e) 1) p (i + 1) 0 -
        startInd (startsColor (turnPair e) 1) p i 0 =
      -(startInd (startsColor e 1) p (i + 1) 0 - startInd (startsColor e 1) p i 0))
    (hrP : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow he hweak hL hpw cr0 cr).L 0 y = 0)
    (hrM : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
        (board_antiT hL h0 hlast).1 hpw cr0' cr').L 0 y = 0)
    (hcomp : startInd (startsColor (turnPair e) 1) p 1 0 =
      1 - startInd (startsColor e 1) p 1 0) :
    SignPath (range (w + 1))
      (fun l => startInd (startsColor e 1) p (i + 1) l - startInd (startsColor e 1) p i l)
      (2 * startInd (startsColor e 1) p 1 0 - 1) := by
  classical
  obtain ⟨hL', h0', hl'⟩ := board_antiT hL h0 hlast
  have he' := turnPair_mono e he
  have hw' := turnPair_weak e hweak
  have ha1 : (i + 1) * p = i * p + p := by ring
  have hwa : i * p + (w + 1) ≤ m + 1 := by omega
  have hwb : i * p + p + (w + 1) ≤ m + 1 := hw
  obtain ⟨cs, ca, caw, cas, casw⟩ := cH
  obtain ⟨ks, ka, kaw, kas, kasw⟩ := cK
  have casw' : IsCut L (i * p + p + (w + 1)) := casw
  have kasw' : IsCut (antiT L) (i * p + p + (w + 1)) := kasw
  have energy := interior_energy_unit hF hL h0F h0 hlastF hlast hχ hw cF cG ⟨cs, ca, caw, cas, casw⟩
    ⟨ks, ka, kaw, kas, kasw⟩ statP statM hp1 hpm hvar
  rw [zmat_eq_mulMat_zeta, zmat_eq_mulMat_zeta] at energy
  -- the diagonals of the changes
  have dP := fun x (hx : x ≤ w) => diag_change_unit (a := i * p) (a' := i * p + p) he hweak hL h0 hwa
    hwb ca caw cas casw' hvanP x hx
  have dM := fun x (hx : x ≤ w) => diag_change_unit (a := i * p) (a' := i * p + p) he' hw' hL' h0'
    hwa hwb ka kaw kas kasw' hvanM x hx
  have cast_ite : ∀ (SC : Finset ℕ) (q : ℕ), (if q ∈ SC then (1 : LambdaField) else 0) =
      (((if q ∈ SC then (1 : ℤ) else 0) : ℤ) : LambdaField) := by
    intro SC q; by_cases h : q ∈ SC <;> simp [h]
  set zP : ℕ → ℤ := fun x => startInd (startsColor e 1) p (i + 1) x - startInd (startsColor e 1) p i x
    with hzP
  set zM : ℕ → ℤ := fun x => startInd (startsColor (turnPair e) 1) p (i + 1) x -
    startInd (startsColor (turnPair e) 1) p i x with hzM
  have eP : ∀ x (hx : x ≤ w), (blk (projOp m L jtSeries) (i * p + p) (i * p + p) (w + 1) -
      blk (projOp m L jtSeries) (i * p) (i * p) (w + 1)) ⟨x, by omega⟩ ⟨x, by omega⟩ =
      ((zP x : ℤ) : LambdaField) := by
    intro x hx
    rw [dP x hx, cast_ite, cast_ite]
    simp only [hzP, startInd, ha1]
    push_cast; rfl
  have eM : ∀ x (hx : x ≤ w), (blk (projOp m (antiT L) jtSeries) (i * p + p) (i * p + p) (w + 1) -
      blk (projOp m (antiT L) jtSeries) (i * p) (i * p) (w + 1)) ⟨x, by omega⟩ ⟨x, by omega⟩ =
      ((zM x : ℤ) : LambdaField) := by
    intro x hx
    rw [dM x hx, cast_ite, cast_ite]
    simp only [hzM, startInd, ha1]
    push_cast; rfl
  -- opposition of the diagonals
  have oppz : ∀ x ∈ range (w + 1), zM x = - zP x := by
    intro x hx
    have hxw : x ≤ w := by simpa [Nat.lt_succ_iff] using hx
    by_cases hx0 : x = 0
    · subst hx0
      simp only [hzM, hzP]
      linarith [hopp0]
    · have := hopp ⟨x, by omega⟩ (fun h => hx0 (by simpa [Fin.ext_iff] using h)) ⟨x, by omega⟩
      have h1 := eP x hxw
      have h2 := eM x hxw
      rw [h1, h2] at this
      have h3 : ((zP x + zM x : ℤ) : LambdaField) = 0 := by push_cast; exact this
      have h4 : zP x + zM x = 0 := by exact_mod_cast h3
      omega
  -- the traces
  obtain ⟨t1, t2, t3⟩ := lower_trace (blk (projOp m L jtSeries) (i * p + p) (i * p + p) (w + 1) -
    blk (projOp m L jtSeries) (i * p) (i * p) (w + 1)) (fun x y h => hvanP x y (by simpa using h))
    (zetaSeries (projOp m L jtSeries) 1 p)
  obtain ⟨u1, u2, u3⟩ := lower_trace (blk (projOp m (antiT L) jtSeries) (i * p + p) (i * p + p) (w + 1) -
    blk (projOp m (antiT L) jtSeries) (i * p) (i * p) (w + 1))
    (fun x y h => hvanM x y (by simpa using h)) (zetaSeries (projOp m (antiT L) jtSeries) 1 p)
  rw [t1, t2, t3, u1, u2, u3] at energy
  have sumcast : ∀ (f : ℕ → ℤ) (g : Fin (w + 1) → LambdaField),
      (∀ x : Fin (w + 1), g x = ((f x : ℤ) : LambdaField)) →
      ∑ x : Fin (w + 1), g x = ((∑ x ∈ range (w + 1), f x : ℤ) : LambdaField) := by
    intro f g hg
    rw [Finset.sum_congr rfl (fun x _ => hg x),
      Fin.sum_univ_eq_sum_range (fun x => ((f x : ℤ) : LambdaField)) (w + 1)]
    push_cast; rfl
  have S1 := sumcast zP _ (fun x => eP x.val (Nat.lt_succ_iff.mp x.2))
  have S2 := sumcast zM _ (fun x => eM x.val (Nat.lt_succ_iff.mp x.2))
  have Q1 := sumcast (fun x => zP x ^ 2) (fun x => (blk (projOp m L jtSeries) (i * p + p) (i * p + p)
      (w + 1) - blk (projOp m L jtSeries) (i * p) (i * p) (w + 1)) x x ^ 2)
    (fun x => by rw [eP x.val (Nat.lt_succ_iff.mp x.2)]; push_cast; rfl)
  have Q2 := sumcast (fun x => zM x ^ 2) (fun x => (blk (projOp m (antiT L) jtSeries) (i * p + p)
      (i * p + p) (w + 1) - blk (projOp m (antiT L) jtSeries) (i * p) (i * p) (w + 1)) x x ^ 2)
    (fun x => by rw [eM x.val (Nat.lt_succ_iff.mp x.2)]; push_cast; rfl)
  rw [S1, S2, Q1, Q2] at energy
  have z0P := zeta0_unit he hweak hL h0 hpw cr0 cr (fun y hy => hrP y hy)
  have z0M := zeta0_unit he' hw' hL' h0' hpw cr0' cr' (fun y hy => hrM y hy)
  rw [z0P, z0M] at energy
  have hsq : ∑ x ∈ range (w + 1), zM x ^ 2 = ∑ x ∈ range (w + 1), zP x ^ 2 :=
    Finset.sum_congr rfl fun x hx => by rw [oppz x hx]; ring
  have hsum : ∑ x ∈ range (w + 1), zM x = - ∑ x ∈ range (w + 1), zP x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x hx => oppz x hx
  have hint' : (((∑ x ∈ range (w + 1), zP x ^ 2 : ℤ)) : LambdaField) =
      (((2 * startInd (startsColor e 1) p 1 0 - 1) * ∑ x ∈ range (w + 1), zP x : ℤ) : LambdaField) := by
    have hc : startInd (startsColor (turnPair e) 1) p 1 0 = 1 - startInd (startsColor e 1) p 1 0 := hcomp
    rw [hsq, hsum, hc] at energy
    have h2 : (2 : LambdaField) ≠ 0 := two_ne_zero
    apply mul_left_cancel₀ h2
    push_cast at energy ⊢
    linear_combination energy
  exact Int.cast_injective hint'

/-- **`hopp` of the loss path at span zero on the actual mate** (the windows `0` and `p`). -/
theorem opp_startInd_unit {m w p : ℕ} {C I : Finset (Fin (m + 1))}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (hwp : p + (w + 1) ≤ m + 1)
    (c1 : IsCut L (0 + (w + 1))) (c2 : IsCut L p) (c3 : IsCut L (p + (w + 1)))
    (d1 : IsCut (antiT L) (0 + (w + 1))) (d2 : IsCut (antiT L) p)
    (d3 : IsCut (antiT L) (p + (w + 1)))
    (hvanP : ∀ x y : Fin (w + 1), (x : ℕ) + 0 < (y : ℕ) →
      (blk (projOp m L jtSeries) p p (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1)) x y = 0)
    (hvanM : ∀ x y : Fin (w + 1), (x : ℕ) + 0 < (y : ℕ) →
      (blk (projOp m (antiT L) jtSeries) p p (w + 1) -
        blk (projOp m (antiT L) jtSeries) 0 0 (w + 1)) x y = 0)
    (hopp : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      (blk (projOp m L jtSeries) p p (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1)) i j +
        (blk (projOp m (antiT L) jtSeries) p p (w + 1) -
          blk (projOp m (antiT L) jtSeries) 0 0 (w + 1)) i j = 0) :
    ∀ k, 1 ≤ k → k ≤ w →
      startInd (startsColor (turnPair e) 1) p 1 k - startInd (startsColor (turnPair e) 1) p 0 k =
        -(startInd (startsColor e 1) p 1 k - startInd (startsColor e 1) p 0 k) := by
  classical
  intro k hk1 hkw
  obtain ⟨hL', h0', hl'⟩ := board_antiT hL h0 hlast
  have hw0 : 0 + (w + 1) ≤ m + 1 := by omega
  have c0 : IsCut L 0 := isCut_zero L
  have d0 : IsCut (antiT L) 0 := isCut_zero _
  have dP := diag_change_unit (a := 0) (a' := p) he hweak hL h0 hw0 hwp c0 c1 c2 c3 hvanP k hkw
  have dM := diag_change_unit (a := 0) (a' := p) (turnPair_mono e he) (turnPair_weak e hweak) hL' h0'
    hw0 hwp d0 d1 d2 d3 hvanM k hkw
  have hk := hopp ⟨k, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega) ⟨k, by omega⟩
  rw [dP, dM] at hk
  have cast_ite : ∀ (SC : Finset ℕ) (q : ℕ), (if q ∈ SC then (1 : LambdaField) else 0) =
      (((if q ∈ SC then (1 : ℤ) else 0) : ℤ) : LambdaField) := by
    intro SC q; by_cases h : q ∈ SC <;> simp [h]
  simp only [cast_ite] at hk
  have h3 : ((((if p + k ∈ startsColor e 1 then (1 : ℤ) else 0) -
      (if 0 + k ∈ startsColor e 1 then 1 else 0) +
      ((if p + k ∈ startsColor (turnPair e) 1 then (1 : ℤ) else 0) -
      (if 0 + k ∈ startsColor (turnPair e) 1 then 1 else 0)) : ℤ)) : LambdaField) = 0 := by
    rw [Int.cast_add, Int.cast_sub, Int.cast_sub]; exact hk
  have h4 := Int.cast_eq_zero.mp h3
  simp only [startInd, zero_mul, one_mul] 
  omega

/-- The `(0, 0)` entry of the principal block of a head is the unit indicator at `0`. -/
theorem blk_diag00_unit {m w p i : ℕ} {C I : Finset (Fin (m + 1))}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hws : i * p + (w + 1) ≤ m + 1) (c1 : IsCut L (i * p)) (c2 : IsCut L (i * p + (w + 1)))
    (hr : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow he hweak hL hws c1 c2).L 0 y = 0) :
    blk (projOp m L jtSeries) (i * p) (i * p) (w + 1) 0 0 =
      ((startInd (startsColor e 1) p i 0 : ℤ) : LambdaField) := by
  classical
  have d00 : ∀ (A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField), dDiag A 0 0 = A 0 0 := by
    intro A; unfold dDiag; rw [dif_pos (by omega)]; simp [Fin.ext_iff]
  have hg := gauge_row0 (unitU m L jtSeries)⁻¹ (valueV m L jtSeries) (gauge_inv_const hL h0)
    (valueV_const hL h0) 0 (HeadBoard.ofWindow he hweak hL hws c1 c2).L hr
  rw [d00, d00] at hg
  rw [projOp_head he hweak hL h0 hws c1 c2, hg,
    head_diag_unit _ 0 (fun y hy => hr y (by simpa using hy))]
  have := startInd_cast_unit (i := i) (p := p) (x := ((0 : Fin (w + 1)) : ℕ)) (by simp) he hweak hL
    hws c1 c2 rfl
  rw [this]
  rfl

/-- **One unit start in total at the local position `0` of the head `i` of the mate.** -/
theorem start_sum_one_unit {m w p i : ℕ} {C I CF IF : Finset (Fin (m + 1))}
    {L LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I} {eF : CF ≃ IF}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (heF : ∀ c d : CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF) (h0F : (0 : Fin (m + 1)) ∉ CF)
    (hlastF : Fin.last m ∉ IF)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m L jtSeries))
    (hws : i * p + (w + 1) ≤ m + 1) (hi1 : 1 ≤ i * p)
    (ca : IsCut L (i * p)) (caw : IsCut L (i * p + (w + 1)))
    (ka : IsCut (antiT L) (i * p)) (kaw : IsCut (antiT L) (i * p + (w + 1)))
    (fa : IsCut LF (i * p)) (faw : IsCut LF (i * p + (w + 1)))
    (ga : IsCut (antiT LF) (i * p)) (gaw : IsCut (antiT LF) (i * p + (w + 1)))
    (cH0 : IsCut L (w + 1)) (cK0 : IsCut (antiT L) (w + 1)) (cF0 : IsCut LF (w + 1))
    (cG0 : IsCut (antiT LF) (w + 1))
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    (hrP : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow he hweak hL hws ca caw).L 0 y = 0)
    (hrM : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
        (board_antiT hL h0 hlast).1 hws ka kaw).L 0 y = 0)
    (hrS : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF hF hws fa faw).L 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT hF h0F hlastF).1 hws ga gaw).L 0 y = 0)
    (hsrc0 : startInd (startsColor eF 1) p i 0 + startInd (startsColor (turnPair eF) 1) p i 0 = 1) :
    startInd (startsColor e 1) p i 0 + startInd (startsColor (turnPair e) 1) p i 0 = 1 := by
  classical
  obtain ⟨hL', h0', hl'⟩ := board_antiT hL h0 hlast
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hf, -⟩ := enter_observed_first hF hL h0F h0 hlastF hlast hχ hws fa faw cF0 ga gaw cG0 ca
    caw cH0 ka kaw cK0 hi1 hvar
  have hsum := dDiag_sum_of_first (a := i * p) (b := 0) (Nat.zero_le w) hf
  have d00 : ∀ (A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField), dDiag A 0 0 = A 0 0 := by
    intro A; unfold dDiag; rw [dif_pos (by omega)]; simp [Fin.ext_iff]
  rw [d00, d00, d00, d00] at hsum
  rw [blk_diag00_unit he hweak hL h0 hws ca caw hrP,
    blk_diag00_unit (turnPair_mono e he) (turnPair_weak e hweak) hL' h0' hws ka kaw hrM,
    blk_diag00_unit heF hwF hF h0F hws fa faw hrS,
    blk_diag00_unit (turnPair_mono eF heF) (turnPair_weak eF hwF) hF' h0F' hws ga gaw hrT] at hsum
  have h2 : (((startInd (startsColor e 1) p i 0 + startInd (startsColor (turnPair e) 1) p i 0 : ℤ)) :
      LambdaField) = ((1 : ℤ) : LambdaField) := by
    rw [← hsrc0]; push_cast at hsum ⊢; exact hsum
  exact Int.cast_injective h2

end SkewRestorationClock.Operators
