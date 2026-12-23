/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsPoleFlags.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsPoleEdge
import SkewRestorationClock.Operators.WindowRegular

/-!
# The flags at the pole: equal values at the pole give equal blocks

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`, third case): "Undo their common invertible gauges.  The two
membership
tests `eq:flags` remain valid on the regular squares, so their integer flags agree.  This restores
equality at the original heat."

The values at the pole of the entries of a regular matrix (`ev0 ∘ ι`) multiply like matrices
(`evM_mul`).  The padded inverse of a window with regular entries stays a padded inverse over the
field of the expansion after taking values at the pole, with the same selections
(`paddedInverse_ev`), and a padded inverse determines its selections as the sets of nonzero rows and
columns (`sel_eq_of_eq`).  Hence two regular window blocks with the same value at the pole have the
same
selections and are equal (`lblock_eq_of_ev`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewRestorationClock.Ribbon SkewGluing HahnSeries MvPolynomial Matrix PowerSeries

variable {w : ℕ}

/-- The value at the pole of every entry of a regular matrix. -/
def evM (ι : LambdaField →+* LaurentSeries KK) (X : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    :
    Matrix (Fin (w + 1)) (Fin (w + 1)) KK := fun i j => ev0 (ι (X i j))

theorem evM_mul {ι : LambdaField →+* LaurentSeries KK}
    {X Y : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} (hX : RegM ι X) (hY : RegM ι Y) :
    evM ι (X * Y) = evM ι X * evM ι Y := by
  ext i j
  simp only [evM, Matrix.mul_apply, map_sum]
  have : ∀ s : Finset (Fin (w + 1)), ev0 (∑ k ∈ s, ι (X i k) * ι (Y k j)) =
      ∑ k ∈ s, ev0 (ι (X i k)) * ev0 (ι (Y k j)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [ev0_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ev0_add, ih,
        ev0_mul (hX i a) (hY a j)]
  rw [show ∑ x, ι (X i x * Y x j) = ∑ x, ι (X i x) * ι (Y x j) from
    Finset.sum_congr rfl fun x _ => map_mul _ _ _]
  exact this _

theorem evM_one {ι : LambdaField →+* LaurentSeries KK} :
    evM ι (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) = 1 := by
  ext i j
  simp only [evM, Matrix.one_apply]
  split_ifs
  · rw [map_one, ev0_one]
  · rw [map_zero, ev0_zero]

theorem regular_jt {ι : LambdaField →+* LaurentSeries KK} {b : ℕ+} {c : KK}
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b c p) (n : ℕ) :
    Regular (ι (PowerSeries.coeff n jtSeries)) := by
  simp only [jtSeries, PowerSeries.coeff_mk]
  rw [hι]
  exact regular_of_expand b c _

theorem regular_coeff_mul {ι : LambdaField →+* LaurentSeries KK} {f g : PowerSeries LambdaField}
    (hf : ∀ n, Regular (ι (PowerSeries.coeff n f))) (hg : ∀ n, Regular (ι (PowerSeries.coeff n g)))
    (n : ℕ) : Regular (ι (PowerSeries.coeff n (f * g))) := by
  rw [PowerSeries.coeff_mul, map_sum]
  exact sum_mem fun p _ => by rw [map_mul]; exact Regular.mul (hf _) (hg _)

theorem regM_mulMat {ι : LambdaField →+* LaurentSeries KK} {f : PowerSeries LambdaField}
    (hf : ∀ n, Regular (ι (PowerSeries.coeff n f))) : RegM ι (mulMat w f) := fun i j => by
  rw [mulMat_apply]
  split_ifs
  · exact hf _
  · rw [map_zero]; exact Regular.zero

theorem ev_sum_mul {ι : LambdaField →+* LaurentSeries KK} {n : Type*} [DecidableEq n]
    (s : Finset n) (f g : n → LambdaField) (hf : ∀ i, Regular (ι (f i)))
    (hg : ∀ i, Regular (ι (g i))) :
    ev0 (ι (∑ i ∈ s, f i * g i)) = ∑ i ∈ s, ev0 (ι (f i)) * ev0 (ι (g i)) := by
  induction s using Finset.induction_on with
  | empty => simp [ev0_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, ev0_add, ih, map_mul,
      ev0_mul (hf a) (hg a)]

/-- **A padded inverse with regular entries stays a padded inverse at the pole**, with the same
selections. -/
theorem paddedInverse_ev {ι : LambdaField →+* LaurentSeries KK}
    {M L : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {C I : Finset (Fin (w + 1))}
    (h : IsPaddedInverse M L C I) (hM : RegM ι M) (hL : RegM ι L) :
    IsPaddedInverse (evM ι M) (evM ι L) C I where
  row_eq_zero c hc i := by
    show ev0 (ι (L c i)) = 0
    rw [h.row_eq_zero c hc i, map_zero, ev0_zero]
  col_eq_zero c i hi := by
    show ev0 (ι (L c i)) = 0
    rw [h.col_eq_zero c i hi, map_zero, ev0_zero]
  left c hc c' hc' := by
    have e := congrArg (fun x => ev0 (ι x)) (h.left c hc c' hc')
    rw [ev_sum_mul I (fun i => L c i) (fun i => M i c') (fun i => hL c i) (fun i => hM i c')] at e
    show ∑ i ∈ I, ev0 (ι (L c i)) * ev0 (ι (M i c')) = _
    rw [e]
    split_ifs
    · rw [map_one, ev0_one]
    · rw [map_zero, ev0_zero]
  right i hi i' hi' := by
    have e := congrArg (fun x => ev0 (ι x)) (h.right i hi i' hi')
    rw [ev_sum_mul C (fun c => M i c) (fun c => L c i') (fun c => hM i c) (fun c => hL c i')] at e
    show ∑ c ∈ C, ev0 (ι (M i c)) * ev0 (ι (L c i')) = _
    rw [e]
    split_ifs
    · rw [map_one, ev0_one]
    · rw [map_zero, ev0_zero]

/-- **A padded inverse determines its selections**: the nonzero rows and the nonzero columns. -/
theorem sel_eq_of_eq {F : Type*} [Field F] {n : Type*} [Fintype n] [DecidableEq n]
    {M L : Matrix n n F} {C I C' I' : Finset n} (h : IsPaddedInverse M L C I)
    (h' : IsPaddedInverse M L C' I') : C = C' ∧ I = I' := by
  have hC : ∀ {C I : Finset n}, IsPaddedInverse M L C I → ∀ c, c ∈ C ↔ ∃ i, L c i ≠ 0 := by
    intro C I h c
    constructor
    · intro hc
      by_contra hne
      push Not at hne
      have := h.left c hc c hc
      simp [hne] at this
    · rintro ⟨i, hi⟩
      by_contra hc
      exact hi (h.row_eq_zero c hc i)
  have hI : ∀ {C I : Finset n}, IsPaddedInverse M L C I → ∀ i, i ∈ I ↔ ∃ c, L c i ≠ 0 := by
    intro C I h i
    constructor
    · intro hi
      by_contra hne
      push Not at hne
      have := h.right i hi i hi
      simp [hne] at this
    · rintro ⟨c, hc⟩
      by_contra hi
      exact hc (h.col_eq_zero c i hi)
  exact ⟨Finset.ext fun c => (hC h c).trans (hC h' c).symm,
    Finset.ext fun i => (hI h i).trans (hI h' i).symm⟩

/-- **Two regular window blocks with the same projection value at the pole are equal.**  `L0` is the
initial window (`0 ∉ C0`, first row zero), `U` its unit; `Lb₁`, `Lb₂` are blocks with corner `0`
(so regular at the pole); their projections `M_{1/U} L M_{H U}` have the same value at the pole. -/
theorem lblock_eq_of_ev (hw0 : 0 < w) (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨w, hw0⟩ c p)
    {L0 Lb1 Lb2 : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {C0 I0 C1 I1 C2 I2 : Finset (Fin (w + 1))}
    (h0 : IsPaddedInverse (mulMat w jtSeries) L0 C0 I0)
    (h1 : IsPaddedInverse (mulMat w jtSeries) Lb1 C1 I1)
    (h2 : IsPaddedInverse (mulMat w jtSeries) Lb2 C2 I2)
    (hC0 : (0 : Fin (w + 1)) ∉ C0) (hz0 : L0 0 (Fin.last w) = 0)
    (hz1 : Lb1 0 (Fin.last w) = 0) (hz2 : Lb2 0 (Fin.last w) = 0)
    (hev : evM ι (projOpOf Lb1 jtSeries (unitU w L0 jtSeries)) =
      evM ι (projOpOf Lb2 jtSeries (unitU w L0 jtSeries))) : Lb1 = Lb2 := by
  set U := unitU w L0 jtSeries with hUdef
  have hjt := regular_jt (ι := ι) hι
  have hL0 : RegM ι L0 := fun i j => paddedInv_regular_of_corner_zero hw0 ι c hι h0 hz0 i j
  have hL1 : RegM ι Lb1 := fun i j => paddedInv_regular_of_corner_zero hw0 ι c hι h1 hz1 i j
  have hL2 : RegM ι Lb2 := fun i j => paddedInv_regular_of_corner_zero hw0 ι c hι h2 hz2 i j
  have hU : ∀ n, Regular (ι (PowerSeries.coeff n U)) := by
    intro n
    by_cases hn : n < w + 1
    · exact regular_unitU ι L0 jtSeries hL0 (fun j => hjt j) n hn
    · have : PowerSeries.coeff n U = (if n = 0 then 1 else 0) := by
        simp only [hUdef, unitU, map_sub, PowerSeries.coeff_one, coeff_ofVec_of_not_lt _ hn,
          sub_zero]
      rw [this]
      split_ifs
      · rw [map_one]; exact Regular.one
      · rw [map_zero]; exact Regular.zero
  have hU0 : PowerSeries.constantCoeff U = 1 :=
    constantCoeff_unitU L0 jtSeries (h0.row_eq_zero 0 hC0)
  have hUi := regular_inv_coeff ι U hU0 hU
  have hV : ∀ n, Regular (ι (PowerSeries.coeff n (jtSeries * U))) := regular_coeff_mul hjt hU
  have hV0 : PowerSeries.constantCoeff (jtSeries * U) = 1 := by
    rw [map_mul, hU0, constantCoeff_jtSeries, one_mul]
  have hVi := regular_inv_coeff ι (jtSeries * U) hV0 hV
  set G1 := mulMat w U⁻¹ with hG1
  set G2 := mulMat w (jtSeries * U) with hG2
  have rG1 : RegM ι G1 := regM_mulMat hUi
  have rG2 : RegM ι G2 := regM_mulMat hV
  have rG1' : RegM ι (mulMat w U) := regM_mulMat hU
  have rG2' : RegM ι (mulMat w (jtSeries * U)⁻¹) := regM_mulMat hVi
  have i1 : mulMat w U * G1 = 1 := by
    rw [hG1, ← mulMat_mul, PowerSeries.mul_inv_cancel U (by rw [hU0]; exact one_ne_zero),
      mulMat_one]
  have i2 : G2 * mulMat w (jtSeries * U)⁻¹ = 1 := by
    rw [hG2, ← mulMat_mul, PowerSeries.mul_inv_cancel (jtSeries * U)
      (by rw [hV0]; exact one_ne_zero), mulMat_one]
  have e1 : evM ι (mulMat w U) * evM ι G1 = 1 := by
    rw [← evM_mul rG1' rG1, i1, evM_one]
  have e2 : evM ι G2 * evM ι (mulMat w (jtSeries * U)⁻¹) = 1 := by
    rw [← evM_mul rG2 rG2', i2, evM_one]
  have hP : ∀ L : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField, RegM ι L →
      evM ι (projOpOf L jtSeries U) = evM ι G1 * evM ι L * evM ι G2 := fun L hL => by
    unfold projOpOf
    rw [evM_mul (rG1.mul hL) rG2, evM_mul rG1 hL]
  rw [hP Lb1 hL1, hP Lb2 hL2] at hev
  have hEq : evM ι Lb1 = evM ι Lb2 := by
    have := congrArg (fun X => evM ι (mulMat w U) * X * evM ι (mulMat w (jtSeries * U)⁻¹)) hev
    have k1 : ∀ Y : Matrix (Fin (w + 1)) (Fin (w + 1)) KK,
        evM ι (mulMat w U) * (evM ι G1 * Y * evM ι G2) * evM ι (mulMat w (jtSeries * U)⁻¹) = Y := by
      intro Y
      calc _ = (evM ι (mulMat w U) * evM ι G1) * Y *
            (evM ι G2 * evM ι (mulMat w (jtSeries * U)⁻¹)) := by simp only [Matrix.mul_assoc]
        _ = Y := by rw [e1, e2, Matrix.one_mul, Matrix.mul_one]
    rwa [k1, k1] at this
  have hM : RegM ι (mulMat w jtSeries) := regM_mulMat hjt
  have p1 := paddedInverse_ev h1 hM hL1
  have p2 := paddedInverse_ev h2 hM hL2
  rw [hEq] at p1
  obtain ⟨hCe, hIe⟩ := sel_eq_of_eq p1 p2
  subst hCe; subst hIe
  exact h1.unique h2

/-- **The gauges of the initial window are regular at the pole.** -/
theorem gauge_regM (hw0 : 0 < w) (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨w, hw0⟩ c p)
    {L0 : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {C0 I0 : Finset (Fin (w + 1))}
    (h0 : IsPaddedInverse (mulMat w jtSeries) L0 C0 I0) (hC0 : (0 : Fin (w + 1)) ∉ C0)
    (hz0 : L0 0 (Fin.last w) = 0) :
    RegM ι (mulMat w (unitU w L0 jtSeries)⁻¹) ∧ RegM ι (mulMat w (jtSeries * unitU w L0 jtSeries))
      := by
  set U := unitU w L0 jtSeries with hUdef
  have hjt := regular_jt (ι := ι) hι
  have hL0 : RegM ι L0 := fun i j => paddedInv_regular_of_corner_zero hw0 ι c hι h0 hz0 i j
  have hU : ∀ n, Regular (ι (PowerSeries.coeff n U)) := by
    intro n
    by_cases hn : n < w + 1
    · exact regular_unitU ι L0 jtSeries hL0 (fun j => hjt j) n hn
    · have : PowerSeries.coeff n U = (if n = 0 then 1 else 0) := by
        simp only [hUdef, unitU, map_sub, PowerSeries.coeff_one, coeff_ofVec_of_not_lt _ hn,
          sub_zero]
      rw [this]
      split_ifs
      · rw [map_one]; exact Regular.one
      · rw [map_zero]; exact Regular.zero
  have hU0 : PowerSeries.constantCoeff U = 1 :=
    constantCoeff_unitU L0 jtSeries (h0.row_eq_zero 0 hC0)
  exact ⟨regM_mulMat (regular_inv_coeff ι U hU0 hU), regM_mulMat (regular_coeff_mul hjt hU)⟩

/-- **A window block with corner `0` has regular projection.** -/
theorem projOpOf_regM (hw0 : 0 < w) (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨w, hw0⟩ c p)
    {L0 Lb : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {C0 I0 C1 I1 : Finset (Fin (w + 1))}
    (h0 : IsPaddedInverse (mulMat w jtSeries) L0 C0 I0)
    (h1 : IsPaddedInverse (mulMat w jtSeries) Lb C1 I1) (hC0 : (0 : Fin (w + 1)) ∉ C0)
    (hz0 : L0 0 (Fin.last w) = 0) (hz1 : Lb 0 (Fin.last w) = 0) :
    RegM ι (projOpOf Lb jtSeries (unitU w L0 jtSeries)) := by
  obtain ⟨g1, g2⟩ := gauge_regM hw0 ι c hι h0 hC0 hz0
  have hL1 : RegM ι Lb := fun i j => paddedInv_regular_of_corner_zero hw0 ι c hι h1 hz1 i j
  unfold projOpOf
  exact (g1.mul hL1).mul g2

end SkewRestorationClock.Operators
