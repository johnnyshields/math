/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsEdgePole.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.HeadsPole
import SkewRestorationClock.Operators.HeadsTransverse

/-!
# The pole of the observed edge contribution

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`): "Before specialization the observed contributions in each read are
`B_k M_{e_w}(1 - B_1) + M_{B_s e_w} B_1 - B_k M_{B_s e_w}`. ...  At the unique spanning read the
residue of `B_s` is `E_0` evaluated on the pole by `lem:span-head`; the residue of its moving
multiplier is the identity.  Hence the paired residue on either board is the individual difference
`B_1 - B_k` in that board's spanning read at the pole.  On the source it vanishes ...  The
corresponding individual mate matrices therefore coincide at this heat."

`edgeSum1 B1 Bk Bs` is the contribution of one reading, with moving multiplier `M_{B_s e_w}`, the
Toeplitz matrix of the last column of `B_s` (`ms_apply`).  If the last column of `B_s` is regular
except for the corner `(0, w)`, which is `T⁻¹` plus a regular term (the residue `E_0` of `B_s` at
the pole, whose last column is `ρ(e_w) e = e`), then the `T⁻¹` coefficient of the contribution is
`pv B_1 - pv B_k` (`coeff_neg_one_edgeSum_span`); if the last column is regular it is zero
(`coeff_neg_one_edgeSum_reg`).  `heads_pole_equal`: if the paired sums of the mate and of the source
agree and the source heads agree in its spanning reading, then the pole values of the two mate heads
agree in the mate's spanning reading.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open HahnSeries Matrix PowerSeries

set_option linter.unusedSectionVars false

variable {K : Type*} [Field K] {F : Type*} [Field F] {w : ℕ}

/-- The observed edge contribution of one reading from head `1` to head `k` with driver
`z^{sp} e_w`: `B_k M_{e_w}(1 - B_1) + M_{B_s e_w} B_1 - B_k M_{B_s e_w}`. -/
noncomputable def edgeSum1 (B1 Bk Bs : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  edgeBlock Bk B1 (mulMat w (act Bs ((X : K⟦X⟧) ^ w))) (mulMat w ((X : K⟦X⟧) ^ w))

/-- The moving multiplier is the Toeplitz matrix of the last column of `B_s`. -/
theorem ms_apply (Bs : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (i j : Fin (w + 1)) :
    mulMat w (act Bs ((X : K⟦X⟧) ^ w)) i j =
      if h : (j : ℕ) ≤ i then Bs ⟨(i : ℕ) - j, by omega⟩ (Fin.last w) else 0 := by
  rw [mulMat_apply]
  by_cases h : (j : ℕ) ≤ i
  · have hlt : (i : ℕ) - j < w + 1 := by omega
    simp only [h, ↓reduceIte, dite_true, act, coeff_ofVec_of_lt _ hlt]
    simp only [Matrix.mulVec, dotProduct, coeffVec_apply, coeff_X_pow]
    rw [Finset.sum_eq_single (Fin.last w)]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ w := fun h => hb (Fin.ext (by simpa using h))
      simp [this]
    · simp
  · simp [h]

variable (ι : K →+* LaurentSeries F)

theorem regMat_shift : RegMat ι (mulMat w ((X : K⟦X⟧) ^ w)) := by
  intro i j
  rw [mulMat_apply]
  by_cases h : (j : ℕ) ≤ i
  · simp only [h, ↓reduceIte, coeff_X_pow]
    split_ifs
    · simpa using (IsReg.one : IsReg (1 : LaurentSeries F))
    · simpa using (IsReg.zero : IsReg (0 : LaurentSeries F))
  · simpa [h] using (IsReg.zero : IsReg (0 : LaurentSeries F))

/-- The moving multiplier of a reading whose last column is regular is regular. -/
theorem regMat_ms {Bs : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (hcol : ∀ j, IsReg (ι (Bs j (Fin.last w)))) :
    RegMat ι (mulMat w (act Bs ((X : K⟦X⟧) ^ w))) := by
  intro i j
  rw [ms_apply]
  by_cases h : (j : ℕ) ≤ i
  · simpa [h] using hcol _
  · simpa [h] using (IsReg.zero : IsReg (0 : LaurentSeries F))

/-- The moving multiplier of a reading whose last column is `T⁻¹ e_0` plus a regular term is
`T⁻¹` plus a regular matrix. -/
theorem ms_polar {Bs : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (hcol : ∀ j, IsReg (ι (Bs j (Fin.last w)) -
      if j = 0 then (single (-1 : ℤ) (1 : F) : LaurentSeries F) else 0)) :
    ∃ R : Matrix (Fin (w + 1)) (Fin (w + 1)) (LaurentSeries F), (∀ i j, IsReg (R i j)) ∧
      (mulMat w (act Bs ((X : K⟦X⟧) ^ w))).map ι =
        (single (-1 : ℤ) (1 : F) : LaurentSeries F) • (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) _) +
          R := by
  refine ⟨(mulMat w (act Bs ((X : K⟦X⟧) ^ w))).map ι -
    (single (-1 : ℤ) (1 : F) : LaurentSeries F) • (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) _),
    ?_, by abel⟩
  intro i j
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, ms_apply]
  by_cases h : (j : ℕ) ≤ i
  · by_cases hij : i = j
    · subst hij
      have := hcol ⟨(i : ℕ) - i, by omega⟩
      have h0 : (⟨(i : ℕ) - i, by omega⟩ : Fin (w + 1)) = 0 := Fin.ext (by simp)
      rw [h0] at this
      simpa [Matrix.one_apply_eq] using this
    · have hne : (⟨(i : ℕ) - j, by omega⟩ : Fin (w + 1)) ≠ 0 := by
        intro h0
        apply hij
        have := congrArg Fin.val h0
        simp only [Fin.val_zero] at this
        exact Fin.ext (by omega)
      have := hcol ⟨(i : ℕ) - j, by omega⟩
      simpa [h, hne, Matrix.one_apply_ne hij] using this
  · have hij : i ≠ j := fun e => h (by omega)
    simpa [h, Matrix.one_apply_ne hij] using (IsReg.zero : IsReg (0 : LaurentSeries F))

/-- The polar part of a contribution whose moving multiplier is `t + R`. -/
theorem edgeBlock_polar {L : Type*} [Field L]
    (Bk B1 T R : Matrix (Fin (w + 1)) (Fin (w + 1)) L) (t : L) :
    edgeBlock Bk B1 (t • (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) L) + R) T =
      edgeBlock Bk B1 R T + t • (B1 - Bk) := by
  unfold edgeBlock
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_sub]
  abel

variable {ι}

private theorem map_edgeBlock (Bk B1 Z T : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    (edgeBlock Bk B1 Z T).map ι = edgeBlock (Bk.map ι) (B1.map ι) (Z.map ι) (T.map ι) := by
  simp only [edgeBlock, ← RingHom.mapMatrix_apply, map_add, map_sub, map_mul, map_one]

/-- **The `T⁻¹` coefficient of the contribution of the spanning reading** is the difference of the
pole values of the two end heads. -/
theorem coeff_neg_one_edgeSum_span {B1 Bk Bs : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (h1 : RegMat ι B1) (hk : RegMat ι Bk)
    (hcol : ∀ j, IsReg (ι (Bs j (Fin.last w)) -
      if j = 0 then (single (-1 : ℤ) (1 : F) : LaurentSeries F) else 0)) (i j : Fin (w + 1)) :
    (ι (edgeSum1 B1 Bk Bs i j)).coeff (-1) = pv ι B1 i j - pv ι Bk i j := by
  obtain ⟨R, hR, hms⟩ := ms_polar ι hcol
  have key : (edgeSum1 B1 Bk Bs).map ι =
      edgeBlock (Bk.map ι) (B1.map ι) R ((mulMat w ((X : K⟦X⟧) ^ w)).map ι) +
        (single (-1 : ℤ) (1 : F) : LaurentSeries F) • (B1.map ι - Bk.map ι) := by
    unfold edgeSum1
    rw [map_edgeBlock, hms, edgeBlock_polar]
  have hreg : ∀ a b, IsReg ((edgeBlock (Bk.map ι) (B1.map ι) R
      ((mulMat w ((X : K⟦X⟧) ^ w)).map ι)) a b) := by
    have hMe := regMat_shift (w := w) (K := K) ι
    have e1 : RegMat (RingHom.id (LaurentSeries F)) (Bk.map ι) := fun a b => by simpa using hk a b
    have e2 : RegMat (RingHom.id (LaurentSeries F)) (B1.map ι) := fun a b => by simpa using h1 a b
    have e3 : RegMat (RingHom.id (LaurentSeries F)) ((mulMat w ((X : K⟦X⟧) ^ w)).map ι) :=
      fun a b => by simpa using hMe a b
    have e4 : RegMat (RingHom.id (LaurentSeries F)) R := fun a b => by simpa using hR a b
    have := ((((e1.mul e3).mul (RegMat.one.sub e2)).add (e4.mul e2)).sub (e1.mul e4))
    intro a b
    simpa [edgeBlock] using this a b
  have := congrFun (congrFun key i) j
  simp only [Matrix.map_apply] at this
  rw [this, Matrix.add_apply, HahnSeries.coeff_add, (hreg i j).coeff_neg_one, zero_add,
    Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, coeff_neg_one_t_mul, HahnSeries.coeff_sub]
  rfl

/-- **The contribution of the other reading has no `T⁻¹` term.** -/
theorem coeff_neg_one_edgeSum_reg {B1 Bk Bs : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (h1 : RegMat ι B1) (hk : RegMat ι Bk) (hcol : ∀ j, IsReg (ι (Bs j (Fin.last w))))
    (i j : Fin (w + 1)) : (ι (edgeSum1 B1 Bk Bs i j)).coeff (-1) = 0 := by
  have hMe := regMat_shift (w := w) (K := K) ι
  have hms := regMat_ms ι hcol
  have : RegMat ι (edgeSum1 B1 Bk Bs) := by
    unfold edgeSum1 edgeBlock
    exact (((hk.mul hMe).mul (RegMat.one.sub h1)).add (hms.mul h1)).sub (hk.mul hms)
  exact (this i j).coeff_neg_one

/-- **The pole values of the two mate heads agree in the spanning reading.**  The paired
contributions of the mate and of the source agree; in each board one reading spans, with last column
`T⁻¹ e_0` plus a regular term, and the other has a regular last column; the end heads are regular;
and the two source heads agree in its spanning reading. -/
theorem heads_pole_equal
    {B1a Bka Bsa B1b Bkb Bsb C1a Cka Csa C1b Ckb Csb :
      Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (hcommon : edgeSum1 B1a Bka Bsa + edgeSum1 B1b Bkb Bsb =
      edgeSum1 C1a Cka Csa + edgeSum1 C1b Ckb Csb)
    (hB1a : RegMat ι B1a) (hBka : RegMat ι Bka) (hB1b : RegMat ι B1b) (hBkb : RegMat ι Bkb)
    (hC1a : RegMat ι C1a) (hCka : RegMat ι Cka) (hC1b : RegMat ι C1b) (hCkb : RegMat ι Ckb)
    (hBsa : ∀ j, IsReg (ι (Bsa j (Fin.last w)) -
      if j = 0 then (single (-1 : ℤ) (1 : F) : LaurentSeries F) else 0))
    (hBsb : ∀ j, IsReg (ι (Bsb j (Fin.last w))))
    (hCsa : ∀ j, IsReg (ι (Csa j (Fin.last w)) -
      if j = 0 then (single (-1 : ℤ) (1 : F) : LaurentSeries F) else 0))
    (hCsb : ∀ j, IsReg (ι (Csb j (Fin.last w))))
    (hsrc : C1a = Cka) :
    pv ι B1a = pv ι Bka := by
  ext i j
  have e := congrArg (fun Q => (ι (Q i j)).coeff (-1)) hcommon
  simp only [Matrix.add_apply, map_add, HahnSeries.coeff_add] at e
  rw [coeff_neg_one_edgeSum_span hB1a hBka hBsa, coeff_neg_one_edgeSum_reg hB1b hBkb hBsb,
    coeff_neg_one_edgeSum_span hC1a hCka hCsa, coeff_neg_one_edgeSum_reg hC1b hCkb hCsb, hsrc] at e
  have : pv ι B1a i j - pv ι Bka i j = 0 := by
    simpa using e
  exact sub_eq_zero.mp this

/-! ## Non-vacuity

Over `K = ℚ((T))` with `ι = id` and `w = 1`: all end heads zero, and in each board the spanning
reading has the internal head with corner `T⁻¹`.  Every hypothesis of `heads_pole_equal` holds. -/

example : True := by
  let t : LaurentSeries ℚ := single (-1 : ℤ) (1 : ℚ)
  let Bs : Matrix (Fin 2) (Fin 2) (LaurentSeries ℚ) := Matrix.of ![![0, t], ![0, 0]]
  have h := heads_pole_equal (ι := RingHom.id (LaurentSeries ℚ)) (w := 1)
    (B1a := 0) (Bka := 0) (Bsa := Bs) (B1b := 0) (Bkb := 0) (Bsb := 0)
    (C1a := 0) (Cka := 0) (Csa := Bs) (C1b := 0) (Ckb := 0) (Csb := 0)
    rfl (fun _ _ => IsReg.zero) (fun _ _ => IsReg.zero) (fun _ _ => IsReg.zero)
    (fun _ _ => IsReg.zero) (fun _ _ => IsReg.zero) (fun _ _ => IsReg.zero)
    (fun _ _ => IsReg.zero) (fun _ _ => IsReg.zero)
    (by
      intro j
      fin_cases j
      · simpa [Bs, t] using (IsReg.zero : IsReg (0 : LaurentSeries ℚ))
      · simpa [Bs] using (IsReg.zero : IsReg (0 : LaurentSeries ℚ)))
    (fun j => by simpa using (IsReg.zero : IsReg (0 : LaurentSeries ℚ)))
    (by
      intro j
      fin_cases j
      · simpa [Bs, t] using (IsReg.zero : IsReg (0 : LaurentSeries ℚ))
      · simpa [Bs] using (IsReg.zero : IsReg (0 : LaurentSeries ℚ)))
    (fun j => by simpa using (IsReg.zero : IsReg (0 : LaurentSeries ℚ)))
    rfl
  trivial

end SkewRestorationClock.Operators
