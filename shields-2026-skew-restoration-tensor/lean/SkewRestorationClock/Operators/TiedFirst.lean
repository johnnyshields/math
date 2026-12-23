/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/TiedFirst.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.SourceBlock

/-!
# The first row of a window block has at most a simple pole

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "Use the pole of the shorter whole at `h_d` on the leading interval."
The denominator of a window block is linear in the top letter of the window.

A padded inverse `L` of `M_𝓗` on a window `[0, w]` is the inverse of a selected square over `Λ`.
The
top letter `h_w` occurs in at most one entry of the square, at row `w` and column `0`, so the
determinant is `α h_w + β` with `α`, `β` free of `h_w` (`window_det_linear`).  The numerator of an
entry of the first row (column `0` of the square deleted) is free of `h_w`
(`adjugate_col_mem`).  Under the expansion `ι` at the pole coordinate of `h_w`, the quotient of a
constant by `a T + δ` is a power series in `T` plus a simple pole (`simplePole_div_linear`), so the
first row of `L` has at most a simple pole at every pole coordinate (`window_first_row_simplePole`).
The first row of the sum of the two principal `𝒦`-blocks of a source head is then a simple pole
(`first_row_sum_simplePole`): `kOp B U U'` has first row `(B_{0,·}) M_{1/U'}`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix HahnSeries MvPolynomial

/-- A Laurent series in `T` with at most a simple pole at `T = 0`. -/
def PoleLeOne (f : LaurentSeries KK) : Prop :=
  Regular (HahnSeries.single (1 : ℤ) (1 : KK) * f)

theorem regular_T : Regular (HahnSeries.single (1 : ℤ) (1 : KK)) :=
  ⟨PowerSeries.X, HahnSeries.ofPowerSeries_X⟩

theorem simplePole_of_regular {f : LaurentSeries KK} (hf : Regular f) : PoleLeOne f :=
  Regular.mul regular_T hf

theorem simplePole_zero : PoleLeOne (0 : LaurentSeries KK) := by
  unfold PoleLeOne; rw [mul_zero]; exact zero_mem _

theorem PoleLeOne.add {f g : LaurentSeries KK} (hf : PoleLeOne f) (hg : PoleLeOne g) :
    PoleLeOne (f + g) := by
  unfold PoleLeOne; rw [mul_add]; exact Regular.add hf hg

theorem PoleLeOne.mul_regular {f g : LaurentSeries KK} (hf : PoleLeOne f) (hg : Regular g) :
    PoleLeOne (f * g) := by
  unfold PoleLeOne; rw [← mul_assoc]; exact Regular.mul hf hg

theorem PoleLeOne.sum {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries KK)
    (h : ∀ i ∈ s, PoleLeOne (f i)) : PoleLeOne (∑ i ∈ s, f i) := by
  unfold PoleLeOne; rw [Finset.mul_sum]; exact sum_mem h

theorem single_neg_mul_single :
    HahnSeries.single (-1 : ℤ) (1 : KK) * HahnSeries.single (1 : ℤ) (1 : KK) = 1 := by
  rw [HahnSeries.single_mul_single]; simp

/-- A simple pole is a power series plus a constant multiple of `T⁻¹`. -/
theorem simplePole_iff {f : LaurentSeries KK} : PoleLeOne f ↔
    ∃ (φ : PowerSeries KK) (k : KK), f = ofPowerSeries ℤ KK φ +
      HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (PowerSeries.C k) := by
  have hTT : ∀ g : LaurentSeries KK, HahnSeries.single (1 : ℤ) (1 : KK) *
      (HahnSeries.single (-1 : ℤ) (1 : KK) * g) = g := by
    intro g
    rw [← mul_assoc, mul_comm (HahnSeries.single (1 : ℤ) (1 : KK)), single_neg_mul_single, one_mul]
  constructor
  · rintro ⟨ψ, hψ⟩
    generalize hk : PowerSeries.constantCoeff ψ = k
    have hdvd : (PowerSeries.X : PowerSeries KK) ∣ ψ - PowerSeries.C k := by
      rw [PowerSeries.X_dvd_iff]; simp [hk]
    obtain ⟨φ, hφ⟩ := hdvd
    have hψ' : ψ = PowerSeries.X * φ + PowerSeries.C k := by
      rw [← hφ]; ring
    refine ⟨φ, k, ?_⟩
    have h1 : f = HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK ψ := by
      rw [hψ, ← mul_assoc, single_neg_mul_single, one_mul]
    rw [h1, hψ', map_add, map_mul, HahnSeries.ofPowerSeries_X, mul_add, ← mul_assoc,
      single_neg_mul_single, one_mul]
  · rintro ⟨φ, k, rfl⟩
    refine ⟨PowerSeries.X * φ + PowerSeries.C k, ?_⟩
    rw [mul_add, hTT, map_add, map_mul, HahnSeries.ofPowerSeries_X]

/-- A Laurent series `q` with `q (a T + d) = n` and `a T + d ≠ 0` is a power series plus a simple
pole. -/
theorem simplePole_of_mul_linear (n a d : KK) (q : LaurentSeries KK)
    (h : (HahnSeries.C a : LaurentSeries KK) * HahnSeries.single (1 : ℤ) (1 : KK) +
      HahnSeries.C d ≠ 0)
    (hq : q * (HahnSeries.C a * HahnSeries.single (1 : ℤ) (1 : KK) + HahnSeries.C d) =
      HahnSeries.C n) : PoleLeOne q := by
  by_cases hd : d = 0
  · subst hd
    have ha : a ≠ 0 := by
      rintro rfl
      apply h
      simp
    have e1 : (HahnSeries.C a : LaurentSeries KK) * HahnSeries.C a⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ ha, map_one]
    have e2 : (HahnSeries.C n : LaurentSeries KK) * HahnSeries.C a⁻¹ = HahnSeries.C (n / a) := by
      rw [← map_mul, div_eq_mul_inv]
    have hq' : q * (HahnSeries.C a * HahnSeries.single (1 : ℤ) (1 : KK)) = HahnSeries.C n := by
      simpa using hq
    refine ⟨PowerSeries.C (n / a), ?_⟩
    rw [ofPowerSeries_C]
    linear_combination (-(HahnSeries.C a⁻¹ : LaurentSeries KK)) * hq' +
      (HahnSeries.single (1 : ℤ) (1 : KK) * q) * e1 - e2
  · have hQ :
        PowerSeries.constantCoeff (PowerSeries.C d + PowerSeries.C a * PowerSeries.X) ≠ 0 := by
      simp [hd]
    apply simplePole_of_regular
    have hQe : ofPowerSeries ℤ KK (PowerSeries.C d + PowerSeries.C a * PowerSeries.X) =
        HahnSeries.C a * HahnSeries.single (1 : ℤ) (1 : KK) + HahnSeries.C d := by
      rw [map_add, map_mul, ofPowerSeries_C, ofPowerSeries_C, HahnSeries.ofPowerSeries_X]; ring
    have hinv : ofPowerSeries ℤ KK (PowerSeries.C d + PowerSeries.C a * PowerSeries.X) *
        ofPowerSeries ℤ KK (PowerSeries.C d + PowerSeries.C a * PowerSeries.X)⁻¹ = 1 := by
      rw [← map_mul, PowerSeries.mul_inv_cancel _ hQ, map_one]
    refine ⟨PowerSeries.C n * (PowerSeries.C d + PowerSeries.C a * PowerSeries.X)⁻¹, ?_⟩
    rw [map_mul, ofPowerSeries_C]
    rw [← hQe] at hq
    linear_combination
      (-(ofPowerSeries ℤ KK (PowerSeries.C d + PowerSeries.C a * PowerSeries.X)⁻¹)) * hq +
        q * hinv

section Algebra

/-- Membership in the subalgebra free of the letter `b`. -/
theorem mem_supp_ne_iff (b : ℕ+) (p : Lambda) :
    p ∈ MvPolynomial.supported ℚ {k : ℕ+ | k ≠ b} ↔ b ∉ p.vars := by
  rw [MvPolynomial.mem_supported]
  constructor
  · intro h hb; exact h (Finset.mem_coe.mpr hb) rfl
  · intro h k hk hkb
    exact h (by rw [← hkb]; exact Finset.mem_coe.mp hk)

/-- The determinant of a matrix whose entries other than one lie in `S` is an affine function of
that entry, with coefficients in `S`. -/
theorem det_split_entry {n : Type*} [Fintype n] [DecidableEq n] (S : Subalgebra ℚ Lambda)
    (A : Matrix n n Lambda) (r z : n) (h : ∀ i j, (i ≠ r ∨ j ≠ z) → A i j ∈ S) :
    ∃ α β : Lambda, α ∈ S ∧ β ∈ S ∧ A.det = A r z * α + β := by
  set u : n → Lambda := Function.update (A r) z 0 with hu
  have hrow : A r = u + A r z • Pi.single z 1 := by
    funext j
    by_cases hj : j = z
    · subst hj; simp [u]
    · simp [u, hj]
  refine ⟨(A.updateRow r (Pi.single z 1)).det, (A.updateRow r u).det, ?_, ?_, ?_⟩
  · refine det_mem_subalgebra' S _ fun i j => ?_
    by_cases hi : i = r
    · subst hi
      simp only [updateRow_self, Pi.single_apply]
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    · rw [updateRow_ne hi]; exact h i j (Or.inl hi)
  · refine det_mem_subalgebra' S _ fun i j => ?_
    by_cases hi : i = r
    · subst hi
      simp only [updateRow_self, u]
      by_cases hj : j = z
      · subst hj; simp only [Function.update_self]; exact S.zero_mem
      · rw [Function.update_of_ne hj]; exact h _ _ (Or.inr hj)
    · rw [updateRow_ne hi]; exact h i j (Or.inl hi)
  · have h1 : A.det = (A.updateRow r (u + A r z • Pi.single z 1)).det := by
      rw [← hrow, Matrix.updateRow_eq_self]
    rw [h1, det_updateRow_add, det_updateRow_smul]
    ring

/-- The adjugate entries in the row `z` do not involve the entries of the column `z`. -/
theorem adjugate_col_mem {n : Type*} [Fintype n] [DecidableEq n] (S : Subalgebra ℚ Lambda)
    (A : Matrix n n Lambda) (z : n) (h : ∀ k l, l ≠ z → A k l ∈ S) (j : n) :
    A.adjugate z j ∈ S := by
  have h1 : A.adjugate z j = (Aᵀ).adjugate j z := by
    rw [← Matrix.adjugate_transpose]; rfl
  rw [h1, Matrix.adjugate_apply, Matrix.updateRow_transpose, Matrix.det_transpose]
  refine det_mem_subalgebra' S _ fun k l => ?_
  by_cases hl : l = z
  · subst hl
    simp only [updateCol_self, Pi.single_apply]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  · rw [updateCol_ne hl]; exact h k l hl

/-- **The determinant of a window square is linear in the top letter.** -/
theorem window_det_linear {w : ℕ} (hw : 0 < w) {C I : Finset (Fin (w + 1))} (e : C ≃ I) :
    ∃ α β : Lambda, (⟨w, hw⟩ : ℕ+) ∉ α.vars ∧ (⟨w, hw⟩ : ℕ+) ∉ β.vars ∧
      (Matrix.of fun c₁ c₂ : C =>
        hh (((e c₁ : Fin (w + 1)) : ℕ) - ((c₂ : Fin (w + 1)) : ℕ) : ℤ)).det =
      α * MvPolynomial.X ⟨w, hw⟩ + β := by
  classical
  set A : Matrix C C Lambda := Matrix.of fun c₁ c₂ : C =>
    hh (((e c₁ : Fin (w + 1)) : ℕ) - ((c₂ : Fin (w + 1)) : ℕ) : ℤ) with hAdef
  set S : Subalgebra ℚ Lambda := MvPolynomial.supported ℚ {k : ℕ+ | k ≠ ⟨w, hw⟩} with hS
  have hent : ∀ c₁ c₂ : C, ¬ (((e c₁ : Fin (w + 1)) : ℕ) = w ∧ ((c₂ : Fin (w + 1)) : ℕ) = 0) →
      A c₁ c₂ ∈ S := by
    intro c₁ c₂ hne
    refine hh_mem_supported _ _ ?_
    have h1 : ((e c₁ : Fin (w + 1)) : ℕ) ≤ w := Nat.lt_succ_iff.mp (e c₁ : Fin (w + 1)).2
    simp only [PNat.mk_coe]
    intro heq
    apply hne
    omega
  by_cases hex : ∃ r z : C, ((e r : Fin (w + 1)) : ℕ) = w ∧ ((z : Fin (w + 1)) : ℕ) = 0
  · obtain ⟨r, z, hr, hz⟩ := hex
    obtain ⟨α, β, hα, hβ, hdet⟩ := det_split_entry S A r z (fun i j hij => by
      refine hent i j ?_
      rintro ⟨h1, h2⟩
      rcases hij with h | h
      · apply h
        exact e.injective (Subtype.ext (Fin.ext (h1.trans hr.symm)))
      · apply h
        exact Subtype.ext (Fin.ext (h2.trans hz.symm)))
    refine ⟨α, β, (mem_supp_ne_iff _ _).mp hα, (mem_supp_ne_iff _ _).mp hβ, ?_⟩
    rw [hdet]
    have : A r z = MvPolynomial.X ⟨w, hw⟩ := by
      simp only [hAdef, Matrix.of_apply]
      rw [hr, hz]
      have := hh_pnat (⟨w, hw⟩ : ℕ+)
      simpa using this
    rw [this]; ring
  · refine ⟨0, A.det, by rw [MvPolynomial.vars_0]; exact Finset.notMem_empty _,
      (mem_supp_ne_iff _ _).mp
        (det_mem_subalgebra' S A fun i j => hent i j fun h => hex ⟨i, j, h⟩), by simp⟩

end Algebra

section Inverse

variable {F : Type*} [Field F] [Algebra Lambda F] [IsFractionRing Lambda F]

omit [IsFractionRing Lambda F] in
theorem inv_map_entry {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n Lambda) (i j : n) :
    (A.map (algebraMap Lambda F))⁻¹ i j =
      algebraMap Lambda F (A.adjugate i j) / algebraMap Lambda F A.det := by
  have hd : (A.map (algebraMap Lambda F)).det = algebraMap Lambda F A.det := by
    have := RingHom.map_det (algebraMap Lambda F) A
    rw [RingHom.mapMatrix_apply] at this
    exact this.symm
  have hadj : (A.map (algebraMap Lambda F)).adjugate = (A.adjugate).map (algebraMap Lambda F) := by
    have := RingHom.map_adjugate (algebraMap Lambda F) A
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at this
    exact this.symm
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, hd, hadj,
    Matrix.map_apply, div_eq_inv_mul]

/-- **An entry of the inverse of a square with linear determinant and free numerator has at most a
simple pole.** -/
theorem inverse_entry_simplePole {n : Type*} [Fintype n] [DecidableEq n]
    (ι : F →+* LaurentSeries KK) (b : ℕ+) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda F p) = expandHom b c p)
    (A : Matrix n n Lambda) (hdet : A.det ≠ 0) (α β : Lambda) (hα : b ∉ α.vars) (hβ : b ∉ β.vars)
    (hdl : A.det = α * MvPolynomial.X b + β) (i j : n) (hadj : b ∉ (A.adjugate i j).vars) :
    PoleLeOne (ι ((A.map (algebraMap Lambda F))⁻¹ i j)) := by
  have hne : expandHom b c A.det ≠ 0 := (map_ne_zero_iff _ (expandHom_injective b c)).mpr hdet
  have hD : expandHom b c A.det = HahnSeries.C (toLexHom (letterHom α)) *
      HahnSeries.single (1 : ℤ) (1 : KK) +
      HahnSeries.C (toLexHom (letterHom β) - toLexHom (letterHom α) * c) := by
    rw [hdl, map_add, map_mul, expandHom_free b c α hα, expandHom_free b c β hβ,
      expandHom_X_self, map_sub, map_mul]
    ring
  have hdet' : algebraMap Lambda F A.det ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda F)).mpr hdet
  rw [hD] at hne
  refine simplePole_of_mul_linear (toLexHom (letterHom (A.adjugate i j))) _ _ _ hne ?_
  have h1 : ι (algebraMap Lambda F A.det) = HahnSeries.C (toLexHom (letterHom α)) *
      HahnSeries.single (1 : ℤ) (1 : KK) +
      HahnSeries.C (toLexHom (letterHom β) - toLexHom (letterHom α) * c) := by
    rw [hι, hD]
  rw [← h1, inv_map_entry, ← map_mul, div_mul_cancel₀ _ hdet', hι, expandHom_free b c _ hadj]

end Inverse

/-- **The first row of a window block has at most a simple pole at the pole of the top letter.**  A
padded inverse `L` of `M_𝓗` on the window `[0, w]`, for any selection, has `ι (L 0 j)` a power
series in `T` plus a constant multiple of `T⁻¹`, for every expansion `ι` at the pole coordinate of
`h_w`. -/
theorem window_first_row_simplePole {w : ℕ} (hw : 0 < w) (ι : LambdaField →+* LaurentSeries KK)
    (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨w, hw⟩ c p)
    {L : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {C I : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) L C I) (j : Fin (w + 1)) :
    PoleLeOne (ι (L 0 j)) := by
  classical
  by_cases h0 : (0 : Fin (w + 1)) ∈ C
  swap
  · exact simplePole_of_regular (paddedInv_regular_window hw ι c hι hL h0 0 j)
  by_cases hj : j ∈ I
  swap
  · rw [hL.col_eq_zero 0 j hj, map_zero]; exact simplePole_zero
  have hcard : Fintype.card C = Fintype.card I := by
    simpa using Ribbon.padded_card_eq hL
  let e : C ≃ I := Fintype.equivOfCardEq hcard
  have hdet := det_square_ne_zero hL e
  have hLe : L = paddedInv (mulMat w jtSeries) e := hL.eq_paddedInv _ e hdet
  let A : Matrix C C Lambda := Matrix.of fun c₁ c₂ =>
    hh (((e c₁ : Fin (w + 1)) : ℕ) - (c₂ : Fin (w + 1)) : ℤ)
  have hA : squareOf (mulMat w jtSeries) e = A.map (algebraMap Lambda LambdaField) := by
    ext c₁ c₂
    simp only [squareOf, Matrix.of_apply, Matrix.map_apply, A]
    exact mulMat_jtSeries_apply _ _
  have hAdet : A.det ≠ 0 := by
    intro h0'
    apply hdet
    rw [hA]
    have := RingHom.map_det (algebraMap Lambda LambdaField) A
    rw [RingHom.mapMatrix_apply] at this
    rw [← this, h0', map_zero]
  obtain ⟨α, β, hα, hβ, hdl⟩ := window_det_linear hw e
  have hfree : ∀ k l : C, l ≠ ⟨0, h0⟩ → A k l ∈ MvPolynomial.supported ℚ
      {k : ℕ+ | k ≠ (⟨w, hw⟩ : ℕ+)} := by
    intro k l hl
    refine hh_mem_supported _ _ ?_
    have h1 : 1 ≤ ((l : Fin (w + 1)) : ℕ) := by
      rcases Nat.eq_zero_or_pos ((l : Fin (w + 1)) : ℕ) with h | h
      · exact absurd (Subtype.ext (Fin.ext h)) hl
      · exact h
    have h2 : ((e k : Fin (w + 1)) : ℕ) ≤ w := Nat.lt_succ_iff.mp (e k : Fin (w + 1)).2
    simp only [PNat.mk_coe]
    omega
  have hadj := (mem_supp_ne_iff _ _).mp (adjugate_col_mem _ A ⟨0, h0⟩ hfree (e.symm ⟨j, hj⟩))
  rw [hLe]
  unfold paddedInv
  simp only [Matrix.of_apply]
  rw [dif_pos h0, dif_pos hj, hA]
  exact inverse_entry_simplePole (F := LambdaField) ι ⟨w, hw⟩ c hι A hAdet α β hα hβ hdl _ _ hadj

/-- The first row of `kOp B U U'` for a block `B` whose first row has at most a simple pole. -/
theorem kOp_first_row_simplePole {w : ℕ} (ι : LambdaField →+* LaurentSeries KK)
    (B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (U U' : PowerSeries LambdaField)
    (hU : PowerSeries.constantCoeff U = 1)
    (hU' : ∀ n ≤ w, Regular (ι (PowerSeries.coeff n U'⁻¹)))
    (hB : ∀ j, PoleLeOne (ι (B 0 j))) (j : Fin (w + 1)) :
    PoleLeOne (ι (kOp B U U' 0 j)) := by
  have h1 : ∀ k : Fin (w + 1), mulMat w U⁻¹ 0 k = if k = 0 then 1 else 0 := by
    intro k
    rw [mulMat_apply]
    by_cases hk : k = 0
    · subst hk
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, hU]
    · have : ¬ ((k : ℕ) ≤ ((0 : Fin (w + 1)) : ℕ)) := by
        intro hh
        exact hk (Fin.ext (by simp at hh ⊢; omega))
      rw [if_neg this, if_neg hk]
  have h2 : kOp B U U' 0 j = ∑ l, B 0 l * mulMat w U'⁻¹ l j := by
    unfold kOp
    simp only [Matrix.mul_apply, h1]
    simp
  rw [h2, map_sum]
  refine PoleLeOne.sum _ _ fun l _ => ?_
  rw [map_mul]
  exact PoleLeOne.mul_regular (hB l) (regular_mulMat_entries ι _ hU' l j)

/-- **The first row of the sum of the two principal `𝒦`-blocks of a source head has at most a simple
pole at every pole coordinate of the top letter of the window.** -/
theorem first_row_sum_simplePole {m w a : ℕ} (hw0 : 0 < w) (hwa : a + (w + 1) ≤ m + 1)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I C' I' : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hL' : IsPaddedInverse (mulMat m jtSeries) (antiT L) C' I')
    (h0 : (0 : Fin (m + 1)) ∉ C) (h0' : (0 : Fin (m + 1)) ∉ C')
    (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) (hc0 : IsCut L (w + 1))
    (hc1' : IsCut (antiT L) a) (hc2' : IsCut (antiT L) (a + (w + 1)))
    (hc0' : IsCut (antiT L) (w + 1))
    (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨w, hw0⟩ c p)
    (j : Fin (w + 1)) :
    ∃ (φ : PowerSeries KK) (k : KK),
      ι ((kOp (blk L a a (w + 1)) (unitU m L jtSeries) (unitU m (antiT L) jtSeries) +
        kOp (blk (antiT L) a a (w + 1)) (unitU m (antiT L) jtSeries) (unitU m L jtSeries)) 0 j) =
        ofPowerSeries ℤ KK φ + HahnSeries.single (-1 : ℤ) (1 : KK) *
          ofPowerSeries ℤ KK (PowerSeries.C k) := by
  have hwm : w + 1 ≤ m + 1 := by omega
  obtain ⟨hU, -⟩ := initial_regular hw0 hwm hL h0 hc0 ι c hι
  obtain ⟨hU', -⟩ := initial_regular hw0 hwm hL' h0' hc0' ι c hι
  have hUc : PowerSeries.constantCoeff (unitU m L jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)
  have hUc' : PowerSeries.constantCoeff (unitU m (antiT L) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')
  have hUi := regular_inv_coeff_le ι _ hUc w hU
  have hUi' := regular_inv_coeff_le ι _ hUc' w hU'
  have hB := isPaddedInverse_blk hL hwa hc1 hc2
  have hB' := isPaddedInverse_blk hL' (a := a) (w := w) hwa hc1' hc2'
  refine simplePole_iff.mp ?_
  rw [Matrix.add_apply, map_add]
  exact PoleLeOne.add
    (kOp_first_row_simplePole ι _ _ _ hUc hUi'
      (fun j' => window_first_row_simplePole hw0 ι c hι hB j') j)
    (kOp_first_row_simplePole ι _ _ _ hUc' hUi
      (fun j' => window_first_row_simplePole hw0 ι c hι hB' j') j)

end SkewRestorationClock.Operators
