/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SameChildAlignedAuxiliary
import SkewRestorationBash.ResidueProbePrefix
import SkewRestorationBash.SameChildReferenceAction

/-!
# Coarse samples of the actual aligned auxiliary

The complete finite reference solve uses only physical row-probe samples.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewCornerDescent.Matrix

-- Generic matrix derivatives use the algebra-induced scalar action.
noncomputable local instance (priority := 1100) auxiliaryIntModule
    {K : Type*} [CommRing K] [Algebra ℤ K] : Module ℤ K := Algebra.toModule

private noncomputable def auxiliaryIntegerDeriv (S : ℕ+)
    (δ : Derivation ℚ (OtherField S) (OtherField S)) :
    Derivation ℤ (OtherField S) (OtherField S) := by
  let f := δ.toLinearMap.toAddMonoidHom
  exact
    { toFun := f
      map_add' := f.map_add
      map_smul' := by
        intro q x
        rw [RingHom.id_apply]
        have hs := int_smul_eq_zsmul ((inferInstance : Algebra ℤ (OtherField S)).toModule) q x
        have ht := int_smul_eq_zsmul (auxiliaryIntModule (K := OtherField S)) q (f x)
        exact (congrArg f hs).trans ((map_zsmul f q x).trans ht.symm)
      map_one_eq_zero' := δ.map_one_eq_zero'
      leibniz' := δ.leibniz' }

/-- The actual prolonged auxiliary row probe reads the original substituted
coarse image at every shorter probe's terminal, with the same monic
normalization. The shorter proper support is the literal one, not a
restriction at a nonphysical cut. -/
theorem auxiliary_long_probe_fixed_coarse_sample
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {ω : MarkedInner} (hω : ω.IsLegal) (ha : ω.case = .a) (hw : ω.widthZ ≤ 1) (hp : 2 ≤ ω.period)
    {η : CornerGluing.MarkedInner} (hη : η.IsLegal) (hhigh : η.period ≤ (c.top : ℤ))
    {M n r d : ℕ} (m : ℕ+) (hmM : (m : ℕ) < M)
    (P : CornerGluing.Profile n) (Q : CornerGluing.Profile r)
    (hP : ∃ u, P.cells = translate u (nativeRowProbe ω m))
    (hQ : ∃ u, Q.cells = translate u (nativeRowProbe ω M))
    (hSchur : P.schur = η.rowSchur hη m)
    (hTop : (P.topVar : ℤ) = (m : ℤ) * η.period + η.width)
    (R C : Fin (n + 1) ↪ Fin (d + 1)) (R' C' : Fin (r + 1) ↪ Fin (d + 1))
    (hR : ∀ i, ((R i).val : ℤ) = P.xi i) (hC : ∀ i, ((C i).val : ℤ) = P.zeta i)
    (hR' : ∀ i, ((R' i).val : ℤ) = Q.xi i) (hC' : ∀ i, ((C' i).val : ℤ) = Q.zeta i)
    (B : Matrix (Fin n) (Fin n) (OtherField c.top))
    (B' : Matrix (Fin r) (Fin r) (OtherField c.top))
    (δ : Derivation ℚ (OtherField c.top) (OtherField c.top))
    (hfix : δ (c.residueMap (η.modifiedGenerator hη m)) = 0)
    (hlead : δ (c.residueMap (MvPolynomial.pderiv P.topVar (η.modifiedGenerator hη m))) = 0) :
    let H := residuePhysicalRawMatrix c (d + 1)
    let rows := (Fin.succEmb n).trans R
    let cols := Fin.castSuccEmb.trans C
    let rows' := (Fin.succEmb r).trans R'
    let cols' := Fin.castSuccEmb.trans C'
    H.submatrix rows cols * B = 1 →
    B * H.submatrix rows cols = 1 →
    H.submatrix rows' cols' * B' = 1 →
    let g' := creationColumn (embeddedNegativeInverse rows' cols' B') H (Pi.single 0 1)
    δ (Shields.convCoeff (residuePhysicalLetters c) (columnCoefficients g') (R 0).val) = 0 := by
  dsimp only
  intro hAB hBA hAB'
  have hreg : c.residueMap (MvPolynomial.pderiv P.topVar P.schur) ≠ 0 := by
    rw [hSchur]
    exact residue_native_row_probe_cofactor_regular c hη hhigh m P.topVar hTop
  have hShort : Shields.convCoeff (residuePhysicalLetters c)
      (columnCoefficients (residueProbeCreation c P hreg)) (P.topVar : ℕ) =
      c.residueMap (η.modifiedGenerator hη m) /
        c.residueMap (MvPolynomial.pderiv P.topVar (η.modifiedGenerator hη m)) :=
    residue_native_row_probe_original_coarse c hη hhigh m P hSchur hTop
  have hRatio := (residue_probe_creation_monic c P hreg).symm.trans hShort
  rw [residue_long_probe_at_short_top hω ha hw hp c m.pos hmM P Q hP hQ R C R' C'
      hR hC hR' hC' B B' hreg hAB hBA hAB', hRatio]
  exact residue_monic_row_quotient_fixed c hη m P.topVar δ hfix hlead

/-- Each entry in the auxiliary's exact finite grid solve is an actual
convolution sample or a structural zero. Constancy of those samples makes
the full quotient fixed, and hence gives the genuine ambient reference
test, not just an equality on a chosen truncated inverse. -/
theorem auxiliary_reference_action_of_fixed_samples
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {ω : MarkedInner} (hω : ω.IsLegal) (ha : ω.case = .a) (hw : ω.widthZ ≤ 1) (hp : 2 ≤ ω.period)
    {m n r d : ℕ} (hm : 0 < m) (hd : (d : ℤ) = (m : ℤ) * ω.period + ω.widthZ)
    (P : CornerGluing.Profile n) (Q : CornerGluing.Profile r)
    (hP : NativeForwardWordReceipt ω P.cells m ω.widthZ 0)
    (hQ : ∃ u, Q.cells = translate u (nativeRowProbe ω m))
    (rows cols : Fin n ↪ Fin (d + 1)) (rows₀ cols₀ : Fin r ↪ Fin (d + 1))
    (hrows : ∀ i, ((rows i).val : ℤ) = P.xi i.succ)
    (hcols : ∀ i, ((cols i).val : ℤ) = P.zeta i.castSucc)
    (hrows₀ : ∀ i, ((rows₀ i).val : ℤ) = Q.xi i.succ)
    (hcols₀ : ∀ i, ((cols₀ i).val : ℤ) = Q.zeta i.castSucc)
    (hzero : 0 ∉ Set.range cols) (hzero₀ : 0 ∉ Set.range cols₀)
    (B : Matrix (Fin n) (Fin n) (OtherField c.top))
    (B₀ : Matrix (Fin r) (Fin r) (OtherField c.top))
    (δ : Derivation ℚ (OtherField c.top) (OtherField c.top)) :
    let grid := nativeProfileGrid cols ω.period.toNat
    let raw := residuePhysicalLetters c
    let H := residuePhysicalRawMatrix c (d + 1)
    let g := creationColumn (embeddedNegativeInverse rows cols B) H (Pi.single 0 1)
    let g₀ := creationColumn (embeddedNegativeInverse rows₀ cols₀ B₀) H (Pi.single 0 1)
    let gamma := columnCoefficients g₀
    H.submatrix rows cols * B = 1 → B * H.submatrix rows cols = 1 →
    H.submatrix rows₀ cols₀ * B₀ = 1 → B₀ * H.submatrix rows₀ cols₀ = 1 →
    (∀ k : ℕ, (∃ i, k = (rows i).val) ∨
        (∃ i j, (grid j).val ≤ (rows i).val ∧ k = (rows i).val - (grid j).val) →
      δ (Shields.convCoeff raw gamma k) = 0) →
    let N := embeddedNegativeInverse rows cols B
    let N₀ := embeddedNegativeInverse rows₀ cols₀ B₀
    let v : Fin (d + 1) → OtherField c.top := fun k => δ (raw k.val)
    normalizedInverse (physicalCapGauge H rows cols B hzero) N *ᵥ v =
      normalizedInverse (physicalCapGauge H rows₀ cols₀ B₀ hzero₀) N₀ *ᵥ v := by
  intro grid raw H g g₀ gamma hAB hBA hAB₀ hBA₀ hsample N N₀ v
  have hg0 : gamma 0 = 1 := by
    have hz (i : Fin (d + 1)) : embeddedNegativeInverse rows₀ cols₀ B₀ 0 i = 0 :=
      embedded_entry_zero rows₀ cols₀ B₀ 0 i (Or.inl hzero₀)
    change gamma (0 : Fin (d + 1)).val = 1
    rw [show gamma (0 : Fin (d + 1)).val = g₀ 0 from by
      simp only [gamma, columnCoefficients, dite_eq_left (0 : Fin (d + 1)).isLt]]
    simp only [g₀, creationColumn, Pi.add_apply, Matrix.mulVec, dotProduct, hz, zero_mul,
      Finset.sum_const_zero, add_zero, Pi.single_eq_same]
  have hfactor := original_native_profile_factorization hω ha hw hp hm hd P Q hP hQ
    raw rows cols rows₀ cols₀ hrows hcols hrows₀ hcols₀ B B₀ hAB hAB₀ hBA₀
  have hPart := original_native_probe_flag_partition hω ha hw hp hm P Q hP hQ
  have hpCast : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hω.period_pos.le
  have hsupp (k : Fin (d + 1)) (hk : k ∉ Set.range cols)
      (j : {i : Fin n // ω.period.toNat ∣ (cols i).val}) :
      Shields.toeplitzLower gamma (d + 1) k (grid j) = 0 := by
    rw [Shields.toeplitzLower_apply]
    by_cases hle : (grid j).val ≤ k.val
    · rw [ite_eq_left hle]
      let e : Fin (d + 1) := ⟨k.val - (grid j).val, (Nat.sub_le _ _).trans_lt k.isLt⟩
      have he0 : e ≠ 0 := by
        intro he
        have hv : e.val = 0 := congrArg Fin.val he
        apply hk
        have he' : (grid j).val = k.val := by change k.val - (grid j).val = 0 at hv; omega
        exact ⟨j.val, Fin.ext he'⟩
      have he : e ∉ Set.range cols₀ := by
        rintro ⟨i, hi⟩
        obtain ⟨q, hq⟩ := j.property
        have hj : ((grid j).val : ℤ) = (q : ℤ) * ω.period := by
          change ((cols j.val).val : ℤ) = _
          rw [hq, Nat.cast_mul, hpCast, mul_comm]
        have he' : (e.val : ℤ) = ((k.val : ℤ) - (grid j).val) := Nat.cast_sub hle
        have hk' : (k.val : ℤ) = Q.zeta i.castSucc + (q : ℤ) * ω.period := by
          have hi' : ((cols₀ i).val : ℤ) = e.val := by rw [hi]
          rw [hcols₀ i] at hi'
          omega
        have hb : (k.val : ℤ) ≤ (m : ℤ) * ω.period + ω.widthZ := by
          rw [← hd]
          exact_mod_cast Nat.lt_succ_iff.mp k.isLt
        have hb' : Q.zeta i.castSucc + (q : ℤ) * ω.period ≤
            (m : ℤ) * ω.period + ω.widthZ := hk' ▸ hb
        have hmem := hPart.2.2.2.2 _ ⟨i, rfl⟩ (q : ℤ) (by positivity) hb'
        rw [← hk'] at hmem
        have hmem' : (k.val : ℤ) ∈ Set.range (fun l : Fin n => P.zeta l.castSucc) := by
          rw [hPart.2.1]
          exact Or.inl hmem
        obtain ⟨l, hl⟩ := hmem'
        have hEq : ((cols l).val : ℤ) = k.val := (hcols l).trans hl
        exact hk ⟨l, Fin.ext (by exact_mod_cast hEq)⟩
      change gamma e.val = 0
      have hz (i : Fin (d + 1)) : embeddedNegativeInverse rows₀ cols₀ B₀ e i = 0 :=
        embedded_entry_zero rows₀ cols₀ B₀ e i (Or.inl he)
      rw [show gamma e.val = g₀ e from by simp only [gamma, columnCoefficients, dite_eq_left e.isLt]]
      simp only [g₀, creationColumn, Pi.add_apply, Matrix.mulVec, dotProduct, hz, zero_mul,
        Finset.sum_const_zero, add_zero, Pi.single_eq_of_ne he0]
    · rw [ite_eq_right hle]
  let D := auxiliaryIntegerDeriv c.top δ
  have hfixed : ∀ j, δ (g (grid j)) = 0 := by
    change ∀ j, D ((g ∘ ⇑grid) j) = 0
    apply fixed_actual_coarse_quotient (R := ℤ) D raw gamma rows cols grid B hAB hBA hg0 hsupp
      (g ∘ grid) hfactor
    · intro i j
      rw [coarsePivotMatrix_apply]
      by_cases hj : (grid j).val ≤ (rows i).val
      · rw [ite_eq_left hj]
        exact hsample _ (Or.inr ⟨i, j, hj, rfl⟩)
      · rw [ite_eq_right hj, map_zero]
    · intro i
      change δ (-Shields.convCoeff raw gamma (rows i).val) = 0
      rw [map_neg, hsample _ (Or.inl ⟨i, rfl⟩), neg_zero]
  exact native_profile_reference_action_in_residue c hω ha hw hp hm hd P Q hP hQ
    rows cols rows₀ cols₀ hrows hcols hrows₀ hcols₀ B B₀ δ hAB hBA hAB₀ hBA₀ hfixed

/-- The physical indices sampled by the auxiliary grid system are fixed
probe rows, low indices, or true terminals of strictly shorter probes.
Grid subtraction does not introduce an arbitrary intermediate coordinate. -/
theorem auxiliary_reference_sample_partition
    {ω : MarkedInner} (hω : ω.IsLegal) (ha : ω.case = .a) (hw : ω.widthZ ≤ 1)
    (hp : 2 ≤ ω.period) (hph : ω.HasPhases ω.widthZ 0)
    {m n r d : ℕ} (hm : 0 < m) (hd : (d : ℤ) = (m : ℤ) * ω.period + ω.widthZ)
    (P : CornerGluing.Profile n) (Q : CornerGluing.Profile r)
    (hP : NativeForwardWordReceipt ω P.cells m ω.widthZ 0)
    (hQ : ∃ u, Q.cells = translate u (nativeRowProbe ω m))
    (rows : Fin n ↪ Fin (d + 1)) (rows₀ : Fin r ↪ Fin (d + 1))
    (hrows : ∀ i, ((rows i).val : ℤ) = P.xi i.succ)
    (hrows₀ : ∀ i, ((rows₀ i).val : ℤ) = Q.xi i.succ)
    (i : Fin n) (q : ℕ) (hq : q * ω.period.toNat ≤ (rows i).val) :
    let k := (rows i).val - q * ω.period.toNat
    (∃ j, (rows₀ j).val = k) ∨ k < ω.period.toNat ∨
      ∃ j : ℕ+, (j : ℕ) < m ∧ k = (j : ℕ) * ω.period.toNat + ω.width := by
  intro k
  let p := ω.period.toNat
  let s := (rows i).val
  have hp' : (p : ℤ) = ω.period := Int.toNat_of_nonneg hω.period_pos.le
  have hp₀ : 0 < p := by have := hω.period_pos; omega
  have hd' : d = m * p + ω.width := by
    rw [← hp', MarkedInner.widthZ, ← Nat.cast_mul, ← Nat.cast_add] at hd
    exact_mod_cast hd
  have hRpos : (0 : ℤ) < s := by
    change 0 < ((rows i).val : ℤ)
    rw [hrows]
    exact P.xi_pos _
  have hRP : (s : ℤ) < (span P.cells : ℤ) := by
    change ((rows i).val : ℤ) < (CornerGluing.span P.cells : ℤ)
    rw [hrows, P.span_cells_eq_topVar, P.topVar_coe]
    exact P.xi_strictAnti (Fin.succ_pos i)
  have hs : s < d := by
    have he : (s : ℤ) < d := hRP.trans_le (le_of_eq (hP.1.trans hd.symm))
    exact_mod_cast he
  by_cases hseat : s % p = ω.width
  · right
    by_cases hk : k < p
    · exact Or.inl hk
    right
    have he : q * p + k = s := Nat.add_sub_of_le hq
    have hm₀ : (q * p) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _)
    have hkm : k % p = ω.width := by
      rw [← he, Nat.add_mod, hm₀, zero_add, Nat.mod_mod] at hseat
      exact hseat
    have hj₀ : 0 < k / p := Nat.div_pos (le_of_not_gt hk) hp₀
    let j : ℕ+ := ⟨k / p, hj₀⟩
    have hj : k = (j : ℕ) * p + ω.width := calc
      k = k % p + p * (k / p) := (Nat.mod_add_div _ _).symm
      _ = _ := by
        change k % p + p * (k / p) = (k / p) * p + ω.width
        rw [hkm]
        ac_rfl
    refine ⟨j, ?_, hj⟩
    by_contra! hn
    have hmono := Nat.mul_le_mul_right p hn
    have hle : k ≤ s := Nat.sub_le _ _
    omega
  · left
    have hspan : span (rowCells 0 (m : ℤ)) = m := by
      rw [span_rowCells, sub_zero, Int.toNat_natCast]
    have hQWords : NativeForwardWordReceipt ω Q.cells m ω.widthZ 0 := by
      have hm' : (0 : ℤ) < m := by exact_mod_cast hm
      have hr := native_forward_words_of_chart hω hp hph (isConnectedSkew_rowCells hm') hQ
      simpa only [hspan] using hr
    have hRQ : (s : ℤ) < (span Q.cells : ℤ) := by rw [hQWords.1, ← hP.1]; exact hRP
    have hneedle : (s : ℤ) % ω.period ≠ ω.widthZ := by
      rw [← hp', ← Int.natCast_mod, MarkedInner.widthZ]
      exact_mod_cast hseat
    have hslot : (s : ℤ) % ω.period ∉ holesB ω.case ω.widthZ 0 := by
      simpa only [ha, holesB, Finset.mem_singleton] using hneedle
    have hXp : Xw P.cells s = 1 :=
      ((original_profile_proper_flag_words P hRpos hRP).1).mp ⟨i, (hrows i).symm⟩
    have hXq : Xw Q.cells s = 1 :=
      ((hQWords.2 _ hRpos.le hRQ.le).1 hslot).trans
        (((hP.2 _ hRpos.le hRP.le).1 hslot).symm.trans hXp)
    have hqS : (s : ℤ) ∈ Set.range (fun j : Fin r => Q.xi j.succ) :=
      ((original_profile_proper_flag_words Q hRpos hRQ).1).mpr hXq
    have he : (k : ℤ) = (s : ℤ) - (q : ℤ) * ω.period := by
      change (((s - q * p : ℕ)) : ℤ) = _
      rw [Nat.cast_sub hq, Nat.cast_mul, hp']
    have hshift := (original_native_probe_flag_partition hω ha hw hp hm P Q hP hQ).2.2.2.1
      _ hqS (q : ℤ) (by positivity) (by rw [← he]; positivity)
    rw [← he] at hshift
    obtain ⟨j, hj⟩ := hshift
    exact ⟨j, by exact_mod_cast (hrows₀ j).trans hj⟩

/-- The first genuine square cut of the literal probe makes its low coframe coefficients constant
under a spectator whose raw letters below the cut are constant: the coefficient form of the low
samples. -/
theorem auxiliary_probe_low_coefficients_fixed
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {n M p : ℕ} (r s : Fin n ↪ Fin (M + 1))
    (B : Matrix (Fin n) (Fin n) (OtherField c.top))
    (δ : Derivation ℚ (OtherField c.top) (OtherField c.top))
    (hraw : ∀ k < p, δ (residuePhysicalLetters c k) = 0) :
    let H := residuePhysicalRawMatrix c (M + 1)
    let P := embeddedNegativeInverse r s B
    let g := creationColumn P H (Pi.single 0 1)
    H.submatrix r s * B = 1 → B * H.submatrix r s = 1 →
    HasPhysicalInverseCut P p →
    ∀ i : Fin (M + 1), i.val < p → δ (g i) = 0 := by
  intro H P g hAB hBA hcut i hi
  let D := auxiliaryIntegerDeriv c.top δ
  let T := matrixDerivative D H
  have hT (i j : Fin (M + 1)) (hi : i.val < p) : T i j = 0 := by
    change δ (Shields.toeplitzLower (residuePhysicalLetters c) (M + 1) i j) = 0
    rw [Shields.toeplitzLower_apply]
    split_ifs
    · exact hraw _ ((Nat.sub_le _ _).trans_lt hi)
    · exact map_zero δ
  have hTv (i : Fin (M + 1)) (hi : i.val < p) : (T *ᵥ g) i = 0 := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun j _ => by rw [hT i j hi, zero_mul]
  have hd := creation_column_derivative D P H (Pi.single 0 1)
    (column_derivative_basis D 0) (embedded_negative_inverse_derivative D r s H B hAB hBA)
  have he := congrFun hd i
  change δ (g i) = (P *ᵥ (T *ᵥ g)) i at he
  rw [he, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : j.val < p
  · rw [hTv j h, mul_zero]
  · rw [hcut i j hi (le_of_not_gt h), zero_mul]

/-- The first genuine cut of the literal probe makes all raw convolution
samples below that cut constant under a spectator supported after it. -/
theorem auxiliary_probe_low_samples_fixed
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {n M p : ℕ} (r s : Fin n ↪ Fin (M + 1))
    (B : Matrix (Fin n) (Fin n) (OtherField c.top))
    (δ : Derivation ℚ (OtherField c.top) (OtherField c.top))
    (hraw : ∀ k < p, δ (residuePhysicalLetters c k) = 0) :
    let H := residuePhysicalRawMatrix c (M + 1)
    let P := embeddedNegativeInverse r s B
    let g := creationColumn P H (Pi.single 0 1)
    H.submatrix r s * B = 1 → B * H.submatrix r s = 1 →
    HasPhysicalInverseCut P p →
    ∀ k < p, δ (Shields.convCoeff (residuePhysicalLetters c) (columnCoefficients g) k) = 0 := by
  intro H P g hAB hBA hcut k hk
  let D := auxiliaryIntegerDeriv c.top δ
  let T := matrixDerivative D H
  have hT (i j : Fin (M + 1)) (hi : i.val < p) : T i j = 0 := by
    change δ (Shields.toeplitzLower (residuePhysicalLetters c) (M + 1) i j) = 0
    rw [Shields.toeplitzLower_apply]
    split_ifs
    · exact hraw _ ((Nat.sub_le _ _).trans_lt hi)
    · exact map_zero δ
  have hTv (i : Fin (M + 1)) (hi : i.val < p) : (T *ᵥ g) i = 0 := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun j _ => by rw [hT i j hi, zero_mul]
  have hd := creation_column_derivative D P H (Pi.single 0 1)
    (column_derivative_basis D 0) (embedded_negative_inverse_derivative D r s H B hAB hBA)
  have hg (i : Fin (M + 1)) (hi : i.val < p) : δ (g i) = 0 := by
    have he := congrFun hd i
    change δ (g i) = (P *ᵥ (T *ᵥ g)) i at he
    rw [he, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : j.val < p
    · rw [hTv j h, mul_zero]
    · rw [hcut i j hi (le_of_not_gt h), zero_mul]
  have hγ (i : ℕ) (hi : i < p) : δ (columnCoefficients g i) = 0 := by
    by_cases hb : i < M + 1
    · rw [columnCoefficients, dite_eq_left hb]
      exact hg ⟨i, hb⟩ hi
    · rw [columnCoefficients, dite_eq_right hb, map_zero]
  rw [Shields.convCoeff, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hil : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [δ.leibniz, hraw _ ((Nat.sub_le _ _).trans_lt hk), hγ i (hil.trans_lt hk)]
  simp

/-- The inverse law on a genuine retained probe row gives a structural zero
coefficient, so these samples require no separate coarse-variable check. -/
theorem auxiliary_probe_fixed_row_sample
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {n M : ℕ} (r s : Fin n ↪ Fin (M + 1))
    (B : Matrix (Fin n) (Fin n) (OtherField c.top))
    (δ : Derivation ℚ (OtherField c.top) (OtherField c.top)) :
    let H := residuePhysicalRawMatrix c (M + 1)
    let g := creationColumn (embeddedNegativeInverse r s B) H (Pi.single 0 1)
    H.submatrix r s * B = 1 →
    ∀ i : Fin n,
      δ (Shields.convCoeff (residuePhysicalLetters c) (columnCoefficients g) (r i).val) = 0 := by
  intro H g hAB i
  let raw := residuePhysicalLetters c
  let γ := columnCoefficients g
  have he : Shields.toeplitzLower γ (M + 1) *ᵥ Pi.single 0 1 = g := by
    rw [toeplitz_lower_mulVec_first]
    funext j
    simp only [γ, columnCoefficients, dite_eq_left j.isLt]
  have hz := congrFun (creation_column_on_retained_rows r s H B (Pi.single 0 1) hAB) i
  change (Shields.toeplitzLower raw (M + 1) *ᵥ g) (r i) = 0 at hz
  rw [← he, Matrix.mulVec_mulVec, Shields.toeplitzLower_mul, toeplitz_lower_mulVec_first] at hz
  change δ (Shields.convCoeff raw γ (r i).val) = 0
  exact (congrArg δ hz).trans (map_zero δ)

/-- Consume the shorter physical terminal samples in the full auxiliary solve.
The other samples are supplied by its literal fixed rows and first-period cut. -/
theorem auxiliary_reference_action_of_coarse_tops
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {ω : MarkedInner} (hω : ω.IsLegal) (ha : ω.case = .a)
    (hw : ω.widthZ ≤ 1) (hp : 2 ≤ ω.period) (hph : ω.HasPhases ω.widthZ 0)
    {m n r d : ℕ} (hm : 0 < m) (hd : (d : ℤ) = (m : ℤ) * ω.period + ω.widthZ)
    (P : CornerGluing.Profile n) (Q : CornerGluing.Profile r)
    (hP : NativeForwardWordReceipt ω P.cells m ω.widthZ 0)
    (hQ : ∃ u, Q.cells = translate u (nativeRowProbe ω m))
    (rows cols : Fin n ↪ Fin (d + 1)) (rows₀ cols₀ : Fin r ↪ Fin (d + 1))
    (hrows : ∀ i, ((rows i).val : ℤ) = P.xi i.succ)
    (hcols : ∀ i, ((cols i).val : ℤ) = P.zeta i.castSucc)
    (hrows₀ : ∀ i, ((rows₀ i).val : ℤ) = Q.xi i.succ)
    (hcols₀ : ∀ i, ((cols₀ i).val : ℤ) = Q.zeta i.castSucc)
    (hzero : 0 ∉ Set.range cols) (hzero₀ : 0 ∉ Set.range cols₀)
    (B : Matrix (Fin n) (Fin n) (OtherField c.top))
    (B₀ : Matrix (Fin r) (Fin r) (OtherField c.top))
    (δ : Derivation ℚ (OtherField c.top) (OtherField c.top))
    (hraw : ∀ k < ω.period.toNat, δ (residuePhysicalLetters c k) = 0) :
    let H := residuePhysicalRawMatrix c (d + 1)
    let N := embeddedNegativeInverse rows cols B
    let N₀ := embeddedNegativeInverse rows₀ cols₀ B₀
    let gamma := columnCoefficients (creationColumn N₀ H (Pi.single 0 1))
    H.submatrix rows cols * B = 1 → B * H.submatrix rows cols = 1 →
    H.submatrix rows₀ cols₀ * B₀ = 1 → B₀ * H.submatrix rows₀ cols₀ = 1 →
    HasPhysicalInverseCut N₀ ω.period.toNat →
    (∀ j : ℕ+, (j : ℕ) < m →
      δ (Shields.convCoeff (residuePhysicalLetters c) gamma
        ((j : ℕ) * ω.period.toNat + ω.width)) = 0) →
    let v : Fin (d + 1) → OtherField c.top := fun k => δ (residuePhysicalLetters c k.val)
    normalizedInverse (physicalCapGauge H rows cols B hzero) N *ᵥ v =
      normalizedInverse (physicalCapGauge H rows₀ cols₀ B₀ hzero₀) N₀ *ᵥ v := by
  intro H N N₀ gamma hAB hBA hAB₀ hBA₀ hcut htop v
  apply auxiliary_reference_action_of_fixed_samples c hω ha hw hp hm hd P Q hP hQ
    rows cols rows₀ cols₀ hrows hcols hrows₀ hcols₀ hzero hzero₀ B B₀ δ hAB hBA hAB₀ hBA₀
  intro k hk
  have hsample (i : Fin n) (q : ℕ) (hq : q * ω.period.toNat ≤ (rows i).val) :
      δ (Shields.convCoeff (residuePhysicalLetters c) gamma
        ((rows i).val - q * ω.period.toNat)) = 0 := by
    rcases auxiliary_reference_sample_partition hω ha hw hp hph hm hd P Q hP hQ
      rows rows₀ hrows hrows₀ i q hq with ⟨j, hj⟩ | hl | ⟨j, hj, he⟩
    · rw [← hj]
      exact auxiliary_probe_fixed_row_sample c rows₀ cols₀ B₀ δ hAB₀ j
    · exact auxiliary_probe_low_samples_fixed c rows₀ cols₀ B₀ δ hraw hAB₀ hBA₀ hcut _ hl
    · rw [he]
      exact htop j hj
  rcases hk with ⟨i, rfl⟩ | ⟨i, j, hle, he⟩
  · simpa only [zero_mul, Nat.sub_zero] using hsample i 0 (by simp)
  obtain ⟨q, hq⟩ := j.property
  have he' : (nativeProfileGrid cols ω.period.toNat j).val = q * ω.period.toNat := by
    change (cols j.val).val = _
    rw [hq, mul_comm]
  rw [he'] at hle he
  rw [he]
  exact hsample i q hle

end SkewRestorationBash
