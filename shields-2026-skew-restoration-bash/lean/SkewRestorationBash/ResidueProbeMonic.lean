/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.ResidueCoarsePivots
import SkewRestorationBash.LivePoleInventory

/-!
# Monic top readout of an actual physical probe in residue

Replacing the exterior column by the actual solved raw column preserves the
whole determinant. Expansion on that column reads the true top divided by
its proper cofactor. No unspecialized equality is used.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open MvPolynomial

variable {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y}
variable (c : SelectedCoordinate Y hY)

/-- The value in the true top row of an actual solved profile column is the
original whole divided by its top cofactor, in the same selected residue. -/
theorem residue_profile_solved_top_is_monic {k : ℕ} (P : CornerGluing.Profile k)
    (x : Fin (k + 1) → OtherField c.top) (d : OtherField c.top)
    (hext : x (Fin.last k) = 1)
    (hsolve : ((CornerGluing.jtMatrix P.xi P.zeta).map c.residueMap) *ᵥ x = Pi.single 0 d)
    (hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0) :
    d = c.residueMap P.schur / c.residueMap (pderiv P.topVar P.schur) := by
  classical
  let A := (CornerGluing.jtMatrix P.xi P.zeta).map c.residueMap
  let E := A.updateCol (Fin.last k) (Pi.single 0 d)
  have hsum : (fun i => ∑ j, x j • A i j) = A *ᵥ x := by
    funext i
    simp only [smul_eq_mul, Matrix.mulVec, dotProduct, mul_comm]
  have hdet : E.det = A.det := by
    have h := Matrix.det_updateCol_sum A (Fin.last k) x
    rw [hsum, hsolve, hext, one_smul] at h
    exact h
  have hminor : E.submatrix Fin.succ (Fin.castSucc : Fin k → Fin (k + 1)) =
      A.submatrix Fin.succ Fin.castSucc := by
    apply Matrix.ext
    intro i j
    change E i.succ j.castSucc = A i.succ j.castSucc
    simp [E, Matrix.updateCol_ne, Fin.castSucc_ne_last]
  have htop : E.det = (-1 : OtherField c.top) ^ k * d *
      (A.submatrix Fin.succ Fin.castSucc).det := by
    rw [Matrix.det_succ_column E (Fin.last k), Finset.sum_eq_single 0]
    · rw [Fin.succAbove_zero, Fin.succAbove_last, hminor]
      simp [E, Pi.single_eq_same]
    · intro i _ hi
      simp [E, Pi.single_eq_of_ne hi]
    · simp
  have hschur : c.residueMap P.schur = A.det := by
    rw [CornerGluing.schur_eq_det_jtMatrix, RingHom.map_det]
    rfl
  have hcofactor : c.residueMap (pderiv P.topVar P.schur) =
      (-1 : OtherField c.top) ^ k * (A.submatrix Fin.succ Fin.castSucc).det := by
    rw [P.pderiv_schur_top, map_mul, map_pow, map_neg, map_one]
    change (-1 : OtherField c.top) ^ k *
      c.residueMap (CornerGluing.jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det = _
    rw [RingHom.map_det]
    rfl
  apply (eq_div_iff hreg).mpr
  rw [hschur, ← hdet, htop, hcofactor]
  ring

private def properProbeRows {k n : ℕ} (r : Fin (k + 1) ↪ Fin (n + 1)) : Fin k ↪ Fin (n + 1) :=
  ⟨fun i => r i.succ, fun _ _ h => Fin.succ_injective _ (r.injective h)⟩

private def properProbeCols {k n : ℕ} (s : Fin (k + 1) ↪ Fin (n + 1)) : Fin k ↪ Fin (n + 1) :=
  ⟨fun i => s i.castSucc, fun _ _ h => Fin.castSucc_injective _ (s.injective h)⟩

/-- The actual creation column produced by the probe's full proper submatrix
has raw convolution at the terminal row equal to the monic row whole.
Here `r` and `s` are the actual full coordinate lists; only their two extreme
flags are excluded from the inverse. -/
theorem residue_probe_convolution_is_monic {k n : ℕ} (P : CornerGluing.Profile k)
    (r s : Fin (k + 1) ↪ Fin (n + 1))
    (hr : ∀ i, ((r i).val : ℤ) = P.xi i) (hs : ∀ i, ((s i).val : ℤ) = P.zeta i)
    (B : Matrix (Fin k) (Fin k) (OtherField c.top))
    (hB : (residuePhysicalRawMatrix c (n + 1)).submatrix (properProbeRows r) (properProbeCols s)
      * B = 1)
    (hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0) :
    let H := residuePhysicalRawMatrix c (n + 1)
    let g := creationColumn (embeddedNegativeInverse (properProbeRows r) (properProbeCols s) B)
      H (Pi.single 0 1)
    Shields.convCoeff (residuePhysicalLetters c) (columnCoefficients g) (r 0).val =
      c.residueMap P.schur / c.residueMap (pderiv P.topVar P.schur) := by
  classical
  let K := OtherField c.top
  let H := residuePhysicalRawMatrix c (n + 1)
  let R := properProbeRows r
  let C := properProbeCols s
  let V := embeddedNegativeInverse R C B
  let g : Fin (n + 1) → K := creationColumn V H (Pi.single 0 1)
  have hs0 : s (Fin.last k) = 0 := by
    apply Fin.ext
    change (s (Fin.last k)).val = 0
    have hh := hs (Fin.last k)
    rw [P.zeta_last] at hh
    omega
  have hC0 : (0 : Fin (n + 1)) ∉ Set.range C := by
    rintro ⟨i, hi⟩
    change s i.castSucc = 0 at hi
    rw [← hs0] at hi
    exact Fin.castSucc_ne_last i (s.injective hi)
  have he0 : g 0 = 1 := by
    have hv (j : Fin (n + 1)) : V 0 j = 0 := embedded_entry_zero R C B 0 j (.inl hC0)
    simp only [g, creationColumn, Pi.add_apply, Pi.single_eq_same, Matrix.mulVec, dotProduct,
      hv, zero_mul, Finset.sum_const_zero, add_zero]
  have hgs (i : Fin (n + 1)) (hi : i ∉ Set.range s) : g i = 0 := by
    have hv (j : Fin (n + 1)) : V i j = 0 :=
      embedded_entry_zero R C B i j (.inl (fun ⟨k, hk⟩ => hi ⟨k.castSucc, hk⟩))
    have hi0 : i ≠ 0 := fun h => hi ⟨Fin.last k, hs0.trans h.symm⟩
    simp only [g, creationColumn, Pi.add_apply, Pi.single_eq_of_ne hi0, Matrix.mulVec, dotProduct,
      hv, zero_mul, Finset.sum_const_zero, zero_add]
  let A := (CornerGluing.jtMatrix P.xi P.zeta).map c.residueMap
  have hA : A = H.submatrix r s := by
    apply Matrix.ext
    intro i j
    change c.residueMap (CornerGluing.hh (P.xi i - P.zeta j)) =
      residuePhysicalRawMatrix c (n + 1) (r i) (s j)
    rw [residuePhysicalRawMatrix_apply, hr, hs]
  have hsum : A *ᵥ (g ∘ s) = (H *ᵥ g) ∘ r := by
    funext i
    rw [hA]
    change (∑ j : Fin (k + 1), H (r i) (s j) * g (s j)) = ∑ j, H (r i) j * g j
    calc
      _ = ∑ j ∈ (Finset.univ : Finset (Fin (k + 1))).image s, H (r i) j * g j :=
        (Finset.sum_image s.injective.injOn).symm
      _ = _ := by
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        rw [hgs j (fun ⟨l, hl⟩ => hj (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, hl⟩)),
          mul_zero]
  have hret : (H *ᵥ g) ∘ R = 0 := creation_column_on_retained_rows R C H B (Pi.single 0 1) hB
  have hsol : A *ᵥ (g ∘ s) = Pi.single 0 ((H *ᵥ g) (r 0)) := by
    rw [hsum]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
      exact congrFun hret j
  have h := residue_profile_solved_top_is_monic c P (g ∘ s) _
    (by change g (s (Fin.last k)) = 1; rw [hs0, he0]) hsol hreg
  change Shields.convCoeff (residuePhysicalLetters c) (columnCoefficients g) (r 0).val = _
  have hg : Shields.toeplitzLower (columnCoefficients g) (n + 1) *ᵥ Pi.single 0 1 = g := by
    rw [toeplitz_lower_mulVec_first]
    funext i
    simp only [columnCoefficients, dite_eq_left i.isLt]
  have hh := congrArg (fun v => (H *ᵥ v) (r 0)) hg
  change (Shields.toeplitzLower (residuePhysicalLetters c) (n + 1) *ᵥ
    (Shields.toeplitzLower (columnCoefficients g) (n + 1) *ᵥ Pi.single 0 1)) (r 0) = _ at hh
  rw [Matrix.mulVec_mulVec, Shields.toeplitzLower_mul, toeplitz_lower_mulVec_first] at hh
  exact hh.trans h

/-- Literal physical rows of a normalized connected profile, including its
true top row. The ambient size is its actual closed span. -/
noncomputable def residueProbeRows {k : ℕ} (P : CornerGluing.Profile k) :
    Fin (k + 1) ↪ Fin ((P.topVar : ℕ) + 1) := by
  have hpos (i : Fin (k + 1)) := (P.xi_pos i).le
  have htop : ((P.topVar : ℕ) : ℤ) = P.xi 0 := P.topVar_coe
  refine ⟨fun i => ⟨(P.xi i).toNat, ?_⟩, ?_⟩
  · have h := P.xi_strictAnti.antitone (Fin.zero_le i)
    omega
  · intro i j h
    apply P.xi_strictAnti.injective
    have he := congrArg Fin.val h
    change (P.xi i).toNat = (P.xi j).toNat at he
    exact (Int.toNat_of_nonneg (hpos i)).symm.trans
      ((congrArg (fun a : ℕ => (a : ℤ)) he).trans (Int.toNat_of_nonneg (hpos j)))

/-- Literal physical columns of a normalized connected profile, including
the true starting column at zero. -/
noncomputable def residueProbeCols {k : ℕ} (P : CornerGluing.Profile k) :
    Fin (k + 1) ↪ Fin ((P.topVar : ℕ) + 1) := by
  have hpos (i : Fin (k + 1)) := P.zeta_nonneg i
  have htop : ((P.topVar : ℕ) : ℤ) = P.xi 0 := P.topVar_coe
  refine ⟨fun i => ⟨(P.zeta i).toNat, ?_⟩, ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [P.zeta_last, Int.toNat_zero]
      exact Nat.succ_pos _
    · have hr := P.zeta_le_xi_succ j
      have ht := P.xi_strictAnti.antitone (Fin.zero_le j.succ)
      have hnon := P.zeta_nonneg j.castSucc
      omega
  · intro i j h
    apply P.zeta_strictAnti.injective
    have he := congrArg Fin.val h
    change (P.zeta i).toNat = (P.zeta j).toNat at he
    exact (Int.toNat_of_nonneg (hpos i)).symm.trans
      ((congrArg (fun a : ℕ => (a : ℤ)) he).trans (Int.toNat_of_nonneg (hpos j)))

private theorem residueProbeRows_cast {k : ℕ} (P : CornerGluing.Profile k) (i : Fin (k + 1)) :
    ((residueProbeRows P i).val : ℤ) = P.xi i :=
  Int.toNat_of_nonneg (P.xi_pos i).le

private theorem residueProbeCols_cast {k : ℕ} (P : CornerGluing.Profile k) (i : Fin (k + 1)) :
    ((residueProbeCols P i).val : ℤ) = P.zeta i :=
  Int.toNat_of_nonneg (P.zeta_nonneg i)

private noncomputable def residueProbeMinor {k : ℕ} (P : CornerGluing.Profile k) :
    Matrix (Fin k) (Fin k) (OtherField c.top) :=
  (residuePhysicalRawMatrix c ((P.topVar : ℕ) + 1)).submatrix
    (properProbeRows (residueProbeRows P)) (properProbeCols (residueProbeCols P))

private theorem residue_probe_minor_isUnit {k : ℕ} (P : CornerGluing.Profile k)
    (hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0) :
    IsUnit (residueProbeMinor c P) := by
  have hm : residueProbeMinor c P =
      (CornerGluing.jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).map c.residueMap := by
    apply Matrix.ext
    intro i j
    change residuePhysicalRawMatrix c ((P.topVar : ℕ) + 1)
      (residueProbeRows P i.succ) (residueProbeCols P j.castSucc) =
      c.residueMap (CornerGluing.hh (P.xi i.succ - P.zeta j.castSucc))
    rw [residuePhysicalRawMatrix_apply, residueProbeRows_cast, residueProbeCols_cast]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hm]
  intro hz
  apply hreg
  rw [P.pderiv_schur_top, map_mul, map_pow, map_neg, map_one]
  change (-1 : OtherField c.top) ^ k *
    c.residueMap (CornerGluing.jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det = 0
  rw [RingHom.map_det]
  rw [show (c.residueMap.mapMatrix
    (CornerGluing.jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc))).det = 0 from hz, mul_zero]

/-- The complete creation column of the actual probe in its original selected
residue. Its inverse is produced from regularity of the actual proper
cofactor, rather than postulated on the padded matrix. -/
noncomputable def residueProbeCreation {k : ℕ} (P : CornerGluing.Profile k)
    (hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0) :
    Fin ((P.topVar : ℕ) + 1) → OtherField c.top :=
  letI := (residue_probe_minor_isUnit c P hreg).invertible
  creationColumn (embeddedNegativeInverse (properProbeRows (residueProbeRows P))
    (properProbeCols (residueProbeCols P)) (⅟(residueProbeMinor c P)))
    (residuePhysicalRawMatrix c ((P.topVar : ℕ) + 1)) (Pi.single 0 1)

/-- The coefficient at the true terminal span of the actual probe is its
same-residue monic whole. -/
theorem residue_probe_creation_monic {k : ℕ} (P : CornerGluing.Profile k)
    (hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0) :
    Shields.convCoeff (residuePhysicalLetters c)
      (columnCoefficients (residueProbeCreation c P hreg)) (P.topVar : ℕ) =
      c.residueMap P.schur / c.residueMap (pderiv P.topVar P.schur) := by
  have he : (residueProbeRows P 0).val = (P.topVar : ℕ) := by
    have hh := (residueProbeRows_cast P 0).trans P.topVar_coe.symm
    exact_mod_cast hh
  let : Invertible (residueProbeMinor c P) := (residue_probe_minor_isUnit c P hreg).invertible
  have hB : residueProbeMinor c P * ⅟(residueProbeMinor c P) = 1 := mul_invOf_self _
  have h := residue_probe_convolution_is_monic c P (residueProbeRows P) (residueProbeCols P)
    (residueProbeRows_cast P) (residueProbeCols_cast P) (⅟(residueProbeMinor c P)) hB hreg
  change Shields.convCoeff (residuePhysicalLetters c)
    (columnCoefficients (residueProbeCreation c P hreg)) (residueProbeRows P 0).val = _ at h
  rwa [he] at h

private theorem low_residue_polynomial_ne (f : CornerGluing.Lambda) (hf : f ≠ 0)
    (hlow : polynomialSpan f < (c.top : ℕ)) : c.residueMap f ≠ 0 := by
  apply (c.residueMap_ne_zero_iff _).mpr
  apply c.not_dvd_lower hf
  apply mem_supported.mpr
  intro j hj
  exact (Finset.le_sup hj).trans_lt hlow

/-- An actual positive-length native row probe has a regular proper inverse
at every selected prime of span at least the native period. The exact row
cofactor factors are all strictly below that period. -/
theorem residue_native_row_probe_cofactor_regular {ω : CornerGluing.MarkedInner}
    (hω : ω.IsLegal) (hp : ω.period ≤ (c.top : ℤ)) (m M : ℕ+)
    (hM : (M : ℤ) = (m : ℤ) * ω.period + ω.width) :
    c.residueMap (pderiv M (ω.rowSchur hω m)) ≠ 0 := by
  have hs := hω.rowSchur_span m
  rw [← hM] at hs
  have hspan : (M : ℕ) = CornerGluing.span (ω.compose (CornerGluing.horizontalRow m)) := by
    unfold CornerGluing.MarkedInner.rowSchur at hs
    rw [CornerGluing.polynomialSpan_cellSchur
      (hω.isConnectedSkew_compose_horizontalRow_all m.pos)] at hs
    exact_mod_cast hs.symm
  rw [CornerGluing.MarkedInner.rowSchur, CornerGluing.pderiv_cellSchur_corner
    (hω.isConnectedSkew_compose_horizontalRow_all m.pos) M hspan,
    hω.interiorSchur_compose_row_normalization m.pos]
  obtain ⟨_, hB, hC, hT⟩ := hω.normal_factors_ne_zero
  have hw : (ω.width : ℤ) < ω.period := hω.2.2.1.2
  have hw₀ : (0 : ℤ) ≤ ω.width := by positivity
  have hp₀ : 0 < ω.period := hw₀.trans_lt hw
  have hlow (f : CornerGluing.Lambda) (hf : f ≠ 0) (h : (polynomialSpan f : ℤ) < ω.period) :
      c.residueMap f ≠ 0 :=
    low_residue_polynomial_ne c f hf (by exact_mod_cast h.trans_le hp)
  have hB' := hlow _ hB (hω.normal_mark_spans.2.trans_lt hw)
  have hC' := hlow _ hC (hω.normalC_span_le.trans_lt (max_lt hp₀ (by omega)))
  have hT' := hlow _ hT (hω.normalTheta_span_le.trans_lt (max_lt hp₀ (by omega)))
  simp only [map_mul, map_pow, map_neg, map_one]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (mul_ne_zero (mul_ne_zero hT' (pow_ne_zero _ hC')) (pow_ne_zero _ hB'))

/-- The actual probe terminal convolution is the original substituted coarse
generator divided by its own original leading coefficient, in the same
selected residue. The low row normalizer is canceled only after proving it is
nonzero there. -/
theorem residue_native_row_probe_original_coarse {ω : CornerGluing.MarkedInner}
    (hω : ω.IsLegal) (hp : ω.period ≤ (c.top : ℤ)) (m : ℕ+) {k : ℕ}
    (P : CornerGluing.Profile k) (hP : P.schur = ω.rowSchur hω m)
    (hM : (P.topVar : ℤ) = (m : ℤ) * ω.period + ω.width) :
    let hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0 := by
      rw [hP]
      exact residue_native_row_probe_cofactor_regular c hω hp m P.topVar hM
    Shields.convCoeff (residuePhysicalLetters c)
      (columnCoefficients (residueProbeCreation c P hreg)) (P.topVar : ℕ) =
      c.residueMap (ω.modifiedGenerator hω m) /
        c.residueMap (pderiv P.topVar (ω.modifiedGenerator hω m)) := by
  intro hreg
  rw [residue_probe_creation_monic]
  let a := ω.normalA hω
  have hwidth : (ω.width : ℤ) < ω.period := hω.2.2.1.2
  have hA : (polynomialSpan a : ℤ) < ω.period :=
    hω.normal_mark_spans.1.trans_lt hwidth
  have hp₀ : 0 ≤ ω.period := by
    have hh : (0 : ℤ) ≤ ω.width := by positivity
    omega
  have hm : (1 : ℤ) ≤ m := by exact_mod_cast m.pos
  have htopPeriod : ω.period ≤ (P.topVar : ℤ) := by
    have hw : (0 : ℤ) ≤ ω.width := by positivity
    have h := mul_le_mul_of_nonneg_right hm hp₀
    rw [one_mul] at h
    omega
  have hda : pderiv P.topVar a = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro h
    have hh : (P.topVar : ℕ) ≤ polynomialSpan a := Finset.le_sup h
    have hh' : (P.topVar : ℤ) ≤ polynomialSpan a := by exact_mod_cast hh
    exact (not_lt_of_ge (htopPeriod.trans hh')) hA
  have hna : c.residueMap a ≠ 0 := by
    obtain ⟨ha, _, _, _⟩ := hω.normal_factors_ne_zero
    exact low_residue_polynomial_ne c a ha (by exact_mod_cast hA.trans_le hp)
  have hmod : ω.modifiedGenerator hω m = a ^ ((m : ℕ) - 1) * P.schur := by
    rw [CornerGluing.MarkedInner.modifiedGenerator, hP]
  have hd : pderiv P.topVar (ω.modifiedGenerator hω m) =
      a ^ ((m : ℕ) - 1) * pderiv P.topVar P.schur := by
    rw [hmod]
    simp only [pderiv_mul, pderiv_pow, hda, mul_zero, zero_mul, zero_add]
  rw [hd, hmod, map_mul, map_mul, map_pow,
    mul_div_mul_left _ _ (pow_ne_zero _ hna)]

/-- Realize the actual native row probe in its own normalized physical
profile and read its terminal convolution. No row function on an auxiliary
unrelated flag list is substituted into the pivot equations. -/
theorem exists_native_row_probe_residue_observation {ω : CornerGluing.MarkedInner}
    (hω : ω.IsLegal) (hp : ω.period ≤ (c.top : ℤ)) (m : ℕ+) :
    ∃ (k : ℕ) (P : CornerGluing.Profile k) (v : ℤ × ℤ),
      ω.compose (CornerGluing.horizontalRow m) = CornerGluing.translate v P.cells ∧
      (P.topVar : ℤ) = (m : ℤ) * ω.period + ω.width ∧
      ∃ hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0,
        Shields.convCoeff (residuePhysicalLetters c)
          (columnCoefficients (residueProbeCreation c P hreg)) (P.topVar : ℕ) =
          c.residueMap (ω.modifiedGenerator hω m) /
            c.residueMap (pderiv P.topVar (ω.modifiedGenerator hω m)) := by
  have hD := hω.isConnectedSkew_compose_horizontalRow_all m.pos
  obtain ⟨k, P, v, hv⟩ := hD.exists_profile_cells
  have hP : P.schur = ω.rowSchur hω m := (CornerGluing.cellSchur_eq_profile hD P v hv).symm
  have hM := hω.rowSchur_span m
  rw [← hP, CornerGluing.Profile.polynomialSpan_schur] at hM
  have hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0 := by
    rw [hP]
    exact residue_native_row_probe_cofactor_regular c hω hp m P.topVar hM
  exact ⟨k, P, v, hv, hM, hreg, residue_native_row_probe_original_coarse c hω hp m P hP hM⟩

/-- The true terminal convolution of an actual native row probe is fixed by
the protected spectator holding its original coarse image fixed. The
geometric probe and its regular proper inverse are both produced. -/
theorem exists_native_row_probe_residue_fixed {ω : CornerGluing.MarkedInner}
    (hω : ω.IsLegal) (hp : ω.period ≤ (c.top : ℤ)) (m : ℕ+)
    {I : Type*} [Fintype I] (index : I → ℕ+) (hindex : ∀ i, c.top < index i)
    (weight : I → OtherField c.top)
    (hy : protectedResidueSpectator c index hindex weight
      (c.residueMap (ω.modifiedGenerator hω m)) = 0) :
    ∃ (k : ℕ) (P : CornerGluing.Profile k) (v : ℤ × ℤ),
      ω.compose (CornerGluing.horizontalRow m) = CornerGluing.translate v P.cells ∧
      (P.topVar : ℤ) = (m : ℤ) * ω.period + ω.width ∧
      ∃ hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0,
        protectedResidueSpectator c index hindex weight
          (Shields.convCoeff (residuePhysicalLetters c)
            (columnCoefficients (residueProbeCreation c P hreg)) (P.topVar : ℕ)) = 0 := by
  obtain ⟨k, P, v, hv, hM, hreg, hconv⟩ := exists_native_row_probe_residue_observation c hω hp m
  refine ⟨k, P, v, hv, hM, hreg, ?_⟩
  rw [hconv]
  exact protected_residue_monic_coarse_fixed c hω hp m P.topVar hM index hindex weight hy

end SkewRestorationBash
