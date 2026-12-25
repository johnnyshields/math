/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CellBorderCofactor.lean (cited tensor)
import SkewRestorationClock.Grid.BorderForward
import SkewRestorationClock.Grid.NormalEmbedding
import SkewRestorationClock.Grid.RegularPaddedInverse
import SkewRestorationClock.Windows.BordersMonic
import SkewRestorationTensor.CellAdmissionObs
import SkewRestorationTensor.CellInnerCuts
import SkewRestorationTensor.IncidentLowField
import SkewRestorationTensor.PairedProper

/-!
# A regular cofactor from a compared border

The coefficientwise comparison in the normal ideal gives the undifferentiated regular
cofactor used by the cell test (`lem:cell`). The range of comparison must reach the shifted
head, and denominators outside the normal prime must survive evaluation.
-/

namespace SkewRestorationTensor.CellAdmission

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Grid SkewRestorationClock.Ribbon PowerSeries NeutralContinuation Matrix

private theorem clear_normal_letter {S : ℕ+} {c r f : Lambda}
    (hf : f = c * MvPolynomial.X S + r) (hc : S ∉ c.vars) (hr : S ∉ r.vars)
    (b : Lambda) :
    ∃ n : ℕ, ∃ z : Lambda, S ∉ z.vars ∧ c ^ n * b - z ∈ Ideal.span {f} := by
  let I : Ideal Lambda := Ideal.span {f}
  have hpow (n : ℕ) : S ∉ (c ^ n).vars := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; exact free_mul ih hc
  induction b using MvPolynomial.induction_on with
  | C q =>
    exact ⟨0, MvPolynomial.C q, by simp, by simp⟩
  | add x y hx hy =>
    obtain ⟨m, u, hu, hx⟩ := hx
    obtain ⟨n, v, hv, hy⟩ := hy
    refine ⟨m + n, c ^ n * u + c ^ m * v, free_add (free_mul (hpow _) hu)
      (free_mul (hpow _) hv), ?_⟩
    rw [show c ^ (m + n) * (x + y) - (c ^ n * u + c ^ m * v) =
      c ^ n * (c ^ m * x - u) + c ^ m * (c ^ n * y - v) by rw [pow_add]; ring]
    exact I.add_mem (I.mul_mem_left _ hx) (I.mul_mem_left _ hy)
  | mul_X x j hx =>
    obtain ⟨m, u, hu, hx⟩ := hx
    by_cases hj : j = S
    · subst j
      refine ⟨m + 1, -(r * u), by simpa only [MvPolynomial.vars_neg] using free_mul hr hu, ?_⟩
      rw [show c ^ (m + 1) * (x * MvPolynomial.X S) - -(r * u) =
        (c * MvPolynomial.X S) * (c ^ m * x - u) + f * u by rw [hf, pow_succ]; ring]
      exact I.add_mem (I.mul_mem_left _ hx)
        (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self f))
    · refine ⟨m, u * MvPolynomial.X j, free_mul hu (by simpa [eq_comm] using hj), ?_⟩
      rw [show c ^ m * (x * MvPolynomial.X j) - u * MvPolynomial.X j =
        (c ^ m * x - u) * MvPolynomial.X j by ring]
      exact Ideal.mul_mem_right _ _ hx

/-- The linear cell specialization sends no denominator prime to `f` to zero. -/
theorem cell_normal_denominators {S : ℕ+} {c r f : Lambda} (hf : Prime f)
    (hfe : f = c * MvPolynomial.X S + r) (hc : c ≠ 0)
    (hcS : S ∉ c.vars) (hrS : S ∉ r.vars) :
    let σ := letterSpecialization S
      (-(algebraMap Lambda LambdaField r / algebraMap Lambda LambdaField c))
    ∀ b : Lambda, b ∉ Ideal.span {f} → σ b ≠ 0 := by
  intro σ b hb hσb
  let I : Ideal Lambda := Ideal.span {f}
  have hσf : σ f = 0 := by
    rw [hfe]
    exact letterSpecialization_cell_prime hc hcS hrS
  have hσc : σ c ≠ 0 := by
    rw [letterSpecialization_eq_of_notMem_vars _ hcS]
    exact fun h => hc ((IsFractionRing.injective Lambda LambdaField) (by simpa using h))
  obtain ⟨n, z, hz, he⟩ := clear_normal_letter hfe hcS hrS b
  have hσe : σ (c ^ n * b - z) = 0 := by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp he
    rw [hq, map_mul, hσf, zero_mul]
  rw [map_sub, map_mul, hσb, mul_zero, zero_sub, neg_eq_zero,
    letterSpecialization_eq_of_notMem_vars _ hz] at hσe
  have hz0 : z = 0 := (IsFractionRing.injective Lambda LambdaField) (by simpa using hσe)
  rw [hz0, sub_zero] at he
  apply hb
  have hprime : I.IsPrime := FLoc.prime_ideal hf
  refine (hprime.mem_or_mem he).resolve_left ?_
  intro hp
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hp
  have hpow := congrArg σ hq
  rw [map_pow, map_mul, hσf, zero_mul] at hpow
  exact (pow_ne_zero _ hσc) hpow

/-- A congruence through degree `k` modulo `f` yields a regular series cofactor of the monic
`f / c`, provided the evaluation kernel is contained in `(f)`. -/
theorem regular_cofactor_of_small {f c : Lambda} {χ : LambdaField} {k : ℕ}
    {F H : LambdaField⟦X⟧} (σ : Lambda →+* LambdaField) (hf : f ≠ 0) (hc : c ≠ 0)
    (hχ : χ = algebraMap Lambda LambdaField f / algebraMap Lambda LambdaField c)
    (hdenom : ∀ b : Lambda, b ∉ Ideal.span {f} → σ b ≠ 0)
    (hsmall : ∀ d ≤ k, FSmall f (coeff d F - coeff d H)) :
    ∃ Q, RegularThrough (NormalReadout.ofEvaluation σ).regular k Q ∧
      Through k (F - H) (C χ * Q) := by
  have hf' : algebraMap Lambda LambdaField f ≠ 0 :=
    fun h => hf ((IsFractionRing.injective Lambda LambdaField) (by simpa using h))
  have hc' : algebraMap Lambda LambdaField c ≠ 0 :=
    fun h => hc ((IsFractionRing.injective Lambda LambdaField) (by simpa using h))
  have hχ' : χ ≠ 0 := by rw [hχ]; exact div_ne_zero hf' hc'
  let Q : LambdaField⟦X⟧ := PowerSeries.mk fun d => (coeff d F - coeff d H) / χ
  refine ⟨Q, ?_, ?_⟩
  · intro d hd
    obtain ⟨a, b, ha, hb, he⟩ := hsmall d hd
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp ha
    have hσb := hdenom b hb
    have hb0 : algebraMap Lambda LambdaField b ≠ 0 := by
      intro h
      exact hσb (by rw [show b = 0 from (IsFractionRing.injective Lambda LambdaField)
        (by simpa using h), map_zero])
    have hx : coeff d F - coeff d H =
        algebraMap Lambda LambdaField a / algebraMap Lambda LambdaField b :=
      (eq_div_iff hb0).mpr he
    change coeff d (PowerSeries.mk _) ∈ (NormalReadout.ofEvaluation σ).regular
    rw [PowerSeries.coeff_mk, hx, hχ, ht, map_mul]
    convert NormalReadout.ofEvaluation_regular σ (t * c) b hσb using 1
    rw [map_mul]
    field_simp
  · intro d _
    rw [map_sub, PowerSeries.coeff_C_mul,
      show coeff d Q = (coeff d F - coeff d H) / χ by rw [PowerSeries.coeff_mk],
      mul_comm χ, div_mul_cancel₀ _ hχ']

/-- A connected profile supplies its own prime, its top-linear form, and its terminal monic. -/
theorem profile_cell_normal {n : ℕ} (K : Profile n) {S : ℕ+} (hS : (S : ℕ) = Prof.span K) :
    ∃ c r : Lambda, c ≠ 0 ∧ S ∉ c.vars ∧ S ∉ r.vars ∧
      K.schur = c * MvPolynomial.X S + r ∧
      coeff (Prof.span K) (valueV (Prof.span K) (Prof.properPaddedInverse K) jtSeries) =
        algebraMap Lambda LambdaField K.schur / algebraMap Lambda LambdaField c := by
  let c := MvPolynomial.pderiv S K.schur
  have hspan : ((S : ℕ) : ℤ) = K.xi 0 - K.zeta (Fin.last n) := by
    rw [hS, Prof.span, Int.toNat_of_nonneg (K.xi_pos 0).le, K.zeta_last, sub_zero]
  have hc0 : c ≠ 0 := by
    have hdet : (jtMatrix (K.xi ∘ Fin.succ) (K.zeta ∘ Fin.castSucc)).det ≠ 0 := by
      intro hz
      exact Prof.det_properSquare_ne_zero K (by rw [Prof.det_properSquare, hz, map_zero])
    change MvPolynomial.pderiv S K.schur ≠ 0
    rw [top_derivative_of_schur K hS]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hdet
  have hcS : S ∉ c.vars := by
    refine notMem_vars_of_mem_supported ?_
    change MvPolynomial.pderiv S K.schur ∈ MvPolynomial.supported ℚ {i : ℕ+ | i ≠ S}
    rw [top_derivative_of_schur K hS]
    refine Subalgebra.mul_mem _
      (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _) ?_
    exact det_mem_subalgebra _ _ fun i j =>
      jtMatrix_entry_mem K.xi_strictAnti K.zeta_strictAnti S hspan i.succ j.castSucc
        (Or.inl (Fin.succ_ne_zero i))
  obtain ⟨r, hr, he⟩ : ∃ r : Lambda, S ∉ r.vars ∧ K.schur = c * MvPolynomial.X S + r := by
    cases n with
    | zero =>
      have hSchur : K.schur = MvPolynomial.X S := by
        rw [schur_eq_det_jtMatrix, Matrix.det_fin_one]
        change hh (K.xi 0 - K.zeta 0) = MvPolynomial.X S
        have hlast : Fin.last 0 = 0 := Fin.ext (by simp)
        rw [hlast] at hspan
        rw [← hspan, hh_pnat]
      refine ⟨0, by simp, ?_⟩
      change K.schur = MvPolynomial.pderiv S K.schur * MvPolynomial.X S + 0
      rw [hSchur, MvPolynomial.pderiv_X_self, one_mul, add_zero]
    | succ n =>
      obtain ⟨r, hr, he⟩ := det_jtMatrix_decomp K.xi_strictAnti K.zeta_strictAnti S hspan
      exact ⟨r, notMem_vars_of_mem_supported hr, by
        simpa only [schur_eq_det_jtMatrix, c, top_derivative_of_schur K hS] using he⟩
  exact ⟨c, r, hc0, hcS, hr, he, proper_terminal_eq_top_normalization K hS⟩

/-- Comparison through the full cell head gives the regular cofactor at its actual linear
specialization. This does not replace the geometric bound that supplies those coefficients. -/
theorem regular_cell_cofactor_of_small {S : ℕ+} {f c r : Lambda} {χ : LambdaField} {k : ℕ}
    {F H : LambdaField⟦X⟧} (hf : Prime f) (hfe : f = c * MvPolynomial.X S + r)
    (hc : c ≠ 0) (hcS : S ∉ c.vars) (hrS : S ∉ r.vars)
    (hχ : χ = algebraMap Lambda LambdaField f / algebraMap Lambda LambdaField c)
    (hsmall : ∀ d ≤ k, FSmall f (coeff d F - coeff d H)) :
    let σ := letterSpecialization S
      (-(algebraMap Lambda LambdaField r / algebraMap Lambda LambdaField c))
    ∃ Q, RegularThrough (NormalReadout.ofEvaluation σ).regular k Q ∧
      Through k (F - H) (C χ * Q) :=
  regular_cofactor_of_small _ hf.ne_zero hc hχ (cell_normal_denominators hf hfe hc hcS hrS) hsmall

private theorem regular_of_fLoc {f : Lambda} {x : LambdaField} (σ : Lambda →+* LambdaField)
    (hd : ∀ b : Lambda, b ∉ Ideal.span {f} → σ b ≠ 0) (hx : FLoc f x) :
    x ∈ (NormalReadout.ofEvaluation σ).regular := by
  obtain ⟨a, b, hb, hx⟩ := hx
  have hb0 : algebraMap Lambda LambdaField b ≠ 0 := by
    intro h
    exact hd b hb (by rw [show b = 0 from (IsFractionRing.injective Lambda LambdaField)
      (by simpa using h), map_zero])
  rw [(eq_div_iff hb0).mpr hx]
  exact NormalReadout.ofEvaluation_regular σ a b (hd b hb)

private theorem low_of_letterFree {S : ℕ+} (v : LambdaField) {x : LambdaField}
    (hx : LetterFree S x) : x ∈ (NormalReadout.ofEvaluation (letterSpecialization S v)).low := by
  obtain ⟨a, b, ha, hb, hb0, hx⟩ := hx
  have hb' : algebraMap Lambda LambdaField b ≠ 0 := fun h =>
    hb0 ((IsFractionRing.injective Lambda LambdaField) (by simpa using h))
  rw [(eq_div_iff hb').mpr hx]
  exact NormalReadout.ofEvaluation_low _ a b (letterSpecialization_eq_of_notMem_vars v ha)
    (letterSpecialization_eq_of_notMem_vars v hb)
    (by rw [letterSpecialization_eq_of_notMem_vars v hb]; exact hb')

private theorem cell_input_entries_regular {n : ℕ} (K : Profile n) {S : ℕ+}
    (hS : (S : ℕ) = Prof.span K) {c r : Lambda}
    (hc : c ≠ 0) (hcS : S ∉ c.vars) (hrS : S ∉ r.vars) (he : K.schur = c * MvPolynomial.X S + r) :
    ∀ i j, FLoc K.schur (Prof.properPaddedInverse K i j) := by
  let v := -(algebraMap Lambda LambdaField r / algebraMap Lambda LambdaField c)
  let σ := letterSpecialization S v
  have hf := (irreducible_schur _ K).prime
  have hσf : σ K.schur = 0 := by
    rw [he]
    exact letterSpecialization_cell_prime hc hcS hrS
  have hcnm : c ∉ Ideal.span {K.schur} := by
    intro hx
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hx
    have h := congrArg σ hz
    rw [map_mul, hσf, zero_mul, letterSpecialization_eq_of_notMem_vars v hcS] at h
    exact hc ((IsFractionRing.injective Lambda LambdaField) (by simpa using h))
  have hcoeff : MvPolynomial.pderiv S K.schur = c := by
    rw [he, map_add, Derivation.leibniz, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars hcS,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars hrS]
    simp
  have hminor : (jtMatrix (K.xi ∘ Fin.succ) (K.zeta ∘ Fin.castSucc)).det ∉
      Ideal.span {K.schur} := by
    intro h
    rw [top_derivative_of_schur K hS] at hcoeff
    exact hcnm (hcoeff ▸ Ideal.mul_mem_left _ ((-1 : Lambda) ^ n) h)
  have hrows : valSet (Finset.univ.image (Prof.properRow K)) = profRows K := by
    ext k
    rw [mem_valSet, mem_posSet_properRow]
  have hcols : valSet (Finset.univ.image (Prof.properCol K)) = profCols K := by
    ext k
    rw [mem_valSet, mem_posSet_properCol]
  apply entries_floc_of_padded hf (Prof.isPaddedInverse_properPaddedInverse K)
  rwa [hrows, hcols, bd_profile_proper]

private theorem profile_input_low_of_cut {n p : ℕ} {S : ℕ+} (K : Profile n)
    (hcut : Bal (profRows K) (profCols K) p) (hp : p ≤ Prof.span K + 1) (hpS : p ≤ (S : ℕ)) :
    ∀ d < p, LetterFree S
      (coeff d (unitU (Prof.span K) (Prof.properPaddedInverse K) jtSeries)) := by
  have hrows : valSet (Finset.univ.image (Prof.properRow K)) = profRows K := by
    ext k
    rw [mem_valSet, mem_posSet_properRow]
  have hcols : valSet (Finset.univ.image (Prof.properCol K)) = profCols K := by
    ext k
    rw [mem_valSet, mem_posSet_properCol]
  refine incident_input_low_of_cut (Prof.isPaddedInverse_properPaddedInverse K)
    (Prof.properPadded_zero_notMem K) hp hpS ?_
  rw [hrows, hcols]
  exact hcut

private theorem transport_unit_input {m n : ℕ} (e : m = n)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    unitU n (e ▸ L) jtSeries = unitU m L jtSeries := by cases e; rfl

/-- A balanced cut beyond the head width in both readings makes every weight coordinate low. -/
theorem cell_weight_low_of_cuts {n p w : ℕ} {S : ℕ+} (K : Profile n)
    (hw : w < p) (hp : p ≤ Prof.span K + 1) (hpS : p ≤ (S : ℕ))
    (hcut : Bal (profRows K) (profCols K) p)
    (hcutTurn : Bal (profRows K.rotate) (profCols K.rotate) p) :
    ∀ i, LetterFree S
      (headCoefficientWeight (properWeight (Prof.properPaddedInverse K) jtSeries) w i) := by
  let U := unitU (Prof.span K) (Prof.properPaddedInverse K) jtSeries
  let V := unitU (Prof.span K) (antiT (Prof.properPaddedInverse K)) jtSeries
  have hU : ∀ d < p, LetterFree S (coeff d U) := profile_input_low_of_cut K hcut hp hpS
  have hV : ∀ d < p, LetterFree S (coeff d V) := by
    have h := profile_input_low_of_cut K.rotate hcutTurn (by rwa [operator_span_rotate]) hpS
    unfold V
    rw [← proper_padded_inverse_rotate K, transport_unit_input]
    exact h
  have hH : ∀ d < p, LetterFree S (coeff d jtSeries) := by
    intro d hd
    rw [jtSeries, PowerSeries.coeff_mk]
    refine ⟨hh d, 1, ?_, by simp, one_ne_zero, by simp⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd₀
    · simp [hh_zero]
    · let t : ℕ+ := ⟨d, hd₀⟩
      rw [show (d : ℤ) = (t : ℤ) from rfl, hh_pnat, MvPolynomial.vars_X]
      exact fun he => by
        have he' := congrArg (fun x : ℕ+ => (x : ℕ)) (Finset.mem_singleton.mp he)
        change (S : ℕ) = d at he'
        omega
  have hlow := incident_product_low hH (incident_product_low hU hV)
  intro i
  change LetterFree S (coeff (w - i.val) (jtSeries * (U * V)))
  exact hlow _ (by omega)

private theorem regular_of_small {f : Lambda} {x : LambdaField} (hx : FSmall f x) : FLoc f x := by
  obtain ⟨a, b, _, hb, he⟩ := hx
  exact ⟨a, b, hb, he⟩

/-- A full-degree congruence for an interior source match and low head blocks give the free-first
action. The source mark supplies the two cell cuts and hence the low weight. -/
theorem free_first_of_interior_small {a b c p : ℕ} {ω : MarkedInner}
    (E : Profile a) (H : Profile b) (K : Profile c) (hω : ω.IsLegal) (hpω : ω.period = p)
    (hE : E.schur = cellSchur ω.E) (hKs : K.schur = cellSchur ω.E)
    (hH : p + ω.width < Prof.span H)
    (lowH : ∀ i j, LetterFree (p + ω.width).toPNat' (head H p ω.width i j))
    (lowK : ∀ i j, LetterFree (p + ω.width).toPNat' (head K p ω.width i j))
    (hsmall : ∀ d ≤ p + ω.width, FSmall K.schur
      (coeff d (gOf (Prof.span E) jtSeries (Prof.properPaddedInverse E)) -
        coeff d (unitU (Prof.span H) (Prof.properPaddedInverse H) jtSeries *
          unitU (Prof.span K) (antiT (Prof.properPaddedInverse K)) jtSeries))) :
    ∀ u, ClosedPath.rho
      (headCoefficientWeight (properWeight (Prof.properPaddedInverse K) jtSeries) ω.width) u = 0 →
      head H p ω.width *ᵥ u = head K p ω.width *ᵥ u := by
  let w := ω.width
  have hp : 0 < p := by have := hω.period_pos; rw [hpω] at this; omega
  have hw : w < p := by
    have h := hω.2.2.1.2
    change (w : ℤ) < ω.period at h
    rw [hpω] at h
    exact_mod_cast h
  obtain ⟨hK, hcut, hcutTurn⟩ := cell_mate_cuts_of_source_mark K hω hpω hKs
  have hEK : E.schur = K.schur := hE.trans hKs.symm
  let S := (p + w).toPNat'
  have hS : (S : ℕ) = Prof.span K := by
    rw [hK]
    simp [S, Nat.toPNat']
    omega
  obtain ⟨c, r, hc, hcS, hrS, hform, hχ⟩ := profile_cell_normal K hS
  have hf := (irreducible_schur _ K).prime
  let v := -(algebraMap Lambda LambdaField r / algebraMap Lambda LambdaField c)
  let σ := letterSpecialization S v
  have hd := cell_normal_denominators hf hform hc hcS hrS
  let A := unitU (Prof.span K) (Prof.properPaddedInverse K) jtSeries
  let B := unitU (Prof.span H) (Prof.properPaddedInverse H) jtSeries
  let V := unitU (Prof.span K) (antiT (Prof.properPaddedInverse K)) jtSeries
  let F := gOf (Prof.span E) jtSeries (Prof.properPaddedInverse E)
  have hL := cell_input_entries_regular K hS hc hcS hrS hform
  have hA : LocSeries K.schur (p + w) A := by
    rw [← hK]
    exact locSeries_unitU_of_entries hf hL
  have hV : LocSeries K.schur (p + w) V := by
    rw [← hK]
    exact locSeries_unitU_of_entries hf (fun i j => hL _ _)
  have hpair : Through (p + w) F (A * V) :=
    fun d hd' => cell_incident_product_of_schur_eq E K hEK d (by rw [hK]; exact hd')
  have hF : LocSeries K.schur (p + w) F := fun d hd' =>
    (hpair d hd').symm ▸ LocSeries.mul hf hA hV d hd'
  have hM : LocSeries K.schur (p + w) (B * V) := by
    intro d hd'
    have hx : FLoc K.schur (coeff d F - coeff d (B * V)) := regular_of_small (hsmall d hd')
    convert FLoc.add hf (hF d hd') (FLoc.neg hx) using 1
    ring
  have hV0 : constantCoeff V = 1 := by
    apply constantCoeff_unitU
    intro i
    rw [antiT_apply]
    exact (Prof.isPaddedInverse_properPaddedInverse K).col_eq_zero _ _ (by
      simpa using Prof.properPadded_last_notMem K)
  have heV : B * V * V⁻¹ = B := by
    rw [mul_assoc, PowerSeries.mul_inv_cancel _ (by rw [hV0]; exact one_ne_zero), mul_one]
  have hB : LocSeries K.schur (p + w) B :=
    heV ▸ LocSeries.mul hf hM (LocSeries.inv hf hV hV0)
  obtain ⟨Q, hQ, hrelation⟩ := regular_cell_cofactor_of_small hf hform hc hcS hrS hχ hsmall
  have formχ := hχ.trans (show _ = algebraMap Lambda LambdaField (c * MvPolynomial.X S + r) /
    algebraMap Lambda LambdaField c by rw [← hform])
  obtain ⟨hm, hzero⟩ := cell_monic_specializes_zero hc hcS hrS formχ
  have lowρ := cell_weight_low_of_cuts (S := S) K hw (by omega) (by omega) hcut hcutTurn
  exact free_first_of_interior_cofactor E H K hEK hK hH hp (NormalReadout.ofEvaluation σ) Q
    (fun d hd' => regular_of_fLoc σ hd (hB d hd'))
    (fun d hd' => regular_of_fLoc σ hd (hV d hd'))
    hQ hm hzero (fun i j => low_of_letterFree v (lowH i j))
    (fun i j => low_of_letterFree v (lowK i j)) (fun i => low_of_letterFree v (lowρ i)) hrelation

end SkewRestorationTensor.CellAdmission
