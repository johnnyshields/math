/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/LetterFreeSolve.lean (solution of a letter-free system)
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyFreeHead.lean (padded inverse and head block letter-freeness)
import SkewRestorationTensor.CellBorderCofactor
import SkewRestorationClock.Domino.WordCut
import SkewRestorationClock.Grid.ComponentLocalization
import SkewRestorationClock.Operators.HeadBlocks
import SkewRestorationClock.Ribbon.WindowHH

/-!
# The two head matrices of the free first head lie in the low field

Formalizes the inputs of `shields-2026-skew-restoration-tensor.tex#eq:free-first` in
`shields-2026-skew-restoration-tensor.tex#lem:cell` (`shields-2026-skew-restoration-tensor.tex#subsec:cell`): "The matrices and the basis use only letters through `w < S`".

For a proper profile `P` with the cut before `p` and a cut at the end of the head window
`[p, p + w]`, the principal block of the proper projection is
`M_{1/U} L[J,J] M_{HU}` with the local block `L[J,J]` the padded inverse of the Toeplitz square of
the window.  Its entries and the low coefficients of `U` lie in the quotients of polynomials free
of the top letter `h_S`, `S = p + w`.

* `letterFree_padded`: every entry of a padded inverse of `M_𝓗` whose input seats lie below
  `S` is free of `h_S`.  This is the cropped selected inverse over the subfield.
* `head_letterFree_of_cuts`: the first head block `head P p w` has such entries given the cut
  before `p` and the end cut `p + w + 1` of the selected inverse.
* `cell_head_letterFree`: for a cell mate `K` of span `p + w` the end cut is automatic, so
  `head K p w` is free of `h_S` given only the cut before `p` that
  `cell_mate_cuts_of_source_mark` supplies.
* `free_first_of_interior_cuts`: `CellAdmission.free_first_of_interior_small` with `lowK`
  discharged and `lowH` replaced by the flag cuts of the parent mate before `p` and before
  `p + w + 1`.

Sorry-free.
-/

namespace SkewRestorationTensor.CellWideGap

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Grid SkewRestorationClock.Ribbon SkewRestorationClock.Words
  PowerSeries Matrix NeutralContinuation SkewRestorationTensor.CellAdmission

section Algebra

variable {S : ℕ+}

theorem lf_zero : LetterFree S 0 :=
  ⟨0, 1, by simp, by simp, one_ne_zero, by simp⟩

theorem lf_one : LetterFree S 1 :=
  ⟨1, 1, by simp, by simp, one_ne_zero, by simp⟩

theorem lf_neg {x : LambdaField} (hx : LetterFree S x) : LetterFree S (-x) := by
  obtain ⟨a, b, ha, hb, hb0, e⟩ := hx
  refine ⟨-a, b, by simpa only [MvPolynomial.vars_neg] using ha, hb, hb0, ?_⟩
  rw [map_neg, neg_mul, e]

theorem lf_add {x y : LambdaField} (hx : LetterFree S x) (hy : LetterFree S y) :
    LetterFree S (x + y) := by
  obtain ⟨a, b, ha, hb, hb0, e⟩ := hx
  obtain ⟨c, d, hc, hd, hd0, f⟩ := hy
  refine ⟨a * d + c * b, b * d, free_add (free_mul ha hd) (free_mul hc hb),
    free_mul hb hd, mul_ne_zero hb0 hd0, ?_⟩
  simp only [map_add, map_mul]
  linear_combination (algebraMap Lambda LambdaField d) * e + (algebraMap Lambda LambdaField b) * f

theorem lf_sub {x y : LambdaField} (hx : LetterFree S x) (hy : LetterFree S y) :
    LetterFree S (x - y) := by
  rw [sub_eq_add_neg]
  exact lf_add hx (lf_neg hy)

theorem lf_mul {x y : LambdaField} (hx : LetterFree S x) (hy : LetterFree S y) :
    LetterFree S (x * y) := by
  obtain ⟨a, b, ha, hb, hb0, e⟩ := hx
  obtain ⟨c, d, hc, hd, hd0, f⟩ := hy
  refine ⟨a * c, b * d, free_mul ha hc, free_mul hb hd, mul_ne_zero hb0 hd0, ?_⟩
  simp only [map_mul]
  linear_combination (y * algebraMap Lambda LambdaField d) * e +
    (algebraMap Lambda LambdaField a) * f

theorem lf_inv {x : LambdaField} (hx : LetterFree S x) : LetterFree S x⁻¹ := by
  by_cases h0 : x = 0
  · rw [h0, _root_.inv_zero]; exact lf_zero
  obtain ⟨a, b, ha, hb, hb0, e⟩ := hx
  have ha0 : algebraMap Lambda LambdaField a ≠ 0 := by
    rw [← e]; exact mul_ne_zero h0 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hb0)
  have ha0' : a ≠ 0 := fun h => ha0 (by rw [h, map_zero])
  refine ⟨b, a, hb, ha, ha0', ?_⟩
  rw [← e]
  field_simp

theorem lf_sum {ι : Type*} (s : Finset ι) (g : ι → LambdaField)
    (h : ∀ i ∈ s, LetterFree S (g i)) : LetterFree S (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lf_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lf_add (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The quotients of polynomials free of `h_S`, as a subfield of `Frac Λ`. -/
def letterFreeField (S : ℕ+) : Subfield LambdaField where
  carrier := {x | LetterFree S x}
  zero_mem' := lf_zero
  one_mem' := lf_one
  add_mem' := fun hx hy => lf_add hx hy
  neg_mem' := fun hx => lf_neg hx
  mul_mem' := fun hx hy => lf_mul hx hy
  inv_mem' := fun _ hx => lf_inv hx

/-- A solution of a system with entries free of `h_S` and independent columns is free of `h_S`. -/
theorem lf_solution {ι E : Type*} [Fintype ι] [Fintype E] (M : Matrix E ι LambdaField)
    (hM : ∀ e i, LetterFree S (M e i)) (hinj : Function.Injective M.mulVec)
    {b : E → LambdaField} (hb : ∀ e, LetterFree S (b e))
    {x : ι → LambdaField} (hx : M.mulVec x = b) (i : ι) : LetterFree S (x i) := by
  classical
  let Q := letterFreeField S
  let MQ : Matrix E ι Q := Matrix.of fun e i => ⟨M e i, hM e i⟩
  let bQ : E → Q := fun e => ⟨b e, hb e⟩
  have hval : ∀ v : ι → Q, ∀ e, ((MQ.mulVec v) e : LambdaField) =
      M.mulVec (fun i => (v i : LambdaField)) e := by
    intro v e
    simp [Matrix.mulVec, dotProduct, MQ]
  have hker : LinearMap.ker (Matrix.mulVecLin MQ) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro v w hvw
    have h1 : M.mulVec (fun i => (v i : LambdaField)) =
        M.mulVec (fun i => (w i : LambdaField)) := by
      funext e
      rw [← hval, ← hval]
      exact congrArg (fun y : E → Q => (y e : LambdaField)) hvw
    have h2 := hinj h1
    funext i
    exact Subtype.ext (congrFun h2 i)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.mulVecLin MQ) hker
  set N : Matrix ι E Q := LinearMap.toMatrix' g with hN
  have hgN : ∀ v, g v = N.mulVec v := fun v => by
    rw [hN, LinearMap.toMatrix'_mulVec]
  have hleft : ∀ v : ι → Q, N.mulVec (MQ.mulVec v) = v := by
    intro v
    rw [← hgN]
    exact LinearMap.congr_fun hg v
  have hNM : N * MQ = 1 := by
    ext a c
    have := congrFun (hleft (Pi.single c 1)) a
    rw [Matrix.mulVec_mulVec] at this
    rw [Matrix.mulVec_single_one] at this
    simpa [Matrix.col_apply, Pi.single_apply, Matrix.one_apply, eq_comm] using this
  have hxi : (N.mulVec bQ i : LambdaField) = x i := by
    have hb' : ∀ e, b e = ∑ j, M e j * x j := fun e => by
      rw [← hx]; rfl
    have e1 : (N.mulVec bQ i : LambdaField) = ∑ e, (N i e : LambdaField) * b e := by
      simp [Matrix.mulVec, dotProduct, bQ]
    rw [e1]
    simp_rw [hb', Finset.mul_sum]
    rw [Finset.sum_comm]
    have e2 : ∀ j, ∑ e, (N i e : LambdaField) * (M e j * x j) =
        ((N * MQ) i j : LambdaField) * x j := fun j => by
      rw [Matrix.mul_apply]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [MQ, Matrix.of_apply]
      ring
    simp_rw [e2, hNM, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [← hxi]
  exact (N.mulVec bQ i).2

/-- The complete homogeneous coefficients below `S` are free of `h_S`. -/
theorem lf_coeff_jt {i : ℕ} (hi : i < (S : ℕ)) : LetterFree S (coeff i jtSeries) := by
  have h := hh_free_of_lt (t := (i : ℤ)) (b := S) (by exact_mod_cast hi)
  refine ⟨hh (i : ℤ), 1, h, by simp, one_ne_zero, ?_⟩
  simp [jtSeries, coeff_mk]

/-- **Entries of a padded inverse of `M_𝓗` are free of `h_S` when every input seat lies below
`S`.**  The selected square has entries `h_{i - c}` with `i - c < S`; its inverse over the subfield
of the letters free of `h_S` is the padded inverse by uniqueness. -/
theorem letterFree_padded {m : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (hI : ∀ i ∈ I, ((i : Fin (m + 1)) : ℕ) < S)
    (x y : Fin (m + 1)) : LetterFree S (L x y) := by
  classical
  by_cases hx : x ∈ C
  · by_cases hy : y ∈ I
    · let M : Matrix I C LambdaField := Matrix.of fun i c => mulMat m jtSeries i c
      let N : Matrix C I LambdaField := Matrix.of fun c i => L c i
      have hNM : N * M = 1 := by
        ext c c'
        rw [Matrix.mul_apply, Matrix.one_apply]
        have := hL.left c c.2 c' c'.2
        rw [← Finset.sum_coe_sort I] at this
        simp only [N, M, Matrix.of_apply]
        rw [this]
        have e : ((c : Fin (m + 1)) = c') ↔ c = c' := Subtype.ext_iff.symm
        simp only [e]
      have hinj : Function.Injective M.mulVec := by
        intro v v' h
        have := congrArg N.mulVec h
        rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec,
          Matrix.one_mulVec] at this
      have hM : ∀ e i, LetterFree S (M e i) := by
        intro e i
        simp only [M, Matrix.of_apply, mulMat_apply]
        split_ifs with h
        · exact lf_coeff_jt (by have := hI e e.2; omega)
        · exact lf_zero
      have hb : ∀ e : I, LetterFree S ((fun e : I => if (e : Fin (m + 1)) = y then (1 : LambdaField)
          else 0) e) := fun e => by
        simp only; split_ifs
        · exact lf_one
        · exact lf_zero
      exact lf_solution (S := S) M hM hinj (b := fun e : I =>
          if (e : Fin (m + 1)) = y then (1 : LambdaField) else 0) hb
        (x := fun c : C => L c y) (by
          funext e
          simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply]
          have := hL.right e e.2 y hy
          rw [← Finset.sum_coe_sort C] at this
          exact this) ⟨x, hx⟩
    · rw [hL.col_eq_zero x y hy]; exact lf_zero
  · rw [hL.row_eq_zero x hx y]; exact lf_zero

theorem lf_mulMat {w : ℕ} {g : LambdaField⟦X⟧} (hg : ∀ j ≤ w, LetterFree S (coeff j g))
    (i j : Fin (w + 1)) : LetterFree S (mulMat w g i j) := by
  rw [mulMat_apply]
  split_ifs with h
  · exact hg _ (by have := i.2; omega)
  · exact lf_zero

theorem lf_matmul {n : ℕ} {A B : Matrix (Fin n) (Fin n) LambdaField}
    (hA : ∀ i j, LetterFree S (A i j)) (hB : ∀ i j, LetterFree S (B i j)) (i j : Fin n) :
    LetterFree S ((A * B) i j) := by
  rw [Matrix.mul_apply]
  exact lf_sum _ _ fun k _ => lf_mul (hA i k) (hB k j)

/-- Coefficients of the inverse of a unit series through a degree stay in the field. -/
theorem lf_coeff_inv {w : ℕ} {U : LambdaField⟦X⟧} (hU : ∀ j ≤ w, LetterFree S (coeff j U))
    (h0 : constantCoeff U = 1) : ∀ j ≤ w, LetterFree S (coeff j U⁻¹) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    rw [PowerSeries.coeff_inv, h0, inv_one]
    split_ifs
    · exact lf_one
    · rw [neg_one_mul]
      apply lf_neg
      apply lf_sum
      intro q hq
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      split_ifs with hlt
      · exact lf_mul (hU _ (by omega)) (ih _ hlt (by omega))
      · exact lf_zero

end Algebra

section Cuts

variable {n : ℕ} (P : Profile n)

/-- A balanced cut of the selected flags is a cut of the selected inverse. -/
theorem isCut_of_bal {d : ℕ} (hd : Bal (profRows P) (profCols P) d) :
    IsCut (Prof.properPaddedInverse P) d := by
  apply isCut_of_hAt
  rw [hAt_eq_card]
  unfold Bal below at hd
  dsimp only
  omega

/-- A balanced cut of the selected flags at a height one position. -/
theorem bal_of_height_one {d : ℕ} (hd : 0 < d) (hfit : d - 1 < Prof.span P)
    (h : heightB P.cells (d - 1) = 1) : Bal (profRows P) (profCols P) d := by
  have hc := (SkewRestorationClock.Domino.cut_iff_heightB P hfit).mpr h
  have hs (i : ℕ) : i < d ↔ i ≤ d - 1 := by omega
  have h0 : hAt (profRows P, profCols P) d = 0 := by
    rw [hAt_profile]
    simp only [hs, hc, sub_self]
  rw [hAt_eq_card] at h0
  unfold Bal below
  dsimp only at h0
  omega

/-- Every cut at or beyond the end of the selection holds. -/
theorem isCut_of_span_lt {d : ℕ} (hd : Prof.span P + 1 ≤ d) :
    IsCut (Prof.properPaddedInverse P) d := by
  intro k l _ hl
  exact ext_of_ge_right _ (by omega) k

end Cuts

section Head

variable {n : ℕ} (P : Profile n)

private theorem head_input_low {p : ℕ} {S : ℕ+} (hp : p ≤ Prof.span P + 1) (hpS : p ≤ (S : ℕ))
    (hbal : Bal (profRows P) (profCols P) p) :
    ∀ d < p, LetterFree S
      (coeff d (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)) := by
  have hrows : valSet (Finset.univ.image (Prof.properRow P)) = profRows P := by
    ext k
    rw [mem_valSet, mem_posSet_properRow]
  have hcols : valSet (Finset.univ.image (Prof.properCol P)) = profCols P := by
    ext k
    rw [mem_valSet, mem_posSet_properCol]
  refine incident_input_low_of_cut (Prof.isPaddedInverse_properPaddedInverse P)
    (Prof.properPadded_zero_notMem P) hp hpS ?_
  rw [hrows, hcols]
  exact hbal

/-- **The principal block of the proper projection at the first head is free of the pole letter.**
Given the cuts of the selected inverse before the head `[p, p + w]` and after it, the block is
`M_{1/U} L[J,J] M_{HU}` with every factor in the field of the letters through `w < S`. -/
theorem head_letterFree_of_cuts {p w : ℕ} {S : ℕ+} (hw : w < p) (hpS : p ≤ (S : ℕ))
    (hwin : p + (w + 1) ≤ Prof.span P + 1)
    (hbal : Bal (profRows P) (profCols P) p)
    (hc2 : IsCut (Prof.properPaddedInverse P) (p + (w + 1))) :
    ∀ i j, LetterFree S (head P p w i j) := by
  intro i j
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  have hc1 : IsCut (Prof.properPaddedInverse P) p := isCut_of_bal P hbal
  have hU : ∀ d ≤ w, LetterFree S
      (coeff d (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)) := fun d hd =>
    head_input_low P (by omega) hpS hbal d (by omega)
  have hU0 := Prof.unitU_zero P
  have hhead : head P p w =
      mulMat w (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)⁻¹ *
        blk (Prof.properPaddedInverse P) p p (w + 1) *
        mulMat w (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) :=
    blk_projOpOf (Prof.properPaddedInverse P) jtSeries _ hwin hc1 hc2
  rw [hhead]
  have hLb := isPaddedInverse_blk hL hwin hc1 hc2
  have h1 := fun x y => lf_mulMat (lf_coeff_inv hU hU0) x y
  have h2 : ∀ x y, LetterFree S (blk (Prof.properPaddedInverse P) p p (w + 1) x y) :=
    fun x y => letterFree_padded hLb (fun a ha => by
      have := a.2
      omega) x y
  have h3 : ∀ x y, LetterFree S (mulMat w (jtSeries * unitU (Prof.span P)
      (Prof.properPaddedInverse P) jtSeries) x y) :=
    lf_mulMat (fun d hd => by
      rw [PowerSeries.coeff_mul]
      apply lf_sum
      intro q hq
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      exact lf_mul (lf_coeff_jt (by omega)) (hU _ (by omega)))
  exact lf_matmul (lf_matmul h1 h2) h3 i j

/-- **The terminal head of a cell mate is free of the pole letter.** The end cut of a cell of span
`p + w` holds trivially, so only the cut before `p` is used. -/
theorem cell_head_letterFree {p w : ℕ} {S : ℕ+} (hw : w < p) (hpS : p ≤ (S : ℕ))
    (hK : Prof.span P = p + w) (hbal : Bal (profRows P) (profCols P) p) :
    ∀ i j, LetterFree S (head P p w i j) :=
  head_letterFree_of_cuts P hw hpS (by omega) hbal (isCut_of_span_lt P (by omega))

end Head

/-- **`CellAdmission.free_first_of_interior_small` with the low-field head hypotheses replaced by
flag cuts.**  `lowK` is derived from the two source-mark cuts of the cell mate.  `lowH` follows
from the cut of the parent mate `H` before `p` and before `p + w + 1`.  The congruence `hsmall`
and these two flag cuts are the remaining inputs. -/
theorem free_first_of_interior_cuts {a b c p : ℕ} {ω : MarkedInner}
    (E : Profile a) (H : Profile b) (K : Profile c) (hω : ω.IsLegal) (hpω : ω.period = p)
    (hE : E.schur = cellSchur ω.E) (hKs : K.schur = cellSchur ω.E)
    (hH : p + ω.width < Prof.span H)
    (hHp : Bal (profRows H) (profCols H) p)
    (hHend : Bal (profRows H) (profCols H) (p + ω.width + 1))
    (hsmall : ∀ d ≤ p + ω.width, FSmall K.schur
      (coeff d (gOf (Prof.span E) jtSeries (Prof.properPaddedInverse E)) -
        coeff d (unitU (Prof.span H) (Prof.properPaddedInverse H) jtSeries *
          unitU (Prof.span K) (antiT (Prof.properPaddedInverse K)) jtSeries))) :
    ∀ u, ClosedPath.rho
      (headCoefficientWeight (properWeight (Prof.properPaddedInverse K) jtSeries) ω.width) u = 0 →
      head H p ω.width *ᵥ u = head K p ω.width *ᵥ u := by
  have hp : 0 < p := by have := hω.period_pos; rw [hpω] at this; omega
  have hw : ω.width < p := by
    have h := hω.2.2.1.2
    change (ω.width : ℤ) < ω.period at h
    rw [hpω] at h
    exact_mod_cast h
  obtain ⟨hK, hcut, -⟩ := cell_mate_cuts_of_source_mark K hω hpω hKs
  have hS : (((p + ω.width).toPNat' : ℕ+) : ℕ) = p + ω.width := by
    simp [Nat.toPNat']
    omega
  refine free_first_of_interior_small E H K hω hpω hE hKs hH ?_ ?_ hsmall
  · exact head_letterFree_of_cuts H hw (by omega) (by omega) hHp
      (isCut_of_bal H (by rwa [← add_assoc]))
  · exact cell_head_letterFree K hw (by omega) hK hcut

end SkewRestorationTensor.CellWideGap
