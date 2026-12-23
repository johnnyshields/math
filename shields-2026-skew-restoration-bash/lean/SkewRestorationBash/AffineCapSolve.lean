/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.InclusiveCapProduct

/-!
# The affine solve on the inclusive first cap

For `lem:ordinary-zero-pinch` and `rs:remote-residues`, the actual proper columns have positive
labels and the earlier square keeps every input row up to and including `w`. The raw `h_w`
therefore occurs only in the creation border at a retained row `w`. The coefficient in that raw
is the negative inverse column at that row, with zero in missing output seats. The same
centering parameter is used in both readings and for both originals.
-/

open scoped BigOperators Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe
  (colPos rowPos colPos_pos rowPos_cast rowPos_strictAnti rowPos_sub_colPos properMatrixOf
  topVecOf letterOf letterOf_of_neg letterOf_natCast letterOf_of_nonneg)

local notation "nativeBeta" D => profileBetaDiagram (Sigma.snd (cellProfile D))
local notation "Kphys" => PhysicalCoframeField

/-- The actual matched positions of a directed cap, retaining every flag before `w + 1`. -/
abbrev MarkedCapSeat (D : Diagram) (w : ℕ) := BeforeCut (rowPos (nativeBeta D)) (w + 1)

private noncomputable abbrev capRow (D : Diagram) (w : ℕ) (i : MarkedCapSeat D w) : ℕ :=
  rowPos (nativeBeta D) i.val

private noncomputable abbrev capCol (D : Diagram) (w : ℕ) (j : MarkedCapSeat D w) : ℕ :=
  colPos (nativeBeta D) j.val

/-- The cap matrix using only the physical lower letters. It retains the true unit at zero
and the separate actual row and column labels. -/
noncomputable def markedCapLowerMatrix (D : Diagram) (w : ℕ) :
    Matrix (MarkedCapSeat D w) (MarkedCapSeat D w) (markedCapLowerField w) :=
  cutRawMatrix (markedCapLowerRaw w) (capRow D w) (capCol D w)

private noncomputable def terminalInput (D : Diagram) (w : ℕ) (i : MarkedCapSeat D w) :
    markedCapLowerField w :=
  if capRow D w i = w then 1 else 0

private noncomputable def centeredInput (D : Diagram) (w : ℕ) (α : markedCapLowerField w)
    (i : MarkedCapSeat D w) : markedCapLowerField w :=
  if capRow D w i = w then α else markedCapLowerRaw w (capRow D w i)

private noncomputable def flagPoly {ι K : Type*} [Fintype ι] [CommRing K]
    (pos : ι → ℕ) (v : ι → K) : K[X] :=
  ∑ i, monomial (pos i) (v i)

private theorem flagPoly_map {ι K L : Type*} [Fintype ι] [CommRing K] [CommRing L]
    (f : K →+* L) (pos : ι → ℕ) (v : ι → K) :
    (flagPoly pos v).map f = flagPoly pos (f ∘ v) := by
  simp only [flagPoly, Polynomial.map_sum, Polynomial.map_monomial, Function.comp_apply]

private theorem flagPoly_add_mul {ι K : Type*} [Fintype ι] [CommRing K]
    (pos : ι → ℕ) (a : K) (u v : ι → K) :
    flagPoly pos (fun i => u i + a * v i) = flagPoly pos u + C a * flagPoly pos v := by
  simp only [flagPoly, map_add, ← Polynomial.C_mul_monomial, Finset.sum_add_distrib,
    Finset.mul_sum]

/-- The cap's affine slope is the complete negative inverse applied to the actual terminal
input, with no output coefficient at an absent column. -/
noncomputable def directedMarkedCapSlope (D : Diagram) (w : ℕ) :
    Polynomial (markedCapLowerField w) :=
  flagPoly (capCol D w) (fun j => -((markedCapLowerMatrix D w)⁻¹ *ᵥ terminalInput D w) j)

/-- The cap coframe evaluated at `χ = 0`, that is, `h_w = α`. This does not assert that any
full marked board has been observed at the pole. -/
noncomputable def directedMarkedCapCenter (D : Diagram) (w : ℕ) (α : markedCapLowerField w) :
    Polynomial (markedCapLowerField w) :=
  1 + flagPoly (capCol D w)
    (fun j => -((markedCapLowerMatrix D w)⁻¹ *ᵥ centeredInput D w α) j)

/-- If there is no actual terminal row, the affine slope is zero, regardless of the top
output column. -/
theorem directed_marked_cap_slope_zero_of_absent_row {D : Diagram} {w : ℕ}
    (hrow : ∀ i : MarkedCapSeat D w, capRow D w i ≠ w) : directedMarkedCapSlope D w = 0 := by
  have he : terminalInput D w = 0 := by ext i; simp [terminalInput, hrow i]
  simp [directedMarkedCapSlope, he, flagPoly]

/-- The slope has zero coefficient at every missing output seat, in particular an absent
column `w`. A present terminal input does not change the output flag set. -/
theorem directed_marked_cap_slope_coeff_zero_of_absent_column {D : Diagram} {w n : ℕ}
    (hcol : ∀ j : MarkedCapSeat D w, capCol D w j ≠ n) :
    (directedMarkedCapSlope D w).coeff n = 0 := by
  simp only [directedMarkedCapSlope, flagPoly, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, hcol, ite_false, Finset.sum_const_zero]

/-- A genuine terminal row contributes exactly its negative inverse column; this formula
includes an actual scalar unit at the terminal seat. -/
theorem directed_marked_cap_slope_of_terminal_row {D : Diagram} {w : ℕ}
    (i : MarkedCapSeat D w) (hi : capRow D w i = w) :
    directedMarkedCapSlope D w =
      flagPoly (capCol D w) (fun j => -(markedCapLowerMatrix D w)⁻¹ j i) := by
  have he : terminalInput D w = (fun j => if j = i then 1 else 0) := by
    funext j
    have hj : capRow D w j = w ↔ j = i := by
      exact ⟨fun h => Subtype.ext ((rowPos_strictAnti (nativeBeta D)).injective (h.trans hi.symm)),
        fun h => (congrArg (capRow D w) h).trans hi⟩
    simp only [terminalInput, hj]
  have hcol (j : MarkedCapSeat D w) :
      ((markedCapLowerMatrix D w)⁻¹ *ᵥ terminalInput D w) j = (markedCapLowerMatrix D w)⁻¹ j i := by
    classical
    rw [he, Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  simp only [directedMarkedCapSlope, hcol]

private noncomputable abbrev capIncl (w : ℕ) : markedCapLowerField w →+* Kphys :=
  algebraMap (markedCapLowerField w) Kphys

private theorem marked_cap_lower_raw_map {w : ℕ} {d : ℤ} (hd : d < w) :
    capIncl w (markedCapLowerRaw w d) = letterOf physicalCoframeLetters d := by
  rcases lt_trichotomy d 0 with h | rfl | h
  · simp [markedCapLowerRaw, show ¬ (0 < d ∧ d < w) by omega,
      show d ≠ 0 by omega, letterOf_of_neg _ h]
  · change capIncl w (markedCapLowerRaw w 0) = physicalCoframeLetters 0
    simp [markedCapLowerRaw]
  · rw [markedCapLowerRaw, dite_eq_left ⟨h, hd⟩, letterOf_of_nonneg _ h.le]
    rfl

/-- The lower-field cap matrix maps to the same restricted square in the physical field. -/
theorem marked_cap_matrix_map (D : Diagram) (w : ℕ) :
    (markedCapLowerMatrix D w).map (capIncl w) =
      (properMatrixOf physicalCoframeLetters (nativeBeta D)).toSquareBlockProp
        (fun i => rowPos (nativeBeta D) i < w + 1) := by
  apply Matrix.ext
  intro i j
  change capIncl w (markedCapLowerRaw w ((capRow D w i : ℤ) - capCol D w j)) =
    letterOf physicalCoframeLetters
      ((nativeBeta D).row i.val.succ - (nativeBeta D).col j.val.castSucc)
  rw [← rowPos_sub_colPos]
  apply marked_cap_lower_raw_map
  have hi := i.property
  have hj := colPos_pos (nativeBeta D) j.val
  change capRow D w i < w + 1 at hi
  change 0 < capCol D w j at hj
  omega

private theorem map_cap_inverse {ι K L : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Field L]
    (f : K →+* L) (A : Matrix ι ι K) : (A⁻¹).map f = (A.map f)⁻¹ := by
  change f.mapMatrix A⁻¹ = (f.mapMatrix A)⁻¹
  symm
  rw [Matrix.inv_def, Matrix.inv_def, ← RingHom.map_adjugate, ← RingHom.map_det]
  ext i j
  simp [Ring.inverse_eq_inv']

/-- Split the actual exterior cap column into its centered value and terminal input. -/
theorem marked_cap_border_split (D : Diagram) (w : ℕ) (α : markedCapLowerField w) :
    (topVecOf physicalCoframeLetters (nativeBeta D) ∘ Subtype.val : MarkedCapSeat D w → Kphys) =
      (capIncl w ∘ centeredInput D w α) +
        (physicalCoframeLetters w - capIncl w α) • (capIncl w ∘ terminalInput D w) := by
  funext i
  change letterOf physicalCoframeLetters
      ((nativeBeta D).row i.val.succ - (nativeBeta D).col (Fin.last _)) =
    capIncl w (centeredInput D w α i) +
      (physicalCoframeLetters w - capIncl w α) * capIncl w (terminalInput D w i)
  rw [← rowPos_cast, letterOf_natCast]
  change physicalCoframeLetters (capRow D w i) = _
  by_cases hi : capRow D w i = w
  · simp only [centeredInput, terminalInput, hi, ite_true, map_one, mul_one]
    ring
  · have hil : capRow D w i < w := by
      have hi₀ := i.property
      change capRow D w i < w + 1 at hi₀
      omega
    simp only [centeredInput, terminalInput, hi, ite_false, map_zero, mul_zero, add_zero]
    rw [marked_cap_lower_raw_map (by omega : (capRow D w i : ℤ) < w), letterOf_natCast]

private theorem ordinary_raw_coframe_map_eval (w : ℕ) (α : markedCapLowerField w)
    (R d : Polynomial (markedCapLowerField w)) :
    (ordinaryRawCoframe α R d).map (markedCapRawEval w) = R.map (capIncl w) +
      C (physicalCoframeLetters w - capIncl w α) * d.map (capIncl w) := by
  have hC : (markedCapRawEval w).comp Polynomial.C = capIncl w := by
    ext c
    exact Polynomial.aeval_C (physicalCoframeLetters w) c
  have hα : markedCapRawEval w (C α) = capIncl w α :=
    Polynomial.aeval_C (physicalCoframeLetters w) α
  have hX : markedCapRawEval w X = physicalCoframeLetters w := Polynomial.aeval_X _
  simp only [ordinaryRawCoframe, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_sub, Polynomial.map_map, hC, hα, hX, Polynomial.C_sub]
  ring

/-- The complete earlier-square physical coframe evaluates exactly to its affine presentation.
The same statement applies to a whole-turned reading, with the same center `α`. At a genuine
first cut this produces the affine factor required by `lem:ordinary-zero-pinch`. -/
theorem directed_marked_cap_affine (D : Diagram) (w : ℕ) (α : markedCapLowerField w) :
    (ordinaryRawCoframe α (directedMarkedCapCenter D w α) (directedMarkedCapSlope D w)).map
      (markedCapRawEval w) = directedMarkedCap D w := by
  let A := markedCapLowerMatrix D w
  let T := (properMatrixOf physicalCoframeLetters (nativeBeta D)).toSquareBlockProp
    (fun i => rowPos (nativeBeta D) i < w + 1)
  let b : MarkedCapSeat D w → Kphys := topVecOf physicalCoframeLetters (nativeBeta D) ∘ Subtype.val
  let c := centeredInput D w α
  let e := terminalInput D w
  let a := physicalCoframeLetters w - capIncl w α
  have hm : (A⁻¹).map (capIncl w) = T⁻¹ := by rw [map_cap_inverse, marked_cap_matrix_map]
  have hb : b = (capIncl w ∘ c) + a • (capIncl w ∘ e) := marked_cap_border_split D w α
  have hc (v : MarkedCapSeat D w → markedCapLowerField w) (i : MarkedCapSeat D w) :
      capIncl w (-(A⁻¹ *ᵥ v) i) = -(T⁻¹ *ᵥ (capIncl w ∘ v)) i := by
    rw [map_neg, RingHom.map_mulVec, hm]
  have hvec : (fun i => -(T⁻¹ *ᵥ b) i) =
      fun i => capIncl w (-(A⁻¹ *ᵥ c) i) + a * capIncl w (-(A⁻¹ *ᵥ e) i) := by
    funext i
    rw [hb, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [hc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [ordinary_raw_coframe_map_eval]
  change (1 + flagPoly (capCol D w) (fun i => -(A⁻¹ *ᵥ c) i)).map (capIncl w) +
      C a * (flagPoly (capCol D w) (fun i => -(A⁻¹ *ᵥ e) i)).map (capIncl w) = _
  rw [Polynomial.map_add, Polynomial.map_one, flagPoly_map, flagPoly_map]
  unfold directedMarkedCap cellCoframeBeforeCut coframeBeforeCut
  simp only [Polynomial.C_mul_X_pow_eq_monomial]
  change (1 + flagPoly (capCol D w) (capIncl w ∘ fun i => -(A⁻¹ *ᵥ c) i)) +
    C a * flagPoly (capCol D w) (capIncl w ∘ fun i => -(A⁻¹ *ᵥ e) i) =
    1 + flagPoly (capCol D w) (fun i => -(T⁻¹ *ᵥ b) i)
  rw [hvec, flagPoly_add_mul, ← add_assoc]
  rfl

/-- The entire affine product of both actual cap solves is common through the inclusive width.
The source and mate here use the same shifted raw, without comparing the individual slopes. -/
theorem inclusive_actual_affine_cap_product {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    {w : ℕ} (hw₀ : 0 < w) (hw : w < span F)
    (hFl : hwd F w = 1) (hFr : hwd (rotate F) w = 1)
    (hHl : hwd H w = 1) (hHr : hwd (rotate H) w = 1)
    (α : markedCapLowerField w) :
    ∀ n ≤ w,
      (ordinaryRawCoframe α (directedMarkedCapCenter F w α) (directedMarkedCapSlope F w) *
        ordinaryRawCoframe α (directedMarkedCapCenter (rotate F) w α)
          (directedMarkedCapSlope (rotate F) w)).coeff n =
      (ordinaryRawCoframe α (directedMarkedCapCenter H w α) (directedMarkedCapSlope H w) *
        ordinaryRawCoframe α (directedMarkedCapCenter (rotate H) w α)
          (directedMarkedCapSlope (rotate H) w)).coeff n :=
  inclusive_affine_cap_product_of_cellSchur_eq hF hH hwhole hw₀ hw hFl hFr hHl hHr α
    (directed_marked_cap_affine F w α) (directed_marked_cap_affine (rotate F) w α)
    (directed_marked_cap_affine H w α) (directed_marked_cap_affine (rotate H) w α)

private theorem directed_slope_reindex {D : Diagram} {w : ℕ} {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J]
    (er : MarkedCapSeat D w ≃ I) (ec : MarkedCapSeat D w ≃ J)
    (row : I → ℤ) (col : J → ℤ)
    (hr : ∀ i, (capRow D w i : ℤ) = row (er i))
    (hc : ∀ j, (capCol D w j : ℤ) = col (ec j))
    (B : Matrix J I (markedCapLowerField w))
    (hB : B * (Matrix.of fun i j => markedCapLowerRaw w (row i - col j)) = 1) :
    directedMarkedCapSlope D w = flagPoly (fun j => (col j).toNat)
      (fun j => -(B *ᵥ (fun i => if row i = w then 1 else 0)) j) := by
  classical
  let A : Matrix I J (markedCapLowerField w) :=
    Matrix.of fun i j => markedCapLowerRaw w (row i - col j)
  let v : I → markedCapLowerField w := fun i => if row i = w then 1 else 0
  have hA : markedCapLowerMatrix D w = A.submatrix er ec := by
    apply Matrix.ext
    intro i j
    change markedCapLowerRaw w ((capRow D w i : ℤ) - capCol D w j) =
      markedCapLowerRaw w (row (er i) - col (ec j))
    rw [hr i, hc j]
  have hleft : B.submatrix ec er * markedCapLowerMatrix D w = 1 := by
    rw [hA, Matrix.submatrix_mul_equiv, show B * A = 1 from hB, Matrix.submatrix_one_equiv]
  have hv : terminalInput D w ∘ er.symm = v := by
    funext i
    have hi := hr (er.symm i)
    rw [er.apply_symm_apply] at hi
    have he : capRow D w (er.symm i) = w ↔ row i = w := by omega
    simp only [Function.comp_apply, terminalInput, he, v]
  unfold directedMarkedCapSlope flagPoly
  rw [Matrix.inv_eq_left_inv hleft, Matrix.submatrix_mulVec_equiv, hv,
    ← ec.sum_comp (fun j => monomial (col j).toNat (-(B *ᵥ v) j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply]
  rw [← hc j, Int.toNat_natCast]

private theorem flag_poly_one_hot {I J K : Type*} [Fintype I] [Fintype J]
    [Field K] (B : Matrix J I K) (row : I → ℤ) (col : J → ℕ) (w : ℤ)
    (i : I) (hi : ∀ j, row j = w ↔ j = i) :
    flagPoly col (fun j => -(B *ᵥ (fun k => if row k = w then 1 else 0)) j) =
      ∑ j, monomial (col j) (-B j i) := by
  classical
  have hcol (j : J) : (B *ᵥ (fun k => if row k = w then 1 else 0)) j = B j i := by
    simp only [Matrix.mulVec, dotProduct, hi]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  simp only [flagPoly, hcol]

private theorem flag_poly_no_hot {I J K : Type*} [Fintype I] [Fintype J] [Field K]
    (B : Matrix J I K) (row : I → ℤ) (col : J → ℕ) (w : ℤ)
    (h : ∀ i, row i ≠ w) :
    flagPoly col (fun j => -(B *ᵥ (fun k => if row k = w then 1 else 0)) j) = 0 := by
  have he : (fun k => if row k = w then (1 : K) else 0) = 0 := by
    funext i
    simp [h i]
  simp [he, flagPoly]

/-- Literal row and column matches identify the source lower slope with the same inverse
column in the source's full first cap solve. -/
theorem directed_marked_cap_slope_eq_ordinary {D : Diagram} {w : ℕ} {rows cols : Finset ℤ}
    (er : MarkedCapSeat D w ≃ rows) (ec : MarkedCapSeat D w ≃ cols)
    (hr : ∀ i, (capRow D w i : ℤ) = (er i : ℤ))
    (hc : ∀ j, (capCol D w j : ℤ) = (ec j : ℤ))
    (B : Matrix cols rows (markedCapLowerField w))
    (hB : B * ordinaryCapMatrix (markedCapLowerRaw w) rows cols = 1) :
    directedMarkedCapSlope D w = ordinaryTerminalSlope B w := by
  rw [directed_slope_reindex er ec (fun i => (i : ℤ)) (fun j => (j : ℤ)) hr hc B hB]
  unfold ordinaryTerminalSlope
  by_cases h : (w : ℤ) ∈ rows
  · rw [dite_eq_left h]
    apply flag_poly_one_hot
    intro i
    exact ⟨fun he => Subtype.ext he, fun he => congrArg Subtype.val he⟩
  · rw [dite_eq_right h]
    apply flag_poly_no_hot
    exact fun i he => h (he ▸ i.property)

/-- The opposite directed slope is the transpose inverse at the reflected terminal input,
using the true original forward column zero if that column is retained. -/
theorem directed_marked_cap_slope_eq_reflected {D : Diagram} {w : ℕ} {rows cols : Finset ℤ}
    (er : MarkedCapSeat D w ≃ cols) (ec : MarkedCapSeat D w ≃ rows)
    (hr : ∀ i, (capRow D w i : ℤ) = (w : ℤ) - (er i : ℤ))
    (hc : ∀ j, (capCol D w j : ℤ) = (w : ℤ) - (ec j : ℤ))
    (B : Matrix cols rows (markedCapLowerField w))
    (hB : B * ordinaryCapMatrix (markedCapLowerRaw w) rows cols = 1) :
    directedMarkedCapSlope D w = ordinaryReflectedSlope B w := by
  let A := ordinaryCapMatrix (markedCapLowerRaw w) rows cols
  have hAB : A * B = 1 := (Matrix.mul_eq_one_comm_of_equiv (ec.symm.trans er)).mpr hB
  have hAt : Aᵀ = Matrix.of (fun (i : cols) (j : rows) =>
      markedCapLowerRaw w (((w : ℤ) - (i : ℤ)) - ((w : ℤ) - (j : ℤ)))) := by
    apply Matrix.ext
    intro i j
    change markedCapLowerRaw w ((j : ℤ) - i) =
      markedCapLowerRaw w (((w : ℤ) - (i : ℤ)) - ((w : ℤ) - (j : ℤ)))
    congr 1
    omega
  have hBt : Bᵀ * Aᵀ = 1 := by
    rw [← Matrix.transpose_mul, hAB, Matrix.transpose_one]
  rw [hAt] at hBt
  rw [directed_slope_reindex er ec (fun i => (w : ℤ) - i) (fun j => (w : ℤ) - j)
    hr hc Bᵀ hBt]
  unfold ordinaryReflectedSlope
  by_cases h : (0 : ℤ) ∈ cols
  · rw [dite_eq_left h]
    apply flag_poly_one_hot
    intro i
    refine ⟨fun he => Subtype.ext ?_, fun he => by subst i; simp⟩
    change (i : ℤ) = 0
    omega
  · rw [dite_eq_right h]
    apply flag_poly_no_hot
    intro i hi
    have he : (i : ℤ) = 0 := by omega
    exact h (he ▸ i.property)

open SkewRibbonPeriod.Response (flagI flagC)

local notation "lowRows[" W "," s "]" => Finset.erase (ordinaryFullRows W) s
local notation "lowCols[" W "]" => Finset.erase (ordinaryFullCols W) 0
local notation "highRows[" W "]" => Finset.erase (ordinaryFullRows W) (span W : ℤ)
local notation "highCols[" W "," t "]" => Finset.erase (ordinaryFullCols W) t

/-- The literal native source cap flags, including both separate lists in the turned reading. -/
structure OrdinarySourceCapLabels (F W : Diagram) (s t : ℤ) where
  /-- Source low cap input labels. -/
  lowRow : MarkedCapSeat F (span W) ≃ lowRows[W,s]
  /-- Source low cap output labels. -/
  lowCol : MarkedCapSeat F (span W) ≃ lowCols[W]
  /-- Source turned cap rows are the original upper cap columns. -/
  highRow : MarkedCapSeat (rotate F) (span W) ≃ highCols[W,t]
  /-- Source turned cap columns are the original upper cap rows. -/
  highCol : MarkedCapSeat (rotate F) (span W) ≃ highRows[W]
  /-- The low input reindexing preserves absolute position. -/
  lowRow_pos : ∀ i, (capRow F (span W) i : ℤ) = (lowRow i : ℤ)
  /-- The low output reindexing preserves absolute position. -/
  lowCol_pos : ∀ i, (capCol F (span W) i : ℤ) = (lowCol i : ℤ)
  /-- The high input reindexing uses the physical reflection. -/
  highRow_pos : ∀ i, (capRow (rotate F) (span W) i : ℤ) = (span W : ℤ) - (highRow i : ℤ)
  /-- The high output reindexing uses the same physical reflection. -/
  highCol_pos : ∀ i, (capCol (rotate F) (span W) i : ℤ) = (span W : ℤ) - (highCol i : ℤ)

/-- Given the transported first cuts and literal source cap flags, the original whole forces
vanishing of the quadratic cap coefficient on both sides. No affine factor equality or live
observation is assumed. The shared lower-field center can in particular be that of `χ_W`. -/
theorem actual_nonspanning_quadratic_of_original_whole {F H W : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hW : IsConnectedSkew W) (hw : span W < span F)
    (hFl : hwd F (span W) = 1) (hFr : hwd (rotate F) (span W) = 1)
    (hHl : hwd H (span W) = 1) (hHr : hwd (rotate H) (span W) = 1)
    {s t : ℤ} (hs : s ∈ flagI W) (ht : t ∈ flagC W) (hnon : ¬ OrdinaryZeroSpans W s t)
    (labels : OrdinarySourceCapLabels F W s t)
    (lo : Matrix lowCols[W] lowRows[W,s] (markedCapLowerField (span W)))
    (hi : Matrix highCols[W,t] highRows[W] (markedCapLowerField (span W)))
    (hlo : lo * ordinaryCapMatrix (markedCapLowerRaw (span W)) lowRows[W,s] lowCols[W] = 1)
    (hhi : hi * ordinaryCapMatrix (markedCapLowerRaw (span W)) highRows[W] highCols[W,t] = 1)
    (α : markedCapLowerField (span W)) :
    ∀ n ≤ span W,
      (directedMarkedCapSlope F (span W) * directedMarkedCapSlope (rotate F) (span W)).coeff n =
        0 ∧
      (directedMarkedCapSlope H (span W) * directedMarkedCapSlope (rotate H) (span W)).coeff n =
        0 := by
  have hl := directed_marked_cap_slope_eq_ordinary labels.lowRow labels.lowCol
    labels.lowRow_pos labels.lowCol_pos lo hlo
  have hh := directed_marked_cap_slope_eq_reflected labels.highRow labels.highCol
    labels.highRow_pos labels.highCol_pos hi hhi
  have hleft : (ordinaryRawCoframe α (directedMarkedCapCenter F (span W) α)
      (ordinaryTerminalSlope lo (span W))).map (markedCapRawEval (span W)) =
      directedMarkedCap F (span W) := by
    rw [← hl]
    exact directed_marked_cap_affine F (span W) α
  have hright : (ordinaryRawCoframe α (directedMarkedCapCenter (rotate F) (span W) α)
      (ordinaryReflectedSlope hi (span W))).map (markedCapRawEval (span W)) =
      directedMarkedCap (rotate F) (span W) := by
    rw [← hh]
    exact directed_marked_cap_affine (rotate F) (span W) α
  have hp := nonspanning_zero_quadratic_of_original_whole hF hH hwhole hW hw
    hFl hFr hHl hHr hs ht hnon lo hi hlo hhi α hleft hright
    (directed_marked_cap_affine H (span W) α) (directed_marked_cap_affine (rotate H) (span W) α)
  intro n hn
  simpa only [ordinary_raw_product_quadratic, ← hl, ← hh] using hp n hn

end SkewRestorationBash
