/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2HeadDlog.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Compensation.Comp2HSum
import SkewRestorationClock.Operators.UniqueEndGauge
import SkewRestorationClock.Operators.Motion
import SkewRestorationClock.Ribbon.HeadCuts

/-!
# The logarithmic derivative of a board on a head

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `lem:free-action`, `eq:lifts`): "For a direction `f` starting at or after `p`
... The free square has both cuts".

For a board `L` (padded inverse of the proper square, `0 ∉ C`, last row absent) and a variation `D`
of `H = jtSeries` along `f` (`D H = H f` in the proper degrees), `eq:motion` gives
`U⁻¹ ∂U = -P f` through degree `m` (`partial_log_unit`).  On the head degrees `a0 + j` of a window
with a cut at its end and an input `f` vanishing below `a0`, the vector `(P f)_{J}` is the head block
applied to the head of `f`: `head_vec_eq`.  Hence `dlog_head`: the logarithmic derivative of `U` on
the head degrees is `-(B v)_j` for `B = P[J, J]` and `v` the head of `f` at `a0`.  Each of the four
series of `hsum_of_normal_border` (free square, opposite child, two source ends) is the `U` of a
board, so each derivative input is `dlog_head` for that board together with the identification of
its head block with `P`, `B`, `A'`, `B'` on `R_0`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Windows
  SkewRestorationClock.Grid PowerSeries Matrix

/-- A vector with entries in `Λ`, viewed in `Frac Λ`. -/
noncomputable def lamVec {n : ℕ} (x : Fin n → Lambda) : Fin n → LambdaField := fun i => algebraMap Lambda LambdaField (x i)

theorem exists_lamVec {n : ℕ} (v : Fin n → LambdaField) :
    ∃ (b : Lambda) (x : Fin n → Lambda), b ≠ 0 ∧
      algebraMap Lambda LambdaField b • v = lamVec x := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors Lambda)
    (Finset.univ.image v)
  choose x hx using fun i : Fin n => hb (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i))
  refine ⟨(b : Lambda), x, nonZeroDivisors.coe_ne_zero b, ?_⟩
  funext i
  have := hx i
  simp only [lamVec, Pi.smul_apply, smul_eq_mul]
  rw [this, Algebra.smul_def]

/-- **Linear identities on `R_0` need only be checked on vectors with entries in `Λ`** (clear the
denominators). -/
theorem hsum_of_lamVec {w : ℕ} (W : LambdaField⟦X⟧)
    (P B A' B' : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (h : ∀ x : Fin (w + 1) → Lambda, rhoRow w W ⬝ᵥ lamVec x = 0 →
      P *ᵥ lamVec x + B *ᵥ lamVec x = (A' + B') *ᵥ lamVec x) :
    ∀ v : Fin (w + 1) → LambdaField, rhoRow w W ⬝ᵥ v = 0 →
      P *ᵥ v + B *ᵥ v = (A' + B') *ᵥ v := by
  intro v hv
  obtain ⟨b, x, hb, hbx⟩ := exists_lamVec v
  have hβ : algebraMap Lambda LambdaField b ≠ 0 := fun h0 =>
    hb ((IsFractionRing.injective Lambda LambdaField) (by rw [h0, map_zero]))
  have h1 := h x (by rw [← hbx, dotProduct_smul, hv, smul_zero])
  rw [← hbx, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add] at h1
  exact smul_right_injective _ hβ h1

/-- **The head of `P f`.**  With a cut at the end of the window and `f` vanishing below `a0`, the
head of `P f` is the head block applied to the head of `f`. -/
theorem head_vec_eq {m a0 w : ℕ} (P : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (hw : a0 + (w + 1) ≤ m + 1) (hcut : CutAt P (a0 + (w + 1)))
    (f : LambdaField⟦X⟧) (hf : ∀ l, l < a0 → coeff l f = 0) (j : Fin (w + 1)) :
    (P *ᵥ coeffVec m f) ⟨a0 + (j : ℕ), by have := j.2; omega⟩ =
      (Operators.blk P a0 a0 (w + 1) *ᵥ fun i : Fin (w + 1) => coeff (a0 + (i : ℕ)) f) j := by
  set e : Fin (w + 1) → Fin (m + 1) := fun i => ⟨a0 + (i : ℕ), by have := i.2; omega⟩ with he
  have einj : Function.Injective e := fun x y h => Fin.ext (by
    have := congrArg Fin.val h; simp only [he] at this; omega)
  simp only [Matrix.mulVec, dotProduct, coeffVec]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
  · rw [Finset.sum_image (fun x _ y _ h => einj h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Operators.blk, Matrix.of_apply, he]
    rw [show Operators.ext P (a0 + (j : ℕ)) (a0 + (i : ℕ)) = P (e j) (e i) from
      Operators.ext_fin P (e j) (e i)]
  · intro l _ hl
    have hl' : ∀ i, e i ≠ l := fun i hi => hl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    by_cases h1 : (l : ℕ) < a0
    · rw [hf _ h1, mul_zero]
    · have h2 : a0 + (w + 1) ≤ (l : ℕ) := by
        by_contra h2
        have h3 : (l : ℕ) - a0 < w + 1 := by omega
        exact hl' ⟨(l : ℕ) - a0, h3⟩ (Fin.ext (by simp only [he]; omega))
      rw [hcut _ _ (show a0 + (j : ℕ) < a0 + (w + 1) by have := j.2; omega) h2, zero_mul]

/-- **The logarithmic derivative of a board on a head.**  Through the head degrees `a0 + j`,
`U⁻¹ ∂U = -(P[J, J] v)_j`, `v` the head of `f` at `a0`. -/
theorem dlog_head {m a0 w : ℕ} {C I : Finset (Fin (m + 1))}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I) {D} {f : LambdaField⟦X⟧}
    (hD : IsVariation D m jtSeries f) (hw : a0 + (w + 1) ≤ m + 1)
    (hcut : IsCut L (a0 + (w + 1))) (hf : ∀ l, l < a0 → coeff l f = 0) (j : Fin (w + 1)) :
    coeff (a0 + (j : ℕ)) ((unitU m L jtSeries)⁻¹ * serD D (unitU m L jtSeries)) =
      -(Operators.blk (projOp m L jtSeries) a0 a0 (w + 1) *ᵥ fun i : Fin (w + 1) => coeff (a0 + (i : ℕ)) f) j := by
  have h := congrFun (partial_log_unit D hL hlast hD) ⟨a0 + (j : ℕ), by have := j.2; omega⟩
  simp only [coeffVec, Pi.neg_apply] at h
  rw [h, head_vec_eq _ hw (cutAt_projOp_of_isCut L jtSeries hcut) f hf j]

/-- **`lem:free-action` for four boards.**  The mate board `LH` (the free square at the window
`a0`), the selected whole `LY` (opposite child) and the two source ends `LL`, `LR` are boards of
`M_𝓗` with cuts at the end of the window; `D` varies `𝓗` along `f` (`hdir`: a direction with head `x`
at `a0`, vanishing before `a0`, fixing the monic `f_pr` of the maximum prime).  Inputs: the normal
border identity `hnb` through `m = a0 + w` with regular coefficients (`hloc`); the actions of the
opposite child and of the source ends on `R_0` are the neutral projections `B`, `A'`, `B'`
(`hY`, `hL`, `hR`); the entries of the four head blocks are free of the pole letter (`hfree`);
`eq:two-frames` (`htwo`).  Then the free square agrees on `R_0` with the neutral projection `A`. -/
theorem free_action_of_boards {S : ℕ+} {γ fpr : Lambda} (hf : Prime fpr)
    (hfγ : fpr = MvPolynomial.X S + γ) (hγ : S ∉ γ.vars) {m a0 w : ℕ}
    (hw : a0 + (w + 1) ≤ m + 1) {W : LambdaField⟦X⟧}
    {CH IH CY IY CL IL CR IR : Finset (Fin (m + 1))}
    {LH LY LL LR : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (hLY : IsPaddedInverse (mulMat m jtSeries) LY CY IY)
    (hLL : IsPaddedInverse (mulMat m jtSeries) LL CL IL) (hLR : IsPaddedInverse (mulMat m jtSeries) LR CR IR)
    (h0H : (0 : Fin (m + 1)) ∉ CH) (h0Y : (0 : Fin (m + 1)) ∉ CY) (h0L : (0 : Fin (m + 1)) ∉ CL)
    (h0R : (0 : Fin (m + 1)) ∉ CR)
    (lH : Fin.last m ∉ IH) (lY : Fin.last m ∉ IY) (lL : Fin.last m ∉ IL) (lR : Fin.last m ∉ IR)
    (cH : IsCut LH (a0 + (w + 1))) (cY : IsCut LY (a0 + (w + 1))) (cL : IsCut LL (a0 + (w + 1)))
    (cR : IsCut LR (a0 + (w + 1)))
    (hloc : LocSeries fpr (a0 + w) (unitU m LH jtSeries) ∧ LocSeries fpr (a0 + w) (unitU m LY jtSeries) ∧
      LocSeries fpr (a0 + w) (unitU m LL jtSeries) ∧ LocSeries fpr (a0 + w) (unitU m LR jtSeries))
    (hnb : SmallSeries fpr (a0 + w) (unitU m LH jtSeries * unitU m LY jtSeries -
      unitU m LL jtSeries * unitU m LR jtSeries))
    (A B A' B' : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (α : LambdaField)
    (htwo : A + B - A' - B' = α • E0 w W)
    (hdir : ∀ x : Fin (w + 1) → Lambda, rhoRow w W ⬝ᵥ lamVec x = 0 →
      ∃ (D : DerOn LambdaField) (f : LambdaField⟦X⟧), LocDer fpr D ∧
        D (algebraMap Lambda LambdaField fpr) = 0 ∧
        IsVariation D m jtSeries f ∧ (∀ l, l < a0 → coeff l f = 0) ∧
        ∀ i : Fin (w + 1), coeff (a0 + (i : ℕ)) f = lamVec x i)
    (hY : AgreesOnR0 W B (Operators.blk (projOp m LY jtSeries) a0 a0 (w + 1)))
    (hL : AgreesOnR0 W A' (Operators.blk (projOp m LL jtSeries) a0 a0 (w + 1)))
    (hR : AgreesOnR0 W B' (Operators.blk (projOp m LR jtSeries) a0 a0 (w + 1)))
    (hfree : ∀ x : Fin (w + 1) → Lambda, rhoRow w W ⬝ᵥ lamVec x = 0 → ∀ j : Fin (w + 1),
      LetterFree S ((A' *ᵥ lamVec x) j + (B' *ᵥ lamVec x) j -
        (Operators.blk (projOp m LH jtSeries) a0 a0 (w + 1) *ᵥ lamVec x) j - (B *ᵥ lamVec x) j)) :
    AgreesOnR0 W A (Operators.blk (projOp m LH jtSeries) a0 a0 (w + 1)) := by
  refine free_head_action_of_sum W _ A B A' B' α htwo (hsum_of_lamVec W _ B A' B' (fun x hx => ?_))
  obtain ⟨D, f, hlocD, hD, hvar, hfz, hfx⟩ := hdir x hx
  have hv : (fun i : Fin (w + 1) => coeff (a0 + (i : ℕ)) f) = lamVec x := funext hfx
  have hvar' : IsVariation D m jtSeries f := hvar
  have dd := fun (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (C I : Finset (Fin (m + 1)))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hl : Fin.last m ∉ I) (hc : IsCut L (a0 + (w + 1))) (j : Fin (w + 1)) =>
    dlog_head hL h0 hl hvar' hw hc hfz j
  have key := hsum_of_normal_border (m := a0 + w) hf hfγ hγ D hlocD hD le_rfl
    (unitU_const hLH h0H) (unitU_const hLY h0Y) (unitU_const hLL h0L) (unitU_const hLR h0R)
    hloc.1 hloc.2.1 hloc.2.2.1 hloc.2.2.2 hnb
    (Operators.blk (projOp m LH jtSeries) a0 a0 (w + 1)) B A' B' (lamVec x)
    (fun j => by rw [dd LH CH IH hLH h0H lH cH j, hv])
    (fun j => by rw [dd LY CY IY hLY h0Y lY cY j, hv, hY (lamVec x) hx])
    (fun j => by rw [dd LL CL IL hLL h0L lL cL j, hv, hL (lamVec x) hx])
    (fun j => by rw [dd LR CR IR hLR h0R lR cR j, hv, hR (lamVec x) hx])
    (fun j => by have := hfree x hx j; simpa using this)
  exact key

/-- A direction of `eq:lifts` at the window `a0` with head `x`: `D` is a derivation of `Frac Λ`, local at
the prime (`LocDer`), fixes the prime up to the normal (`D fpr` small), varies `𝓗` along `f`, and `f` vanishes below `a0` with head `x`. -/
def Direction {w : ℕ} (fpr : Lambda) (m a0 : ℕ) (x : Fin (w + 1) → LambdaField)
    (D : DerOn LambdaField) (f : LambdaField⟦X⟧) : Prop :=
  LocDer fpr D ∧ FSmall fpr (D (algebraMap Lambda LambdaField fpr)) ∧ IsVariation D m jtSeries f ∧
    (∀ l, l < a0 → coeff l f = 0) ∧ ∀ i : Fin (w + 1), coeff (a0 + (i : ℕ)) f = x i

/-- **`lem:free-action` for four boards, tangent directions.**  As `free_action_of_boards` for the
irreducible polynomial `fpr = c h_S + r` of the maximum whole (`c = ∂_{h_S} fpr ≠ 0`) and a direction
that keeps the normal: `D fpr` small at `fpr` (`fsmall_deriv_of_chi_fixed`: the monic `fpr / c` is
fixed).  The mate board `LH` (the free square at the window
`a0`), the selected whole `LY` (opposite child) and the two source ends `LL`, `LR` are boards of
`M_𝓗` with cuts at the end of the window; `D` varies `𝓗` along `f` (`hdir`: a direction with head `x`
at `a0`, vanishing before `a0`, fixing the monic `f_pr` of the maximum prime).  Inputs: the normal
border identity `hnb` through `m = a0 + w` with regular coefficients (`hloc`); the actions of the
opposite child and of the source ends on `R_0` are the neutral projections `B`, `A'`, `B'`
(`hY`, `hL`, `hR`); the entries of the four head blocks are free of the pole letter (`hfree`);
`eq:two-frames` (`htwo`).  Then the free square agrees on `R_0` with the neutral projection `A`. -/
theorem free_action_of_boards_gen {S : ℕ+} {c r fpr : Lambda} (hf : Prime fpr)
    (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    {m a0 w : ℕ}
    (hw : a0 + (w + 1) ≤ m + 1) {W : LambdaField⟦X⟧}
    {CH IH CY IY CL IL CR IR : Finset (Fin (m + 1))}
    {LH LY LL LR : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (hLY : IsPaddedInverse (mulMat m jtSeries) LY CY IY)
    (hLL : IsPaddedInverse (mulMat m jtSeries) LL CL IL) (hLR : IsPaddedInverse (mulMat m jtSeries) LR CR IR)
    (h0H : (0 : Fin (m + 1)) ∉ CH) (h0Y : (0 : Fin (m + 1)) ∉ CY) (h0L : (0 : Fin (m + 1)) ∉ CL)
    (h0R : (0 : Fin (m + 1)) ∉ CR)
    (lH : Fin.last m ∉ IH) (lY : Fin.last m ∉ IY) (lL : Fin.last m ∉ IL) (lR : Fin.last m ∉ IR)
    (cH : IsCut LH (a0 + (w + 1))) (cY : IsCut LY (a0 + (w + 1))) (cL : IsCut LL (a0 + (w + 1)))
    (cR : IsCut LR (a0 + (w + 1)))
    (hloc : LocSeries fpr (a0 + w) (unitU m LH jtSeries) ∧ LocSeries fpr (a0 + w) (unitU m LY jtSeries) ∧
      LocSeries fpr (a0 + w) (unitU m LL jtSeries) ∧ LocSeries fpr (a0 + w) (unitU m LR jtSeries))
    (hnb : SmallSeries fpr (a0 + w) (unitU m LH jtSeries * unitU m LY jtSeries -
      unitU m LL jtSeries * unitU m LR jtSeries))
    (A B A' B' : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (α : LambdaField)
    (htwo : A + B - A' - B' = α • E0 w W)
    (hdir : ∀ x : Fin (w + 1) → Lambda, rhoRow w W ⬝ᵥ lamVec x = 0 →
      ∃ (D : DerOn LambdaField) (f : LambdaField⟦X⟧), Direction fpr m a0 (lamVec x) D f)
    (hY : AgreesOnR0 W B (Operators.blk (projOp m LY jtSeries) a0 a0 (w + 1)))
    (hL : AgreesOnR0 W A' (Operators.blk (projOp m LL jtSeries) a0 a0 (w + 1)))
    (hR : AgreesOnR0 W B' (Operators.blk (projOp m LR jtSeries) a0 a0 (w + 1)))
    (hfree : ∀ x : Fin (w + 1) → Lambda, rhoRow w W ⬝ᵥ lamVec x = 0 → ∀ j : Fin (w + 1),
      LetterFree S ((A' *ᵥ lamVec x) j + (B' *ᵥ lamVec x) j -
        (Operators.blk (projOp m LH jtSeries) a0 a0 (w + 1) *ᵥ lamVec x) j - (B *ᵥ lamVec x) j)) :
    AgreesOnR0 W A (Operators.blk (projOp m LH jtSeries) a0 a0 (w + 1)) := by
  refine free_head_action_of_sum W _ A B A' B' α htwo (hsum_of_lamVec W _ B A' B' (fun x hx => ?_))
  obtain ⟨D, f, hlocD, hD, hvar, hfz, hfx⟩ := hdir x hx
  have hv : (fun i : Fin (w + 1) => coeff (a0 + (i : ℕ)) f) = lamVec x := funext hfx
  have hvar' : IsVariation D m jtSeries f := hvar
  have dd := fun (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (C I : Finset (Fin (m + 1)))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hl : Fin.last m ∉ I) (hc : IsCut L (a0 + (w + 1))) (j : Fin (w + 1)) =>
    dlog_head hL h0 hl hvar' hw hc hfz j
  have key := hsum_of_normal_border_gen (m := a0 + w) hf hfe hc hcS hr D hlocD hD le_rfl
    (unitU_const hLH h0H) (unitU_const hLY h0Y) (unitU_const hLL h0L) (unitU_const hLR h0R)
    hloc.1 hloc.2.1 hloc.2.2.1 hloc.2.2.2 hnb
    (Operators.blk (projOp m LH jtSeries) a0 a0 (w + 1)) B A' B' (lamVec x)
    (fun j => by rw [dd LH CH IH hLH h0H lH cH j, hv])
    (fun j => by rw [dd LY CY IY hLY h0Y lY cY j, hv, hY (lamVec x) hx])
    (fun j => by rw [dd LL CL IL hLL h0L lL cL j, hv, hL (lamVec x) hx])
    (fun j => by rw [dd LR CR IR hLR h0R lR cR j, hv, hR (lamVec x) hx])
    (fun j => by have := hfree x hx j; simpa using this)
  exact key

/-- **`lem:free-action` with the opposite child and the source ends given by their logarithmic
derivatives along the direction.**  As `free_action_of_boards_gen`, with `hY`, `hL`, `hR` replaced by
statements about the logarithmic derivative of the corresponding `U` on the head degrees along the
chosen direction (`dY`, `dL`, `dR`): `-(B x)_j`, `-(A' x)_j`, `-(B' x)_j`.  The free square is
`dlog_head`. -/
theorem free_action_of_dlog {S : ℕ+} {c r fpr : Lambda} (hf : Prime fpr)
    (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    {m a0 w : ℕ} (hw : a0 + (w + 1) ≤ m + 1) {W : LambdaField⟦X⟧}
    {CH IH : Finset (Fin (m + 1))} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (lH : Fin.last m ∉ IH) (cH : IsCut LH (a0 + (w + 1)))
    {UY UL UR : LambdaField⟦X⟧} (h0Y : constantCoeff UY = 1) (h0L : constantCoeff UL = 1)
    (h0R : constantCoeff UR = 1)
    (hloc : LocSeries fpr (a0 + w) (unitU m LH jtSeries) ∧ LocSeries fpr (a0 + w) UY ∧
      LocSeries fpr (a0 + w) UL ∧ LocSeries fpr (a0 + w) UR)
    (hnb : SmallSeries fpr (a0 + w) (unitU m LH jtSeries * UY - UL * UR))
    (A B A' B' : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (α : LambdaField)
    (htwo : A + B - A' - B' = α • E0 w W)
    (hdir : ∀ x : Fin (w + 1) → Lambda, rhoRow w W ⬝ᵥ lamVec x = 0 →
      ∃ (D : DerOn LambdaField) (f : LambdaField⟦X⟧), Direction fpr m a0 (lamVec x) D f)
    (dY : ∀ x D f, Direction fpr m a0 x D f → ∀ j : Fin (w + 1),
      coeff (a0 + (j : ℕ)) (UY⁻¹ * serD D UY) = -(B *ᵥ x) j)
    (dL : ∀ x D f, Direction fpr m a0 x D f → ∀ j : Fin (w + 1),
      coeff (a0 + (j : ℕ)) (UL⁻¹ * serD D UL) = -(A' *ᵥ x) j)
    (dR : ∀ x D f, Direction fpr m a0 x D f → ∀ j : Fin (w + 1),
      coeff (a0 + (j : ℕ)) (UR⁻¹ * serD D UR) = -(B' *ᵥ x) j)
    (hfree : ∀ x : Fin (w + 1) → Lambda, rhoRow w W ⬝ᵥ lamVec x = 0 → ∀ j : Fin (w + 1),
      LetterFree S ((A' *ᵥ lamVec x) j + (B' *ᵥ lamVec x) j -
        (Operators.blk (projOp m LH jtSeries) a0 a0 (w + 1) *ᵥ lamVec x) j - (B *ᵥ lamVec x) j)) :
    AgreesOnR0 W A (Operators.blk (projOp m LH jtSeries) a0 a0 (w + 1)) := by
  refine free_head_action_of_sum W _ A B A' B' α htwo (hsum_of_lamVec W _ B A' B' (fun x hx => ?_))
  obtain ⟨D, f, hdr⟩ := hdir x hx
  obtain ⟨hlocD, hD, hvar, hfz, hfx⟩ := hdr
  have hv : (fun i : Fin (w + 1) => coeff (a0 + (i : ℕ)) f) = lamVec x := funext hfx
  have hvar' : IsVariation D m jtSeries f := hvar
  exact hsum_of_normal_border_gen (m := a0 + w) hf hfe hc hcS hr D hlocD hD le_rfl
    (unitU_const hLH h0H) h0Y h0L h0R hloc.1 hloc.2.1 hloc.2.2.1 hloc.2.2.2 hnb
    (Operators.blk (projOp m LH jtSeries) a0 a0 (w + 1)) B A' B' (lamVec x)
    (fun j => by rw [dlog_head hLH h0H lH hvar' hw cH hfz j, hv])
    (dY (lamVec x) D f ⟨hlocD, hD, hvar, hfz, hfx⟩) (dL (lamVec x) D f ⟨hlocD, hD, hvar, hfz, hfx⟩)
    (dR (lamVec x) D f ⟨hlocD, hD, hvar, hfz, hfx⟩) (fun j => by have := hfree x hx j; simpa using this)

/-- **`free_action_of_dlog` with the three derivatives known modulo `fpr`** (terminal head).  As `free_action_of_boards_gen`, with `hY`, `hL`, `hR` replaced by
statements about the logarithmic derivative of the corresponding `U` on the head degrees along the
chosen direction (`dY`, `dL`, `dR`): `-(B x)_j`, `-(A' x)_j`, `-(B' x)_j`.  The free square is
`dlog_head`. -/
theorem free_action_of_dlog_small {S : ℕ+} {c r fpr : Lambda} (hf : Prime fpr)
    (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    {m a0 w : ℕ} (hw : a0 + (w + 1) ≤ m + 1) {W : LambdaField⟦X⟧}
    {CH IH : Finset (Fin (m + 1))} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (lH : Fin.last m ∉ IH) (cH : IsCut LH (a0 + (w + 1)))
    {UY UL UR : LambdaField⟦X⟧} (h0Y : constantCoeff UY = 1) (h0L : constantCoeff UL = 1)
    (h0R : constantCoeff UR = 1)
    (hloc : LocSeries fpr (a0 + w) (unitU m LH jtSeries) ∧ LocSeries fpr (a0 + w) UY ∧
      LocSeries fpr (a0 + w) UL ∧ LocSeries fpr (a0 + w) UR)
    (hnb : SmallSeries fpr (a0 + w) (unitU m LH jtSeries * UY - UL * UR))
    (A B A' B' : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (α : LambdaField)
    (htwo : A + B - A' - B' = α • E0 w W)
    (hdir : ∀ x : Fin (w + 1) → Lambda, rhoRow w W ⬝ᵥ lamVec x = 0 →
      ∃ (D : DerOn LambdaField) (f : LambdaField⟦X⟧), Direction fpr m a0 (lamVec x) D f)
    (dY : ∀ x D f, Direction fpr m a0 x D f → ∀ j : Fin (w + 1),
      FSmall fpr (coeff (a0 + (j : ℕ)) (UY⁻¹ * serD D UY) + (B *ᵥ x) j))
    (dL : ∀ x D f, Direction fpr m a0 x D f → ∀ j : Fin (w + 1),
      FSmall fpr (coeff (a0 + (j : ℕ)) (UL⁻¹ * serD D UL) + (A' *ᵥ x) j))
    (dR : ∀ x D f, Direction fpr m a0 x D f → ∀ j : Fin (w + 1),
      FSmall fpr (coeff (a0 + (j : ℕ)) (UR⁻¹ * serD D UR) + (B' *ᵥ x) j))
    (hfree : ∀ x : Fin (w + 1) → Lambda, rhoRow w W ⬝ᵥ lamVec x = 0 → ∀ j : Fin (w + 1),
      LetterFree S ((A' *ᵥ lamVec x) j + (B' *ᵥ lamVec x) j -
        (Operators.blk (projOp m LH jtSeries) a0 a0 (w + 1) *ᵥ lamVec x) j - (B *ᵥ lamVec x) j)) :
    AgreesOnR0 W A (Operators.blk (projOp m LH jtSeries) a0 a0 (w + 1)) := by
  refine free_head_action_of_sum W _ A B A' B' α htwo (hsum_of_lamVec W _ B A' B' (fun x hx => ?_))
  obtain ⟨D, f, hdr⟩ := hdir x hx
  obtain ⟨hlocD, hD, hvar, hfz, hfx⟩ := hdr
  have hv : (fun i : Fin (w + 1) => coeff (a0 + (i : ℕ)) f) = lamVec x := funext hfx
  have hvar' : IsVariation D m jtSeries f := hvar
  exact hsum_of_normal_border_small (m := a0 + w) hf hfe hc hcS hr D hlocD hD le_rfl
    (unitU_const hLH h0H) h0Y h0L h0R hloc.1 hloc.2.1 hloc.2.2.1 hloc.2.2.2 hnb
    (Operators.blk (projOp m LH jtSeries) a0 a0 (w + 1)) B A' B' (lamVec x)
    (fun j => by rw [dlog_head hLH h0H lH hvar' hw cH hfz j, hv])
    (dY (lamVec x) D f ⟨hlocD, hD, hvar, hfz, hfx⟩) (dL (lamVec x) D f ⟨hlocD, hD, hvar, hfz, hfx⟩)
    (dR (lamVec x) D f ⟨hlocD, hD, hvar, hfz, hfx⟩) (fun j => by have := hfree x hx j; simpa using this)

end SkewRestorationClock.Compensation
