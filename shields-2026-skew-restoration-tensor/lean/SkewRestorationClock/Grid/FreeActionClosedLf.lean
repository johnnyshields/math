/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionClosedLf.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Strip.WordsClosed
import SkewRestorationClock.Grid.FreeActionLfExtend
import SkewRestorationClock.Grid.FreeActionStripFree

/-!
# `lem:free-action` for the strip setting, with the directions on letter-free test vectors

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`): "The free block, the neutral block and the test basis use only letters through
`w < S`, so the equality lifts off the normal and extends by linearity to every `v ∈ R_0`."

`Strip.free_action_final_strip_closed` asks for the directions `hD`, `hY` and for the letter-freeness
`hfree` of the four head vectors at every `x ∈ Λ^{w+1} ∩ R_0`, including `x` that involve `h_S`; for
such `x` the letter-freeness of the head vectors is equivalent to the conclusion itself.
`free_action_final_strip_closed_lf` takes `hD`, `hY` only at the vectors with entries free of
`h_S` and has no `hfree`: the four head blocks are free of `h_S` by `neutralHead_letterFree` (the
child, the left source and its turn) and `blk_projOp_letterFree` (the head block of the board),
the ratios `ρ_j / ρ_w` by `rho_ratio_strip_letterFree`, and the extension from the test basis to
`R_0` is `mulVec_eq_zero_of_letterFree_lamVec`.  The extra inputs are `a p ≤ S` and the cut of the
board at `a p`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Strip SkewRestorationClock.Windows PowerSeries Matrix

/-- A vector over `Λ` with entries free of `h_S` has entries of `Frac Λ` free of `h_S`. -/
theorem letterFree_lamVec {S : ℕ+} {n : ℕ} {x : Fin n → Lambda} (hx : ∀ i, S ∉ (x i).vars)
    (i : Fin n) : LetterFree S (lamVec x i) :=
  ⟨x i, 1, hx i, by simp, one_ne_zero, by simp [lamVec]⟩

/-- **`lem:free-action` from the strip derivatives, on letter-free test vectors.**  As
`Compensation.free_action_of_strip`, with `hdir` and `hfree` required only for the vectors of `Λ`
with entries free of `h_S`, `ρ_w ≠ 0` and the ratios `ρ_j / ρ_w` free of `h_S`. -/
theorem free_action_of_strip_lf {S : ℕ+} {c r fpr : Lambda} (hf : Prime fpr)
    (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    {m a0 w : ℕ} (hw : a0 + (w + 1) ≤ m + 1) {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    (hρ : ∀ j, LetterFree S (rhoRow w W j / rhoRow w W (Fin.last w)))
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
    (Q : DerOn LambdaField → LambdaField⟦X⟧ → Prop)
    (hdir : ∀ x : Fin (w + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow w W ⬝ᵥ lamVec x = 0 →
      ∃ (D : DerOn LambdaField) (f : LambdaField⟦X⟧),
        Direction fpr m a0 (lamVec x) D f ∧ Q D f)
    (hY : ∀ (D : DerOn LambdaField) (f : LambdaField⟦X⟧), Q D f →
      ∀ j : Fin (w + 1), FSmall fpr (coeff (a0 + (j : ℕ)) (UY⁻¹ * serD D UY) +
        (B *ᵥ fun i : Fin (w + 1) => coeff (a0 + (i : ℕ)) f) j))
    (hL : ∀ (D : DerOn LambdaField) (f : LambdaField⟦X⟧), Q D f →
      ∀ j : Fin (w + 1), coeff (a0 + (j : ℕ)) (UL⁻¹ * serD D UL) =
        -(A' *ᵥ fun i : Fin (w + 1) => coeff (a0 + (i : ℕ)) f) j)
    (hR : ∀ (D : DerOn LambdaField) (f : LambdaField⟦X⟧), Q D f →
      ∀ j : Fin (w + 1), coeff (a0 + (j : ℕ)) (UR⁻¹ * serD D UR) =
        -(B' *ᵥ fun i : Fin (w + 1) => coeff (a0 + (i : ℕ)) f) j)
    (hfree : ∀ x : Fin (w + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow w W ⬝ᵥ lamVec x = 0 → ∀ j : Fin (w + 1),
      LetterFree S ((A' *ᵥ lamVec x) j + (B' *ᵥ lamVec x) j -
        (Operators.blk (projOp m LH jtSeries) a0 a0 (w + 1) *ᵥ lamVec x) j - (B *ᵥ lamVec x) j)) :
    AgreesOnR0 W A (Operators.blk (projOp m LH jtSeries) a0 a0 (w + 1)) := by
  have hsum : ∀ x : Fin (w + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow w W ⬝ᵥ lamVec x = 0 →
      Operators.blk (projOp m LH jtSeries) a0 a0 (w + 1) *ᵥ lamVec x + B *ᵥ lamVec x =
        (A' + B') *ᵥ lamVec x := by
    intro x hLF hx
    obtain ⟨D, f, hdr, hQ⟩ := hdir x hLF hx
    obtain ⟨hlocD, hD, hvar, hfz, hfx⟩ := hdr
    have hv : (fun i : Fin (w + 1) => coeff (a0 + (i : ℕ)) f) = lamVec x := funext hfx
    have hvar' : IsVariation D m jtSeries f := hvar
    have hY' := hY D f hQ
    have hL' := hL D f hQ
    have hR' := hR D f hQ
    rw [hv] at hY' hL' hR'
    have hsm : ∀ {y : LambdaField}, y = 0 → FSmall fpr y := fun h => h ▸ FSmall.zero hf
    exact hsum_of_normal_border_small (m := a0 + w) hf hfe hc hcS hr D hlocD hD le_rfl
      (unitU_const hLH h0H) h0Y h0L h0R hloc.1 hloc.2.1 hloc.2.2.1 hloc.2.2.2 hnb
      (Operators.blk (projOp m LH jtSeries) a0 a0 (w + 1)) B A' B' (lamVec x)
      (fun j => by rw [dlog_head hLH h0H lH hvar' hw cH hfz j, hv]) hY'
      (fun j => hsm (by rw [hL' j]; ring)) (fun j => hsm (by rw [hR' j]; ring))
      (fun j => by have := hfree x hLF hx j; simpa using this)
  refine free_head_action_of_sum W _ A B A' B' α htwo (fun v hv => ?_)
  have hT := mulVec_eq_zero_of_letterFree_lamVec hW hρ
    (Operators.blk (projOp m LH jtSeries) a0 a0 (w + 1) + B - A' - B')
    (fun x hLF hx => by
      have := hsum x hLF hx
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec]
      rw [this, Matrix.add_mulVec]
      abel) v hv
  have h2 : (Operators.blk (projOp m LH jtSeries) a0 a0 (w + 1) *ᵥ v + B *ᵥ v) -
      (A' *ᵥ v + B' *ᵥ v) = 0 := by
    rw [← hT]
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec]
    abel
  rw [Matrix.add_mulVec]
  exact sub_eq_zero.1 h2

/-- **`free_action_of_strip_lf` with an arbitrary child.** -/
theorem free_action_of_child_lf {S : ℕ+} {c r fpr : Lambda} (hf : Prime fpr)
    (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    {p a m : ℕ} (EL ER : EndData p a) (EY : ChildDlog fpr p a) (hK : EY.n = EL.ω.width)
    (hR : ER.ω.width = EL.ω.width)
    (hw : a * p + (EL.ω.width + 1) ≤ m + 1) {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    (hρ : ∀ j, LetterFree S (rhoRow EL.ω.width W j / rhoRow EL.ω.width W (Fin.last EL.ω.width)))
    {CH IH : Finset (Fin (m + 1))} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (lH : Fin.last m ∉ IH) (cH : IsCut LH (a * p + (EL.ω.width + 1)))
    (h0Y : constantCoeff EY.U = 1) (h0L : constantCoeff EL.signal = 1)
    (h0R : constantCoeff ER.signal = 1)
    (hloc : LocSeries fpr (a * p + EL.ω.width) (unitU m LH jtSeries) ∧
      LocSeries fpr (a * p + EL.ω.width) EY.U ∧ LocSeries fpr (a * p + EL.ω.width) EL.signal ∧
      LocSeries fpr (a * p + EL.ω.width) ER.signal)
    (hnb : SmallSeries fpr (a * p + EL.ω.width)
      (unitU m LH jtSeries * EY.U - EL.signal * ER.signal))
    (A : Matrix (Fin (EL.ω.width + 1)) (Fin (EL.ω.width + 1)) LambdaField) (α : LambdaField)
    (htwo : A + castMat hK EY.Bm - neutralHead EL.ω EL.R p a -
      castMat hR (neutralHead ER.ω ER.R p a) = α • E0 EL.ω.width W)
    (hdir : ∀ x : Fin (EL.ω.width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow EL.ω.width W ⬝ᵥ lamVec x = 0 →
      ∃ (D : DerOn LambdaField) (f : LambdaField⟦X⟧),
        Direction fpr m (a * p) (lamVec x) D f ∧ EL.Dir D f ∧ EY.Dir D f ∧ ER.Dir D f)
    (hfree : ∀ x : Fin (EL.ω.width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow EL.ω.width W ⬝ᵥ lamVec x = 0 → ∀ j : Fin (EL.ω.width + 1),
      LetterFree S ((neutralHead EL.ω EL.R p a *ᵥ lamVec x) j +
        (castMat hR (neutralHead ER.ω ER.R p a) *ᵥ lamVec x) j -
        (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1) *ᵥ lamVec x) j -
        (castMat hK EY.Bm *ᵥ lamVec x) j)) :
    AgreesOnR0 W A (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1)) := by
  refine free_action_of_strip_lf hf hfe hc hcS hr hw hW hρ hLH h0H lH cH h0Y h0L h0R hloc hnb A
    (castMat hK EY.Bm) (neutralHead EL.ω EL.R p a)
    (castMat hR (neutralHead ER.ω ER.R p a)) α htwo
    (fun D f => EL.Dir D f ∧ EY.Dir D f ∧ ER.Dir D f) ?_ ?_ ?_ ?_
    hfree
  · intro x hLF hx
    obtain ⟨D, f, h1, h2⟩ := hdir x hLF hx
    exact ⟨D, f, h1, h2⟩
  · intro D f hQ j
    have := EY.dlog _ f hQ.2.1 (Fin.cast (by rw [hK]) j)
    rw [castMat_mulVec hK _ (fun l => coeff l f)]
    exact this
  · intro D f hQ j
    exact EL.dlog hQ.1 j
  · intro D f hQ j
    have := ER.dlog hQ.2.2 (Fin.cast (by rw [hR]) j)
    rw [castMat_mulVec hR _ (fun l => coeff l f)]
    exact this

/-- **The directions of `lem:free-action` for the strip setting, on letter-free test vectors.** -/
theorem hdir_of_variation_lf {S : ℕ+} {p : ℕ} {fpr : Lambda} {a m : ℕ} (hf : Prime fpr)
    (EL : EndData p a) (EY : EndData p a ⊕ TermData fpr p a) {W : LambdaField⟦X⟧}
    {Lc' : Matrix (Fin (Prof.span (cellProfile (rotate EL.A)).2 + 1))
      (Fin (Prof.span (cellProfile (rotate EL.A)).2 + 1)) LambdaField}
    (hLc' : IsPaddedInverse (mulMat (Prof.span (cellProfile (rotate EL.A)).2) EL.c') Lc'
      (Finset.univ.image (Prof.properCol (cellProfile (rotate EL.A)).2))
      (Finset.univ.image (Prof.properRow (cellProfile (rotate EL.A)).2)))
    (hspan : Prof.span (cellProfile (EL.ω.compose EL.R)).2 ≤ m)
    (hD : ∀ x : Fin (EL.ω.width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow EL.ω.width W ⬝ᵥ lamVec x = 0 →
      ∃ D : DerOn LambdaField, Direction fpr m (a * p) (lamVec x) D
        (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) W EL.ω.width a p (lamVec x)))
    (hY : ∀ x : Fin (EL.ω.width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow EL.ω.width W ⬝ᵥ lamVec x = 0 →
      ∀ D : DerOn LambdaField,
        IsVariation D m jtSeries
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) W EL.ω.width a p (lamVec x)) →
        (childOf hf EY).Dir D
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) W EL.ω.width a p (lamVec x))) :
    ∀ x : Fin (EL.ω.width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow EL.ω.width W ⬝ᵥ lamVec x = 0 →
      ∃ (D : DerOn LambdaField) (f : LambdaField⟦X⟧),
        Direction fpr m (a * p) (lamVec x) D f ∧ EL.Dir D f ∧
          (childOf hf EY).Dir D f ∧ (EL.turn hLc').Dir D f := by
  intro x hLF hx
  obtain ⟨D, hdir⟩ := hD x hLF hx
  have hvar := hdir.2.2.1
  exact ⟨D, _, hdir, endDir_fcirc EL (lamVec x) hx (isVariation_mono hvar hspan),
    hY x hLF hx D hvar,
    EndData.Dir_turn EL hLc' (endDir_fcirc EL (lamVec x) hx (isVariation_mono hvar hspan))⟩

/-- **`lem:free-action` for the strip setting, with the directions on letter-free test vectors and
no letter-freeness hypothesis.**  The statement of `Strip.free_action_final_strip_closed` with `hD`,
`hY` required only at the vectors with entries free of `h_S`, `hfree` removed, and two further
inputs: `a p ≤ S` and the cut of the board `LH` at `a p`. -/
theorem free_action_final_strip_closed_lf {p a : ℕ} {fpr : Lambda} {S : ℕ+} {c r : Lambda}
    (hf : Prime fpr) (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars)
    (hr : S ∉ r.vars) {m : ℕ} (EL : EndData p a) (EY : EndData p a ⊕ TermData fpr p a)
    (hK : (childOf hf EY).n = EL.ω.width)
    {Lc' : Matrix (Fin (Prof.span (cellProfile (rotate EL.A)).2 + 1))
      (Fin (Prof.span (cellProfile (rotate EL.A)).2 + 1)) LambdaField}
    (hLc' : IsPaddedInverse (mulMat (Prof.span (cellProfile (rotate EL.A)).2) EL.c') Lc'
      (Finset.univ.image (Prof.properCol (cellProfile (rotate EL.A)).2))
      (Finset.univ.image (Prof.properRow (cellProfile (rotate EL.A)).2)))
    (hm : Prof.span (cellProfile (EL.ω.compose EL.A)).2 =
      Prof.span (cellProfile ((childω EY).compose (childA EY))).2)
    (hS : (cellProfile ((childω EY).compose (childA EY))).2.schur =
      (cellProfile (EL.ω.compose EL.A)).2.schur)
    (hw : a * p + (EL.ω.width + 1) ≤ m + 1)
    {CH IH : Finset (Fin (m + 1))} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (lH : Fin.last m ∉ IH) (c1 : IsCut LH (a * p)) (cH : IsCut LH (a * p + (EL.ω.width + 1)))
    (haS : a * p ≤ (S : ℕ))
    (hLowL : LowEnds CH IH EL.ω p EL.R)
    (hLowK : LowEnds CH IH (childω EY).rotate p (rotate (childR EY)))
    (hspan : Prof.span (cellProfile (EL.ω.compose EL.R)).2 ≤ m)
    (hloc : LocSeries fpr (a * p + EL.ω.width) (unitU m LH jtSeries) ∧
      LocSeries fpr (a * p + EL.ω.width) (childOf hf EY).U ∧
      LocSeries fpr (a * p + EL.ω.width) EL.signal ∧
      LocSeries fpr (a * p + EL.ω.width) (EL.turn hLc').signal)
    (hnb : SmallSeries fpr (a * p + EL.ω.width)
      (unitU m LH jtSeries * (childOf hf EY).U - EL.signal * (EL.turn hLc').signal))
    (hD : ∀ x : Fin (EL.ω.width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow EL.ω.width (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ
        lamVec x = 0 →
      ∃ D : DerOn LambdaField, Direction fpr m (a * p) (lamVec x) D
        (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R))
          (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) EL.ω.width a p
          (lamVec x)))
    (hY : ∀ x : Fin (EL.ω.width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow EL.ω.width (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ
        lamVec x = 0 →
      ∀ D : DerOn LambdaField,
        IsVariation D m jtSeries
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R))
            (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) EL.ω.width a p
            (lamVec x)) →
        (childOf hf EY).Dir D
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R))
            (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) EL.ω.width a p
            (lamVec x))) :
    AgreesOnR0 (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries)
      (adj (Operators.gram EL.ω.width
        (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries))
        (castMat hK (childOf hf EY).Bm))
      (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1)) := by
  obtain ⟨sK, tK, NK, hωK, hpK, hf2K, hphK, hAK, hRK, hspK, hRrowK, ha1K, haNK⟩ := childStrip EY
  have hwK : (childω EY).width = EL.ω.width := (childOf_n hf EY).symm.trans hK
  have hwm : EL.ω.width ≤ m := by omega
  have hU : constantCoeff (unitU m LH jtSeries) = 1 := unitU_const hLH h0H
  have h0H' : (0 : Fin (m + 1)) ∉ IH.map Fin.revPerm.toEmbedding := by
    rw [Finset.mem_map_equiv]; simpa using lH
  have hU' : constantCoeff (unitU m (antiT LH) jtSeries) = 1 :=
    unitU_const (isPaddedInverse_antiT hLH) h0H'
  have hW0 : constantCoeff (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [map_mul, map_mul, constantCoeff_jtSeries, hU, hU']; simp
  have hWL := W_low_eq_of_lowEnds hLH h0H lH EL.hω EL.hp EL.hf2 EL.hR hwm hLowL
  have hWK0 := W_low_eq_of_lowEnds hLH h0H lH (MarkedInner.isLegal_rotate hωK)
    ((MarkedInner.period_rotate _).trans hpK) hf2K (SkewGluing.isConnectedSkew_rotate hRK)
    (by rw [MarkedInner.width_rotate]; omega) hLowK
  have hWK : ∀ n ≤ EL.ω.width,
      coeff n (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) =
        coeff n (jtSeries * gammaPair ((childω EY).compose (childR EY))) := fun n hn => by
    have := hWK0 n (by rw [MarkedInner.width_rotate, hwK]; exact hn)
    rwa [MarkedInner.rotate_compose hRK.2.1 (childω EY),
      gammaPair_rotate (hωK.isConnectedSkew_compose hRK)] at this
  set W := jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries with hWdef
  have hR : (EL.turn hLc').ω.width = EL.ω.width := MarkedInner.width_rotate EL.ω
  have hGu := isUnit_det_gram (w := EL.ω.width) hW0
  have hGs := gram_symm (w := EL.ω.width) W
  have hBm : castMat hK (childOf hf EY).Bm =
      castMat hwK (neutralHead (childω EY) (childR EY) p a) := by
    rw [← childOf_Bm hf EY, castMat_castMat]
  have haNL : a < EL.N := by have := EL.haM; have := EL.hMN; omega
  have cA' := initialCap_strip EL.hω EL.hp EL.hf2 EL.hph EL.hA EL.hR EL.hspR EL.hRrow EL.ha haNL
  have haNR : a < (EL.turn hLc').N := by
    have := (EL.turn hLc').haM; have := (EL.turn hLc').hMN; omega
  have cB' := initialCap_castMat hR
    (initialCap_strip (EL.turn hLc').hω (EL.turn hLc').hp (EL.turn hLc').hf2 (EL.turn hLc').hph
      (EL.turn hLc').hA (EL.turn hLc').hR (EL.turn hLc').hspR (EL.turn hLc').hRrow
      (EL.turn hLc').ha haNR)
  obtain ⟨cTurn, cInit⟩ := capIdentification_strip_pair hωK hpK hf2K hphK hAK hRK hspK hRrowK
    ha1K (a := a) (k := NK - a) (by omega) (by omega)
  have cB := initialCap_castMat hwK cInit.1
  have eA : adj (Operators.gram EL.ω.width W) (castMat hK (childOf hf EY).Bm) =
      castMat hwK (neutralHeadTurn (childω EY) (childR EY) p (NK - a)) := by
    rw [hBm, ← castMat_adj_gram hwK hWK, ← neutralHeadTurn_eq_adj hωK hpK hf2K hRK hspK hRrowK
      (a := a) (k := NK - a) (by omega) ha1K (by omega)]
  have cA : InitialCap (castMat hwK (neutralHeadTurn (childω EY) (childA EY) p 0))
      (adj (Operators.gram EL.ω.width W) (castMat hK (childOf hf EY).Bm)) := by
    rw [eA]; exact initialCap_castMat hwK cTurn
  have hBA' : castMat hR (neutralHead (EL.turn hLc').ω (EL.turn hLc').R p a) =
      adj (Operators.gram EL.ω.width W) (neutralHead EL.ω EL.R p a) := by
    have key : ∀ (ω₂ : MarkedInner) (R₂ : Diagram) (h1 : ω₂ = EL.ω.rotate) (h2 : R₂ = rotate EL.R)
        (h : ω₂.width = EL.ω.width), castMat h (neutralHead ω₂ R₂ p a) =
        adj (Operators.gram EL.ω.width (jtSeries * gammaPair (EL.ω.compose EL.R)))
          (neutralHead EL.ω EL.R p a) := by
      intro ω₂ R₂ h1 h2 h
      subst h1; subst h2
      exact neutralHead_rotate_adj EL.hω EL.hp EL.hf2 EL.hph' EL.hR EL.hspR EL.hRrow
        (a := a) (k := EL.N - a) (by omega) EL.ha (by omega)
    refine (key _ _ rfl rfl hR).trans ?_
    rw [gram_congr (fun n hn => (hWL n hn).symm)]
  have hBA : castMat hK (childOf hf EY).Bm =
      adj (Operators.gram EL.ω.width W)
        (adj (Operators.gram EL.ω.width W) (castMat hK (childOf hf EY).Bm)) :=
    (adj_adj hGu hGs _).symm
  have cB2 : InitialCap (castMat hwK (neutralHead (childω EY) (childA EY) p 0))
      (castMat hK (childOf hf EY).Bm) := by
    rw [hBm]; exact cB
  have hsum := hsum_strip EL.hf2 hωK hpK EL.hω hAK EL.hA hwK hm hS
    (rfl : (EL.turn hLc').ω = EL.ω.rotate) (rfl : (EL.turn hLc').A = rotate EL.A) hR
  obtain ⟨α, hα⟩ := two_frames_of_caps hW0
    (adj (Operators.gram EL.ω.width W) (castMat hK (childOf hf EY).Bm)) _ _ _ _ _ _ _ hBA hBA'
    hsum cA cB2 cA' cB'
  -- the letter-freeness of the four head vectors on the test vectors
  have hpS : p ≤ (S : ℕ) := le_trans (Nat.le_mul_of_pos_left p EL.ha) haS
  have hρ := rho_ratio_strip_letterFree EL.hω EL.hp EL.hf2 EL.hR hpS hWL
  have hw0 := width_lt_of_legal EL.hω EL.hp
  have hap : p ≤ a * p := Nat.le_mul_of_pos_left p EL.ha
  have hfree : ∀ x : Fin (EL.ω.width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow EL.ω.width W ⬝ᵥ lamVec x = 0 → ∀ j : Fin (EL.ω.width + 1),
      LetterFree S ((neutralHead EL.ω EL.R p a *ᵥ lamVec x) j +
        (castMat hR (neutralHead (EL.turn hLc').ω (EL.turn hLc').R p a) *ᵥ lamVec x) j -
        (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1) *ᵥ lamVec x) j -
        (castMat hK (childOf hf EY).Bm *ᵥ lamVec x) j) := by
    intro x hLF _ j
    have hxl : ∀ i, LetterFree S (lamVec x i) := letterFree_lamVec hLF
    have m1 : ∀ i j, LetterFree S (neutralHead EL.ω EL.R p a i j) :=
      neutralHead_letterFree EL.hω EL.hp EL.hf2 EL.hR EL.hspR EL.hRrow EL.ha haNL haS
    have m2 : ∀ i j, LetterFree S
        (castMat hR (neutralHead (EL.turn hLc').ω (EL.turn hLc').R p a) i j) :=
      castMat_letterFree hR (neutralHead_letterFree (EL.turn hLc').hω (EL.turn hLc').hp
        (EL.turn hLc').hf2 (EL.turn hLc').hR (EL.turn hLc').hspR (EL.turn hLc').hRrow
        (EL.turn hLc').ha haNR haS)
    have m3 : ∀ i j, LetterFree S
        (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1) i j) :=
      fun i j => Cell.blk_projOp_letterFree (S := S) (a := a * p) (w := EL.ω.width)
        (p := a * p) (by omega) haS hLH h0H (by omega) (by omega)
        (bal_of_isCut_padded hLH c1) (by omega) c1 cH i j
    have m4 : ∀ i j, LetterFree S (castMat hK (childOf hf EY).Bm i j) := by
      rw [hBm]
      exact castMat_letterFree hwK (neutralHead_letterFree hωK hpK hf2K hRK hspK hRrowK ha1K haNK
        haS)
    exact Cell.LetterFree.sub (Cell.LetterFree.sub (LetterFree.add (Cell.LetterFree.mulVec m1 hxl j)
      (Cell.LetterFree.mulVec m2 hxl j)) (Cell.LetterFree.mulVec m3 hxl j))
      (Cell.LetterFree.mulVec m4 hxl j)
  exact free_action_of_child_lf hf hfe hc hcS hr EL (EL.turn hLc') (childOf hf EY) hK hR hw hW0 hρ
    hLH h0H lH cH (constantCoeff_childU hf EY) (constantCoeff_diagU _) (constantCoeff_diagU _) hloc
    hnb _ α hα (hdir_of_variation_lf hf EL EY hLc' hspan hD hY) hfree

end SkewRestorationClock.Grid
