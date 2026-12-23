/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionTermEnds.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionClosedEr
import SkewRestorationClock.Grid.FreeActionChildEr

/-!
# `lem:free-action` for the strip setting with source ends of either kind

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = t`): "two source ends give `-(A' + B')v` on this shifted head ... even at
its terminal by the vanishing correction and fixed monic."

For `a = t` a source end that is an occurrence component has span `t = a`: it is terminal at the
head, so `EndData` (which needs `a < span A`) does not describe it.  Here the left end `EL`, the
right end `ER` and the incident child `EY` are all of the kind `EndData p a ⊕ TermData fpr p a`
(`childOf`: a `ChildDlog`), and the log derivative of each signal on the head is only required
modulo the prime (`free_action_of_strip_lf_small`).

* `free_action_of_strip_lf_small`, `free_action_of_child_lf_tm`: the final step with three
  `ChildDlog`s.
* `hdir_of_variation_tm`: the directions, the `Dir` predicates of the three ends on the test
  vector being the named inputs `hYL`, `hY`, `hYR` (for `EndData` ends they are `endDir_fcirc` and
  `EndData.Dir_of_rotate`: `hYL_of_endData`, `hYR_of_endData`).
* `free_action_final_strip_closed_tm`: `free_action_final_strip_closed_er` with every end of
  either kind.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Strip SkewRestorationClock.Windows PowerSeries Matrix

variable {p a : ℕ} {fpr : Lambda}

/-- The half-turn of the mark of an end of either kind has phases. -/
theorem childStrip_rotate (E : EndData p a ⊕ TermData fpr p a) :
    ∃ s' t' : ℕ, (childω E).rotate.HasPhases s' t' := by
  obtain ⟨-, -, -, hω, -⟩ := childStrip E
  have hω' := MarkedInner.isLegal_rotate hω
  obtain ⟨s0', t0', hph'⟩ := MarkedInner.IsLegal.exists_hasPhases hω'
  obtain ⟨⟨hs0', -, ht0', -⟩, -⟩ := MarkedInner.HasPhases.facts hω' hph'
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0'
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0'
  exact ⟨s', t', hph'⟩

/-- A direction through degree `mv` is a direction through any smaller degree. -/
theorem direction_mono {w : ℕ} {fpr : Lambda} {m mv a0 : ℕ} {x : Fin (w + 1) → LambdaField}
    {D : DerOn LambdaField} {f : LambdaField⟦X⟧} (h : Direction fpr mv a0 x D f) (hm : m ≤ mv) :
    Direction fpr m a0 x D f :=
  ⟨h.1, h.2.1, isVariation_mono h.2.2.1 hm, h.2.2.2.1, h.2.2.2.2⟩

/-- **`lem:free-action` from the strip derivatives, with all three derivatives modulo the prime,
on letter-free test vectors.** -/
theorem free_action_of_strip_lf_small {S : ℕ+} {c r fpr : Lambda} (hf : Prime fpr)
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
      ∀ j : Fin (w + 1), FSmall fpr (coeff (a0 + (j : ℕ)) (UL⁻¹ * serD D UL) +
        (A' *ᵥ fun i : Fin (w + 1) => coeff (a0 + (i : ℕ)) f) j))
    (hR : ∀ (D : DerOn LambdaField) (f : LambdaField⟦X⟧), Q D f →
      ∀ j : Fin (w + 1), FSmall fpr (coeff (a0 + (j : ℕ)) (UR⁻¹ * serD D UR) +
        (B' *ᵥ fun i : Fin (w + 1) => coeff (a0 + (i : ℕ)) f) j))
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
    exact hsum_of_normal_border_small (m := a0 + w) hf hfe hc hcS hr D hlocD hD le_rfl
      (unitU_const hLH h0H) h0Y h0L h0R hloc.1 hloc.2.1 hloc.2.2.1 hloc.2.2.2 hnb
      (Operators.blk (projOp m LH jtSeries) a0 a0 (w + 1)) B A' B' (lamVec x)
      (fun j => by rw [dlog_head hLH h0H lH hvar' hw cH hfz j, hv]) hY' hL' hR'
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

/-- **`free_action_of_strip_lf_small` with three `ChildDlog`s** (the left end, the incident child
and the right end), all of the common width `w`. -/
theorem free_action_of_child_lf_tm {S : ℕ+} {c r fpr : Lambda} (hf : Prime fpr)
    (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    {p a m w : ℕ} (EL EY ER : ChildDlog fpr p a) (hL : EL.n = w) (hK : EY.n = w)
    (hR : ER.n = w)
    (hw : a * p + (w + 1) ≤ m + 1) {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    (hρ : ∀ j, LetterFree S (rhoRow w W j / rhoRow w W (Fin.last w)))
    {CH IH : Finset (Fin (m + 1))} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (lH : Fin.last m ∉ IH) (cH : IsCut LH (a * p + (w + 1)))
    (h0Y : constantCoeff EY.U = 1) (h0L : constantCoeff EL.U = 1)
    (h0R : constantCoeff ER.U = 1)
    (hloc : LocSeries fpr (a * p + w) (unitU m LH jtSeries) ∧
      LocSeries fpr (a * p + w) EY.U ∧ LocSeries fpr (a * p + w) EL.U ∧
      LocSeries fpr (a * p + w) ER.U)
    (hnb : SmallSeries fpr (a * p + w) (unitU m LH jtSeries * EY.U - EL.U * ER.U))
    (A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (α : LambdaField)
    (htwo : A + castMat hK EY.Bm - castMat hL EL.Bm - castMat hR ER.Bm = α • E0 w W)
    (hdir : ∀ x : Fin (w + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow w W ⬝ᵥ lamVec x = 0 →
      ∃ (D : DerOn LambdaField) (f : LambdaField⟦X⟧),
        Direction fpr m (a * p) (lamVec x) D f ∧ EL.Dir D f ∧ EY.Dir D f ∧ ER.Dir D f)
    (hfree : ∀ x : Fin (w + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow w W ⬝ᵥ lamVec x = 0 → ∀ j : Fin (w + 1),
      LetterFree S ((castMat hL EL.Bm *ᵥ lamVec x) j + (castMat hR ER.Bm *ᵥ lamVec x) j -
        (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (w + 1) *ᵥ lamVec x) j -
        (castMat hK EY.Bm *ᵥ lamVec x) j)) :
    AgreesOnR0 W A (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (w + 1)) := by
  refine free_action_of_strip_lf_small hf hfe hc hcS hr hw hW hρ hLH h0H lH cH h0Y h0L h0R hloc hnb
    A (castMat hK EY.Bm) (castMat hL EL.Bm) (castMat hR ER.Bm) α htwo
    (fun D f => EL.Dir D f ∧ EY.Dir D f ∧ ER.Dir D f) ?_ ?_ ?_ ?_ hfree
  · intro x hLF hx
    obtain ⟨D, f, h1, h2⟩ := hdir x hLF hx
    exact ⟨D, f, h1, h2⟩
  · intro D f hQ j
    have := EY.dlog _ f hQ.2.1 (Fin.cast (by rw [hK]) j)
    rw [castMat_mulVec hK _ (fun l => coeff l f)]
    exact this
  · intro D f hQ j
    have := EL.dlog _ f hQ.1 (Fin.cast (by rw [hL]) j)
    rw [castMat_mulVec hL _ (fun l => coeff l f)]
    exact this
  · intro D f hQ j
    have := ER.dlog _ f hQ.2.2 (Fin.cast (by rw [hR]) j)
    rw [castMat_mulVec hR _ (fun l => coeff l f)]
    exact this

/-- **The `Dir` of a left end of either kind on the test vectors, from the variation.**  Named
input for a terminal end; for an `EndData` end it is `endDir_fcirc`. -/
theorem hYL_of_endData {p a : ℕ} {fpr : Lambda} (hf : Prime fpr) (E : EndData p a)
    {W : LambdaField⟦X⟧} (x : Fin (E.ω.width + 1) → LambdaField)
    (hx : rhoRow E.ω.width W ⬝ᵥ x = 0) {m : ℕ}
    (hspan : Prof.span (cellProfile (E.ω.compose E.R)).2 ≤ m) {D : DerOn LambdaField}
    (hvar : IsVariation D m jtSeries
      (fcirc (jtSeries * gammaPair (E.ω.compose E.R)) W E.ω.width a p x)) :
    (childOf hf (Sum.inl E : EndData p a ⊕ TermData fpr p a)).Dir D
      (fcirc (jtSeries * gammaPair (E.ω.compose E.R)) W E.ω.width a p x) :=
  endDir_fcirc E x hx (isVariation_mono hvar hspan)

/-- **The `Dir` of the right end over the half-turn, from that of the left end.** -/
theorem hYR_of_endData {p a : ℕ} {fpr : Lambda} (hf : Prime fpr) (EL ER : EndData p a)
    (hERω : ER.ω = EL.ω.rotate) (hERR : ER.R = rotate EL.R) {D : DerOn LambdaField}
    {f : LambdaField⟦X⟧} (h : EL.Dir D f) :
    (childOf hf (Sum.inl ER : EndData p a ⊕ TermData fpr p a)).Dir D f :=
  EndData.Dir_of_rotate EL ER hERω hERR h

end SkewRestorationClock.Grid
