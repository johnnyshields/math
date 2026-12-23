-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastRead.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastRead.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastRead.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsLastObs
import SkewRibbonRecognition.Boundary.MixedEmptyProofsFinalReader
import SkewRibbonRecognition.Boundary.MixedEmptyProofsLastCramer

/-!
# The terminal reader at arbitrary letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the formula `rt:mixed-terminal-reader` at a field
of letters `h` other than the generic ones, for fixed enumerations of the fixed phases, so that
the data of `E` and of `U` are read with the same Schur complements.

* `evalH h`: the specialization `h_m ↦ h(m)` of `Λ`, for letters with `h(0) = 1`, `h(m) = 0` for
  `m < 0`.
* `exists_outer_data`: the enumerations of the lower rows, the returned columns and the missing
  copies of an arbitrary connected outer.
* `reader_gen`: the replaced-row determinant of `E = V ∘_μ J` at the letters `h`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix Finset SkewGluing Comparison

section Eval

variable {K : Type*} [Field K] [CharZero K]

/-- The specialization `h_m ↦ h(m)`. -/
noncomputable def evalH (h : ℤ → K) : Lambda →+* K :=
  evalT (PowerSeries.mk fun n : ℕ => h n)

theorem evalH_hh {h : ℤ → K} (hneg : ∀ m, m < 0 → h m = 0) (h0 : h 0 = 1) (m : ℤ) :
    evalH h (hh m) = h m := by
  have hT : coeff 0 (PowerSeries.mk fun n : ℕ => h n) = 1 := by simpa using h0
  unfold evalH
  rw [evalT_hh hT]
  unfold Tz
  by_cases hm : 0 ≤ m
  · rw [if_pos hm, coeff_mk, Int.toNat_of_nonneg hm]
  · rw [if_neg hm]; exact (hneg m (by omega)).symm

end Eval

section Outer

theorem exists_outer_data {V : Diagram} (hV : IsConnectedSkew V) :
    ∃ (xlow : Fin (cellProfile V).1 → Fin (span V))
      (ycol : Fin ((cellProfile V).1 + 1) → Fin (span V))
      (_ : (Fin (span V) ⊕ Unit) ≃ (Fin ((cellProfile V).1 + 1) ⊕ LSet xlow)),
      Function.Injective xlow ∧
      (∀ x : ℤ, (∃ i, (xlow i : ℤ) = x) ↔ (x ∈ betaX V ∧ x ≠ (span V : ℤ))) ∧
      Function.Injective ycol ∧ (∀ y : ℤ, (∃ i, (ycol i : ℤ) = y) ↔ y ∈ betaY V) := by
  classical
  have hM := span_pos hV
  have hMmem : ((span V : ℕ) : ℤ) ∈ betaX V :=
    (mem_betaX_iff_Xw hV _).mpr ⟨by omega, le_rfl, Xw_span hM⟩
  have hk : (betaX V).card = (cellProfile V).1 + 1 := by
    unfold betaX
    rw [card_image_of_injective _ (cellProfile V).2.xi_strictAnti.injective, card_univ,
      Fintype.card_fin]
  set low : Finset ℤ := (betaX V).erase ((span V : ℕ) : ℤ) with hlowdef
  have hlow : ∀ x ∈ low, 0 ≤ x ∧ x < (span V : ℕ) := by
    intro x hx
    rw [hlowdef, Finset.mem_erase] at hx
    have := (mem_betaX_iff_Xw hV x).mp hx.2
    omega
  have hcardX : low.card = (cellProfile V).1 := by
    have : low.card + 1 = (betaX V).card := Finset.card_erase_add_one hMmem
    omega
  have hcardY : (betaY V).card = (cellProfile V).1 + 1 := by
    rw [card_betaY_eq_numRows hV, ← card_betaX_eq_numRows hV, hk]
  obtain ⟨xlow, hxi, hxl⟩ := exists_enum_fin (span V) low hlow (cellProfile V).1 hcardX
  obtain ⟨ycol, hyi, hyc⟩ := exists_enum_fin (span V) (betaY V)
    (fun y hy => by have := (mem_betaY_iff_Yw hV y).mp hy; omega) ((cellProfile V).1 + 1) hcardY
  have hLcard : Fintype.card (LSet xlow) = span V - (cellProfile V).1 := by
    have h1 := Fintype.card_subtype_compl (fun x : Fin (span V) => x ∈ Set.range xlow)
    have h2 : Fintype.card {x : Fin (span V) // x ∈ Set.range xlow} = (cellProfile V).1 := by
      rw [Fintype.card_congr (Equiv.ofInjective xlow hxi).symm, Fintype.card_fin]
    have h3 : Fintype.card {x : Fin (span V) // ¬ x ∈ Set.range xlow} =
        span V - (cellProfile V).1 := by
      rw [h1, h2, Fintype.card_fin]
    exact h3
  have hnM : (cellProfile V).1 ≤ span V := by
    have := Fintype.card_le_of_injective xlow hxi
    simpa using this
  refine ⟨xlow, ycol, Fintype.equivOfCardEq (by simp [Fintype.card_sum, hLcard]; omega), hxi, ?_,
    hyi, hyc⟩
  intro x
  rw [hxl x, hlowdef, Finset.mem_erase]
  exact and_comm

end Outer

section Reader

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ}
  (hph : μ.HasPhases s t) {V : Diagram} (hV : IsConnectedSkew V)
include hl hc hph hV

open scoped Classical in
/-- **`rt:mixed-terminal-reader` at arbitrary letters, for fixed enumerations.** -/
theorem reader_gen (hv : (μ.width : ℤ) ∈ markRows μ) {q : ℕ} (bph cph : Fin q → ℤ)
    (hbi : Function.Injective bph) (hci : Function.Injective cph)
    (hbph : ∀ x, (∃ i, bph i = x) ↔ ((x ∈ markRows μ ∧ x ≠ μ.width) ∨ x ∈ privRows μ))
    (hcph : ∀ x, (∃ i, cph i = x) ↔ ((x ∈ markCols μ t ∧ x ≠ s) ∨ x ∈ privCols μ))
    (αkD : {i // bph i ≤ (μ.width : ℤ)} ≃ {j // cph j ≤ (μ.width : ℤ)})
    (αrD : {i // ¬ bph i ≤ (μ.width : ℤ)} ≃ {j // ¬ cph j ≤ (μ.width : ℤ)}) :
    ∃ ε : ℤˣ, ∀ (h : ℤ → FractionRing Lambda) (_ : ∀ m, m < 0 → h m = 0) (_ : h 0 = 1) (β : ℤ)
      (d : ℕ) (_ : β < μ.period) (_ : d = 0 → β ≤ μ.width)
      (_ : (constBlock h bph cph).det ≠ 0)
      (_ : coeff 0 (elimSchur h μ.period bph cph μ.width t s β d 0 1) ≠ 0)
      (_ : coeff 0 (elimSchur h μ.period bph cph μ.width t s β d 0 0) ≠ 0),
      evalH h (rowRep (cellProfile (μ.compose V)).2 (μ.period * (((span V : ℕ) : ℤ) - d) + β)) =
        (ε : FractionRing Lambda) * ((constBlock h bph cph).det ^ (span V) *
            (capBlock h μ.width bph cph αkD).det) *
          (coeff 0 (elimSchur h μ.period bph cph μ.width t s β d 0 1)) ^ (span V) *
          (tauOf (elimSchur h μ.period bph cph μ.width t s β d)) ^ (cellProfile V).1 *
          ∑ j : Fin ((cellProfile V).1 + 1),
            residual (elimSchur h μ.period bph cph μ.width t s β d) (span V)
                ((cellProfile V).2.zeta j).toNat *
              evalT (tOf (elimSchur h μ.period bph cph μ.width t s β d))
                (topCof (cellProfile V).2 ((cellProfile V).2.zeta j)) := by
  obtain ⟨xlow, ycol, σ, hxi, hxlow, hyi, hycol⟩ := exists_outer_data hV
  obtain ⟨ε, top, htop, hmain⟩ := mixed_elim_actual (K := FractionRing Lambda) hl hc hph hV
    (n := (cellProfile V).1) (M := span V) rfl bph cph hbi hci hbph hcph hv xlow hxi hxlow ycol hyi
    hycol σ αkD αrD
  have hE := hl.isConnectedSkew_compose hV
  have hM : (cellProfile V).2.xi 0 = span V := (span_eq_xi_zero hV).symm
  obtain ⟨s', hs'⟩ := outer_expansion_map (K := FractionRing Lambda) (cellProfile V).2 hM xlow hxi
    hxlow ycol hyi hycol
  refine ⟨ε * s', fun h hneg h0 β d hβ hdβ hD hG hA => ?_⟩
  have hmain' := hmain h hneg β d hβ hdβ hD hG hA
  have htop' : (betaX (μ.compose V)).orderEmbOfFin rfl top = (cellProfile (μ.compose V)).2.xi 0 := by
    rw [htop, ← span_eq_xi_zero hE, MarkedInner.span_compose hV hl]; ring
  have hsrc := source_expansion_map (evalH h) (card_eq_src hl hV)
    top htop' (μ.period * (((span V : ℕ) : ℤ) - d) + β)
  have hT := coeff_zero_tOf (elimSchur h μ.period bph cph μ.width t s β d) hG hA
  have hsum := hs' (tOf (elimSchur h μ.period bph cph μ.width t s β d)) hT
    (fun y => residual (elimSchur h μ.period bph cph μ.width t s β d) (span V) y.toNat)
  simp only [Int.toNat_natCast, residual] at hsum
  simp only [evalH_hh hneg h0] at hsrc
  rw [det_updateRow_eq_adjugate, det_updateRow_eq_adjugate] at hmain'
  refine hsrc.symm.trans (hmain'.trans ?_)
  simp only [residual]
  rw [hsum]
  push_cast [Units.val_mul]
  ring

end Reader

end SkewRibbonRecognition
