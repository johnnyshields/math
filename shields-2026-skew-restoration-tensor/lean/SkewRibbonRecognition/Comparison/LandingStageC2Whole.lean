-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingStageC2Whole.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingStageC2Whole.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingStageC2Whole.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingStageC2Avan
import SkewRibbonRecognition.Comparison.LandingStageC2Zero

/-!
# The whole data of an ordinary landing from the finite block

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: the fine finite block gives the
data consumed by the whole response, `WholeData`, in the coherent-degree form.

From the conclusions of `ph:killing` (`landing_finite_block`) alone:

* `hb`, the outside constancy of the first constant `b_1 = F_1 - A x`, is the last conclusion;
* `hmid`, the outside constancy of `F_2, …, F_M`, is the second together with `F_M = 0`;
* `coh`, the coherent form `A_PP = C_PP / R_0`, `A_GG = R_0 C_GG`, `A_PG`, `A_GP` constant, is
  `coherentForm_of_clock_only`: the first matrix depends on the clock alone because each low
  coordinate has its actual high mate (`fineMates_of_ordinary`);
* `h0`, the outside independence of `F_0`, is the triangular argument of
  `der_coeffZ_zero_kindF`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlg5 {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData}

section Letters

variable {t : ℕ}

/-- **An outside coordinate does not move the low letters of the fine alphabet.** -/
theorem partialField_alphabet_outside (j : OutIn L) (m : ℤ) (hm : m ≤ (L.μ.width : ℤ)) :
    partialField (inFine L j) (alphabet (fineH L t) m) = 0 := by
  have hp : ∀ x : ℤ, (L.μ.width : ℤ) < x → m < x := fun x hx => by omega
  rcases j with p | g
  · have h1 := serDer_partialField_fineH_P (t := t) (outPC p : FineCoords L) p.val.toNat
      (partial_P_outP p) (fun n => partial_G_of_not_mem t _
        (eulerSet_disjoint_gSet t (outPC_mem_eulerSet p)) n)
    have h2 : (L.μ.width : ℤ) < (p.val.toNat : ℤ) := by
      have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp p.2).1).1
      omega
    rw [show inFine L (.inl p) = outPC p from rfl,
      der_alphabet_of_serDer _ _ _ _ h1 m, alphabet_neg _ (by omega)]
  · have h1 := serDer_partialField_fineH_G (t := t) (outGC g : FineCoords L) g.val.toNat
      (fun n => partial_P_of_not_mem _ (outGC_not_mem_eulerSet g) n) (partial_G_outG g)
    have h2 : (L.μ.width : ℤ) < (g.val.toNat : ℤ) := by
      have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).1
      omega
    rw [show inFine L (.inr g) = outGC g from rfl,
      der_alphabet_of_serDer _ _ _ _ h1 m, alphabet_neg _ (by omega)]

end Letters

section Assembly

variable {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ} {M : ℕ}

/-- The conclusions of `ph:killing` at an ordinary landing that the whole data consumes
(`landing_finite_block`): `F_M = 0`, the outside constancy of `F_n`, `2 ≤ n < M`, of the first
matrix, and of the first constant. -/
structure FiniteBlockOut (L : LandingData) (s t : ℕ) (δ : ℤ) (B₀ C₀ : Fin k → ℤ) (M : ℕ) :
    Prop where
  top : ∀ i, fineF L t L.μ.period.toNat s δ B₀ C₀ (M : ℤ) i = 0
  mid : ∀ n : ℤ, 2 ≤ n → n < M → ∀ i j,
    partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ n i) = 0
  hess : ∀ i j j', partialField (inFine L j') (partialField (inFine L j)
    (fineF L t L.μ.period.toNat s δ B₀ C₀ 1 i)) = 0
  affine : ∀ i j', partialField (inFine L j')
    (fineF L t L.μ.period.toNat s δ B₀ C₀ 1 i - ∑ j, partialField (inFine L j)
      (fineF L t L.μ.period.toNat s δ B₀ C₀ 1 i) * coordElt (inFine L j)) = 0

/-- The conclusions of `landing_finite_block` give the finite block output. -/
theorem finiteBlockOut_of_conclusion
    (h : (∀ i, fineF L t L.μ.period.toNat s δ B₀ C₀ (M : ℤ) i = 0) ∧
      (∀ n : ℤ, 2 ≤ n → n < M → ∀ i j,
        partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ n i) = 0) ∧
      (∀ i j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 1 i)
        = -partialField (inFine L i) (fineF L t L.μ.period.toNat s δ B₀ C₀ 1 j)) ∧
      (∀ i j j', partialField (inFine L j') (partialField (inFine L j)
        (fineF L t L.μ.period.toNat s δ B₀ C₀ 1 i)) = 0) ∧
      (∀ i j', partialField (inFine L j')
        (fineF L t L.μ.period.toNat s δ B₀ C₀ 1 i - ∑ j, partialField (inFine L j)
          (fineF L t L.μ.period.toNat s δ B₀ C₀ 1 i) * coordElt (inFine L j)) = 0)) :
    FiniteBlockOut L s t δ B₀ C₀ M :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **The whole data of an ordinary landing from the finite block.**  Given the conclusions of
`ph:killing`, the native lists of an ordinary finer, and the unit fixed symbol, the data consumed by
the whole response holds: the coherent form of the first matrix, the outside independence of the
neutral order `F_0`, and the outside constancy of `F_2, …, F_M` and of the first constant. -/
noncomputable def wholeData_of_landing (hmix : ¬ L.μ.case.IsMixed) (hs : s ∈ lowPPositions L)
    (hr : L.μ.period.toNat ≠ 0) (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ)
    (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) (hphi : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (hlo : ∀ b, B₀ b ≤ (L.μ.width : ℤ) ↔ C₀ b ≤ (L.μ.width : ℤ)) (hM : 2 ≤ M)
    (fb : FiniteBlockOut L s t δ B₀ C₀ M) : WholeData L s t δ B₀ C₀ M :=
  have hmid : ∀ n : ℤ, 2 ≤ n → n ≤ M → ∀ i j,
      partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ n i) = 0 := fun n h2 hn i j => by
    rcases hn.lt_or_eq with h | h
    · exact fb.mid n h2 h i j
    · rw [h, fb.top i, map_zero]
  have hF2 : ∀ o j, partialField (inFine L j)
      (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) = 0 := fun o j => hmid 2 le_rfl (by exact_mod_cast hM) o j
  { hmix := hmix
    hs := hs
    hr := hr
    lists := hl
    hD := hD
    hin := hin
    coh := coherentForm_of_clock_only hs hD (fun c hc' o j =>
      partialField_fineA_of_ne_clock hl hD hin (fineMates_of_ordinary hc hW hphi) hF2
        (fun o j j' => fb.hess o j j') c hc' o j)
    h0 := fun o j => by
      have hsl : (s : ℤ) ≤ L.μ.width := by
        simp only [lowPPositions, Finset.mem_filter, Finset.mem_range] at hs
        omega
      exact der_coeffZ_zero_kindF (partialField (inFine L j)) L.μ.period.toNat
        (fun m hm => alphabet_neg _ hm) (Int.natCast_nonneg _)
        (fun m hm => partialField_alphabet_outside j m hm) hlo hsl hl.hC hD _ δ _
        (fun hk => hin o (by simpa using hk))
    hmid := fun m hm2 hmM o j => hmid (m : ℤ) (by exact_mod_cast hm2) (by exact_mod_cast hmM) o j
    hb := fun o j => by
      unfold fineB
      exact fb.affine o j }

end Assembly

end SkewRibbonRecognition.Comparison
