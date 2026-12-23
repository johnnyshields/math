-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/OccurrenceWindows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/OccurrenceWindows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/OccurrenceWindows.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.ChainOrder
import SkewRibbonPeriod.Aligned.Lift.TailCaps
import SkewRibbonPeriod.Aligned.Lift.NumeratorLinks

/-!
# The windows of an occurrence

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "the first
and last `q` windows" `g_{V,±}` of an occurrence `V` of the high prime in the proper matrix of the
parent, as polynomials of degree below `q` with constant term one, and the native identity
`g_{V,+} g_{V,-} ≡ g_{U,+} g_{U,-} (mod z^q)`.

`blockLowW`, `blockUpW` are the lower and upper window polynomials of the lists of the block
`s..e` of the proper matrix; `OccurrenceData` is the pair of facts on a profile of function
`s_{Z ∘_η U}` that `block_native_link` proves for `span Z ≥ 2`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response Polynomial SkewCoframeRigidity.CapRecognition

/-- The row list of the block `s..e` of the proper matrix of `P`. -/
def Ib {n : ℕ} (P : Profile n) (s e : ℕ) : Fin (e - s) → ℤ := fun i => xN P (s + 2 + i) - zN P e

/-- The column list of the block `s..e` of the proper matrix of `P`. -/
def Cb {n : ℕ} (P : Profile n) (s e : ℕ) : Fin (e - s) → ℤ := fun i => zN P (s + i) - zN P e

/-- The top label of the block `s..e` of the proper matrix of `P`. -/
def Nb {n : ℕ} (P : Profile n) (s e : ℕ) : ℤ := xN P (s + 1) - zN P e

/-- The lower window polynomial of a block. -/
noncomputable def blockLowW {n : ℕ} (P : Profile n) (s e q : ℕ) : LamK[X] :=
  winR (Ib P s e) (Cb P s e) q

/-- The upper window polynomial of a block. -/
noncomputable def blockUpW {n : ℕ} (P : Profile n) (s e q : ℕ) : LamK[X] :=
  winL (Ib P s e) (Cb P s e) (Nb P s e) q

/-- The lower window polynomial of an occurrence `x = (s + 1, e - s + 1)`. -/
noncomputable def occLow {n : ℕ} (P : Profile n) (x : ℕ × ℕ) (q : ℕ) : LamK[X] :=
  blockLowW P (x.1 - 1) (x.1 + x.2 - 2) q

/-- The upper window polynomial of an occurrence `x = (s + 1, e - s + 1)`. -/
noncomputable def occUp {n : ℕ} (P : Profile n) (x : ℕ × ℕ) (q : ℕ) : LamK[X] :=
  blockUpW P (x.1 - 1) (x.1 + x.2 - 2) q

theorem occLow_eq {n : ℕ} (P : Profile n) {s e : ℕ} (h : s ≤ e) (q : ℕ) :
    occLow P (s + 1, e - s + 1) q = blockLowW P s e q := by
  unfold occLow
  simp only
  rw [show s + 1 - 1 = s by omega, show s + 1 + (e - s + 1) - 2 = e by omega]

theorem occUp_eq {n : ℕ} (P : Profile n) {s e : ℕ} (h : s ≤ e) (q : ℕ) :
    occUp P (s + 1, e - s + 1) q = blockUpW P s e q := by
  unfold occUp
  simp only
  rw [show s + 1 - 1 = s by omega, show s + 1 + (e - s + 1) - 2 = e by omega]

/-- The lower window of the proper lists of a profile. -/
noncomputable def lowW {n : ℕ} (P : Profile n) (q : ℕ) : LamK[X] :=
  winR (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) q

/-- The upper window of the proper lists of a profile. -/
noncomputable def upW {n : ℕ} (P : Profile n) (q : ℕ) : LamK[X] :=
  winL (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) (P.xi 0) q

/-- **The windows of a profile with the two singleton cuts.** -/
theorem profile_win_facts {m : ℕ} (G : Profile m) {q : ℕ} (hq : 0 < q) (hN : (q : ℤ) ≤ G.xi 0)
    (hlo : height (Finset.univ.image G.xi) (Finset.univ.image G.zeta) ((q : ℤ) - 1) = 1)
    (hup : height (Finset.univ.image G.xi) (Finset.univ.image G.zeta) (G.xi 0 - q) = 1) :
    (TruncEq q (lowC G) (lowW G q) ∧ (lowW G q).natDegree < q ∧ (lowW G q).coeff 0 = 1) ∧
      (TruncEq q (upC G) (upW G q) ∧ (upW G q).natDegree < q ∧ (upW G q).coeff 0 = 1) := by
  have hI : StrictAnti (G.xi ∘ Fin.succ) := fun a b h =>
    G.xi_strictAnti (Fin.succ_lt_succ_iff.2 h)
  have hC : StrictAnti (G.zeta ∘ Fin.castSucc) := fun a b h =>
    G.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.2 h)
  have hle : ∀ i, (G.zeta ∘ Fin.castSucc) i ≤ (G.xi ∘ Fin.succ) i := fun i => G.zeta_le_xi_succ i
  have hpos : ∀ j, 0 < (G.zeta ∘ Fin.castSucc) j := proper_zeta_pos G
  have hIN : ∀ i, (G.xi ∘ Fin.succ) i < G.xi 0 := fun i => G.xi_strictAnti (Fin.succ_pos i)
  have c1 := cut_of_height_one G (c := (q : ℤ) - 1) (by omega) (by omega) hlo
  have c2 := cut_of_height_one G (c := G.xi 0 - q) (by omega) (by omega) hup
  refine ⟨?_, ?_⟩
  · exact winR_facts hI hC hle hpos hq (fun i => by
      have := c1 i
      simp only [Function.comp_apply]
      omega)
  · refine winL_facts hI hC hle hIN hq (fun i => ?_)
    have := c2 i
    simp only [Function.comp_apply]
    constructor
    · intro h; by_contra h'; have := this.2 (by omega); omega
    · intro h; by_contra h'; have := this.1 (by omega); omega

/-- The block lists of a block profile are its proper lists. -/
theorem block_lists_eq {n : ℕ} (P : Profile n) {s e : ℕ} (G : Profile (e - s))
    (hG1 : ∀ i : Fin (e - s + 1), G.xi i = xN P (s + 1 + i) - zN P e)
    (hG2 : ∀ i : Fin (e - s + 1), G.zeta i = zN P (s + i) - zN P e) :
    (G.xi ∘ Fin.succ) = Ib P s e ∧ (G.zeta ∘ Fin.castSucc) = Cb P s e ∧ G.xi 0 = Nb P s e := by
  refine ⟨funext fun i => ?_, funext fun i => ?_, ?_⟩
  · simp only [Function.comp_apply, Ib, hG1, Fin.val_succ]
    congr 2; omega
  · simp only [Function.comp_apply, Cb, hG2, Fin.val_castSucc]
  · rw [hG1]; simp [Nb]

theorem blockLowW_eq {n : ℕ} (P : Profile n) {s e : ℕ} (G : Profile (e - s))
    (hG1 : ∀ i : Fin (e - s + 1), G.xi i = xN P (s + 1 + i) - zN P e)
    (hG2 : ∀ i : Fin (e - s + 1), G.zeta i = zN P (s + i) - zN P e) (q : ℕ) :
    blockLowW P s e q = lowW G q := by
  obtain ⟨h1, h2, -⟩ := block_lists_eq P G hG1 hG2
  unfold blockLowW lowW
  rw [h1, h2]

theorem blockUpW_eq {n : ℕ} (P : Profile n) {s e : ℕ} (G : Profile (e - s))
    (hG1 : ∀ i : Fin (e - s + 1), G.xi i = xN P (s + 1 + i) - zN P e)
    (hG2 : ∀ i : Fin (e - s + 1), G.zeta i = zN P (s + i) - zN P e) (q : ℕ) :
    blockUpW P s e q = upW G q := by
  obtain ⟨h1, h2, h3⟩ := block_lists_eq P G hG1 hG2
  unfold blockUpW upW
  rw [h1, h2, h3]

/-- The facts on a profile of function `s_{Z ∘_η U}` that make its windows native. -/
def OccurrenceData (η : MarkedInner) (Z : Diagram) : Prop :=
  CutsOf η Z ∧ ∀ (m : ℕ) (G : Profile m), G.schur = cellSchur (η.compose Z) →
    G.xi 0 = ((span Z * η.period.toNat + η.width : ℕ) : ℤ) →
    TruncEq η.period.toNat (lowC G * upC G) (rowCapProd η (span Z))

theorem occurrenceData_of_two_le {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {Z : Diagram} (hZ : IsConnectedSkew Z) (hZ2 : 2 ≤ span Z) : OccurrenceData η Z :=
  ⟨cutsOf_of_two_le hη hq hZ hZ2, fun _ G hGs htop =>
    block_native_link hη hq hZ hZ2 (J := span Z + 1) (by omega) G hGs htop.symm⟩

end SkewRibbonPeriod
