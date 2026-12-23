-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/DeterminantImport.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/DeterminantImport.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/DeterminantImport.lean (dependency closure of the cell admission)
import SkewCornerDescent.Matrix.OriginalIntrinsicOrder
import SkewCornerDescent.Matrix.OriginalNormalOrders
import SkewCornerDescent.FullWindowInheritedBoundary
import CornerGluing.ComponentOrders
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The determinant import

In `prop:determinant-import` the residue match is at the original prime and the defect
is a rational function in the original generators. The connected prime supplies the
normal coordinate. Regular denominators are units in that chart, so the normal order
bounds apply to the original rational defect, with infinite order for zero.
-/

noncomputable section

namespace SkewPeriodComparison.DeterminantImport

open CornerGluing SkewCornerDescent SkewCornerDescent.Matrix
open SkewCornerDescent.Matrix.SelectedCoordinate

noncomputable local instance otherRatAlgebra (N : ℕ+) : Algebra ℚ (OtherField N) :=
  OreLocalization.instAlgebra

/-- The principal ideal of the actual connected prime. -/
abbrev primeIdeal (D : Diagram) (hD : IsConnectedSkew D) : Ideal Lambda :=
  Ideal.span ({cellSchur D hD.1} : Set Lambda)

instance primeIdeal_isPrime (D : Diagram) (hD : IsConnectedSkew D) : (primeIdeal D hD).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime (irreducible_cellSchur hD).prime

/-- The residue field before any generator is eliminated. -/
abbrev PrimeResidue (D : Diagram) (hD : IsConnectedSkew D) :=
  FractionRing (Lambda ⧸ primeIdeal D hD)

/-- The original polynomial residue. -/
def originalResidue (D : Diagram) (hD : IsConnectedSkew D) : Lambda →+* PrimeResidue D hD :=
  (algebraMap (Lambda ⧸ primeIdeal D hD) (PrimeResidue D hD)).comp
    (Ideal.Quotient.mk (primeIdeal D hD))

/-- A connected prime supplies its affine coordinate by its own corner expansion. -/
def determinantCoordinate (D : Diagram) (hD : IsConnectedSkew D) : SelectedCoordinate D hD :=
  Classical.choice (exists_selectedCoordinate hD)

private theorem map_rat_aeval {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (f : R →+* S) (x : R) (p : Polynomial ℚ) :
    f (Polynomial.aeval x p) = Polynomial.aeval (f x) p :=
  (Polynomial.aeval_algHom_apply f.toRatAlgHom x p).symm

/-- Evaluate the reduced numerator and denominator of the rational function. In the
actual closure coordinate the denominator survives, as proved in the transport below. -/
def rationalAt {K : Type*} [Field K] [Algebra ℚ K] (x : K) (ρ : RatFunc ℚ) : K :=
  Polynomial.aeval x ρ.num / Polynomial.aeval x ρ.denom

private theorem map_rationalAt {K L : Type*} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
    (f : K →+* L) (x : K) (ρ : RatFunc ℚ) :
    f (rationalAt x ρ) = rationalAt (f x) ρ := by
  simp only [rationalAt, map_div₀, map_rat_aeval]

private theorem exists_residue_transport {D : Diagram} {hD : IsConnectedSkew D}
    (c : SelectedCoordinate D hD) :
    ∃ f : PrimeResidue D hD →+* OtherField c.top,
      ∀ P : Lambda, f (originalResidue D hD P) = c.residueMap P := by
  let I := primeIdeal D hD
  have hker : RingHom.ker c.residueMap = I := by
    ext P
    rw [RingHom.mem_ker, c.residueMap_eq_zero_iff, Ideal.mem_span_singleton]
  have hk : ∀ P ∈ I, c.residueMap P = 0 := fun P hP => RingHom.mem_ker.mp (hker.symm ▸ hP)
  let g : Lambda ⧸ I →+* OtherField c.top := Ideal.Quotient.lift I c.residueMap hk
  have hg : Function.Injective g := RingHom.lift_injective_of_ker_le_ideal I hk hker.le
  refine ⟨IsFractionRing.lift (g := g) hg, ?_⟩
  intro P
  change IsFractionRing.lift (K := PrimeResidue D hD) hg
    (algebraMap (Lambda ⧸ I) (PrimeResidue D hD) (Ideal.Quotient.mk I P)) = _
  exact (IsFractionRing.lift_algebraMap hg _).trans (Ideal.Quotient.lift_mk I c.residueMap hk)

/-- The unchanged rational defect in the original field, not a truncated normal series. -/
def determinantDefect {n m t : ℕ} (P : Profile n) (A : Profile m) (H : Profile t)
    (v b : ℕ) (ρ : RatFunc ℚ) : actualField :=
  originalMap P.schur ^ v * (originalMap A.schur / originalMap P.schur ^ 2) ^ b -
    rationalAt (originalMap H.schur / originalMap P.schur ^ 2) ρ

/-- A regular rational function has order at most `k` if every regular clearing has a
numerator of extended multiplicity at most `k`. The regular representative prevents vacuity. -/
structure DefectOrderLE (ψ : Lambda) (Θ : actualField) (k : ℕ) : Prop where
  regular : ∃ F G : Lambda, (¬ ψ ∣ G) ∧ originalMap F / originalMap G = Θ
  bound : ∀ F G : Lambda, (¬ ψ ∣ G) → originalMap F / originalMap G = Θ →
    emultiplicity ψ F ≤ (k : ℕ∞)

private theorem mapped_inv_unit {R K : Type*} [CommRing R] [Field K] (f : R →+* K) (u : Rˣ) :
    f (↑(u⁻¹) : R) = (f (u : R))⁻¹ := by
  have hn := (u.isUnit.map f).ne_zero
  apply mul_right_cancel₀ hn
  rw [← map_mul, Units.inv_mul, map_one, inv_mul_cancel₀ hn]

private theorem series_inv_unit {R K : Type*} [CommRing R] [Field K]
    (f : R →+* PowerSeries K) (u : Rˣ) :
    f (↑(u⁻¹) : R) = (f (u : R))⁻¹ := by
  have hn : PowerSeries.constantCoeff (f (u : R)) ≠ 0 :=
    (u.isUnit.map (PowerSeries.constantCoeff.comp f)).ne_zero
  apply (PowerSeries.eq_inv_iff_mul_eq_one hn).mpr
  rw [← map_mul, Units.inv_mul, map_one]

private theorem regular_unit_of_residue {D : Diagram} {hD : IsConnectedSkew D}
    (c : SelectedCoordinate D hD) {x : c.RegularRing} (hx : c.regularResidue x ≠ 0) : IsUnit x := by
  obtain ⟨F, G, h⟩ := IsLocalization.exists_mk'_eq c.selectedIdeal.primeCompl x
  rw [← h, c.regularResidue_fraction] at hx
  refine h ▸ (IsLocalization.AtPrime.isUnit_mk'_iff c.RegularRing c.selectedIdeal F G).mpr ?_
  intro hi
  exact hx (by rw [RingHom.mem_ker.mp hi, zero_div])

private theorem regular_defect_transport {D : Diagram} {hD : IsConnectedSkew D}
    (c : SelectedCoordinate D hD) {n m t : ℕ}
    (P : Profile n) (A : Profile m) (H : Profile t) (v b : ℕ) (ρ : RatFunc ℚ)
    (hf : c.residueMap P.schur ≠ 0)
    (ht : Transcendental ℚ (c.residueMap H.schur / c.residueMap P.schur ^ 2)) :
    ∃ θ : c.RegularRing, c.regularEmbedding θ = determinantDefect P A H v b ρ ∧
      c.normalSeries θ = c.originalDeterminantDefect P A H v b ρ.num ρ.denom := by
  let i := algebraMap Lambda c.RegularRing
  let den : c.selectedIdeal.primeCompl := ⟨P.schur, fun hm => hf (RingHom.mem_ker.mp hm)⟩
  have hfu : IsUnit (i P.schur) := IsLocalization.map_units c.RegularRing den
  let f := hfu.unit
  have hF : (f : c.RegularRing) = i P.schur := hfu.unit_spec
  let u := i H.schur * (↑(f⁻¹) : c.RegularRing) ^ 2
  have hr : c.regularResidue u = c.residueMap H.schur / c.residueMap P.schur ^ 2 := by
    simp only [u, map_mul, map_pow, mapped_inv_unit, hF, i, c.regularResidue_polynomial,
      div_eq_mul_inv, inv_pow]
  have hp : c.regularResidue (Polynomial.aeval u ρ.denom) ≠ 0 := by
    rw [map_rat_aeval, hr]
    exact fun hz => ρ.denom_ne_zero (transcendental_iff.mp ht _ hz)
  let hpU := regular_unit_of_residue c hp
  let p := hpU.unit
  have hP : (p : c.RegularRing) = Polynomial.aeval u ρ.denom := hpU.unit_spec
  let θ := i P.schur ^ v * (i A.schur * (↑(f⁻¹) : c.RegularRing) ^ 2) ^ b -
    Polynomial.aeval u ρ.num * (↑(p⁻¹) : c.RegularRing)
  refine ⟨θ, ?_, ?_⟩
  · simp only [θ, map_sub, map_mul, map_pow, mapped_inv_unit, hP, map_rat_aeval, hF, i,
      c.regularEmbedding_polynomial, u, determinantDefect, rationalAt, div_eq_mul_inv, inv_pow]
  · simp only [θ, map_sub, map_mul, map_pow, series_inv_unit, hP, map_rat_aeval, hF, i,
      c.normalSeries_polynomial, u, originalDeterminantDefect, originalRationalFunctionSeries]

private theorem order_le_of_normalOrder {D : Diagram} {hD : IsConnectedSkew D}
    (c : SelectedCoordinate D hD) {θ : c.RegularRing} {Θ : actualField}
    (he : c.regularEmbedding θ = Θ) {k : ℕ}
    (hk : PowerSeries.order (c.normalSeries θ) ≤ (k : ℕ∞)) :
    DefectOrderLE (cellSchur D hD.1) Θ k := by
  constructor
  · obtain ⟨F, G, h⟩ := IsLocalization.exists_mk'_eq c.selectedIdeal.primeCompl θ
    refine ⟨F, G, fun hd => G.2 ((c.mem_selectedIdeal G).mpr hd), ?_⟩
    rw [← c.regularEmbedding_fraction, h, he]
  · intro F G hg hrep
    let y : c.selectedIdeal.primeCompl := ⟨G, fun hm => hg ((c.mem_selectedIdeal G).mp hm)⟩
    have hθ : IsLocalization.mk' c.RegularRing F y = θ := by
      apply c.regularEmbedding_injective
      rw [c.regularEmbedding_fraction, he]
      exact hrep
    have hn : c.normalSeries θ ≠ 0 := by
      intro hz
      rw [hz, PowerSeries.order_zero] at hk
      exact (not_le_of_gt (ENat.natCast_lt_top k)) hk
    let j := (PowerSeries.order (c.normalSeries θ)).toNat
    have hc : PowerSeries.coeff j (c.normalSeries (IsLocalization.mk' c.RegularRing F y)) ≠ 0 := by
      rw [hθ]
      exact PowerSeries.coeff_order hn
    calc
      emultiplicity (cellSchur D hD.1) F ≤ (j : ℕ∞) := c.normalSeries_fraction_order_le F y j hc
      _ = PowerSeries.order (c.normalSeries θ) := PowerSeries.coe_toNat_order hn
      _ ≤ (k : ℕ∞) := hk

/-- Actual full windows, their realized overlap and horizontal edge, and the two matching
ordinary private cuts. Profiles are southwest normalized; the translations retain all cells. -/
structure OrdinaryWindow {n s m t : ℕ} (P : Profile n) (W : Profile s)
    (A : Profile m) (H : Profile t) (d : ℤ) where
  step : ℤ × ℤ
  windowShift : ℤ × ℤ
  overlapShift : ℤ × ℤ
  horizontalShift : ℤ × ℤ
  step_content : content step = d
  complete : P.cells.filter (fun x => d ≤ content x ∧ content x < P.xi 0) =
    translate step (P.cells.filter fun x => 0 ≤ content x ∧ content x < P.xi 0 - d)
  first : translate windowShift W.cells = P.cells.filter
    (fun x => 0 ≤ content x ∧ content x < P.xi 0 - d)
  overlap : P.cells ∪ translate step P.cells = translate overlapShift A.cells
  horizontal : originalHorizontalClosure P = translate horizontalShift H.cells
  cutHi : diagLo P.cells d = diagHi P.cells d
  cutLo : diagLo P.cells (P.xi 0 - d) = diagHi P.cells (P.xi 0 - d)
  previousHi : diagLo P.cells (d - 1) = diagHi P.cells (d - 1)
  previousLo : diagLo P.cells (P.xi 0 - d - 1) = diagHi P.cells (P.xi 0 - d - 1)
  lo : ℤ × ℤ
  prevLo : ℤ × ℤ
  hi : ℤ × ℤ
  prevHi : ℤ × ℤ
  lo_mem : lo ∈ P.cells
  prevLo_mem : prevLo ∈ P.cells
  hi_mem : hi ∈ P.cells
  prevHi_mem : prevHi ∈ P.cells
  lo_content : content lo = P.xi 0 - d
  prevLo_content : content prevLo = P.xi 0 - d - 1
  hi_content : content hi = d
  prevHi_content : content prevHi = d - 1
  directions : lo.2 = prevLo.2 ↔ hi.2 = prevHi.2

/-- The actual whole board is a row or column of `b` empty copies of a span-`δ` inner. -/
def LiteralRoot (U : Diagram) (b : ℕ) (δ : ℤ) : Prop :=
  ∃ E : Diagram, IsConnectedSkew E ∧ span E = δ.toNat ∧ (emptyMarkH E).IsLegal ∧
    (U = (emptyMarkH E).compose (horizontalRow b) ∨
      U = (emptyMarkH E).compose (verticalColumn b))

private theorem literalRoot_of_proper {U : Diagram} {b : ℕ} {δ : ℤ}
    (h : ∃ E : Diagram, IsConnectedSkew E ∧ span E = δ.toNat ∧ (emptyMarkH E).IsLegal ∧
      2 ≤ E.card ∧ (∃ x ∈ E, ∃ y ∈ E, x.1 ≠ y.1 ∧ x.2 ≠ y.2) ∧
      2 ≤ (horizontalRow b).card ∧ 2 ≤ (verticalColumn b).card ∧
      (U = (emptyMarkH E).compose (horizontalRow b) ∨
        U = (emptyMarkH E).compose (verticalColumn b))) : LiteralRoot U b δ := by
  obtain ⟨E, hE, hs, hl, -, -, -, -, hr⟩ := h
  exact ⟨E, hE, hs, hl, hr⟩

/-- Nonzero rational-factor exponents on two actual classes of the eliminated response word. -/
def TwoActive {D : Diagram} {hD : IsConnectedSkew D} (c : SelectedCoordinate D hD)
    {n s : ℕ} (P : Profile n) (W : Profile s) (v b : ℕ) : Prop :=
  ∃ X Y : c.OriginalResponseClass P, X ≠ Y ∧
    c.originalResponseClassExponent P W v b X ≠ 0 ∧
    c.originalResponseClassExponent P W v b Y ≠ 0

private theorem delta_pos {n : ℕ} (P : Profile n) {b : ℕ} {δ : ℤ}
    (hspan : P.xi 0 = (b : ℤ) * δ) : 0 < δ := by
  have htop : 0 < P.xi 0 := by
    rw [← P.topVar_coe]
    exact_mod_cast P.topVar.pos
  by_contra! h
  have hz : (0 : ℤ) ≤ b := by positivity
  exact (not_le_of_gt htop) (hspan.symm ▸ mul_nonpos_of_nonneg_of_nonpos hz h)

/-- `prop:determinant-import`: the original-coordinate determinant order or the literal root.
The two improvements use the actual response classes and the pure inventory, respectively. -/
theorem determinant_import {D : Diagram} (hD : IsConnectedSkew D) {n s m t : ℕ}
    (P : Profile n) (W : Profile s) (A : Profile m) (H : Profile t)
    {b v r : ℕ} {δ : ℤ} (hv : 0 < v) (hvb : v + 2 ≤ b) (hr : 0 < r)
    (hcop : Nat.Coprime b v) (hspan : P.xi 0 = (b : ℤ) * δ)
    (windows : OrdinaryWindow P W A H (((b - v : ℕ) : ℤ) * δ))
    (Λ : Lambda) (hprime : primeOrder (cellSchur D hD.1) Λ = r)
    (hmax : ∀ E : Diagram, ∀ hE : IsConnectedSkew E,
      cellSchur E hE.1 ∣ Λ → span E ≤ span D)
    (hKU : cellSchur (diagramInterior P.cells) P.isSkew_cells.interior = Λ ^ b)
    (hKW : cellSchur (diagramInterior W.cells) W.isSkew_cells.interior = Λ ^ v)
    (ρ : RatFunc ℚ)
    (hmatch : let res := originalResidue D hD
      res P.schur ^ v / res W.schur ^ b = rationalAt (res H.schur / res P.schur ^ 2) ρ) :
    let c := determinantCoordinate D hD
    let Θ := determinantDefect P A H v b ρ
    (DefectOrderLE (cellSchur D hD.1) Θ (r * (b - v)) ∨ LiteralRoot P.cells b δ) ∧
    (TwoActive c P W v b → DefectOrderLE (cellSchur D hD.1) Θ (r * (b - v) - 1)) ∧
    (Λ = cellSchur D hD.1 →
      DefectOrderLE (cellSchur D hD.1) Θ (b - v - 1) ∨ LiteralRoot P.cells b δ) := by
  let c := determinantCoordinate D hD
  let d : ℤ := ((b - v : ℕ) : ℤ) * δ
  have hd : 0 ≤ d := mul_nonneg (by positivity) (delta_pos P hspan).le
  have hP : (jtMatrix (fun j : Fin n => P.xi j.succ) (fun j => P.zeta j.castSucc)).det =
      Λ ^ b := by
    simpa only [betaDet, jtMatrix] using P.minorDet_eq_interiorSchur.trans hKU
  have hW : (jtMatrix (fun j : Fin s => W.xi j.succ) (fun j => W.zeta j.castSucc)).det =
      Λ ^ v := by
    simpa only [betaDet, jtMatrix] using W.minorDet_eq_interiorSchur.trans hKW
  have hM : ∀ E ∈ edgeComponents (diagramInterior P.cells), span E ≤ (c.top : ℕ) := by
    intro E hE
    let hConn := isConnectedSkew_component P.isSkew_cells.interior hE
    have hdiv : cellSchur E hConn.1 ∣ Λ ^ b := by
      rw [← hKU]
      exact component_cellSchur_dvd P.isSkew_cells.interior hE
    rw [c.span_eq]
    exact hmax E hConn ((irreducible_cellSchur hConn).prime.dvd_of_dvd_pow hdiv)
  have hC : 0 < originalSelectedCount (hD := hD) P := by
    rw [originalSelectedCount_eq_primeOrder, hP,
      primeOrder_pow (irreducible_cellSchur hD).prime, hprime]
    exact Nat.mul_pos (by omega) hr
  obtain ⟨transport, ht⟩ := exists_residue_transport c
  have hm := congrArg transport hmatch
  have hdep : c.residueMap P.schur ^ v / c.residueMap W.schur ^ b =
      Polynomial.aeval (c.residueMap H.schur / c.residueMap P.schur ^ 2) ρ.num /
        Polynomial.aeval (c.residueMap H.schur / c.residueMap P.schur ^ 2) ρ.denom := by
    simpa only [map_div₀, map_pow, map_rat_aeval, ht, rationalAt] using hm
  obtain ⟨θ, hθ, hs⟩ := regular_defect_transport c P A H v b ρ
    (c.originalSchur_residue_ne_zero P hC hM)
    (c.originalHorizontalClosure_residue_transcendental P H windows.horizontalShift
      windows.horizontal hC hM)
  have bound (k : ℕ) (hk : PowerSeries.order
      (c.originalDeterminantDefect P A H v b ρ.num ρ.denom) ≤ (k : ℕ∞)) :
      DefectOrderLE (cellSchur D hD.1) (determinantDefect P A H v b ρ) k :=
    order_le_of_normalOrder c hθ (by rwa [hs])
  refine ⟨?_, ?_, ?_⟩
  · rcases c.originalIntrinsic_order_or_literal_root P W A H d windows.step
      windows.overlapShift windows.windowShift windows.horizontalShift hd windows.step_content
      windows.complete windows.first windows.overlap windows.horizontal windows.cutHi windows.cutLo
      windows.previousHi windows.previousLo hM Λ b v r hv hvb hr hcop hprime hP hW δ hspan rfl
      ρ.num ρ.denom ρ.isCoprime_num_denom hdep windows.lo windows.prevLo windows.hi windows.prevHi
      windows.lo_mem windows.prevLo_mem windows.hi_mem windows.prevHi_mem windows.lo_content
      windows.prevLo_content windows.hi_content windows.prevHi_content windows.directions with h | h
    · exact Or.inl (bound _ h)
    · exact Or.inr (literalRoot_of_proper h)
  · intro ha
    exact bound _ (c.originalManyActive_intrinsic_order P W A H d windows.step windows.overlapShift
      windows.windowShift windows.horizontalShift hd windows.step_content windows.complete
      windows.first windows.overlap windows.horizontal windows.cutHi windows.cutLo hM Λ b v r
      hv hvb hr hcop hprime hP hW δ hspan rfl ρ.num ρ.denom ρ.isCoprime_num_denom hdep ha)
  · intro hΛ
    rw [hΛ] at hP hW
    rcases c.originalPure_intrinsic_order_or_literal_root P W A H d windows.step
      windows.overlapShift windows.windowShift windows.horizontalShift hd windows.step_content
      windows.complete windows.first windows.overlap windows.horizontal windows.cutHi windows.cutLo
      windows.previousHi windows.previousLo b v hv hvb hcop hP hW δ hspan rfl ρ.num ρ.denom
      ρ.isCoprime_num_denom hdep windows.lo windows.prevLo windows.hi windows.prevHi windows.lo_mem
      windows.prevLo_mem windows.hi_mem windows.prevHi_mem windows.lo_content windows.prevLo_content
      windows.hi_content windows.prevHi_content windows.directions with h | h
    · exact Or.inl (bound _ h)
    · exact Or.inr (literalRoot_of_proper h)

/-- At `v = b - 1` the complete literal windows force the root without any residue match.
The checked full-window interface derives the singleton cut and actual joining edge. -/
theorem determinant_import_boundary {n : ℕ} (P : Profile n) {b : ℕ} (hb : 2 ≤ b)
    {δ : ℤ} (hspan : P.xi 0 = (b : ℤ) * δ) (step : ℤ × ℤ) (hstep : content step = δ)
    (hwin : upperFullWindow P.cells b δ = translate step (lowerFullWindow P.cells b δ)) :
    LiteralRoot P.cells b δ := by
  have hδ := delta_pos P hspan
  have hmax : maxContent P.cells = (b : ℤ) * δ - 1 := by rw [P.maxContent_cells, hspan]
  obtain ⟨hcut, hjoin⟩ := fullWindow_period_ordinary_boundary P.isConnectedSkew_cells b hb δ hδ
    step hstep P.minContent_cells hmax hwin
  obtain ⟨E, hE, hs, hl, hroot, -⟩ := fullWindow_boundary_root P.isConnectedSkew_cells b hb δ hδ
    step hstep P.minContent_cells hmax hwin hcut hjoin
  have hmark : SkewRibbonPeriod.toCornerMark (SkewGluing.emptyMarkH E) = emptyMarkH E := rfl
  exact ⟨E, hE, hs, hmark ▸ SkewRibbonPeriod.toCornerMark_isLegal hl,
    by simpa only [← SkewRibbonPeriod.toCornerMark_compose, hmark] using hroot⟩

end SkewPeriodComparison.DeterminantImport
