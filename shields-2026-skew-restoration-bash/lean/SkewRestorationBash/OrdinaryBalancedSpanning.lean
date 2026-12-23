/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryBalancedEnergy

/-!
# The spanning-zero pole in ordinary balanced calibration

For `rs:balanced-calibration`, the first live pole pays the true cap ranks. The
independent spanning-zero pole reads the full actual zero rows, rather than a
proper row list with one omission. The specialization uses its own root.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe
open SkewRibbonRecognition.Comparison (dh cornerIdx)
open SkewAreaInduction (PhysicalCoframeField physicalCoframe physicalCoframeLetters
  physicalCoframe_coeff_zero)

variable {w : ℕ}
local notation "Low" => markedCapLowerField w
local notation "K" => PhysicalCoframeField
local notation "incl" => algebraMap Low K
local notation "Seat" => Fin (w + 1)
local notation "Mat" => Matrix Seat Seat K
local notation "PS" => PowerSeries Low

private noncomputable def spanningRawAt (w : ℕ) (α : K) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  Shields.toeplitzLower (fun j => if j = w then α else physicalCoframeLetters j) (w + 1)

private theorem spanning_raw_change (α : K) :
    spanningRawAt w α = rawBeforePole w +
      Matrix.vecMulVec (Pi.single (Fin.last w) (α - physicalCoframeLetters w))
        (Pi.single 0 1) := by
  apply Matrix.ext
  intro i j
  rw [spanningRawAt, rawBeforePole, Matrix.add_apply, Matrix.vecMulVec_apply,
    Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  by_cases hj : j = 0
  · subst j
    simp only [Fin.val_zero, Nat.zero_le, ite_true, Nat.sub_zero, Pi.single_eq_same, mul_one]
    by_cases hi : i = Fin.last w
    · simp [hi]
    · have hin : i.val ≠ w := fun h => hi (Fin.ext h)
      simp [hi, hin, Pi.single_eq_of_ne]
  · have hj' : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
    have hi := i.isLt
    have hn : i.val - j.val ≠ w := by omega
    simp [Pi.single_eq_of_ne hj, hn]

private theorem spanning_raw_coeff (p : Polynomial K) (i : Seat) :
    (rawBeforePole w *ᵥ (fun j : Seat => p.coeff j.val)) i =
      (PowerSeries.coeff i.val) (seriesOf physicalCoframeLetters * (p : PowerSeries K)) := by
  have h (a : PowerSeries K) :
      (powerSeriesToeplitz w a) *ᵥ Pi.single 0 1 = fun j : Seat => (PowerSeries.coeff j.val) a := by
    change Shields.toeplitzLower (fun k => (PowerSeries.coeff k) a) (w + 1) *ᵥ
      Pi.single 0 1 = _
    exact toeplitz_lower_mulVec_first _ _
  have hl : rawBeforePole w = powerSeriesToeplitz w (seriesOf physicalCoframeLetters) := by
    apply Matrix.ext
    intro i j
    change Shields.toeplitzLower physicalCoframeLetters (w + 1) i j =
      Shields.toeplitzLower (fun k => (PowerSeries.coeff k) (seriesOf physicalCoframeLetters))
        (w + 1) i j
    simp only [Shields.toeplitzLower_apply, seriesOf, PowerSeries.coeff_mk]
  rw [hl, show (fun j : Seat => p.coeff j.val) = powerSeriesToeplitz w (p : PowerSeries K) *ᵥ
      Pi.single 0 1 by simpa only [Polynomial.coeff_coe] using (h (p : PowerSeries K)).symm,
    Matrix.mulVec_mulVec, ← map_mul, h]

/-- A cap whose rows belong to the actual connected head and whose columns
contain its proper outputs has the head's physical creation column at its
own Schur root. Any retained terminal row is solved at that root. -/
theorem ordinary_source_creation_at_pole_of_flag_subsets {r : ℕ} (D : BetaDiagram (r + 1))
    (hw : span D = w) (αZ : Low)
    (hdet : (properMatrixOf physicalCoframeLetters D).det ≠ 0)
    (hα : topQuotientOf physicalCoframeLetters D = physicalCoframeLetters w - incl αZ)
    {rows cols : Finset Seat} (B : Matrix (↥cols) (↥rows) K) (hz : 0 ∉ cols)
    (hAB : (rawBeforePole w).submatrix (capFlag rows) (capFlag cols) * B = 1)
    (hBA : B * (rawBeforePole w).submatrix (capFlag rows) (capFlag cols) = 1)
    (hrows : rows.map Fin.valEmbedding ⊆ insert w (rowSet D))
    (hcols : colSet D ⊆ cols.map Fin.valEmbedding) :
    liveCapCreationAtPole (incl αZ) B = fun i => (physicalCoframe D).coeff i.val := by
  let H := spanningRawAt w (incl αZ)
  let e : Seat → K := Pi.single 0 1
  let x : Seat → K := fun i => (physicalCoframe D).coeff i.val
  have heH : H.submatrix (capFlag rows) (capFlag cols) =
      (rawBeforePole w).submatrix (capFlag rows) (capFlag cols) := by
    change (spanningRawAt w (incl αZ)).submatrix (capFlag rows) (capFlag cols) = _
    rw [spanning_raw_change]
    apply Matrix.ext
    intro i j
    have hj : capFlag cols j ≠ 0 := fun h => hz (h ▸ j.property)
    simp [Matrix.vecMulVec_apply, Pi.single_eq_of_ne hj, Matrix.submatrix_apply]
  let cap : OrdinaryGapBoard H :=
    ⟨rows, cols, B, by
      change H.submatrix (capFlag rows) (capFlag cols) * B = 1
      rw [heH, hAB], by
      change B * H.submatrix (capFlag rows) (capFlag cols) = 1
      rw [heH, hBA]⟩
  let y := creationColumn cap.physicalInverse H e
  have hx0 : x 0 = 1 := physicalCoframe_coeff_zero D
  have hy0 : y 0 = 1 := by
    have hP (j : Seat) : cap.physicalInverse 0 j = 0 := cap.output_absent hz
    simp [y, creationColumn, Matrix.mulVec, dotProduct, hP, e]
  have hs (i : Seat) (hi : i ≠ 0) (hc : i ∉ cols) : x i = 0 := by
    have hi' : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
    change (coframeOf physicalCoframeLetters D).coeff i.val = 0
    rw [coframeOf_eq_uniPoly]
    apply uniPoly_coeff_of_ne _ _ _ hi'
    intro j hj
    have hj' : i.val ∈ cols.map Fin.valEmbedding :=
      hcols (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
    exact hc ((Finset.mem_map' Fin.valEmbedding (a := i)).mp hj')
  have hyRows (i : Seat) (hi : i ∈ rows) : (H *ᵥ y) i = 0 :=
    congrFun (creation_column_on_retained_rows (capFlag rows) (capFlag cols) H B e
      cap.raw_mul_inverse) ⟨i, hi⟩
  have hxRows (i : Seat) (hi : i ∈ rows) : (H *ᵥ x) i = 0 := by
    have hm : i.val ∈ insert w (rowSet D) :=
      hrows ((Finset.mem_map' Fin.valEmbedding (a := i)).mpr hi)
    have hborder : (H *ᵥ x) i = (rawBeforePole w *ᵥ x) i +
        (Pi.single (Fin.last w) (incl αZ - physicalCoframeLetters w) : Seat → K) i := by
      change (spanningRawAt w (incl αZ) *ᵥ x) i = _
      rw [spanning_raw_change, Matrix.add_mulVec]
      let a := (Pi.single (Fin.last w) (incl αZ - physicalCoframeLetters w) : Seat → K) i
      change (rawBeforePole w *ᵥ x) i + (∑ j : Seat, (a * e j) * x j) =
        (rawBeforePole w *ᵥ x) i + a
      have h0 : (∑ j : Seat, e j * x j) = 1 := by
        rw [Finset.sum_eq_single (0 : Seat)]
        · simp [e, hx0]
        · intro j _ hj
          simp [e, Pi.single_eq_of_ne hj]
        · simp
      simp only [mul_assoc, ← Finset.mul_sum, h0, mul_one]
    rw [hborder]
    rcases Finset.mem_insert.mp hm with htop | hl
    · have ht : i = Fin.last w := Fin.ext htop
      rw [ht, Pi.single_eq_same]
      have hh : (rawBeforePole w *ᵥ x) (Fin.last w) =
          topQuotientOf physicalCoframeLetters D := by
        rw [show x = fun j => (physicalCoframe D).coeff j.val from rfl, spanning_raw_coeff]
        rw [Fin.val_last, ← hw]
        rfl
      rw [hh, hα]
      ring
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hl
      have hj' : i.val < w := by rw [← hj, ← hw]; exact rowPos_lt_span D j
      have hn : i ≠ Fin.last w := by
        intro h
        have he := congrArg Fin.val h
        rw [Fin.val_last] at he
        omega
      rw [Pi.single_eq_of_ne hn, add_zero,
        show x = fun j => (physicalCoframe D).coeff j.val from rfl, spanning_raw_coeff]
      have h := numeratorOf_coeff_rowPos physicalCoframeLetters D hdet j
      rw [numeratorOf_coeff, ite_eq_left (rowPos_lt_span D j), hj] at h
      exact h
  let diff := Matrix.vecMulVec (x - y) e
  have hd : diff = 0 := by
    apply cap.solve_unique diff 0
    · intro i hi j
      change i ∉ cols at hi
      have he : (x - y) i = 0 := by
        by_cases h : i = 0
        · subst i; simp only [Pi.sub_apply, hx0, hy0, sub_self]
        · have hp (j : Seat) : cap.physicalInverse i j = 0 := cap.output_absent hi
          have hy : y i = 0 := by simp [y, creationColumn, Matrix.mulVec, dotProduct, hp, e,
            Pi.single_eq_of_ne h]
          simp only [Pi.sub_apply, hs i h hi, hy, sub_self]
      change Matrix.vecMulVec (x - y) e i j = 0
      rw [Matrix.vecMulVec_apply, he, zero_mul]
    · intro i _ j
      exact Matrix.zero_apply _ _
    · intro i hi j
      change i ∈ rows at hi
      change (H * Matrix.vecMulVec (x - y) e) i j = (H * (0 : Mat)) i j
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_apply, Matrix.mulVec_sub,
        Pi.sub_apply, hxRows i hi, hyRows i hi, sub_self, zero_mul, Matrix.mul_zero,
        Matrix.zero_apply]
  funext i
  have he := congrArg (fun T : Mat => T i 0) hd
  have hf : x i - y i = 0 := by
    simpa only [diff, Matrix.vecMulVec_apply, e, Pi.single_eq_same, mul_one, Pi.sub_apply,
      Matrix.zero_apply] using he
  exact (sub_eq_zero.mp hf).symm

/-- The source spanning zero changes its exterior column to the inner contact
without changing its full rows. At its own pole the complete connected
coframe therefore solves the actual true cap. -/
theorem ordinary_spanning_source_creation_at_second_pole {r : ℕ} (D : BetaDiagram (r + 1))
    (hw : span D = w) (αZ : Low)
    (hdet : (properMatrixOf physicalCoframeLetters D).det ≠ 0)
    (hα : topQuotientOf physicalCoframeLetters D = physicalCoframeLetters w - incl αZ)
    {rows cols : Finset Seat} (B : Matrix (↥cols) (↥rows) K) (hz : 0 ∉ cols)
    (hAB : (rawBeforePole w).submatrix (capFlag rows) (capFlag cols) * B = 1)
    (hBA : B * (rawBeforePole w).submatrix (capFlag rows) (capFlag cols) = 1)
    (hrows : rows.map Fin.valEmbedding = insert w (rowSet D))
    (hcols : colSet D ⊆ cols.map Fin.valEmbedding) :
    liveCapCreationAtPole (incl αZ) B = fun i => (physicalCoframe D).coeff i.val :=
  ordinary_source_creation_at_pole_of_flag_subsets D hw αZ hdet hα B hz hAB hBA
    (le_of_eq hrows) hcols

/-- A cap of the first-pole rank and a spanning head of the same rank have
identical full row flags once the actual cap is specialized to that head's pole. -/
theorem ordinary_spanning_cap_rows_at_pole {r : ℕ} {D : BetaDiagram (r + 1)}
    (hD : D.Connected) (hw : span D = w) (αZ : K) {rows cols : Finset Seat}
    (B : Matrix (↥cols) (↥rows) K) (hz : 0 ∉ cols)
    (hAB : (rawBeforePole w).submatrix (capFlag rows) (capFlag cols) * B = 1)
    (hBA : B * (rawBeforePole w).submatrix (capFlag rows) (capFlag cols) = 1)
    (hFirstRank : cols.card = r + 1)
    (hZ : liveCapCreationAtPole αZ B = fun i => (physicalCoframe D).coeff i.val) :
    rows.map Fin.valEmbedding = insert w (rowSet D) := by
  have hs := cap_rows_subset_of_pole_equality hD hw αZ B hz hAB hZ
  have hr : rows.card = cols.card := by
    have h := Matrix.trace_mul_comm ((rawBeforePole w).submatrix (capFlag rows) (capFlag cols)) B
    rw [hAB, hBA, Matrix.trace_one, Matrix.trace_one, Fintype.card_coe, Fintype.card_coe] at h
    exact Nat.cast_inj.mp h
  have hw' : w ∉ rowSet D := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    have hlo := rowPos_lt_span D i
    rw [hw, hi] at hlo
    exact (lt_irrefl _) hlo
  apply Finset.eq_of_subset_of_card_le hs
  simp only [Finset.card_map, hr, hFirstRank, Finset.card_insert_of_notMem hw', card_rowSet,
    le_rfl]

open SkewGluing in
/-- The connected zero with the two literal erasures has a smaller rank than
the connected live head, so their genuine affine monic roots are distinct. -/
theorem ordinary_spanning_second_root_ne_live_root {r s : ℕ}
    (W : Profile r) (Z : Profile s) (hRank : r ≠ s)
    (e : Lambda →+* SkewCoframeRigidity.Coframe.CohField) (he : Function.Injective e)
    (αW αZ : SkewCoframeRigidity.Coframe.CohField)
    (hW : e W.schur / e (dh (cornerIdx W) W.schur) = physicalLetters w - αW)
    (hZ : e Z.schur / e (dh (cornerIdx Z) Z.schur) = physicalLetters w - αZ) : αZ ≠ αW := by
  intro h
  apply hRank
  exact ordinary_rank_eq_of_same_connected_monic W Z e he
    (hW.trans ((congrArg (fun a => physicalLetters w - a) h.symm).trans hZ.symm))

private theorem spanning_live_gauge_coeff_at_actual_raw
    {rows cols : Finset Seat} (B : Matrix (↥cols) (↥rows) Low) (hz : 0 ∉ cols) (i : Seat) :
    (PowerSeries.coeff i.val) (PowerSeries.map (markedCapRawEval w)
        (liveCapPolynomialGauge (livePhysicalLowerLetters w) B hz :
          PowerSeries (Polynomial Low))) =
      creationColumn (embeddedNegativeInverse (capFlag rows) (capFlag cols) (B.map incl))
        (rawBeforePole w) (Pi.single 0 1) i := by
  have h := live_cap_gauge_coeff_map (markedCapRawEval w) (livePhysicalLowerLetters w) B hz i
  have he : (B.map (Polynomial.C : Low →+* Polynomial Low)).map (markedCapRawEval w) =
      B.map incl := by
    apply Matrix.ext
    intro j k
    exact Polynomial.aeval_C (physicalCoframeLetters w) (B j k)
  rw [he, affine_head_raw_maps_to_physical] at h
  exact h

open SkewGluing in
/-- Transport the original inclusive cap product to the independent spanning-zero
pole on the exact cap lists. Only the complete product is transferred. -/
theorem ordinary_spanning_cap_product_at_second_pole_of_whole {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hWhole : cellSchur F = cellSchur H)
    (hw : 0 < w) (hwF : w < SkewGluing.span F)
    (hf : hwd F w = 1) (hfr : hwd (rotate F) w = 1)
    (hh : hwd H w = 1) (hhr : hwd (rotate H) w = 1)
    (rF cF rH cH : Bool → Finset Seat)
    (A : ∀ σ, Matrix (↥(cF σ)) (↥(rF σ)) Low)
    (B : ∀ σ, Matrix (↥(cH σ)) (↥(rH σ)) Low)
    (h0F : ∀ σ, 0 ∉ cF σ) (h0H : ∀ σ, 0 ∉ cH σ) (αZ : Low) :
    let read (D : Diagram) (σ : Bool) := directedMarkedCap (if σ then rotate D else D) w
    (∀ σ (i : Seat), creationColumn
      (embeddedNegativeInverse (capFlag (rF σ)) (capFlag (cF σ)) ((A σ).map incl))
        (rawBeforePole w) (Pi.single 0 1) i = (read F σ).coeff i.val) →
    (∀ σ (i : Seat), creationColumn
      (embeddedNegativeInverse (capFlag (rH σ)) (capFlag (cH σ)) ((B σ).map incl))
        (rawBeforePole w) (Pi.single 0 1) i = (read H σ).coeff i.val) →
    let gF (σ : Bool) : PS := liveCapGaugeResidue αZ (A σ) (h0F σ)
    let gH (σ : Bool) : PS := liveCapGaugeResidue αZ (B σ) (h0H σ)
    PowerSeries.trunc (w + 1) (gF false * gF true) =
      PowerSeries.trunc (w + 1) (gH false * gH true) := by
  intro read hReadF hReadH gF gH
  let ev := markedCapRawEval w
  let p (σ : Bool) : PowerSeries (Polynomial Low) :=
    liveCapPolynomialGauge (livePhysicalLowerLetters w) (A σ) (h0F σ)
  let q (σ : Bool) : PowerSeries (Polynomial Low) :=
    liveCapPolynomialGauge (livePhysicalLowerLetters w) (B σ) (h0H σ)
  have hcf (σ : Bool) (i : Seat) :
      (PowerSeries.coeff i.val) (PowerSeries.map ev (p σ)) = (read F σ).coeff i.val :=
    (spanning_live_gauge_coeff_at_actual_raw (A σ) (h0F σ) i).trans (hReadF σ i)
  have hch (σ : Bool) (i : Seat) :
      (PowerSeries.coeff i.val) (PowerSeries.map ev (q σ)) = (read H σ).coeff i.val :=
    (spanning_live_gauge_coeff_at_actual_raw (B σ) (h0H σ) i).trans (hReadH σ i)
  have hmul (D : Diagram) (g : Bool → PowerSeries (Polynomial Low))
      (hc : ∀ σ (i : Seat),
        (PowerSeries.coeff i.val) (PowerSeries.map ev (g σ)) = (read D σ).coeff i.val)
      (n : ℕ) (hn : n ≤ w) :
      ev ((PowerSeries.coeff n) (g false * g true)) = (read D false * read D true).coeff n := by
    calc
      _ = (PowerSeries.coeff n) (PowerSeries.map ev (g false) * PowerSeries.map ev (g true)) := by
        rw [← map_mul, PowerSeries.coeff_map]
      _ = (PowerSeries.coeff n)
          ((read D false : PowerSeries K) * (read D true : PowerSeries K)) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        apply Finset.sum_congr rfl
        intro ij hij
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        have hi : ij.1 < w + 1 := by omega
        have hj : ij.2 < w + 1 := by omega
        rw [hc false (⟨ij.1, hi⟩ : Seat), hc true (⟨ij.2, hj⟩ : Seat),
          Polynomial.coeff_coe, Polynomial.coeff_coe]
      _ = _ := by rw [← Polynomial.coe_mul, Polynomial.coeff_coe]
  have ht : PowerSeries.trunc (w + 1) (p false * p true) =
      PowerSeries.trunc (w + 1) (q false * q true) := by
    apply Polynomial.ext
    intro n
    by_cases hn : n < w + 1
    · rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left hn, ite_eq_left hn]
      apply marked_cap_raw_eval_injective hw
      rw [hmul F p hcf n (Nat.lt_succ_iff.mp hn), hmul H q hch n (Nat.lt_succ_iff.mp hn)]
      exact inclusive_directed_cap_product_of_cellSchur_eq hF hH hWhole hwF hf hfr hh hhr n
        (Nat.lt_succ_iff.mp hn)
    · simp only [PowerSeries.coeff_trunc, ite_eq_right hn]
  let f := PowerSeries.map (Polynomial.evalRingHom αZ)
  have he := congrArg (Polynomial.map (Polynomial.evalRingHom αZ)) ht
  rw [← PowerSeries.trunc_map, ← PowerSeries.trunc_map] at he
  change PowerSeries.trunc (w + 1) (f (p false * p true)) =
    PowerSeries.trunc (w + 1) (f (q false * q true)) at he
  rw [map_mul f, map_mul f] at he
  exact he

/-- Identifying the source's specialized creation columns with the two actual
connected zero coframes converts the transferred cap product into the residue
input. This compares source and mate products, not their individual factors. -/
theorem ordinary_spanning_second_pole_product_of_source_creation
    (αZ : Low) (rows cols : Bool → Finset Seat) (B : ∀ σ, Matrix (↥(cols σ)) (↥(rows σ)) Low)
    (hz : ∀ σ, 0 ∉ cols σ) (R other : Bool → PS)
    (hSource : ∀ σ (i : Seat), liveCapCreationAtPole (incl αZ) ((B σ).map incl) i =
      incl (PowerSeries.coeff i.val (R σ))) :
    let g (σ : Bool) : PS := liveCapGaugeResidue αZ (B σ) (hz σ)
    PowerSeries.trunc (w + 1) (g false * g true) =
      PowerSeries.trunc (w + 1) (other false * other true) →
    PowerSeries.trunc (w + 1) (other false * other true) =
      PowerSeries.trunc (w + 1) (R false * R true) := by
  intro g hProduct
  have h (σ : Bool) : PowerSeries.trunc (w + 1) (g σ) = PowerSeries.trunc (w + 1) (R σ) := by
    apply Polynomial.ext
    intro i
    by_cases hi : i < w + 1
    · rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left hi, ite_eq_left hi]
      apply (incl : Low →+* K).injective
      let j : Seat := ⟨i, hi⟩
      have h' : incl (PowerSeries.coeff j.val (g σ)) =
          liveCapCreationAtPole (incl αZ) ((B σ).map incl) j :=
        live_cap_residue_coeff αZ (B σ) (hz σ) j
      exact h'.trans (hSource σ j)
    · simp only [PowerSeries.coeff_trunc, ite_eq_right hi]
  have he := congrArg₂
    (fun a b : Polynomial Low => PowerSeries.trunc (w + 1) ((a : PS) * (b : PS)))
      (h false) (h true)
  have he' : PowerSeries.trunc (w + 1) (g false * g true) =
      PowerSeries.trunc (w + 1) (R false * R true) := by
    simpa only [PowerSeries.trunc_mul_trunc, PowerSeries.trunc_trunc_mul] using he
  exact hProduct.symm.trans he'

/-- Both actual full spanning zero rows are read at the *second* monic root `αZ`.
`hFirstRank` is the rank already paid by the observed first live pole. The double
branch is made from the two actual spanning-zero tensors, not from a one-live
residue with an extra zero head inserted. -/
theorem ordinary_spanning_second_pole_rows {r : ℕ} (hw : 0 < w)
    (D : Bool → BetaDiagram (r + 1)) (hD : ∀ σ, (D σ).Connected)
    (hWidth : ∀ σ, span (D σ) = w) (αZ : Low)
    (rows cols : Bool → Finset Seat) (B : ∀ σ, Matrix (↥(cols σ)) (↥(rows σ)) Low)
    (hz : ∀ σ, 0 ∉ cols σ)
    (hAB : ∀ σ, (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)).submatrix
      (capFlag (rows σ)) (capFlag (cols σ)) * B σ = 1)
    (hBA : ∀ σ, B σ * (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)).submatrix
      (capFlag (rows σ)) (capFlag (cols σ)) = 1)
    (hFirstRank : ∀ σ, (cols σ).card = r + 1)
    (R V : Bool → PS) (S : PS) (hS : PowerSeries.constantCoeff S = 1)
    (hR : ∀ σ (i : Seat), incl (PowerSeries.coeff i.val (R σ)) =
      (physicalCoframe (D σ)).coeff i.val)
    (F : Mat) (H : Bool → Mat) (hpair : F = H false + H true) :
    let g := fun σ => liveCapGaugeResidue αZ (B σ) (hz σ)
    (PowerSeries.trunc (w + 1) ((g false : PS) * (g true : PS)) =
      PowerSeries.trunc (w + 1) (R false * R true)) →
    HasClearedLiveMatrix (markedCapRawEval w) αZ F
      (-(coframeTensor w 1 S + coframeTensor w 1 S)) →
    (∀ σ, HasClearedLiveMatrix (markedCapRawEval w) αZ (H σ)
      (-coframeTensor w ((↑(g σ)⁻¹ : PS) * R σ) (V σ))) →
    (∀ σ, PowerSeries.constantCoeff (V σ) = 1) →
    (∀ σ, PowerSeries.trunc (w + 1) (((↑(g σ)⁻¹ : PS) * R σ) * V σ) =
      PowerSeries.trunc (w + 1) S) →
    ∀ σ, liveCapCreationAtPole (incl αZ) ((B σ).map incl) =
        (fun i => (physicalCoframe (D σ)).coeff i.val) ∧
      (rows σ).map Fin.valEmbedding = insert w (rowSet (D σ)) := by
  intro g hcap hF hH hv hprod
  have hg σ : PowerSeries.constantCoeff (g σ : PS) = 1 := by
    have h := live_cap_residue_coeff αZ (B σ) (hz σ) (0 : Seat)
    rw [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
    apply (incl : Low →+* K).injective
    rw [map_one]
    calc
      _ = liveCapCreationAtPole (incl αZ) ((B σ).map incl) 0 := h
      _ = 1 := by
        let P := embeddedNegativeInverse (capFlag (rows σ)) (capFlag (cols σ))
          ((B σ).map incl)
        have hP (j : Seat) : P 0 j = 0 :=
          embedded_entry_zero _ _ _ _ _ (Or.inl (fun ⟨i, hi⟩ => hz σ (hi ▸ i.property)))
        unfold liveCapCreationAtPole
        change creationColumn P _ (Pi.single 0 1) 0 = _
        simp only [creationColumn, Pi.add_apply, Pi.single_eq_same, Matrix.mulVec, dotProduct,
          hP, zero_mul, Finset.sum_const_zero, add_zero]
  have hR₀ σ : PowerSeries.constantCoeff (R σ) = 1 := by
    apply (incl : Low →+* K).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using hR σ 0
  have hres : LiveCapResidueBranch (markedCapRawEval w) αZ F H g R S :=
    .two (V false) (V true) hF (hH false) (hH true) (hv false) (hv true)
      (hprod false) (hprod true)
  have ht := live_gauges_of_original_pair (markedCapRawEval w) (marked_cap_raw_eval_injective hw)
    αZ F H g R S hpair hg hR₀ hS hcap hres
  intro σ
  have hcreation : liveCapCreationAtPole (incl αZ) ((B σ).map incl) =
      (fun i => (physicalCoframe (D σ)).coeff i.val) := by
    funext i
    have h := congrArg (fun p : Polynomial Low => p.coeff i.val) (ht σ)
    simp only [PowerSeries.coeff_trunc, ite_eq_left i.isLt] at h
    have hc : incl (PowerSeries.coeff i.val (g σ : PS)) =
        liveCapCreationAtPole (incl αZ) ((B σ).map incl) i :=
      live_cap_residue_coeff αZ (B σ) (hz σ) i
    exact hc.symm.trans ((congrArg incl h).trans (hR σ i))
  refine ⟨hcreation, ordinary_spanning_cap_rows_at_pole (hD σ) (hWidth σ) (incl αZ)
    ((B σ).map incl) (hz σ) ?_ ?_ (hFirstRank σ) hcreation⟩
  · rw [live_cap_lower_raw_map (hz σ), ← Matrix.map_mul, hAB σ]
    exact Matrix.map_one incl (map_zero incl) (map_one incl)
  · rw [live_cap_lower_raw_map (hz σ), ← Matrix.map_mul, hBA σ]
    exact Matrix.map_one incl (map_zero incl) (map_one incl)

/-- The two saturated cap rows determine both literal lists of the zero head.
Reflection sends the opposite full row list to the forward full column list. -/
theorem ordinary_spanning_zero_omissions_of_saturated_rows (capRows capOppRows liveRows
    liveOppRows actualRows actualCols : Finset Seat) (s t : Seat)
    (hcap : capRows = liveRows.erase s)
    (hcapOpp : capOppRows = liveOppRows.erase t.rev)
    (hrows : actualRows = capRows)
    (hcols : actualCols = capOppRows.map Fin.revPerm.toEmbedding) :
    actualRows = liveRows.erase s ∧
      actualCols = (liveOppRows.map Fin.revPerm.toEmbedding).erase t := by
  refine ⟨hrows.trans hcap, ?_⟩
  rw [hcols, hcapOpp]
  ext x
  simp only [Finset.mem_map, Finset.mem_erase]
  constructor
  · rintro ⟨i, ⟨hi, hm⟩, hix⟩
    refine ⟨?_, ⟨i, hm, hix⟩⟩
    intro h
    apply hi
    change i.rev = x at hix
    rw [h] at hix
    simpa only [Fin.rev_rev] using congrArg Fin.rev hix
  · rintro ⟨hx, ⟨i, hm, hix⟩⟩
    refine ⟨i, ⟨?_, hm⟩, hix⟩
    intro h
    apply hx
    change i.rev = x at hix
    rw [h, Fin.rev_rev] at hix
    exact hix.symm

/-- A full actual occurrence at the calibrated second pole returns both native
erasures. The row atlas is used on the two original directed heads, and the
opposite full rows are turned back to recover the forward columns. -/
theorem ordinary_spanning_zero_flags_of_second_pole_atlas {r : ℕ}
    (D : Bool → BetaDiagram (r + 1)) (capRows liveRows actualRows : Bool → Finset Seat)
    (actualCols : Finset Seat) (s t : Seat)
    (hcap : capRows false = (liveRows false).erase s)
    (hcapOpp : capRows true = (liveRows true).erase t.rev)
    (hSat : ∀ σ, (capRows σ).map Fin.valEmbedding = insert w (rowSet (D σ)))
    (hActual : ∀ σ, (actualRows σ).map Fin.valEmbedding = insert w (rowSet (D σ)))
    (hTurn : actualCols = (actualRows true).map Fin.revPerm.toEmbedding) :
    actualRows false = (liveRows false).erase s ∧
      actualCols = ((liveRows true).map Fin.revPerm.toEmbedding).erase t := by
  have hRows (σ : Bool) : actualRows σ = capRows σ :=
    Finset.map_injective Fin.valEmbedding ((hActual σ).trans (hSat σ).symm)
  exact ordinary_spanning_zero_omissions_of_saturated_rows _ _ _ _ _ _ s t hcap hcapOpp
    (hRows false) (by rw [hTurn, hRows true])

end SkewRestorationBash
