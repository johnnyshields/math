/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewPeriodComparison.WindowRecognitionClosure

/-!
# The outside determinant and window applicability

`eq:oo-outside` uses the actual ribbon interior components to produce a height-two board.
The positions in `lem:oo-window-construction` are recovered from the literal component
starts and the terminal span. The sink coordinate in Lean is one past the printed exit.
-/

noncomputable section

namespace SkewPeriodComparison.OutsideCoverageClosure

open Finset MvPolynomial SkewGluing SkewMarkedFactor SkewRibbonPeriod
open OutsideHighRay ProbeHighRayRealization WindowRecognitionClosure
open SkewGluing.Plan (pDeriv)

/-- The outside determinant of the actual band board, with height two derived from ribbon
interior components rather than assumed. -/
theorem outside_determinant_of_ribbon_board {D : Diagram} {n : ℕ} (P : ProbeOutsideBoard D n)
    (hR : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D), Plan.IsRibbon A) :
    OutsideDeterminant.HeightTwo P.profile ∧ cellSchur D = (Matrix.of P.entry).det := by
  refine ⟨ProbeOutsideGeometry.heightTwo_of_ribbon_components P.profile P.translation
    P.diagram_eq hR, ?_⟩
  rw [skewCellSchur_eq_corner P.connected.1,
    OutsideDeterminant.cellSchur_eq_outside P.connected P.profile P.translation P.diagram_eq,
    OutsideDeterminant.setDet_eq _ P.sink_count P.source_count, ← Matrix.det_transpose]
  rfl

/-- The actual outside determinant exists for any connected skew diagram with ribbon interior
components. Its first lower band enumerates those actual components and the lower entries
farther from the diagonal vanish. -/
theorem outside_determinant_of_ribbon_components {D : Diagram} (hD : IsConnectedSkew D)
    (hR : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D), Plan.IsRibbon A) :
    let t := (CornerGluing.edgeComponents (CornerGluing.diagramInterior D)).card
    ∃ (P : ProbeOutsideBoard D (t + 1))
      (Z : Fin t ≃ ↥(CornerGluing.edgeComponents (CornerGluing.diagramInterior D))),
      cellSchur D = (Matrix.of P.entry).det ∧
      (∀ i, P.entry i.succ i.castSucc = cellSchur (Z i).val) ∧
      ∀ i j : Fin (t + 1), (j : ℕ) + 1 < i → P.entry i j = 0 := by
  obtain ⟨P, Z, hBand, _⟩ := ProbeOutsideGeometry.exists_board_of_ribbon_components hD hR
  refine ⟨P, Z, (outside_determinant_of_ribbon_board P hR).2, hBand, ?_⟩
  intro i j hij
  exact OutsideDeterminant.stripSchur_of_lt CornerGluing.hh
    (fun _ h => CornerGluing.hh_of_neg h) _ (P.lower_bound i j hij)

/-- Every actual content diagonal has at most two cells when the interior components
are ribbons. -/
theorem content_height_le_two {D : Diagram} (hD : IsConnectedSkew D)
    (hR : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D), Plan.IsRibbon A)
    (c : ℤ) : (D.filter fun x => content x = c).card ≤ 2 := by
  classical
  obtain ⟨n, P, v, hDP⟩ := CornerGluing.IsConnectedSkew.exists_profile_cells hD
  have hH := ProbeOutsideGeometry.heightTwo_of_ribbon_components P v hDP hR
  let S := D.filter fun x => content x = c
  have hRow (x : ℤ × ℤ) (hx : x ∈ S) : ∃ i : Fin (n + 1), (i : ℤ) = x.1 - v.1 ∧
      P.zeta i ≤ c - content v ∧ c - content v < P.xi i := by
    have hxD := (mem_filter.mp hx).1
    rw [hDP] at hxD
    have hxP := CornerGluing.mem_translate.mp hxD
    change (x.1 - v.1, x.2 - v.2) ∈ P.cells at hxP
    obtain ⟨i, hi, lo, up⟩ := CornerGluing.Profile.mem_cells.mp hxP
    have he := (mem_filter.mp hx).2
    change x.2 - x.1 = c at he
    refine ⟨i, hi, ?_, ?_⟩ <;> simp only [content] <;> omega
  have hd (x y : ℤ × ℤ) (hx : x ∈ S) (hy : y ∈ S) (hxy : x.1 ≤ y.1) :
      y.1 ≤ x.1 + 1 := by
    obtain ⟨i, hi, hleft, _⟩ := hRow x hx
    obtain ⟨j, hj, _, hright⟩ := hRow y hy
    by_contra! h
    have hij : (i : ℕ) + 2 ≤ j := by omega
    exact (not_lt_of_ge (hH i j hij)) (hleft.trans_lt hright)
  let rows := S.image Prod.fst
  have hcard : rows.card = S.card := by
    apply card_image_of_injOn
    intro x hx y hy hr
    have he₁ := (mem_filter.mp hx).2
    have he₂ := (mem_filter.mp hy).2
    exact Prod.ext hr (by change x.2 - x.1 = c at he₁; change y.2 - y.1 = c at he₂; omega)
  change S.card ≤ 2
  rw [← hcard]
  by_cases hn : rows.Nonempty
  · let r := rows.min' hn
    obtain ⟨x, hx, hxr⟩ := mem_image.mp (rows.min'_mem hn)
    change x.1 = r at hxr
    have hSub : rows ⊆ Icc r (r + 1) := by
      intro j hj
      have hrj : r ≤ j := rows.min'_le j hj
      obtain ⟨y, hy, hyj⟩ := mem_image.mp hj
      exact mem_Icc.mpr ⟨hrj, by
        rw [← hxr, ← hyj]
        exact hd x y hx hy (by rwa [hxr, hyj])⟩
    refine (card_le_card hSub).trans ?_
    rw [Int.card_Icc]
    omega
  · simp [not_nonempty_iff_eq_empty.mp hn]

private theorem source_strictMono (B : BandLattice) : StrictMono B.source := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [B.source_succ]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (B.m_pos.trans B.spacing) (B.k_pos i))

/-- The literal starts and the terminal span identify every source and one-past-exit sink.
The sources are in increasing content order; no matching of Schur functions is used to
choose their order. -/
theorem positions_of_component_starts {D : Diagram} (B : BandLattice)
    (P : ProbeOutsideBoard D (B.t + 1))
    (Z : Fin B.t ≃ ↥(CornerGluing.edgeComponents (CornerGluing.diagramInterior D)))
    (hR : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D), Plan.IsRibbon A)
    (hm : ∀ i, span (Z i).val = B.m)
    (hstart : ∀ i, minContent (Z i).val - minContent D = (B.source i.succ : ℤ))
    (hspan : span D = B.span) :
    (∀ i : Fin (B.t + 1), outsideSource P i = (B.source i : ℤ)) ∧
      (∀ i : Fin (B.t + 1), outsideSink P i = (B.sink i : ℤ)) := by
  classical
  have hH := (outside_determinant_of_ribbon_board P hR).1
  have hDP : D = CornerGluing.translate P.translation P.profile.cells := P.diagram_eq
  have hMin : minContent D = content P.translation := by
    refine (congrArg minContent P.diagram_eq).trans ?_
    change CornerGluing.minContent (CornerGluing.translate P.translation P.profile.cells) =
      CornerGluing.content P.translation
    rw [CornerGluing.minContent_translate P.profile.isConnectedSkew_cells.2.1,
      P.profile.minContent_cells, zero_add]
  have hTop : P.profile.xi 0 = (B.span : ℤ) := by
    have h := (congrArg span P.diagram_eq).trans (span_translate P.translation)
    change span D = CornerGluing.span P.profile.cells at h
    rw [hspan, P.profile.span_cells_eq_topVar] at h
    exact P.profile.topVar_coe.symm.trans (congrArg (fun k : ℕ => (k : ℤ)) h.symm)
  have hGeom (i : Fin B.t) :
      ∃ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior P.profile.cells),
        CornerGluing.minContent A = (B.source i.succ : ℤ) ∧
        CornerGluing.maxContent A + 1 = (B.sink i.castSucc : ℤ) := by
    have eI : CornerGluing.edgeComponents (CornerGluing.diagramInterior D) =
        (CornerGluing.edgeComponents (CornerGluing.diagramInterior P.profile.cells)).image
          (CornerGluing.translate P.translation) := by
      refine (congrArg (CornerGluing.edgeComponents ∘ CornerGluing.diagramInterior) hDP).trans ?_
      simp only [Function.comp_apply, CornerGluing.interior_translate,
        CornerGluing.edgeComponents_translate]
    have hi := Eq.mp (congrArg (fun S : Finset Diagram => (Z i).val ∈ S) eI) (Z i).property
    obtain ⟨A, hA, hEq⟩ := mem_image.mp hi
    have hAc := CornerGluing.isConnectedSkew_component P.profile.isSkew_cells.interior hA
    have hminA := congrArg CornerGluing.minContent hEq
    rw [CornerGluing.minContent_translate hAc.2.1] at hminA
    have he := hstart i
    rw [hMin] at he
    change CornerGluing.minContent (Z i).val - CornerGluing.content P.translation = _ at he
    have hAmin : CornerGluing.minContent A = (B.source i.succ : ℤ) := by omega
    have hspanA := congrArg CornerGluing.span hEq
    rw [CornerGluing.span_translate] at hspanA
    have hAm : (CornerGluing.span A : ℤ) = (B.m : ℤ) := by exact_mod_cast hspanA.trans (hm i)
    have hExtent := CornerGluing.span_eq_of_isConnectedSkew hAc
    rw [hAm, hAmin, Fin.val_succ] at hExtent
    refine ⟨A, hA, hAmin, ?_⟩
    change CornerGluing.maxContent A + 1 = ((B.m + B.source ((i : ℕ) + 1) : ℕ) : ℤ)
    push_cast
    linarith only [hExtent]
  have hU (j : Fin (B.t + 1)) : (B.source j : ℤ) ∈
      OutsideDeterminant.zetaSet P.profile \ OutsideDeterminant.xiSet P.profile := by
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [Fin.val_zero, B.source_zero, Nat.cast_zero] using
        (OutsideDeterminant.mem_sources hH 0).mpr (Or.inl rfl)
    · obtain ⟨A, hA, hmin, _⟩ := hGeom i
      exact (OutsideDeterminant.mem_sources hH _).mpr <| Or.inr <|
        (ProbeOutsideGeometry.band_enters hH _).mpr (mem_image.mpr ⟨A, hA, hmin⟩)
  have hS (j : Fin (B.t + 1)) : (B.sink j : ℤ) ∈
      OutsideDeterminant.xiSet P.profile \ OutsideDeterminant.zetaSet P.profile := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact (OutsideDeterminant.mem_sinks hH _).mpr (Or.inl hTop.symm)
    · obtain ⟨A, hA, _, hmax⟩ := hGeom i
      exact (OutsideDeterminant.mem_sinks hH _).mpr <| Or.inr <|
        (ProbeOutsideGeometry.band_exits hH _).mpr (mem_image.mpr ⟨A, hA, hmax⟩)
  have hU' : StrictMono (fun i : Fin (B.t + 1) => (B.source i : ℤ)) := by
    intro i j hij
    change (B.source i : ℤ) < (B.source j : ℤ)
    exact_mod_cast source_strictMono B (show (i : ℕ) < j from hij)
  have hS' : StrictMono (fun i : Fin (B.t + 1) => (B.sink i : ℤ)) := by
    intro i j hij
    have h : (i : ℕ) + 1 < (j : ℕ) + 1 := Nat.succ_lt_succ (show (i : ℕ) < j from hij)
    change ((B.m + B.source ((i : ℕ) + 1) : ℕ) : ℤ) <
      ((B.m + B.source ((j : ℕ) + 1) : ℕ) : ℤ)
    exact_mod_cast Nat.add_lt_add_left (source_strictMono B h) B.m
  have eU := orderEmbOfFin_unique P.source_count hU hU'
  have eS := orderEmbOfFin_unique P.sink_count hS hS'
  exact ⟨fun i => (congrFun eU i).symm, fun i => (congrFun eS i).symm⟩

/-- The actual board reads the positive section grid from the component starts and span. -/
theorem grid_of_component_starts {D : Diagram} (B : BandLattice)
    (P : ProbeOutsideBoard D (B.t + 1))
    (Z : Fin B.t ≃ ↥(CornerGluing.edgeComponents (CornerGluing.diagramInterior D)))
    (hR : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D), Plan.IsRibbon A)
    (hm : ∀ i, span (Z i).val = B.m)
    (hstart : ∀ i, minContent (Z i).val - minContent D = (B.source i.succ : ℤ))
    (hspan : span D = B.span) : SectionGrid B P := by
  obtain ⟨hu, hw⟩ := positions_of_component_starts B P Z hR hm hstart hspan
  constructor
  · intro i
    have e := P.length_eq i
    change (P.length i : ℤ) = outsideSink P i - outsideSource P i at e
    rw [hu, hw, BandLattice.sink, B.source_succ] at e
    push_cast at e
    exact_mod_cast (show (P.length i : ℤ) = ((B.m + B.a * B.k i : ℕ) : ℤ) by
      push_cast
      omega)
  · intro i
    rw [hu, hw]
    change ((B.m + B.source ((i : ℕ) + 1) : ℕ) : ℤ) - (B.source ((i : ℕ) + 1) : ℤ) = B.m
    push_cast
    omega

private abbrev realMap : ℚ →+* ℝ := Rat.castHom ℝ

private theorem map_ribbon_real (N : ℕ) (S : Finset ℕ) :
    map realMap (ribbonPoly (R := ℚ) N S) = ribbonPoly (R := ℝ) N S := by
  have hh (k : ℤ) : map realMap (SkewPeriodComparison.hh (R := ℚ) k) =
      SkewPeriodComparison.hh (R := ℝ) k := by
    rcases lt_trichotomy k 0 with h | rfl | h
    · simp [SkewPeriodComparison.hh, h]
    · simp
    · simp [SkewPeriodComparison.hh, h.ne', h.not_gt]
  simp [ribbonPoly, chainProd, map_sum, map_prod, hh]

/-- The three displayed corrected polynomials of `lem:oo-window-construction`, with actual cuts
and optional seams taken from the strip. The reflected one-end row uses the last correction. -/
def realCorrectedWindow (B : BandLattice) (S : Finset ℕ) (Q θ : ℝ) : MvPolynomial ℕ ℝ :=
  let N := B.a + B.m
  let A := firstCuts S N
  let Cw := lastCuts S B.shift N
  windowSum Q θ N A Cw (decide (N ∈ S)) (decide (B.shift ∈ S)) -
    (if B.k 0 = 1 then
      ((B.m : ℝ) * Q + (1 - ((decide (B.a ∈ Cw) : Bool).toNat : ℝ)) * θ) • ribbonPoly N A
      else 0) -
    (if B.k B.t = 1 then
      ((B.m : ℝ) * Q + (1 - ((decide (B.m ∈ A) : Bool).toNat : ℝ)) * θ) • ribbonPoly N Cw
      else 0)

private theorem map_corrected_window (B : BandLattice) (S : Finset ℕ) (Q θ : ℚ) :
    map realMap (B.correctedWindow S Q θ) = realCorrectedWindow B S (Q : ℝ) (θ : ℝ) := by
  unfold BandLattice.correctedWindow realCorrectedWindow
  simp only [map_sub, map_window]
  by_cases hf : B.k 0 = 1 <;> by_cases hl : B.k B.t = 1 <;>
    simp [hf, hl, BandLattice.firstCorrection, BandLattice.lastCorrection,
      MvPolynomial.smul_eq_C_mul, map_ribbon_real]

private theorem windowSum_interp (Q θ : ℝ) (N : ℕ) (A Cw : Finset ℕ) (U V : Bool) :
    windowSum Q θ N A Cw U V =
      (Q - θ) • windowSum 1 0 N A Cw U V + θ • windowSum 1 1 N A Cw U V := by
  simp only [windowSum, smul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun l _ => sum_congr rfl fun z _ => ?_
  by_cases h : l ≤ z
  · simp only [h, ite_true, one_mul, add_zero, MvPolynomial.smul_eq_C_mul, map_mul, map_add,
      map_sub, map_one]
    ring
  · simp [h]

private theorem real_corrected_interp (B : BandLattice) (S : Finset ℕ) (Q θ : ℝ) :
    realCorrectedWindow B S Q θ =
      (Q - θ) • realCorrectedWindow B S 1 0 + θ • realCorrectedWindow B S 1 1 := by
  dsimp only [realCorrectedWindow]
  rw [windowSum_interp Q θ]
  by_cases hf : B.k 0 = 1 <;> by_cases hl : B.k B.t = 1 <;>
    simp only [hf, hl, ite_true, ite_false, MvPolynomial.smul_eq_C_mul, map_sub, map_mul,
      map_add, map_one, mul_zero, mul_one, add_zero, sub_zero] <;> ring

private theorem real_window_top (Q θ : ℝ) {N : ℕ} (hn : 0 < N)
    {A Cw : Finset ℕ} (hA : A ⊆ Ioo 0 N) (hC : Cw ⊆ Ioo 0 N) (U V : Bool) :
    (windowSum Q θ N A Cw U V).coeff (Finsupp.single N 1) =
      (N : ℝ) * Q + (1 - (U.toNat : ℝ) - V.toNat) * θ := by
  have h (x : ℚ) : (windowSum (1 : ℝ) (x : ℝ) N A Cw U V).coeff (Finsupp.single N 1) =
      (N : ℝ) + (1 - (U.toNat : ℝ) - V.toNat) * (x : ℝ) := by
    have e := congrArg (fun P : MvPolynomial ℕ ℝ => P.coeff (Finsupp.single N 1))
      (map_window 1 x N A Cw U V)
    simp only [coeff_map, map_one, window_top 1 x hn hA hC U V] at e
    have he : realMap ((N : ℚ) * 1 + (1 - (U.toNat : ℚ) - V.toNat) * x) =
        (N : ℝ) + (1 - (U.toNat : ℝ) - V.toNat) * (x : ℝ) := by
      simp only [map_add, map_mul, map_sub, map_one, map_natCast, mul_one]
      rfl
    exact e.symm.trans he
  rw [windowSum_interp]
  simp only [AddMonoidAlgebra.coeff_add]
  change (Q - θ) * (windowSum (1 : ℝ) 0 N A Cw U V).coeff (Finsupp.single N 1) +
    θ * (windowSum (1 : ℝ) 1 N A Cw U V).coeff (Finsupp.single N 1) = _
  have h₀ := h 0
  have h₁ := h 1
  simp only [Rat.cast_zero] at h₀
  simp only [Rat.cast_one] at h₁
  rw [h₀, h₁]
  ring

private theorem real_ribbon_top {N : ℕ} (hn : 0 < N) {S : Finset ℕ} (hs : S ⊆ Ioo 0 N) :
    (ribbonPoly (R := ℝ) N S).coeff (Finsupp.single N 1) = 1 := by
  let j : ℕ+ := ⟨N, hn⟩
  rw [← map_ribbon_real, coeff_map, ribbonPoly_eq_rename_probeMonicRibbon hn hs]
  change realMap ((rename (fun k : ℕ+ => (k : ℕ)) (probeMonicRibbon N S)).coeff
    (Finsupp.single (j : ℕ) 1)) = 1
  rw [← Finsupp.mapDomain_single (f := fun k : ℕ+ => (k : ℕ)),
    coeff_rename_mapDomain _ PNat.coe_injective]
  change realMap ((probeMonicRibbon (j : ℕ) S).coeff (Finsupp.single j 1)) = 1
  rw [probe_monic_ribbon_top j hs, map_one]

/-- The top in the printed table is the uncorrected top minus the scalar of each actual
minimal-end correction. The two forbidden flags vanish by `EndWords` in the corresponding
rows of `lem:oo-window-construction`. -/
theorem real_corrected_window_top (B : BandLattice) (S : Finset ℕ) (Q θ : ℝ) :
    let N := B.a + B.m
    let A := firstCuts S N
    let Cw := lastCuts S B.shift N
    let U := decide (N ∈ S)
    let V := decide (B.shift ∈ S)
    let e := decide (B.a ∈ Cw)
    let u := decide (B.m ∈ A)
    (realCorrectedWindow B S Q θ).coeff (Finsupp.single N 1) =
      (N : ℝ) * Q + (1 - (U.toNat : ℝ) - V.toNat) * θ -
        (if B.k 0 = 1 then (B.m : ℝ) * Q + (1 - (e.toNat : ℝ)) * θ else 0) -
        (if B.k B.t = 1 then (B.m : ℝ) * Q + (1 - (u.toNat : ℝ)) * θ else 0) := by
  have hn : 0 < B.a + B.m := by have := B.m_pos; omega
  have hA : firstCuts S (B.a + B.m) ⊆ Ioo 0 (B.a + B.m) := inter_subset_right
  have hC : lastCuts S B.shift (B.a + B.m) ⊆ Ioo 0 (B.a + B.m) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨hl, hr⟩ := mem_Ioo.mp (mem_inter.mp hy).2
    exact mem_Ioo.mpr ⟨by omega, by omega⟩
  dsimp only [realCorrectedWindow]
  by_cases hf : B.k 0 = 1 <;> by_cases hl : B.k B.t = 1 <;>
    simp only [hf, hl, ite_true, ite_false, coeff_sub, coeff_smul, smul_eq_mul,
      real_window_top Q θ hn hA hC, real_ribbon_top hn hA, real_ribbon_top hn hC,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, mul_one]

private theorem row_count {D : Diagram} {n : ℕ} (P : ProbeOutsideBoard D n) :
    (D.image Prod.fst).card = P.rows + 1 := by
  have he := congrArg (fun A : Diagram => (A.image Prod.fst).card) P.diagram_eq
  change (D.image Prod.fst).card =
    ((CornerGluing.translate P.translation P.profile.cells).image Prod.fst).card at he
  rwa [CornerGluing.rowCount_translate, P.profile.rowCount_cells] at he

private theorem ray_at_cast_phase {D : Diagram} (B : BandLattice)
    (P : ProbeOutsideBoard D (B.t + 1)) (hH : OutsideDeterminant.HeightTwo P.profile)
    (hG : SectionGrid B P) {g : Lambda} (hg0 : g ≠ 0)
    (hg : ∀ i : Fin B.t, P.entry i.succ i.castSucc = g) (hEnds : EndWords B (stripCuts P))
    (Q θ : ℚ) :
    rename (fun j : ℕ+ => (j : ℕ)) (signedProbeRay B P (Q : ℝ) (θ : ℝ)) =
      realCorrectedWindow B (stripCuts P) (Q : ℝ) (θ : ℝ) := by
  let e : MvPolynomial ℕ+ ℝ →ₐ[ℝ] MvPolynomial ℕ ℝ := rename (fun j : ℕ+ => (j : ℕ))
  obtain ⟨hFirst, hLast⟩ := hEnds.complements Q θ
  have hRat := congrArg (map realMap)
    (corrected_pencil_of_actual_board B P hH hG g hg Q θ hFirst hLast)
  have hReal := congrArg e (signed_probe_ray_spec B P hH hG hg0 hg hEnds (Q : ℝ) (θ : ℝ))
  simp only [mixedOp_apply, map_mul, map_pow, map_neg, map_one, map_add, windowRename,
    MvPolynomial.map_rename, map_C, map_corrected_window, rename_C] at hRat
  rw [row_count P, Nat.add_sub_cancel] at hReal
  simp only [MvPolynomial.smul_eq_C_mul, e, map_mul, map_pow, map_neg, map_one,
    map_add, rename_C] at hReal
  have he : Function.Injective e := rename_injective _ PNat.coe_injective
  have hg' : e (map realMap g) ≠ 0 := by
    intro h
    apply hg0
    exact (MvPolynomial.map_injective _ Rat.cast_injective)
      (he (h.trans (map_zero _).symm) |>.trans (map_zero _).symm)
  apply mul_left_cancel₀ (pow_ne_zero B.t hg')
  exact hReal.symm.trans hRat

/-- On the actual board, the signed pencil agrees with the displayed corrected polynomial
after renaming the generator indices. The equality itself has no phase inequality. -/
theorem actual_ray_eq_corrected_window {D : Diagram} (B : BandLattice)
    (P : ProbeOutsideBoard D (B.t + 1)) (hG : SectionGrid B P)
    (hR : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D), Plan.IsRibbon A)
    {g : Lambda} (hg0 : g ≠ 0) (hg : ∀ i : Fin B.t, P.entry i.succ i.castSucc = g)
    (hEnds : EndWords B (stripCuts P)) (Q θ : ℝ) :
    rename (fun j : ℕ+ => (j : ℕ)) (signedProbeRay B P Q θ) =
      realCorrectedWindow B (stripCuts P) Q θ := by
  have hH := (outside_determinant_of_ribbon_board P hR).1
  have h₀ := ray_at_cast_phase B P hH hG hg0 hg hEnds 1 0
  have h₁ := ray_at_cast_phase B P hH hG hg0 hg hEnds 1 1
  have hLin : signedProbeRay B P Q θ =
      (Q - θ) • signedProbeRay B P 1 0 + θ • signedProbeRay B P 1 1 := by
    simp [signedProbeRay]
  rw [hLin, map_add, map_smul, map_smul, real_corrected_interp B _ Q θ]
  simp only [Rat.cast_one, Rat.cast_zero] at h₀ h₁
  rw [h₀, h₁]

/-- `lem:oo-window-construction` on the actual uniform-ribbon diagram. Its components, starts,
and final span produce the board and its grid. The literal endpoint words are the remaining
applicability conditions for the signed identity; the positive phase is used only for
normalization and ribbon recognition. -/
theorem window_construction_on_ribbon_bands {D V : Diagram} (hD : IsConnectedSkew D)
    (B : BandLattice)
    (Z : Fin B.t ≃ ↥(CornerGluing.edgeComponents (CornerGluing.diagramInterior D)))
    (hV : Plan.IsRibbon V)
    (hComp : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D),
      cellSchur A = cellSchur V)
    (hm : ∀ i, span (Z i).val = B.m)
    (hstart : ∀ i, minContent (Z i).val - minContent D = (B.source i.succ : ℤ))
    (hspan : span D = B.span) :
    ∃ P : ProbeOutsideBoard D (B.t + 1), SectionGrid B P ∧
      cellSchur D = (Matrix.of P.entry).det ∧
      (∀ i : Fin (B.t + 1), outsideSource P i = (B.source i : ℤ)) ∧
      (∀ i : Fin (B.t + 1), outsideSink P i = (B.sink i : ℤ)) ∧
      ∀ (Q θ : ℝ), EndWords B (stripCuts P) →
        let j : ℕ+ := ⟨B.a + B.m, by have := B.m_pos; omega⟩
        let F := signedProbeRay B P Q θ
        rename (fun k : ℕ+ => (k : ℕ)) F = realCorrectedWindow B (stripCuts P) Q θ ∧
        (-1 : MvPolynomial ℕ+ ℝ) ^ ((D.image Prod.fst).card - 1) *
          (Q • map realMap (wDeriv B.shift (cellSchur D)) +
            θ • map realMap (pDeriv B.shift (cellSchur D))) =
          (map realMap (cellSchur V)) ^ B.t * F ∧
        (0 < θ → θ < Q → 0 < F.coeff (Finsupp.single j 1) ∧
          (RealIntegral (normalizeAt j F) ↔
            ∃ J : Diagram, Plan.IsRibbon J ∧ J.card = B.a + B.m ∧
              normalizeAt j F = normalizeAt j (map realMap (cellSchur J)))) := by
  have hRb (A : Diagram) (hA : A ∈ CornerGluing.edgeComponents
      (CornerGluing.diagramInterior D)) : Plan.IsRibbon A ∧ cellSchur A = cellSchur V := by
    have hAc := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hD.1) hA
    have hs := hComp A hA
    exact ⟨⟨hAc, (SkewGluing.card_eq_of_cellSchur_eq hV.1 hAc.1 hs).trans
      (hV.2.trans (span_eq_of_cellSchur_eq hAc hV.1 hs).symm)⟩, hs⟩
  have hR (A : Diagram) (hA : A ∈ CornerGluing.edgeComponents
      (CornerGluing.diagramInterior D)) : Plan.IsRibbon A := (hRb A hA).1
  have ht : (CornerGluing.edgeComponents (CornerGluing.diagramInterior D)).card = B.t := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using (Fintype.card_congr Z).symm
  have hBoard := ProbeOutsideGeometry.exists_fine_board_of_uniform_ribbons hD hV hRb
    (ht.symm ▸ B.t_pos)
  dsimp only at hBoard
  rw [ht] at hBoard
  obtain ⟨P, hBand, _⟩ := hBoard
  have hGrid := grid_of_component_starts B P Z hR hm hstart hspan
  obtain ⟨hH, hDet⟩ := outside_determinant_of_ribbon_board P hR
  obtain ⟨hu, hw⟩ := hGrid.positions hH
  have hBand' (i : Fin B.t) : P.entry i.succ i.castSucc = cellSchur V := hBand _ _ rfl
  have hg := (irreducible_cellSchur_connected hV.1).ne_zero
  refine ⟨P, hGrid, hDet, hu, hw, fun Q θ hEnds => ⟨?_, ?_, ?_⟩⟩
  · exact actual_ray_eq_corrected_window B P hGrid hR hg hBand' hEnds Q θ
  · exact signed_probe_ray_spec B P hH hGrid hg hBand' hEnds Q θ
  · intro hθ hθQ
    exact (ribbon_end_recognition B P hV hGrid hComp hBand' hEnds hθ hθQ).2

end SkewPeriodComparison.OutsideCoverageClosure
