-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/AlphaSectionGrid.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/AlphaSectionGrid.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/AlphaSectionGrid.lean (dependency closure of the cell admission)
import SkewPeriodComparison.CornerData
import SkewPeriodComparison.ProbeResponseAssembly
import SkewRibbonPeriod.Reduction.NonlineExitCaseA

/-!
# The actual one-cell section grid

`lem:alpha-section-grid` pairs the source outside sections with the actual rows of the
candidate, not an ordered match of the two diagrams. The proof uses the supplied legal maps
and does not change attachment type or ordinary gauge.
-/

namespace SkewPeriodComparison.AlphaSectionGrid

open Finset MvPolynomial SkewGluing SkewMarkedFactor SkewRibbonPeriod
open OutsideDeterminant

/-- The actual cells of row `r`, with their coordinates unchanged. -/
def actualRow (C : Diagram) (r : ℤ) : Diagram := C.filter fun x => x.1 = r

/-- The multiset of actual occupied rows of the candidate. -/
def actualRows (C : Diagram) : Multiset Diagram :=
  (C.image Prod.fst).val.map (actualRow C)

/-- The number of cells in a literal row equals its row length. -/
theorem actualRow_card (C : Diagram) (r : ℤ) :
    (actualRow C r).card = GluingCore.rowLength C r := by
  change (actualRow C r).card = ((actualRow C r).image Prod.snd).card
  symm
  apply card_image_of_injOn
  intro x hx y hy h
  change x ∈ C.filter (fun z => z.1 = r) at hx
  change y ∈ C.filter (fun z => z.1 = r) at hy
  exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) h

private theorem discrete_response_board {D : Diagram} (hD : IsConnectedSkew D)
    (hd : CornerGluing.HasDiscreteInterior D) {t : ℕ}
    (ht : (CornerGluing.diagramInterior D).card = t) (ht₀ : 0 < t) :
    ∃ B : ProbeOutsideBoard D (t + 1),
      (∀ i j : Fin (t + 1), (j : ℕ) + 1 = i → B.entry i j = X 1) ∧
      ∀ i, 1 < (B.length i : ℕ) := by
  have h := (CornerGluing.MarkedInner.interior_card_eq_component_card hd).symm.trans ht
  rw [← h] at ht₀ ⊢
  exact ProbeOutsideGeometry.exists_source_board_of_discrete hD hd ht₀

/-- When all candidate gaps are one, each diagonal of its actual outside board reads one
actual occupied row. The accompanying multiset equality proves that none are omitted. -/
theorem board_diagonals_are_rows {C : Diagram} {t : ℕ} (B : ProbeOutsideBoard C (t + 1))
    (ht : (CornerGluing.diagramInterior C).card = t) (hg : ∀ i, B.profile.g i = 1) :
    ∃ R : Fin (t + 1) → Diagram,
      (∀ i, (R i).card = (B.length i : ℕ)) ∧
      (Finset.univ : Finset (Fin (t + 1))).val.map R = actualRows C := by
  classical
  have hIC : (CornerGluing.diagramInterior C).card =
      (CornerGluing.diagramInterior B.profile.cells).card := by
    have e := congrArg (fun Y : Diagram => (CornerGluing.diagramInterior Y).card) B.diagram_eq
    change (CornerGluing.diagramInterior C).card =
      (CornerGluing.diagramInterior (CornerGluing.translate B.translation B.profile.cells)).card at e
    rw [CornerGluing.interior_translate] at e
    change (CornerGluing.diagramInterior C).card =
      (GluingCore.translate B.translation (CornerGluing.diagramInterior B.profile.cells)).card at e
    rwa [GluingCore.card_translate] at e
  have hN : B.rows + 1 = t + 1 := by
    have e := B.profile.interior_card_eq_sum_g
    simp only [hg, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_one] at e
    omega
  let j (i : Fin (t + 1)) : Fin (B.rows + 1) := (Fin.cast hN.symm i).rev
  have hj : StrictAnti j := by
    intro i i' hii'
    apply Fin.rev_strictAnti
    exact hii'
  have hjSurj : Function.Surjective j := by
    intro l
    exact ⟨Fin.cast hN l.rev, by simp [j]⟩
  let Xs := xiSet B.profile
  let Zs := zetaSet B.profile
  have hXs : Xs.card = B.rows + 1 := by
    simp only [Xs, xiSet, card_image_of_injective _ B.profile.xi_strictAnti.injective,
      card_univ, Fintype.card_fin]
  have hDis : Disjoint Xs Zs := by
    have hcount := B.sink_count
    change (Xs \ Zs).card = t + 1 at hcount
    rw [disjoint_iff_inter_eq_empty]
    apply card_eq_zero.mp
    have e := card_sdiff_add_card_inter Xs Zs
    omega
  have hxSet : Xs \ Zs = Xs := sdiff_eq_self_iff_disjoint.mpr hDis
  have hzSet : Zs \ Xs = Zs := sdiff_eq_self_iff_disjoint.mpr hDis.symm
  have hxMem (i : Fin (t + 1)) : B.profile.xi (j i) ∈ Xs \ Zs := by
    rw [hxSet]
    exact mem_image_of_mem _ (mem_univ _)
  have hzMem (i : Fin (t + 1)) : B.profile.zeta (j i) ∈ Zs \ Xs := by
    rw [hzSet]
    exact mem_image_of_mem _ (mem_univ _)
  have hx : (fun i => B.profile.xi (j i)) =
      ⇑((Xs \ Zs).orderEmbOfFin B.sink_count) :=
    orderEmbOfFin_unique B.sink_count hxMem (B.profile.xi_strictAnti.comp hj)
  have hz : (fun i => B.profile.zeta (j i)) =
      ⇑((Zs \ Xs).orderEmbOfFin B.source_count) :=
    orderEmbOfFin_unique B.source_count hzMem (B.profile.zeta_strictAnti.comp hj)
  let key (i : Fin (t + 1)) : ℤ := B.translation.1 + (j i : ℕ)
  have hkey : Function.Injective key := by
    intro i i' he
    apply hj.injective
    apply Fin.ext
    change B.translation.1 + ((j i : ℕ) : ℤ) = B.translation.1 + ((j i' : ℕ) : ℤ) at he
    omega
  have hrows : C.image Prod.fst = Finset.Icc B.translation.1 (B.translation.1 + B.rows) := by
    change GluingCore.rowSet C = _
    exact (congrArg GluingCore.rowSet B.diagram_eq).trans
      (GluingCore.rowSet_translate_cells B.profile.toGluing B.translation)
  have hImage : univ.image key = C.image Prod.fst := by
    rw [hrows]
    ext r
    constructor
    · rintro hr
      obtain ⟨i, _, rfl⟩ := mem_image.mp hr
      have h := (j i).isLt
      exact mem_Icc.mpr ⟨by dsimp [key]; omega, by dsimp [key]; omega⟩
    · intro hr
      obtain ⟨hl, hu⟩ := mem_Icc.mp hr
      let l : Fin (B.rows + 1) := ⟨(r - B.translation.1).toNat, by omega⟩
      obtain ⟨i, hi⟩ := hjSurj l
      refine mem_image.mpr ⟨i, mem_univ _, ?_⟩
      change B.translation.1 + ((j i : ℕ) : ℤ) = r
      rw [hi]
      change B.translation.1 + ((r - B.translation.1).toNat : ℤ) = r
      omega
  refine ⟨fun i => actualRow C (key i), ?_, ?_⟩
  · intro i
    have hlen := B.length_eq i
    change (B.length i : ℤ) = (Xs \ Zs).orderEmbOfFin B.sink_count i -
      (Zs \ Xs).orderEmbOfFin B.source_count i at hlen
    rw [← congrFun hx i, ← congrFun hz i, B.profile.xi_sub_zeta] at hlen
    calc
      _ = GluingCore.rowLength C (key i) := actualRow_card _ _
      _ = GluingCore.rowLength (GluingCore.translate B.translation B.profile.toGluing.cells)
          (key i) := congrArg (fun Y => GluingCore.rowLength Y (key i)) B.diagram_eq
      _ = B.profile.r (j i) := GluingCore.rowLength_translate_cells B.profile.toGluing _ _
      _ = _ := by exact_mod_cast hlen.symm
  · rw [actualRows, ← hImage, image_val_of_injOn hkey.injOn, Multiset.map_map]
    rfl

/-- `lem:alpha-section-grid`. The source index follows the actual source outside board's
order. The target multiset contains the literal rows of `C`, not anonymous lengths or ribbon
representatives. Only the two supplied legal charts and their Schur equalities enter. -/
theorem alpha_section_grid {ω η : MarkedInner} {D C : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur ω.E = cellSchur η.E)
    (hdis : CornerGluing.HasDiscreteInterior D) (ht : 0 < (CornerGluing.diagramInterior D).card)
    (hlt : η.period < ω.period) (hnd : ¬ η.period ∣ ω.period) :
    let t := (CornerGluing.diagramInterior D).card
    ∃ a b d : ℕ, ω.period = (a : ℤ) * d ∧ η.period = (b : ℤ) * d ∧
      d = Nat.gcd ω.period.toNat η.period.toNat ∧ Nat.Coprime a b ∧ 2 ≤ b ∧ b < a ∧ 0 < d ∧
      ∃ B : ProbeOutsideBoard D (t + 1),
        (∀ i j : Fin (t + 1), (j : ℕ) + 1 = i → B.entry i j = X 1) ∧
        Multiset.Rel (fun i R =>
          ω.period * (B.length i : ℤ) + ω.width = η.period * (R.card : ℤ) + η.width ∧
          ∃ k : ℕ, 0 < k ∧ (B.length i : ℕ) = 1 + b * k ∧ R.card = 1 + a * k)
          (Finset.univ : Finset (Fin (t + 1))).val (actualRows C) := by
  let t := (CornerGluing.diagramInterior D).card
  have hωl : ω.IsLegal := hω.2.2.2
  have hηl : η.IsLegal := hη.2.2.2
  have hF := hωl.isConnectedSkew_compose hω.1
  have hH := hηl.isConnectedSkew_compose hη.1
  have hspan := span_eq_of_cellSchur_eq hF hH hPar
  have hc := SkewRibbonPeriod.interiorSchur_eq_of_cellSchur_eq hF hH hPar
  have hi : CornerGluing.cellSchur ω.E hωl.1.1.1 = CornerGluing.cellSchur η.E hηl.1.1.1 :=
    (cellSchur_eq_corner hωl.1.1).symm.trans (hinner.trans (cellSchur_eq_corner hηl.1.1))
  have hc' : CornerGluing.cellSchur (CornerGluing.diagramInterior ((toCornerMark ω).compose D))
      ((toCornerMark_isLegal hωl).connected_compose hω.1).1.interior =
      CornerGluing.cellSchur (CornerGluing.diagramInterior ((toCornerMark η).compose C))
      ((toCornerMark_isLegal hηl).connected_compose hη.1).1.interior := by
    convert hc using 2 <;> rw [toCornerMark_compose]
  obtain ⟨hCdis, hCt, hCg, -, -⟩ := SkewPeriodComparison.alpha_row_candidate
    (toCornerMark_isLegal hωl) (toCornerMark_isLegal hηl) hω.1 hη.1 hω.2.1 hη.2.1 hlt hdis
    (by rw [toCornerMark_compose, toCornerMark_compose]; exact hspan) hc' hi
  obtain ⟨Bω, hωband, hωlen⟩ := discrete_response_board hω.1 hdis rfl ht
  obtain ⟨Bη, hηband, hηlen⟩ := discrete_response_board hη.1 hCdis hCt ht
  obtain ⟨R, hRlength, hRinventory⟩ := board_diagonals_are_rows Bη hCt
    (hCg Bη.rows Bη.profile Bη.translation Bη.diagram_eq)
  have hp₀ : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hωl.period_pos.le
  have hq₀ : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hηl.period_pos.le
  have hqpos : 0 < η.period.toNat := by have := hηl.period_pos; omega
  have hqplt : η.period.toNat < ω.period.toNat := by omega
  have hnd' : ¬ η.period.toNat ∣ ω.period.toNat := by
    intro h
    exact hnd (by simpa only [hp₀, hq₀] using Int.natCast_dvd_natCast.mpr h)
  obtain ⟨a, b, d, hp, hq, hcop, hb, hba, hd⟩ := gcd_data hqpos hqplt hnd'
  have hp' : ω.period = (a : ℤ) * d := hp₀.symm.trans (by exact_mod_cast hp)
  have hq' : η.period = (b : ℤ) * d := hq₀.symm.trans (by exact_mod_cast hq)
  have hωp : (periodPNat ω hωl : ℤ) = (a : ℤ) * d := by
    change ((ω.period.toNat : ℕ) : ℤ) = _
    exact hp₀.trans hp'
  have hηp : (periodPNat η hηl : ℤ) = (b : ℤ) * d := by
    change ((η.period.toNat : ℕ) : ℤ) = _
    exact hq₀.trans hq'
  have hbase : pv (periodPNat ω hωl) ω.width 1 = pv (periodPNat η hηl) η.width 1 := by
    have h := span_eq_of_cellSchur_eq hωl.1.1 hηl.1.1 hinner
    have h' := hωl.1.span_eq.symm.trans ((congrArg (fun j : ℕ => (j : ℤ)) h).trans hηl.1.span_eq)
    apply PNat.eq
    simp only [pv_coe, periodPNat_coe, PNat.one_coe, one_mul]
    apply Nat.cast_injective (R := ℤ)
    push_cast
    rwa [hp₀, hq₀]
  have hΦ : compositionMap η (X 1) = (1 : Lambda) * cellSchur ω.E := by
    rw [compositionMap_X_one, ← hinner, one_mul]
  have hmatch := probe_outside_response_matching hωl hηl hbase Bω Bη hPar hΦ
    (fun i j he => by rw [hωband i j he])
    (fun i j he => by rw [hηband i j he])
    (fun i => hωlen i) (fun i => hηlen i)
  refine ⟨a, b, d, hp', hq', ?_, hcop, hb, hba, hd, Bω, hωband, ?_⟩
  · rw [hp, hq, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
  · rw [← hRinventory]
    apply Multiset.rel_map_right.mpr
    refine hmatch.mono fun i _ j _ hm => ?_
    obtain ⟨k, hk, hωk, hηk⟩ := probe_section_grid_of_same_pivot
      hcop.isCoprime (by exact_mod_cast hd) (by omega) hωp hηp hbase hm.1 (hωlen i)
    refine ⟨?_, k, hk, hωk, (hRlength j).trans (by simpa only [PNat.one_coe] using hηk)⟩
    have he := congrArg PNat.val hm.1
    simp only [pv_coe, periodPNat_coe] at he
    have he' := congrArg (fun x : ℕ => (x : ℤ)) he
    push_cast at he'
    rw [hp₀, hq₀] at he'
    rw [hRlength j]
    simpa only [mul_comm] using he'

end SkewPeriodComparison.AlphaSectionGrid
