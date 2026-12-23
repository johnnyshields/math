-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/ChainSetup.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/ChainSetup.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/ChainSetup.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.BlockFlat
import SkewRibbonPeriod.Aligned.Lift.Blocks
import SkewRibbonPeriod.Aligned.DerivativeStock
import SkewRibbonPeriod.Aligned.Conormal.ChainFlat

/-!
# Every chain numerator is spectator-flat modulo the selected prime

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): the ordered
conormal chain of a high component prime through the proper matrix of the whole parent, and the
flatness of its links.

In the setting of `prop:full-image`, a noncell component `Z` of `C^-` gives the prime
`s_{Z ∘_η U}`, which divides the proper corner of `C ∘_η U` (corner transport), hence that of any
connected `F` with the same function.  Its occurrences are the blocks of the proper matrix of `F`
(`exists_blockList`).  The moved source and the moved proper corners are spectator-flat, and the
source is prime to the selected prime; so `links_flat_mod_of_Dlt` makes every numerator of the chain
flat modulo it (`chain_links_flat`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response

theorem not_dvd_list_prod {Q : Lambda} (hQ : Prime Q) :
    ∀ l : List Lambda, (∀ f ∈ l, ¬ Q ∣ f) → ¬ Q ∣ l.prod
  | [], _ => fun h => hQ.not_isUnit (isUnit_of_dvd_one (by simpa using h))
  | f :: l, h => by
    rw [List.prod_cons]
    intro hd
    rcases hQ.dvd_or_dvd hd with h1 | h1
    · exact h f List.mem_cons_self h1
    · exact not_dvd_list_prod hQ l (fun g hg => h g (List.mem_cons_of_mem _ hg)) h1

theorem isUnit_intCast_unit (ε : ℤˣ) : IsUnit (((ε : ℤ) : Lambda)) := by
  simpa using (Units.isUnit ε).map (Int.castRingHom Lambda)

/-- **The corner of a fine composite is the transport scalar times the component functions.** -/
theorem corner_compose_eq {η : MarkedInner} (hη : η.IsLegal) {C : Diagram}
    (hC : IsConnectedSkew C) (hC2 : 2 ≤ C.card) :
    ∃ T : Lambda, cellSchur (CornerGluing.diagramInterior (η.compose C)) =
      T * ∏ Z ∈ edgeComponents (interior C), cellSchur (η.compose Z) := by
  have hηC := toCornerMark_isLegal hη
  have hHm := hηC.corner_transport (D := C) hC hC2
  rw [cornerCellSchur_eq, toCornerMark_compose, childProduct_eq hηC hC.1] at hHm
  exact ⟨_, hHm⟩

/-- **The proper corner of the whole parent is divisible by every component prime.** -/
theorem dvd_properWin_of_component {η : MarkedInner} (hη : η.IsLegal) {C F Z : Diagram}
    (hC : IsConnectedSkew C) (hC2 : 2 ≤ C.card) (hF : IsConnectedSkew F)
    (hFC : cellSchur F = cellSchur (η.compose C)) (hZ : Z ∈ edgeComponents (interior C)) :
    cellSchur (η.compose Z) ∣ properWin (cellProfile F).2 0 (cellProfile F).1 := by
  obtain ⟨T, hT⟩ := corner_compose_eq hη hC hC2
  have hηC := toCornerMark_isLegal hη
  have h1 := properWin_eq_interior hF
  have h2 := interiorSchur_eq_of_cellSchur_eq hF (hη.isConnectedSkew_compose hC) hFC
  rw [h2, cornerCellSchur_eq, hT] at h1
  rw [h1]
  exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hZ) _

/-- A noncell component has span below the diagram's. -/
theorem span_component_lt {C Z : Diagram} (hC : IsConnectedSkew C) (hC2 : 2 ≤ C.card)
    (hZ : Z ∈ edgeComponents (interior C)) : span Z + 2 ≤ span C := by
  have h := CornerGluing.interior_component_spans_le hC hC2
  have h2 : CornerGluing.span Z ≤
      ∑ C' ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C), CornerGluing.span C' :=
    Finset.single_le_sum (f := fun C' => CornerGluing.span C') (fun _ _ => Nat.zero_le _) hZ
  change CornerGluing.span Z + 2 ≤ CornerGluing.span C
  omega

/-- **Every chain numerator is spectator-flat modulo the selected prime.**  For a noncell component
`Z` of the interior of `C`, a connected `F` with the function of `η ∘ C` has an ordered nonempty
list of disjoint occurrences of the prime `s_{Z ∘_η U}` in its proper matrix, and every numerator of
the conormal chain lies in the extension of that prime after the compensator at a high nonpivot
label. -/
theorem chain_links_flat_all {η : MarkedInner} (hη : η.IsLegal) {C F Z : Diagram}
    (hC : IsConnectedSkew C) (hC2 : 2 ≤ C.card) (hF : IsConnectedSkew F)
    (hFC : cellSchur F = cellSchur (η.compose C)) (hZ : Z ∈ edgeComponents (interior C))
    {J : ℕ} (hJ : span C + 1 ≤ J) :
    let P := (cellProfile F).2
    let Q := cellSchur (η.compose Z)
    ∃ L : List (ℕ × ℕ), BlockList P L ∧ Chain.Disjoint L ∧
      L.Pairwise (fun x y => x.1 < y.1) ∧ L ≠ [] ∧
      (∀ x ∈ L, Q ∣ Chain.win (jtFun P) x.1 (x.1 - 1) x.2) ∧
      (∀ s e : Fin (cellProfile F).1,
        IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e →
        Q ∣ Chain.win (jtFun P) ((s : ℕ) + 1) s ((e : ℕ) - s + 1) →
        ((s : ℕ) + 1, (e : ℕ) - s + 1) ∈ L) ∧
      ∀ s : ℕ+, η.period.toNat ≤ (s : ℕ) → (∀ i, 1 ≤ i → s ≠ (pivotSystemOfMark hη).x i) →
      ∀ N ∈ Chain.chainList (Chain.moved L (jtFun P)) 0 ((cellProfile F).1 + 1) L,
        (pivotSystemOfMark hη).Dlt s J N ∈ (pivotSystemOfMark hη).primeExt Q := by
  intro P Q
  have hZc : IsConnectedSkew Z := isConnectedSkew_component (CornerGluing.IsSkew.interior hC.1) hZ
  have hZc' := hη.isConnectedSkew_compose hZc
  have hQ : Prime Q := (irreducible_cellSchur_connected hZc').prime
  have hZsp := span_component_lt hC hC2 hZ
  have hdiv := dvd_properWin_of_component hη hC hC2 hF hFC hZ
  obtain ⟨L, hL, hdisj, hord, hQL, hne, hcomp⟩ := exists_blockList P hQ hdiv
  refine ⟨L, hL, hdisj, hord, hne, hQL, hcomp, ?_⟩
  have hpos : ∀ x ∈ L, x.1 + x.2 ≤ (cellProfile F).1 + 1 := fun x hx => by
    obtain ⟨s', e', hb, rfl⟩ := hL x hx
    have := hb.le
    have := e'.2
    simp only
    omega
  have hchain := jt_chain P Q L (fun x hx => hL x hx) hdisj hord hQL
  obtain ⟨ε, hε⟩ := win_moved_full P L hdisj hpos
  have hPs : P.schur = cellSchur F := (cellSchur_of_isConnectedSkew hF).symm
  intro s hsq hs
  -- flatness of the moved source and the moved corners
  have hsrc : (pivotSystemOfMark hη).Dlt s J (Chain.win (Chain.moved L (jtFun P)) 0 0 ((cellProfile F).1 + 1)) =
      0 := by
    rw [hε, hPs, hFC]
    exact PivotSystem.Dlt_intCast_mul s J _ (Dlt_cellSchur_compose hη hC hsq hs hJ)
  have hcor : ∀ f ∈ L.map (fun x => Chain.win (Chain.moved L (jtFun P)) x.1 x.1 (x.2 - 1)),
      (pivotSystemOfMark hη).Dlt s J f = 0 := by
    intro f hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
    obtain ⟨ε', hε'⟩ := Chain.win_moved_corner L hdisj (jtFun P) hx
    obtain ⟨s', e', hb, rfl⟩ := hL x hx
    rw [hε']
    refine PivotSystem.Dlt_intCast_mul s J _ ?_
    have hd := hQL _ hx
    simp only [Nat.add_sub_cancel] at hd ⊢
    exact Dlt_block_corner hη hZc P hb hd hsq hs (by omega)
  have hAD : (pivotSystemOfMark hη).Dlt s J
      (Chain.win (Chain.moved L (jtFun P)) 0 0 ((cellProfile F).1 + 1) *
        (L.map fun x => Chain.win (Chain.moved L (jtFun P)) x.1 x.1 (x.2 - 1)).prod) = 0 := by
    rw [PivotSystem.Dlt_mul, hsrc, PivotSystem.Dlt_list_prod s J _ hcor]
    simp
  -- the source is prime to the selected prime
  have hQA : ¬ Q ∣ Chain.win (Chain.moved L (jtFun P)) 0 0 ((cellProfile F).1 + 1) *
      (L.map fun x => Chain.win (Chain.moved L (jtFun P)) x.1 x.1 (x.2 - 1)).prod := by
    intro hd
    have hQmin : Q ∣ betaDet (fun i : Fin (cellProfile F).1 => P.xi i.succ) (fun i : Fin (cellProfile F).1 => P.zeta i.castSucc) := by
      have : properWin P 0 (cellProfile F).1 = betaDet (fun i : Fin (cellProfile F).1 => P.xi i.succ)
          (fun i : Fin (cellProfile F).1 => P.zeta i.castSucc) := by
        unfold properWin Chain.win betaDet
        refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
        have := jtFun_succ P i j
        simp only [Matrix.of_apply, zero_add]
        rw [add_comm 1 (i : ℕ), this]
        rfl
      rw [← this]; exact hdiv
    rcases hQ.dvd_or_dvd hd with h1 | h1
    · rw [hε] at h1
      rcases hQ.dvd_or_dvd h1 with h2 | h2
      · exact hQ.not_isUnit (isUnit_of_dvd_unit h2 (isUnit_intCast_unit _))
      · exact not_dvd_minor_of_dvd_schur P hQ h2 hQmin
    · refine not_dvd_list_prod hQ _ (fun f hf => ?_) h1
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
      obtain ⟨ε', hε'⟩ := Chain.win_moved_corner L hdisj (jtFun P) hx
      obtain ⟨s', e', hb, rfl⟩ := hL x hx
      rw [hε']
      intro hd'
      rcases hQ.dvd_or_dvd hd' with h2 | h2
      · exact hQ.not_isUnit (isUnit_of_dvd_unit h2 (isUnit_intCast_unit _))
      · have hd := hQL _ hx
        simp only [Nat.add_sub_cancel] at hd h2
        exact not_dvd_block_corner P hb hQ hd h2
  -- the selected prime
  have hQD : (pivotSystemOfMark hη).Dlt s J Q = 0 :=
    Dlt_cellSchur_compose hη hZc hsq hs (by omega)
  have hZne : 1 ≤ span Z := by have := SkewGluing.span_pos hZc; omega
  have hev : ((pivotSystemOfMark hη).x (span Z)) ∈ Q.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hQp : Q = (cellProfile (η.compose Z)).2.schur := cellSchur_of_isConnectedSkew hZc'
    rw [hQp, ← topVar_compose_eq hη hZc]
    refine degreeOf_span_schur_ne_zero _ _ ?_
    rw [Profile.zeta_last]
    have := Profile.topVar_coe (cellProfile (η.compose Z)).2
    omega
  have heq : (pivotSystemOfMark hη).q ≤ (((pivotSystemOfMark hη).x (span Z) : ℕ+) : ℕ) :=
    (pivotSystemOfMark hη).q_le (span Z) hZne
  exact PivotSystem.links_flat_mod_of_Dlt (P := pivotSystemOfMark hη) hsq hQ hev heq hQD hAD hQA _
    hchain

theorem chain_links_flat {η : MarkedInner} (hη : η.IsLegal) {C F Z : Diagram}
    (hC : IsConnectedSkew C) (hC2 : 2 ≤ C.card) (hF : IsConnectedSkew F)
    (hFC : cellSchur F = cellSchur (η.compose C)) (hZ : Z ∈ edgeComponents (interior C))
    {s : ℕ+} (hsq : η.period.toNat ≤ (s : ℕ))
    (hs : ∀ i, 1 ≤ i → s ≠ (pivotSystemOfMark hη).x i) {J : ℕ} (hJ : span C + 1 ≤ J) :
    let P := (cellProfile F).2
    let Q := cellSchur (η.compose Z)
    ∃ L : List (ℕ × ℕ), BlockList P L ∧ Chain.Disjoint L ∧
      L.Pairwise (fun x y => x.1 < y.1) ∧ L ≠ [] ∧
      (∀ x ∈ L, Q ∣ Chain.win (jtFun P) x.1 (x.1 - 1) x.2) ∧
      (∀ s e : Fin (cellProfile F).1,
        IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e →
        Q ∣ Chain.win (jtFun P) ((s : ℕ) + 1) s ((e : ℕ) - s + 1) →
        ((s : ℕ) + 1, (e : ℕ) - s + 1) ∈ L) ∧
      ∀ N ∈ Chain.chainList (Chain.moved L (jtFun P)) 0 ((cellProfile F).1 + 1) L,
        (pivotSystemOfMark hη).Dlt s J N ∈ (pivotSystemOfMark hη).primeExt Q := by
  intro P Q
  obtain ⟨L, h1, h2, h3, h4, h5, h5', h6⟩ := chain_links_flat_all hη hC hC2 hF hFC hZ hJ
  exact ⟨L, h1, h2, h3, h4, h5, h5', h6 s hsq hs⟩

end SkewRibbonPeriod
