/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import CornerGluing.GluingBridge
import GluingCore.Lines.Rows
import SkewRestorationBash.MixedProductNative
import SkewRestorationBash.MixedUnitStarts

/-!
# The positive-prime inventory of the parity profile

Selection at `h₁` in the native determinant is equivalent to the original isolated
unit condition. The native list is the original coherent unit list with doubled starts.
-/

namespace SkewRestorationBash

open CornerGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

attribute [local instance] Classical.propDecidable

private theorem block_card_one_of_schur_eq_hh_one {n : ℕ} (P : Profile n) (i : Fin n)
    (hi : P.zeta i.castSucc < P.xi i.succ)
    (h : cellSchur (interiorBlockCells P i) (interiorBlockCells_connected P i hi).1 = hh 1) :
    (interiorBlockCells P i).card = 1 := by
  have hs : GluingCore.cellSchur (interiorBlockCells P i) =
      GluingCore.cellSchur ({(0, 0)} : Diagram) := by
    rw [← cellSchur_eq_gluing _ (interiorBlockCells_connected P i hi).1, h,
      GluingCore.cellSchur_singleton]
    simpa using hh_pnat 1
  have hskew : GluingCore.IsSkew (interiorBlockCells P i) :=
    (interiorBlockCells_connected P i hi).1
  simpa only [Finset.card_singleton] using
    GluingCore.card_eq_of_cellSchur_eq (GluingCore.isConnectedSkew_singleton (0, 0)) hskew hs

private theorem one_cell_block_extremes {n : ℕ} (P : Profile n) (i : Fin n)
    (hi : P.zeta i.castSucc < P.xi i.succ) (hc : (interiorBlockCells P i).card = 1) :
    interiorBlockLast P i = i ∧ P.xi i.succ = P.zeta i.castSucc + 1 := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
  have same {a b : ℤ × ℤ} (ha : a ∈ interiorBlockCells P i)
      (hb : b ∈ interiorBlockCells P i) : a = b := by
    rw [hx, Finset.mem_singleton] at ha hb
    exact ha.trans hb.symm
  have leftCell (j : Fin n) (hj : interiorBlock P j = interiorBlock P i) :
      ((j : ℤ), P.zeta j.castSucc + j) ∈ interiorBlockCells P i := by
    have hjpos := interior_block_row_nonempty P hi hj
    exact (mem_interiorBlockCells P i _ _).mpr ⟨j, hj, rfl, le_rfl, by omega⟩
  have rightCell : ((i : ℤ), P.xi i.succ + i - 1) ∈ interiorBlockCells P i :=
    (mem_interiorBlockCells P i _ _).mpr ⟨i, rfl, rfl, by omega, by omega⟩
  have hcol := congrArg Prod.snd (same rightCell (leftCell i rfl))
  change P.xi i.succ + (i : ℤ) - 1 = P.zeta i.castSucc + (i : ℤ) at hcol
  refine ⟨?_, by omega⟩
  have hlabel := (mem_interiorBlockFiber P i _).mp (interiorBlockLast_mem P i)
  have hrow := congrArg Prod.fst (same (leftCell _ hlabel) (leftCell i rfl))
  change (interiorBlockLast P i : ℤ) = (i : ℤ) at hrow
  apply Fin.ext
  exact_mod_cast hrow

private theorem parity_unit_block_det {n : ℕ} (P : Profile n) (b : Fin n)
    (h : coherentUnitBirthBlock P b) :
    (coframeBirthBlock (actualBirthPlacement (birthParityProfile P)) hh b).det = hh 1 := by
  let Q := birthParityProfile P
  obtain ⟨hb, hlen⟩ := (birth_parity_unit_block_iff P b).mpr h
  rw [← hb, actual_birth_block_det]
  letI : Unique {j : Fin n // interiorBlock Q j = interiorBlock Q b.rev} :=
    ⟨⟨⟨b.rev, rfl⟩⟩, fun j => by
      apply Subtype.ext
      have hLast : interiorBlockLast Q j.val = interiorBlockLast Q b.rev := by
        unfold interiorBlockLast
        congr 1
        exact interiorBlockFiber_eq_of_label_eq Q j.property
      have hQ : (actualBirthPlacement Q).block j.val = (actualBirthPlacement Q).block b.rev :=
        congrArg Fin.rev hLast
      have hP := ((birth_parity_block_and_start P j.val).1.symm.trans hQ).trans
        (birth_parity_block_and_start P b.rev).1
      change (interiorBlockLast P j.val).rev = (interiorBlockLast P b.rev).rev at hP
      have he : interiorBlockLast P j.val = interiorBlockLast P b.rev := by
        simpa only [Fin.rev_rev] using congrArg Fin.rev hP
      have hj := (mem_interiorBlockFiber P j.val _).mp (interiorBlockLast_mem P j.val)
      have hk := (mem_interiorBlockFiber P b.rev _).mp (interiorBlockLast_mem P b.rev)
      exact interior_empty_row_isolated P b.rev h.2 j.val
        (hj.symm.trans ((congrArg (interiorBlock P) he).trans hk))⟩
  rw [Matrix.det_unique]
  change hh (Q.xi b.rev.succ - Q.zeta b.rev.castSucc) = hh 1
  congr 1
  change Q.xi b.rev.succ = Q.zeta b.rev.castSucc + 1 at hlen
  omega

/-- An actual component selected by the one-cell prime in the parity profile is
exactly a scalar unit at the same placed block label in the original profile. -/
theorem birth_parity_selected_block_iff {D : Diagram} {hD : IsConnectedSkew D} {n : ℕ}
    (P : Profile n) (hprime : cellSchur D hD.1 = hh 1) (b : Fin n) :
    selectedBirthBlock (hD := hD) (birthParityProfile P) b ↔ coherentUnitBirthBlock P b := by
  let Q := birthParityProfile P
  constructor
  · intro hs
    have hex : ∃ i : Fin n, (actualBirthPlacement Q).block i = b := by
      by_contra! h
      letI : IsEmpty {i : Fin n // (actualBirthPlacement Q).block i = b} :=
        ⟨fun i => h i.val i.property⟩
      change cellSchur D hD.1 ∣ (coframeBirthBlock (actualBirthPlacement Q) hh b).det at hs
      rw [Matrix.det_isEmpty] at hs
      exact (irreducible_cellSchur hD).not_dvd_one hs
    obtain ⟨i, hseat⟩ := hex
    have hdvd := hs
    change cellSchur D hD.1 ∣ (coframeBirthBlock (actualBirthPlacement Q) hh b).det at hdvd
    rw [← hseat, actual_birth_block_det] at hdvd
    have hi : Q.zeta i.castSucc < Q.xi i.succ := by
      change (birthParityProfile P).zeta i.castSucc < (birthParityProfile P).xi i.succ
      rw [birth_parity_zeta, birth_parity_xi]
      have := P.zeta_le_xi_succ i
      omega
    have hschur := ((dvd_originalBlock_iff (hD := hD) Q i hi).mp hdvd).symm.trans hprime
    obtain ⟨hlast, hlen⟩ := one_cell_block_extremes Q i hi
      (block_card_one_of_schur_eq_hh_one Q i hi hschur)
    have hb : b.rev = i := by
      change (interiorBlockLast Q i).rev = b at hseat
      simpa only [hlast, Fin.rev_rev] using (congrArg Fin.rev hseat).symm
    apply (birth_parity_unit_block_iff P b).mp
    exact ⟨by simpa only [hb] using hseat, by simpa only [hb] using hlen⟩
  · intro h
    unfold selectedBirthBlock
    rw [parity_unit_block_det P b h, hprime]

private theorem sort_doubled_starts (s : Finset ℤ) :
    (s.image (2 * ·)).sort = s.sort.map (2 * ·) := by
  have hs : (s.sort.map (2 * ·)).SortedLT := by
    apply List.Pairwise.sortedLT
    rw [List.pairwise_map]
    apply (Finset.sortedLT_sort s).pairwise.imp
    intro a b h
    omega
  apply (Finset.sortedLT_sort _).eq_of_mem_iff hs
  intro z
  simp only [Finset.mem_sort, Finset.mem_image, List.mem_map]

/-- The native chronological `h₁` inventory is the sorted original coherent
unit-start inventory, in the doubled physical degrees of the parity profile. -/
theorem selected_native_birth_starts_parity_eq_map {D : Diagram} {hD : IsConnectedSkew D} {n : ℕ}
    (P : Profile n) (hprime : cellSchur D hD.1 = hh 1) :
    selectedNativeBirthStarts (hD := hD) (birthParityProfile P) =
      (coframeBirthStartSet (actualBirthPlacement P) (coherentUnitBirthBlock P)).sort.map (2 * ·) := by
  let Q := birthParityProfile P
  let active : Fin n → Prop := fun b => (actualBirthPlacement Q).block b.rev = b ∧
    Q.xi b.rev.succ = Q.zeta b.rev.castSucc + 1
  letI : DecidablePred active := Classical.decPred _
  have hfilter : Finset.univ.filter (selectedBirthBlock (hD := hD) Q) =
      Finset.univ.filter active := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (birth_parity_selected_block_iff P hprime b).trans (birth_parity_unit_block_iff P b).symm
  have hset : coframeBirthStartSet (actualBirthPlacement Q) active =
      (coframeBirthStartSet (actualBirthPlacement P) (coherentUnitBirthBlock P)).image (2 * ·) :=
    birth_parity_unit_starts P
  rw [selected_native_birth_starts_eq_sort]
  change ((Finset.univ.filter (selectedBirthBlock (hD := hD) Q)).image
    (fun b => ((actualBirthPlacement Q).start b : ℤ))).sort = _
  rw [hfilter]
  change (coframeBirthStartSet (actualBirthPlacement Q) active).sort = _
  rw [hset, sort_doubled_starts]

/-- If there is no original scalar unit, the parity-profile inventory is empty. -/
theorem selected_native_birth_starts_parity_eq_nil {D : Diagram} {hD : IsConnectedSkew D} {n : ℕ}
    (P : Profile n) (hprime : cellSchur D hD.1 = hh 1)
    (h : ∀ b, ¬ coherentUnitBirthBlock P b) :
    selectedNativeBirthStarts (hD := hD) (birthParityProfile P) = [] := by
  have hs : coframeBirthStartSet (actualBirthPlacement P) (coherentUnitBirthBlock P) = ∅ := by
    rw [coframeBirthStartSet, Finset.image_eq_empty]
    exact Finset.filter_eq_empty_iff.mpr fun {b} _ => h b
  rw [selected_native_birth_starts_parity_eq_map P hprime, hs, Finset.sort_empty, List.map_nil]

end SkewRestorationBash
