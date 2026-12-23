-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorCuts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorCuts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorCuts.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.BlockProfileData

/-!
# The singleton cuts of a middle numerator

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "These are
singleton cuts in the full source lists, including every common beta", for the numerator between
two consecutive occurrences `G_i`, `G_{i+1}` of the high prime.

`block_label_ge`: the top label `ξ_{s+1} - ζ_e` of an occurrence of `s_{Z ∘_η U}` is at least the
period, since it is the pivot of `span Z`.  A middle numerator keeps the rows and columns between
the two blocks.  Its label count at the level `q - 1 + ζ_{e'}` is that of the lower block `G'`
(`labelCount_lower`), and at the level `ξ_{s+1} - q` that of the upper block `G`
(`labelCount_upper`); `mid_numerator_cuts` gives it label height one at `q - 1` and at its top
label minus `q`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response

/-- **The top label of an occurrence is at least the period.** -/
theorem block_label_ge {η : MarkedInner} (hη : η.IsLegal) {Z : Diagram} (hZ : IsConnectedSkew Z)
    {n : ℕ} (P : Profile n) {s e : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e)
    (hdiv : cellSchur (η.compose Z) ∣ Chain.win (jtFun P) (s + 1) s (e - s + 1)) :
    ((η.period.toNat : ℕ) : ℤ) ≤ xN P ((s : ℕ) + 1) - zN P e := by
  have hle := hb.le
  have he := e.2
  have hZc := hη.isConnectedSkew_compose hZ
  obtain ⟨Pr, hPs, h1, -⟩ := block_data P hb hZc hdiv
  have hZne : 1 ≤ span Z := by have := SkewGluing.span_pos hZ; omega
  have hQp : cellSchur (η.compose Z) = (cellProfile (η.compose Z)).2.schur :=
    cellSchur_of_isConnectedSkew hZc
  have hT : Pr.topVar = (pivotSystemOfMark hη).x (span Z) := by
    rw [← topVar_compose_eq hη hZ]
    exact (topVar_eq_of_associated _ _ (hQp ▸ hPs ▸ Associated.refl _)).symm
  have hq := (pivotSystemOfMark hη).q_le (span Z) hZne
  have h3 : (((Pr.topVar : ℕ+) : ℕ) : ℤ) = Pr.xi 0 := by
    have h := Pr.topVar_coe
    have z := Pr.zeta_last
    omega
  have h4 : Pr.xi 0 = xN P ((s : ℕ) + 1) - zN P e := by rw [h1]; simp
  have h5 : η.period.toNat ≤ ((Pr.topVar : ℕ+) : ℕ) := by rw [hT]; exact hq
  have h6 : ((η.period.toNat : ℕ) : ℤ) ≤ (((Pr.topVar : ℕ+) : ℕ) : ℤ) := by exact_mod_cast h5
  omega

/-- **The middle numerator has the two singleton cuts.** -/
theorem mid_numerator_cuts {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period) {Z : Diagram}
    (hZ : IsConnectedSkew Z) (hcut : CutsOf η Z) {n : ℕ} (P : Profile n) {s e s' e' : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e)
    (hb' : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s' e') (hlt : (e : ℕ) < s')
    (hdiv : cellSchur (η.compose Z) ∣ Chain.win (jtFun P) (s + 1) s (e - s + 1))
    (hdiv' : cellSchur (η.compose Z) ∣ Chain.win (jtFun P) (s' + 1) s' (e' - s' + 1))
    (Pr : Profile (e' - s - 1))
    (h1 : ∀ i : Fin (e' - s - 1 + 1), Pr.xi i =
      xN P (Chain.skip (s' + 1) (s + 1) i) - zN P (Chain.skip e s (e' - s - 1)))
    (h2 : ∀ i : Fin (e' - s - 1 + 1), Pr.zeta i =
      zN P (Chain.skip e s i) - zN P (Chain.skip e s (e' - s - 1))) :
    height (Finset.univ.image Pr.xi) (Finset.univ.image Pr.zeta) (η.period - 1) = 1 ∧
      height (Finset.univ.image Pr.xi) (Finset.univ.image Pr.zeta) (Pr.xi 0 - η.period) = 1 := by
  have hle := hb.le
  have hle' := hb'.le
  have he' := e'.2
  have hd0 : (η.period : ℤ) = ((η.period.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  have hGq := block_label_ge hη hZ P hb hdiv
  have hG'q := block_label_ge hη hZ P hb' hdiv'
  obtain ⟨-, hcG⟩ := block_cuts_count hη hZ hcut P hb hdiv
  obtain ⟨hcG', -⟩ := block_cuts_count hη hZ hcut P hb' hdiv'
  have elast : Chain.skip (e : ℕ) s (e' - s - 1) = e' := by
    unfold Chain.skip; split_ifs <;> omega
  have hA : (Finset.range (e' - s - 1 + 1)).image (Chain.skip ((s' : ℕ) + 1) ((s : ℕ) + 1)) =
      (Finset.Icc ((s : ℕ) + 1) (e' + 1)).erase (s' + 1) := by
    ext a
    rw [mem_image_skip (by omega) (by omega), Finset.mem_erase, Finset.mem_Icc]
    omega
  have hB : (Finset.range (e' - s - 1 + 1)).image (Chain.skip (e : ℕ) (s : ℕ)) =
      (Finset.Icc (s : ℕ) e').erase e := by
    ext a
    rw [mem_image_skip (by omega) (by omega), Finset.mem_erase, Finset.mem_Icc]
    omega
  have ht := height_skip_count P Pr ((s' : ℕ) + 1) ((s : ℕ) + 1) (e : ℕ) (s : ℕ) (zN P e')
    (fun i => by rw [h1, elast]) (fun i => by rw [h2, elast])
  rw [hA, hB] at ht
  have hx0 : Pr.xi 0 = xN P ((s : ℕ) + 1) - zN P e' := by
    have e0 : Chain.skip ((s' : ℕ) + 1) ((s : ℕ) + 1) 0 = (s : ℕ) + 1 := by
      unfold Chain.skip; split_ifs <;> omega
    rw [h1, elast]
    simp only [Fin.val_zero, e0]
  constructor
  · have hL : η.period - 1 + zN P e' < xN P ((s' : ℕ) + 1) := by
      rw [hd0]; push_cast at hG'q ⊢; omega
    rw [ht, labelCount_lower P (s' := s') (e' := e') (a₀ := (s : ℕ) + 1) (b₀ := s) (dc := e)
      hb'.top (by omega) (by omega) (by omega) (Or.inl hlt) hle' hL]
    exact hcG'
  · have hL : zN P e ≤ xN P ((s : ℕ) + 1) - η.period := by
      rw [hd0]; push_cast at hGq ⊢; omega
    rw [ht, hx0, show xN P ((s : ℕ) + 1) - zN P e' - η.period + zN P e' =
      xN P ((s : ℕ) + 1) - η.period by ring,
      labelCount_upper P (s := s) (e := e) (c := e') (d := (s' : ℕ) + 1) hb.bot (by omega) hle
        (by omega) (by omega) (by omega) (Or.inl (by omega)) hL]
    exact hcG

end SkewRibbonPeriod
