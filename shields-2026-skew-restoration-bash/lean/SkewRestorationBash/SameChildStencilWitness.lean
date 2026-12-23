/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SameChildStencilDer
import SkewRestorationBash.GridAllDer0WitnessHook
import SkewRestorationBash.ProbeInverseExists

/-!
# The hypotheses of the same-child stencil are jointly satisfiable

At the mixed mark `hookInner` (attachment (d), period `2`, width `1`) on the outer `(2, 2)`, a selected
coordinate exists whose top exceeds the child span, the auxiliary window, the probe and its inverse, the
actual profile (taken to be the auxiliary itself), its gauge, the cuts of the probe, and the zero
spectator all satisfy the hypotheses of `regular_high_stencil_all_marks_der`.
-/

open scoped Matrix
open Finset

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate Rational

section Witness

private theorem legal_hook : hookInner.IsLegal := by decide +kernel
private theorem square_conn : IsConnectedSkew (skewOf [2, 2] []) := by decide +kernel
private theorem probe_conn : IsConnectedSkew (nativeRowProbe hookInner 4) :=
  legal_hook.isConnectedSkew_compose (isConnectedSkew_rowCells (by decide))
private theorem span_probe : CornerGluing.span (nativeRowProbe hookInner 4) = 9 := by
  decide +kernel

example : True := by
  obtain ⟨c⟩ := exists_selectedCoordinate probe_conn
  have hcs := c.span_eq
  rw [span_probe] at hcs
  have hc9 : (c.top : ℕ) = 9 := by exact_mod_cast hcs
  have hω := legal_hook
  have hp2 : 2 ≤ hookInner.period := by decide +kernel
  have hpd : hookInner.period = 2 := by decide
  have hper : hookInner.period ≤ (c.top : ℤ) := by
    rw [hpd]; change (2 : ℤ) ≤ ((c.top : ℕ) : ℤ); omega
  have hsD : span (skewOf [2, 2] []) = 3 := by decide +kernel
  have hAc : IsConnectedSkew (thickenedCoarse (skewOf [2, 2] [])) :=
    thickened_coarse_isConnectedSkew square_conn
  have hmA : 0 < span (thickenedCoarse (skewOf [2, 2] [])) := by
    have := span_pos hAc
    exact_mod_cast this
  have hsA : span (thickenedCoarse (skewOf [2, 2] [])) = span (skewOf [2, 2] []) + 2 := by
    have h := span_eq_of_isConnectedSkew hAc
    have hD' := span_eq_of_isConnectedSkew square_conn
    rw [(thickened_coarse_extrema square_conn).1, (thickened_coarse_extrema square_conn).2] at h
    omega
  have hFc := hω.isConnectedSkew_compose hAc
  obtain ⟨nx, Paux, uaux, hPaux⟩ := CornerGluing.IsConnectedSkew.exists_profile_cells hFc
  have hRc : IsConnectedSkew (rowCells 0 ((span (thickenedCoarse (skewOf [2, 2] [])) : ℕ) : ℤ)) :=
    isConnectedSkew_rowCells (by exact_mod_cast hmA)
  have hPc := hω.isConnectedSkew_compose hRc
  obtain ⟨nr, Pr, ur, hPr⟩ := CornerGluing.IsConnectedSkew.exists_profile_cells hPc
  have hPr' : nativeRowProbe hookInner (span (thickenedCoarse (skewOf [2, 2] []))) =
      CornerGluing.translate ur Pr.cells := hPr
  have hspY : (span (hookInner.compose (skewOf [2, 2] [])) : ℤ) =
      (span (skewOf [2, 2] []) : ℤ) * hookInner.period + hookInner.width := by
    rw [MarkedInner.span_compose square_conn hω]
  have hwid : (hookInner.width : ℤ) = 1 := by decide
  have hspYn : span (hookInner.compose (skewOf [2, 2] [])) = 7 := by
    have : (span (hookInner.compose (skewOf [2, 2] [])) : ℤ) = 7 := by
      rw [hspY, hsD, hpd, hwid]; norm_num
    exact_mod_cast this
  have hchild : span (hookInner.compose (skewOf [2, 2] [])) < (c.top : ℕ) := by omega
  obtain ⟨i, -, -, -, R, S, W, hWs, hWr, hWc, -⟩ := native_auxiliary_residue_window_exists_all hω
    hp2 square_conn c (by rw [hpd]; change (2 : ℤ) ≤ ((c.top : ℕ) : ℤ); omega) hchild Paux uaux
    hPaux
  obtain ⟨s₀, t₀, hph⟩ := hω.exists_hasPhases
  have hpcast : ((hookInner.period.toNat : ℕ) : ℤ) = hookInner.period :=
    Int.toNat_of_nonneg hω.period_pos.le
  have hpn : hookInner.period.toNat = 2 := by omega
  have hwn : hookInner.width = 1 := by exact_mod_cast hwid
  have hspA5 : span (thickenedCoarse (skewOf [2, 2] [])) = 5 := by omega
  have hd₁' : ((Paux.topVar : ℕ) : ℤ) = (span Paux.cells : ℤ) := topVar_eq_span Paux
  have hsp₁ : span Paux.cells = span (hookInner.compose (thickenedCoarse (skewOf [2, 2] []))) := by
    rw [hPaux]; exact (CornerGluing.span_translate uaux).symm
  have hspAux : span (hookInner.compose (thickenedCoarse (skewOf [2, 2] []))) = 11 := by
    have : (span (hookInner.compose (thickenedCoarse (skewOf [2, 2] []))) : ℤ) = 11 := by
      rw [MarkedInner.span_compose hAc hω]
      change ((span (thickenedCoarse (skewOf [2, 2] [])) : ℕ) : ℤ) * hookInner.period +
        hookInner.width = 11
      rw [hspA5, hpd, hwid]; norm_num
    exact_mod_cast this
  have hdtop : (Paux.topVar : ℕ) = 11 := by
    have h : ((Paux.topVar : ℕ) : ℤ) = 11 := by
      rw [hd₁', hsp₁, hspAux]; norm_num
    exact_mod_cast h
  have hspR : span Pr.cells = 11 := by
    have h1 : span Pr.cells = span (hookInner.compose (rowCells 0
        ((span (thickenedCoarse (skewOf [2, 2] [])) : ℕ) : ℤ))) := by
      rw [hPr]; exact (CornerGluing.span_translate ur).symm
    rw [h1]
    have : (span (hookInner.compose (rowCells 0
        ((span (thickenedCoarse (skewOf [2, 2] [])) : ℕ) : ℤ))) : ℤ) = 11 := by
      rw [MarkedInner.span_compose hRc hω, SkewMarkedFactor.span_rowCells', hspA5]
      change ((5 : ℕ) : ℤ) * hookInner.period + hookInner.width = 11
      rw [hpd, hwid]; norm_num
    exact_mod_cast this
  have hd₂ : ((Paux.topVar : ℕ) : ℤ) = (span Pr.cells : ℤ) := by rw [hdtop, hspR]
  have htop₂ : (span Pr.cells : ℤ) = Pr.xi 0 := by
    change (CornerGluing.span Pr.cells : ℤ) = _
    rw [Pr.span_cells_eq_topVar, CornerGluing.Profile.topVar_coe]
  obtain ⟨R₀, C₀, hR₀, hC₀⟩ := profile_embeddings Pr (d₀ := (Paux.topVar : ℕ)) (by
    rw [← htop₂, ← hd₂]; push_cast; omega)
  have hQ : ∃ v, Pr.cells = translate v (nativeRowProbe hookInner
      (span (thickenedCoarse (skewOf [2, 2] [])))) := by
    refine ⟨-ur, ?_⟩
    have key : ∀ S : Diagram, SkewGluing.translate (-ur) (SkewGluing.translate ur S) = S := by
      intro S
      rw [SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
    rw [hPr']
    exact (key _).symm
  obtain ⟨B₂, hAB₂⟩ := exists_probe_inverse hω (c := c) (by change hookInner.period ≤ _; exact hper)
    (by omega) Pr hQ R₀ C₀ hR₀ hC₀
  have hBA₂ := mul_eq_one_comm.mp hAB₂
  set rows₂ : Fin nr ↪ Fin ((Paux.topVar : ℕ) + 1) := (Fin.succEmb nr).trans R₀ with hrows₂
  set cols₂ : Fin nr ↪ Fin ((Paux.topVar : ℕ) + 1) := Fin.castSuccEmb.trans C₀ with hcols₂
  have hr₂ : ∀ i, ((rows₂ i).val : ℤ) = Pr.xi i.succ := fun i => hR₀ i.succ
  have hc₂ : ∀ i, ((cols₂ i).val : ℤ) = Pr.zeta i.castSucc := fun i => hC₀ i.castSucc
  have hAB₂' : (residuePhysicalRawMatrix c ((Paux.topVar : ℕ) + 1)).submatrix rows₂ cols₂ * B₂ = 1 :=
    hAB₂
  have hBA₂' : B₂ * (residuePhysicalRawMatrix c ((Paux.topVar : ℕ) + 1)).submatrix rows₂ cols₂ = 1 :=
    hBA₂
  have h0₂ : (0 : Fin ((Paux.topVar : ℕ) + 1)) ∉ Set.range cols₂ :=
    profile_cols_zero_absent Pr cols₂ hc₂
  let rowsA := (Fin.succEmb nx).trans (residueProbeRows Paux)
  let colsA := (Fin.castSuccEmb : Fin nx ↪ Fin (nx + 1)).trans (residueProbeCols Paux)
  have hrA : ∀ i, ((rowsA i).val : ℤ) = Paux.xi i.succ := residueProbeRows_val Paux
  have hcA : ∀ i, ((colsA i).val : ℤ) = Paux.zeta i.castSucc := residueProbeCols_val Paux
  have h0A : (0 : Fin ((Paux.topVar : ℕ) + 1)) ∉ Set.range colsA :=
    profile_cols_zero_absent Paux colsA hcA
  have hw₁ : ∀ k : ℤ, 0 ≤ k → k ≤ (span Paux.cells : ℤ) →
      Xw Paux.cells k = Xw (hookInner.compose (thickenedCoarse (skewOf [2, 2] []))) k ∧
        Yw Paux.cells k = Yw (hookInner.compose (thickenedCoarse (skewOf [2, 2] []))) k := by
    intro k h0 h2
    rw [hPaux]
    have := words_translate_closed Paux.isConnectedSkew_cells uaux h0 h2
    exact ⟨this.1.symm, this.2.symm⟩
  obtain ⟨hcolA, hrowA⟩ := general_mark_flags_t hω hph hp2 hAc Paux
    (fun k h0 h2 => (hw₁ k h0 h2).1) (fun k h0 h2 => (hw₁ k h0 h2).2) hsp₁ hd₁' rowsA colsA hrA hcA
  -- the cut of the probe at the period, then of its normalized inverse
  obtain ⟨-, hgrid⟩ := native_row_probe_physical_cuts hω hp2 hmA
  have hcutp₂ : HasPhysicalSquareCutBefore
      (hookInner.compose (rowCells 0 ((span (thickenedCoarse (skewOf [2, 2] [])) : ℕ) : ℤ)))
      hookInner.period.toNat := by
    have h := hgrid.1 1 one_pos (by omega)
    rwa [one_mul] at h
  have hsq₂ := original_profile_flags_at_physical_cut Pr ur hPr _ hcutp₂ rows₂ cols₂ hr₂ hc₂
  have hN₂ := residue_embedded_inverse_has_cut c rows₂ cols₂ B₂ _ hsq₂ hAB₂' hBA₂'
  have hGp : (↑(physicalCapGauge (residuePhysicalRawMatrix c ((Paux.topVar : ℕ) + 1)) rows₂ cols₂ B₂
      h0₂) : Matrix (Fin ((Paux.topVar : ℕ) + 1)) (Fin ((Paux.topVar : ℕ) + 1))
        (OtherField c.top)).IsLowerTriangular :=
    toeplitzLower_lower _ _
  have hnorm : HasPhysicalInverseCut (profileNormalized c rows₂ cols₂ B₂ h0₂)
      (W.start + 0) := by
    have e : W.start + 0 = hookInner.period.toNat := by omega
    rw [e]; exact normalized_physical_cut _ hGp _ hN₂
  have hz : (0 : Derivation ℚ (OtherField c.top) (OtherField c.top)) = 0 := rfl
  have := regular_high_stencil_all_marks_der c hω hp2 square_conn Paux Paux Pr uaux ur hPaux hPr'
    (d := span (hookInner.compose (skewOf [2, 2] []))) (lo := 0) (driver := 0) (cut := 0) (w := 1)
    rfl R S W W hWr hWc hWr hWc hWs rows₂ cols₂ hr₂ hc₂ B₂ hAB₂' hBA₂' hd₂
    (M₁ := span (thickenedCoarse (skewOf [2, 2] []))) hmA (by rw [hspA5, hpn, hdtop]; norm_num) (by rw [hspYn, hspA5, hpn]; norm_num) le_rfl
    (profile_cols_zero_absent Paux _ hcA) hcolA hrowA
    (physicalCapGauge (residuePhysicalRawMatrix c ((Paux.topVar : ℕ) + 1)) rowsA colsA W.inverse h0A)
    rfl (fun _ => 0) hper (fun _ => ⟨fun k _ => by simp, fun f _ => by simp⟩)
    (fun _ m hm hlt => by simp) (fun n => if n = 0 then 1 else 0) (by simp) hnorm hnorm
    (by omega) le_rfl le_rfl (by omega) 0 (fun j _ => rfl)
  trivial

end Witness

end SkewRestorationBash
