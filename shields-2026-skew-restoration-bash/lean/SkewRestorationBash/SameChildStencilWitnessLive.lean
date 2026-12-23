/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SameChildStencilDer
import SkewRestorationBash.ProbeInverseExists
import SkewRestorationBash.Exit.MultipleFlatLinks

/-!
# A nonzero lawful spectator satisfies the whole same-child stencil, premises included

At `hookInner` on the outer `(2, 2)` with a selected top of `11`, the spectator that moves the raw of
index `8` (the driver) and is compensated at the next pivot `9` so as to hold `y_4` fixed satisfies every
hypothesis of `regular_high_stencil_all_marks_der` and every premise of its conclusion, so the
conclusion is a nonvacuous statement about a nonzero spectator.
-/

open scoped Matrix
open Finset

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate Rational
  MvPolynomial

section Witness

section Helpers

variable {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)

theorem gen_deriv_poly (j : ℕ+) (hj : j ≠ c.top) (f : CornerGluing.Lambda)
    (hf : pderiv c.top f = 0) :
    residueGeneratorDeriv c.top ⟨j, hj⟩ (c.residueMap f) = c.residueMap (pderiv j f) := by
  rw [c.original_residue_polynomial_chain j hj f, hf]; simp

theorem gen_deriv_letters (j : ℕ+) (hj : j ≠ c.top) (k : ℕ+) (hk : k ≠ c.top) :
    residueGeneratorDeriv c.top ⟨j, hj⟩ (residuePhysicalLetters c (k : ℕ)) =
      if k = j then 1 else 0 := by
  have h : residuePhysicalLetters c (k : ℕ) = c.residueMap (MvPolynomial.X k) := by
    unfold residuePhysicalLetters
    rw [← CornerGluing.hh_pnat k]
  rw [h, gen_deriv_poly c j hj _ (by rw [pderiv_X_of_ne hk])]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [pderiv_X_of_ne hkj, hkj]
end Helpers

private theorem legal_hook : hookInner.IsLegal := by decide +kernel
private theorem square_conn : IsConnectedSkew (skewOf [2, 2] []) := by decide +kernel
private theorem probe_conn : IsConnectedSkew (nativeRowProbe hookInner 5) :=
  legal_hook.isConnectedSkew_compose (isConnectedSkew_rowCells (by decide))
private theorem span_probe : CornerGluing.span (nativeRowProbe hookInner 5) = 11 := by
  decide +kernel

theorem stencil_nonvacuous : True := by
  obtain ⟨c⟩ := exists_selectedCoordinate probe_conn
  have hcs := c.span_eq
  rw [span_probe] at hcs
  have hc9 : (c.top : ℕ) = 11 := by exact_mod_cast hcs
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
  -- the cut of the normalized inverse of the probe at `2 p`
  have hcutp₄ : HasPhysicalSquareCutBefore
      (hookInner.compose (rowCells 0 ((span (thickenedCoarse (skewOf [2, 2] [])) : ℕ) : ℤ)))
      (2 * hookInner.period.toNat) := hgrid.1 2 (by norm_num) (by omega)
  have hsq₄ := original_profile_flags_at_physical_cut Pr ur hPr _ hcutp₄ rows₂ cols₂ hr₂ hc₂
  have hN₄ := residue_embedded_inverse_has_cut c rows₂ cols₂ B₂ _ hsq₄ hAB₂' hBA₂'
  have hnorm₄ : HasPhysicalInverseCut (profileNormalized c rows₂ cols₂ B₂ h0₂) (W.start + 2) := by
    have e : W.start + 2 = 2 * hookInner.period.toNat := by omega
    rw [e]; exact normalized_physical_cut _ hGp _ hN₄
  -- the lawful spectator: the derivative in the raw of index `8`, compensated at `9`
  have hj8 : (8 : ℕ+) ≠ c.top := fun h => by
    have h' : ((8 : ℕ+) : ℕ) = (c.top : ℕ) := congrArg PNat.val h
    rw [hc9] at h'; norm_num at h'
  have hj9 : (9 : ℕ+) ≠ c.top := fun h => by
    have h' : ((9 : ℕ+) : ℕ) = (c.top : ℕ) := congrArg PNat.val h
    rw [hc9] at h'; norm_num at h'
  let D8 := residueGeneratorDeriv c.top ⟨8, hj8⟩
  let D9 := residueGeneratorDeriv c.top ⟨9, hj9⟩
  have hωc := SkewRibbonPeriod.toCornerMark_isLegal hω
  let f4 := (SkewRibbonPeriod.toCornerMark hookInner).modifiedGenerator hωc ⟨4, by norm_num⟩
  have hb : c.residueMap (pderiv 9 f4) ≠ 0 :=
    rowProbeLead_ne_zero c hωc (by change hookInner.period ≤ _; exact hper) ⟨4, by norm_num⟩ 9
      (by
        change (((9 : ℕ+) : ℕ) : ℤ) = (((4 : ℕ+) : ℕ) : ℤ) * hookInner.period + hookInner.width
        rw [hpd, hwid]; norm_num)
  let κ : OtherField c.top := c.residueMap (pderiv 8 f4) / c.residueMap (pderiv 9 f4)
  let δ0 : Derivation ℚ (OtherField c.top) (OtherField c.top) := D8 - κ • D9
  have hδ0 : ∀ z, δ0 z = D8 z - κ * D9 z := fun z => by simp [δ0, smul_eq_mul]
  have hlet : ∀ kn : ℕ, kn ≠ 11 → δ0 (residuePhysicalLetters c kn) =
      (if kn = 8 then 1 else 0) - κ * (if kn = 9 then 1 else 0) := by
    intro kn hk
    rcases Nat.eq_zero_or_pos kn with rfl | hpos
    · have z0 : residuePhysicalLetters c 0 = 1 := residuePhysicalLetters_zero c
      rw [z0, hδ0, Derivation.map_one_eq_zero, Derivation.map_one_eq_zero]
      simp
    · let kp : ℕ+ := ⟨kn, hpos⟩
      have hkt : kp ≠ c.top := fun h => hk (by
        have h' : (kp : ℕ) = (c.top : ℕ) := congrArg PNat.val h
        rw [hc9] at h'; exact h')
      have g8 : D8 (residuePhysicalLetters c kn) = if kp = 8 then 1 else 0 :=
        gen_deriv_letters c 8 hj8 kp hkt
      have g9 : D9 (residuePhysicalLetters c kn) = if kp = 9 then 1 else 0 :=
        gen_deriv_letters c 9 hj9 kp hkt
      have e8 : kp = 8 ↔ kn = 8 := by rw [← PNat.coe_inj]; simp [kp]
      have e9 : kp = 9 ↔ kn = 9 := by rw [← PNat.coe_inj]; simp [kp]
      rw [hδ0, g8, g9]
      simp only [e8, e9]
  have hvars : ∀ f : CornerGluing.Lambda, ∀ n : ℕ, polynomialSpan f ≤ n → ∀ k : ℕ+, n < k →
      pderiv k f = 0 := by
    intro f n hf k hk
    apply pderiv_eq_zero_of_notMem_vars
    intro hmem
    have : (k : ℕ) ≤ polynomialSpan f := Finset.le_sup hmem
    omega
  have hder : ∀ f : CornerGluing.Lambda, polynomialSpan f ≤ 10 →
      δ0 (c.residueMap f) = c.residueMap (pderiv 8 f) - κ * c.residueMap (pderiv 9 f) := by
    intro f hf
    have ht : pderiv c.top f = 0 := hvars f 10 hf c.top (by
      have : (c.top : ℕ) = 11 := hc9
      omega)
    rw [hδ0, gen_deriv_poly c 8 hj8 f ht, gen_deriv_poly c 9 hj9 f ht]
  have hlow : SpectatorLow c hookInner.period δ0 := by
    refine ⟨fun k hk => ?_, fun f hf => ?_⟩
    · rw [hpd] at hk
      rw [hlet k (by omega)]
      have h1 : k ≠ 8 := by omega
      have h2 : k ≠ 9 := by omega
      simp [h1, h2]
    · rw [hpd] at hf
      have hf' : polynomialSpan f ≤ 1 := by omega
      rw [hder f (by omega), hvars f 1 hf' 8 (by norm_num), hvars f 1 hf' 9 (by norm_num)]
      simp
  have hyc0 : ∀ (m : ℕ) (hm : 0 < m), m < span (thickenedCoarse (skewOf [2, 2] [])) →
      δ0 (c.residueMap ((SkewRibbonPeriod.toCornerMark hookInner).modifiedGenerator hωc
        ⟨m, hm⟩)) = 0 := by
    intro m hm hlt
    have hvm : ∀ k : ℕ+, k ∈ ((SkewRibbonPeriod.toCornerMark hookInner).modifiedGenerator hωc
        ⟨m, hm⟩).vars → (k : ℤ) ≤ (m : ℤ) * hookInner.period + hookInner.width := fun k hk =>
      hωc.modifiedGenerator_var_le ⟨m, hm⟩ k hk
    have hsp : polynomialSpan ((SkewRibbonPeriod.toCornerMark hookInner).modifiedGenerator hωc
        ⟨m, hm⟩) ≤ 10 := by
      unfold polynomialSpan
      refine Finset.sup_le fun k hk => ?_
      have := hvm k hk
      rw [hpd, hwid] at this
      omega
    rw [hder _ hsp]
    by_cases h4 : m = 4
    · subst h4
      show c.residueMap (pderiv 8 f4) - κ * c.residueMap (pderiv 9 f4) = 0
      simp only [κ]; field_simp; ring
    · have hm3 : m ≤ 3 := by omega
      have hsp' : polynomialSpan ((SkewRibbonPeriod.toCornerMark hookInner).modifiedGenerator hωc
          ⟨m, hm⟩) ≤ 7 := by
        unfold polynomialSpan
        refine Finset.sup_le fun k hk => ?_
        have := hvm k hk
        rw [hpd, hwid] at this
        omega
      rw [hvars _ 7 hsp' 8 (by norm_num), hvars _ 7 hsp' 9 (by norm_num)]
      simp
  let δ : ℕ → Derivation ℚ (OtherField c.top) (OtherField c.top) :=
    fun q => if q = 0 then δ0 else 0
  have hδz : ∀ q, q ≠ 0 → δ q = 0 := fun q hq => by simp [δ, hq]
  have hδ₀ : δ 0 = δ0 := by simp [δ]
  have hsp : ∀ q, SpectatorLow c hookInner.period (δ q) := by
    intro q
    by_cases hq : q = 0
    · subst hq; rw [hδ₀]; exact hlow
    · rw [hδz q hq]; exact ⟨fun k _ => by simp, fun f _ => by simp⟩
  have hyc : ∀ q (m : ℕ) (hm : 0 < m), m < span (thickenedCoarse (skewOf [2, 2] [])) → δ q
      (c.residueMap ((SkewRibbonPeriod.toCornerMark hookInner).modifiedGenerator
        (SkewRibbonPeriod.toCornerMark_isLegal hω) ⟨m, hm⟩)) = 0 := by
    intro q m hm hlt
    by_cases hq : q = 0
    · subst hq; rw [hδ₀]; exact hyc0 m hm hlt
    · rw [hδz q hq]; simp
  let μ : ℕ → OtherField c.top := fun n => if n = 0 then 1 else if n = 1 then κ else 0
  let v : Fin ((Paux.topVar : ℕ) + 1) → OtherField c.top := fun j => δ0 (residuePhysicalLetters c j.val)
  have hdd : span (hookInner.compose (skewOf [2, 2] [])) = 7 := hspYn
  have hxv : ∀ k : Fin (span (hookInner.compose (skewOf [2, 2] [])) + 1),
      δ0 (residuePhysicalLetters c (W.start + k.val)) =
        (if k.val = 6 then 1 else 0) - κ * (if k.val = 7 then 1 else 0) := by
    intro k
    have hk8 : k.val < 8 := by have := k.isLt; omega
    rw [hlet _ (by omega)]
    have e1 : (W.start + k.val = 8) ↔ k.val = 6 := by omega
    have e2 : (W.start + k.val = 9) ↔ k.val = 7 := by omega
    simp only [e1, e2]
  have hsum : ∀ F : Fin (span (hookInner.compose (skewOf [2, 2] [])) + 1) → OtherField c.top,
      (∑ k, F k * ((if k.val = 6 then 1 else 0) - κ * (if k.val = 7 then 1 else 0))) =
        F ⟨6, by omega⟩ - κ * F ⟨7, by omega⟩ := by
    intro F
    have h6 : (∑ k, F k * (if k.val = 6 then (1 : OtherField c.top) else 0)) = F ⟨6, by omega⟩ := by
      rw [Finset.sum_eq_single (⟨6, by omega⟩ : Fin (span (hookInner.compose (skewOf [2, 2] [])) + 1))]
      · simp
      · intro b _ hb
        have : b.val ≠ 6 := fun h => hb (Fin.ext h)
        simp [this]
      · simp
    have h7 : (∑ k, F k * (if k.val = 7 then (1 : OtherField c.top) else 0)) = F ⟨7, by omega⟩ := by
      rw [Finset.sum_eq_single (⟨7, by omega⟩ : Fin (span (hookInner.compose (skewOf [2, 2] [])) + 1))]
      · simp
      · intro b _ hb
        have : b.val ≠ 7 := fun h => hb (Fin.ext h)
        simp [this]
      · simp
    have : ∀ k : Fin (span (hookInner.compose (skewOf [2, 2] [])) + 1),
        F k * ((if k.val = 6 then (1 : OtherField c.top) else 0) - κ * (if k.val = 7 then 1 else 0)) =
          F k * (if k.val = 6 then 1 else 0) - κ * (F k * (if k.val = 7 then 1 else 0)) := fun k => by
      ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h6, h7]
  have key := regular_high_stencil_all_marks_der c hω hp2 square_conn Paux Paux Pr uaux ur hPaux hPr'
    (d := span (hookInner.compose (skewOf [2, 2] []))) (lo := 0) (driver := 6) (cut := 2) (w := 1)
    rfl R S W W hWr hWc hWr hWc hWs rows₂ cols₂ hr₂ hc₂ B₂ hAB₂' hBA₂' hd₂
    (M₁ := span (thickenedCoarse (skewOf [2, 2] [])))  hmA
    (by rw [hspA5, hpn, hdtop]; norm_num) (by rw [hspYn, hspA5, hpn]; norm_num) le_rfl
    (profile_cols_zero_absent Paux _ hcA) hcolA hrowA
    (physicalCapGauge (residuePhysicalRawMatrix c ((Paux.topVar : ℕ) + 1)) rowsA colsA W.inverse h0A)
    rfl δ hper hsp hyc μ (by simp [μ]) hnorm hnorm₄ (by omega) (by norm_num) (by norm_num)
    (by omega) v (fun j hj => by
      show δ0 (residuePhysicalLetters c j.val) = 0
      have hj8' : j.val < 8 := by omega
      rw [hlet _ (by omega)]
      have h1 : j.val ≠ 8 := by omega
      have h2 : j.val ≠ 9 := by omega
      simp [h1, h2])
  have concl := key rfl
    (fun q hq _ j _ => by
      show δ q (residuePhysicalLetters c j.val) = 0
      rw [hδz q hq.ne']; simp)
    (fun j hj => by
      show δ 0 (residuePhysicalLetters c j.val) = 0
      rw [hδ₀, hlet _ (by omega)]
      have h1 : j.val ≠ 8 := by omega
      have h2 : j.val ≠ 9 := by omega
      simp [h1, h2])
    (fun i hi => by
      rw [hpn] at hi
      have hlt : i.val < 8 := by have := i.isLt; omega
      show (∑ k, Shields.toeplitzLower μ _ i k * δ0 (residuePhysicalLetters c (W.start + k.val))) = 0
      simp_rw [hxv]
      rw [hsum (fun k => Shields.toeplitzLower μ _ i k)]
      rcases (by omega : i.val = 7 ∨ i.val ≤ 5) with h | h
      · simp [Shields.toeplitzLower_apply, μ, h]
      · have h6 : ¬ (6 ≤ i.val) := by omega
        have h7 : ¬ (7 ≤ i.val) := by omega
        simp [Shields.toeplitzLower_apply, h6, h7])
    (fun i hi => by
      rw [hpn] at hi
      show δ0 (residuePhysicalLetters c (W.start + i.val)) = _
      rw [hxv i]
      have h7 : i.val ≠ 7 := by omega
      simp [h7])
    (fun q hq _ i _ => by
      simp [hδz q hq.ne', Matrix.mulVec, dotProduct])
    (fun q hq hdiv i _ => by
      have hq2 : hookInner.period.toNat ≤ q := Nat.le_of_dvd hq hdiv
      have hlt : i.val < 8 := by have := i.isLt; omega
      have hne : i.val ≠ 6 + q := by omega
      simp [hδz q hq.ne', hne])
  trivial

end Witness

end SkewRestorationBash
