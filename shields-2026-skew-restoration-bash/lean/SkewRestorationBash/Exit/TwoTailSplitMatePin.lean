/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpMateZeroPin
import SkewRestorationBash.Exit.TwoTailSplitHeadRead

/-!
# The mate at a pin whose end block is occupied at a shared prime, width `B`

`tts_mate_zero_pin_flags` at the width of the end blocks.  The two mate heads at the pin are read
at the root of the common monic by `tts_split_head_read`; their residues add to the doubled
source tensor, so both are occupied with the corner `-1`, their connected boards have the rows of
the caps of their readings, and the window flags of the forward reading below `B + 1` are read
off the two caps.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction SkewCofactorIndependence
open SkewCoframeRigidity.Coframe (CohField topQuotientOf rowSet)
open SkewAreaInduction (connectedBetaProfile)

section MateSplitPin

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "inc" => positiveRawEmbedding
local notation "incl" => algebraMap Low PhysicalCoframeField

/-- **The window flags of the mate at a pin, below the width of the end blocks.** -/
theorem tts_split_mate_pin_flags {N M p : ℕ} (rdH : Bool → NoTailRead N)
    (hN : M * p ≤ N + 1) (hw : 0 < w) (hp : w < p)
    {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (cH : ∀ σ, TtsPinCuts (rdH σ).diagram p w j)
    (capH : ∀ σ, OneTailActualCap (rdH σ).diagram w)
    (α : Low)
    {Z : Diagram} (hZ : IsConnectedSkew Z) (hZw : SkewGluing.span Z = w)
    (hmZ : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile Z).2)
    (hpiZ : ∀ k ≤ w, incl (PowerSeries.coeff k
        ((liveCapGaugeResidue α (capH false).lowerInverse (capH false).no_zero :
            (PowerSeries Low)ˣ) * (liveCapGaugeResidue α (capH true).lowerInverse
            (capH true).no_zero : (PowerSeries Low)ˣ) : PowerSeries Low)) =
      (cellPhysicalCoframe Z * cellPhysicalCoframe (rotate Z)).coeff k)
    (hrankf : (capH false).cols.card = (cellProfile Z).1 + 1)
    (hrankt : (capH true).cols.card = (cellProfile Z).1 + 1)
    (Sf St : Matrix Seat Seat PhysicalCoframeField) (ρ : PowerSeries Low)
    (hSmaps : (Sf + St).map inc =
      oneTailBand (rdH false) p w j + oneTailBand (rdH true) p w j)
    (hρ0 : PowerSeries.constantCoeff ρ = 1)
    (hρk : ∀ k ≤ w, incl (PowerSeries.coeff k ρ) =
      (cellPhysicalCoframe Z * cellPhysicalCoframe (rotate Z)).coeff k)
    (hres : HasClearedLiveMatrix (markedCapRawEval w) α (Sf + St)
      (-(2 • coframeTensor w (1 : PowerSeries Low) ρ))) :
    ∀ x : Seat,
      (strideWindow (tts_band_bound hN hp hjM) x ∈ Set.range
          (wholeProperRows (cellProfile (rdH false).diagram).2 (rdH false).top) ↔
        x ∈ (capH false).rows) ∧
      (strideWindow (tts_band_bound hN hp hjM) x ∈ Set.range
          (wholeProperCols (cellProfile (rdH false).diagram).2 (rdH false).top) ↔
        x.rev ∈ (capH true).rows) := by
  classical
  have he := marked_cap_raw_eval_injective hw
  have hgf0 := tts_cap_gauge_one (capH false) α
  have hgt0 := tts_cap_gauge_one (capH true) α
  obtain ⟨Pf, Vf, hPf, hVf, dVf⟩ := tts_split_head_read (rdH false) hN hw hp hj hjM (cH false)
    (capH false) α (tts_band_bound hN hp hjM)
  obtain ⟨Pt, Vt, hPt, hVt, dVt⟩ := tts_split_head_read (rdH true) hN hw hp hj hjM (cH true)
    (capH true) α (tts_band_bound hN hp hjM)
  have hPsum : Pf + Pt = Sf + St := by
    apply Matrix.map_injective (f := inc) positiveRawEmbedding.injective
    change (Pf + Pt).map inc = (Sf + St).map inc
    rw [Matrix.map_add _ (fun a b => map_add _ a b), hPf, hPt, hSmaps]
  have hres' : HasClearedLiveMatrix (markedCapRawEval w) α (Pf + Pt)
      (-(2 • coframeTensor w (1 : PowerSeries Low) ρ)) := hPsum ▸ hres
  have hVsum : Vf + Vt = -(2 • coframeTensor w (1 : PowerSeries Low) ρ) :=
    cleared_live_matrix_unique (markedCapRawEval w) he α
      (cleared_live_matrix_add (markedCapRawEval w) α hVf hVt) hres'
  have hT00 : coframeTensor w (1 : PowerSeries Low) ρ 0 (Fin.last w) = 1 := by
    simp [coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow,
      PowerSeries.coeff_one, hρ0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have e2 : ((2 • coframeTensor w (1 : PowerSeries Low) ρ) 0 (Fin.last w) : Low) = 2 := by
    rw [Matrix.smul_apply, hT00]; simp
  have hcorner : Vf 0 (Fin.last w) + Vt 0 (Fin.last w) = -2 := by
    have := congrArg (fun A : Matrix Seat Seat Low => A 0 (Fin.last w)) hVsum
    simpa only [Matrix.add_apply, Matrix.neg_apply, e2] using this
  have hvf : Vf 0 (Fin.last w) = 0 ∨ Vf 0 (Fin.last w) = -1 :=
    dVf.imp (fun h => by rw [h.1]; rfl) (fun h => h.1)
  have hvt : Vt 0 (Fin.last w) = 0 ∨ Vt 0 (Fin.last w) = -1 :=
    dVt.imp (fun h => by rw [h.1]; rfl) (fun h => h.1)
  have hocc : Vf 0 (Fin.last w) = -1 ∧ Vt 0 (Fin.last w) = -1 := by
    rcases hvf with a | a <;> rcases hvt with b | b
    · exfalso; rw [a, b] at hcorner
      exact absurd (by linear_combination hcorner : (2 : Low) = 0) (by norm_num)
    · exfalso; rw [a, b] at hcorner
      exact absurd (by linear_combination hcorner : (1 : Low) = 0) one_ne_zero
    · exfalso; rw [a, b] at hcorner
      exact absurd (by linear_combination hcorner : (1 : Low) = 0) one_ne_zero
    · exact ⟨a, b⟩
  obtain ⟨-, -, rf, Ef, hEf, ⟨Pole_f⟩, hmf, htf⟩ := dVf.resolve_left (fun h => by
    have := hocc.1; rw [h.1] at this
    exact absurd (by simpa using this : (0 : Low) = -1) (by norm_num))
  obtain ⟨-, -, rt, Et, hEt, ⟨Pole_t⟩, hmt, htt⟩ := dVt.resolve_left (fun h => by
    have := hocc.2; rw [h.1] at this
    exact absurd (by simpa using this : (0 : Low) = -1) (by norm_num))
  have hsplit := tts_zero_pin_split hw hgf0 hgt0 Pole_f Pole_t ρ hρ0 hres'
  have hprodE := tts_head_product_identity hw Pole_f.connected Pole_f.normalized Pole_f.width
    (hmf Pole_f.normalized Pole_f.connected) hZ hZw hmZ
  have hprod : PowerSeries.trunc (w + 1) (Pole_f.right * Pole_f.left) =
      PowerSeries.trunc (w + 1) (((liveCapGaugeResidue α (capH false).lowerInverse
        (capH false).no_zero : (PowerSeries Low)ˣ) : PowerSeries Low) *
        ((liveCapGaugeResidue α (capH true).lowerInverse (capH true).no_zero :
          (PowerSeries Low)ˣ) : PowerSeries Low)) := by
    apply Polynomial.ext
    intro k
    by_cases hk : k < w + 1
    · simp only [PowerSeries.coeff_trunc, ite_eq_left hk]
      apply (algebraMap Low PhysicalCoframeField).injective
      rw [tts_incl_coeff_mul Pole_f (Nat.lt_succ_iff.mp hk), hprodE k (Nat.lt_succ_iff.mp hk),
        hpiZ k (Nat.lt_succ_iff.mp hk)]
    · simp [PowerSeries.coeff_trunc, hk]
  have hρeq : PowerSeries.trunc (w + 1) ρ =
      PowerSeries.trunc (w + 1) (((liveCapGaugeResidue α (capH false).lowerInverse
        (capH false).no_zero : (PowerSeries Low)ˣ) : PowerSeries Low) *
        ((liveCapGaugeResidue α (capH true).lowerInverse (capH true).no_zero :
          (PowerSeries Low)ˣ) : PowerSeries Low)) := by
    apply Polynomial.ext
    intro k
    by_cases hk : k < w + 1
    · simp only [PowerSeries.coeff_trunc, ite_eq_left hk]
      apply (algebraMap Low PhysicalCoframeField).injective
      rw [hρk k (Nat.lt_succ_iff.mp hk), hpiZ k (Nat.lt_succ_iff.mp hk)]
    · simp [PowerSeries.coeff_trunc, hk]
  have hbranch := hsplit.imp (fun h => h.1) (fun h => h.1.trans hρeq)
  obtain ⟨hcf, hct⟩ := tts_zero_head_coframes (capH false) (capH true) α Pole_f hprod hbranch
  have hmon : noTailPanelMonic (connectedBetaProfile Ef Pole_f.normalized Pole_f.connected) =
      noTailPanelMonic (cellProfile Z).2 :=
    (hmf Pole_f.normalized Pole_f.connected).trans hmZ
  have hr : rf = (cellProfile Z).1 :=
    ordinary_rank_eq_of_same_connected_monic _ _ completeIntoCohField
      ordinary_native_complete_eval_injective hmon
  have hrowsf := tts_zero_head_rows (capH false) α Pole_f.connected Pole_f.width hcf
    (by rw [hrankf, hr])
  have hrowst := tts_zero_head_rows (capH true) α Pole_f.connected.rotation
    ((SkewCoframeRigidity.Coframe.span_rotation Ef).trans Pole_f.width) hct
    (by rw [hrankt, hr])
  have key : ∀ (A : Finset Seat) (S : Finset ℕ), A.map Fin.valEmbedding = S →
      ∀ x : Seat, x ∈ A ↔ x.val ∈ S := fun A S h x => by subst h; exact (Finset.mem_map' _).symm
  have hnE := SkewCofactorIndependence.BetaDiagram.rotation_col_last Ef Pole_f.normalized
  intro x
  constructor
  · rw [(hEf x).1, SkewCoframeRigidity.Coframe.mem_range_row Ef Pole_f.normalized,
      key _ _ hrowsf x, Finset.mem_insert, Pole_f.width]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact Or.inl (by exact_mod_cast h)
      · have h' : x.val = i := by exact_mod_cast h
        exact Or.inr (h' ▸ hi)
    · rintro (h | h)
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr ⟨x.val, h, rfl⟩
  · rw [(hEf x).2, tts_range_col_rotation_row Ef Pole_f.normalized,
      SkewCoframeRigidity.Coframe.mem_range_row Ef.rotation hnE, key _ _ hrowst x.rev,
      Finset.mem_insert, SkewCoframeRigidity.Coframe.span_rotation, Pole_f.width]
    have hx := x.isLt
    simp only [Fin.val_rev]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact Or.inl (by omega)
      · exact Or.inr (by rw [show w + 1 - (x.val + 1) = i by omega]; exact hi)
    · rintro (h | h)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨w + 1 - (x.val + 1), h, by omega⟩

end MateSplitPin

end SkewRestorationBash
