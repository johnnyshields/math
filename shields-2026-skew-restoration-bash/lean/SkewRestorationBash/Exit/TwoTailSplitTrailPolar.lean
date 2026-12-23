/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpZeroSplit
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpSourceRho

/-!
# Two windows of a pair of readings with the same two-sided residue

Let a reference pair of readings (the source) and a second pair (the mate) each carry, at two
window positions, a connected pole at one root `α`, each pole read against its own reading's cap
gauge.  If the reference windows of each reading are the same at the two positions, if the two
reference residues are equal across the readings, and if the sums of the two readings agree at
each position, then at each position the doubled residue is polarized
(`normalized_tensor_pair_eq_two` with the reference as the native tensor), so both mate poles
of a reading have the reference output and input through degree `w` at both positions.  The
connected board of a pole is determined by its output (the connected coframe atlas), so the mate
board of each reading is the same at the two positions.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe
open SkewAreaInduction (PhysicalCoframeField physicalCoframe physicalCoframe_map)

section TrailPolar

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "PS" => PowerSeries Low

/-- The product of the output and the input of a connected pole is the product of its coframes. -/
theorem tts_output_mul_input {r : ℕ} {D : BetaDiagram (r + 1)} {g : PSˣ} {α : Low}
    {A : Matrix Seat Seat PhysicalCoframeField} (P : ConnectedMarkedPole (w := w) D g α A) :
    P.output (w := w) * P.input (w := w) = P.right * P.left := by
  have h : (↑g⁻¹ : PS) * (g : PS) = 1 := Units.inv_mul g
  calc P.output (w := w) * P.input (w := w)
      = ((↑g⁻¹ : PS) * (g : PS)) * (P.right * P.left) := by
        simp only [ConnectedMarkedPole.output, ConnectedMarkedPole.input]; ring
    _ = _ := by rw [h, one_mul]

/-- A connected pole is determined by its output through degree `w`. -/
theorem tts_pole_atlas_of_output {r s : ℕ} {D : BetaDiagram (r + 1)} {E : BetaDiagram (s + 1)}
    {g : PSˣ} {α : Low} {A N : Matrix Seat Seat PhysicalCoframeField}
    (P : ConnectedMarkedPole (w := w) D g α A) (Q : ConnectedMarkedPole (w := w) E g α N)
    (h : PowerSeries.trunc (w + 1) (P.output (w := w)) =
      PowerSeries.trunc (w + 1) (Q.output (w := w))) :
    r = s ∧ HEq D E := by
  have hR : PowerSeries.trunc (w + 1) P.right = PowerSeries.trunc (w + 1) Q.right :=
    trunc_eq_of_trunc_mul_eq_of_isUnit (w + 1) ⟨g⁻¹, rfl⟩ rfl h
  apply SkewCoframeRigidity.Coframe.eq_of_coframe_eq P.normalized Q.normalized P.connected
    Q.connected (P.width.trans Q.width.symm)
  apply Polynomial.ext
  intro k
  by_cases hk : k < w + 1
  · let i : Seat := ⟨k, hk⟩
    have ht := congrArg (fun p : Polynomial Low => p.coeff i.val) hR
    simp only [PowerSeries.coeff_trunc, ite_eq_left i.isLt] at ht
    change (coframe D).coeff i.val = (coframe E).coeff i.val
    rw [← physicalCoframe_map D, ← physicalCoframe_map E,
      Polynomial.coeff_map, Polynomial.coeff_map, ← P.right_coeff i, ← Q.right_coeff i, ht]
  · have hz {m : ℕ} (V : BetaDiagram (m + 1)) (hV : V.Connected) (hVw : span V = w) :
        (coframe V).coeff k = 0 := by
      by_contra hn
      have hm := (coframe_coeff_ne_zero_iff hV (show 0 < k by omega)).mp hn
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      have hl := colPos_lt_span V i
      omega
    rw [hz D P.connected P.width, hz E Q.connected Q.width]

/-- **Two positions of two readings.**  The notation: `S` is the reference pair and `H` the
second pair, each reading `σ` at the two positions `o`. -/
theorem tts_trail_polarization (hw : 0 < w) {α : Low}
    {gS gH : Bool → PSˣ} (hgS : ∀ σ, PowerSeries.constantCoeff (gS σ : PS) = 1)
    (hgH : ∀ σ, PowerSeries.constantCoeff (gH σ : PS) = 1)
    {rS rH : Bool → Bool → ℕ}
    {ES : ∀ σ o, BetaDiagram (rS σ o + 1)} {EH : ∀ σ o, BetaDiagram (rH σ o + 1)}
    {AS AH : Bool → Bool → Matrix Seat Seat PhysicalCoframeField}
    (PS' : ∀ σ o, ConnectedMarkedPole (w := w) (ES σ o) (gS σ) α (AS σ o))
    (PH : ∀ σ o, ConnectedMarkedPole (w := w) (EH σ o) (gH σ) α (AH σ o))
    (hsum : ∀ o, AH false o + AH true o = AS false o + AS true o)
    (hsrc : ∀ σ, AS σ false = AS σ true)
    (hT : (PS' false false).tensor = (PS' true false).tensor)
    (hprod : ∀ σ o, PowerSeries.trunc (w + 1) ((PH σ o).right * (PH σ o).left) =
      PowerSeries.trunc (w + 1) ((PS' false false).right * (PS' false false).left)) :
    ∀ σ, rH σ false = rH σ true ∧ HEq (EH σ false) (EH σ true) := by
  have he := marked_cap_raw_eval_injective hw
  have hres : ∀ σ o, HasClearedLiveMatrix (markedCapRawEval w) α (AS σ o)
      (-(PS' σ o).tensor) := fun σ o => (PS' σ o).residue
  have hresH : ∀ σ o, HasClearedLiveMatrix (markedCapRawEval w) α (AH σ o)
      (-(PH σ o).tensor) := fun σ o => (PH σ o).residue
  have hTS : ∀ σ, (PS' σ false).tensor = (PS' σ true).tensor := fun σ => by
    have h2 : HasClearedLiveMatrix (markedCapRawEval w) α (AS σ false)
        (-(PS' σ true).tensor) := by
      rw [hsrc σ]; exact hres σ true
    exact neg_injective (cleared_live_matrix_unique (markedCapRawEval w) he α (hres σ false) h2)
  have hTref : ∀ σ o, (PS' σ o).tensor = (PS' false false).tensor := by
    intro σ o
    cases σ <;> cases o
    · rfl
    · exact (hTS false).symm
    · exact hT.symm
    · exact (hTS true).symm.trans hT.symm
  have hHsum : ∀ o, (PH false o).tensor + (PH true o).tensor =
      2 • (PS' false false).tensor := by
    intro o
    have h1 := cleared_live_matrix_add (markedCapRawEval w) α (hresH false o) (hresH true o)
    have h2 := cleared_live_matrix_add (markedCapRawEval w) α (hres false o) (hres true o)
    rw [← hsum o] at h2
    have h3 := cleared_live_matrix_unique (markedCapRawEval w) he α h1 h2
    rw [hTref false o, hTref true o, ← neg_add] at h3
    rw [two_smul]
    apply neg_injective
    rw [h3, neg_add]
  have hconst : ∀ {r : ℕ} {D : BetaDiagram (r + 1)} {g : PSˣ} {A : Matrix Seat Seat
      PhysicalCoframeField} (P : ConnectedMarkedPole (w := w) D g α A),
      PowerSeries.constantCoeff (g : PS) = 1 →
      PowerSeries.constantCoeff (P.output (w := w)) = 1 ∧
        PowerSeries.constantCoeff (P.input (w := w)) = 1 := by
    intro r D g A P hg
    refine ⟨?_, ?_⟩
    · have h := tts_column_unit P hg
      simpa only [coframeColumn, Fin.val_zero,
        PowerSeries.coeff_zero_eq_constantCoeff_apply] using h
    · have h := tts_row_unit P hg
      simpa only [coframeRow, Fin.rev_last, coframeColumn, Fin.val_zero,
        PowerSeries.coeff_zero_eq_constantCoeff_apply] using h
  have hout : ∀ o, PowerSeries.trunc (w + 1) ((PH false o).output (w := w)) =
        PowerSeries.trunc (w + 1) ((PS' false false).output (w := w)) ∧
      PowerSeries.trunc (w + 1) ((PH true o).output (w := w)) =
        PowerSeries.trunc (w + 1) ((PS' false false).output (w := w)) := by
    intro o
    have h := trunc_factors_of_normalized_coframe_pair_eq_two (R := Low) w
      (a₁ := (PH false o).output (w := w)) (a₂ := (PH true o).output (w := w))
      (b₁ := (PH false o).input (w := w)) (b₂ := (PH true o).input (w := w))
      (u := (PS' false false).output (w := w)) (v := (PS' false false).input (w := w))
      (hconst _ (hgH false)).1 (hconst _ (hgH true)).1 (hconst _ (hgH false)).2
      (hconst _ (hgH true)).2 (hconst _ (hgS false)).1 (hconst _ (hgS false)).2
      (by norm_num) (hHsum o)
      (by rw [tts_output_mul_input, tts_output_mul_input]; exact hprod false o)
      (by rw [tts_output_mul_input, tts_output_mul_input]; exact hprod true o)
    exact ⟨h.1.1, h.2.1⟩
  intro σ
  have h0 := hout false
  have h1 := hout true
  cases σ
  · exact tts_pole_atlas_of_output (PH false false) (PH false true)
      (h0.1.trans h1.1.symm)
  · exact tts_pole_atlas_of_output (PH true false) (PH true true)
      (h0.2.trans h1.2.symm)

end TrailPolar

end SkewRestorationBash
