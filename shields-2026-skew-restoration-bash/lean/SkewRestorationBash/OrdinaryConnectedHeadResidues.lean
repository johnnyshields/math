/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.LiveCapAssembly
import SkewCoframeRigidity.Coframe.Coprime

/-!
# Literal connected heads from an original pole comparison

In `rs:terminal-high-blocks` an actual connected full-width occurrence
carries the physical lower-field right and left coframes. A doubled pole
observation recovers one entire side in both readings, which is enough for
literal return by the connected coframe atlas. No intrinsic product for
an individual mate occurrence is assumed in this return.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe
open SkewAreaInduction (PhysicalCoframeField physicalCoframe physicalCoframe_map
  physicalCoframe_coeff_zero physicalEmbed)

variable {w : ℕ}

local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "PS" => PowerSeries Low
local notation "Kphys" => PhysicalCoframeField
local notation "Mat" K => Matrix Seat Seat K
local notation "lowerMap" => (algebraMap Low Kphys)

/-- A connected full-width occurrence and its literal regular lower-field
coframes. The recorded residue is that of the entire actual normalized head. -/
structure ConnectedMarkedPole {w r : ℕ} (D : BetaDiagram (r + 1))
    (g : (PowerSeries (markedCapLowerField w))ˣ) (α : markedCapLowerField w)
    (A : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) where
  /-- The occurrence consists of a single connected board. -/
  connected : D.Connected
  /-- The initial physical column is zero. -/
  normalized : D.col (Fin.last r) = 0
  /-- The occurrence spans the full marked width. -/
  width : span D = w
  /-- The regular right coframe, before the own cap gauge is removed. -/
  right : PowerSeries (markedCapLowerField w)
  /-- The regular left coframe as a series before coordinate reversal. -/
  left : PowerSeries (markedCapLowerField w)
  /-- The right series is the actual physical connected coframe. -/
  right_coeff : ∀ i : Fin (w + 1), algebraMap (markedCapLowerField w) PhysicalCoframeField
    (PowerSeries.coeff i.val right) = (physicalCoframe D).coeff i.val
  /-- The left series is the actual physical coframe in the turned reading. -/
  left_coeff : ∀ i : Fin (w + 1), algebraMap (markedCapLowerField w) PhysicalCoframeField
    (PowerSeries.coeff i.val left) = (physicalCoframe D.rotation).coeff i.val
  /-- Specializing the actual cleared full inverse gives its entire tensor. -/
  residue : HasClearedLiveMatrix (markedCapRawEval w) α A
    (-coframeTensor w ((↑g⁻¹ : PowerSeries (markedCapLowerField w)) * right)
      (left * (g : PowerSeries (markedCapLowerField w))))

namespace ConnectedMarkedPole

variable {r s : ℕ} {D : BetaDiagram (r + 1)} {E : BetaDiagram (s + 1)}

/-- The entire normalized column series of the actual residue. -/
noncomputable def output {g : (PowerSeries (markedCapLowerField w))ˣ}
    {α : markedCapLowerField w} {A : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    (P : ConnectedMarkedPole (w := w) D g α A) : PS :=
  (↑g⁻¹ : PS) * P.right

/-- The unreversed normalized row series of the actual residue. -/
noncomputable def input {g : (PowerSeries (markedCapLowerField w))ˣ}
    {α : markedCapLowerField w} {A : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    (P : ConnectedMarkedPole (w := w) D g α A) : PS :=
  P.left * (g : PS)

/-- The actual residue tensor with its common negative sign omitted. -/
noncomputable def tensor {g : (PowerSeries (markedCapLowerField w))ˣ}
    {α : markedCapLowerField w} {A : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    (P : ConnectedMarkedPole (w := w) D g α A) : Mat Low :=
  coframeTensor w (P.output (w := w)) (P.input (w := w))

private theorem coframe_atlas_of_retained_coeffs
    (hD : D.Connected) (hE : E.Connected) (hDn : D.col (Fin.last r) = 0)
    (hEn : E.col (Fin.last s) = 0) (hDw : span D = w) (hEw : span E = w)
    (a b : PS)
    (ha : ∀ i : Seat, lowerMap (PowerSeries.coeff i.val a) = (physicalCoframe D).coeff i.val)
    (hb : ∀ i : Seat, lowerMap (PowerSeries.coeff i.val b) = (physicalCoframe E).coeff i.val)
    (h : PowerSeries.trunc (w + 1) a = PowerSeries.trunc (w + 1) b) : r = s ∧ HEq D E := by
  apply eq_of_coframe_eq hDn hEn hD hE (hDw.trans hEw.symm)
  apply Polynomial.ext
  intro k
  by_cases hk : k < w + 1
  · let i : Seat := ⟨k, hk⟩
    have ht := congrArg (fun p : Polynomial Low => p.coeff i.val) h
    simp only [PowerSeries.coeff_trunc, ite_eq_left i.isLt] at ht
    change (coframe D).coeff i.val = (coframe E).coeff i.val
    rw [← physicalCoframe_map D, ← physicalCoframe_map E,
      Polynomial.coeff_map, Polynomial.coeff_map, ← ha i, ← hb i, ht]
  · have hz {m : ℕ} (V : BetaDiagram (m + 1)) (hV : V.Connected) (hVw : span V = w) :
        (coframe V).coeff k = 0 := by
      by_contra hn
      have hm := (coframe_coeff_ne_zero_iff hV (show 0 < k by omega)).mp hn
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      have hl := colPos_lt_span V i
      omega
    rw [hz D hD hDw, hz E hE hEw]

private theorem trunc_of_column_eq {a b : PS} (h : coframeColumn w a = coframeColumn w b) :
    PowerSeries.trunc (w + 1) a = PowerSeries.trunc (w + 1) b := by
  apply Polynomial.ext
  intro i
  by_cases hi : i < w + 1
  · exact (by simpa only [PowerSeries.coeff_trunc, ite_eq_left hi, coframeColumn]
      using congrFun h (⟨i, hi⟩ : Seat))
  · simp only [PowerSeries.coeff_trunc, ite_eq_right hi]

private theorem trunc_of_row_eq {a b : PS} (h : coframeRow w a = coframeRow w b) :
    PowerSeries.trunc (w + 1) a = PowerSeries.trunc (w + 1) b := by
  apply trunc_of_column_eq
  funext i
  simpa only [coframeRow, Fin.rev_rev] using congrFun h i.rev

private theorem column_unit {g : (PowerSeries (markedCapLowerField w))ˣ}
    {α : markedCapLowerField w} {A : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    (P : ConnectedMarkedPole (w := w) D g α A)
    (hg : PowerSeries.constantCoeff (g : PS) = 1) :
    coframeColumn (R := Low) w (P.output (w := w)) 0 = 1 := by
  have hr : PowerSeries.constantCoeff P.right = 1 := by
    apply (algebraMap (markedCapLowerField w) PhysicalCoframeField).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using P.right_coeff (0 : Seat)
  have hi : PowerSeries.constantCoeff (↑g⁻¹ : PS) = 1 := by
    simpa only [map_mul, hg, mul_one, map_one] using
      congrArg (fun p : PS => PowerSeries.constantCoeff p) (Units.inv_mul g)
  simp only [coframeColumn, Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    output, map_mul, hi, hr, mul_one]

private theorem row_unit {g : (PowerSeries (markedCapLowerField w))ˣ}
    {α : markedCapLowerField w} {A : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    (P : ConnectedMarkedPole (w := w) D g α A)
    (hg : PowerSeries.constantCoeff (g : PS) = 1) :
    coframeRow (R := Low) w (P.input (w := w)) (Fin.last w) = 1 := by
  have hl : PowerSeries.constantCoeff P.left = 1 := by
    apply (algebraMap (markedCapLowerField w) PhysicalCoframeField).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using P.left_coeff (0 : Seat)
  simp only [coframeRow, Fin.rev_last, coframeColumn, Fin.val_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, input, map_mul, hg, hl, mul_one]

private theorem atlas_of_output {g : (PowerSeries (markedCapLowerField w))ˣ}
    {α : markedCapLowerField w} {A N : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    (P : ConnectedMarkedPole (w := w) D g α A) (Q : ConnectedMarkedPole (w := w) E g α N)
    (h : coframeColumn (R := Low) w (P.output (w := w)) =
      coframeColumn (R := Low) w (Q.output (w := w))) :
    r = s ∧ HEq D E := by
  have hT := trunc_of_column_eq h
  have hR : PowerSeries.trunc (w + 1) P.right = PowerSeries.trunc (w + 1) Q.right :=
    trunc_eq_of_trunc_mul_eq_of_isUnit (w + 1) ⟨g⁻¹, rfl⟩ rfl hT
  exact coframe_atlas_of_retained_coeffs P.connected Q.connected P.normalized Q.normalized
    P.width Q.width P.right Q.right P.right_coeff Q.right_coeff hR

private theorem atlas_of_input {g : (PowerSeries (markedCapLowerField w))ˣ}
    {α : markedCapLowerField w} {A N : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    (P : ConnectedMarkedPole (w := w) D g α A) (Q : ConnectedMarkedPole (w := w) E g α N)
    (h : coframeRow (R := Low) w (P.input (w := w)) =
      coframeRow (R := Low) w (Q.input (w := w))) :
    r = s ∧ HEq D E := by
  have hT := trunc_of_row_eq h
  change PowerSeries.trunc (w + 1) (P.left * (g : PS)) =
    PowerSeries.trunc (w + 1) (Q.left * (g : PS)) at hT
  rw [mul_comm P.left, mul_comm Q.left] at hT
  have hL : PowerSeries.trunc (w + 1) P.left = PowerSeries.trunc (w + 1) Q.left :=
    trunc_eq_of_trunc_mul_eq_of_isUnit (w + 1) ⟨g, rfl⟩ rfl hT
  obtain ⟨hrs, hrot⟩ := coframe_atlas_of_retained_coeffs P.connected.rotation
    Q.connected.rotation (D.rotation_col_last P.normalized) (E.rotation_col_last Q.normalized)
    ((span_rotation D).trans P.width) ((span_rotation E).trans Q.width)
    P.left Q.left P.left_coeff Q.left_coeff hL
  refine ⟨hrs, ?_⟩
  subst s
  have ht : D.rotation = E.rotation := eq_of_heq hrot
  have hh := congrArg (fun B : BetaDiagram (r + 1) => B.rotation) ht
  exact heq_of_eq (by simpa only [BetaDiagram.rotation_rotation] using hh)

end ConnectedMarkedPole

/-- A single actual occurrence at an assigned pole is the literal native
connected board. The opposite actual and native heads are regular at this
pole; no flags on either opposite head are asserted by this comparison. -/
theorem ordinary_connected_head_of_single_residue {r s : ℕ}
    {D : BetaDiagram (r + 1)} {E : BetaDiagram (s + 1)} {α : Low}
    {g : PSˣ} (hg : PowerSeries.constantCoeff (g : PS) = 1)
    {A Aopp N Nopp : Mat Kphys} (P : ConnectedMarkedPole (w := w) D g α A)
    (Q : ConnectedMarkedPole (w := w) E g α N)
    (hAopp : HasClearedLiveMatrix (markedCapRawEval w) α Aopp 0)
    (hNopp : HasClearedLiveMatrix (markedCapRawEval w) α Nopp 0)
    (hPair : A + Aopp = N + Nopp) (hw : 0 < w) : r = s ∧ HEq D E := by
  have hA := cleared_live_matrix_add (markedCapRawEval w) α P.residue hAopp
  have hN := cleared_live_matrix_add (markedCapRawEval w) α Q.residue hNopp
  rw [hPair, add_zero] at hA
  rw [add_zero] at hN
  have he : -P.tensor = -Q.tensor := cleared_live_matrix_unique (markedCapRawEval w)
    (marked_cap_raw_eval_injective hw) α hA hN
  have hT := neg_injective he
  obtain ⟨hc, _⟩ := eq_factors_of_normalized_tensor_eq (0 : Seat) (Fin.last w)
    (P.column_unit hg) (Q.column_unit hg) (P.row_unit hg) (Q.row_unit hg) hT
  exact P.atlas_of_output Q hc

/-- At a doubled full-width pole, the common full native residue recovers
both literal connected boards in their own directions. This includes the
connected spanning zero/zero pair. Unlike a reconstruction of both factors
in a generic series product, the argument does not assume either individual
mate product matches: the connected physical atlas needs just one side. -/
theorem ordinary_connected_heads_of_doubled_residue {r₀ r₁ s₀ s₁ : ℕ}
    {D₀ : BetaDiagram (r₀ + 1)} {D₁ : BetaDiagram (r₁ + 1)}
    {E₀ : BetaDiagram (s₀ + 1)} {E₁ : BetaDiagram (s₁ + 1)} {α : Low}
    {g₀ g₁ : PSˣ} (hg₀ : PowerSeries.constantCoeff (g₀ : PS) = 1)
    (hg₁ : PowerSeries.constantCoeff (g₁ : PS) = 1) {A₀ A₁ N₀ N₁ : Mat Kphys}
    (P₀ : ConnectedMarkedPole (w := w) D₀ g₀ α A₀)
    (P₁ : ConnectedMarkedPole (w := w) D₁ g₁ α A₁)
    (Q₀ : ConnectedMarkedPole (w := w) E₀ g₀ α N₀)
    (Q₁ : ConnectedMarkedPole (w := w) E₁ g₁ α N₁)
    (hPair : A₀ + A₁ = N₀ + N₁) (hNative : Q₀.tensor = Q₁.tensor) (hw : 0 < w) :
    (r₀ = s₀ ∧ HEq D₀ E₀) ∧ (r₁ = s₁ ∧ HEq D₁ E₁) := by
  have ha := cleared_live_matrix_add (markedCapRawEval w) α P₀.residue P₁.residue
  have hn := cleared_live_matrix_add (markedCapRawEval w) α Q₀.residue Q₁.residue
  rw [hPair] at ha
  have ht : -P₀.tensor + -P₁.tensor = -Q₀.tensor + -Q₁.tensor :=
    cleared_live_matrix_unique (markedCapRawEval w) (marked_cap_raw_eval_injective hw) α ha hn
  have he : P₀.tensor + P₁.tensor = 2 • Q₀.tensor := by
    rw [two_smul]
    apply neg_injective
    simpa only [neg_add, ← hNative] using ht
  obtain ⟨hRefCol, hRefRow⟩ := eq_factors_of_normalized_tensor_eq (0 : Seat) (Fin.last w)
    (Q₀.column_unit hg₀) (Q₁.column_unit hg₁) (Q₀.row_unit hg₀) (Q₁.row_unit hg₁) hNative
  rcases normalized_tensor_pair_eq_two (0 : Seat) (Fin.last w)
    (P₀.column_unit hg₀) (P₁.column_unit hg₁) (Q₀.column_unit hg₀)
    (P₀.row_unit hg₀) (P₁.row_unit hg₁) (Q₀.row_unit hg₀) (by norm_num) he with
    ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact ⟨P₀.atlas_of_output Q₀ hA, P₁.atlas_of_output Q₁ (hB.trans hRefCol)⟩
  · exact ⟨P₀.atlas_of_input Q₀ hA, P₁.atlas_of_input Q₁ (hB.trans hRefRow)⟩

/-- On a double-zero pair of spanning heads, a common native live-minus-zero
gap and regularity of both live references at this zero pole give the common
native tensor. The original full paired zero sum then returns both literal
actual zero boards, with no assumption about either mate's cap residue
matching a live coframe at this different pole. -/
theorem ordinary_spanning_zero_heads_of_original_gap {r₀ r₁ s₀ s₁ : ℕ}
    {D₀ : BetaDiagram (r₀ + 1)} {D₁ : BetaDiagram (r₁ + 1)}
    {E₀ : BetaDiagram (s₀ + 1)} {E₁ : BetaDiagram (s₁ + 1)} {α : Low}
    {g₀ g₁ : PSˣ} (hg₀ : PowerSeries.constantCoeff (g₀ : PS) = 1)
    (hg₁ : PowerSeries.constantCoeff (g₁ : PS) = 1) {A₀ A₁ Z₀ Z₁ V₀ V₁ : Mat Kphys}
    (P₀ : ConnectedMarkedPole (w := w) D₀ g₀ α A₀)
    (P₁ : ConnectedMarkedPole (w := w) D₁ g₁ α A₁)
    (Q₀ : ConnectedMarkedPole (w := w) E₀ g₀ α Z₀)
    (Q₁ : ConnectedMarkedPole (w := w) E₁ g₁ α Z₁)
    (hPair : A₀ + A₁ = Z₀ + Z₁) (hGap : V₀ - Z₀ = V₁ - Z₁)
    (h₀ : HasClearedLiveMatrix (markedCapRawEval w) α V₀ 0)
    (h₁ : HasClearedLiveMatrix (markedCapRawEval w) α V₁ 0) (hw : 0 < w) :
    (r₀ = s₀ ∧ HEq D₀ E₀) ∧ (r₁ = s₁ ∧ HEq D₁ E₁) := by
  have hSwap : V₀ + Z₁ = V₁ + Z₀ := by
    rw [sub_eq_sub_iff_add_eq_add] at hGap
    exact hGap
  have hL := cleared_live_matrix_add (markedCapRawEval w) α h₀ Q₁.residue
  have hR := cleared_live_matrix_add (markedCapRawEval w) α h₁ Q₀.residue
  rw [hSwap, zero_add] at hL
  rw [zero_add] at hR
  have he : -Q₁.tensor = -Q₀.tensor := cleared_live_matrix_unique (markedCapRawEval w)
    (marked_cap_raw_eval_injective hw) α hL hR
  exact ordinary_connected_heads_of_doubled_residue hg₀ hg₁ P₀ P₁ Q₀ Q₁ hPair
    (neg_injective he).symm hw

end SkewRestorationBash
