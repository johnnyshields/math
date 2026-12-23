/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryAnchorCoframes
import SkewRestorationBash.OrdinaryConnectedHeadResidues
import SkewRestorationBash.OrdinaryNoTailsAffine

/-!
# Physical coframes of an affine connected head

The lower bordered solve places the native right coframe on the actual
column flags. Its terminal residual, reversed on the actual row flags, is
the right coframe of the genuine reflected diagram. This identifies the
factors before using any paired residue equality.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe
open SkewAreaInduction (PhysicalCoframeField physicalCoframe physicalCoframeLetters
  physicalCoframeLetters_zero)

variable {w r : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "PField" => PhysicalCoframeField
local notation "a" => livePhysicalLowerLetters w

private theorem lower_letter_eq {k : ℕ} (hk : k < w) :
    algebraMap Low PField (a k) = physicalCoframeLetters k := by
  by_cases h0 : k = 0
  · simp [h0, livePhysicalLowerLetters, markedCapLowerRaw, physicalCoframeLetters_zero]
  · have hpos : 0 < k := Nat.pos_of_ne_zero h0
    have hlt : (k : ℤ) < w := by omega
    simp [livePhysicalLowerLetters, markedCapLowerRaw, hpos, hlt]

private theorem lower_coframe_map (D : BetaDiagram (r + 1)) (hW : span D = w) :
    (coframeOf a D).map (algebraMap Low PField) = physicalCoframe D := by
  let h : ℕ → PField := fun k => algebraMap Low PField (a k)
  have hLetter (r' c' : ℕ) (hp : r' < w) :
      letterOf h ((r' : ℤ) - c') = letterOf physicalCoframeLetters ((r' : ℤ) - c') := by
    by_cases hc : c' ≤ r'
    · have he : (r' : ℤ) - c' = ((r' - c' : ℕ) : ℤ) := by omega
      rw [he, letterOf_of_nonneg _ (by positivity), letterOf_of_nonneg _ (by positivity),
        Int.toNat_natCast]
      exact lower_letter_eq ((Nat.sub_le _ _).trans_lt hp)
    · have hz : (r' : ℤ) - c' < 0 := by omega
      rw [letterOf_of_neg _ hz, letterOf_of_neg _ hz]
  have hm : properMatrixOf h D = properMatrixOf physicalCoframeLetters D := by
    apply Matrix.ext
    intro i j
    change letterOf h (D.row i.succ - D.col j.castSucc) = _
    have hidx : (rowPos D i : ℤ) - colPos D j = D.row i.succ - D.col j.castSucc := by
      rw [rowPos_cast, colPos_cast]
      ring
    rw [show properMatrixOf physicalCoframeLetters D i j =
      letterOf physicalCoframeLetters (D.row i.succ - D.col j.castSucc) from rfl, ← hidx]
    exact hLetter _ _ ((rowPos_lt_span D i).trans_eq hW)
  have hv : topVecOf h D = topVecOf physicalCoframeLetters D := by
    funext i
    change letterOf h (D.row i.succ - D.col (Fin.last r)) =
      letterOf physicalCoframeLetters (D.row i.succ - D.col (Fin.last r))
    rw [← rowPos_cast]
    simpa only [Nat.cast_zero, sub_zero] using hLetter (rowPos D i) 0
      ((rowPos_lt_span D i).trans_eq hW)
  rw [← SkewCoframeRigidity.UnitCase.coframeOf_map (algebraMap Low PField) a D]
  change coframeOf h D = coframeOf physicalCoframeLetters D
  simp only [coframeOf_eq_uniPoly, coframeVecOf, hm, hv]

/-- The physical lower bordered inverse gives both connected coframes on
its exact row and column labels. The terminal row is reversed only after
its placements are read. The identities compare the actual lower solves
with the full physical coframes, not only their support sets. -/
theorem ordinary_physical_anchor_coframes (D : BetaDiagram (r + 1))
    (hW : span D = w)
    (rows cols : (Fin r ⊕ Unit) ↪ Seat)
    (hr : rows (Sum.inr ()) = Fin.last w) (hc : cols (Sum.inr ()) = 0)
    (hrows : ∀ i, (rows (Sum.inl i)).val = rowPos D i)
    (hcols : ∀ j, (cols (Sum.inl j)).val = colPos D j)
    (B : Matrix (Fin r) (Fin r) Low)
    (hAB : (Shields.toeplitzLower a (w + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1) :
    let H := Shields.toeplitzLower a (w + 1)
    let b := fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))
    let v := fun j => H (rows (Sum.inr ())) (cols (Sum.inl j))
    ∀ i : Seat,
      algebraMap Low PField (placedAnchorOutput cols B b i) = (physicalCoframe D).coeff i.val ∧
      algebraMap Low PField (placedAnchorInput rows B v i.rev) =
        (physicalCoframe D.rotation).coeff i.val := by
  intro H b v i
  have hPlaced : placedAnchorOutput cols B b i = (coframeOf a D).coeff i.val ∧
      placedAnchorInput rows B v i.rev = (coframeOf a D.rotation).coeff i.val :=
    ordinary_anchor_coframes D hW a rows cols hr hc hrows hcols B hAB i
  constructor
  · rw [hPlaced.1]
    simpa only [Polynomial.coeff_map] using
      congrArg (fun p : Polynomial PField => p.coeff i.val) (lower_coframe_map D hW)
  · rw [hPlaced.2]
    simpa only [Polynomial.coeff_map] using
      congrArg (fun p : Polynomial PField => p.coeff i.val)
        (lower_coframe_map D.rotation ((span_rotation D).trans hW))

private theorem specialize_constant_window (α : Low) (f : Seat → Low) :
    PowerSeries.map (evalRingHom α) (windowSeries ((Polynomial.C : Low →+* Polynomial Low) ∘ f)) =
      windowSeries f := by
  apply PowerSeries.ext
  intro k
  rw [PowerSeries.coeff_map]
  by_cases hk : k < w + 1
  · simp only [windowSeries, PowerSeries.coeff_mk, dite_eq_left hk, Function.comp_apply]
    change Polynomial.eval α (Polynomial.C (f ⟨k, hk⟩)) = f ⟨k, hk⟩
    rw [Polynomial.eval_C]
  · simp only [windowSeries, PowerSeries.coeff_mk, dite_eq_right hk, map_zero]

/-- Construct the connected pole receipt from the actual affine bordered
head. The own cap is a regular unit series, specialized at this head's
assigned real pole. No equality of intrinsic products is assumed. -/
theorem ordinary_connected_pole_of_affine_anchor (hw : 0 < w)
    (D : BetaDiagram (r + 1)) (hD : D.Connected) (hDn : D.col (Fin.last r) = 0)
    (hW : span D = w) (rows cols : (Fin r ⊕ Unit) ↪ Seat)
    (hr : rows (Sum.inr ()) = Fin.last w) (hc : cols (Sum.inr ()) = 0)
    (hrows : ∀ i, (rows (Sum.inl i)).val = rowPos D i)
    (hcols : ∀ j, (cols (Sum.inl j)).val = colPos D j)
    (B : Matrix (Fin r) (Fin r) Low)
    (hAB : (Shields.toeplitzLower a (w + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1)
    (α : Low) (hroot : liveSchurRoot a rows cols B = α)
    (g : (PowerSeries (Polynomial Low))ˣ)
    (hg : PowerSeries.constantCoeff (g : PowerSeries (Polynomial Low)) = 1) :
    let e := markedCapRawEval w
    let G := Units.map (PowerSeries.map (evalRingHom α)).toMonoidHom g
    let H := affineHeadRaw w a
    let Q := normalizedInverse (liveGauge w e g)
      (embeddedNegativeInverse rows cols ((H.submatrix rows cols).map e)⁻¹)
    Nonempty (ConnectedMarkedPole (w := w) D G α Q) := by
  intro e G H Q
  let J := Shields.toeplitzLower a (w + 1)
  let b := fun i => J (rows (Sum.inl i)) (cols (Sum.inr ()))
  let v := fun j => J (rows (Sum.inr ())) (cols (Sum.inl j))
  let C₀ : Low →+* Polynomial Low := Polynomial.C
  let ρ := evalRingHom α
  let BR := B.map C₀
  let R := windowSeries (placedAnchorOutput cols B b)
  let L := windowSeries (fun j => placedAnchorInput rows B v j.rev)
  have hLower : (Shields.toeplitzLower (fun k => C₀ (a k)) (w + 1)) = J.map C₀ := by
    apply Matrix.ext
    intro i j
    simp only [J, Matrix.map_apply, Shields.toeplitzLower_apply]
    by_cases hp : j.val ≤ i.val <;> simp [hp]
  have hp := physical_anchor_replace_top_raw w (fun k => C₀ (a k)) (X : Polynomial Low)
    rows cols hr hc
  dsimp only at hp
  change H.submatrix rows cols = _ at hp
  rw [hLower] at hp
  have hb (i : Fin r) : H (rows (Sum.inl i)) (cols (Sum.inr ())) = C₀ (b i) :=
    congrArg (fun M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) (Polynomial Low) =>
      M (Sum.inl i) (Sum.inr ())) hp
  have hv (j : Fin r) : H (rows (Sum.inr ())) (cols (Sum.inl j)) = C₀ (v j) :=
    congrArg (fun M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) (Polynomial Low) =>
      M (Sum.inr ()) (Sum.inl j)) hp
  have hR : PowerSeries.map ρ (windowSeries (placedAnchorOutput cols BR
      (fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))))) = R := by
    rw [show (fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))) = C₀ ∘ b from funext hb]
    rw [← panel_output_map C₀ cols B b]
    exact specialize_constant_window α (placedAnchorOutput cols B b)
  have hL : PowerSeries.map ρ (windowSeries (fun j => placedAnchorInput rows BR
      (fun k => H (rows (Sum.inr ())) (cols (Sum.inl k))) j.rev)) = L := by
    rw [show (fun j => H (rows (Sum.inr ())) (cols (Sum.inl j))) = C₀ ∘ v from funext hv]
    rw [← panel_input_map C₀ rows B v]
    exact specialize_constant_window α (fun j => placedAnchorInput rows B v j.rev)
  have h := (matching_head_cleared_live_matrix (markedCapRawEval w)
    (marked_cap_raw_eval_injective hw) α a rows cols hr hc B hAB hroot g hg).1
  change HasClearedLiveMatrix e α Q (-coframeTensor w
    (PowerSeries.map ρ (↑g⁻¹ : PowerSeries (Polynomial Low)) *
      PowerSeries.map ρ (windowSeries (placedAnchorOutput cols BR
        (fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))))))
    (PowerSeries.map ρ (windowSeries (fun j => placedAnchorInput rows BR
      (fun k => H (rows (Sum.inr ())) (cols (Sum.inl k))) j.rev)) * PowerSeries.map ρ ↑g)) at h
  rw [hR, hL] at h
  have hCof := ordinary_physical_anchor_coframes D hW rows cols hr hc hrows hcols B hAB
  refine ⟨⟨hD, hDn, hW, R, L, ?_, ?_, h⟩⟩
  · intro i
    simpa only [R, windowSeries, PowerSeries.coeff_mk, dite_eq_left i.isLt] using (hCof i).1
  · intro i
    simpa only [L, windowSeries, PowerSeries.coeff_mk, dite_eq_left i.isLt] using (hCof i).2

end SkewRestorationBash
