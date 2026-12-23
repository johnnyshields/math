/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsNativePair

/-!
# The original paired no-tail live inventory

Each actual grid is compared at its full original top corner. The resulting
zero/zero, live/zero, zero/live, and live/live comparisons produce a complete
matrix residue in each actual reading and record the literal connected mark
in every occupied one.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}
local notation "Low" => markedCapLowerField w
local notation "Kphys" => PhysicalCoframeField
local notation "PS" => PowerSeries Low
local notation "Mat" K => Matrix (Fin (w + 1)) (Fin (w + 1)) K

/-- Complete literal occupied mark, with its own true cap identified as its
creation coframe through the inclusive marked width. -/
structure NoTailLiveCalibration {N : ℕ} (R : NoTailRead N) (a : ℕ) (α : Low) where
  /-- The original complete connected panel. -/
  mark : Diagram
  /-- Connectivity is of the actual panel, not a reference of the same area. -/
  connected : IsConnectedSkew mark
  /-- The complete panel has the entire marked width. -/
  width : span mark = w
  /-- All closed flags in the original selected window. -/
  words : ∀ k : ℕ, k ≤ w → Xw R.diagram ((a + k : ℕ) : ℤ) = Xw mark k ∧
    Yw R.diagram ((a + k : ℕ) : ℤ) = Yw mark k
  /-- The original true cap has unit constant term. -/
  cap_one : noTailLowerGauge R.diagram w α 0 = 1
  /-- Physical-field inverse in its own original cap gauge. -/
  physical : Mat Kphys
  /-- Both literal intrinsic coframes and the marked residue. -/
  pole : ConnectedMarkedPole (profileBetaDiagram (cellProfile mark).2)
    (noTailCapSeries (noTailLowerGauge R.diagram w α) cap_one) α physical
  /-- The entire actual cap equals this panel's own forward coframe. -/
  cap_eq : PowerSeries.trunc (w + 1)
      (noTailCapSeries (noTailLowerGauge R.diagram w α) cap_one : PS) =
    PowerSeries.trunc (w + 1) pole.right

private theorem no_tail_inventory_top_ne_zero (hw : 0 < w) (α : Low) :
    -(noTailTopEval w (X - C α))⁻¹ ≠ 0 := by
  apply neg_ne_zero.mpr
  apply inv_ne_zero
  exact (map_ne_zero_iff (noTailTopEval w)
    (positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw))).mpr
    (Polynomial.X_sub_C_ne_zero α)

open scoped Classical in
private theorem no_tail_inventory_transfer_top (α : Low)
    (A B U V : Mat CohField) (x : CohField) (E : Mat Low)
    (hu : U 0 (Fin.last w) = 0 ∨ U 0 (Fin.last w) = x)
    (hv : V 0 (Fin.last w) = 0 ∨ V 0 (Fin.last w) = x)
    (h : (A 0 (Fin.last w) = U 0 (Fin.last w) ∧ B 0 (Fin.last w) = V 0 (Fin.last w)) ∨
      (A 0 (Fin.last w) = V 0 (Fin.last w) ∧ B 0 (Fin.last w) = U 0 (Fin.last w)))
    (hp : A + B = U + V)
    (hU : HasClearedLiveMatrix (noTailTopEval w) α U (if U 0 (Fin.last w) = 0 then 0 else E))
    (hV : HasClearedLiveMatrix (noTailTopEval w) α V (if V 0 (Fin.last w) = 0 then 0 else E)) :
    (A 0 (Fin.last w) = 0 ∨ A 0 (Fin.last w) = x) ∧
    (B 0 (Fin.last w) = 0 ∨ B 0 (Fin.last w) = x) ∧
    HasClearedLiveMatrix (noTailTopEval w) α (A + B)
      ((if A 0 (Fin.last w) = 0 then 0 else E) + (if B 0 (Fin.last w) = 0 then 0 else E)) := by
  have hSum := cleared_live_matrix_add (noTailTopEval w) α hU hV
  rw [← hp] at hSum
  rcases h with h | h
  · rw [h.1, h.2]
    exact ⟨hu, hv, hSum⟩
  · rw [h.1, h.2, add_comm (if V 0 (Fin.last w) = 0 then 0 else E)]
    exact ⟨hv, hu, hSum⟩

set_option maxHeartbeats 600000 in
open scoped Classical in
private theorem no_tail_inventory_resolve {N M p j : ℕ} (D E : NoTailRead N)
    (hD : IsConnectedSkew D.diagram) (hE : E.diagram = rotate D.diagram)
    (hN : N + 1 = M * p + w) (hw : 0 < w) (hp : w < p) (hj : 0 < j) (hjM : j < M)
    (cd : OrdinaryRibbonGridCuts D.diagram M p w) (ce : OrdinaryRibbonGridCuts E.diagram M p w)
    (vd : NoTailVacant D.diagram w) (ve : NoTailVacant E.diagram w)
    {W : Diagram} (hW : IsConnectedSkew W) (hWw : span W = w)
    {α : Low} {g : PSˣ} {A : Mat Kphys}
    (P : ConnectedMarkedPole (profileBetaDiagram (cellProfile W).2) g α A)
    (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile W).2)
    (hCap : ∀ k ≤ w, (directedMarkedCap D.diagram w * directedMarkedCap E.diagram w).coeff k =
      (cellPhysicalCoframe W * cellPhysicalCoframe (rotate W)).coeff k) :
    let a := oneTailBand D p w j
    let b := oneTailBand E p w j
    let x := -(noTailTopEval w (X - C α))⁻¹
    let T := -coframeTensor w 1 (P.right * P.left)
    (a 0 (Fin.last w) = 0 ∨ a 0 (Fin.last w) = x) →
    (b 0 (Fin.last w) = 0 ∨ b 0 (Fin.last w) = x) →
    HasClearedLiveMatrix (noTailTopEval w) α (a + b)
      ((if a 0 (Fin.last w) = 0 then 0 else T) + (if b 0 (Fin.last w) = 0 then 0 else T)) →
    ∀ R ∈ ({D, E} : Set (NoTailRead N)),
      let Q := oneTailBand R p w j
      HasClearedLiveMatrix (noTailTopEval w) α Q (if Q 0 (Fin.last w) = 0 then 0 else T) ∧
      (Q 0 (Fin.last w) ≠ 0 → Nonempty (NoTailLiveCalibration R (j * p) α)) := by
  classical
  intro a b x T hA hB hPair
  have hx : x ≠ 0 := no_tail_inventory_top_ne_zero hw α
  have hED : IsConnectedSkew E.diagram := hE.symm ▸ isConnectedSkew_rotate hD
  have zero₀ (ha : a 0 (Fin.last w) = 0) :
      HasClearedLiveMatrix (noTailTopEval w) α a 0 :=
    ordinary_no_tail_zero_window_cleared D hN hw hp cd hj hjM α ha
  have zero₁ (hb : b 0 (Fin.last w) = 0) :
      HasClearedLiveMatrix (noTailTopEval w) α b 0 :=
    ordinary_no_tail_zero_window_cleared E hN hw hp ce hj hjM α hb
  have comb
      (hd : HasClearedLiveMatrix (noTailTopEval w) α a (if a 0 (Fin.last w) = 0 then 0 else T) ∧
        (a 0 (Fin.last w) ≠ 0 → Nonempty (NoTailLiveCalibration D (j * p) α)))
      (he : HasClearedLiveMatrix (noTailTopEval w) α b (if b 0 (Fin.last w) = 0 then 0 else T) ∧
        (b 0 (Fin.last w) ≠ 0 → Nonempty (NoTailLiveCalibration E (j * p) α))) :
      ∀ R ∈ ({D, E} : Set (NoTailRead N)),
        let Q := oneTailBand R p w j
        HasClearedLiveMatrix (noTailTopEval w) α Q (if Q 0 (Fin.last w) = 0 then 0 else T) ∧
        (Q 0 (Fin.last w) ≠ 0 → Nonempty (NoTailLiveCalibration R (j * p) α)) := by
    intro R hR
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hR
    rcases hR with rfl | rfl
    · exact hd
    · exact he
  rcases hA with h0 | h0 <;> rcases hB with h1 | h1
  · apply comb
    · rw [ite_eq_left h0]
      exact ⟨zero₀ h0, fun hn => (hn h0).elim⟩
    · rw [ite_eq_left h1]
      exact ⟨zero₁ h1, fun hn => (hn h1).elim⟩
  · have hn₁ : b 0 (Fin.last w) ≠ 0 := fun h' => hx (h1.symm.trans h')
    have hRef : HasClearedLiveMatrix (noTailTopEval w) α (b + a) T := by
      rw [add_comm b a]
      rw [ite_eq_left h0, ite_eq_right hn₁, zero_add] at hPair
      exact hPair
    have hCap' : ∀ k ≤ w,
        (directedMarkedCap E.diagram w * directedMarkedCap D.diagram w).coeff k =
          (cellPhysicalCoframe W * cellPhysicalCoframe (rotate W)).coeff k := by
      intro k hk
      rw [mul_comm (directedMarkedCap E.diagram w)]
      exact hCap k hk
    have ht : D.diagram = rotate E.diagram := by rw [hE, SkewGluing.rotate_rotate]
    obtain ⟨hL, hZ, U, u₀, _, B, Q, hU, hUw, hWords, hG, _⟩ :=
      ordinary_no_tail_single_actual_pair E D hED ht hN hw hp hj hjM
        ce cd ve vd hW hWw P hα hCap' h1 h0 hRef
    apply comb
    · rw [ite_eq_left h0]
      exact ⟨hZ, fun h' => (h' h0).elim⟩
    · rw [ite_eq_right hn₁]
      exact ⟨hL, fun _ => ⟨⟨U, hU, hUw, hWords, u₀, B, Q, hG⟩⟩⟩
  · have hn₀ : a 0 (Fin.last w) ≠ 0 := fun h' => hx (h0.symm.trans h')
    have hRef : HasClearedLiveMatrix (noTailTopEval w) α (a + b) T := by
      rw [ite_eq_right hn₀, ite_eq_left h1, add_zero] at hPair
      exact hPair
    obtain ⟨hL, hZ, U, u₀, _, B, Q, hU, hUw, hWords, hG, _⟩ :=
      ordinary_no_tail_single_actual_pair D E hD hE hN hw hp hj hjM
        cd ce vd ve hW hWw P hα hCap h0 h1 hRef
    apply comb
    · rw [ite_eq_right hn₀]
      exact ⟨hL, fun _ => ⟨⟨U, hU, hUw, hWords, u₀, B, Q, hG⟩⟩⟩
    · rw [ite_eq_left h1]
      exact ⟨hZ, fun h' => (h' h1).elim⟩
  · have hn₀ : a 0 (Fin.last w) ≠ 0 := fun h' => hx (h0.symm.trans h')
    have hn₁ : b 0 (Fin.last w) ≠ 0 := fun h' => hx (h1.symm.trans h')
    have hRef : HasClearedLiveMatrix (noTailTopEval w) α (a + b)
        (-(coframeTensor w 1 (P.right * P.left) + coframeTensor w 1 (P.right * P.left))) := by
      simpa only [ite_eq_right hn₀, ite_eq_right hn₁, T, neg_add] using hPair
    obtain ⟨hL, hL', hCal⟩ := ordinary_no_tail_double_actual_pair D E hD hED
      hN hw hp hj hjM cd ce vd ve hW hWw P hα h0 h1 hRef
    have cal (R : NoTailRead N) (hR : R ∈ ({D, E} : Set (NoTailRead N))) :
        Nonempty (NoTailLiveCalibration R (j * p) α) := by
      obtain ⟨U, u₀, B, Q, hU, hUw, hWords, hG⟩ := hCal R hR
      exact ⟨⟨U, hU, hUw, hWords, u₀, B, Q, hG⟩⟩
    apply comb
    · rw [ite_eq_right hn₀]
      exact ⟨hL, fun _ => cal D (by simp)⟩
    · rw [ite_eq_right hn₁]
      exact ⟨hL', fun _ => cal E (by simp)⟩

set_option maxHeartbeats 1000000 in
open scoped Classical in
/-- Every genuine internal site of the unchanged specified mate receives the
correct original full pole residue. Each nonzero actual corner also returns
the literal mark and its own true cap, regardless of which source direction
was occupied at that site. -/
theorem ordinary_no_tail_actual_site_inventory {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNF : span (ω.compose D) = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = span D * ω.period.toNat + ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    {α : markedCapLowerField ω.width} {g : (PowerSeries (markedCapLowerField ω.width))ˣ}
    {A : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) Kphys}
    (P : ConnectedMarkedPole (profileBetaDiagram (cellProfile ω.W).2) g α A)
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile ω.W).2) :
    let w := ω.width
    let p := ω.period.toNat
    let h := oneTailOriginalRead H hH hNH
    let a (σ : Bool) := oneTailBand (h σ) p w j
    ∀ σ,
      HasClearedLiveMatrix (noTailTopEval w) α (a σ)
        (if a σ 0 (Fin.last w) = 0 then 0 else -coframeTensor w 1 (P.right * P.left)) ∧
      (a σ 0 (Fin.last w) ≠ 0 → Nonempty (NoTailLiveCalibration (h σ) (j * p) α)) := by
  classical
  intro w p h a
  let F := ω.compose D
  let hF := hω.1.isConnectedSkew_compose hD
  let f := oneTailOriginalRead F hF hNF
  let b (σ : Bool) := oneTailBand (f σ) p w j
  let top (B : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) := B 0 (Fin.last w)
  let x := -(noTailTopEval w (X - C α))⁻¹
  let E := -coframeTensor w 1 (P.right * P.left)
  have hw : 0 < w := by exact_mod_cast (show (0 : ℤ) < w from hω.width_pos)
  have hwp : w < p := by
    exact_mod_cast (show (w : ℤ) < p by
      rw [hω.1.period_toNat_cast]; exact hω.width_lt_period)
  have hx : x ≠ 0 := no_tail_inventory_top_ne_zero hw α
  obtain ⟨hGeom, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  obtain ⟨ch, chr⟩ := ordinary_ribbon_mate_grid_cuts hF hH hWhole hGeom hwp cf cfr
  obtain ⟨hv, hvr⟩ := ordinary_no_tail_true_caps hω ha hp hph hD hH hWhole
  have hCap := ordinary_no_tail_original_cap_product hω ha hp hph hD hH hWhole
  have hSourceTop := ordinary_no_tail_original_source_top_pair hω ha hp hph hD hI hNF hN hj hjM
  have hSourceRes := ordinary_no_tail_original_source_residue_pair hω ha hp hph hD hI
    hNF hN hj hjM P hα
  have ht₀ : top (b false) = if Xw D (j : ℤ) = 0 then 0 else x := by
    change oneTailBand (f false) p w j 0 (Fin.last w) = _
    dsimp only [x]
    rw [hα]
    exact hSourceTop.1
  have ht₁ : top (b true) = if Xw (rotate D) (j : ℤ) = 0 then 0 else x := by
    change oneTailBand (f true) p w j 0 (Fin.last w) = _
    dsimp only [x]
    rw [hα]
    exact hSourceTop.2
  have hf₀ : HasClearedLiveMatrix (noTailTopEval w) α (b false)
      (if top (b false) = 0 then 0 else E) := by
    rw [ht₀]
    by_cases h0 : Xw D (j : ℤ) = 0
    · rw [ite_eq_left h0, ite_eq_left rfl]
      simpa only [ite_eq_left h0] using hSourceRes.1
    · rw [ite_eq_right h0, ite_eq_right hx]
      simpa only [ite_eq_right h0] using hSourceRes.1
  have hf₁ : HasClearedLiveMatrix (noTailTopEval w) α (b true)
      (if top (b true) = 0 then 0 else E) := by
    rw [ht₁]
    by_cases h1 : Xw (rotate D) (j : ℤ) = 0
    · rw [ite_eq_left h1, ite_eq_left rfl]
      simpa only [ite_eq_left h1] using hSourceRes.2
    · rw [ite_eq_right h1, ite_eq_right hx]
      simpa only [ite_eq_right h1] using hSourceRes.2
  have hPair : a false + a true = b false + b true :=
    ordinary_one_tail_original_band_pair hF hH hWhole hNF hNH hN hwp hjM
  have hT : (top (a false) = top (b false) ∧ top (a true) = top (b true)) ∨
      (top (a false) = top (b true) ∧ top (a true) = top (b false)) :=
    ordinary_one_tail_original_top_inventory hF hH hWhole hNF hNH hN hw hwp cf cfr ch chr hj hjM
  have hS₀ : top (b false) = 0 ∨ top (b false) = x := by rw [ht₀]; split_ifs <;> simp
  have hS₁ : top (b true) = 0 ∨ top (b true) = x := by rw [ht₁]; split_ifs <;> simp
  obtain ⟨h0, h1, hRes⟩ := no_tail_inventory_transfer_top α
    (a false) (a true) (b false) (b true) x E hS₀ hS₁ hT hPair hf₀ hf₁
  have hh := no_tail_inventory_resolve (h false) (h true) hH rfl
    hN hw hwp hj hjM ch chr hv.1 hvr.1 hω.nonemptyMark.2.1 rfl P hα hCap h0 h1 hRes
  intro σ
  cases σ
  · exact hh (h false) (by simp)
  · exact hh (h true) (by simp)

end SkewRestorationBash
