/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryConnectedWindowAtlas
import SkewRestorationBash.OrdinaryAsymmetricDriver

/-!
# Literal marked flags from an occupied original window

A connected residue return determines both full flag lists. The incidence
comparison keeps the receipt's actual weak board tied to the original cut
window, so the concluded flags belong to the unchanged original diagram.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (betaX betaY)
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (span_cast)

variable {w n : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "Kphys" => PhysicalCoframeField
local notation "Mat" => Matrix Seat Seat Kphys

/-- A normalized connected atlas is the beta diagram of an actual profile,
with the same physical top label. The profile is obtained from both exact
atlas lists, not from the monic or the size of the head. -/
theorem ordinary_normalized_connected_atlas_profile {r : ℕ} (D : BetaDiagram (r + 1))
    (hD : D.Connected) (hn : D.col (Fin.last r) = 0) :
    ∃ P : Profile r, profileBetaDiagram P = D ∧
      P.xi 0 = (SkewCoframeRigidity.Coframe.span D : ℤ) := by
  let B : Profile.BetaPair r :=
    { xi := D.row
      zeta := D.col
      xi_strictAnti := D.row_strictAnti
      zeta_strictAnti := D.col_strictAnti
      zeta_last := hn
      zeta_le_xi_succ := fun i => hD.2 i.castSucc (by
        have hi := i.isLt
        change i.val + 1 < r + 1
        omega)
      xi_last_pos := by rw [← hn]; exact D.row_nonempty _ }
  let P := Profile.ofBetaPair B
  have h := Profile.equivBetaPair.right_inv B
  have hr : (profileBetaDiagram P).row = D.row :=
    congrArg (fun X : Profile.BetaPair r => X.xi) h
  have hc : (profileBetaDiagram P).col = D.col :=
    congrArg (fun X : Profile.BetaPair r => X.zeta) h
  have hTop : P.xi 0 = (SkewCoframeRigidity.Coframe.span D : ℤ) := by
    rw [span_cast, BetaDiagram.largestLabel, hn, sub_zero]
    exact congrFun hr 0
  have heq (A E : BetaDiagram (r + 1)) (er : A.row = E.row) (ec : A.col = E.col) : A = E := by
    cases A
    cases E
    cases er
    cases ec
    rfl
  exact ⟨P, heq _ _ hr hc, hTop⟩

/-- Exact incidence of the occupied receipt's two original flag lists.
The coordinates and the proper whole embeddings are those of the actual
cut. This is independent of the tensor and its selected pole. -/
def OccupiedWindowIncidence {a : ℕ} (D : NoTailRead n) (h : a + (w + 1) ≤ n + 1)
    {α : Low} {g : (PowerSeries Low)ˣ} {P : Mat}
    (S : SecondPoleBorderReceipt (w := w) α g P) : Prop :=
  ∀ x : Seat,
    (strideWindow h x ∈ Set.range (wholeProperRows (cellProfile D.diagram).2 D.top) ↔
      x ∈ Set.range S.board.rows) ∧
    (strideWindow h x ∈ Set.range (wholeProperCols (cellProfile D.diagram).2 D.top) ↔
      x ∈ Set.range S.board.cols)

/-- The paired range witness retained by the original local read is the
pointwise incidence used by the literal word return. -/
theorem OccupiedWindowIncidence.of_ranges {a : ℕ} (D : NoTailRead n)
    (h : a + (w + 1) ≤ n + 1) {α : Low} {g : (PowerSeries Low)ˣ} {P : Mat}
    (S : SecondPoleBorderReceipt (w := w) α g P)
    (hr : Set.range S.board.rows = {x : Seat |
      strideWindow h x ∈ Set.range (wholeProperRows (cellProfile D.diagram).2 D.top)})
    (hc : Set.range S.board.cols = {x : Seat |
      strideWindow h x ∈ Set.range (wholeProperCols (cellProfile D.diagram).2 D.top)}) :
    OccupiedWindowIncidence D h S := by
  intro x
  exact ⟨(Set.ext_iff.mp hr x).symm, (Set.ext_iff.mp hc x).symm⟩

/-- Both original closed flag lists in a literal marked band are the
corresponding connected reference lists. -/
def ConnectedWindowFlags {a : ℕ} {r : ℕ} (D : NoTailRead n) (E : BetaDiagram (r + 1)) : Prop :=
  ∀ x : Seat,
    (((a + x.val : ℕ) : ℤ) ∈ betaX D.diagram ↔ (x.val : ℤ) ∈ Set.range E.row) ∧
    (((a + x.val : ℕ) : ℤ) ∈ betaY D.diagram ↔ (x.val : ℤ) ∈ Set.range E.col)

private theorem native_label_range {r : ℕ}
    (f : Fin (r + 1) → Seat) (b : Fin (r + 1) → ℤ)
    (h : ∀ i, b i = ((f i.rev).val : ℤ)) (x : Seat) :
    (x.val : ℤ) ∈ Set.range b ↔ x ∈ Set.range f := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.rev, Fin.ext (by exact_mod_cast (h i).symm.trans hi)⟩
  · rintro ⟨i, hi⟩
    refine ⟨i.rev, ?_⟩
    rw [h, Fin.rev_rev, hi]

/-- Transfer a literal connected atlas return to both closed words of the
original occupied window. The incidence hypothesis is the exact retained
flag witness from that original head extraction, not a gauge comparison. -/
theorem ordinary_occupied_window_flags_of_atlas {a r : ℕ}
    (D : NoTailRead n) (h : a + (w + 1) ≤ n + 1) (ha : 0 < a)
    {α : Low} {g : (PowerSeries Low)ˣ} {P : Mat}
    (S : SecondPoleBorderReceipt (w := w) α g P) (hInc : OccupiedWindowIncidence D h S)
    {B : BetaDiagram (S.size + 1)} (E : BetaDiagram (r + 1))
    (hr : ∀ i, B.row i = ((S.board.rows i.rev).val : ℤ))
    (hc : ∀ i, B.col i = ((S.board.cols i.rev).val : ℤ))
    (hAtlas : S.size = r ∧ HEq B E) : ConnectedWindowFlags (w := w) (a := a) D E := by
  obtain ⟨hs, he⟩ := hAtlas
  subst r
  have hBE : B = E := eq_of_heq he
  subst E
  intro x
  have hf := driver_proper_flags D (strideWindow h x) (by change 0 < a + x.val; omega)
  exact ⟨((hf.1.symm.trans (hInc x).1)).trans (native_label_range S.board.rows B.row hr x).symm,
    ((hf.2.symm.trans (hInc x).2)).trans (native_label_range S.board.cols B.col hc x).symm⟩

/-- The actual singly occupied member returns the full connected reference
flags on the original cut window. The other member's regularity is used
only to isolate this residue; its weak board is not returned here. -/
theorem ordinary_original_single_connected_window_flags {a r : ℕ}
    (D : NoTailRead n) (h : a + (w + 1) ≤ n + 1) (ha : 0 < a)
    {α : Low} {g : (PowerSeries Low)ˣ} (hg : PowerSeries.constantCoeff (g : PowerSeries Low) = 1)
    {P Popp Q Qopp : Mat} (S : SecondPoleBorderReceipt (w := w) α g P)
    (hInc : OccupiedWindowIncidence D h S) {E : BetaDiagram (r + 1)}
    (R : ConnectedMarkedPole (w := w) E g α Q)
    (hPopp : HasClearedLiveMatrix (markedCapRawEval w) α Popp 0)
    (hQopp : HasClearedLiveMatrix (markedCapRawEval w) α Qopp 0)
    (hPair : P + Popp = Q + Qopp) (hw : 0 < w) :
    ConnectedWindowFlags (w := w) (a := a) D E := by
  obtain ⟨B, hr, hc, ⟨A⟩⟩ := ordinary_connected_atlas_of_occupied_window hw S
  have he := ordinary_connected_head_of_single_residue hg A R hPopp hQopp hPair hw
  exact ordinary_occupied_window_flags_of_atlas D h ha S hInc E hr hc he

/-- At the actual doubled spanning zero pole, return both occupied original
closed lists from the true physical pair and the two actual zero references.
The source of the common native gap is independent of the occupied
receipts and can be the calibrated singly live packet. -/
theorem ordinary_original_spanning_zero_window_flags {a b r₀ r₁ : ℕ}
    (D₀ D₁ : NoTailRead n) (ha : a + (w + 1) ≤ n + 1) (hb : b + (w + 1) ≤ n + 1)
    (ha₀ : 0 < a) (hb₀ : 0 < b) {α : Low} {g₀ g₁ : (PowerSeries Low)ˣ}
    (hg₀ : PowerSeries.constantCoeff (g₀ : PowerSeries Low) = 1)
    (hg₁ : PowerSeries.constantCoeff (g₁ : PowerSeries Low) = 1)
    {P₀ P₁ Z₀ Z₁ V₀ V₁ : Mat}
    (S₀ : SecondPoleBorderReceipt (w := w) α g₀ P₀) (S₁ : SecondPoleBorderReceipt (w := w) α g₁ P₁)
    (hInc₀ : OccupiedWindowIncidence D₀ ha S₀) (hInc₁ : OccupiedWindowIncidence D₁ hb S₁)
    {E₀ : BetaDiagram (r₀ + 1)} {E₁ : BetaDiagram (r₁ + 1)}
    (R₀ : ConnectedMarkedPole (w := w) E₀ g₀ α Z₀) (R₁ : ConnectedMarkedPole (w := w) E₁ g₁ α Z₁)
    (hPair : P₀ + P₁ = Z₀ + Z₁) (hGap : V₀ - Z₀ = V₁ - Z₁)
    (h₀ : HasClearedLiveMatrix (markedCapRawEval w) α V₀ 0)
    (h₁ : HasClearedLiveMatrix (markedCapRawEval w) α V₁ 0) (hw : 0 < w) :
    ConnectedWindowFlags (w := w) (a := a) D₀ E₀ ∧ ConnectedWindowFlags (w := w) (a := b) D₁ E₁ := by
  obtain ⟨B₀, hr₀, hc₀, ⟨A₀⟩⟩ := ordinary_connected_atlas_of_occupied_window hw S₀
  obtain ⟨B₁, hr₁, hc₁, ⟨A₁⟩⟩ := ordinary_connected_atlas_of_occupied_window hw S₁
  obtain ⟨he₀, he₁⟩ := ordinary_spanning_zero_heads_of_original_gap hg₀ hg₁ A₀ A₁ R₀ R₁
    hPair hGap h₀ h₁ hw
  exact ⟨ordinary_occupied_window_flags_of_atlas D₀ ha ha₀ S₀ hInc₀ E₀ hr₀ hc₀ he₀,
    ordinary_occupied_window_flags_of_atlas D₁ hb hb₀ S₁ hInc₁ E₁ hr₁ hc₁ he₁⟩

end SkewRestorationBash
