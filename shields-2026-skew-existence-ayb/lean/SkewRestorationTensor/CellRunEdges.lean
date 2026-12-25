/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CellRunEdges.lean (cited tensor)
import SkewRestorationTensor.CellWideGapEnd
import SkewRestorationTensor.ClosedPath
import SkewRestorationClock.Cell.UniqBefore
import SkewRestorationClock.Cell.NoLaterRowsSource
import SkewRestorationClock.Compensation.TwoMarkRunFullMotion

/-!
# The outgoing observations of a cell run

For `lem:cell`, the first response of the shifted driver is measured at the actual first head in
each reading. At a covered stop only the receiver's positive rows are used; the driver and the
sender column are not projected.
-/

namespace SkewRestorationTensor.CellRunEdges

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Grid
  SkewRestorationClock.Domino SkewRestorationClock.Words PowerSeries Matrix
open CellWideGap (edgeGen_ofVec)
open ClosedPath (Block Coeff HasScalarImage edge edgeError)

private theorem edge_receiver_rows {K : Type*} [Field K] {w : ℕ} {C C' : Block K w}
    (h : RowEq C C') (B : Block K w) (u b : Coeff K w) :
    RowEq (edge B C u b) (edge B C' u b) := by
  have h₁ := (h.mul_right' (ClosedPath.multiplication u)).mul_right' (1 - B)
  have h₂ := h.mul_right' (ClosedPath.multiplication b)
  intro i hi j
  simp only [edge, Matrix.add_apply, Matrix.sub_apply, h₁ i hi j, h₂ i hi j]

private theorem exact_error_of_pair {K : Type*} [Field K] {w : ℕ}
    {P Q J X Y : Block K w} {u : Coeff K w}
    (h : edge (P + X) (P + Y) u ((P + J) *ᵥ u) + edge (Q - X) (Q - Y) u ((Q - J) *ᵥ u) =
      edge P P u (P *ᵥ u) + edge Q Q u (Q *ᵥ u)) : edgeError (P - Q) J X Y u = 0 := by
  have he := ClosedPath.paired_edge_sub P Q J X Y u
  rw [h, sub_self] at he
  exact neg_eq_zero.mp he.symm

private theorem projected_error_of_pair {K : Type*} [Field K] {w : ℕ}
    {P Q J X Y : Block K w} {u : Coeff K w}
    (h : RowEq
      (edge (P + X) (P + Y) u ((P + J) *ᵥ u) + edge (Q - X) (Q - Y) u ((Q - J) *ᵥ u))
      (edge P P u (P *ᵥ u) + edge Q Q u (Q *ᵥ u))) :
    HasScalarImage (edgeError (P - Q) J X Y u) := by
  apply (ClosedPath.hasScalarImage_iff _).mpr
  intro i j hi
  have he := congrFun (congrFun (ClosedPath.paired_edge_sub P Q J X Y u) i) j
  simpa only [Matrix.sub_apply, Matrix.neg_apply, h i (fun h => hi (Fin.ext h)) j, sub_self,
    zero_eq_neg] using he

section Boards

variable {m w p a : ℕ}
  {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
  {CF IF CH IH : Finset (Fin (m + 1))}

local notation "head" => pB m

private theorem first_zmat {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hfit : p + (w + 1) ≤ m + 1) (c : IsCut L (p + (w + 1))) (u : LambdaField⟦X⟧) :
    Zmat (projOp m L jtSeries) u p (w + 1) = mulMat w (act (head L p w) u) :=
  zmat_eq_act_blk _ _ hfit (fun _ _ _ hi hk =>
    Cell.ext_eq_zero_of_cutAt (cutAt_projOp_of_isCut L jtSeries c) hi hk)

/-- Both cuts at a free receiver give a matrix equality, including its first row. -/
theorem paired_edge {hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF}
    {hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH}
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hfit : a + p + (w + 1) ≤ m + 1) (hp : 0 < p)
    (cF : EdgeCutSet LF w p a) (cG : EdgeCutSet (antiT LF) w p a)
    (cH : EdgeCutSet LH w p a) (cK : EdgeCutSet (antiT LH) w p a) (u : Coeff LambdaField w) :
    edge (head LH a w) (head LH (a + p) w) u (head LH p w *ᵥ u) +
        edge (head (antiT LH) a w) (head (antiT LH) (a + p) w) u (head (antiT LH) p w *ᵥ u) =
      edge (head LF a w) (head LF (a + p) w) u (head LF p w *ᵥ u) +
        edge (head (antiT LF) a w) (head (antiT LF) (a + p) w) u (head (antiT LF) p w *ᵥ u) := by
  obtain ⟨D, hD⟩ := exists_variation_series m ((X : LambdaField⟦X⟧) ^ p * ofVec w u) (by
    rw [map_mul, map_pow, constantCoeff_X, zero_pow hp.ne', zero_mul])
  simpa only [edgeGen_ofVec] using
    edge_sum_common_at hF hH h0F h0H hlastF hlastH hχ (by omega) hfit cF cG cH cK hD

/-- Positive rows at a receiver suffice for the projected equality. The `Zmat` read is at the
first free head and uses its after-cut; the receiver does not need an after-cut. -/
theorem paired_edge_rows {hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF}
    {hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH}
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hfit : a + p + (w + 1) ≤ m + 1) (hp : 0 < p)
    (cF : EdgeCutSet3W LF w p a) (cG : EdgeCutSet3W (antiT LF) w p a)
    (cH : EdgeCutSet3W LH w p a) (cK : EdgeCutSet3W (antiT LH) w p a)
    (dF : IsCut LF (p + (w + 1))) (dG : IsCut (antiT LF) (p + (w + 1)))
    (dH : IsCut LH (p + (w + 1))) (dK : IsCut (antiT LH) (p + (w + 1))) (u : Coeff LambdaField w) :
    RowEq
      (edge (head LH a w) (head LH (a + p) w) u (head LH p w *ᵥ u) +
        edge (head (antiT LH) a w) (head (antiT LH) (a + p) w) u (head (antiT LH) p w *ᵥ u))
      (edge (head LF a w) (head LF (a + p) w) u (head LF p w *ᵥ u) +
        edge (head (antiT LF) a w) (head (antiT LF) (a + p) w) u (head (antiT LF) p w *ᵥ u)) := by
  have hfirst : p + (w + 1) ≤ m + 1 := by omega
  simpa only [edgeGen_ofVec] using twoMark_edge_sum_full_driver hF hH h0F h0H hlastF hlastH
    hχ hp hfit cF cG cH cK (ofVec w u) (first_zmat hfirst dF _) (first_zmat hfirst dG _)
    (first_zmat hfirst dH _) (first_zmat hfirst dK _)

private theorem self_one {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : 0 ∉ C)
    (hfit : a + (w + 1) ≤ m + 1) (ca : IsCut L a) (cb : IsCut L (a + (w + 1)))
    (c0 : IsCut L (w + 1)) : edgeGen (head L a w) (head L a w) (head L 0 w) 1 = 0 := by
  have hcoef : head L 0 w *ᵥ coeffVec w (1 : LambdaField⟦X⟧) = 0 := by
    rw [← e0_eq_coeffVec]
    exact blk_init_mulVec_e0 hL (by omega)
  have hact : act (head L 0 w) 1 = 0 := by
    rw [act, hcoef]
    ext i
    simp [ofVec]
  have hz : mulMat w (0 : LambdaField⟦X⟧) = 0 := by
    ext i j
    simp [mulMat_apply]
  simp only [edgeGen, hact, hz, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    Operators.mulMat_one, Matrix.mul_one, Matrix.mul_sub,
    (blk_idem_board hL h0 hfit ca cb c0).1, sub_self]

private theorem cap_response {K : Type*} [Field K] {v : ℕ} {A B : Block K v}
    (h : InitialCap A B) (u : Coeff K v) : ∃ a : K, A *ᵥ u = B *ᵥ u + a • Pi.single 0 1 := by
  obtain ⟨row, hr⟩ := firstRow_diff_of_initialCap h
  refine ⟨-(row ⬝ᵥ u), ?_⟩
  have hresp : B *ᵥ u - A *ᵥ u = (row ⬝ᵥ u) • Pi.single 0 1 := by
    rw [← Matrix.sub_mulVec, hr, vecMulVec_e0_mulVec]
    rfl
  rw [neg_smul, ← hresp]
  abel

private theorem self_replace_response {K : Type*} [Field K] {v : ℕ} {A B : Block K v}
    (h : InitialCap A B) (u : Coeff K v) : edge B B u (A *ᵥ u) = edge B B u (B *ᵥ u) := by
  obtain ⟨a, ha⟩ := cap_response h u
  rw [ha, ClosedPath.self_edge_add_scalar]

/-- Read the paired low self derivative at one doubly cut index. At that index the initial
blocks supply the four responses. The constant driver is accounted for by idempotence. -/
theorem paired_self_initial {hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF}
    {hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH}
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hfit : a + (w + 1) ≤ m + 1)
    (cF : IsCut LF a) (dF : IsCut LF (a + (w + 1))) (bF : IsCut LF (w + 1))
    (cG : IsCut (antiT LF) a) (dG : IsCut (antiT LF) (a + (w + 1))) (bG : IsCut (antiT LF) (w + 1))
    (cH : IsCut LH a) (dH : IsCut LH (a + (w + 1))) (bH : IsCut LH (w + 1))
    (cK : IsCut (antiT LH) a) (dK : IsCut (antiT LH) (a + (w + 1))) (bK : IsCut (antiT LH) (w + 1))
    (u : Coeff LambdaField w) :
    edge (head LH a w) (head LH a w) u (head LH 0 w *ᵥ u) +
        edge (head (antiT LH) a w) (head (antiT LH) a w) u (head (antiT LH) 0 w *ᵥ u) =
      edge (head LF a w) (head LF a w) u (head LF 0 w *ᵥ u) +
        edge (head (antiT LF) a w) (head (antiT LF) a w) u (head (antiT LF) 0 w *ᵥ u) := by
  obtain ⟨hG, h0G, _⟩ := board_antiT hF h0F hlastF
  obtain ⟨hK, h0K, _⟩ := board_antiT hH h0H hlastH
  let obs (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (f : LambdaField⟦X⟧) :=
    edgeGen (head L a w) (head L a w) (head L 0 w) f
  have hz (f : LambdaField⟦X⟧) (hf : constantCoeff f = 0) :
      obs LH f + obs (antiT LH) f = obs LF f + obs (antiT LF) f := by
    obtain ⟨D, hD⟩ := exists_variation_series m f hf
    have cuts (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (c : IsCut L a)
        (d : IsCut L (a + (w + 1))) (b : IsCut L (w + 1)) : EdgeCutSet L w 0 a :=
      ⟨fun _ _ hn _ => absurd hn (Nat.not_lt_zero _), by simpa only [zero_add] using b,
        c, by simpa only [add_zero] using d⟩
    simpa only [obs, add_zero] using edge_sum_common_at hF hH h0F h0H hlastF hlastH hχ
      (by omega) (by simpa only [add_zero] using hfit) (cuts LF cF dF bF) (cuts _ cG dG bG)
      (cuts LH cH dH bH) (cuts _ cK dK bK) (by simpa only [pow_zero, one_mul] using hD)
  let f := ofVec w u
  let g : LambdaField⟦X⟧ := f - (constantCoeff f) • 1
  have hg : constantCoeff g = 0 := by simp [g, Algebra.smul_def]
  have hf : f = g + (constantCoeff f) • (1 : LambdaField⟦X⟧) := by simp [g]
  have hobs (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (h : obs L 1 = 0) :
      obs L f = obs L g := by
    conv_lhs => rw [hf]
    simp only [obs] at h ⊢
    rw [edgeGen_add, edgeGen_smul, h, smul_zero, add_zero]
  have he := hz g hg
  rw [← hobs LF (self_one hF h0F hfit cF dF bF), ← hobs _ (self_one hG h0G hfit cG dG bG),
    ← hobs LH (self_one hH h0H hfit cH dH bH), ← hobs _ (self_one hK h0K hfit cK dK bK)] at he
  simpa only [obs, f, edgeGen_ofVec] using he

end Boards

section Profiles

variable {r p w M k : ℕ} {PF PH : Profile (r + 1)} {χ : Chart}
  {e : Prof.span PH = Prof.span PF}

local notation "m" => Prof.span PF
local notation "LF" => Prof.properPaddedInverse PF
local notation "LH" => castBoard PH e
local notation "B" => pB m
local notation "C₊" => B LH ((M - 1) * p) w
local notation "C₋" => B (antiT LH) ((M - 1) * p) w

set_option maxHeartbeats 1000000 in
-- The cut equalities, edge data, and paired derivatives share dependent board dimensions.
/-- The self, exact interior, and projected stopping observations of the cell run.
Source stationarity is equality with the source head at `M - 1` in each reading. The mate
reference has the initial positive rows in each reading, and only one such row comparison
is required at the stop. -/
theorem observations_of_stationary_source
    (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells) (hS : PF.schur = PH.schur)
    (hw : χ.ω.width = w) (hM : span χ.D = M)
    (hfc : FreeHeadCuts LH p w M (CoverHead PH p w))
    (hk2 : 2 ≤ k) (hkM : k < M)
    (hfree : ∀ j, 1 ≤ j → j < k → ¬ CoverHead PH p w j ∧ ¬ CoverHead PH p w (M - j))
    (hsrc : ∀ j, 1 ≤ j → j < k → B LF (j * p) w = B LF ((M - 1) * p) w ∧
      B (antiT LF) (j * p) w = B (antiT LF) ((M - 1) * p) w)
    (hrefP : InitialCap (B LH 0 w) C₊) (hrefM : InitialCap (B (antiT LH) 0 w) C₋)
    (hstopP : NoLaterRows m w (k * p) LH) (hstopM : NoLaterRows m w (k * p) (antiT LH))
    (hstop : InitialCap (B LH 0 w) (B LH (k * p) w) ∨
      InitialCap (B (antiT LH) 0 w) (B (antiT LH) (k * p) w)) :
    let X := fun j : ℕ => B LH (j * p) w - C₊
    (∀ j, 1 ≤ j → j < k → B (antiT LH) (j * p) w = C₋ - X j) ∧
    (∀ j, 1 ≤ j → j + 1 < k → ∀ u, edgeError (C₊ - C₋) (X 1) (X j) (X (j + 1)) u = 0) ∧
    (∀ u, HasScalarImage (edgeError (C₊ - C₋) (X 1) (X (k - 1)) 0 u)) ∧
    (∀ j, 1 ≤ j → j < k → ∀ u, ∃ a b : LambdaField,
      edge (C₊ + X j) (C₊ + X j) u (C₊ *ᵥ u + a • Pi.single 0 1) +
        edge (C₋ - X j) (C₋ - X j) u (C₋ *ᵥ u + b • Pi.single 0 1) =
      edge C₊ C₊ u (C₊ *ᵥ u) + edge C₋ C₋ u (C₋ *ᵥ u)) := by
  intro X
  obtain ⟨hspan, _, _, hp₂, _⟩ := hχ.span_data hch
  have hm : m = M * p + w := by
    rw [← hM, ← hw]
    exact (Prof.span_cells (P := PF)).symm.trans hspan
  have hPH : Prof.span PH = M * p + w := e.trans hm
  have hp : 0 < p := by omega
  let F := properBoardPair PF
  obtain ⟨CH, IH, _, hH, h0H, hlastH, _, _⟩ := castBoardPair PH e
  have hval := chi_of_profiles PF PH hS e
  have hED := freeEnterData_of_chart hS hχ.1 hch hχ.2 hw hM e hfc hPH
  have freeData (j : ℕ) (hj1 : 1 ≤ j) (hjM : j < M) (hf : ¬ CoverHead PH p w j)
      (hfr : ¬ CoverHead PH p w (M - j)) :=
    hED j hj1 hjM hf hfr
  have hfr₁ := hfree 1 le_rfl (by omega)
  obtain ⟨D₁, f₁, g₁⟩ := freeData 1 le_rfl (by omega) hfr₁.1 hfr₁.2
  obtain ⟨Dᵣ, fᵣ, gᵣ⟩ := freeData (M - 1) (by omega) (by omega) hfr₁.2 (by
    rw [show M - (M - 1) = 1 by omega]
    exact hfr₁.1)
  have hfirstF : IsCut LF (p + (w + 1)) := by simpa only [f₁, one_mul] using D₁.cF2
  have hfirstG : IsCut (antiT LF) (p + (w + 1)) := by simpa only [f₁, one_mul] using D₁.cG2
  have hfirstH : IsCut LH (p + (w + 1)) := by simpa only [g₁, one_mul] using D₁.cH2
  have hfirstK : IsCut (antiT LH) (p + (w + 1)) := by simpa only [g₁, one_mul] using D₁.cK2
  have hrows (j : ℕ) (hj1 : 1 ≤ j) (hjM : j < M) :
      RowEq (B LF (j * p) w) (B LF 0 w) ∧ RowEq (B (antiT LF) (j * p) w) (B (antiT LF) 0 w) := by
    have h := chart_source_rows_initial hχ hch PF 0 (by rw [SkewGluing.translate_zero]) hj1
      (by rwa [hM])
    rw [hw] at h
    refine ⟨fun i hi j' => h.1 i (fun e => hi (Fin.ext_iff.mp e)) j',
      fun i hi j' => h.2 i (fun e => hi (Fin.ext_iff.mp e)) j'⟩
  have paired (j : ℕ) : B LF (j * p) w + B (antiT LF) (j * p) w =
      B LH (j * p) w + B (antiT LH) (j * p) w :=
    head_sums_common_letters F.hL hH F.h0 h0H F.hlast hlastH hval _ _
  have plus (j : ℕ) : B LH (j * p) w = C₊ + X j := by dsimp only [X]; abel
  have minus (j : ℕ) (hj1 : 1 ≤ j) (hjk : j < k) : B (antiT LH) (j * p) w = C₋ - X j := by
    have he := (paired j).symm.trans (by
      rw [(hsrc j hj1 hjk).1, (hsrc j hj1 hjk).2, paired (M - 1)])
    rw [plus j] at he
    rw [show C₋ - X j = (C₊ + C₋) - (C₊ + X j) by abel, ← he]
    abel
  have selfAt (j : ℕ) (D : EnterBoardData m w (j * p)) (f : D.LF = LF) (g : D.LH = LH)
      (u : Coeff LambdaField w) :=
    paired_self_initial (hF := F.hL) (hH := hH) F.h0 h0H F.hlast hlastH hval D.hws
      (f ▸ D.cF1) (f ▸ D.cF2) (f ▸ D.cF0)
      (by simpa only [f] using D.cG1) (by simpa only [f] using D.cG2)
      (by simpa only [f] using D.cG0)
      (g ▸ D.cH1) (g ▸ D.cH2) (g ▸ D.cH0)
      (by simpa only [g] using D.cK1) (by simpa only [g] using D.cK2)
      (by simpa only [g] using D.cK0) u
  have href (u : Coeff LambdaField w) :
      edge C₊ C₊ u (C₊ *ᵥ u) + edge C₋ C₋ u (C₋ *ᵥ u) =
      edge (B LF ((M - 1) * p) w) (B LF ((M - 1) * p) w) u (B LF ((M - 1) * p) w *ᵥ u) +
      edge (B (antiT LF) ((M - 1) * p) w) (B (antiT LF) ((M - 1) * p) w) u
        (B (antiT LF) ((M - 1) * p) w *ᵥ u) := by
    have h := selfAt (M - 1) Dᵣ fᵣ gᵣ u
    obtain ⟨rp, rm⟩ := hrows (M - 1) (by omega) (by omega)
    rwa [self_replace_response hrefP, self_replace_response hrefM,
      self_replace_response (initialCap_iff_rowEq.mpr rp),
      self_replace_response (initialCap_iff_rowEq.mpr rm)] at h
  have hs₁ := hsrc 1 le_rfl (by omega)
  have hp₁ := plus 1
  have hm₁ := minus 1 le_rfl (by omega)
  simp only [one_mul] at hs₁ hp₁ hm₁
  have fit (j : ℕ) (hj : j + 1 ≤ M) : j * p + p + (w + 1) ≤ m + 1 := by
    rw [hm]
    have := Nat.mul_le_mul_right p hj
    rw [Nat.add_mul, one_mul] at this
    omega
  refine ⟨minus, ?_, ?_, ?_⟩
  · intro j hj1 hjk u
    obtain ⟨cH, cK⟩ := edgeCutSets_of_freeHeadCuts (k := k - 1) hm hfc (by omega)
      (fun i hi1 hi => hfree i hi1 (by omega)) j hj1 (by omega)
    obtain ⟨cF, cG⟩ := edgeCutSet_transfer F.hL hH F.h0 h0H F.hlast hlastH hval cH cK
    have he := paired_edge (hF := F.hL) (hH := hH) F.h0 h0H F.hlast hlastH hval
      (fit j (by omega)) hp cF cG cH cK u
    rw [← Nat.succ_mul, (hsrc j hj1 (by omega)).1, (hsrc j hj1 (by omega)).2,
      (hsrc (j + 1) (by omega) hjk).1, (hsrc (j + 1) (by omega) hjk).2,
      hs₁.1, hs₁.2, plus j, plus (j + 1), hp₁, minus j hj1 (by omega),
      minus (j + 1) (by omega) hjk, hm₁, ← href u] at he
    exact exact_error_of_pair he
  · intro u
    have hks : (k - 1) * p + p = k * p := by
      have he : (k - 1).succ = k := by omega
      rw [← Nat.succ_mul, he]
    have hno := chart_source_noLaterRows hχ hch PF 0 (by rw [SkewGluing.translate_zero])
      (j := k) (by rwa [hM])
    rw [hw] at hno
    have c := edgeCutSets3W_of_free_start F.hL hH F.h0 h0H F.hlast hlastH hval hm hfc hkM.le
      hk2 hfree hno.1 hno.2 hstopP hstopM (k - 1) (by omega) (by omega)
    have he := paired_edge_rows (hF := F.hL) (hH := hH) F.h0 h0H F.hlast hlastH hval
      (fit (k - 1) (by omega)) hp
      c.1.1 c.1.2 c.2.1 c.2.2 hfirstF hfirstG hfirstH hfirstK u
    have hrp : RowEq (B LF (k * p) w) (B LF ((M - 1) * p) w) :=
      (hrows k (by omega) hkM).1.trans' (hrows (M - 1) (by omega) (by omega)).1.symm'
    have hrm : RowEq (B (antiT LF) (k * p) w) (B (antiT LF) ((M - 1) * p) w) :=
      (hrows k (by omega) hkM).2.trans' (hrows (M - 1) (by omega) (by omega)).2.symm'
    have hs : RowEq (B LH (k * p) w + B (antiT LH) (k * p) w) (C₊ + C₋) := by
      rw [← paired k, ← paired (M - 1)]
      exact hrp.add'' hrm
    have hst : RowEq (B LH (k * p) w) C₊ ∧ RowEq (B (antiT LH) (k * p) w) C₋ := by
      rcases hstop with hp' | hm'
      · have hr := (initialCap_iff_rowEq.mp hp').trans' (initialCap_iff_rowEq.mp hrefP).symm'
        refine ⟨hr, fun i hi j => ?_⟩
        have hh := hs i hi j
        simp only [Matrix.add_apply, hr i hi j] at hh
        exact add_left_cancel hh
      · have hr := (initialCap_iff_rowEq.mp hm').trans' (initialCap_iff_rowEq.mp hrefM).symm'
        refine ⟨fun i hi j => ?_, hr⟩
        have hh := hs i hi j
        simp only [Matrix.add_apply, hr i hi j] at hh
        exact add_right_cancel hh
    rw [hks] at he
    have hmRows := (edge_receiver_rows hst.1 (B LH ((k - 1) * p) w) u (B LH p w *ᵥ u)).add''
      (edge_receiver_rows hst.2 (B (antiT LH) ((k - 1) * p) w) u (B (antiT LH) p w *ᵥ u))
    have hsRows := (edge_receiver_rows hrp (B LF ((k - 1) * p) w) u (B LF p w *ᵥ u)).add''
      (edge_receiver_rows hrm (B (antiT LF) ((k - 1) * p) w) u (B (antiT LF) p w *ᵥ u))
    have hmeas := hmRows.symm'.trans' (he.trans' hsRows)
    rw [(hsrc (k - 1) (by omega) (by omega)).1, (hsrc (k - 1) (by omega) (by omega)).2,
      hs₁.1, hs₁.2, plus (k - 1), minus (k - 1) (by omega) (by omega), hp₁, hm₁,
      ← href u] at hmeas
    apply projected_error_of_pair
    simpa only [add_zero, sub_zero] using hmeas
  · intro j hj1 hjk u
    obtain ⟨D, f, g⟩ := freeData j hj1 (by omega) (hfree j hj1 hjk).1 (hfree j hj1 hjk).2
    have he := selfAt j D f g u
    obtain ⟨a, ha⟩ := cap_response hrefP u
    obtain ⟨b, hb⟩ := cap_response hrefM u
    obtain ⟨rp, rm⟩ := hrows (M - 1) (by omega) (by omega)
    rw [(hsrc j hj1 hjk).1, (hsrc j hj1 hjk).2, plus j, minus j hj1 hjk, ha, hb,
      self_replace_response (initialCap_iff_rowEq.mpr rp),
      self_replace_response (initialCap_iff_rowEq.mpr rm), ← href u] at he
    exact ⟨a, b, he⟩

set_option maxHeartbeats 1000000 in
-- Reflection uses the separately transported cuts at both ends and both comparison windows.
/-- Reflect free-first on the two actual boards. In each reading the terminal reference at
`M - 1` has the positive rows of the initial cap. This conclusion does not assert equality of
the two reference first rows or that either reference is the initial cap. -/
theorem reference_caps_of_free_first
    (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells) (hS : PF.schur = PH.schur)
    (hw : χ.ω.width = w) (hM : span χ.D = M)
    (hfc : FreeHeadCuts LH p w M (CoverHead PH p w))
    (hfree : ¬ CoverHead PH p w 1 ∧ ¬ CoverHead PH p w (M - 1))
    (hfreeP : ∀ u, rhoRow w (boardW m LH jtSeries) ⬝ᵥ u = 0 →
      B LH p w *ᵥ u = B LH (M * p) w *ᵥ u)
    (hfreeM : ∀ u, rhoRow w (boardW m LH jtSeries) ⬝ᵥ u = 0 →
      B (antiT LH) p w *ᵥ u = B (antiT LH) (M * p) w *ᵥ u) :
    InitialCap (B LH 0 w) C₊ ∧ InitialCap (B (antiT LH) 0 w) C₋ := by
  obtain ⟨hspan, _, hM₂, _, _⟩ := hχ.span_data hch
  rw [hw, hM] at hspan
  rw [hM] at hM₂
  have hm : m = M * p + w := (Prof.span_cells (P := PF)).symm.trans hspan
  have hED := freeEnterData_of_chart hS hχ.1 hch hχ.2 hw hM e hfc (e.trans hm)
  obtain ⟨Df, _, hf⟩ := hED 1 le_rfl (by omega) hfree.1 hfree.2
  obtain ⟨Dr, _, hr⟩ := hED (M - 1) (by omega) (by omega) hfree.2 (by
    rw [show M - (M - 1) = 1 by omega]
    exact hfree.1)
  obtain ⟨_, _, _, hL, h0, hl, _, _⟩ := castBoardPair PH e
  obtain ⟨hL', h0', _⟩ := board_antiT hL h0 hl
  have hU : constantCoeff (unitU m LH jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)
  have hU' : constantCoeff (unitU m (antiT LH) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')
  let wt := rhoRow w (bW m LH)
  have hwt : wt (Fin.last w) = 1 := by
    simp only [wt, rhoRow, Fin.val_last, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, bW,
      map_mul, constantCoeff_jtSeries, hU, hU', mul_one]
  have hW : boardW m LH jtSeries = bW m LH := by simp only [boardW, wOf, bW, mul_assoc]
  have reflect {a b : ℕ} (hab : a + (w + 1) + b = m + 1)
      (ha : IsCut LH a) (ha' : IsCut LH (a + (w + 1)))
      (hb : IsCut (antiT LH) b) (hb' : IsCut (antiT LH) (b + (w + 1))) :
      B (antiT LH) b w = ClosedPath.adjoint wt (B LH a w) := by
    change _ = ClosedPath.adjoint (headCoefficientWeight (bW m LH) w) _
    rw [CellWideGap.adjoint_eq_adj]
    exact blk_projOp_antiT_adj hab ha ha' hb hb' (by rw [hU]; exact one_ne_zero)
      (by rw [hU']; exact one_ne_zero)
  have hsum : (M - 1) * p + p = M * p := by
    rw [← Nat.succ_mul, show (M - 1).succ = M by omega]
  have h0L : IsCut LH (w + 1) := hf ▸ Df.cH0
  have h0T : IsCut (antiT LH) (w + 1) := by simpa only [hf] using Df.cK0
  have cutEnd (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
      (c : IsCut L (w + 1)) : IsCut (antiT L) (M * p) :=
    isCut_antiT_of L (by rw [show m + 1 - M * p = w + 1 by omega]; exact c)
  have endL : IsCut LH (M * p) := by simpa only [Operators.antiT_antiT] using cutEnd (antiT LH) h0T
  have endT : IsCut (antiT LH) (M * p) := cutEnd LH h0L
  have endAny (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
      IsCut L (M * p + (w + 1)) := by
    rw [show M * p + (w + 1) = m + 1 by omega]
    intro i j _ hj
    simp [Operators.ext, Nat.not_lt_of_ge hj]
  have cM : C₋ = ClosedPath.adjoint wt (B LH p w) :=
    reflect (by omega) (by simpa only [hf, one_mul] using Df.cH1)
      (by simpa only [hf, one_mul] using Df.cH2) (by simpa only [hr] using Dr.cK1)
      (by simpa only [hr] using Dr.cK2)
  have cP : B (antiT LH) p w = ClosedPath.adjoint wt C₊ :=
    reflect (by omega) (hr ▸ Dr.cH1) (hr ▸ Dr.cH2)
      (by simpa only [hf, one_mul] using Df.cK1) (by simpa only [hf, one_mul] using Df.cK2)
  have tM : B (antiT LH) 0 w = ClosedPath.adjoint wt (B LH (M * p) w) :=
    reflect (by omega) endL (endAny _) (Strip.isCut_zero' _) (by simpa only [zero_add] using h0T)
  have tP : B (antiT LH) (M * p) w = ClosedPath.adjoint wt (B LH 0 w) :=
    reflect (by omega) (Strip.isCut_zero' _) (by simpa only [zero_add] using h0L) endT (endAny _)
  have scalar (P T : Block LambdaField w)
      (h : ∀ u, rhoRow w (boardW m LH jtSeries) ⬝ᵥ u = 0 → P *ᵥ u = T *ᵥ u) :
      HasScalarImage (ClosedPath.adjoint wt (P - T)) := by
    apply ClosedPath.adjoint_has_scalar_image_of_ker_zero hwt
    intro u hu
    have hu' : rhoRow w (boardW m LH jtSeries) ⬝ᵥ u = 0 := by rwa [hW]
    rw [Matrix.sub_mulVec, h u hu', sub_self]
  have sM := scalar _ _ hfreeP
  have sP := scalar _ _ hfreeM
  rw [ClosedPath.adjoint_sub, ← cM, ← tM] at sM
  rw [ClosedPath.adjoint_sub, cP, tP,
    ClosedPath.adjoint_adjoint hwt, ClosedPath.adjoint_adjoint hwt] at sP
  have cap {A C : Block LambdaField w} (h : HasScalarImage (C - A)) : InitialCap A C := by
    intro i j hi
    exact sub_eq_zero.mp ((ClosedPath.hasScalarImage_iff _).mp h i j hi)
  exact ⟨cap sP, cap sM⟩

end Profiles

/-- Reindex the physical cell observations for the closed path `0, X₁, …, Xₙ₊₁, 0`.
Only the internal blocks need to agree with the natural-indexed deviations. -/
theorem observations_fin {K : Type*} [Field K] {w n : ℕ} {G : Block K w}
    (D : ℕ → Block K w) (X : Fin (n + 3) → Block K w)
    (hX : ∀ i, i ≠ 0 → i ≠ Fin.last (n + 2) → X i = D i.val)
    (hinterior : ∀ j, 1 ≤ j → j + 1 < n + 2 → ∀ u, edgeError G (D 1) (D j) (D (j + 1)) u = 0)
    (hexit : ∀ u, HasScalarImage (edgeError G (D 1) (D (n + 1)) 0 u)) :
    (∀ (i : Fin (n + 2)), i ≠ 0 → i ≠ Fin.last (n + 1) → ∀ u,
      edgeError G (X (Fin.succ 0)) (X i.castSucc) (X i.succ) u = 0) ∧
    (∀ u, HasScalarImage (edgeError G (X (Fin.succ 0)) (X (Fin.last (n + 1)).castSucc) 0 u)) := by
  have hx₁ : X (Fin.succ 0) = D 1 :=
    hX _ (by simp) (by intro h; have := congrArg Fin.val h; simp at this)
  constructor
  · intro i h0 hl u
    have h0' : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h => h0 (Fin.ext h))
    have hl' : i.val + 1 < n + 2 := by
      by_contra! h
      exact hl (Fin.ext (by simp; omega))
    rw [hx₁, hX i.castSucc (by
      intro h
      exact h0 (Fin.ext (by simpa using congrArg Fin.val h))) (by
      intro h
      have hh := congrArg Fin.val h
      simp at hh
      omega),
      hX i.succ (by simp) (by
        intro h
        have hh := congrArg Fin.val h
        simp only [Fin.val_succ, Fin.val_last] at hh
        omega)]
    exact hinterior i.val h0' hl' u
  · intro u
    rw [hx₁, hX _ (by intro h; have := congrArg Fin.val h; simp at this) (by
      intro h
      have := congrArg Fin.val h
      simp at this)]
    exact hexit u

end SkewRestorationTensor.CellRunEdges
