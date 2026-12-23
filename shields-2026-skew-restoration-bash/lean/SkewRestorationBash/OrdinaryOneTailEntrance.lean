/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryAsymmetricChart
import SkewRestorationBash.OrdinaryBalancedProjection
import SkewRestorationBash.OrdinaryBalancedSource
import SkewRestorationBash.OrdinaryNoTailsPhysical
import SkewRestorationBash.OrdinaryTailCutoff

/-!
# Original marked drivers for a one-tail ordinary comparison

The grid and the direction of its cuts are fixed by the actual source chart.
In `rs:remote-asymmetry` and `rs:two-unwrapped-paths` the moving multiplier is
read from the original complete diagonal block at the tested stride. It is
not replaced by a native driver before that head is returned.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField colPos colPos_cast rowPos rowPos_cast)
open SkewRibbonPeriod (betaX betaY)

private theorem one_tail_grid_translate {D : Diagram} (hD : IsConnectedSkew D)
    (v : ℤ × ℤ) {M p w : ℕ} (h : OrdinaryRibbonGridCuts D M p w) :
    OrdinaryRibbonGridCuts (translate v D) M p w := by
  have ht (L : ℕ) (hc : HasPhysicalSquareCutBefore D L) :
      HasPhysicalSquareCutBefore (translate v D) L := by
    unfold HasPhysicalSquareCutBefore at *
    rwa [cellProfile_translate hD v]
  exact ⟨fun j h₀ h₁ => ht _ (h.1 j h₀ h₁), fun j hj => ht _ (h.2 j hj)⟩

/-- The specified originals and their actual half-turns have the same true
marked/private grid. This uses the full source chart up to translation,
then the original paired cut transport, not a marked model of the mate. -/
theorem ordinary_one_tail_original_grid {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) :
    let M := span χ.D
    let p := χ.ω.period.toNat
    let w := χ.ω.width
    2 ≤ M ∧ 0 < w ∧ w < p ∧ span F = M * p + w ∧ span H = M * p + w ∧
      OrdinaryRibbonGridCuts F M p w ∧ OrdinaryRibbonGridCuts (rotate F) M p w ∧
      OrdinaryRibbonGridCuts H M p w ∧ OrdinaryRibbonGridCuts (rotate H) M p w := by
  dsimp only
  have hh := hχ.1
  have hω := hh.2.2.2
  have hMc := two_le_span_of_two_le_card hh.1 hh.2.1
  have hw := hω.width_pos_of_nonempty hW
  have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := hω.period_toNat_cast
  have hp : 2 ≤ χ.ω.period := by
    rw [← hpZ]
    exact_mod_cast hh.two_le_period
  have hwp : χ.ω.width < χ.ω.period.toNat := by
    have h := hω.2.2.1.2
    change (χ.ω.width : ℤ) < χ.ω.period at h
    rw [← hpZ] at h
    exact_mod_cast h
  obtain ⟨hspan, hP, hPr⟩ := ordinary_ribbon_source_grid_cuts hω hp hh.1 hI
  have hc := hω.isConnectedSkew_compose hh.1
  obtain ⟨v, he⟩ := hχ.2.1
  have hFspan : span F = span χ.D * χ.ω.period.toNat + χ.ω.width := by
    rw [he, span_translate]
    exact hspan
  have hF := isConnectedSkew_of_isSourceMinimal hχ
  have hHspan := (span_eq_of_cellSchur_eq hF hH hs).symm.trans hFspan
  have hFcut : OrdinaryRibbonGridCuts F (span χ.D) χ.ω.period.toNat χ.ω.width := by
    rw [he]
    exact one_tail_grid_translate hc v hP
  have hFrcut : OrdinaryRibbonGridCuts (rotate F) (span χ.D) χ.ω.period.toNat χ.ω.width := by
    rw [he, rotate_translate_eq]
    exact one_tail_grid_translate (isConnectedSkew_rotate hc) (-v) hPr
  obtain ⟨hHcut, hHrcut⟩ := ordinary_ribbon_mate_grid_cuts hF hH hs hFspan hwp hFcut hFrcut
  exact ⟨hMc, hw, hwp, hFspan, hHspan, hFcut, hFrcut, hHcut, hHrcut⟩

section Driver

variable {N M p w : ℕ}
local notation "Whole" => Matrix (Fin (N + 1)) (Fin (N + 1)) CohField

private theorem one_tail_band_bound (hN : N + 1 = M * p + w)
    (hp : w < p) {j : ℕ} (hj : j < M) : j * p + (w + 1) ≤ N + 1 := by
  have hle := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
  rw [Nat.add_mul, one_mul] at hle
  omega

/-- The actual marked block at one interior grid in the original whole gauge. -/
noncomputable def oneTailBand (D : NoTailRead N) (p w j : ℕ) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
  noTailWindow D (j * p) (w + 1)

/-- Full motion of a genuine marked edge. Its connection is the entire
column of the actual stride block, also when that block is not native. -/
noncomputable def oneTailMarkedEdge (D : NoTailRead N) (p w j t : ℕ)
    (q : Fin (w + 1)) : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
  pathEdge (ordinaryStrideShift CohField (w + 1) q.val)
    (Shields.toeplitzLower
      (columnCoefficients (oneTailBand D p w t *ᵥ Pi.single q 1)) (w + 1))
    (oneTailBand D p w j) (oneTailBand D p w (j + t))

private theorem one_tail_band_eq (D : NoTailRead N) {j : ℕ}
    (hh : j * p + (w + 1) ≤ N + 1) :
    oneTailBand D p w j = D.Q.submatrix (strideWindow hh) (strideWindow hh) :=
  dite_eq_left hh

private theorem one_tail_actual_connection {b a d : ℕ}
    (Q : Matrix (Fin b) (Fin b) CohField) (h : a + d ≤ b) (q : Fin d) :
    let u := strideWindow h q
    Shields.toeplitzLower (fun k => columnCoefficients (Q *ᵥ Pi.single u 1) (a + k)) d =
      Shields.toeplitzLower
        (columnCoefficients
          (Q.submatrix (strideWindow h) (strideWindow h) *ᵥ Pi.single q 1)) d := by
  intro u
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  apply Matrix.ext
  intro i j
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  by_cases hij : j.val ≤ i.val
  · rw [ite_eq_left hij, ite_eq_left hij]
    let k : Fin d := ⟨i.val - j.val, (Nat.sub_le _ _).trans_lt i.isLt⟩
    have hk : a + k.val < b := (strideWindow h k).isLt
    change columnCoefficients _ (a + k.val) = columnCoefficients _ k.val
    rw [columnCoefficients, columnCoefficients, dite_eq_left hk, dite_eq_left k.isLt]
    rfl
  · rw [ite_eq_right hij, ite_eq_right hij]

/-- Restrict the original derivative at `h_(t*p+q)` to its actual marked
rectangle. For the remote zero equation take `q = w`; for the two unwrapped
paths take `t = 1`. A residual offset zero still differentiates a positive
physical raw. The output never includes the omitted whole terminal flag. -/
theorem ordinary_one_tail_marked_projection (D : NoTailRead N)
    (hN : N + 1 = M * p + w) (hp : w < p)
    (hc : OrdinaryRibbonGridCuts D.diagram M p w) {j t : ℕ}
    (hj : 0 < j) (ht : 0 < t) (hjt : j + t < M) (q : Fin (w + 1)) :
    let hl := one_tail_band_bound hN hp (show j < M by omega)
    let hr := one_tail_band_bound hN hp hjt
    (matrixDerivative (rawLetterDerivation (t * p + q.val)) D.Q).submatrix
        (strideWindow hr) (strideWindow hl) = oneTailMarkedEdge D p w j t q := by
  intro hl hr
  have hu := one_tail_band_bound hN hp (j := t) (by omega)
  let u := strideWindow hu q
  have hshift : j * p + t * p = (j + t) * p := (Nat.add_mul j t p).symm
  have hb : j * p + t * p + (w + 1) ≤ N + 1 := by rw [hshift]; exact hr
  have hwin : strideWindow hb = strideWindow hr := by
    funext k
    apply Fin.ext
    change j * p + t * p + k.val = (j + t) * p + k.val
    rw [hshift]
  have hcutR : HasPhysicalSquareCutBefore D.diagram (j * p + t * p + (w + 1)) := by
    rw [hshift, ← Nat.add_assoc]
    exact hc.2 _ hjt
  have hp₀ : 0 < t * p := Nat.mul_pos ht (by omega)
  have hproj := ordinary_no_tail_projected_physical D.diagram D.top hl hb u rfl
    (show 0 < t * p + q.val by omega) (hc.1 j hj (by omega)) hcutR (hc.1 t ht (by omega))
  dsimp only at hproj
  change (matrixDerivative (rawLetterDerivation (t * p + q.val)) D.Q).submatrix
      (strideWindow hb) (strideWindow hl) =
    pathEdge (ordinaryStrideShift CohField (w + 1) q.val)
      (Shields.toeplitzLower
        (fun k => columnCoefficients (D.Q *ᵥ Pi.single (strideWindow hu q) 1)
          (t * p + k)) (w + 1))
      (D.Q.submatrix (strideWindow hl) (strideWindow hl))
      (D.Q.submatrix (strideWindow hb) (strideWindow hb)) at hproj
  rw [hwin, one_tail_actual_connection D.Q hu q] at hproj
  rw [oneTailMarkedEdge, one_tail_band_eq D hu, one_tail_band_eq D hl, one_tail_band_eq D hr]
  exact hproj

private theorem one_tail_original_top {D : Diagram} (hD : IsConnectedSkew D)
    (hspan : span D = N + 1) : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
  (SkewRibbonPeriod.span_eq_xi_zero hD).symm.trans (by exact_mod_cast hspan)

/-- The actual two original readings in the common physical finite range. -/
noncomputable def oneTailOriginalRead (D : Diagram) (hD : IsConnectedSkew D)
    (hspan : span D = N + 1) (opposite : Bool) : NoTailRead N :=
  if opposite then
    ⟨rotate D, one_tail_original_top (isConnectedSkew_rotate hD) (span_rotate.trans hspan)⟩
  else ⟨D, one_tail_original_top hD hspan⟩

/-- The paired marked edge is differentiated before restriction, on the
original intact source and specified mate. This is the full matrix input
for the remote zero transport, not merely its top corner or its trace. -/
theorem ordinary_one_tail_original_marked_edges {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = M * p + w) (hp : w < p)
    (cf : OrdinaryRibbonGridCuts F M p w) (cfr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (ch : OrdinaryRibbonGridCuts H M p w) (chr : OrdinaryRibbonGridCuts (rotate H) M p w)
    {j t : ℕ} (hj : 0 < j) (ht : 0 < t) (hjt : j + t < M) (q : Fin (w + 1)) :
    let f := oneTailOriginalRead F hF hNF
    let h := oneTailOriginalRead H hH hNH
    oneTailMarkedEdge (h false) p w j t q + oneTailMarkedEdge (h true) p w j t q =
      oneTailMarkedEdge (f false) p w j t q + oneTailMarkedEdge (f true) p w j t q := by
  intro f h
  have hf : OrdinaryRibbonGridCuts (f false).diagram M p w := cf
  have hf' : OrdinaryRibbonGridCuts (f true).diagram M p w := cfr
  have hh : OrdinaryRibbonGridCuts (h false).diagram M p w := ch
  have hh' : OrdinaryRibbonGridCuts (h true).diagram M p w := chr
  have hpair : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hs (f false).top (f true).top (h false).top (h true).top
  rw [← ordinary_one_tail_marked_projection (h false) hN hp hh hj ht hjt,
    ← ordinary_one_tail_marked_projection (h true) hN hp hh' hj ht hjt,
    ← ordinary_one_tail_marked_projection (f false) hN hp hf hj ht hjt,
    ← ordinary_one_tail_marked_projection (f true) hN hp hf' hj ht hjt]
  apply Matrix.ext
  intro i k
  let ql := strideWindow (one_tail_band_bound hN hp (show j < M by omega)) k
  let qr := strideWindow (one_tail_band_bound hN hp hjt) i
  have he := congrArg (fun Q : Whole => rawLetterDerivation (t * p + q.val) (Q qr ql)) hpair
  simpa only [matrixDerivative, Matrix.map_apply, Matrix.submatrix_apply, Matrix.add_apply,
    map_add, ql, qr] using he

private theorem one_tail_profile_flag_cut {r a : ℕ} (P : Profile r)
    (hP : P.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hc : HasSquareCutBefore (rowPos (profileBetaDiagram P)) (colPos (profileBetaDiagram P)) a) :
    HasSquareCutBefore (fun i => (wholeProperRows P hP i).val)
      (fun i => (wholeProperCols P hP i).val) a := by
  intro i
  have hr := rowPos_cast (profileBetaDiagram P) i
  have hcol := colPos_cast (profileBetaDiagram P) i
  change (rowPos (profileBetaDiagram P) i : ℤ) =
    wholeProperRowFlags P i - P.zeta (Fin.last r) at hr
  change (colPos (profileBetaDiagram P) i : ℤ) =
    wholeProperColFlags P i - P.zeta (Fin.last r) at hcol
  rw [P.zeta_last, sub_zero] at hr hcol
  have hR : (wholeProperRows P hP i).val = rowPos (profileBetaDiagram P) i :=
    Int.ofNat_inj.mp ((whole_proper_row_int P hP i).trans hr.symm)
  have hC : (wholeProperCols P hP i).val = colPos (profileBetaDiagram P) i :=
    Int.ofNat_inj.mp ((whole_proper_col_int P hP i).trans hcol.symm)
  change (wholeProperRows P hP i).val < a ↔ (wholeProperCols P hP i).val < a
  rw [hR, hC]
  exact hc i

/-- The two true cuts select the same ordered indices from independently
listed flags. Their physical restriction is an increasing weak square
with exactly the original row and column incidence. -/
theorem one_tail_matched_weak_window {r a : ℕ}
    (rows cols : Fin r → Fin (N + 1)) (hrows : StrictAnti rows) (hcols : StrictAnti cols)
    (hfeas : ∀ i, cols i ≤ rows i) (hw : a + (w + 1) ≤ N + 1)
    (hleft : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) a)
    (hright : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (a + (w + 1))) :
    ∃ (k : ℕ) (B : BiasBoard w k), ∀ x : Fin (w + 1),
      (strideWindow hw x ∈ Set.range rows ↔ x ∈ Set.range B.rows) ∧
      (strideWindow hw x ∈ Set.range cols ↔ x ∈ Set.range B.cols) := by
  let S := Finset.univ.filter (fun i : Fin r => a ≤ (rows i).val ∧
    (rows i).val < a + (w + 1))
  let es := S.orderEmbOfFin rfl
  let ix (i : Fin S.card) := es i.rev
  have hR (i : Fin r) : i ∈ S ↔ a ≤ (rows i).val ∧ (rows i).val < a + (w + 1) := by
    simp [S]
  have hC (i : Fin r) : i ∈ S ↔ a ≤ (cols i).val ∧ (cols i).val < a + (w + 1) :=
    (hR i).trans (and_congr (row_col_from_cut_iff hleft i) (hright i))
  have mem (i : Fin S.card) : ix i ∈ S := Finset.orderEmbOfFin_mem S rfl i.rev
  let loc (f : Fin r → Fin (N + 1))
      (h : ∀ i, i ∈ S ↔ a ≤ (f i).val ∧ (f i).val < a + (w + 1))
      (i : Fin S.card) : Fin (w + 1) :=
    ⟨(f (ix i)).val - a, by have hb := ((h (ix i)).mp (mem i)).2; omega⟩
  have restore (f : Fin r → Fin (N + 1)) (h) (i : Fin S.card) :
      strideWindow hw (loc f h i) = f (ix i) := by
    apply Fin.ext
    change a + ((f (ix i)).val - a) = (f (ix i)).val
    exact Nat.add_sub_of_le ((h (ix i)).mp (mem i)).1
  have order (f : Fin r → Fin (N + 1)) (h) (ha : StrictAnti f) : StrictMono (loc f h) := by
    intro i j hij
    have he := Fin.lt_def.mp (ha (es.strictMono (Fin.rev_lt_rev.mpr hij)))
    change (f (ix i)).val < (f (ix j)).val at he
    have hi := congrArg Fin.val (restore f h i)
    have hj := congrArg Fin.val (restore f h j)
    change a + (loc f h i).val = (f (ix i)).val at hi
    change a + (loc f h j).val = (f (ix j)).val at hj
    exact Fin.lt_def.mpr (by omega)
  let B : BiasBoard w S.card :=
    ⟨loc rows hR, loc cols hC, order rows hR hrows, order cols hC hcols, fun i => by
      have hr := congrArg Fin.val (restore rows hR i)
      have hc := congrArg Fin.val (restore cols hC i)
      change a + (loc rows hR i).val = (rows (ix i)).val at hr
      change a + (loc cols hC i).val = (cols (ix i)).val at hc
      have he := Fin.le_def.mp (hfeas (ix i))
      exact Fin.le_def.mpr (by omega)⟩
  have range (f : Fin r → Fin (N + 1)) (h) (x : Fin (w + 1)) :
      strideWindow hw x ∈ Set.range f ↔ x ∈ Set.range (loc f h) := by
    constructor
    · rintro ⟨i, hi⟩
      have he := congrArg Fin.val hi
      change (f i).val = a + x.val at he
      have his : i ∈ S := (h i).mpr ⟨by omega, by have := x.isLt; omega⟩
      have hir : i ∈ Set.range es := by
        rw [Finset.range_orderEmbOfFin]
        exact his
      obtain ⟨j, hj⟩ := hir
      refine ⟨j.rev, ?_⟩
      have hk : ix j.rev = i := by simpa only [ix, Fin.rev_rev] using hj
      have hval := congrArg Fin.val ((restore f h j.rev).trans (congrArg f hk))
      change a + (loc f h j.rev).val = (f i).val at hval
      exact Fin.ext (by omega)
    · rintro ⟨i, rfl⟩
      exact ⟨ix i, (restore f h i).symm⟩
  exact ⟨S.card, B, fun x => ⟨range rows hR x, range cols hC x⟩⟩

/-- Extract the two real local square boards of an original read. Both
retain every actual flag in their own true cuts, with the same inherited
normalizer. No weak feasibility or local board is supplied by the caller. -/
theorem ordinary_one_tail_actual_local_read (D : NoTailRead N)
    (hN : N + 1 = M * p + w) (hp : w < p)
    (hc : OrdinaryRibbonGridCuts D.diagram M p w) {j : ℕ} (hj : 0 < j) (hjM : j < M) :
    let h₀ : 0 + (w + 1) ≤ N + 1 := by
      simpa only [Nat.zero_mul] using one_tail_band_bound hN hp (j := 0) (by omega)
    let hj' := one_tail_band_bound hN hp hjM
    let P := (cellProfile D.diagram).2
    ∃ (m n : ℕ) (L : BiasLocalRead w m n),
      (∀ x : Fin (w + 1),
        (strideWindow h₀ x ∈ Set.range (wholeProperRows P D.top) ↔ x ∈ Set.range L.cap.rows) ∧
        (strideWindow h₀ x ∈ Set.range (wholeProperCols P D.top) ↔ x ∈ Set.range L.cap.cols)) ∧
      (∀ x : Fin (w + 1),
        (strideWindow hj' x ∈ Set.range (wholeProperRows P D.top) ↔ x ∈ Set.range L.head.rows) ∧
        (strideWindow hj' x ∈ Set.range (wholeProperCols P D.top) ↔ x ∈ Set.range L.head.cols)) ∧
      oneTailBand D p w j = L.normalizedHead ordinaryPhysicalBiasEval := by
  intro h₀ hj' P
  let r := wholeProperRows P D.top
  let c := wholeProperCols P D.top
  have hR : StrictAnti r := by
    intro i k hi
    have hr := P.xi_strictAnti (show i.succ < k.succ from by
      have h := Fin.lt_def.mp hi
      exact Fin.lt_def.mpr (by simpa only [Fin.val_succ] using Nat.add_lt_add_right h 1))
    have hri := whole_proper_row_int P D.top i
    have hrk := whole_proper_row_int P D.top k
    change ((r i).val : ℤ) = P.xi i.succ at hri
    change ((r k).val : ℤ) = P.xi k.succ at hrk
    exact Fin.lt_def.mpr (by omega)
  have hC : StrictAnti c := by
    intro i k hi
    have hr := P.zeta_strictAnti (show i.castSucc < k.castSucc from Fin.lt_def.mpr
      (Fin.lt_def.mp hi))
    have hci := whole_proper_col_int P D.top i
    have hck := whole_proper_col_int P D.top k
    change ((c i).val : ℤ) = P.zeta i.castSucc at hci
    change ((c k).val : ℤ) = P.zeta k.castSucc at hck
    exact Fin.lt_def.mpr (by omega)
  have hfeas (i) : c i ≤ r i := by
    have h := P.zeta_le_xi_succ i
    have hr := whole_proper_row_int P D.top i
    have hcol := whole_proper_col_int P D.top i
    change ((r i).val : ℤ) = P.xi i.succ at hr
    change ((c i).val : ℤ) = P.zeta i.castSucc at hcol
    exact Fin.le_def.mpr (by omega)
  have hzero : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) 0 := by
    intro i
    simp
  have hR₀ : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) (w + 1) := by
    apply one_tail_profile_flag_cut P D.top
    change HasPhysicalSquareCutBefore D.diagram (w + 1)
    simpa only [Nat.zero_mul, Nat.zero_add] using hc.2 0 (by omega)
  have hLj := one_tail_profile_flag_cut P D.top (hc.1 j hj hjM.le)
  have hRj : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val)
      (j * p + (w + 1)) := by
    apply one_tail_profile_flag_cut P D.top
    change HasPhysicalSquareCutBefore D.diagram (j * p + (w + 1))
    simpa only [Nat.add_assoc] using hc.2 j hjM
  obtain ⟨m, A, hA⟩ := one_tail_matched_weak_window r c hR hC hfeas h₀ hzero
    (by simpa only [Nat.zero_add] using hR₀)
  obtain ⟨n, B, hB⟩ := one_tail_matched_weak_window r c hR hC hfeas hj' hLj hRj
  have ha : ∀ i, A.cols i ≠ 0 := by
    intro i hi
    obtain ⟨k, hk⟩ := (hA 0).2.mpr ⟨i, hi⟩
    exact whole_proper_cols_ne_zero P D.top k (hk.trans (Fin.ext rfl))
  let L : BiasLocalRead w m n := ⟨A, B, ha⟩
  refine ⟨m, n, L, hA, hB, ?_⟩
  rw [one_tail_band_eq D hj']
  exact ordinary_driver_window_of_whole_flags r c (wholeProperInverse P)
    (whole_proper_cols_ne_zero P D.top) (j * p)
    (whole_proper_inverse_laws P D.top).1 (whole_proper_inverse_laws P D.top).2
    h₀ hj' hR₀ hLj hRj L (fun x => (hA x).1) (fun x => (hA x).2)
    (fun x => (hB x).1) (fun x => (hB x).2)

/-- Every original marked top corner, on either side, is a negative monic
response or a genuine vacancy. This is the physical input to the paired
inventory, also when the candidate mate head was not yet recognized. -/
theorem ordinary_one_tail_band_top_response (D : NoTailRead N)
    (hN : N + 1 = M * p + w) (hw : 0 < w) (hp : w < p)
    (hc : OrdinaryRibbonGridCuts D.diagram M p w) {j : ℕ} (hj : 0 < j) (hjM : j < M) :
    OrdinaryPositiveCorner w (oneTailBand D p w j 0 (Fin.last w)) := by
  obtain ⟨_, _, L, _, _, hQ⟩ := ordinary_one_tail_actual_local_read D hN hp hc hj hjM
  rw [hQ]
  exact ordinary_physical_full_width_response hw L

private theorem one_tail_cap_left_rect {K : Type*} [CommRing K]
    (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    (A * B).submatrix Fin.castSucc id = A.submatrix Fin.castSucc id * B := by
  apply Matrix.ext
  intro i j
  rfl

private theorem one_tail_cap_slice_mul {K : Type*} [CommRing K]
    (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (ha : ∀ i : Fin w, A i.castSucc (Fin.last w) = 0) :
    A.submatrix Fin.castSucc id * B =
      A.submatrix Fin.castSucc Fin.castSucc * B.submatrix Fin.castSucc id := by
  apply Matrix.ext
  intro i j
  change (∑ k : Fin (w + 1), A i.castSucc k * B k j) =
    ∑ k : Fin w, A i.castSucc k.castSucc * B k.castSucc j
  rw [Fin.sum_univ_castSucc, ha i, zero_mul, add_zero]

/-- The physical terminal derivative keeps the initial cap inclusive and
takes only the proper output rows at the far end. It retains both moving
terms in the rectangular frame of `eq:asymmetric-bit-allocations-ECap`. -/
noncomputable def oneTailRectCapEdge (T W B₀ Bₘ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    Matrix (Fin w) (Fin (w + 1)) CohField :=
  let B := Bₘ.submatrix Fin.castSucc Fin.castSucc
  let U := W.submatrix Fin.castSucc id
  B * T.submatrix Fin.castSucc id * B₀ + B * U - U * B₀

private theorem one_tail_rect_cap_projection
    (T W B₀ Bₘ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hlast : ∀ i : Fin w, Bₘ i.castSucc (Fin.last w) = 0) :
    (pathEdge T W B₀ Bₘ).submatrix Fin.castSucc id = oneTailRectCapEdge T W B₀ Bₘ := by
  change (Bₘ * T * B₀).submatrix Fin.castSucc id + (Bₘ * W).submatrix Fin.castSucc id -
    (W * B₀).submatrix Fin.castSucc id = _
  rw [one_tail_cap_left_rect (Bₘ * T) B₀, one_tail_cap_left_rect Bₘ T,
    one_tail_cap_left_rect Bₘ W, one_tail_cap_left_rect W B₀,
    one_tail_cap_slice_mul Bₘ T hlast, one_tail_cap_slice_mul Bₘ W hlast]
  rfl

/-- The exact far-cap observer on the actual original pair. Padding is
only an index device: its terminal input is proved zero, and the result
uses the true `w` proper output rows and the full `w+1` initial inputs.
The raw is `h_(M*p+q)`, with `q<w`, never the whole top raw. -/
theorem ordinary_one_tail_original_far_cap_edge {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = M * p + w) (hp : w < p) (hM : 0 < M)
    (cf : OrdinaryRibbonGridCuts F M p w) (cfr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (ch : OrdinaryRibbonGridCuts H M p w) (chr : OrdinaryRibbonGridCuts (rotate H) M p w)
    (q : Fin w) :
    let ℓ := M * p
    let hl : 0 + (w + 1) ≤ N + 1 + 1 := by omega
    let hr : 0 + ℓ + (w + 1) ≤ N + 1 + 1 := by omega
    let hFT := one_tail_original_top hF hNF
    let hHT := one_tail_original_top hH hNH
    let A := (cellProfile F).2
    let B := (cellProfile H).2
    let read (Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) CohField) :=
      let J₀ := Q.submatrix (strideWindow hl) (strideWindow hl)
      let Jₘ := Q.submatrix (strideWindow hr) (strideWindow hr)
      let W := Shields.toeplitzLower
        (columnCoefficients (Jₘ *ᵥ Pi.single q.castSucc 1)) (w + 1)
      oneTailRectCapEdge (ordinaryStrideShift CohField (w + 1) q.val) W J₀ Jₘ
    read (paddedWholeCoframeCap B hHT).normalized +
        read (paddedWholeCoframeCap B.rotate ((profile_rotate_top B).trans hHT)).normalized =
      read (paddedWholeCoframeCap A hFT).normalized +
        read (paddedWholeCoframeCap A.rotate ((profile_rotate_top A).trans hFT)).normalized := by
  intro ℓ hl hr hFT hHT A B read
  have hℓ : 0 < ℓ := Nat.mul_pos hM (by omega)
  let u : Fin (N + 1 + 1) := ⟨ℓ + q.val, by have := q.isLt; omega⟩
  have hu : 0 < u.val := by change 0 < ℓ + q.val; omega
  have hu' : strideWindow hr q.castSucc = u := by
    apply Fin.ext
    change 0 + ℓ + q.val = ℓ + q.val
    rw [Nat.zero_add]
  have hb {D : Diagram} (hD : IsConnectedSkew D)
      (hT : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ))
      (cD : OrdinaryRibbonGridCuts D M p w) (cDr : OrdinaryRibbonGridCuts (rotate D) M p w) :
      PaddedEdgeFlagCuts (cellProfile D).2 hT 0 (0 + ℓ + (w + 1)) ℓ ∧
      PaddedEdgeFlagCuts (cellProfile D).2.rotate ((profile_rotate_top _).trans hT)
        0 (0 + ℓ + (w + 1)) ℓ := by
    have cut {r : ℕ} (P : Profile r) (hP : P.xi 0 = ((N + 1 : ℕ) : ℤ))
        (h : HasSquareCutBefore (rowPos (profileBetaDiagram P))
          (colPos (profileBetaDiagram P)) ℓ) :
        PaddedEdgeFlagCuts P hP 0 (0 + ℓ + (w + 1)) ℓ := by
      refine ⟨fun i => by simp, fun i => ?_, one_tail_profile_flag_cut P hP h⟩
      have hR := (wholeProperRows P hP i).isLt
      have hC := (wholeProperCols P hP i).isLt
      have hcut : 0 + ℓ + (w + 1) = N + 1 + 1 := by omega
      rw [hcut]
      exact iff_of_true (hR.trans (Nat.lt_succ_self _)) (hC.trans (Nat.lt_succ_self _))
    have hD' := cDr.1 M hM le_rfl
    change HasSquareCutBefore (rowPos (profileBetaDiagram (cellProfile (rotate D)).2))
      (colPos (profileBetaDiagram (cellProfile (rotate D)).2)) ℓ at hD'
    rw [cellProfile_rotate hD] at hD'
    exact ⟨cut _ hT (cD.1 M hM le_rfl), cut _ _ hD'⟩
  obtain ⟨hA, hAr⟩ := hb hF hFT cf cfr
  obtain ⟨hB, hBr⟩ := hb hH hHT ch chr
  have hs' : A.schur = B.schur := by
    simpa only [cellSchur_of_isConnectedSkew hF, cellSchur_of_isConnectedSkew hH] using hs
  have hE := padded_balanced_adjacent_of_original A B hFT hHT hs' u hu q.val rfl
    hl hr hA hAr hB hBr
  let Old (Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) CohField) :=
    pathEdge (ordinaryStrideShift CohField (w + 1) q.val)
      (Shields.toeplitzLower (fun k => columnCoefficients (Q *ᵥ Pi.single u 1) (ℓ + k)) (w + 1))
      (Q.submatrix (strideWindow hl) (strideWindow hl))
      (Q.submatrix (strideWindow hr) (strideWindow hr))
  have hOld {r : ℕ} (P : Profile r) (hP : P.xi 0 = ((N + 1 : ℕ) : ℤ)) :
      (Old (paddedWholeCoframeCap P hP).normalized).submatrix Fin.castSucc id =
        read (paddedWholeCoframeCap P hP).normalized := by
    let Q := (paddedWholeCoframeCap P hP).normalized
    have heq : strideWindow hr (Fin.last w) = Fin.last (N + 1) := by
      apply Fin.ext
      change 0 + ℓ + w = N + 1
      omega
    have htake := one_tail_actual_connection Q hr q.castSucc
    dsimp only at htake
    rw [hu'] at htake
    conv at htake =>
      lhs
      simp only [Nat.zero_add]
    change (Old Q).submatrix Fin.castSucc id = read Q
    dsimp only [Old, read]
    rw [htake]
    apply one_tail_rect_cap_projection
    intro i
    rw [Matrix.submatrix_apply, heq]
    exact padded_whole_normalized_last_input P hP _
  change Old (paddedWholeCoframeCap B hHT).normalized +
      Old (paddedWholeCoframeCap B.rotate ((profile_rotate_top B).trans hHT)).normalized =
    Old (paddedWholeCoframeCap A hFT).normalized +
      Old (paddedWholeCoframeCap A.rotate ((profile_rotate_top A).trans hFT)).normalized at hE
  have hrect := congrArg
    (fun Q : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField => Q.submatrix Fin.castSucc id) hE
  change (Old (paddedWholeCoframeCap B hHT).normalized).submatrix Fin.castSucc id +
      (Old (paddedWholeCoframeCap B.rotate
        ((profile_rotate_top B).trans hHT)).normalized).submatrix Fin.castSucc id =
    (Old (paddedWholeCoframeCap A hFT).normalized).submatrix Fin.castSucc id +
      (Old (paddedWholeCoframeCap A.rotate
        ((profile_rotate_top A).trans hFT)).normalized).submatrix Fin.castSucc id at hrect
  rw [hOld B hHT, hOld B.rotate, hOld A hFT, hOld A.rotate] at hrect
  exact hrect

/-- The original paired comparison on each actual marked band; at grid
zero this is the inclusive true cap sum needed by the live references. -/
theorem ordinary_one_tail_original_band_pair {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = M * p + w) (hp : w < p) {j : ℕ} (hjM : j < M) :
    let f := oneTailOriginalRead F hF hNF
    let h := oneTailOriginalRead H hH hNH
    oneTailBand (h false) p w j + oneTailBand (h true) p w j =
      oneTailBand (f false) p w j + oneTailBand (f true) p w j := by
  intro f h
  have qpair : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hs (f false).top (f true).top (h false).top (h true).top
  have hJ := one_tail_band_bound hN hp hjM
  rw [one_tail_band_eq _ hJ, one_tail_band_eq _ hJ, one_tail_band_eq _ hJ,
    one_tail_band_eq _ hJ]
  apply Matrix.ext
  intro i k
  exact congrArg (fun Q : Whole => Q (strideWindow hJ i) (strideWindow hJ k)) qpair

/-- The top inventory on any actual interior marked band follows from the
original paired matrix and the four actually extracted weak boards. This
includes a nonspanning source or mate and assumes no placement in either
mate direction. -/
theorem ordinary_one_tail_original_top_inventory {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = M * p + w) (hw : 0 < w) (hp : w < p)
    (cf : OrdinaryRibbonGridCuts F M p w) (cfr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (ch : OrdinaryRibbonGridCuts H M p w) (chr : OrdinaryRibbonGridCuts (rotate H) M p w)
    {j : ℕ} (hj : 0 < j) (hjM : j < M) :
    let corner (D : NoTailRead N) := oneTailBand D p w j 0 (Fin.last w)
    let f := oneTailOriginalRead F hF hNF
    let h := oneTailOriginalRead H hH hNH
    (corner (h false) = corner (f false) ∧ corner (h true) = corner (f true)) ∨
      (corner (h false) = corner (f true) ∧ corner (h true) = corner (f false)) := by
  intro corner f h
  have hPair := ordinary_one_tail_original_band_pair hF hH hs hNF hNH hN hp hjM
  have hpq : corner (h false) + corner (h true) = corner (f false) + corner (f true) :=
    congrArg (fun Q : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField => Q 0 (Fin.last w)) hPair
  exact ordinary_positive_corner_inventory
    (ordinary_one_tail_band_top_response (h false) hN hw hp ch hj hjM)
    (ordinary_one_tail_band_top_response (h true) hN hw hp chr hj hjM)
    (ordinary_one_tail_band_top_response (f false) hN hw hp cf hj hjM)
    (ordinary_one_tail_band_top_response (f true) hN hw hp cfr hj hjM) hpq

end Driver

section Cap

private theorem one_tail_XY_translate {D : Diagram} (hD : IsConnectedSkew D)
    (v : ℤ × ℤ) {k : ℤ} (hk : 0 ≤ k) (hkw : k ≤ (span D : ℤ)) :
    Xw (translate v D) k = Xw D k ∧ Yw (translate v D) k = Yw D k := by
  by_cases h0 : k = 0
  · subst k
    simp only [Xw_zero, Yw_zero, and_self]
  by_cases he : k = (span D : ℤ)
  · subst k
    have hsp := span_pos hD
    have htr := span_pos (isConnectedSkew_translate v hD)
    have hx := Xw_span htr
    have hy := Yw_span htr
    rw [span_translate] at hx hy
    exact ⟨hx.trans (Xw_span hsp).symm, hy.trans (Yw_span hsp).symm⟩
  have h1 : 1 ≤ k := by omega
  have hlt : k < (span D : ℤ) := by omega
  have hlt' : k < (span (translate v D) : ℤ) := by rwa [span_translate]
  rw [Xw_of_mem h1 hlt', Xw_of_mem h1 hlt, Yw_of_mem h1 hlt', Yw_of_mem h1 hlt]
  exact ⟨wordB_translate hD v h1 hlt, wordA_translate hD v h1 hlt⟩

/-- The one-sided source end words specify the actual terminal input of each
own cap. The forward cap retains `w` and has no output there; the turned
cap has no terminal row. The latter does not require its output at `w`
to be absent. -/
theorem ordinary_one_tail_source_cap_words {F : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hs : s < χ.ω.widthZ) :
    Xw F χ.ω.width = 1 ∧ Yw F χ.ω.width = 0 ∧ Xw (rotate F) χ.ω.width = 0 := by
  have hl : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hl.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hD := hχ.1.1
  have hparent : IsConnectedSkew (χ.ω.compose χ.D) := hl.1.isConnectedSkew_compose hD
  have hmark := hl.nonemptyMark.2.1
  have hw : 0 < χ.ω.width := hl.1.width_pos_of_nonempty hW
  have hWZ : (span χ.ω.W : ℤ) = χ.ω.widthZ := rfl
  have hz : 0 ≤ χ.ω.widthZ := by have := hl.width_pos; omega
  have hd := (ordinary_source_marked_square_cuts hl hp hD).1
  have hdZ : χ.ω.widthZ ≤ (span (χ.ω.compose χ.D) : ℤ) := by
    change (χ.ω.width : ℤ) ≤ _
    exact_mod_cast hd.le
  have hdrZ : χ.ω.widthZ ≤ (span (rotate (χ.ω.compose χ.D)) : ℤ) := by
    rwa [span_rotate]
  obtain ⟨v, hF⟩ := hχ.2.1
  have hfor := ordinary_first_mark_closed_words hl hHH hp hph hD
    (k := χ.ω.widthZ) hz le_rfl
  have hrev := (ordinary_turned_first_mark_closed_words hl hHH hp hph hD
    (k := 0) le_rfl hz).1
  have hx : Xw χ.ω.W χ.ω.widthZ = 1 := by rw [← hWZ]; exact Xw_span (span_pos hmark)
  have hy : Yw χ.ω.W χ.ω.widthZ = 0 := by rw [← hWZ]; exact Yw_span (span_pos hmark)
  have hs' : χ.ω.widthZ ≠ s := ne_of_gt hs
  rw [hx, hy, ite_eq_right hs', sub_zero] at hfor
  simp only [sub_zero, Yw_zero, ite_true, sub_self] at hrev
  have hf := one_tail_XY_translate hparent v hz hdZ
  have hr := one_tail_XY_translate (isConnectedSkew_rotate hparent) (-v) hz hdrZ
  rw [hF, rotate_translate_eq]
  exact ⟨hf.1.trans hfor.1, hf.2.trans hfor.2, hr.1.trans hrev⟩

private theorem one_tail_absent_cap_row {D : Diagram} (hD : IsConnectedSkew D) {w : ℕ}
    (hx : Xw D w = 0) :
    directedMarkedCapSlope D w = 0 := by
  apply directed_marked_cap_slope_zero_of_absent_row
  intro i he
  let P := (cellProfile D).2
  have hi := rowPos_cast (profileBetaDiagram P) i.val
  change (rowPos (profileBetaDiagram P) i.val : ℤ) = P.xi i.val.succ - P.zeta (Fin.last _) at hi
  change rowPos (profileBetaDiagram P) i.val = w at he
  rw [he, P.zeta_last, sub_zero] at hi
  have hm : (w : ℤ) ∈ betaX D := by
    change (w : ℤ) ∈ Finset.univ.image P.xi
    exact Finset.mem_image.mpr ⟨i.val.succ, Finset.mem_univ _, hi.symm⟩
  have hword := ((SkewRibbonPeriod.mem_betaX_iff_Xw hD (w : ℤ)).mp hm).2.2
  rw [hx] at hword
  omega

/-- Exact original affine-cap eligibility at a one-sided source. Both mate
end cuts are earned from the original source. The full polynomial product
agrees through the inclusive physical width, and the actual two mate slopes
have zero product there, even if neither mate slope vanishes separately. -/
theorem ordinary_one_tail_original_cap_product {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hwhole : cellSchur F = cellSchur H) {s : ℤ}
    (hph : χ.ω.IsPhases s 0) (hs : s < χ.ω.widthZ)
    (α : markedCapLowerField χ.ω.width) :
    let w := χ.ω.width
    let d (D : Diagram) := directedMarkedCapSlope D w
    let c (D : Diagram) := ordinaryRawCoframe α (directedMarkedCapCenter D w α) (d D)
    d (rotate F) = 0 ∧ (∀ k ≤ w, (c F * c (rotate F)).coeff k = (c H * c (rotate H)).coeff k) ∧
      (∀ k ≤ w, (d H * d (rotate H)).coeff k = 0) := by
  intro w d c
  obtain ⟨hM, hw, hp, hFspan, hHspan, cf, cfr, ch, chr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hwhole
  have hF := isConnectedSkew_of_isSourceMinimal hχ
  have hpr : 0 < χ.ω.period.toNat := by omega
  have hpos := Nat.mul_pos (show 0 < span χ.D by omega) hpr
  have hwF : w < span F := by change χ.ω.width < span F; omega
  have hwH : w < span H := by change χ.ω.width < span H; omega
  have hwFr : w < span (rotate F) := by rwa [span_rotate]
  have hwHr : w < span (rotate H) := by rwa [span_rotate]
  have z (D : Diagram) (hD : IsConnectedSkew D) (hh : w < span D)
      (cut : OrdinaryRibbonGridCuts D (span χ.D) χ.ω.period.toNat w) : hwd D w = 1 := by
    apply (physical_square_cut_after_iff_word_height hD hh).mp
    simpa only [Nat.zero_mul, Nat.zero_add] using cut.2 0 (show 0 < span χ.D by omega)
  have hpc : ∀ k ≤ w, (c F * c (rotate F)).coeff k = (c H * c (rotate H)).coeff k :=
    inclusive_actual_affine_cap_product hF hH hwhole hw hwF (z F hF hwF cf)
      (z (rotate F) (isConnectedSkew_rotate hF) hwFr cfr) (z H hH hwH ch)
      (z (rotate H) (isConnectedSkew_rotate hH) hwHr chr) α
  have hz : d (rotate F) = 0 :=
    one_tail_absent_cap_row (isConnectedSkew_rotate hF)
      (ordinary_one_tail_source_cap_words hχ hW hHH hph hs).2.2
  refine ⟨hz, hpc, fun k hk => ?_⟩
  have eq := congrArg (fun P : Polynomial (markedCapLowerField w) => P.coeff 2) (hpc k hk)
  change ((ordinaryRawCoframe α (directedMarkedCapCenter F w α) (d F) *
    ordinaryRawCoframe α (directedMarkedCapCenter (rotate F) w α) (d (rotate F))).coeff k).coeff 2 =
    ((ordinaryRawCoframe α (directedMarkedCapCenter H w α) (d H) *
    ordinaryRawCoframe α (directedMarkedCapCenter (rotate H) w α)
      (d (rotate H))).coeff k).coeff 2 at eq
  rw [ordinary_raw_product_quadratic, ordinary_raw_product_quadratic, hz, mul_zero,
    Polynomial.coeff_zero] at eq
  exact eq.symm

end Cap

section SourceWords

/-- Both HH contact flags are actual retained flags of the full live mark.
Use the two literal initial cap reads at coarse port zero, including either
extreme contact. -/
theorem ordinary_source_hh_live_contacts {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hHH : ω.case = .a)
    (hf : 2 ≤ ω.period) {s t : ℤ} (hph : ω.IsPhases s t) :
    Xw ω.W s = 1 ∧ Yw ω.W t = 1 := by
  have hlow := (ordinary_first_mark_closed_words hω hHH hf hph hD
    (k := s) (by have := hph.1; omega) hph.2.1).1
  have hhigh := (ordinary_turned_first_mark_closed_words hω hHH hf hph hD
    (k := t) hph.2.2.1 hph.2.2.2.1.le).1
  have hfPort := congrArg Prod.fst (hω.ports_a hD hHH hph 0 le_rfl (by omega))
  have hr := isConnectedSkew_rotate hD
  have hHHT : ω.rotate.case = .a := by simp [MarkedInner.rotate_case, hHH, AttachCase.rotate]
  have hrPort := congrArg Prod.fst (hω.rotate.ports_a hr hHHT (hω.isPhases_rotate hph)
    0 le_rfl (by omega))
  simp only [hHH, hHHT, portDecode, zero_mul, zero_add, Xw_zero] at hfPort hrPort
  rw [MarkedInner.rotate_compose hD.2.1 ω] at hrPort
  rw [hfPort, ite_eq_left rfl] at hlow
  rw [hrPort, ite_eq_left rfl] at hhigh
  exact ⟨by omega, by omega⟩

/-- The actual native marked driver has exactly the full marked flags at
a live ribbon bit; at the other bit it deletes just the two true contact
flags. The formulas include `c = 0`, where the nonvariable input reads
the upper native window, not the ordinary positive-residue branch. -/
theorem ordinary_source_interior_driver_words {F : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t j c : ℤ}
    (hph : χ.ω.IsPhases s t) (hj : 0 < j) (hjM : j < span χ.D)
    (hc : 0 ≤ c) (hcw : c ≤ χ.ω.widthZ) :
    Xw F (j * χ.period + c) = Xw χ.ω.W c - (if c = s then 1 - Xw χ.D j else 0) ∧
      Yw F (j * χ.period + c) = Yw χ.ω.W c - (if c = t then 1 - Xw χ.D j else 0) := by
  let ω := χ.ω
  let A := ω.compose χ.D
  let p := ω.period
  let m : ℤ := span χ.D
  have hD := hχ.1.1
  have hω : ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hkind : ω.case = .a := hHH
  have hA : IsConnectedSkew A := hω.1.isConnectedSkew_compose hD
  have hp : 2 ≤ p := by
    change 2 ≤ χ.ω.period
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hp₀ : 0 < p := by omega
  have hJP : 0 ≤ j * p := mul_nonneg hj.le hp₀.le
  have hspan : (span A : ℤ) = m * p + ω.widthZ := span_compose_Z hω.1 hD
  have hcp : c < p := hcw.trans_lt hω.width_lt_period
  have hAt : 1 ≤ j * p + c ∧ j * p + c < (span A : ℤ) := by
    rw [hspan]
    exact interior_pos hp₀ hω.width_lt_period (by omega) hjM hc hcw
  have hBase : ∀ k : ℤ, 0 ≤ k → k ≤ (span A : ℤ) →
      (k % p ∉ holesB ω.case s t → Xw A k = Xw ω.E (natPos p m k)) ∧
      (k % p ∉ holesA ω.case s t → Yw A k = Yw ω.E (natPos p m k)) :=
    hω.1.compose_native (Or.inr ⟨hW, hph⟩) hp hD
  have hmod : (j * p + c) % p = c := by
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hc hcp]
  have hnat : natPos p m (j * p + c) = if c = 0 then p else c :=
    SkewRibbonPeriod.natPos_block hp₀ (span_pos hD) (by omega) (by omega) hc hcp hAt.1
  have hports : (Xw A (j * p + s), Yw A (j * p + t)) = (Xw χ.D j, Yw χ.D j) := by
    simpa only [hkind, portDecode] using hω.ports_a hD hkind hph j hj.le hjM.le
  have hxPort : Xw A (j * p + s) = Xw χ.D j := congrArg Prod.fst hports
  have hyPort : Yw A (j * p + t) = Yw χ.D j := congrArg Prod.snd hports
  have hbits : Yw χ.D j = Xw χ.D j := by
    have hj₁ : 1 ≤ j := by omega
    rw [Xw_of_mem hj₁ hjM, Yw_of_mem hj₁ hjM]
    exact SkewRibbonPeriod.words_eq_of_ribbon hD hI hj₁ hjM
  have hcontact := ordinary_source_hh_live_contacts hω hD hHH hp hph
  have hxs : Xw χ.ω.W s = 1 := hcontact.1
  have hyt : Yw χ.ω.W t = 1 := hcontact.2
  have hlow := ordinary_first_mark_closed_words hω hHH hp hph hD hc hcw
  have hup := native_upper_mark_words hω hph (k := 0) le_rfl
    (by have := hω.width_pos; omega)
  dsimp only at hup
  simp only [hkind, reduceCtorEq, or_self, false_and, ite_false, sub_zero,
    not_false_eq_true, true_and, add_zero] at hup
  obtain ⟨v, hv⟩ := hχ.2.1
  have htr := one_tail_XY_translate hA v (by omega : 0 ≤ j * p + c) hAt.2.le
  change Xw F (j * p + c) = _ ∧ Yw F (j * p + c) = _
  have hvt : F = translate v A := hv
  rw [hvt, htr.1, htr.2]
  constructor
  · by_cases hcs : c = s
    · rw [hcs, hxPort, hxs, ite_eq_left rfl]
      ring
    rw [ite_eq_right hcs, sub_zero]
    have hn := (hBase _ (by omega) hAt.2.le).1
      (by simpa only [hmod, hkind, holesB, Finset.mem_singleton] using hcs)
    rw [hnat] at hn
    by_cases hc₀ : c = 0
    · rw [hc₀, ite_eq_left rfl] at hn
      rw [hc₀]
      exact hn.trans hup.1.symm
    · rw [ite_eq_right hc₀] at hn
      have hfirst := (hBase c hc (by omega)).1
        (by simpa only [Int.emod_eq_of_lt hc hcp, hkind, holesB, Finset.mem_singleton] using hcs)
      have he := SkewRibbonPeriod.natPos_block (j := 0) hp₀ (span_pos hD)
        le_rfl (by omega) hc hcp (by simp; omega)
      simp only [zero_mul, zero_add, ite_eq_right hc₀] at he
      rw [he] at hfirst
      exact hn.trans (hfirst.symm.trans (by simpa only [ite_eq_right hcs, sub_zero] using hlow.1))
  · by_cases hct : c = t
    · rw [hct, hyPort, hbits, hyt, ite_eq_left rfl]
      ring
    rw [ite_eq_right hct, sub_zero]
    have hn := (hBase _ (by omega) hAt.2.le).2
      (by simpa only [hmod, hkind, holesA, Finset.mem_singleton] using hct)
    rw [hnat] at hn
    by_cases hc₀ : c = 0
    · rw [hc₀, ite_eq_left rfl] at hn
      rw [hc₀]
      have he : (0 : ℤ) ≠ t := hc₀ ▸ hct
      rw [ite_eq_right he, add_zero] at hup
      exact hn.trans hup.2.symm
    · rw [ite_eq_right hc₀] at hn
      have hfirst := (hBase c hc (by omega)).2
        (by simpa only [Int.emod_eq_of_lt hc hcp, hkind, holesA, Finset.mem_singleton] using hct)
      have he := SkewRibbonPeriod.natPos_block (j := 0) hp₀ (span_pos hD)
        le_rfl (by omega) hc hcp (by simp; omega)
      simp only [zero_mul, zero_add, ite_eq_right hc₀] at he
      rw [he] at hfirst
      exact hn.trans (hfirst.symm.trans hlow.2)

end SourceWords

section Chart

private theorem one_tail_diagLo_sw {D : Diagram} (hD : IsConnectedSkew D) :
    diagLo D (minContent D) = (sw D).1 := by
  have hc : (sw D).2 - (sw D).1 = minContent D := content_sw hD.2.1
  have hl : diagLo D (minContent D) ≤ (sw D).1 := diagLo_le (sw_mem hD.2.1) hc
  have hu : (sw D).1 ≤ diagHi D (minContent D) := le_diagHi (sw_mem hD.2.1) hc
  exact le_antisymm hl (hu.trans_eq (MarkedInner.diagLo_eq_diagHi_minContent hD).symm)

private theorem one_tail_singleton_of_pin {H : Diagram} (hH : IsConnectedSkew H)
    {k : ℕ} (hk : k < span H) (hc : HasPhysicalSquareCutBefore H (k + 1)) :
    diagLo H (minContent H + k) = diagHi H (minContent H + k) := by
  have h := (physical_square_cut_after_iff_word_height hH hk).mp hc
  rw [hwd_eq_height hH (by omega) (by exact_mod_cast hk)] at h
  change diagHi H (minContent H + k) - diagLo H (minContent H + k) + 1 = 1 at h
  omega

/-- Once the original head and private words have returned, both splice
pins and all sampled ribbon pins come from the original grid. The full
recovered overlap is aligned by its actual southwest cell. The result
keeps the original specified mate and the exact cap-spliced inner. No
first-asymmetric-pair or no-double-zero assumption is needed here. -/
theorem ordinary_one_tail_chart_of_actual_words {n : ℕ} (hJ : JointPackage n)
    {F H U : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hH : IsConnectedSkew H) (hU : IsConnectedSkew U)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n + 1)
    {M p w : ℕ} (hM : 2 ≤ M) (hw : 0 < w) (hp : w < p)
    (hN : span H = M * p + w) (hUw : span U = w)
    (hc : OrdinaryRibbonGridCuts H M p w)
    {s t : ℤ} (hs₀ : 0 < s) (hsw : s ≤ w) (ht₀ : 0 ≤ t) (htw : t < w)
    (hlo : ∀ c : ℤ, 0 ≤ c → c ≤ w →
      Xw H c = Xw U c - (if c = s then 1 else 0) ∧ Yw H c = Yw U c)
    (hhi : ∀ c : ℤ, 0 ≤ c → c ≤ w →
      Xw H ((M : ℤ) * p + c) = Xw U c ∧
        Yw H ((M : ℤ) * p + c) = Yw U c - (if c = t then 1 else 0))
    (hheads : ∀ j : ℤ, 0 < j → j < M → ∀ c : ℤ, 0 ≤ c → c ≤ w →
      (Xw H (j * p + c) = Xw U c ∧ Yw H (j * p + c) = Yw U c) ∨
      (Xw H (j * p + c) = Xw U c - (if c = s then 1 else 0) ∧
        Yw H (j * p + c) = Yw U c - (if c = t then 1 else 0)))
    (hprivate : ∀ k : ℤ, 0 ≤ k → k ≤ (span H : ℤ) → (w : ℤ) < k % p →
      Xw H k = Xw H (k % p) ∧ Yw H k = Yw H (k % p)) :
    ∃ η : Chart, η.IsProperLegal ∧ η.IsChartOf H ∧ η.period = (p : ℤ) ∧
      η.ω.W = translate (sw H - sw U) U ∧ η.ω.case = .a ∧ η.ω.HasPhases s t ∧
      η.ω.E = livePinSplice H (minContent H + p - 1) (minContent H + (M : ℤ) * p - 1) ∧
      span η.D = M ∧ η.D.card = span η.D ∧ η.D.card < n + 1 ∧ η.ω.E.card < n + 1 ∧
      H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  let v := sw H - sw U
  let V := translate v U
  have hV : IsConnectedSkew V := isConnectedSkew_translate v hU
  have hVw : (span V : ℤ) = w := by
    change (span (translate v U) : ℤ) = _
    rw [span_translate, hUw]
  have hv : sw V = sw H := by
    change sw (translate v U) = _
    rw [sw_translate hU.2.1]
    dsimp only [v]
    abel
  have hVm : minContent V = minContent H := by
    rw [← content_sw hV.2.1, hv, content_sw hH.2.1]
  have hstart : diagLo H (minContent H) = diagLo V (minContent V) := by
    rw [one_tail_diagLo_sw hH, one_tail_diagLo_sw hV, hv]
  have hword (k : ℤ) (h₀ : 0 ≤ k) (h₁ : k ≤ (w : ℤ)) :
      Xw V k = Xw U k ∧ Yw V k = Yw U k :=
    one_tail_XY_translate hU v h₀ (by rwa [hUw])
  have hNZ : (span H : ℤ) = (M : ℤ) * p + w := by exact_mod_cast hN
  have hwZ : 0 < (w : ℤ) := by exact_mod_cast hw
  have hpZ : (w : ℤ) < p := by exact_mod_cast hp
  have hpa : diagLo H (minContent H + p - 1) = diagHi H (minContent H + p - 1) := by
    have h₀ : 0 < p := by omega
    have h₁ : p ≤ M * p := by
      simpa only [one_mul] using Nat.mul_le_mul_right p (show 1 ≤ M by omega)
    have he : (p - 1) + 1 = p := Nat.sub_add_cancel h₀
    have hg := hc.1 1 (by decide) (by omega)
    rw [Nat.one_mul] at hg
    have h := one_tail_singleton_of_pin hH (k := p - 1) (by omega) (by rwa [he])
    rw [Nat.cast_sub h₀, Nat.cast_one] at h
    simpa only [← add_sub_assoc] using h
  have hpb : diagLo H (minContent H + (M : ℤ) * p - 1) =
      diagHi H (minContent H + (M : ℤ) * p - 1) := by
    have h₀ : 0 < M * p := Nat.mul_pos (by omega) (by omega)
    have he : (M * p - 1) + 1 = M * p := Nat.sub_add_cancel h₀
    have h := one_tail_singleton_of_pin hH (k := M * p - 1) (by omega)
      (by rw [he]; exact hc.1 M (by omega) le_rfl)
    rw [Nat.cast_sub h₀, Nat.cast_one, Nat.cast_mul] at h
    simpa only [← add_sub_assoc] using h
  have hpins (j : ℤ) (hj : 0 ≤ j) (hjM : j < M) : hwd H (j * p + w) = 1 := by
    let i := j.toNat
    have he : (i : ℤ) = j := Int.toNat_of_nonneg hj
    have hi : i < M := by omega
    have hmul := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hb : i * p + w < span H := by omega
    have hc' : HasPhysicalSquareCutBefore H (i * p + w + 1) := hc.2 i hi
    have h := (physical_square_cut_after_iff_word_height hH hb).mp hc'
    simpa only [Nat.cast_add, Nat.cast_mul, he] using h
  have lo (c : ℤ) (h₀ : 0 ≤ c) (h₁ : c ≤ (w : ℤ)) :
      Xw H c = Xw V c - (if c = s then 1 else 0) ∧ Yw H c = Yw V c := by
    rw [(hword c h₀ h₁).1, (hword c h₀ h₁).2]
    exact hlo c h₀ h₁
  have up (c : ℤ) (h₀ : 0 ≤ c) (h₁ : c ≤ (w : ℤ)) :
      Xw H ((M : ℤ) * p + c) = Xw V c ∧
        Yw H ((M : ℤ) * p + c) = Yw V c - (if c = t then 1 else 0) := by
    rw [(hword c h₀ h₁).1, (hword c h₀ h₁).2]
    exact hhi c h₀ h₁
  have heads (j : ℤ) (hj : 0 < j) (hj' : j < M) (c : ℤ)
      (h₀ : 0 ≤ c) (h₁ : c ≤ (w : ℤ)) :
      (Xw H (j * p + c) = Xw V c ∧ Yw H (j * p + c) = Yw V c) ∨
      (Xw H (j * p + c) = Xw V c - (if c = s then 1 else 0) ∧
        Yw H (j * p + c) = Yw V c - (if c = t then 1 else 0)) := by
    rw [(hword c h₀ h₁).1, (hword c h₀ h₁).2]
    exact hheads j hj hj' c h₀ h₁
  have hfixed := ordinary_live_pinned_words_of_heads (by omega : 1 ≤ M) hpZ hwZ hNZ
    lo up heads hprivate
  obtain ⟨η, hη, hηH, hperiod, hW, hcase, hphase, hE, houter, hrib, hd, he⟩ :=
    ordinary_live_pinned_chart hH hV hM hwZ hpZ hVw hNZ hs₀ hsw ht₀ htw
      hVm hstart hpa hpb lo up hpins hfixed
  have hHn : H.card = n + 1 :=
    (SkewAreaInduction.card_eq_of_cellSchur_eq
      (isConnectedSkew_of_isSourceMinimal hχ) hH hs).symm.trans hn
  rw [hHn] at hd he
  exact ⟨η, hη, hηH, hperiod, hW, hcase, hphase, hE, houter, hrib, hd, he,
    prescribed_fiber_of_chart hJ hχ hs hn hH hη hηH⟩

end Chart

end SkewRestorationBash
