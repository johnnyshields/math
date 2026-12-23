/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsTerminalNative
import SkewRestorationBash.Exit.CellsTerminalProducts
import SkewRestorationBash.Exit.CellsIntrinsicColumns
import SkewRestorationBash.Exit.CellsRunAssembly

/-!
# The terminal block of a run is literally native

For the nodes `X_j = headWin H - headWin F` of a run whose terminal block `[w - L, w]` is a head of
width `L` of each read with strict cuts at its two ends and the words of a connected diagram `U_j`
(respectively `U_*`) of span `L`, the block of `X_j` is the conjugate of `Π_{U_j} - Π_{U_*}` by the
cap gauge (`ordinary_no_tail_actual_panel_inverse`).  With the energy of the run, equal corners and
the intrinsic products (`terminal_block_products`), `terminal_native_nodes` and
`intrinsic_eq_of_coframe` give `Π_{U_j} = Π_{U_*}`: the terminal block of every node is native, and
`X_j` kills the terminal interval.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Run

/-- **The block of a node is the conjugate of the intrinsic difference.** -/
theorem node_block_diff {F H : Diagram} {n p w L s g : ℕ} (hs : s + L = w)
    (hH : IsConnectedSkew H) (hF : IsConnectedSkew F)
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hfit : g * p + 0 + (w + 1) ≤ n + 1) (ha : 0 < g * p + s)
    (hgauge : ∀ k ≤ L, wholeCreationCoefficients (cellProfile H).2 hHT k =
      wholeCreationCoefficients (cellProfile F).2 hFT k)
    (hgH : wholeCreationCoefficients (cellProfile H).2 hHT 0 = 1)
    (cH₀ : HasPhysicalSquareCutBefore H (g * p + s))
    (cH₁ : HasPhysicalSquareCutBefore H (g * p + s + (L + 1)))
    (cF₀ : HasPhysicalSquareCutBefore F (g * p + s))
    (cF₁ : HasPhysicalSquareCutBefore F (g * p + s + (L + 1)))
    {U V : Diagram} (hU : IsConnectedSkew U) (hUs : span U = L)
    (hV : IsConnectedSkew V) (hVs : span V = L)
    (hUw : ∀ k : ℕ, k ≤ L → Xw H ((g * p + s + k : ℕ) : ℤ) = Xw U k ∧
      Yw H ((g * p + s + k : ℕ) : ℤ) = Yw U k)
    (hVw : ∀ k : ℕ, k ≤ L → Xw F ((g * p + s + k : ℕ) : ℤ) = Xw V k ∧
      Yw F ((g * p + s + k : ℕ) : ℤ) = Yw V k) :
    let hU' : (cellProfile U).2.xi 0 = (L : ℤ) := by
      rw [← SkewRibbonPeriod.span_eq_xi_zero hU, hUs]
    let hV' : (cellProfile V).2.xi 0 = (L : ℤ) := by
      rw [← SkewRibbonPeriod.span_eq_xi_zero hV, hVs]
    termBlk hs (headWin hHT p w g - headWin hFT p w g) =
      (↑(toeplitzGaugeUnit (a := wholeCreationCoefficients (cellProfile H).2 hHT) (L + 1) hgH)⁻¹ :
          Matrix (Fin (L + 1)) (Fin (L + 1)) CohField) *
        (noTailIntrinsicInverse (cellProfile U).2 hU' - noTailIntrinsicInverse (cellProfile V).2 hV') *
      (↑(toeplitzGaugeUnit (a := wholeCreationCoefficients (cellProfile H).2 hHT) (L + 1) hgH) :
          Matrix (Fin (L + 1)) (Fin (L + 1)) CohField) := by
  intro hU' hV'
  have hb : g * p + s + (L + 1) ≤ n + 1 := by omega
  have hgF : wholeCreationCoefficients (cellProfile F).2 hFT 0 = 1 :=
    (hgauge 0 (Nat.zero_le _)).symm.trans hgH
  have pH := ordinary_no_tail_actual_panel_inverse (⟨H, hHT⟩ : NoTailRead n) hH ha hb cH₀ cH₁
    hU hUs hU' hUw
  have pF := ordinary_no_tail_actual_panel_inverse (⟨F, hFT⟩ : NoTailRead n) hF ha hb cF₀ cF₁
    hV hVs hV' hVw
  simp only at pH pF
  have eH := blk_window (⟨H, hHT⟩ : NoTailRead n) hs hfit hb
  have eF := blk_window (⟨F, hFT⟩ : NoTailRead n) hs hfit hb
  have hG : toeplitzGaugeUnit (a := wholeCreationCoefficients (cellProfile F).2 hFT) (L + 1) hgF =
      toeplitzGaugeUnit (a := wholeCreationCoefficients (cellProfile H).2 hHT) (L + 1) hgH := by
    apply Units.ext
    change Shields.toeplitzLower _ (L + 1) = Shields.toeplitzLower _ (L + 1)
    ext i j
    simp only [Shields.toeplitzLower_apply]
    split_ifs with h
    · exact (hgauge _ (by have := i.isLt; omega)).symm
    · rfl
  rw [termBlk_sub, eH, eF, pH, pF, hG]
  unfold normalizedInverse
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

open SkewRibbonRecognition.Comparison (dh cornerIdx kappa_ne_zero) in
/-- The corner of the intrinsic inverse of a profile is nonzero. -/
theorem intrinsic_corner_ne_zero {r w : ℕ} (P : Profile r) (h : P.xi 0 = (w : ℤ)) :
    noTailIntrinsicInverse P h 0 (Fin.last w) ≠ 0 := by
  rw [no_tail_intrinsic_top]
  have hinj := ordinary_native_complete_eval_injective
  have hk : dh (cornerIdx P) P.schur ≠ 0 := kappa_ne_zero P
  have hs : P.schur ≠ 0 := by intro h0; apply hk; rw [h0, map_zero]
  refine neg_ne_zero.mpr (inv_ne_zero ?_)
  unfold noTailPanelMonic
  exact div_ne_zero ((map_ne_zero_iff _ hinj).mpr hs) ((map_ne_zero_iff _ hinj).mpr hk)

/-- The product coefficient in the raw field is the antidiagonal sum of the truncated coefficients. -/
theorem prod_coeff_psi {L : ℕ} (A B : Polynomial PhysicalCoframeField) (k : ℕ) (hk : k ≤ L) :
    positiveRawEmbedding ((A * B).coeff k) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
        (if q.1 ≤ L then positiveRawEmbedding (A.coeff q.1) else 0) *
        (if q.2 ≤ L then positiveRawEmbedding (B.coeff q.2) else 0) := by
  rw [Polynomial.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  rw [map_mul, if_pos (by omega), if_pos (by omega)]

/-- The terminal column of the intrinsic inverse of a diagram, in terms of its coframe. -/
theorem diagram_last_col {U : Diagram} {L : ℕ} (hU' : (cellProfile U).2.xi 0 = (L : ℤ))
    (a : Fin (L + 1)) :
    noTailIntrinsicInverse (cellProfile U).2 hU' a (Fin.last L) =
      noTailIntrinsicInverse (cellProfile U).2 hU' 0 (Fin.last L) *
        positiveRawEmbedding ((cellPhysicalCoframe U).coeff a.val) :=
  intrinsic_last_col' _ hU' a

/-- The initial row of the intrinsic inverse of a diagram, in terms of the coframe of its rotation. -/
theorem diagram_first_row {U : Diagram} (hU : IsConnectedSkew U) {L : ℕ}
    (hU' : (cellProfile U).2.xi 0 = (L : ℤ)) (b : Fin (L + 1)) :
    noTailIntrinsicInverse (cellProfile U).2 hU' 0 b =
      noTailIntrinsicInverse (cellProfile U).2 hU' 0 (Fin.last L) *
        positiveRawEmbedding ((cellPhysicalCoframe (rotate U)).coeff (L - b.val)) := by
  rw [← (no_tail_intrinsic_coframe_pair U hU).2]
  exact intrinsic_first_row' _ hU' b

/-- **The terminal block of every node of a run is native; the nodes kill the terminal interval.** -/
theorem terminal_kill_of_run {F H : Diagram} {n p w L s r : ℕ} (c0 : CohField) (gr : ℕ → ℕ)
    (hs : s + L = w) (hL : 0 < L) (hLw : L < w)
    (hH : IsConnectedSkew H) (hF : IsConnectedSkew F)
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hgauge : ∀ k ≤ L, wholeCreationCoefficients (cellProfile H).2 hHT k =
      wholeCreationCoefficients (cellProfile F).2 hFT k)
    (hgH : wholeCreationCoefficients (cellProfile H).2 hHT 0 = 1)
    (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (h0 : X 0 = 0) (hr : X (r + 1) = 0)
    (hX : ∀ j, 1 ≤ j → j ≤ r →
      X j = headWin hHT p w (gr j) - headWin hFT p w (gr j))
    (hen : ∑ j ∈ Finset.range (r + 1), X (j + 1) *
      (ordinaryStrideShift CohField (w + 1) L - c0 • ordinaryStrideShift CohField (w + 1) w) *
      (X (j + 1) - X j) = 0)
    (hfit : ∀ j, 1 ≤ j → j ≤ r → gr j * p + 0 + (w + 1) ≤ n + 1)
    (ha : ∀ j, 1 ≤ j → j ≤ r → 0 < gr j * p + s)
    (cH₀ : ∀ j, 1 ≤ j → j ≤ r → HasPhysicalSquareCutBefore H (gr j * p + s))
    (cH₁ : ∀ j, 1 ≤ j → j ≤ r → HasPhysicalSquareCutBefore H (gr j * p + s + (L + 1)))
    (cF₀ : ∀ j, 1 ≤ j → j ≤ r → HasPhysicalSquareCutBefore F (gr j * p + s))
    (cF₁ : ∀ j, 1 ≤ j → j ≤ r → HasPhysicalSquareCutBefore F (gr j * p + s + (L + 1)))
    (UH : ℕ → Diagram) (V : Diagram)
    (hUc : ∀ j, 1 ≤ j → j ≤ r → IsConnectedSkew (UH j))
    (hUs : ∀ j, 1 ≤ j → j ≤ r → span (UH j) = L)
    (hVc : IsConnectedSkew V) (hVs : span V = L)
    (hUw : ∀ j, 1 ≤ j → j ≤ r → ∀ k : ℕ, k ≤ L →
      Xw H ((gr j * p + s + k : ℕ) : ℤ) = Xw (UH j) k ∧ Yw H ((gr j * p + s + k : ℕ) : ℤ) = Yw (UH j) k)
    (hVw : ∀ j, 1 ≤ j → j ≤ r → ∀ k : ℕ, k ≤ L →
      Xw F ((gr j * p + s + k : ℕ) : ℤ) = Xw V k ∧ Yw F ((gr j * p + s + k : ℕ) : ℤ) = Yw V k)
    (hcorner : ∀ j, 1 ≤ j → j ≤ r → X j ⟨s, by omega⟩ (Fin.last w) = 0) :
    ∀ j, 1 ≤ j → j ≤ r → TerminalKill L (X j) := by
  classical
  haveI : IsFormallyReal CohField := coh_field_isFormallyReal
  set Gu := toeplitzGaugeUnit (a := wholeCreationCoefficients (cellProfile H).2 hHT) (L + 1) hgH
    with hGu
  set G : Matrix (Fin (L + 1)) (Fin (L + 1)) CohField := ↑Gu with hG
  set Gi : Matrix (Fin (L + 1)) (Fin (L + 1)) CohField := ↑Gu⁻¹ with hGi
  have hGGi : G * Gi = 1 := Units.mul_inv Gu
  have hGiG : Gi * G = 1 := Units.inv_mul Gu
  have hT : Gi * terminalShift CohField L * G = terminalShift CohField L :=
    gauge_terminalShift _ hgH
  have hU' : ∀ j, 1 ≤ j → j ≤ r → (cellProfile (UH j)).2.xi 0 = (L : ℤ) := fun j h1 h2 => by
    rw [← SkewRibbonPeriod.span_eq_xi_zero (hUc j h1 h2), hUs j h1 h2]
  have hV' : (cellProfile V).2.xi 0 = (L : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hVc, hVs]
  -- block lower triangularity of every node
  have hblk : ∀ j, j ≤ r + 1 → ∀ a u : Fin (w + 1), a.val < s → s ≤ u.val → X j a u = 0 := by
    intro j hj a u ha' hu'
    by_cases hj0 : j = 0
    · subst hj0; rw [h0]; rfl
    by_cases hjr : j = r + 1
    · subst hjr; rw [hr]; rfl
    rw [hX j (by omega) (by omega), Matrix.sub_apply,
      window_block_lower hHT (cH₀ j (by omega) (by omega)) a u ha' hu',
      window_block_lower hFT (cF₀ j (by omega) (by omega)) a u ha' hu', sub_zero]
  have hen_blk := terminal_block_energy hs hLw c0 X r hblk hen
  set Y : ℕ → Matrix (Fin (L + 1)) (Fin (L + 1)) CohField := fun j => termBlk hs (X j) with hYdef
  set D : ℕ → Matrix (Fin (L + 1)) (Fin (L + 1)) CohField := fun j => G * Y j * Gi with hDdef
  have hY : ∀ j, Y j = Gi * D j * G := fun j => by
    simp only [hDdef]
    calc Y j = (Gi * G) * Y j * (Gi * G) := by rw [hGiG]; simp
      _ = Gi * (G * Y j * Gi) * G := by simp only [Matrix.mul_assoc]
  have hen_D := energy_conj G Gi (terminalShift CohField L) hGGi hT Y D hY r hen_blk
  set Pst := noTailIntrinsicInverse (cellProfile V).2 hV' with hPst
  set Pi : ℕ → Matrix (Fin (L + 1)) (Fin (L + 1)) CohField := fun j =>
    if h : 1 ≤ j ∧ j ≤ r then noTailIntrinsicInverse (cellProfile (UH j)).2 (hU' j h.1 h.2) else 0
    with hPi
  have hnode : ∀ j, 1 ≤ j → j ≤ r → Y j = Gi * (Pi j - Pst) * G := by
    intro j h1 h2
    have := node_block_diff hs hH hF hHT hFT (hfit j h1 h2) (ha j h1 h2) hgauge hgH (cH₀ j h1 h2)
      (cH₁ j h1 h2) (cF₀ j h1 h2) (cF₁ j h1 h2) (hUc j h1 h2) (hUs j h1 h2) hVc hVs
      (hUw j h1 h2) (hVw j h1 h2)
    simp only at this
    simp only [hYdef, hX j h1 h2, hPi, dite_eq_left_of_eq_true (eq_true (And.intro h1 h2))]
    exact this
  have hDin : ∀ j, 1 ≤ j → j ≤ r → D j = Pi j - Pst := by
    intro j h1 h2
    simp only [hDdef, hnode j h1 h2]
    calc G * (Gi * (Pi j - Pst) * G) * Gi = (G * Gi) * (Pi j - Pst) * (G * Gi) := by
          simp only [Matrix.mul_assoc]
      _ = Pi j - Pst := by rw [hGGi]; simp
  have hD0 : D 0 = 0 := by simp [hDdef, hYdef, h0, termBlk_zero]
  have hDr : D (r + 1) = 0 := by simp [hDdef, hYdef, hr, termBlk_zero]
  have hκ : Pst 0 (Fin.last L) ≠ 0 := intrinsic_corner_ne_zero _ hV'
  set κ := Pst 0 (Fin.last L) with hκdef
  have hYc : ∀ j, 1 ≤ j → j ≤ r → Y j 0 (Fin.last L) = 0 := by
    intro j h1 h2
    have := hcorner j h1 h2
    simp only [hYdef, termBlk, Matrix.of_apply]
    convert this using 2
    · exact Fin.ext (by simp)
    · exact Fin.ext (by simp only [Fin.val_last]; omega)
  have hcorP : ∀ j, 1 ≤ j → j ≤ r → Pi j 0 (Fin.last L) = κ := by
    intro j h1 h2
    have h := hYc j h1 h2
    rw [hnode j h1 h2, gauge_corner _ hgH, Matrix.sub_apply] at h
    exact sub_eq_zero.mp h
  set p' : CohField := -κ⁻¹ with hpdef
  have hp : p' ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hκ)
  have hdiv : ∀ x : CohField, -x / p' = κ * x := fun x => by rw [hpdef]; field_simp
  set gf : Diagram → ℕ → CohField := fun U k =>
    if k ≤ L then positiveRawEmbedding ((cellPhysicalCoframe U).coeff k) else 0 with hgf
  set cf : Diagram → ℕ → CohField := fun U k =>
    if k ≤ L then positiveRawEmbedding ((cellPhysicalCoframe (rotate U)).coeff k) else 0 with hcf
  set g : ℕ → ℕ → CohField := fun j => if 1 ≤ j ∧ j ≤ r then gf (UH j) else gf V with hgdef
  set c : ℕ → ℕ → CohField := fun j => if 1 ≤ j ∧ j ≤ r then cf (UH j) else cf V with hcdef
  have hgf0 : ∀ U, gf U 0 = 1 := fun U => by simp [hgf]
  have hcf0 : ∀ U, cf U 0 = 1 := fun U => by simp [hcf]
  have hPi_eq : ∀ j (h1 : 1 ≤ j) (h2 : j ≤ r),
      Pi j = noTailIntrinsicInverse (cellProfile (UH j)).2 (hU' j h1 h2) := fun j h1 h2 => by
    simp only [hPi, dite_eq_left_of_eq_true (eq_true (And.intro h1 h2))]
  have hmain := terminal_native_nodes L r p' hp D Pi Pst g c (gf V) (cf V)
    (fun j => by by_cases hj : 1 ≤ j ∧ j ≤ r <;> simp [hgdef, hj, hgf0])
    (fun j => by by_cases hj : 1 ≤ j ∧ j ≤ r <;> simp [hcdef, hj, hcf0])
    (hgf0 V) (hcf0 V) hDin hD0 hDr
    (fun j h1 h2 a => by
      rw [hPi_eq j h1 h2, diagram_last_col (hU' j h1 h2) a, ← hPi_eq j h1 h2, hcorP j h1 h2]
      simp only [hgdef, if_pos (And.intro h1 h2), hgf, if_pos (Nat.lt_succ_iff.mp a.isLt)]
      rw [hdiv])
    (fun a => by
      rw [hPst, diagram_last_col hV' a, ← hPst]
      simp only [hgf, if_pos (Nat.lt_succ_iff.mp a.isLt)]
      rw [hdiv])
    (fun j h1 h2 b => by
      rw [hPi_eq j h1 h2, diagram_first_row (hUc j h1 h2) (hU' j h1 h2) b, ← hPi_eq j h1 h2,
        hcorP j h1 h2]
      simp only [hcdef, if_pos (And.intro h1 h2), hcf, if_pos (Nat.sub_le L b.val)]
      rw [hdiv])
    (fun b => by
      rw [hPst, diagram_first_row hVc hV' b, ← hPst]
      simp only [hcf, if_pos (Nat.sub_le L b.val)]
      rw [hdiv])
    (fun k => by simp [hgdef])
    (fun k => by simp [hgdef])
    (fun k => by simp [hcdef])
    (fun k => by simp [hcdef])
    hen_D
    (by
      intro j hj k hk
      by_cases hjr : 1 ≤ j ∧ j ≤ r
      · obtain ⟨h1, h2⟩ := hjr
        have hb : gr j * p + s + (L + 1) ≤ n + 1 := by have := hfit j h1 h2; omega
        have hcornerQ : (⟨H, hHT⟩ : NoTailRead n).Q (strideWindow hb 0) (strideWindow hb (Fin.last L)) =
            (⟨F, hFT⟩ : NoTailRead n).Q (strideWindow hb 0) (strideWindow hb (Fin.last L)) := by
          have eH := blk_window (⟨H, hHT⟩ : NoTailRead n) hs (hfit j h1 h2) hb
          have eF := blk_window (⟨F, hFT⟩ : NoTailRead n) hs (hfit j h1 h2) hb
          have e0 := hYc j h1 h2
          simp only [hYdef, hX j h1 h2, termBlk_sub, Matrix.sub_apply, eH, eF, Matrix.submatrix_apply] at e0
          exact sub_eq_zero.mp e0
        have hprodP := terminal_block_products (⟨H, hHT⟩ : NoTailRead n) (⟨F, hFT⟩ : NoTailRead n) hH hF
          hL (ha j h1 h2) (ha j h1 h2) hb hb (cH₀ j h1 h2) (cH₁ j h1 h2) (cF₀ j h1 h2) (cF₁ j h1 h2)
          (hUc j h1 h2) (hUs j h1 h2) (hUw j h1 h2) hVc hVs (hVw j h1 h2) hcornerQ k hk.le
        have e1 := prod_coeff_psi (L := L) (cellPhysicalCoframe (UH j))
          (cellPhysicalCoframe (rotate (UH j))) k hk.le
        have e2 := prod_coeff_psi (L := L) (cellPhysicalCoframe V) (cellPhysicalCoframe (rotate V)) k hk.le
        simp only [hgdef, hcdef, if_pos (And.intro h1 h2), hgf, hcf]
        rw [← e1, ← e2, hprodP]
      · simp only [hgdef, hcdef, if_neg hjr])
  intro j h1 h2
  have hcoefeq : ∀ k < L, (cellPhysicalCoframe (UH j)).coeff k = (cellPhysicalCoframe V).coeff k := by
    intro k hk
    have := (hmain k hk j (by omega)).1
    simp only [hgdef, if_pos (And.intro h1 h2), hgf, if_pos hk.le] at this
    exact positiveRawEmbedding.injective this
  have hPieq : Pi j = Pst := by
    rw [hPi_eq j h1 h2]
    exact intrinsic_eq_of_coframe (cellProfile (UH j)).2 (cellProfile V).2 (hU' j h1 h2) hV' hcoefeq
  have hYz : Y j = 0 := by rw [hnode j h1 h2, hPieq]; simp
  exact terminalKill_of_block hs (X j) (hblk j (by omega)) hYz

end Run
