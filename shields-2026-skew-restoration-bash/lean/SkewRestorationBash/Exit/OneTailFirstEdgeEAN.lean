/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailInteriorEAN
import SkewRestorationBash.Exit.OneTailClearedEdge
import SkewRestorationBash.Exit.OneTailCapDiagResidue
import SkewRestorationBash.Exit.OneTailRankOne


/-!
# The first-edge equation for the placed-prime occupancy changes

On the first grid edge \(0\to1\), the cap window of the mate has no corner in its first row, and
the turned source cap differs from its interior window by a first-row correction.  The paired
polarization keeps that correction as a cross term and a connection term; cleared by the monic of
the prime and read at its residue, the equation is again
\[
\sum_iz_i^2=(2u_1-1)\sum_iz_i ,
\]
with \(z_i\) the change of the placed-prime indicators at the offset-\(d\) corners from the cap
window to the first interior window.  The exact \(z_d=u_1\) cancels the rank-one term.  The
corresponding changes of the two readings sum to the indicator of the first-row slot \(d\).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- The change of the placed-prime indicators of the offset-\(d\) corners between the cap window
and the first interior window, at the diagonal position \(i\); the cap window has no corner in
its first row. -/
noncomputable def firstEdgeBit {N : ℕ} (R : NoTailRead N) (p d : ℕ) (π : Lambda) (i : ℕ) : ℤ :=
  if d ≤ i then
    seatBit R (1 * p + (i - d)) (1 * p + i) π -
      (if i = d then 0 else seatBit R (i - d) i π)
  else 0

set_option maxHeartbeats 1600000 in
/-- **The first-edge equation (EAN).** -/
theorem mate_first_edge_ean {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ) :
    ∀ (c : Fin (χ.ω.width + 1)) (U : Diagram) (hU : IsConnectedSkew U),
      FirstRowSpec hF hNF hH hNH hHTop c U hU →
        (∑ i : Fin (χ.ω.width + 1),
            (firstEdgeBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
              (χ.ω.width - c.val) (cellSchur U) i.val) ^ 2 =
          (2 * seatBit (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat)
              (1 * χ.ω.period.toNat + (χ.ω.width - c.val)) (cellSchur U) - 1) *
            ∑ i : Fin (χ.ω.width + 1),
              firstEdgeBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
                (χ.ω.width - c.val) (cellSchur U) i.val) ∧
        ∀ i : Fin (χ.ω.width + 1),
          firstEdgeBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
              (χ.ω.width - c.val) (cellSchur U) i.val +
            firstEdgeBit (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat
              (χ.ω.width - c.val) (cellSchur U) i.val =
          if i.val = χ.ω.width - c.val then 1 else 0 := by
  classical
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  intro c U hU hspec
  obtain ⟨hcR, hstat, hc0, hcw, hspanU, cU, hbits⟩ := hspec
  obtain ⟨c', hcR', -, -, hXint, hcorner, hYeq, hYrow, hY0r, hYsupp, hSrc⟩ :=
    source_window_increments hχ hW hHH hI hph hshort hF hNF hFTop hAE
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hcutF : HasPhysicalSquareCutBefore F₀ (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
  have hcc : c' = c := BlockCorner.ReaderStart.unique (hcR' hcutF) (hcR hcutF)
  subst hcc
  have hωL : χ.ω.IsLegal := hχ.1.2.2.2
  have hω : χ.ω.IsLegalNonempty := ⟨hωL, hW⟩
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]; exact_mod_cast hχ.1.two_le_period
  have hfit : ∀ i, i ≤ M → i * p + (w + 1) ≤ N + 1 + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p hi
    omega
  have hfitN : ∀ i, i < M → i * p + (w + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hSchur : (cellProfile F₀).2.schur = (cellProfile H).2.schur :=
    (cellSchur_of_isConnectedSkew hF).symm.trans (hs.trans (cellSchur_of_isConnectedSkew hH))
  have hd : w - c'.val < w + 1 := by omega
  have hspanU' : CornerGluing.span U = w - c'.val := hspanU
  let Rmf := oneTailOriginalRead H hH hNH false
  let Rmt := oneTailOriginalRead H hH hNH true
  let Qm := padSource (cellProfile H).2 hHTop
  let Qs := padSource (cellProfile F₀).2 hFTop
  let A (σ : Bool) (i : ℕ) := padWin (Qm σ) (i * p) w
  let S (σ : Bool) (i : ℕ) := padWin (Qs σ) (i * p) w
  let cc (σ : Bool) (t q k : ℕ) : CohField :=
    if h : t * p + q < N + 1 + 1 then
      columnCoefficients (Qm σ *ᵥ Pi.single (⟨t * p + q, h⟩ : Fin (N + 1 + 1)) 1) (t * p + k)
    else 0
  let ff (σ : Bool) (t q k : ℕ) : CohField :=
    if h : t * p + q < N + 1 + 1 then
      columnCoefficients (Qs σ *ᵥ Pi.single (⟨t * p + q, h⟩ : Fin (N + 1 + 1)) 1) (t * p + k)
    else 0
  have hNode : ∀ i ≤ M, A false i + A true i = S false i + S true i := by
    intro i hi
    exact padWin_add_eq (padded_whole_normalized_pair _ _ hFTop hHTop hSchur)
  have hSelf : ∀ i ≤ M, ∀ q < w + 1,
      let T := ordinaryStrideShift CohField (w + 1) q
      tracePair T T (A false i) (A false i) + tracePair T T (A true i) (A true i) =
        tracePair T T (S false i) (S false i) + tracePair T T (S true i) (S true i) := by
    intro i hi q hq T
    have h := padded_ordinary_window_self_trace hωL hp2 hχ.1.1 hI hH hs hFTop hHTop i hi q
      (by omega) (hfit i hi)
    have e : ∀ Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) CohField,
        padWin Q (i * p) w = Q.submatrix (strideWindow (hfit i hi)) (strideWindow (hfit i hi)) :=
      fun Q => padWin_eq Q (hfit i hi)
    change tracePair T T (padWin (Qm false) (i * p) w) (padWin (Qm false) (i * p) w) +
        tracePair T T (padWin (Qm true) (i * p) w) (padWin (Qm true) (i * p) w) =
      tracePair T T (padWin (Qs false) (i * p) w) (padWin (Qs false) (i * p) w) +
        tracePair T T (padWin (Qs true) (i * p) w) (padWin (Qs true) (i * p) w)
    simp only [Qm, Qs, padSource, e]
    exact h
  have hEdge : ∀ i q, i + 1 ≤ M → q < w + 1 →
      let T := ordinaryStrideShift CohField (w + 1) q
      pathEdge T (Shields.toeplitzLower (cc false 1 q) (w + 1)) (A false i) (A false (i + 1)) +
        pathEdge T (Shields.toeplitzLower (cc true 1 q) (w + 1)) (A true i) (A true (i + 1)) =
      pathEdge T (Shields.toeplitzLower (ff false 1 q) (w + 1)) (S false i) (S false (i + 1)) +
        pathEdge T (Shields.toeplitzLower (ff true 1 q) (w + 1)) (S true i) (S true (i + 1)) := by
    intro i q hjt hq T
    have hu : 1 * p + q < N + 1 + 1 := by
      have := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
      omega
    have hsum : (i + 1) * p = i * p + 1 * p := Nat.add_mul _ _ _
    have hb : i * p + 1 * p + (w + 1) ≤ N + 1 + 1 := by rw [← hsum]; exact hfit (i + 1) hjt
    have h := padded_balanced_adjacent_of_ordinary_chart_stride hωL hp2 hχ.1.1 hI hH hs hFTop
      hHTop i 1 le_rfl hjt (⟨1 * p + q, hu⟩ : Fin (N + 1 + 1)) q rfl (hfit i (by omega)) hb
    have ea : ∀ Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) CohField,
        padWin Q (i * p) w =
          Q.submatrix (strideWindow (hfit i (by omega))) (strideWindow (hfit i (by omega))) :=
      fun Q => padWin_eq Q (hfit i (by omega))
    have eb : ∀ Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) CohField,
        padWin Q ((i + 1) * p) w = Q.submatrix (strideWindow hb) (strideWindow hb) := by
      intro Q
      rw [hsum]; exact padWin_eq Q hb
    change pathEdge T (Shields.toeplitzLower (cc false 1 q) (w + 1))
        (padWin (Qm false) (i * p) w) (padWin (Qm false) ((i + 1) * p) w) +
      pathEdge T (Shields.toeplitzLower (cc true 1 q) (w + 1))
        (padWin (Qm true) (i * p) w) (padWin (Qm true) ((i + 1) * p) w) =
      pathEdge T (Shields.toeplitzLower (ff false 1 q) (w + 1))
        (padWin (Qs false) (i * p) w) (padWin (Qs false) ((i + 1) * p) w) +
      pathEdge T (Shields.toeplitzLower (ff true 1 q) (w + 1))
        (padWin (Qs true) (i * p) w) (padWin (Qs true) ((i + 1) * p) w)
    simp only [Qm, Qs, padSource, cc, ff, dif_pos hu, ea, eb]
    exact h
  -- the pieces at the first edge
  have hSf : S false 1 = S false 0 := hXint 1 (by omega) (by omega)
  have hdm : ∀ i k : Fin (w + 1), i.val + (w - c'.val) < k.val →
      (A false 1 - A false 0) i k = 0 := by
    intro i k h
    rw [Matrix.sub_apply]
    have h1 := hstat 1 (by omega) i k h
    change padWin (Qm false) (1 * p) w i k - padWin (Qm false) (0 * p) w i k = 0
    rw [h1, sub_self]
  let T := ordinaryStrideShift CohField (w + 1) (w - c'.val)
  have hΔ : (A false 1 - S false 1) - (A false 0 - S false 0) = A false 1 - A false 0 := by
    rw [hSf]; abel
  have hΔ₁ : S false 1 - S false 0 = 0 := by rw [hSf, sub_self]
  have hpol := boundary_edge_energy_val T (Shields.toeplitzLower (cc false 1 (w - c'.val)) (w + 1))
    (Shields.toeplitzLower (cc true 1 (w - c'.val)) (w + 1))
    (Shields.toeplitzLower (ff false 1 (w - c'.val)) (w + 1))
    (Shields.toeplitzLower (ff true 1 (w - c'.val)) (w + 1))
    (A false 0) (A false 1) (A true 0) (A true 1) (S false 0) (S false 1) (S true 0) (S true 1)
    (no_tail_shift_commute _ _) (no_tail_shift_commute _ _) (no_tail_shift_commute _ _)
    (no_tail_shift_commute _ _) (hNode 0 (by omega)) (hNode 1 (by omega))
    (hEdge 0 (w - c'.val) (by omega) hd) (hSelf 0 (by omega) (w - c'.val) hd)
    (hSelf 1 (by omega) (w - c'.val) hd)
  rw [hΔ, hΔ₁] at hpol
  -- the turned source increment is a first-row correction
  let q : Fin (w + 1) := ⟨w - c'.val, by omega⟩
  let y' : Fin (w + 1) → CohField := fun b => S true 1 0 b
  let e0 : Fin (w + 1) → CohField := Pi.single 0 1
  have hR : S true 1 - S true 0 = Matrix.vecMulVec e0 y' := by
    apply Matrix.ext
    intro a b
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, e0, y']
    by_cases ha : a = 0
    · subst ha
      have := hY0r b
      change S true 1 0 b - S true 0 0 b = _
      rw [show S true 0 0 b = 0 from this]
      simp
    · have := hYrow a b ha
      have e : (Pi.single (0 : Fin (w + 1)) (1 : CohField) : Fin (w + 1) → CohField) a = 0 := by
        simp only [Pi.single_apply, ha, if_false]
      rw [e, zero_mul]
      have h2 : S true 0 a b = S true 1 a b := this
      rw [h2]; ring
  have hy' : ∀ k, q < k → y' k = 0 := fun k hk => hYsupp k (by
    have : q.val < k.val := hk
    simpa [q] using this)
  have hTe0 : T *ᵥ e0 = Pi.single q 1 := by
    simpa [T, e0, q] using shift_mulVec_first (K := CohField) (n := w + 1) (q := w - c'.val)
      (by omega)
  have hlow : ∀ i k : Fin (w + 1), i < k → (T * (A false 1 - A false 0)) i k = 0 :=
    bnd_shift_mul_lower (w - c'.val) _ (fun a b h => hdm a b h)
  rw [hR] at hpol
  let Wd1 := Shields.toeplitzLower (cc false 1 (w - c'.val)) (w + 1) -
    Shields.toeplitzLower (cc true 1 (w - c'.val)) (w + 1)
  let Wd2 := Shields.toeplitzLower (cc true 1 (w - c'.val)) (w + 1) -
    Shields.toeplitzLower (ff true 1 (w - c'.val)) (w + 1)
  have hWlow : ∀ (f g : ℕ → CohField) (i k : Fin (w + 1)), i < k →
      (Shields.toeplitzLower f (w + 1) - Shields.toeplitzLower g (w + 1)) i k = 0 := by
    intro f g i k h
    change Shields.toeplitzLower f (w + 1) i k - Shields.toeplitzLower g (w + 1) i k = 0
    rw [toeplitz_lower_apply_lt _ i k h, toeplitz_lower_apply_lt _ i k h, sub_zero]
  have hWdiag : ∀ (f g : ℕ → CohField) (i : Fin (w + 1)),
      (Shields.toeplitzLower f (w + 1) - Shields.toeplitzLower g (w + 1)) i i = f 0 - g 0 := by
    intro f g i
    change Shields.toeplitzLower f (w + 1) i i - Shields.toeplitzLower g (w + 1) i i = _
    simp [Shields.toeplitzLower_apply]
  -- the cross term
  have hcross : tracePair T T (0 - Matrix.vecMulVec e0 y') (A false 1 - A false 0) =
      -(y' q * (T * (A false 1 - A false 0)) q q) := by
    unfold tracePair
    have : T * (0 - Matrix.vecMulVec e0 y') * T * (A false 1 - A false 0) =
        -(T * Matrix.vecMulVec e0 y' * (T * (A false 1 - A false 0))) := by
      simp only [zero_sub, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [this, Matrix.trace_neg, trace_mul_vecMulVec_mul, hTe0,
      dot_mulVec_single_support y' _ q hy' (fun k hk => hlow k q hk)]
  have hconn : Matrix.trace (T * Matrix.vecMulVec e0 y' *
      (Shields.toeplitzLower (cc true 1 (w - c'.val)) (w + 1) -
        Shields.toeplitzLower (ff true 1 (w - c'.val)) (w + 1))) =
      y' q * (cc true 1 (w - c'.val) 0 - ff true 1 (w - c'.val) 0) := by
    rw [trace_mul_vecMulVec_mul, hTe0,
      dot_mulVec_single_support y' _ q hy' (fun k hk => hWlow _ _ k q hk), hWdiag]
  have hlead : tracePair T T (A false 1 - A false 0) (A false 1 - A false 0) =
      ∑ i : Fin (w + 1), ((T * (A false 1 - A false 0)) i i) ^ 2 :=
    tracePair_self_eq_sum_squares T _ hlow
  have hW1 : Matrix.trace (T * (A false 1 - A false 0) * (Wd1)) =
      (cc false 1 (w - c'.val) 0 - cc true 1 (w - c'.val) 0) *
        ∑ i : Fin (w + 1), (T * (A false 1 - A false 0)) i i := by
    rw [trace_mul_lower _ _ hlow (fun i k h => hWlow _ _ i k h), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hWdiag, mul_comm]
  rw [hlead, hcross, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero, zero_add] at hpol
  simp only [hW1, hconn] at hpol
  -- residues
  have hspanU' : CornerGluing.span U = w - c'.val := hspanU
  have hinj := private_physical_local_injective cU
  have hp1 : 1 * p < N + 1 := by
    have := Nat.mul_le_mul_right p (show 1 ≤ M by omega); omega
  have hp2' : 1 * p + (w - c'.val) < N + 1 := by
    have := Nat.mul_le_mul_right p (show 2 ≤ M by omega); omega
  let j₀ : Fin (w + 1) := ⟨w - c'.val, by omega⟩
  have hj₀q : j₀ = q := rfl
  obtain ⟨hsum1, hz⟩ := hbits hp1 hp2'
  obtain ⟨zmf, zmt, zst, hzmf, hzmt, hrmf, hrmt, hzst, hrst⟩ := hz j₀ rfl
  let Rmf := oneTailOriginalRead H hH hNH false
  have hbMf : ∀ i, i < M → noTailWindow Rmf (i * p) (w + 1) = padWin (Qm false) (i * p) w :=
    fun i hi => (padWin_eq_band_false hH hNH hHTop (by
      have := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
      rw [Nat.add_mul, one_mul] at this; omega)).symm
  have hbMt : ∀ i, i < M → noTailWindow (oneTailOriginalRead H hH hNH true) (i * p) (w + 1) =
      padWin (Qm true) (i * p) w :=
    fun i hi => (padWin_eq_band_true hH hNH hHTop (by
      have := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
      rw [Nat.add_mul, one_mul] at this; omega)).symm
  have hbSt : noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) (1 * p) (w + 1) =
      padWin (Qs true) (1 * p) w :=
    (padWin_eq_band_true hF hNF hFTop (by
      have := Nat.mul_le_mul_right p (show 2 ≤ M by omega)
      omega)).symm
  have hccw : ∀ σ : Bool, cc σ 1 (w - c'.val) 0 = padWin (Qm σ) (1 * p) w 0 j₀ := by
    intro σ
    have hu : 1 * p + (w - c'.val) < N + 1 + 1 := by omega
    have hlt : 1 * p + 0 < N + 1 + 1 := by omega
    simp only [cc, dif_pos hu]
    rw [Matrix.mulVec_single_one, padWin_eq _ (hfit 1 (by omega))]
    simp only [columnCoefficients, dif_pos hlt]
    rfl
  have hffq : ff true 1 (w - c'.val) 0 = y' q := by
    have hu : 1 * p + (w - c'.val) < N + 1 + 1 := by omega
    have hlt : 1 * p + 0 < N + 1 + 1 := by omega
    simp only [ff, dif_pos hu]
    rw [Matrix.mulVec_single_one]
    simp only [columnCoefficients, dif_pos hlt]
    simp only [y', S, padWin_eq _ (hfit 1 (by omega))]
    rfl
  have hz0 : noTailWindow Rmf 0 (w + 1) = noTailWindow Rmf (0 * p) (w + 1) := by rw [Nat.zero_mul]
  have cutC : HasPhysicalSquareCutBefore Rmf.diagram (0 + (w + 1)) := by
    have h := cH.2 0 (by omega)
    rw [Nat.zero_mul, Nat.zero_add] at h
    rw [Nat.zero_add]
    exact h
  have cutB : HasPhysicalSquareCutBefore Rmf.diagram (1 * p) := cH.1 1 (by omega) (by omega)
  have cutB' : HasPhysicalSquareCutBefore Rmf.diagram (1 * p + (w + 1)) := by
    have h := cH.2 1 (by omega)
    rwa [Nat.add_assoc] at h
  have hcutW : BalancedPrivateUpperCut (CornerGluing.span U)
      (noTailWindow Rmf (1 * p) (w + 1) - noTailWindow Rmf 0 (w + 1)) := by
    intro a b hab
    rw [Matrix.sub_apply, hz0, hbMf 1 (by omega), hbMf 0 (by omega)]
    have := hdm a b (by rw [hspanU'] at hab; exact hab)
    simp only [Matrix.sub_apply, A, Nat.zero_mul] at this ⊢
    exact this
  have hπ : CornerGluing.cellSchur U hU.1 = cellSchur U :=
    (SkewRibbonPeriod.cellSchur_eq_corner hU).symm
  have hfit1 : 1 * p + (w + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right p (show 2 ≤ M by omega); omega
  have hfit0' : 0 + (w + 1) ≤ N + 1 := by omega
  have hexgen : ∀ (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
      (cutC' : HasPhysicalSquareCutBefore R.diagram (0 + (w + 1)))
      (cutB₀ : HasPhysicalSquareCutBefore R.diagram (1 * p))
      (cutB₁ : HasPhysicalSquareCutBefore R.diagram (1 * p + (w + 1)))
      (hcutW' : BalancedPrivateUpperCut (CornerGluing.span U)
        (noTailWindow R (1 * p) (w + 1) - noTailWindow R 0 (w + 1)))
      (Δ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
      (hΔ : noTailWindow R (1 * p) (w + 1) - noTailWindow R 0 (w + 1) = Δ),
      ∀ i : Fin (w + 1), ∃ z : cU.RegularRing,
      privatePhysicalLocal cU z = privatePhysicalLocal cU (selectedBirthMonic cU) *
        (T * Δ) i i ∧
      cU.regularResidue z =
        -((firstEdgeBit R p (w - c'.val) (cellSchur U) i.val : ℤ) : OtherField cU.top) := by
    intro R hR cutC' cutB₀ cutB₁ hcutW' Δ hΔ
    intro i
    by_cases hdi : w - c'.val ≤ i.val
    · let i' : Fin (w + 1) := ⟨i.val - (w - c'.val), by omega⟩
      have hT : (T * Δ) i i = Δ i' i := by
        rw [shift_mul_apply (K := CohField), dif_pos hdi]
      obtain ⟨z, hz1, hz2⟩ := cap_window_diag_residue cU R hR hfit1 (by omega) cutC' cutB₀
        cutB₁ hcutW' i' i (by simp only [i']; omega)
      refine ⟨z, ?_, ?_⟩
      · rw [hT, hz1, hΔ]
      · rw [hz2, hπ]
        have hb1 : 1 * p + (i.val - (w - c'.val)) < N + 1 := by omega
        have hb2 : 1 * p + i.val < N + 1 := by omega
        have ha1 : i.val - (w - c'.val) < N + 1 := by omega
        have ha2 : i.val < N + 1 := by omega
        have e1 : placedBit R (strideWindow hfit1 i') (strideWindow hfit1 i) (cellSchur U) =
            seatBit R (1 * p + (i.val - (w - c'.val))) (1 * p + i.val) (cellSchur U) := by
          unfold seatBit; rw [dif_pos ⟨hb1, hb2⟩]; rfl
        have e2 : ¬ i'.val = 0 → placedBit R (strideWindow hfit0' i') (strideWindow hfit0' i)
            (cellSchur U) = seatBit R (i.val - (w - c'.val)) i.val (cellSchur U) := by
          intro _; unfold seatBit; rw [dif_pos ⟨ha1, ha2⟩]
          congr 1 <;> exact Fin.ext (by simp [strideWindow, i'])
        unfold firstEdgeBit
        rw [if_pos hdi, e1]
        by_cases h0 : i'.val = 0
        · have : i.val = w - c'.val := by simp only [i'] at h0; omega
          rw [if_pos h0, if_pos this]
        · have : ¬ i.val = w - c'.val := by simp only [i'] at h0; omega
          rw [if_neg h0, if_neg this, e2 h0]
    · refine ⟨0, ?_, ?_⟩
      · rw [map_zero, shift_mul_apply (K := CohField), dif_neg hdi, mul_zero]
      · unfold firstEdgeBit
        rw [if_neg hdi]
        simp
  have hex := hexgen Rmf hH cutC cutB cutB' hcutW (A false 1 - A false 0)
    (by rw [hz0, hbMf 1 (by omega), hbMf 0 (by omega)])
  choose y hy using hex
  have hm : privatePhysicalLocal cU (zmf - zmt) = privatePhysicalLocal cU (selectedBirthMonic cU) *
      (cc false 1 (w - c'.val) 0 - cc true 1 (w - c'.val) 0) := by
    rw [map_sub, hzmf, hzmt, hccw, hccw, ← hbMf 1 (by omega), ← hbMt 1 (by omega), mul_sub]
  have hα : privatePhysicalLocal cU zmt = privatePhysicalLocal cU (selectedBirthMonic cU) *
      cc true 1 (w - c'.val) 0 := by
    rw [hzmt, hccw, ← hbMt 1 (by omega)]
  have hρ : privatePhysicalLocal cU zst = privatePhysicalLocal cU (selectedBirthMonic cU) *
      ff true 1 (w - c'.val) 0 := by
    rw [hzst, hffq, hbSt]
  have key := cleared_first_edge_identity (privatePhysicalLocal cU) hinj
    (privatePhysicalLocal cU (selectedBirthMonic cU))
    (fun i => (T * (A false 1 - A false 0)) i i) q
    (ff true 1 (w - c'.val) 0) (cc false 1 (w - c'.val) 0 - cc true 1 (w - c'.val) 0)
    (cc true 1 (w - c'.val) 0) (by
      have hW1' : (T * (A false 1 - A false 0) *
          (Shields.toeplitzLower (cc false 1 (w - c'.val)) (w + 1) -
            Shields.toeplitzLower (cc true 1 (w - c'.val)) (w + 1))).trace =
          (cc false 1 (w - c'.val) 0 - cc true 1 (w - c'.val) 0) *
            ∑ i : Fin (w + 1), (T * (A false 1 - A false 0)) i i := hW1
      rw [hffq] at hpol ⊢
      linear_combination hpol + hW1') y zst (zmf - zmt) zmt (fun i => (hy i).1) hρ hm hα cU.regularResidue
  simp only [(hy _).2, map_sub, hrmf, hrmt, hrst] at key
  have hsb : seatBit Rmf (1 * p) (1 * p + (w - c'.val)) (cellSchur U) =
      placedBit Rmf ⟨1 * p, hp1⟩ ⟨1 * p + (w - c'.val), hp2'⟩ (cellSchur U) :=
    dif_pos ⟨hp1, hp2'⟩
  have hfq : firstEdgeBit Rmf p (w - c'.val) (cellSchur U) (w - c'.val) =
      seatBit Rmf (1 * p) (1 * p + (w - c'.val)) (cellSchur U) := by
    unfold firstEdgeBit
    rw [if_pos le_rfl, Nat.sub_self, Nat.add_zero, if_pos rfl, sub_zero]
  have hqv : q.val = w - c'.val := rfl
  have hfq2 : firstEdgeBit Rmf p (w - c'.val) (cellSchur U) q.val =
      placedBit Rmf ⟨1 * p, hp1⟩ ⟨1 * p + (w - c'.val), hp2'⟩ (cellSchur U) := by
    rw [hqv, hfq, hsb]
  have hsum1' : ((placedBit Rmf ⟨1 * p, hp1⟩ ⟨1 * p + (w - c'.val), hp2'⟩ (cellSchur U) : ℤ) :
      OtherField cU.top) +
      ((placedBit (oneTailOriginalRead H hH hNH true) ⟨1 * p, hp1⟩
        ⟨1 * p + (w - c'.val), hp2'⟩ (cellSchur U) : ℤ) : OtherField cU.top) = 1 := by
    exact_mod_cast hsum1
  have hfq3 : ((firstEdgeBit Rmf p (w - c'.val) (cellSchur U) q.val : ℤ) : OtherField cU.top) =
      ((placedBit Rmf ⟨1 * p, hp1⟩ ⟨1 * p + (w - c'.val), hp2'⟩ (cellSchur U) : ℤ) :
        OtherField cU.top) := by rw [hfq2]
  have hfin : (((∑ i : Fin (w + 1), (firstEdgeBit Rmf p (w - c'.val) (cellSchur U) i.val) ^ 2 :
      ℤ)) : OtherField cU.top) =
      ((((2 * placedBit Rmf ⟨1 * p, hp1⟩ ⟨1 * p + (w - c'.val), hp2'⟩ (cellSchur U) - 1) *
        ∑ i : Fin (w + 1), firstEdgeBit Rmf p (w - c'.val) (cellSchur U) i.val : ℤ)) :
          OtherField cU.top) := by
    push_cast
    push_cast at key
    simp only [neg_sq, Finset.sum_neg_distrib] at key
    simp only [hfq3] at key
    linear_combination key + (1 - ∑ i : Fin (w + 1),
      ((firstEdgeBit Rmf p (w - c'.val) (cellSchur U) i.val : ℤ) : OtherField cU.top)) * hsum1'
  refine ⟨?_, ?_⟩
  · rw [hsb]
    exact_mod_cast hfin
  · -- the paired bits at the first edge
    have hRt : (oneTailOriginalRead H hH hNH true).diagram = rotate H := by
      simp [oneTailOriginalRead]
    have hRtc : IsConnectedSkew (oneTailOriginalRead H hH hNH true).diagram := by
      rw [hRt]; exact isConnectedSkew_rotate hH
    have cutCt : HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH true).diagram
        (0 + (w + 1)) := by
      rw [hRt]
      have h := cHr.2 0 (by omega)
      rw [Nat.zero_mul, Nat.zero_add] at h
      rw [Nat.zero_add]
      exact h
    have cutBt : HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH true).diagram
        (1 * p) := by
      rw [hRt]; exact cHr.1 1 (by omega) (by omega)
    have cutBt' : HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH true).diagram
        (1 * p + (w + 1)) := by
      rw [hRt]
      have h := cHr.2 1 (by omega)
      rwa [Nat.add_assoc] at h
    have hz0t : noTailWindow (oneTailOriginalRead H hH hNH true) 0 (w + 1) =
        noTailWindow (oneTailOriginalRead H hH hNH true) (0 * p) (w + 1) := by rw [Nat.zero_mul]
    have hrel : A true 1 - A true 0 = Matrix.vecMulVec e0 y' - (A false 1 - A false 0) := by
      have h0 := hNode 0 (by omega)
      have h1 := hNode 1 (by omega)
      have e1 : A true 1 = S false 1 + S true 1 - A false 1 := by rw [← h1]; abel
      have e0' : A true 0 = S false 0 + S true 0 - A false 0 := by rw [← h0]; abel
      have e2 : S true 1 = S true 0 + Matrix.vecMulVec e0 y' := by rw [← hR]; abel
      rw [e1, e0', e2, hSf]
      abel
    have hcutWt : BalancedPrivateUpperCut (CornerGluing.span U)
        (noTailWindow (oneTailOriginalRead H hH hNH true) (1 * p) (w + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH true) 0 (w + 1)) := by
      intro a b hab
      rw [Matrix.sub_apply, hz0t, hbMt 1 (by omega), hbMt 0 (by omega)]
      have e : padWin (Qm true) (1 * p) w a b - padWin (Qm true) (0 * p) w a b =
          (A true 1 - A true 0) a b := rfl
      rw [e, hrel, Matrix.sub_apply, Matrix.vecMulVec_apply]
      have hab' : a.val + (w - c'.val) < b.val := by rw [hspanU'] at hab; exact hab
      have h2 := hdm a b hab'
      by_cases ha : a = 0
      · subst ha
        have : q < b := by
          have : (w - c'.val) < b.val := by simpa using hab'
          exact this
        rw [hy' b this]
        simp only [e0, Pi.single_eq_same, mul_zero, zero_sub]
        rw [h2]; simp
      · have e : (Pi.single (0 : Fin (w + 1)) (1 : CohField) : Fin (w + 1) → CohField) a = 0 := by
          simp only [Pi.single_apply, ha, if_false]
        simp only [e0, e, zero_mul, zero_sub]
        rw [h2]; simp
    have hext := hexgen (oneTailOriginalRead H hH hNH true) hRtc cutCt cutBt cutBt' hcutWt
      (A true 1 - A true 0) (by rw [hz0t, hbMt 1 (by omega), hbMt 0 (by omega)])
    intro i
    obtain ⟨zt, hzt1, hzt2⟩ := hext i
    have hTy : (T * Matrix.vecMulVec e0 y') i i = if i = q then y' q else 0 := by
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_apply, hTe0]
      by_cases hi : i = q
      · subst hi; simp
      · simp [hi]
    have hsumz : privatePhysicalLocal cU (y i + zt) =
        privatePhysicalLocal cU (if i = q then zst else 0) := by
      rw [map_add, (hy i).1, hzt1, ← mul_add, ← Matrix.add_apply, ← Matrix.mul_add]
      have : A false 1 - A false 0 + (A true 1 - A true 0) = Matrix.vecMulVec e0 y' := by
        rw [hrel]; abel
      rw [this, hTy]
      by_cases hi : i = q
      · simp only [hi, if_true]; rw [hρ, hffq]
      · simp only [hi, if_false, map_zero, mul_zero]
    have hzz := hinj hsumz
    have hres := congrArg cU.regularResidue hzz
    rw [map_add, (hy i).2, hzt2] at hres
    by_cases hi : i = q
    · rw [if_pos hi, hrst] at hres
      have hiv : i.val = w - c'.val := by rw [hi]
      rw [if_pos hiv]
      have : ((firstEdgeBit Rmf p (w - c'.val) (cellSchur U) i.val : ℤ) : OtherField cU.top) +
          ((firstEdgeBit (oneTailOriginalRead H hH hNH true) p (w - c'.val) (cellSchur U) i.val :
            ℤ) : OtherField cU.top) = 1 := by linear_combination -hres
      exact_mod_cast this
    · rw [if_neg hi, map_zero] at hres
      have hiv : ¬ i.val = w - c'.val := fun h => hi (Fin.ext h)
      rw [if_neg hiv]
      have : ((firstEdgeBit Rmf p (w - c'.val) (cellSchur U) i.val : ℤ) : OtherField cU.top) +
          ((firstEdgeBit (oneTailOriginalRead H hH hNH true) p (w - c'.val) (cellSchur U) i.val :
            ℤ) : OtherField cU.top) = 0 := by linear_combination -hres
      exact_mod_cast this

end SkewRestorationBash
