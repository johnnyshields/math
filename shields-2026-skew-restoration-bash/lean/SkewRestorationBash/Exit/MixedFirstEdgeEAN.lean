/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedFirstEdgePolarized

/-!
# The first-edge equation of the mixed source

The polarized first-edge identity (`mixed_first_edge_polarized`), cleared by the monic of the
prime \(\pi\) of span \(d\) and read at its residue.  The residues of the two source corner
entries \(\rho=r_d\) and \(\sigma=y_d\) are the owner data of `subsec:two-mixed-tails-e51`:
"Fix one active span-\(B\) prime \(\pi\) (the unique larger prime when \(A<B\)); take the actual
owner of its true initial terminal corner at \(c\) in minus.  The other source first shortening
removes exactly its reflected initial \(\pi\) at 0; the shortening in the owner's read removes no
\(\pi\), and neither creates one at its span.  Thus the exact paired changes on the \(B\)-diagonal
have impulses \(+e_0,-e_c\) on first and last edges and zero on all genuine interior edges."
Exactly one of the two source corners carries the pole of \(\pi\) (residue \(-1\)) and the other
carries none (residue \(0\)): the hypothesis `res ρ + res σ = -1` and `res ρ * res σ = 0` of
`MixedOwnerSpec`.  Under it the equation is
\(\sum_iz_i^2=(2u_1-1)\sum_iz_i\), as for the one-tail source.  When both ends carry the same
prime (\(A=B\) and \(\pi_L=\pi_R\)) both residues are \(-1\), the hypothesis fails, and the
passage does not determine that case.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- The residue of the polarized identity cleared by a common factor. -/
theorem cleared_mixed_edge_identity {ι R F S : Type*} [Fintype ι] [CommRing R] [CommRing F]
    [CommRing S] (e : R →+* F) (he : Function.Injective e) (δ : F) (x : ι → F) (i₀ : ι)
    (a b ρ σ : F)
    (hx : ∑ i, x i ^ 2 = (a - b) * ∑ i, x i + (ρ + σ) * (x i₀ + b - ρ - σ) + ρ * σ)
    (y : ι → R) (ma mb mρ mσ : R)
    (hy : ∀ i, e (y i) = δ * x i) (hma : e ma = δ * a) (hmb : e mb = δ * b)
    (hmρ : e mρ = δ * ρ) (hmσ : e mσ = δ * σ) (res : R →+* S) :
    ∑ i, res (y i) ^ 2 = (res ma - res mb) * ∑ i, res (y i) +
      (res mρ + res mσ) * (res (y i₀) + res mb - res mρ - res mσ) + res mρ * res mσ := by
  have h1 : ∑ i, y i ^ 2 = (ma - mb) * ∑ i, y i + (mρ + mσ) * (y i₀ + mb - mρ - mσ) + mρ * mσ := by
    apply he
    simp only [map_sub, map_add, map_sum, map_pow, map_mul, hy, hma, hmb, hmρ, hmσ]
    have e1 : ∑ i, (δ * x i) ^ 2 = δ ^ 2 * ∑ i, x i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, δ * x i = δ * ∑ i, x i := by rw [Finset.mul_sum]
    rw [e1, e2]
    linear_combination δ ^ 2 * hx
  have h2 := congrArg res h1
  simpa only [map_sub, map_add, map_sum, map_pow, map_mul] using h2

/-- The data of a terminal prime \(U\) at the offset \(d\) for the mixed first edge: the
`OffsetSpec` data together with the two source corner entries and their residues, exactly one of
which is the pole of the prime. -/
def MixedOwnerSpec {χ : Chart} {H : Diagram} {N : ℕ}
    (hNH : span H = N + 1) (hH : IsConnectedSkew H)
    (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (d : ℕ) (U : Diagram) (hU : IsConnectedSkew U) (ρ σ : CohField) : Prop :=
      (∀ j, j ≤ span χ.D → ∀ a b : Fin (χ.ω.width + 1),
        a.val + d < b.val →
        padWin (padSource (cellProfile H).2 hHTop false) (j * χ.ω.period.toNat) χ.ω.width a b =
          padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat)
            χ.ω.width a b) ∧
      0 < d ∧ d < χ.ω.width ∧ span U = d ∧
      ∃ cU : SelectedCoordinate U hU,
        ∀ (h1 : 1 * χ.ω.period.toNat < N + 1)
          (h2 : 1 * χ.ω.period.toNat + d < N + 1),
          (placedBit (oneTailOriginalRead H hH hNH false) ⟨1 * χ.ω.period.toNat, h1⟩
              ⟨1 * χ.ω.period.toNat + d, h2⟩ (cellSchur U) +
            placedBit (oneTailOriginalRead H hH hNH true) ⟨1 * χ.ω.period.toNat, h1⟩
              ⟨1 * χ.ω.period.toNat + d, h2⟩ (cellSchur U) = 1) ∧
          ∀ j₀ : Fin (χ.ω.width + 1), j₀.val = d →
            ∃ zmf zmt zsf zst : cU.RegularRing,
              privatePhysicalLocal cU zmf = privatePhysicalLocal cU (selectedBirthMonic cU) *
                noTailWindow (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat)
                  (χ.ω.width + 1) 0 j₀ ∧
              privatePhysicalLocal cU zmt = privatePhysicalLocal cU (selectedBirthMonic cU) *
                noTailWindow (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat)
                  (χ.ω.width + 1) 0 j₀ ∧
              privatePhysicalLocal cU zsf = privatePhysicalLocal cU (selectedBirthMonic cU) * ρ ∧
              privatePhysicalLocal cU zst = privatePhysicalLocal cU (selectedBirthMonic cU) * σ ∧
              cU.regularResidue zmf = -((placedBit (oneTailOriginalRead H hH hNH false)
                ⟨1 * χ.ω.period.toNat, h1⟩ ⟨1 * χ.ω.period.toNat + d, h2⟩
                (cellSchur U) : ℤ) : OtherField cU.top) ∧
              cU.regularResidue zmt = -((placedBit (oneTailOriginalRead H hH hNH true)
                ⟨1 * χ.ω.period.toNat, h1⟩ ⟨1 * χ.ω.period.toNat + d, h2⟩
                (cellSchur U) : ℤ) : OtherField cU.top) ∧
              cU.regularResidue zsf + cU.regularResidue zst = -1 ∧
              cU.regularResidue zsf * cU.regularResidue zst = 0

set_option maxHeartbeats 1600000 in
theorem mixed_first_edge_ean {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (d : ℕ) (hd0 : 0 < d) (hdw : d < χ.ω.width)
    (hstat : ∀ j, j ≤ span χ.D → ∀ a b : Fin (χ.ω.width + 1), a.val + d < b.val →
      padWin (padSource (cellProfile H).2 hHTop false) (j * χ.ω.period.toNat) χ.ω.width a b =
        padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat)
          χ.ω.width a b) :
    ∀ (r y : Fin (χ.ω.width + 1) → CohField),
      (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (1 * χ.ω.period.toNat) χ.ω.width -
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (0 * χ.ω.period.toNat) χ.ω.width =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) r) →
      (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (1 * χ.ω.period.toNat) χ.ω.width -
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (0 * χ.ω.period.toNat) χ.ω.width =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y) →
      (∀ b, padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0) →
      (∀ b, padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0) →
      (∀ b : Fin (χ.ω.width + 1), d < b.val → r b = 0) →
      (∀ b : Fin (χ.ω.width + 1), d < b.val → y b = 0) →
      ∀ (U : Diagram) (hU : IsConnectedSkew U),
        MixedOwnerSpec (χ := χ) hNH hH hHTop d U hU (r ⟨d, by omega⟩) (y ⟨d, by omega⟩) →
        ∑ i : Fin (χ.ω.width + 1),
            (firstEdgeBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat d
              (cellSchur U) i.val) ^ 2 =
          (2 * seatBit (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat)
              (1 * χ.ω.period.toNat + d) (cellSchur U) - 1) *
            ∑ i : Fin (χ.ω.width + 1),
              firstEdgeBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat d
                (cellSchur U) i.val := by
  classical
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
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
  intro r y hrS hyS hr0 hy0 hrsupp hysupp U hU hspec
  have hd : d < w + 1 := by omega
  obtain ⟨hstat', hc0, hcw, hspanU, cU, hbits⟩ := hspec
  have hspanU' : CornerGluing.span U = d := hspanU
  let Qm := padSource (cellProfile H).2 hHTop
  let Qs := padSource (cellProfile F₀).2 hFTop
  let A (σ : Bool) (i : ℕ) := padWin (Qm σ) (i * p) w
  let S (σ : Bool) (i : ℕ) := padWin (Qs σ) (i * p) w
  let T := ordinaryStrideShift CohField (w + 1) d
  let q : Fin (w + 1) := ⟨d, hd⟩
  have hdm : ∀ i k : Fin (w + 1), i.val + d < k.val → (A false 1 - A false 0) i k = 0 := by
    intro i k h
    rw [Matrix.sub_apply]
    have h1 := hstat 1 (by omega) i k h
    change padWin (Qm false) (1 * p) w i k - padWin (Qm false) (0 * p) w i k = 0
    rw [h1, sub_self]
  have hinj := private_physical_local_injective cU
  have hp1 : 1 * p < N + 1 := by
    have := Nat.mul_le_mul_right p (show 1 ≤ M by omega); omega
  have hp2' : 1 * p + (d) < N + 1 := by
    have := Nat.mul_le_mul_right p (show 2 ≤ M by omega); omega
  let j₀ : Fin (w + 1) := q
  obtain ⟨hsum1, hz⟩ := hbits hp1 hp2'
  obtain ⟨zmf, zmt, zsf, zst, hzmf, hzmt, hzsf, hzst, hrmf, hrmt, hrsf, hrst⟩ := hz j₀ rfl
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
        -((firstEdgeBit R p (d) (cellSchur U) i.val : ℤ) : OtherField cU.top) := by
    intro R hR cutC' cutB₀ cutB₁ hcutW' Δ hΔ
    intro i
    by_cases hdi : d ≤ i.val
    · let i' : Fin (w + 1) := ⟨i.val - (d), by omega⟩
      have hT : (T * Δ) i i = Δ i' i := by
        rw [shift_mul_apply (K := CohField), dif_pos hdi]
      obtain ⟨z, hz1, hz2⟩ := cap_window_diag_residue cU R hR hfit1 (by omega) cutC' cutB₀
        cutB₁ hcutW' i' i (by simp only [i']; omega)
      refine ⟨z, ?_, ?_⟩
      · rw [hT, hz1, hΔ]
      · rw [hz2, hπ]
        have hb1 : 1 * p + (i.val - (d)) < N + 1 := by omega
        have hb2 : 1 * p + i.val < N + 1 := by omega
        have ha1 : i.val - (d) < N + 1 := by omega
        have ha2 : i.val < N + 1 := by omega
        have e1 : placedBit R (strideWindow hfit1 i') (strideWindow hfit1 i) (cellSchur U) =
            seatBit R (1 * p + (i.val - (d))) (1 * p + i.val) (cellSchur U) := by
          unfold seatBit; rw [dif_pos ⟨hb1, hb2⟩]; rfl
        have e2 : ¬ i'.val = 0 → placedBit R (strideWindow hfit0' i') (strideWindow hfit0' i)
            (cellSchur U) = seatBit R (i.val - (d)) i.val (cellSchur U) := by
          intro _; unfold seatBit; rw [dif_pos ⟨ha1, ha2⟩]
          congr 1 <;> exact Fin.ext (by simp [strideWindow, i'])
        unfold firstEdgeBit
        rw [if_pos hdi, e1]
        by_cases h0 : i'.val = 0
        · have : i.val = d := by simp only [i'] at h0; omega
          rw [if_pos h0, if_pos this]
        · have : ¬ i.val = d := by simp only [i'] at h0; omega
          rw [if_neg h0, if_neg this, e2 h0]
    · refine ⟨0, ?_, ?_⟩
      · rw [map_zero, shift_mul_apply (K := CohField), dif_neg hdi, mul_zero]
      · unfold firstEdgeBit
        rw [if_neg hdi]
        simp
  have hex := hexgen Rmf hH cutC cutB cutB' hcutW (A false 1 - A false 0)
    (by rw [hz0, hbMf 1 (by omega), hbMf 0 (by omega)])
  choose ys hys using hex
  have hpolar := mixed_first_edge_polarized hχ hW hI hF hNF hFTop hH hs hNH hHTop d hc0 hcw hstat
    r y hrS hyS hr0 hy0 hrsupp hysupp q rfl
  have hsb : seatBit Rmf (1 * p) (1 * p + d) (cellSchur U) =
      placedBit Rmf ⟨1 * p, hp1⟩ ⟨1 * p + d, hp2'⟩ (cellSchur U) :=
    dif_pos ⟨hp1, hp2'⟩
  have hfq : firstEdgeBit Rmf p d (cellSchur U) d =
      seatBit Rmf (1 * p) (1 * p + d) (cellSchur U) := by
    unfold firstEdgeBit
    rw [if_pos le_rfl, Nat.sub_self, Nat.add_zero, if_pos rfl, sub_zero]
  have hqv : q.val = d := rfl
  obtain ⟨hsum1, hz⟩ := hbits hp1 hp2'
  obtain ⟨zmf, zmt, zsf, zst, hzmf, hzmt, hzsf, hzst, hrmf, hrmt, hsum2, hprod⟩ := hz q rfl
  have hbMf1 := hbMf 1 (by omega)
  have hbMt1 := hbMt 1 (by omega)
  have key := cleared_mixed_edge_identity (privatePhysicalLocal cU) hinj
    (privatePhysicalLocal cU (selectedBirthMonic cU))
    (fun i => (T * (A false 1 - A false 0)) i i) q
    (padWin (Qm false) (1 * p) w 0 q) (padWin (Qm true) (1 * p) w 0 q) (r q) (y q)
    hpolar ys zmf zmt zsf zst (fun i => (hys i).1)
    (by rw [hzmf, ← hbMf1]) (by rw [hzmt, ← hbMt1]) hzsf hzst cU.regularResidue
  simp only [(hys _).2, map_sub, hrmf, hrmt] at key
  have hsum1' : ((placedBit Rmf ⟨1 * p, hp1⟩ ⟨1 * p + d, hp2'⟩ (cellSchur U) : ℤ) :
      OtherField cU.top) +
      ((placedBit (oneTailOriginalRead H hH hNH true) ⟨1 * p, hp1⟩
        ⟨1 * p + d, hp2'⟩ (cellSchur U) : ℤ) : OtherField cU.top) = 1 := by
    exact_mod_cast hsum1
  have hfq3 : ((firstEdgeBit Rmf p d (cellSchur U) q.val : ℤ) : OtherField cU.top) =
      ((placedBit Rmf ⟨1 * p, hp1⟩ ⟨1 * p + d, hp2'⟩ (cellSchur U) : ℤ) :
        OtherField cU.top) := by
    rw [hqv, hfq, hsb]
  have hfin : (((∑ i : Fin (w + 1), (firstEdgeBit Rmf p d (cellSchur U) i.val) ^ 2 : ℤ)) :
      OtherField cU.top) =
      ((((2 * placedBit Rmf ⟨1 * p, hp1⟩ ⟨1 * p + d, hp2'⟩ (cellSchur U) - 1) *
        ∑ i : Fin (w + 1), firstEdgeBit Rmf p d (cellSchur U) i.val : ℤ)) :
          OtherField cU.top) := by
    push_cast
    push_cast at key
    simp only [neg_sq, Finset.sum_neg_distrib] at key
    linear_combination key +
      (1 - cU.regularResidue zsf - cU.regularResidue zst -
        ((placedBit (oneTailOriginalRead H hH hNH true) ⟨1 * p, hp1⟩ ⟨1 * p + d, hp2'⟩
          (cellSchur U) : ℤ) : OtherField cU.top) -
        ((firstEdgeBit Rmf p d (cellSchur U) q.val : ℤ) : OtherField cU.top)) * hsum2 + hprod +
      (1 - ∑ i : Fin (w + 1),
        ((firstEdgeBit Rmf p d (cellSchur U) i.val : ℤ) : OtherField cU.top)) * hsum1' + hfq3
  rw [hsb]
  exact_mod_cast hfin

end SkewRestorationBash
