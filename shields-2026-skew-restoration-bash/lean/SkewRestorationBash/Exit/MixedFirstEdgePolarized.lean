/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedInteriorEAN
import SkewRestorationBash.Exit.OneTailFirstEdgeEAN

/-!
# The polarized first-edge identity with two source corrections

On the first grid edge \(0\to1\) the mixed source differs from its first window by a first-row
tensor \(e_0\otimes r\) in the forward reading and \(e_0\otimes y\) in the turned reading.  The
paired polarization of the four windows, with the offset-\(d\) diagonal \(x_i=(T(A_1-A_0))_{ii}\)
of the forward mate increment, \(T\) the shift by \(d\), gives
\[
\sum_i x_i^2=(a-b)\sum_i x_i+(\rho+\sigma)\,(x_q+b-\rho-\sigma)+\rho\sigma ,
\]
with \(q=d\), \(\rho=r_q\), \(\sigma=y_q\), and \(a,b\) the \((0,q)\) entries of the two mate
windows at the first interior site.  The one-tail edge is \(\rho=0\).  Clearing by the monic of the
prime and reading at its residue turns this into the occupancy equation.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 1600000 in
/-- **The polarized first-edge identity.** -/
theorem mixed_first_edge_polarized {χ : Chart} {H : Diagram} {N : ℕ}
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
      (hrS : padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (1 * χ.ω.period.toNat) χ.ω.width -
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (0 * χ.ω.period.toNat) χ.ω.width =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) r) →
      (hyS : padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (1 * χ.ω.period.toNat) χ.ω.width -
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (0 * χ.ω.period.toNat) χ.ω.width =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y) →
      (hr0 : ∀ b, padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
      (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0) →
      (hy0 : ∀ b, padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
      (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0) →
      (hrsupp : ∀ b : Fin (χ.ω.width + 1), d < b.val → r b = 0) →
      (hysupp : ∀ b : Fin (χ.ω.width + 1), d < b.val → y b = 0) →
    ∀ q : Fin (χ.ω.width + 1), q.val = d →
      ∑ i : Fin (χ.ω.width + 1),
          ((ordinaryStrideShift CohField (χ.ω.width + 1) d *
            (padWin (padSource (cellProfile H).2 hHTop false) (1 * χ.ω.period.toNat) χ.ω.width -
              padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat)
                χ.ω.width)) i i) ^ 2 =
        (padWin (padSource (cellProfile H).2 hHTop false) (1 * χ.ω.period.toNat) χ.ω.width 0 q -
            padWin (padSource (cellProfile H).2 hHTop true) (1 * χ.ω.period.toNat)
              χ.ω.width 0 q) *
          ∑ i : Fin (χ.ω.width + 1),
            (ordinaryStrideShift CohField (χ.ω.width + 1) d *
              (padWin (padSource (cellProfile H).2 hHTop false) (1 * χ.ω.period.toNat) χ.ω.width -
                padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat)
                  χ.ω.width)) i i +
        (r q + y q) *
          ((ordinaryStrideShift CohField (χ.ω.width + 1) d *
            (padWin (padSource (cellProfile H).2 hHTop false) (1 * χ.ω.period.toNat) χ.ω.width -
              padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat)
                χ.ω.width)) q q +
            padWin (padSource (cellProfile H).2 hHTop true) (1 * χ.ω.period.toNat) χ.ω.width 0 q -
            r q - y q) + r q * y q := by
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
  have hd : d < w + 1 := by omega
  intro r y hrS hyS hr0 hy0 hrsupp hysupp q hqd
  let T := ordinaryStrideShift CohField (w + 1) d
  let e0 : Fin (w + 1) → CohField := Pi.single 0 1
  have hdm : ∀ i k : Fin (w + 1), i.val + d < k.val → (A false 1 - A false 0) i k = 0 := by
    intro i k h
    rw [Matrix.sub_apply]
    have h1 := hstat 1 (by omega) i k h
    change padWin (Qm false) (1 * p) w i k - padWin (Qm false) (0 * p) w i k = 0
    rw [h1, sub_self]
  have hΔ : (A false 1 - S false 1) - (A false 0 - S false 0) =
      (A false 1 - A false 0) - Matrix.vecMulVec e0 r := by
    rw [← hrS]; change _ = _ - (S false 1 - S false 0); abel
  have hpol := boundary_edge_energy_val T (Shields.toeplitzLower (cc false 1 d) (w + 1))
    (Shields.toeplitzLower (cc true 1 d) (w + 1))
    (Shields.toeplitzLower (ff false 1 d) (w + 1))
    (Shields.toeplitzLower (ff true 1 d) (w + 1))
    (A false 0) (A false 1) (A true 0) (A true 1) (S false 0) (S false 1) (S true 0) (S true 1)
    (no_tail_shift_commute _ _) (no_tail_shift_commute _ _) (no_tail_shift_commute _ _)
    (no_tail_shift_commute _ _) (hNode 0 (by omega)) (hNode 1 (by omega))
    (hEdge 0 d (by omega) hd) (hSelf 0 (by omega) d hd) (hSelf 1 (by omega) d hd)
  have hq : q = ⟨d, hd⟩ := Fin.ext hqd
  subst hq
  let q : Fin (w + 1) := ⟨d, hd⟩
  have hrS' : S false 1 - S false 0 = Matrix.vecMulVec e0 r := hrS
  have hyS' : S true 1 - S true 0 = Matrix.vecMulVec e0 y := hyS
  rw [hΔ, hrS', hyS'] at hpol
  have hTe0 : T *ᵥ e0 = Pi.single q 1 := by
    simpa [T, e0, q] using shift_mulVec_first (K := CohField) (n := w + 1) (q := d) (by omega)
  have hlowM : ∀ i k : Fin (w + 1), i < k → (T * (A false 1 - A false 0)) i k = 0 :=
    bnd_shift_mul_lower d _ (fun a b h => hdm a b h)
  have hTr : ∀ u : Fin (w + 1) → CohField, (∀ b : Fin (w + 1), d < b.val → u b = 0) →
      ∀ i k : Fin (w + 1), i < k → (T * Matrix.vecMulVec e0 u) i k = 0 := by
    intro u hu i k hik
    rw [Matrix.mul_vecMulVec, hTe0, Matrix.vecMulVec_apply]
    by_cases hi : i = q
    · subst hi; rw [hu k (by have : (q : Fin (w + 1)) < k := hik; exact this), mul_zero]
    · simp [Pi.single_apply, hi]
  have hlowΔ : ∀ i k : Fin (w + 1), i < k →
      (T * (A false 1 - A false 0 - Matrix.vecMulVec e0 r)) i k = 0 := by
    intro i k hik
    rw [Matrix.mul_sub, Matrix.sub_apply, hlowM i k hik, hTr r hrsupp i k hik, sub_zero]
  have hxΔ : ∀ i : Fin (w + 1), (T * (A false 1 - A false 0 - Matrix.vecMulVec e0 r)) i i =
      (T * (A false 1 - A false 0)) i i - (if i = q then r q else 0) := by
    intro i
    rw [Matrix.mul_sub, Matrix.sub_apply, Matrix.mul_vecMulVec, hTe0, Matrix.vecMulVec_apply]
    by_cases hi : i = q
    · subst hi; simp
    · simp [Pi.single_apply, hi]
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
  have hlead := tracePair_self_eq_sum_squares T _ hlowΔ
  have hcr : Matrix.vecMulVec e0 r - Matrix.vecMulVec e0 y =
      Matrix.vecMulVec e0 (fun b => r b - y b) := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_sub]
  have hcross : tracePair T T (Matrix.vecMulVec e0 (fun b => r b - y b))
      (A false 1 - A false 0 - Matrix.vecMulVec e0 r) =
      (r q - y q) * (T * (A false 1 - A false 0 - Matrix.vecMulVec e0 r)) q q := by
    unfold tracePair
    have : T * Matrix.vecMulVec e0 (fun b => r b - y b) * T *
        (A false 1 - A false 0 - Matrix.vecMulVec e0 r) =
        T * Matrix.vecMulVec e0 (fun b => r b - y b) *
          (T * (A false 1 - A false 0 - Matrix.vecMulVec e0 r)) := by
      simp only [Matrix.mul_assoc]
    rw [this, trace_mul_vecMulVec_mul, hTe0,
      dot_mulVec_single_support (fun b => r b - y b) _ q
        (fun k hk => by simp [hrsupp k hk, hysupp k hk]) (fun k hk => hlowΔ k q hk)]
  have hcc1 : ∀ (u : Fin (w + 1) → CohField), (∀ b : Fin (w + 1), d < b.val → u b = 0) →
      ∀ f g : ℕ → CohField,
      Matrix.trace (T * Matrix.vecMulVec e0 u *
        (Shields.toeplitzLower f (w + 1) - Shields.toeplitzLower g (w + 1))) = u q * (f 0 - g 0) := by
    intro u hu f g
    rw [trace_mul_vecMulVec_mul, hTe0,
      dot_mulVec_single_support u _ q hu (fun k hk => hWlow _ _ k q hk), hWdiag]
  have hW1 : Matrix.trace (T * (A false 1 - A false 0 - Matrix.vecMulVec e0 r) *
      (Shields.toeplitzLower (cc false 1 d) (w + 1) - Shields.toeplitzLower (cc true 1 d) (w + 1))) =
      (cc false 1 d 0 - cc true 1 d 0) *
        ∑ i : Fin (w + 1), (T * (A false 1 - A false 0 - Matrix.vecMulVec e0 r)) i i := by
    rw [trace_mul_lower _ _ hlowΔ (fun i k h => hWlow _ _ i k h), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hWdiag, mul_comm]
  rw [hlead, hcr, hcross, hW1, hcc1 r hrsupp, hcc1 y hysupp] at hpol
  -- the connection constants
  have hS0 : ∀ σ : Bool, ∀ b, (σ = false → S false 0 0 b = 0) ∧ (σ = true → S true 0 0 b = 0) :=
    fun σ b => ⟨fun _ => hr0 b, fun _ => hy0 b⟩
  have hSq1 : S false 1 0 q = r q := by
    have h := congrFun (congrFun hrS' 0) q
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, e0, Pi.single_eq_same, one_mul] at h
    have h0 : S false 0 0 q = 0 := hr0 q
    rw [h0, sub_zero] at h; exact h
  have hSq2 : S true 1 0 q = y q := by
    have h := congrFun (congrFun hyS' 0) q
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, e0, Pi.single_eq_same, one_mul] at h
    have h0 : S true 0 0 q = 0 := hy0 q
    rw [h0, sub_zero] at h; exact h
  have hff : ∀ σ : Bool, ff σ 1 d 0 = S σ 1 0 q := by
    intro σ
    have hu : 1 * p + d < N + 1 + 1 := by
      have := Nat.mul_le_mul_right p (show 2 ≤ M by omega); omega
    have hlt : 1 * p + 0 < N + 1 + 1 := by omega
    simp only [ff, dif_pos hu]
    rw [Matrix.mulVec_single_one]
    simp only [columnCoefficients, dif_pos hlt]
    simp only [S, padWin_eq _ (hfit 1 (by omega))]
    rfl
  have hccw : ∀ σ : Bool, cc σ 1 d 0 = padWin (Qm σ) (1 * p) w 0 q := by
    intro σ
    have hu : 1 * p + d < N + 1 + 1 := by
      have := Nat.mul_le_mul_right p (show 2 ≤ M by omega); omega
    have hlt : 1 * p + 0 < N + 1 + 1 := by omega
    simp only [cc, dif_pos hu]
    rw [Matrix.mulVec_single_one, padWin_eq _ (hfit 1 (by omega))]
    simp only [columnCoefficients, dif_pos hlt]
    rfl
  rw [hff false, hff true, hSq1, hSq2, hccw false, hccw true] at hpol
  -- expand the sums
  have hsq : ∑ i : Fin (w + 1), ((T * (A false 1 - A false 0 - Matrix.vecMulVec e0 r)) i i) ^ 2 =
      ∑ i : Fin (w + 1), ((T * (A false 1 - A false 0)) i i) ^ 2 -
        2 * r q * (T * (A false 1 - A false 0)) q q + r q ^ 2 := by
    have h1 : ∀ i : Fin (w + 1), ((T * (A false 1 - A false 0 - Matrix.vecMulVec e0 r)) i i) ^ 2 =
        ((T * (A false 1 - A false 0)) i i) ^ 2 +
          (if i = q then r q ^ 2 - 2 * r q * (T * (A false 1 - A false 0)) q q else 0) := by
      intro i
      rw [hxΔ i]
      by_cases hi : i = q
      · subst hi; simp; ring
      · simp [hi]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_ite_eq' ]
    simp; ring
  have hsum : ∑ i : Fin (w + 1), (T * (A false 1 - A false 0 - Matrix.vecMulVec e0 r)) i i =
      ∑ i : Fin (w + 1), (T * (A false 1 - A false 0)) i i - r q := by
    rw [Finset.sum_congr rfl fun i _ => hxΔ i, Finset.sum_sub_distrib]
    simp
  rw [hsq, hsum, hxΔ q] at hpol
  simp only [if_true] at hpol
  change _ = _
  linear_combination hpol

end SkewRestorationBash
