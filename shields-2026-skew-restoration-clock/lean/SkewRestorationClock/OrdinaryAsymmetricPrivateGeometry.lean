/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.OrdinaryAsymmetricPrivatePhysical
import SkewGluing.Coding.Reversal

/-!
# The original private grid

The private interval is strictly outside the marked width in each reading.
Its source words are literal native words, both square cuts are the original
singleton-pin cuts, and the whole comparison is that of the unchanged mate.
-/

namespace SkewRestorationClock

open SkewGluing SkewGluing.MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

/-- In every original source private interval the directed row and column
words equal those in its first private interval. The private range is beyond
both contact phases, so this does not use any marked-head choice or asymmetry. -/
theorem private_source_words {ω : MarkedInner} {D : Diagram} {s t : ℤ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) {j : ℕ} (hj : j < span D)
    (i : Fin (ω.period.toNat - ω.width - 1)) :
    let w := ω.width
    let p := ω.period.toNat
    Xw (ω.compose D) ((w + 1 + j * p + i.val : ℕ) : ℤ) =
        Xw (ω.compose D) ((w + 1 + i.val : ℕ) : ℤ) ∧
      Yw (ω.compose D) ((w + 1 + j * p + i.val : ℕ) : ℤ) =
        Yw (ω.compose D) ((w + 1 + i.val : ℕ) : ℤ) := by
  intro w p
  let P := ω.period
  let M : ℤ := span D
  let r : ℤ := (w + 1 + i.val : ℕ)
  have hrw : ω.widthZ < r := by
    change (ω.width : ℤ) < ((ω.width + 1 + i.val : ℕ) : ℤ)
    push_cast
    omega
  have hrp : r < P := by
    have hi := i.isLt
    have hr : w + 1 + i.val < p := by dsimp [w, p] at *; omega
    have hz : r < (p : ℤ) := by
      change ((w + 1 + i.val : ℕ) : ℤ) < (p : ℤ)
      exact_mod_cast hr
    exact hz.trans_le (le_of_eq hω.1.period_toNat_cast)
  have hr : 0 < r := by
    change 0 < ((w + 1 + i.val : ℕ) : ℤ)
    positivity
  have hP : 0 < P := by dsimp [P]; omega
  have hhs : s < r := hph.2.1.trans_lt hrw
  have hht : t < r := hph.2.2.2.1.trans hrw
  have notA : r ∉ holesA ω.case s t := by
    cases ω.case <;> simp [holesA, hhs.ne', hht.ne']
  have notB : r ∉ holesB ω.case s t := by
    cases ω.case <;> simp [holesB, hhs.ne', hht.ne']
  have hs : (span (ω.compose D) : ℤ) = M * P + ω.widthZ := span_compose_Z hω.1 hD
  have read (k : ℤ) (hk : 0 ≤ k) (hkM : k < M) :
      Xw (ω.compose D) (k * P + r) = Xw ω.E r ∧
      Yw (ω.compose D) (k * P + r) = Yw ω.E r := by
    have hk₁ : 0 ≤ k * P := mul_nonneg hk hP.le
    have hk₂ : (k + 1) * P ≤ M * P := mul_le_mul_of_nonneg_right (by omega) hP.le
    rw [add_mul, one_mul] at hk₂
    have hW : 0 ≤ ω.widthZ := by unfold widthZ; positivity
    have hbd : k * P + r ≤ (span (ω.compose D) : ℤ) := by rw [hs]; omega
    have hdiv : (k * P + r - 1) / P = k := by
      apply ediv_eq_of_bounds hP
      · omega
      · rw [add_mul, one_mul]; omega
    have hread : natPos P M (k * P + r) = r := by
      rw [natPos, ite_eq_right (by omega), hdiv, min_eq_left (show k ≤ M - 1 by omega)]
      ring
    have hrem : (k * P + r) % P = r := by
      rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hr.le hrp]
    have hphase : ω.HasPhases s t := Or.inr ⟨hω.2, hph⟩
    obtain ⟨hx, hy⟩ := hω.1.compose_native hphase hp hD (k * P + r) (by omega) hbd
    change ((k * P + r) % P ∉ holesB ω.case s t →
      Xw (ω.compose D) (k * P + r) = Xw ω.E (natPos P M (k * P + r))) at hx
    change ((k * P + r) % P ∉ holesA ω.case s t →
      Yw (ω.compose D) (k * P + r) = Yw ω.E (natPos P M (k * P + r))) at hy
    rw [hrem, hread] at hx hy
    exact ⟨hx notB, hy notA⟩
  have hj' : (j : ℤ) < M := by
    change (j : ℤ) < (span D : ℤ)
    exact_mod_cast hj
  have hj₀ : (0 : ℤ) < M := lt_of_le_of_lt (by positivity : (0 : ℤ) ≤ j) hj'
  obtain ⟨hx, hy⟩ := read j (by positivity) hj'
  obtain ⟨hx₀, hy₀⟩ := read 0 le_rfl hj₀
  rw [zero_mul, zero_add] at hx₀ hy₀
  have harg : ((w + 1 + j * p + i.val : ℕ) : ℤ) = (j : ℤ) * P + r := by
    dsimp [r]
    rw [show (p : ℤ) = P from hω.1.period_toNat_cast]
    ring
  rw [harg]
  exact ⟨hx.trans hx₀.symm, hy.trans hy₀.symm⟩

/-- The ordinary HH private recurrence on the actual source and specified mate
uses the source compiler and original transported grid cuts. The only
marked-block observations needed are the physical top turn and one asymmetric
physical contrast; no individual mate flags at a marked head are prescribed. -/
theorem ordinary_asymmetric_private_words_of_original_grid
    {ω : MarkedInner} {D H : Diagram} {s t : ℤ} {n v : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hSize : n + 1 = span D * ω.period.toNat + ω.width)
    (hv : 0 < v) (hvM : v < span D)
    (hH0 : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hH1 : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    let M := span D
    let p := ω.period.toNat
    let w := ω.width
    let Hm : NoTailRead n := ⟨H, hH0⟩
    let Hp : NoTailRead n := ⟨rotate H, hH1⟩
    (noTailConnection Hm ((M - 1) * p) w 0 - noTailConnection Hp ((M - 1) * p) w 0 =
      -(noTailConnection Hm p w 0 - noTailConnection Hp p w 0)) →
    noTailConnection Hm (v * p) w 0 ≠ noTailConnection Hp (v * p) w 0 →
    ∀ j < M, ∀ i : Fin (p - w - 1),
      Xw H ((w + 1 + j * p + i.val : ℕ) : ℤ) = Xw H ((w + 1 + i.val : ℕ) : ℤ) ∧
      Yw H ((w + 1 + j * p + i.val : ℕ) : ℤ) = Yw H ((w + 1 + i.val : ℕ) : ℤ) := by
  intro M p w Hm Hp hTurn hAsym
  let F := ω.compose D
  let a := w + 1
  let d := p - w - 1
  have hF := hω.1.isConnectedSkew_compose hD
  have hw : 0 < w := by
    have h : (1 : ℤ) ≤ (w : ℤ) := hω.width_pos
    omega
  have hpZ : (p : ℤ) = ω.period := hω.1.period_toNat_cast
  have hp₀ : 0 < p := by omega
  have hw₀ : w < p := by
    have h := hω.1.2.2.1.2
    change (w : ℤ) < ω.period at h
    omega
  obtain ⟨hspan, cF, cFr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have hs : span F = M * p + w := hspan
  obtain ⟨cH, cHr⟩ := ordinary_ribbon_mate_grid_cuts hF hH hWhole hs hw₀ cF cFr
  have hTop {S : Diagram} (hS : IsConnectedSkew S) (hSspan : span S = M * p + w) :
      (cellProfile S).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hS, hSspan, hSize]
  let A : Bool → NoTailRead n | false => Hm | true => Hp
  let B : Bool → NoTailRead n
    | false => ⟨F, hTop hF hs⟩
    | true => ⟨rotate F, hTop (isConnectedSkew_rotate hF) (span_rotate.trans hs)⟩
  have hPair : (A false).Q + (A true).Q = (B false).Q + (B true).Q :=
    no_tail_q_pair hF hH hWhole (B false).top (B true).top (A false).top (A true).top
  let R : Set (NoTailRead n) := {A false, A true, B false, B true}
  have hgrid (S : NoTailRead n) (hS : S ∈ R) : OrdinaryRibbonGridCuts S.diagram M p w := by
    simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact cH
    · exact cHr
    · exact cF
    · exact cFr
  have hBound (j : ℕ) (hj : j < M) : a + j * p + d ≤ n + 1 := by
    have he := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at he
    change n + 1 = M * p + w at hSize
    change w + 1 + j * p + (p - w - 1) ≤ n + 1
    omega
  have hCuts (j : ℕ) (hj : j < M) (S : NoTailRead n) (hS : S ∈ R) :
      HasPhysicalSquareCutBefore S.diagram (a + j * p) ∧
        HasPhysicalSquareCutBefore S.diagram (a + j * p + d) := by
    have hg := hgrid S hS
    constructor
    · rw [show a + j * p = j * p + w + 1 by dsimp [a]; omega]
      exact hg.2 j hj
    · rw [show a + j * p + d = (j + 1) * p by
        rw [Nat.add_mul, one_mul]
        dsimp [a, d]
        omega]
      exact hg.1 (j + 1) (by omega) (by omega)
  have hConn (σ : Bool) : IsConnectedSkew (B σ).diagram := by
    cases σ
    · exact hF
    · exact isConnectedSkew_rotate hF
  have hSourceWords (σ : Bool) (j : ℕ) (hj : j < M) (i : Fin d) :
      Xw (B σ).diagram ((a + j * p + i.val : ℕ) : ℤ) = Xw (B σ).diagram ((a + i.val : ℕ) : ℤ) ∧
      Yw (B σ).diagram ((a + j * p + i.val : ℕ) : ℤ) = Yw (B σ).diagram ((a + i.val : ℕ) : ℤ) := by
    cases σ
    · exact private_source_words hω hp hph hD hj i
    · let i' : Fin (ω.rotate.period.toNat - ω.rotate.width - 1) :=
        ⟨i.val, by simpa only [MarkedInner.period_rotate, MarkedInner.width_rotate] using i.isLt⟩
      have h := private_source_words hω.rotate (by simpa only [MarkedInner.period_rotate] using hp)
        (hω.isPhases_rotate hph) (isConnectedSkew_rotate hD)
        (by simpa only [span_rotate] using hj) i'
      dsimp only at h
      rw [MarkedInner.rotate_compose hD.2.1 ω] at h
      simpa only [i', MarkedInner.period_rotate, MarkedInner.width_rotate] using h
  have hM : 0 < M := by omega
  have hBase : a + d ≤ n + 1 := by simpa only [zero_mul, add_zero] using hBound 0 hM
  have hSource (σ : Bool) (j : ℕ) (hj : j < M) :
      noTailWindow (B σ) (a + j * p) d = noTailWindow (B σ) a d := by
    have hm : B σ ∈ R := by cases σ <;> simp [R]
    have hC := hCuts j hj (B σ) hm
    have h0 := hCuts 0 hM (B σ) hm
    simp only [zero_mul, add_zero] at h0
    have he := no_tail_word_window_eq (B σ).diagram (hConn σ) (B σ).top (hBound j hj) hBase
      (by dsimp [a]; omega) (by dsimp [a]; omega) hC.1 hC.2 h0.1 h0.2 (hSourceWords σ j hj)
    simpa only [noTailWindow, dite_eq_left (hBound j hj), dite_eq_left hBase, NoTailRead.Q] using he
  have hN : 1 < n + 1 := by
    have hle := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
    rw [one_mul] at hle
    change n + 1 = M * p + w at hSize
    omega
  have hMarked (σ : Bool) : HasPhysicalSquareCutBefore (A σ).diagram (p + (w + 1)) := by
    have hm : A σ ∈ R := by cases σ <;> simp [R]
    simpa only [one_mul, Nat.add_assoc] using (hgrid _ hm).2 1 (by omega)
  have hUpper := ordinary_asymmetric_private_of_original_windows A B hN hp₀
    (by dsimp [a]; omega) hw hv hvM hPair hBound hCuts
    (fun k hk hkM S hm => (hgrid S hm).1 k hk hkM.le) hMarked hSource hTurn hAsym
  exact ordinary_asymmetric_private_words_of_windows Hm hH (by omega) hM hBound
    (fun j hj => hCuts j hj Hm (by simp [R, A])) hUpper

open scoped Matrix in
private theorem grid_connection_is_actual_corner {n ell w m k : ℕ}
    (D : NoTailRead n) (h : ell + (w + 1) ≤ n + 1) (L : BiasLocalRead w m k)
    (hL : D.Q.submatrix (strideWindow h) (strideWindow h) =
      L.normalizedHead ordinaryPhysicalBiasEval) :
    noTailConnection D ell w 0 = L.normalizedHead ordinaryPhysicalBiasEval 0 (Fin.last w) := by
  have hu : ell + w < n + 1 := by omega
  let u : Fin (n + 1) := ⟨ell + w, hu⟩
  change (if h' : ell + w < n + 1 then
    columnCoefficients (D.Q *ᵥ Pi.single (⟨ell + w, h'⟩ : Fin (n + 1)) 1) (ell + 0)
    else 0) = _
  rw [dite_eq_left hu, add_zero]
  exact ordinary_stride_constant_of_marked_head D.Q u (Fin.last w) h rfl L
    ordinaryPhysicalBiasEval hL

/-- The unordered native transfer supplies a genuinely nonzero physical
contrast at the same original differentiated driver. -/
theorem ordinary_asymmetric_grid_driver_contrast
    {n ell w m k k' am bm ap bp r : ℕ} (hw : 0 < w)
    (Hm Hp Fm Fp : NoTailRead n) (h : ell + (w + 1) ≤ n + 1)
    (Sm : BiasLocalRead w m k) (Sp : BiasLocalRead w m k')
    (Lm : BiasLocalRead w am bm) (Lp : BiasLocalRead w ap bp)
    {bitM bitP : Bool} (nativeM : OrdinaryNativeHH Sm r bitM)
    (nativeP : OrdinaryNativeHH Sp r bitP) (hAsym : bitM ≠ bitP)
    (hWhole : Hm.Q + Hp.Q = Fm.Q + Fp.Q)
    (hHm : Hm.Q.submatrix (strideWindow h) (strideWindow h) =
      Lm.normalizedHead ordinaryPhysicalBiasEval)
    (hHp : Hp.Q.submatrix (strideWindow h) (strideWindow h) =
      Lp.normalizedHead ordinaryPhysicalBiasEval)
    (hFm : Fm.Q.submatrix (strideWindow h) (strideWindow h) =
      Sm.normalizedHead ordinaryPhysicalBiasEval)
    (hFp : Fp.Q.submatrix (strideWindow h) (strideWindow h) =
      Sp.normalizedHead ordinaryPhysicalBiasEval) :
    noTailConnection Hm ell w 0 ≠ noTailConnection Hp ell w 0 := by
  rw [grid_connection_is_actual_corner Hm h Lm hHm, grid_connection_is_actual_corner Hp h Lp hHp]
  exact (ordinary_asymmetric_original_full_width_transfer hw Hm.Q Hp.Q Fm.Q Fp.Q h
    Sm Sp Lm Lp nativeM nativeP hAsym hWhole hHm hHp hFm hFp).2

private theorem private_raw_turn_corner {w : ℕ} (A : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    ordinaryCapTurn A 0 (Fin.last w) = A 0 (Fin.last w) := by
  change A (Fin.last w).rev (0 : Fin (w + 1)).rev = _
  rw [Fin.rev_last, Fin.rev_zero]

/-- At opposite true drivers reflection interchanges the upper corner of the
raw heads. The two normalizing gauges need not be equal or mutual inverses. -/
theorem ordinary_private_endpoint_top_turn
    {n ell ell' w am bm ap bp cm cp : ℕ}
    (Hm Hp : NoTailRead n) (h : ell + (w + 1) ≤ n + 1) (h' : ell' + (w + 1) ≤ n + 1)
    (Lm : BiasLocalRead w am bm) (Lp : BiasLocalRead w ap bp)
    (Rm : BiasLocalRead w cm bp) (Rp : BiasLocalRead w cp bm)
    (hLm : Hm.Q.submatrix (strideWindow h) (strideWindow h) =
      Lm.normalizedHead ordinaryPhysicalBiasEval)
    (hLp : Hp.Q.submatrix (strideWindow h) (strideWindow h) =
      Lp.normalizedHead ordinaryPhysicalBiasEval)
    (hRm : Hm.Q.submatrix (strideWindow h') (strideWindow h') =
      Rm.normalizedHead ordinaryPhysicalBiasEval)
    (hRp : Hp.Q.submatrix (strideWindow h') (strideWindow h') =
      Rp.normalizedHead ordinaryPhysicalBiasEval)
    (hRawM : Rm.head.embeddedInverse ordinaryPhysicalBiasEval =
      ordinaryCapTurn (Lp.head.embeddedInverse ordinaryPhysicalBiasEval))
    (hRawP : Rp.head.embeddedInverse ordinaryPhysicalBiasEval =
      ordinaryCapTurn (Lm.head.embeddedInverse ordinaryPhysicalBiasEval)) :
    noTailConnection Hm ell' w 0 - noTailConnection Hp ell' w 0 =
      -(noTailConnection Hm ell w 0 - noTailConnection Hp ell w 0) := by
  rw [grid_connection_is_actual_corner Hm h' Rm hRm, grid_connection_is_actual_corner Hp h' Rp hRp,
    grid_connection_is_actual_corner Hm h Lm hLm, grid_connection_is_actual_corner Hp h Lp hLp,
    Rm.ordinary_full_width_corner, Rp.ordinary_full_width_corner, Lm.ordinary_full_width_corner,
    Lp.ordinary_full_width_corner, hRawM, hRawP, private_raw_turn_corner, private_raw_turn_corner]
  exact (neg_sub _ _).symm

end SkewRestorationClock
