/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SymmetricRows
import SkewRestorationBash.Exit.CompensatedTraceAlgebra
import SkewRestorationBash.Exit.CapEdgeTraces
import SkewRestorationBash.Exit.SymmetricHedge
import SkewRestorationBash.Exit.CapEdgeCeiling
import SkewRestorationBash.Exit.CapEdgeOccupancy
import SkewRestorationBash.Exit.AllEastCapEdgeHcc
import SkewRestorationBash.Exit.AllEastPivots
import SkewRestorationBash.Exit.MateRowZero

/-!
# The change from the cap window to the first marked band is strictly lower, for every start

At an all-east one-tail entrance, with `c` the terminal start and `d = w - c`, the non-first rows of
`Z_σ - I_σ` (`I_σ` the cap window, `Z_σ` the first marked band) vanish through row `d` for every
`c` (the first half of the symmetric pivot, which does not use `c ≤ d`), and have no entry on or
above the diagonal (the compensated entering trace).  The mixed same-index traces, the entering
traces and the entering entries needed by `compensated_strict_lower` are the paired derivatives at
the raws `p + q` and `q`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}

section Readings

open SkewCoframeRigidity.Coframe (CohField)

variable {N p : ℕ}

/-- The entering derivative of one reading, as a path edge from the cap window to the first band. -/
theorem enter_edge (R : NoTailRead N) {q : ℕ} (hp : 0 < p) (hq : q ≤ w)
    (ha : p + (w + 1) ≤ N + 1) (cp : HasPhysicalSquareCutBefore R.diagram p)
    (c1 : HasPhysicalSquareCutBefore R.diagram (p + (w + 1))) :
    (matrixDerivative (rawLetterDerivation (p + q)) R.Q).submatrix
        (strideWindow (by omega : 0 + p + (w + 1) ≤ N + 1))
        (strideWindow (by omega : 0 + (w + 1) ≤ N + 1)) =
      noTailWindow R p (w + 1) * ordinaryStrideShift CohField (w + 1) q * noTailWindow R 0 (w + 1) +
        noTailWindow R p (w + 1) * lowerToeplitz w (colFn (noTailWindow R p (w + 1)) ⟨q, by omega⟩) -
        lowerToeplitz w (colFn (noTailWindow R p (w + 1)) ⟨q, by omega⟩) * noTailWindow R 0 (w + 1) := by
  have e1 := marked_edge R (a := 0) hp hq (by omega) (by omega) (by
    intro i; exact ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩)
    (by simpa using c1) cp
  rw [e1]
  simp only [Nat.zero_add]
  rw [connection_eq_colFn R hq ha]
  unfold pathEdge
  rfl


/-- The entering derivative matrix of a pair of windows. -/
noncomputable def entM (Z I : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (q : Fin (w + 1)) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
  Z * ordinaryStrideShift CohField (w + 1) q.val * I + Z * Lc Z q - Lc Z q * I

theorem entE_eq_entM (Z I : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (v j : Fin (w + 1)) :
    entE Z I v j = entM Z I v 0 j := rfl

/-- The shift commutes with a lower Toeplitz multiplier. -/
theorem shift_commute_lc (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (r : ℕ) (q : Fin (w + 1)) :
    Commute (ordinaryStrideShift CohField (w + 1) r) (Lc Z q) := by
  unfold Lc
  rw [lowerToeplitz_eq]
  exact no_tail_shift_commute r _

theorem trace_entM (Z I : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (r : ℕ) (q : Fin (w + 1)) :
    Matrix.trace (ordinaryStrideShift CohField (w + 1) r * entM Z I q) =
      Matrix.trace (ordinaryStrideShift CohField (w + 1) r * Z *
        ordinaryStrideShift CohField (w + 1) q.val * I) +
      Matrix.trace (ordinaryStrideShift CohField (w + 1) r * (Z - I) * Lc Z q) := by
  have := trace_pathEdge (ordinaryStrideShift CohField (w + 1) r)
    (ordinaryStrideShift CohField (w + 1) q.val) (Lc Z q) I Z (shift_commute_lc Z r q)
  unfold tracePair at this
  exact this

/-- **The entering derivative is paired.** -/
theorem cap_edge_entM_pair (H F : Bool → NoTailRead N)
    (hEq : (H false).Q + (H true).Q = (F false).Q + (F true).Q) (hp : 0 < p) (q : Fin (w + 1))
    (ha : p + (w + 1) ≤ N + 1)
    (hcuts : ∀ D ∈ ({H false, H true, F false, F true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram p ∧
        HasPhysicalSquareCutBefore D.diagram (p + (w + 1))) :
    entM (noTailWindow (H false) p (w + 1)) (noTailWindow (H false) 0 (w + 1)) q +
        entM (noTailWindow (H true) p (w + 1)) (noTailWindow (H true) 0 (w + 1)) q =
      entM (noTailWindow (F false) p (w + 1)) (noTailWindow (F false) 0 (w + 1)) q +
        entM (noTailWindow (F true) p (w + 1)) (noTailWindow (F true) 0 (w + 1)) q := by
  have hfit0 : 0 + (w + 1) ≤ N + 1 := by omega
  have h1 := no_tail_differentiate_pair H F hEq (p + q.val) (strideWindow hfit0)
    (strideWindow (by omega : 0 + p + (w + 1) ≤ N + 1))
  have hq : q.val ≤ w := by have := q.isLt; omega
  dsimp only at h1
  rw [enter_edge (H false) hp hq ha (hcuts _ (by simp)).1 (hcuts _ (by simp)).2,
    enter_edge (H true) hp hq ha (hcuts _ (by simp)).1 (hcuts _ (by simp)).2,
    enter_edge (F false) hp hq ha (hcuts _ (by simp)).1 (hcuts _ (by simp)).2,
    enter_edge (F true) hp hq ha (hcuts _ (by simp)).1 (hcuts _ (by simp)).2] at h1
  exact h1


theorem mixM_eq (Z I : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (r q : Fin (w + 1)) :
    mixM Z I r q =
      Matrix.trace (ordinaryStrideShift CohField (w + 1) r.val * Z *
        ordinaryStrideShift CohField (w + 1) q.val * Z) +
      Matrix.trace (ordinaryStrideShift CohField (w + 1) r.val * I *
        ordinaryStrideShift CohField (w + 1) q.val * I) -
      Matrix.trace (ordinaryStrideShift CohField (w + 1) r.val * entM Z I q) -
      Matrix.trace (ordinaryStrideShift CohField (w + 1) q.val * entM Z I r) := by
  rw [trace_entM, trace_entM]
  unfold mixM
  have hc : Matrix.trace (ordinaryStrideShift CohField (w + 1) r.val * I *
      ordinaryStrideShift CohField (w + 1) q.val * Z) =
      Matrix.trace (ordinaryStrideShift CohField (w + 1) q.val * Z *
        ordinaryStrideShift CohField (w + 1) r.val * I) := by
    have := Matrix.trace_mul_comm (ordinaryStrideShift CohField (w + 1) r.val * I)
      (ordinaryStrideShift CohField (w + 1) q.val * Z)
    simp only [Matrix.mul_assoc] at this ⊢
    exact this
  simp only [mul_sub, sub_mul, Matrix.trace_sub, Matrix.mul_assoc] at hc ⊢
  linear_combination (-1 : CohField) * hc

/-- **The same-index traces at a window are paired.** -/
theorem cap_self_pair (H F : Bool → NoTailRead N)
    (hEq : (H false).Q + (H true).Q = (F false).Q + (F true).Q) {a : ℕ}
    (h : a + (w + 1) ≤ N + 1)
    (hL : ∀ D ∈ ({H false, H true, F false, F true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram a)
    (hR : ∀ D ∈ ({H false, H true, F false, F true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    (r q : ℕ) (hq : q ≤ w) (hpos : 0 < q) :
    Matrix.trace (ordinaryStrideShift CohField (w + 1) r * noTailWindow (H false) a (w + 1) *
        ordinaryStrideShift CohField (w + 1) q * noTailWindow (H false) a (w + 1)) +
      Matrix.trace (ordinaryStrideShift CohField (w + 1) r * noTailWindow (H true) a (w + 1) *
        ordinaryStrideShift CohField (w + 1) q * noTailWindow (H true) a (w + 1)) =
    Matrix.trace (ordinaryStrideShift CohField (w + 1) r * noTailWindow (F false) a (w + 1) *
        ordinaryStrideShift CohField (w + 1) q * noTailWindow (F false) a (w + 1)) +
      Matrix.trace (ordinaryStrideShift CohField (w + 1) r * noTailWindow (F true) a (w + 1) *
        ordinaryStrideShift CohField (w + 1) q * noTailWindow (F true) a (w + 1)) := by
  have hh := no_tail_same_index_trace H F hEq h hL hR (q := q) (by omega) hpos r
  simpa only [tracePair, noTailWindow, dite_eq_left h] using hh

/-- The zero-offset traces at a window are paired. -/
theorem cap_self_pair_zero (H F : Bool → NoTailRead N)
    (hEq : (H false).Q + (H true).Q = (F false).Q + (F true).Q) {a : ℕ}
    (h : a + (w + 1) ≤ N + 1) (hN : 1 < N + 1)
    (hL : ∀ D ∈ ({H false, H true, F false, F true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram a)
    (hR : ∀ D ∈ ({H false, H true, F false, F true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram (a + (w + 1))) :
    Matrix.trace (ordinaryStrideShift CohField (w + 1) 0 * noTailWindow (H false) a (w + 1) *
        ordinaryStrideShift CohField (w + 1) 0 * noTailWindow (H false) a (w + 1)) +
      Matrix.trace (ordinaryStrideShift CohField (w + 1) 0 * noTailWindow (H true) a (w + 1) *
        ordinaryStrideShift CohField (w + 1) 0 * noTailWindow (H true) a (w + 1)) =
    Matrix.trace (ordinaryStrideShift CohField (w + 1) 0 * noTailWindow (F false) a (w + 1) *
        ordinaryStrideShift CohField (w + 1) 0 * noTailWindow (F false) a (w + 1)) +
      Matrix.trace (ordinaryStrideShift CohField (w + 1) 0 * noTailWindow (F true) a (w + 1) *
        ordinaryStrideShift CohField (w + 1) 0 * noTailWindow (F true) a (w + 1)) := by
  have hh := no_tail_self_of_original_pair H F hEq h hN hL hR (q := 0) (by omega)
  simpa only [tracePair, noTailWindow, dite_eq_left h] using hh


/-- **The mixed functional is paired.** -/
theorem mixM_pair_of (Zf If Zt It Zfs Ifs Zts Its : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (r q : Fin (w + 1))
    (hS1 : Matrix.trace (ordinaryStrideShift CohField (w + 1) r.val * Zf *
          ordinaryStrideShift CohField (w + 1) q.val * Zf) +
        Matrix.trace (ordinaryStrideShift CohField (w + 1) r.val * Zt *
          ordinaryStrideShift CohField (w + 1) q.val * Zt) =
      Matrix.trace (ordinaryStrideShift CohField (w + 1) r.val * Zfs *
          ordinaryStrideShift CohField (w + 1) q.val * Zfs) +
        Matrix.trace (ordinaryStrideShift CohField (w + 1) r.val * Zts *
          ordinaryStrideShift CohField (w + 1) q.val * Zts))
    (hS0 : Matrix.trace (ordinaryStrideShift CohField (w + 1) r.val * If *
          ordinaryStrideShift CohField (w + 1) q.val * If) +
        Matrix.trace (ordinaryStrideShift CohField (w + 1) r.val * It *
          ordinaryStrideShift CohField (w + 1) q.val * It) =
      Matrix.trace (ordinaryStrideShift CohField (w + 1) r.val * Ifs *
          ordinaryStrideShift CohField (w + 1) q.val * Ifs) +
        Matrix.trace (ordinaryStrideShift CohField (w + 1) r.val * Its *
          ordinaryStrideShift CohField (w + 1) q.val * Its))
    (hEq : entM Zf If q + entM Zt It q = entM Zfs Ifs q + entM Zts Its q)
    (hEr : entM Zf If r + entM Zt It r = entM Zfs Ifs r + entM Zts Its r) :
    mixM Zf If r q + mixM Zt It r q = mixM Zfs Ifs r q + mixM Zts Its r q := by
  rw [mixM_eq, mixM_eq, mixM_eq, mixM_eq]
  have h1 := congrArg (fun X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField =>
    Matrix.trace (ordinaryStrideShift CohField (w + 1) r.val * X)) hEq
  have h2 := congrArg (fun X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField =>
    Matrix.trace (ordinaryStrideShift CohField (w + 1) q.val * X)) hEr
  simp only [mul_add, Matrix.trace_add] at h1 h2
  linear_combination hS1 + hS0 - h1 - h2

end Readings


section Assembly

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate

-- The assembly elaborates the paired readings of all four windows at once.
set_option maxHeartbeats 1600000 in
/-- **The change from the cap window to the first marked band is strictly lower.**  For every
terminal start `c` and `d = w - c`, in both readings the non-first rows of `Z_σ - I_σ` vanish
through row `d` and have no entry on or above the diagonal. -/
theorem all_east_E_strictly_lower {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ) :
    ∀ c : Fin (χ.ω.width + 1),
      (∀ hcF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1),
        BlockCorner.ReaderStart (OneTailActualCap.ofCut _ χ.ω.width hcF) c) →
      ∀ (σ : Bool) (i j : Fin (χ.ω.width + 1)), 0 < i.val →
        (i.val ≤ χ.ω.width - c.val ∨ i.val ≤ j.val) →
        (noTailWindow (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH σ) 0 (χ.ω.width + 1)) i j = 0 := by
  classical
  intro c hcR
  obtain ⟨c₁, hcR₁, hc0, hcw, hstat⟩ := mate_band_stationary_above hχ hW hHH hI hph hshort hF hNF
    hFTop hH hs hNH hHTop hAE
  obtain ⟨c₃, hcR₃, -, -, hXint, -, -, hnf, -, -, hSrc⟩ :=
    source_window_increments hχ hW hHH hI hph hshort hF hNF hFTop hAE
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hcutF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
  have hcc₁ : c₁ = c := BlockCorner.ReaderStart.unique (hcR₁ hcutF) (hcR hcutF)
  have hcc₃ : c₃ = c := BlockCorner.ReaderStart.unique (hcR₃ hcutF) (hcR hcutF)
  subst hcc₁ hcc₃
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  let h := oneTailOriginalRead H hH hNH
  let f := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  have hN : N + 1 = span χ.D * p + w := hNF.symm.trans hFspan
  have h2p : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
  have hpos : 0 < p := by omega
  have ha : p + (w + 1) ≤ N + 1 := by omega
  have hfit0 : 0 + (w + 1) ≤ N + 1 := by omega
  have hEq : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hs (f false).top (f true).top (h false).top (h true).top
  have hGrid : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      OrdinaryRibbonGridCuts D.diagram (span χ.D) p w := by
    intro D hD
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    rcases hD with rfl | rfl | rfl | rfl
    · exact cH
    · exact cHr
    · exact cF
    · exact cFr
  have hcuts : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram p ∧
        HasPhysicalSquareCutBefore D.diagram (p + (w + 1)) ∧
        HasPhysicalSquareCutBefore D.diagram (w + 1) := by
    intro D hD
    refine ⟨by simpa using (hGrid D hD).1 1 (by omega) (by omega), ?_, ?_⟩
    · have := (hGrid D hD).2 1 (by omega)
      rwa [show 1 * p + w + 1 = p + (w + 1) by omega] at this
    · have := (hGrid D hD).2 0 (by omega)
      rwa [show 0 * p + w + 1 = w + 1 by omega] at this
  have cut0 : ∀ D : NoTailRead N, HasPhysicalSquareCutBefore D.diagram 0 := fun D i =>
    ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  have band1 : ∀ R : NoTailRead N, oneTailBand R p w 1 = noTailWindow R p (w + 1) := by
    intro R; simp [oneTailBand]
  have band0 : ∀ R : NoTailRead N, oneTailBand R p w 0 = noTailWindow R 0 (w + 1) := by
    intro R; simp [oneTailBand]
  have win : ∀ (R : NoTailRead N) (a : ℕ) (hb : a + (w + 1) ≤ N + 1),
      noTailWindow R a (w + 1) = R.Q.submatrix (strideWindow hb) (strideWindow hb) :=
    fun R a hb => dite_eq_left hb
  have hd0 : 0 < w - c₃.val := by omega
  have hdw : w - c₃.val ≤ w := by omega
  -- upper cuts of the change, both readings
  have UC : ∀ (σ : Bool) (a b : Fin (w + 1)), a.val + (w - c₃.val) < b.val →
      noTailWindow (h σ) p (w + 1) a b = noTailWindow (h σ) 0 (w + 1) a b := by
    intro σ a b hab
    have := hstat 1 (by omega) (by omega) σ a b hab
    rwa [band1, band0] at this
  -- the source
  have hfitp : 1 * p + (w + 1) ≤ N + 1 := by omega
  have hfit00 : 0 * p + (w + 1) ≤ N + 1 := by omega
  have hsrcF : noTailWindow (f false) p (w + 1) = noTailWindow (f false) 0 (w + 1) := by
    have e1 := padWin_eq_band_false hF hNF hFTop hfitp
    have e0 := padWin_eq_band_false hF hNF hFTop hfit00
    have h1 := hXint 1 (by omega) (by omega)
    have h1' : oneTailBand (f false) p w 1 = oneTailBand (f false) p w 0 := by
      rw [← e1, ← e0]; exact h1
    rw [← band1, ← band0]
    exact h1'
  have hsrcT : ∀ a b : Fin (w + 1), a ≠ 0 →
      noTailWindow (f true) p (w + 1) a b = noTailWindow (f true) 0 (w + 1) a b := by
    intro a b hab
    have e1 := padWin_eq_band_true hF hNF hFTop hfitp
    have e0 := padWin_eq_band_true hF hNF hFTop hfit00
    have h1 := hnf a b hab
    have h1' : oneTailBand (f true) p w 0 a b = oneTailBand (f true) p w 1 a b := by
      rw [← e1, ← e0]; exact h1
    rw [← band1, ← band0]
    exact h1'.symm
  have hUCs : ∀ a b : Fin (w + 1), a.val + (w - c₃.val) < b.val →
      noTailWindow (f true) p (w + 1) a b = noTailWindow (f true) 0 (w + 1) a b := by
    intro a b hab
    have h1 := hSrc true 0 1 (by omega) a b hab
    simp only [Nat.zero_add, Nat.one_mul, Nat.zero_mul] at h1
    have e1 := padWin_eq_band_true hF hNF hFTop hfitp
    have e0 := padWin_eq_band_true hF hNF hFTop hfit00
    simp only [Nat.one_mul] at e1
    simp only [Nat.zero_mul] at e0
    have h1' : (oneTailBand (f true) p w 1 - oneTailBand (f true) p w 0) a b = 0 := by
      rw [← e1, ← e0]; exact h1
    rw [Matrix.sub_apply, sub_eq_zero] at h1'
    rw [← band1, ← band0]
    exact h1'
  have hZpair : noTailWindow (h false) p (w + 1) + noTailWindow (h true) p (w + 1) =
      noTailWindow (f false) p (w + 1) + noTailWindow (f true) p (w + 1) := by
    rw [win _ p ha, win _ p ha, win _ p ha, win _ p ha]
    exact congrArg (fun X : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField =>
      X.submatrix (strideWindow ha) (strideWindow ha)) hEq
  have hIpair : noTailWindow (h false) 0 (w + 1) + noTailWindow (h true) 0 (w + 1) =
      noTailWindow (f false) 0 (w + 1) + noTailWindow (f true) 0 (w + 1) := by
    rw [win _ 0 hfit0, win _ 0 hfit0, win _ 0 hfit0, win _ 0 hfit0]
    exact congrArg (fun X : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField =>
      X.submatrix (strideWindow hfit0) (strideWindow hfit0)) hEq
  have hpair : (noTailWindow (h false) p (w + 1) - noTailWindow (h false) 0 (w + 1)) +
      (noTailWindow (h true) p (w + 1) - noTailWindow (h true) 0 (w + 1)) =
      (noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1)) +
      (noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1)) := by
    rw [sub_add_sub_comm, sub_add_sub_comm, hZpair, hIpair]
  have hdI : (⟨w - c₃.val, by omega⟩ : Fin (w + 1)).val = w - c₃.val := rfl
  have hIz : ∀ (σ : Bool) (b : Fin (w + 1)), noTailWindow (h σ) 0 (w + 1) 0 b = 0 := by
    intro σ b
    exact window_zero_first_row (h σ) hfit0 (by simpa using (hcuts _ (by cases σ <;> simp)).2.2) b
  have hIzs : ∀ b : Fin (w + 1), noTailWindow (f true) 0 (w + 1) 0 b = 0 :=
    fun b => window_zero_first_row (f true) hfit0 (by simpa using (hcuts _ (by simp)).2.2) b
  -- the ceiling, unconditionally
  have hcc := all_east_cap_edge_hcc hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE
  have ceilU := all_east_cap_edge_ceiling hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE
    (all_east_cap_edge_pole hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE hcc) c₃ hcR
  -- the pivots
  obtain ⟨c₄, hcR₄, hc04, hcw4, hD0d, hcap, hlast⟩ := mate_corner_pivots hχ hW hHH hI hph hshort hF
    hNF hFTop hH hs hNH hHTop hAE
  have hcc₄ : c₃ = c₄ := (BlockCorner.ReaderStart.unique (hcR₄ hcutF) (hcR hcutF)).symm
  subst hcc₄
  obtain ⟨c₅, hcR₅, -, -, hrowAll, -⟩ := mate_first_row_zero_above_terminal_span hχ hW hHH hI hph
    hshort hF hNF hFTop hH hs hNH hHTop hAE
  have hcc₅ : c₃ = c₅ := (BlockCorner.ReaderStart.unique (hcR₅ hcutF) (hcR hcutF)).symm
  subst hcc₅
  have hcuts2 : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram p ∧
        HasPhysicalSquareCutBefore D.diagram (p + (w + 1)) :=
    fun D hD => ⟨(hcuts D hD).1, (hcuts D hD).2.1⟩
  have hsrc : ∀ i j : Fin (w + 1), i ≠ 0 →
      (noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1)) i j = 0 ∧
      (noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1)) i j = 0 := by
    intro i j hij
    refine ⟨by rw [hsrcF, sub_self]; rfl, ?_⟩
    rw [Matrix.sub_apply, hsrcT i j hij, sub_self]
  have hceilN : ∀ σ : Bool, ∀ i j : Fin (w + 1), 0 < i.val → i.val + (w - c₃.val) ≤ j.val →
      noTailWindow (h σ) p (w + 1) i j = noTailWindow (h σ) 0 (w + 1) i j := by
    intro σ i j hi hij
    have := ceilU σ i j hi hij
    rw [Matrix.sub_apply, sub_eq_zero] at this
    exact this
  have hcd : c₃.val + (w - c₃.val) = w := by omega
  have hrows := symmetric_E_rows (w := w) (c := c₃.val) (d := w - c₃.val) hcd
    (noTailWindow (h false) p (w + 1)) (noTailWindow (h false) 0 (w + 1))
    (noTailWindow (h true) p (w + 1)) (noTailWindow (h true) 0 (w + 1))
    (noTailWindow (f false) p (w + 1)) (noTailWindow (f false) 0 (w + 1))
    (noTailWindow (f true) p (w + 1)) (noTailWindow (f true) 0 (w + 1))
    (symmetric_hedge h f hEq hpos (Fin.last w) (by simp [Fin.last]; omega) ha hcuts2)
    hsrc hpair
    (fun i j hij => by
      by_cases hi : i = 0
      · simp [dropFirstRow, hi]
      · simp only [dropFirstRow, hi, ↓reduceIte, Matrix.of_apply]
        exact ceilU false i j (Nat.pos_of_ne_zero (fun h0 => hi (Fin.ext h0))) hij)
    (fun a b ha hb => by
      have ha' : a = c₃ := Fin.ext ha
      have hb' : b = Fin.last w := Fin.ext hb
      have eF := hceilN false c₃ (Fin.last w) hc0 (by simp [Fin.last]; omega)
      have eT := hceilN true c₃ (Fin.last w) hc0 (by simp [Fin.last]; omega)
      rw [ha', hb', Matrix.sub_apply, eF, eT, ← Matrix.sub_apply]
      exact hcap)
    (fun a b ha hb => by
      have hb' : b = Fin.last w := Fin.ext hb
      by_cases ha0 : a = 0
      · have e1 := hrowAll 1 (by omega) (by omega) false b (by rw [hb]; omega)
        have e2 := hrowAll 1 (by omega) (by omega) true b (by rw [hb]; omega)
        rw [band1] at e1 e2
        rw [ha0, Matrix.sub_apply, e1, e2, sub_zero]
      · have hapos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha0 (Fin.ext h0))
        have eF := hceilN false a (Fin.last w) hapos (by simp [Fin.last]; omega)
        have eT := hceilN true a (Fin.last w) hapos (by simp [Fin.last]; omega)
        rw [hb', Matrix.sub_apply, eF, eT, hlast false a ha, hlast true a ha, sub_zero])
  have hIfs0 : ∀ b : Fin (w + 1), noTailWindow (f false) 0 (w + 1) 0 b = 0 :=
    fun b => window_zero_first_row (f false) hfit0 (by simpa using (hcuts _ (by simp)).2.2) b
  have hIzf : ∀ b : Fin (w + 1), noTailWindow (h false) 0 (w + 1) 0 b = 0 := fun b => hIz false b
  have hIzt : ∀ b : Fin (w + 1), noTailWindow (h true) 0 (w + 1) 0 b = 0 := fun b => hIz true b
  have hsup : ∀ b : Fin (w + 1), w - c₃.val < b.val →
      noTailWindow (h false) p (w + 1) 0 b = 0 ∧ noTailWindow (h true) p (w + 1) 0 b = 0 ∧
        noTailWindow (f true) p (w + 1) 0 b = 0 := by
    intro b hb
    refine ⟨?_, ?_, ?_⟩
    · have := hrowAll 1 (by omega) (by omega) false b hb
      rwa [band1] at this
    · have := hrowAll 1 (by omega) (by omega) true b hb
      rwa [band1] at this
    · have := hUCs 0 b (by simpa using hb)
      rw [this, hIzs b]
  have hcdne : noTailWindow (h false) p (w + 1) 0 ⟨w - c₃.val, by omega⟩ -
      noTailWindow (h true) p (w + 1) 0 ⟨w - c₃.val, by omega⟩ ≠ 0 := by
    have := hD0d
    change (oneTailBand (h false) p w 1 - oneTailBand (h true) p w 1) 0
      ⟨w - c₃.val, by omega⟩ ≠ 0 at this
    simpa only [band1, Matrix.sub_apply] using this
  have hN1 : 1 < N + 1 := by omega
  have hcutLp : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram p := fun D hD => (hcuts D hD).1
  have hcutRp : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram (p + (w + 1)) := fun D hD => (hcuts D hD).2.1
  have hcutL0 : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram 0 := fun D _ => cut0 D
  have hcutR0 : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram (0 + (w + 1)) := fun D hD => by
    simpa using (hcuts D hD).2.2
  have hdle : w - c₃.val ≤ w := by omega
  have hmain := compensated_strict_lower (w := w) (d := w - c₃.val) hdle
    (noTailWindow (h false) p (w + 1)) (noTailWindow (h false) 0 (w + 1))
    (noTailWindow (h true) p (w + 1)) (noTailWindow (h true) 0 (w + 1))
    (noTailWindow (f false) p (w + 1)) (noTailWindow (f false) 0 (w + 1))
    (noTailWindow (f true) p (w + 1)) (noTailWindow (f true) 0 (w + 1))
    hIzf hIzt hIfs0 hIzs hsrcF (fun i j hij => by rw [Matrix.sub_apply, hsrcT i j hij, sub_self]) hpair
    (fun i j hij => by
      by_cases hi : i = 0
      · simp [dropFirstRow, hi]
      · simp only [dropFirstRow, hi, ↓reduceIte, Matrix.of_apply]
        exact ceilU false i j (Nat.pos_of_ne_zero (fun h0 => hi (Fin.ext h0))) hij)
    hrows hsup hcdne
    (fun v hv => mixM_pair_of _ _ _ _ _ _ _ _ ⟨v, by omega⟩ ⟨w - c₃.val, by omega⟩
      (cap_self_pair h f hEq (a := p) ha hcutLp hcutRp v (w - c₃.val) hdle hd0)
      (cap_self_pair h f hEq (a := 0) hfit0 hcutL0 hcutR0 v (w - c₃.val) hdle hd0)
      (cap_edge_entM_pair h f hEq hpos ⟨w - c₃.val, by omega⟩ ha hcuts2)
      (cap_edge_entM_pair h f hEq hpos ⟨v, by omega⟩ ha hcuts2))
    (fun v hv => by
      rcases Nat.eq_zero_or_pos v with hv0 | hvpos
      · subst hv0
        exact mixM_pair_of _ _ _ _ _ _ _ _ ⟨0, by omega⟩ ⟨0, by omega⟩
          (cap_self_pair_zero h f hEq (a := p) ha hN1 hcutLp hcutRp)
          (cap_self_pair_zero h f hEq (a := 0) hfit0 hN1 hcutL0 hcutR0)
          (cap_edge_entM_pair h f hEq hpos ⟨0, by omega⟩ ha hcuts2)
          (cap_edge_entM_pair h f hEq hpos ⟨0, by omega⟩ ha hcuts2)
      · exact mixM_pair_of _ _ _ _ _ _ _ _ ⟨v, by omega⟩ ⟨v, by omega⟩
          (cap_self_pair h f hEq (a := p) ha hcutLp hcutRp v v (by omega) hvpos)
          (cap_self_pair h f hEq (a := 0) hfit0 hcutL0 hcutR0 v v (by omega) hvpos)
          (cap_edge_entM_pair h f hEq hpos ⟨v, by omega⟩ ha hcuts2)
          (cap_edge_entM_pair h f hEq hpos ⟨v, by omega⟩ ha hcuts2))
    (fun v hv => by
      have hh := cap_edge_entM_pair h f hEq hpos ⟨v, by omega⟩ ha hcuts2
      have := congrFun (congrFun hh 0) ⟨w - c₃.val, by omega⟩
      simpa only [entE_eq_entM, Matrix.add_apply] using this)
    (fun v hv => by
      have hh := cap_edge_entM_pair h f hEq hpos ⟨v, by omega⟩ ha hcuts2
      have := congrFun (congrFun hh 0) ⟨v, by omega⟩
      simpa only [entE_eq_entM, Matrix.add_apply] using this)
  intro σ i j hi hcase
  have hi0 : i ≠ 0 := fun h0 => by subst h0; simp at hi
  have hE : dropFirstRow (noTailWindow (h false) p (w + 1) - noTailWindow (h false) 0 (w + 1))
      i j = 0 := by
    rcases hcase with h' | h'
    · exact hrows i j h'
    · exact hmain i j h'
  simp only [dropFirstRow, hi0, ↓reduceIte, Matrix.of_apply] at hE
  have hoff : (noTailWindow (h false) p (w + 1) - noTailWindow (h false) 0 (w + 1)) i j +
      (noTailWindow (h true) p (w + 1) - noTailWindow (h true) 0 (w + 1)) i j = 0 := by
    have h1 := congrFun (congrFun hpair i) j
    simp only [Matrix.add_apply] at h1
    rw [h1, hsrcF, sub_self, Matrix.zero_apply, zero_add, Matrix.sub_apply, hsrcT i j hi0, sub_self]
  cases σ
  · exact hE
  · rw [hE, zero_add] at hoff
    exact hoff

end Assembly

end SkewRestorationBash
