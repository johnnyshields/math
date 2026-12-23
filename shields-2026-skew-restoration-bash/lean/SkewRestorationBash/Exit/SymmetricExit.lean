/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SymmetricHedge
import SkewRestorationBash.Exit.AllEastPivots

/-!
# The symmetric pivot at an all-east entrance

At an all-east one-tail entrance with at least two grids, the cap-to-first-marked edge and the
same-index derivative give the symmetric identity at every `q` with `0 < q ≤ w`
(`symmetric_hedge`).  The source terms vanish (`source_window_increments`), the pair sums come from
the paired equality of the whole inverses, the first-row vanishing above the terminal span is
`mate_band_difference_row_zero`, and both pivots are `mate_corner_pivots`.  The pivot algebra
`symmetric_E_zero` then gives that the non-first rows of `Z_f - I_f` vanish, for `c ≤ d = w - c`.

The paper (`rs:symmetric-pivot`): "Two real pivots kill the symmetric defect."

**Conditional on** `hceil`: for the terminal start `c` and each reading, the change `Z_σ - I_σ` from
the cap window to the first marked band has no entry in a non-first row at an offset `≥ d = w - c`
(the paper's "vanishing of the changes at and above \(d\)", `subsec:private-suffix-e31`).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- **The symmetric pivot at an all-east entrance.** -/
theorem all_east_symmetric_E_zero {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ)
    (hceil : ∀ c : Fin (χ.ω.width + 1),
      (∀ hcF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1),
        BlockCorner.ReaderStart (OneTailActualCap.ofCut _ χ.ω.width hcF) c) →
      ∀ (σ : Bool) (i j : Fin (χ.ω.width + 1)), 0 < i.val →
        i.val + (χ.ω.width - c.val) ≤ j.val →
        (noTailWindow (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH σ) 0 (χ.ω.width + 1)) i j = 0) :
    ∃ c : Fin (χ.ω.width + 1), 0 < c.val ∧ c.val < χ.ω.width ∧
      (c.val ≤ χ.ω.width - c.val →
        dropFirstRow
          (noTailWindow (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width + 1) -
            noTailWindow (oneTailOriginalRead H hH hNH false) 0 (χ.ω.width + 1)) = 0) := by
  classical
  obtain ⟨c, hcR, hc0, hcw, hD0d, hcap, hlast⟩ := mate_corner_pivots hχ hW hHH hI hph hshort hF
    hNF hFTop hH hs hNH hHTop hAE
  obtain ⟨c₂, hcR₂, -, -, hrow⟩ := mate_band_difference_row_zero hχ hW hHH hI hph hshort hF hNF
    hFTop hH hs hNH hHTop hAE
  obtain ⟨c₃, hcR₃, -, -, hXint, -, -, hnf, -, -, -⟩ :=
    source_window_increments hχ hW hHH hI hph hshort hF hNF hFTop hAE
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hcutF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
  have hcc₂ : c₂ = c := BlockCorner.ReaderStart.unique (hcR₂ hcutF) (hcR hcutF)
  have hcc₃ : c₃ = c := BlockCorner.ReaderStart.unique (hcR₃ hcutF) (hcR hcutF)
  subst hcc₂ hcc₃
  refine ⟨c₃, hc0, hcw, fun hcd => ?_⟩
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  let h := oneTailOriginalRead H hH hNH
  let f := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  have hN : N + 1 = span χ.D * p + w := hNF.symm.trans hFspan
  have h2p : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
  have hpos : 0 < p := by omega
  have ha : p + (w + 1) ≤ N + 1 := by omega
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
        HasPhysicalSquareCutBefore D.diagram (p + (w + 1)) := by
    intro D hD
    refine ⟨by simpa using (hGrid D hD).1 1 (by omega) (by omega), ?_⟩
    have := (hGrid D hD).2 1 (by omega)
    rwa [show 1 * p + w + 1 = p + (w + 1) by omega] at this
  have band1 : ∀ R : NoTailRead N, oneTailBand R p w 1 = noTailWindow R p (w + 1) := by
    intro R; simp [oneTailBand]
  have band0 : ∀ R : NoTailRead N, oneTailBand R p w 0 = noTailWindow R 0 (w + 1) := by
    intro R; simp [oneTailBand]
  have win : ∀ (R : NoTailRead N) (a : ℕ) (hb : a + (w + 1) ≤ N + 1),
      noTailWindow R a (w + 1) = R.Q.submatrix (strideWindow hb) (strideWindow hb) :=
    fun R a hb => dite_eq_left hb
  have hfit0 : 0 + (w + 1) ≤ N + 1 := by omega
  -- the pair sums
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
  -- the source terms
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
  have hd : c₃.val + (w - c₃.val) = w := by omega
  have hceil' : ∀ σ : Bool, ∀ i j : Fin (w + 1), 0 < i.val → i.val + (w - c₃.val) ≤ j.val →
      noTailWindow (h σ) p (w + 1) i j = noTailWindow (h σ) 0 (w + 1) i j := by
    intro σ i j hi hij
    have := hceil c₃ hcR σ i j hi hij
    rw [Matrix.sub_apply, sub_eq_zero] at this
    exact this
  have hE := symmetric_E_zero (w := w) (c := c₃.val) (d := w - c₃.val) hd hcd
    (noTailWindow (h false) p (w + 1)) (noTailWindow (h false) 0 (w + 1))
    (noTailWindow (h true) p (w + 1)) (noTailWindow (h true) 0 (w + 1))
    (noTailWindow (f false) p (w + 1)) (noTailWindow (f false) 0 (w + 1))
    (noTailWindow (f true) p (w + 1)) (noTailWindow (f true) 0 (w + 1))
    (fun q hq => symmetric_hedge h f hEq hpos q (by omega) ha hcuts)
    (fun i j hij => by
      rw [hsrcF]
      refine ⟨by simp, ?_⟩
      rw [Matrix.sub_apply, hsrcT i j hij, sub_self])
    (by rw [sub_add_sub_comm, sub_add_sub_comm, hZpair, hIpair])
    (fun i j hij => by
      by_cases hi : i = 0
      · simp [dropFirstRow, hi]
      · simp only [dropFirstRow, hi, ↓reduceIte, Matrix.of_apply]
        exact hceil c₃ hcR false i j (Nat.pos_of_ne_zero (fun h0 => hi (Fin.ext h0))) hij)
    (fun a b ha hb => by
      have ha' : a = 0 := Fin.ext ha
      have hb' : b = ⟨w - c₃.val, by omega⟩ := Fin.ext hb
      rw [ha', hb', ← band1, ← band1]
      exact hD0d)
    (fun a b ha hb => by
      have ha' : a = c₃ := Fin.ext ha
      have hb' : b = Fin.last w := Fin.ext hb
      have eF := hceil' false c₃ (Fin.last w) hc0 (by simp [Fin.last]; omega)
      have eT := hceil' true c₃ (Fin.last w) hc0 (by simp [Fin.last]; omega)
      rw [ha', hb', Matrix.sub_apply, eF, eT, ← Matrix.sub_apply]
      exact hcap)
    (fun a b ha hb => by
      have hb' : b = Fin.last w := Fin.ext hb
      by_cases ha0 : a = 0
      · have := hrow 1 (by omega) (by omega) b (by rw [hb]; omega)
        rw [ha0]
        rw [band1, band1] at this
        exact this
      · have hapos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha0 (Fin.ext h0))
        have eF := hceil' false a (Fin.last w) hapos (by simp [Fin.last]; omega)
        have eT := hceil' true a (Fin.last w) hapos (by simp [Fin.last]; omega)
        rw [hb', Matrix.sub_apply, eF, eT, hlast false a ha, hlast true a ha, sub_zero])
  exact hE

end SkewRestorationBash
