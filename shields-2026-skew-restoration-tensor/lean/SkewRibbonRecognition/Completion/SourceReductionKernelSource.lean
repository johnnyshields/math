-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionKernelSource.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionKernelSource.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionKernelSource.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionKernelTop
import SkewRibbonRecognition.Completion.SourceReductionNativeBlocks

/-!
# The graded data of the native bordered matrix

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): the native matrix `N`, the port rows `P`, the port columns `Q₀` and the raised matrix
`K_Q`, with the potentials `pot` of the labels, the port potentials `2 X_x`, `2 Y_y` and the tag
`t_* = r L₀ + 2v - w`, satisfy the hypotheses of `GradedKernel` (`nativeGraded`): every entry has
the weight of its cost and an even pivot weight, and a placement of the tag costs at least `2 L₀`,
with equality only between two vertices of odd potential, so never at a port.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix SkewGluing SkewRibbonRecognition.Comparison

section sourceGraded

variable {r v w s t : ℤ} {k : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
  (I C : Finset ℤ) (hI : I.card = k) (hC : C.card = k) (xs ys : m → ℕ)
  (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r) (hs0 : 0 ≤ s) (hs : s ≤ v) (ht0 : 0 ≤ t) (ht : t ≤ v)
  (hw0 : 0 ≤ w) (hwv : w < v) (M : ℕ)
  (hIb : ∀ x ∈ I, 0 ≤ x ∧ x ≤ r * M + v) (hCb : ∀ x ∈ C, 0 ≤ x ∧ x ≤ r * M + v)
  (hxs : ∀ x, xs x ≤ M) (hys : ∀ y, ys y ≤ M)
  (hpos : ∀ a : Fin k, pot r v (I.orderEmbOfFin hI a) = pot r v (C.orderEmbOfFin hC a))
  (n : ℕ+) (L0 : ℤ) (hL : 0 < L0) (hn : (n : ℤ) = r * L0 + 2 * v - w)

include hr hv0 hv hs0 hs ht0 ht hw0 hwv hIb hCb hxs hys hpos hL hn in
/-- **The graded data of the native bordered matrix.** -/
theorem nativeGraded :
    GradedKernel r v n (2 * L0) (2 * (M : ℤ)) (nativeNΛ I C hI hC) (nativePΛ r s C hC xs)
      (nativeQΛ r t I hI ys) (nativeKΛ r s t (r * M + v - w) I C hI hC xs ys)
      (fun a => pot r v (I.orderEmbOfFin hI a)) (fun x => 2 * (xs x : ℤ))
      (fun y => 2 * (ys y : ℤ)) := by
  have hwv' : w ≤ v := hwv.le
  have tagE : ∀ x y : ℤ, ZDeg (pivW r v) (pot r v x - pot r v y - 2 * L0) (dh n (hh (x - y))) := by
    intro x y
    refine dh_hh_zdeg n _ fun hm => ?_
    have := (tag_cost hr hv0 hv (L0 := L0) (e := 2 * v - w) (by omega) (x := x) (y := y)
      (by rw [hm, hn]; ring)).1
    omega
  have tagS : ∀ x y : ℤ, pot r v x % 2 = 0 →
      ZDeg (pivW r v) (pot r v x - pot r v y - 2 * L0 - 1) (dh n (hh (x - y))) := by
    intro x y hx
    refine dh_hh_zdeg n _ fun hm => ?_
    have := tag_cost hr hv0 hv (L0 := L0) (e := 2 * v - w) (by omega) (x := x) (y := y)
      (by rw [hm, hn]; ring)
    by_contra hlt
    have h2 : pot r v x - pot r v y = 2 * L0 := by omega
    have := this.2 h2
    omega
  have tagS' : ∀ x y : ℤ, pot r v y % 2 = 0 →
      ZDeg (pivW r v) (pot r v x - pot r v y - 2 * L0 - 1) (dh n (hh (x - y))) := by
    intro x y hy
    refine dh_hh_zdeg n _ fun hm => ?_
    have := tag_cost hr hv0 hv (L0 := L0) (e := 2 * v - w) (by omega) (x := x) (y := y)
      (by rw [hm, hn]; ring)
    by_contra hlt
    have h2 : pot r v x - pot r v y = 2 * L0 := by omega
    have := this.2 h2
    omega
  have hpe : ∀ x : ℕ, x ≤ M → ∀ {u : ℤ}, 0 ≤ u → u ≤ v → pot r v (r * (x : ℤ) + u) = 2 * x :=
    fun x _ u h0 h1 => pot_port hr hv h0 h1 x
  have pP : ∀ x : m, pot r v (r * (xs x : ℤ) + s) = 2 * (xs x : ℤ) := fun x =>
    pot_port hr hv hs0 hs (xs x)
  have pQ : ∀ y : m, pot r v (r * (ys y : ℤ) + t) = 2 * (ys y : ℤ) := fun y =>
    pot_port hr hv ht0 ht (ys y)
  refine
    { lam_pos := by omega
      lam_even := by omega
      c0_even := by omega
      pr_even := fun x => by omega
      pc_even := fun y => by omega
      hN := fun a b => ?_
      hP := fun x b => ?_
      hQ := fun a y => ?_
      hK := fun a b => ?_
      eN := fun a b => EvenW.hh _
      eP := fun x b => EvenW.hh _
      eQ := fun a y => EvenW.hh _
      eK := fun a b => ?_
      tagN := fun a b hne => ?_
      dP := fun x b => ?_
      dQ := fun a y => ?_
      dP' := fun x b _ => ?_
      dQ' := fun a y _ => ?_
      dK := fun a b => ?_ }
  · have := entry_zdeg hr hv0 hv (I.orderEmbOfFin hI a) (C.orderEmbOfFin hC b)
    rwa [← hpos b] at this
  · have := entry_zdeg hr hv0 hv (r * (xs x : ℤ) + s) (C.orderEmbOfFin hC b)
    rwa [pP, ← hpos b] at this
  · have := entry_zdeg hr hv0 hv (I.orderEmbOfFin hI a) (r * (ys y : ℤ) + t)
    rwa [pQ] at this
  · rcases a with i | x' <;> rcases b with j | y'
    · have := raised_entry_zdeg_native hr hv0 hv hw0 hwv' M (x := I.orderEmbOfFin hI i)
        (y := C.orderEmbOfFin hC j) (hIb _ (I.orderEmbOfFin_mem hI i)).1
        (hCb _ (C.orderEmbOfFin_mem hC j)).1 (hCb _ (C.orderEmbOfFin_mem hC j)).2
      rw [← hpos j] at this
      simpa [nativeKΛ] using this
    · have := raised_entry_zdeg_native hr hv0 hv hw0 hwv' M (x := I.orderEmbOfFin hI i)
        (y := r * (ys y' : ℤ) + t) (hIb _ (I.orderEmbOfFin_mem hI i)).1
        (by have := hys y'; nlinarith) (by have := hys y'; nlinarith)
      rw [pQ] at this
      simpa [nativeKΛ] using this
    · have := raised_entry_zdeg_native hr hv0 hv hw0 hwv' M (x := r * (xs x' : ℤ) + s)
        (y := C.orderEmbOfFin hC j) (by have := hxs x'; nlinarith)
        (hCb _ (C.orderEmbOfFin_mem hC j)).1 (hCb _ (C.orderEmbOfFin_mem hC j)).2
      rw [pP, ← hpos j] at this
      simpa [nativeKΛ] using this
    · have := raised_entry_zdeg_native hr hv0 hv hw0 hwv' M (x := r * (xs x' : ℤ) + s)
        (y := r * (ys y' : ℤ) + t) (by have := hxs x'; nlinarith)
        (by have := hys y'; nlinarith) (by have := hys y'; nlinarith)
      rw [pP, pQ] at this
      simpa [nativeKΛ] using this
  · exact EvenW.hh _
  · have hl : (I.orderEmbOfFin hI a - C.orderEmbOfFin hC b) = (n : ℤ) := by
      by_contra hne'
      apply hne
      show dh n (hh _) = 0
      rw [dh_hh, if_neg hne']
    have := tag_cost hr hv0 hv (L0 := L0) (e := 2 * v - w) (by omega)
      (x := I.orderEmbOfFin hI a) (y := C.orderEmbOfFin hC b) (by rw [hl, hn]; ring)
    rw [← hpos b] at this
    refine ⟨?_, by omega, fun h => ?_⟩
    · show ZDeg _ 0 (dh n (hh _))
      rw [dh_hh, if_pos hl]
      refine ZDeg.of_wdeg (k := 0) ?_
      rw [← map_one (MvPolynomial.C (σ := ℕ+) (R := ℚ))]; exact WDeg.const 1
    · have := this.2 h
      exact this
  · have := tagE (r * (xs x : ℤ) + s) (C.orderEmbOfFin hC b)
    rwa [pP, ← hpos b] at this
  · have := tagE (I.orderEmbOfFin hI a) (r * (ys y : ℤ) + t)
    rwa [pQ] at this
  · have := tagS (r * (xs x : ℤ) + s) (C.orderEmbOfFin hC b) (by rw [pP]; omega)
    rwa [pP, ← hpos b] at this
  · have := tagS' (I.orderEmbOfFin hI a) (r * (ys y : ℤ) + t) (by rw [pQ]; omega)
    rwa [pQ] at this
  · have key : ∀ x y : ℤ, ZDeg (pivW r v) (2 * (M : ℤ) + pot r v x - pot r v y - 2 * L0)
        (dh n (hh (r * M + v - w + x - y))) := by
      intro x y
      refine dh_hh_zdeg n _ fun hm => ?_
      have := pot_sub_ge_raised hr hv0 hv (w := w) (L0 := L0) M (x := x) (y := y)
        (by rw [hm, hn])
      omega
    rcases a with i | x' <;> rcases b with j | y'
    · have := key (I.orderEmbOfFin hI i) (C.orderEmbOfFin hC j)
      rw [← hpos j] at this
      simpa [nativeKΛ] using this
    · have := key (I.orderEmbOfFin hI i) (r * (ys y' : ℤ) + t)
      rw [pQ] at this
      simpa [nativeKΛ] using this
    · have := key (r * (xs x' : ℤ) + s) (C.orderEmbOfFin hC j)
      rw [pP, ← hpos j] at this
      simpa [nativeKΛ] using this
    · have := key (r * (xs x' : ℤ) + s) (r * (ys y' : ℤ) + t)
      rw [pP, pQ] at this
      simpa [nativeKΛ] using this

end sourceGraded

end SkewRibbonRecognition
