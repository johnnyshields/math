-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionMaskNative.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionMaskNative.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionMaskNative.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionMaskBudget
import SkewRibbonRecognition.Completion.SourceReductionMaskRaised
import SkewRibbonRecognition.Completion.SourceReductionTagRow

/-!
# The kernel budget for the native lists and ports

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"), over `Λ` with the pivot weight `pivW`: for sorted native lists `I` (rows) and `C`
(columns) with labels in `[0, r M + v]` and balanced potentials, ports `r X_x + s`, `r Y_y + t` with
`X_x, Y_y ≤ M`, `0 ≤ s, t ≤ v`, and `Q = r M + v - w`, `0 ≤ w ≤ v`, the cleared restoration kernel
`ℓ̃_x K_Q ũ_y` has pivot weight at most `2 M + 2 X_x - 2 Y_y`, which is the kernel budget `M + q`
(`q = X_x - Y_y`) in doubled units (`native_kernelNum_zdeg`).  The raised entries have available
cost `2 M + pot - pot ≥ 0` on these labels (`raised_entry_zdeg_native`), so no maximum is needed.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix SkewGluing

section nativeKernel

variable {r v w s t : ℤ} {k : ℕ} {m : Type*} [Fintype m] [DecidableEq m]

/-- The native matrix over `Λ`. -/
noncomputable def nativeNΛ (I C : Finset ℤ) (hI : I.card = k) (hC : C.card = k) :
    Matrix (Fin k) (Fin k) Lambda :=
  Matrix.of fun i j => hh (I.orderEmbOfFin hI i - C.orderEmbOfFin hC j)

/-- The row border over `Λ`. -/
noncomputable def nativePΛ (r s : ℤ) (C : Finset ℤ) (hC : C.card = k) (xs : m → ℕ) :
    Matrix m (Fin k) Lambda :=
  Matrix.of fun x j => hh (r * (xs x : ℤ) + s - C.orderEmbOfFin hC j)

/-- The column border over `Λ`. -/
noncomputable def nativeQΛ (r t : ℤ) (I : Finset ℤ) (hI : I.card = k) (ys : m → ℕ) :
    Matrix (Fin k) m Lambda :=
  Matrix.of fun i y => hh (I.orderEmbOfFin hI i - (r * (ys y : ℤ) + t))

/-- The raised bordered matrix over `Λ`. -/
noncomputable def nativeKΛ (r s t Q : ℤ) (I C : Finset ℤ) (hI : I.card = k) (hC : C.card = k)
    (xs ys : m → ℕ) : Matrix (Fin k ⊕ m) (Fin k ⊕ m) Lambda :=
  Matrix.of fun a b => hh (Q + Sum.elim (fun i => I.orderEmbOfFin hI i)
      (fun x => r * (xs x : ℤ) + s) a -
    Sum.elim (fun j => C.orderEmbOfFin hC j) (fun y => r * (ys y : ℤ) + t) b)

theorem pot_port {r v : ℤ} (hr : 0 < r) (hv : v < r) {s : ℤ} (hs0 : 0 ≤ s) (hs : s ≤ v) (x : ℕ) :
    pot r v (r * (x : ℤ) + s) = 2 * x := by
  unfold pot
  obtain ⟨e1, e2⟩ := (Int.ediv_emod_unique (a := r * (x : ℤ) + s) (b := r) (r := s) (q := x) hr).2
    ⟨by ring, hs0, by omega⟩
  rw [e1, e2, if_pos hs]; ring

variable (I C : Finset ℤ) (hI : I.card = k) (hC : C.card = k) (xs ys : m → ℕ)
  (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r) (hs0 : 0 ≤ s) (hs : s ≤ v) (ht0 : 0 ≤ t) (ht : t ≤ v)
  (hw0 : 0 ≤ w) (hwv : w ≤ v) (M : ℕ)
  (hIb : ∀ x ∈ I, 0 ≤ x ∧ x ≤ r * M + v) (hCb : ∀ x ∈ C, 0 ≤ x ∧ x ≤ r * M + v)
  (hxs : ∀ x, xs x ≤ M) (hys : ∀ y, ys y ≤ M)
  (hbal : ∑ i, pot r v (I.orderEmbOfFin hI i) = ∑ j, pot r v (C.orderEmbOfFin hC j))

include hr hv0 hv hs0 hs ht0 ht hw0 hwv hIb hCb hxs hys hbal in
/-- **The kernel budget for the native lists and ports.** -/
theorem native_kernelNum_zdeg (x y : m) :
    ZDeg (pivW r v) (2 * (M : ℤ) + 2 * (xs x : ℤ) - 2 * (ys y : ℤ))
      (kernelNum (nativeNΛ I C hI hC) (nativeQΛ r t I hI ys) (nativePΛ r s C hC xs)
        (nativeNΛ I C hI hC).det
        (nativeKΛ r s t (r * M + v - w) I C hI hC xs ys) x y) := by
  have hNz : ∀ a b, ZDeg (pivW r v) (pot r v (I.orderEmbOfFin hI a) - pot r v (C.orderEmbOfFin hC b))
      (nativeNΛ I C hI hC a b) := fun a b => entry_zdeg hr hv0 hv _ _
  refine kernelNum_zdeg (nativeNΛ I C hI hC) (nativeQΛ r t I hI ys) (nativePΛ r s C hC xs)
    (nativeNΛ I C hI hC).det (fun i => pot r v (I.orderEmbOfFin hI i))
    (fun j => pot r v (C.orderEmbOfFin hC j)) (fun x => 2 * (xs x : ℤ))
    (fun y => 2 * (ys y : ℤ)) hNz hbal ?_ ?_ ?_ _ (2 * (M : ℤ)) ?_ x y
  · intro x' b
    have := entry_zdeg hr hv0 hv (r * (xs x' : ℤ) + s) (C.orderEmbOfFin hC b)
    rwa [pot_port hr hv hs0 hs] at this
  · intro a y'
    have := entry_zdeg hr hv0 hv (I.orderEmbOfFin hI a) (r * (ys y' : ℤ) + t)
    rwa [pot_port hr hv ht0 ht] at this
  · have := ZDeg.det (w := pivW r v) (nativeNΛ I C hI hC) (fun i => pot r v (I.orderEmbOfFin hI i))
      (fun j => pot r v (C.orderEmbOfFin hC j)) hNz
    rwa [hbal, sub_self] at this
  · intro a b
    rcases a with i | x' <;> rcases b with j | y'
    · have := raised_entry_zdeg_native hr hv0 hv hw0 hwv M (x := I.orderEmbOfFin hI i)
        (y := C.orderEmbOfFin hC j) (hIb _ (I.orderEmbOfFin_mem hI i)).1
        (hCb _ (C.orderEmbOfFin_mem hC j)).1 (hCb _ (C.orderEmbOfFin_mem hC j)).2
      simpa [nativeKΛ] using this
    · have := raised_entry_zdeg_native hr hv0 hv hw0 hwv M (x := I.orderEmbOfFin hI i)
        (y := r * (ys y' : ℤ) + t) (hIb _ (I.orderEmbOfFin_mem hI i)).1
        (by have := hys y'; nlinarith) (by have := hys y'; nlinarith)
      rw [pot_port hr hv ht0 ht] at this
      simpa [nativeKΛ] using this
    · have := raised_entry_zdeg_native hr hv0 hv hw0 hwv M (x := r * (xs x' : ℤ) + s)
        (y := C.orderEmbOfFin hC j) (by have := hxs x'; nlinarith)
        (hCb _ (C.orderEmbOfFin_mem hC j)).1 (hCb _ (C.orderEmbOfFin_mem hC j)).2
      rw [pot_port hr hv hs0 hs] at this
      simpa [nativeKΛ] using this
    · have := raised_entry_zdeg_native hr hv0 hv hw0 hwv M (x := r * (xs x' : ℤ) + s)
        (y := r * (ys y' : ℤ) + t) (by have := hxs x'; nlinarith)
        (by have := hys y'; nlinarith) (by have := hys y'; nlinarith)
      rw [pot_port hr hv hs0 hs, pot_port hr hv ht0 ht] at this
      simpa [nativeKΛ] using this

section chainLabels

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ}

theorem chain_labels_bounds_gen (hv0 : 0 ≤ v) (hv : v < r) (hr : 0 < r) {Sp Sm : Finset ℤ}
    (hp : ∀ x ∈ Sp, 0 ≤ x ∧ x ≤ v) (hm : ∀ x ∈ Sm, v < x ∧ x ≤ r - 1) (M : ℕ) :
    ∀ x ∈ chainUnion (nativeBlock r Sp Sm) (2 * M + 1), 0 ≤ x ∧ x ≤ r * M + v := by
  intro x hx
  obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
  have ha' : a < 2 * M + 1 := Finset.mem_range.1 ha
  have hb := nativeBlock_bounds hv hp hm a x hxa
  have hq : ((a / 2 : ℕ) : ℤ) ≤ M := by
    have : a / 2 ≤ M := by omega
    exact_mod_cast this
  have hq0 : (0 : ℤ) ≤ ((a / 2 : ℕ) : ℤ) := by positivity
  have hrq : r * ((a / 2 : ℕ) : ℤ) ≤ r * M := mul_le_mul_of_nonneg_left hq hr.le
  have hrq0 : 0 ≤ r * ((a / 2 : ℕ) : ℤ) := by positivity
  by_cases he : a % 2 = 0
  · rw [if_pos he, if_pos he] at hb; constructor <;> omega
  · rw [if_neg he, if_neg he] at hb
    have hq1 : ((a / 2 : ℕ) : ℤ) + 1 ≤ M := by
      have : a / 2 + 1 ≤ M := by omega
      exact_mod_cast this
    have : r * (((a / 2 : ℕ) : ℤ) + 1) ≤ r * M := mul_le_mul_of_nonneg_left hq1 hr.le
    constructor <;> nlinarith

theorem chain_sum_pot_balance (d : NativeData r v Bp Bm Cp Cm) (hr : 0 < r) (M : ℕ) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k) :
    ∑ i : Fin k, pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI i) =
      ∑ j : Fin k, pot r v ((chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).orderEmbOfFin hC j) := by
  rw [sum_fin_orderEmb _ hI (pot r v), sum_fin_orderEmb _ hC (pot r v), sum_chain_pot d hr]

end chainLabels

end nativeKernel

end SkewRibbonRecognition
