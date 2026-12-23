-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionNativeTight.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionNativeTight.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionNativeTight.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionTightPair
import SkewRibbonRecognition.Completion.SourceReductionKernelSource

/-!
# The tight pair of the native kernel

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): for the raised native bordered matrix `nativeKΛ` and ports `x`, `y` with
`c₀ + π_r x - π_c y - λ = 0`, the derivative `∂_{t_*}` of the entry `(a, b)` between two tight
vertices is `1` exactly when the row label of `a` is `r X + v` and the column label of `b` is
`r Y` (`native_dh_tight`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset SkewGluing SkewRibbonRecognition.Comparison

section nativeTight

variable {r v w s t : ℤ} {k : ℕ} {m : Type*} (I C : Finset ℤ) (hI : I.card = k) (hC : C.card = k)
  (xs ys : m → ℕ)

/-- **The tight pair of the native kernel.**  For vertices `a`, `b` with potentials `2 xs x` and
`2 ys y`, where `xs x - ys y = L₀ - M`, the entry `∂_{h_n} h_{Q + ℓ_a - ℓ_b}` of `nativeKΛ` is `1`
exactly on the critical labels. -/
theorem native_dh_tight (hr : 0 < r) (hv : v < r) (hs0 : 0 ≤ s) (hs : s ≤ v)
    (ht0 : 0 ≤ t) (ht : t ≤ v) {n : ℕ+} {L0 : ℤ} {M : ℕ} (hn : (n : ℤ) = r * L0 + 2 * v - w)
    (x y : m) (hXY : (xs x : ℤ) - ys y = L0 - M)
    (a b : Fin k ⊕ m)
    (ha : Sum.elim (fun i => pot r v (I.orderEmbOfFin hI i)) (fun x => 2 * (xs x : ℤ)) a =
      2 * (xs x : ℤ))
    (hb : Sum.elim (fun j => pot r v (C.orderEmbOfFin hC j)) (fun y => 2 * (ys y : ℤ)) b =
      2 * (ys y : ℤ)) :
    dh n (nativeKΛ r s t (r * M + v - w) I C hI hC xs ys a b) =
      if Sum.elim (fun i => I.orderEmbOfFin hI i) (fun x => r * (xs x : ℤ) + s) a =
          r * (xs x : ℤ) + v ∧
        Sum.elim (fun j => C.orderEmbOfFin hC j) (fun y => r * (ys y : ℤ) + t) b =
          r * (ys y : ℤ) then 1 else 0 := by
  have hpa : pot r v (Sum.elim (fun i => I.orderEmbOfFin hI i)
      (fun x => r * (xs x : ℤ) + s) a) = 2 * (xs x : ℤ) := by
    rcases a with i | x'
    · simpa using ha
    · simp only [Sum.elim_inr] at ha ⊢
      rw [pot_port hr hv hs0 hs]; exact ha
  have hpb : pot r v (Sum.elim (fun j => C.orderEmbOfFin hC j)
      (fun y => r * (ys y : ℤ) + t) b) = 2 * (ys y : ℤ) := by
    rcases b with j | y'
    · simpa using hb
    · simp only [Sum.elim_inr] at hb ⊢
      rw [pot_port hr hv ht0 ht]; exact hb
  unfold nativeKΛ
  simp only [Matrix.of_apply]
  exact dh_tight_label hr hv hn hXY hpa hpb

/-- **The tight-pair sum of the native kernel collapses.**  If the row labels and the column labels
are injective and `p₀`, `q₀` are tight vertices labeled `r X + v` and `r Y`, the sum over the tight
pairs of `F a · (∂_{t_*}K_{ab})₀ · G b` is `F p₀ · G q₀`. -/
theorem native_tight_collapse [Fintype m]
    (hr : 0 < r) (hv : v < r) (hs0 : 0 ≤ s) (hs : s ≤ v)
    (ht0 : 0 ≤ t) (ht : t ≤ v) {n : ℕ+} {L0 : ℤ} {M : ℕ} (hn : (n : ℤ) = r * L0 + 2 * v - w)
    (x y : m) (hXY : (xs x : ℤ) - ys y = L0 - M)
    (hpos : ∀ a : Fin k, pot r v (I.orderEmbOfFin hI a) = pot r v (C.orderEmbOfFin hC a))
    (hrow : Function.Injective (Sum.elim (fun i => I.orderEmbOfFin hI i)
      (fun x => r * (xs x : ℤ) + s)))
    (hcol : Function.Injective (Sum.elim (fun j => C.orderEmbOfFin hC j)
      (fun y => r * (ys y : ℤ) + t)))
    (F G : Fin k ⊕ m → Lambda) (p0 q0 : Fin k ⊕ m)
    (hp : Sum.elim (fun i => pot r v (I.orderEmbOfFin hI i)) (fun x => 2 * (xs x : ℤ)) p0 =
      2 * (xs x : ℤ))
    (hq : Sum.elim (fun j => pot r v (I.orderEmbOfFin hI j)) (fun y => 2 * (ys y : ℤ)) q0 =
      2 * (ys y : ℤ))
    (hpl : Sum.elim (fun i => I.orderEmbOfFin hI i) (fun x => r * (xs x : ℤ) + s) p0 =
      r * (xs x : ℤ) + v)
    (hql : Sum.elim (fun j => C.orderEmbOfFin hC j) (fun y => r * (ys y : ℤ) + t) q0 =
      r * (ys y : ℤ)) :
    (∑ a, ∑ b, if Sum.elim (fun i => pot r v (I.orderEmbOfFin hI i)) (fun x => 2 * (xs x : ℤ)) a =
          2 * (xs x : ℤ) ∧
        Sum.elim (fun j => pot r v (I.orderEmbOfFin hI j)) (fun y => 2 * (ys y : ℤ)) b =
          2 * (ys y : ℤ) then
        F a * ztop (pivW r v) 0 (dh n (nativeKΛ r s t (r * M + v - w) I C hI hC xs ys a b)) *
          G b else 0) = F p0 * G q0 := by
  classical
  refine sum_tight_collapse
    (fun a => Sum.elim (fun i => pot r v (I.orderEmbOfFin hI i)) (fun x => 2 * (xs x : ℤ)) a =
      2 * (xs x : ℤ))
    (fun b => Sum.elim (fun j => pot r v (I.orderEmbOfFin hI j)) (fun y => 2 * (ys y : ℤ)) b =
      2 * (ys y : ℤ))
    F G (fun a b => ztop (pivW r v) 0
      (dh n (nativeKΛ r s t (r * M + v - w) I C hI hC xs ys a b))) p0 q0 hp hq ?_
  intro a b ha hb
  have hb' : Sum.elim (fun j => pot r v (C.orderEmbOfFin hC j)) (fun y => 2 * (ys y : ℤ)) b =
      2 * (ys y : ℤ) := by
    rcases b with j | y'
    · simpa [← hpos j] using hb
    · simpa using hb
  rw [native_dh_tight I C hI hC xs ys hr hv hs0 hs ht0 ht hn x y hXY a b ha hb']
  have e : ∀ P : Prop, ∀ [Decidable P], ztop (pivW r v) 0
      (if P then (1 : Lambda) else 0) = if P then 1 else 0 := by
    intro P _
    split_ifs
    · simp [ztop_one]
    · simp [ztop_zero]
  rw [e]
  by_cases h : a = p0 ∧ b = q0
  · obtain ⟨rfl, rfl⟩ := h
    simp [hpl, hql]
  · rw [if_neg h, if_neg]
    rintro ⟨h1, h2⟩
    apply h
    exact ⟨hrow (h1.trans hpl.symm), hcol (h2.trans hql.symm)⟩

end nativeTight

end SkewRibbonRecognition
