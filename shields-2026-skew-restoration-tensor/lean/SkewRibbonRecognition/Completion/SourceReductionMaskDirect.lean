-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionMaskDirect.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionMaskDirect.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionMaskDirect.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionMaskOrd
import SkewRibbonRecognition.Completion.SourceReductionTagCost
import SkewRibbonRecognition.Completion.SourceReductionTagDet
import SkewRibbonRecognition.Completion.SourceReductionTagOrd
import SkewRibbonRecognition.Completion.SourceReductionMaskTag
import SkewRibbonRecognition.Completion.SourceReductionMaskSubst

/-!
# The direct restoration of the tag in the kernel

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): "Only direct restoration of `t_*` can reach weight `q + d = M + q - L_0`."  For the tag
`t_* = r L_0 + 2v - w` and `d = M - L_0`, the derivative `∂_{t_*}` of the cleared restoration kernel
`ℓ̃_x K_Q ũ_y` taken with the pivots held fixed (the direct derivative) has pivot weight at most
`2 M + 2 X_x - 2 Y_y - 2 L_0`, which is `q + d` in doubled units (`native_dh_kernelNum_zdeg`,
`e_dh_kernelNum_zdeg`).  With the tag bound of the pivot coordinates the compensated derivative of
the substituted kernel has the same weight (`e_dD_kernelNum_zdeg`): the pivot terms lose `L_0 + 1`
and only the direct restoration reaches `q + d`.

The argument is the shift of the potential bound by a derivation: if the entries of a matrix have
weight at most `ρ a - γ b` and their derivatives weight at most `ρ a - γ b - λ`, then the
derivative of the determinant, of an adjugate entry and of the cleared kernel lose the same `λ`
(`dh_det_zdeg_shift`, `dh_adjugate_zdeg_shift`, `dh_kernelNum_zdeg`).  A label equal to the tag
costs at least `2 L_0` in the native and port blocks (`tag_cost`), and at least `2 L_0 - 2 M` in the
raised matrix (`pot_sub_ge_tag`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix SkewGluing SkewRibbonRecognition.Comparison

section shift

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The derivative of a determinant loses what the derivative of each entry loses.** -/
theorem dh_det_zdeg_shift (w : ℕ+ → ℕ) (n : ℕ+) (M : Matrix ι ι Lambda) (ρ γ : ι → ℤ) (lam : ℤ)
    (hM : ∀ a b, ZDeg w (ρ a - γ b) (M a b))
    (hdM : ∀ a b, ZDeg w (ρ a - γ b - lam) (dh n (M a b))) :
    ZDeg w (∑ a, ρ a - ∑ b, γ b - lam) (dh n M.det) := by
  classical
  rw [dh_det_apply]
  refine ZDeg.sum _ _ fun σ _ => ?_
  refine ZDeg.smul_int _ (ZDeg.sum _ _ fun i _ => ?_)
  have hsum : ∑ j ∈ Finset.univ.erase i, (ρ (σ j) - γ j) =
      ∑ a, ρ a - ∑ b, γ b - (ρ (σ i) - γ i) := by
    have h1 : ∑ j, (ρ (σ j) - γ j) = ∑ a, ρ a - ∑ b, γ b := by
      rw [Finset.sum_sub_distrib, Equiv.sum_comp σ ρ]
    rw [← h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
  have hprod : ZDeg w (∑ a, ρ a - ∑ b, γ b - (ρ (σ i) - γ i))
      (∏ j ∈ Finset.univ.erase i, M (σ j) j) := by
    rw [← hsum]
    exact ZDeg.prod _ _ _ fun j _ => hM _ _
  have := hprod.mul (hdM (σ i) i)
  have e : ∑ a, ρ a - ∑ b, γ b - (ρ (σ i) - γ i) + (ρ (σ i) - γ i - lam) =
      ∑ a, ρ a - ∑ b, γ b - lam := by ring
  rw [e] at this
  exact this

/-- **The derivative of an adjugate entry loses the same amount.** -/
theorem dh_adjugate_zdeg_shift (w : ℕ+ → ℕ) (n : ℕ+) (M : Matrix ι ι Lambda) (ρ γ : ι → ℤ)
    (lam : ℤ) (hM : ∀ a b, ZDeg w (ρ a - γ b) (M a b))
    (hdM : ∀ a b, ZDeg w (ρ a - γ b - lam) (dh n (M a b))) (i j : ι) :
    ZDeg w (∑ a, ρ a - ∑ b, γ b - ρ j + γ i - lam) (dh n ((Matrix.adjugate M) i j)) := by
  classical
  rw [Matrix.adjugate_apply]
  have hconst : ∀ b, dh n ((Pi.single i (1 : Lambda) : ι → Lambda) b) = 0 := by
    intro b
    by_cases hb : b = i
    · subst hb; simp only [Pi.single_eq_same]; exact Derivation.map_one_eq_zero _
    · simp only [Pi.single_eq_of_ne hb]; exact map_zero _
  have hconstD : ∀ b, ZDeg w (γ i - γ b) ((Pi.single i (1 : Lambda) : ι → Lambda) b) := by
    intro b
    by_cases hb : b = i
    · subst hb
      simp only [Pi.single_eq_same, sub_self]
      refine ZDeg.of_wdeg (k := 0) ?_
      rw [← map_one (MvPolynomial.C (σ := ℕ+) (R := ℚ))]; exact WDeg.const 1
    · simp only [Pi.single_eq_of_ne hb]; exact ZDeg.zero _
  have := dh_det_zdeg_shift w n (M.updateRow j (Pi.single i 1)) (Function.update ρ j (γ i)) γ lam
    (fun a b => by
      by_cases ha : a = j
      · subst ha
        simp only [Matrix.updateRow_self, Function.update_self]
        exact hconstD b
      · simp only [Matrix.updateRow_ne ha, Function.update_of_ne ha]
        exact hM a b)
    (fun a b => by
      by_cases ha : a = j
      · subst ha
        simp only [Matrix.updateRow_self]
        rw [hconst]; exact ZDeg.zero _
      · simp only [Matrix.updateRow_ne ha, Function.update_of_ne ha]
        exact hdM a b)
  have hs : ∑ a, Function.update ρ j (γ i) a = ∑ a, ρ a - ρ j + γ i := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ j)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp [Finset.sdiff_singleton_eq_erase]
    ring
  rw [hs] at this
  have e : ∑ a, ρ a - ρ j + γ i - ∑ b, γ b - lam = ∑ a, ρ a - ∑ b, γ b - ρ j + γ i - lam := by
    ring
  rw [e] at this
  exact this

end shift

section tagEntries

variable {r v w : ℤ}

/-- The derivative of a letter is a constant of weight zero on the tag label and zero elsewhere. -/
theorem dh_hh_zdeg (n : ℕ+) (m : ℤ) {c : ℤ} (h : m = (n : ℤ) → 0 ≤ c) {W : ℕ+ → ℕ} :
    ZDeg W c (dh n (hh m)) := by
  rw [dh_hh]
  by_cases hm : m = (n : ℤ)
  · rw [if_pos hm]
    refine ZDeg.mono (h hm) (ZDeg.of_wdeg (k := 0) ?_)
    rw [← map_one (MvPolynomial.C (σ := ℕ+) (R := ℚ))]; exact WDeg.const 1
  · rw [if_neg hm]; exact ZDeg.zero _

/-- A label of the tag shape costs at least `2 L₀` and, in the raised matrix, at least `2 L₀ - 2 M`. -/
theorem pot_sub_ge_raised (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r) {L0 : ℤ} (M : ℕ) {x y : ℤ}
    (h : r * (M : ℤ) + v - w + x - y = r * L0 + 2 * v - w) :
    2 * L0 ≤ 2 * (M : ℤ) + pot r v x - pot r v y := by
  have h' : x - y = r * (L0 - M) + v := by linarith
  have hx := Int.emod_add_mul_ediv x r
  have hy := Int.emod_add_mul_ediv y r
  have hx0 := Int.emod_nonneg x hr.ne'
  have hx1 := Int.emod_lt_of_pos x hr
  have hy0 := Int.emod_nonneg y hr.ne'
  have hy1 := Int.emod_lt_of_pos y hr
  unfold pot
  generalize x / r = qx at *
  generalize y / r = qy at *
  generalize x % r = rx at *
  generalize y % r = ry at *
  have hm : r * (qx - qy - (L0 - M)) = v - rx + ry := by nlinarith
  have hm0 : 0 ≤ qx - qy - (L0 - M) := by
    by_contra hneg
    push Not at hneg
    have : r * (qx - qy - (L0 - M)) ≤ -r := by nlinarith
    omega
  rcases hm0.eq_or_lt with h0 | h1
  · have : v = rx - ry := by rw [← h0] at hm; linarith
    split_ifs <;> omega
  · have : 1 ≤ qx - qy - (L0 - M) := h1
    split_ifs <;> omega

end tagEntries

section kernel

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

variable (w : ℕ+ → ℕ) (k : ℕ+) (N : Matrix n n Lambda) (Q0 : Matrix n m Lambda)
  (P : Matrix m n Lambda) (d : Lambda) (ρ γ : n → ℤ) (πr πc : m → ℤ) (lam : ℤ)
  (hN : ∀ a b, ZDeg w (ρ a - γ b) (N a b)) (hbal : ∑ a, ρ a = ∑ b, γ b)
  (hP : ∀ x b, ZDeg w (πr x - γ b) (P x b)) (hQ : ∀ a y, ZDeg w (ρ a - πc y) (Q0 a y))
  (hd : ZDeg w 0 d)
  (hdN : ∀ a b, ZDeg w (ρ a - γ b - lam) (dh k (N a b)))
  (hdP : ∀ x b, ZDeg w (πr x - γ b - lam) (dh k (P x b)))
  (hdQ : ∀ a y, ZDeg w (ρ a - πc y - lam) (dh k (Q0 a y)))
  (hdd : ZDeg w (-lam) (dh k d))

include hN hbal hdN in
theorem dh_inv_entry_zdeg (i j : n) :
    ZDeg w (γ i - ρ j - lam) (dh k ((Matrix.adjugate N) i j)) := by
  have := dh_adjugate_zdeg_shift w k N ρ γ lam hN hdN i j
  rw [← hbal] at this
  have e : γ i - ρ j - lam = ∑ a, ρ a - ∑ a, ρ a - ρ j + γ i - lam := by ring
  rw [e]; exact this

include hN hbal hP hd hdN hdP hdd in
theorem dh_ellNum_zdeg (x : m) :
    ∀ a, ZDeg w (πr x - Sum.elim ρ πr a - lam)
      (dh k (ellNum N P d x a)) := by
  intro a
  rcases a with i | x'
  · simp only [ellNum, Sum.elim_inl]
    rw [map_neg, map_sum]
    refine ZDeg.neg (ZDeg.sum _ _ fun c _ => ?_)
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    refine ZDeg.add ?_ ?_
    · have := (hP x c).mul (dh_inv_entry_zdeg w k N ρ γ lam hN hbal hdN c i)
      have e : πr x - γ c + (γ c - ρ i - lam) = πr x - ρ i - lam := by ring
      rwa [e] at this
    · have := (ZDeg.inv_entry N ρ γ hN hbal c i).mul (hdP x c)
      have e : γ c - ρ i + (πr x - γ c - lam) = πr x - ρ i - lam := by ring
      rwa [e] at this
  · simp only [ellNum, Sum.elim_inr]
    by_cases h : x' = x
    · subst h; simp only [if_true]
      have e : πr x' - πr x' - lam = -lam := by ring
      rw [e]; exact hdd
    · simp only [if_neg h, map_zero]; exact ZDeg.zero _

include hN hbal hQ hd hdN hdQ hdd in
theorem dh_uNum_zdeg (y : m) :
    ∀ b, ZDeg w (Sum.elim γ πc b - πc y - lam) (dh k (uNum N Q0 d y b)) := by
  intro b
  rcases b with j | y'
  · simp only [uNum, Sum.elim_inl]
    rw [map_neg, map_sum]
    refine ZDeg.neg (ZDeg.sum _ _ fun i _ => ?_)
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    refine ZDeg.add ?_ ?_
    · have := (ZDeg.inv_entry N ρ γ hN hbal j i).mul (hdQ i y)
      have e : γ j - ρ i + (ρ i - πc y - lam) = γ j - πc y - lam := by ring
      rwa [e] at this
    · have := (hQ i y).mul (dh_inv_entry_zdeg w k N ρ γ lam hN hbal hdN j i)
      have e : ρ i - πc y + (γ j - ρ i - lam) = γ j - πc y - lam := by ring
      rwa [e] at this
  · simp only [uNum, Sum.elim_inr]
    by_cases h : y' = y
    · subst h; simp only [if_true]
      have e : πc y' - πc y' - lam = -lam := by ring
      rw [e]; exact hdd
    · simp only [if_neg h, map_zero]; exact ZDeg.zero _

variable (Kr : Matrix (n ⊕ m) (n ⊕ m) Lambda) (c0 : ℤ)
  (hK : ∀ a b, ZDeg w (c0 + Sum.elim ρ πr a - Sum.elim γ πc b) (Kr a b))
  (hdK : ∀ a b, ZDeg w (c0 + Sum.elim ρ πr a - Sum.elim γ πc b - lam) (dh k (Kr a b)))

include hN hbal hP hQ hd hdN hdP hdQ hdd hK hdK in
/-- **The direct derivative of the cleared kernel**: every placement of the tag loses `λ` against
the kernel budget `c₀ + πr x - πc y`. -/
theorem dh_kernelNum_zdeg (x y : m) :
    ZDeg w (c0 + πr x - πc y - lam) (dh k (kernelNum N Q0 P d Kr x y)) := by
  unfold kernelNum
  rw [map_sum]
  refine ZDeg.sum _ _ fun a _ => ?_
  rw [map_sum]
  refine ZDeg.sum _ _ fun b _ => ?_
  have hl := ellNum_zdeg N P d ρ γ πr hN hbal hP hd x a
  have hu := uNum_zdeg N Q0 d ρ γ πc hN hbal hQ hd y b
  have hdl := dh_ellNum_zdeg w k N P d ρ γ πr lam hN hbal hP hd hdN hdP hdd x a
  have hdu := dh_uNum_zdeg w k N Q0 d ρ γ πc lam hN hbal hQ hd hdN hdQ hdd y b
  have key : dh k (ellNum N P d x a * Kr a b * uNum N Q0 d y b) =
      ellNum N P d x a * Kr a b * dh k (uNum N Q0 d y b) +
      ellNum N P d x a * dh k (Kr a b) * uNum N Q0 d y b +
      dh k (ellNum N P d x a) * Kr a b * uNum N Q0 d y b := by
    rw [Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  rw [key]
  have e1 : πr x - Sum.elim ρ πr a + (c0 + Sum.elim ρ πr a - Sum.elim γ πc b) +
      (Sum.elim γ πc b - πc y - lam) = c0 + πr x - πc y - lam := by ring
  have e2 : πr x - Sum.elim ρ πr a + (c0 + Sum.elim ρ πr a - Sum.elim γ πc b - lam) +
      (Sum.elim γ πc b - πc y) = c0 + πr x - πc y - lam := by ring
  have e3 : πr x - Sum.elim ρ πr a - lam + (c0 + Sum.elim ρ πr a - Sum.elim γ πc b) +
      (Sum.elim γ πc b - πc y) = c0 + πr x - πc y - lam := by ring
  refine ZDeg.add (ZDeg.add ?_ ?_) ?_
  · have := (hl.mul (hK a b)).mul hdu
    rwa [e1] at this
  · have := (hl.mul (hdK a b)).mul hu
    rwa [e2] at this
  · have := (hdl.mul (hK a b)).mul hu
    rwa [e3] at this

end kernel

section native

variable {r v w s t : ℤ} {k : ℕ} {m : Type*} [Fintype m] [DecidableEq m]

variable (I C : Finset ℤ) (hI : I.card = k) (hC : C.card = k) (xs ys : m → ℕ)
  (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r) (hs0 : 0 ≤ s) (hs : s ≤ v) (ht0 : 0 ≤ t) (ht : t ≤ v)
  (hw0 : 0 ≤ w) (hwv : w < v) (M : ℕ)
  (hIb : ∀ x ∈ I, 0 ≤ x ∧ x ≤ r * M + v) (hCb : ∀ x ∈ C, 0 ≤ x ∧ x ≤ r * M + v)
  (hxs : ∀ x, xs x ≤ M) (hys : ∀ y, ys y ≤ M)
  (hbal : ∑ i, pot r v (I.orderEmbOfFin hI i) = ∑ j, pot r v (C.orderEmbOfFin hC j))
  (n : ℕ+) (L0 : ℤ) (hn : (n : ℤ) = r * L0 + 2 * v - w)

include hr hv0 hv hs0 hs ht0 ht hw0 hwv hIb hCb hxs hys hbal hn in
/-- **The direct restoration of the tag.**  The derivative `∂_{t_*}` of the cleared restoration
kernel, pivots held fixed, has pivot weight at most `2 M + 2 X_x - 2 Y_y - 2 L₀`: the kernel budget
`M + q` less the cost `L₀` of the tag. -/
theorem native_dh_kernelNum_zdeg (x y : m) :
    ZDeg (pivW r v) (2 * (M : ℤ) + 2 * (xs x : ℤ) - 2 * (ys y : ℤ) - 2 * L0)
      (dh n (kernelNum (nativeNΛ I C hI hC) (nativeQΛ r t I hI ys) (nativePΛ r s C hC xs)
        (nativeNΛ I C hI hC).det
        (nativeKΛ r s t (r * M + v - w) I C hI hC xs ys) x y)) := by
  have hwv' : w ≤ v := hwv.le
  have hNz : ∀ a b, ZDeg (pivW r v) (pot r v (I.orderEmbOfFin hI a) - pot r v (C.orderEmbOfFin hC b))
      (nativeNΛ I C hI hC a b) := fun a b => entry_zdeg hr hv0 hv _ _
  have tagE : ∀ x y : ℤ, ZDeg (pivW r v) (pot r v x - pot r v y - 2 * L0)
      (dh n (hh (x - y))) := by
    intro x y
    refine dh_hh_zdeg n _ fun hm => ?_
    have := (tag_cost hr hv0 hv (L0 := L0) (e := 2 * v - w) (by omega) (x := x) (y := y)
      (by rw [hm, hn]; ring)).1
    omega
  have hdN : ∀ a b, ZDeg (pivW r v)
      (pot r v (I.orderEmbOfFin hI a) - pot r v (C.orderEmbOfFin hC b) - 2 * L0)
      (dh n (nativeNΛ I C hI hC a b)) := fun a b => tagE _ _
  refine dh_kernelNum_zdeg (pivW r v) n (nativeNΛ I C hI hC) (nativeQΛ r t I hI ys)
    (nativePΛ r s C hC xs) (nativeNΛ I C hI hC).det (fun i => pot r v (I.orderEmbOfFin hI i))
    (fun j => pot r v (C.orderEmbOfFin hC j)) (fun x => 2 * (xs x : ℤ))
    (fun y => 2 * (ys y : ℤ)) (2 * L0) hNz hbal ?_ ?_ ?_ hdN ?_ ?_ ?_ _ (2 * (M : ℤ)) ?_ ?_ x y
  · intro x' b
    have := entry_zdeg hr hv0 hv (r * (xs x' : ℤ) + s) (C.orderEmbOfFin hC b)
    rwa [pot_port hr hv hs0 hs] at this
  · intro a y'
    have := entry_zdeg hr hv0 hv (I.orderEmbOfFin hI a) (r * (ys y' : ℤ) + t)
    rwa [pot_port hr hv ht0 ht] at this
  · have := ZDeg.det (w := pivW r v) (nativeNΛ I C hI hC) (fun i => pot r v (I.orderEmbOfFin hI i))
      (fun j => pot r v (C.orderEmbOfFin hC j)) hNz
    rwa [hbal, sub_self] at this
  · intro x' b
    have := tagE (r * (xs x' : ℤ) + s) (C.orderEmbOfFin hC b)
    rwa [pot_port hr hv hs0 hs] at this
  · intro a y'
    have := tagE (I.orderEmbOfFin hI a) (r * (ys y' : ℤ) + t)
    rwa [pot_port hr hv ht0 ht] at this
  · have := dh_det_zdeg_shift (pivW r v) n (nativeNΛ I C hI hC)
      (fun i => pot r v (I.orderEmbOfFin hI i)) (fun j => pot r v (C.orderEmbOfFin hC j))
      (2 * L0) hNz hdN
    rwa [hbal, sub_self, zero_sub] at this
  · intro a b
    rcases a with i | x' <;> rcases b with j | y'
    · have := raised_entry_zdeg_native hr hv0 hv hw0 hwv' M (x := I.orderEmbOfFin hI i)
        (y := C.orderEmbOfFin hC j) (hIb _ (I.orderEmbOfFin_mem hI i)).1
        (hCb _ (C.orderEmbOfFin_mem hC j)).1 (hCb _ (C.orderEmbOfFin_mem hC j)).2
      simpa [nativeKΛ] using this
    · have := raised_entry_zdeg_native hr hv0 hv hw0 hwv' M (x := I.orderEmbOfFin hI i)
        (y := r * (ys y' : ℤ) + t) (hIb _ (I.orderEmbOfFin_mem hI i)).1
        (by have := hys y'; nlinarith) (by have := hys y'; nlinarith)
      rw [pot_port hr hv ht0 ht] at this
      simpa [nativeKΛ] using this
    · have := raised_entry_zdeg_native hr hv0 hv hw0 hwv' M (x := r * (xs x' : ℤ) + s)
        (y := C.orderEmbOfFin hC j) (by have := hxs x'; nlinarith)
        (hCb _ (C.orderEmbOfFin_mem hC j)).1 (hCb _ (C.orderEmbOfFin_mem hC j)).2
      rw [pot_port hr hv hs0 hs] at this
      simpa [nativeKΛ] using this
    · have := raised_entry_zdeg_native hr hv0 hv hw0 hwv' M (x := r * (xs x' : ℤ) + s)
        (y := r * (ys y' : ℤ) + t) (by have := hxs x'; nlinarith)
        (by have := hys y'; nlinarith) (by have := hys y'; nlinarith)
      rw [pot_port hr hv hs0 hs, pot_port hr hv ht0 ht] at this
      simpa [nativeKΛ] using this
  · intro a b
    have key : ∀ x y : ℤ, ZDeg (pivW r v) (2 * (M : ℤ) + pot r v x - pot r v y - 2 * L0)
        (dh n (hh (r * M + v - w + x - y))) := by
      intro x y
      refine dh_hh_zdeg n _ fun hm => ?_
      have := pot_sub_ge_raised hr hv0 hv (w := w) (L0 := L0) M (x := x) (y := y)
        (by rw [hm, hn])
      omega
    rcases a with i | x' <;> rcases b with j | y'
    · simpa [nativeKΛ] using key (I.orderEmbOfFin hI i) (C.orderEmbOfFin hC j)
    · have := key (I.orderEmbOfFin hI i) (r * (ys y' : ℤ) + t)
      rw [pot_port hr hv ht0 ht] at this
      simpa [nativeKΛ] using this
    · have := key (r * (xs x' : ℤ) + s) (C.orderEmbOfFin hC j)
      rw [pot_port hr hv hs0 hs] at this
      simpa [nativeKΛ] using this
    · have := key (r * (xs x' : ℤ) + s) (r * (ys y' : ℤ) + t)
      rw [pot_port hr hv hs0 hs, pot_port hr hv ht0 ht] at this
      simpa [nativeKΛ] using this

end native

section ordSource

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

include hV in
/-- **The direct restoration of the tag in the kernel of the actual source.** -/
theorem e_dh_kernelNum_zdeg {w : ℤ} (hw0 : 0 ≤ w) (hwv : w < μ.width) (n : ℕ+) (L0 : ℤ)
    (hn : (n : ℤ) = μ.period * L0 + 2 * μ.width - w) (x y : Fin (betaX V).card) :
    ZDeg (pivW μ.period μ.width)
      (2 * (span V : ℤ) + 2 * (portXs V x : ℤ) - 2 * (portYs V y : ℤ) - 2 * L0)
      (dh n (eKernelNum hl hc hph hW (V := V) (μ.period * span V + μ.width - w) x y)) := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  obtain ⟨hs0, hs, hsp, ht0, ht, htp⟩ := eHyps hl hc hph hW
  have hd := ordinaryNativeData hl hc hph hW
  exact native_dh_kernelNum_zdeg (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V) (portXs V)
    (portYs V) hr hv0 hv hs0 hs ht0 ht hw0 hwv (span V)
    (chain_labels_bounds_gen hv0 hv hr hd.hp hd.hm (span V))
    (chain_labels_bounds_gen hv0 hv hr hd.hp' hd.hm' (span V))
    (fun a => portXs_le hV a) (fun b => portYs_le hV b)
    (chain_sum_pot_balance hd hr (span V) rfl (eCM_card hl hc hph hW V)) n L0 hn x y

end ordSource

section ordTag

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

include hV in
/-- **The compensated derivative of the kernel along the tag.**  For the tag letter
`n = r L_0 + 2 v - w`, `0 < L_0`, `0 ≤ w < v`, the compensated derivative of the cleared kernel
in the pivot coordinates has `f`-weight at most `2 M + 2 X_x - 2 Y_y - 2 L_0`, that is `q + d` in
paper units: only the direct restoration of the tag can reach it, and every pivot term loses one
more unit. -/
theorem e_dD_kernelNum_zdeg {w : ℤ} (hw0 : 0 ≤ w) (hwv : w < μ.width) {L0 : ℤ} (hL : 0 < L0)
    (n : ℕ+) (hn : (n : ℤ) = μ.period * L0 + 2 * μ.width - w)
    (q : Fin (span V) → MvPolynomial (Fin (span V)) (FractionRing Lambda))
    (hqw : ∀ k : Fin (span V), WDeg (wPiv (M := span V)) (wPiv k) (q k))
    (hqe : ∀ k : Fin (span V), MvPolynomial.aeval q
      (coord (fun j : Fin (span V) => pivIdx μ.period μ.width j)
        (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t ((k : ℕ) + 1))) =
      MvPolynomial.C (algebraMap Lambda (FractionRing Lambda)
        (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))) * MvPolynomial.X k)
    (x y : Fin (betaX V).card) :
    ZDeg (wPiv (M := span V))
      (2 * (span V : ℤ) + 2 * (portXs V x : ℤ) - 2 * (portYs V y : ℤ) - 2 * L0)
      (dD n (substΨ (fun j : Fin (span V) => pivIdx μ.period μ.width j) q
        (eKernelNum hl hc hph hW (V := V) (μ.period * span V + μ.width - w) x y))) := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  have hpi := pivIdx_injective hr hv0 (span V)
  have hnbig : (μ.period : ℤ) < n := by
    rw [hn]; nlinarith
  have hnpiv : ∀ j : Fin (span V), pivIdx μ.period μ.width j ≠ n := by
    intro j hj
    have h1 := pivIdx_coe hr hv0 j
    rw [hj] at h1
    have h2 : (μ.period : ℤ) * (((j : ℕ) : ℤ) + 1 - L0) = 2 * μ.width - w - μ.width := by
      nlinarith
    by_cases hm : ((j : ℕ) : ℤ) + 1 - L0 ≤ 0
    · nlinarith
    · push Not at hm
      nlinarith
  have hqt := ord_tag_bound hl hc hph hW hL (e := 2 * μ.width - w) (by omega) (by omega) n
    (by rw [hn]; ring) q hqw hqe
  have := dD_substΨ_zdeg hr hv0 hv n hnpiv L0 q hqw hqt
    (e_kernelNum_zdeg hl hc hph hW hV hw0 hwv.le x y)
    (e_dh_kernelNum_zdeg hl hc hph hW hV hw0 hwv n L0 hn x y)
  rwa [max_eq_left (by omega)] at this

end ordTag

end SkewRibbonRecognition
