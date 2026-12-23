-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionNativeChannels.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionNativeChannels.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionNativeChannels.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionMaskBudget2
import SkewRibbonRecognition.Completion.SourceReductionChannelBudget

/-!
# The native-channel budgets for the native source

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star` ("All four channels and
the tail observation"): the graded data, the cleared adjugate leading forms and the cleared
determinant leading form of the native bordered matrix `nativeNΛ …`, bundled once
(`native_channel_bundle`) and fed to the three native-channel budgets
(`mask_budget_native_right`, `mask_budget_native_left`, `mask_budget_native_native`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix SkewGluing SkewRibbonRecognition.Comparison

section nativeChannels

variable {r v w s t : ℤ} {k : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
  {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm) (hr : 0 < r) (M : ℕ)
  (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
  (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k)

variable {xs ys : m → ℕ} (hs0 : 0 ≤ s) (hs : s ≤ v) (ht0 : 0 ≤ t) (ht : t ≤ v) (hw0 : 0 ≤ w)
  (hwv : w < v) (hxs : ∀ x, xs x ≤ M) (hys : ∀ y, ys y ≤ M) (n : ℕ+) (L0 : ℤ) (hL : 0 < L0)
  (hn : (n : ℤ) = r * L0 + 2 * v - w)

include d hr hs0 hs ht0 ht hw0 hwv hxs hys hL hn in
/-- **The shared data of the native channels.** -/
theorem native_channel_bundle :
    GradedKernel r v n (2 * L0) (2 * (M : ℤ))
      (nativeNΛ (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
        (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC)
      (nativePΛ r s (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hC xs)
      (nativeQΛ r t (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)) hI ys)
      (nativeKΛ r s t (r * M + v - w) (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
        (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC xs ys)
      (fun a => pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI a))
      (fun x => 2 * (xs x : ℤ)) (fun y => 2 * (ys y : ℤ)) ∧
    (∀ c i : Fin k, ∃ E : Lambda,
      pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI c) % 2 = 0 →
      pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI i) % 2 = 0 →
      ztop (pivW r v)
        (pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI c) -
          pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI i))
        ((Matrix.adjugate (nativeNΛ (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
          (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC)) c i) = jtDet hh Bm Cm ^ M * E) ∧
    (∃ E : Lambda, ztop (pivW r v) 0
      (nativeNΛ (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
        (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC).det = jtDet hh Bm Cm ^ M * E) ∧
    (∀ j : Fin M, pivIdx r v j ≠ n) := by
  have hv0 := d.hv0
  have hv := d.hv
  have hpos := pot_orderEmb_eq d hr (2 * M + 1) hI hC
  have hIb := chain_labels_bounds_gen hv0 hv hr d.hp d.hm M
  have hCb := chain_labels_bounds_gen hv0 hv hr d.hp' d.hm' M
  have G := nativeGraded (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
    (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC xs ys hr hv0 hv hs0 hs ht0 ht hw0 hwv M
    hIb hCb hxs hys hpos n L0 hL hn
  have hsum : ∑ a, nGamma (v := v) M hC a = ∑ a, nRho (v := v) M hI a :=
    Finset.sum_congr rfl fun a _ => (nRho_eq_nGamma d hr M hI hC a).symm
  have hadj : ∀ c i : Fin k, ∃ E : Lambda,
      pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI c) % 2 = 0 →
      pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI i) % 2 = 0 →
      ztop (pivW r v)
        (pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI c) -
          pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI i))
        ((Matrix.adjugate (nativeNΛ (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
          (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC)) c i) = jtDet hh Bm Cm ^ M * E := by
    intro c i
    by_cases hci : pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI c) % 2 = 0 ∧
        pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI i) % 2 = 0
    · refine ⟨(Matrix.adjugate (blockOf (NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI)
        (nTop (v := v) M hI hC))) ⟨c, hci.1⟩ ⟨i, hci.2⟩, fun _ _ => ?_⟩
      have := ztop_adjugate_native_BC d hr M hI hC hci.1 hci.2
      have e : ∑ a, nRho (v := v) M hI a - ∑ b, nGamma (v := v) M hC b - nRho (v := v) M hI i +
          nGamma (v := v) M hC c =
          pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI c) -
          pot r v ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI i) := by
        rw [hsum, ← nRho_eq_nGamma d hr M hI hC c]
        simp only [nRho, nRow]
        ring
      rw [e] at this
      exact this
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hci⟩
  have hdet : ∃ E : Lambda, ztop (pivW r v) 0
      (nativeNΛ (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
        (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC).det = jtDet hh Bm Cm ^ M * E := by
    refine ⟨jtDet hh Bp Cp ^ (M + 1), ?_⟩
    have h1 := ztop_det_native d hr M hI hC
    rw [hsum, sub_self] at h1
    rw [h1, det_nTop_marked d hr M hI hC, det_nTop_private d hr M hI hC]
    ring
  have hnbig : (r : ℤ) < n := by rw [hn]; nlinarith
  have hnpiv : ∀ j : Fin M, pivIdx r v j ≠ n := by
    intro j hj
    have h1 := pivIdx_coe hr hv0 j
    rw [hj] at h1
    have h2 : r * (((j : ℕ) : ℤ) + 1 - L0) = v - w := by nlinarith
    by_cases hm : ((j : ℕ) : ℤ) + 1 - L0 ≤ 0
    · nlinarith
    · push Not at hm
      nlinarith
  exact ⟨G, hadj, hdet, hnpiv⟩


local notation "IM" => chainUnion (nativeBlock r Bp Bm) (2 * M + 1)
local notation "CM" => chainUnion (nativeBlock r Cp Cm) (2 * M + 1)
local notation "NN" => nativeNΛ (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
  (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC
local notation "KK" => nativeKΛ r s t (r * M + v - w) (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
  (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC xs ys

include d hr hs0 hs ht0 ht hw0 hwv hxs hys hL hn in
/-- **Native-right channel** of the native source. -/
theorem mask_budget_native_right [CharZero (FractionRing Lambda)]
    (x : m) {q : Fin k} (hq : pot r v ((IM).orderEmbOfFin hI q) % 2 = 0)
    (hCd : ZDeg (pivW r v) 0 (jtDet hh Bm Cm))
    {O : Subring (FractionRing Lambda)} {A : FractionRing Lambda}
    (hQ : ∀ x : ℚ, (x : FractionRing Lambda) ∈ O)
    (hsp : ∀ n : ℕ+, pivW r v n = 0 →
      algebraMap Lambda (FractionRing Lambda) (MvPolynomial.X n) ∈ O)
    (qq : Fin M → MvPolynomial (Fin M) (FractionRing Lambda))
    (hqw : ∀ j : Fin M, WDeg (wPiv (M := M)) (wPiv j) (qq j))
    (hqt : ∀ j : Fin M, ZDeg (wPiv (M := M)) ((wPiv j : ℤ) - 2 * L0 - 2) (dD n (qq j)))
    (hZ : ∀ j : Fin M, GoodAt O A (algebraMap Lambda (FractionRing Lambda) (jtDet hh Bm Cm))
      ((j : ℕ) + 1) (MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1)
        (ztop (wPiv (M := M)) (wPiv j) (qq j))))
    (Kq : ℕ) (hKq : ((2 * Kq : ℕ) : ℤ) = 2 * (M : ℤ) + 2 * (xs x : ℤ) - pot r v ((IM).orderEmbOfFin hI q) - 2 * L0) :
    ∃ W : MvPolynomial (Fin M) (FractionRing Lambda),
      ztop (wPiv (M := M)) ((2 * Kq : ℕ) : ℤ)
          (dD n (substΨ (fun j : Fin M => pivIdx r v j) qq
            (∑ a, ∑ b, ellNum NN (nativePΛ r s CM hC xs) (NN).det x a * KK a b * selectorCol NN q b))) =
        MvPolynomial.C (algebraMap Lambda (FractionRing Lambda)
          (jtDet hh Bm Cm ^ (M + M))) * W ∧
      GoodAt O A (algebraMap Lambda (FractionRing Lambda) (jtDet hh Bm Cm)) Kq
        (MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1) W) := by
  obtain ⟨G, hadj, hdet, hnpiv⟩ :=
    native_channel_bundle d hr M hI hC hs0 hs ht0 ht hw0 hwv hxs hys n L0 hL hn
  exact mask_budget_ell_selCol hr d.hv0 d.hv G L0 rfl (jtDet hh Bm Cm) M hadj hdet x hq hCd hQ hsp qq hqw hqt hnpiv hZ Kq hKq

include d hr hs0 hs ht0 ht hw0 hwv hxs hys hL hn in
/-- **Native-left channel** of the native source. -/
theorem mask_budget_native_left [CharZero (FractionRing Lambda)]
    {p : Fin k} (hp : pot r v ((IM).orderEmbOfFin hI p) % 2 = 0) (y : m)
    (hCd : ZDeg (pivW r v) 0 (jtDet hh Bm Cm))
    {O : Subring (FractionRing Lambda)} {A : FractionRing Lambda}
    (hQ : ∀ x : ℚ, (x : FractionRing Lambda) ∈ O)
    (hsp : ∀ n : ℕ+, pivW r v n = 0 →
      algebraMap Lambda (FractionRing Lambda) (MvPolynomial.X n) ∈ O)
    (qq : Fin M → MvPolynomial (Fin M) (FractionRing Lambda))
    (hqw : ∀ j : Fin M, WDeg (wPiv (M := M)) (wPiv j) (qq j))
    (hqt : ∀ j : Fin M, ZDeg (wPiv (M := M)) ((wPiv j : ℤ) - 2 * L0 - 2) (dD n (qq j)))
    (hZ : ∀ j : Fin M, GoodAt O A (algebraMap Lambda (FractionRing Lambda) (jtDet hh Bm Cm))
      ((j : ℕ) + 1) (MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1)
        (ztop (wPiv (M := M)) (wPiv j) (qq j))))
    (Kq : ℕ) (hKq : ((2 * Kq : ℕ) : ℤ) = 2 * (M : ℤ) + pot r v ((IM).orderEmbOfFin hI p) - 2 * (ys y : ℤ) - 2 * L0) :
    ∃ W : MvPolynomial (Fin M) (FractionRing Lambda),
      ztop (wPiv (M := M)) ((2 * Kq : ℕ) : ℤ)
          (dD n (substΨ (fun j : Fin M => pivIdx r v j) qq
            (∑ a, ∑ b, selectorRow NN p a * KK a b * uNum NN (nativeQΛ r t IM hI ys) (NN).det y b))) =
        MvPolynomial.C (algebraMap Lambda (FractionRing Lambda)
          (jtDet hh Bm Cm ^ (M + M))) * W ∧
      GoodAt O A (algebraMap Lambda (FractionRing Lambda) (jtDet hh Bm Cm)) Kq
        (MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1) W) := by
  obtain ⟨G, hadj, hdet, hnpiv⟩ :=
    native_channel_bundle d hr M hI hC hs0 hs ht0 ht hw0 hwv hxs hys n L0 hL hn
  exact mask_budget_selRow_u hr d.hv0 d.hv G L0 rfl (jtDet hh Bm Cm) M hadj hdet hp y hCd hQ hsp qq hqw hqt hnpiv hZ Kq hKq

include d hr hs0 hs ht0 ht hw0 hwv hxs hys hL hn in
/-- **Native/native channel** of the native source. -/
theorem mask_budget_native_native [CharZero (FractionRing Lambda)]
    {p q : Fin k} (hp : pot r v ((IM).orderEmbOfFin hI p) % 2 = 0)
    (hq : pot r v ((IM).orderEmbOfFin hI q) % 2 = 0)
    (hCd : ZDeg (pivW r v) 0 (jtDet hh Bm Cm))
    {O : Subring (FractionRing Lambda)} {A : FractionRing Lambda}
    (hQ : ∀ x : ℚ, (x : FractionRing Lambda) ∈ O)
    (hsp : ∀ n : ℕ+, pivW r v n = 0 →
      algebraMap Lambda (FractionRing Lambda) (MvPolynomial.X n) ∈ O)
    (qq : Fin M → MvPolynomial (Fin M) (FractionRing Lambda))
    (hqw : ∀ j : Fin M, WDeg (wPiv (M := M)) (wPiv j) (qq j))
    (hqt : ∀ j : Fin M, ZDeg (wPiv (M := M)) ((wPiv j : ℤ) - 2 * L0 - 2) (dD n (qq j)))
    (hZ : ∀ j : Fin M, GoodAt O A (algebraMap Lambda (FractionRing Lambda) (jtDet hh Bm Cm))
      ((j : ℕ) + 1) (MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1)
        (ztop (wPiv (M := M)) (wPiv j) (qq j))))
    (Kq : ℕ) (hKq : ((2 * Kq : ℕ) : ℤ) = 2 * (M : ℤ) + pot r v ((IM).orderEmbOfFin hI p) - pot r v ((IM).orderEmbOfFin hI q) - 2 * L0) :
    ∃ W : MvPolynomial (Fin M) (FractionRing Lambda),
      ztop (wPiv (M := M)) ((2 * Kq : ℕ) : ℤ)
          (dD n (substΨ (fun j : Fin M => pivIdx r v j) qq
            (∑ a, ∑ b, selectorRow NN p a * KK a b * selectorCol NN q b))) =
        MvPolynomial.C (algebraMap Lambda (FractionRing Lambda)
          (jtDet hh Bm Cm ^ (M + M))) * W ∧
      GoodAt O A (algebraMap Lambda (FractionRing Lambda) (jtDet hh Bm Cm)) Kq
        (MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1) W) := by
  obtain ⟨G, hadj, hdet, hnpiv⟩ :=
    native_channel_bundle d hr M hI hC hs0 hs ht0 ht hw0 hwv hxs hys n L0 hL hn
  exact mask_budget_selRow_selCol hr d.hv0 d.hv G L0 rfl (jtDet hh Bm Cm) M hadj hp hq hCd hQ hsp qq hqw hqt hnpiv hZ Kq hKq

end nativeChannels

end SkewRibbonRecognition
