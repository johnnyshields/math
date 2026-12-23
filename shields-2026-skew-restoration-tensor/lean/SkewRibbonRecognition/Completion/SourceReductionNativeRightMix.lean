-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionNativeRightMix.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionNativeRightMix.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionNativeRightMix.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionNativeChannels
import SkewRibbonRecognition.Completion.SourceReductionRowMix

/-!
# The native-right channel of the native source, with coefficients on the port rows

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star` ("All four channels and
the tail observation"): `mask_budget_native_right` for the combination `Σ_x c_x ℓ̃_x` of the
cleared port rows with jet coefficients `c_x` of complementary weights.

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

local notation "IM" => chainUnion (nativeBlock r Bp Bm) (2 * M + 1)
local notation "CM" => chainUnion (nativeBlock r Cp Cm) (2 * M + 1)
local notation "NN" => nativeNΛ (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
  (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC
local notation "KK" => nativeKΛ r s t (r * M + v - w) (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
  (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC xs ys

include d hr hs0 hs ht0 ht hw0 hwv hxs hys hL hn in
/-- **Native-right channel** of the native source, with jet coefficients on the port rows. -/
theorem mask_budget_native_right_mix [CharZero (FractionRing Lambda)]
    {cw : m → Lambda} {wt : m → ℤ} {β δ : ℤ} (hδ : 2 * L0 + 1 ≤ δ)
    (hcw : ∀ x, Jet (pivW r v) (dh n) (wt x) δ (cw x)) (hwt : ∀ x, wt x + 2 * (xs x : ℤ) = β)
    {q : Fin k} (hq : pot r v ((IM).orderEmbOfFin hI q) % 2 = 0)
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
    (Kq : ℕ) (hKq : ((2 * Kq : ℕ) : ℤ) = 2 * (M : ℤ) + β - pot r v ((IM).orderEmbOfFin hI q) - 2 * L0) :
    ∃ W : MvPolynomial (Fin M) (FractionRing Lambda),
      ztop (wPiv (M := M)) ((2 * Kq : ℕ) : ℤ)
          (dD n (substΨ (fun j : Fin M => pivIdx r v j) qq
            (∑ x, cw x * ∑ a, ∑ b, ellNum NN (nativePΛ r s CM hC xs) (NN).det x a * KK a b *
              selectorCol NN q b))) =
        MvPolynomial.C (algebraMap Lambda (FractionRing Lambda)
          (jtDet hh Bm Cm ^ (M + M))) * W ∧
      GoodAt O A (algebraMap Lambda (FractionRing Lambda) (jtDet hh Bm Cm)) Kq
        (MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1) W) := by
  obtain ⟨G, hadj, hdet, hnpiv⟩ :=
    native_channel_bundle d hr M hI hC hs0 hs ht0 ht hw0 hwv hxs hys n L0 hL hn
  exact mask_budget_mix_selCol hr d.hv0 d.hv G L0 rfl (jtDet hh Bm Cm) M hadj hdet hδ hcw hwt hq hCd hQ hsp qq hqw hqt hnpiv hZ Kq hKq


end nativeChannels

end SkewRibbonRecognition
