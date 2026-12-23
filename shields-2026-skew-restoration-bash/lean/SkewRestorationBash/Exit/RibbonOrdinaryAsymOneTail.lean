/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymChart

/-!
# The ordinary one-tail chart from an asymmetric pair

In the lower-tail ordinary case with an asymmetric reflected pair, the cap-calibration producer
and the original grid return everything the chart needs except two statements about the
specified mate: the word at each interior pin, and stationarity of the private residues.  The
chart follows from exactly those two.
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction

/-- The interior pin words: at every interior pin the word of the mate is that of the overlap
\(U\), or that of \(U\) with the slot pair deleted. -/
def OrdinaryPinWords (H U : Diagram) (M p w : ℕ) (x y : ℤ) : Prop :=
  ∀ j : ℤ, 0 < j → j < M → ∀ c : ℤ, 0 ≤ c → c ≤ w →
    (Xw H (j * p + c) = Xw U c ∧ Yw H (j * p + c) = Yw U c) ∨
    (Xw H (j * p + c) = Xw U c - (if c = x then 1 else 0) ∧
      Yw H (j * p + c) = Yw U c - (if c = y then 1 else 0))

/-- The words of the mate that the cap calibration returns, against the overlap `U` and the slots
`x`, `y`: the first window deletes the row slot `x`, and the last window the column slot `y`. -/
def OrdinaryCapCalibratedWords (H U : Diagram) (M p w : ℕ) (x y : ℤ) : Prop :=
  (∀ k : ℤ, 0 ≤ k → k ≤ w →
    Xw H k = Xw U k - (if k = x then 1 else 0) ∧ Yw H k = Yw U k) ∧
  (∀ k : ℤ, 0 ≤ k → k ≤ w →
    Xw H ((M : ℤ) * p + k) = Xw U k ∧
      Yw H ((M : ℤ) * p + k) = Yw U k - (if k = y then 1 else 0))

/-- The private residues of the mate repeat with the period. -/
def OrdinaryPrivateStationary (H : Diagram) (p w : ℕ) : Prop :=
  ∀ k : ℤ, 0 ≤ k → k ≤ (span H : ℤ) → (w : ℤ) < k % p →
    Xw H k = Xw H (k % p) ∧ Yw H k = Yw H (k % p)

/-- Lower-tail ordinary case with an asymmetric reflected pair: the proper legal chart of the
specified mate follows from the interior pin words and the private stationarity, which are
quantified over the overlap and slots that the cap calibration returns. -/
theorem ordinary_one_tail_chart_of_pin_and_private_words {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur F = cellSchur H) {s : ℤ} (hph : χ.ω.IsPhases s 0)
    (hshort : s < χ.ω.widthZ) {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (hpins : ∀ (U : Diagram) (x y : ℤ), IsConnectedSkew U → span U = χ.ω.width →
      OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y →
      OrdinaryPinWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y)
    (hprivate : OrdinaryPrivateStationary H χ.ω.period.toNat χ.ω.width) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H := by
  have hgrid := ordinary_one_tail_original_grid hχ hW hI hH hEq
  dsimp only at hgrid
  obtain ⟨hM, hw, hp, -, hN, -, -, hc, -⟩ := hgrid
  have hcap := ordinary_one_tail_calibrated_original_caps hχ hW hHH hI hH hEq hph hshort hj hjM hAs
  dsimp only at hcap
  obtain ⟨-, -, U, hU, hUw, a, b, -, -, -, -, hx0, hxw, hy0, hyw, -, hlo, hhi⟩ := hcap
  obtain ⟨η, hη, hηH, -⟩ := ordinary_chart_of_cap_head_private_words hH hU hM hw hp hN hUw hc
    hx0 hxw hy0 hyw hlo hhi (hpins U _ _ hU hUw ⟨hlo, hhi⟩) hprivate
  exact ⟨η, hη, hηH⟩

end SkewRestorationBash
