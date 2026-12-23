/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndShape.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.UniqueEndLoss
import SkewRestorationClock.Ribbon.TotalDrop

/-!
# The loss path with the total drop derived from the source start lists

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "If the whole neutral list has `m + 1` copies, the initial lists have
starts `x_1 < ⋯ < x_{m+1} = c`, `c - x_m, …, c - x_1`. ... No mate initial list can have `m + 1` starts
before `c`, and their total is `2m + 1`.  Hence the owning list has `m + 1` and the other `m`. ... The
total count drops by one, from `m + 1` to `m`."

`unique_end_loss_starts_of_shape` is `unique_end_loss_starts` for the plus reading `eH` of the mate with
the inputs `htot : TotalDrop eH s p M w` and `TerminalCopy` replaced by their derivations
(`mate_total_drop`, `terminalCopy_of_internal`): the shape of the source start lists (`hsrcShape`), the
owner of the terminal occurrence on the mate (`hown`, `huniq`), the complementary indicators at the
internal heads (`hcompl`) and the board hypotheses of the two readings.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries

/-- **The single loss, with the total drop derived.** -/
theorem unique_end_loss_starts_of_shape {m : ℕ} {CF IF CH IH : Finset (Fin (m + 1))}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (eF : CF ≃ IF) (eH : CH ≃ IH)
    (heF : ∀ c d : CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (heH : ∀ c d : CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH c : Fin (m + 1)) : ℕ) < ((eH d : Fin (m + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (m + 1)) : ℕ) ≤ ((eH c : Fin (m + 1)) : ℕ))
    {w σ c M p : ℕ} (hσ : σ + c = w) (hmM : m = M * p + w) (hM : 2 ≤ M)
    (cF1 : IsCut LF (w + 1)) (cF1' : IsCut (antiT LF) (w + 1))
    (cH1 : IsCut LH (w + 1)) (cH1' : IsCut (antiT LH) (w + 1)) (cHM : IsCut LH (M * p))
    {b : ℕ+} {s a₀ R₀ : Lambda} (hs : LinForm b s a₀ R₀) (hirr : Irreducible s)
    (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom b (expPoint a₀ R₀) q)
    (hCS : ColorSpan s σ)
    (hsrcShape : ∀ {qf qf' : ℕ} {x x' : ℕ → ℕ}, Enum (startsColor eF s) qf x →
      Enum (startsColor (turnPair eF) s) qf' x' → x 0 = 0 → x' 0 = 0 →
      ∃ m₀ : ℕ, m₀ + 1 ≤ qf ∧ x (m₀ + 1) = c ∧
        (∀ j, 1 ≤ j → j ≤ m₀ → x' j + x (m₀ + 1 - j) = c) ∧
        (∀ j, m₀ < j → j ≤ qf' → c < x' j) ∧
        ((startsColor eF s).filter fun t => t < w + 1).card = m₀ + 1 ∧
        ((startsColor (turnPair eF) s).filter fun t => t < w + 1).card = m₀)
    (hown : c ∈ startsColor eH s) (huniq : c ∉ startsColor (turnPair eH) s)
    (hcut : ∀ i, i ≤ M → ∀ c' : CH, ((c' : Fin (m + 1)) : ℕ) < (M - i) * p →
      ((eH c' : Fin (m + 1)) : ℕ) < (M - i) * p)
    (hfit : ∀ i, i ≤ M → ∀ l, w - σ < l → l ≤ w → i * p + l ∉ startsColor eH s)
    (hfirst : SignPath (Finset.range (w + 1))
      (fun l => startInd (startsColor eH s) p 1 l - startInd (startsColor eH s) p 0 l)
      (2 * startInd (startsColor eH s) p 1 0 - 1))
    (hz0 : (startInd (startsColor eH s) p 1 0 - startInd (startsColor eH s) p 0 0) ^ 2 =
      (2 * startInd (startsColor eH s) p 1 0 - 1) *
        (startInd (startsColor eH s) p 1 0 - startInd (startsColor eH s) p 0 0))
    (hint : ∀ i, 1 ≤ i → i + 1 < M →
      SignPath (Finset.range (w + 1))
        (fun l => startInd (startsColor eH s) p (i + 1) l - startInd (startsColor eH s) p i l)
        (2 * startInd (startsColor eH s) p 1 0 - 1))
    (hopp : ∀ k, 1 ≤ k → k ≤ w →
      startInd (startsColor (turnPair eH) s) p 1 k - startInd (startsColor (turnPair eH) s) p 0 k =
        -(startInd (startsColor eH s) p 1 k - startInd (startsColor eH s) p 0 k))
    (hcomp : startInd (startsColor (turnPair eH) s) p 1 0 =
      1 - startInd (startsColor eH s) p 1 0)
    (hcompl : ∀ i, 1 ≤ i → i < M → i * p ∉ startsColor eH s → i * p ∈ startsColor (turnPair eH) s) :
    ∀ i < M, ∀ l ∈ Finset.range (w + 1), ¬ (i = M - 1 ∧ l = c) →
      startInd (startsColor eH s) p (i + 1) l = startInd (startsColor eH s) p i l := by
  obtain rfl : c = w - σ := by omega
  obtain ⟨-, -, -, htot⟩ := mate_total_drop hF hH h0F h0H hlastF hlastH hχ eF eH heF hwF heH hwH hσ
    hmM cF1 cF1' cH1 cH1' cHM hs hirr ι hι hCS hsrcShape hown huniq
  exact unique_end_loss_starts heH hwH hirr.prime hCS p M w hM hmM (by omega) hcut hfit hfirst hz0
    hint hopp hcomp h0H hlastH hown hcompl htot

end SkewRestorationClock.Operators
