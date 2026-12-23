/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryAsymmetricELoop
import SkewRestorationBash.OrdinaryZeroPencil
import SkewRestorationBash.Exit.RibbonOrdinaryAsymOneTail

/-!
# From literal head boards and a vanishing defect to the pin words

Given, at every interior pin, a literal weak board with the flags of the mate's window whose
normalized inverse is the live or the zero reference plus a defect, a vanishing northeast defect
returns the literal board, so the window's words are those of the overlap or of the overlap with
the slot pair deleted.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)
open SkewRibbonPeriod (betaX betaY)

theorem ordinary_pin_words_of_literal_boards {H U : Diagram} {w M p : ℕ}
    (hH : IsConnectedSkew H) (hU : IsConnectedSkew U) (hp : 0 < p) (hwidth : span U = w)
    (hspan : (span H : ℤ) = (M : ℤ) * (p : ℤ) + w)
    (V Z : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (s t : Fin (w + 1))
    (hs : s ∈ V.rows) (ht : t ∈ V.cols) (hZr : Z.rows = V.rows.erase s)
    (hZc : Z.cols = V.cols.erase t)
    (hV : ∀ c : Fin (w + 1),
      (c ∈ V.rows ↔ (c.val : ℤ) ∈ betaX U) ∧ (c ∈ V.cols ↔ (c.val : ℤ) ∈ betaY U))
    (A : ℕ → OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hL : ∀ j : ℕ, 0 < j → j < M → ∀ c : Fin (w + 1),
      (c ∈ (A j).rows ↔ ((j : ℤ) * p + (c.val : ℤ)) ∈ betaX H) ∧
        (c ∈ (A j).cols ↔ ((j : ℤ) * p + (c.val : ℤ)) ∈ betaY H))
    (g : (PowerSeries CohField)ˣ) (b : ℕ → Bool)
    (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hA : ∀ j, 0 < j → j < M →
      normalizedInverse (capSeriesGauge w g) (A j).physicalInverse =
        normalizedInverse (capSeriesGauge w g) (if b j then V else Z).physicalInverse + X j)
    (hUpper : ∀ j, 0 < j → j < M → ∀ i k : Fin (w + 1), i ≤ k → X j i k = 0) :
    OrdinaryPinWords H U M p w (s.val : ℤ) (t.val : ℤ) := by
  have hflag := ordinary_eloop_literal_head_flags A V Z g b X hA hUpper
  have hflags : ∀ j : ℤ, 0 < j → j < M →
      ((A j.toNat).rows = V.rows ∧ (A j.toNat).cols = V.cols) ∨
        ((A j.toNat).rows = V.rows.erase s ∧ (A j.toNat).cols = V.cols.erase t) := by
    intro j hj hjM
    have hj' : 0 < j.toNat := by omega
    have hjM' : j.toNat < M := by omega
    obtain ⟨h1, h2, -⟩ := hflag j.toNat hj' hjM'
    cases hb : b j.toNat
    · right
      rw [hb] at h1 h2
      simp only [Bool.false_eq_true, ite_false] at h1 h2
      exact ⟨h1.trans hZr, h2.trans hZc⟩
    · left
      rw [hb] at h1 h2
      simp only [ite_true] at h1 h2
      exact ⟨h1, h2⟩
  have hL' : ∀ j : ℤ, 0 < j → j < M → ∀ c : Fin (w + 1),
      (c ∈ (A j.toNat).rows ↔ j * (p : ℤ) + (c.val : ℤ) ∈ betaX H) ∧
        (c ∈ (A j.toNat).cols ↔ j * (p : ℤ) + (c.val : ℤ) ∈ betaY H) := by
    intro j hj hjM c
    have hj' : 0 < j.toNat := by omega
    have hjM' : j.toNat < M := by omega
    have e : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg hj.le
    have := hL j.toNat hj' hjM' c
    rwa [e] at this
  exact ordinary_free_head_words hH hU (p := (p : ℤ)) (by exact_mod_cast hp) hwidth hspan V
    (fun j => A j.toNat) s t hs ht hV hL' hflags

end SkewRestorationBash
