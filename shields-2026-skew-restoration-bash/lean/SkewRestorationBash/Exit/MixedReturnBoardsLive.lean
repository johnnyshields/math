/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedReturnWordsLive
import SkewRestorationBash.Exit.MixedMarkedReturnC

/-!
# The marked return of the case-(d) read from its boards, with live internal heads

`mixed_gate_of_boards_live` is `mixed_gate_of_boards` for a prescribed set `live` of live internal
heads.  The internal windows are read class by class: every internal pin `j` has a representative
pin `q` of its own class (`live q = live j`) whose band it shares, and a head board at `q` whose
flags are those of the keeping head if `j` is not live and those of the mark's own columns
(`reflect (insert s' (Xc.erase t'))`) if it is.  The initial window, the cap of the half-turn and
the marked profile are as in the non-live statement.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod

theorem mixed_gate_of_boards_live {R : Diagram} (hR : IsConnectedSkew R) {N M p w : ℕ}
    (live : ℤ → Bool)
    (hT : (cellProfile R).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (hN : N + 1 = M * p + w) (hwp : w < p)
    (cR : OrdinaryRibbonGridCuts R M p w)
    (Cd Cc : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hCd : ∀ x : Fin (w + 1), (x ∈ Cd.rows ↔ 1 ≤ x.val ∧ Xw R (x.val : ℤ) = 1) ∧
      (x ∈ Cd.cols ↔ 1 ≤ x.val ∧ Yw R (x.val : ℤ) = 1))
    (hCc : ∀ x : Fin (w + 1), (x ∈ Cc.rows ↔ 1 ≤ x.val ∧ Xw (rotate R) (x.val : ℤ) = 1) ∧
      (x ∈ Cc.cols ↔ 1 ≤ x.val ∧ Yw (rotate R) (x.val : ℤ) = 1))
    {Xc Yc C : Finset ℤ} {t' s' : ℤ}
    (ht' : t' ∈ Xc) (hs' : s' ∉ Xc) (hts : t' < s') (hs'w : s' ≤ (w : ℤ)) (ht'0 : 0 ≤ t')
    (hMark : MixedMarkedFlagProfile (insert s' (Xc.erase t')) Yc w)
    (hcap : (s' = w ∧ C = mixedReflectFlags w Xc) ∨
      (s' < w ∧ (w : ℤ) ∈ Xc ∧ C = insert ((w : ℤ) - s') ((mixedReflectFlags w Xc).erase 0)))
    (hrep : ∀ j : ℕ, 0 < j → j < M → ∃ (q : ℕ) (Z : OrdinaryGapBoard (physicalRawMatrix (w + 1))),
      0 < q ∧ q < M ∧ live (q : ℤ) = live (j : ℤ) ∧
      (∀ x y : Fin (w + 1), x ≤ y →
        oneTailBand (⟨R, hT⟩ : NoTailRead N) p w j x y =
          oneTailBand (⟨R, hT⟩ : NoTailRead N) p w q x y) ∧
      (∀ x : Fin (w + 1), (x ∈ Z.rows ↔ Xw R ((q * p + x.val : ℕ) : ℤ) = 1) ∧
        (x ∈ Z.cols ↔ Yw R ((q * p + x.val : ℕ) : ℤ) = 1)) ∧
      Z.rows.image (fun i : Fin (w + 1) => (i.val : ℤ)) = mixedReflectFlags w Yc ∧
      Z.cols.image (fun i : Fin (w + 1) => (i.val : ℤ)) =
        (if live (j : ℤ) then mixedReflectFlags w (insert s' (Xc.erase t'))
          else mixedReflectFlags w Xc))
    (eCdr : Cd.rows.image (fun i : Fin (w + 1) => (i.val : ℤ)) = mixedReflectFlags w Yc)
    (eCdc : Cd.cols.image (fun i : Fin (w + 1) => (i.val : ℤ)) = C)
    (eCcr : Cc.rows.image (fun i : Fin (w + 1) => (i.val : ℤ)) = Xc.erase t')
    (eCcc : Cc.cols.image (fun i : Fin (w + 1) => (i.val : ℤ)) = Yc.erase 0) :
    ∃ (s t : ℤ) (X Y : Finset ℤ),
      0 ≤ t ∧ t < s ∧ s ≤ (w : ℤ) ∧ MixedMarkedFlagProfile X Y w ∧ s ∉ Y ∧ t ∈ Y ∧
      MixedDMarkedReturn R p w M s t X Y live := by
  have hspR : span R = M * p + w := by
    have := (SkewRibbonPeriod.span_eq_xi_zero hR)
    rw [hT] at this
    have h2 : span R = N + 1 := by exact_mod_cast this
    omega
  refine mixed_gate_of_flags_live hR live hspR ht' hs' hts hs'w ht'0 hMark hcap ?_ ?_ ?_
  · intro j hj hjM x hx
    obtain ⟨q, Z, hq, hqM, hlq, hband, hZ, eZr, eZc⟩ := hrep j hj hjM
    have heq := one_tail_pin_words_eq_of_upper hR hT hN hwp cR hj hjM hq hqM hband x hx
    have hw := mixed_cast_window_words Z hZ x hx
    rw [heq.1, heq.2, ← eZr, ← eZc]
    exact hw
  · intro x h1 hx
    have hw := mixed_cast_cap_words Cd hCd x h1 hx
    rw [eCdr, eCdc] at hw
    exact hw
  · intro x h1 hx
    have hw := mixed_cast_cap_words Cc hCc x h1 hx
    rw [eCcr, eCcc] at hw
    exact hw

end SkewRestorationBash
