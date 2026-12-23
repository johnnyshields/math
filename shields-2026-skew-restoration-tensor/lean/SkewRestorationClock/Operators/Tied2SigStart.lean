/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2SigStart.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2CaseSplit
import SkewRestorationClock.Operators.PoleDataSpan

/-!
# An initial signature is a start of a color

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, nonspanning heads, `lem:unique-end`): "Call the span and color of a component at local
position zero its initial signature".

`readSig_startsColor`: for a sorted pairing `e` of a padded inverse `L` of the proper board, a cut of `L`
at `a` and an initial signature `ReadSig L a d` of positive span `d` (a cut at `a + d + 1` and a nonzero
corner of the window block `[a, a + d]`), the column `a` is a start of the block `k` of `e` containing
it, the determinant `s` of that block is prime (a color: the Schur function of a connected whole), `a`
lies in `startsColor e s`, and the span of the color `s` is `d` (`ColorSpan s d`).  The nonzero corner puts
the column `a` and the row `a + d` in one block (`entry_ne_zero_same_comp`), the cut at `a + d + 1` ends the
block there, the cut at `a` makes `a` a start.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **An initial signature of positive span is a start of a color of that span.** -/
theorem readSig_startsColor {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {a d : ℕ} (hd0 : 0 < d)
    (hca : IsCut L a) (hs : ReadSig L a d) :
    ∃ s : Lambda, Prime s ∧ a ∈ startsColor e s ∧ ColorSpan s d := by
  classical
  have hne : ext L a (a + d) ≠ 0 := by
    have := hs.2
    simpa [blk, Fin.last] using this
  have hlt : a < m + 1 ∧ a + d < m + 1 := by
    by_contra h
    exact hne (by unfold ext; rw [dif_neg h])
  have hne' : L ⟨a, hlt.1⟩ ⟨a + d, hlt.2⟩ ≠ 0 := by
    have := ext_fin L ⟨a, hlt.1⟩ ⟨a + d, hlt.2⟩
    rw [← this]; exact hne
  obtain ⟨hi, hj, hsame⟩ := entry_ne_zero_same_comp hL e (i := ⟨a, hlt.1⟩) (j := ⟨a + d, hlt.2⟩)
    (by simp [Fin.le_def]) hne'
  set c0 : C := ⟨⟨a, hlt.1⟩, hi⟩ with hc0
  set c1 : C := e.symm ⟨⟨a + d, hlt.2⟩, hj⟩ with hc1
  have hb1 := balanced_of_isCut he hweak hL hca
  have hb2 := balanced_of_isCut he hweak hL hs.1
  have hc1row : ((e c1 : Fin (m + 1)) : ℕ) = a + d := by
    rw [hc1, Equiv.apply_symm_apply]
  -- the block is positive
  have hpos : Nonempty (PosBlock e (compIdx e c0)) := by
    rcases block_cases e he hweak (compIdx e c0) ⟨c0, rfl⟩ with
      ⟨c₀, hk, hone, hee⟩ | hP
    · exfalso
      have h0 : c0 = c₀ := hone c0 rfl
      have h1 : c1 = c₀ := hone c1 hsame.symm
      have : c0 = c1 := h0.trans h1.symm
      have hrow : ((e c0 : Fin (m + 1)) : ℕ) = a + d := by rw [this]; exact hc1row
      have hcol : ((e c0 : Fin (m + 1)) : ℕ) = a := by
        have := hee
        rw [← h0] at this
        simpa [hc0] using this
      omega
    · exact hP
  obtain ⟨P⟩ := hpos
  refine ⟨bdet e (compIdx e c0), (P.irreducible he).prime, ?_, ?_⟩
  · rw [mem_startsColor]
    refine ⟨c0, ⟨fun c hcc => ?_, Associated.refl _⟩, rfl⟩
    exact hb1 c hcc
  · have hspan := colorSpan_of_block he P (Associated.refl (bdet e (compIdx e c0)))
    have hdd : ((e P.closeC : Fin (m + 1)) : ℕ) - ((P.openC : Fin (m + 1)) : ℕ) = d := by
      -- the opening column is `a`
      have hopen : ((P.openC : Fin (m + 1)) : ℕ) = a := by
        have h1 : ((P.openC : Fin (m + 1)) : ℕ) ≤ a := by
          obtain ⟨i, hi'⟩ := P.φ.surjective ⟨c0, rfl⟩
          have := P.φ.monotone (Fin.zero_le i)
          rw [hi'] at this
          exact this
        by_contra hna
        have h2 : ((P.openC : Fin (m + 1)) : ℕ) < a := by omega
        have := compIdx_lt_of_cut (e := e) hb1 h2 (c₀ := c0) (by simp [hc0])
        have h3 : compIdx e P.openC = compIdx e c0 := (P.φ 0).2
        omega
      -- the closing row is `a + d`
      have hmono : ∀ x y : C, ((x : Fin (m + 1)) : ℕ) ≤ ((y : Fin (m + 1)) : ℕ) →
          ((e x : Fin (m + 1)) : ℕ) ≤ ((e y : Fin (m + 1)) : ℕ) := fun x y hxy => by
        rcases lt_or_eq_of_le hxy with h | h
        · exact (he x y h).le
        · have : x = y := Subtype.ext (Fin.ext h)
          rw [this]
      have hclose : ((e P.closeC : Fin (m + 1)) : ℕ) = a + d := by
        have hge : a + d ≤ ((e P.closeC : Fin (m + 1)) : ℕ) := by
          obtain ⟨i, hi'⟩ := P.φ.surjective ⟨c1, hsame.symm⟩
          have h1 : ((c1 : Fin (m + 1)) : ℕ) ≤ ((P.closeC : Fin (m + 1)) : ℕ) := by
            have := P.φ.monotone (Fin.le_last i)
            rw [hi'] at this
            exact this
          have := hmono c1 P.closeC h1
          omega
        have hcc : ((P.closeC : Fin (m + 1)) : ℕ) < a + (d + 1) := by
          by_contra hnn
          have h1 := compIdx_lt_of_cut (e := e) hb2 (c := c0) (by simp [hc0]) (c₀ := P.closeC)
            (by omega)
          have h2 := (P.φ (Fin.last P.n)).2
          have h3 : compIdx e c0 = compIdx e P.closeC := by
            show compIdx e c0 = compIdx e (P.φ (Fin.last P.n)).1
            rw [h2]
          omega
        have := hb2 P.closeC hcc
        omega
      omega
    rw [hdd] at hspan
    exact hspan

end SkewRestorationClock.Operators
