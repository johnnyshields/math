/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2SigRev.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2SigStart
import SkewRestorationClock.Ribbon.ExtremeValue

/-!
# A start of a color of span `d` is an initial signature of span `d`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, nonspanning heads): "Call the span and color of a component at local position zero its
initial signature".

`startsColor_readSig`: if the column `q` starts a block of the sorted pairing `e` of a padded inverse `L`
whose determinant is associate to a prime `s` of span `d > 0` (`ColorSpan s d`), then `L` has cuts at `q`
and at `q + d + 1` and the corner of the window block `[q, q + d]` is nonzero: `ReadSig L q d`.  The cut at
`q` is the start (`isCut_of_balanced`); the block ends at the row `q + d`, and every column of the window
`[q, q + d]` lies in the block (`sorted_cut` for the closing column), which gives the cut at `q + d + 1`;
the corner is the extreme entry of the block, nonzero by `extreme_value`.  With `readSig_startsColor`
this identifies an initial signature of span `d` with a start of a color of span `d`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **A start of a block of span `d` is an initial signature of span `d`.** -/
theorem readSig_of_block {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {q d : ℕ} (c0 : C)
    (hq : ((c0 : Fin (m + 1)) : ℕ) = q) (hst : IsStart e c0) (P : PosBlock e (compIdx e c0))
    (hspan : ((e P.closeC : Fin (m + 1)) : ℕ) - ((P.openC : Fin (m + 1)) : ℕ) = d) :
    IsCut L q ∧ ReadSig L q d := by
  classical
  have hb1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < q → ((e c : Fin (m + 1)) : ℕ) < q := by
    intro c hc
    have := hst c (by omega)
    omega
  have hca : IsCut L q := isCut_of_balanced hL e q hb1
  -- the opening column is `q`
  have hopen : ((P.openC : Fin (m + 1)) : ℕ) = q := by
    have h1 : ((P.openC : Fin (m + 1)) : ℕ) ≤ q := by
      obtain ⟨i, hi'⟩ := P.φ.surjective ⟨c0, rfl⟩
      have := P.φ.monotone (Fin.zero_le i)
      rw [hi'] at this
      have h2 : ((P.openC : Fin (m + 1)) : ℕ) ≤ ((c0 : Fin (m + 1)) : ℕ) := this
      omega
    by_contra hna
    have h2 : ((P.openC : Fin (m + 1)) : ℕ) < q := by omega
    have := compIdx_lt_of_cut (e := e) hb1 h2 (c₀ := c0) (by omega)
    have h3 : compIdx e P.openC = compIdx e c0 := (P.φ 0).2
    omega
  have hoc : ((P.openC : Fin (m + 1)) : ℕ) ≤ ((P.closeC : Fin (m + 1)) : ℕ) :=
    P.φ.monotone (Fin.zero_le (Fin.last P.n))
  have hwc := hweak P.closeC
  have hclose : ((e P.closeC : Fin (m + 1)) : ℕ) = q + d := by omega
  have hcl : compIdx e P.closeC = compIdx e c0 := (P.φ (Fin.last P.n)).2
  -- the cut at `q + d + 1`
  have hb2 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < q + (d + 1) →
      ((e c : Fin (m + 1)) : ℕ) < q + (d + 1) := by
    intro c hc
    by_cases hcq : ((c : Fin (m + 1)) : ℕ) < q
    · have := hb1 c hcq
      omega
    · have hge : compIdx e c0 ≤ compIdx e c := compIdx_mono (e := e) (by omega)
      by_cases hcomp : compIdx e c = compIdx e c0
      · obtain ⟨i, hi'⟩ := P.φ.surjective ⟨c, hcomp⟩
        have h1 : ((c : Fin (m + 1)) : ℕ) ≤ ((P.closeC : Fin (m + 1)) : ℕ) := by
          have := P.φ.monotone (Fin.le_last i)
          rw [hi'] at this
          exact this
        rcases lt_or_eq_of_le h1 with h | h
        · have := he c P.closeC h
          omega
        · have : c = P.closeC := Subtype.ext (Fin.ext h)
          rw [this]; omega
      · have hlt : compIdx e P.closeC < compIdx e c := by omega
        have := sorted_cut (e := e) P.closeC c hlt
        omega
  have hcb : IsCut L (q + (d + 1)) := isCut_of_balanced hL e _ hb2
  refine ⟨hca, hcb, ?_⟩
  -- the corner is the extreme entry of the block
  set ℓ := P.span he with hℓ
  have hD : extendDer (letterDer ℓ) (L (P.φ 0).1 (e (P.φ (Fin.last P.n)).1))⁻¹ = 1 :=
    extreme_value hL e (compIdx e) sorted_cut _ P.n P.φ.toEquiv (P.rows_strictMono he)
      P.cols_strictMono P.hint' ℓ (P.span_eq he)
  have hne : L (P.φ 0).1 (e (P.φ (Fin.last P.n)).1) ≠ 0 := by
    intro hz
    rw [hz, _root_.inv_zero, map_zero] at hD
    exact zero_ne_one hD
  have hq' : ((P.φ 0).1 : C).1.val = q := hopen
  have hcorner : blk L q q (d + 1) 0 (Fin.last d) = L (P.φ 0).1 (e (P.φ (Fin.last P.n)).1) := by
    have h1 : blk L q q (d + 1) 0 (Fin.last d) = ext L q (q + d) := by simp [blk, Fin.last]
    rw [h1]
    have h2 : ((e P.closeC : Fin (m + 1)) : ℕ) = q + d := hclose
    have := ext_fin L (P.φ 0).1.1 (e (P.φ (Fin.last P.n)).1).1
    rw [← this]
    congr 1
    · exact hopen.symm
    · exact h2.symm
  rw [hcorner]
  exact hne

/-- **A start of a prime color of span `d` is an initial signature of span `d`.** -/
theorem startsColor_readSig {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {s : Lambda} (hs : Prime s) {q d : ℕ}
    (hq : q ∈ startsColor e s) (hCS : ColorSpan s d) : IsCut L q ∧ ReadSig L q d := by
  obtain ⟨c0, ⟨hst, hass⟩, hc0⟩ := (mem_startsColor e s q).mp hq
  obtain ⟨P⟩ := exists_posBlock_of_color he hweak hs hass
  exact readSig_of_block he hweak hL c0 hc0 hst P (hCS m C I e he hweak _ P hass)

end SkewRestorationClock.Operators
